import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 5973385299) (lf 9664225296)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 827491) (lf 15435874339)) (node (lf 120407060603027) (lf 68723839311931) (lf 7449927727) (lf 128657222615126)) (node (lf 1368227) (lf 14698520779) (lf 8255266907) (lf 1368227))) (node (node (lf 11208417415) (lf 495422350444281870) (lf 14430126278) (lf 117657945423896)) (node (lf 30238650343447) (lf 65424767508503) (lf 127558852591782) (lf 128654538260526)) (node (lf 3394471143134332141580) (lf 1532079) (lf 4501537042520553046098) (lf 136354877866086)) (node (lf 30239724199943) (lf 14027432077) (lf 974943) (lf 30239724199943))) (node (node (lf 13624369291) (lf 35737416622097) (lf 120960977617098) (lf 119857237147676)) (node (lf 118209782145171) (lf 35737953558569) (lf 1117024664621220008) (lf 12214829110)) (node (lf 10805829783) (lf 106115288670369) (lf 136905641320629) (lf 10805829783)) (node (lf 12416524455) (lf 14027432081) (lf 3195173) (lf 12416524455))) (node (node (lf 10671497359) (lf 8855301943827497320592) (lf 6376087583) (lf 128653464518686)) (node (lf 828746454143238280) (lf 136902151184537) (lf 129207784521898) (lf 128655746220096)) (node (lf 10805829789) (lf 15503909063) (lf 4722911483303528562776) (lf 10805829789)) (node (lf 90068884532266470469812234) (lf 102158438020455122562727954) (lf 3318163) (lf 90068884532266470469812234)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 16443482325) (lf 128652524994576)) (node (lf 12013723795) (lf 12416622771) (lf 4353927054535982596166) (lf 16107462768)) (node (lf 102815008776339) (lf 68723839311901) (lf 4722875450107926020144) (lf 14362312790)) (node (lf 368681) (lf 15772377291) (lf 4722929499901061333052) (lf 368681))) (node (node (lf 756688309946753158) (lf 11879702699) (lf 14430027926) (lf 131951596797976)) (node (lf 30238650327047) (lf 531455546046595094) (lf 108807751456828358694338600) (lf 11677958190)) (node (lf 8117288054694580748428) (lf 1433759) (lf 134706483716307) (lf 136355146301546)) (node (lf 100616656707719) (lf 14027415751) (lf 8658067569) (lf 100616656707719))) (node (node (lf 95117487743115) (lf 35737416572945) (lf 120410617757850) (lf 133051376877596)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 4501501009324950700106) (lf 119859250413626)) (node (lf 720663361889681550) (lf 811075) (lf 136355885252788) (lf 720663361889681550)) (node (lf 11879653513) (lf 1974481) (lf 3326245) (lf 11879653513))) (node (node (lf 10671480967) (lf 32439284441139) (lf 1802400) (lf 10604216350)) (node (lf 32437673631771) (lf 67624059232283) (lf 132507057873101) (lf 12885917760)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 16712106216) (lf 88521223381137)) (node (lf 129204227498123) (lf 133605361361107) (lf 3244397) (lf 129204227498123)))) (node (node (node (lf 1105927) (lf 8707709976289488486540) (lf 1761367) (lf 9664692240)) (node (lf 14161436819) (lf 12685090997) (lf 128108608643271) (lf 1335420)) (node (lf 120409073901723) (lf 103916399599773) (lf 132506990739664) (lf 133055537627226)) (node (lf 1482915) (lf 1053962173263995018) (lf 1056891) (lf 1482915))) (node (node (lf 2885902347) (lf 11745452199) (lf 67626072694811) (lf 86871887822876)) (node (lf 118207768879251) (lf 12416639143) (lf 132506789404841) (lf 117659958689846)) (node (lf 52228882915351) (lf 576496490458316848) (lf 134156727894226) (lf 16107143280)) (node (lf 127005338427527) (lf 13960298694) (lf 8657969217) (lf 127005338427527))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 14832853197) (lf 95668115193886)) (node (lf 7896026205551489900678) (lf 94300641405253634983526424) (lf 130307900334283) (lf 131953878499386)) (node (lf 35736342749213) (lf 14228750536) (lf 8121147447) (lf 35736342749213)) (node (lf 15637749897) (lf 14027432081) (lf 3326251) (lf 15637749897))) (node (node (lf 88520417992841) (lf 92487031319405306755432466) (lf 1859683) (lf 12482723875)) (node (lf 50029859659795) (lf 549471593488007194) (lf 131957302051020) (lf 15704342595)) (node (lf 10805780625) (lf 15638012103) (lf 136905574121656) (lf 10805780625)) (node (lf 6862972516324592599178) (lf 120410953375891) (lf 83572547584016) (lf 6862972516324592599178)))) (node (node (node (lf 13355786375) (lf 61026184060943) (lf 4353854988144777773078) (lf 95667712540696)) (node (lf 117108525703317) (lf 16443220149) (lf 127558852821190) (lf 11677491246)) (node (lf 8043618172539944263826) (lf 1581239) (lf 1085497268139327664) (lf 15704342629)) (node (lf 98967590600866) (lf 14832738507) (lf 1007735) (lf 98967590600866))) (node (node (lf 10403045515) (lf 1450033) (lf 4501428942383386017818) (lf 102265050841116)) (node (lf 100615582834823) (lf 12282290327) (lf 136905372803241) (lf 128655075131446)) (node (lf 423355409148067854) (lf 12953559201) (lf 133605831098546) (lf 423355409148067854)) (node (lf 8486322021408760414342) (lf 13557612686) (lf 3293443) (lf 8486322021408760414342))) (node (node (lf 25840603750411) (lf 132504104607913) (lf 14832803997) (lf 10603749406)) (node (lf 101715631349911) (lf 136901614297241) (lf 129758144512202) (lf 12885450816)) (node (lf 18143888220177) (lf 13490512007) (lf 7986798679) (lf 18143888220177)) (node (lf 32438747488267) (lf 132505178546321) (lf 3211577) (lf 32438747488267))) (node (node (lf 3422740499) (lf 133603213631667) (lf 133606435250403) (lf 1335363)) (node (lf 87421711769747) (lf 102816351084699) (lf 7584211047) (lf 1015875)) (node (lf 319523) (lf 15638012041) (lf 8389615675) (lf 319523)) (node (lf 3288703019) (lf 981902380739747986) (lf 95667175669776) (lf 3288703019))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 14832804051) (lf 117657408552976)) (node (lf 12013707411) (lf 1482805) (lf 860261) (lf 15436374118)) (node (lf 102814874558603) (lf 68723570860061) (lf 1974385) (lf 131955757547606)) (node (lf 1400995) (lf 15772262603) (lf 8255266875) (lf 1400995))) (node (node (lf 13355901063) (lf 495422350444249102) (lf 118211594469526) (lf 119856968712216)) (node (lf 47830836387863) (lf 65424633258023) (lf 127008761233574) (lf 131953073193006)) (node (lf 121506840682651) (lf 1532063) (lf 4501537042520553046066) (lf 15436054630)) (node (lf 56628540203047) (lf 15906611405) (lf 909407) (lf 56628540203047))) (node (node (lf 13624500363) (lf 62126769446959) (lf 990912328639266970) (lf 126454307012636)) (node (lf 118208171532423) (lf 35737953558553) (lf 1925227) (lf 105565599039546)) (node (lf 10805829775) (lf 581699) (lf 134706483601589) (lf 10805829775)) (node (lf 11342766217) (lf 1712329) (lf 3227941) (lf 11342766217))) (node (node (lf 11745239183) (lf 8855301943827497287824) (lf 6376054815) (lf 131951999451166)) (node (lf 828750302635278472) (lf 136901614182553) (lf 1941613) (lf 131954281152576)) (node (lf 10805829785) (lf 14430036103) (lf 4722911483303528562744) (lf 10805829785)) (node (lf 129204361732267) (lf 120410953392339) (lf 3309923) (lf 129204361732267)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 14832803989) (lf 131951059927056)) (node (lf 14161207443) (lf 12685058227) (lf 4353927054535982596134) (lf 16241279011)) (node (lf 120407194820755) (lf 106115557187765) (lf 4722875450107657584688) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 14698504331) (lf 4722929499901061201980) (lf 10773348927599370633250))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 118211594469526) (lf 133051108442136)) (node (lf 47832447049751) (lf 531454995955236886) (lf 108807751488355205353373736) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 864793395251757214) (lf 134706483716275) (lf 15704490090)) (node (lf 127005875314855) (lf 14027415695) (lf 8658067521) (lf 127005875314855))) (node (node (lf 112709673787531) (lf 62126769446929) (lf 1810525) (lf 136349911810076)) (node (lf 7895918115861830975622) (lf 66524816023605) (lf 4501501009324950700074) (lf 12483076154)) (node (lf 1318945) (lf 1679561) (lf 8121147507) (lf 1318945)) (node (lf 15637815465) (lf 1712273) (lf 3309863) (lf 15637815465))) (node (node (lf 11745222791) (lf 32439284424723) (lf 14765654176) (lf 11678277678)) (node (lf 50029859676187) (lf 549472143847866410) (lf 132507057873069) (lf 14362001475)) (node (lf 10805813401) (lf 7047028807) (lf 136905574121656) (lf 10805813401)) (node (lf 129205167055019) (lf 120410819158163) (lf 3252619) (lf 129205167055019)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 52232775721031) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 12416622741) (lf 128108608643239) (lf 100067235512366)) (node (lf 120409073868947) (lf 864795044787683484) (lf 132506990739632) (lf 136354072559706)) (node (lf 1417385) (lf 7315497035) (lf 1056887) (lf 1417385))) (node (node (lf 9597722763) (lf 11745452175) (lf 4501428942933745877066) (lf 10940022812)) (node (lf 87421443301511) (lf 12416639127) (lf 136904835915977) (lf 119858981978166)) (node (lf 423355959239458838) (lf 576496490458316832) (lf 134156727894194) (lf 136355683172466)) (node (lf 127005875298439) (lf 114362766901390) (lf 3162371) (lf 127005875298439))) (node (node (lf 1171471) (lf 132503030849681) (lf 14832853149) (lf 100066161770526)) (node (lf 7896026205551422750854) (lf 136901614297269) (lf 130307900334251) (lf 133053390143546)) (node (lf 18144022437905) (lf 1630279) (lf 7986896999) (lf 18144022437905)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 3162419) (lf 8560118009301034123400))) (node (node (lf 97317584773263) (lf 133602945179827) (lf 63229100089443) (lf 12483584058)) (node (lf 32437673615371) (lf 12550824107) (lf 130307833036972) (lf 16107044931)) (node (lf 12953329817) (lf 13490512009) (lf 8389615731) (lf 12953329817)) (node (lf 8633859947400709554314) (lf 133605092909203) (lf 85771570872336) (lf 8633859947400709554314)))) (node (node (node (lf 10134610055) (lf 61026049777679) (lf 4353854988144777674774) (lf 100065759117336)) (node (lf 954862087519248530) (lf 16443154581) (lf 127558852821158) (lf 117659421818926)) (node (lf 8043618172539944263818) (lf 1581231) (lf 1990771) (lf 128658296356966)) (node (lf 1368103) (lf 15906480331) (lf 1007727) (lf 1368103))) (node (node (lf 11476787339) (lf 35737416622125) (lf 121510733439179) (lf 105563585773596)) (node (lf 118207768879239) (lf 828762948696850582) (lf 136904835670185) (lf 131953610063926)) (node (lf 88521357615247) (lf 12953526449) (lf 2007157) (lf 88521357615247)) (node (lf 1384489) (lf 1712209) (lf 3326211) (lf 1384489))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 14832738461) (lf 117658348077086)) (node (lf 101715631349897) (lf 136902151184565) (lf 129758144512170) (lf 117660629778496)) (node (lf 35736342732825) (lf 127008023060679) (lf 7986798647) (lf 35736342732825)) (node (lf 58827831894059) (lf 16174948497) (lf 3350935) (lf 58827831894059))) (node (node (lf 5570224147) (lf 133602945163411) (lf 128658297348258) (lf 14362001443)) (node (lf 87421711769739) (lf 846779546229620890) (lf 7584210991) (lf 119861129461846)) (node (lf 352291) (lf 1044949476249747592) (lf 8255332459) (lf 352291)) (node (lf 3020251149) (lf 1089988771796639890) (lf 100065222246416) (lf 3020251149))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 16443416787) (lf 119856431841296)) (node (lf 14161191059) (lf 3825639475) (lf 893029) (lf 15704809578)) (node (lf 120407060603019) (lf 68723839311925) (lf 4722875450107926216784) (lf 133055269191766)) (node (lf 1466531) (lf 13758980235) (lf 8255135803) (lf 1466531))) (node (node (lf 13356032135) (lf 495421800352890894) (lf 14430126230) (lf 126454038577176)) (node (lf 47832447000599) (lf 531455546046693414) (lf 1908841) (lf 133052584837166)) (node (lf 121508719763613) (lf 1499311) (lf 4501537042520552914994) (lf 131957099724906)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 576527830432464990) (lf 88859811084653856798556166))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 120960977617050) (lf 128653330300956)) (node (lf 118209782210711) (lf 66524816023607) (lf 61030211084363) (lf 12482797626)) (node (lf 87421577519247) (lf 614467) (lf 136905641074869) (lf 87421577519247)) (node (lf 15637749927) (lf 16174948553) (lf 3260709) (lf 15637749927))) (node (node (lf 10671480971) (lf 8855301943827363070096) (lf 14832771233) (lf 133051511095326)) (node (lf 828750302635262088) (lf 7084382990303170461848) (lf 68727060930667) (lf 133053792796736)) (node (lf 10805829777) (lf 15503777927) (lf 4722911483303528431672) (lf 10805829777)) (node (lf 102815948431499) (lf 133605092925651) (lf 3342691) (lf 102815948431499)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 16443416725) (lf 133050571571216)) (node (lf 12013756563) (lf 12148170901) (lf 4353927054535982366758) (lf 16241680498)) (node (lf 102815008776331) (lf 106115557187757) (lf 132507057856721) (lf 128657491050586)) (node (lf 1384611) (lf 15772246155) (lf 4722929499900524331068) (lf 1384611))) (node (node (lf 900812294652502150) (lf 11879702695) (lf 66526426882073) (lf 136349643374616)) (node (lf 87421443301523) (lf 12416639155) (lf 136905372803303) (lf 105565330604086)) (node (lf 8117414155484147122316) (lf 1581121) (lf 134706483585203) (lf 133057014022256)) (node (lf 127004935774343) (lf 14027382927) (lf 8658034801) (lf 127004935774343))) (node (node (lf 918820095555379338) (lf 132503030849709) (lf 68725718605853) (lf 10469998620)) (node (lf 7896026205551489900690) (lf 66524816023593) (lf 4501501009324950503466) (lf 126456320278586)) (node (lf 18144022470681) (lf 1745097) (lf 8121147495) (lf 18144022470681)) (node (lf 12416524425) (lf 16174948497) (lf 3244331) (lf 12416524425))) (node (node (lf 11745353871) (lf 63225878470707) (lf 1704096) (lf 12214255651)) (node (lf 50031738724379) (lf 549472143847866394) (lf 130307900154029) (lf 14630469699)) (node (lf 10805813393) (lf 7047094345) (lf 16712106168) (lf 10805813393)) (node (lf 129204361715851) (lf 133604958691475) (lf 3187075) (lf 129204361715851)))) (node (node (node (lf 9597689991) (lf 26941189349391) (lf 52232641470487) (lf 86871619387416)) (node (lf 86321931657363) (lf 16443187381) (lf 128108608413863) (lf 102266258800686)) (node (lf 120409073868939) (lf 864795044787617948) (lf 132506990543024) (lf 14630748250)) (node (lf 1482921) (lf 7315628109) (lf 1056879) (lf 1482921))) (node (node (lf 11476770955) (lf 11745419407) (lf 4501428942933745877018) (lf 95667980976156)) (node (lf 100615985504407) (lf 12282388647) (lf 136904835915945) (lf 12214640694)) (node (lf 423355959239458830) (lf 576496490458251296) (lf 134156727763122) (lf 16241361010)) (node (lf 6715398561535624495238) (lf 13960298638) (lf 3187075) (lf 6715398561535624495238))) (node (node (lf 17043571204103) (lf 132504104607917) (lf 121510733455517) (lf 102265185058846)) (node (lf 1253401) (lf 136902151184567) (lf 130307900137643) (lf 136351925076026)) (node (lf 35736342749209) (lf 14430052551) (lf 7986896983) (lf 35736342749209)) (node (lf 1400875) (lf 16174948553) (lf 3277107) (lf 1400875))) (node (node (lf 7674638247921714299016) (lf 133603213615283) (lf 106993846205060452603936802) (lf 12885426211)) (node (lf 50029859659787) (lf 12550824091) (lf 131957301805228) (lf 16241279043)) (node (lf 12953329809) (lf 15638077641) (lf 8389615723) (lf 12953329809)) (node (lf 8633913990596238000266) (lf 133605361344659) (lf 86871082516496) (lf 8633913990596238000266)))) (node (node (node (lf 11208351879) (lf 216198623455920142) (lf 4353854987594686316566) (lf 102264782405656)) (node (lf 1237015) (lf 1499191) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 8043618172539877081226) (lf 1581215) (lf 65428794531891) (lf 131956831289446)) (node (lf 30239724216359) (lf 14832771277) (lf 1007711) (lf 30239724216359))) (node (node (lf 13624270987) (lf 35737416622121) (lf 121510733439131) (lf 10469531676)) (node (lf 118209782161559) (lf 1515577) (lf 1080992019110232232) (lf 133053121708086)) (node (lf 10805829787) (lf 12953526433) (lf 68727597867123) (lf 10805829787)) (node (lf 3825606697) (lf 1712333) (lf 3350935) (lf 3825606697))) (node (node (lf 9731956875) (lf 132504104607889) (lf 995415378645057692) (lf 119857371365406)) (node (lf 720660063086346376) (lf 136901614280857) (lf 1062978719843958954) (lf 119859653066816)) (node (lf 35736342732817) (lf 118210990497927) (lf 7986667575) (lf 35736342732817)) (node (lf 58827831861259) (lf 1728595) (lf 3342667) (lf 58827831861259))) (node (node (lf 3422773267) (lf 133603213598867) (lf 133056343859362) (lf 14362632278)) (node (lf 120407194837147) (lf 1548349) (lf 7449960551) (lf 14362124374)) (node (lf 417827) (lf 1663051) (lf 8255332443) (lf 417827)) (node (lf 7315267629) (lf 1089990970819895442) (lf 102264245534736) (lf 7315267629))))) (node (node (node (node (lf 1335431) (lf 12685025453) (lf 14295916693) (lf 126453501706256)) (node (lf 10403111059) (lf 4094074931) (lf 1892455) (lf 16107044899)) (node (lf 120409073885339) (lf 68723839311917) (lf 4722875450107926216752) (lf 136353804124246)) (node (lf 1859747) (lf 129207314784459) (lf 4722929499901061333084) (lf 1859747))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 118211594469526) (lf 128653061865496)) (node (lf 30238650327059) (lf 531455546046693398) (lf 66528037642343) (lf 136351119769646)) (node (lf 121508719730837) (lf 1499295) (lf 4501537041969656250418) (lf 133056611369066)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 8658067577) (lf 127005338443943))) (node (node (lf 42333143965709) (lf 35737416605713) (lf 120960977551514) (lf 131951865233436)) (node (lf 118209782145159) (lf 66524279136297) (lf 59930564976683) (lf 117660227125306)) (node (lf 10671579287) (lf 680003) (lf 134706416484532) (lf 10671579287)) (node (lf 12416589993) (lf 14027399313) (lf 3309861) (lf 12416589993))) (node (node (lf 11745222795) (lf 1466419) (lf 1802448) (lf 136350046027806)) (node (lf 1269787) (lf 1531963) (lf 110016382146554406048989228) (lf 136352327729216)) (node (lf 12953329823) (lf 127008023044231) (lf 136905641238713) (lf 12953329823)) (node (lf 129205167038635) (lf 118211795902611) (lf 3342697) (lf 129205167038635)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 1098999269653364884) (lf 136349106503696)) (node (lf 14161240211) (lf 16443154611) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 120407194820747) (lf 103916399665309) (lf 132507057660081) (lf 131956025983066)) (node (lf 1417379) (lf 129207314768011) (lf 4612235521360850026556) (lf 1417379))) (node (node (lf 2885787659) (lf 11879702671) (lf 1794139) (lf 10201563160)) (node (lf 100615582834835) (lf 101717107957911) (lf 132506789404873) (lf 12214362166)) (node (lf 1302559) (lf 35738222010417) (lf 133605898215603) (lf 136355548954736)) (node (lf 127005875364007) (lf 13624729743) (lf 8658034753) (lf 127005875364007))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 14832853205) (lf 10940039198)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 4501501008774590709802) (lf 128655343566906)) (node (lf 18144022470673) (lf 1745101) (lf 8121147479) (lf 18144022470673)) (node (lf 15637881001) (lf 16174948557) (lf 3309867) (lf 15637881001))) (node (node (lf 6420178585566483398790) (lf 92487031301390908245950482) (lf 14765654176) (lf 12215148598)) (node (lf 32437673615379) (lf 549472143847800858) (lf 132507057627309) (lf 15435874371)) (node (lf 12953329821) (lf 14027399367) (lf 16712007864) (lf 12953329821)) (node (lf 129205167022219) (lf 133605361377491) (lf 3219847) (lf 129205167022219)))) (node (node (node (lf 11208302727) (lf 61026184060967) (lf 65426781003799) (lf 10939990040)) (node (lf 117108257235091) (lf 12685058197) (lf 127008828350631) (lf 105564793733166)) (node (lf 6862900449933387776138) (lf 1581243) (lf 132506722107568) (lf 15435874405)) (node (lf 1482925) (lf 14027432139) (lf 1056863) (lf 1482925))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 4501428942933745811482) (lf 100066027552796)) (node (lf 118208171548823) (lf 12282388631) (lf 136905372803273) (lf 126456051843126)) (node (lf 423355959239426062) (lf 576496490189815840) (lf 1099011914909499570) (lf 16644014200)) (node (lf 8486285992611741450374) (lf 13960265870) (lf 3285391) (lf 8486285992611741450374))) (node (node (lf 25840603766799) (lf 132503030833297) (lf 121510733389981) (lf 105563719991326)) (node (lf 88520954929301) (lf 136901614297257) (lf 129207851638955) (lf 12483264570)) (node (lf 35736342749201) (lf 15503794375) (lf 7986896951) (lf 35736342749201)) (node (lf 32438747504683) (lf 14027399313) (lf 3309875) (lf 32438747504683))) (node (node (lf 1204243) (lf 133602810945683) (lf 106994141370980030466244642) (lf 12886237248)) (node (lf 50031738740763) (lf 12550758555) (lf 7584211051) (lf 16643981379)) (node (lf 7084274890716363292816) (lf 14027399305) (lf 8389615707) (lf 7084274890716363292816)) (node (lf 8633913991695749628042) (lf 1089990970954121427) (lf 10939924496) (lf 8633913991695749628042)))) (node (node (node (lf 13355835527) (lf 495422350444281894) (lf 118211661586583) (lf 105563317338136)) (node (lf 17044108140551) (lf 31339772698647) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 1286173) (lf 1532087) (lf 65428660052019) (lf 133056342933606)) (node (lf 56628540153895) (lf 15906513101) (lf 974959) (lf 56628540153895))) (node (node (lf 11476885643) (lf 26941189333009) (lf 120410684874907) (lf 117658213859356)) (node (lf 118208171532435) (lf 35737953558581) (lf 1117020816129196200) (lf 136351656640566)) (node (lf 88521357582479) (lf 12953460897) (lf 136905641320661) (lf 88521357582479)) (node (lf 11879653543) (lf 16174948557) (lf 3178789) (lf 11879653543))) (node (node (lf 9731956871) (lf 7084346957107568115856) (lf 6376087639) (lf 126454441230366)) (node (lf 828750302635278484) (lf 136902151184553) (lf 129758144315562) (lf 126456722931776)) (node (lf 35736342700049) (lf 127007083520135) (lf 2039929) (lf 35736342700049)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3342675) (lf 90068884478223274941366282))) (node (node (lf 5570256915) (lf 6863008549520194945170) (lf 133056612294818) (lf 14631067738)) (node (lf 102814874558611) (lf 35738222026781) (lf 7449960495) (lf 126458199326806)) (node (lf 811043) (lf 12175328511995280900106) (lf 8255332411) (lf 811043)) (node (lf 11879686315) (lf 1089990970954113170) (lf 105562780467216) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5a39cc3ef0841 0x17fa39dc2450496 0x1cee39d85f90486 0x1cf61dc836f0769) (w 0x142a39fc54d0911 0x13ec34f47418e76 0x140435147438e3a 0x8823a1c74309f2)) (q (w 0x90419b474580ae 0x1d260d1848e8e8f 0x1ba3a5c0f70265 0xf041da474d8076) (w 0x1d4612583368e9f 0x12623a9c2c50ac5 0xb3c19b475588f2 0x1c2c07b86cc8eaf))) (q (q (w 0x1d6e2c285a48eb3 0x16923aec27b001d 0xb14152475f89f2 0x1d8e1c484408ec3) (w 0xeda3b2c1c50981 0xe1400747678036 0x1da61aa836306a2 0xf061e083c706a1)) (q (w 0x142a3b5c1a3043d 0x90c19b476d8776 0x1dc617f86468edf 0x7ae32881eb0ca9) (w 0x1dce2c085830d91 0x1dd62a6854f0dfd 0x1dde27b84fd0e39 0x1dd439085590e0d)))) (q (q (q (w 0x1de607b81348eeb 0x1dee353854f0d35 0x1df62a7855d0d7d 0x1df438385510d61) (w 0x15342a886b68efb 0x1afc2ad87208eff 0x129c3a0477f8efe 0x1e060ed82208e83)) (q (w 0x3a3c1c6510caa 0xeda3c2c18504fa 0x17b42e947878796 0x62c13785bf0ba7) (w 0x1e26180833084df 0x10a23c5c2950a91 0xefc1a8478d86de 0x28409b478f86de))) (q (q (w 0x1e4e144827e8f23 0x11b23cac3010665 0xc6c32847978792 0x19f40074799863a) (w 0x1e761ea846c8f37 0x3a3cfc45f0cb9 0x1b5a3d0c101020a 0x3a3d1c6c90aee)) (q (w 0x117c384467f8cfe 0x1a4400747a58e2a 0x1ea633b800e8f4f 0xd42339c673001d) (w 0xd841d847ab8786 0x1eae22887aa8f5b 0x4623d7c2bd0551 0xd4208cc11b0012))))) (q (q (q (q (w 0x118c384411b877a 0x118c36d47b18cd2 0x43c00747b38cae 0x153c39b47b58216) (w 0x157435647b78e12 0x157432d47b98db6 0x19bc00747bb8ca6 0x1ac416287068cdf)) (q (w 0x157436047bd8db6 0x1f062b9858a8f7f 0x171413885b70ba9 0x171633e81988b6f) (w 0x1b522eac6910331 0x199a33ec6c70a9e 0x199a348c65b0a9e 0x17223e1c6530aa2))) (q (q (w 0x111a2dec18b0b7a 0xfc421245c98716 0x1f1e03287a88f8b 0x1f26373854b0dc9) (w 0x1f2e35685510dcd 0x1f3636d85550dc9 0x136a3e7c08d001d 0x169c33447d188f2)) (q (w 0x16ac2d386e68fa7 0x1f5e1e784668fab 0x1bfa3ecc355076d 0x3823edc703095a) (w 0x16a431447dd8162 0x49c04d47df8c5e 0x1942093c2970816 0x118c34d4297826e)))) (q (q (q (w 0xf403747e18ca2 0xd423f1c3b70762 0x1f9623583b10732 0x1dcc36785850e19) (w 0x1f961de87e48ee7 0x1bea3cfc79f0cb5 0x1e7e3cf846308c2 0x19823f3c38b0881)) (q (w 0x12823f4c66309ee 0xbfc32647eb835e 0x15cc2d247ed8602 0x192417f86d28fdf) (w 0x18d418486a88fe3 0x1914184872a8fe7 0x199c23087128feb 0x199c23187068fef))) (q (q (w 0x1fee335800e8ff3 0x1ff633284730cc1 0x10923c7c78f0a2d 0x6040db47ff87ce) (w 0x6fc0e28516836f 0x144c1ba84be9003 0x13e439248038a2a 0x154c382480589fa)) (q (w 0x3a432148078ab2 0x1a8a404c6cd0cbe 0x1a82405c72509fe 0x202e40584fb09ee) (w 0x2036100820d09bd 0xeda407c39f09e9 0xc24199481186ca 0xc0c0ed82ee9027)))))) (q (q (q (q (q (w 0x205e2cb8746902b 0x9b417648198296 0x207627284ca9037 0x139440fc4a70a09) (w 0x208e0e3825e9043 0x209635981a30e15 0x148a413c4e50b0d 0x8e4110482984da)) (q (w 0x20b6181858c9057 0x42df85ed0b65 0x12942b145ed8316 0x20c629e8666905f) (w 0xa9a419c59d0a45 0x10562ce8525082a 0x20d639482c50dc1 0x882418c8310cd1))) (q (q (w 0xc0c3e048378482 0x16d42d980009073 0x16d61b783688b67 0xeda41dc4e50b19) (w 0x14ec2c4483d8046 0x210613682ea907f 0xed2421c2c90551 0xbba2dac3b90b6a)) (q (w 0x52c199484583aa 0x21263de8332908f 0x212e16185970f29 0xcda426c19b0551) (w 0xb14316484f8472 0x11cc26748518586 0x1a4c162869690a7 0x1596164856490ab)))) (q (q (q (w 0x89242bc3c506a1 0x112c2c348598346 0x11f60c3847c90b7 0x217601f804109c1) (w 0x163242fc3890771 0xf4270486189c6 0x14f420a48638076 0x21961628336882b)) (q (w 0xcca433c2450a15 0x21ae2cb886985fe 0x195a436c26d0549 0x14c110486f858a) (w 0x21ce136852690e3 0x21d608983f10891 0xa9a43bc1a30445 0x21ee16488798142))) (q (q (w 0xa9a43ec0b10845 0x44c222487f84da 0x220e2d1848e9103 0xfea442c3e90881) (w 0xf141db4887880a 0x222e17e83349113 0x1e963d2810b0f4d 0x11b43d5c44f0f55)) (q (w 0xf24233488d88d2 0x1a403687fa911f 0x224e1c484489123 0x74a44ac5970ea1) (w 0x182a0e9c37306e2 0x90c44bc6a30482 0x1cec44b48998426 0x23c08787a8912f))))) (q (q (q (q (w 0x15a244dc441088e 0x1d0428586e7094a 0x227e39d8508913b 0x1b9a450c14308d9) (w 0xc0c37448a38592 0xd5c1db48a585de 0x22a61aa8428914f 0x100c23383a90851)) (q (w 0x22ae454842506a2 0x1422456c3ef0891 0xd841dc48af89ca 0x46e1e1811a9163) (w 0xed2459c451088d 0xd541a848b58072 0x22e62288350916f 0x110245dc44f0881))) (q (q (w 0x30421248bd88a2 0x2306181863a917f 0xed2461c4a70ac5 0xd541d848c580da) (w 0x1f1a464c11b118f 0x21c21247c780d2 0x233622784669197 0x46c1db48cf86a2)) (q (w 0x9960cb826491a3 0x1b8c39d88af0dd1 0x165c1db83bb0792 0x2292469c6e10b46) (w 0x72c25f48a58b3a 0x133246ac5110a2a 0x4f423448d789c6 0x1b0c07388a491b3)))) (q (q (q (w 0x109436d48db8c76 0x117c45586da91bb 0x237e1c183890dba 0x238619488ab0f65) (w 0x23841c083290231 0x1b8446d81db0d2e 0x10aa08cc6c311be 0x1e843d988db86c6)) (q (w 0x3f633b843f01fa 0xe5c32b816108d5 0x1b741c884610732 0x3f646f804101fa) (w 0x44c3d988db0f51 0x237e020843f0222 0x1b7423083230cad 0x3f607e811911be))) (q (q (w 0xf8c1f887690851 0x210a08cc4250cee 0x210e05287698b42 0x210c37387af0add) (w 0xd5c1b886df0346 0x113c2328351076e 0x234a3d7c0a50b42 0xca40b283890752)) (q (w 0x3f408c87b30292 0x1ab430f87af08ce 0xca419381630d2e 0x46436d87b30292) (w 0x229208cc0fd0702 0xe0c07686e103b6 0x22ac36186970c76 0x524191832902c2))))))) (q (q (q (q (q (q (w 0x117c23086db0cae 0x3f607e81190dba 0xd2c1a781430fc9 0x3f42308657075e) (w 0x1b7422f86db1156 0x1ecc1d588a08233 0xebc08c843b0846 0x3f41d5846701fa)) (q (w 0x4661cc844481fb 0x108a3d7c4e30b0d 0xfac3e347e58876 0x210e1d883b90236) (w 0x3f421487b30882 0x234e08d83b0914b 0x1b6c1dc87c707ce 0x118432b80fd08be))) (q (q (w 0x1b6c21588a50dba 0x229645286dd08be 0x1e3446fc40306a1 0x1b7422788d291c3) (w 0x229421486db08be 0xa542a348a581fa 0x1eca471c5690ade 0x23c21248e59152)) (q (w 0xe43da87a90f66 0x3f433b83b5003e 0x22e2473c6dd114a 0x23a623388b9889e) (w 0x2394475c8a10769 0x3f4227845106a2 0x1b7447384470dba 0x23ac32b48e581fa)))) (q (q (q (w 0x239607e88e508c2 0x986131819304c1 0x1cec2d185971139 0x109436f84050652) (w 0x229408d83bb06c2 0x23941e486e30796 0x1b7446c844684c7 0x3f413186db08be)) (q (w 0x46c1f1842481fb 0x195c3d984610dba 0x237207ec8e501fa 0x100c22786dd08be) (w 0xdbc07e839d06a2 0x122a07ec8a511ca 0x10ec46442638346 0x113c1a883550842))) (q (q (w 0x9b4292489d88a2 0x3f40a0846c914b 0x1ea401184209193 0xea421048d9810e) (w 0x3f446c844491bb 0x227422248d9913a 0x2394020844091cb 0xeca46cc89d11b2)) (q (w 0x239602080390236 0x1722473c14108d1 0x3f420f889d11ca 0x234244ec8d907c6) (w 0xf8c44e87a90036 0x3f446c841f0116 0x11844648656913b 0x15ba464c89d0dba))))) (q (q (q (q (w 0xaa424682bd094a 0x141a468c5a30b42 0x68c3b448d9894e 0x239614482e48ed3) (w 0x15a42b681cf0979 0x108420188e691d7 0x46c07e84610cae 0x232644e86dd1192)) (q (w 0x68c07e809d11a1 0x118432b83290d2e 0x1da4194869691a3 0x3f404e88d10dce) (w 0x1b7c30f84610cae 0x1ab4464835306c2 0x118432b80c5016e 0x1da607e889d0dba))) (q (q (w 0x3f43b481470f65 0x16742cb858c828f 0x1ecc0a080fc913b 0x113c08d846d0ed2) (w 0x117c36e8147088a 0x239a0a3c7690db6 0x117c36e81470876 0x3f43b487b30db6)) (q (w 0x11040118842828f 0x117c0a386dd1136 0x3f43b487b30db6 0x22c3e383b49087) (w 0x210c227811b01fa 0x1b6c3d9845f0dba 0xeca44dc1470ed2 0x1ed63da81450046)))) (q (q (q (w 0x46c3da889b0891 0x3f433b8843089e 0x1b6c22f86dd0f66 0x126a07ec1470ed2) (w 0x168c3c04147836a 0x1384102880e8cef 0xf241d8476989b2 0x185e30b800e8f67)) (q (w 0x9ae134826b0bd9 0x3a2f6c2990a91 0xdd41a8418d831a 0x11b41ce84688f6b) (w 0x210e1228222901f 0x226e363845f0d91 0x1a72464c597066d 0x188a468c69b08be))) (q (q (w 0x1862476c62108be 0x1892477c6930586 0x11342c648f18346 0x1c0c22f870e91e7) (w 0x52402083b891eb 0xfbc21248f780ca 0x23ee204853091f3 0xcd247ec3e9088a)) (q (w 0xe241d848ff85fe 0x15a40e7856c9203 0x241642a82a69207 0x241e34980570bf5) (w 0x11222dbc5b70315 0x28c09941198232 0x9e429c490988c6 0x125e24b847c9217)))))) (q (q (q (q (q (w 0x10d2486c30105d9 0xdbc250490f87be 0x11e4298491186ea 0x245607489089227) (w 0xcca409c5ab1025 0xe8c27949178b5e 0x13dc27284c89233 0xdcc016491b8aea)) (q (w 0x145a00cc1cd0032 0x3dc21b491d895a 0x215e1e78856923f 0x145c28882091231) (w 0x248e07481329243 0x24962b382b10935 0x249e2f8814f0c25 0x22d2494c3610855))) (q (q (w 0x73401548b58082 0x16ec2ed85dc9257 0x1692496c00106fe 0x1d0c34f892f8a9a) (w 0x66427584c09263 0x662499c5430a7e 0x23ac144893589d6 0x1aa249bc56d1206)) (q (w 0x2ac20d49398b4e 0x24f605581329277 0x6ac49fc4b10935 0xbf409686349283) (w 0x250e2c38589089a 0x24fa4a2c5790b49 0x24fe0cc84f5035a 0x12644a3c0250935)))) (q (q (q (w 0x150c49f81931266 0x25261a784790a62 0x4ca4a5c2b70849 0x1a5407b84690296) (w 0x3143288461063e 0x25362048425013a 0x1d0c4a7c4a70e7d 0x252c29a49518d46)) (q (w 0x24d4475494d929a 0x15b249ac2751206 0x22449a89538f26 0x24d629f8535084a) (w 0x81427084710e7d 0x1a8c3a184f5094e 0x10242108353111e 0x1a7a39fc69f069e))) (q (q (w 0x5cc482495592a2 0x3244aa83c908da 0x27434f86930ab6 0xed41e48950920b) (w 0xd4c007890500ca 0x99c21284210112 0x1cfc298853508e2 0x19ac4a689350d4e)) (q (w 0x15a239fc69d0d3e 0x1ecc47549058a1a 0x207a49ac3690a7e 0x1a524a6c6a30e86) (w 0x25324a8c6970602 0xeec49a86a70f66 0x138c39f83690762 0x15dc2d2473f8d3e))))) (q (q (q (q (w 0x25360f78784926b 0x15e44aac30305d9 0x23400781150d2a 0x1e8431a80e704ce) (w 0x102435485350cd6 0x1cfe39f84490882 0x2243d0c38d001d 0xc8c3284957884a)) (q (w 0x256e3a185a492b3 0x1aa42bb895d911e 0x250e2bb894292bf 0x1a744afc8d112bd) (w 0x14fc353854d0812 0x258634f84d10a62 0x25841c787cf0889 0x14c429c840912ae))) (q (q (w 0x1cfe39f84d10cd6 0x1f3e18180ed05d9 0x258621080230849 0x1a7c34d85590b49) (w 0x258434e857711a2 0x3dc48649638e7e 0xed400f83b092cb 0xd8c00d83b892cf)) (q (w 0xc8c4a8496991b6 0x259a4a8c6510f32 0x258c3a1896b8792 0x257a4b1c6a90e7e) (w 0x14fc20489610eea 0x1a744b184d10a62 0xa242b6473f8e7e 0xe2445d873e92bf)))) (q (q (q (w 0x10b42b2473f8e7e 0x258e1dd85048acb 0x1d7217cc2f903e1 0x138424d81b5071a) (w 0x11e40c982051266 0x1d7444784f48ebb 0x10243358949069e 0x1cfc23c85310a72)) (q (w 0x14d423c89368e7f 0x24e4353853f0a62 0x161a39fc66b0e7e 0x16a42d2475d8a76) (w 0xec44b383689267 0x25262528504926f 0x25b6475892f0d4d 0x25be1d1839f08cd))) (q (q (w 0x1cfe39f897186a2 0x10d217cc03f05f1 0x1014475497381ee 0x25de1f2897092eb) (w 0x25bc4bac97506a1 0x241423349798e7e 0x13a41a884050806 0x119a482c73f12f2)) (q (w 0x1cfc4b783510806 0x1a8c3a184a712c6 0x2414353893909c6 0x100c44749058d3e) (w 0x24144bcc4e906a2 0xab42b649058e7e 0x126c0e0856e92f7 0x13b40cc497d896a)))))))) (q (q (q (q (q (q (q (w 0x25fe202854106a2 0x260623c897d0ada 0x13b400481f109c1 0x260e1a883f90736) (w 0x261625a81ab0935 0x261e2a082730a65 0x13b427082f9088d 0xfa41a8839b0746)) (q (w 0x14c14b42f988f2 0x19440a583b50156 0xe7c191869308d6 0x260c4c2839b0746) (w 0x19ac202897f06a2 0x117c217890508f2 0x25fe39f89770d36 0xdf431a844d0865))) (q (q (w 0xab417284e102d6 0x26040cb8205067a 0x100c27a846912fa 0x14cc04883f9069e) (w 0x10bc22f857712fe 0x19ac354847907ba 0x1cfc4bb869b120a 0xfc17b81f092ff)) (q (w 0xe8c27684e1088e 0x1a741f483510736 0x11e439f866b12fe 0x252424c497f920a) (w 0x126c01287a09303 0x81426084e10932 0xd9425147a18326 0x12643b284a29307)))) (q (q (q (w 0x14cc29d89428ecb 0x23c04880850d52 0xd441fc83a3074a 0x241423c873f09c6) (w 0x3dc1774943885e 0x250c4bb873e9313 0xfb43d084f49287 0x1cfc3358943069e)) (q (w 0x1e864bf890508f2 0x65400784c1128d 0x13842238549007e 0xbe41cd83a30a66) (w 0x1a741f483f506a2 0x19ac4bf87650f42 0xbe648284790e7e 0xeda3d0c4ad0ad1))) (q (q (w 0xd942518943803a 0x1cfc4bc82f8928f 0xd44202856885f3 0x16a435184e9095a) (w 0xbe449c86a70d52 0x119a17cc73f120a 0x118409b473f92c6 0x11440a586510d3a)) (q (w 0x119c23680530286 0x27408d8383076a 0xbc2482c351084a 0x284099496381ee) (w 0x25fe2d486a892f3 0x46c4c5c383126d 0xe1c45e498d86a2 0x2416482898c917b))))) (q (q (q (q (w 0x14c429c828f0a91 0x26460b3880e931f 0x129c2a685ad0ac1 0x257e4af85348ac3) (w 0x19424c9c1ff0a29 0x254c2c280c512c6 0x137c0f781d50d2a 0x25840448957001e)) (q (w 0x255e133866b084a 0xcec0a583370d2d 0xf2428a846d0472 0x2ac153433b857a) (w 0x16ac34b879912c7 0xab435486930676 0x1564475856d057a 0x1a7c17c89570d36))) (q (q (w 0x241429f853504ce 0x255e08a84488677 0xbcc046897b12a5 0x1a524a9c4df0892) (w 0xcf4234495992b2 0xe244a949958ada 0xbe419d869d0cd6 0xcee482853f0a6a)) (q (w 0x10da48fc585123d 0x1a724a9c58501da 0x223c49885770ec6 0x1aa4204833b0d4e) (w 0x118434e4997920a 0x239c1d486510882 0x2666212842108ce 0x26664cc876311a1)))) (q (q (q (w 0x265e4828409132e 0x24d43a183c911a9 0x3ac07689589337 0x1a9c2a6899a92b3) (w 0x1aa417c833b0d3e 0xc9c0cb827e9337 0xfc046811703e2 0x115426f844905e6)) (q (w 0x1a744cec7630712 0x241417c866b1336 0x21aa4cdc9970a6a 0x116430c863502b6) (w 0x266405b869510aa 0x109419183270d2e 0x234423086510f32 0x14d44cd899d0d3a))) (q (q (w 0x241417c866b132e 0x1a9c49c833b0d4e 0x113c3b1433b8676 0x64c260814690ab) (w 0x1e1400781f104f6 0x14c429f876506ca 0x1a5a0a3c0430a72 0x51a482c579121a)) (q (w 0x14c43358409111e 0x19ae1cb8466828f 0x26661a889978732 0x1f4423c84d9028e) (w 0x10820a3c2f90676 0x12b4288433b86c2 0x267616789169337 0x15b24cfc2c3066d)))))) (q (q (q (q (q (w 0x256431a49a185aa 0xf2c3a049a3886a 0x15644ae47418776 0x100c468869f0d36) (w 0x1aa434e857706a2 0x61c23d495d828e 0xa060c2828088f7 0x11fa0dac1810369)) (q (w 0x60c0f8447f830e 0x7d60c181f483e3 0x6e20f9c18303e5 0x61413f41b98302) (w 0x7de0c181f684ff 0x225a3c9c1850f25 0x1944484897865a 0x77e0bd81de9123))) (q (q (w 0x7821bfc34506fd 0x120c25441e182f6 0x12ae24184aa8953 0x139a138c17d04e1) (w 0xd1c1f044e7890a 0x5e60bc81a487c3 0x11da0d2c17f08e9 0x2c43ff447582fe)) (q (w 0x1d2e230874a88ef 0x9ba3d2c7a50f61 0x153c20a426f82fa 0x20ce2ab8832882b) (w 0x2052441c55b1105 0xd1449648158af2 0x26962bb8432925b 0x1412486c5791219)))) (q (q (q (w 0x157449d49a789f2 0x26a62d587ee9277 0xa5a4d5c55d0b49 0x1c49f49ad8fc2) (w 0x26be0a9874a927f 0x22dcc5b90001 0x16fc0c540018b76 0x16fe2e0818a8b77)) (q (w 0x62a2e0c5c30315 0x17bc2df418b8b8e 0x17062f585c08b7f 0x17422dcc5e10b71) (w 0x176c00045c38bb6 0x6060c0800e8003 0x3a0c8c191001d 0x60c0074187830e))) (q (q (w 0x6160c2800e8307 0x3a0c7c18f001d 0x193c00745c78cf2 0x176e341800e8ba3) (w 0x3a2f0c68d001d 0x18cc00745eb8d12 0x18ce347800e8bdf 0x3a327c685001d)) (q (w 0x1c0cc400f8bee 0x2e0058198800f 0x692006c00d0331 0xd2423a41998692) (w 0x6662408198834b 0x1e220d2c4810349 0x15443b044758b56 0x17de1f188ba8903))))) (q (q (q (q (w 0x247a33cc4631279 0x53448a468388c2 0x1a26231893a8d0b 0x25742d4888f0d45) (w 0x1aa41f283e90806 0x1362346c14706a2 0x2632347c529132e 0x10d23b0c68d069e)) (q (w 0x116c4d1478992b2 0x25b245dc5770896 0x1a7c45d8467079e 0x1a341ee86a90aee) (w 0xbe4347491f828e 0x1fea347c1470d1a 0x137c4b383b50076 0x24ee3a183cf0706))) (q (q (w 0xfcc49d868f123d 0x1a3e17c868d028e 0xe0c48fc8910769 0x1a3c2308651077a) (w 0x1a3e346814707e6 0x1aa419f85ab0d2d 0x1a8c1e7851508da 0xbe43b0868f12fe)) (q (w 0x2632347c69d0d1a 0xd3c0a3868f07de 0xbcc3c9468d8d1a 0x1d94251856d0366) (w 0x60c299888f06ca 0xd4420183ed080a 0x6cc13f468f8086 0x1f444cb868e8ec3)))) (q (q (q (w 0xbe423c84d9028e 0x13f42d241478d1a 0x51c35085810d1b 0xf9434d85590d1f) (w 0x145a49dc69f06a2 0x13cc1048193097e 0x1e4a49ec8d5097f 0x11ec298495d855e)) (q (w 0x1a8a4d1c14712db 0x169c1dd888f1042 0x102435486a708ce 0x1a7c27e89a30a7e) (w 0x20860a386a106a2 0x24e435383c912e9 0x100c34e84671276 0xd4441083e511a2))) (q (q (w 0x24c409e87e09043 0x169c4b0888f08d2 0x1aa435381850aea 0x234220853f0716) (w 0x23f422785390a62 0x11ec1a8882107d2 0x6da410c1470d42 0x1c0c24931802e)) (q (w 0x3dc484493b8016 0x58430c865112eb 0x1a3a4d8c14b02d6 0xe641da468f8a9a) (w 0x19441de889108ce 0x1a3e048868f08c2 0x14ca4d9c5810b49 0x20840a3847b0d1e))))))) (q (q (q (q (q (q (w 0x1a9c4d1869f0d3a 0xf3c45d84668d1f 0x118448f86509177 0xf7429980911176) (w 0x1aa41e784670732 0x51c410847b11d6 0x1a3e34e868f1346 0x1a4a45dc3a30a29)) (q (w 0xb54328861910f2 0x16ac34b899102e6 0x203c2c982670d52 0x24e4353856d057a) (w 0x1a3c0a3847b0a66 0x24429942d59042 0xc5c34a468f87f2 0x162c18483030d2e))) (q (q (w 0x1604225845b0c6a 0x1aa429d86a10d3a 0x247e410814705aa 0x247c4c8c3bd08cd) (w 0xc0419a491f9042 0x26d607b82ec9347 0x163a49cc9390d4d 0x16041778437098e)) (q (w 0x116c31a80ed0606 0x165c29d86a10896 0xc5c23386950d52 0x16ac3518697079e) (w 0x20840a386a90b52 0x175e2dc85d6898f 0x1a7416a84c7123d 0x1144335844085ab)))) (q (q (q (w 0x247e2288990898f 0xb524c8c381126d 0x1a8a16ac821123e 0x247e1e7882192fe) (w 0x3ac33c49b788ce 0x23ee20188fa9373 0x26ee29984050a71 0x15743bd897b0d25)) (q (w 0x202c2d249bd8822 0x1a842c083c9137f 0x270e09a86509383 0xec44e2c03d0721) (w 0x248424889c7876e 0x26f44e085a51016 0x2706350869d0b02 0x27044e4c33b0d35))) (q (q (w 0xcec46849c18a6a 0x102447d89c11397 0x16924e0c44f0806 0x239c06449bd937a) (w 0x10944b080d7056e 0x1a6a06bc08308d2 0x1dec2d249bd937a 0x35c40589bc939b)) (q (w 0x160429a840f111e 0x13ca06bc1470d42 0x103e28885170412 0x51c1a889c101ad) (w 0x246c35140d785aa 0x5bc48249bd8d42 0xf24235813d022e 0x1aa434a80e7137a))))) (q (q (q (q (w 0x1f9c1be82f5011a 0x35c34e8441088a 0xd444e0853504ce 0x35e16a8471028e) (w 0x202c2ba833b1399 0x241629f888f0d52 0xd444e086a101ae 0x14c206bc14705aa)) (q (w 0x270435080d7120a 0x35e0a382d506a2 0x241640589b30d41 0x24143bd89490ad1) (w 0x1a8c40586a909ca 0x1a7420286a1111e 0x119c1dd83e507d2 0xb541a889c101ae))) (q (q (w 0x11344d240d7828e 0x1f8409e8444920b 0x23424a4c33b11a2 0x11a24d2c3e907ca) (w 0x270406b89a51292 0x35e1a882d5028e 0x227e1dd83cb113d 0x23ca4a4c7f30669)) (q (w 0x14fc3d048f38606 0x26f61f2833a934b 0x14c0a189591385 0xe6422d83b50c6a) (w 0xef440784670296 0x186439d87569383 0x27064e080d69387 0x7ca4e6c16d08d5)))) (q (q (q (w 0xc2419a49cf8076 0x274e477833693a3 0x274c18f89b10d29 0x27560a781329363) (w 0x16924ebc84f0a29 0x1c3fd49d98aa2 0x24224edc00b001a 0x55448449dd81d6)) (q (w 0x2786256892093bf 0x16924f1c0ab026d 0xbf448b49e58b06 0xc04083869493cf) (w 0x27a640983330c6a 0x16942ae83190d25 0x1a842ba83cf1016 0x14c1c083b493d7))) (q (q (w 0x194430c80a3026e 0x11ac0a5816702e6 0x22ba4f5c45113d6 0xf3c351880b112e) (w 0x1aa435083bb07a2 0x11444f5869708ce 0xe5c22043cf8d52 0x11441e8c46707de)) (q (w 0x27ac1e7869a93d7 0x35c0a389c10d3a 0x2fc1f9842a879f 0xef41b083b71122) (w 0x1a7446884610ca2 0x11041fa88909383 0xf443f08381076a 0xf3c4e08451077a)))))) (q (q (q (q (q (w 0x208406bc2d501ae 0xf3c4d28938879f 0xf3e16a80d706a2 0x1a8c2d389e10d4d) (w 0xb540a3897f0d52 0x51e06b83cf123e 0x51c06b89b7079d 0x51e239852081af)) (q (w 0x152c16ac57d0b49 0x113c16a869c879f 0x35c352854b06a2 0x11843cc43d18e86) (w 0xd44227869d07a2 0x1a5c3f9858a87a3 0x15f422c844b07a2 0x1a9429e844f0d3a))) (q (q (w 0xf461a886a901ae 0x243a48fc6a70792 0x1ebc46a490f8afa 0x112c48f83d112ff) (w 0x14f4227869d0afa 0x1aa406b86a50d4e 0xf7c4e443d186a2 0x18d4225857d0f12)) (q (w 0x247e23885208f13 0x113c34e878907a1 0x1a941a884590806 0x204c34b49b781ae) (w 0x27264ea87989383 0x100c1e889cb136d 0x23aa1e8c351089e 0xf441a889b78812)))) (q (q (q (w 0x270619e89c093ab 0x1164201878913a9 0x1a941a8844f0d3a 0x272c475478981ae) (w 0x1024201844f0f12 0x27023c4c3d106a2 0xaf41e4846d0296 0x116431a86a90ada)) (q (w 0xf441a884090f12 0x19444ee861887a3 0x1e260a5816702e6 0xeda4e0c0ed0869) (w 0x28c20c49cb86d2 0x19444f6c42d13ab 0x27be0b581610c32 0x11344f8c3090b15))) (q (q (w 0x27d629e89f38afa 0x27cc34b49f78d4e 0x25e434949f38a7a 0x5cc3cc83190c32) (w 0x27d435449f98296 0x11a44ac89f90d2e 0x5ac4e1869692b3 0xf2c4ac863502de)) (q (w 0xf4423384690296 0x1a8c06b86a50d4e 0x270e10284f492b3 0x27ee26c89f989c2) (w 0x108419d83a908fa 0x27fe1e8846893fb 0x223a500c09d0851 0x25664ac8a0387a2))))) (q (q (q (q (w 0x26fa502c389088d 0x1d8c503c6a10af6 0x52c4e84a098a96 0x1cec31a8a0b8d52) (w 0x5cc0b8816b0d2e 0x2836351842d0c32 0x10944b080870ff5 0x28462bd85a4941f)) (q (w 0x11042228041141d 0xf441a88a0f87c6 0x1a5c39d8a0a9427 0x18d41e581731417) (w 0x1a8c50483dd13de 0xd4c42f4a158a96 0x19440b38a0a942f 0x18d450a861913aa))) (q (q (w 0xf2c50483dd13de 0x119c509869b141a 0x1a942a583d108d2 0xcda4eac6a301ae) (w 0xe244df49ef857a 0x1a744ea86a69413 0x16924acca0312b2 0x59c3a049d58afe)) (q (w 0x19442d1846908ce 0x1d0644786a308c2 0x1a7c1b088e70851 0x118432888d10e82) (w 0x283c3f047418d3a 0x280e3a0846902ce 0x108c43e80bb0ff5 0x2252211c1630fc2)))) (q (q (q (w 0x108c30c887d859e 0x1a8c2fc8a030d2e 0x10444783cb0752 0x52c3a08441088a) (w 0x1a8a211c46708d2 0x186434b85f910fa 0x58c0b38165111e 0x52c21183e30fc2)) (q (w 0x1622211c74108d2 0x108c4ac474189ca 0x108e35383d106a2 0x20e21c9c3931259) (w 0xc0448b4839889a 0x2566184899c925b 0x147e2be851f0f9d 0x254434b88ef0665))) (q (q (w 0x4bc0b18167064e 0x28c09b49518296 0x3ac05089c8933b 0xc6430c86350d26) (w 0x26c24e4c17302de 0x15b24d8c16b0296 0x282e2028a0393de 0x25244d8869b13fa)) (q (w 0x272434b86a30e76 0x17e435489510ca2 0x223c233814b0796 0x27f6159856c9363) (w 0x254432889c9113d 0xf2c2fc86a309ca 0x26c440586a108ce 0x223c06b89ff0d3a))))))))) (q (q (q (q (q (q (q (q (w 0x1aa41a8842307a2 0xcf44f48696913f 0x111c354856d057a 0x52c42a8389080a) (w 0x1a6c2aa888f140e 0x27fc06b86a5141e 0x108c1a883d1113e 0xf741be84408847)) (q (w 0x26c61c489fa913f 0x25e24e4c0e70cf1 0x254435449e981d6 0x11a434e84610ca2) (w 0x1a5c477889492a3 0x1f840b18167064e 0x1a8c234814b141e 0x119c1e585f9111e))) (q (q (w 0xf44211895106a2 0x3ac226843487a3 0x17e605b84248847 0xff2477c4710a4d) (w 0x254621484210116 0x17a427349fb86b6 0x17a6257849889cf 0x14424ffc35b0931)) (q (w 0x1092503c37106de 0x11e44c74a0d87ca 0x284e23c84d8941f 0x136250ac0bd0851) (w 0x179a50cc4e9070e 0xc042c54a1b8b7a 0x209e29e8826943b 0x45450fc38f088d)))) (q (q (q (w 0x8141a584f49443 0x11e450984e105f2 0x111c01f84e09447 0xdc424d4a25871e) (w 0xaf41994a278946 0x81402181f29453 0x28b61b384289457 0x28be223808f07f5)) (q (w 0x11aa518c85708cd 0xd344fd4a3390ae 0xd2c257840e93f7 0x28de44b8336946b) (w 0x28e622b845506a1 0x136427083a31385 0x17042e681de9387 0x28ee0618a2c8b9b))) (q (q (w 0x6d251ec0c30851 0x28fe24d8499004a 0x12b43d0840511c5 0x15bc1588a3e9483) (w 0xd42521c49b12fa 0x13a426c4a45870e 0x292625b8350948f 0x27fa525c4b30931)) (q (w 0x31c51649ff8966 0x293e20488e2949b 0x238a528c4ad0f42 0x29561a68a53896e) (w 0xbba52bc4e90a21 0x151c2b64a5981d2 0x276e0e389da94b7 0x15ba517ca2f0881))))) (q (q (q (q (w 0x4042224a5d85c2 0x29862568a4294bf 0x238a531c05100e9 0x15b2532c34d06ea) (w 0xb5c2b74a6785a6 0x97a534c4b505af 0xd3c1e84a6b83fe 0x124426c4a6d869a)) (q (w 0x12f40ca854694df 0x215c52b4a7191d6 0x299e2a08a6694af 0x14e2539c97d147d) (w 0x11e45214a7587ea 0xab417a827e94ef 0x15a253cc289011a 0xe741a84a7b8eba))) (q (q (w 0x150413a853494fb 0x145c27589da94ff 0x1a3c29849db8a22 0x27fe23c89fe8d1f) (w 0x1eb423e8a470e85 0xd3c5174a818706 0x1a7a541c9b11386 0x1a8427e880b095a)) (q (w 0x2a1e1b08498950b 0xd42517c381145d 0x14ec3e04a898706 0x2a3610281f09517) (w 0xd4c34f84730911 0x15b2547c3b10f5a 0x1d9c2144a918a8a 0x1741dc476786c6)))) (q (q (q (w 0x17c02e87fa9527 0x102420287628ff7 0x2a5e3a187ee952b 0x111a541c3891505) (w 0xd544a84a999472 0xec1da4a9b869a 0x2a7e1c684e1153b 0x291a550c3570761)) (q (w 0x25c0494a478706 0x2a8e29e87c0812f 0xd42346c68d0d3d 0xd4c2444aa587da) (w 0x288e1c48a22954f 0xed2554c3710761 0xfcc45f4aab871a 0x2ab629f8530917f))) (q (q (w 0x44c2244aaf87ca 0xd8450a4ab187ea 0x1d3e1c1874e942b 0xec2559c39b0a21) (w 0x12dc2074ab58706 0x231a55bc351078a 0xfcc2124ab9878a 0x2af62568a769577)) (q (w 0x276a4c5c34b1315 0x276e2b4856f0a82 0x145a55fc0890f25 0x27141db4ac1838e) (w 0x1d2a4e2c3610f5a 0xd544e34ac38156 0x12fa563c34b158b 0x2acc20744bf8736)))))) (q (q (q (q (q (w 0x12fe25f88d49567 0x237a564c53b0a69 0x12b45434acb8732 0x2b3e1b283b8959b) (w 0x297a568c1b31305 0xd942504a5f87ea 0x22c19d4ad38366 0x128256ac3610852)) (q (w 0x21c4944ad7837e 0xb8c2b74ad9811e 0xd5c5254adb896a 0x2b761cf83509497) (w 0x106256fc359076d 0x46c2364ae187be 0x5b4572ca6d15c7 0xd541f9842095cf))) (q (q (w 0x2bae4ce869a95d3 0x119a4d6c0a31359 0x2bbe5368aed8236 0xbea4e9c89713a5) (w 0x14441c684d50f0a 0x1a9418f89d3081e 0x1a0c34a843307be 0xd541b883590d36)) (q (w 0x46c1da83b706fa 0x1aa42bb83d114da 0xd543b387e293a7 0x18644e9805315d6) (w 0x5840b586970ca2 0x52c0b78123024a 0x114c1e8869d15ca 0x46c577844b08b6)))) (q (q (q (w 0x1aa2091cae714da 0x49634f8553152e 0x48c22e83990f5a 0x274e536811b08ce) (w 0x154c28d8a8105a9 0x29b408d87ad0d3e 0x1a845428a8e85ab 0x144446a84a505aa)) (q (w 0x1eb434f855313a6 0xe644b7834b0d3a 0x46c233812308ba 0x29bc47142d594da) (w 0x146c4df89f30d4e 0xd2c49b83b112de 0x46c233845d0732 0x15cc3c4855514da))) (q (q (w 0x18d4354869d15ca 0x274e09182d50d36 0x1a5c4e98a5113ed 0xb5434d89370f12) (w 0x119c22e834b0732 0x29b408d869d15ca 0x1aa428d81230c6a 0x1e2650483b085ab)) (q (w 0xa5a4e9c451145d 0x1f94029809d027e 0x46c1aa83b70762 0x11441e8814b14da) (w 0x4941ab8788852f 0x15cc14b869b0aaa 0x11441e8846d0d52 0xb54536811b08ce))))) (q (q (q (q (w 0x1e264a48696824b 0x281a3f2c51b14a9 0x46c1c483b10f5e 0x1ebe29e857314da) (w 0x1a363508a350d19 0x15543f286a70f5e 0xf4409282970d36 0x11b4233844b08a2)) (q (w 0x15cc536811b05aa 0x117423341258d52 0xd2c0918a6d0236 0xb5609286a501ae) (w 0x46c233846d052e 0xac4250429794da 0x12cc34983570ade 0x15643bd855d0d3e))) (q (q (w 0x288c4ad42b18d36 0x35c16a82970562 0xac44df81250d4a 0x49435280d7052e) (w 0x12dc4ed8ab687a3 0x26b4328469f8696 0x52c0b981670c32 0x145c11c87890d36)) (q (w 0xec41da837100a6 0x1a9e0a58a6d0236 0xf4435383890d19 0x35c09182970562) (w 0x11b409286a505aa 0x1a6a091ca6d0236 0xd54029865113c6 0xec41da86931122)))) (q (q (q (w 0x1a541c4831f1562 0x48c2ba85790d42 0x46c16a846d0296 0x1a9406b86a914da) (w 0xd5421040d7824a 0xd42092c3ef0247 0xcf42b742978812 0xc644f486928563)) (q (w 0x5cc30c814b0d3a 0x5bc31a81670ca2 0x16a435183c908da 0x35c35485ab0d2e) (w 0xb7e16f856e85ab 0x16a4351869f14a5 0x113c22886a906a2 0xf2441043d188ce))) (q (q (w 0x35c16a893907a2 0xb56238848a81af 0x13d21e8c4790ec9 0x602346c549032e) (w 0x10a234ac0210116 0xd843bf469f86c6 0xfd422446a18efa 0x1afa353c3890d47)) (q (w 0x11e4270477b859e 0x1ebe27b88ae8f13 0x1aaa410c24b0669 0x15d441d48918af2) (w 0x22be12183349077 0x24e607780f30001 0x252616583050665 0x256e11d823d0b75))))))) (q (q (q (q (q (q (w 0x26b607880f50b71 0x116e22d845906a1 0x8f40c549bf88ce 0x154c4ea423b8476) (w 0x4460888448847b 0x2756006800b0cdd 0x27524edc22f0a29 0xca432949d5800e)) (q (w 0x27ce12089a293d3 0x125a4fbc0670771 0x23c22044978a36 0x69c24d4a09888e) (w 0x28be27485149447 0x11aa529c3970721 0x7140dc446b8796 0x17c02e866e8373))) (q (q (w 0x284c23c89f894db 0x19bc3c28a7493f3 0x9d42a0853294df 0x2a162aa8ae09503) (w 0x4a4095820b009d 0x82e0768814809f 0x2a3e07584610269 0xcca54bc35706a1)) (q (w 0x1bc1da4ae18b2e 0x2b9e11c823695cb 0x138c575c1db0995 0xd8c02f83b695df) (w 0x293e527856895e3 0xec2538ca7111c5 0xe7c54f4af3878a 0x108434a842895eb)))) (q (q (q (w 0x213642684a295ef 0x205a57cc1db099d 0xb0c1994afb8586 0x2bfe17f859715fb) (w 0x612580c2c3054d 0x100c53e4b038112 0x9fa53ec449088e 0x14e42988b05851e)) (q (w 0x294e52983b6960f 0x14e257ec2ff15f9 0xa3c29c4b0987de 0x14e2585c3ef0a62) (w 0x2c361f78b0b04fe 0x268a580c5a11601 0x65c5314b0f8496 0x128c0e281b494c7))) (q (q (w 0x56c57f4b118932 0x23fe0ae88fe95ff 0xaa244ac15f1129 0xdf42674b138b42) (w 0x2c5e0348810962b 0x136258cc47110e5 0x185a546c4e1151a 0x128a58dc621017e)) (q (w 0xc7407e4b1d86c2 0x2c863de8336963f 0x2c4a591c37301b9 0xdbc53e4b258346) (w 0xd42593c3b9076a 0xd845884b2986b6 0x2cb61c484e09657 0xcca597c471091d))))) (q (q (q (q (w 0x141a598c0fd0fda 0x90c4cf4b33894a 0x2cde1b08428966b 0x19ca59cc1a30919) (w 0x22a41a84b3b8602 0x2cfe1b88428967b 0x2d06102820f0089 0x128a5a1c03b03ed)) (q (w 0x2a325a2c01d003e 0x1e3456243af875e 0x100c2234ac58696 0x2d264ab8b4787f6) (w 0x105233bc0530ced 0x100c1fd441584da 0x22261ac88889697 0xf142078371076d))) (q (q (w 0x2d3e0528b00969b 0x23b25a8c4ad0935 0x58c07e860515f6 0x2bee0a5816702ca) (w 0x11b45a9c4590235 0x19fa5abc46916ab 0x2b8a059c0ad0166 0x2ce05980df0132)) (q (w 0x1e7a5acc3cb08d9 0x57c59a4b5b863a 0x23fc32080b311da 0x226c122879f0b2e) (w 0x18145ad80fd0646 0x1e7c1e483cb11ea 0x1e7c57d846d08be 0x90419a40b388be)))) (q (q (q (w 0x2cc19386b295f7 0x1c4a059c45f0f3e 0x1d1c3024b5b8eae 0x2d7e22c846896bb) (w 0x181418082410661 0x117c2cb8b590e2a 0xc8c44d80b3057a 0xcc63cf831d01fa)) (q (w 0x59c0b28b5d01f9 0x2cc15e83310296 0x2ce22f879f0b2e 0x51e2ce85a1028d) (w 0x9040a5859713dd 0x3f422f81650c0a 0x272a198c79f02ce 0x18124e5c3c9096e))) (q (q (w 0x3f422f81651032 0xda240cc79f02ce 0xe1422e49ef86e2 0x119c2b684090766) (w 0xc4f7879f00ca 0x165c4e588f50eda 0x58403280030b46 0x1db24e5c4a50f3e)) (q (w 0x119a5aec5a30b2e 0xe141a8856d0812 0x12cc47a8b5d076a 0xb3c38989cb095a) (w 0x2cc03284a51032 0x1814120816311da 0x59c07e845f02ca 0x15ba059c3310f3e)))))) (q (q (q (q (q (w 0x9045ad80b30662 0x58c07e860511da 0x165c0a5816702ca 0x3f2059c79f08be) (w 0xc8c18e889b11fe 0x1814122879f0b2e 0x117c3cb88f516b2 0x2d5c32043318166)) (q (w 0x2ce22f80b30662 0x2cc46883290f3d 0xcc616188128167 0x144240cc5970ead) (w 0xe6c270489b896e 0x16a44a248d189b6 0x272e18488ae91eb 0xe1c4594b5b8b52))) (q (q (w 0x198c074864696bb 0x13ac26d4b618da2 0x1f6c33c866296c7 0x157437d4b658d76) (w 0x241431b4b678d66 0x241615286b30d82 0x164c2824b698f3e 0x2d9427d8b6916d7)) (q (w 0xedc25183bb0336 0xe340c28b4506ca 0x121c1be84a504ce 0x241427d8b6a96cb) (w 0x198c0758646920b 0x99c5b289050e1e 0xeec3cf837d094a 0x128c0cd8b45076e)))) (q (q (q (w 0x52c1c6818506ca 0x128c34a801701ba 0x4b41c6818506ca 0xc5c17a82f905ca) (w 0xfa420383230642 0x23ac1a88aaf11f6 0x23445b182bd07ba 0x83c10684e309c2)) (q (w 0x24ec3c981e709b6 0x15a4481856d0512 0xbe629985310122 0x1a3c482c43b08cd) (w 0x16c43984b658a62 0xb9406c846c96d3 0x2d941ba8317167e 0x138417c834d06ea))) (q (q (w 0xa2449d879303ce 0x2442b489030ada 0x178217cc5330a62 0x19ca481c00b000e) (w 0x2cfe006800b000e 0x17425b2c3df0a49 0x2dae00680070016 0x2db6184844d1075)) (q (w 0x1c005800d0f51 0x2dc6226858696df 0x144c28b839f09e5 0x2dd623c84a296e7) (w 0xfe25bbc4790935 0x215c28b4b798806 0x2df61f3835096f7 0x2dfe308853d0c19))))) (q (q (q (q (w 0x2e06234880f08b9 0x11725c1c53f0235 0x11a45c2c34b069a 0x10944b080c8970f) (w 0x2e2e253848a9713 0x2e36127824d16d5 0x111a5c7c1e316c5 0x142a5c8c38f020a)) (q (w 0xb643294b9389f6 0x2e5632d86910aba 0x2e5e02e805f0ba1 0x19a42bb88b90cb9) (w 0x2e6e47d84669733 0x2e76280824311b1 0x2e7e12b825b16d5 0x11b25d0c52b08f9))) (q (q (w 0x215c51a4ba382ea 0x26ec1a84a35869a 0x197450c8275174b 0x15dc33086650caa) (w 0x19a42ba85730af2 0x2ea62568512974f 0x45a5d5c4910841 0x16144e04bad8082)) (q (w 0x2ebe18b86569383 0xd4258ac1db1629 0x12b432f43d987b2 0x2ece08384449763) (w 0x23aa244c5530911 0xe9a5dac53308f2 0x64c0f880350eda 0xc7c50984df097a)))) (q (q (q (w 0xc94328824309f6 0x198c18c86570b62 0x162a01ac66b094a 0xc042bc80350896) (w 0x14ec29f866906a2 0x16c418f8655176a 0xd633183190cae 0x69c13f80091519)) (q (w 0x25345b583a78356 0x11e429885390a82 0x15044be8b6a8edb 0x11e457a4bb588f2) (w 0xe344fc838d1426 0x14cc3d080910ba2 0x2bd61b28479176a 0x284c2e883831549))) (q (q (w 0xd9457a820503d2 0xfb42e84aa586ae 0x1384468838d06a2 0xd5c1b28479154a) (w 0x2bd625a849a954b 0x284c276876d16d6 0x15041a888d10706 0x11e455285310a7e)) (q (w 0x18c2276c35706ca 0x1974096857716e2 0x17423b6c3f5011e 0xa643b64aa5953e) (w 0x214347853b0a92 0x19a44c78aa507ea 0x138c1d183a5073e 0xe0c3318a130b5a)))))))) (q (q (q (q (q (q (q (w 0x199c23c834f148e 0xe3444789f8874b 0x11e447d83ed0ba2 0x12c41d3849a8edb) (w 0x27e4102894d16d6 0xe9e23c8a1309c2 0x83c106812d0c61 0x15dc27184f511e6)) (q (w 0xea45cd4aa58cd2 0x1db42988543074e 0x13b41d283511376 0x11e41b0836506ae) (w 0xe9e19281f0874b 0x13b61fa838f0ba1 0x1db627484af06a1 0x1db4260834b13f1))) (q (q (w 0x14cc4dd854116e3 0x284c5888b6b04e6 0xc02181ed03d2 0x1d5423c84a3038a) (w 0x6c42e841e9874a 0x14c429981f10122 0x7c25dac5411502 0x24413a85d10362)) (q (w 0x2dc25dbc5310a66 0x2dac5da8bb70a86 0x128c0e2820509aa 0x7a41d2875508f2) (w 0x6bc18f81f096e3 0xc5c3a986569773 0x14ec3aa84a503e2 0x194c33386690b4e)))) (q (q (q (w 0x2ed45db8bb90f86 0xe9425181e9032e 0x5ac095475388f2 0x10cc076844b0c62) (w 0x159430a85790872 0x23c32e865b0f3e 0x7ac2e884ed07e6 0x1f0c3a982130362)) (q (w 0xf742d38bb90ca6 0xa6414d898f0cd2 0x2edc333853b0a86 0x11e42518197176a) (w 0x284c1be81e9074a 0xd4588412b96e2 0x152400284b3095a 0x2dc4202852d07f2))) (q (q (w 0x7140958b6b03c6 0x11e41d284a30eaa 0x7ae3b085d0806b 0x2bdc01a44ed8122) (w 0x15242598351070e 0x7a427685331376 0x2dac0f38b711426 0x11e425181c50256)) (q (w 0x2c4201ac3a50eaa 0x128c0f5800504f6 0x7ac01a853883d7 0x4ac5b581e303ce) (w 0x11e425181c503d2 0x9fa01ac3a50eaa 0x4ae0cb81af0642 0x13841d2838d03d5))))) (q (q (q (q (w 0x141a0f4c479006a 0x1d42fa84ed848a 0x7a413c8b11168a 0x14cc095865109f6) (w 0xd341ba83790a92 0x128c0e284a50982 0x16a427183a50eaa 0x8240cb86690cc6)) (q (w 0x136c46884f5041e 0xbe20f4c479006a 0x1d5425983510a7e 0x11e401a88d1074a) (w 0x7ac0208aa48ea7 0x19743a982790caa 0x14c409583e9080e 0xd4429f88fb1376))) (q (q (w 0x16a40cb81e90966 0x128c3aa866309ea 0x138446884db074a 0x4ae3348479006a) (w 0x185416480a51099 0x2c44010801701c2 0x7a632d86530946 0x174401b80410259)) (q (w 0x23cc31881e90362 0x19541f283e90cba 0xa2414685310f86 0x2e9c13982750516) (w 0x23ec4dd85430b4e 0x2d8c3b6866716d6 0x19a409584ad095e 0xe943aa84a3038a)))) (q (q (q (w 0xd426d84e309c2 0x9dc4dd412b88f2 0x7145b1876d16d6 0x136c1d287550946) (w 0x7a60958479006a 0x7ae1a6853f07a1 0x263c13bc4b306a1 0x1d54048853103d6)) (q (w 0x11e401a88d1074a 0x1a32095c1e90256 0x14cc4dd83510966 0x136c46881e90256) (w 0x11e41d28755006a 0x4ae19281b6806b 0x10a20f4c0410239 0xe241da41eb8572))) (q (q (w 0xf2c03183b484f3 0x19542bc86688513 0xc4c0cb83148517 0xc4e0b3846c851b) (w 0xc5635f842d0c35 0xd421d2c3750981 0xdd414b4753901e 0x1d86236880f08d2)) (q (w 0xa3c29680910501 0x2dc62718588954b 0xaa5d3c11b0769 0x156c5d8437786ee) (w 0x2c125d8c6530f86 0x10942988089056e 0x1992582c9bb07ca 0x2ede32f8bb5806a)))))) (q (q (q (q (q (w 0x2d325dcc54d0a96 0x12e45b94b4d8696 0x25e60a689789777 0x2ef621083710add) (w 0x19522e1c5c30bb9 0x11a22eec31f064e 0x15141a84bbf8812 0x2f0e22984689783)) (q (w 0x16925e2c5a71289 0x3a41764bc78b4e 0x2f2e2bc83031793 0x1e025e6c4ff0b49) (w 0x2efc2b6478189fe 0x2ce20880b2977f 0x2e5a3fdc0630ff5 0x16ac4d14b9780c2))) (q (q (w 0x1ebe2d487ae9347 0x226a49dc00d1275 0x169c5514bcf878a 0x20ee2d4883a9547) (w 0x108a542c45f1509 0x15dc3e7442388c2 0x1de623087788f9f 0x25224eec14d13b9)) (q (w 0x118c4f149498b4e 0x2bae2c18aea93c7 0x243a5cec5ad1739 0x15e4479490f88be) (w 0x209e2bd882691e7 0x1592587c5b1161d 0x64c5dd45658aba 0x26461a589909777)))) (q (q (q (w 0x27b24fac5a713e9 0x16ac2c549ed88c6 0x2f4e2d4850a97a3 0x267222fc45f0871) (w 0x16c45b6499d88c6 0x2f562d789d696db 0x342426c5511099 0x108a066c0cd000a)) (q (w 0x13fc57540d18aee 0x209e2d688268847 0x2cd24f9c5ab13e5 0x153c4f64aeb8b62) (w 0x2f5e2d5894493db 0x28425ecc5b10edd 0x15242994a118aaa 0x1408b4bdb9376))) (q (q (w 0xe241444bdd8006 0x2f861848bd097bf 0xaf44094be38dae 0x256436a4be58ade) (w 0x18740a586d717ca 0x5b40b886c30c72 0x253a4acc37102ea 0xe24593494f89f2)) (q (w 0x9424a81b897cb 0x2fa602185b497cf 0x117e1da837d08bd 0x130624d8a270981) (w 0x136c26c804303e1 0x12a650d84a897d7 0x15aa50dc0691111 0x19c2e84bed8532))))) (q (q (q (q (w 0x234427a4bef80d6 0x343194bf189b6 0x16d25f9c0070016 0x1c225fac003071a) (w 0xb25fbc7050a7a 0x18c03a402d86f2 0x2fee2268aa297f3 0x243a5fec43b0841)) (q (w 0x8425ffc0eb089a 0x3006278804d809a 0x1c005800d030d 0x301600681809807) (w 0x301e398853d0e59 0x3026325844d0e25 0x29c218ac3150d61 0xdd45544c0b8812))) (q (q (w 0x1ac5674aa9897a 0x30361f78530959f 0x20ea607c3ef12c1 0xe342704c118612) (w 0x30561c789569827 0x2a1260bc0390ba1 0xdd42b74a85885a 0x305e00d8c169833)) (q (w 0x17d260dc0bd0c29 0x2a8c3334c1d848a 0x308627c865e983f 0x1982611c389126d) (w 0x309e3328c25806a 0x148a614c5730aea 0x30b61368c2b8ae6 0x30be2a3840512c1)))) (q (q (q (w 0x22b2618c4ad14e5 0x13b2619c03f0086 0xcea276c4a709ca 0xd843d583b10876) (w 0x118c23086210c46 0x100c19d88ec986b 0x185a61bc11b0f56 0xd841db806515aa)) (q (w 0x30d430a8c37162e 0x30e645083b6962f 0x113c228835106ae 0x185461b8b1711da) (w 0x274430f4b17986a 0x18a40a58167048a 0x18bc2cb8ab708da 0x1842f8806d0c32))) (q (q (w 0x168c2cb84ec986b 0x18a40a1879c89db 0x17c461a862d09da 0x189403680610c32) (w 0x118c30a862f06a2 0x2082276c6270c42 0x17c430f88218612 0x52c0b281670c52)) (q (w 0xe24276846d169a 0x114c3098b170b2e 0x18bc228844f06a2 0x13b631084630c2a) (w 0x59c30f830915f5 0x1842f8846d0296 0x13b446283b50c32 0x18bc22986130b2e))))))) (q (q (q (q (q (q (w 0x13b631084630c2a 0xd54210843b0761 0x113c1a884ed162f 0xe6445544ed88a2) (w 0x11b40a18141076a 0x188c230861511da 0x57441044ed89da 0xc7430f48218b2e)) (q (w 0x184c23086151042 0x11642f886230c5e 0x46c1e587ab0c52 0x2c6a276c4ed0792) (w 0x193a410c4110186 0x23b6006800b000e 0x2c6e00680070305 0x1c6a61ac4b90add))) (q (q (w 0x190261bc50109fe 0x12b451f4c3b81d2 0x30fe02b8222987b 0x206a620c58305dd) (w 0x24243124c438afe 0x30ee07b8c3a988b 0x13246fc8df12c1 0x9b4367404d83ee)) (q (w 0x15fc2bd86ce83ef 0x31262ad871e988f 0x312e05580a10c41 0x12360d1855b0919) (w 0x31361368557054d 0x313e07680f70c61 0x1b1a628c0eb0c71 0x314e30e86550146)))) (q (q (q (w 0x312c30d80a30d61 0x3400385da98ab 0x344814c578016 0x316602b8a8e9207) (w 0x145a62dc0570f01 0x2ac1544c5d879a 0x25e6074897898bf 0x318616181550665)) (q (w 0xbac176803103bd 0x319625a82de98c7 0xc16e82d30191 0x15c09b4c678012) (w 0x22961ef88a498d3 0x31ae2ab855d0e09 0x58c2b687610add 0x226439d86e28ec3))) (q (q (w 0x108e272842298db 0x197a637c00904fd 0x1092638c62502aa 0x58c2364c738112) (w 0x12760d8849c98eb 0x52c0b789a30db5 0xdc428b846d0472 0xd042b84c778f66)) (q (w 0x16ac29d87070db6 0xc0c2c6858f0b4e 0x138c2bc8c770c7e 0x11b4518844b140e) (w 0x1ecc1a883710a2e 0x14c3bc434190ae 0x163e02b865a8ae3 0x1fba63bcbf70ac5))))) (q (q (q (q (w 0x260a3f7c705100e 0x6240bc49838362 0x9b4436801318c6 0x3fc3cd417990fe) (w 0x318e1be86828313 0x20a263cc1071409 0x1c242bc870517ee 0x31ac23c86fe98f7)) (q (w 0xfd44404c7d8ab6 0x320602f881098ff 0x2822641c4f711e9 0x65c5ed4c858712) (w 0x1ac033879a990f 0x322e1c586949913 0xed2646c38912cd 0x324602e8c8f8716))) (q (q (w 0x262618085791311 0x268a079c0f30b65 0x52c4018c938472 0x39c223846909aa) (w 0xbbc07b86fb08a6 0x200e0ea83010af2 0x23d264ac38912d5 0x12b42b54c9789f2)) (q (w 0x1cf41f4898c9933 0x21043824c9b8f3e 0x11e40d38af49083 0xc042d58332834f) (w 0x139e2e084e695eb 0x1ac42e0cc610c41 0x327e1e48514993b 0x326c64f875f0e05)))) (q (q (q (w 0x31f411482330dfe 0x14d426984d708f2 0x16ac2bc86b10a66 0x18fa269c7010db6) (w 0x325c381880314b2 0x75418085790dfe 0x1db428a48038e02 0x8a424d84c110ae)) (q (w 0x1c0440184790462 0x46c11982789007 0x15042a188030f3e 0x1c0432d86db032a) (w 0x11e40d38bda9007 0x1024423846894b3 0xc042d587bd0a92 0xb8c2e04c9f8db6))) (q (q (w 0xedc0e9898c8b83 0x327c29f85c10236 0x1ac411882290466 0x171436d83010b56) (w 0x171452c870103c6 0x196c26981e31006 0x69c2e241d38e02 0x1df42ad85410dfe)) (q (w 0x78c35884d303a6 0x15e435888410e02 0x69e0ea86db0602 0x18fa0e9c84708d9) (w 0x8145b941e381d2 0x121c38187db1752 0x145c24883b68463 0xf6c28a44d38792)))))) (q (q (q (q (q (w 0x8a411984d28b83 0x320c38184c308f6 0x2044021879a9007 0xfa4119811b076a) (w 0x11ec401879f07ea 0x8a411848478986 0x167c3be881d14b3 0x14d4238847b108e)) (q (w 0x130c0ea85790a66 0x1712423c6c7034e 0x1c0c118824f049a 0x327e2258bd08463) (w 0x10c01f83f9088e 0x2f6c0cb81f50012 0xc042bc89bb0a72 0x20743814ca18d8e))) (q (q (w 0x168c114823309a6 0x3284238847b1006 0x130c0ea86db0af2 0x1b1c0d388470a76) (w 0x134e4c88ab68453 0x200e42b8bd70f3e 0x15e440187410e05 0x13f426183010b56)) (q (w 0x1d0452c48038dfe 0x15e4114853f1006 0x130c36d83010b56 0x211c29d86c7034e) (w 0x1bfc3a082308453 0x8a43be855b0a82 0x15e435888470a76 0x130c36d83010b56)))) (q (q (q (w 0x75442086c7034e 0x1b6c18085790d62 0x281c1db41a78d8e 0xd02114c9db11aa) (w 0x8c61e48937069a 0x11e4271883f0a65 0xc042d585790fa2 0x8a426882308683)) (q (w 0xd0429983c91316 0xf245b882289007 0x14ec18085ab0af2 0x2fc2114c3411006) (w 0x322464d4341990e 0x200e3cf838907ea 0x129c64b85631592 0x1c0c1a084790dfe))) (q (q (w 0x16ac38387bd0452 0xf240e942298db6 0x13e438183010b56 0xe0c26f41d38dfe) (w 0x14fc524434189d2 0xaf41a0856d0ade 0x1bfc27c870303a6 0x207627585c483a7)) (q (w 0x16ac29a88030b49 0x327c23348038af2 0x14ec29f88418236 0x74c18085791006) (w 0x20fc17c41d38e02 0x74c3e8847909c6 0xc042d585790452 0x2dc20e9c7010db6))))) (q (q (q (q (w 0x31f417c84db0a76 0x15e435881d30efa 0x1c0436d83010b56 0xe244da86fa83a7) (w 0xc042bc847d09c2 0x1792114c70504da 0x31ec00981991272 0x1bac240887f05da)) (q (w 0x31ac18085790cf6 0x1c1c3de870504da 0x5e20ccc6b10db6 0xc42dc85cb0b9e) (w 0xbac1768013014e 0x1bac13682a510fe 0x1c1418085790cf6 0x1c04114848718d6))) (q (q (w 0xf7444986fa8027 0xbb429280e701ee 0x4c15e856d0a76 0x15e411484870332) (w 0x31ac38086db0602 0x4e358870504da 0x4c643f813105d9 0xc042d585790fde)) (q (w 0x5e6382826d18d6 0x196a0ccc3890f3d 0x4e10981d30026 0x52c0ab8b590c05) (w 0x2102114caf503a7 0x15e429989bb0a76 0xa96261847b0602 0x11b423484590781)))) (q (q (q (w 0xa9615286da8a4b 0x2c3a2e5c14b08d9 0xf2c30187ef82ae 0x8a6114865a9007) (w 0x15bc29d87410fb5 0x1d0615e87bd0ada 0x15e415284870452 0x4c36d83010b56)) (q (w 0xa962278ab68453 0x20fe1e4888f1322 0x200c233844b1075 0x2f5c3cf883f0e06) (w 0x1bfc27e81790f7a 0x130c32d86db0602 0x15ba0bcc6b118d6 0xaf43de88038fb6))) (q (w 0x1b6c27b81d315ea 0x9b40984841890e 0xc042d585790b4a 0x1c14635865b0db6) (w 0x121c42087410d62 0x69c009822902f2 0x1b6c18085ab0af2 0x9c65b0d8e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,4340911080378309085410311483138134),(12,109413823348873),(22,1049431082355728518),(26,1094503917570736158),(38,321265438430319699119964784956359499186314),(39,544755278406032920444406988938),(75,64383048328715367900954771),(89,14630510679),(102,963870386419859607),(104,562999986703556637),(107,11677712430),(121,963137300016918435382201303046),(126,12885680192),(136,986403780672577695),(140,120410617782426),(141,1736913),(145,14430126281),(146,133605361377481),(147,121508719665298),(149,1035928530884812934),(163,4280162597888548659282),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,64684431138816591129526358),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,1058463573800632415),(210,194621209395299),(218,819750800968704134),(219,1035923583082487942),(220,1049465169229701254),(233,963817603619627039),(239,10994736874783114616842),(240,10994736881380184383498),(241,7895909072372517560347),(244,8043694749126906568850),(245,118210789040295),(248,837765199746654346),(249,1053937981860438154),(250,1053944578930204810),(251,8633913959255793655859),(261,4612167953619255418909),(280,596756620066306442609658871867),(285,122105197422654854925770786),(286,4722884457306845331515),(304,1080969475564880016),(305,35667370430758769427669039),(306,8855301946026721869968),(309,16616688732438838669006218255830958086),(311,282280554095039643588122443794),(312,11289920815357093109778),(315,1121524415823773900),(316,129207314808974),(319,837769598330101906),(320,1089973376486105234),(324,13557424273),(325,102265185591326),(326,105565801365660),(331,134705007132872),(338,9187564044875246297292),(344,136904768495777),(362,8375353294700285845542),(363,136904768413865),(367,136904768495785),(380,9187577560622870315190),(393,13960224927),(394,9150548930945954291766),(408,4611978782641884471321),(413,15503909074),(416,132506923409578),(443,941344690761965702),(447,1486246156249423882),(457,32947139632030936394186758),(466,1117024664621293736),(467,837770147548979338),(471,71032730726999372837544074),(480,14228791441),(487,4722911481653858386011),(488,74962367014719950362837190),(492,1085484072456257681),(496,12470512453668838203410),(519,1085496168627699916),(522,309521584070567438007828676663),(529,4612194984015730008111),(557,14832697501),(559,62869382044766838754787354),(565,14765260945),(570,562985691509096496),(571,118211795427475),(573,15705358563),(574,16242229475),(575,16242262243),(576,544971292731129894),(580,4243246590093725286470),(582,4058752127206894788655),(587,124807925784691),(590,8560329705973257461895),(596,2434149150677748454006948261855266),(597,13282196226605859799080),(607,74962293200719307437859016),(608,9150666051479267508390),(611,14698561741),(617,616566985978863333128791556304),(627,2271899778577775211286597128749090),(630,121506236194840),(655,37783322706010695080042525),(658,10738704529),(688,544999334170386520),(690,4722911482202070376473),(696,644064778452729887),(711,7895918079570966880271),(729,14351864145614343323654),(730,1035945575596540038),(731,2312442300355490579888528234397714),(732,14942159955973048975366),(733,14315123789751604543522),(734,15089887040847405711394),(735,14499591230488700059682),(736,132506990280849),(737,2711851),(738,963869287847886934),(739,80273610948675),(740,120960977158283),(741,1703969),(742,2150183021712667094620374800023562),(744,711649014735487006),(745,3186995),(746,98967590600828),(747,11326598117525976858630),(749,1035908187906162790),(750,12281397278),(752,1089951383434608754),(756,1085494518957547718),(757,1080944184179867760),(758,136355885252797),(759,702641815480746012),(763,120410953392330),(764,118211594150041),(779,684627416971264024),(793,1116972981198831736),(807,1053922586415644778),(821,14765629643),(823,819735405792378934),(825,837749804301860922),(827,5276250742471822540847),(828,391843406298734618),(830,1117010367815278650),(831,981864992377716826),(833,414381198463688735),(834,391845605254864921),(836,396364600662482975),(838,9150688574425945243852),(839,9003105606939157643476),(840,1117010365936230430),(842,116009685147786),(847,14429634695),(848,136352797999223),(849,1094495119531524243),(851,1094503916765397139),(924,133605361377478),(925,864786795631353905),(926,13557637262),(927,8117143915314295963752),(929,131956831797359),(930,4058499894839557218321),(931,4722659247634904252433),(932,35667370426252419142180911),(933,409860003831472150),(934,6420237140058287759494),(935,129206374768782),(936,4722875425365424341009),(937,14228717728),(938,1094503917638443206),(939,4722911454161906434073),(940,8486484160886587252763),(941,4722897968105123438651),(942,9039481125597648617564),(943,4722915986902954598494),(944,136901546991769),(945,129207382008018),(946,9150666051479267770566),(947,14430109831),(948,1080993118353498314),(949,4058747597217511890986),(950,8892398125847945208020),(951,4722875425365424463904),(952,8855139778499468304443),(953,128657491705979),(954,136354878636151),(955,131956831281259),(956,409860003831472142),(957,9150404751430072582169),(958,136353804632183),(959,136354878374007),(960,481917598943272974),(961,460566288716981280709896552462),(962,1094477525801844870),(963,13288743054),(964,1094503917571096746),(965,136355885252793),(966,118211527385238),(967,1085495067773821104),(968,3468235601431167705102),(969,837771247731761298),(970,4722929468561154310176),(971,1974432),(972,12952387614),(973,963850593868234838),(974,16174882976),(975,119861130018911),(976,136905574195431),(977,119859250683962),(978,7895904597365226438751),(979,80273610948732),(980,864771402066083904),(981,14832853201),(982,127008023118026),(983,563012083009585200),(984,117658348388447),(985,16174891206),(986,128107333427404),(987,136353804157047),(988,963875885588340800),(989,963870386419589150),(990,9150548936445525671993),(991,100063880601687),(992,4722929496602459209788),(993,1116992773750186014),(994,120410952876179),(995,864778549428609088),(996,1117025761380720704),(997,1116998272918937664),(998,1089988770453708864),(999,562999985160208413),(1000,1094504467595583658),(1001,86870076629022),(1002,136352327803005),(1003,16175038669),(1004,118211460276366),(1005,9187528005075795230806),(1006,7932928698149116207240),(1007,131951596937240),(1008,963865988372881454),(1009,7674737343057508827270),(1010,136905372541043),(1011,120960977617035),(1012,1080992564033478686),(1013,1044962120432017583),(1014,85766269542459),(1015,4612194960923368349713),(1016,8929061886975671803965),(1017,783712101432008750),(1018,1053928081825734717),(1019,1117012564959494239),(1020,1117010365936238687),(1021,80274080784430),(1022,8929278060856559296542),(1023,118211795402899),(1024,132505111175335),(1025,9187442420190200774742),(1026,131957099716711),(1027,133055269232743),(1028,8486340030308973068315),(1029,131957100232815),(1030,129206173802669),(1031,1679520),(1032,127007552815239),(1033,562985691307573277),(1034,4612167936026263920666),(1035,3505174138770073845777),(1036,4464539943539661078553),(1037,4501523500931586908186),(1038,72846525446935918360723542),(1039,38690090848701209583083600),(1040,7932816107608877383704),(1041,7084382987553988771984),(1042,8486484158686758821927),(1043,4612231017211802509404),(1044,36876591452328370553446455),(1045,797197610338566158),(1046,38690238463185095320100893),(1047,8596759265629327753272),(1048,1116979576859156510),(1049,4280162592940209135666),(1050,9150639008432972570679),(1051,4058576456033222402062),(1052,38690238436167345779466269),(1053,563012083009683516),(1054,114359343890567),(1055,9187564044875850277078),(1057,4169459582458442948622),(1058,770182610516664346),(1060,5030567478077582940749641472770080),(1061,37782437037097581587726361),(1062,69823804902845401987997718),(1063,797207507151290400),(1064,1116976274834137143),(1065,36876480744837932821069866),(1066,129207314850002),(1067,16174973137),(1068,4058747597217444741134),(1069,8154037410059590205548),(1070,129207784136843),(1071,129207314727054),(1072,8744333220418295660604),(1073,129207784038539),(1074,4722911454162376327200),(1075,38689795687281930933755921),(1076,4722659249284775673885),(1077,3505174140419945267229),(1078,4353949547791953354790),(1079,7084261359569871495198),(1080,644075223075119146),(1081,36876591447815424003498039),(1082,986406529451647123),(1083,4058747597217511890958),(1084,4353683833214512390169),(1085,4464643520833666670617),(1086,36574175435380891769315345),(1087,4353949547791953354774),(1088,990912328639144083),(1089,3800470684179150331942),(1090,1094495670428672202),(1091,1103514963975757970),(1092,132504641192071),(1093,851250702679670816),(1094,1794208),(1095,1974492),(1096,837769594638655542),(1097,129207314825370),(1098,4169392038360845066257),(1099,1080959577744744497),(1100,1080943079768596527),(1101,1121528814205796553),(1102,563009333425307708),(1103,120960976576587),(1104,13959946383),(1105,9150449786876590481433),(1106,302093037177474007727421743159),(1107,127007553298574),(1108,14430052502),(1109,118211191857302),(1110,1094495120404332698),(1111,4722875425365692899360),(1112,127008023068814),(1113,120410282213530),(1114,13959913611),(1115,118211728736455),(1116,14832853192),(1117,1085489020191482032),(1118,129207314825421),(1119,133605092679827),(1120,7084252354570109820987),(1121,38690090871222506590363704),(1122,114362766712991),(1123,118211460284617),(1124,427877702486589472),(1125,118211594117267),(1126,14698586320),(1127,120410483556552),(1128,129207784546474),(1129,14228734150),(1130,9150670557827942711496),(1131,8744306190573187448874),(1132,38690090848701209583083568),(1133,118211594076295),(1134,118211594559691),(1135,995413728840712327),(1136,8154429270512010625174),(1137,136905439903956),(1138,7084382990303103352984),(1139,14765252759),(1140,14698545352),(1141,1121530463741853896),(1142,1053941280395296874),(1143,8375371313497579864114),(1144,8486186851289478258712),(1145,4722929492202801815581),(1146,4612217505313207337019),(1147,891800697821118603),(1148,133605361377430),(1149,133605831188693),(1150,1094498968963555482),(1151,4722659249284238778385),(1152,129207314809030),(1153,1089970077414260850),(1154,120410684915915),(1155,6715398548333900587023),(1156,391830761847865369),(1157,1094498968359362743),(1158,562985691509047322),(1159,517964540790104090),(1160,127007620407462),(1161,1099011915513651410),(1162,3209999198797743497241),(1163,544971293066723360),(1164,130307833176236),(1165,563012083009732682),(1166,1121528813870252208),(1167,8375371313497647243346),(1168,1085496168627806416),(1169,3468253615829677219862),(1170,9187582057624823603383),(1171,5756068777307792465944),(1172,127008023134358),(1173,900821639964467334),(1174,4612230989720387518496),(1175,4722915988552020713566),(1176,1035923583082487945),(1177,4612235522460697346142),(1178,4722929497701635309659),(1179,1035945575999684808),(1180,123615100291544634567647238),(1181,98968060395688),(1182,74962293200719307437867208),(1183,71637378225854510466957447),(1184,1085494518957400233),(1185,114362498211975),(1186,4722929497701635309627),(1187,127008761315463),(1188,563016478237302816),(1189,118211594346675),(1190,8966176068551625236614),(1191,544997684231815238),(1192,1089990971021230278),(1193,3468402267055859392541),(1194,4612235490020875804698),(1195,986403780672577675),(1196,7416487436222473576506),(1197,117269494144196338226946082),(1198,837771247530205330),(1199,1121530463943016629),(1200,14430126215),(1201,4353823445353052389407),(1202,37783433278374451018612767),(1203,13960298631),(1204,118211594502279),(1205,16174891143),(1206,1099011915446534354),(1207,1941709),(1208,15906537672),(1209,36875705900513246224801823),(1210,3357699267020460384281),(1211,1094505016009056456),(1212,3468253628474060939289),(1213,136905573720243),(1214,136904701657257),(1215,41210956499562161705759236290721513564),(1216,571996609764141089622841983056),(1217,127008761045127),(1218,1121523315976364201),(1219,1121529913046130869),(1220,4612095881731566288927),(1221,1058472370632261837),(1222,1058472370632294600),(1223,1117026313418997970),(1224,1035948325181456589),(1225,1085497266528428203),(1226,136905574023361),(1227,1679563),(1228,14228742344),(1229,1121528814205984976),(1230,391830761847857166),(1231,4722659247085215547417),(1232,136905573802167),(1233,562985691509030944),(1234,1121529914053157077),(1235,4722875449008146145360),(1236,4612217506412718964801),(1237,4722915982503632887863),(1238,122407096840658888262115334),(1239,3357573150837261385745),(1240,1080993118353580236),(1241,4722897968105995878491),(1243,9187559539076595622088),(1244,3357699264821437128733),(1245,133605831123122),(1246,133606166683861),(1247,13960282269),(1248,3468402267056396263453),(1249,1080993118353596618),(1250,8634116677871190278348),(1251,1053962173532438726),(1252,698105774689484831),(1253,38690238422629056153649181),(1254,120960238985361),(1255,1053937981860438159),(1256,4722929468560415916061),(1257,1089991520709935309),(1258,819754099772031030),(1259,72846488431803294284185632),(1260,4722915988552020639799),(1262,409875396927135769),(1263,391848903789723673),(1264,9187564044875917402320),(1265,391843406298734606),(1266,4722897968105995878459),(1267,851246854389039136),(1268,100067302621214),(1269,133605361377485),(1270,544983389170819097),(1271,1049465171377447046),(1272,38690238463189493366661149),(1273,4611978784841914384401),(1274,4612231017210325770269),(1275,111063963394187),(1276,8966198612941531087050),(1277,1089998118048161993),(1278,136905573720215),(1279,9187573052624927908041),(1280,14430027799),(1281,9187577497389541752864),(1282,129207382007962),(1283,132506990485703),(1284,120960977551507),(1285,75263491534315960876269600),(1286,133605092925590),(1287,9150679564477508780242),(1288,4722884457307113766999),(1289,1094504467595583690),(1290,127008022913177),(1291,129207314268231),(1292,1085496717980950733),(1293,132504641331335),(1294,38690238463189493366661179),(1295,1058466873409224843),(1296,1058466873409495179),(1297,1044962122311000233),(1298,1058470172011749515),(1299,127008761258150),(1300,833236304170287136),(1301,1067481768171782315),(1302,127008022642823),(1303,1085496716772876464),(1304,16175038676),(1305,132505916833952),(1306,132506856513737),(1307,72541969292404120854396960),(1308,121510733349021),(1309,127008022716551),(1310,118210788843655),(1311,8560329705972183711912),(1312,1121529364297343187),(1313,1121523866068074670),(1314,1058466323184050376),(1315,132506923581645),(1316,1121528814004502732),(1317,136904701657289),(1318,127008022913159),(1319,136905439903965),(1320,1121529364297343197),(1321,8634058122828555862154),(1322,136905439977673),(1323,1085496718383546573),(1325,1121529362350801076),(1326,136904768495769),(1327,1094495670428213395),(1328,1121528813870399662),(1329,4219246331805963177450369021198472),(1330,136905439715529),(1331,136905506611381),(1332,136904701305001),(1333,7084346957107501006992),(1334,819735406262214710),(1335,601707171482019217629267410998),(1336,9187568551774012473544),(1337,9187523510829667762350),(1338,1094498968963268755),(1339,9187573052624995147950),(1340,12416606363),(1341,75264192136790347325735004),(1342,986403230916870298),(1343,1121529911972421813),(1344,1121529913046163637),(1345,8929305124793776562390),(1346,4464630029828476837910),(1347,127558852821207),(1348,129206845006024),(1349,9039481125597178724412),(1350,8670987639222433071242),(1351,409845160357371918),(1352,136903493353653),(1353,111063963148427),(1354,134705946779861),(1355,127007821758663),(1356,986399382491603098),(1357,133055538454729),(1358,114362766680203),(1359,129207784571019),(1360,127007553306825),(1361,563016481593065532),(1362,134704335896755),(1363,7342335626572550955106),(1364,1080992019110248616),(1365,129206576070795),(1366,1121529913046376658),(1367,1121529913046393045),(1368,1094495119531794579),(1369,1085496168627699915),(1370,129206576586950),(1371,1121528814071611596),(1372,132505581207753),(1373,133605092409491),(1374,9187573055923731357870),(1375,837771247731761303),(1376,1085495067505270953),(1377,3357699267022003896351),(1378,1053962174002176150),(1379,1053962174002233545),(1381,121510196502728),(1382,1121528813870399703),(1383,127007150432391),(1384,127008761110663),(1385,127558852468871),(1386,15503909011),(1387,1044962120431968425),(1388,127008022683795),(1389,136904701190297),(1390,130306356682952),(1391,114362699333767),(1392,427877702755090464),(1393,1736864),(1394,62871595888279701989441670),(1395,788223404419432497),(1396,133605092827283),(1397,4169256924873861890073),(1398,1802452),(1399,71633356313175553191927855),(1400,118211459817607),(1401,132504708784326),(1402,562985691509096480),(1403,118210788909194),(1404,36876296263881447094837295),(1405,4722659249833927507985),(1406,38688024570140332564652057),(1407,3505174140419878133785),(1408,3505174138220519301142),(1409,98416425255046),(1410,1094498968695120058),(1411,8966135548799832473746),(1412,1094498968963571890),(1413,1094498968963571893),(1414,73450582456316567458594962),(1415,4612194960923368357905),(1416,8523413684433464967302),(1417,427872754617073686),(1418,61357486846451205206925359),(1419,995415928602230985),(1420,68611041800172174246895671),(1421,810742502403670154),(1422,127008761372838),(1423,10671087680),(1424,5030567478077582940749641472671776),(1425,7416487421928285585556),(1426,3800457151938784780310),(1427,120410080493710),(1428,1040449725651321031),(1429,8523413693779313803398),(1430,129207784661162),(1431,8375353294700218466342),(1432,58034195302166180831625248),(1433,8596759261230744305712),(1434,38689795484593007452487705),(1435,15503909014),(1436,35667370430758767548620847),(1437,56220437682920204058239037),(1438,118211728736406),(1439,837768498281513018),(1440,8744666513181148037259),(1441,1053944579064422543),(1442,127008760782983),(1443,73148092724475682144600210),(1444,599229175598864247485581377675),(1445,1089992620221554834),(1446,132506856267918),(1447,3505273222910215340057),(1448,1121528813870399654),(1449,14832771229),(1450,14832369821),(1451,1310877),(1452,1310865),(1453,4612194960922563051549),(1454,129207314784410),(1455,14295498909),(1456,8855274911783164182555),(1457,1085496717980573866),(1458,36876591452328370083913778),(1459,981902378725728346),(1460,131950053392449),(1461,810742502202261534),(1462,4612194984015260295197),(1463,864790096045736000),(1465,1085496168627437740),(1466,1094503917571063974),(1467,1094503917638443174),(1468,995415378779332754),(1469,132506722140336),(1470,968389932053233811),(1471,1089950282781990928),(1472,119860995817628),(1473,136905641320657),(1474,121510666248348),(1475,119860257620124),(1476,7933045807683017572498),(1477,36574359983911165934452774),(1478,8892141388779454971934),(1479,1085496717980590253),(1480,1058466873409249419),(1481,4722875446807511826479),(1482,7896039716350438858782),(1483,80274080784414),(1484,995405479415865374),(1485,133605831123152),(1486,4464621031976145002543),(1487,8892141388778314014750),(1488,134705611301043),(1489,13960224913),(1490,1094498967956816050),(1491,14228734094),(1492,1121528814205984944),(1493,1049465722005807314),(1494,7490215850328657715346),(1495,102814940921886),(1496,8892380082307343507486),(1497,990912328639144093),(1498,1058472916629209118),(1499,1058432781501906974),(1500,1058432781971808286),(1501,1121528814071316649),(1502,1121514518809747640),(1503,136903493353632),(1504,1121531011081502901),(1505,14698152093),(1506,4612231018860868517947),(1507,4612235524110300332126),(1508,4501275802401721540637),(1509,562982392370028573),(1510,4722915986902551871535),(1511,136905372827849),(1512,4612235521359776063548),(1513,4612194985665400274992),(1514,72846488431799445993488416),(1516,508942495779250208),(1517,1117026313418735794),(1518,837756402579759239),(1519,129207314538641),(1520,4612235521359776063517),(1521,56219552140102380426838045),(1522,129207314366606),(1523,128106460790951),(1524,8486466138244425801862),(1525,8707921672960638042284),(1526,1121523863249158325),(1527,788216806007496734),(1528,1080993118353195178),(1529,1116991675178483832),(1530,1058472370631721099),(1531,1089988765688963158),(1532,7674638264414590042248),(1533,4612231017210325729309),(1534,995415928602190022),(1535,4612203982418153299997),(1536,39881586462531092713983585345520926858),(1537,124806650757288),(1538,6641602578041531351174),(1539,1090003059340124272),(1540,9150566931049000927325),(1541,75264672265609850461593800),(1542,1099011914909573335),(1543,133605361377415),(1544,4612194984015327404061),(1545,129207784259723),(1546,1058466323049701515),(1547,5829869268257387700254),(1548,136903225057464),(1549,7932924197298468274200),(1550,5829819707764255350814),(1551,74959230550247482564509726),(1552,1035914783298019358),(1553,8671005662968670716104),(1554,1094501713648107550),(1555,1040418382992457758),(1556,1040418383730794526),(1557,4612217506962810355762),(1558,37783285817039342434476087),(1559,1103514964042612871),(1560,9187564043226314096814),(1561,1094495120404078731),(1562,136905372401833),(1563,128658296397871),(1564,13960265887),(1565,981870484633411611),(1566,75264524642109965081100456),(1567,4058499894839288782865),(1568,481918149437243418),(1569,517946946456313882),(1570,69518842897454578144632858),(1571,128655343706227),(1572,1089997561647743031),(1573,963853886832238615),(1574,517946396499173398),(1575,711654509138894875),(1576,6862891406993494630427),(1577,7896044219949998620695),(1578,963870386016215063),(1579,1035926881885814886),(1580,3357519108191891464209),(1581,3947868970543292342289),(1582,132506721845393),(1583,4353823445353052291103),(1584,4722659249834464370713),(1585,914281307998478367),(1586,136904701386921),(1587,9187311814154826997899),(1588,3468199572634148716561),(1589,133055269232695),(1590,8855301942176215605295),(1591,837769598330101899),(1592,8486213926217247629345),(1593,118211594313875),(1594,13959946393),(1595,599227661268384919014746013752),(1596,1058466873409495197),(1598,8670992149414633193527),(1599,1094495670428459155),(1600,127007552839815),(1601,4612217505313006010427),(1602,129207382007955),(1605,986404330495336599),(1606,129207314808967),(1607,120410483048587),(1608,120410483073163),(1609,797205857883873312),(1610,132506923524231),(1612,1121530463808970936),(1614,529893348547321929727643975711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe2098c3c918e9 0x2bd20bcc5391376 0xca400941a7858a 0x8a64d288568027) (w 0x114c3a0c16f08d1 0x211e074863f1083 0xbb24dac3bd1321 0x2f2431f49db8af2)) (q (w 0x274e1a789d294b3 0x211e07b88470df5 0x2b262a082db0ad9 0x1bea009c31b0025) (w 0x2dc648680f71786 0x16ca5ebc3c108d9 0x16ac64e45b38152 0x5ac52c4c7b8602))) (q (q (w 0x4c133857918f6 0x1b1c32d86db0602 0x321e150833298f7 0x15e452c8b710cb5) (w 0x1b6c180801304ce 0xca463d86c70cb6 0x16bc43240138636 0x2dc60b5846894b3)) (q (w 0x31ee1a883c715bd 0x30d2644c5b1066d 0xf6c23742e385c6 0x2f2617f8bc888df) (w 0x2dea61ac8490db5 0x4c3844c97896e 0x326e27e823c8027 0xbaa64ec2431345)))) (q (q (q (w 0x2dea10fc21f0546 0x1bfc38187db134a 0x327e009832a8547 0x12aa650c4791861) (w 0xdae245848f06d6 0x87e1808579043d 0x291c5888b9b152d 0x11b2255c3c908f2)) (q (w 0x1c0c301816507b6 0x28fa651c2430482 0x328c23a4ca5894a 0x1c2436d8c9f0d36) (w 0x329e3de86c70026 0x1882654c3a306a1 0x11d415e82c30ec2 0x1b6c64f8ca71946))) (q (q (w 0x1c24009869b0d62 0x167c43647618d8e 0x97462e4217842e 0x1c0c3ed8c5c84bb) (w 0x3ce07780f290db 0xf2423c89470955 0x251e0b7846c8957 0x13ec38183c90c7e)) (q (w 0x3a46214c9f8d36 0x196c3848c9f0606 0x1c0437f84ab0e0a 0x13ec27f85010e06) (w 0xbba255c69b0d62 0x1d8432d88470af2 0x251264fc7090d8e 0x169c3be80130956))))) (q (q (q (q (w 0x1d8436387090e0e 0x329c5e1879e994f 0x327c181863f02de 0x327e3b087090d8e) (w 0x1c0a053c0a70b65 0x11c40d182311716 0x1e2427086ff136a 0x1c045e2879f0332)) (q (w 0x1df464f81d503b6 0x1c2434d86b10e0e 0x1b1c00987610956 0x8e40d182a28b67) (w 0x2d62112c221044a 0x15c3018b8b82ea 0x8841228224978b 0x1ac45c5860300ae))) (q (q (w 0x6941b542258cb6 0xa8c2de85e50bce 0x1bf41118239047e 0x8fe2af851b0cf6) (w 0x7640d0819d04d5 0xf6c5d1419d83ae 0x1c0c0ce823f0c06 0x1bac13485a50b52)) (q (w 0x15e4358867b0dfa 0x276a0cec1db03ae 0x1d4a0cec19d108e 0x2974071853f06f2) (w 0x27462a82e10ada 0xc0c31f816f0272 0x89432d8847033a 0x1c243b084ab0b66)))) (q (q (q (w 0x676009869b0d8e 0x23441a884b314e5 0x31f437f82f90a7e 0x1c0a0d0c6b10ab6) (w 0x26d40d182311086 0x2e2c3c486030dfe 0x2f140ce879f0332 0x7540ed87010342)) (q (w 0x1a6c35885b3044a 0x1d84255865b0e12 0xbc20cec6c70026 0x196c3848579108e) (w 0x68638286b104da 0x1c242d38c6b1289 0x13842388c2a83af 0x1c245fb81d70332))) (q (q (w 0x75e382826d18d6 0x1ac463589450e11 0x11b4205885683b3 0x52c17080df08d2) (w 0x4e409a809d18aa 0x7642d48703108e 0x75c3838bc50e12 0x76c38086b103aa)) (q (w 0x1a6c32d84ab0342 0x18fc1818c428343 0x6843cf8841108e 0x1b1c32d819d0e0a) (w 0x1d8438480130d62 0x6761dd87ae8027 0x4e3b0831d0025 0x68602d80590b71)))))) (q (q (q (q (q (w 0x28ca0ebc16508d9 0x904381860302da 0x315432d41d98486 0x8fe0ba846a844b) (w 0x15b2134c3c90a2d 0x5cc234426b85c2 0xdae19280128547 0x196a1bccc9d0e05)) (q (w 0xfc59344ab864e 0x2a342d9c4e110c6 0x82426f45bd8712 0x13bc52445e783fe) (w 0xf62277c5150a2e 0x17121e9c4ef07a6 0x1a6a1ecc25b04ae 0x1d2a3a9c013064a))) (q (q (w 0x152c3824761813a 0x211e057879a9087 0x11b24edc4a71725 0xf6c3108a3382e2) (w 0x27cc1998603059e 0x327438183010b56 0x1c1c36d86c70e12 0x114c4e64a498ea6)) (q (w 0x23361e488cc939b 0x12b4539ca290add 0xf2c0b6846c9747 0x112c34186fa978b) (w 0x8c4447837d0712 0x1c2436383c91316 0x2e8c00983270cb6 0x1b1c38483010b56)))) (q (q (q (w 0x1c241bc8a490db6 0xdac34d86db0d8e 0x196c65189a28463 0xdac34d81db1312) (w 0x1c2436d86c70df6 0x316a1b5c2310e02 0x5b41f4860303b2 0x18fc2298469088a)) (q (w 0x76c62080e701d2 0x1b6c36387090602 0x2bba0ecc2310e02 0xf6c401851508e6) (w 0x90c30182bd0e06 0x268c4f983330472 0xc042d585790e0a 0x292436d86c70e12))) (q (q (w 0x8c6118870109fe 0x1d4c11881d90955 0x180a0ecc01306d6 0x29d2118c24310da) (w 0xc9c009436b84f6 0x12ae0b8846886f3 0x7640e983790cb5 0x14f432641d98db6)) (q (w 0x201438d43798c92 0xb1419947538eee 0x15d42bb870c8eef 0x20162b987109007) (w 0x26262a785550e65 0x21922ebc5d704e1 0x15c4f149f38482 0x29d62588c5c9493))))) (q (q (q (q (w 0x1072508c4ff1421 0x175a577c343068e 0x1ae22ebc17d00fa 0xd46104ba393c6) (w 0x2012610c7e90cc6 0x15cc39348058aee 0x19e43604c2b8aea 0x327e29d8bd098fb)) (q (w 0x328e296852f05f1 0x99c4b1c55d12c5 0x8341038ba8994f 0x32b627b870e9957) (w 0x1cd2657c05313c5 0x201640287150afa 0x1b02658c05b1359 0x156435b4cb38aea))) (q (q (w 0x96c28b4cb58aba 0x198a65bc3cd0972 0x186a65cc65315d6 0x187a3bdc8510ef6) (w 0x1852451c8511146 0x32ee2088c55014a 0x2c6a65ec1e716c5 0xb742b64b1b8016)) (q (w 0x1ab452485fe997f 0x330654484d89493 0x21da661c09b01c1 0x96c49d48778a02) (w 0xb143b74cc584ae 0x183c16285fa998f 0x332e33c86ba9993 0x333632383090e61)))) (q (q (q (w 0x333e32380eb0e1d 0x15ba668c5730e09 0xc245514cd39046 0x1b7456186569547) (w 0x335e074867899ab 0x2d962cf859b16c9 0x1c5266ccc270cbd 0x15c3bc4cdb8af2)) (q (w 0x1de410c89a299bb 0x15ba66fc5850b4a 0x2ac3594ce1895a 0x26e42f94ce38df6) (w 0x339e0298a8e99cb 0x33320c4c1030311 0x24ea3b7c3330ede 0x1408e4ce9851e))) (q (q (w 0x11e4405411d8006 0x15e43684ceb8e86 0x2f042b64ced8e62 0x33be07b86aa9783) (w 0x336a678c24118b5 0x12c428b4cdb8b0a 0x331e2d78cc699e7 0x337a12dc25b14e9)) (q (w 0x16c44574a758b56 0x26ce27f89b299bf 0x210e4c488430e0d 0x2eda057c0af0ba1) (w 0x15b24c4c55b0aae 0x1c925dbc2dd0a82 0x1caa67ac7310aea 0x160640187150b02))))))) (q (q (q (q (q (q (w 0x1c3a401c40b01b9 0x171267bc7310aee 0x1efc384430f861e 0x1bfc2ad86b08f7f) (w 0x155438f4cb5996a 0x197a403c8070dfe 0x149a67cc6670a9a 0x24c267dc26d07be)) (q (w 0x1f2c2d241c38386 0x33f62a0856a9263 0x2c6a67fc57f0d85 0x155c2f04d0183fe) (w 0x2754003800b001a 0x19942ab86529a07 0x155c2a986b69a0b 0x341c62486bc9a0f))) (q (q (w 0x1b4c2c187269893 0x2ac1554d09988e 0x34362bd872a9a17 0x343e49d800d02f1) (w 0x344636a85830e51 0x344e33085830ca9 0x5e260ecc1d0cc5 0x15e43674d159276)) (q (w 0x160c2ba86d69a2f 0x1aac2c186b89a33 0x1b440ed87249a37 0x1b5c3bc86689a3b) (w 0x19842ba86689a3f 0x348e2a9871a9a43 0x1e8a692c57f0cc9 0x262432947a399b6)))) (q (q (q (w 0x15fc2bc87349313 0x1b5c2b986d299b7 0x15dc3024d2799b6 0x34ae2bb870a9a53) (w 0x1b1a694cd290c21 0x53c54741e383c6 0x16143694d2d80ae 0x15fc3884d2f8afa)) (q (w 0x1872697cd2f0d92 0x1892698c6230b0a 0x1aaa699c61b0ab6 0x345269ac6b30b0a) (w 0x18b268ac00d1806 0x284a69bc54f0146 0x17f269cc789040a 0x153c2e24d3b80ae))) (q (q (w 0x1bec2ac870a9a7b 0x1c4c2a786fa9a7f 0x1c0c2a7872e9a83 0x345e68c8d169a87) (w 0x2fd26a2c3891519 0x343439a4d4790c6 0x345c3954c2b9856 0x2a543c54d0d9a32)) (q (w 0x346654a85488f17 0x1c5268fcd1f0e29 0x1b526a4c6d701ee 0x1d26a5c6cd0a9a) (w 0x3dc2fe40498092 0x4dc09980570c0a 0x304063818680eb 0x152c2a6871e9a9b))))) (q (q (q (q (w 0x35462a987329a9f 0x183a221c1050885 0x192a6a9c60d0a96 0x2f2e36a87371796) (w 0xcec4fd8c8b0f59 0xd845438765074a 0x354439044c18982 0x152c39747659a9e)) (q (w 0x353e2a9871c9917 0xd8419d840512a1 0x35560f784e09aa3 0x301600580071809) (w 0x2dca6abc28f0501 0x9660c982590962 0x19026acc025036d 0x126a6adc9230e96))) (q (q (w 0x30520d5c1ab0396 0x20146158a211696 0x30560c184e09697 0x196a6aec5730e11) (w 0x15643804d5f8aaa 0x15643814d618e36 0x156431f4d638e3a 0x7440164d658c86)) (q (w 0x2fbe0368bee805b 0x305a636c21318d9 0x2dc4104145828a 0x305e14e8cba9043) (w 0x236262fc55d18bd 0x245a548d98b5a 0x20b62bc882c9697 0x2292241c4830951)))) (q (q (q (w 0x160c5e644a98afa 0x121624284e6914b 0x325a273c16916b1 0x167c10f4bcd869a) (w 0x32ee0ab8afa843f 0x33ea634c15718d1 0x13f44294cfb8afa 0x24ce2b9893290a7)) (q (w 0x23620a2c0870289 0x2d2c69348d989f2 0x12a62ae84a89697 0x33ea4f9c5af13e5) (w 0x95c1e94cfb8aba 0x15ee2bd885287a7 0x2c6a429c4611365 0x153c30749b3840a))) (q (q (w 0x34f45f94d678c06 0x34f6122878097e7 0x17c2105c20b0cb9 0x18726b4c60f085a) (w 0x18126b5c62b0afe 0x19926b6c5fd0b0a 0x34f26b7c65b0aaa 0xc0c5fd4d3d80ae)) (q (w 0x35c6076864c97f7 0x19326b9c1530be5 0x19a430887151a5a 0x249e49386149a5b) (w 0x35d6334814d0c99 0x35de331814d0c8d 0x35ce493814d1ae5 0x20ee36b883b0d9d)))))) (q (q (q (q (q (w 0x1c2a6bccaef0dd5 0x199a6bdc64301da 0x13f438f4bcb9796 0x13f43914d7d8e4e) (w 0x112c4134d7f8e56 0x360e0338bf49b03 0x396236837701c9 0xdde36784fd0d99)) (q (w 0x361638584fd0e19 0x18a26c3c0570c11 0x8ac1da4d779aee 0x7142604d8989be) (w 0x13065438b1d166e 0x18c26c5c3ef0881 0x82e32a86610416 0x18e42fe8c590d91))) (q (q (w 0x10a44078b2898b3 0x1c2c66e86cc9b1b 0x337628086070cbe 0x17d23c1c7830cc1) (w 0x35cc493863102b2 0x1b4427c86cc924f 0x349669286549ae7 0x19726c7c57f0da1)) (q (w 0x19526c8cc4f1876 0x13e43904c5998b2 0x60c5f84d938e5e 0x1f1606087c497e3) (w 0x6da6cac2cf17b1 0x1e2c68c82bb032a 0x17ac27c85da9b2f 0x366e20485349b33)))) (q (q (q (w 0x36761c489c31411 0x2a626cfc05d17e9 0x2f44234da1820a 0x2be05a80ae908f) (w 0x19fa05ac05d1555 0x11ea6d1c6730b0a 0x9ec1fa85391126 0x369e13382f09b4b)) (q (w 0x1b72609cc130ea5 0x1c3a6d4c6c30b0a 0x16d26d5c6d10b0a 0x13f43704dad8712) (w 0x10c54e4daf8dbe 0x176c27e864e953b 0x6440c28bda9b63 0xe6c46a4db3830e))) (q (q (w 0x36d64e383b10696 0x3826dbc30117a1 0x3344384437386e6 0x36e642b83b099a3) (w 0x19826ddc3891829 0x16d26dec65f09fa 0x14e26dfc0410072 0x2d26e0c08d011e)) (q (w 0xf346484dc3879a 0x371606088f89923 0x29346e3c3270f3d 0x2f7442081d89b93) (w 0x29340978463063e 0x2f4c3d84dcb9b92 0x90c4d187b09b9b 0x11a407e814b1b9f))))) (q (q (q (q (w 0x19545ee84531082 0x12b419387e10cc6 0xc940d983650942 0x29346e4831f1b96) (w 0x52c4d186689b93 0x11a40b685f50482 0x372e42080fd08a6 0x1f826e8c3e90235)) (q (w 0x372e32a8bdd1b96 0x2742146c28d1801 0x118c0ec4c018b2e 0xc9c5ee8dcb1082) (w 0x90c6004dcb864a 0x374e31886631803 0x118c31f8c010e05 0xc7c6e54dd39ba6))) (q (q (w 0xd745188a709b97 0x303c214843d07c6 0x37246e580c7084a 0xc7c193811c9b93) (w 0x118c3804dc99b92 0x205431f4dcb8cc2 0x78e23181e30d8e 0x2056223846512cd)) (q (w 0x22340a58dcf0cc5 0x373c152888e9b9f 0x22342ee88150332 0x26d407e81d908c6) (w 0xc943f08dc90632 0x29f448042a5864e 0x108c33448158712 0x177440a8dcb1b9f)))) (q (q (q (w 0x12b423884630cc6 0x128425181d90966 0xa940d983650632 0xc9c19287e11b92) (w 0x265c45942a5863e 0x10a41f1835d06a2 0x372415280c7084a 0x31c34f42a59b8e)) (q (w 0x1d1a152c2a506bb 0x206431748b3859e 0x206430a4dc98e6e 0x2066231814b02d6) (w 0x217c546836508f9 0xd426eac0030712 0x2f726ebc11b15be 0x206647e888d1032))) (q (q (w 0x375c40c87fd1b9d 0x1fe423d89b50cbe 0x118c33182431b96 0x128c2388dce9033) (w 0x198c40c81b306ca 0xc943f080fd054a 0xc640ec84630bba 0x235240cc3271b96)) (q (w 0x22241be881111ae 0x168c40c896b0792 0x372c0ed82a50b3a 0x177419383250fc2) (w 0xa9618c81d908c6 0x17c2fa82410f05 0x3f42d182a500a6 0x118c19383250fc2)))))))) (q (q (q (q (q (q (q (w 0x3732152c31903b2 0x6cc1b284a1094a 0x90c3b183e908fa 0x198c1dd87ab0236) (w 0xe246a2896b12ce 0x7643f08463054a 0x168c18c832501fa 0x1222152c3270006)) (q (w 0x2e72209c5a30826 0x2f8407e448989ca 0xd7418f82a48f07 0x206608d8966854b) (w 0x197a152c2a51b8d 0x19a2444c70b08c2 0xa9246bc71508c2 0x2f8c31c42a586ba))) (q (q (w 0x19dc2da4b9d8b3a 0x198c2e882430716 0x7643f084630bba 0xc6418f832501fa) (w 0x11ec1b582a51b96 0x5143534677864e 0x7646a28463030e 0xa9418c831f064a)) (q (w 0x118c4d185dc828b 0x764636814b17c7 0x1ec418c888d01fa 0xc7c6cf80650fc2) (w 0xa946d6814500ce 0x1fb45e841458cee 0x3f403789591b9b 0x1e9429d8901111a)))) (q (q (q (w 0x114c18c8327131a 0x112429a844b0f56 0x9ec1fa8a0910aa 0x167418f8d45030e) (w 0xc941c482a51b5a 0x11d42ee47a58cee 0x31b415d8463057a 0xc640db80fd03b2)) (q (w 0x14bc27a87b10326 0xec3f0844909be 0x36fc18f8d471b3e 0x5143d2806700ca) (w 0xa946d68389136a 0xadc29c41458cee 0xfbc21283ef08eb 0x1e966e68b9c8cef))) (q (q (w 0x137c29a8bbd0d19 0x113c1a882b70566 0x61c1c78c330882 0x11ec45e88bf084a) (w 0xa940a283ef0cee 0x1744230867e828b 0x1c3c23086628cef 0x1b2469e86048d1b)) (q (w 0x22f6230870d0d3a 0x194634e84610ca1 0x2bb234ec03d076d 0x118430a495987ca) (w 0x256423a4b9d8c46 0x234a4acc1451b8e 0x1fda5dec3e5083e 0x46c121853f0eae))))) (q (q (q (q (w 0x3f432885350296 0xc9415b846908ce 0x11ec1c68bbd0632 0x30433b859712b2) (w 0x2f45ce868d054a 0x1d5e0a28dc7018a 0x5bc0ba88bd0415 0x1a745de49598ca2)) (q (w 0x23ec619c11b083e 0xa9406086770eae 0x11d40a28dc7018a 0x11b44df817688eb) (w 0x14d4204811b016a 0x10841aa8319056e 0x11d423d838d177a 0xa9406086770eae))) (q (q (w 0x5146e380c5017a 0x11d61f28c32856f 0x1e023abc53f11d5 0x22f43308655183a) (w 0x1b2245ec6510d1a 0x17445e4c3388c2 0xed418f805300ce 0x19dc1f28351070a)) (q (w 0xadc45482a5117e 0x2a7c21281451b8e 0x371c15b88bf0cee 0x46a45ec2a5028a) (w 0x25dc2124d3d941a 0x11ec1c68a9d09be 0xa9445f8677117a 0x371c15b8d3d1152)))) (q (q (q (w 0xfcc29c4145828a 0xc9c0a242b784f6 0x1e6c23185d0828b 0x1bfc231865e917b) (w 0x1c0c231866292ef 0x36b624480fc9a8f 0x371e07e8dd30fc1 0x1ff441884130ac1)) (q (w 0x1fe423184a70cca 0x1f8421187b08827 0x76423185dd0ffa 0x51418c831f064a) (w 0x2a0c6e58d4712ee 0x108e3cf814508fa 0x158600481151691 0x10925a3cb470891))) (q (q (w 0x3f25a4c8a916fa 0x162418c831f1676 0x13942ce85970a7a 0xa9432785eb0f4e) (w 0x237646e84409677 0x119c5bec11b07c6 0x3f460087fa9b9b 0xc640a581770766)) (q (w 0x108444680bd0876 0x17bc1b888a90786 0x113c2298a4f14e2 0x1e9c59d86331b9a) (w 0x51415285e10bd6 0x1fee21187c50846 0xc7c4acc9591b59 0x2cee19288890ca2)))))) (q (q (q (q (q (w 0x300638684610cc1 0x235c3468b3b101d 0x19dc0608b491802 0x2cee21187fb054a) (w 0xd3c59d8a710fed 0x19dc06088a91692 0x108c0a282a50ff6 0xa943e28dba8ff7)) (q (w 0x1fec211814508fa 0x36b61928a8c9677 0x3045a48383063e 0xa943fd8b3b0cee) (w 0x1fee211814508fa 0x111c1f18039174d 0xc640bb4b3b8fce 0xe2c59d84229b77))) (q (q (w 0x231c1a84b3b8ff6 0x1fec1c584230236 0x2cee59d844f08a2 0x141a3d2c59d0f49) (w 0x1cfa6e7c5a30b2e 0x139425385a30b2e 0x1a3446b88890fee 0x199239fcb3b1802)) (q (w 0x235a6e9c71108c2 0x1a343fb873f1b02 0x2cec60081451ba6 0x1294159856e8e7f) (w 0x119c21283bb134e 0x29c42728409080a 0x300439f88eb11ae 0x2a6c34688890b2e)))) (q (q (q (w 0xace0a28b3b0846 0x13641de8b4109e9 0x2a7c211c86310ba 0x11f43fd82b3071a) (w 0xd4c4a74145828a 0x16742d184c88567 0x1cfe08785c88993 0x7620a2c3270289)) (q (w 0xc7c18c80fd17c6 0x2dec0a582390f62 0x24dc4f78797069a 0xa9445e838b0f66) (w 0x1fee3cf81450792 0x112c33288310f49 0x21c6cb47a588a6 0xfd46d2847b0a6a))) (q (q (w 0xa943d2836b04f6 0x118c07e87b10ff6 0x223c18c831f03b2 0x334a3d2c79f028a) (w 0x2adc25b84eb173e 0x2f3c52a8a67179a 0x223c22783510f4a 0x118c3cf83c91322)) (q (w 0x51418c831f03b2 0xd545fe47a5864a 0x114422783511572 0x1fee3d28145111e) (w 0x11d621084750ced 0x19de18f8c330bb9 0xd5446a83a31279 0x27f421248639b6a))))) (q (q (q (q (w 0x20aa49ec4030812 0x25bc1da851500a6 0x218c49e8ab7132e 0xf242d18c0103b6) (w 0x19dc44783250ca2 0x20ae0a287a50ff6 0x2a6c060838d1b65 0x23524fec8a91572)) (q (w 0x16742cb89fd10c2 0xc04447844b0792 0x1fec15288d70cee 0x5143d2831901fa) (w 0x5b43f146779056 0x1d32430c355170a 0xed44fec51500e6 0x265c4b78a9f8682))) (q (q (w 0x19dc49e886106a2 0x1fec3cb888f1056 0x5141e482a5064a 0x95c02441458f4a) (w 0x512005c05d0016 0x22d42234049864e 0x1e042ee41458716 0x1f8407e824303c6)) (q (w 0x351c18f83250632 0x24041db8dcb00a6 0x114c3d8835106ae 0x1e7c2338451089e) (w 0x177644781e38092 0x28d41ab819915e5 0x1774228844f06a2 0x78e024879f03c6)))) (q (q (q (w 0x78a2eec0651555 0x61c58e41e3864e 0x19de1b08ad515ee 0xd843d2c3b7007a) (w 0x78c02482a50f5a 0xa96121850683c7 0x46a3fdc3c903c5 0x118c301482b87c6)) (q (w 0x21866a38245183a 0x268c49ec4630ca9 0x1b1a59dc0fd03b2 0xf8c19d46c7927a) (w 0x24f602481e30236 0x1cec25084a517a5 0x10a419283190572 0xd8449e868d11ae))) (q (q (w 0x1243fd83bb0b46 0x247a024c1e30796 0x52c44642b987ba 0xc6439d8b3b123f) (w 0x351c3d88325063e 0xf2c3fd80490f3e 0x26f408d404983c6 0x126193804883c7)) (q (w 0x3f23fdc14b15c1 0x284626493d82e6 0xb1449e861495c3 0x118c32984150592) (w 0xea44c044158092 0x194c23186b09303 0x118c3324b3b8092 0x118c20a86649683))))))) (q (q (q (q (q (q (w 0x105602480130d8e 0x132627284730991 0x1f8246ec8dd08cd 0x141443084a5093a) (w 0x13942d185970f5e 0x14f45a0449d9a8e 0x22f2282c7b117ee 0x22041d4849d893a)) (q (w 0xf2c1dd87e70882 0xf246e68dcb08fe 0x158445e488188ce 0x15825a0c3650752) (w 0x2d0424e45618716 0xf2c1dd888107d6 0xf246e5847f0236 0x12766e6856108ce))) (q (q (w 0x1c14264889f028d 0x119c1e48d470826 0x372c3fc85050f62 0x105423441479b9a) (w 0x1ec40a38977093a 0x3f20a3cdcd0ff2 0x21842cb831710ca 0x61c42f806b0fc2)) (q (w 0x52c20a8a211682 0xf2459d83cb08d2 0x37340cc8a0908ce 0x1fe40a38a8308fa) (w 0x37343d884670792 0x1e6458780fc828f 0x1b1c23181db0bea 0x1102209c0490026)))) (q (q (q (w 0xeec2d185971302 0x12761e48d4709ca 0x132630184630be9 0xcf4430c75101f9) (w 0x221c432c56d057a 0x351c2cb849d07d6 0x1ec41e584c90236 0x11fc0a384690296)) (q (w 0x119c1e48dcd1b96 0x118c3fe891a893b 0x22066e580490026 0x227e19083171b8d) (w 0x11041be8881020e 0x1ec41e48d47088a 0x25dc234814b08ce 0x23aa083cdcd093a))) (q (q (w 0x127408383eb110e 0x119c08d83c90786 0x2192083c1471b9a 0x11a40a58107152a) (w 0xf246a38597028e 0xf2c6e684c90236 0x1184359410788ce 0x22220a3c0490ca6)) (q (w 0x19da24ec4e5103e 0x207e3d6838d0ece 0x219636484610ca9 0x168426082b90675) (w 0x41c6e9879f0b3a 0xb1449e8b9c8573 0x158c440c1470592 0x16842cb8469127b))))) (q (q (q (q (w 0x14f415c8889094e 0x1a343fb8dd311ae 0xae608384670792 0x118630284610be9) (w 0x15b401080d90191 0x354456a8b1d0852 0x26063cf804906c2 0x68c328832110c9)) (q (w 0xaf4419826d1626 0x2744d384a50ade 0x11cc29d8405084a 0x13944c0888911d6) (w 0x374c2cb8c0108fe 0xeec53288d7028e 0x20ce3cf811b0d1a 0x3f419b8ae7112d))) (q (q (w 0x6c45884d7067a 0xaf406c84930192 0x2604214856d0ad2 0x165c1b08d5115aa) (w 0x26060a5879f0092 0x269e4448b25028d 0x101421083a90ed1 0x20cc4c0847d11d6)) (q (w 0x11a444783cb0236 0x1e7c15c846714ca 0xfbc46e4107820e 0x118c31042b9820e) (w 0xb1407e81730c2a 0x22f2164cb3b0592 0x5160a28a0912ce 0x11c420982f51375)))) (q (q (q (w 0x16742d1891b099a 0x11041be8d4709ca 0x46c0a583e9088a 0x41c23384690796) (w 0xae46e587b1111e 0x132440b87e08827 0xcfc039822f01fa 0x89660b82248ed3)) (q (w 0x512419c3ef0ec5 0xae40cc87631ba2 0x19da0a2c1070826 0x6663d689c5070a) (w 0x1d5c3fb888108d1 0x1e7c08d83e50676 0x41c23383c90786 0xf2c23042b9828a))) (q (q (w 0x2182209c14508ce 0x165c234831b0296 0xae44d386510826 0x1a341f2809d0676) (w 0x119c1e4811b1a7a 0x41e08381450f3e 0x6d20a2c47d1385 0xdec400822d002e)) (q (w 0x8b625785170942 0x113c2288b1706a1 0x2bfc36b42b9820e 0x4941a844138c9a) (w 0xae43d5810688c3 0x18fc23186308573 0x218615c810708a6 0x1e5c20a83170f05)))))) (q (q (q (q (q (w 0x21843d8844b0b3a 0x105615c81070a0a 0x41c3d582c908d9 0x230c4bb42c98572) (w 0x351c28285a10b2e 0x20bc24c48bd8572 0x22f41ab890108fe 0x165c28284150592)) (q (w 0x11441a887ab0b42 0x105615c8107089e 0x227c3fe84630025 0x124554837d1236) (w 0x351c25d87b108a6 0x25dc236814b14aa 0xdc44808dcb0966 0xd4420a87f911c6))) (q (q (w 0x41c3d5844f08a2 0x10ec3d944158572 0x103c23d8371131e 0x118e2278451146a) (w 0x9e41b887690f1d 0x1e5c0a584631202 0x113c22883510f56 0x1fe41648415020e)) (q (w 0xc5c07e42c98572 0xc0c18486c708c7 0x1394430844b113a 0xae43d882c91a8e) (w 0x126615c8dcb020e 0x11c41a9894f12ed 0xe244d8890113f2 0x11441648d470932)))) (q (q (q (w 0x1fe420a81070f56 0x73417242c98572 0x15bc2b4829501b6 0xd5c25982b106f6) (w 0x29ea0e6c46d0092 0x1ec4225859d0b2e 0x126615c81070592 0xc6c18b83390099)) (q (w 0x18c264404d9716 0x3f4121824b0fc2 0x24ec6e78239009a 0xe2c29885390a82) (w 0x114c1d883b70876 0x73423d84f108da 0xdc425287ab082a 0x351c27284990976))) (q (q (w 0xb243d88dcb156e 0x41c227845106a2 0x10ec1d9404d8572 0xac429d8782839b) (w 0x13448083710ad2 0xd4443082c908da 0x113c15c87b10f56 0x41c225859d08a2)) (q (w 0x1eb41cc89c4809b 0x1e7c08383c910c6 0x209c34642b9809a 0x1fdc2258c010572) (w 0x13408388d71ba6 0xe8c3d688d48593 0x207c4bf43398732 0x112c2ce85970792))))) (q (q (q (q (w 0x41c46b853d0f3e 0x11b220ac04d0fee 0x1342d08597127a 0x14f440f8889094e) (w 0x105434687f711ae 0x374c3cf8a9b0592 0xea40a24499809a 0x46c20184210676)) (q (w 0x2a6c16484150932 0x1346e9879f020e 0x16842cb85628593 0x194224cc4a7082b) (w 0x12ee0268c0112b2 0x194425d848908c5 0x2b2c0c283b500ce 0x14ec298853307e6))) (q (q (w 0x41c46b8881082a 0x2224253847b1802 0x1e7c16487670332 0x1343fb82b90d1a) (w 0x1343cf8ac708da 0x235c19d849c8573 0xf2408d868d07ca 0x165c60082b90776)) (q (w 0x1e7c16487f70b46 0x68c32842b9809a 0x2c0c1da888300ce 0x14d423884d106a6) (w 0x102447d84250842 0xce446a835107ca 0x207c4448767028e 0x1e7c16482b9020e)))) (q (q (q (w 0x2b2c4e14415809a 0x98a231c8fb131e 0x98e0a385a10b46 0x1226026868d094e) (w 0xc8418d8b3110c9 0x11c4244849d8ca2 0x26fc444841508c6 0x165c0a58881103e)) (q (w 0xae43cf82c90fee 0x1056236804d020e 0x2ba4454876708e9 0x1e7c164841506aa) (w 0xacc4444415809a 0xf9423884790842 0xf0c08d868d08c6 0xb2415c84150792))) (q (q (w 0x1343cf81070fee 0x102455389508567 0x16842d182bd0ada 0x293c2528dd308e6) (w 0x41c026879f0566 0x127402682628573 0x11b40a585970572 0x22246e98473137e)) (q (w 0x41c52784a51802 0x1e7c15987670332 0x302c4754263809a 0x16842d18b388573) (w 0xb2411786508593 0x1ecc1da851506a6 0x22240a383990746 0x6640838921094a))))))))) (q (q (q (q (q (q (q (q (w 0xb26026879f0ece 0x1d7220ac8fb020d 0x1a34475846389ca 0x98c20a83510592) (w 0x165c3b3819908f6 0x1e7c159844b0b3a 0x134600810711ae 0xe641d184d88333)) (q (w 0x1372131c40906a2 0xe641d183b513fa 0x10841a9848c8593 0x194416483510806) (w 0x1d9c23681470b46 0x66440f847d1112 0x1e7c1598a4f094a 0x1452164c107009a))) (q (q (w 0xe641d184159b12 0x18c1298a6288e7 0x2419e817705ca 0x15b406c80c9005a) (w 0xd442018409084a 0x293c25c82c908e6 0x26fc083846d0092 0x1e7c15981990ece)) (q (w 0xe8c54f402d809a 0xd4c44142c98732 0xf9447d842108e2 0x19440d182c906a2) (w 0x1d9c2368147020e 0x1343cf881f1112 0x14d223ac199005a 0x1024212856d157e)))) (q (q (q (w 0x11cc190835107ca 0x41c024802d08ea 0x1343cf82b30332 0x3f459a84ec805b) (w 0x1d34328817502e2 0xe8c1da84df0466 0x23ac20483510732 0x207c3b3802d0d1a)) (q (w 0x51c08385970332 0x1343cf846d0296 0x5ac5c2402d8566 0x6663b380c8828f) (w 0x2a6c57488a9028e 0x41c024846d005a 0x23aa016c04d0f3e 0x11ce20184090676))) (q (q (w 0xf2423ac3c30236 0x1e7c159802d0913 0x4f4016c107009a 0x17ec58786aa809b) (w 0xace0ae85f0820f 0xb224ec31d0059 0x14c3c043138626 0x56c0af85f28977)) (q (w 0x58c3bd88128993 0x137601680490296 0xb2278c7370c96 0x168651b85058652) (w 0x301c3938b6d0e21 0x190a1bcc3790a7a 0x2f441848ccd0932 0x2aea1bcc59d06f2))))) (q (q (q (q (w 0x11341bc4499817e 0xde632387310e1e 0x1092159c2b30c25 0xb423685a38282) (w 0x18445f085f28ca3 0x1942346c59d16fe 0x119c19c83510806 0x3f42cb85a08673)) (q (w 0x11b40b2814b0626 0x3f43bd8339005a 0x11b40b180490626 0x2fc5a44339805a) (w 0x63c5f845a1805a 0x18fc26e87088ca3 0x3f40b083390166 0x22e4016846d0626))) (q (q (w 0xc8c009431388ce 0x1376191802c8673 0x2cc02486c78026 0x1da60a183b68ebb) (w 0xc4c01683551871 0x2cc01680490672 0x1e7e57f86d08f07 0x145a3d8c68d0c1d)) (q (w 0x61c32847e1909e 0x1fde0878a1e8ca3 0xa23fccc110e11 0x72628b837b0392) (w 0x1fea3fec8170d51 0x1240b380fd0ef6 0x17ca3fdc02d02c6 0x1fec18487f3102e)))) (q (q (q (w 0x5840a58b4d00da 0x59c07e877b02ca 0xc4c016804902c6 0x97c1fa818c8fe7) (w 0x1e3c09d84eb0892 0x17744628371140e 0xd341c4890104f2 0x286c3c1816702ca)) (q (w 0x18423c7c313005a 0x2d343f9806d0ffa 0x5940a583130f1e 0x58c0b380fd0ef6) (w 0x1da23c7c049005a 0x1da6189802d06ae 0x263c0a1843b0e79 0x1da423d834d005a))) (q (q (w 0x33323b4c7830626 0x3f40b0814b10fa 0xc242f9802d02ce 0x59c07e816502c2) (w 0x1a8c0c347f3805a 0x26c42ee89670276 0xd2c016838904f2 0x1e3c3b487830626)) (q (w 0x1cc41258dc88277 0x4ee09d84668d47 0xc4c01681431699 0x165c3f983328627) (w 0x59c07e877b0296 0x1da6024802d02c6 0x1a8a3c7c14304f1 0x5840a5868d0ed2)))))) (q (q (q (q (q (w 0x58c0b380fd02ca 0x1e3c18984f1005a 0x5843c1844b09da 0xb40b380fd02c6) (w 0xcda09dc4670276 0x4ec23643138ef6 0x13c659487388277 0x28f2346cc9f0ad1)) (q (w 0x1da601686a386c6 0x59c07e814b1025 0x1d1c31a4783805a 0x1aa23f9c5970be6) (w 0x1fcc3c186110e8e 0x5940b0814b0b2e 0x1aa6016816701fa 0x1b0431b853b13e1))) (q (q (w 0x1aa415e82c30ada 0x5842ce85970a0a 0x59c276844b01fa 0x12409d802d02c6) (w 0x7360e684208277 0x18fc38087f90e05 0x59c5a780fc8b3b 0x4ec23346a9805a)) (q (w 0x126c0df8bba8277 0x11b23c1cc3d095a 0x58c234413b8276 0x2b2c5de47f3805a) (w 0xd8419d867711ee 0x1da423283c3005a 0x2c0435d47f98276 0x27429b8267112a)))) (q (q (q (w 0x46c69e84030812 0x11ec09d83c90092 0x12406a877b0ff2 0x132419885f28ff3) (w 0x1242fd861108b6 0x1fe409d83c30796 0x1cba3fcc02d163e 0xde609d83c906f2)) (q (w 0x13241bc87510f61 0xf2c02485970ef6 0x116c58f80d50276 0xb43fc847f0982) (w 0x4ec22583c30792 0x1ec6201811a86f3 0xb41bc84ed0bf2 0x78c09d43798276))) (q (q (w 0x1aec3cf864683c7 0x58409d83c90092 0x2bfc2fe479f805a 0x165c19b824b0be6) (w 0x5840a5813b0796 0x17ea2cbc79f005a 0x1e7c2cb86bf10fa 0x52c09d83cb0092)) (q (w 0x187443586128b2f 0x1fcc3bd84dd0b2e 0x5840a5804906f2 0x2c7c1bc8469005a) (w 0x2cc02486c7005a 0x42408685ea86f3 0x43622d84688213 0x2caa2cbc13b0786))))) (q (q (q (q (w 0x1240f1847f0652 0x4ea363c769005a 0x10920cec24b033a 0x1014016847311ce) (w 0xf241e186c711d6 0xde609d83790236 0x1d72363c3910771 0x22e4234437986f2)) (q (w 0x183458786d28ebb 0x1fce3d5813a8f3f 0xde43f98b7d0275 0x191c19886288fe7) (w 0xcc602487310d76 0x1fe62f8884b0bf9 0x31323fdc3230da1 0x6742f847fd814a))) (q (q (w 0x5840a58330902f 0x205c3134331805a 0x6740fb86a8902f 0x1fcc00988170ff2) (w 0x1e7c083814b0092 0x18ba083c14b0092 0xcc408386c10826 0x41e024802d02c2)) (q (w 0x11120cec14b1785 0x119408d83e9009a 0x11a2026c13b06f2 0x4ec02681f78f56) (w 0xf24083404d86f2 0x136026813b0796 0x41e09d81f706f1 0x13740168b1f009a)))) (q (q (q (w 0x1340b18106809b 0x2d741a8404d805a 0x165c26488c8820f 0x11942768505112e) (w 0x1dec09d83cb0792 0x3f6024849d01fa 0x4ec01681411a79 0x46a07ec0fd08d2)) (q (w 0xf240f180fd0eae 0x215207ec13b0786 0xe244fc898d07d2 0x12407e80130166) (w 0xf0c1e483bd009a 0x108c54640fd8276 0x10a41b083a908fa 0x13401685050282))) (q (q (w 0x4c07e813b0792 0x5120f1c0490166 0x100c328833b071a 0x46c2d084690ed2) (w 0x4ec1e483bd009a 0x4c07e81e3028b 0x217a0f1c0490166 0x1944034833186ca)) (q (w 0x11f445c873f1412 0x3f40f183891362 0xf241de804d005a 0x13626e813b0786) (w 0x37407182930135 0x2dc69e81448137 0x58c02483230026 0x12609d802d009a))))))) (q (q (q (q (q (q (w 0x58c02481f70165 0xb609d802d009a 0xaca024c39f09b1 0xb44ec404d8992) (w 0x37601685a48167 0x1cc207ec8a30d59 0x1c5209dc5ad0b4e 0x6c21441459ae2)) (q (w 0x356a0fbc01f03c7 0x16a43974293805a 0x5442f942b38b4e 0xb44b9437982ae) (w 0x187c0a686568827 0x55430944238c76 0x13260168952893b 0x24d226ec02d11e9))) (q (q (w 0xf7406844ed805a 0x165e050874a8a0b 0x14522d0c5410f41 0x13ac5b546a99926) (w 0x1cfe28b85150972 0x179c3b4c39d1175 0x156c359479f8732 0x1fe625c82d68fe7)) (q (w 0x169601682b30b49 0x205e373854d0dbd 0xb1e163819f0551 0x207e38d855b0d71) (w 0x181a413c08912b9 0x16ac371484b8496 0x1244298484f8b52 0x156c35d48618ad2)))) (q (q (q (w 0x156c2fd48638e3a 0x4ee09d873690cb 0x1c7224ec1510939 0x7c426f486b8a9a) (w 0x22062ad80dc90fb 0x1b023f9c7f30e15 0xb421a48838ab6 0x22261eb846c886b)) (q (w 0x14e244ac3d71465 0x22762128b070112 0x1cba099c02d0265 0xb43ad486b90d6) (w 0x227e04e81328eb7 0x2222209c5850825 0x284099488982ea 0x1dc63b886e29147))) (q (q (w 0x1f5439b85af0dd1 0x1f5601689310b5f 0x127430a815b0c61 0x304433144238846) (w 0x19340a886e8893b 0x4ee159813a9177 0x228a159c02d0ebd 0x16ac36e414d829a)) (q (w 0x16a42c3475f8e2a 0x31cc5c448a389ca 0x230e2018d9a917b 0x10ca09ac02d0269) (w 0x6c42514433805a 0x39c09a41b186ce 0x213c5b486e89193 0x75e1eb81d6909f))))) (q (q (q (q (w 0x29623c8c02d0f21 0x5742fa48d78472 0x12e428848dd8c62 0xde61bc88dc91c7) (w 0x23760a5846d07b6 0x23d62a885570e65 0x23d435e854b0d7d 0x246e4fd845a91ef)) (q (w 0x4e209bc02d026d 0xb421b4139805a 0x106e016841a886f 0x106220ec02d0839) (w 0xb421c4419805a 0x24c601689a88873 0x26aa491c02d1245 0xb45e34935805a))) (q (q (w 0xf3e01683ce927b 0x35a11ec02d0479 0xb44e040d7805a 0x256601689e492a7) (w 0x320a4aec02d12f1 0xb44524973805a 0x25de0168c9a914b 0x2512499c02d1265)) (q (w 0xb45084945805a 0x25fe0168aee92f3 0x29d24c0c02d18d1 0xb449749a7805a) (w 0x1d60168074925f 0x10da016c02d1af1 0xed24d4c59106fa 0x199407589a919ce)))) (q (q (q (w 0xf243cb814b02ce 0x1c4422d86490896 0x1cd42d586e51172 0x19924d5ca55111e) (w 0x12e416f49c1863a 0x2716074813485bf 0x89432949d9829e 0x16ac36d422598aa)) (q (w 0xab43c949e58e12 0x27f6112841893f7 0x284636085ab0d59 0x286e39185ab0dbd) (w 0x106a50fc44d0991 0x89409b4a21814a 0x28f612a84ee946f 0x15bc2a081c71a29))) (q (q (w 0x226c25b82090ad2 0x179c28a4a63979a 0x16ac32b4a6589d6 0x54c2ff4a758cd2) (w 0x258e4b18a1094f7 0x15a4288853f1951 0x99c15689628a23 0x14fc2b68535057a)) (q (w 0x24dc1cc8acb08ba 0x12b422d89e514ea 0xab64d5888f0a22 0x100c2b688e50a69) (w 0xe6449b48e58a7e 0x58c19388e506a2 0x144425c84ad055a 0x298c236888f1356)))))) (q (q (q (q (q (w 0x17743d342ad9356 0x257c60145dd8932 0x23ec29f840314ca 0xb24075845d1352) (w 0x1d9c22585dd14ea 0x2e1428884b908da 0x223c3af82ad023e 0x50c69642c99356)) (q (w 0x265c3b483b500e6 0xb2423d8b9b06a2 0x1444256821308da 0x26ac447811f170a) (w 0xd540e4411f8b56 0x116c0b6816b096e 0x1ecc56584208393 0x29d407589a88593))) (q (q (w 0x35c22583290a23 0x1d9c0e4864d023e 0x223c156875f08da 0x2c455d45dd8b56) (w 0xa2403381770f4e 0x35c2ee83b5118a 0x7242d5864d023e 0xab44d5846d0ece)) (q (w 0x2a3c53a411f911e 0xa26029863b0296 0xed414484990f8d 0x504288428988da) (w 0x18ec14489971156 0x11b43b381c9023e 0x223c22589ab055a 0x175208fc3c90ebe)))) (q (q (q (w 0x71c1048b6f0b56 0x5061ea8bcd1136 0x64c0e389190a31 0x15bc2a081408393) (w 0x47c45c84b70ad2 0x1b3208fc88f1356 0x1e720a0c6430606 0xa2608f84b70562)) (q (w 0x1e5c19f876906a1 0x11ea156cc0311f6 0x145425688fb09d6 0x5bc23282b108ba) (w 0xab43cb82550ed2 0x47c16f82891592 0x223c45c888f1356 0x22e444742898512))) (q (q (w 0xac628d8a55055b 0x1a1436642df8512 0x144631286430cbe 0x19541ef844d12a5) (w 0x175632e86310cd2 0x175432089150c45 0x59c0b781730512 0x31422eec2df0296)) (q (w 0x1754342c1330e96 0x59c0b7828905be 0x177436448e58296 0x34431745dd85be) (w 0xf7c47280a30c26 0x5bc0b385d50bba 0x175616f828902e6 0x17542eec3190025))))) (q (q (q (q (w 0x2b2c18d8ae491cb 0x215c51880050012 0x59c2b6840507fa 0x117248aca5502ea) (w 0x245248cca310ed2 0xb7c4728425067a 0x15b2472c2890a36 0xff42028915867a)) (q (w 0xa2428d82df0116 0xc6c06b495f91ca 0xe44131891492c7 0x2403783b5132e) (w 0x258418d83190192 0x23940ba817302ce 0xb7c0b78b8512be 0xf244478a5108fa))) (q (q (w 0x17542ee82890a36 0xb7e02b813684c7 0x98a2c7c58f0c05 0x17433b4263862e) (w 0x219c39645d59162 0x6d425084a5095a 0xd842cf85930d4a 0x175430687ad0776)) (q (w 0x23d4635829d1892 0x354446f89948bab 0x1a7c00d83b7072e 0x312463583611536) (w 0x2c72433c8f5053a 0xd841c4847f15ee 0x90c11b80d691cb 0x12b439683370472)))) (q (q (q (w 0x554161847f09ae 0x341431584a30942 0x2ec00d80210dca 0x239434f88670186) (w 0xd8447a85930006 0x219e14e8c4918d6 0x1cb412583cb0c19 0x12942cf85930a16)) (q (w 0x1e84396847f150e 0x271c1dd88f51aa2 0xd3c4338677071a 0x3124635836112a2) (w 0x312433b838b053a 0x142e4338c6b053a 0x2c42472c38b11c9 0x19dc1c6847f0636))) (q (q (w 0xd84433850b0dca 0x142e14e8c4918d6 0x27dc47a8c650ba9 0x31ac001850b06c2) (w 0x26022eac29d1892 0x17543728429013a 0x1743528d050c1a 0x22c41b089f700ca)) (q (w 0x31ac14e8c490a16 0x219e0fb86768bab 0x31ac28588b10baa 0x35a285c29d1892) (w 0x100c6c645d58652 0x245619080d691eb 0x246a4a8c2fd115d 0x164c19b491b88a6)))))))) (q (q (q (q (q (q (q (w 0xa5614a82e492bf 0x5324cac153026d 0x246c234414d81d6 0x26ae528888e9353) (w 0x1092531c31f0da5 0x19940758505113e 0x52c3248711064e 0x119c23689bf1172)) (q (w 0x201c39a8a550792 0x141628586bd1356 0x10140ca81d11985 0x10942b6856f097a) (w 0x2f416c80091152 0x7460fb817700de 0x3043ff8a9b14e1 0x1af402e85e10f8a))) (q (q (w 0x1f160fb85050a16 0x1f14192831903a1 0x746282850b0d7a 0x5dc08d84051341) (w 0xf402e80bd0f5a 0xd8419d88670852 0x74628586bd03a2 0xf2c6a889a102ed)) (q (w 0x2cdc1db88e5017a 0x142c35e83611162 0x2f46dd47c583a2 0x46c4758405084a) (w 0x141428586bd0786 0x73454d489f8f8a 0x73623382b906aa 0x1f140e683cb113d)))) (q (q (q (w 0x4ca0e6c50503a2 0x26bc53141d181ce 0xea42f084430e22 0x1094210809d0182) (w 0x23ac2a28405185e 0x1af41e1811b08ca 0x18340b5862b0a16 0x2a6a3e2c50502da)) (q (w 0x227e23389bf08a6 0x46c3e28a0b0675 0x1b94306824b113e 0x52c0e6816f02da) (w 0x1994282872d0b26 0x11a423a846c839b 0x1d420e6c505039a 0x15b40a786e5057a))) (q (q (w 0x116420486491342 0xf2c08d84690c1a 0x1cb428586bd0b26 0xc9406b47518a0a) (w 0x1d463a8846c8f8b 0x1af244fc053026d 0x1fc2472c50b0632 0x268628586bd063e)) (q (w 0x2684457c8af0f89 0x1af42c988e50dca 0x52c282872d0a16 0x1af2282c6650ea2) (w 0x1a92472c50b064a 0x183405188e51302 0x5ac0b686e50c56 0x1c143a8850502de))))) (q (q (q (q (w 0x19220e6c665039a 0xc9c35e45059026 0x7360e687518a16 0x18aa472c7470d49) (w 0x55c39988b39166 0xc9435287510cca 0x73418c86e51aa6 0x268628586bd0b26)) (q (w 0x26840b588ff0c91 0xc9436986a50482 0xc643728d53063e 0x142c35e8593039a) (w 0x11a447a84249343 0x1a9445988f5817a 0x55c3998765064a 0x210c18c86e51aa6))) (q (q (w 0x142c35e8593039a 0x22ce4d087510cca 0x23d24d0c05d076d 0x55419b48f582e2) (w 0x18ac16787510cca 0x1b943b288b311ea 0x1af42c988430632 0x26ae0e687330a16)) (q (w 0x11b40b687f10665 0x26ac121872d07b6 0x23d43158155059e 0x22cc18f83250d4a) (w 0xc6437287510cca 0x7343b288430e66 0x73628586bd0b26 0x2a923a8c0c10ffd)))) (q (q (q (w 0x1fc62b682bb063e 0x1ffe1a885451205 0x32a459cc930e69 0x24a247ac0030012) (w 0x82448e490387e2 0x2cdc38242099336 0x26be27d80dc9357 0x4e2505c1cd01b9)) (q (w 0x26bc3524a6381ee 0x19240a789c094eb 0xf6c306846908b6 0x27060a5879d0b96) (w 0x1b4c0e684dd0e69 0xc6c35284fb062e 0x11a24e0c9c10e5a 0x16ac5054a878296))) (q (q (w 0x2a9e3728a9f8e6a 0x1994554c3c318e9 0x574324845b02ae 0x2afe30689c10dca) (w 0xc8c1948d2714e9 0x139c32481510cca 0x1b9439a85ab039a 0x172a53acabf1382)) (q (w 0x29d43968ac787b6 0x26ba53aca87157e 0x75c22d4abf8b62 0x1994306864908d2) (w 0x18ac0aa815f02b6 0x52c4e086e514ea 0x27060a9861e83af 0x10ca529ca530771)))))) (q (q (q (q (q (w 0x294542443387be 0x29d61e48208814b 0x4ca2bec57d01b9 0x8ac5354ac98846) (w 0xe2413c84e100e6 0x146c527888e8457 0x29ae42785af023e 0x24dc3af837d0865)) (q (w 0x294453584b71172 0x16441e4888f0896 0x16bc427811f0a36 0xf24427443393ca) (w 0x11b420185a28ebf 0x168e219875f08ce 0x1d9c3d485ab0f4d 0x2c4f2c75f0866))) (q (q (w 0x293c25c875105a6 0x168c0bb82c90032 0x11b4201842501b2 0x26fc23384090ada) (w 0x146c2198a550ebe 0x2e42785af023e 0x35c028825317f1 0xb94246819718ce)) (q (w 0x168c0bb800b1422 0x10942b680d90032 0x16541a784030812 0x129450d89bf08da) (w 0xb241a98a4f0972 0x146c2198a5514a2 0x119c42785af023e 0x1b40bb400b8ebe)))) (q (q (q (w 0x1cc0cb82dd1046 0x4c4126806e8033 0x1cc00c82e5001a 0x1b43ee8176801b) (w 0x151c14d819704be 0x5da00cc0730ada 0x6400682d9064e 0xed4039802b13ca)) (q (w 0x2c48c8351132e 0x1d9c23689bf1172 0x1d7c2338a4f0972 0x47c28d843314aa) (w 0x296a006c84f0b5e 0x97c212819701b2 0x19403383fd02ee 0xed4039800d0012))) (q (q (w 0x2c1a88919132e 0x26fc45c8a4f0972 0x29543af846d08ce 0x16bc08f851b0866) (w 0xc5f4400b909e 0x1ab2006c1f3139e 0x266c4c540199586 0xae5e7885706a2)) (q (w 0x1462b784b91581 0x310a07ec77b01f9 0xc9435d411f85fe 0xb2619386ba8537) (w 0x372219c16d08d1 0x15c09a448d8016 0x16560328c8e8a8f 0x1b222d1c55901b9))))) (q (q (q (q (w 0x372149c2930d0a 0x5544cf45af8afe 0x1d4669587228d0b 0x77e1bf85c303bd) (w 0x4ca1bfc5a901b9 0x1df406e4417882e 0x2c3a389148b87 0x20742e0475f865a)) (q (w 0x4d23bdc25b07b2 0x196a3eec65b0b1e 0xcb40e981d90646 0x1b6c18b85dc83a7) (w 0x1e7408641d383a6 0x20761938338821b 0x4d20ecc5dd03b1 0xc4418745dd80a6))) (q (q (w 0xc461908012861f 0x213e380855d0d71 0x180a148c29117d9 0xa442e2825b1976) (w 0x1c0c2c982fd1956 0x96e32d855b0fb6 0x642148c1d30fb9 0x32041ec8a7f011e)) (q (w 0xa4443683cd116a 0xc8c381855b01ce 0x15a2436c32101ae 0x273c02183b90922) (w 0x65c2a08a8103e6 0x14fc2b4498b8642 0x2a7458d83c1096a 0x11c465249cf83ca)))) (q (q (q (w 0x139412184cb0a0e 0x8145d487bf0e06 0x167c2c9819303fe 0x1b6c3be8cb50b32) (w 0x75419080d7062e 0xa844af41ff8026 0x180c12082df0543 0x262c0ff81f3139e)) (q (w 0x31ac3be8cb503a6 0x1b6c191865b0d62 0x4c19080d7062e 0x90411841ff909e) (w 0x14ac53042318472 0x1c0c12d82fb0f42 0x1ac4635877d196a 0x35c18b86db0646))) (q (q (w 0x96e0ff80130642 0x1882265c1d31405 0x1394599495f89ce 0x132c29587bf1486) (w 0x1df465a859f0b26 0x4c19083170db6 0x8c417d86b118d6 0xc5c36d832101ae)) (q (w 0x1df4358855b0026 0x254412d81ff109e 0x35c2c981d304b6 0x4c18b86db0642) (w 0xc1c1b6848283ff 0x141c28481bb060a 0x234427189b30b12 0x14ec29f83511982))))))) (q (q (q (q (w 0x2a0417c8a4b0e06 0x19ec23c8ca10f7e 0x32d42cc859f0b26 0x35c1188c6b0aa2) (w 0x4c18b86db0642 0x6ee3be86b10ab6 0x18fc2ce844d16cd 0x32043cd81890226)) (q (w 0x8c43d783bb116a 0x39c148884f0ab6 0xc5c36d832101ae 0x7fc43685030646) (w 0x31ac65a877d0376 0x62638480130d62 0x33f20ddcaeb0c41 0xc342e241ff85b6))) (q (q (w 0xa542b742318616 0x15d406e425b8ad2 0xa562ba837e8523 0x1a1216dc1d31641) (w 0x74c0dd43058486 0xc2e18b80128377 0x372186c3cb1465 0xb0c4af436d8ae6)) (q (w 0x6ec35844838c7e 0x6ee34d830b0db6 0x6ec27389cb0c7d 0xc2c36d800b03a6) (w 0xe0454b41bb8d36 0x132e1e083b5076e 0x14261a883571201 0x167632d81d3146d)))) (q (q (q (w 0x18fa0ddc1bb0e11 0x15dc37d845313a2 0x1b6c12180dd0e12 0x2c34d84fb03a6) (w 0x272a37dc1890616 0x2dc431f47af83a6 0x27cc38347af8f5e 0x16743d78708909f)) (q (w 0x1b6c19c81bb0b1e 0x1bec185800b0d36 0xce618b86da8377 0x6ea143c2870b6d) (w 0xa520ddc0130642 0x1ef4409429589ee 0x157e2af81d30db6 0x245a2dbc16b0219))) (q (w 0x27cc30146fb858a 0x1d1c30147af89ce 0x6ec38181d307b6 0xb1400583110d36) (w 0x21b618586db0d62 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,1572993),(6,8634112172069787893931),(7,657604719695413264),(9,117660227911766),(12,475423984568077760959764234271),(21,9187564045975697408212),(22,117655663566870),(26,1094503917570736158),(36,1058470171273437386),(38,702645114417717281),(39,544755278406032920444406988938),(40,1121528813937361065),(58,65893320006336896987029526),(75,64383048328715367900954771),(77,64078972100324597892792456),(82,4464630029828477083673),(83,117570471175457090184601610),(87,6752197464743073595422),(89,576527830633791543),(90,129206576095371),(102,963870386419859607),(104,562999986703556637),(107,1425454),(110,70376932425838),(114,55616786528941771397922950),(121,117570471193471488694116358),(126,1116998272919207993),(131,1058466323184025754),(132,8855279415932480438384),(134,16174547101),(136,986403780672577695),(140,120410617782426),(141,1736913),(142,981886983952621703),(143,4243043903368260198426),(145,14430126281),(146,133605361377481),(147,121508719665298),(149,1035928530884812934),(152,16174538905),(153,17594266632214),(154,17594266632206),(155,17594266599438),(156,17044175241230),(157,16644964481),(160,8486340029207381065789),(162,981870488995717147),(163,995415377906507929),(166,409857804741091353),(188,8966135553199758000274),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,117659958960214),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(204,64987437469562985115738258),(206,14698127393),(208,122406174417886809864421391),(210,194621209395299),(211,4612230989720387510304),(213,1040455771018895529),(216,1040455773166362759),(218,819750800968704134),(219,1035923583082487942),(220,1049465169229701254),(221,117659958911062),(225,126455515504777),(228,72846414752964527391187113),(230,16241320050),(232,85214298890262),(233,14362001441),(235,16241279009),(236,14362820694),(239,32039338462682140754927626),(240,10994736881380184383498),(241,118210788712583),(244,8043694749126906568850),(245,118210789040295),(248,837765199746654346),(249,1053937981860438154),(250,1053944578930204810),(251,14429577351),(255,1121529913448865973),(260,1121528813870252205),(261,579421831705627415874185322526),(267,34760712756848120325087279),(271,309520977762821076142776508458),(274,963870386419859479),(276,1121529914053157073),(277,581900130853547714323231867041),(278,8892371089404626256054),(280,7896075762192170156118),(285,122105197422654854925770786),(286,576523981604839483),(287,14765531281),(300,1085496168560468137),(301,9187523489386238115992),(302,132506721984657),(304,1080969475564880016),(305,1121528811319730305),(306,8855301946026721869968),(308,16175136944),(309,136905573802137),(311,282280554095039643588122443794),(312,11289920815357093109778),(315,1121524415823773900),(316,129207314808974),(319,837769598330101906),(320,1089973376486105234),(323,2312442301262406305528384630046738),(324,136905371951218),(325,102265185591326),(326,326709956301064618055693057212218088751242),(328,576529479699906667),(329,8043618171432110120982),(330,68727396507755),(331,134705007132872),(333,131953140301878),(336,4390617853758443618327),(337,14765531289),(338,38689795687284131567771695),(342,16175030472),(344,136905372688499),(345,576527830432489575),(347,1094498968694874259),(348,9187568551774012547272),(355,4464643547222281363478),(356,131952066560054),(362,8375353294700285845542),(363,136904768413865),(365,614082944101267448821977718832),(367,211686776753012753),(369,136905372278937),(380,9187577560622870315190),(386,38689795484593007452479513),(389,117660697673814),(390,1253521),(391,7896057746692873887830),(392,117659959418966),(393,74960116115567355575533600),(394,9150548930945954291766),(408,1058472920723079303),(412,117660294234176),(413,15503909074),(416,132506923409578),(430,14429905031),(437,1094498968963309715),(438,576529479699947630),(441,7416487435122425118868),(443,1053968769125048378),(444,711654512695713825),(447,563017031550378094),(457,32947139632030936394186758),(466,1117024664621293736),(467,837770147548979338),(471,71032730726999372837544074),(480,14228791441),(487,576527280475324507),(488,74962367014719950362837190),(489,1121528812594897041),(492,8892294512816187121750),(496,12470512453668838203410),(519,1085496168627699916),(521,414381199000559647),(522,8892393622246639878319),(523,4390716948342334808090),(524,531473140380483606),(525,531473140380385302),(526,531472590289027094),(529,864778000343957537),(537,14765236369),(538,549489738181656602),(539,549489738181591066),(540,549489187821797402),(545,8117553796212875042955),(557,14832697501),(559,62869382044766838754787354),(560,1094495120404414668),(561,74051429380895937810751580),(565,14765260945),(567,132505916407953),(569,9187559534128390643912),(570,1121528263443407057),(571,118211795427475),(573,15705358563),(574,16242229475),(575,16242262243),(576,544971292731129894),(577,64682881292509342524170268),(578,277331515939561726010775109666),(580,136904030478545),(582,105561304514670),(587,124807925784691),(588,133605092483219),(590,594258976039025263973394268189),(596,4280162589091381600311),(597,14765203601),(605,644073574545883183),(607,74962293200719307437859016),(608,9150675063626660593879),(611,14698561741),(612,414381198463688733),(613,1040451924674093198),(617,616566985978863333128791556304),(622,563014832191553595),(627,10537345169),(630,576529479699906651),(631,9187564032779745624237),(632,8966158071747718054092),(642,73145768033848692396458016),(644,8671010166568163868876),(645,133048893849655),(648,69520097528291110731694167),(655,37783322706010695080042525),(658,10738704529),(675,211686776753045521),(687,64684615718830825093644317),(688,1089991520709730443),(690,4722911482202070376473),(696,644064778452729887),(701,517972787932512298),(702,576525631207882843),(704,15705260155),(711,7895918111459421577231),(714,120410483187851),(715,3357573164031870754841),(718,7896026205551489368078),(720,1121529914053157045),(721,576527829895536727),(722,9150665993198171504750),(727,576525631207882811),(729,1058470171944501387),(730,1035945575596540038),(731,16174522521),(732,14942159955973048975366),(733,14315123789751604543522),(734,1058470171944370350),(735,14499591230488700059682),(736,132506990280849),(737,9150548930944343949422),(738,963869287847886934),(739,80273610948675),(740,120960977158283),(741,1703969),(742,2150183021712667094620374800023562),(744,711649014735487006),(745,3186995),(746,1302574),(747,282270278373146871828672757766),(749,1035908187906162790),(750,78617229123610),(752,1089951383434608754),(755,129206173704365),(756,1085494518957547718),(757,1080944184179867760),(758,136355885252797),(759,702641815480746012),(763,120410953392330),(764,118211594150041),(779,684627416971264024),(793,1116972981198831736),(807,1053922586415644778),(808,1080993112984207494),(821,14765629643),(823,819735405792378934),(825,837749804301860922),(827,127008022544518),(828,391843406298734618),(830,1117010367815278650),(831,981864992377716826),(833,414381198463688735),(834,4722659247085215539225),(836,396364600662482975),(838,75264192123277897162563644),(839,9003105606939157643476),(840,1117010365936230430),(842,116009685147786),(846,114362834010251),(847,14429634695),(848,136352797999223),(849,14429708423),(851,1094503916765397139),(852,72846488431801645016768544),(867,8634058123378311676042),(893,544971293066715168),(924,133605361377478),(925,864786795631353905),(926,13557637262),(927,616566986015657720641381187614),(928,14765531293),(929,131956831797359),(930,4058499894839557218321),(931,4722659247634904252433),(932,35667370426252419142180911),(933,409860003831472150),(934,6420237140058287759494),(935,129206374768782),(936,126458467934310),(937,131957100691567),(938,1094503917638443206),(939,9187573055373639852232),(940,8486484160886587252763),(941,576525630872182843),(942,14698479776),(943,842208868204544017),(944,680093575471693855),(945,129207382008018),(946,136355684073591),(947,14430109831),(948,132505983885488),(949,4058747597217511890986),(950,8892398125847945208020),(951,72541305137525238052282400),(952,8855301932278463569979),(953,128657491705979),(954,136354878636151),(955,4722911454162711928864),(956,409860003831472142),(957,72846451641945225012846678),(958,136353804632183),(959,136354878374007),(960,481917598943272974),(961,75264524655623515695136942),(962,1094477525801844870),(963,13288743054),(964,1094503917571096746),(965,1117027413534662841),(966,118211527385238),(967,1058466322915270815),(968,247715573772001294),(969,837771247731761298),(970,4722929468561154310176),(971,1974432),(972,12952387614),(973,963850593868234838),(974,16174882976),(975,1085496717645291693),(976,136905574195431),(977,14631256187),(978,8523364150336531513478),(979,80273610948732),(980,864771402066083904),(981,14832853201),(982,127008023118026),(983,4340824414599670179801739517354016),(984,14832787665),(985,16174891206),(986,128107333427404),(987,136353804157047),(988,963875885588340800),(989,963870386419589150),(990,9150548936445525671993),(991,117659959001207),(992,4722929496602459209788),(993,1116992773750186014),(994,1499182),(995,864778549428609088),(996,1117025761380720704),(997,1116998272918937664),(998,1089988770453708864),(999,562999985160208413),(1000,1094504467595583658),(1001,86870076629022),(1002,9150449851752139046976),(1003,16175038669),(1004,118211460276366),(1005,9187528005075795230806),(1006,64683361169075581560815642),(1007,131951596937240),(1008,72846340857850704607772704),(1009,7674737343057508827270),(1010,136905372541043),(1011,120960977617035),(1012,1080992564033478686),(1013,1044962120432017583),(1014,85766269542459),(1015,4612194960923368349713),(1016,9187428909396083916950),(1017,1035947773277429850),(1018,1053928081825734717),(1019,1058466873409265803),(1020,136905372393641),(1021,131952066560058),(1022,4243142982560129671193),(1023,616568195199713748898828058738),(1024,132505111175335),(1025,8154420235271450837128),(1026,16242131067),(1027,133056343752823),(1028,8486340030308973068315),(1029,131957100232815),(1030,129206173802669),(1031,1679520),(1032,127007552815239),(1033,562985691307573277),(1034,1058466322378703002),(1035,1117019164310954048),(1036,14228734087),(1037,4501523500931586908186),(1038,14362599510),(1039,1053968768856678506),(1040,968361341193633816),(1041,7084382987553988771984),(1042,8486484158686758821927),(1043,102266997989527),(1044,36876591452328370553446455),(1045,120410953375953),(1046,4722929492202868924445),(1047,8596759265629327753272),(1048,1116979576859156510),(1049,1094503916833038551),(1050,9150639008432972570679),(1051,4058576456033222402062),(1052,38690238436167345779466269),(1053,8633913958155342544954),(1054,114359343890567),(1055,9187564044875850277078),(1056,14698422429),(1057,136355683942519),(1058,770182610516664346),(1059,6752197464743073595478),(1060,5030567478077582940749641472770080),(1061,8486150854381987700785),(1062,69823804902845401987997718),(1063,614082940190030743904358498321),(1064,1116976274834137143),(1065,4722897966455654309919),(1066,129207314850002),(1067,16174973137),(1068,4058747597217444741134),(1069,8154037410059590205548),(1070,129207784136843),(1071,129207314727054),(1072,9187577560622601748679),(1073,1080990366620901488),(1074,819734305005428752),(1075,127008022585482),(1076,4722659249284775673885),(1077,1117024664419229808),(1078,963885231437193302),(1079,7084261359569871495198),(1080,644075223075119146),(1081,36876591447815424003498039),(1082,986406529451647123),(1083,463901001410535438),(1084,4353683833214512390169),(1085,4464643520833666670617),(1086,71335294236807155785498762),(1087,4353949547791953354774),(1088,576527829895536695),(1089,100063880601703),(1090,1094495670428672202),(1091,1103514963975757970),(1092,13490462865),(1093,851250702679670816),(1094,1794208),(1095,1974492),(1096,837769594638655542),(1097,129207314825370),(1098,13490135185),(1099,1080959577744744497),(1100,1080943079768596527),(1101,1121528814205796553),(1102,8966135551550222188726),(1103,78617229123606),(1104,13959946383),(1105,4612235521361185693788),(1106,576525630670594095),(1107,127007553298574),(1108,14430052502),(1109,118211191857302),(1110,1094495120404332698),(1111,6752084853856768852000),(1112,127008023068814),(1113,8929021331485992902688),(1114,13959913611),(1115,118211728736455),(1116,14832853192),(1117,864776898683871263),(1118,7933045807684426907800),(1119,133605092679827),(1120,7084252354570109820987),(1121,133605495578802),(1122,114362766712991),(1123,118211460284617),(1124,85214298890254),(1125,118211594117267),(1126,16175030485),(1127,120410483556552),(1128,129207784546474),(1129,14228734150),(1130,9150670557827942711496),(1131,797203658860584992),(1132,544997684567400496),(1133,118211594076295),(1134,1085454382084399137),(1135,995413728840712327),(1136,8154429270512010625174),(1137,1121528814205796521),(1138,599215572010157218385327554577),(1139,14765252759),(1140,14698545352),(1141,1121530463741853896),(1142,1053941280395296874),(1143,8375371313497579864114),(1144,8486186851289478258712),(1145,4722929492202801815581),(1146,963857191877664907),(1147,136355683680375),(1148,133605361377430),(1149,133605831188693),(1150,1094498968963555482),(1151,4722659249284238778385),(1152,129207314809030),(1153,1040451924875460755),(1154,120410684915915),(1155,6715398548333900587023),(1156,391830761847865369),(1157,1094498968359362743),(1158,562985691509047322),(1159,517964540790104090),(1160,127007620407462),(1161,1099011915513651410),(1162,1531950),(1164,1085487371192238236),(1165,1089998118249488541),(1166,1121528813870252208),(1167,1794081),(1168,1085496168627806416),(1169,265729972281516054),(1170,9187582057624823603383),(1171,711654513233231905),(1172,127008023134358),(1173,900821639964467334),(1174,4612230989720387518496),(1175,576527830633791591),(1176,563014832325771329),(1177,563014832325795950),(1178,576527829895405623),(1179,1035945575999684808),(1180,123615100291544634567647238),(1181,98968060395688),(1182,563017031751745646),(1183,71637378225854510466957447),(1184,1085494518957400233),(1185,114362498211975),(1186,576529479699906619),(1187,13960224925),(1188,563016478237302816),(1189,118211594346675),(1190,8966176068551625236614),(1191,544997684231815238),(1193,414381199000559645),(1194,4612235490020875804698),(1195,986403780672577675),(1196,576525630872313915),(1197,117269494144196338226946082),(1198,265742616665235481),(1200,14430126215),(1201,1581102),(1202,37783433278374451018612767),(1203,13960298631),(1204,118211594502279),(1205,16174891143),(1206,1099011915446534354),(1207,1941709),(1208,15906537672),(1209,563014832191529019),(1210,3357699267020460384281),(1211,576523981403512891),(1212,576523981403381807),(1213,136905573720243),(1214,136904701657257),(1215,64877025058838),(1216,292759816382890001),(1217,127008761045127),(1218,1121523315976364201),(1219,1121529913046130869),(1220,1058445978594369566),(1222,1058472370632294600),(1223,1117026313418997970),(1224,1035948325181456589),(1225,1085497266528428203),(1226,139625333820366862),(1227,1679563),(1228,14228742344),(1229,1121528814205984976),(1230,391830761847857166),(1231,4722659247085215547417),(1232,114362498031755),(1233,562985691509030944),(1234,1121529914053157077),(1235,309520676490623888115099762719),(1236,1089998117846384797),(1237,1089998113483931734),(1238,122407096840658888262115334),(1239,576527830432489519),(1240,1080993118353580236),(1241,130304208887976),(1242,126458535788749),(1243,9187559539076595622088),(1244,3357699264821437128733),(1245,133605831123122),(1246,133606166683861),(1247,13960282269),(1248,7084234306634415071249),(1249,1080993118353596618),(1250,265729972281516046),(1251,1053962173532438726),(1252,698105774689484831),(1254,120410483171473),(1256,4722929468560415916061),(1257,133055605555405),(1258,819754099772031030),(1259,72846488431803294284185632),(1260,265729422391386126),(1261,38690090848697359412887599),(1262,409875396927135769),(1263,391848903789723673),(1264,9187564044875917402320),(1265,391843406298734606),(1267,851246854389039136),(1268,100067302621214),(1269,133605361377485),(1270,544983389170819097),(1271,1049465171377447046),(1272,38690238463189493366661149),(1274,4612231017210325770269),(1275,111063963394187),(1276,8966198612941531087050),(1277,102266997989522),(1278,529893348768790962596945256530),(1279,9187573052624927908041),(1280,14430027799),(1282,129207382007962),(1283,132506990485703),(1284,120960977551507),(1285,1089941486756053102),(1286,133605092925590),(1287,9150679564477508780242),(1289,1094504467595583690),(1290,127008022913177),(1291,129207314268231),(1292,1085496717980950733),(1294,38690238463189493366661179),(1295,562999986166915101),(1296,4353827965996116664345),(1297,1044962122311000233),(1298,1058470172011749515),(1299,127008761258150),(1300,833236304170287136),(1301,1067481768171782315),(1302,127008022642823),(1303,1085496716772876464),(1304,16175038676),(1305,13959897233),(1306,132506856513737),(1308,121510733349021),(1309,127008022716551),(1310,9187564032779745763501),(1311,8560329705972183711912),(1312,1121529364297343187),(1314,1058466323184050376),(1315,132506923581645),(1316,475423986523432632772171399199),(1317,136904701657289),(1318,127008022913159),(1319,136905439903965),(1320,1121529364297343197),(1321,1053962172860842122),(1322,136905439977673),(1323,1085496718383546573),(1324,544971292731113504),(1326,136904768495769),(1327,1094495670428213395),(1329,409860003764289550),(1330,1085496716772851885),(1331,136905506611381),(1332,136904701305001),(1334,819735406262214710),(1335,601707171482019217629267410998),(1336,9187568551774012473544),(1337,9187523454194013405216),(1338,136905372786861),(1339,9187573052624995147950),(1340,12416606363),(1341,7084198277837396107289),(1342,986403230916870298),(1344,1121529913046163637),(1345,8929305124793776562390),(1346,4464630029828476837910),(1347,1802273),(1348,129206845006024),(1349,9039481125597178724412),(1350,8670987639222433071242),(1351,409845160357371918),(1352,136903493353653),(1353,111063963148427),(1354,134705946779861),(1355,127007821758663),(1356,986399382491603098),(1357,133055538454729),(1358,13960044683),(1359,1089938187684266049),(1360,127007553306825),(1361,4612231017210392879133),(1362,134704335896755),(1363,1089976671128141934),(1364,13490184345),(1365,129206576070795),(1366,1121529913046376658),(1367,1121529913046393045),(1368,1094495119531794579),(1369,1085496168627699915),(1370,129206576586950),(1371,1121528814071611596),(1372,132505581207753),(1373,133605092409491),(1374,9187573055923731357870),(1375,549504033309073455),(1377,3357699267022003896351),(1378,1053962174002176150),(1379,16174424097),(1380,58034269215274599438303254),(1381,121510196502728),(1382,1121528813870399703),(1383,127007150432391),(1384,127008761110663),(1385,127558852468871),(1386,15503909011),(1387,1044962120431968425),(1388,127008022683795),(1389,136904701190297),(1390,130306356682952),(1391,114362699333767),(1392,4243016880121228550169),(1393,1736864),(1396,133605092827283),(1397,4169256924873861890073),(1398,1802452),(1400,118211459817607),(1401,132504708784326),(1402,562985691509096480),(1403,118210788909194),(1404,36876296263881447094837295),(1405,4722659249833927507985),(1406,38688024570140332564652057),(1409,98416425255046),(1410,1094498968695120058),(1411,8966135548799832473746),(1412,1094498968963571890),(1413,1094498968963571893),(1414,73450582456316567458594962),(1416,8523413684433464967302),(1418,61357486846451205206925359),(1420,68611041800172174246895671),(1421,98967590625448),(1422,127008761372838),(1425,7416487421928285585556),(1427,120410080493710),(1429,8523413693779313803398),(1430,129207784661162),(1431,8375353294700218466342),(1435,15503909014),(1438,118211728736406),(1439,837768498281513018),(1441,1053944579064422543),(1442,127008760782983),(1443,8929210537655118545042),(1444,118211191423123),(1445,133055269396603),(1446,132506856267918),(1448,1121528813870399654),(1449,14832771229),(1450,14832369821),(1451,1310877),(1452,1310865),(1453,4612194960922563051549),(1455,14295498909),(1456,8855274911783164182555),(1457,1085496717980573866),(1458,4280162600086766542898),(1459,981902378725728346),(1461,810742502202261534),(1464,14765236377),(1465,1085496168627437740),(1466,1094503917571063974),(1467,1094503917638443174),(1468,995415378779332754),(1469,132506722140336),(1472,119860995817628),(1473,136905641320657),(1474,121510666248348),(1475,119860257620124),(1476,7933045807683017572498),(1478,8892141388779454971934),(1479,1085496717980590253),(1480,1058466873409249419),(1481,4722875446807511826479),(1482,7896039716350438858782),(1483,80274080784414),(1484,995405479415865374),(1485,133605831123152),(1488,134705611301043),(1489,70728875539728028401917966),(1490,1094498967956816050),(1491,14228734094),(1492,1121528814205984944),(1493,1049465722005807314),(1494,7490215850328657715346),(1495,102814940921886),(1496,8892380082307343507486),(1497,990912328639144093),(1498,1058472916629209118),(1499,136905506594969),(1500,1058432781971808286),(1503,136903493353632),(1504,1121508470824566965),(1505,14698152093),(1506,1286289),(1508,4501298320399858393117),(1509,9150422816962517073970),(1510,136905372541104),(1511,136905372827849),(1513,4612194985665400274992),(1514,72846488431799445993488416),(1515,14228390033),(1516,508942495779250208),(1517,1117026313418735794),(1518,837756402579759239),(1519,129207314538641),(1520,4612235521359776063517),(1522,129207314366606),(1523,128106460790951),(1525,8707921672960638042284),(1527,96217066496030),(1529,9150548929847785488503),(1530,1058472370631721099),(1531,1089988765688963158),(1533,4612231017210325721117),(1535,4612203982418153299997),(1537,124806650757288),(1538,98967590600871),(1539,1090003059340124272),(1540,9150566931049000927325),(1542,1099011914909573335),(1543,133605361377415),(1544,4612194984015327404061),(1545,8855473107551103574127),(1546,8670987639219748421766),(1548,136903225057464),(1549,7932924197298468274200),(1550,8855148803289835233310),(1551,74959230550247482564509726),(1552,1094506661450473502),(1553,8671005662968670716104),(1554,1094501713648107550),(1555,1040418382992457758),(1556,1040418383730794526),(1557,16242262139),(1558,37783285817039342434476087),(1560,9187564043226314096814),(1562,614082944101267448821977677856),(1563,128658296397871),(1565,981870484633411611),(1566,75264524642109965081100456),(1567,4058499894839288782865),(1568,481918149437243418),(1569,517946946456313882),(1570,69518842897454578144632858),(1571,128655343706227),(1573,963853886832238615),(1574,517946396499173398),(1575,711654509138894875),(1577,7896044219949998620695),(1578,963870386016215063),(1579,1035926881885814886),(1580,539798078008911648115460005920),(1581,3947868970543292342289),(1582,132506721845393),(1583,391843957598109727),(1584,4722659249834464370713),(1585,914281307998478367),(1590,1080969473349263407),(1591,837769598330101899),(1592,8486213926217247629345),(1594,13959946393),(1595,599227661268384919014746013752),(1596,1058466873409495197),(1597,954875280920526983),(1598,6715173337014974275610),(1599,1094495670428459155),(1600,127007552839815),(1602,129207382007955),(1603,38690016845524641283047447),(1604,508942495779258400),(1605,1117024656970113136),(1606,129207314808967),(1608,132505849176203),(1609,797205857883873312),(1610,132506923524231),(1611,1121528812595126448),(1612,1121530463808970936),(1614,4612194960923368480800),(1616,75264598474127207283736750),(1617,9187573052623585460403),(1619,806192165813674015),(1620,130306960687304),(1622,1080983764786307162),(1623,644062579161038879),(1624,1002758937318736161087940681743),(1625,100063813394486),(1626,126458199982199),(1627,136905372278929),(1628,594266230811238884687697133593),(1629,4722659249833927499793),(1630,1085496717980688557),(1631,136905573703833),(1634,1085466478256726161),(1635,4464621008333423632416),(1636,9150404794861318774800),(1637,72542264296171569928200218),(1638,1080949679992610877),(1639,8855419025868774957083),(1640,133055269265494),(1642,539799891397330277704535564320),(1643,3209999211442194341917),(1644,711631420401696798),(1645,16241352763),(1646,569518311391344367076983037984),(1647,508942496047685664),(1648,136905372786872),(1649,8043744286519219970071),(1650,386280816944244037240253308944),(1652,134702188298408),(1653,1094506666081501295),(1654,131953878589552),(1655,6863008500583537827867),(1656,3947895998188370518033),(1657,1085494517749383337),(1658,131957099815024),(1659,131956026073200),(1660,1117019162029252638),(1661,4243192539750297198647),(1663,864793391291850816),(1664,98967926169768),(1665,8929043885775195013239),(1666,1089971175985963038),(1667,126456051982451),(1668,133056611958907),(1669,4353823444802960932895),(1670,15704998011),(1671,73450582451812417672675496),(1672,1117021362931589240),(1673,1053944577990287390),(1674,8966099522201434030248),(1675,128655343722619),(1676,1117027413534662836),(1677,1053944579600900150),(1678,8855491099955487432747),(1679,8043618172537795772430),(1680,128653464657950),(1681,1053968764628787306),(1682,1089973375009251358),(1683,16241868923),(1684,119856432111632),(1687,133055538217083),(1688,981886983549706264),(1689,1035927980054863896),(1690,981886985562972214),(1691,9150269673130078494743),(1692,1094503917571096749),(1693,6862837345655286128655),(1694,133605092892822),(1695,1035947775424913498),(1696,1117012568717582426),(1697,1117024663345487984),(1698,8670987648568281907338),(1700,981886981669904411),(1701,1117019163908300858),(1702,1022435325195247754),(1703,1080990362393010288),(1706,1058470170803527819),(1707,1103514962096447634),(1708,1035937327380496551),(1710,117655999504470),(1711,963857189662777374),(1712,1053968771004162154),(1713,1080990368768385136),(1714,1035945572509343772),(1715,1117010364996706320),(1716,9150269686874108518416),(1717,1089973374606598168),(1718,981886983012835344),(1719,1089988768172007454),(1721,1080990366889271354),(1722,711654511353274393),(1723,8855148809893817745441),(1725,8486484144393913065499),(1726,1089999768120082543),(1727,128658296504431),(1729,1058472370631991435),(1730,1053968771272532058),(1731,8633724803119682150415),(1732,8707921663066107158703),(1733,1094495670428688586),(1735,1080966173405634672),(1736,981871590654828571),(1737,1117024664419237999),(1738,4464621008332886638617),(1740,8855473063568490938479),(1742,1080993118353580179),(1743,1058472370631745675),(1744,986399382491603083),(1745,8043618165941666365563),(1747,806211407468380186),(1748,981890284366291008),(1749,1080983769819603056),(1750,8670987639222433144970),(1751,1053968769527701568),(1752,8634112134683976319087),(1753,1117026308049682566),(1754,74962293200719308108988614),(1755,4612235521359776063547),(1756,132505379881158),(1758,1053968767246000158),(1759,1035945572442398854),(1760,133605830647955),(1761,132506922918027),(1762,1094495120404177043),(1768,133605361344721),(1770,73148683042790293212610695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac2e288d719e5 0x74c162886d13ae 0x1b6c005847f08fa 0x1ac40dd87030616) (w 0x74c3af860291af 0x1dec009830b0db6 0x6ec381847f08fa 0x235c3838ce1057a)) (q (w 0x1d7e23e81bb0e06 0xb74191858f0b39 0x6ec38184ad0ade 0x1a6c3af801308fa) (w 0x74c301884f0622 0x1b6c188869b0d62 0x624417459d8616 0x2fdc43687e10016))) (q (q (w 0x1c0c0e987070f7a 0xc2c36d800b0376 0xcdc18484828ebf 0x120e35881d3066a) (w 0xc2c36d800b0e12 0x8e462e477b8b3a 0x16743af84ad0ef6 0x16760dd870308fa)) (q (w 0x1c0a3afca3918f1 0x3723bdc1bb0792 0x20be0c487e199a2 0xc2c61882db0db5) (w 0x8e441785010dfe 0x1a6c0dd87030a2e 0xb6e3bd859d0622 0x31da2cec4ff01b9)))) (q (q (q (w 0x1c1c25281890f7a 0x6ec38182db095a 0x1dee07387dc85b7 0x1f8216dc30b05b5) (w 0x62416d86ff0a02 0x2a16dc3110d36 0x4c16d87dd862e 0x74c25c884885b7)) (q (w 0x4c0dd87030fba 0x15d42ce47e18db6 0x1c240e98812905f 0x2126187863f0db6) (w 0x212415e856d0f79 0xc2c17e80130fc2 0x163426284368fc3 0x213e417869a9093))) (q (q (w 0x18fa436c82f0e01 0x1c1c118830f0abe 0x4c37f87db0962 0x8c638481bb0e06) (w 0x4c3ee81d31869 0x13ba187c2fd0616 0xd44103880d072e 0x12e425b853f0b8a)) (q (w 0x6ec3818701061e 0xa443f0829905b6 0x8c4190869b0a02 0x4c38487dd0312) (w 0x8c62af8708840f 0x74c11887af0c7d 0xc8434d86db0d62 0x1f413842318026))))) (q (q (q (q (w 0x256c2e9813310f2 0x188411289490626 0xc8432d869b0462 0x74c33d86fd0646) (w 0x146c0c482e70d62 0x4c38487dd05b6 0x1f63de86db0e0e 0x1bfc38084791979)) (q (w 0x1f2118c50109fe 0x140406e407d8616 0xa6616a82f884e3 0x13ac27783a10421) (w 0x14fc2e2835103ce 0xb6c0c482990a82 0x12e410384a50026 0x68c2808703096e))) (q (q (w 0x6ec03e87db0d62 0x1c243ee818910da 0x81e00989150026 0x84628082d51501) (w 0xa660d1850105a9 0x2d8c148c2910e01 0x8442e28d010532 0xc8434d85010346)) (q (w 0xb6c0c486b10fb6 0x129400987090fba 0x6ec38182070396 0x846280876a840f) (w 0x213a03ec20700f9 0x1c2400987dd0622 0x28fa103c7010312 0x1f416d86ff08f2)))) (q (q (q (w 0x97a14cc2070622 0x1f740ca81970906 0xc4411c80130e12 0x1dea187c30b0db6) (w 0xe860e982fb0646 0x8e41d081d50421 0x126a108c70307b2 0x1bfc14c8479037e)) (q (w 0x81e103807d05b6 0x1f740e9888b0421 0x6ec18786db0472 0x1ac4103830b0026) (w 0x163a108c3110d36 0x331443b8299903a 0x1a6c103821104ea 0xb6c35882390622))) (q (q (w 0x81e00981bb0e06 0x1f7443b84830531 0x84635880130e12 0x8441208c5d0c05) (w 0x81c03e81bb0e06 0x2dca108c0130672 0x6540cb8a3f08f2 0x11e41b78ba48533)) (q (w 0x1c243ee886d0eaa 0xc2e28b8513073e 0x62411884eb0521 0xb6c00987090fba) (w 0x1f40dd87030a26 0x25342704231840e 0x1d5423c893f0752 0x624185823116e6)))))) (q (q (q (q (q (w 0x145c289839f0026 0x84c10886ff0532 0x1c0c16d807d040e 0xc8434d407d8376) (w 0x199a009c01300fa 0xc04177407d8fa6 0x6ee196848c8313 0x81e18085790b19)) (q (w 0x1c92108c3d51171 0x4d433142318f02 0x11045d684448523 0x5406d80288533) (w 0x12841db81c100e2 0xd5c236856f06f6 0x55409b40158966 0x30406385ea8053))) (q (q (w 0x1cac226864480e3 0x1b5416286c281b7 0x2c3f480dc8383 0x82e105866885b7) (w 0xc2e38780f70da1 0xaca187c55701b9 0x10b451043118b52 0xdbe2a981cc8673)) (q (w 0x34221bdc38b164d 0xf2c06e8d2f04f2 0x2c1908063039a 0x1e1a1d0c4f90636) (w 0x18c1d0871f06c2 0x81426a81f48743 0x6e40fac237153a 0xedc28b851506c2)))) (q (q (q (w 0xf341298af1076a 0xc9419083a10e5a 0xc6424641b980c6 0x107420083e08743) (w 0x13a401543d98836 0x9044d187348057 0x75c1ed860d07c3 0xc8c369832901ae)) (q (w 0x1922200c31d0dca 0x58c0b0862b15fa 0xc9c35e81d708da 0x1b9400583230da6) (w 0x1cd2200c401063a 0x75c200872d193a 0xca406b83230da6 0x1cd2200c31d0dca))) (q (q (w 0x26aa20dc6d30602 0x75c3a58ac3013a 0xcd2241c4010cca 0xcb400581d70836) (w 0x3dc5f287108837 0x126e200866501ce 0x6e403187050cf2 0x1af454f84f70e4e)) (q (w 0x92c352860d064a 0x19940eb841b0486 0x7d20dcc6d30802 0x17041da83b717ce) (w 0xc94129806318ba 0x2c2ce41f5879a 0x269c39a4253865a 0x6e439681f501ae))))) (q (q (q (q (w 0x75c20086650da6 0x22cc62e441b839a 0x3514480847d0922 0x7d41e686d303ae) (w 0x94c39345139922 0x35c20d87110a26 0x6e439681cd03ea 0x94e12980d68837)) (q (w 0xb14289cce10e65 0x2ac4d5455f857a 0x35f409b85c5813a 0x19940eb81cd0376) (w 0xf6438245d38802 0x66c2518b1d06a6 0x24e42ef855f0552 0x1bd4241813301de))) (q (q (w 0x17140eb81cd0d16 0x6ec6be84010cca 0x19940e685d300aa 0x1af423f872d0802) (w 0x7343938253064a 0x106c30681b90da6 0xe340f684e081df 0xd4423b85e103db)) (q (w 0x1a7c523842906aa 0x1714382862b08fa 0x4cc33c809d0142 0x1af4200866503ae) (w 0x199402b86a5064a 0x126c09a849b0802 0x3bc200866503ae 0x6e4396841b0c1a)))) (q (q (q (w 0xf8406b42538da6 0x1ffa1ecc6d303ae 0x15b45c78a550972 0x157c399847d0ade) (w 0x1cd43ca82bd058a 0xc9411986bd0682 0x1834077825307b2 0x2c36981d70836)) (q (w 0x3be0dc872d065a 0x1cca0dcc0ab0839 0x16a42d3872d0512 0x5bc3cb42538e6a) (w 0x5cc4ae862a87b3 0x1cb41ec86490f2e 0x10043328a0b09f6 0xc6c06b83190d7a))) (q (q (w 0x94c36980ef0dca 0x3bc66d86d281df 0x94e1c485b281df 0x1cf21f0c31701dd) (w 0x2e442344018712 0x120e43883b48837 0x229a24dc2c310f1 0x93449d455f8782)) (q (w 0x174e40280dc8b67 0x18aa2efc74301b9 0x7322f0c62f0ae6 0x188606e86038aaa) (w 0x35a219c45b0865 0x32ea138c00b04e2 0x1c8c32186070612 0xff233dc00b0dbe))))))) (q (q (q (q (q (q (w 0x19a21fec56d080a 0x1a2e36b864d138a 0x1c8a159c54d0565 0x34234dc6cd0af2) (w 0x198a20bc0eb082e 0x10443dd88af19c2 0x204c18482bd082e 0x1ac420b86668d63)) (q (w 0x105c32f46b18a9e 0x195a358c5590d62 0x105e00586b1082e 0x139437182291335) (w 0x7a409646b189c6 0x1a3c20383ed0806 0x2b2a0f4c4791226 0x23c042812d1496))) (q (q (w 0x14e2042c42f07f2 0x7a429f80851b4e 0x80c10086c301ee 0x261c687808583ce) (w 0x284c23c81d5130a 0x138c35886e10fa2 0x10bc30184110b32 0x105c31d854f0dce)) (q (w 0x1b7c32b855d0d5a 0x75404246b18ab2 0x343c69c86570b32 0x11e44c389850822) (w 0x1574356854f0dce 0x180c2ac86df085e 0x14fc5258350810b 0x83c106831f03d2)))) (q (q (q (w 0x34e404284db11a2 0x11e44c289871a1e 0x1b9c21786030822 0x1b7c2ae86ad0a9e) (w 0x167c26640858ab2 0x10cc2ff420f8b32 0x1de402980570e7a 0x83e0ed820f06fa)) (q (w 0x1a5c2ae83250d59 0x1b0a107c6e1041e 0x1ac4042820f063e 0x157431d86ad0cae) (w 0x8a41044085882e 0x2b8c0b58b5e841f 0x194c62a822982d6 0x241a266c55d0822))) (q (q (w 0x133409b8321178a 0x157418f86530c6e 0x29a468a44cd882e 0xf042fe46b194ce) (w 0x4dc0298057076e 0x15bc2b684910a7e 0xaec192809d01ae 0x1b342ae86ab0c06)) (q (w 0x153c36a86550ab2 0xc9415280d68923 0x1574355859f094a 0x1b5464c86d10ad6) (w 0x13942ac86cd0a9e 0x12442958c990da2 0x11e4367854f0daa 0xa962ac86cd0c06))))) (q (q (q (q (w 0x35c5e289810bf9 0xa9416c8c53064a 0x153c36a855d0d56 0x133420b86390caa) (w 0xa960058411010a 0xaf41078bd90da1 0x153c36a86b1010a 0x35c2088603085e)) (q (w 0x157435582a5035e 0x12462ac84cd0d9a 0x12442a7856f0da9 0x156436682a50926) (w 0x150464c42a5899a 0x83c59f42d385a6 0x26fa248c94105a6 0x180c249c5691706))) (q (q (w 0x1b342a786d51496 0xb642b7452b8ab2 0x90c2cf85068ad7 0x14fc0f445078da2) (w 0xe0c101820106a2 0x13943678d3909b6 0x141c3e241e989c6 0x104424886d103d2)) (q (w 0x12d459f84b3094a 0x261c2ac86cd0a56 0x1574355854f0daa 0x18e41528603085e) (w 0x21420b800b099a 0x104418c8cb4810b 0x38c19281c283d3 0xb643a5809d0576)))) (q (q (q (w 0x32d43ba89750c4a 0xbb413385590822 0x1b7c18080f70b32 0x3112071c55903d2) (w 0x105c6b280e302d6 0x197c20880f703d2 0x2b7c4c640e38ab2 0xc6df41c38236)) (q (w 0x34fc071872283d3 0xe5c1db40e38ab2 0x151c06b42a58772 0x35644a143978c16) (w 0x35a42c741b7836e 0x304215449180ae 0x17fa266c36107e6 0x16443bb44db85be))) (q (q (w 0x145e25c85168a0f 0x14ae17d83211455 0x163e36185830dc1 0x3432358c9a10fc5) (w 0xc7468946f5863e 0x195c0a785fe8dfb 0x1e9a380c3790c76 0x142a382c64f0aea)) (q (w 0xd3c52b450b8aae 0x2be05c80ae8e0f 0x52131c2630015 0x154416340158786) (w 0x11ce1a68472858f 0x1d5a384c1550f21 0x140442c4711869a 0x7260e781c88e4f)))))) (q (q (q (q (q (w 0x1732399c5550af9 0x244212417b82f6 0xc162d883048b9b 0x12422afc34d0abd) (w 0xc3584491825e 0x1dae2d689da8d63 0xcd22d8c5b1115d 0xaca3bbc32d0016)) (q (w 0x2242e642b38b5a 0x81e2d582068b9b 0x16023bdc00b10a5 0xd9c23d4795923e) (w 0x2741f78b090856 0x30ac33c81330026 0x1ae43d7c7950dea 0x44c38280e70dea))) (q (q (w 0x1ef62c08d0d022a 0x1ef42ba87af0d81 0x44c38280e70dea 0x1ebe2c08d0d022a) (w 0x1cda3deccb30d71 0x65c0f947d393ce 0x112420480430a92 0x1f4c17d8321088a)) (q (w 0x14d418b86e9058a 0x160468687951856 0x1f4e39b86f50f7a 0x2604308817117ad) (w 0x2ac374832101ae 0x27b431747db862e 0x1f4c1ee83e90fb6 0x34342c08c2b0e6e)))) (q (q (q (w 0x1f4e37a87bd0f5e 0x6d400e855f0c21 0x64c1ab84a105be 0x2ac3ca804303e6) (w 0x1124686832101ae 0x1ebc08c83510966 0x14fc2c086f50f7a 0x1f4c29c847b0a6a)) (q (w 0x14c2af40439856 0xbf465d8611026e 0x14fc1a8804305f6 0x14e429a811908f6) (w 0x1ebc2c087950b22 0x1f4c37a87bd0156 0x1ba419080d71856 0x1c12021cd0d062e))) (q (q (w 0x16042658c8100ba 0x337c67a41b58782 0xf040da8991156e 0x16042c88cbb0c22) (w 0x1ba419080d70822 0x31ea0f9cd0d062e 0x15c59386110702 0x7940c7813700a6)) (q (w 0x18440da8321001a 0x7cc17e82fb05be 0x35c02183f507d2 0x1e5461587d30642) (w 0x1ebc20885811a1a 0x3637a87bd0156 0x2644382835906a1 0xf040da8a9d076e))))) (q (q (q (q (w 0xfa41fa813700a6 0xbea021c5811856 0x1e542c880431116 0x2ac3d784111a1a) (w 0x132a021c6f50f7a 0x1114204847b00a6 0x30ac02185350a72 0x1ef43d780ab026e)) (q (w 0x10e2c087950dea 0x1ef40558795026d 0x83427941b58dea 0x17041da83810a56) (w 0x33d40da8053079a 0x1b8402182390486 0x15d43d785811a1a 0x10e6868317001a))) (q (q (w 0x15d402182df0c11 0x1bd43de80ab001a 0x3668689150f2a 0x464222840909e1) (w 0x14d4584847b0f5e 0x34009858107de 0x1cda006cc2b0dea 0x3482021c7290aea)) (q (w 0x36686800d0646 0x6d637885830d89 0x194a0f2c89f076d 0x92c64441f390de) (w 0xbf607385dc841b 0xcea1acc0bb0d3d 0xc57b452b8a52 0x157e5958b1d06c2)))) (q (q (q (w 0x164639e8add0769 0x170630885a70c1d 0x1e5632685a90c8d 0x1ebe32f85590cb5) (w 0x1f4e2ac80e30d99 0x3723edc8270a69 0x14fc43047e199ba 0x20362588a228fff)) (q (w 0x1acc40ec5770d81 0x188c05086b2908f 0x187416786d4909f 0x2166432860690a7) (w 0x17361f985cd0a71 0x218636e85770dd1 0x14e2432cc6f03e1 0x194a13ec3f304fa))) (q (q (w 0x1c8a436c65f1102 0x7cc333486f9106 0x7060e086aa83e7 0x1aec37182c50e5d) (w 0x1aac2ad86cc90e3 0x220e3e7863090f3 0x6ea445c8770cbd 0x187c30d862d0aa2)) (q (w 0x198c12585f4914f 0x15dc43648af8cae 0x15b2436c65d0cd2 0xc2436b48b39452) (w 0x20923f6c7ed0c72 0x20763a881a3103a 0x209632e85770cd1 0x22122d9c24f0b65)))))))) (q (q (q (q (q (q (q (w 0x24041c4811b0f56 0x10841f288d2910b 0x13644d984e091af 0x245e1c58da089b3) (w 0x119a49cc3c91539 0x1c1c3d08015052e 0x1b7a14bc4ad0792 0x1c8a383c6e309f2)) (q (w 0x1af24a1c73109f2 0x1b924a6c6ab0afe 0x1e424a8c6c30afe 0x2244360495b80a6) (w 0x257e2bc86e89123 0x18724bac8b90f45 0x24024c2c62f0af2 0x34343d1837506e2))) (q (q (w 0xb844c2498b8ade 0x52c3c7868a931b 0x15e4229811b08da 0x25d439e8053069a) (w 0x1a2e68687a30712 0x23e24bac98d0d85 0x278c09b81d9013a 0x224416c8c52931b)) (q (w 0x34ec06b499191f2 0x1b0a4d0c31b1112 0xa2c36b89a11026 0x263404e89909343) (w 0x26841458d27026e 0x114c31c898b057a 0x263634587a31172 0x263408d88a10801)))) (q (q (q (w 0x1e8c45c844f1a1a 0x5740ac89749143 0x22840a58bd70bfa 0x113c45c86391316) (w 0x1a2e3d1868b08a6 0x238a127c24f0a2d 0x261c17c451789d2 0x15e430848a18a82)) (q (w 0xe2468648e38bfa 0x15e432649758f46 0x374422049878c72 0x349c34587a308ce) (w 0x228426c468b92ea 0x2c24419847a9143 0x111407382ed04ce 0x303c0c2497587de))) (q (q (w 0x22b447c838f0112 0x11ec13382ed01ce 0x162c29d85310a6a 0x15e41f789750896) (w 0x15e434649758b26 0x7e40bd468d8602 0xc617682eb0062 0x5ee30a82cf0ccd)) (q (w 0x2ae2062c0c51835 0xbae1aa88570d3a 0x262e33182950cc1 0x307a4c6cc110c61) (w 0x199a4c8c6650896 0x26864c48bb905b2 0x1cfa4d5c26d0f9d 0x1404246473f971a))))) (q (q (q (q (w 0x17d40ed88369367 0x14c5f78b9701ae 0x11ec29c48378cae 0x133613d83f3099a) (w 0x2fbc06b84ff106d 0x3144544837865a 0x17d41bc815f08b6 0xcb40058afa818b)) (q (w 0x3162fa80c50f8a 0xde645c845b0415 0xdf40b684c90c61 0x11841d9865d08da) (w 0xde41a5834d06aa 0xc7c32a84cd172e 0xc9406b83cb0896 0x2bc445f85d086f3))) (q (q (w 0xde61e58379016a 0x100c08d869d0f59 0x312264c3610676 0x1ac41aa845b0fda) (w 0x46c18f83190cae 0xd742e88b9717de 0xe6445b40c5917e 0x1a7608d83b5076e)) (q (w 0x21dc13e8b971839 0x82e02985030416 0x198c28a823910ed 0x11ec32f80530416) (w 0x35c2e68bee8417 0x1f2105c47b0416 0x11cc06242898512 0x31601a898919f2)))) (q (q (q (w 0x133432b88370ca9 0x17363308319063e 0x156c32f84c910cd 0x31606285cd0ca6) (w 0xcea239c4730d39 0x22c41db83c31596 0x3142398cf906c2 0x11ce5f08656818b)) (q (w 0x195c31884231025 0x15a42318668906f 0x16642c9844b0966 0x26343344463984a) (w 0xc6432b844b08b6 0x1eec3488c2508c6 0x31633180c50f5e 0x18c4334844b0939))) (q (q (w 0x2daa231c65708b6 0xb4c256820f05ae 0xb4e18c8c2508c6 0x1f1216bc4230b61) (w 0x22de331849d89f6 0x10a421284950fe1 0x35bc16b80bd05b2 0x198c52788b70742)) (q (w 0xc245cc82d314a2 0x116c31883190cae 0x2a8c32b42d38cd2 0x199c33486310632) (w 0x125650a869085af 0x185419280d7105e 0x19a432b800b059e 0xb5c3328c250cce)))))) (q (q (q (q (q (w 0xc64225845b05a6 0x123427f87c48fe3 0xb5c3328c25092a 0x112c22d8b9905a6) (w 0xc643f888370632 0x2b32169c45b0cd2 0x1eec3e185690a56 0x237440942d79762)) (q (w 0x18c41e489e103e6 0x118c334803508b6 0xd61698c25065a 0xb5c27684ff0f31) (w 0x19a445c865d0512 0x195c612851b05a6 0x3141bf4035806a 0xd416bc6631842))) (q (q (w 0xfda01ac6691732 0x100c565811b0f5a 0x2afc06b437f9172 0xfde18b83210cae) (w 0xfdc1ef89530ca9 0xdfc318833b0cb6 0x22e432e8b990896 0xd4682866508b6)) (q (w 0x2642169c66305a6 0x19a4169803514a2 0xdfc1848bae86ff 0x29443338bfb0caa) (w 0x197401a866505a6 0x116c31886691172 0x2fec18b8654806b 0x199c334845b0c62)))) (q (q (q (w 0xb4e45c865d0cca 0x112c16984730c61 0x20c43348b9908b6 0x112c54542d38cca) (w 0x195c184800b0cca 0xdfe334845b0c62 0x22ca1fbc2d90ad9 0xb4c1bf83f70846)) (q (w 0xc6432b83090016 0xb4e334845b0c62 0xc0c1bfcc4f1885 0x22e432e83170caa) (w 0x199422d86310cd2 0x2452181c2d30ca6 0x2e6406e84638a02 0x2c01a865f06de))) (q (q (w 0xdfc32a44738606 0xc0c32b830908e6 0x197433282d30ca6 0x116c31886691172) (w 0x150465f817685a7 0x1e64190873f03ea 0xc0e32f850101ae 0x1ebc4d0837902ed)) (q (w 0x2e6419e848d1312 0xde6169803508b6 0x12e41a8879f16d5 0x15b42b7853f0a82) (w 0xd422d830306f2 0x195a181c46505a6 0x2dac2258a3d13e2 0x15bc29d85410972))))) (q (q (q (q (w 0x18c43348b990ada 0x23ec28d828908b6 0xc0c169803508f6 0x95432b437988ca) (w 0x15045f0851916d6 0x194a1bfc53b0ace 0x1a3c34e85cd0416 0xe8c1bc81c906fe)) (q (w 0xc0c23d88fb06a2 0x2e6445c844b08ca 0xd422d86310cd2 0x19520e4c79705a6) (w 0x20b42c68309175e 0x18c43348b990896 0xb4c28d828908b6 0xd40e488d509c6))) (q (q (w 0xb5c01ac79708ca 0x7265cc866905a6 0x35a105c4f91095 0x13dc367422f845e) (w 0x3b421b42898da2 0xb5e075843481db 0x1b240758c4f0c71 0x180c2e943039876)) (q (w 0xdfe34580dc86f3 0x10d635681570bf5 0x119636e81570c09 0x191a239ccef0d65) (w 0x185224ac66302a2 0x1e72216c667085a 0x1e943d6451982e6 0xd54544452b8ece)))) (q (q (q (w 0x30ac13a800c8acf 0x2ea41cf891c8b9b 0xae1a7802a8d3b 0x15b239fcc9706a1) (w 0x14fc1f4853514f2 0xe241e2885714fa 0x1e7e23c8dc0878b 0x1cda3d2c1570a8d)) (q (w 0x20de37387f18602 0x87e0ed821f01b9 0x1ea2425c3bf1569 0x195a459c0b10176) (w 0x1b74212813f151e 0x17dc0a584030c76 0xd44236888f137e 0xed402984df09d2))) (q (q (w 0x1c9c06b45f78792 0x1b7c1da80530466 0x17dc0ea83c90f5a 0x7c42748992916f) (w 0xc7c06082331692 0x24e40c188b70d5a 0xf244b583b50bee 0xfd408588928bef)) (q (w 0x257c36148b78f8e 0x1f1e00287c691bb 0x173c0f081f90445 0x19d436c80f5135a) (w 0x2ac0d187270272 0x36a42c2831f0d5a 0x195c00884c300a6 0x140436d86dd0f8e))))))) (q (q (q (q (q (q (w 0x7400f8b750dbe 0x2c06b850101ba 0x2dd436f86db0ab2 0x78c035801d003e) (w 0x7c4424011803e 0x78e4a286e883c3 0x113c229809b0845 0x2214008409b8296)) (q (w 0x4043d44011803e 0x7e00888930072 0x2e420fcc31f06fd 0x7c1fa87a908a6) (w 0x9c45c401f8022 0x187c4e287010136 0x3a409c809d0146 0x22e2013c63b0cae))) (q (q (w 0x1c04211809b912a 0x1b0c18f86ad13c6 0x2401e8447004e 0x7c45b865700a6) (w 0x9c35387a8804f 0x2c8c45c40278022 0x1d8c0a58423110a 0x20404386c3138a)) (q (w 0xe43d483f50226 0x14c00f863b004e 0x7e45b86570022 0x22cc09b84530845) (w 0x22b4222809d007a 0x22dc32b805311f2 0x9e00f86db07de 0xe43d4808711f1)))) (q (q (q (w 0x7c36d8011004e 0x52c2928422803f 0x14c190806f026e 0x1ea405f88b30cae) (w 0x1b0a013c09d0022 0x2fc32b802714c6 0x7c36e8053013a 0xfcc21280110f52)) (q (w 0x123a013c0110f52 0x2cba040c1a30a02 0x19c01340a38a02 0x119c4db8ca88273) (w 0x235c1d688d90dce 0x1b7c2fb86e318da 0xdfe09c80d709c6 0x137c1bf835511ad))) (q (q (w 0x44037874d007a 0x174013403d8272 0x6fc61e4027807a 0x31b201ecb511752) (w 0x37209cc3cb0792 0xf021bfc00b12a2 0x18943038895136e 0xeb6281815b02ba)) (q (w 0x52c3218b5b0e45 0xeb45ad448f88da 0x114c3218723091e 0x12dc0a58a72875b) (w 0xc241d6871d0f3a 0x114c45c87230c86 0x315a1d6c32d0016 0x2dec20784eb038e))))) (q (q (q (q (w 0xd3442b834b1136 0x12dc2b485410ade 0x55c33141c794aa 0x194a247c6e30c16) (w 0x16dc4e04435886a 0x16dc2f845cf8bfe 0x173e2e7815502ae 0x27da2fbc3df0825)) (q (w 0x19dc1b08675871a 0x14f41368b648d4f 0x35c39d8c5a8e4f 0x17fc18f83250d86) (w 0xd940d98b750dc2 0x1b7c56984ad0dc6 0xc642a786e70ab2 0x1b0c58a80d68e77))) (q (q (w 0x11c418f83250772 0x17c1b281b30946 0x195c39d874d8632 0xd945ba86e1064e) (w 0x1f342ac86df0366 0x1ea436d859f0b32 0x163c06e473b8632 0x1b842c7859c8f3b)) (q (w 0x221651c87628f8f 0xe04370877b0db9 0x2b7c4b383510706 0xc9c32b805f0782) (w 0x1dee19280d70632 0xc6418f800b0f8d 0x2f7244dc32501ae 0xd345f283e9110a)))) (q (q (q (w 0x140440886de910b 0x1b74459c75b0796 0x2c3bd889b110a 0xc7c361832700be) (w 0x1dee19280d70632 0x1b7402f800b1165 0x15ec36f489b8632 0xdf427f874d03b6)) (q (w 0x226c5f28b470dc2 0x1b0c193805f17ba 0x2544372832501ae 0x2f1418c831f0ef6) (w 0x15ee39d83190f52 0xf7c3a6c0f70871 0x1dee1c486dd06fa 0x140418c831f06fd))) (q (q (w 0x1e721bfc32501ae 0xc6418f879d8016 0x116404c804e9137 0x54c380861f0386) (w 0x1b7408e87790296 0xc7c36183830712 0xc9c32b85ff00ae 0x35c280889b0022)) (q (w 0xdfc18c8487064a 0x1dac3ab86e6809f 0x70c4b581390dc6 0x1cf41dd8011090e) (w 0x226c008804f12ce 0xc9406b850106fe 0xf2437140118632 0x35c4b383a109f6)))))) (q (q (q (q (q (w 0x128c23c8951064a 0x4436f83650366 0xc7c3d4873b0af6 0x1b944a8877b0632) (w 0xc7c36186db08f2 0x6cc25183270cae 0x15ec00886df06ca 0x1f1c18c87a90e76)) (q (w 0x2c18f832501ae 0x1892008c3190e76 0x13e32f86ff13be 0x26639183090c85) (w 0x198a08ec4650cb9 0x199a1bfc60b00ae 0x259a232c62d02aa 0x168c39144878732))) (q (q (w 0x168e2d186cc8af7 0xd42243c39d090d 0x38460c856d081a 0x10362d181d881c3) (w 0x76420683010af5 0x1b3464e8722881b 0x168e34583a08af7 0x35a36dc4ad15a5)) (q (w 0x14c03588970f02 0xd941de82a51902 0x14c24787788dff 0xe444e383b90796) (w 0x1c941b280030dfe 0x4418c812f0e1e 0xd945ba8003000a 0x1b440ec86030366)))) (q (q (q (w 0x294a37fc6db063e 0xc37f866300d2 0x6cc1b28b750db6 0x180e18f81d90c06) (w 0xfa429f897b0a69 0xef44b346ff86a2 0x2b4c25986ff0702 0x18a4247899c8dff)) (q (w 0x221c5c983f70cc6 0x1294005800503b2 0x31b448083bb00a6 0x17c36d806b01ae) (w 0x2f7451c87630632 0xd9442f8069102a 0x11fc56984b3063e 0x6c5168ad10dfe))) (q (q (w 0xd9437f847f10be 0xaf464446ff95a2 0x119c24389c68e77 0x322430180dc890f) (w 0xa3422c84690296 0x2d0c6758261112e 0x15b41dc82bd00d6 0x46c1de853f0722)) (q (w 0x299c00384870796 0x6cc18c800b16ea 0x2b4c25a8ad106ca 0x1a2c00180050022) (w 0x1b6c37f8a4d063e 0x182c1858546800f 0x35c44b8b930cc6 0x2e4c2474261894a))))) (q (q (q (q (w 0xc9406b889704c2 0x129418c800b0796 0xc002801115a6 0x1bfc526831f064e) (w 0x5da130c3bb0db6 0x119c4df840907ee 0x2ad4640835108da 0x1c23f832704c2)) (q (w 0xd945698ad10966 0xa9407040078632 0x6a40128017036e 0x1c19282bb003a) (w 0x117200bc2d90172 0x11b4233816b0732 0x355c556811b12ce 0x15b400b8ba1154a))) (q (q (w 0x5e003800505b2 0x1f4c06b800b0fc1 0x52c1cc845d178a 0x764345846d08ce) (w 0x1c18c83250236 0x9629f811b12ce 0x3863a187d30741 0x9400381c312d9)) (q (w 0x3820d4c00507f2 0x52c0bb845b096e 0x1ac2b4846d08ce 0xc6408d81a900be) (w 0x76400b868b000e 0x27ec29a40e1804a 0x15b44b5888f1596 0x14070834d11d6)))) (q (q (q (w 0x9c2012c025000e 0xc6407b804f064a 0xc00280110d16 0x26ca027c007100e) (w 0x201c2d140e18d16 0x1c2a0d4c025000e 0x94003865f009e 0x14040d44017802e)) (q (w 0x5e19280d7002e 0xc6400b80e10d99 0xc9406b8007100e 0x5e1ae8327004a) (w 0x181c2558bc50a21 0x76c12183ad0e8a 0x3584366832501ae 0x7642ac87af1ac6))) (q (q (w 0x233a012c0dd0ea6 0x225c09c805f15be 0xe24012404f81ae 0xc9c345800b12ce) (w 0x5c19280070e86 0x141ae8011063e 0xcd2012c3190006 0x22e4234814b081a)) (q (w 0x13c3a1868b0016 0x5c1928007136a 0x141ae8011063e 0x941e183190006) (w 0x9464a883e804b 0x1c1ae831f002e 0x5e00d883c800f 0x1c8c38a85010eb5))))))))) (q (q (q (q (q (q (q (q (w 0x13e4d3870a804b 0x197a02fc7d303b1 0xdbc0fc404f809e 0x1e8a070c3190016) (w 0x1bd464a81a9863e 0x7e606388da836f 0x7863d181e11a4d 0x35c19387450515)) (q (w 0x137c125832503aa 0x166c1e0859111c6 0x784646838919da 0xc002835d0022) (w 0x1bd40db831f0f46 0x6dc1938884836f 0xc7c69387a303c2 0x15dc31741b78dea))) (q (q (w 0xc7c69341e18c46 0x34640cb83a684c3 0xc7c34583f50a6a 0x1e8c130827b001a) (w 0x9c60db8183063e 0x19cc2c18b2d0c9d 0xaea146cda3030e 0x34643c581950256)) (q (w 0xfd41b5853508f2 0xa3413d800d0d16 0x1e8c0db831f04e2 0x4ae18f8d27063e) (w 0xe4686878917e9 0xc7c6c58447007e 0x1fb419a42718716 0x238c120815708a6)))) (q (q (q (w 0x19c00f80d70516 0xa36005805d00ca 0x2f945fa843d0849 0x1bd41298479051a) (w 0x4ac18f831904e2 0x137a095c1a904c2 0x224a130c38d153a 0x36b2146c08b010e)) (q (w 0xe2418f81b7030e 0x6de09581a9051a 0x19400f89810515 0x367c5fa80d711c6) (w 0xb6612984791b06 0xb6445687ab1169 0x27418f831904e2 0x6dc0d483890256))) (q (q (w 0x4ae37a831f1a4e 0x1c040d4c3cb0b95 0x17ba138c319036f 0x2a7402242d982a2) (w 0x17445a83850096 0x12e16c87a8808b 0x220216cc8950eb9 0x654132436f89f2)) (q (w 0xe162a5893284cb 0xf7442a811b0a11 0x274c54184710a42 0x192a1ccc6410a36) (w 0xc9431a4385870a 0x20a431c43a789f6 0x11c41d386370642 0x192c2a5851b0982))))) (q (q (q (q (w 0x190c28184fb0c6a 0x1c9c1cc43a789f2 0x18fc29e85730a96 0xe6419286368733) (w 0x140c27d86350c72 0x13dc32284f90c86 0x13ec31a83a70642 0x192c2b9853d070a)) (q (w 0x152c04f82d0870b 0x16fc13785b90bb2 0x243403c82850316 0x1abc33686b503ba) (w 0x160c17782470492 0xccc18083350602 0x4cc2d589590602 0x1e4643813280f3))) (q (q (w 0x1e618085ab12b2 0xcca04fc0fd15e9 0x15443738593106e 0x192c292860e8317) (w 0x52c2a8815b02be 0x92659b801283bb 0x2dc137c29d0aba 0x157400981dd0c5a)) (q (w 0xc74373829d0efe 0x9bc3bf41dd8aa2 0xa742ae8013016e 0x2c4420f8b0684df) (w 0x9bc07e818a850b 0xc8c18e86d503ba 0x15443338551053a 0x30146018b508317)))) (q (q (q (w 0x9be0ea82f083bb 0x14aa168c2a506a1 0x26f442b42f186c2 0xa742ae801305e2) (w 0x22e219ac557039a 0xcd43bf855b038e 0x1f6c2b641c7853a 0x109442b853f0733)) (q (w 0xd0428b8d00874f 0x14fc2a083510ed2 0x87c36f440d8732 0x164c126825501ae) (w 0xcd42ad85990b3e 0x209c29b42558472 0x9543b444598ada 0x14fc2a0835118ae))) (q (q (w 0x11ec49084b908b2 0xd54391840d103e 0x156c1d38421084a 0x73417383350efe) (w 0xa742ae80130aae 0x194209865e84ab 0x176c1758acb076a 0xfcc1f288570ece)) (q (w 0x71c3f9825507ba 0x7342ae80130896 0xa7419a855b0aae 0xe6421241c78fae) (w 0xd4412ac3e50a7e 0xe9e1c68ab90733 0xf9429f84590849 0xe9c23d8ab7081b)))))) (q (q (q (q (q (w 0x7342ae8013038e 0xcd43bf82e70aae 0x2ba42ed43a7853a 0x95442b83510ece) (w 0x14546c481f088b3 0xd041c184e914ca 0x71c22c4487877e 0xb9c3bf83a70ab6)) (q (w 0x73414e855d0026 0x1420e3c3350aae 0x5044ba40518972 0x11ec391883308a6) (w 0x157400983ef113a 0xa741738557039a 0x5840cc43358ab6 0x2e144548ae9028e))) (q (q (w 0x46c4758aed08da 0x7342ae80130e22 0xcd43bf81c70aae 0x216c5764147853a) (w 0x156c39185990b26 0x1dfc0a3853f0a76 0x6662ab81cd053a 0x75417784930281)) (q (w 0x197c1c180f709be 0x176c574849906a2 0x139440f82610ece 0x4c2cc819909c6) (w 0x71c43182e70aba 0x156c39183350fe6 0xa743bf81470a7e 0x21f20a0c557039a)))) (q (q (q (w 0xd4425e83830326 0xc6c3b385db15d2 0x138c272881f04c2 0x218c173855d0026) (w 0x14fc2ad8723038e 0x1dfc0a08557039a 0x5062c38147053a 0x156c39185991b6d)) (q (w 0x1b7a0c9c1470a76 0x2bb422581930282 0x156c39185990b26 0x1dfc0a3853f0a76) (w 0x46c2ab81cd053a 0xa743bf81470a7e 0xb420a0c557039a 0x51e19d83e506c2))) (q (q (w 0x64e1f28bab0819 0x6661a887ff0841 0x16920e3c27302f1 0x1ca427b8d110a06) (w 0x4cc02a80f284e7 0x8442364055826e 0xc84077421188d2 0x30ac449880485a3)) (q (w 0xe9e05082de866b 0x2a9a077c31f01dd 0x3bc35e440d87c2 0xaf4167851281df) (w 0x140438f83e10dca 0x2c47244598d4a 0x1b94315860d02be 0x4ac06e449387c2))))) (q (q (q (q (w 0xb0c22c84b58d7a 0x18ac00581cd0926 0x12d222cc3e10dca 0x1b9400581cd0586) (w 0x116439684fb0e8e 0x18340af86a50016 0x7361f086e50c56 0x1cd4236816d0a09)) (q (w 0xf8437281d707b6 0x2f6439641cd839a 0x1b940eb86a5039a 0xb0c07741cd87c2) (w 0xf84372862b039a 0x18341ed8a3281df 0x1a9412182410e5a 0x73607783e10dca))) (q (q (w 0xc7c35e85c51301 0x58c33288ff0da6 0xf84372800b0f2e 0x1924280871f039a) (w 0x1cb4186860d0b6e 0x73607786a509f6 0x183412089d10e69 0x8442db81710c92)) (q (w 0xf84372800b0d4a 0x103440281d701de 0x2d6c32443db839a 0x20140eb845308b3) (w 0xf8437283db0e5a 0x73420687350d4a 0x11a40b58458839b 0x3bc0eb8735039a)))) (q (q (q (w 0xf8437283db0e5a 0x77a077c2d10d4a 0x10dc0fd802f008e 0x2bca017c12105de) (w 0x72c56b404786ae 0xcb40058c608243 0x7360b9846c8397 0x75e18c83250d2d)) (q (w 0x1ea20efc15305bd 0x7ee18c80c70182 0x186a168c4fb03ad 0x2f142f843db8632) (w 0x3b622680ec87c3 0x24f2206c54b0529 0x15d431684598a9a 0x18bc312862709fa))) (q (q (w 0x263c2688ab08927 0xfbc2278a071712 0x78439c88331172 0xc8c22c857301de) (w 0x118c316831f0c5e 0x287222cc6250926 0xc6c447861f0896 0x169c06e850101ae)) (q (w 0x1894316854d0c5e 0x118e22c861d130a 0x116c271882d0c25 0x116430e85a711aa) (w 0x18bc44783c90896 0xbac30b44598c5a 0x11641a6849395d2 0x14f407783c90ece))))))) (q (q (q (q (q (q (w 0x1166316862f08c6 0x2952175c34d05d5 0xf6a231c34d0926 0x19430c817710ee) (w 0x187a1edc05300ce 0xaf40a5833d1026 0x1e5c44784090ada 0x94446281768927)) (q (w 0x21dc193861a896b 0xf6c25a861900de 0x8e41da805300e6 0x124c1a88919132e) (w 0x118c474845b0c26 0x223c3cb83c90ece 0xf6e317862508b2 0xf6c22cc3c905e1))) (q (q (w 0x18a464e862e87b7 0x118e30e861f07b6 0x124e19486190646 0x87e313821f0c5d) (w 0x18b225ac4c91a65 0x189408d876b0e22 0xeec1ed86290992 0x12e469380dc8973)) (q (w 0x11b427d8243096a 0xca40a4861911ce 0xf6c31484930296 0x124e191861f0016) (w 0x189c31286a701ad 0x12d627b84f909f6 0x87a25cc1bb0c3d 0x90c25c8d330f12)))) (q (q (q (w 0x310c07783290c32 0x3ec698861305fe 0x39c0878041007e 0x187c005861b0926) (w 0xc25a83230c3a 0x19419383db0c52 0x28ec24c861681f7 0x87e2ab814101de)) (q (w 0xbfe6b588f91a61 0x186c30c821f157d 0xf6c31483270652 0x208417f861d0c3e) (w 0x186a07dc32301f6 0x29340d883dd1632 0x12d431280d712c2 0x108a10fc4f909f6))) (q (q (w 0xbfe07d814b1352 0xf6c314821f0b5d 0x16c2249c0ef0016 0x18a431784b98602) (w 0x155c30d861f07b6 0x124c2a9862505fe 0xbfe30e8d6b01de 0x187c211815707c1)) (q (w 0x6c21f0c0fb0c2a 0x189c31280d708f2 0x13dc27c84fb096a 0xd441ce82f08363) (w 0x112c34681930966 0xf840058a728927 0x12d630f861d0602 0x2f4c1e0824b0be1))))) (q (q (q (q (w 0xeec25a84a50326 0x187c317849308ce 0x18a417f81b10c3a 0x16c4453419387b6) (w 0x187c31789850602 0xbfc0d883e10c3a 0x64e0c983db0c52 0x34ca1f0c3e108c5)) (q (w 0x2c34580dd064a 0xf6c31482ff0362 0x18b41f080d70326 0x6c400580dd0a9a) (w 0x64c31283db0c52 0x2b220c9c2ff130a 0x185447c8453013a 0x540a342ff81f6))) (q (q (w 0x1544264862d10ce 0xc7c30d80dd1a66 0x18a40d882ff03c2 0x51e0c9800b07b6) (w 0x186c30c850b157d 0xf6c314831f0642 0xbfe2f081930c3e 0x34cc1884147828e)) (q (w 0x18a422981e1063e 0x1894317819307b6 0x1ce41aa88b887c3 0x185430980eb0c46) (w 0xf0c17840fb81f6 0xbfc07d845b07c2 0x13ec48a40fb828e 0xf6c3148193091a)))) (q (q (q (w 0x7844198626828f 0xbfe31785750bc2 0xc7c08d89bd1a65 0x3ec23382ff028e) (w 0xc7c30d43e18326 0x64c0a383e10a16 0xc5c07dc0fb05fe 0x9b44aa862e828f)) (q (w 0xc6430d819381de 0x59c30a80e90d16 0x3ec4a3861308da 0x37217fc1470c3a) (w 0x18bc2d482f11a66 0xf6c31482ff0362 0x51c34580fb0632 0x186c38881928363))) (q (q (w 0x3a408d868b0632 0x184c23481670c2a 0xf6c0d884750e82 0x64e0a3861d01f6) (w 0xcec04e83e30525 0x59c30a8193166e 0x46c23487410296 0x3ec1ed81b108ea)) (q (w 0x87c3ad4193828e 0xf943118d3101de 0x187408d833b07c6 0xf6c31485ad028e) (w 0x186c0c9862d0aa2 0x3720d8c0fb0632 0x16b40a3821f930a 0x186c0c9862d0aa2)))))) (q (q (q (q (q (w 0x189427c80fb0632 0x6c61ed86290362 0xbc431284f9043d 0x15441ed86290b5a) (w 0xc6430d81930c5a 0x3ee0a380fb0362 0x3720c9cb7501dd 0x115427841b1996a)) (q (w 0x2c24077421f88ae 0x18442d4860a85ff 0x1b042d486ba87b7 0x198a1f0c00b0632) (w 0x51a22bc6690b52 0x18b20a3c2250142 0x1afa231c62f0b4e 0x3ea23ac6c10b4e))) (q (q (w 0x342c00944938142 0x12f625f83b4896b 0x3ac09944bf969a 0x2c18c84748993) (w 0x141602b89d888eb 0x3ba284c3c90769 0x141431b450b8a72 0x15c22b45058bf6)) (q (w 0xc74329451187b6 0x11b45df87b48a27 0x2c1708a5d101e 0x284288813685c3) (w 0xc7422b83db02a6 0x1b5a1edc3e10016 0x1e5228bc6d10b52 0x145c1ed852512ba)))) (q (q (q (w 0x2c18e8457062e 0xf6e3cb87df07c2 0x17c430a822505bd 0x5d40a5831901f6) (w 0xf861ed800b02ce 0x52c288879108ad 0x98c005816702ea 0x1aaa131c3e107b6)) (q (w 0x194c48387dd138a 0x84c18c82630c6e 0x59c0b781750296 0x1f2131c3db0016) (w 0x5d40b385c1074e 0x11d423183db0296 0x1e5a03ec2630016 0x4ec005807d02e6))) (q (q (w 0x2c03e817305c2 0x4ee2498c4a80fb 0x2e005807d12c5 0x2c06e407d8b86) (w 0x30aa131c77f01bb 0x24002800d0f0a 0xe9e55d80ee85c3 0x78a1edcb590e01)) (q (w 0x2c4a241e38016 0x8242d081dc87c3 0x115e00584ec8413 0x18ba231c00b1091) (w 0x1c6a23ac6270aea 0x93c06b44938aea 0x6c600581b0849f 0x13b630381570dbd))))) (q (q (q (q (w 0x191a288c00b1269 0x18a438786bb029a 0x5542f8414d8cc6 0x55c30a45178bea) (w 0x310a28bc51702be 0x53c4dc45218602 0x283c2a189128a6f 0x9b415f80308a73)) (q (w 0x28e42214031837a 0x7b42de41bd8716 0xc3e005830e8887 0x16ba2a0c7d101dd) (w 0x2c1b645438016 0x2ce00580b286db 0xa021f7c3ef01dd 0x9d407742818a36))) (q (q (w 0x14ce29980ee84eb 0x3ba298c53101dd 0x11e407745358a6a 0x160e3c280ee88f3) (w 0x3ba23fc51b08fd 0x14a4077452f8a5e 0xcde00583368a53 0x3ba2b1c00b0ac5)) (q (w 0xfa407743e587ca 0xfb61f680ee87d3 0xffa1fdc51b07f5 0xfd407743ff8a36) (w 0xfce1f980ee87eb 0x1632296c52d01dd 0x2c2c445878016 0x162e005858a8b13)))) (q (q (q (w 0x3ba29fc53f01dd 0x2c199427b84f6 0x163600587c08667 0x1f222c9c51b0f99) (w 0x22b407745a18a36 0x11f628d847c8b47 0x3ba2d2c90b01dd 0x263c07745a791fa)) (q (w 0x16ae4f580ee8b53 0x3ba2d6ca0f01dd 0x1d5407745af934a 0x16fe00588388b73) (w 0x3ba2b2c00b0ac9 0x26ec07745c191f6 0x171600588f28b87 0x3ba1e7c00b079d))) (q (q (w 0x146c52845cb955e 0x17c64ff80ee8bb3 0x3ba2facabd01dd 0x29dc07746039426) (w 0x186634780ee8c1b 0x3ba315c8bf01dd 0x2ac4077463594ce 0x8f6005823c8c7f)) (q (w 0x3ba1e8c3d101dd 0x494077464995d2 0x199628d8a9a824b 0x3ba336ca5f01dd) (w 0x2c2c077468d961a 0xbe617c80ee8d1f 0x3ba34bc00b133d 0x146c53846a593f2)))))))) (q (q (q (q (q (q (q (w 0x1ad654080ee8d4f 0x3ba35ec00b11fd 0x2c3ad46d394de 0x1b960058b928db7) (w 0x3ba37acb9b01dd 0x303c07746ff97b6 0x1c7e60680ee8e37 0x3ba393c51b180d)) (q (w 0x2c1c077472d960a 0x1ce647c80ee8e6b 0x25da3a2c00b1149 0x5e407747558016) (w 0x1d5e65080ee82f3 0x3ba3adc78901dd 0x2c4bc475d98fe 0x1dee61080ee8ed7))) (q (q (w 0x3ba3a3c00b0e8d 0x2c65d478199d6 0x1e2628d88428f0b 0x201a3c5c51b1a05) (w 0x34e407747958a36 0x1f06005892e8f6b 0x13023b2c51b0ec9 0x146c69344c18a36)) (q (w 0x1f2628d8b4a8f8f 0x3ba388c71101dd 0xdac07742b7856e 0x118623080ee86d7) (w 0x3ba3e6cdb301dd 0x146c69247d19a7a 0x1f5e28d8dd48fa7 0x15823edcdc501dd)))) (q (q (q (w 0x146c47b45618a36 0xc4e00583128fbb 0x3ba3efcd8b01dd 0x126407744f189e2) (w 0xae628d82b88933 0x29023f0cca301dd 0x2c39947ff8a36 0x201e68a80ee8e67)) (q (w 0x21a2342c00b0d09 0x2ddc07748158016 0x15f6005857c9043 0x20ba0ffc1ff01dd) (w 0x2c31048278016 0x146c1fe46218a36 0x83e10780ee87fb 0x30aa402c51b1009))) (q (q (w 0x146c2f048298a36 0x1dbe005876e8bc3 0x2d1a416caad01dd 0x314077482f8a36) (w 0x20ce41980ee818b 0x167241bc51b1299 0x146c1bc459d8016 0x146c16943798016)) (q (w 0x20e6005886c85a7 0x3ba1e2c3c501dd 0x9f407744cd899a 0x20fe45080ee84fb) (w 0x3ba012c00b0049 0x1e7c07741c7838e 0x7e00f80ee8f3f 0x26ba1b7c00b06dd))))) (q (q (q (q (w 0x2c2ef48438016 0x6660cc80ee8bbf 0x3ba142c28501dd 0x2834077425584aa) (w 0xcd628d83349093 0x3ba070c51b01c1 0x146c2e9485b910a 0x9c077400b8016)) (q (w 0x146e28d891a804f 0x3ba2e9c8c301dd 0x87c07743998732 0x82610480ee843f) (w 0x3ba433cbb701dd 0x33242ff40ef8a72 0x26e04d84aa8a73 0x3723b8c7710da1))) (q (q (w 0x20a406e48698aa6 0x21f629d858a90db 0x372440cd0701b9 0x13fc06b48858ab6) (w 0x2256656870c910f 0x225e35c84f70d75 0x37244dc1730275 0x154c36d489d8ea6)) (q (w 0x229640580dc9143 0x1ab2453c4e30b11 0x194a456c653063a 0x58c07e48b38266) (w 0xdb436048b782ce 0x22fe0b08bc286db 0x1b02461cd3501b9 0xf2c2fd48cf88ae)))) (q (q (q (w 0x18dc0a5846d029e 0x17ea46bc31d0ca6 0x235c356815d0352 0x239627388d78c6e) (w 0x372479c08d0a69 0x2aa422d48f79122 0x2a1c47288d7086a 0x2a1c5a988d6886b)) (q (w 0x22b221ac435039a 0xf5c2fd815302be 0x52c234846d08b6 0x57e21a861b11ae) (w 0x10621ebc8cf0d65 0xc5c35689df0862 0x89436d86ab01ba 0xc54009861b0ca6))) (q (q (w 0x57c04f86ac862b 0xc5419188c2813f 0x27b43294315885e 0x2ecc1ee8bc302c2) (w 0xc54359845311ee 0xc5630d86bf0026 0x114c5d983e315d9 0x1d0218ac31511ee)) (q (w 0x1a4a218c16f16aa 0x17ec0af83210e8e 0x10c435680fd1186 0x1a4a18acbc5062a) (w 0xbc435b83210a02 0x1d1e4c08914886b 0x10d63298435044a 0x58421a809f0d55)))))) (q (q (q (q (q (w 0x116c36083c308da 0x27e3568bc50bf6 0x10d604e8b370449 0xc4a456cbe508e5) (w 0x223c35686bb0496 0x2f142fd815f0e82 0x27c1e189468627 0x46a04fc31308b6)) (q (w 0x1a84210852b07ca 0xc543be877f0fba 0x27a4349409f813e 0xc560b08b568627) (w 0x1aec27c8d0706d9 0x15cc360452b8d6e 0x2f3464986aa8d43 0x1404349809f0642))) (q (q (w 0x1b04447845b1102 0x57c0b7816b0d5a 0x1e5c29586a10d6e 0x5404f452b8a56) (w 0x14ac23689bf02d6 0x15b4125873a9187 0x116457684050d76 0x1ab422cc15f0676)) (q (w 0x2f1428d85fb0e82 0xdb43ee85550026 0x2bd4360436d8a56 0x230a28dcce1057a) (w 0x39c456473b8792 0x4dc099832100a6 0x57c5ab816b086a 0x225c29583150ca6)))) (q (q (q (w 0x1cec35d84fb0d26 0x116c576436d86da 0x11e417c8a4b0a7e 0xdb427c88970d6e) (w 0x1fbc329452b8d76 0x1aec5e285fb062a 0x1aac21886ad0d82 0x14425b825a8e77)) (q (w 0x1fbe1e485b7137e 0x27a39dc73b0862 0x1cee39d809f8452 0x2d5c0b787ef013d) (w 0x194c0af81368fdf 0x1c4457648ad862a 0x894456445988b2 0x1ab40b585fb08b2))) (q (q (w 0x241c3f78b5702de 0x1cec1b6809f0642 0x22b618a8653178a 0x32d41aa8a0105bd) (w 0x374456845b002a 0x17ec18a865302be 0x1a4c3f7852b178a 0x14ae39d809f0642)) (q (w 0x2602456c453108d 0x14ac4568459044a 0x194c04f83210d26 0x17ec1b6873b062a) (w 0x5ac0b786ad178a 0x37222cc7ef16ae 0x278c009452b8d16 0x1cee61b80dc8d27))))) (q (q (q (q (w 0x17a23f7c50101b9 0x93406b45e9940e 0x230e44380dc915b 0x310a46bc37701b9) (w 0x24ac40148e59b22 0xc3a06fc40b01be 0x210c314480389f6 0x23e627d879891ef)) (q (w 0x35a47dc32702bd 0x22439c48fd9086 0x236a346c68d05fe 0x30c45948ff87de) (w 0x39c0af88ff013a 0x1ce2459c3ef088a 0x22cc33788ff810e 0xfbc3ef84450082))) (q (q (w 0x49609288b89167 0x248c31b48b39166 0x162e225858a9217 0x12a2489c53d0ac9) (w 0x13dc06e44a98a7a 0x158e25285629237 0x23063f688c10dd1 0x372495c4fd01b9)) (q (w 0x13e406e492f8aea 0x24d62298bb29267 0x249a49cc74501ad 0x37249ec701039a) (w 0x253628089458f5e 0x4ac0458bef01ae 0x1c21649518cbe 0x3724a9c5d1015e)))) (q (q (q (w 0x4ac0578bf51b7a 0x1062057c9510f5e 0x27405788f512a6 0x1ebc32d808b07ba) (w 0x1c3488418815f 0x27447a80cb12a6 0x1066045865b07ba 0x198c1fd88cd07fd)) (q (w 0x35c44384fb184e 0x4ac06e47af864a 0x2bc04587af119b 0x254629f8aec8f5f) (w 0x2e5467083f7018a 0x10643d78d5f0d22 0xbac06240af815e 0x372062c4670392))) (q (q (w 0xd451844198ef6 0x31420c403585d6 0x174401a811b0256 0x21a4057808b06ba) (w 0x197c01a866309f2 0x1744095811b05e2 0xd604580af06ba 0x322415e856d02f5)) (q (w 0x119c1e58517115e 0x1014201888f0cc6 0x2f418c8657006a 0xa430b4035815e) (w 0xee4029805d0f52 0xd7418c808b013a 0x76c6914029817a 0x11f42a986cd0886))))))) (q (w 0x52c0948700815f 0xe40198137018b 0xd40148319013a 0x234c201840700a6) (w 0x2f7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,16711606407),(5,119854687215726),(6,15704932475),(7,657604719695413264),(8,963870935370252352),(9,14362787926),(10,16711999689),(11,13959880839),(12,475423984568077760959764234271),(15,8670956108524597166144),(18,8486484126802800762927),(19,581901339631721300074712416320),(20,532377995183074609015915946015),(21,1121528814138736845),(22,117655663566870),(23,166075409194569127064610619286742699819025),(24,166076904860040403977992385416869901115438),(26,950360137293553694),(30,75264524664630714949877934),(33,136355146326136),(34,114362967793803),(35,132506654949577),(36,1058470171273437386),(37,58034195383254618657267743),(38,702645114417717281),(39,38219726835336763110071001809206763552),(40,136905372598441),(42,963137300016918435932225585169),(47,69521278372129900352954400),(56,8855405529915917942896),(58,65893320006336896987029526),(60,30242472477686442374165415390542512145),(62,1117010367546867822),(64,4353895526037841174575),(66,475416732267682800230327599136),(75,64383048328715367900954771),(76,1035913683047817277),(77,14698094737),(79,136351656943670),(81,8375353290849712988198),(82,4464630029828477083673),(83,117570471175457090184601610),(87,569518613622713688597729763371),(89,67078330368055),(90,129206576095371),(98,544751651554773586164359200801),(102,963870386419859607),(104,562999986703556637),(107,1425454),(109,1053928081825964123),(110,8188248174),(111,547233880043450850055872970886),(112,1121496920247615591),(113,569518312424362021459212066848),(114,55616786528941771397922950),(118,4612235507614672707613),(119,9150643533480057020530),(121,117570471193471488694116358),(125,14429650968),(126,1116998272919207993),(131,1058466323184025754),(132,8855279415932480438384),(134,16174547101),(136,986403780672577695),(140,120410617782426),(141,1736913),(142,8043645194136902647841),(143,4243043903368260198426),(144,127006882013353),(145,14430126281),(146,121510733471858),(147,121508719665298),(149,1499259),(152,16174538905),(153,17594266632214),(154,17594266632206),(155,17594266599438),(156,114911850405935),(157,83566574952471),(160,126451823632439),(162,981870488995717147),(163,56523997393479051893792791),(166,72543592777035891917127792),(175,12214255649),(188,8338910223695174844530),(189,4361240536539747197062232124022923),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,4612235493320014774298),(197,136347428249630),(198,92918531571846),(199,95117554827398),(200,99515601338502),(201,1058472919313989746),(204,75264155635162102235725938),(206,14698127393),(208,122406174417886809864421391),(210,194621209395299),(211,4612230989720387510304),(212,1187873),(213,1040455771018895529),(216,1035945574254198894),(218,128655343706179),(219,105563720744993),(220,4353823459647710224415),(221,67078129041473),(222,986403780538114187),(224,9150449853955188408377),(225,8671005660219756888199),(227,68312352552513623454531698),(228,121509457936414),(229,292766964819157017),(230,13960224921),(232,85214298890262),(233,14362001441),(235,12281446446),(236,14362820694),(238,9187564043223227007144),(239,211686226594545681),(240,119856968982552),(241,864756007023673403),(242,936857576291950614),(244,126458199761035),(245,118210789040295),(246,129207784300683),(248,837765199746654346),(249,9150449851754554531870),(250,132503634829457),(251,14429577351),(252,118211594346631),(253,968374535333167168),(255,1121523863517569138),(259,563009333223759931),(260,9187564043225106022514),(261,8486150854382591680561),(262,508942495779127313),(263,1121528813869965426),(264,16175030432),(267,34760712756848120325087279),(271,8523391177982414659698),(274,963870386419859479),(276,1286297),(277,581900130853547714323231867041),(278,8892371089404626256054),(279,11879440430),(280,72544182757539843632652302),(285,122105197422654854925770786),(286,63229301415995),(287,14765531281),(292,127005808050262),(295,1121528812326428718),(297,129207784661131),(298,1121514519010951282),(300,1085496168560468137),(301,9187523489386238115992),(302,132506721984657),(304,129758144364683),(305,1117019163639890030),(306,1080969475833340048),(308,16175136944),(309,136905573802137),(311,770182610449481754),(312,100615918420001),(313,74962034730071763123617905),(314,102816485367922),(315,1121524415823773900),(316,129207314808974),(317,100617327632498),(318,1017931725836279922),(319,837769598330101906),(320,837768498751094899),(322,38386042735230309766337391595998986354),(323,2312442301262406305528384630046738),(324,1080992565912526906),(325,102265185591326),(326,129207314342035),(328,8855148785696508166158),(329,8043618171432110120982),(330,68727396507755),(331,136905372819687),(332,66499000698567076326113426),(333,131953140301878),(336,4390617853758443618327),(337,14765531289),(338,13758939278),(342,16175030472),(344,136905372688499),(345,67078330392679),(347,1017931725567844466),(348,9187559539076595515507),(355,544992183451983894),(356,131952066560054),(360,100612898152512),(361,995405479415799838),(362,8375353294700285845542),(363,4501419935184130924573),(364,120407261913233),(365,72544183117882244614504478),(367,211686776753012753),(368,128655411011707),(369,136905372278937),(373,132505581199499),(380,9187577556224219463794),(382,85221747982367),(383,1017933926738837618),(385,8043618172539943247899),(386,4169256924873861881881),(389,8855419042361449373723),(390,1253521),(391,67077927714871),(392,563017031550378087),(393,100059182383134),(394,1302685),(408,1058472920723079303),(409,35738154893344),(410,115459056689267),(411,35737886392352),(412,4464643538427195088921),(413,15503909074),(416,132506923409578),(428,14429659271),(430,14429905031),(437,1017933924591100018),(438,100066095161398),(439,67077793439799),(441,7416487435122425118868),(443,1053968769125048378),(444,119854485848151),(445,120406859169931),(447,8855148803294063091727),(450,9150287690829002579996),(457,32947139632030936394186758),(459,72541969292395322546577434),(460,9187446934790850691186),(464,100613502189678),(466,1117024664621293736),(467,118207567519858),(470,75264118768700493536960559),(471,71032730726999372837544074),(480,14228791441),(482,9187564045424867811442),(487,66528171901019),(488,74962256311735308865028210),(489,1121528812594897041),(491,981884782244642870),(492,16174817437),(493,864779099989835809),(496,68727396483131),(498,118211795902578),(500,120410819158130),(502,117112149532786),(503,120410953375858),(505,118211661160562),(506,120410684416114),(507,136905573720217),(509,963886882650996851),(510,9187460449436949430387),(511,981902380672106611),(512,129207314751630),(518,563016481593237611),(519,1085496168627699916),(521,414381199000559647),(522,8892393622246639878319),(523,475416732267682800230327386141),(525,824242854582894678),(526,531472590289027094),(529,864778000343957537),(534,9150296712869919252510),(536,1581213),(537,13423059089),(538,1040431580085157911),(539,549489738181591066),(540,549489187821797402),(555,68727396483163),(556,12215099446),(557,14832697501),(559,62869382044766838754787354),(560,986406530122874994),(561,309521886154502435021900972058),(562,9150296712871999447073),(565,14765260945),(567,132505916407953),(569,8043618185727237677083),(570,128653062004760),(571,118211795427475),(572,129208120270962),(573,15705358563),(574,15436898419),(575,15705333875),(576,544971292731129894),(577,7674755322264263450666),(578,277331515939561726010775109666),(579,1085496716571394186),(580,136904030478545),(582,105561304514670),(583,8855301933380123099169),(584,614082942625356764696279244815),(585,1053968765031506022),(586,8855148809891133005857),(587,124807925784691),(588,118208171499634),(589,4353724365611158724633),(590,12281847919),(596,37783396492986990186684471),(597,14765203601),(602,64684246495680487078805535),(604,6752071343057886732320),(605,644073574545883183),(606,74962293200719307437834382),(607,9150670556728431083662),(608,9150666051479267893363),(611,14698561741),(612,409845160357371926),(613,1040451924674093198),(614,1053960522586808434),(617,616566985978863333128791556304),(620,1058470170803470504),(621,58033752292051645559463958),(622,563014832191553595),(627,10537345169),(630,8486367044206531452959),(631,9187564032779745624237),(632,8523382168583935721586),(642,55011880825167410387869727),(643,4538444013425616412704),(644,16174891150),(645,124258908258418),(648,67077591982135),(649,106115086336030),(651,711652313672458273),(652,132504641609881),(653,616566985867966611231621955616),(655,37783322706010695080042525),(656,4612203968122623287322),(658,10738704529),(660,134705409843314),(661,136901680873582),(662,134704335839346),(663,124808731189362),(664,134155586912370),(665,134155586650226),(666,134154512908402),(667,3357699264821370003473),(668,9150449851753615007760),(671,136905641074802),(672,1062978720179241074),(673,64878904459323),(675,211686776753045521),(687,1040455773166420142),(688,986405978688807027),(689,1049405241550602296),(690,544999332425162777),(691,1058464124160794823),(693,136904768413849),(696,644064778452729887),(701,69520097325599434847150112),(702,64878904459355),(704,15705260155),(705,842271545871089778),(707,563017030879117372),(708,563017031416119356),(709,995364245313847356),(710,563013732813996092),(711,1053947878404218944),(712,130306356625550),(713,963875881360449600),(714,120410483187851),(715,3357573164031870754841),(718,67078129016879),(720,1116998268691046464),(721,986406529451376754),(722,1017928977057505394),(723,1017933926604423282),(724,1117016966630621298),(725,120410953326706),(726,9150643533480191475826),(727,1121528813870293106),(728,824220858578337824),(729,1085466478256726191),(730,1035945575596540038),(731,16174522521),(732,1058473471284658290),(733,14315123789751604543522),(734,1058470171944370350),(735,4612208499212188868637),(736,124259646742642),(737,124259109585010),(738,563009333156601885),(739,80273610948675),(740,120960977158283),(741,1121520566459342962),(742,128655411290235),(743,8892195420977785741343),(744,711649014735487006),(745,121510330515570),(746,1302574),(747,282270278373146871828672757766),(748,1121528813870358643),(749,1035908187906162790),(750,78617229123610),(751,1080990366084055158),(752,83571139043352),(755,129206173704365),(756,1085497268072366281),(757,1080944184179867760),(758,136355885252797),(759,702641815480746012),(760,9187537021627811831922),(762,9187564045425672831090),(763,4243165518152532975647),(764,118211594150041),(769,1062978720179503218),(774,9187537022178641166450),(779,684627416971264024),(780,9003029041347177382002),(784,67077927714903),(789,118209782112370),(793,1116972981198831736),(794,136901480063090),(799,986399381619105906),(804,118210990071922),(807,1053922586415644778),(808,1080993112984207494),(818,119861197480051),(821,14765629643),(822,990912325082046578),(823,819735405792378934),(825,837749804301860922),(826,129205905252491),(827,127008022544518),(828,391843406298734618),(829,69520318880206195565912095),(830,1117010367815278650),(831,981864992377716826),(833,414381198463688735),(834,292764215570325529),(836,396364600662482975),(837,16711630971),(838,8338914727845095194738),(839,1017933926738862194),(840,1117010365936230430),(841,7896026148918587023374),(842,116009685147786),(843,292764215570333721),(845,126456320450662),(846,1121528813870227632),(847,14429634695),(848,100063813460022),(849,14429708423),(850,8855495628300301713522),(851,9187559539075991535731),(852,72846488431801645016768544),(856,936857585822449803),(858,1121520564580032626),(862,292766414593564689),(867,8634058123378311676042),(873,559615093345517799776568885302),(877,64878568759355),(882,508963937866612783),(890,124259109830770),(893,544971293066715168),(894,1053948428160032798),(895,1117016964482875506),(896,864778000343892001),(898,1053922586415644795),(899,1080990367291924544),(900,292764214429425678),(904,1121528264047370354),(909,120410952753266),(911,1099002568590942322),(915,1080930438875078768),(918,1017931727581429874),(921,63229301317719),(922,8338874179505261527154),(924,120410952876146),(925,1053968764830138415),(926,13557637262),(927,1121528812595151024),(928,14765531293),(929,131956831797359),(930,64878367170607),(931,842208866526740497),(932,35667370426252419142180911),(933,409860003831472150),(934,4501415426636164587551),(935,129206374768782),(936,126458467934310),(937,131957100691567),(938,63229100089403),(939,75264524660127112369651826),(940,8486484160886587252763),(941,1058472919582457970),(942,990912327095312498),(943,1058466322378612893),(944,680093575471693855),(945,129207382008018),(946,136354877857907),(947,14430109831),(948,132505983885488),(949,63229099958319),(950,8892398125847945208020),(951,8855139752660340957216),(952,8855301948774091194429),(953,128657491705979),(954,136354878636151),(955,35738154827808),(956,409860003831472142),(957,1080950779638833182),(958,136353804632183),(959,136354878374007),(960,1080988716816547951),(961,75264524655623515695136942),(962,292766964282286097),(963,13288743054),(964,136353804116083),(965,6715425585332478730355),(966,118211527385238),(967,1058466322915270815),(968,247715573772001294),(969,837771247731761298),(970,126458199466099),(971,1974432),(972,12952387614),(973,963850593868234838),(974,8633941019887026421824),(975,1058472916428152946),(976,136905574195431),(977,14631256187),(978,292759816382922769),(979,80273610948732),(980,864771402066083904),(981,14832853201),(982,127008023118026),(984,14832787665),(985,16174891206),(986,1058472919582482546),(987,136353804157047),(988,963875885588340800),(989,963870386419589150),(990,128655075270710),(991,117659959001207),(992,67078330368103),(993,1116992773750186014),(994,1499182),(995,12483256435),(996,117657073311859),(997,1116998272918937664),(998,1116972981198831730),(999,562999985160208413),(1000,118211526967410),(1001,837756400364838942),(1002,9150449851752139046976),(1003,71032472414028946530689139),(1004,118211460276366),(1005,986406528176250994),(1006,136351656632435),(1007,990912328974811250),(1008,9187537010630480781426),(1009,7674737343057508827270),(1010,136905372541043),(1011,120960977617035),(1012,1080992564033478686),(1013,1044962120432017583),(1014,102265050898493),(1015,67078128984111),(1016,1116958682648125499),(1017,1035947773277429850),(1018,1053928081825734717),(1019,1058466873409265803),(1020,136905372393641),(1021,131952066560058),(1022,4243142982560129671193),(1023,1121528813870276723),(1024,132505111175335),(1025,549502384041549871),(1026,14630740083),(1027,8043744285425212391538),(1028,8486340030308973068315),(1029,131957100232815),(1030,1085494518957334697),(1031,1679520),(1032,127007552815239),(1033,562985691307573277),(1034,292766415130460189),(1035,1117019164310954048),(1036,14228734087),(1037,4501523500931586908186),(1038,8486484158688973414439),(1039,1053968768856678506),(1040,1058473471284396146),(1041,7084382987553988771984),(1042,119857371635742),(1043,68727396458543),(1044,15704481907),(1045,120410953375953),(1046,1121520566325100658),(1047,8080637785666051260531),(1048,1116979576859156510),(1049,1058466873409724530),(1050,9150639008432972570679),(1051,837769594504372278),(1052,8486484158691322740766),(1053,8633913958155342544954),(1054,114359343890567),(1055,9187537018878160076914),(1056,14698422429),(1057,67078129066031),(1058,770182610516664346),(1059,119858982248502),(1060,118211795402866),(1061,132506923409606),(1062,69823804902845401987997718),(1063,8043600154838469697559),(1064,1116976274834137143),(1065,9150422813657874776121),(1066,129207314850002),(1067,16174973137),(1068,1035927979517992976),(1069,581898015011903361951812608114),(1070,129207784136843),(1071,129207314727054),(1072,119859653337152),(1073,1080990366620901488),(1074,56221766037669437796352171),(1075,136901345615986),(1077,1117024664419229808),(1078,128650780237934),(1079,126456052023415),(1080,9150666030035837517881),(1081,36876591447815424003498039),(1082,986406529451647123),(1083,463901001410535438),(1084,1035930181091385402),(1085,4464643520833666670617),(1086,1103450636370542652),(1087,4353949547791953354774),(1088,1035927978041565294),(1089,47758325821928834941206558),(1090,67077592113207),(1091,11677851755),(1092,13490462865),(1093,69519064046692840702722062),(1094,1794208),(1095,1974492),(1096,102266796204086),(1097,129207314825370),(1098,1080992568060010586),(1099,1080992565644091446),(1100,1080943079768596527),(1101,869283242459783191),(1102,1080992568865407094),(1103,78617229123606),(1104,517974437200093243),(1105,4612235521361185693788),(1106,1080992565107310710),(1107,1067421839351775292),(1108,14430052502),(1109,118211191857302),(1110,132503030833198),(1112,127008023068814),(1113,986406528108871734),(1114,13959913611),(1115,1116992773951840313),(1116,14832853192),(1117,864776898683871263),(1118,7933045807684426907800),(1119,14698143901),(1120,864793393506000955),(1121,95665699864683),(1122,114362766712991),(1123,118211460284617),(1124,85214298890254),(1125,118211594117267),(1126,12281888878),(1127,819720010750189622),(1128,129207784546474),(1130,9150670557827942711496),(1131,8634112156673135001658),(1132,544997684567400496),(1133,118211594076295),(1134,105565599522880),(1135,995413728840712327),(1136,8154429270512010625174),(1137,102264246067216),(1138,65892287042749350055206967),(1139,14765252759),(1140,14698545352),(1141,1121530463741853896),(1142,1053941280395296874),(1143,8375371313497579864114),(1144,8486186851289478258712),(1145,1098993768202395762),(1146,963857191877664907),(1147,8855121769602073616408),(1148,106110456291358),(1149,10670751777),(1150,95665699864689),(1151,986406526297202802),(1152,129207314809030),(1153,1040451924875460755),(1154,120410684915915),(1155,6715398548333900587023),(1156,391830761847865369),(1157,55011880442358691805782038),(1158,562985691509047322),(1159,517964540790104090),(1160,127007620407462),(1161,4612231017210057252889),(1162,1531950),(1163,120409946300555),(1164,1085487371192238236),(1165,67078129066091),(1166,1121528813870252208),(1167,1794081),(1168,1085496168627806416),(1169,265729972281516054),(1170,9187582057624823603383),(1171,711654513233231905),(1172,127008023134358),(1173,67078129016935),(1174,4612230989720387518496),(1175,68727396483179),(1176,563014832325771329),(1177,67078129066087),(1178,120410617634973),(1179,1035945575999684808),(1180,95665431339067),(1181,98968060395688),(1182,936835594381819937),(1183,71637378225854510466957447),(1184,1085494518957400233),(1185,131956831387759),(1186,8486466131096257806366),(1187,13960224925),(1188,563016478237302816),(1189,118211594346675),(1190,69521130545940543480127518),(1191,544997684231815238),(1192,136905641132146),(1195,986403780672577675),(1197,644044985431482393),(1200,14430126215),(1201,1581102),(1202,37783433278374451018612767),(1203,13960298631),(1204,118211594502279),(1205,16174891143),(1207,1941709),(1208,15906537672),(1209,563014832191529019),(1214,136904701657257),(1215,64877025058838),(1216,292759816382890001),(1217,127008761045127),(1218,102264782938136),(1219,102265051373596),(1220,1058445978594369566),(1221,8855491084563197640734),(1226,139625333820366862),(1227,1679563),(1228,14228742344),(1229,1121528814205984976),(1233,562985691509030944),(1235,309520676490623888115099762719),(1237,4612203982416274448413),(1240,1080993118353580236),(1241,864758206584119343),(1244,3357699264821437128733),(1247,13960282269),(1249,1080993118353596618),(1250,265729972281516046),(1251,1053962173532438726),(1252,698105774689484831),(1254,120410483171473),(1258,819754099772031030),(1262,409875396927135769),(1264,9187564044875917402320),(1265,391843406298734606),(1271,1049465171377447046),(1274,4612231017210325770269),(1275,111063963394187),(1277,102266997989522),(1278,529893348768790962596945256530),(1282,129207382007962),(1284,120960977551507),(1291,129207314268231),(1292,1085496717980950733),(1295,562999986166915101),(1298,1058470172011749515),(1299,127008761258150),(1303,1085496716772876464),(1306,132506856513737),(1308,121510733349021),(1311,8560329705972183711912),(1314,1058466323184050376),(1315,132506923581645),(1316,475423986523432632772171399199),(1317,136904701657289),(1321,1053962172860842122),(1324,544971292731113504),(1326,136904768495769),(1329,409860003764289550),(1330,1085496716772851885),(1334,819735406262214710),(1338,136905372786861),(1341,7084198277837396107289),(1342,986403230916870298),(1346,4464630029828476837910),(1347,1802273),(1348,129206845006024),(1350,8670987639222433071242),(1351,409845160357371918),(1352,136903493353653),(1353,111063963148427),(1354,134705946779861),(1355,127007821758663),(1356,986399382491603098),(1360,127007553306825),(1365,129206576070795),(1369,1085496168627699915),(1371,1121528814071611596),(1372,132505581207753),(1375,549504033309073455),(1377,3357699267022003896351),(1378,1053962174002176150),(1379,16174424097),(1381,121510196502728),(1382,1121528813870399703),(1383,127007150432391),(1384,127008761110663),(1385,127558852468871),(1386,15503909011),(1388,127008022683795),(1389,136904701190297),(1391,114362699333767),(1392,4243016880121228550169),(1397,4169256924873861890073),(1398,1802452),(1400,118211459817607),(1402,562985691509096480),(1404,36876296263881447094837295),(1409,98416425255046),(1416,8523413684433464967302),(1421,98967590625448),(1422,127008761372838),(1427,120410080493710),(1430,129207784661162),(1435,15503909014),(1438,118211728736406),(1442,127008760782983),(1444,118211191423123),(1448,1121528813870399654),(1450,14832369821),(1451,1310877),(1452,1310865),(1453,4612194960922563051549),(1456,8855274911783164182555),(1458,4280162600086766542898),(1459,981902378725728346),(1464,14765236377),(1468,995415378779332754),(1469,132506722140336),(1472,119860995817628),(1474,121510666248348),(1475,119860257620124),(1476,7933045807683017572498),(1479,1085496717980590253),(1480,1058466873409249419),(1483,80274080784414),(1489,70728875539728028401917966),(1491,14228734094),(1498,1058472916629209118),(1500,1058432781971808286),(1504,1121508470824566965),(1505,14698152093),(1506,1286289),(1508,4501298320399858393117),(1509,9150422816962517073970),(1510,136905372541104),(1511,136905372827849),(1514,72846488431799445993488416),(1516,508942495779250208),(1519,129207314538641),(1522,129207314366606),(1525,8707921672960638042284),(1527,96217066496030),(1529,9150548929847785488503),(1530,1058472370631721099),(1533,4612231017210325721117),(1535,4612203982418153299997),(1537,124806650757288),(1540,9150566931049000927325),(1545,8855473107551103574127),(1546,8670987639219748421766),(1550,8855148803289835233310),(1553,8671005662968670716104),(1555,1040418382992457758),(1556,1040418383730794526),(1558,37783285817039342434476087),(1563,128658296397871),(1567,4058499894839288782865),(1568,481918149437243418),(1569,517946946456313882),(1571,128655343706227),(1574,517946396499173398),(1577,7896044219949998620695),(1579,1035926881885814886),(1580,539798078008911648115460005920),(1583,391843957598109727),(1585,914281307998478367),(1590,1080969473349263407),(1592,8486213926217247629345),(1594,13959946393),(1598,6715173337014974275610),(1600,127007552839815),(1602,129207382007955),(1605,1117024656970113136),(1606,129207314808967),(1608,132505849176203),(1609,797205857883873312),(1610,132506923524231),(1614,4612194960923368480800),(1619,806192165813674015),(1623,644062579161038879),(1624,1002758937318736161087940681743),(1626,126458199982199),(1627,136905372278929),(1628,594266230811238884687697133593),(1630,1085496717980688557),(1631,136905573703833),(1635,4464621008333423632416),(1637,72542264296171569928200218),(1638,1080949679992610877),(1639,8855419025868774957083),(1642,539799891397330277704535564320),(1643,3209999211442194341917),(1644,711631420401696798),(1647,508942496047685664),(1649,8043744286519219970071),(1650,386280816944244037240253308944),(1652,134702188298408),(1654,131953878589552),(1656,3947895998188370518033),(1657,1085494517749383337),(1658,131957099815024),(1659,131956026073200),(1660,1117019162029252638),(1661,4243192539750297198647),(1663,864793391291850816),(1667,126456051982451),(1670,15704998011),(1673,1053944577990287390),(1675,128655343722619),(1677,1053944579600900150),(1678,8855491099955487432747),(1679,8043618172537795772430),(1680,128653464657950),(1684,119856432111632),(1688,981886983549706264),(1689,1035927980054863896),(1690,981886985562972214),(1691,9150269673130078494743),(1696,1117012568717582426),(1697,1117024663345487984),(1698,8670987648568281907338),(1700,981886981669904411),(1701,1117019163908300858),(1702,1022435325195247754),(1703,1080990362393010288),(1706,1058470170803527819),(1710,117655999504470),(1711,963857189662777374),(1713,1080990368768385136),(1714,1035945572509343772),(1715,1117010364996706320),(1718,981886983012835344),(1721,1080990366889271354),(1722,711654511353274393),(1723,8855148809893817745441),(1725,8486484144393913065499),(1727,128658296504431),(1730,1053968771272532058),(1731,8633724803119682150415),(1732,8707921663066107158703),(1735,1080966173405634672),(1736,981871590654828571),(1737,1117024664419237999),(1738,4464621008332886638617),(1740,8855473063568490938479),(1742,1080993118353580179),(1748,981890284366291008),(1749,1080983769819603056),(1751,1053968769527701568),(1752,8634112134683976319087),(1754,74962293200719308108988614),(1756,132505379881158),(1758,1053968767246000158),(1761,132506922918027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec3d48517026d 0xc64045809d00a6 0xd401480bd06ba 0xc7c03a40298772) (w 0x136c4c0800f0716 0x29ec07d417b8632 0xa418c817b0a2e 0x22c01a835d017a)) (q (w 0x1e1a014c7c5013a 0x7920bdc02900ba 0x1d2c33f83e30782 0x185c0aa831f0ce6) (w 0x2f4014817b0f52 0xc64045809d06ba 0x1cec06b4029806a 0x1dd442f80bd864a))) (q (q (w 0x22c06580070036 0x1fba0bdc0290256 0x176c2ac81e58256 0x2e420d832501ae) (w 0x920bdc08b02f6 0x37428086cd009e 0xc7c192877501ae 0x4409580cb000e)) (q (w 0x96014817b0116 0x2e40c38b0302f1 0x22c0bd83ff004a 0x64c36340258052) (w 0x5ee1fc83ff069e 0x11fc48883e906a1 0x128c42f8017054a 0x6c0bd82a58036)))) (q (q (q (w 0x22c01284a3030e 0x145a012c6950052 0x3a0bdc423178a 0x5ec05c804b09ce) (w 0x22c008802502ae 0x9601480350632 0x12e0a58bc304e1 0xce01c80330189)) (q (w 0xde01b80410251 0x1060258b79150d 0x1d2025c16b006d 0x35c149803702d2) (w 0x23d4020809d064a 0xfe42038b79006a 0x22c0148025063e 0x35c54980748173))) (q (q (w 0x227c1dc40c593ee 0xc7c05c80c48253 0xa40128041013a 0x4a205cc08b006a) (w 0x22c01a8041013a 0x9405c838b0052 0xe2c44f8b26804b 0x114c1384029887a)) (q (w 0x6dc09940298052 0xa422380e7020a 0x361a014c38b0632 0xa2020c0d7110e) (w 0x12aa014c035013a 0xa5430440b996f2 0x298a062c6111ace 0x55c0eb86c300ae))))) (q (q (q (q (w 0x123c01b86a5018a 0xc640a5811d036e 0xdc03a87c4806f 0x2de444783f7063e) (w 0x1014203834f07fe 0xd341b480b907f2 0xd404e802907f2 0x107c04580230196)) (q (w 0xffc4034029804a 0x6440c7841f031a 0x22c01280230052 0xde5f9841c806b) (w 0x12cc20288b915d9 0xd42b583f713de 0x9420f80230196 0x63c0c880370116))) (q (q (w 0x8c014818d0f36 0x2740128353083e 0x5a012c08b07ba 0x8c42f87530792) (w 0x21b41f440298036 0x8c42f80170236 0x34c014877d0036 0xeca00bc0250116)) (q (w 0xa9400b4029920a 0x22c06980230042 0x3642b64017804a 0x1eac08d8469080a) (w 0x8c06680170052 0x9404580d30036 0xa668680dc802f 0x1b0a01acd2101b9)))) (q (q (q (w 0x37201bc8c10fda 0x32e3bd80c5904a 0xc8406b881d187d 0x840c987a31a52) (w 0xc843d141298046 0xa8c0948c6d01ae 0x64c65a80cb01ba 0xee41a783910042)) (q (w 0x34c011801b0006 0x22c5bc83ff07f2 0x4a601280cd002e 0x5a638784f90e15) (w 0x11a40a581d78e96 0x4a43a183211ae6 0xe440c98cb50196 0x6c04e8b790772))) (q (q (w 0x8400183f9069e 0x34c011801707fe 0x19ea065c0250116 0x223c06541298fde) (w 0x2e4045801716f2 0x9404580cd002e 0x2e604e8074802f 0x21da065c3210bbd)) (q (w 0x19c5cb80d7183a 0x221432f40cd80a6 0x36140dd86dc854b 0x1822178c8d70e96) (w 0x50443c43b38b3a 0x1ea421885ee87ff 0x3c09b8157029e 0x14c00d806317de)))))) (q (q (q (q (q (w 0xeda20cc08b013a 0x1064529841b9056 0x220220cc017083e 0xf941c888b11016) (w 0xedc08d83c9077a 0x1ba1c8c41b0b02 0xe4400d80c9061a 0x107c012808b0832)) (q (w 0xc843394391802e 0x52c0b8877900de 0x107c480867f08da 0x940648053002e) (w 0x22c1c8801b0ba2 0xef41d584e0877b 0x22c00d8183030e 0x1e2c06e43ab8722))) (q (q (w 0x63c0c886771b32 0xf24012808b031a 0xedc08d83e5100a 0x5c20f83ab10be) (w 0xdbc368418f8722 0x3f404f8c4d0d9a 0x23ac234831b02ee 0xf0c56583c90796)) (q (w 0x46c1f28805080a 0x15b41d2436f8642 0x8dc132812105ca 0x128458e84d70636) (w 0xf2c1dc885f06de 0xedc08d84050792 0x182c4c086e28243 0x99609c86e50cc6)))) (q (q (q (w 0xf241e583bb067a 0xf2c1dd826485cb 0x210c0a642658792 0x15b43ee82650e82) (w 0x20141e4846905ca 0x177a0a6c4a1094a 0x48406b814d1a0e 0x1014402818f0176)) (q (w 0x46c1e48acb07ca 0x217c1db83b90786 0x27434a83910756 0x48600b841f004a) (w 0x5cc15187b108d9 0x1f741e488a4829b 0x9964218662831f 0xe341dc8053026e))) (q (q (w 0x1f74234814b031e 0xf8c1f28403100a 0x1ac406b811b0792 0x94090841f013a) (w 0x107c358418f802e 0x11a2172c0170242 0xf9420183fd01b2 0x63c172811b07c6)) (q (w 0x48400180c9002e 0xee20c7c08b004a 0xce01987010096 0x130416d832105e1) (w 0x11a406c856d0fba 0x1014151847f0066 0xf2456583e5080e 0x16041e183cb0236))))) (q (q (q (q (w 0x19c4fb841b076e 0xc064818f0cea 0x9400b841f0242 0x239c00bc08b013a) (w 0x33a012c11b0806 0xeda019c08b18ea 0x5c20f846d027e 0x1a441e404b804a)) (q (w 0x9400b804b0066 0x5a012c017064e 0x10ec5bc4017864e 0x12e1948b108067) (w 0x1082045c0250245 0x140466c40c9804a 0x1aba067c0d7110e 0x2ac01640d9863e))) (q (q (w 0x221c57c402d8dd6 0x6d41a4834501ae 0x25fa090c6c50986 0x2cda09fc6590156) (w 0x4820c7c33b004a 0x1be2172c3170636 0x63c37542f18aea 0x123419ec55d0677)) (q (w 0xc8444382f105ca 0xb94194812085cb 0x4fe19d833d027e 0xcda172c3290cb1) (w 0xc6c36c436f8432 0xeae0c7802c8723 0xc8436243bb867a 0xd242bf8872877b)))) (q (q (q (w 0xd143a643c3868e 0xc8c32c4347868e 0x287c31e43fd8776 0x17042d3812d0dda) (w 0xd4413f8083011a 0x80c52386ff0df2 0xf45f581970402 0xa741a285410bd2)) (q (w 0xca41fe86c508f2 0xeec32c813f0de2 0x20841d48800807b 0x24ec588875b0962) (w 0x11e437f893f10ca 0x1db2041c4eb09d2 0x65451f850d0dea 0xca401e85f50106))) (q (q (w 0x11e41dd8659053a 0xf61fe813f0de2 0xf601e85570785 0x196401e83230d89) (w 0x2ae451c403d8776 0x20e1f783890ec6 0xd1a096c4fd125d 0x15e437c413f8b0a)) (q (w 0x55c57a86f88403 0xca432c81f50c02 0xc84362831b0db2 0xd1609f86588407) (w 0x232c08b43478d8a 0xfbc0418893116a 0x4fe09f82e48107 0x80c172c0810d31))))))) (q (q (q (q (q (q (w 0x1bbc2ad83490686 0xd0c0404203807a 0x1bbc2ad80818692 0x1a621fec03d0777) (w 0x1a621fec3fd0642 0x30b429f44038e92 0x12dc1a8856d0a76 0x1bbc2ad83490ade)) (q (w 0x1b1410182bd007a 0xe421fec6f907fa 0x80c1fe86f7058a 0x13a41c184148407) (w 0xd0c1728203077e 0xf4377855b0692 0x24ac19081b48407 0x1bc401e86ef0ab6))) (q (q (w 0x1bc427e84030406 0xf4377855b0406 0x1bda01ec3490686 0xbc406e41b5929e) (w 0x80e01e86f309f6 0x6dc0ab85250c01 0xb960a586d90cb2 0x1bac2ad818f0ddd)) (q (w 0x80e10182f18aba 0x155c04083ab0ddd 0x1bba1c8c6990cb2 0xc8c1c840818102) (w 0x142c21f875a8723 0x2f9423c82f505ee 0x2c441b086ea85eb 0xbd40298b4513c6)))) (q (q (q (w 0x11e432c829d05ca 0xe4434c82030de2 0xc8c37c85770dda 0x2062cc86990102) (w 0xb961a48343129d 0xf437988430d31 0xd9c0d6819285eb 0x7bc0f381831636)) (q (w 0x172c13e835111a2 0x1bdc37586b50be2 0x11e417a85510aba 0xe4404083bb0de2) (w 0x20618b86990406 0xffa0f7c4790b79 0x80e040829d067a 0x13ec10184dd0df1))) (q (q (w 0x1b1401e86f30d32 0x24cc37740818102 0x6d2101c03d0de6 0xd241a182030d16) (w 0xc8401e86f30dde 0x80436241b58102 0x1bb2100c0810642 0xb209fc893027e)) (q (w 0xca432c813f07e6 0x7b44c185c70f3e 0x6d404083c308f2 0x80406e84f70de2) (w 0x2041de803d0de6 0xc94357402d85e2 0x243437c403d805a 0x1114362826701ce))))) (q (q (q (q (w 0xc6436c85a50a16 0x20601686af08f2 0xc7c1a883871519 0xdac2e381b3144e) (w 0x4fe01686af08f2 0x11e404083e9144a 0x180c27182068103 0x4fc18f838f0d8a)) (q (w 0x204225844f0df2 0xb435783190db2 0x1abc18f81208103 0x20604086f1005a) (w 0x20206cc02d01b1 0x20601686af064a 0x2afa090c2e50ddd 0xc6436c831f0d16))) (q (q (w 0xf409086f70d32 0x4fe01686af0102 0x1c440dac5ab08c1 0x1bdc09f85590dd6) (w 0x20437785030242 0x4e45e688e88243 0x1be40a589a30472 0x1a6418c86d90422)) (q (w 0x1bcc18f86c5007a 0x48601686af0242 0xc6437c85790919 0x1b1401e86990a02) (w 0x153401686af063e 0x20437781210dee 0x1fe431a8c02807b 0xc9c1a3408194ca)))) (q (q (q (w 0x1abc01e86ed063e 0x15dc246403d805a 0x4fe19383448243 0x3662bf80d90d89) (w 0x5c09980e71125 0x188401e4017813a 0xcec01686af0256 0x24041ab82ac8403)) (q (w 0x4fc37642038792 0x1abc18f86c50406 0x13fc37986f1005a 0x4fe34c820109f6) (w 0x140401e85530741 0x1abc34c813f0dde 0xc9401e80d9005a 0xe92016c02d0d5e))) (q (q (w 0x13ac408811b0a7e 0xa3c179893b0a82 0x714298850b0e6a 0x11e45a280050b72) (w 0xf4201ec1930366 0x170c37a87e10792 0xfe206cc479069a 0x1401e80d9031e)) (q (w 0x266201ec1930366 0x20b209fc83f0a7e 0x46c1e483a507da 0x8060e28181076e) (w 0x2439a80d907f1 0x64c19082350402 0xf423c8b110b72 0xad428540d9831e)))))) (q (q (q (q (q (w 0x170a100c19308f2 0x3640c98479056a 0x81c0f583f8840f 0x2406c81930402) (w 0x9ec0cb86fe83d7 0x11e418f818103e2 0x64c06c81af007a 0x2b2c335419783d6)) (q (w 0x20fc15a850b06a2 0x65c0e284790966 0x65e06c85b90326 0x8062e1827b0301) (w 0xc9c22e8bc50fc5 0x65c468811b15da 0x3640d781eb0402 0xf623c8193007a))) (q (q (w 0xf423c88d1152d 0x65e1d486f481b3 0x11e406c803d0eb6 0xf41ab8a8881b3) (w 0x11e430181970c06 0x223c3524197807a 0x135423c834f0b82 0x65a0d7c0d9032e)) (q (w 0x7c20f5c1af12e2 0x28fc0bc831f0012 0x18640df822719d2 0xdc41ad86a516f6) (w 0xf423c834b144e 0x3640cb820509aa 0x1b7201ec1eb035e 0xf5411640d98db6)))) (q (q (q (w 0x6be20f8334832f 0x20a440283e3020d 0x26c2083c1af0842 0x11f440281070696) (w 0x1e9a083c18f1052 0x41c21283f10d3e 0x3232083c573100a 0x1264d883890092)) (q (w 0x201408381130f4e 0x63c23e87c71052 0x6c42f41078ae6 0x6e40288290046) (w 0xe2421383e31b71 0x2014414801b06c6 0x8e18b86e88037 0x41c2b9801b0f4d))) (q (q (w 0x44c1f883348037 0x6e00d87c7100a 0x201400d838f1aa9 0x63c23e87c71052) (w 0x111c50481168037 0x25e1f38096820f 0x195a08bc3cd15e1 0x145c30f85ff02a6)) (q (w 0xd843448012835f 0x30448141bf86a6 0x7ae23c86fe8183 0x19320f8c3230f45) (w 0x56e0a5815b1786 0x1ba40ce831d1ae9 0x7c60f8815b82b6 0x7c433481550045))))) (q (q (q (q (w 0x2b7a011c15b0f46 0x56e45c87ab00d6 0xf20f8c03d0b01 0x8061b3842b07de) (w 0x1aec39781a70da1 0xf2102c7310dc6 0x84c2ef42078e72 0x2740558248844f)) (q (w 0xdbc09b86bb045b 0x89c196887101ba 0x55419186628493 0x32c4099428f8c52) (w 0x1e6a15ac02d026e 0x160c36982ff06d6 0xbfc15b818485cb 0x156c17281d91166))) (q (q (w 0x64a15bc5590aa6 0x86100802106ce 0x34421b807b0725 0x4cc2268587089a) (w 0xc8406b805b00b2 0x1cc46668cf70522 0x191c33184c30d0e 0x240c3a9407b8e1e)) (q (w 0xb9633c87028403 0x198c18d8bc90dc5 0x363c08086470216 0x1aec08986d104da) (w 0x39c48182e485e3 0x1b8c24a8663010e 0x3102179c1010216 0x39c3cf87251a3a)))) (q (q (q (w 0x40408987710da2 0x109438142f581ae 0xbde04780870aaa 0x2714196c2190eed) (w 0x198c09582f701ba 0x44c3b886470da2 0x40408586e3092a 0x35c17a82f30d76)) (q (w 0x21c2128d6285e7 0x33b406e408f811e 0xc943a18113011e 0xbd66c780dc811f) (w 0x1d4c1c4826f09c1 0x1b441368d8f01ce 0x11f404786bb0226 0x218c0898d8f01ba))) (q (q (w 0x23fc172426f811e 0x1aec085866301ce 0x182a047c26f011e 0x198c6bb814f0136) (w 0x404047826f8c8e 0x332c381408f8216 0x202c100832505ef 0x198c04380e70f3e)) (q (w 0xbc219dc08f0216 0x240c17b433d864a 0x39c19e82f30632 0x23c0858663010e) (w 0x155c17a42f78676 0x9bc17b80dc85eb 0x1e7c006810b0202 0x1c0a19dc08d011e)))))))) (q (q (q (q (q (q (q (w 0xcec19ec55d0e72 0xbd418c86bb010e 0xbdc08983190d76 0xbd6085810104de) (w 0x1e7c006833d01b9 0xbcc19282f10d76 0x23c046808705ea 0x42c080826f05ee)) (q (w 0x1fac68e80d6810f 0xd5c259830105de 0x11e420483510e62 0x46422285351a86) (w 0xfd413d87db06d6 0x1b8c3688599010e 0x1c4212408d8632 0x1554038c70307e2))) (q (q (w 0x23600486bb011a 0x23e2ae8ad50e05 0x353c3ed408d811a 0x19b2080cd6310c6) (w 0xc0429d85990b16 0xfd413d85350e62 0x42e36883190dc6 0x1574381821f0cd9)) (q (w 0x42e080810b0d76 0x155c2aa80710d75 0x2345b0810b00e3 0x23609781010012) (w 0x1aea038c00900e1 0x23e080831f011e 0xb242ae84990e05 0x1c4047808d0cc6)))) (q (q (q (w 0x1024324835080e3 0x46439c80890a6a 0x2261fa8087088a 0x335a046c31d0dc5) (w 0x1b44229864704de 0x21c047c4450cc6 0x226044870307ea 0xca43c08d9d1015)) (q (w 0x2240388ced01ba 0x14d4180887c8113 0xfd418c827b0dc6 0x22435d41018e62) (w 0x1b4467681008113 0x22404384450896 0xfd4449408987ea 0x1e042674101810e))) (q (q (w 0x11c417d81d50642 0x42c00a85ec8217 0x11ec29a840906a2 0x142c080872505c2) (w 0x11141be80890b06 0x2400281190892 0x372044c3f5010e 0x2458180710402)) (q (w 0x224c0448d8f000a 0x24e2080c091010e 0x224c39286d1064a 0x1c943a286d08217) (w 0x42c04786ba8233 0x46406b83290e06 0x244043889300e2 0x23bc6a2408f8202))))) (q (q (q (q (w 0x2246c780710012 0x1d14392410187ba 0x42e06b86d100e2 0x21c08581011125) (w 0x40604486d104da 0x1c0c4f182a3091d 0x42e194866307e2 0x182c08589950c51)) (q (w 0x1c0c19486630156 0x132c3a9410b87e2 0x278a08cc06317ca 0x42e085845304de) (w 0xca433183f10e06 0x46604383eb0232 0x127a100c43b164d 0xedc15583750336))) (q (q (w 0x111c1c0835106ae 0x2f9423f87530402 0x224038811900a6 0xca433180ab07d6) (w 0x3741f88703010e 0x2f94048800d00e2 0x1b4208cc29b010e 0x87e13682018642)) (q (w 0x14c08c83250d76 0x87c04442c98112 0x1aea08cc29b0232 0x46403183250216) (w 0x1c0c19486630592 0x34452410b87e2 0x140378be50233 0x24403880870012)))) (q (q (q (w 0x2f9210fc3230216 0x24408c82c9995e 0xa3c22984aa8123 0xc8c331809104de) (w 0x1c404383170dc6 0x1aec08583f10e06 0x1aea048c21f063e 0x24408583270202)) (q (w 0x24408581008233 0x35c08c837e8203 0x8c406b421f8216 0x2f9408c806e8463) (w 0x240028c6d0462 0x1b4408580d7010e 0x1aea08cc21f0122 0x40608c83190202))) (q (q (w 0x42c08cc0711149 0x87e04480911b1e 0x2a641378b610521 0x14c030847d06ae) (w 0xe245f28d451202 0x24408083c1043e 0x21c00483eb0216 0xcd408c40618112)) (q (w 0x21c03088930112 0x1112080c3290123 0x224c3a98a4b1472 0x313414e887101ba) (w 0x1b44449847f066a 0x1840448071013a 0xb0c570410b810e 0x24c04a86290233)))))) (q (q (q (q (q (w 0x1b4404486e30216 0x18404781010cc6 0x23e048831b010e 0xcd444e818f05c9) (w 0x23c1378b611126 0x18403881010cc6 0x24414d8089010e 0xcd444988a50642)) (q (w 0x1c4044808700c2 0x202c01e874280c3 0xca4398845700e3 0x1aec2ae80610e1e) (w 0x5241d7804a810f 0x1b4467d816308e2 0x37439287430646 0x2400288050ed6))) (q (q (w 0x157405680610e1e 0x12e06b87030d76 0xca402580870e05 0x21e2ab84988097) (w 0x126459b88050bbd 0x1aec04380ad00c2 0x1cc2025c04b0652 0xc9c02540898f9e)) (q (w 0x1846d580dc8097 0x26ac3cf408f8aba 0x1c3c04787431016 0xf82047c6d100c2) (w 0x1c0c56c80870e86 0x1b441948731011e 0x3e432380050212 0x12e19386bb0096)))) (q (q (q (w 0x2d62043c0bf040d 0xb0c40a408f82ca 0x1aec3058159011a 0x12c31483270ff6) (w 0x12e18a808f0c8e 0xe9a046ccf701b9 0x72a047c7030162 0x1f12048c6d10602)) (q (w 0x182c02586630a8e 0x18402586630616 0xc7c5ab816d0296 0x5bc3a386e28127) (w 0x1aec09d816d0c16 0x198c5ab816b0126 0x165c36840958096 0x18a404986bb012a))) (q (q (w 0x1c3c5ab814b02d6 0x24e025866300c2 0x1f1204ac325072d 0x139c24740ad934e) (w 0x1b4205fc1550c52 0x4ca07cc55710fe 0x198c0308093199e 0x2d6430541018096)) (q (w 0x191c080814b029e 0x40602586630126 0x802084c7430af9 0x42438787311356) (w 0x18404986470e1e 0x1c0c00486770aae 0x12c33181010156 0x147c2094101800a))))) (q (q (q (q (w 0x1f14368844d134e 0x125432386630e1e 0x12c18c86e30e62 0x40435d831f00c2) (w 0x52c66541018126 0x151c06b832508d2 0x12ac234860b0296 0x198c0498ccf011e)) (q (w 0x42608080610096 0x1cc42cd84630e49 0x812085c6e3199a 0x1c3c085832500f6) (w 0x6dc3718663199e 0x184046844b00e2 0x24c02581010212 0x21f41fb8cca80f7))) (q (q (w 0x333c3988cf7199a 0x1b8c0db807b0896 0x24c0808109011e 0x1ee030804b0cc6) (w 0x6dc03d84170e61 0x191c02580610e1e 0x1ee080808f0126 0x9ac236853f0235)) (q (w 0x14dc305408d82e6 0xc6435d86470e1e 0x24c080808f00f6 0xf2c030804b0cc6) (w 0x1ee03d817308da 0x4cc381809d074d 0x333c323870f13ba 0x18a408080610cc6)))) (q (q (q (w 0x1ec02580931aee 0x601680008097 0x29a03dc02d0341 0xb4079408f805a) (w 0x29e01685d68127 0x32a016c02d00a9 0x218c2ef405590c6 0xfbc09284448197)) (q (w 0xc5c371815103a2 0x2741f789350c8e 0x4441c585ea81e7 0xfbc07986630186) (w 0x152061c73900c2 0x63c0618cf7063e 0x30e03385ea80ab 0xffa079c2e703b1))) (q (q (w 0xc840fa4101853a 0x42e09783028213 0xce2088c12f04e1 0x157415541258a9e) (w 0x51e09781468293 0x3ca0b1c5570b39 0x188438140e381c6 0xa0415d40f38256)) (q (w 0x5961d28195039e 0x202c0d98ad3191a 0x3cc00383250e86 0x3ce387831f00c2) (w 0x12543b8832d0269 0x35c33180e7020a 0x1b8c1928327105e 0x17ac1c5831f0632))))))) (q (q (q (q (q (q (w 0x3ce387806101e6 0xfa401c838b174d 0x1b0c4e2863a82d7 0x35943f786428343) (w 0x14042ac80dc839f 0x7640e789c50d9a 0x73c0678944839f 0x1ac20e7c0d7036e)) (q (w 0x19c0e781f586ae 0x46c45c837b00a6 0x111c2d183e908a6 0x4ac18c838b0892) (w 0x1cf20e7c327063e 0x8060e780390716 0x816176883b0da1 0x2414c839d1169))) (q (q (w 0x41418f816b064e 0x252c5fa421f839e 0xd442e085d308f6 0xa641008039043e) (w 0x73c0b58009020a 0x81210fc327063e 0xdc22580e70256 0x99c01f875b0632)) (q (w 0xe741a884090a6a 0xe2c01c821f076a 0x2408282990402 0x73c0b58327063e) (w 0x19842a38608840b 0x2f2c2a7859d0463 0x99c1028c910f42 0xe741a884090a6a)))) (q (q (q (w 0x22c41da80d703b2 0x80410f875b064a 0xe40b58299036e 0x73c073803f020a) (w 0xe2c004831f064e 0x1b520b5c12b0632 0x15542a581d9159a 0x80609588c2839f)) (q (w 0x11fc19286cf039e 0xc9410041cf82d6 0x1943c286608403 0x1cac37083010a12) (w 0xc9406b83190402 0x18220e7c1cf0716 0x32440e78611104e 0x7620e7c32501ae))) (q (q (w 0x63c2b081cf0aaa 0x30dc46641cf82d6 0x15542da806701ae 0x5ac1c580030822) (w 0x8162e787008403 0x2f60e7812b0179 0x87e1c58ab9122d 0x202403387a501ad)) (q (w 0xe2c2ca83b50cbe 0x1b7c303821f0792 0x8040ec80bd0aa6 0x73c648816b0632) (w 0x151c33440bd863e 0xe428441cf8c22 0x94c23e818f105e 0x5ac1c58009017a))))) (q (q (q (q (w 0x22c42bd8d4e817b 0xe2c2aa855303b2 0x5c07942018072 0x1fbc38e880b1162) (w 0x80455f866301ba 0x5ac095838b085e 0x35c0878039017a 0xb4426e4017864a)) (q (w 0x164c45886de81e7 0x1b0c37480f30aa6 0x5ac1c580170dc6 0x6dc01c8319017a) (w 0x108a00bc319021e 0x3ce0a5870105b2 0x197a100c319064e 0x2afc2a98d5f031e))) (q (q (w 0x76210fc6570cc6 0x1554057826b831e 0x5ac0958abf0442 0x2be18c81a109f6) (w 0x1b4432386bd0c15 0x31b410f80af0dc6 0x174032806701ae 0x2f40b5812b00a6)) (q (w 0x762057c3190402 0x2bc1bd41a18c42 0x48c0de4017802e 0xd543c683b0815f) (w 0xe2c0578025122e 0x2bc3ca80dc815f 0x2be0b5812b0e86 0x5ac1c58009105d)))) (q (q (q (w 0x2bc0c78017020a 0xc7c05e8017064a 0x2be3b280dc802f 0x311c06e85091825) (w 0xc84683847d04a6 0xe2c4588017007e 0x22e43ef40bd80ce 0x19c1c5873d017a)) (q (w 0x2f6033838b164e 0x155406e8679112d 0x11041f4855505b6 0x142445c811b1a1a) (w 0x5c00983b50e7a 0x39c1c58067017a 0x43c18d81b7022a 0x179c27a4123820a))) (q (q (w 0x125c1cf82370a1e 0x48c12984df0eb6 0x19c2da83b513ee 0x2f4001803f0716) (w 0x1fa40558896817b 0x5ae27b86448247 0xe2c03380bd164d 0x6f63de85de817b)) (q (w 0x1b8436781a70e51 0x732100c72b0d72 0x886151821f8f56 0x6743808237924e) (w 0x6761bd806500ba 0x2f445c87ab03e9 0x114c3d5893c83eb 0x4dc05581bc84df)))))) (q (q (q (q (q (w 0x197a0deccb50026 0x24040de8653019a 0x5c1c580090f66 0x1eac0ce8053017a) (w 0xdec03285c903ea 0x194c60e888a819b 0x15a446c86be84e3 0x1aec29484e3048a)) (q (w 0x94c26f86b70bf6 0x17413881bd13c6 0x113c1fd80130076 0x7d406683710012) (w 0xdec0298065033a 0xe2c00b80bd01ae 0xdca0cec5c91172 0xcac41182fb024e))) (q (q (w 0x2994297833f02ee 0x674207826904a6 0xfec23680cd06e2 0xec02e80bd0716) (w 0x113c3d588b908a6 0x2406985c908a2 0xdec03280170006 0xee686873a8007)) (q (w 0xe2c00189571126 0x5c65a80bd01ae 0xdec03285c903ea 0x172445c87ab118e) (w 0x30dc43640038716 0x336413866080bb 0x11f42c883ef10a9 0xe2c12984df17ea)))) (q (q (q (w 0x34e0018039007e 0x7a2093cc4701b9 0x45400b81270d1a 0x34c61b847b0006) (w 0x32d2093c0bd01ae 0x49c0cecd070d1a 0xc08a80d308f6 0x344c06e40d3802e)) (q (w 0x6f63e3830e824f 0x4140db83cb046d 0xc01c83b5021e 0xf7442a41058716) (w 0x137c23885910a4e 0x58c136866104a6 0xfc05e80d70fa6 0x22c400b87bb0ca6))) (q (q (w 0x195401c838b01a6 0x58e0018115021e 0x58c3ad80cf024d 0xfc05e80170f76) (w 0x34c458810f022a 0xfe1c580030072 0x4c01f81051391 0xe41c580171162)) (q (w 0x4d2069c0d30006 0xfc06983cb120e 0x39c01c83b5020a 0xe2c00b80bd0006) (w 0x35c2de8c368007 0xc6428c14802f 0xe65048003030e 0x1a3201fc3ef0889))))) (q (q (q (q (w 0x98424340d384fa 0x372082c3bf09d2 0x21436b410f8eea 0x58e02f80dc824f) (w 0x198c05fc0bf0929 0x2cdc0ec41e98dc6 0xc2c07c8679013a 0x7d61c4803881f3)) (q (w 0x11e439a4237991a 0x94e60184d8848b 0x12c05e815b0bd5 0x56e136887a817b) (w 0x9c636e80f70d85 0x57c140c5570015 0xa460f080dc851f 0x28fa14cc18b01b9))) (q (q (w 0x10c4493429b88f2 0x191a16cc31d0352 0x17f216dc64d070a 0x18143088bfb062e) (w 0x122416d814f0c1e 0x11a42368b850392 0x11a4137814b0862 0x53e0a587970296)) (q (w 0x27ec13f819501c9 0x102c2e98319062e 0x1f4408d80b10176 0x53c058c46d08d2) (w 0x52c5ac814b05b2 0x39627d85428177 0x23ca05dc31d0175 0x61437f414f87e6)))) (q (q (q (w 0x352c06e426f830e 0xb6e08080dc85b3 0x1342ff81590c75 0x56623d85a8809b) (w 0xb962118bc5035d 0x203a177c7ef01ad 0x23842fc42f18296 0x13407d40b7816e)) (q (w 0x11a405d8b57016e 0x52c178846d0296 0x22ec334404d8352 0x13405d81b6816f) (w 0x6a6139873681f7 0x3ee07d814b0a49 0x3ec380814b16ad 0x1822026c0bb009a))) (q (q (w 0x14d205dcc2702ae 0x22a207dc3e50a7e 0x42406b408b8116 0xbc623286e684e7) (w 0x52c0bd822907b5 0x14e40ab81f282f7 0xbbe18d82ee85e7 0xbd606e83170ee5)) (q (w 0x6660cc834d09e1 0x37217bc44b0bed 0x1e2406e42fb8f76 0xc86653800c8607) (w 0x20b2194cbff0c6d 0xdbc09b432d87d2 0x7c406e43358586 0xc6197803083e3))))))))) (q (q (q (q (q (q (q (q (w 0x372197c0610bd5 0x13f439443399ae6 0x13f435c433b8e42 0x1b0456186d6867b) (w 0xca4359433f8e2a 0x116431b432988b2 0xc045fd8c430687 0x1aec27c86b6868b)) (q (w 0xd2614480dc868f 0x14520b5c16b0c8d 0x13dc395424d849a 0x1c1c06e434b8e62) (w 0xd6e2c080dc869f 0xa5635c82950d75 0x60d280010bc9 0x1b521b0c4b708b5))) (q (q (w 0x148439b4367879e 0xc0a1b7c6e70d7e 0x3dc1b74373809a 0xdd601b833286df) (w 0xdee30f85b70c75 0x81c0ec438197f6 0x3dc099809d0156 0x1acc0d38714870b)) (q (w 0xc0437d86b28717 0x20140c783028723 0x18746298a848607 0xf7c06886390452) (w 0x1b54097818f03b2 0x2b439b40d18dae 0x73c3e243938dce 0x4bc056862f061a)))) (q (q (q (w 0x1ba20e7c0f70b3e 0x76448481cf0702 0x1caa0e7c0f7031e 0xe4a1c0c6e1015a) (w 0xc0c2cf80d1039e 0x3dc1a28c7c839f 0xdbc0c781d90032 0x762068c1cf01a2)) (q (w 0xc3469b41cf9586 0x71c3da82528607 0x2623c8009071a 0xd441ab84af0b71) (w 0x243e6827b0b86 0x25045688a47031e 0x209c06b400988f2 0x1b3c0c7867d064a))) (q (q (w 0x71e06880090dae 0xd16394854f0701 0xe063088d670159 0x1d2a1c9c7b70b39) (w 0xe041c980ad0606 0x153c36d40ad99e2 0x221c05686e70607 0x76419280d7068a)) (q (w 0x243d181c7031e 0xe6c5ea40ad81a2 0x71e1e487b3138e 0xa4c2db81250c39) (w 0x2ac01e81c706a6 0x1b0c36a86ab0382 0x49605681d901a2 0xeda0e3c3850d81))))) (q (q (q (q (w 0x33ca11ac193046a 0x170c07788070b66 0x8d41ab835107da 0x7b43e68a47171e) (w 0x201a11ac4791306 0x215c1f680ef101a 0x7b44c187cd046a 0x161a077c479171e)) (q (w 0x113407680dd098a 0xc0435c84590c6e 0x7b63d1833f1586 0x2b43be81d90032) (w 0x3440c780ef024a 0x644d381c681df 0x1b8444386da838f 0x1df409281c703da))) (q (q (w 0x3bc06b818f03b2 0x1aa2056c0ad01a2 0x34629e8301114e 0x1b2409587130792) (w 0x350406e40ef8e2a 0x1c341928887031e 0x1b7409580ef0012 0x1b74389838b015a)) (q (w 0x812004c0ad0d92 0x26004812f158e 0x23f2056c44b121d 0x12741b340ef864a) (w 0x49600486c90da2 0x2cdc458838d1a99 0x1c4c260847f0ae2 0x494004854b0f12)))) (q (q (q (w 0x25607b8094838f 0x2e24e81c70015 0x320440580b50bd5 0x37404a83cb064a) (w 0x1e2204acc8b0096 0x2c04a40b5831e 0x2e0048125100a 0x2d400580ef0e1d)) (q (w 0x3e2005c8050012 0x2c00486bb10e2 0x3be1b786d4812b 0xd4c0ec83df0371) (w 0xf2c03183b7031e 0x331c06b820d0bfa 0x3bc3ee86ab0382 0x18da077c00b012a))) (q (q (w 0xdb42fd824b0d7a 0x3dc0c781d90cf2 0x7641ef845e81f3 0x13ec06b8063031e) (w 0x3dc07c83cb01ba 0x1f74402809501de 0x338c62640958016 0x1c4c35982c5031e)) (q (w 0x2e00580950d92 0x2c004812f03d1 0x20141b9800a812b 0x18a204ac095093a) (w 0x1872077c48f061a 0x313207cc5fd061a 0x117a092c15f05e6 0x35c09283cb00c6)))))) (q (q (q (q (q (w 0x3bc07c80f71006 0xf7c04a815f0156 0x74c4028009025e 0x2c026815502ae) (w 0x474186862280c7 0x4bc005815500c6 0x18e16880dc8017 0x1ab404ac18f039d)) (q (w 0x1b0c36e880500c6 0x2014168848c81f3 0x2c2d080090dc6 0x57c25486e8823b) (w 0x3e402681d3023a 0x1b0c37385a10dc6 0x2e004800b0dba 0x19f207cc18f1a85))) (q (q (w 0x1fc42d8411d831e 0x6e62a7826a824b 0x2407c811d024a 0x374192807081f3) (w 0x2c004812b023b 0x63c3be40f981f2 0xf20e3c0f9024b 0x241a441e98016)) (q (w 0x7b60f48773038e 0x30a106c4f70db5 0x225c06e40c380d6 0x63c0ec8ac3046b) (w 0x240f4877303da 0x6ea07cc1c701f2 0x3e401e8773112a 0x3e60058009038e)))) (q (q (q (w 0xb440c7830303b1 0x1b8c37386c30dba 0xe120e3c00901f2 0x1ab436186dd0016) (w 0x1b820f6c0f9038e 0x71c3e581ed041a 0x3e436e86c30dc6 0x13403e40f98012)) (q (w 0x359c18682f0838f 0x55c02681d30a9e 0x4ac08e812f01f2 0x3ba08ec00b0012) (w 0x71a0f6c155025e 0x3e408e81e90ee6 0x2ec1868626823b 0x7a40f6811d09ee))) (q (q (w 0x4bc07c800902aa 0x246c370400b8016 0x1b8c2a781e90177 0x74c0058da90dce) (w 0x2600480f9009a 0x1b42005c23b0eed 0x1bec36040f99086 0x18b42db864a823b)) (q (w 0x7a601b86fa838f 0x113c4e180330b59 0x1e7c122403388f2 0x7b623c85a707d2) (w 0x2a82023c0470559 0x592106c8b90f56 0x9411b8c85008e 0xe40d98ad30ec6))))) (q (q (q (q (w 0xee2023c389041a 0x111c1b280e70bba 0x241c4820d0072 0x114c491863a82cb) (w 0x4bc23782048367 0x200c06b423b8296 0x57c56780ef048b 0x1f1c1c480470072)) (q (w 0x3cc229823b02aa 0x3be0048165025e 0x1d8c11b83e90235 0x4bc079845301de) (w 0x912077c1650012 0x11c01c815f159e 0x8ec37187c70712 0x59409781b708a6))) (q (q (w 0x1ea2023c0ef0012 0x11c00f866d0662 0x3bc0db84531722 0x11e004812f02ca) (w 0xc58e80c10301 0xc9440540c195a2 0x1ca427b872e81df 0x3046a6892882cb)) (q (w 0x65a060c00307de 0x210c397419786ae 0x113c22884f0848b 0x350c25c87b685a3) (w 0x273432242f18cfa 0xab651a82ac85e7 0x2292181c009008e 0x4ac18180b5064a)))) (q (q (q (w 0x30417840b5808e 0x2405a8303119a 0xbc6181804701de 0x1b8c374854f12e5) (w 0xbc436186e70dc2 0x3040ec80470606 0x3202178c009016a 0x153c6b386330796)) (q (w 0x19b406081d9119a 0x55c077800308a6 0x114c11d866d0022 0x2d406082f10222) (w 0x4602380090006 0x8d205ac09d0e71 0x443ee80471a1a 0x103436b40c18606))) (q (q (w 0xc0c36a86cf0da2 0xb140d440ef808e 0x2ac0778c4d10e2 0xc0c26081d90182) (w 0x11c008847f0fba 0x22cc44b807c8183 0x4406082ad1a1a 0x5aa060c009008e)) (q (w 0x374099828901d2 0x69c1a540ef9a1a 0x1df41a481bb02ca 0x343415680c1031e) (w 0x30600880470012 0x223c37184f70fa9 0x63c0ec80ab0366 0x1b842c786c30012))))))) (q (q (q (q (q (q (w 0x4406086ad008e 0x8a423581ae8023 0x6dc22980c18296 0x24008812f02cb) (w 0x1ada008c0af0013 0x1d9419c416b867a 0x6be0738be48353 0x18920d9c44b0b0d)) (q (w 0x313211ac6430b6e 0xc9436042898276 0xb3c2db86d70512 0x1b02144c5b70c5e) (w 0x19340748c430f8a 0x140406b8289006e 0x1d9436b872301ba 0xd1a144c7370012))) (q (q (w 0x250c00842cf864a 0xa263e380090512 0x4614485730021 0x1afa0fac45303e9) (w 0x35c3168119064a 0x2439085010daa 0x6cc44741198022 0x1af411c851509c6)) (q (w 0x16dc186864b0c1e 0x1b5418083c90232 0x9a208cc2890ae6 0x214c19b82390ac6) (w 0xc940e041b38a7a 0x6cc2db80370666 0x1d94366850101ae 0xa2408c80110012)))) (q (q (q (w 0xbc62b980d08367 0x12140be817f0a45 0x16242c6839503fa 0x140c2b987651346) (w 0x6cc180853d0986 0xb3416580090512 0x4640d9892d0232 0x1d9446b417d8512)) (q (w 0xf2417841b38ae6 0x240be81190366 0xc4439741198512 0x5f62b987650e42) (w 0xb3a0d4c5730351 0x24b43a1817d058a 0x4640be81a90022 0x2ba008c0090512))) (q (q (w 0x2be008800919fe 0x3a464a81f50c75 0x116a08cc6c304e2 0x10940ec417d8116) (w 0xdf421c83dd07be 0x4d404e80530a12 0x36bc08c8cff0266 0x4405780090e0e)) (q (w 0x138401b88448353 0x1b7464a838903ea 0x1c1c6d781190352 0x443618cff015e) (w 0xb62008c00908fa 0x67c24040af8012 0x67e3e0870a8233 0x1c8a0d4c0f70e26))))) (q (q (q (q (w 0x2439b80dd0a9a 0x6ca0fec7a30367 0x141c44842718256 0x1b5c17482710e6e) (w 0x19e40ec41b38366 0xf043ec835084e3 0xd5442483508513 0x7e40c282fe8597)) (q (w 0xb361b5800307de 0xb340c38d4d074d 0x1dd41f7800303f2 0x7f4008800901ba) (w 0x7e6095800904c6 0x274055873903b1 0x7f40fc86c10266 0x10920d9c0110366))) (q (q (w 0xd5444785091596 0x27409a80530852 0x1b5438980f70e96 0xe0c5a4865083f3) (w 0xd743e883b5071a 0x1d2c04e813500a6 0x98c00881f903fb 0x1e8c36a871301ee)) (q (w 0x38c06e41f98012 0x2409786d503f2 0x1e8c16c41f98f46 0xb3407b819e859b) (w 0x18ac3e642cf8f46 0x153430381171b86 0xc9406b854701ba 0x67a16cc2cf0f46)))) (q (q (q (w 0xb3c16682d903fa 0x440fc87a30012 0x43c3d1800904c6 0x2ba0cfc7a30012) (w 0x1e8c0d441f98f46 0xf3456284bc8353 0x183c435813500a6 0x4cc2a38243013a)) (q (w 0x4d619280d71346 0x36d41aa85710979 0x21aa0fec70b0792 0x4d42a681fd0b62) (w 0x7e406e81a90602 0x67c0d987a30012 0x67e1e484be826b 0x1e8c0048135021d))) (q (q (w 0xb1c14382a6826b 0x29c08c85ba8353 0x3c40d480a9011e 0x4d4131408f81ea) (w 0x2ba053c0090f46 0xe3c0ac40af8256 0x3c6325863308aa 0x3742a6817d1011)) (q (w 0x168c01f80c701e2 0x39c1f787db0e72 0x4400480e9021e 0x2bc2bc812f014e) (w 0x162c41940c78366 0xbfc29a847b0a76 0xfbc2bc82ed04ce 0x15e4063810f0602)))))) (q (q (q (q (q (w 0x6cc0088009015e 0x114c50240af814e 0x39c06e8d1703d2 0x1b543bf80a70366) (w 0x31e05786ab0012 0x29c00880b50266 0x2bc35580c704e2 0x6cc057877f07c2)) (q (w 0xc1c04740a78012 0x223a047c3331292 0x23c36440af82fa 0x1aac33886cb0b3e) (w 0x1b3428080d7064a 0x1ac339408f8daa 0xc4498be507ea 0x35c1bb80e7011e))) (q (q (w 0x9c2047c6cd0a02 0x23c3558375015e 0x140406b83250382 0x29c36b8d730d9a) (w 0xeda047c0090022 0x10a205ac3b50ace 0x4cc04e80c78596 0xefc1da40f19a92)) (q (w 0x347c07880530706 0x1c8c27c8731025e 0x31f40ec40f19afe 0x35c1928d4901e2) (w 0x4405387230a02 0xdc08e40f18012 0x35c64a81f5064a 0x35fc27c85010e62)))) (q (q (q (w 0x2439b80f10e46 0x140402740f1814e 0x1bec0b5404f8b3e 0x3024017860e81eb) (w 0x18b42db830d0c96 0x1c4c35f80f70396 0x4bc02783010b36 0x1f340338508805f)) (q (w 0x5dc46a847709a2 0x237c22e81090e5a 0x2bc447846d0116 0x24da033c1050792) (w 0x2e1407680af86fa 0xb142db888f0c6e 0x2bd41e4859b01fa 0xc9401780670722))) (q (q (w 0x13c06b80110986 0x24053808f01e2 0x15c40cf402f825e 0x29c047802f1b0a) (w 0x69c1a3402f8012 0xbc6c980f7864a 0x24097804f01ae 0xbe078808f014e)) (q (w 0x20c4f78c9304d1 0xe241e48c950f66 0xbc078808f0012 0x3d2041c12f0022) (w 0xc0358db106d6 0x11ec19d819f002e 0x29c00880090106 0xbc04780f10602))))) (q (q (q (q (w 0x3c407b808e805f 0x240178d930e86 0x205c06c402f814e 0x1ae004802f0d86) (w 0x19c192801903b1 0x4bc035850101ae 0x1b7400486df0d86 0x36a41a78011005e)) (q (w 0x66004802f102e 0x1f441da83831155 0x646d786da80cf 0xbc40b86c30dba) (w 0x53c3d440198012 0xc42d8a950b6a 0x46c00f8be50712 0x4bc035c01f04f2))) (q (q (w 0x6401780110012 0x446d7879c8023 0x46004802f102e 0x66004804d021d) (w 0x4bc276830d18e1 0x20e186848e805f 0x42047c5b70c5d 0x139c69840198032)) (q (w 0x16dc04140a79ada 0x6401784f905ca 0x2409781b7014e 0x20e008815502ae) (w 0x29e36a85790e6d 0x6dc47184e71309 0x55c0aa8019025e 0x2f7c24740198022)))) (q (q (q (w 0x8ec27c87430ea6 0x640798453005e 0x44004812f0106 0x1343ba81e28033) (w 0x4400c80090d86 0x14041398204805f 0x6436f802f0e0e 0x2609780090022)) (q (w 0x14410440118a56 0xbe34588808033 0x42028c87901b9 0x22cc0d840118aa6) (w 0x36601e82f48107 0x22e2059c0b30da9 0x3c60ba84691112 0x3d62df851d0f9d))) (q (q (w 0x3de1f785ab0331 0x1242084c74b0d65 0x43e078888d02e6 0x20dc08cc18f0341) (w 0x7ba08ec319037a 0xc6469a8d1b0636 0x4d418c807c826b 0x53e04e8b37023a)) (q (w 0x53c03e88b30211 0xc64355811d026a 0x4bc046822480fb 0x2cdc03e8319023a) (w 0x77c2fd4135813a 0x23445c861b047e 0x47418d80d7002a 0x42409a807d0632)))))))) (q (q (q (q (q (q (w 0x1f609a83190d56 0x34340df87870765 0x15c08780e717ca 0x1f44f1867900a6) (w 0x35c18c877d03b2 0x362084c18f0636 0xc643be8109023a 0x144403e40d9831e)) (q (w 0x1f613580d90d16 0x242a06cc31b110d 0xc64110809f086a 0x7644f1809f825e) (w 0x1041e482f28213 0x248c18d880b110e 0x76403e809f0156 0x27245f241098212))) (q (q (w 0x27c08489e300a6 0x364367409f83b2 0x1d04083410980fa 0x4bc0848389041a) (w 0x29f204fc09f0006 0x63c04f410985fa 0x94581850a813f 0x76417b82a2804b)) (q (w 0x1cbc0ad818f0c52 0xc6435d870f0da2 0x35c27d809f0b3e 0x2b40ec410f80fa) (w 0x1acc239818f111e 0x251c32040ad8632 0x2ac56189230792 0x9ac04f810f015a)))) (q (q (q (w 0x16dc1868c58823b 0x76436b89130c3a 0x2b408e86d5031e 0x35c04f812f021e) (w 0x43e01e86b8815b 0x47638681cf0d9d 0x10c43d680db18c5 0x1b3c38683c9023a)) (q (w 0x221c056810f00e2 0xf418c809f00fa 0x27e18d809f015a 0x323400e89110211) (w 0x16f403081870fae 0x35c40584fb0712 0x7603e831b0006 0x1aec38780950da1))) (q (q (w 0x7418d80d709f6 0x1d8a00ec31900fa 0x1e0a04ac5d90ffe 0x2b618c847f0636) (w 0xc6452e822500e9 0x35c0c7825d025e 0x12b4056831b012a 0x202a00ec09f003a)) (q (w 0x1c418d87810b7a 0x1d618d807d003a 0x1d5c12c820f11d9 0x12b40ff8319110e) (w 0x1d400e807d0636 0x1d648f801d813e 0x1f618c828f0039 0xa8c30581530c51))))) (q (q (q (q (w 0x1c3c2fb844b047e 0x1d403e84fb0da2 0x35c00e804d03a6 0x1c3c044864680eb) (w 0x226218810a80fb 0x190203ac31b00e9 0x52c3cb40958452 0x1d406dc01d013f)) (q (w 0x42602b83b280eb 0x11e40f68a1906a1 0x57c2ae88a4823b 0x343400e804d03a6) (w 0x11a209ac31b0632 0x2342d683f50066 0x53e01e831903da 0x249a0a9cbc30079))) (q (q (w 0xf40a7815301e2 0x1340a5812f026a 0x7606d8075003a 0xb6a03ac04d0361) (w 0x7416d40db8e86 0x60bf800081e3 0x36e00e831b01b5 0x177a03ac31900e9)) (q (w 0xc6c3a141358636 0xd4442d8368829f 0x22020a9c40110be 0x7402841598a02) (w 0x14044b140518632 0xd540648b3c82b7 0xd8c06f40c986a2 0x2e040a68427170e)))) (q (q (q (w 0x8a41518b59111a 0x2ac09d889b03b2 0x37e18c86ab013a 0x16f42f182b50d91) (w 0x68c2458471034a 0x130c3e3831b01ae 0xc6435588790ce2 0x1b3434586d5094e)) (q (w 0x35cc368805101be 0x341c09a4051803a 0x4ea09ac01d0632 0x87c112414d8442) (w 0x53422c88b3020e 0x53609780030632 0x4d418c80db0105 0x20e00e831b0e86))) (q (q (w 0x764058cb590161 0x5ce055813b1136 0x234360877f0621 0x23618c86bb0d6e) (w 0x234112857100cd 0xc6404e81730d66 0x7409a8051025e 0x1164149408d8106)) (q (w 0xc64041808d01b6 0x2361c4814c8107 0x338c427889b0161 0x23618c808d1a6a) (w 0x4cc42080e9130d 0x1442bf8585011a 0x14604187a30106 0xdc4037825104d1)))))) (q (q (q (q (w 0x240411b88b91112 0xf240018c9504f2 0x236028812f0107 0x341c09d82ef0d6d) (w 0xf240e6801d0632 0x234044813300a2 0x37c1ec82928113 0xf9445e85d28163)) (q (w 0xc64218888f08ba 0x1a0a06dc3c9039a 0x223c2258b85015e 0xc6c06b85010e16) (w 0x40406e80db07b2 0x22408280b1025e 0x14404683c9003a 0x2740638224815f))) (q (q (w 0x41404680da81bf 0x22609780510112 0x22465a815b0db5 0x2c405786b70d66) (w 0x234028801d0632 0x4bc04187a28113 0x1d2028c08900a2 0x1e5c00e8051029e)) (q (w 0x14203ac0510296 0x14603a87a3123e 0x67418d801701b9 0x144686801d08f6) (w 0xb6c22c40178632 0x743a983191a1a 0x144014407580a2 0x14ec22688a28113)))) (q (q (q (w 0x22c475863710de 0x218c65a881f0fe6 0x3434044877f0202 0x14400e87530632) (w 0x3c200bc01700ea 0x5a03ac0511a1a 0x1e5c00b408987b2 0x1d428286aa802f)) (q (w 0x7418d80d7186e 0x5d4044831900a2 0x23e43314017802e 0x14043cc401d802e) (w 0x1d623d819c80a3 0x19a2044c8c501ad 0x198c32f828b0622 0x2be34582da811b))) (q (w 0x1bf2058cd7b1035 0xc08340db802e 0x5c04640f18712 0x1972046c31d0202) (w 0x4b4330410788ae 0x40400b865f0cd2 0x4be0b38796825b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4206335084793312657414),(1,1794187),(3,16711606407),(4,136352328269855),(5,1000285777286424601998200684576),(6,15704932475),(7,657604719695413264),(8,7084387457064460148767),(9,14362787926),(10,16711999689),(11,12953534495),(12,1121528813870252146),(13,14429413491),(14,1080970025924542575),(15,8670956108524597166144),(16,1058472920454586482),(17,68177975582745),(18,1017896538175750258),(19,581901339631721300074712416320),(20,128655343665262),(21,1121528814138736845),(22,117570212826463366564462609),(23,9187514478888448057454),(24,20273059675297900876215268911184486446),(25,5030631863957386541208316260008050),(26,1053929182143037470),(27,105565599793213),(28,1058466873409618054),(29,1053968769125105711),(30,129208120197234),(31,990912328974418034),(32,8633859932003519160335),(33,136355146326136),(34,114362967793803),(35,9150643533478849101855),(36,1080993118353580167),(37,16107331696),(38,1761313),(39,4665493998454194684039300328579104),(40,106110322008094),(42,1080982120619196528),(46,1053968764561678383),(47,69521278372129900352954400),(48,131956093378672),(49,824225809937866816),(51,1058464119999545458),(53,581901339779295268058558251072),(56,1080983769014222959),(58,8634112174819372351607),(60,30242472477686442374165415390542512145),(61,14942074387581001416719),(62,8855419025868775186482),(64,616566986015743304429209051250),(65,1085496717510975646),(66,475416732267682800230327599136),(67,8671010164365583343730),(68,114362766581806),(69,1761481),(70,1080990367359647799),(71,132501688254488),(72,594267438519785069531676008473),(73,14351832620417824284678),(74,119857035821084),(75,64987621918987124745617555),(76,1035913683047817277),(77,14698094737),(79,1974305),(81,8375353290849712988198),(82,4464630029828477083673),(83,136351925100664),(86,9187564044875917172851),(87,1121522763535597623),(88,4665493997849621111802283025719351),(89,9150422797168220258359),(90,1058464124160835726),(91,864778000343728161),(92,65893320037915421699211295),(93,8633940984702654357568),(94,1080985421302063216),(95,72542633438232373088231455),(96,990897481742262305),(97,1080960127635415152),(98,981871588105109534),(99,118211191423090),(100,14430142668),(101,8855473083362116059248),(102,8633787863964590661662),(103,783713204232380446),(104,4888575735319828703875573628756000),(105,8338914727844826472562),(107,1425454),(108,12952920171),(109,128655813984379),(110,8188248174),(111,7527091324077298565143),(112,1121496920247615591),(113,69521278372114504572428320),(114,531487985532100655),(118,4612235507614672707613),(119,594281947880321409593456713750),(120,8670960626970517553308),(121,986393882114883617),(122,4612222010011070980125),(123,1121523315506864242),(124,8855274891989404303407),(125,1121514519010885746),(126,1116998272919207993),(128,126456320417847),(130,132506923409594),(131,8043492053605885526046),(132,70727473659253063950786575),(133,981886983817388059),(134,16174547101),(135,8523377646835789021238),(136,100615783194655),(139,132505580740743),(140,1040433776692191342),(141,1736913),(142,596758131850837812301245366386),(143,4243043903368260198426),(144,864759855851618395),(145,72544183072846247602348055),(146,136354945482871),(147,475425195965905211499380949024),(148,569510452266649165075833020447),(149,1499259),(150,8634112160525720993847),(151,16174817439),(152,16174538905),(153,17594266632214),(155,17594266599438),(156,114911850405935),(159,75264672234076954474905714),(160,126451823632439),(162,981870488995717147),(163,6899902022266128687127),(164,391843407506751510),(169,4766935775472798573755141821939826),(172,8486321996116502831151),(175,12214255649),(177,569518312424488143691604410400),(178,120409409437729),(180,1080990369036755034),(181,1053968768856612918),(188,8338910223695174844530),(189,105563719999521),(190,14832820381),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,4612235493320014774298),(197,136347428249630),(198,92918531571846),(199,1892567),(200,99515601338502),(201,1058472919313989746),(203,132506654941366),(207,1117025214444388494),(211,4612230989720387510304),(213,1040455771018895529),(215,129207314268187),(218,120410953384050),(219,105563720744993),(220,127006076248183),(221,67078129041473),(222,102262299803703),(225,8671005660219756888199),(227,1117025206792323096),(228,121509457936414),(229,292766964819157017),(232,85214298890262),(233,14362001441),(235,594280740134890721262868619286),(236,14362820694),(238,9187564043223227007144),(240,119856968982552),(242,100613233631279),(244,58035302232925687024902176),(245,9150643533478043730034),(246,71032915284526946693070962),(247,8671010166566418759794),(248,1040451368609792110),(249,9150449851754554531870),(250,129207314391174),(251,14429577351),(253,968374535333167168),(255,1121523863517569138),(256,74962034757126900153139232),(257,132506923622619),(259,1058472920454709362),(261,8486150854382591680561),(262,127008425861322),(263,1121528813869965426),(264,16175030432),(267,34760712756848120325087279),(274,963870386419859479),(275,1080990362594361391),(276,1286297),(277,581900130853547714323231867041),(278,1040431573171953687),(279,11879440430),(280,70727990267159722550624282),(282,1085493960878817304),(286,63229301415995),(290,9150665991548769845295),(292,41210936098284319352232472753111040031),(294,1085497266528444589),(295,1121528812326428718),(297,1058456975187476648),(298,1121514519010951282),(300,1085496168560468137),(301,9187523489386238115992),(304,129758144364683),(305,1117019163639890030),(306,8855148791199837839390),(309,15503671382),(311,9150395788766475239538),(313,16174424110),(314,102816485367922),(315,1121524415823773900),(316,129207314808974),(317,100617327632498),(318,1017931725836279922),(319,837769598330101906),(320,119854485848119),(322,38386042735230309766337391595998986354),(324,968390481808597134),(325,102265185591326),(326,129207314342035),(328,981868289570226200),(329,8043618171432110120982),(330,8855491097757337174070),(331,136905372819687),(332,1116959785179602974),(333,71032952232041246404968562),(336,4390617853758443618327),(337,14765531289),(338,8486213909725110001694),(342,132506856513755),(344,136905372688499),(345,67078330392679),(347,8338914685510407348327),(348,9187559539076595515507),(356,71032472269865923859709983),(360,1040453024656056434),(361,995405479415799838),(362,8375353294700285845542),(363,4501419935184130924573),(365,1035930177064779831),(367,211686776753012753),(368,128655411011707),(369,136905372278937),(370,105563720712225),(373,132505581199499),(376,596749967690404270427043487776),(380,9187577556224219463794),(381,7896026205549476298782),(386,4169256924873861881881),(389,8855419042361449373723),(390,1253521),(391,67077927714871),(392,563017031550378087),(393,100059182383134),(394,1302685),(400,8633630217082751082527),(404,65893172346853301477097503),(406,1121520566727778418),(407,1080984316354281584),(409,35738154893344),(410,274842335795276693636498268182),(411,35737886392352),(416,132506923409578),(417,12214255644),(419,1080990366620835894),(420,8855491099956159103034),(421,131957099823215),(428,14429659271),(429,128657491148910),(432,1121528814004576413),(437,1017933924591100018),(442,7084387479601428234272),(443,1053968769125048378),(444,119854485848151),(445,1085473067607752728),(447,8855148803294063091727),(460,9187446934790850691186),(466,1117024664621293736),(470,75264118768700493536960559),(482,9187564045424867811442),(489,1121528812594897041),(491,981884782244642870),(498,118211795902578),(500,120410819158130),(503,120410953375858),(505,118211661160562),(506,120410684416114),(512,129207314751630),(523,475416732267682800230327386141),(526,531472590289027094),(534,9150296712869919252510),(537,13423059089),(555,68727396483163),(556,12215099446),(569,8043618185727237677083),(570,128653062004760),(572,129208120270962),(573,15705358563),(574,15436898419),(575,15705333875),(576,544971292731129894),(577,7674755322264263450666),(582,105561304514670),(585,1053968765031506022),(588,118208171499634),(589,4353724365611158724633),(602,64684246495680487078805535),(605,644073574545883183),(611,14698561741),(612,409845160357371926),(614,1053960522586808434),(617,616566985978863333128791556304),(631,9187564032779745624237),(644,16174891150),(649,106115086336030),(652,132504641609881),(653,616566985867966611231621955616),(658,10738704529),(660,134705409843314),(661,136901680873582),(662,134704335839346),(665,134155586650226),(666,134154512908402),(671,136905641074802),(673,64878904459323),(675,211686776753045521),(687,1040455773166420142),(690,544999332425162777),(701,69520097325599434847150112),(704,15705260155),(705,842271545871089778),(707,563017030879117372),(711,1053947878404218944),(718,67078129016879),(723,1017933926604423282),(726,9150643533480191475826),(727,1121528813870293106),(731,16174522521),(732,1058473471284658290),(733,14315123789751604543522),(734,1058470171944370350),(736,124259646742642),(737,124259109585010),(738,563009333156601885),(741,1121520566459342962),(742,128655411290235),(744,711649014735487006),(745,121510330515570),(746,1302574),(749,1035908187906162790),(752,83571139043352),(762,9187564045425672831090),(774,9187537022178641166450),(789,118209782112370),(794,136901480063090),(799,986399381619105906),(807,1053922586415644778),(808,1080993112984207494),(818,119861197480051),(823,819735405792378934),(825,837749804301860922),(828,391843406298734618),(829,69520318880206195565912095),(834,292764215570325529),(837,16711630971),(839,1017933926738862194),(840,1117010365936230430),(841,7896026148918587023374),(843,292764215570333721),(845,126456320450662),(846,1121528813870227632),(848,100063813460022),(849,14429708423),(851,9187559539075991535731),(858,1121520564580032626),(898,1053922586415644795),(899,1080990367291924544),(900,292764214429425678),(904,1121528264047370354),(909,120410952753266),(911,1099002568590942322),(915,1080930438875078768),(921,63229301317719),(925,1053968764830138415),(927,1121528812595151024),(928,14765531293),(929,131956831797359),(930,64878367170607),(932,35667370426252419142180911),(933,409860003831472150),(935,129206374768782),(936,126458467934310),(937,131957100691567),(938,63229100089403),(940,8486484160886587252763),(942,990912327095312498),(943,1058466322378612893),(944,680093575471693855),(947,14430109831),(948,132505983885488),(949,63229099958319),(951,8855139752660340957216),(955,35738154827808),(956,409860003831472142),(957,1080950779638833182),(958,136353804632183),(959,136354878374007),(961,75264524655623515695136942),(962,292766964282286097),(963,13288743054),(967,1058466322915270815),(968,247715573772001294),(969,837771247731761298),(970,126458199466099),(971,1974432),(977,14631256187),(978,292759816382922769),(979,80273610948732),(980,864771402066083904),(988,963875885588340800),(990,128655075270710),(991,117659959001207),(993,1116992773750186014),(994,1499182),(995,12483256435),(996,117657073311859),(997,1116998272918937664),(998,1116972981198831730),(999,562999985160208413),(1009,7674737343057508827270),(1010,136905372541043),(1011,120960977617035),(1015,67078128984111),(1017,1035947773277429850),(1018,1053928081825734717),(1019,1058466873409265803),(1020,136905372393641),(1022,4243142982560129671193),(1026,14630740083),(1027,8043744285425212391538),(1029,131957100232815),(1033,562985691307573277),(1036,14228734087),(1038,8486484158688973414439),(1042,119857371635742),(1043,68727396458543),(1044,15704481907),(1048,1116979576859156510),(1049,1058466873409724530),(1050,9150639008432972570679),(1051,837769594504372278),(1052,8486484158691322740766),(1055,9187537018878160076914),(1057,67078129066031),(1059,119858982248502),(1061,132506923409606),(1062,69823804902845401987997718),(1063,8043600154838469697559),(1064,1116976274834137143),(1066,129207314850002),(1067,16174973137),(1068,1035927979517992976),(1069,581898015011903361951812608114),(1070,129207784136843),(1071,129207314727054),(1072,119859653337152),(1075,136901345615986),(1078,128650780237934),(1082,986406529451647123),(1084,1035930181091385402),(1088,1035927978041565294),(1089,47758325821928834941206558),(1090,67077592113207),(1094,1794208),(1095,1974492),(1096,102266796204086),(1097,129207314825370),(1099,1080992565644091446),(1100,1080943079768596527),(1104,517974437200093243),(1110,132503030833198),(1113,986406528108871734),(1115,1116992773951840313),(1116,14832853192),(1118,7933045807684426907800),(1119,14698143901),(1124,85214298890254),(1127,819720010750189622),(1128,129207784546474),(1133,118211594076295),(1134,105565599522880),(1138,65892287042749350055206967),(1140,14698545352),(1141,1121530463741853896),(1142,1053941280395296874),(1144,8486186851289478258712),(1147,8855121769602073616408),(1149,10670751777),(1158,562985691509047322),(1161,4612231017210057252889),(1162,1531950),(1164,1085487371192238236),(1166,1121528813870252208),(1168,1085496168627806416),(1170,9187582057624823603383),(1174,4612230989720387518496),(1176,563014832325771329),(1181,98968060395688),(1185,131956831387759),(1190,69521130545940543480127518),(1192,136905641132146),(1197,644044985431482393),(1200,14430126215),(1202,37783433278374451018612767),(1203,13960298631),(1204,118211594502279),(1205,16174891143),(1207,1941709),(1214,136904701657257),(1216,292759816382890001),(1220,1058445978594369566),(1221,8855491084563197640734),(1227,1679563),(1229,1121528814205984976),(1233,562985691509030944),(1235,309520676490623888115099762719),(1241,864758206584119343),(1244,3357699264821437128733),(1247,13960282269),(1249,1080993118353596618),(1258,819754099772031030),(1264,9187564044875917402320),(1265,391843406298734606),(1274,4612231017210325770269),(1278,529893348768790962596945256530),(1291,129207314268231),(1299,127008761258150),(1303,1085496716772876464),(1311,8560329705972183711912),(1314,1058466323184050376),(1315,132506923581645),(1316,475423986523432632772171399199),(1324,544971292731113504),(1330,1085496716772851885),(1334,819735406262214710),(1338,136905372786861),(1350,8670987639222433071242),(1351,409845160357371918),(1352,136903493353653),(1355,127007821758663),(1365,129206576070795),(1369,1085496168627699915),(1371,1121528814071611596),(1375,549504033309073455),(1377,3357699267022003896351),(1383,127007150432391),(1389,136904701190297),(1397,4169256924873861890073),(1398,1802452),(1402,562985691509096480),(1416,8523413684433464967302),(1430,129207784661162),(1442,127008760782983),(1444,118211191423123),(1448,1121528813870399654),(1450,14832369821),(1452,1310865),(1453,4612194960922563051549),(1458,4280162600086766542898),(1459,981902378725728346),(1464,14765236377),(1472,119860995817628),(1474,121510666248348),(1475,119860257620124),(1476,7933045807683017572498),(1479,1085496717980590253),(1489,70728875539728028401917966),(1498,1058472916629209118),(1500,1058432781971808286),(1504,1121508470824566965),(1505,14698152093),(1506,1286289),(1510,136905372541104),(1511,136905372827849),(1516,508942495779250208),(1519,129207314538641),(1522,129207314366606),(1533,4612231017210325721117),(1537,124806650757288),(1553,8671005662968670716104),(1555,1040418382992457758),(1556,1040418383730794526),(1563,128658296397871),(1567,4058499894839288782865),(1569,517946946456313882),(1579,1035926881885814886),(1583,391843957598109727),(1590,1080969473349263407),(1598,6715173337014974275610),(1606,129207314808967),(1614,4612194960923368480800),(1626,126458199982199),(1627,136905372278929),(1628,594266230811238884687697133593),(1630,1085496717980688557),(1631,136905573703833),(1635,4464621008333423632416),(1639,8855419025868774957083),(1642,539799891397330277704535564320),(1643,3209999211442194341917),(1647,508942496047685664),(1650,386280816944244037240253308944),(1654,131953878589552),(1656,3947895998188370518033),(1658,131957099815024),(1659,131956026073200),(1660,1117019162029252638),(1667,126456051982451),(1670,15704998011),(1678,8855491099955487432747),(1680,128653464657950),(1684,119856432111632),(1689,1035927980054863896),(1700,981886981669904411),(1703,1080990362393010288),(1706,1058470170803527819),(1710,117655999504470),(1721,1080990366889271354),(1727,128658296504431),(1730,1053968771272532058),(1732,8707921663066107158703),(1736,981871590654828571),(1737,1117024664419237999),(1738,4464621008332886638617),(1751,1053968769527701568),(1758,1053968767246000158),(1761,132506922918027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a41088b870391 0x144083410d821a 0x19a432f81010106 0x2482028c31d002e) (w 0xf244748467096e 0x4bc028812c8107 0x3c2046c08d00a3 0x1ba083c389041a)) (q (w 0x84c12f406f8426 0x4be109832a825b 0x1d0a09ac23301ad 0x1b406b413b8426) (w 0x53610987e280db 0x17d20a7c2131015 0x84c306415b8426 0x5ce1098a3e82cf))) (q (q (w 0x2c420bac2131519 0x2e3c06b417f8426 0x6765ef80d68333 0x16f20d0cd8901ad) (w 0x84c3c141a58426 0x6c6109855e8353 0x1020d9c2130509 0x84c06740418426)) (q (w 0x1c61098070819f 0x35a065c2130195 0x93406b40bd817a 0x706109829a837f) (w 0x35a0e6c21303dd 0x2b3c06b40c38186 0x73e02681d281af 0x3c20e9c2d50349)))) (q (q (q (w 0xd9442f80690e82 0x1a61c4820d0072 0xc64078c18f05f5 0x1a400b80db81b6) (w 0xf20efc08d063a 0x36c0ef808d0502 0x36e18e8017011a 0x12b410781ff03b9)) (q (w 0xc7400e80da83bb 0x7400b810c803b 0x2fec034865c83bf 0x2340ef816f0c62) (w 0x5c33386550cd2 0x5c06c866080d3 0x2ed404640d981b6 0xc7400b80d900d2))) (q (q (w 0x96405681dc80d3 0x740348051052e 0x5e18c80170a26 0x89a00ec1f315e9) (w 0x4ec24640518202 0x2363f7872280d3 0x2b608087ef0d99 0x195c32a81a70cd1)) (q (w 0x197a06cc0170012 0x1e5c33140db8566 0xa2c0a580db02df 0x36600b800901b2) (w 0x69c39140db8baa 0x36c28086cd0dbe 0x23720d3c01705b6 0x22fc0f441dd802e))))) (q (q (q (q (w 0x5c0d387a303ba 0x14406d40d981b2 0x129c0e987a280a3 0x14434d8ced0346) (w 0x14606d81010276 0x146028809f01b1 0x29c0288d9305b5 0x3b432540d980a2)) (q (w 0x9e40b0837d0e26 0xf2403687970112 0x2433386d50e6e 0x1fbc06c8051002e) (w 0x29c02887210202 0x1b6057805180a2 0x22632f84f90cc5 0x89a053c2c30ff9))) (q (q (w 0xc4436b40af8d16 0x40436680510d16 0x270c01c40d98da2 0x19a2024c3890092) (w 0x1a9a06dc663193a 0x199421288eb080a 0x75c04e80ab0026 0xa7402480dd0112)) (q (w 0x14423e868b0202 0x302044c5d501b2 0x3660a580c196aa 0x52c00b80c1036d) (w 0x89c2ea80890183 0x226028868b0202 0x58600981d10591 0x69e64e89a70e1d)))) (q (q (q (w 0x61c419885b0385 0x82c02580bd0186 0x67400180491346 0x22400b87071ae6) (w 0x2342025c06d1286 0x31c47581350a52 0x4c0458067084a 0x22414e809d0156)) (q (w 0x12c0b4874b00a2 0x2240368d730ef6 0x17540288101015e 0x7c50b87488097) (w 0x89c02540898dbe 0x12e028868b0202 0x1754057c0d9036d 0x5c025806d0276))) (q (q (w 0x1b612a80c88097 0xefc1c181a10a29 0x13ac0df40bd89d2 0x19a46a486788187) (w 0x8bc1a6873e82d3 0x4141e281531846 0x8ac5e641538baa 0xf24236824f11d2)) (q (w 0x5c1ba86c2833b 0x10242b682bd11ca 0x1f944df8351006e 0x2f4236814b111e) (w 0x12c23e819d0792 0x6862ea801700a2 0x6fe0bb836104b5 0x6fc43380c3100d)))))) (q (q (q (q (q (w 0x1754036827302a6 0x93c236888f0342 0x14414e8017017a 0x1b7a0a9c04b0792) (w 0x374027c501009e 0x40400b80ad011a 0x11f40d280510d16 0x1404498408d82a6)) (q (w 0x40436686c30dae 0x140405840ad802e 0xc5401b80ad01ba 0x5c23e81a5011a) (w 0x27c0a9868b0202 0x15b2046c0510096 0x14fc2e980050f26 0x2e141db845d06d2))) (q (q (w 0x223c3c78143062a 0x414036846d025e 0x5c1e48153011a 0x12e028804b053a) (w 0x1952018c0311345 0x175432b40518baa 0x2360c7804a80db 0x2b61c480d703e9)) (q (w 0x4c114842d13f9 0x62c056865d07be 0x18c2056c29d0026 0x2b40838d91023e) (w 0x12c02386550cae 0xe2046c08d002e 0x175404640ad841a 0x23c0528714811b)))) (q (q (q (w 0x1b0c66386d0811f 0x29600b808d0daa 0x2340c580e50dc5 0x29400b804b008e) (w 0xcdc10b830e8163 0x29404682c50afe 0x11c0c582450162 0x15fc04680170096)) (q (w 0x13ec05940a5814a 0x692058c08d0da2 0x2d94291870f08e2 0x9b42a184fb0e4e) (w 0x2340c587c70162 0x73c00b804b008e 0x39439740a5814a 0x11c0c580a50daa))) (q (q (w 0x23604680170096 0x1b745fd856506f5 0x4c374853d0406 0xa7436186e7031e) (w 0x29604680170096 0x1b5c48981310c39 0xa7432a818f0026 0x23400b804b008e)) (q (w 0xdc0a28c428163 0x4c1788017011e 0x2c40c783c90406 0x294046804b053a) (w 0x29c3e781c6811f 0x80c00987130e6e 0x23c36a826d031e 0x234025829d014a))))) (q (q (q (q (w 0x6ca046c08d013e 0x11e40108207010e 0x65413f81ea8043 0x16b425783f502e6) (w 0x175423c81ed023a 0x21e00b8047176a 0x6b42dc83a508cd 0xe1c1a88a2706be)) (q (w 0xcc3fb81750f9a 0x7b404385ad07ea 0x2ed42ea8021007a 0x12c23c8017008e) (w 0x14ac010c08d053a 0x1a2c07c40338aae 0x1c3c4d38662808f 0xcc27d86e30e62))) (q (q (w 0x21e27d87328067 0xe409e812f01ad 0xe24106844708d2 0x92c342408d802e) (w 0x10cc11485fd0c3a 0x1b0c00a80ab0526 0x63c009808d002e 0x14414e804b0042)) (q (w 0x5c66a408f8da2 0x12c046818f0026 0x5a400940a5853a 0xa74025808d031e) (w 0x335c04a86228163 0x8a444140959586 0x29c04a865d0c2a 0x63c00980a50162)))) (q (q (q (w 0x9b414e804b011a 0x1b42047c5d5011e 0x155c0234095957e 0xca023c021011e) (w 0x12c0468557002e 0xce023808f053a 0x21e37180870db9 0xc540438abf00f9)) (q (w 0x23c023826d0066 0x4c2ab868b002e 0x12c010808d031e 0x21c2ea4033853a) (w 0x191c0ae860a808f 0xc3c18a84fb16b2 0x52c06080470baa 0x4c34580170066))) (q (q (w 0x12c010808d031e 0x840258297053a 0x11e09f82f88067 0x1f60d388430e61) (w 0x309a043c4fb08ad 0x66c2ea82bd18be 0x12cc51381670ade 0x25f441f838706a2)) (q (w 0xf40f680f70026 0x12c01084790986 0x1b8a010c033053a 0x149430840338176) (w 0x52c33480b702ae 0x2360a780dc8097 0x14600b800900a1 0x23e0108d0d0691))))))) (q (q (q (q (q (q (w 0x21e4052c18f0025 0x23e14e808f0aba 0xa62053c017025d 0x1b2058c0170012) (w 0x18a2036c0170012 0x163c01940918122 0x502019c0170042 0x5c01987b9031e)) (q (w 0x2c2019c08f053a 0x19a2058c0211a1a 0x8401440b39316 0x35e11480ee8177) (w 0xc0427b81cb0c4d 0x35c1a580910696 0x1d4c0c780130246 0xcc05980bb053a))) (q (q (w 0xce2ea8021011e 0x2462ae80a50281 0xce047829d0066 0xcc014c14f0051) (w 0x23c14e80910042 0xa42ea80c10067 0x8401981cf0aba 0x23e08080ba8067)) (q (w 0x5c6d78af51afd 0xc2048c02106ee 0x16ea018cc370e32 0x91c4d1402d805a) (w 0xb614f802c814b 0xaac05480931219 0x181c05285bb005a 0xc427e86810e2e)))) (q (q (q (w 0xb616082bf04da 0xb4018c5d51b79 0xddc01982730122 0x4046bf80171b5e) (w 0x23c0108c371a1a 0x134a016c033013e 0x24018409190ae 0x840478c37002e)) (q (w 0x22b42e984ee8063 0x219c476809388ce 0x315a052c24f0c4e 0x13f431288670126) (w 0x25940e58267014a 0xf24041824f1b0a 0x35fc1808c371a1a 0x840478daf06ee))) (q (q (w 0xb40188033002e 0x8461b85d4805b 0x23c0168dbd011e 0x2784233402d8042) (w 0x6f42d788570063 0xcc01680b10042 0x242ea8668811f 0xa7400e4093802e)) (q (w 0x14404980170012 0x80200ec5d500da 0x8414e801d09fe 0xcc04f8017011e) (w 0x61c0c08b50803b 0x1b61f4844480a3 0x7401083c90061 0x57a00ec033005a))))) (q (q (q (q (w 0x5c00840218f8a 0x19c3b086b28023 0x4d426f402d9166 0xe64016838312de) (w 0x4406e8cb50116 0x1aac00b80090d16 0xc4c00e83470d6e 0x7401087c5003a)) (q (w 0x1d42e287f28023 0x18dc360829509ca 0x1aac35d86b908b2 0x463e2801d0022) (w 0x41c01e83290d81 0x63c0ec84590ca6 0xb62ea801d0022 0x17ec35983cb11d1))) (q (q (w 0x1b0414a8079082e 0x3a40c7801503b2 0x18dc00886530012 0x1aac00b86ad08b2) (w 0x7401686b9112e 0x7401087c50baa 0x117416e8a908023 0x93c0cc819d13aa)) (q (w 0xf24236817708ce 0x194c0048273017a 0x7422c8011002e 0x219c06189d4805b) (w 0x11b40bb802d08fa 0x9cc1e48459049e 0x4400b86530012 0x42016c5d5003a)))) (q (q (q (w 0x1aac00b86ad0a36 0xc4a016c02d003a 0x5c01680318012 0x1d54355402d803a) (w 0xce00e86b70d72 0x11cc2d388b30121 0xcc360807901ce 0x4400482730bf6)) (q (w 0x1ae435580170d5a 0xb400e816b08f6 0xc2016c01d0626 0x5c35680110a36) (w 0x46016801d0d56 0x142431b837d01d9 0x1f945e0402d88b2 0x843e280108063))) (q (q (w 0x32743604011803a 0x79432f40218d76 0x4400e865319f2 0x98a019c0170012) (w 0x4400e86b70a02 0x1d400e889080eb 0x197a019c033064e 0x34433440758fde)) (q (w 0x2ee455f86630792 0x195c329812b176a 0x4401986670caa 0x1e600b8009003a) (w 0x4ac06e818f0d21 0x1e433084ff0ca6 0x2400e80330022 0x210c0084079802e)))))) (q (q (q (q (q (w 0x1a4400e86530256 0x5c0048079009a 0x52c00b800902de 0x20dc55f400980f2) (w 0x13600e80170d5a 0x18e00b80630dc5 0x1e5c45b892d0d81 0x24008804d0d76)) (q (w 0x7435580170d5a 0x1340e6810e809b 0xcc008801d0986 0x1343a286b8809b) (w 0x136008801d0d56 0x1e6008859d0d9d 0x13600483270099 0x134047c3270d7d))) (q (q (w 0xca026c009003a 0x74047804d0372 0x7400488fb0012 0x6a2017c02f0013) (w 0x29c008403388fe 0x23e2958008809b 0x42049c0110276 0x296004868b157e)) (q (w 0x2402680e10d99 0x18ea053c0110276 0x1b7a054c5ff178a 0x4409d8017047a) (w 0xf2c30340b1814e 0x1d6415c84670a8e 0x24c3ca85530cca 0x4423e81a50012)))) (q (q (q (w 0x4405380b101b6 0x2afc2ac81d8814f 0x11441d6828d1692 0x1ac01c832f030e) (w 0x5c0d280030712 0x134003868b0022 0x2a201cc0a70012 0x2aac0fd406b80ae)) (q (w 0x1c4401380670236 0x1ba436e845701c6 0x2402680170d86 0xe405380110276) (w 0x19e05286d0804f 0x2961cc83a304c1 0x22c576811b0ce6 0x19c02f87110c56))) (q (q (w 0x29c004804d000e 0x1942013c0270072 0x22c576811b014a 0x24c07187110c56) (w 0x1c0538039004e 0x18a013c009009a 0x7642aa804d0d16 0xe60138009031e)) (q (w 0x13400383890159 0x25400840638012 0x63c0ec85550d16 0x1f406d40678012) (w 0x442aa803900ce 0x240c781d90d16 0x18c01e802700c6 0x42013c0c1004e))))) (q (q (q (q (w 0x154c2bd40298052 0x9c00880b10052 0x1340048007065e 0x2afc3d440398006) (w 0x5c001836b065e 0x4400480070d16 0xadc2ed406388f6 0x614299406786d6)) (q (w 0x9ac6a7407d830e 0x2434580dd0aaa 0x24e0088027029e 0x109204ac795157d) (w 0x119c20283cb0172 0x199415c86a711d6 0x2c404a80090022 0x44004868b0072))) (q (q (w 0x2434581190126 0xe60088027029e 0x1c001806700c5 0x11ec01c8009009a) (w 0xdc2c34063804e 0x1c44576844b02fa 0x1ba401484e500be 0x1a2c00b86e30dc2)) (q (w 0x18c00480270072 0x5f401b8cde80cf 0x2400b871115da 0x53c34581630022) (w 0x2401380390022 0x1cc2049c06700c6 0x1b4468e830b0312 0x1a2c03180670126)))) (q (q (q (w 0x18e00480270022 0x9ec1fa89510a69 0xaea033c009009a 0x6140c08025124a) (w 0x22e4033818700fa 0x5402680070006 0x49c36440678012 0x76401380170052)) (q (w 0xe40318067031e 0x1de420b806a80fb 0x5c37480290dba 0x63c0ec80270022) (w 0x1f401c806300ce 0xdc5e286108053 0x5c395877719e2 0x1f401389a30022))) (q (q (w 0xde00880290486 0x105c44c8bc50c8d 0x37438787311346 0x19c03e8029006e) (w 0xe4031818f03b2 0x53c004868b002e 0x195a013c011004e 0x5c013865501b6)) (q (w 0x36408840278022 0xa6013804d002e 0x9c014817b0cad 0x14044504027802e) (w 0x440d287150e46 0x1a2c03c402988fa 0xe2404040378012 0x2400883c5034a)))))))) (q (q (q (q (q (q (q (w 0x10a201cc027009a 0xbac1aa8187004a 0x13400383990c56 0x1092012c009004e) (w 0x15b407d83e5055e 0x8c2031cab70a7e 0xed2033c64f008a 0x2acc241406b9566)) (q (w 0x12b434e83bf0472 0x1f6039812c80f3 0x134366850101c1 0x14aa040c0110012) (w 0x9c1588029009e 0x5c00880810012 0x3d44df8642809f 0x154c38580938fca))) (q (q (w 0xf240408029009e 0xa600480270562 0xa43668553006d 0x44014803a809f) (w 0x1c2c04987228053 0xf2402780290aa6 0xa600480270562 0x6ac284807d08d1)) (q (w 0x2474559892108fe 0xa42568a75052e 0x24008804d002e 0x532014c0270792) (w 0x2f3c28a836904ae 0x1fe431a880709d6 0x1c0828039004a 0xf240048011009a)))) (q (q (q (w 0xa401b8025804e 0x1143d285fc806f 0x22c4df86730216 0xdc02f84cd00c6) (w 0x13400380170d86 0x2401280830792 0xde01380110052 0x142411c84bb00cd)) (q (w 0x26fc4cb87690216 0x133423380630116 0x20c01b808f01c6 0x1340038025186e) (w 0x9c1e480090022 0x2401480190052 0x722003c0270792 0x197a012c4670116))) (q (q (w 0x943458011129a 0x2401383c9000e 0x13fc0ed8078804b 0xa5c4cd866109e6) (w 0x1c32a802514ea 0x9c00880090792 0x8435540078182 0x4400e80170d5a)) (q (w 0x1adc280802e802f 0x5a010c011003a 0x8200bc007064e 0xb2010c007064e) (w 0x1acc33786c100ca 0x32d445986a30932 0x1aac35b850101ba 0x243458011003a))))) (q (q (q (q (w 0xc9c0108017000e 0xc9c0194021800e 0x8414b80070022 0xf2400c80170012) (w 0x23ec0048021002e 0xb9c003c01d000e 0x4618b80068013 0x1a00bc275000d)) (q (w 0x160c003401983ce 0x8608a8006803b 0x1a012c113000d 0x3fc00340278206) (w 0xb618f80068053 0x1a017c915000d 0x18fc00340338646 0xe635a8006806f))) (q (q (w 0x1a01dc75d000d 0x1d7c003404d9aaa 0x260048084809f 0x1a02fccbd000d) (w 0x9f400340638b9a 0x19e0a3800680cb 0x1a03cc2e1000d 0x154003407d90ea)) (q (w 0x15d416286e8800f 0x1a3c4b0826e80ab 0x1f9a040c3ef01a6 0xfbc04085490b82) (w 0x642040c68f0e3e 0x1cda013c0270052 0x1b2014c7130aee 0xc243bb406d889e)))) (q (q (q (w 0x1ab422c86370d82 0x2162ba86e88107 0xb5a02ac0551069 0x245b3408b87be) (w 0xba004c0130f7e 0x2202047cd07044e 0x12440240938276 0x341c436847d0126)) (q (w 0x1ba2049c02f0276 0x1892025c5730096 0x1e44312409585c6 0x29e3f786b6814b) (w 0xc1f881f70305 0x2a64498b2d17ca 0x4dc54780a10469 0x278c00980a90e16))) (q (q (w 0x2a6017850108fa 0x45c14480970bb5 0x4c04e86251b86 0xaa4342860704ce) (w 0x86402b848118be 0xb1405480530436 0x140452387210dbe 0x11f4683802f1102)) (q (w 0xbc03a80110126 0x341c01780a71a0e 0x25e683802f0e76 0x181a056c7ef005d) (w 0x252058c057196e 0x315c05881370142 0x17c683802f015a 0x1d423e8093012e)))))) (q (q (q (q (q (w 0xbc39d8d07005e 0x341c01780a71a0e 0x25e0ac802e812b 0x1b7c0a881550469) (w 0x24c04b80110167 0x341c0178075012a 0x6c4f18d5c812b 0x25c0298be4812f)) (q (w 0x25205cc829100a 0x2e433440bb8d42 0x2ee04a85730176 0x8c05b85b70bc1) (w 0x2ec00880238ae6 0x181a049c093012a 0x189410e8057061a 0xc204ac02f0d0a))) (q (q (w 0x1c24312803185ba 0xbc52380950436 0x1b7c32f809308fa 0x440478d0701ba) (w 0x151465f80a4812b 0x11f410c8a470e7e 0x25406e802f0472 0x197c04780931a0e)) (q (w 0x1a1410a8136812b 0x234401886250142 0x11f4017809503aa 0x1b7c32f808f0126) (w 0x296439040318022 0xc600886df0062 0xc406e82190151 0x197c0478d07005e)))) (q (q (q (w 0x29c683802f0fde 0xbc39d8d07005e 0x19a405c80319a0e 0x15cc36080310ae6) (w 0x1fbc05940318062 0x341c0178075005e 0x4401180310022 0x12c06e40238062)) (q (w 0x4ec0188d070022 0x2324011c02f0046 0x26403d800a8063 0x45c2ed802700ee) (w 0x15c30386790026 0x11f442e82830062 0x4436f87170d02 0x2e01180e7005e))) (q (q (w 0x4cc05089f50469 0x1c841e682790e16 0x14c02b80b10c0e 0x1b7c0058c571192) (w 0x11f402f80110e46 0x1fbc01180e7005e 0x197a005cd07005e 0x341c017800b1366)) (q (w 0x26cc35b400b8022 0x44683802f0016 0x44683802f00d2 0x357463e86688017) (w 0x39c00585730036 0xbc683805d0046 0x8e11681368017 0x2144187821b0551))))) (q (q (q (q (w 0x30a406e40278aae 0x941b287a68063 0x25c0298be510be 0x2014414801b0f92) (w 0x63c005401b8ae6 0x2c00d830e8097 0x217c1b2818680bb 0x186001804900c2)) (q (w 0x1840998bc5199d 0xdfc0c780130156 0x14c017805d09f6 0xbc046800b0046) (w 0x6e005801b0aae 0x1a4a011c2031009 0x80c005405d8096 0x26e40b6863a80c3))) (q (q (w 0x1812034c6dd0bfe 0x9c0b8822919ca 0xa5c030879700d2 0x15c02580130156) (w 0x6c011802f00ba 0x9400740238016 0x9e45f28365079a 0x8a007c00310be)) (q (w 0x5c408440238022 0xab43cb8069004e 0x20a42ab813700ae 0x4c055801b0352) (w 0x2c011847f0362 0xc200dc011005e 0x8e017866309f6 0x19a2012c265005d)))) (q (q (q (w 0x6c00585570046 0x195c0f988128047 0x146416982a2804f 0x18542db8631004e) (w 0xa5c41886670aca 0x19a4011804b0cb6 0x19a4066801b0016 0x6e01785570036)) (q (w 0x1aea011c2430105 0x1b042b9802f1086 0x2c0c780130aaa 0x112c04540278036) (w 0x80c44786370d66 0x4c360857308b2 0x1dac35c4031831e 0x63c00980270062))) (q (q (w 0xbc005801b0ca6 0xe34026400b805a 0x18bc04d86108037 0xc61bc81ce804f) (w 0x52c5e180f30015 0x1b8a025c0110016 0xbc01884fb017e 0xc6008800b0096)) (q (w 0xc6018809f0015 0x12e01885730cd1 0x2c0e785550049 0x52c08680310096) (w 0x184a005c0310016 0xb0c317862916b6 0xe2403e40258ede 0x2e019800a8063))))))) (q (q (q (q (q (q (w 0x70441f84b31489 0x12e017832d12fa 0x3423a82670935 0x1763de80dc809b) (w 0xfa030c8270cd1 0x1b7a01fc00b05a2 0xb4034c6ad110a 0x1aec6ca86be80eb)) (q (w 0x12203bc02f0c36 0x33d40dd407b88f2 0x1574017814f15d6 0x15bc29f827680fb) (w 0x1852045c00b0ada 0x1e1c2ff408f9972 0xd9409b805300ae 0x23da049c6570f52))) (q (q (w 0xbc2ae807d08ea 0x1b045ad863680fb 0xb403e86bb08b2 0x22e401d8093005e) (w 0xbc001807b002a 0xb40c782250026 0x2bac67b40158016 0x23da049c02f0376)) (q (w 0x24e017809303c2 0x25600580150079 0x2404a814f06b5 0xb4017818f002a) (w 0xec4b58050802b 0x12b41e488b91566 0xb4017815b032e 0x5401dc0030016)))) (q (q (q (w 0x14c1e4806a80a3 0x1ae2035c657026e 0x25627f8627066a 0xb4017815b01ba) (w 0xbc0ad85810016 0x33c06e40978016 0x160403580970133 0x12b411280510012)) (q (w 0xbc00a815b031e 0x25a200ac00b005a 0x224356405187de 0x1ae005802d005e) (w 0x96017804f0049 0x31b4111870911e1 0x9420083c700a6 0x1944646802f0276))) (q (q (w 0xc0058389006e 0xf2c22c8176804b 0x1ac6468025111a 0xdc3288051196a) (w 0x2c01683890006 0xbc09d804908e2 0x32d4035808f002a 0xdc238865100a2)) (q (w 0x2c01683890092 0x54017813b0006 0xfbc0328b88804b 0x1d2024c00b005a) (w 0x1b02027c6e1010a 0x13c03e86b9104e 0x11ec0248013196a 0xb4017813b004a))))) (q (q (q (q (w 0x6341294025802a 0x299401b8c8d0322 0x2c0018389078a 0xcb4024809080cb) (w 0x2c012806508f6 0x218403a4025802a 0xa42024c025002a 0x1ae1eb802f060a)) (q (w 0x1f61f288bd01f5 0x181c044c74f0512 0x156c384898100a6 0x2c0168d33005e) (w 0x17ec0298088811f 0xb40178981026e 0xb4035808f0016 0x24605082908113))) (q (q (w 0xbc04880870d81 0x21e0168089109e 0x5dc02283f30ca1 0x2e0406f84250ece) (w 0x284388811b08b2 0x22404e80871a66 0x2c0038025005a 0xbc00a813b0092)) (q (w 0x26244128842808b 0x2c0168007008a 0x32a022c02f004a 0x1a5c329408799ee) (w 0x21c121806b0c2a 0x21e017813b196a 0xbc09d802d00d5 0x226575802e80d7)))) (q (q (q (w 0x34cc0448023005d 0x210a011c02d00d6 0x8c329865f0ab6 0x21c00380450b02) (w 0xb4017813b0092 0x8e01280150016 0xbc36f85010091 0x3ec39f4045802a)) (q (w 0x370c11c801d145e 0x34a43428117079a 0xbc4c080dd0016 0x315a024c0910522) (w 0x1241ad406b87a6 0x172c1e989d48093 0xf5a044c00b0072 0x23a024c02d0092))) (q (q (w 0x23e0168d330142 0x11ec01c85cb00d5 0x260442c8cb7011e 0x34cc017855b0142) (w 0x246201cc00b005a 0x11643cb817700e6 0xe403e8857016a 0x8c02280250092)) (q (w 0x1ae005802d002a 0x1ce0168cb70111 0x21642a380eb0685 0xe4035847b00e6) (w 0x9401780490fe6 0xb400a80450046 0xb400a80251072 0x18944ad80b48073)))))) (q (q (q (q (q (w 0x14040678c370d6e 0xbc03e88570072 0x8c00a800b005a 0xd3426880468073) (w 0x14c39f8515076a 0x278c65b83cd0472 0x26040f08d290d0a 0x2c016802f0376)) (q (w 0x4c0dd85810056 0x1892015c02d196a 0xbc0158501066a 0xac06780c48057) (w 0xb465a8225005e 0x140422b402b8016 0xac35b86b30d82 0x8c0228039196a))) (q (q (w 0xb40178015004a 0x19e400f81ae802b 0x15dc2ba86dd0dc2 0x8e005802d0d5a) (w 0x223c1ab88b90079 0x1b843718479109a 0x8c06e84ff09f6 0x3f4017818f0026)) (q (w 0x1ba400a87cb0dce 0x2c01686ad0142 0x2f92011c6570c3e 0x15dc07386dd003e) (w 0x140403a804f0266 0x1ba405080230dbe 0xbc32b861f0d5a 0x1f32011c00b005a)))) (q (q (q (w 0xe240078037168a 0xc005847900f6 0x17402681ba801f 0x63c1128981001e) (w 0x8c0168015005e 0xb40498076804b 0x5fc2e18a968057 0x2c016802f003a)) (q (w 0x5c0e2893a8073 0xd940bc85b90326 0x17c5238039000a 0x11e400d802b000b) (w 0x940c7835b0016 0x49200bc023002a 0x12012c015005a 0x25423c800f0036))) (q (q (w 0x9240c782251302 0x9400b859b09f6 0x8c0168015005e 0x1f0c03040058016) (w 0x540178005184e 0x1f32002c00b005a 0xc1c4803100a2 0x2074154400f8016)) (q (w 0x374016877f005e 0xf5c00bc02d0efe 0x143bf80fd001e 0x22ca007c02d002a) (w 0x233a00dc02d00ce 0x3c00d884f0122 0xb400a80050efe 0x2041ad400f8016))))) (q (q (q (q (w 0x143bf800f08f6 0x3e005802d002a 0x1aea00dc02d02c1 0x17ec6ca8a6d0a12) (w 0xdc00d861b0d7e 0x2c01689810712 0x1fc000401b805e 0xedc1a9841d0e92)) (q (w 0xf34029805b00b2 0x1d4469489e30266 0x2c016877f0376 0x21c1eb802f1302) (w 0x143bf84c30036 0x5400782250026 0x6ea000c023005a 0x174016877f0642))) (q (q (w 0x3f400780130002 0x54002877f0046 0x28419a4001805a 0x428086b70c4a) (w 0xb40028023005e 0xc446d85d08003 0xba007c00307de 0x209200dc00b0132)) (q (w 0x89400d8d21001e 0x197c0d182a9013a 0x143bf80010ca6 0xb4017801501fa) (w 0x4401982e50016 0x1624987228003 0x2c23c802d0095 0x1b742bb80ac801f)))) (q (q (q (w 0x331c01440158dd2 0xe3400e80fa8037 0xd0426f83590192 0x2c000801909d6) (w 0x7609086c08033 0x291c42583530145 0xb1400b809d018e 0xa42cd800b005e)) (q (w 0xbc40e88470ea2 0x3c01e40178efe 0x4e461f400f8016 0x1b7c2ff82790346) (w 0x2c01786ad003e 0x7e00780010136 0xbc1d68b710cf5 0x9e2011c0010136))) (q (q (w 0x31b411180530236 0x3c005802f0e22 0x68c03280010136 0x8e007802f0046) (w 0x46c01b89670ca1 0x1b403283890006 0x8c2fd854701ce 0x26c005802f003e)) (q (w 0x16dc33d401f8002 0x26c00f85010276 0x7e0078001005e 0xc346948241187d) (w 0x3c017881d0b36 0x1ba011c8610002 0x1d9c1d1817104c2 0x2bb40648b81016a))))))))) (q (q (q (q (q (w 0xbc38882290236 0x96000800f0016 0x2e1402380191805 0x942db888f05c6) (w 0x66000800b10ce 0x2b4114830d0cf5 0x3c01780190012 0x3e00f80230002)) (q (w 0x2cb200cc3e910a9 0x46c6468183030e 0xe2400180370032 0x5436f401f8016) (w 0x2c00f803d0efe 0x13242f94015801e 0x183a011c2df0c0a 0x6c06e4025998e))) (q (q (w 0x1dfc0178071000e 0x4a2003c00b007a 0x1c2db830d002e 0xf43bf8001005e) (w 0x3c00f80150016 0x5e1868000800f 0x4dc02b802506fd 0x3c00a802f002e)) (q (w 0x5600380130156 0x542db830d0045 0xbc00380130156 0x72003c01f0002) (w 0x1c35986b70a02 0x3c00f803d0efe 0x1742003c00b005e 0xc00c80371032)))) (q (q (q (w 0x314003800b0712 0xbc00380cf1312 0xe057802d0016 0x4da003c55d0375) (w 0x331c67a400f8542 0x15402140158086 0x6e04286e08033 0x15b4045852d098d)) (q (w 0x83c6368337057a 0xbc56d809b1276 0x1c1200ec00b0002 0x2c01f871b0042) (w 0x1fd200fc58100f2 0x26042db80270aea 0x4c0558333002a 0xbc00e8019003e))) (q (q (w 0x34031800101aa 0xc00d87bd0b02 0x160419681b4802b 0x166425a800b08f6) (w 0x140d1800d04ce 0xbc00187bd002a 0x278c029819e803b 0x2045ec801319ea)) (q (w 0x5423d801d0032 0xbc2c087bd0036 0xc69080030016 0x665248012802b) (w 0x6e017803b029d 0x18dc36083090f09 0x6c00384590bf6 0x3dc04d80130032))))) (q (q (q (w 0x2c00a8003005e 0x83c04640078002 0x1c0c78009100e 0x4017886715b6) (w 0x1e00580150006 0x37427f80411745 0x63c009877d002e 0x54001802f000e)) (q (w 0x30dc00a8068800f 0x26001802f000e 0x15c120800f0105 0x5c00480dd10b2) (w 0xbc0038c37002a 0x33c07840078006 0x194c152802f0016 0xbc00a8007019e))) (q (q (w 0x7c40b280078016 0x6dc2db814f0aba 0xc01780010016 0x2600381cf02be) (w 0x1413381a30291 0x2ac001802f001a 0x2400381cf02be 0x53c0af855d01ba)) (q (w 0xc00081b70b6e 0xd40178007039e 0x57c2ae85b7029e 0xbc00381cf036e) (w 0xcc01680030002 0x22 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h95 h97 h103 h108 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R u34 Z2119 34),Z3904⟩,⟨(R u65 Z437 65),Z1286,(R u34 (R u18 Z2551 18) 34),Z4005⟩,⟨Z651,Z1504,(R u63 Z2824 63),Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1880 103),(R u63 Z3138 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1153 u31 31) u151 151),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3929⟩,⟨Z518,Z1351,(R (R Z2645 u119 119) u123 123),Z4029⟩,⟨(R Z695 u142 142),(R u127 (R u95 Z1594 95) 127),(R Z2933 u185 185),Z4156⟩,⟨Z934,(R u98 Z1944 98),(R u63 Z3242 63),Z934⟩⟩,⟨⟨(R u65 Z238 65),Z1190,(R (R Z2323 u111 111) u125 125),Z3951⟩,⟨Z554,Z1399,(R Z2699 u114 114),(R Z4049 u126 126)⟩,⟨(R u95 Z756 95),Z1649,Z2995,(R u95 Z756 95)⟩,⟨(R u82 Z998 82),(R u103 Z2041 103),Z3489,(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1232,(R u63 Z2398 63),Z3976⟩,⟨(R Z615 u108 108),Z1439,(R (R Z2752 u119 119) u125 125),Z4074⟩,⟨(R u112 Z807 112),(R u103 Z1789 103),(R Z3092 u188 188),(R u112 Z807 112)⟩,⟨Z1048,Z2089,Z3756,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),(R u98 Z2160 98),Z3913⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),(R Z2615 u179 179),Z4010⟩,⟨Z656,Z1516,(R Z2883 u184 184),(R Z4123 u126 126)⟩,⟨(R u18 Z890 18),(R u103 Z1892 103),(R Z3199 u190 190),(R u18 Z890 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u95 Z1157 95),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3936⟩,⟨Z529,(R (R Z1366 u31 31) u155 155),Z2671,(R Z4033 u126 126)⟩,⟨Z719,(R u127 (R u95 Z1599 95) 127),Z2946,Z4160⟩,⟨Z951,(R u103 Z1985 103),(R u63 Z3266 63),Z951⟩⟩,⟨⟨Z276,Z1199,(R (R Z2328 u111 111) u125 125),Z3958⟩,⟨Z559,Z1404,(R Z2721 u181 181),Z4055⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z3017 u114 114) u126 126),(R Z772 u111 111)⟩,⟨(R u82 Z1008 82),(R u112 (R u103 Z2045 103) 112),Z3496,(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 Z344 103),Z1236,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),(R Z3980 u126 126)⟩,⟨Z621,Z1457,Z2782,(R Z4078 u126 126)⟩,⟨Z814,(R Z1796 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),Z814⟩,⟨Z1059,Z2096,Z3813,Z1059⟩⟩⟩,⟨⟨⟨Z88,Z1126,Z2170,(R Z3917 u126 126)⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2623,(R Z4016 u126 126)⟩,⟨Z660,Z1534,(R (R Z2906 u119 119) u128 128),Z4130⟩,⟨(R u82 Z903 82),(R Z1903 u97 97),(R u63 Z3232 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1166 95),Z2295,Z3940⟩,⟨Z542,(R u95 Z1372 95),Z2680,Z4039⟩,⟨Z737,(R (R Z1628 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),(R Z4164 u126 126)⟩,⟨Z962,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3273 63),Z962⟩⟩,⟨⟨(R Z298 u66 66),Z1217,(R u112 Z2357 112),Z3963⟩,⟨Z563,Z1418,Z2732,Z4061⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3025 63),Z780⟩,⟨(R u82 Z1012 82),(R u112 Z2052 112),Z3525,(R u82 Z1012 82)⟩⟩,⟨⟨Z384,Z1260,Z2488,Z3985⟩,⟨Z631,(R (R Z1473 u31 31) u157 157),(R (R Z2800 u114 114) u126 126),Z4093⟩,⟨(R u112 Z821 112),(R u98 Z1828 98),(R (R Z3123 u108 108) u128 128),(R u112 Z821 112)⟩,⟨Z1070,Z2103,Z3895,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1139,(R Z2193 u171 171),Z3922⟩,⟨Z498,(R u82 Z1332 82),(R (R Z2641 u119 119) u123 123),Z4020⟩,⟨Z667,(R u127 (R u95 Z1586 95) 127),(R Z2911 u128 128),Z4143⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),(R u63 Z3237 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R Z2302 u173 173),Z3945⟩,⟨Z546,(R u95 Z1384 95),Z2691,Z4045⟩,⟨(R (R Z750 u31 31) u143 143),(R u95 Z1635 95),(R (R Z2964 u123 123) u125 125),(R (R Z750 u31 31) u143 143)⟩,⟨Z967,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3325,Z967⟩⟩,⟨⟨Z314,Z1226,(R u112 Z2368 112),Z3967⟩,⟨Z597,Z1430,(R (R Z2747 u119 119) u125 125),Z4065⟩,⟨Z788,(R u103 Z1779 103),(R u63 Z3035 63),Z788⟩,⟨Z1037,Z2056,Z3582,Z1037⟩⟩,⟨⟨(R u1 Z420 1),Z1274,Z2525,Z3991⟩,⟨Z645,Z1490,(R u63 Z2811 63),(R Z4101 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u63 Z3128 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1077 18),(R Z2112 u97 97),Z3900,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),(R u98 Z2148 98),Z3907⟩,⟨(R u65 Z440 65),Z1288,(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨Z652,Z1510,Z2859,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1881 103),(R u63 Z3139 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1154 u31 31) u151 151),(R (R Z2218 u108 108) u111 111),Z3930⟩,⟨Z519,Z1356,(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z701,(R u127 (R u95 Z1595 95) 127),(R Z2934 u185 185),(R Z4157 u126 126)⟩,⟨Z935,(R u98 Z1948 98),(R u63 Z3244 63),Z935⟩⟩,⟨⟨(R u65 Z239 65),Z1191,(R Z2324 u111 111),Z3955⟩,⟨Z556,Z1400,Z2700,Z4050⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1663 1) 34),Z3001,(R u95 Z758 95)⟩,⟨(R u82 Z999 82),(R u112 (R u103 Z2042 103) 112),Z3491,(R u82 Z999 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1233,(R u63 Z2401 63),Z3977⟩,⟨(R Z616 u108 108),Z1440,Z2753,Z4075⟩,⟨(R u112 Z810 112),(R u103 Z1790 103),(R Z3093 u188 188),(R u112 Z810 112)⟩,⟨Z1053,Z2091,Z3773,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),(R u98 Z2161 98),Z3914⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),(R Z2616 u179 179),Z4011⟩,⟨Z657,Z1527,(R Z2884 u184 184),Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1893 103),(R Z3200 u190 190),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1158,(R (R Z2222 u111 111) u123 123),Z3937⟩,⟨Z531,(R (R Z1367 u31 31) u155 155),Z2673,Z4034⟩,⟨Z720,(R u95 Z1600 95),Z2947,(R Z4161 u126 126)⟩,⟨Z952,(R u103 Z1988 103),(R u63 Z3268 63),Z952⟩⟩,⟨⟨Z277,Z1202,Z2329,Z3959⟩,⟨Z560,Z1407,(R Z2722 u181 181),Z4057⟩,⟨Z777,(R u98 Z1735 98),(R u63 Z3019 63),Z777⟩,⟨(R u82 Z1009 82),(R u112 (R u103 Z2046 103) 112),Z3505,(R u82 Z1009 82)⟩⟩,⟨⟨(R u103 Z345 103),Z1247,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3982⟩,⟨Z622,(R (R Z1469 u31 31) u157 157),Z2783,Z4081⟩,⟨(R u112 Z816 112),(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),(R u112 Z816 112)⟩,⟨Z1064,Z2097,Z3854,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,Z2175,Z3918⟩,⟨Z455,(R u82 Z1328 82),Z2624,Z4017⟩,⟨Z663,(R Z1549 u126 126),(R (R Z2907 u119 119) u128 128),Z4131⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R u63 Z3233 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1169 95),(R Z2297 u173 173),Z3942⟩,⟨Z543,(R u95 Z1373 95),Z2681,Z4040⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z1629 u31 31) u160 160),(R (R Z2960 u123 123) u125 125),Z4165⟩,⟨Z963,(R (R u103 Z2006 103) u111 111),Z3317,Z963⟩⟩,⟨⟨Z300,Z1218,(R u112 Z2359 112),Z3964⟩,⟨Z564,Z1424,Z2733,Z4062⟩,⟨Z782,Z1746,(R u63 Z3029 63),Z782⟩,⟨Z1021,Z2053,Z3553,Z1021⟩⟩,⟨⟨Z387,Z1265,Z2499,Z3986⟩,⟨Z632,(R u95 Z1484 95),(R (R Z2804 u114 114) u126 126),Z4095⟩,⟨(R u112 Z822 112),(R u98 Z1829 98),(R u63 Z3125 63),(R u112 Z822 112)⟩,⟨Z1072,Z2106,Z3896,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1148,(R Z2195 u171 171),Z3923⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),(R (R Z2642 u119 119) u123 123),Z4023⟩,⟨Z668,(R u127 (R u95 Z1588 95) 127),Z2912,Z4153⟩,⟨Z917,(R u98 Z1937 98),(R u63 Z3238 63),Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1184,Z2307,Z3946⟩,⟨Z547,(R Z1391 u123 123),Z2693,Z4046⟩,⟨Z752,(R u95 Z1637 95),Z2965,Z752⟩,⟨Z970,Z2011,Z3327,Z970⟩⟩,⟨⟨Z317,Z1227,(R u112 Z2370 112),Z3970⟩,⟨Z608,Z1433,(R (R Z2748 u119 119) u125 125),Z4068⟩,⟨Z789,Z1780,(R u63 Z3036 63),Z789⟩,⟨Z1038,(R u112 Z2057 112),Z3613,Z1038⟩⟩,⟨⟨(R u1 Z421 1),Z1277,(R (R Z2537 u97 97) u114 114),Z3995⟩,⟨Z646,(R Z1498 u125 125),(R u63 Z2815 63),Z4114⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u108 108),(R u63 Z3135 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1082 18),(R Z2114 u97 97),Z3901,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R u98 Z2151 98),Z3908⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z4008⟩,⟨Z653,Z1513,(R Z2880 u184 184),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1882 103),(R u63 Z3140 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u151 151),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3934⟩,⟨Z522,(R (R Z1363 u31 31) u155 155),Z2647,Z4031⟩,⟨Z713,(R u127 (R u95 Z1597 95) 127),(R Z2935 u185 185),Z4158⟩,⟨Z940,(R u98 Z1950 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z940⟩⟩,⟨⟨Z244,Z1192,(R (R Z2325 u111 111) u125 125),Z3956⟩,⟨Z557,Z1401,Z2703,Z4051⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),Z3007,Z761⟩,⟨(R u82 Z1000 82),(R u103 Z2043 103),Z3493,(R u82 Z1000 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1234,(R u112 Z2476 112),Z3978⟩,⟨(R Z617 u108 108),Z1441,Z2755,Z4076⟩,⟨(R u112 Z812 112),(R u103 Z1791 103),(R Z3094 u188 188),(R u112 Z812 112)⟩,⟨Z1057,Z2093,Z3774,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),(R u98 Z2163 98),Z3915⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R Z2619 u179 179),Z4012⟩,⟨Z658,Z1528,Z2897,Z4128⟩,⟨(R u82 Z901 82),(R u103 Z1894 103),(R Z3201 u190 190),(R u82 Z901 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1160 95),Z2233,Z3938⟩,⟨Z539,(R u95 Z1368 95),Z2678,Z4035⟩,⟨Z722,Z1606,Z2948,Z4162⟩,⟨Z953,(R u103 Z1991 103),(R u63 Z3269 63),Z953⟩⟩,⟨⟨(R Z295 u66 66),Z1212,Z2339,(R Z3960 u126 126)⟩,⟨Z561,Z1412,(R Z2724 u181 181),Z4059⟩,⟨Z778,(R u98 Z1736 98),(R u63 Z3023 63),Z778⟩,⟨(R u82 Z1010 82),(R u103 Z2047 103),Z3521,(R u82 Z1010 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1248,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3983⟩,⟨Z628,(R (R Z1470 u31 31) u157 157),Z2789,Z4083⟩,⟨(R u112 Z818 112),(R u34 Z1811 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u112 Z818 112)⟩,⟨Z1065,Z2100,Z3866,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1132,Z2183,Z3919⟩,⟨Z486,(R u82 Z1329 82),Z2630,Z4018⟩,⟨Z664,(R Z1550 u126 126),(R (R Z2909 u119 119) u128 128),(R Z4132 u126 126)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u63 Z3234 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1172 95),(R Z2299 u173 173),Z3943⟩,⟨Z544,(R u95 Z1378 95),Z2682,Z4042⟩,⟨(R (R Z748 u31 31) u143 143),(R (R Z1630 u31 31) u160 160),(R (R Z2961 u123 123) u125 125),(R Z4166 u126 126)⟩,⟨Z964,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3318,Z964⟩⟩,⟨⟨Z305,Z1223,Z2362,Z3965⟩,⟨Z565,Z1427,Z2736,Z4063⟩,⟨Z783,(R u103 Z1777 103),(R u63 Z3030 63),Z783⟩,⟨Z1023,(R u112 Z2054 112),Z3559,Z1023⟩⟩,⟨⟨Z402,Z1268,Z2511,Z3987⟩,⟨Z633,(R u95 Z1485 95),(R (R Z2805 u114 114) u126 126),Z4097⟩,⟨(R u112 Z823 112),(R u98 Z1837 98),(R u63 Z3126 63),(R u112 Z823 112)⟩,⟨Z1074,Z2109,Z3897,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1150 u31 31) u151 151),(R Z2196 u171 171),Z3924⟩,⟨Z512,Z1341,(R Z2643 u119 119),Z4024⟩,⟨Z670,(R u127 (R u95 Z1589 95) 127),Z2916,Z4154⟩,⟨Z922,(R u98 Z1942 98),(R u63 Z3239 63),Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1187,Z2309,Z3947⟩,⟨Z548,Z1394,(R Z2696 u114 114),Z4047⟩,⟨(R u95 Z753 95),(R u95 Z1638 95),Z2966,(R u95 Z753 95)⟩,⟨(R u18 Z981 18),(R u112 (R u103 Z2039 103) 112),Z3328,(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z330 103),Z1228,(R Z2380 u126 126),Z3971⟩,⟨(R Z613 u108 108),Z1436,(R Z2749 u119 119),Z4069⟩,⟨Z791,Z1781,(R u63 Z3037 63),Z791⟩,⟨Z1043,Z2064,Z3670,Z1043⟩⟩,⟨⟨(R u1 Z423 1),Z1280,(R (R Z2538 u97 97) u114 114),Z3996⟩,⟨Z648,Z1500,(R u63 Z2817 63),Z4116⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R u63 Z3136 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),(R Z2115 u97 97),Z3902,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1113 82),(R u98 Z2152 98),Z3912⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2594,Z4009⟩,⟨Z654,Z1515,(R Z2881 u184 184),Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R Z3198 u190 190),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z185,Z1156,(R (R Z2220 u108 108) u123 123),Z3935⟩,⟨Z524,(R (R Z1364 u31 31) u155 155),Z2652,Z4032⟩,⟨Z716,(R u127 (R u95 Z1598 95) 127),(R Z2938 u185 185),Z4159⟩,⟨Z950,Z1955,(R u63 Z3265 63),Z950⟩⟩,⟨⟨Z262,Z1196,(R (R Z2326 u111 111) u125 125),Z3957⟩,⟨Z558,Z1403,Z2710,Z4054⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1668 1) 34),(R (R Z3016 u114 114) u126 126),(R u95 Z762 95)⟩,⟨(R u82 Z1007 82),(R u103 Z2044 103),Z3495,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z342 103),Z1235,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3979⟩,⟨Z618,Z1447,Z2776,Z4077⟩,⟨(R u112 Z813 112),Z1792,Z3112,(R u112 Z813 112)⟩,⟨Z1058,Z2094,Z3800,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),(R Z2166 u108 108),Z3916⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),(R Z2620 u179 179),Z4014⟩,⟨Z659,Z1532,Z2901,Z4129⟩,⟨(R u82 Z902 82),Z1898,(R Z3202 u190 190),(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u95 Z1163 95),Z2276,(R Z3939 u126 126)⟩,⟨Z541,Z1370,Z2679,Z4036⟩,⟨Z724,Z1617,Z2958,Z4163⟩,⟨Z961,(R u103 Z1997 103),(R u63 Z3271 63),Z961⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R u112 Z2356 112),Z3962⟩,⟨Z562,Z1413,(R Z2726 u181 181),Z4060⟩,⟨Z779,(R u98 Z1739 98),(R u63 Z3024 63),Z779⟩,⟨(R u82 Z1011 82),(R u112 Z2051 112),Z3524,(R u82 Z1011 82)⟩⟩,⟨⟨Z347,Z1259,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3984⟩,⟨Z630,(R (R Z1471 u31 31) u157 157),Z2795,Z4091⟩,⟨(R u112 Z819 112),(R u98 Z1826 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u112 Z819 112)⟩,⟨Z1069,Z2102,Z3868,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1136,Z2186,Z3921⟩,⟨Z489,(R u82 Z1331 82),Z2636,Z4019⟩,⟨Z665,(R u127 (R u95 Z1583 95) 127),(R (R Z2910 u119 119) u128 128),Z4141⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u63 Z3235 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1178 u119 119),(R Z2300 u173 173),Z3944⟩,⟨Z545,(R u95 Z1379 95),Z2690,Z4044⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z1631 u31 31) u160 160),(R Z2962 u123 123),(R Z4167 u126 126)⟩,⟨Z966,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3324,Z966⟩⟩,⟨⟨Z308,Z1224,Z2364,Z3966⟩,⟨Z592,Z1429,Z2745,(R Z4064 u126 126)⟩,⟨Z785,(R u103 Z1778 103),(R u63 Z3031 63),Z785⟩,⟨Z1025,(R u112 Z2055 112),Z3560,Z1025⟩⟩,⟨⟨Z406,Z1271,Z2513,Z3988⟩,⟨Z634,(R u95 Z1487 95),(R u63 Z2808 63),Z4099⟩,⟨Z824,(R u98 Z1838 98),(R u63 Z3127 63),Z824⟩,⟨Z1075,(R Z2111 u97 97),Z3899,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1151 u31 31) u151 151),Z2211,Z3925⟩,⟨Z517,Z1349,(R Z2644 u123 123),Z4028⟩,⟨Z671,(R u127 (R u95 Z1592 95) 127),Z2928,Z4155⟩,⟨Z926,(R u98 Z1943 98),(R u63 Z3241 63),Z926⟩⟩,⟨⟨(R u65 Z237 65),Z1188,Z2320,Z3950⟩,⟨Z551,Z1395,(R Z2697 u114 114),Z4048⟩,⟨Z755,(R u95 Z1640 95),Z2994,Z755⟩,⟨(R u82 Z997 82),(R u103 Z2040 103),Z3488,(R u82 Z997 82)⟩⟩,⟨⟨(R u103 Z333 103),Z1229,(R u63 Z2394 63),Z3975⟩,⟨(R Z614 u108 108),Z1438,(R (R Z2750 u119 119) u125 125),Z4073⟩,⟨Z794,Z1782,Z3071,Z794⟩,⟨Z1046,Z2076,Z3706,Z1046⟩⟩,⟨⟨(R u1 Z424 1),Z1282,(R (R Z2539 u97 97) u114 114),Z3998⟩,⟨Z650,Z1503,(R u63 Z2821 63),Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1875 u39 39),(R u63 Z3137 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),(R Z2116 u97 97),Z3903,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
