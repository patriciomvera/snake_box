import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 292768064666533936) (lf 66528440295513) (lf 1161964990027153414)) (node (lf 1794203) (lf 114363102478534) (lf 83572547584016) (lf 1794203)) (node (lf 15637749897) (lf 119311374647496) (lf 133052584837166) (lf 15637749897)) (node (lf 12685090997) (lf 1908841) (lf 133055269191766) (lf 12685090997))) (node (node (lf 43433863553039) (lf 56630687948871) (lf 1941725) (lf 43433863553039)) (node (lf 10335993998) (lf 114912656949392) (lf 9664659472) (lf 10335993998)) (node (lf 7315365933) (lf 53332555817037) (lf 12482797626) (lf 7315365933)) (node (lf 101167352037526) (lf 129207784521898) (lf 15704342629) (lf 101167352037526))) (node (node (lf 7674566190327676371080) (lf 14564335817) (lf 549504033107984446) (lf 7674566190327676371080)) (node (lf 319523) (lf 14295916693) (lf 10201530392) (lf 319523)) (node (lf 96768768655502) (lf 436900847076114464) (lf 786496) (lf 96768768655502)) (node (lf 1531963) (lf 62129856913489) (lf 16241328242) (lf 1531963))) (node (node (lf 101715631349911) (lf 15772278987) (lf 3260743) (lf 101715631349911)) (node (lf 127005875314855) (lf 118761685926038) (lf 14362001443) (lf 127005875314855)) (node (lf 1466419) (lf 1908965) (lf 117661569302606) (lf 1466419)) (node (lf 1548349) (lf 2007157) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4765048839) (lf 581699) (lf 545000433883349048) (lf 4765048839)) (node (lf 121508719763613) (lf 113813011087502) (lf 102264245534736) (lf 121508719763613)) (node (lf 102816082665643) (lf 4501428942933745877066) (lf 12214362166) (lf 102816082665643)) (node (lf 16443220149) (lf 128108407095464) (lf 126458467762266) (lf 16443220149))) (node (node (lf 13892722831) (lf 127007486189767) (lf 15906611389) (lf 13892722831)) (node (lf 35736342732817) (lf 133605092925651) (lf 102264782405656) (lf 35736342732817)) (node (lf 12685025453) (lf 14832853149) (lf 12483035194) (lf 12685025453)) (node (lf 35737953558569) (lf 15906726093) (lf 16242221170) (lf 35737953558569))) (node (node (lf 116560313385109) (lf 8560262142083443769480) (lf 3178789) (lf 116560313385109)) (node (lf 1482921) (lf 9003002018649834406036) (lf 10469507100) (lf 1482921)) (node (lf 35737416622121) (lf 106993846205060452603936802) (lf 917568) (lf 35737416622121)) (node (lf 4501284810151336230938) (lf 508967238280806448) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 7969822186296669536392) (lf 7315628109) (lf 3162467) (lf 7969822186296669536392)) (node (lf 126456052383911) (lf 53332287348821) (lf 102266258800686) (lf 126456052383911)) (node (lf 133602945179827) (lf 65427989127207) (lf 126457662455886) (lf 133602945179827)) (node (lf 35738221977629) (lf 1103514964915290292) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1269903) (lf 11953940565911115726914) (lf 8255332443) (lf 1269903)) (node (lf 10805797015) (lf 62127843434513) (lf 117657408552976) (lf 10805797015)) (node (lf 129205167038635) (lf 121510733439179) (lf 12214599734) (lf 129205167038635)) (node (lf 4353710855362368028694) (lf 67627146567755) (lf 14630715482) (lf 4353710855362368028694))) (node (node (lf 1433743) (lf 126457663258823) (lf 1007711) (lf 1433743)) (node (lf 53328528744465) (lf 133055269994707) (lf 117657945423896) (lf 53328528744465)) (node (lf 61026184060967) (lf 6510338135) (lf 128655343566906) (lf 61026184060967)) (node (lf 66524816023605) (lf 7584211023) (lf 15435956326) (lf 66524816023605))) (node (node (lf 47832446984211) (lf 120410416455883) (lf 3350935) (lf 47832446984211)) (node (lf 1876149) (lf 3468384250458863616022) (lf 10469769244) (lf 1876149)) (node (lf 62126769446957) (lf 128658297356515) (lf 14362001475) (lf 62126769446957)) (node (lf 103916399648923) (lf 134706483716307) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 50031738724379) (lf 14832771277) (lf 3285391) (lf 50031738724379)) (node (lf 11879653543) (lf 66526426882073) (lf 117659421818926) (lf 11879653543)) (node (lf 133053122248883) (lf 4353927054535982366758) (lf 13825409102) (lf 133053122248883)) (node (lf 12685058205) (lf 8121147447) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 1663131) (lf 1745101) (lf 8255135803) (lf 1663131)) (node (lf 87971266216078) (lf 114912858316945) (lf 126453501706256) (lf 87971266216078)) (node (lf 15772115115) (lf 120960977551514) (lf 12214730806) (lf 15772115115)) (node (lf 101717107859607) (lf 130307900334283) (lf 917600) (lf 101717107859607))) (node (node (lf 97316510998665) (lf 14027399367) (lf 974911) (lf 97316510998665)) (node (lf 10805813393) (lf 6241853525) (lf 126454038577176) (lf 10805813393)) (node (lf 96218744414351) (lf 6376054863) (lf 548928) (lf 96218744414351)) (node (lf 101717107875993) (lf 7449960495) (lf 133056611369066) (lf 101717107875993))) (node (node (lf 118209782161559) (lf 14698520779) (lf 3260741) (lf 118209782161559)) (node (lf 88858040197222780681601030) (lf 119311441748119) (lf 10469900316) (lf 88858040197222780681601030)) (node (lf 97318524526737) (lf 860261) (lf 15704342595) (lf 97318524526737)) (node (lf 103366643826858) (lf 134156727894226) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12550643867) (lf 4058707078566841499718) (lf 3277175) (lf 12550643867)) (node (lf 12416589993) (lf 53332287234073) (lf 15369355310) (lf 12416589993)) (node (lf 12416622771) (lf 127558852821190) (lf 15369683030) (lf 12416622771)) (node (lf 4362592303) (lf 7986798679) (lf 4362592303) (lf 4362592303))))) (node (node (node (node (lf 2617368583) (lf 292768064666533920) (lf 66528440164409) (lf 2617368583)) (node (lf 14698373275) (lf 936862535504150670) (lf 85771570872336) (lf 14698373275)) (node (lf 1400875) (lf 119311240331416) (lf 11677925422) (lf 1400875)) (node (lf 12416622741) (lf 66528037642343) (lf 14362280022) (lf 12416622741))) (node (node (lf 43433863536647) (lf 98531217785703672605851654) (lf 1941693) (lf 43433863536647)) (node (lf 1318945) (lf 1728595) (lf 85772107743256) (lf 1318945)) (node (lf 11879686315) (lf 53332555816989) (lf 113262180548666) (lf 11879686315)) (node (lf 100617260679318) (lf 1941613) (lf 15705350250) (lf 100617260679318))) (node (node (lf 7674638256168252850316) (lf 15638077641) (lf 3162371) (lf 7674638256168252850316)) (node (lf 811043) (lf 14832836821) (lf 95667980976156) (lf 811043)) (node (lf 96218677297294) (lf 436900846807679008) (lf 1876032) (lf 96218677297294)) (node (lf 67624059232307) (lf 62129856716849) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 101715631349897) (lf 15772377291) (lf 3293511) (lf 101715631349897)) (node (lf 127005875364007) (lf 118761685827734) (lf 15704342563) (lf 127005875364007)) (node (lf 32439284424723) (lf 1941733) (lf 119860592590926) (lf 32439284424723)) (node (lf 35738222026805) (lf 13724904574675183108148) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 109962438246537) (lf 614467) (lf 545000433883217976) (lf 109962438246537)) (node (lf 121508719730837) (lf 1712209) (lf 9664200720) (lf 121508719730837)) (node (lf 11745468587) (lf 4501428942933745877018) (lf 113261912113206) (lf 11745468587)) (node (lf 1499191) (lf 1925227) (lf 128657491050586) (lf 1499191))) (node (node (lf 11745239183) (lf 127008023060679) (lf 134156258083004) (lf 11745239183)) (node (lf 53328528777233) (lf 133605361361107) (lf 10201071640) (lf 53328528777233)) (node (lf 15906250925) (lf 14832803997) (lf 12483076154) (lf 15906250925)) (node (lf 35737953558553) (lf 15906726061) (lf 983141) (lf 35737953558553))) (node (node (lf 116560313417877) (lf 1663051) (lf 3326245) (lf 116560313417877)) (node (lf 1876137) (lf 1761367) (lf 113260167282716) (lf 1876137)) (node (lf 35737416622097) (lf 106994141352965631956762658) (lf 16241279040) (lf 35737416622097)) (node (lf 4501284810151336165402) (lf 508967238012370992) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 7969822190145161576584) (lf 14027432139) (lf 3309923) (lf 7969822190145161576584)) (node (lf 1384489) (lf 53332287348809) (lf 11677466670) (lf 1384489)) (node (lf 133603213615283) (lf 57731273252903) (lf 128656685744206) (lf 133603213615283)) (node (lf 12685107381) (lf 8121147507) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1400975) (lf 1679561) (lf 8255332411) (lf 1400975)) (node (lf 10805797007) (lf 62128917192781) (lf 119856431841296) (lf 10805797007)) (node (lf 12550791339) (lf 121510733439131) (lf 15369420854) (lf 12550791339)) (node (lf 4353710854812276670486) (lf 67627146567723) (lf 1876064) (lf 4353710854812276670486))) (node (node (lf 1695887) (lf 126458200129735) (lf 1007679) (lf 1695887)) (node (lf 53330676293657) (lf 133055538430163) (lf 119856968712216) (lf 53330676293657)) (node (lf 4058562945784431853606) (lf 6510338127) (lf 12483166266) (lf 4058562945784431853606)) (node (lf 66524816023593) (lf 7584210991) (lf 133056342933606) (lf 66524816023593))) (node (node (lf 47832446984199) (lf 129206509478091) (lf 3178821) (lf 47832446984199)) (node (lf 125356406571176) (lf 4353854988144777773078) (lf 15369207836) (lf 125356406571176)) (node (lf 35737416572945) (lf 133056343867619) (lf 14630469699) (lf 35737416572945)) (node (lf 103916399583387) (lf 134706483716275) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1286299) (lf 14027432077) (lf 3309941) (lf 1286299)) (node (lf 12416524455) (lf 66526963769429) (lf 119858445107246) (lf 12416524455)) (node (lf 133053390684339) (lf 4353927053985891008550) (lf 119861129461846) (lf 133053390684339)) (node (lf 12684992669) (lf 7986896999) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1663147) (lf 1876181) (lf 2007277) (lf 1663147)) (node (lf 10738679958) (lf 114912858284177) (lf 128652524994576) (lf 10738679958)) (node (lf 1053944579064430763) (lf 120410617757850) (lf 133053121708086) (lf 1053944579064430763)) (node (lf 100617327796375) (lf 129758144512202) (lf 16241279072) (lf 100617327796375))) (node (node (lf 114910844559501) (lf 14564270279) (lf 909407) (lf 114910844559501)) (node (lf 10805780625) (lf 14564368595) (lf 128653061865496) (lf 10805780625)) (node (lf 792729753094504590) (lf 53332555800657) (lf 13825065024) (lf 792729753094504590)) (node (lf 833265998702641304) (lf 7449927759) (lf 15704457322) (lf 833265998702641304))) (node (node (lf 14429905047) (lf 15772262603) (lf 3293509) (lf 14429905047)) (node (lf 88859811120682653817520134) (lf 119311441649815) (lf 133051376877596) (lf 88859811120682653817520134)) (node (lf 97318524493969) (lf 893029) (lf 917571) (lf 97318524493969)) (node (lf 103366643826842) (lf 134156727894194) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14698127515) (lf 3468348217263261270030) (lf 3342711) (lf 14698127515)) (node (lf 11879653513) (lf 66526963769369) (lf 126455514972206) (lf 11879653513)) (node (lf 12685058227) (lf 127558852821158) (lf 126458199326806) (lf 12685058227)) (node (lf 4228341815) (lf 7986798647) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 4764852231) (lf 292768064666468384) (lf 66527500640313) (lf 4764852231)) (node (lf 14698373275) (lf 114363102478478) (lf 95667175669776) (lf 14698373275)) (node (lf 32438747504683) (lf 1794139) (lf 102266795671606) (lf 32438747504683)) (node (lf 16443187381) (lf 66528037642313) (lf 14630518874) (lf 16443187381))) (node (node (lf 1187983) (lf 98531217821732469624815622) (lf 1810621) (lf 1187983)) (node (lf 35736342732825) (lf 63228026216531) (lf 95667712540696) (lf 35736342732825)) (node (lf 12684992683) (lf 14832853205) (lf 117660227125306) (lf 12684992683)) (node (lf 1515577) (lf 62129722712109) (lf 1876080) (lf 1515577))) (node (node (lf 99516339658901) (lf 15638143177) (lf 3187075) (lf 99516339658901)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 100066027552796) (lf 10773348927599370633250)) (node (lf 1450033) (lf 1859683) (lf 15435874368) (lf 1450033)) (node (lf 67624059232299) (lf 508967238281003088) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 119309428072601) (lf 6241755211) (lf 3162443) (lf 119309428072601)) (node (lf 100067236446375) (lf 118211594469526) (lf 983075) (lf 100067236446375)) (node (lf 63225878470707) (lf 2007269) (lf 13825212494) (lf 63225878470707)) (node (lf 35738222026797) (lf 16443662549) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 1269901) (lf 680003) (lf 545000433077911608) (lf 1269901)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 9664225296) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 4501428942933745811482) (lf 117659958689846) (lf 129204361732267)) (node (lf 4353710855362368127014) (lf 67627280851043) (lf 14630649946) (lf 4353710855362368127014))) (node (node (lf 13892722831) (lf 127008023109831) (lf 1007735) (lf 13892722831)) (node (lf 53330676293661) (lf 133605361377491) (lf 10201096216) (lf 53330676293661)) (node (lf 15906349229) (lf 14832738461) (lf 15369453626) (lf 15906349229)) (node (lf 66524816023607) (lf 7584211051) (lf 1876088) (lf 66524816023607))) (node (node (lf 1237015) (lf 58829979639883) (lf 3162407) (lf 1237015)) (node (lf 1482925) (lf 65426915254355) (lf 117658213859356) (lf 1482925)) (node (lf 62126769446959) (lf 106994141370980030466244642) (lf 983104) (lf 62126769446959)) (node (lf 4501284809600976371738) (lf 1990771) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 7969822190145161560200) (lf 14832738507) (lf 3342691) (lf 7969822190145161560200)) (node (lf 3825541159) (lf 66526963769431) (lf 11677491246) (lf 3825541159)) (node (lf 133603213631667) (lf 4353927054535982596166) (lf 13825343566) (lf 133603213631667)) (node (lf 12685107373) (lf 8121147495) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1663119) (lf 1745097) (lf 8255266907) (lf 1663119)) (node (lf 10805764239) (lf 62128917192777) (lf 9664462864) (lf 10805764239)) (node (lf 129205167055019) (lf 120960977617098) (lf 126456051843126) (lf 129205167055019)) (node (lf 101717107957927) (lf 4501501009324950700074) (lf 15435874400) (lf 101717107957927))) (node (node (lf 13892968591) (lf 1646665) (lf 974959) (lf 13892968591)) (node (lf 53330676293649) (lf 133055538446547) (lf 10201333784) (lf 53330676293649)) (node (lf 4058562945784431853582) (lf 6376087639) (lf 133053390143546) (lf 4058562945784431853582)) (node (lf 66524816023577) (lf 7449960551) (lf 15436021862) (lf 66524816023577))) (node (node (lf 12282175639) (lf 13893214411) (lf 3195205) (lf 12282175639)) (node (lf 1368103) (lf 4353854988144777674774) (lf 126454307012636) (lf 1368103)) (node (lf 62126769446953) (lf 133056612303075) (lf 786499) (lf 62126769446953)) (node (lf 102816351084699) (lf 134706483585203) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12550643867) (lf 8707854109071898132620) (lf 3342709) (lf 12550643867)) (node (lf 11342766217) (lf 53332287332377) (lf 11677728814) (lf 11342766217)) (node (lf 7852204085) (lf 128108608643239) (lf 14362083414) (lf 7852204085)) (node (lf 4362592315) (lf 7986896983) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 909820593553129612) (lf 125358554317000) (lf 2007261) (lf 909820593553129612)) (node (lf 10738679950) (lf 114912791199888) (lf 9664593936) (lf 10738679950)) (node (lf 4094042157) (lf 1810525) (lf 12214796342) (lf 4094042157)) (node (lf 101167352135846) (lf 129758144512170) (lf 983136) (lf 101167352135846))) (node (node (lf 114910844559497) (lf 15638012103) (lf 909375) (lf 114910844559497)) (node (lf 88521223381137) (lf 14832804051) (lf 10201464856) (lf 88521223381137)) (node (lf 96768768688294) (lf 436900847076180048) (lf 14362001472) (lf 96768768688294)) (node (lf 101717040857256) (lf 7449927727) (lf 16241279088) (lf 101717040857256))) (node (node (lf 117659959230615) (lf 129207314800843) (lf 3162439) (lf 117659959230615)) (node (lf 100617059377319) (lf 118211661586583) (lf 10469965852) (lf 100617059377319)) (node (lf 97318457409704) (lf 958565) (lf 16241279043) (lf 97318457409704)) (node (lf 103366643761306) (lf 134156727763122) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 120409073885339) (lf 4058707078566841499662) (lf 3187075) (lf 120409073885339)) (node (lf 15637815465) (lf 119311441764505) (lf 128654538260526) (lf 15637815465)) (node (lf 12148170901) (lf 127558852591782) (lf 128657222615126) (lf 12148170901)) (node (lf 4228341807) (lf 7986667575) (lf 4228341807) (lf 4228341807))))) (node (node (node (node (lf 4764917767) (lf 292768064398032928) (lf 545000433883349080) (lf 4764917767)) (node (lf 1286173) (lf 114363102445710) (lf 100065222246416) (lf 1286173)) (node (lf 58827831894059) (lf 67626206978131) (lf 12214337590) (lf 58827831894059)) (node (lf 12685058197) (lf 128108608430249) (lf 15369715802) (lf 12685058197))) (node (node (lf 11745239183) (lf 118211393167559) (lf 16443482301) (lf 11745239183)) (node (lf 53328528777241) (lf 120410953392339) (lf 100065759117336) (lf 53328528777241)) (node (lf 15906218155) (lf 14832853197) (lf 119859250413626) (lf 15906218155)) (node (lf 35737953558581) (lf 13429720636300764741676) (lf 16241279077) (lf 35737953558581))) (node (node (lf 117108525703317) (lf 15638012041) (lf 3350935) (lf 117108525703317)) (node (lf 1417385) (lf 14832803989) (lf 102265050841116) (lf 1417385)) (node (lf 35737416622125) (lf 63229100089443) (lf 15704342592) (lf 35737416622125)) (node (lf 4501284810151336230954) (lf 508967238281003056) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 7969714099905612644488) (lf 7315497035) (lf 3318163) (lf 7969714099905612644488)) (node (lf 126455515512999) (lf 1777753) (lf 100067235512366) (lf 126455515512999)) (node (lf 102816619602099) (lf 1892455) (lf 15369617486) (lf 102816619602099)) (node (lf 35738222026781) (lf 16443662517) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1400973) (lf 811075) (lf 8255332459) (lf 1400973)) (node (lf 8117414155484147122316) (lf 53331750412305) (lf 113259361976336) (lf 8117414155484147122316)) (node (lf 12550774955) (lf 4501428942383386017818) (lf 119858981978166) (lf 12550774955)) (node (lf 4353710855362368126998) (lf 67627280851019) (lf 133055537627226) (lf 4353710855362368126998))) (node (node (lf 113811198713999) (lf 117661570236615) (lf 1007727) (lf 113811198713999)) (node (lf 35736342700049) (lf 119861130461395) (lf 113259898847256) (lf 35736342700049)) (node (lf 1433647) (lf 6510338139) (lf 126456320278586) (lf 1433647)) (node (lf 66524279136281) (lf 7584211047) (lf 128658296356966) (lf 66524279136281))) (node (node (lf 47832447000599) (lf 12175328519691929477186) (lf 3326247) (lf 47832447000599)) (node (lf 1876141) (lf 4353854988144777773126) (lf 119857237147676) (lf 1876141)) (node (lf 62125695688721) (lf 133606435250403) (lf 13825065027) (lf 62125695688721)) (node (lf 103916399648939) (lf 4501537041969656250418) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1269787) (lf 15906480331) (lf 3244397) (lf 1269787)) (node (lf 3825606697) (lf 53332287348761) (lf 113261375242286) (lf 3825606697)) (node (lf 102266796671155) (lf 4353927054535982596134) (lf 133054732320846) (lf 102266796671155)) (node (lf 12685107357) (lf 8121147479) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1400987) (lf 1876169) (lf 8255266875) (lf 1400987)) (node (lf 87971266216078) (lf 62128917192721) (lf 15369109520) (lf 87971266216078)) (node (lf 15772016811) (lf 120960977617050) (lf 128655075131446) (lf 15772016811)) (node (lf 101717107957911) (lf 4501501008774590709802) (lf 15704342624) (lf 101717107957911))) (node (node (lf 13892968591) (lf 7047159881) (lf 974943) (lf 13892968591)) (node (lf 10805813401) (lf 1744981) (lf 15369175064) (lf 10805813401)) (node (lf 4058562945784431820814) (lf 6376087631) (lf 12483231802) (lf 4058562945784431820814)) (node (lf 101717107974297) (lf 7449960527) (lf 15704391786) (lf 101717107974297))) (node (node (lf 14429659287) (lf 129207314784459) (lf 3227973) (lf 14429659287)) (node (lf 56628540203047) (lf 4353854987594686316566) (lf 128653330300956) (lf 56628540203047)) (node (lf 62126769446929) (lf 827491) (lf 15435874371) (lf 62126769446929)) (node (lf 846779546229620890) (lf 133605898215603) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 14698127515) (lf 1695823) (lf 3252619) (lf 14698127515)) (node (lf 15637749927) (lf 66526963769417) (lf 11677769774) (lf 15637749927)) (node (lf 7852236853) (lf 127008828350631) (lf 14362124374) (lf 7852236853)) (node (lf 4362592311) (lf 7986896951) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1171471) (lf 1630279) (lf 2007229) (lf 1171471)) (node (lf 10738647182) (lf 114912791167120) (lf 133050571571216) (lf 10738647182)) (node (lf 7315267629) (lf 53332555817045) (lf 12482773050) (lf 7315267629)) (node (lf 101167352135830) (lf 129758144315562) (lf 15436914790) (lf 101167352135830))) (node (node (lf 114910844690577) (lf 13490512009) (lf 778303) (lf 114910844690577)) (node (lf 88521156264080) (lf 16443416787) (lf 133051108442136) (lf 88521156264080)) (node (lf 96768768688270) (lf 436900847076180000) (lf 14630469696) (lf 96768768688270)) (node (lf 101716906541208) (lf 7449731119) (lf 983152) (lf 101716906541208))) (node (node (lf 1253401) (lf 14698537163) (lf 3211591) (lf 1253401)) (node (lf 127005338443943) (lf 118761685926086) (lf 12482723875) (lf 127005338443943)) (node (lf 97318323159184) (lf 1876195) (lf 983107) (lf 97318323159184)) (node (lf 102816283967642) (lf 133605831098546) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1532059) (lf 4058707078566841466894) (lf 3219847) (lf 1532059)) (node (lf 15637881001) (lf 119311441666201) (lf 11677859886) (lf 15637881001)) (node (lf 16443154611) (lf 127008761233574) (lf 14362214486) (lf 16443154611)) (node (lf 4228309039) (lf 113038991888536552793096246) (lf 4228309039) (lf 4228309039))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d22e1c2ad05bd 0x13aa2e2c495029e 0x122a2e3c14f02ae 0x171e2e38485029a) (w 0xa341d8833304f1 0xebc1d885688b93 0x1736120821c8b97 0x173e144828704a6)) (q (w 0x174614482390509 0xf441b6821f05bd 0x14f4130839b068a 0xdb22e9c41b0a8e) (w 0x171c1e545d587da 0x16c41d984fa8baf 0xebc1de84fe8bb3 0x52c10345d98bb2))) (q (q (w 0xfec06b83728bb7 0x17762da851d0a06 0xf442efc05705c1 0x89c10e82530736) (w 0xb9c20d836507ca 0x23c14c80be8bc3 0x3c0248285013a 0x16722f1c013002e)) (q (w 0x12e22f2c5950706 0xbec25e45e785f6 0xe7a2f4c5bf0b32 0xa122f5c2530bc6) (w 0xa6414245ed8026 0x16522f8c02f0bdf 0x17aa2f3c5b50bce 0xd94113821d0bc2)))) (q (q (q (w 0xf9420f841d0836 0x55c10345e187ce 0xfb40d684088bd7 0x17d6130839a8be7) (w 0x178416f85f787a2 0xc0a2f0c41b05ce 0xa041e882df0482 0x17e61f2841b0736)) (q (w 0xe7a2fdc34f06f1 0x173c10e82530026 0x8722e7c2df05fe 0x17dc2e745fd85fe) (w 0x173e1f2841b06ca 0x17de1c183ed080d 0x17fe0fc81f709cd 0x14641f681ad0815))) (q (q (w 0x180e20c84408c03 0x17e2302c3f10815 0x18122e7c5cf04c2 0xa5c24c45f9835a) (w 0xfec30146058b62 0x147429b832f03ee 0x181e1d785f70b22 0xf8430386010b7d)) (q (w 0x16d42fc85148c0f 0x8b41f086070bf3 0x874129841d062a 0x1772303c365044e) (w 0x17dc30045dd8bb2 0x181c08a85f90bba 0xe7c116821f07c2 0x874129839b068a))))) (q (q (q (q (w 0x177620d8365044e 0x39a2fcc0f3033d 0x67c07980d3021a 0x1642f146018346) (w 0x8b420f85dd0c02 0x94c20e841b073e 0x17761b28227043a 0x16642ce85f70b29)) (q (w 0xe6c1e883d30bba 0x8b4113821d04a6 0xf841b285e10b9e 0x173e1f383e50836) (w 0xfb42eec3af0881 0x7dc0d6818c8bc3 0x17d620d85f48bc7 0x6940ce80d506dd))) (q (q (w 0xebc1c183ed0812 0xe0c2f9850d068a 0x17d41a783d30af6 0xf842e785830afe) (w 0xb8c17385f687a7 0x68c06a8371043e 0x16c1d7838307da 0x38412183888b9f)) (q (w 0x8b41bf83790502 0xf841b285cf0b5e 0xe222e7c5bb0b6e 0xa0412185f381ee) (w 0x1806116837f06f2 0x145c0d683f10811 0x16ec1c183e10b9e 0xd942be86010b5e)))) (q (q (q (w 0x145a2e7c3d30b6e 0x6b417084bb00b2 0x17dc20482e705f6 0xf54303c3ed0706) (w 0x16ec2cb83e10b9e 0xd942be86010b5e 0xc522e7c3d30b6e 0x9ac2e64601855a)) (q (w 0x54304c2870b9b 0x181c2d7460b85be 0xf841b2860b045a 0x165c2dd85b707ca) (w 0x181e2e783d30afa 0x89c306c2550439 0x10642f085ae8c1f 0x90c298837903ea))) (q (q (w 0x5400c828703b6 0xcbc3078255043a 0x181c15683d50b16 0xf9420f83650b9e) (w 0x15f42cb85bb0b6e 0x5414345cf87a6 0x90402b83028c0f 0xb7c172860b0502)) (q (w 0x173c1a883d1045a 0xf941b283d30afa 0xf4e05a834287a3 0x173e14c829b0439) (w 0xa0414583d30936 0xf4c24d460b86ca 0x8e410e82990c1f 0xcc417683650516)))))) (q (q (q (q (q (w 0x184e016849a8c23 0x185619882ed07a6 0xa1430a82970c25 0x16dc1f2860b0c22) (w 0x165c19885bb05da 0x8a4306460b87a2 0xf841b285f70b5e 0x16ec17685b707ca)) (q (w 0x183630583d10b2e 0x183a1e9c29707a5 0xa1c10e828b0536 0x18341b2801504aa) (w 0x16ec17683e50c16 0x9561e885970662 0x8ca305c21f059d 0xd3c306c2890ba2))) (q (q (w 0x9841cf839b0026 0x11dc237460f8596 0xe9e10883a708ae 0x4ca22bc1150285) (w 0x183c1e8446f81ae 0x81a12ac2550836 0xc8c26c43d1829a 0xf842fb44778b1a)) (q (w 0x183e0f384d88bef 0x184614b80b10685 0x17d612a85f50a8d 0x174a309c1fd09d5) (w 0xfb42fb82e705da 0xd3c2a283af0706 0x151c2a4854d0bea 0x12aa12ac2550a82)))) (q (q (q (w 0xbb417d853d0bbe 0x105c29345d385ce 0x7dc28245df882a 0xfbc2bd45f583ea) (w 0xed42d845f787da 0xcc42b94615875a 0xfe42c14617865e 0x161230cc5f70b6a)) (q (w 0x186e30b8575066a 0x187628183ef09e1 0x187e1f783fd0a39 0x187c2c183f10a19) (w 0x182630482888c43 0x188e1f683f10a29 0x188c28e83fb0b69 0x16c407085188c47))) (q (q (w 0x189e00883188c4b 0x672314c25f0512 0x18ae070837d01fe 0x4d22ebc3830bad) (w 0x7d4274462d820e 0x2dc266462f83f2 0xbec2b984b10646 0x28c1a1834105da)) (q (w 0x15cc11685888c63 0x18d602d80a08c67 0xb8a31bc14d0265 0xdc231cc2390482) (w 0xe0c206463b8706 0xe7a31fc3ed0c7b 0x190e09f8641802a 0x147a322c0e306f5))))) (q (q (q (q (w 0x15c04d464783de 0x15c286464989e2 0x272325c09b00aa 0xc4273464d806e) (w 0x19460fa82048c9f 0x14ea329c22d0501 0x94418c465584be 0xbf42fe4657864e)) (q (w 0x13cc01b85628bfb 0x196e01985628cb3 0x15d232ec0330ac9 0x14f232fc3330672) (w 0x72330c5410662 0x13d2331c56504be 0x160a332c4f10662 0x199e29e850d035a))) (q (q (w 0x872334c0e30345 0xbb428e466b864e 0x1672336c5110a1a 0x1444337c541035a) (w 0x15d41f7859c8ce3 0x19d6019809c8ce7 0xdc09f467780fe 0x19ee2bc80d28cf3)) (q (w 0x14da229c4530421 0x112a33ec52507de 0x50a223c0c5088e 0x440a1444b806a) (w 0x1a0612f83188cff 0x772341c0310139 0xd941ed4685810a 0xa22344c35f0d0f)))) (q (q (q (w 0x1a3618d868b85ba 0x1a3e0ed801703b1 0x274348c01303bd 0x1a5604180a08d27) (w 0x1a5e29483310a49 0x14ea34cc11309e9 0xc4277469b8066 0xc4050469d8066)) (q (w 0x13aa350c07f0d3f 0x4541cf46a383fe 0x1a9e01b80a08d4b 0x1aa62a683eb0a95) (w 0x1aae28383f10a99 0x1ab628883f10b39 0x1abe29e83f50a95 0x12a358c34f0739))) (q (q (w 0x22e0c382c70116 0x61e14380150501 0x177c29884190b15 0x1ace12f8314858f) (w 0x50a35ac0e306f9 0x1ae600d86b781c6 0xd414382850466 0x14bc0f384d48d77)) (q (w 0x136c0f385348d7b 0x1b0608981428d7f 0x13ac361c3bf0a75 0x12e0be804a8d8b) (w 0x5f61af836507b1 0x1b1e01a8113027d 0x1b261da83af0b6d 0xa24120826b0541))))))) (q (q (q (q (q (q (w 0xee427f4241850e 0xeb427e46cb8b6e 0x140a365c6cb0766 0xa82366c4f105da) (w 0x176a367c2150432 0xbc420545db887e 0x7260b281c88da3 0x26a369c3830789)) (q (w 0x124a36ac057016e 0x14fc32c802d0bb6 0x176e199832f0ac6 0x196628780d70b11) (w 0x1b5e0bc818103b5 0x161236cc1650325 0x110a36dc565066e 0x314000844908fa))) (q (q (w 0x111422180008dbb 0x110e14583c88003 0x642222c1af0321 0x3540c846df8356) (w 0x6ac0d684c08dc3 0x166c199856e8dc7 0x1444199850a8dcb 0x167419985708dcf)) (q (w 0xcbc19985628dd3 0xd7c1a946db8db6 0x5940ef852886a7 0x641d046eb82c2) (w 0xe82377c0170ddb 0x1582378c013002a 0x81a379c5650662 0x35c0c646f5835a)))) (q (q (q (w 0x1be60a683c88def 0xf2a37dc1650319 0xf3a37ec383052e 0xc9433546ff82ca) (w 0xc6a335c315064b 0x197c37947018102 0x1c0e06b81368de7 0x4fa382c2270649)) (q (w 0x4fa383c1250252 0x5c0a1470981e2 0x1c360f082048e17 0x14a2387c0330dcd) (w 0x196a388c5230666 0x1b6c13b865d065e 0x165419785888cb7 0x165419985688e27))) (q (q (w 0x6b4199853a8e2b 0x1192337c6e90cde 0x52c24e446588fa 0x1ba6097814d09fe) (w 0xc6238bc3e10811 0x6bc2a647198102 0xccc32a853e8e37 0x89c171471d865e)) (q (w 0x1c86156831a8e3f 0x39a391c69b0141 0x8b414445f98bf2 0x1c9e00882848e4b) (w 0xa12161c2c30439 0x2040504729806e 0x1cb611d82e08e57 0xc5a397c0cd02bd))))) (q (q (q (q (w 0x5840e6426d84da 0x1cce0ed851e8e63 0xcbc29f80810e45 0x1a2a39ac5410666) (w 0xccc29d871d0066 0x20418d87350a82 0xdba345c5410e3a 0x6418b471d81ae)) (q (w 0x1cde1568735862a 0x150239cc383078d 0x1a2e345853f065e 0x198239dc1170285) (w 0xdc14446618d16 0x1cf607980e68d17 0x102a39fc5f90345 0x1d061ee840b87c2))) (q (q (w 0x27238ec3830e39 0x5b40d14743804a 0x1d1e1c183ca8e8b 0x77a3a4c14f026d) (w 0x10fc0c9474b82da 0x13ca3a6c0d7086e 0xd423a7c4f1066a 0xccc2cb435186be)) (q (w 0xccc27a47518ad6 0xa5c1a1475389de 0x13a420c84f28eab 0xb823abc07f0102) (w 0x95c18c4759855a 0x79c328475b864e 0x1d7e21982028ebb 0xb923b0c25d0501)))) (q (q (q (w 0xab42c6472d8e5a 0x1d8e20984190b7a 0xf7a136c26d0635 0xddc1a9476582da) (w 0x1da61f584408ecf 0x1dae121823906f9 0xf560bf83d507d1 0x101a1f4c08303b5)) (q (w 0xa3413e476d87c2 0x9341cb476f8762 0x37c08580d28ee3 0xe0c17d840c8ee7) (w 0x1dde11682e48eeb 0x50a3bcc25507b9 0x6439347098e12 0x1dee0da840c8e4f))) (q (q (w 0xfb4220477d894a 0x1e061d4839a8eff 0xb43c1c0bb013d 0xf4e1e984848f0b) (w 0x64306478789d6 0x1e2601680bb013a 0xf6a3c5c2510bdd 0x1d404e478d82da)) (q (w 0xf123c7c0a3005a 0x2ec04b4791851a 0x13416a4097804a 0x1e56191833e8f27) (w 0x1d2a3cbc0730985 0xc7419f47998232 0x1e7611082d48f37 0x17643cfc3830ba9)))))) (q (q (q (q (q (w 0x2823d0c4fb09fe 0x87c3d047a38066 0xa223d3c2e50f4b 0x1e9c16d87a98066) (w 0xb6e1f283d9068a 0xb6c3d2c7a505bd 0x140c1f283d9068a 0x13fc2ec86d285b7)) (q (w 0x1b4e1d1828b09f6 0xb6c11982810a06 0xeec1c1879085b7 0x140c1d184ff0f4f) (w 0x180c27447ab89ea 0x1ebe1c1836c8f5b 0xe841b6c34506d9 0xb6c3d584ee8f63))) (q (q (w 0xd143d042db89f6 0x1ece1f283d88f57 0x27216dc2db0732 0xa2c19e47b5802a) (w 0x1ee6056833e8f6f 0x1eca3ddc28b0789 0x8ba16dc2db069e 0x1ece1d0837904c2)) (q (w 0xa023dec23105bd 0xa341e447bf8466 0x1f0e173833c8f83 0xdec070811902dd) (w 0x1f1e1d4821c8f8b 0x1efa16dc4f905b6 0xaa43c884ef0f76 0x140c1c183a9043a)))) (q (q (q (w 0xe8c27c84ff0bb2 0x1eee27a84fb05b6 0x13ba3e4c221059d 0x140c1c1879104c2) (w 0x13ec1d184ff0bb2 0xb3a3ddc4f50f76 0x8c417147cb8662 0x1f3e07c81a08f9b)) (q (w 0xdea3e8c28d0679 0x5a407247d381c2 0x1f561c480d306f6 0x1f16064834f0f89) (w 0x1eca3ebc4f90f8d 0x1ece06381270712 0x1f1407b860b06fd 0xe8419784f90faa))) (q (q (w 0x8bc1bc460b869e 0xec414683c50702 0x98430547c589de 0x13fc15183a30f8a) (w 0xf6c366861d09e2 0x1f5c15487b3057e 0x13e43dd834f05b6 0xde42f9837e8c17)) (q (w 0x187436687ca8be7 0x182c27982ad09e2 0x17cc10f82db0546 0x13d427c87bb069e) (w 0x9842f683a085b7 0x182e2ec84408bdb 0xa2222dc45b0421 0xd142ea821f0026))))) (q (q (q (q (w 0xb6c129839f0736 0x175628184f9043a 0xfb41a2876d07b1 0x1db627f84fb0706) (w 0xb923d9c119073d 0x1db43d0821f00ae 0x17543de82e70606 0x13fc28183830bb2)) (q (w 0x294101430389f6 0x1eee12b866a8bab 0x94c3df82990f0d 0x8843b687a08533) (w 0x13ec366829909de 0x1d3c278850309fe 0xc0c27a84f90f76 0xe9a14cc4f9043a))) (q (q (w 0x1e5c324411f823e 0xc0e16580a3015a 0xc6a324c78f0985 0x1c4186474f810a) (w 0x8843d0476d8832 0x1e5e1f6860a8f1f 0x13ea164c0470591 0x6d43ba478f8f1e)) (q (w 0x13ac1f68789094a 0x13ec27f84f50f0e 0x13d4366878f09de 0x13c428183d9068a) (w 0x1e2600d839a8f0f 0x1eae3d5878f873a 0x1543ddc07f0135 0xa641f287868f7b)))) (q (q (q (w 0xd1428187a50f0f 0x1e9614c83e507b2 0x1e9417385fd0ef9 0x1e1c27f84eb0706) (w 0xfb414c821909f2 0x1c0214cc4fb0a06 0x13d419784f304ba 0xd0214cc2990ea6)) (q (w 0x8b416f4701863a 0x1ac41a787888efb 0xa6616d82990f0f 0x26c3c4c011013d) (w 0x1efe0da82028f4b 0x81a3e2c21f04fd 0x640ef47cb8356 0xd841c447d5873e))) (q (q (w 0xf561b283d48713 0x8921f1c35d07c5 0x82c12742258412 0x36606080d8849f) (w 0x88a060c0c101b5 0x30c1a540db8412 0xd2606183488447 0x1cea061c0c30699)) (q (w 0x185c318434b8062 0x175e1d785d6869b 0xb5230bc1fb0325 0xccc1a146318662) (w 0x1f5e1d783c48e77 0x3123ecc32f0615 0x115410840c58892 0x84622c82108893)))))))) (q (q (q (q (q (q (q (w 0xffa22ac47907fd 0x11f423443ff88f6 0x117623e845c88b3 0x1122226c47d0899) (w 0x11c4230444988fe 0x846238821088c3 0x116a231c46708c5 0x1144227445b88ce)) (q (w 0x88e1078222889f 0x30a1a4c20f0691 0xd5c11140c3841e 0xd261ab83488447) (w 0xd52061c3570185 0xafc1ea435586be 0xf561f885e286af 0x1dd2228c3330edd))) (q (q (w 0xcc142446787da 0x11c610f828088d3 0x110223cc3b50881 0x96418c447b882a) (w 0xf6c15f83de88fb 0x178e365844088ff 0x1dbe365847b09f9 0x2723bac07503b5)) (q (w 0x5b434747db80fe 0x1f7e20b84408fbb 0x1102185c0710615 0xec41e247e18822) (w 0x1f961d183c48fc7 0x13ea3f3c3b10881 0x10443b447e98be6 0x1f2615287c88ed3)))) (q (q (q (w 0xb3a3dac7b50631 0x103c22047eb8546 0x87c11087e88fdb 0x5cc0ce47e989f2) (w 0x1fc620984408fdf 0xa123f9c0810139 0xe0c3eb47f584be 0x1fe63f384fe8fef)) (q (w 0x1f9a3fdc1e70409 0x34a3f3c3eb0822 0x1f4427f47fd89f2 0x1600282248fff) (w 0xa341d8827d0b92 0x1f9e3f38502844b 0xcb6195832d0439 0xb261f282a90591))) (q (q (w 0x9f413c845f0009 0x112617b833b0892 0xb7a22fc3030949 0x2cc22f48018566) (w 0x1f9e3f384fe88bf 0xa341a0830309d5 0xbec25286cd09fe 0x15c17143038a06)) (q (w 0x9f400282789007 0xc0e18187d0800b 0x13fa22fc45f09d5 0xd3c1cd43038606) (w 0x92c12684fd0fa3 0x13b427b84fb0892 0x1126176831f0642 0x1f92402c1450ca1))))) (q (q (q (q (w 0x140427f84490676 0x1fe421a83ed0802 0xc0e18187e70a06 0x5d6206817507c5) (w 0x11261f282a907b1 0xb8a0bac175080d 0xf9c1ed47e780b2 0xd0a404c169100f)) (q (w 0x187427f828d08be 0xc0e181880b8ff2 0xc62406c6cd0685 0x2b4275480f802a) (w 0x93e12782789023 0xf141e58269023d 0xe2c27f811f8706 0x204e28184ed09ee))) (q (q (w 0xb7a40ac21f0fd5 0xa6411585fb048a 0x206602c8758902f 0xfc41f584e70a02) (w 0x1b3417d84a50ff2 0xc0c279880b05ce 0x98c18c43038a06 0xe7a405c0850ff3)) (q (w 0x98c405881b8842 0x13f440fc119103b 0x140420984e9081e 0x12c03448218606) (w 0x98c3ab83189047 0x8f41bd47578606 0x10741ec423d86fe 0x1e4427f4825869e)))) (q (q (q (w 0x1f442fd83a30702 0x1d5c4128311102a 0x13c4181842d085e 0xd0a188c8210d9a) (w 0x942424757851a 0x28c05a8083013a 0x13fc275828d0686 0x13f420b84e90d9a)) (q (w 0x13fa188c3030622 0x88418a824b0b92 0x2056278831109f6 0x1b3440a831d0ffd) (w 0xc4427d82210fd6 0x1b342788303085a 0xf6420d878e8623 0xc1c19e47eb869e))) (q (q (w 0x1fac27d8221059e 0x140421684ff051a 0x13cc20a84fd0822 0x1fae21682ce860f) (w 0xd3c3f48215055d 0x105427e84110a02 0x13cc18382a30fd6 0xc0c27886cd0622)) (q (w 0x1fa411084fa8fd3 0xc0c18382a30fd6 0xc1e18886cd09e2 0xc460ee817b02e1) (w 0x10bc3f247e983be 0x13a440584fc8fcb 0xc0c2808413081e 0x12923f5c3070e6e)))))) (q (q (q (q (q (w 0xb9c17d82e100ae 0xab427f828d067a 0x1ffe18e84130a02 0xb7a40ac1af08cd) (w 0x2096146831d0f86 0x1e843f1838d09f9 0xe0c042872104c6 0x209410f822b09f6)) (q (w 0xab427f828d064a 0x1fac3ff84e91042 0xc1c181850309f2 0xcf418f811e8fc7) (w 0x1e9c1d187aa8fd7 0x1fac17382df043e 0x8d427d84ff051a 0x13b427b8299102e))) (q (q (w 0x8d628084fd09e6 0xb6c10e825b0f65 0xc1c11a82a909f2 0x105427e8503085e) (w 0x106427484110a02 0x96e18187e309e6 0x1e9e1f3816b07b5 0x1e3c1c383ab0ffa)) (q (w 0xe1e1a7822b0bf6 0x1f943ea83d70f1d 0x13f420c84e90232 0x13cc2088501082a) (w 0x96c1c384fb0706 0x140c11a84ff051a 0x10642748307085e 0x105427e84110a02)))) (q (q (q (w 0x8d618187e309e6 0x46412dc07903b9 0x85411588008607 0x8d611a84f4860f) (w 0x1fe21c3c16d0339 0xa341a047ab8102 0x93c23284528f67 0x1dc05c87b4849f)) (q (w 0x1ed6072837a88cb 0x68c0d0817902e5 0xb8c00f87c48fab 0x10a40ee47c58142) (w 0x173615d85cc8853 0x7623c0c2570f01 0xfcc3e447e382e2 0x1f96138821c8f93))) (q (q (w 0xf623f5c16d03b5 0x28c10347ff855e 0x30c22c80c4902f 0x11c6125847088b3) (w 0xb4410c0b90139 0xb3c2388308904b 0x11c611683788613 0x11e2413c0290509)) (q (w 0x20ae27e8829881e 0x181e11686070ca5 0x1212416c0730139 0x182a413c297104e) (w 0x6240ed482f8822 0xb3c00380da9063 0xa94184400785a6 0xc262ec876881b7))))) (q (q (q (q (w 0x20ce11a860709dd 0x8b440080290d9d 0x8d427787c31003 0x1f0e27a88330516) (w 0x1f0c419c2610e49 0x140c184823509de 0xd02184c50109e6 0x974329828b08be)) (q (w 0xc2427a823509de 0xe6c36985ec8f87 0xc2412e87c306a6 0xc2611a84ef0a06) (w 0x13bc1f5841101b5 0x209c19e40db846a 0xc62369c23509de 0x13fa3e1c25d0e4e))) (q (q (w 0x36c279825d0da6 0x13c411a84ef0a02 0x13d418486cd0f6e 0x97c32940db8a06) (w 0x103c1f585e28613 0x140406d850309fa 0x11e623c84fa81b7 0x194e0a88155088d)) (q (w 0xa62369c24b0509 0x1543c24299844e 0x17cc12185ec8f0b 0x8b427c834f0bf6) (w 0x13d422f833e8f6f 0xcf414585ec88bf 0x1dbc11a84ef069e 0xa43fa48278c3a)))) (q (q (q (w 0xcf41458297090a 0x13bc22f882709e6 0x36c27f84f5046a 0x13ac056864888bf) (w 0xa5c24287ad0c93 0x8d4277833f067a 0x13fc27d83ed0bb2 0x9743ef84fc8f5b)) (q (w 0xa4324828509d2 0xcf41458297090a 0x13fc11a84ef067e 0x13cc27d83ed0bb2) (w 0x13d4281845f0f5a 0x1926130828488bf 0xa5c24287ad8052 0xa6416f47f58516))) (q (q (w 0xa6e14d87ac8533 0x13ec273822d0fcd 0x1dba3f3c3ed07e2 0x8b42e184f30f6e) (w 0x1b3417d84a50fce 0x209e11a84ef05ce 0xa410e82530bdd 0x1fd42eb84f90536)) (q (w 0x8d427782990552 0x12943f384408533 0xb9c366829b85f6 0x209c2ec823509de) (w 0x170c38287368bdf 0x10542f7470589f2 0xa6427e870509e6 0x140c366882709f6))))))) (q (q (q (q (q (q (w 0x13bc27f845f05ce 0x36e06d84f5046a 0xc02140c2530501 0x27214cc2130432) (w 0x117e14483018032 0x13d22f7c161079d 0xc743e1828b0686 0x1c1611a84ef01b6)) (q (w 0x1cde28083eb0a05 0x181a3e1c2bb0565 0x13c43f3c3430516 0x20bc27a823509de) (w 0x1fd627987370a02 0x181c40082610511 0x47a400c2e7045a 0x182a08fc33b05ee))) (q (q (w 0x1cdc28084111002 0x200611a84ef09e6 0x13e411683070be5 0x13f41aa847905ce) (w 0x13c439b87f51002 0x1404208823509de 0x9142f9447989e6 0x1174003473786f2)) (q (w 0x8d427684f708a6 0xd0a003c2a507ea 0xc7c1908007052a 0x13cc23c84ff06ce) (w 0x182c27a80db0a02 0x140423c83f50822 0x11e416586cd09e6 0x9743d4400789ea)))) (q (q (q (w 0x114e11a84ef045a 0x11763bb805b01c9 0xa9c10e82510f51 0x90c11684f908ba) (w 0x11c41bf860701ee 0x1c116845306aa 0x1c12128c23509de 0x94400384f50d9a)) (q (w 0x13c41fa85e288a7 0x114c27e840f04a2 0x1c1400342518a02 0x94427d83f31056) (w 0x87c31444538a02 0x204c27e83470f42 0xc7428185d905ee 0x1c11a84ef0a02))) (q (q (w 0x13d419d825109f6 0x1e06d84530572 0x5d622d847302e9 0x13d208fc47b023d) (w 0x94611a84ef0fce 0x105412882e70535 0x13bc3db84fd0d96 0x13cc00384f5046a)) (q (w 0x9843e842518a06 0x9543ff821505b6 0x18743b7838b069e 0x1c11a84ef04a2) (w 0xa540ba425189e6 0xc7c08f429b8686 0xfb41c1829b07da 0x13fc12884fb0bb2))))) (q (q (q (q (w 0x13cc190831f0a06 0x36c27a84ed09ee 0x1aca08fc007079a 0x1c06d831d055a) (w 0x94611a84ef023e 0x174214dc7550909 0xa43c5821d04be 0xa6c35984f90556)) (q (w 0x36c18e84f509fe 0x8d4277811f000e 0x1e27a82510d9a 0x200a08fc2a505a5) (w 0x2d427542518bfa 0x1cc412429b890a 0x13d406d83230986 0x1c14d823509de))) (q (q (w 0x130a11ac4f509e6 0x1c11a881108ca 0xa6c27a80db063a 0x1102003c00709ea) (w 0xc8c18640db8c32 0xa6e0b28616846b 0x27a16dc28d0795 0xd141b742f780aa)) (q (w 0xc86016809e863f 0x2fa229c2ef09e1 0x94416445b807e 0x2b424384c508bb) (w 0x143a232c0a3016a 0x1cc04084c50f2a 0x11e607880d288e7 0x50c09f870702f6)))) (q (q (q (w 0x17d408981dd03be 0xa3428c447b8bfe 0x178e285834309ef 0x11cc18e831904be) (w 0x185e21281dc8c17 0x1312305c60b067d 0x11ea30ec32303de 0x11ee28981f90c9e)) (q (w 0xcfa314c4150a2d 0x141408c81dd0c3a 0x110420a84190a2e 0x11cc305850f08f6) (w 0x97c34680a088e7 0x143c286808108f7 0x1c3c373832f0662 0x18763cd83188c17))) (q (q (w 0x97c28b83b70a15 0x20430e46b384c6 0xefc28546b38d66 0x1462382c64f0066) (w 0xeb428c476f8762 0x1dbc28582610a2e 0x14541d785188f17 0x87c318850d045a)) (q (w 0x284026878b0512 0x13123c5c76f0a16 0x143c3c580730f2a 0x182c23987050d66) (w 0x18843f3862288e7 0x772359c4730c16 0x182c3ab478b8226 0x178a3d0c6b30a16)))))) (q (q (q (q (q (w 0x142a2f1c60b0d66 0xa2c39384f789ee 0x131428783230682 0x1ace30580730102) (w 0xb2c30f866d08e5 0x40c09a447388ca 0x141c23985108f6f 0x1f9e0da851c88e7)) (q (w 0x1f143fac057094d 0x14643d082e705f6 0x11cc28684650a3a 0xa3c008870f0e0a) (w 0x121c28880330a16 0x77a232c507004a 0x1ee42834473822a 0x19b417d87f48e0b))) (q (q (w 0xc8c382870f8a3a 0x143c03984c50c16 0xd3c1d0460b8102 0x182e30585108e0b) (w 0x27c05186b30a21 0xd0a305c4650c16 0x77a359c2ef0662 0x1c3c2f147a18232)) (q (w 0x119404e80a30142 0x1196283860b0a22 0x3122f1c14d0409 0x4fa0a3c1470292) (w 0xc8c3dc470f805e 0x1ffe1f987f08feb 0x77a2f8c2530be1 0x200e0ee880182f6)))) (q (q (q (w 0x111a408c51301a5 0x1f40ee48138366 0x1f6619187d8904f 0x20ae16282bb07b1) (w 0x142a417c1ef03b9 0x4540ee476f8ede 0x20de1a983a0906b 0x50a41cc34f1055)) (q (w 0xdea41dc70901d2 0x37c09e483d81be 0x1ede3db81de907f 0xe5208fc3f5023d) (w 0xc9418b4395820e 0x210e1a283969083 0xe5a370c6e106fd 0x1d743304845820e))) (q (q (w 0x1b6a423c0a3028a 0x6ac10148498102 0xa9c420484b887e 0x213e0f3884a909b) (w 0x1984428c1ab031d 0x134429c437087e 0x15c25a805b0dce 0x1bcc01888490142)) (q (w 0x215e20e831690ab 0x5942cd82ad07ba 0x16c373885502c2 0xc442480a10db6) (w 0x212c33048558de6 0x216e0ee81e110b3 0x12d442a85290d32 0x16c02b80a30dce))))) (q (q (q (q (w 0x1bcc42480a1013a 0xa8242ac031025e 0x198c39485d104e6 0x4bc05d869904be) (w 0x2162139c08304ee 0x14a413984b50146 0x77a139c03110aa 0x21660a186638336)) (q (w 0x28413984650d32 0x14a4018812f0106 0x144442584b484e7 0x212e051805b00ae) (w 0x212c42ec07f0141 0x14a401882730c36 0x217429442738cc2 0x24434c81dc9097))) (q (q (w 0x14a4018812f1096 0x14a2139c27303c2 0xc4139884b8fb6 0xc6415e87e484e7) (w 0x217611c87e58636 0x97c040868b0e52 0x5ba42ac8550b26 0x217e1ef83d902fe)) (q (w 0x9cc00b8847027d 0x134401880a1013e 0x21861a3837284e7 0xc4050807304e5) (w 0xa1c2e682e284e7 0x28c3e586608b9b 0x50c0a28017013a 0x15c25a843f0282)))) (q (q (q (w 0x215430d805b0a22 0x1982431c03104e6 0x13421b843f0dbe 0x16c2888057096a) (w 0x35413988550c36 0x8b441d427390c6 0x27400c80170d16 0x21563f986da8dbf)) (q (w 0xb94170823b0461 0x219615683de90c7 0xab41ec817f07bd 0x5fc0b783de82ff) (w 0x44c3f4417f855a 0x10dc21f885090cf 0x15c42984ae90a3 0x50c00b80a1009a))) (q (q (w 0x9cc19883330ac2 0x21a637281650062 0x21a4291808310cd 0x62c36d82730666) (w 0x5400d814290d3 0x158436d88690e42 0x21a613983310666 0x10dc21f866f0321)) (q (w 0x284026886901aa 0x18d2434c8490062 0x1b9c424886b8062 0xcc4199856110d2) (w 0x38c0d0486984e6 0x1f962bc87e490db 0xdc05082dd0635 0x8e43f2825f0d16))))))))) (q (q (q (q (q (q (q (q (w 0xcc412f868b0e52 0x8e6040886904e6 0x133c03f88470a4d 0x9cc197823900e6) (w 0x27c0508017027e 0x20ea3f2c869006e 0xa1c142822d0036 0x12cc21f87ca908f)) (q (w 0x1f9402d850f00ae 0xcc419782390ae6 0x514051866104e6 0xf7c36c858e90df) (w 0x3a41a880c902de 0x6c345822d05ba 0x4fc29380d5022e 0x10fc43786c70282))) (q (q (w 0x143c0268037086e 0xcc42b987e500b6 0x21a4139832f0472 0x15cc3f2805b0dbe) (w 0xcbc43480370472 0x117a11cc2730662 0x3dc07242738066 0x1f2a1bcc37906fe)) (q (w 0x196c04f445f8166 0x6ac25980570db3 0x213c26741ab8c36 0x1fc25980730a4e) (w 0x176c04f809d00ae 0x1b7e05984b28bb7 0x6ac36c80570bb6 0x1b620d5c5850c36)))) (q (q (q (w 0x19822edc61b00b6 0x6ae2ed850f0356 0x1cc26880a5109d 0x15c02d84b50a22) (w 0x196c04f809d1096 0x19840d5832f0c36 0x176e054875c8357 0x196e04e82770cb9)) (q (w 0x196e32d80810355 0x1c8437286eb10a1 0x1b9c25a80150026 0x26c026805b00ae) (w 0x196c37988551092 0x148a32dc5410356 0x1b660b0816503be 0x214a375c8490135))) (q (q (w 0x4c39086e50db2 0x15c23284af002a 0x2124375804d00b6 0xccc19881ab0ac2) (w 0x8b41bf465b8cb6 0x1bae33382068db3 0x1f9612e862d0af9 0xa1232dc0330cb5)) (q (w 0x6aa425c28910ba 0x8720d5c65b0fe6 0x8b41bc465b8456 0x3cc0b9819e909f) (w 0x21463ea80e70192 0x41c0e581e70cc1 0x1bc218843f0b16 0x214e11c832f09e6))))) (q (q (q (q (w 0x16343eb83830b21 0x214c145839f0746 0xb2c39382890c66 0x1cc2678019002e) (w 0xcbc040807f0a4e 0x10fc398873e8c67 0x41c1b3806f0862 0x1fc319852909ea)) (q (w 0x1cc611c81ab0122 0x8e427a814d0a81 0x1cc423785108faf 0x13d421d843f020e) (w 0x1f5c11c807f0a52 0x1672398c6330b32 0xa2c1cf83a30fee 0x5c39885970e4e))) (q (q (w 0x1c4c31985990032 0x18ce04080190e4a 0xa82389c14d0f95 0x18d4232427184e2) (w 0x97c34647318c66 0x1c4c330468d8c66 0x1cc40d580a3087e 0x12d419784b28e63)) (q (w 0x13d419784f28f97 0x8e434687cb0e62 0x10fc389468d80ae 0x18cc34680a08e63) (w 0xd84238859e8d1b 0x28c42d47cb86be 0x1c942e687768fef 0xcbc2c645cd845a)))) (q (q (q (w 0x35c1b848538b32 0x216e1a3836e90ab 0x18cc23d868d10a5 0x159c199859288f7) (w 0x28c21f87fa8c67 0x2124050468d8356 0x210c0bf484988f6 0x92c02d84310876)) (q (w 0x8e43a981070382 0x24418d82630ea2 0x11ec36d88490356 0x12bc19984b48ea3) (w 0x214e337818e9087 0x10fc3a886e502ca 0x16c373804d086e 0x1c423a8c47b1092))) (q (q (w 0xc6c00d87510fee 0x1b9c0d580910db6 0x212402b884300b6 0xde438a475188f6) (w 0x77408c83550e9a 0x1d4c0b0817102f6 0x6ac048804d0472 0x212416e805b0dce)) (q (w 0x11ec36d8751055a 0x6c21283188e9b 0x2443a681df03b6 0x11ec36d88490356) (w 0x10dc21f88528e9b 0x1d343888165009a 0x16c37382ad0dca 0x11ec36d87511092)))))) (q (q (q (q (q (w 0x10fc337818c88f7 0x1d4c38a80d7086e 0x8e442886e702ca 0x25443182ad0dca) (w 0x1c4436d847b0356 0x4c30b8318831b 0x6ac0498617802a 0x6360c686db08f6)) (q (w 0x2fa337c22b05c5 0xc9c194822b04a2 0x940c68633064a 0x1b6c0d580930632) (w 0x11ec019847b002a 0x63411c8664831b 0x10ec21f87e48473 0x1dc1948318864f))) (q (q (w 0x11ec2ed84cc88f7 0x1bcc34b8661064e 0x53c198818d0c36 0x212c37943278472) (w 0x63430d80830af2 0x186c2edc6f304be 0xcc1988327031a 0x1a32193c18d0de6)) (q (w 0x1eda319c239029a 0xc6415e82b102da 0x1cc4286825f0e9e 0x53431985250106) (w 0x2e433084b1099a 0x10fc19384910176 0x1bcc0d580a30876 0xcc411c818d0c36)))) (q (q (q (w 0x10ee12f884a864f 0x1d3c15882bd0631 0x176a332c25f0c67 0x186c193801f0662) (w 0x5343304327831a 0x6ac05186508bb7 0x97c23d468d8cc2 0x198434681e7099a)) (q (w 0xcc42ed83270d2e 0x8e40c6861b0de6 0x81c0da859c8473 0x1f5c0d580a3087e) (w 0x134405b84b50472 0x198411c81ab03ce 0x8e43eb8650864f 0x198419381ab0146))) (q (q (w 0xac615e82b08357 0x8e40c6865f0cb9 0x1bcc041843a864f 0x1a5c19382390b26) (w 0x6ae0c6861b0356 0x6342bf83310b31 0x35c2ca418d8356 0x87415588408357)) (q (w 0x71e0b081c68473 0x812193c04f0889 0x9bc1d043318296 0xa441e5426f873a) (w 0x17fc3518506888b 0x6ae0d585108bb7 0x34a2ffc3b10f21 0x14b4069461b8b52))))) (q (q (q (q (w 0x197604181de8ca3 0x77232fc011027d 0x197c0ee466180fe 0xc4c15e82b28d1b) (w 0x1a8e2a180d28d2f 0x7ec0bc81810e65 0x6f236dc507037a 0x1b960798179032a)) (q (w 0x13ac03f81fd0a3d 0x1fc28f46e781c6 0x1b9e373850703f6 0x147a379c28f0681) (w 0x8f411746138c26 0x1c5601885da8e23 0x654398c07f03bd 0x1514110853c8e67))) (q (q (w 0x1d461a7837a8e9b 0x1a8c0fd81b70a0d 0x43407c87538a3e 0x1e460a18141022a) (w 0x15241ce8383063d 0x4343a947b78256 0x6040ec4753822a 0x147c37281bd0faf)) (q (w 0x3cc3a9850703f6 0x1edc2a247e58f22 0x6dc07186a30a9a 0x3cc3a9813f0fca) (w 0x10f421c879101aa 0x3e4079813c8ea7 0x1d4e01887528f23 0xe7c2a0824b0469)))) (q (q (q (w 0x20c03a853f0992 0xeac0f681dd00de 0x6e428f86a30222 0x13ac2ed81fd036e) (w 0x8d621f84330ea6 0x43c3a9c1ed0cc1 0x1ede0db81b90d46 0xe0c21e843910b5)) (q (w 0x152c38b83da8fcb 0x15141a883830fca 0x10e40d180d501c6 0x15411a8547034a) (w 0x15240fe84eb0a9a 0xc4385869e846b 0x13ac02a8235032a 0x8d63db851f03fa))) (q (q (w 0x6f238bc1ed0fc5 0x1ede36081bd81e6 0x1edc064807f0db5 0x7ec28f85db0e2a) (w 0xe7211ac2350a0e 0x43608686db8756 0x426084870703b9 0x10f43e2843f1019)) (q (w 0x13d414780a3087e 0x2ec242803309de 0xc6427947b78136 0x1eda3f2c31d0646) (w 0x8d40fc809b00ca 0x2723dbc0a10d3e 0x1edc02a80610c9e 0x18611a81f703f2))))))) (q (q (q (q (q (q (w 0x182327c1790fad 0x182e11a81f70c16 0x1ede07c80f30275 0x1f5e14782970ad9) (w 0x12223fbc07f0a51 0x14dc299852f0dfa 0x76437ec1f5087a 0x5640ca80e30fee)) (q (w 0x4fc0a18707028a 0x182c030823503ea 0x1fc31747078062 0x1c1e383823500c2) (w 0x7d4383807f0ca1 0x6e40db8061046a 0x18603080170c16 0x16c31786e70e7d))) (q (q (w 0x182e21987d8846b 0x1bc264853f0a82 0x218c151808100e6 0x16c0ca823501c6) (w 0x1fdc30584c68dcf 0x218c151807300de 0x16c0ca823501c6 0x20437381f50a4e)) (q (w 0x1c9c22d865e8c17 0x5c03082350c16 0x16c008809f00e6 0xbec2514235832a) (w 0x18bc309460b89ba 0x5c11a81430c27 0x13fa11ac86b0022 0x8d430946e788ce)))) (q (q (q (w 0x13ec37384f4846b 0x14ca373c503094a 0x7ec283470788ce 0x131a2fac5f50a3e) (w 0x18423ecc5290646 0x8d42fa461185f6 0x5e40c081d6846b 0x8d20ddc7b70376)) (q (w 0x18d40dd41d78226 0x8d40eb807f0062 0x24c0ee41bb80c2 0x1a8c0fc87fc83af) (w 0x176c39982348beb 0x7bc05f47338376 0x28404d802500c2 0x16c0d1823503a2))) (q (q (w 0x1ccc0eb81bb0bb6 0x176c02d87bb046a 0x18d20ebc2350376 0x8d40eb873380fe) (w 0x2820ebc1bb0bb6 0x1ff602d87f78026 0x1fc0dd85db03ae 0x4c0ee41bb846a)) (q (w 0x8d603f809d03af 0xf2a406c02104fd 0xe041bd4841887a 0x1f6e38a87da9087) (w 0x212635181f71021 0x214626281f70991 0x214e0898027027d 0x7640ef81290cbd))))) (q (q (q (q (w 0x216e1d983ca8253 0xa7614e8213053d 0x3cc3c880130281 0x53439c429f81f2) (w 0x7bc413485d877a 0x10c62188342904f 0xc2a434c3370ed1 0x8ec2fd430b8832)) (q (w 0x1b3427a4245848a 0x14dc17884a88d9b 0x90e121838890df 0x12d2438c1fb08c9) (w 0x1672439c2ed05e2 0x21d643984c105de 0x160c2ba82fb0961 0xc8c185487790ea))) (q (q (w 0x12fc177859a8617 0x21ee009813c90f3 0x12ac2a082fb0a99 0x1543d2487d83ea) (w 0x2206018809e90ff 0x12c16085d30a99 0x14f4176854c8583 0x2c109823f04a2)) (q (w 0x150c2a082c100d2 0x37444080bb016e 0x119402a81a1033e 0x184c03081f505ce) (w 0x2e0e081fb10fa 0x190a0fdc035108d 0x21ec0a04213822e 0x3f407b814084a3)))) (q (q (q (w 0x174e11086308583 0x190e28681f70a79 0x18b2423c3b90881 0x2b4102462d8772) (w 0xcd408f487b83ce 0xb2617e82c8866b 0x111219bc3370f91 0x105c1ca44458762)) (q (w 0x1c4e0fb8712872b 0x4d2112c3330449 0xedc43447c983f2 0x21f619c82ce90d3) (w 0xf4222fc1f708bd 0xfc4370488383f2 0x2216197833e8dc3 0x1eca164c32b0591))) (q (q (w 0xee41ca432b8666 0x1ece19787f4872b 0x1dc2199c3330ead 0x2cc3df4771876e) (w 0x1fd61f988288f7f 0x1e7a3f6c3f50fd9 0x8bc2fd479f875e 0x17ee12e884a845f)) (q (w 0x4fa004c00901b1 0x20a601880d9822e 0x10e411087930141 0x38c2a2800b087e) (w 0x50400b86350a7a 0x184c0188871027e 0x21f23c9c1f50382 0x5ec0cf48878442)))))) (q (q (q (q (q (w 0x70401886129113 0x223600b80a09117 0x16c447c01b0c19 0x7d43c9853b111a) (w 0x222c0a080e3027e 0x1e4e0e0861310e2 0xe22445c0a70991 0x1e72446c37b047a)) (q (w 0x174a3cec43f0872 0x6c14248918872 0x2256018882c9127 0x8e611c832508f9) (w 0x26a1ebc3d706a5 0x7d4275447d80aa 0x51442041fd83fa 0x1e5429f48418f26))) (q (q (w 0x28c05c84c904be 0xac005843f0602 0x1ca40fa81fd0a76 0x7f40fa848b0a76) (w 0xc061458297051a 0xc0618081f50a81 0x10fe24a82910ac9 0x922394c3011081)) (q (w 0x119c2a0429d853a 0x21062d680d28f2b 0x15321bfc71106fd 0x984306471183ea) (w 0x21b43a38544912f 0x51443881f5087a 0x1c4418081fd0f26 0x68c07185448603)))) (q (q (q (w 0x6fc39481790706 0x7d4180806101f2 0x1c440fe879310e2 0x1e4e10f86308603) (w 0xe0c2a286b50a82 0x2c21c87290702 0x14f40fe8711009a 0x7d4438830100b6)) (q (w 0x2c0fa85488017 0x7d60dd819e8017 0x1e720fec059033d 0xd7c069430185e2) (w 0x1ca60b380d28e23 0x1a32438c01903b9 0xab41ec4899822a 0x1f603e83189137))) (q (q (w 0x77244ec16d03b1 0x8ec161489f8022 0xcd2161c2e105ca 0x4435b48a185e2) (w 0x229637884569147 0xf1a453c14f0889 0x1bb40ee48a98746 0x22ae07e888c8ddb)) (q (w 0x224a456c0e30339 0x38439448938026 0xdfa457c19f0342 0x16c43648b181c2) (w 0x193c3c887109167 0x22d60f581da8c9f 0x1c82418c8310f19 0x34a45bc0170036))))) (q (q (q (q (w 0x168c06948b9896e 0x15a406b850a9177 0x72e00581ca917b 0x22fe1de83b90b5d) (w 0x2306003800b09d1 0x722461c00b0c59 0x103c29841c98826 0xfec1b848c58826)) (q (w 0x2c37d437181ae 0x231e2c980d28df7 0x1102464c59f01a5 0xb0c18b48cb831a) (w 0xc52136c2ad04da 0x22dc131839f0842 0x104c2cd82c3855a 0x105c2cb84190b0a))) (q (q (w 0xe7c2108318919b 0x233e13180130022 0x10bc210836d0735 0x98c2cc85e5085a) (w 0x233c44b85650442 0x105c2cb84190b0a 0xdb6466857506ce 0xdb418c80170f61)) (q (w 0x233c44b85650442 0x1794466857504c6 0x105c2c285970b32 0x10b421783670832) (w 0xe841eb81de86db 0xf5e3a780850232 0x19c40b086f70d31 0x1e341ed81dd0a22)))) (q (q (q (w 0x103c2cd841d084a 0xc641eb859706a2 0x10b42198367010a 0x13d220ec36d0a52) (w 0x44463885d0e12 0xeac0ec81dd02d6 0x16641cf83a30846 0x165c2cd81190a82)) (q (w 0x161420a84110b3a 0x10761b68529083a 0x50c08480f1118d 0x77c0ee817b027e) (w 0x10cc33882008d33 0x1e3c2cb46f78a82 0x1d3e2cd8353081e 0x5b42cc814d0ded))) (q (q (w 0x13d421185410e9e 0x7740ef81e10d32 0x107400c80150036 0xdb61b6852906ce) (w 0xc9a20ec1110db5 0x58c0c9469981ae 0x1b6e1de844082c7 0x1ba637485c70a91)) (q (w 0x10c02080fb02b9 0x5760b683dc81f7 0x1bde11083bb04fd 0x10e40f181b10401) (w 0x15fc42e853c8e9f 0x2336012809e8f63 0x98c1d048d180aa 0x1334039864a91a7)))))))) (q (q (q (q (q (q (q (w 0x81405180ad0c97 0x21dc10081ad11ab 0x12c246bc5830aea 0x10340d681b511aa) (w 0xe0c1b3861911ae 0x23562ba85830afe 0x133446bc02b1059 0x28c05a80ad0922)) (q (w 0x104c0f2845891b3 0x149408a86ec88b3 0x81c0d981b108b2 0xd14270857711b2) (w 0x232c0f085750afa 0x15fc1d7858311aa 0x80222cc3670c32 0xe8c3c746ed8cce))) (q (q (w 0x15f41a2885d11ab 0x116427885830afe 0x1044405857288b3 0x108420d878d0b02) (w 0xd9c30c88ca91b7 0x1a3246ec57f075e 0x237e08a839d0846 0x6c4470c1e30405)) (q (w 0x104c061846d088e 0x15d446c88df0a4a 0x5440aa84f111ba 0x15dc22c8145029a) (w 0x15f42c1834509c2 0xd9c06d40c38afe 0x30e061853c81b7 0x198222cc8d5078d)))) (q (q (q (w 0x13c408a839d0846 0x2c292853d03f2 0x30e1a2857d0186 0x5dc1f1865308e9) (w 0x80c206840905e6 0x30c1da80da82ef 0x28c11a42f3831a 0x80410381e107c7)) (q (w 0x5b420f868e8813 0x235633384758f1a 0x1b1e2ff86c70ac1 0xf1c0a2814d09e2) (w 0xbcc20b838d0a4a 0x160c1c185750a7a 0x1492179c0c3076a 0x1d43a143b58812))) (q (q (w 0x28c05688dd899a 0xbcc2bf48e38406 0x76c04182ae85e7 0x1d9423f88e5883e) (w 0x1494321878d02da 0xd1c2c082f30016 0x1a32061c3450186 0x41409942f38226)) (q (w 0x2b446e8490868f 0x94246ec0a3016a 0x192c25848e781c6 0x191407188aa8c97) (w 0xc06048ab91ce 0x1882001c133026a 0xd1445540c19156 0x81a474c0c30af6))))) (q (q (q (q (w 0x23ae333857511b2 0x238432948ed91d2 0x15dc1a4846d11da 0x23642bf80c309c2) (w 0x194e47486670aea 0x63432983ad0fbd 0x111a329c5250afe 0x6b40d98003020a)) (q (w 0x13842bb82010362 0xecc0a685250b06 0x113c2bf865309e2 0x416061834908da) (w 0x232c06a81c50265 0x78c22380eb111a 0xd24236810503ca 0x15ec1a284e10aee))) (q (q (w 0xecc0a685250186 0x1f7c2bf865309e2 0x149432984f10766 0x1baa082c57f031a) (w 0x30c2bd83451156 0x111e2ba81c591ba 0x15ca329c4090209 0xc208810311a6)) (q (w 0x23540d681b30b02 0x6341a284410ca6 0xd24236844f0b06 0x111c27883b30186) (w 0x6ce2bf81050afa 0x5140a688df09e1 0x15fc1a2857d0366 0x71408241b3820a)))) (q (q (q (w 0x210c1e341c58aea 0xe341c9813301aa 0x30c2bd83450882 0x15fc0d983ad031a) (w 0x15820e2c1c509e2 0xdec11287730e1e 0xd142bc8381070a 0x15fc2ba80c30af6)) (q (w 0x11ac23186c70b06 0xe442c082230f4e 0x634220840f071a 0x5140d983ad0aea) (w 0x53427881570922 0x30c082857f038a 0x2cc3254105868a 0x204a0d9c0a3015a))) (q (q (w 0x8141e881e503c6 0x13842bb8525029a 0x15fc31088e909e2 0x30c1f5822308da) (w 0x160c08283f10366 0x235410341c58aea 0x13c40a681b3038a 0xfc41f588e90b02)) (q (w 0x15fc2c181050c42 0x2232082c3450aea 0x11620e2c37b0582 0x14f20f1c37b0702) (w 0x22ac2784105820a 0xd1429e864303f2 0x30e08280c30af6 0x1582082c1130251)))))) (q (q (q (q (q (w 0x10642b9825d05b6 0xe741cd81150a4a 0x15d41c183af0746 0x36c2c18383078e) (w 0x22ac2bd83af031a 0x160446a84088253 0x15f420b840f0a4a 0xebc0c680db0252)) (q (w 0x23ac29e88ab0af6 0xdac2bd40db8a7a 0xa342e481e310b6 0x974099856101aa) (w 0xe741cd81030496 0x38433d41298766 0x15ec0f1c16903c6 0xeac20d87b107b6))) (q (q (w 0x15cc2c081290746 0x15d41d984190826 0xf9415741e58b06 0x1604111c78d0eca) (w 0x15d409485730822 0x4a627881e50a4a 0x15d40c581b30409 0x4a2112c53d0dda)) (q (w 0x13c40f2852511b6 0x79611e821c8253 0x35406b82ab0af6 0x15cc2c083d507b2) (w 0x104c0e183a90836 0x15e4292878f0832 0x199c204858309e2 0x110411281290a1a)))) (q (q (q (w 0x36c27883b30a7a 0x78c1ed4129831a 0xecc3c383ab0836 0xfac2c086190c42) (w 0x13c42be81290b06 0xaac472412981b6 0x15cc3c6876502da 0x103c20a85250b02)) (q (w 0x113400141e3882e 0x35444680eb018a 0xe543a78133074a 0x3ae1f683b3020e) (w 0x160407584750a49 0x78c220861907d6 0x30c27085770316 0x160c0c684f10766))) (q (q (w 0x78e20b83b481d7 0x1102112c71d0af5 0x3ac333862103c6 0x36c27883b30a7a) (w 0x115a06dc129031a 0x45c22540eb806a 0x15840f1c0e30253 0x15f41d783b10af6)) (q (w 0xa343b085608583 0x87c1e582db8516 0xd3c2bd83830f5e 0x106420985730b02) (w 0x1ca40ec43498186 0x1ad421183ab01fa 0x9fc125821f0d4a 0x7c2b0828d08a2))))) (q (q (q (q (w 0x38c35b80eb027a 0x4542ba818d0af2 0x354327838681d7 0xe0c44e836f03da) (w 0x454075857b06a6 0x160c22083490a4a 0x30c160818d0aea 0x1242075c4f10afa)) (q (w 0xa2c14b8287005e 0xd260f082008583 0x36c07588eb09e1 0xd3c11240eb8a7a) (w 0xdae08c8684844b 0x14942b9820503c2 0x15f42c084130822 0xe162ba818b0366))) (q (q (w 0x10642b982db10b5 0x220a16dc21f0aea 0xb6c2928387034a 0xe0c3d7836f01aa) (w 0x6cc1c2834f0af6 0x15d42be80c30316 0xecc0c684410b06 0x160420983b485b7)) (q (w 0xb6c2868667044a 0xecc0c685830882 0x36c29e80c301d6 0x78434740eb8afa) (w 0x160216dc205044b 0x160c30c83eb069e 0x36c2be80eb070b 0x15d446e82da81d7)))) (q (q (q (w 0x105c29282db82da 0x110406d838b06aa 0x14f407583ad031a 0x105c29288dd0dd6) (w 0x14f40c685750882 0xd0a1c6c0eb075a 0xfc40d982070806 0x6ce21b85750b06)) (q (w 0xa2c16082290d75 0x1b4a160c28d0ac2 0x41c3168397003e 0xa342b082c109e2) (w 0x6cc14585750c42 0x10b41d680c30a4a 0x6cc16d86208367 0xe2c1aa8351071a))) (q (q (w 0x36e06d853d01d6 0xec42b0802f01b1 0x13c40ab8491028a 0x15f429e80db029a) (w 0x6ce015809c81d7 0xe0c3d7800906dd 0x260d880c5089a 0x3620d8c269074d)) (q (w 0x13c42be82698de2 0x36c0a2853d029a 0x63407587fe8583 0x241c1817685b7) (w 0x260aa814d02a2 0xb6c00481ad02ed 0x1602004c57b0706 0xb04004834f0fe2))))))) (q (q (q (q (q (q (w 0x15f406184e10aee 0x23640c680eb0b06 0x36c0a684f10aea 0x199c47140098a7a) (w 0x7b40f5867b01ba 0x454346813d03c2 0x5142ba80090a4a 0x55c248814d09e2)) (q (w 0x262be853d01b6 0x22aa061c3a30425 0x243108619070a 0x36c0a684f10afa) (w 0xeb446540098a7a 0x546004841701d7 0x5140a888530a49 0x55c248814d09e2))) (q (q (w 0x13c20a8c53d01b6 0x14f406d814d0182 0x3060a8861902a2 0x3041a888e70c41) (w 0x36c0a684f1028a 0x544004838b0a7a 0x30613183d68013 0xd2a004c0090afd)) (q (w 0x44c39840db81c6 0x13c4005852502a3 0x556004853d03f2 0x14f40fc811309e1) (w 0x5de004800b0a4a 0x374109c0310285 0xb043a987288583 0x7e4278815502ee)))) (q (q (q (w 0x14942bc853d0c86 0x80a004c0090016 0x2c22041558016 0xb06129839e82ef) (w 0xaba16dc06f0d4d 0xf521b7c3df08fe 0x2c301438581aa 0x72600581c8871b)) (q (w 0x9c62e882710509 0x1bea1c8c41702ed 0x211a098c131086a 0x2c0e343938016) (w 0xd3c1f281e4838f 0xe561a7837e83cb 0xe8437880171095 0x8461088454872f))) (q (q (w 0xe96091812b073d 0x16021d3c00b0ffd 0x3fc3e943b587d6 0xf5e1a78808878f) (w 0x7921efc3a310b9 0xe0c42d41e58752 0x102618e832a87cb 0x67220dc00b0bb9)) (q (w 0x1fba21bc17b0302 0x843e4444781ba 0x185436485ae8897 0x11660d68202889b) (w 0x1702231c1ad0989 0xf52235c3ef07ea 0x44c12d446d82c2 0x1386026833488ff))))) (q (q (q (q (w 0x1c222bac3b90fd9 0xeb42b64577806a 0xa3424e462d876e 0x1452321c7d7091e) (w 0x129a28ac3fd07f2 0x12aa253c6e30fce 0x1292325c6e30e36 0xb02252c4ab03f2)) (q (w 0x10542dc42c18752 0x7ac463464f8822 0xef4381465383da 0x1b1e19188848ccf) (w 0x16a21e8c1ad07a1 0x10542cb46c982fa 0x15ac207856e8da7 0x1bae0a687c08dc7))) (q (q (w 0x112a376c6430685 0xecc2b6444b8296 0x6b424346fb877e 0x80c0a584878942) (w 0x98c1cf4703840a 0x14ec010848a8e1f 0x1c7620785a28e37 0x1d3e2a081f909e9)) (q (w 0x13bc280833709f5 0x88442a475389e6 0x1dce3ae84ca8ec3 0x101a3c3c0e10fdd) (w 0x13721aec35d06b2 0x163a203c4c507e2 0x162e327858b081e 0x15cc2c187690b01)))) (q (q (q (w 0x34c39488b48f5f 0x17641a786ca8f63 0x1140f8808c8f83 0x2361f5856e808b) (w 0x120a3e4c0d707a9 0x160a3e9c0ad016a 0x11021dac46b076a 0xbb420645838b16)) (q (w 0x10542c6440d835a 0x118c26e47d78b6e 0x142c0d6857088c7 0x20440d688408fbf) (w 0x15ec1fd850c8fcf 0x118c100450d8a2a 0x15ee191832a8a2b 0x7c60f981f10ca1))) (q (q (w 0x25a0f9c1f90409 0x2b426547ed80e6 0x1fc607a80e68fdf 0x14fa355c6ab0881) (w 0x103c36d47ff866a 0xc8c26446db87da 0x204e09180d29023 0x210e32884171175)) (q (w 0x231429a84170b71 0x148c20b856a908f 0x14dc08385ba90ab 0x16441f8850e90bb) (w 0x14dc20b85ba91a7 0x16ec20a859091ab 0xf401c827491b3 0x141420b85168073)))))) (q (q (q (q (q (w 0x16441181fc807b 0x14141f8853683fb 0x208e1f7857084eb 0x152246dc21503f9) (w 0x237e25e88dd8166 0x238620884190a69 0x238429384130b1d 0x12cc20c84a891c3)) (q (w 0x14641f885be91c7 0x23a62d280d291cb 0x15c2475c2210b61 0x34a476c4af05f6) (w 0xbec29b48ef8b0e 0x125e24b80d291e3 0x17a2478c8f10951 0xcfc1a088ed051a))) (q (q (w 0x1586411856091e7 0x15ce2c883ef0ae5 0x133626e83ef0999 0x1d242b180210925) (w 0x1d2637d858d0926 0x208e2bf83ef0b7d 0x14ca47ac79906a1 0x16ba47bc5b7082e)) (q (w 0xb9247cc52f082e 0x1cdc17148fb86ee 0xfac1f685b291fb 0x24061f985c091ff) (w 0x23f611687cb11f9 0x17cc1218309060d 0x8b43e584710e6e 0xd9c47e424386ce)))) (q (q (q (w 0xc260648786860f 0x17ce47f89010b69 0x15c239bc3eb0b7d 0x8b4171408d811a) (w 0x148c20c85628f0f 0x1d8e3b1853291fb 0x1c1e29b87070a5d 0x149a304c22d0c11)) (q (w 0x53c42d47d98fb2 0x16320a7c383052e 0x8c23f0c5bd0fc2 0x134c06948db91b6) (w 0x240e1f6859e9203 0x1362234c25f08d1 0x19d2482c483052e 0xbbc292467580e6))) (q (q (w 0x1cc04d49078952 0x192601986489213 0x27a3f9c0250fe5 0x12a2485c02500b6) (w 0xcc2e647078e0e 0x2040be826c921b 0x16c3d2417d855a 0x7d602d81f4921f)) (q (w 0x7c2374c12f0dd1 0x2c0e641f183de 0xce619c86f6839b 0x1172185c32f0615) (w 0x10543b8445d8172 0x1b461f786d08def 0x10323b8c1671061 0x604444440d87e2))))) (q (q (q (q (w 0xc9e1f883269063 0x6c21c9c4170725 0xd940f241b186b6 0x1bae1df86ea83cb) (w 0x1d82333c1ff0ccd 0x7fc1e847618776 0x4d61df813487a3 0x5d208fc32f023d)) (q (w 0xcbc3b4417586ba 0xd761a783d8865f 0x1d821ecc3af0e71 0x2c43d43f987f2) (w 0x1d8600a86328e73 0x120a049c0930e65 0x34a3b4c4930646 0xfbc2504127824e))) (q (q (w 0xdb42ca44918922 0x2226209848890f7 0x12a2488c4130951 0x124a489c4bb082e) (w 0xce248ac4890832 0x21bc29249178042 0x15f417884ba90df 0x2466071888c8afb)) (q (w 0x14cc24487550a51 0xbb4294491b8016 0xeec2b645258a4a 0x16d22e5c5cb0b62) (w 0x106e29b85bf0836 0x1cca48ec035112d 0x324223491f8062 0x1b6407b8242888f)))) (w 0x24388e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1751936541212688390),(1,5963300801112129927959924936359976),(2,6612337908430164117279736798462024),(3,95663820357678),(4,1753174),(5,516155),(28,71334740848004539675189385),(30,1053944579600900150),(34,8117382631936224346265),(37,116560246309013),(48,12416393279),(62,990912328102273181),(69,14832607381),(70,133054732361806),(73,968376736504094875),(75,84672664223889),(96,129208053096635),(97,129204428857453),(98,14315123789751604543522),(108,129204428857486),(109,129208119910575),(117,549504033309417534),(125,62870562861605474578579596),(130,102816284008621),(132,842269349196808334),(134,129207784300717),(143,4243188036150737166358),(147,1067478468093370536),(148,129206509232294),(152,34760712756848120325087279),(154,2914864813214439653390),(163,117269494144196338226946082),(167,4464621029226963132433),(168,12550815919),(170,292766965087797280),(174,1099011913835569335),(177,35665599340639317773172755),(186,2454463750349346649189708462620738),(187,549504033107984443),(190,133605361377430),(191,8966135553749580988598),(195,13960339654),(198,95),(213,1035927976296177703),(216,32947139713123221101887532),(217,96218006110353),(221,14429921343),(222,101717040857255),(226,1040455770481934478),(227,806211407535628330),(228,517946946456313882),(229,549472143847800858),(230,549471593488007194),(235,103366643630223),(241,1058472919918108847),(242,9039999101135031689382),(248,103915124400186),(249,292766964349526048),(250,118209782366271),(253,968388282986971311),(254,534855084556336815274632355976),(264,163355310700935027896652610293898863460406),(265,11745444006),(273,8966135553199758074039),(274,12550815805),(279,73450914556265487358607560),(282,12617998496),(284,1094500068475076762),(286,127008761258150),(288,977394931881607310),(289,1089998118585032911),(290,1094503917571219657),(295,1226685282260015467361762109561884892551757890),(296,11812593830),(298,134706483552362),(301,103366643761309),(308,129207784308911),(310,8966144560948835467414),(311,129207784546474),(312,995409330659524750),(313,13893157024),(314,102266796171322),(320,1058460275534569670),(332,14564376781),(333,4353949547791886106646),(334,70125667458940372104904840),(335,12416573609),(344,133055739773139),(352,129206509478058),(353,133606435152087),(355,128657491705979),(356,1094492921246490777),(365,113811198754843),(377,103366643810479),(379,100616052613262),(384,36573806464478319221088278),(385,129205234262173),(387,1040455773166624918),(388,8929264565456276480169),(389,436899197137412125),(392,8929066404873313271962),(399,8375353294700285845542),(400,113810192122001),(402,125359158419656),(403,4464503913093844484121),(405,508960090381475872),(406,125359158263965),(407,4464630040274508931134),(408,2398355985747641892881),(409,508960090113040416),(410,517963990832963606),(411,4243215057748501389391),(412,463918595744325646),(419,33247747701406211737231398),(420,851216067862134832),(421,15772016806),(422,8043744274976428793936),(424,15705358563),(425,16242229475),(426,16242262243),(427,16443400371),(430,1099011915513651410),(437,129207314645179),(438,8255234144),(439,1094498968896454834),(440,4058752127206894788655),(444,1040455772025569454),(447,1040455773099507878),(450,752167662586880050),(451,1094477526137757862),(452,15638003880),(454,531485235478224955),(456,531485236350664763),(457,531483586210521135),(458,8966176092743230144678),(459,8670996659618042208458),(466,129206173704365),(467,517974437200117819),(474,16242098295),(483,1040455771153162409),(488,4464621008333423632416),(489,430846659170219523820350873646),(490,544971292731129894),(491,1094503917570941109),(492,544997684567400496),(495,8744301688622559010863),(497,12617998369),(498,4464621029225822289967),(500,120409141239986),(508,3837386685927263756335),(511,123314861355260900778098742),(515,100066028085276),(516,995357646566055968),(517,1103448437078818872),(518,4464580493531110973495),(525,8486340010515347980382),(526,129207784399021),(532,1067474620272427162),(536,553996086386753568),(539,103916131229862),(541,1026941125456511118),(543,927820695659610193),(545,941314451910262832),(546,508963937799503889),(547,8929061902373466005673),(548,133605831139541),(549,4058639516323945988113),(550,15705358447),(551,3350823),(552,508960089509019662),(553,7895990143215137570841),(554,120897009716031642428686390),(555,1058448728514674830),(556,4464404833902378016800),(557,941349639705297048),(558,1286289),(559,436884901674221593),(560,3285319),(561,819740898450939932),(562,1490998),(563,4464621029226963206169),(564,14698545359),(565,16241320023),(566,806210858115325990),(567,33249260347934903160397866),(569,1058448728716075162),(570,133605830910135),(571,981870488190722141),(572,1026919682966651047),(573,14698496157),(574,100616052621465),(575,103366643802269),(579,819734301381173264),(584,117657408823312),(587,810742502202146832),(594,95667712679960),(595,100065759207481),(614,117658214129692),(624,680106771759169623),(635,927841585306673206),(646,126458199982199),(650,55011880469384689495703580),(658,963872582959571002),(688,117661569572942),(697,119861129699418),(698,4243233073796210999343),(699,113811198918825),(701,4169401059855294529565),(702,8634040080387332194393),(705,73148646144761158475431998),(709,133056612221051),(737,1094495120471548102),(738,783705507583754289),(739,95667176218673),(740,508960089509019718),(741,15436726383),(742,8523422700980246069390),(743,1026937277300465809),(744,113813011112078),(745,35667112144808293027143702),(746,2398355985748245848089),(747,6420115522525302939728),(748,15436464239),(749,12215238719),(750,4501537040870480265278),(751,119859250684011),(752,4501550551669362376766),(753,4169256928723025125408),(754,126451421356128),(755,126454038577241),(756,10201464921),(757,4169256928722756567057),(758,129207784571087),(759,6604483882421463040082),(760,1058459725644292241),(761,16242229367),(762,810743601982406719),(763,126458199482487),(764,8486326530506415726742),(765,8670996655768945770638),(766,1026940026482163865),(767,508966138500882511),(768,1094495670428688586),(769,4353927049037618855995),(770,1035907085978312785),(771,127008023118031),(772,69823878775441777262977166),(773,702645111263797276),(774,1035945575932575886),(775,702623118883528763),(776,4464621025928226742289),(777,12483674175),(778,15435948139),(779,120409073860751),(780,15436791927),(781,1089970077414260850),(782,66196141802114401211973664),(783,12214788183),(784,14362787959),(785,15436529783),(786,761200153763561526),(787,120960977551503),(788,1053942376617959478),(789,1040440377856114857),(790,13825335403),(791,102266258858047),(792,4353868498943659786262),(793,8929210537655118815386),(794,118209782169742),(795,34156212980577554080808998),(796,118211527385238),(797,36574359983911165934223398),(798,4464643552723061112888),(799,544997684231733304),(800,129758144053391),(801,113259362132049),(802,1044962122311065775),(803,103914385440826),(804,15772287183),(805,10201014327),(806,113811198836890),(807,133056611442779),(808,837768498281513018),(809,103916399558752),(810,120410146979904),(811,120410416455834),(812,8486484158686758821927),(813,8523422700980582056135),(814,120409074057386),(815,96768768688283),(816,12617998506),(817,6899906535768877908119),(818,8929210537655454359706),(819,463901001410535438),(820,1040432131183337622),(821,1026941125658230984),(822,117659958714422),(823,1040450275608436886),(824,12214599737),(825,14362271840),(826,13892845725),(827,13893066912),(828,113811266068650),(829,963869287847886934),(830,117660227395642),(831,96218677297307),(832,120960977592474),(833,11745362074),(834,120409141239978),(835,133606032556210),(836,16309330098),(837,113813011087535),(838,846779546095444138),(839,12617998514),(840,102816283836559),(841,102816283885722),(842,120409073827982),(843,133055739748507),(844,299617156619161784526542594073),(845,9597206592),(846,9597206574),(847,11745312918),(848,12550791318),(849,98967590600768),(850,1062978718233223343),(851,113811198787734),(852,16241320000),(853,6715164342464264273982),(854,12214788192),(855,133055269232704),(856,1094504467595583658),(857,436896997979717657),(858,1044962120432017583),(859,1040432130981970062),(860,1040443126635159694),(861,7896143326083057901743),(862,8486340029205837258813),(863,8929061886975671803965),(864,102816082608270),(865,113257147269167),(866,113261375512640),(867,436899197539844125),(868,15369650290),(869,15704899695),(870,117659421843502),(871,14295900304),(872,544999332425170969),(873,128651115626587),(874,118208037339289),(875,102816753819802),(876,1040455773166624934),(877,36574249276421277017948207),(878,247607957051759260403119570950),(879,8043465016613079097377),(880,571996609764109536384279568406),(881,1089999766509543502),(882,12416606375),(883,1035923582007836718),(884,9664077871),(885,4169450602749730758703),(886,7600707130047299518496),(887,15772434587),(888,15772434575),(889,3579091739247462580241),(890,4464404833902042415136),(891,481939042305957930),(892,4169459615996366561327),(893,13825335343),(894,69520097465208274516697136),(895,36876591447815424003498039),(896,995348850271715360),(897,55011437747526920466456608),(898,1094503917571096746),(899,8486340027006478401592),(900,96218677321870),(901,96218408771726),(902,851216067862069280),(903,129758144454826),(904,124806650757288),(905,4169256924873861890073),(906,12214984767),(907,8929066404873380405418),(908,14765744330),(909,927820692370874383),(910,128658229387379),(911,972895730905194646),(912,1094495120404332698),(913,84672462307392),(914,1040449725315760270),(915,13960339611),(916,8412557571359201657000),(917,14698070158),(918,118211594494102),(919,99517681959056),(920,12550815914),(921,118210050842766),(922,14765744338),(923,7986897008),(924,436884901942657053),(925,436897547735916576),(926,126456253759655),(927,1035928531555958934),(928,73449991975806942420074552),(929,10738679953),(930,1094477526070509718),(931,4464621033075656753200),(932,65894057876123486882488358),(933,1094477526070542490),(934,1035945567341568064),(935,11677728831),(936,1094503917638443174),(937,599232500292460147552742465582),(938,4169401061505165950993),(939,4169401061505166336032),(940,1094495120471548054),(941,129207314784410),(942,292766414593589277),(943,553978492321464352),(944,8929210537654111912079),(945,968389930844643440),(946,1094498968359362743),(947,133056142303399),(948,8043483056850581823504),(949,127007620407462),(950,3468402267055859392541),(951,113261912383542),(952,8966135536155247419546),(953,62265435445620908900089888),(954,103366643826845),(955,1040449725517127830),(956,1094490172064940138),(957,4464643547774251966489),(958,1040450275608510671),(959,4501550550020094935102),(960,129207784661197),(961,84122707042446),(962,113811735650449),(963,1040450275608486038),(964,10738688150),(965,103366643802266),(966,1099011914909311159),(967,15839617250),(968,101716571013289),(969,7342335619424651501590),(970,4464621029224748613657),(971,69519654644284510375231550),(972,1094503914618151066),(973,995348850271780896),(974,3800425643785434161174),(975,544997684231815238),(976,129205167079578),(977,13892796566),(978,1310870),(979,133605830910133),(980,13893189830),(981,15772385499),(982,129206576603281),(983,73148055830932002139979838),(984,8412557571358731862170),(985,436899197540114461),(986,8560329705972183711912),(987,833262149740863630),(988,3579091739248066830365),(989,12550668438),(990,102816619430041),(991,4464548950739855573017),(992,133605897912431),(993,133055538471123),(994,534855082416361340200658010191),(995,1067482319605629128),(996,4464575972337149952047),(997,125908511481958),(998,8486475169637231820950),(999,824256049930616982),(1000,1094504467595583690),(1001,702640713217089569),(1002,1089973376687325334),(1003,128657491189872),(1004,981886983817895994),(1005,102816552321087),(1006,133603280773303),(1007,927841584031473721),(1008,73148055398587538497847358),(1009,8929070911221921120426),(1010,61057174051084099417128989),(1011,6715425585332478287929),(1012,1089973926376063130),(1013,1094478076094898330),(1014,86321931665553),(1015,7600761173241754034209),(1016,126455515504777),(1017,14698152081),(1018,517972787932676158),(1019,11476877462),(1020,129207382007962),(1021,2398355985197953187869),(1022,118209782309018),(1023,8043298378478862729238),(1024,851283146058317978),(1025,102816485294234),(1026,797172872199495712),(1027,133605830860978),(1028,133605830877365),(1029,129207382007995),(1030,33248928387619565297066001),(1031,120960977158287),(1032,702614874425614400),(1033,1026919682966642856),(1034,4464621029226963197977),(1035,725115278295760944),(1036,8966104026902921928857),(1037,129207448977578),(1038,129207314636970),(1039,15772377275),(1040,86321998733454),(1041,14362271856),(1042,113809990828177),(1043,120409073991837),(1044,15772025007),(1045,133605831155925),(1046,10738704526),(1047,102815746990234),(1048,103916131229846),(1049,1058472920455176334),(1050,1058449279075868826),(1051,1090000317876617386),(1052,1094503917571219669),(1053,1035927981598785678),(1054,1044962122311000233),(1055,1040428282691272873),(1056,98967590600824),(1057,8633913994994351669371),(1058,36876296263881447094837295),(1059,133056611958907),(1060,819754099772031039),(1061,8412701699742960402574),(1062,8412701704141745488026),(1063,8523413693780991590574),(1064,100066027626524),(1065,102816149790865),(1066,1053955574985613390),(1067,134704872964250),(1068,56524034363538295227605134),(1069,508963937866612783),(1070,1053944575439527979),(1071,1094498968359354550),(1072,35667554925223303646330918),(1073,1035946125889749142),(1074,1094498968963571890),(1075,1089973926376104090),(1076,4464630038624838737982),(1077,118209782341786),(1078,1040432681274695830),(1079,963872585039945786),(1080,111613048217770),(1081,83571004612695),(1082,10201276503),(1083,14362542169),(1084,1089954680358510679),(1085,15436046432),(1086,4353827965996922167366),(1087,12282232985),(1088,11745362070),(1089,508942495779250208),(1090,436899747497443360),(1091,4353895520541424107599),(1092,837748703783444496),(1093,702614872478982169),(1094,127008760987814),(1095,1035945575932321934),(1096,31133418919791602168225814),(1097,13960339627),(1098,11745362077),(1099,1058472370632253582),(1100,1058449279075877039),(1101,1099011914909573335),(1102,1094478076094898346),(1103,103366643761295),(1104,4464630029828476837910),(1105,1040432130981970075),(1106,1058470169796796582),(1107,508963937799495697),(1108,1067415241476603952),(1109,127008761110703),(1110,1040432681274720431),(1111,69823878640316744065187990),(1112,8523413693231168676009),(1113,1040449723772100783),(1114,102816485359770),(1115,133605361377451),(1116,810742502202212376),(1117,1053941280395296874),(1118,8486430115490425069607),(1119,128658296397871),(1120,102266259095598),(1121,481917598943272974),(1122,128655343706227),(1123,98967590600800),(1124,1035926881885814886),(1125,67078129041470),(1126,10738647185),(1127,15772377231),(1128,100616052613265),(1129,119858982215770),(1130,128655343706232),(1131,96218006134929),(1132,128657491189880),(1133,38219686411667204021852601482080362632),(1134,61579160985625),(1135,83570400698401),(1136,133055538217083),(1137,981886983549706264),(1138,12214788208),(1139,127005875372207),(1140,98967590600816),(1141,1035889492785487943),(1142,927825092632322126),(1143,981883686357368922),(1144,837753100084912186),(1145,7600743158844318515232),(1146,8966153572544257908890),(1147,128655343706224),(1148,1053968769125146726),(1149,8523418197380820164758),(1150,981897980947685454),(1151,133056342990967),(1152,810742502202245148),(1153,126459206115447),(1154,702640713217220636),(1155,7896044216647773003834),(1156,10738704534),(1157,118209782218897),(1158,1040456872678252694),(1159,14429905056),(1160,837753101829955608),(1161,1053944577587634200),(1162,981886983012835344),(1163,3800421136337515962385),(1164,1040455771018879144),(1165,6862837365449247154208),(1166,1058472370632253615),(1167,118210050842799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c629784190b11 0x1652490c383114d 0x231a491c599075e 0x210633d884105da) (w 0x194632884130c35 0x231e29484130b35 0x1662492c4130a65 0x249e2df857f05da)) (q (w 0x1704494c4130a6d 0x14a42e985229257 0x15ac2e98596925b 0x14da2e9c92d082e) (w 0x105c2be45258a4a 0x165a2bec86f11aa 0x24be294892d882e 0x942498c0210269))) (q (q (w 0x225c2e5493381ba 0x24de1318720926b 0x220a06cc02701b1 0x1d542454939836a) (w 0x1b9a49dc1f90a92 0x129449d84eb036a 0x24f6058848a8dcf 0x24fe28f80b30951)) (q (w 0x17e60b685f90e89 0x1872233c1b508cd 0x154350494184c6 0x28c02a88809287) (w 0x251638681da9103 0x2b426c807508f9 0xae0158782928f 0xac24481570df9)))) (q (q (q (w 0x1dfc2a246fd80aa 0x16c08f853c8f07 0x940504949809a 0x224432a86329297) (w 0x16c4a4853d0a7e 0x1514373894b009a 0x122a32ac07f0a96 0x28c058809d004a)) (q (w 0x2c6252807f0caa 0x24ea32ac7570a75 0x2c423e80a30176 0x236a058c07f09d6) (w 0x68405b80330fe2 0x1ccc17181bb121e 0xbec29e84ab00b2 0x2c605882e705da))) (q (q (w 0xe0c21c877b0949 0x1b9e05881f909f6 0x1b9c1e980bb0f79 0x130a1e9c0b103f2) (w 0x28c05b832b0fca 0x243c34e8011002a 0xbec36684a50e66 0x2c605881f907a6)) (q (w 0xdbc1e9c4270631 0xd4400d878d0d9b 0x76e3cc81db03be 0x2c40b681f500fe) (w 0x7740f687b08163 0x11fe0f7847e8dcf 0x1a8403f803110b1 0x1edc1c3477b8226))))) (q (q (q (q (w 0x7b400880d301ba 0x44c44e81df03d6 0x1dec05847b782da 0x12a40da87068163) (w 0xac48d47078016 0x147c309870700aa 0x23c2383c00b0162 0x24fa37ec00b0dfa)) (q (w 0x147c37e87071102 0x2c600580b10c26 0x66c05f815b0275 0x77c04e86e703de) (w 0x44c03f80310f16 0x13fc4a186a10b4a 0x4ee2a4853303f2 0x1952058c00b0162))) (q (q (w 0x47c29f863304be 0x76a32ac53d0a96 0x195632a81db82da 0x1bf6026807f00b6) (w 0x14fa383c01b0c39 0xbec37e47bd882a 0x17842a246fd8956 0x98c214839e8bc3)) (q (w 0x14fc2a387071016 0x152c2f08411081e 0x12ac17d86fd0bf2 0x214197853e8853) (w 0x17e42a585d90852 0x7bc11a44298dfa 0x28c05384c90bc3 0x122a214c4ab0852)))) (q (q (q (w 0x1fc23e80bb029e 0x22c034414f8a8a 0x97c32b83190bfa 0x53e0a780068caf) (w 0x1b9e373810f0f61 0x53e058814f0851 0x220c3aa81b50901 0x12bc33284b28853)) (q (w 0x12c425f8757023e 0x16c0ed8883036a 0x9421444af809a 0x2c400384af0142) (w 0x24e425c44af829e 0x12cc19784be8963 0x162419785b28973 0x12be03f84ae865f))) (q (q (w 0x2fa332c05b10ed 0x26c0128013105e 0x21425c46fd8142 0xbec33285f90dfa) (w 0x12be05885d9095e 0x2b405985e10945 0x12be0a784af0146 0x28405d80330dd9)) (q (w 0x12e6257805508fa 0x1c340ee81190b05 0x12e603f84b88b07 0x176402c81db0f5d) (w 0x15bc20885628ccb 0x17e42f985828e1b 0x53c0a685d90cca 0xbb425780b1000e)))))) (q (q (q (q (q (w 0x185c05045838972 0x199638e85a88c2f 0x12bc2c180550c2d 0x185e02c80088b07) (w 0x1a5c1ab83df0855 0x1ebc39f82e103a2 0x21430b85f9065e 0xb9c1768583000e)) (q (w 0x53c05885d90972 0x11f4257414f895e 0x53e03f814f0146 0x18cc13185750b6d) (w 0x76c2de88a10b1a 0x13402d80070afe 0x53c05884bd0dfa 0x98c36d85b6865f))) (q (q (w 0x16da1abc5bd0c66 0x11043ad83df881e 0x218c15381fd0bfa 0x1c1c0ee88270cae) (w 0x1fc42de83ed0bb2 0x16c42fc83570342 0x169437381b9000e 0x7bc18185b683fb)) (q (w 0x1a4153804b0fea 0x7f439f82e705c2 0x1f841ab81a10fe2 0x6e402a85f90b7a) (w 0x1c2ec86e7065e 0x16c41f685a50162 0x237a025c07f029e 0x152402580a3128e)))) (q (q (q (w 0x1d34318404b829e 0x105c2a388970a76 0x1d5424580250efe 0x1342ec85450a3e) (w 0x1dfa0a7c05b0012 0x7f644181b511c6 0x7f42c487b309a9 0x244c18e87f8854f)) (q (w 0x6d4251877f0f72 0x1fe447c432f9106 0x13543dc8441063a 0x10a422e82a7065e) (w 0x16c30c8877029e 0x12c05880070bb2 0x2484245414f80aa 0x238a153c5450d36))) (q (q (w 0xfb4214844105f6 0xcbc2f38342865f 0x14bc39c84d4865f 0xa9c19780b70bae) (w 0xc62153c5c7000e 0x5432182a70e02 0x26c05080250066 0x7f400342a78bb2)) (q (w 0x23f20fec0070962 0x216c145828d0f5a 0x1d542208915058e 0xcbe1c183ed029a) (w 0xa2c14b87ad1229 0xd8c3e34357858e 0x89c3cf83450736 0x10a6163821f04c2))))) (q (q (q (q (w 0x534220840110b5 0x53c05882a68803 0x25042a3414f8096 0x11f43a18480854f) (w 0x12aa257c0b50166 0x11f43a184b1927a 0x53c05184af0146 0xa343d6853a829f)) (q (w 0x1d5424583430516 0x2440c84aa895f 0x12bc17382ed05f6 0x104c29f85470a96) (w 0x147c3c18419082e 0x15405384aa895f 0x28c039809f0992 0x176425784b98022))) (q (q (w 0x8740958038895f 0x10c02080fb065a 0x15a405e8283044e 0xb24145828d0c0a) (w 0x11042fb88ff0686 0x16243d984d503fa 0x167c008800d0032 0x17640a784af0efe)) (q (w 0x23fa006c04b0162 0xc5422085f7055a 0x53c00c800d0f36 0x732006c0b10bb2) (w 0x16bc39f810702c2 0xa3430285690f5a 0x100400480590516 0x14bc00682ed0bce)))) (q (q (q (w 0x1bc00385d90efe 0x2c4025814f095e 0x2454321880c801b 0x87c21480bb11fa) (w 0xb84171809f0552 0xbec00488e300b2 0x11c419782e705da 0x44006808111c2)) (q (w 0x53c25780070bb2 0x148a006c0b10096 0x15425140398ee6 0x2b4051809f00e6) (w 0x12c257800d0166 0x360a780110162 0x1c8418c89270f35 0x16342db85bd04c6))) (q (q (w 0x1dfc20c84170826 0x12c29980b10bb2 0x16c2020c00d0b62 0x2042c640438f2e) (w 0x2c402080430832 0x106025800d0a66 0x2d426c845d0939 0x342a48041015a)) (q (w 0x105c153853e801b 0x195428f85dd0832 0x28402686350a8a 0x44c42c40418062) (w 0x12e49a844c8087 0x2f6238846711c5 0x98c12f85d311f1 0x12c22080bd0c3a))))))) (q (q (q (q (q (q (w 0x21dc02080430012 0x18d402680550c32 0x3405880310142 0x3741b186e68083) (w 0x10e08988a5073a 0x741d4803b0541 0xd409f82850ba2 0x172c08b8261073e)) (q (w 0x45c40d401d889a 0x23f201dc2630632 0x30a05ec28d06ae 0xe0c1e583c5028a) (w 0x2f61638471017a 0xa2c14687270ad1 0x81c0a2865e8187 0x30c1a184410806))) (q (q (w 0x3405887830efe 0xf72061c041002e 0x8741f381690552 0x167c1d483530e22) (w 0xe7c1d083a50aee 0xebc025865f0ba2 0x4400c844d0b96 0x20dc2c540fb802e)) (q (w 0x5c00c80850f6e 0xe843c6864e829f 0x53c1af83650b0e 0x53e00b8019010a) (w 0x202442181590dd9 0xe7a0e6c351108e 0x51406e81cd1152 0xe0c32f81430c1a)))) (q (q (q (w 0xa2410f863a839b 0x218a0fec0110032 0x211c15688650336 0xb0c1a9428386a2) (w 0x3540fe82830742 0x5c00880190286 0x30c0a780bd085a 0x2f6020800d01f6)) (q (w 0x2f400482ed0399 0x53c00b80110032 0x3402080fb0186 0x197c35e8804817b) (w 0x14bc2a2847100f6 0x3ec061814f017a 0x1060068041002e 0x2f61a183c3040d))) (q (q (w 0x30e2a3840f0a95 0x3ee28f84190a7d 0x14fa0e6c4130a45 0x2f422041fd9022) (w 0x7600e877e817b 0x10400680a30d05 0x2b405984a28507 0xa0c44084b900e6)) (q (w 0x16c2141c00d0082 0x10642c6401d803a 0x2c400e42a78a66 0xf7a00ec283001a) (w 0x5b41a985bd0086 0x16da021c11303be 0x106420b858d0076 0x3400e80430a66))))) (q (q (q (q (w 0xaa43bc401d8506 0xd4c10e80d302d2 0x15dc2e883a90756 0x172c025839f0742) (w 0x5c220844d0c2a 0x3405880190022 0xa0c2d883ed0b4a 0x5143fd403b803a)) (q (w 0x5c03d865f09b2 0x53c29984190b1a 0x34058801d0076 0x237a00ec2830a92) (w 0x34141801d1102 0x760fc85dc801b 0x742f9816d1289 0x140c0a681f90b6a))) (q (q (w 0x74281403b8b7e 0x1ce200ec54d0b7e 0x10e29b8503029a 0x15c44538369026d) (w 0x18d4250801f0066 0x5340fc83af08ba 0x140c00e86190a9a 0xec02184dd0b6a)) (q (w 0x7600685bf0a9a 0xee006841b0ef6 0x7401d886b0c31 0x14dc0ed85c0803b) (w 0x16ea01dc4190822 0x1704319840f04c6 0x12e01d859103b6 0x53425080d90a05)))) (q (q (q (w 0x137439c814502ae 0x235413183190652 0xec2c8804b0a6e 0x7400685bf0a9a) (w 0x14dc3cc85c08077 0x164446c84190822 0x103c06085ba8097 0x2c612f87210b82)) (q (w 0x16ec156840f0b81 0x15c4204880b062e 0x24aa058c04b0162 0x12c05888d5126e) (w 0x342df801d0076 0xee211839e803b 0x1ce2025c07f0039 0x1374021813f028a))) (q (q (w 0x5c008854d00e6 0x12c2df801d0a6e 0x1174250401d801a 0x7405680b509ba) (w 0x11f2006c00d0a9a 0xaec3e6401d816e 0x10e43182b3042a 0x18ca025c0330c69)) (q (w 0x18ca058c6850036 0x8fc034414f84c6 0x79c0e540698476 0x8ee3a6853a8397) (w 0x8fe2d9840f0b5d 0x1832141c05b0085 0x1202159c0190022 0x122a15dc0b50166)))))) (q (q (q (q (q (w 0xb0e3e984c90156 0x2c605887fd0d09 0x18d2164c16d0c55 0x2043d143158106) (w 0xcbe08981de865b 0xd4e37886ef0c69 0x1a021abc0850c65 0x203c05043698102)) (q (w 0x7ca1e1c05b0102 0x21418c43c583c2 0x1a4212cc2590797 0xf7e399816d00fe) (w 0xd5a184c3c70611 0x1f242d843c784be 0x2bc25e43e78a32 0x1740504403893a))) (q (q (w 0x106e05188828813 0x20ea1f3c3e709fd 0x169410e44298226 0x1206131860088cf) (w 0x141a257c6f10139 0xec42db44b98c96 0x41c09a45698c5a 0x15fe0c686aa8aeb)) (q (w 0x159429d80b5091d 0x162605a849a8b07 0x11022e3c18d0ed9 0x2422220c18d080e) (w 0x175e05185d380ae 0x12ea2fbc6df0a7d 0xcfa300c5470166 0x2dc2e9433f831a)))) (q (q (q (w 0x16262c485968ba7 0x1252302c18d0de5 0x2be15d84b5015e 0xaee05b807308f9) (w 0x232a0bbc18d02ed 0x15a42b5461587f6 0xc441045698c5a 0x16c41fd85188ad7)) (q (w 0xd060c683408c2f 0x26230cc3ed0b61 0xa342c6462d804a 0xd843da46338ac6) (w 0x165a31dc35f0196 0x15ec35646018c02 0x23ca327c8e5080e 0x18642df4655831a))) (q (q (w 0xe360c6838c8c33 0x320aac1e702a9 0x240c2d6400d831a 0x14fc05684ce8caf) (w 0x2bc25885408d03 0x1a463f7853a8963 0x178a307c60f0a91 0x1d436a45e383f2)) (q (w 0x4d608181348d2f 0x80c0a281e10d19 0x1aae05685968d1b 0x1af626b80ad0a8d) (w 0x1592346c68d040d 0x2b42cc46918d22 0x105425946d589b2 0x18a428744b38976))))) (q (q (q (q (w 0xfc41fb85c08c53 0x146c1f5851c8db7 0x63416746df8db6 0xd0e0c68342859f) (w 0xcf2186c18d0619 0x63416a433d831a 0xb5e0c682d685ab 0xc3a169c18d05a5)) (q (w 0x634168430f831a 0x9f60c6827c85a3 0x9ea13fc18d04fd 0x63413c427b831a) (w 0x1bb60c6875484f3 0x1f12002c18d0009 0x63412746f3831a 0xe9e0c683a6849f))) (q (q (w 0x1842003c18d000d 0x6341c84611831a 0x1bf60c688c08723 0x1dfa1c9c18d0725) (w 0x6342ee4701831a 0x1060c680408bbb 0x100205ec18d0179 0x6343014401831a)) (q (w 0x6360c6861c8c07 0xb5230ec13f000d 0x87c16a4707809e 0xae01580068e3b) (w 0x81a399c0570f49 0xcac2cd47398872 0x1d56126827c8e9b 0x178c0a288e7000d)))) (q (q (q (w 0x5342a54757840a 0x1db6199856e8eb7 0x111a3b9c28b0681 0x22cc1da444781f2) (w 0x1de636d851b0be6 0x1dfe36d805b0a35 0x56424f80b5040d 0x68c07c81790c36)) (q (w 0x5143bc81a50efe 0x152c2cd8439027a 0x146c2f980e3076a 0xd5448c47798db6) (w 0x44c08b8251088e 0x146c2f980e30ef2 0x16c1da47798db6 0x16023bfc6db0a36))) (q (q (w 0xbd4108478388d6 0x10041a1421185f6 0xbd621684350872 0x166c24f82970b82) (w 0x152c3bc85010b7a 0x12fc0da87388f2f 0x1e1c1aa82810bfa 0xa342b78243045a)) (q (w 0x17041a183b50516 0x1dfc2a5859b0b52 0x1de428085bd0eb6 0xa343c3856e8503) (w 0x10d421c8401076a 0x14042a5859b085a 0xb9c2de877f0ef2 0x99c00244018502)))))))) (q (q (q (q (q (q (q (w 0x12fc17c82110dd6 0x115423087a50176 0x10d42ae85a70596 0x1e5c1b3877f0a96) (w 0xa043bc85010802 0x1b6c2de859b051a 0x2ec3c4847c800b 0x146c002858110f2)) (q (w 0xa043cb877f0db6 0x15bc3c38782800b 0x1dfc14082e7000a 0x1fb424f40058be6) (w 0x2b405a84bf09b6 0x152c3bf80050166 0xecc46540058b36 0x99e00288ca8423))) (q (q (w 0x127a140c26308f5 0x2b405a84db08ba 0xec446542f98a96 0x115603f87a08803) (w 0x232a17cc2f90b35 0x1e1425f446183f2 0xccc28d81b50ade 0xbe400283d1017a)) (q (w 0x1fc47045a783f2 0x12fc05d809d0fe6 0x140401682f91272 0x170417c85a70eda) (w 0x2ec39945a78a02 0xbec2c084bf0dd7 0x169e2e085a705da 0x1532399c3b308c1)))) (q (q (q (w 0x154255873985e2 0xcd402d853d0eb7 0x1e642a5814f0a7e 0x13402d853d00fe) (w 0x1db621c82d2866b 0x9fa3bcc2f105a9 0x1de42a6477f8522 0xf861f086d08f07)) (q (w 0x34a368c1151075 0x5ac084c7090212 0x147c089854303be 0x1c542ed88670016) (w 0x2c28f87db0122 0x42608981088f0b 0x76c315821f0f05 0x13416584390bea))) (q (q (w 0x44c0b680550956 0x1fc3f5874b024a 0x76e3c2800b0a3e 0xa8c39c804d0ed9) (w 0x1fac0ed818902ba 0x12ac005851f00fe 0x1e120edc78500aa 0xd5c3ff462b8eb6)) (q (w 0x147c02682cb0c56 0x18ae0ed854b0016 0x1ce40ed84e10a95 0x13863c280550956) (w 0x66c1bf823b0f05 0x138429f825f03be 0x76c1aa862b0036 0x1fc02682cb0872))))) (q (q (q (q (w 0x1e1419a80550956 0xcca0edc00b0a3e 0x4942fa433585de 0x1fac07180e11062) (w 0x1d82270c7450e96 0x20c05084e10596 0x1386005851f03b6 0xb2c315c0830ec1)) (q (w 0x147c04181db0142 0x4e439f47398016 0x1ce40b687450e96 0x147c04180a109c2) (w 0x28438a81db0016 0x2c28f853f0106 0xa442a4413983b6 0x2c3dd851e89c3))) (q (q (w 0xb2c2a0834d0e73 0x138409c830503b6 0x13860ed8738869b 0x150443986c70991) (w 0x4e405180bb0172 0xd34245413989c2 0x1fc39141398272 0x76c005851f0272)) (q (w 0xfc15041398a9a 0xa8648787da83b7 0x150c3c5817b0211 0x147c15080950122) (w 0x14f402d85db0016 0x38400640918272 0x150c0d080930dce 0x4e429e82a10376)))) (q (q (q (w 0x2442a0800b0a3e 0x24438a80a0812b 0x2c28f807f012a 0x7d419785da8123) (w 0x147c09c853d0122 0x2c28f807f0016 0x46c01a888e8123 0x4e60f681dc812b)) (q (w 0xa86255804f0a0d 0x722197c4a70971 0x191400341c983ce 0x129e03f86e6869b) (w 0x232a25cc5db000d 0x14ea270c00b0826 0x188446545db8fbe 0x193e32788d28d8f))) (q (q (w 0xd0238ac0130811 0xc8c1864723852e 0x1ce61dc88ca861b 0x11ba3a2c02d050d) (w 0x104429f446f877a 0xab40b8475b8a96 0x171e19185c68ec3 0x23a23c1c86d0019)) (q (w 0x232a3c2c1eb03da 0x9c0af4789889a 0x19fa3cbc2510286 0x6b428f467f8336) (w 0xfbc465479b8a6e 0x152c1e885c08f43 0x16c33947a58a36 0x46418847ad8d5a)))))) (q (q (q (q (q (w 0xfdc0bb431188aa 0x1c1e17887068f5f 0xe823d8c211000d 0xe5a3dcc261022e) (w 0xbb4199439784ba 0x6c194807c8f77 0x7bc18181dd0b16 0xa04423407d80f2)) (q (w 0xcca03ec07d11c2 0x104447747c58166 0x3c422b47c78c36 0x1c5a3e4c115027e) (w 0x4542d480c7094e 0x162c01887c88e2f 0x1c5c3e347cd91c2 0x198238bc58b11c2))) (q (q (w 0x4543e6871703d6 0x1c8a38bc58b11c2 0x169c2cd47cd8646 0x46447045a78e2e) (w 0x169c24f47178b16 0x169e2de859b052e 0xd0212dc1ef04b5 0x136c19180ad0b4e)) (q (w 0x163c470871704b6 0x133a2c7c75b0b36 0x20d212dc0a904b6 0x92c35284230022) (w 0x1634470858b08a2 0x7c2c784110b0a 0x169c01a870c8b4f 0x7ac0f687c68b4f)))) (q (q (q (w 0x19fc3c146a591c2 0x58437283d50a1e 0x354352883503b2 0x4542d387c908ae) (w 0x1614470858b0eb6 0x143e2c784110b22 0x124c0f0825b0661 0x238403f802503ba)) (q (w 0x143c003858f0822 0x238408c875b0866 0x17dc2c2425b8b16 0x169e0f787748927) (w 0x8122fbc14d0b19 0x1d6c2fb81e10926 0x1044219850f000e 0x11542c544118b1e))) (q (q (w 0x154188449391c2 0x124c0e884110142 0x746470825b0b16 0x74412dc1190cc1) (w 0xdc20e8c8e10b16 0x22ac00643718706 0x124e17383328823 0x232a287c1d11195)) (q (w 0x11ac465458f8bb2 0x19860fc80908bef 0x1984229467f9196 0x1b02229c4a50e9e) (w 0x44c10946a58066 0x1b96229811e8427 0x190e321843f0b31 0xd52386c3b30b31))))) (q (q (q (q (w 0x1b6636c872504c2 0x177238bc1150739 0x10642c2475b87da 0x1e0e44185b68eeb) (w 0x1f1e07986d701a5 0x2423e9c0e306fd 0x1fc27447db83ee 0x1543d147df8016)) (q (w 0x13cc372874e8fc3 0x2c27483cd078e 0x139c02d84f1009a 0x1d3c22986308dcb) (w 0x6c21c8289043e 0x13c437285010e96 0x13a4026805b0066 0x1f843d184e70016))) (q (q (w 0x1f6c27384ef0fbe 0x1192274c66109cf 0x45c35b44ef8fb6 0x1b9601b805b123a) (w 0x1fc08986630d49 0x1a2a352c4e909de 0x14d23a7c4390f26 0x66c1a8836f023e)) (q (w 0x97c0a186b70a4e 0x24483874f0036 0x15437286a50a52 0x13bc005804d00b6) (w 0x1dca08fc4e9006e 0x20403987270fb2 0x28c353800b0a52 0x47c3508037013e)))) (q (q (q (w 0x1adc159411f89d2 0x1a8427442b3802e 0x149e005811f0a46 0x1a7400586c10a45) (w 0x198c08f84e9025e 0x148c293807f0226 0x2c27484ef023e 0x34a274c8cb023f)) (q (w 0x9ac14344ef9266 0x7843df426b8512 0x1a7617683428a4f 0x1cc2352c28b0012) (w 0x4c04e46a782da 0x1c0a682050146 0x78435381d30226 0x1a3c29d856d023e))) (q (q (w 0xa8c16846c182da 0x2443a841f02ba 0x13423a83510e4a 0xdec11944758fba) (w 0x6e402c87110712 0xa242e8821f08ea 0x49408c80130036 0x1cc43ee8437070e)) (q (w 0xb743b2423382da 0x10de144860d06a2 0xf6c3b8836501a5 0x10dc070837708eb) (w 0x494009801b0512 0x8cc03f874b0f32 0x1a1a119c7dd02da 0x4943e384378e22))))))) (q (q (q (q (q (q (w 0x604079816d0e96 0x107e20f83da8c1b 0x41439e468782da 0xa2434383770e22) (w 0x60430680190022 0x8cc0d1819f01e6 0x1b04082c16d0fba 0x68c30687ea8467)) (q (w 0x12ea306c16d033e 0x1a1e05180a508fa 0x1e1c371807f0de5 0xbb425f800900b2) (w 0x10bc21882e705f6 0xdb2218c84705f2 0xf1c121823f001a 0xdb62c5884706aa))) (q (q (w 0x16f4006828d0861 0x166c1b686e30b82 0x35c446823e86db 0x5c41ea80c901aa) (w 0x1e9211fc35502c2 0xdb617c85bd06da 0xbe42de831d0e99 0xc6400a81428863)) (q (w 0x3742bb86e30862 0x199443381130dce 0xdb4003858b010a 0x16da1b6c8470866) (w 0x10cc2cb800d0eae 0x7bc26b868703c2 0x162c042836d081e 0x2132218c8470186)))) (q (q (q (w 0x1aac1014665842a 0x78421985bb035a 0x211c0f784d70186 0xdb420784310a2e) (w 0x1a1e21984588863 0x162c342801b0795 0x1042355c431108e 0x44c3f146c186aa)) (q (w 0xd542088431108e 0x10461b6840f0b2e 0x211c058c0830161 0x145a371c58b0862) (w 0x104400386e307a2 0x1aac19484d7015a 0x16dc061858b0866 0xdb420785970b76))) (q (q (w 0x10c41f188468823 0x211c11f868e8b17 0x103c28b85bb0862 0x1bd428b423f86da) (w 0x30c1b6840f0b76 0x514179436d8866 0x10cc11f800706da 0x162c0618431108e)) (q (w 0x30c0b3868e8187 0x30e21888470822 0x107a11fc1eb0fba 0x175425d42f386a2) (w 0xdb621981a50372 0xdb41c380e105e5 0x7bc2a388bb09ae 0x78411f80c303da))))) (q (q (q (q (w 0x1b9a11fc0c30fba 0x30c3ee81d306be 0xe1c070847501c2 0x30c3ee812503a6) (w 0x1f7431a86cc85e7 0x6c179835107b6 0x30c3ee81d30026 0x30a179c0c30d4e)) (q (w 0xd8c093436d8d4e 0x103e21b80d2824f 0x133c25985d50a7d 0x6342a044118866) (w 0x27405188770406 0x16c009801b0822 0x8fc20a843303de 0x6e40e981e1034a))) (q (q (w 0x1f740c08125081e 0x49617980c306da 0x30c092807f0c19 0x147c20b8546824b) (w 0x14a40598938847f 0x180449c42f38a66 0x1c17984170b6e 0x244c11f843301c6)) (q (w 0x67446a819f00aa 0xf841ed419d824a 0x23540da819d06a2 0x16c02a80091226) (w 0x494061823f033e 0x105c0518782833b 0x1c04082f30136 0x6fc403835101c6)))) (q (q (q (w 0x8fc219819901e6 0x69409280c3058e 0x1d020ccc05f033a 0x10b40dfc2d30546) (w 0x16c004819d034a 0x66606181990346 0x54012847b017d 0xb1c04080a10136)) (q (w 0x15f40cc42f3824a 0x17c179804d00b6 0x24b42924199824a 0x30c0be800905da) (w 0xd42179c055058e 0xdb643282ad11f6 0x30c1ee808110ad 0xa721f0c125058e))) (q (q (w 0x102c1ed429d86ea 0x18c032829d06eb 0x26c3d180970472 0x1540d181a50102) (w 0x18c1a8837480c7 0xf8415182cf043e 0x33c179836d0012 0x1540db81a31086)) (q (w 0x10b40cc89130372 0x69409280c3058e 0x18e09288d5033a 0x1cd2032c42d05a5) (w 0xd7c1a8822b064a 0x25e43282ad0b86 0x4961ee82e70815 0x66624484170935)))))) (q (q (q (q (q (w 0xb1c11f80b50fe6 0x135a0cec0a3125e 0x1a4a0dbc4c7082e 0x8e60ce80a30106) (w 0xa7634084150d79 0xa72169c6d30b09 0x8e40ce82d30b4e 0x8e62738006833b)) (q (w 0x1dfa179c1ff08dd 0x20c0a7436d8762 0xdd60fc8636829f 0x47a1f0c21b0cc9) (w 0xc0408f440b8f3a 0x103e00585748603 0xaca208c3f505a9 0x1fc08442b38022))) (q (q (w 0x107e0fc87028213 0x4221bac3b306e9 0x2442bf41098062 0x10de3de85468863) (w 0x236417881af037d 0x18a402780c3085a 0x77a0dfc4b300c6 0x18c0df80830e2a)) (q (w 0xbb40c641bf8596 0x2ec20f854d0a82 0x1c009801b013a 0x6fc0ce80630866) (w 0x20c0ef83e903c2 0x11be04181df0226 0x10dc04e80bb083d 0x6740f081d30026)))) (q (q (q (w 0x10cc003806308de 0x54634781bf02a2 0x1cc20dfc4150b5d 0x137c36e415182a2) (w 0x105c27186dc83a7 0xac0cc41d383a6 0xae21981530292 0x2dc23d80150131)) (q (w 0xb1c0f481b700f6 0x168420b852a80f7 0x19617680648133 0x5262ac84170a41) (w 0x81c08e802b03a5 0x52404c84330406 0xac03d82028057 0x13c02880531226))) (q (q (w 0x10cc1518065009a 0x10b41768741035a 0x23540d6819d0186 0x24bc0318151007a) (w 0xae0a8823f02a2 0x14e0f681eb0e21 0x1cd418e833f0b39 0x19617388d9033a)) (q (w 0x30c01580970011 0x80c11282c680f7 0x96204bc19d0866 0x1ec17f85fd064a) (w 0xcbc0d6803d0c52 0x18c01580090d12 0x49403d403d8186 0xac004842d055a))))) (q (q (q (q (w 0x25a04cc03d0186 0x133a01ec099007a 0x10da04bc4d7082a 0x4761f48099807a) (w 0x474092c4270e69 0xac00482ad07ba 0xf411f80990186 0xab4032807a807b)) (q (w 0x2364061802b0012 0x1c4268402b807a 0x18c0b682c6807b 0x196010849c80c7) (w 0x14a203dc3810889 0x6d429b4099927e 0x3f441f411d8952 0x3c43e74151907a))) (q (q (w 0x54e3cd850481e3 0x14642a481ad0b7d 0x9f4228843e8333 0x161c20a85a2833b) (w 0x23640f0868683a7 0x35c0df865883d3 0x7bc1f182c6837f 0x1f5a112c2c7053a)) (q (w 0x18a421b81ad1106 0xb4c11288d902da 0x9660e882c70056 0x10dc0d681130d19) (w 0x89446c816d0c52 0x744163802b05a6 0x9662198259000e 0x9f63eb83d111b1)))) (q (q (q (w 0xac0b681bf0c51 0xc6a0dfc2c703a2 0xe8214ec3190562 0x20b2093c39b024e) (w 0x232a158c2770d36 0x1b6c14d42d38122 0x20ec38280d50a96 0x6400b834b0a3e)) (q (w 0x274372850700fe 0xa6e01b809f009a 0x2ac26480a30561 0x1512055c5410916) (w 0x15b2158c549075e 0x104c28d438191d6 0x33c32843e38a0a 0x14b220ac0d10196))) (q (q (w 0x125220fc5870832 0xb0c26885410152 0x1524146853a8153 0x10ce14685328587) (w 0x9e4132820b049d 0x15b419c85b0849f 0x14dc20c859084cb 0x10fe08b879684f3)) (q (w 0x14c2222c3af0b3d 0xf52228c533075a 0x60c033446f837e 0x11ac287406780d6) (w 0x11ae0da84c88307 0x128223ac0ad0b39 0x1282254c59d016a 0x128a25dc4dd0172))))))))) (q (q (q (q (q (q (q (q (w 0xd1c062446b88d6 0x3160d381a9028e 0x13a2028c05102c5 0x5ac015414784ee) (w 0x8dc0d841638186 0xaa417e82e0834f 0x12d405684aa8353 0x29426841b18946)) (q (w 0xf2c21280b0846f 0x18d400a805b0c1a 0x10c07086e685c3 0x18342a187a305c2) (w 0x21a42a642fd80b6 0x2442a3854b0a7e 0x6e405f43478d36 0x150c32381ed0e52))) (q (q (w 0x941a386850382 0x18d417e81a30342 0x70602d860d0136 0x4440ee812d0c81) (w 0x1502088c5430e52 0x153425585490c22 0x6840d181110372 0x18d402d80250916)) (q (w 0xe7c09688ae8223 0x1a6c13b80150086 0x1fdc0ef81dd032a 0x44402d860d0a86) (w 0x702088c2e10c6a 0x44631a81110026 0x4b621b80150c4d 0x122c05486050d35)))) (q (q (q (w 0xc742a08329004a 0x1bc2096c437025a 0xef41b94195869e 0x98434541c181ae) (w 0x87217ec22d05c3 0x1532122c839048a 0x1a7429e43478d3a 0xef617682ce86e7)) (q (w 0x7421e5c12f0b1d 0x24e425a406380c6 0x32c067884289bf 0x139e3ba852889c7) (w 0x145e0e8878d083d 0x30c0e884251015 0x744061836b020a 0x342734105820a))) (q (q (w 0x14ae06a837486d7 0x97c19280330ba1 0xe6c421457586d2 0xd7c06580cf06c6) (w 0x41412f857501a2 0x53422185ec8aeb 0xe6c00383a3054e 0x10bc13b811f0f72)) (q (w 0x18c130810501f6 0xd3c1b544438aea 0x15d403181d10886 0xd42144063820a) (w 0xdae26688ca820b 0x28c059847d0361 0x5140a6861c8853 0x15d61d786148887))))) (q (q (q (q (w 0x11ac23180a305ed 0x110c26e8201040a 0x1cba100c1130022 0x32425344438192) (w 0x214426384c30212 0x118e269800b0cc2 0x59c0b581d10881 0x7ac0ee868f010a)) (q (w 0x543e4416788c6 0x50a0b5c113073e 0x5426281eb870a 0x25c061831902da) (w 0x44c0ef816109ba 0x11043db86c0870b 0x1094480816b070a 0x8040ee81ed0846))) (q (q (w 0x1344269811302ce 0xc435b416788c6 0x118c2688441001a 0xeac23c416b8762) (w 0x233c1cf8143027e 0x10640db84cf04c6 0x59c26384d302d6 0x71c456413f8762)) (q (w 0x2404220829f001a 0x40c08b810b036e 0x131c23184d1027e 0x133209fc3b102ce) (w 0x1bdc46584cf0e42 0x34455834506aa 0x45c26b81b70882 0x134408180170036)))) (q (q (q (w 0x71e1d8816708c6 0x98c382800d01d1 0x6dc26d84cf087e 0x71c0b584130832) (w 0x131c09f80c9019a 0x3a626883b102ce 0x1c141d183d909a9 0x136c2678263073e)) (q (w 0x131c0db84130832 0x1d1c26a413f89ba 0x21c20b3c14d09ba 0x5ae35887050846) (w 0x59c0b5881d03a1 0x30c0b6851482cf 0xec409f81670056 0x1c0a684d1051a))) (q (q (w 0x1cca0b3c46301d2 0x234425141c785ea 0x80605180b30152 0x134426e8441038e) (w 0x5c21485e2838f 0x3a400381c702ce 0xec4268828d08c6 0x3a4003814d0a2a)) (q (w 0x180c26340e988c6 0x2a43f98235099e 0xec426e83d10146 0x131433080e903c2) (w 0x8042684167880e 0x80617a8460838f 0x8417b80bb0905 0xb8c10f827f003e)))))) (q (q (q (q (q (w 0xbb4305800900b2 0x71c19984dd05ce 0x59e1d8816709a2 0x59e0b3828d09a1) (w 0x7740b0801103d5 0x4626e81130d1e 0x4fe0db8117027d 0x13140f080111196)) (q (w 0x59c261840710a2 0x232a008c3b101d2 0x120c42980d9036e 0x101c008814502ae) (w 0x59c26183b110a2 0x11ac02c886c8023 0x13742668207034a 0x44c451878a80b3))) (q (q (w 0x51402c88cb027e 0x71c00680e304a2 0x7841d8846309a2 0x440b384c301d2) (w 0x98404b40118992 0x108c12d405984be 0x10642638119073e 0x132c02c84cf012e)) (q (w 0x20442540978022 0x132c02c84d3119e 0x75a074c0970022 0x21418c884b084a) (w 0x16404b80e9036e 0x16600884cb09a6 0x1c05489050401 0x47c26e80350052)))) (q (q (q (w 0x134402c80110996 0xddc3dc40298992 0x130c26b84d50252 0x132c1d983ad075e) (w 0x1c0426a40978022 0x25c02c811f09ba 0x3a600884cb0512 0x25c074872506d5)) (q (w 0x44265811f0512 0xecc003409780b2 0x47c04b80350052 0x13a2014c0110996) (w 0x98426b83ad00b2 0x4600884cb0052 0x4420386350999 0x13640148019002a))) (q (q (w 0xdec07f888c8023 0x91c08083888053 0x25e1c1840c80b3 0xc7402b86550d59) (w 0x274051825f062e 0xab4040831b002a 0x241fb800502fa 0x18b2074c18b07fa)) (q (w 0xb7442f40ff80e6 0x654002410186f2 0x4a60c5862307ee 0x4fe1a786ef0141) (w 0x5142a6832f102d 0x40437782690d06 0xfc421c813f00ae 0x14311834f0252))))) (q (q (q (q (w 0x62c1fe800907ee 0x1408c816a8253 0x4a40c5862307ee 0x42408988008253) (w 0x29c327413f8f16 0x59e2b884070d5a 0x195411687730e89 0x240438323017e)) (q (w 0x3a4469862307fa 0x21e0c586ad0146 0xcbc04385eb0975 0x62c05185bf0872) (w 0x15c2043c3f10a9a 0x2dc2e684070af6 0x188c1fe800900ae 0x16fc07488d30b5a))) (q (q (w 0x62c35680a307e2 0x1c940b34087810e 0x15c03984c10032 0x24043809d013e) (w 0x62c074862307fa 0xa443aa408787e2 0x9404341678942 0xcc2b885bf02ce)) (q (w 0x4a42dd8087003e 0xfc421a80e911a6 0x9ac10e40e98316 0x59e18e833c8253) (w 0x18220cac18b0c45 0x3fa0e3c35f0066 0x1f2c09440ff8172 0x4a63be82a9045a)))) (q (q (q (w 0x14040b681f50445 0x22ca0ebc6610c26 0x9dc071837f0376 0xd2c1aa41eb823e) (w 0xd540f541f5879a 0x140447a81d683d7 0x75e30986610972 0x47c13b828309e1)) (q (w 0x75c1e686610972 0x96e08b883a848f 0x144425a83270b39 0x9fe102854a84d7) (w 0x77c33081130a01 0x1402141c00b0a6a 0x2c29a86610f16 0xa0c0058535039e))) (q (q (w 0x170418084be8523 0xc4050804d00aa 0x16041a581eb0b66 0x140428d891f01ba) (w 0x152c330861b03ee 0xa440ee817b03da 0x7de141800b0a6a 0x7dc005807f0a69)) (q (w 0x16e2133c26703ef 0x7dc00280c30e72 0xa4610885bc8507 0x16f217ac0631195) (w 0x152c17c85011106 0xc040da85c08603 0xa420dac54b097e 0x2ec3f9429183a2))))))) (q (q (q (q (q (q (w 0xcc424f41b5836a 0x1ccc2de4301836a 0x152c002850103a2 0xbe428081f70602) (w 0x4840d343018a96 0x1bb437c885b0572 0xa5c1d9814b0e46 0x52e03e86be8243)) (q (w 0x15741c581210b79 0x127c18082f90b36 0xa0c280854b036a 0x1428082910a02) (w 0xbf42c0412183ee 0xbe41a1812105da 0x16cc2e083b10ade 0x5d20d3c5bd075e))) (q (q (w 0x8742c082b705da 0x17c41438229045a 0xa4c1e0849f005e 0x69c1458297052a) (w 0x15bc00285a90aba 0xebc2d985c10762 0x166c017c1210b7a 0x69e042883482eb)) (q (w 0x152c0f081d10296 0x7dc00288cb0242 0x2dc44a414b82ea 0x7dc0a5820482eb) (w 0xeb40bb414b8a96 0x52c06185b9036b 0x160a285bd000a 0x21b20a5c1790cd1)))) (q (q (q (w 0x239c006417980aa 0xa0e071800c8453 0x5540d682290a35 0x136c2e082f90242) (w 0x152c133853500fa 0x5c407180c082ab 0x197c09e847302f6 0x7440aa8899022a)) (q (w 0x30609082670186 0x51417c81f704fd 0x4840d381e10182 0x48613381d10186) (w 0x14d406082f90009 0x1d9c1d040058242 0xeb42de40c18d16 0xbc00241218b72))) (q (q (w 0x162cd80050242 0x115a017c07f0221 0x57a088c0e30062 0x1e44071813d074a) (w 0x1adc00a8027115a 0x33421f4121822e 0x484071844702e6 0x13ac47384eb0222)) (q (w 0x1a8c09586b08223 0x5a447380fd1026 0x48407185430ea2 0x2232088c4eb0222) (w 0x4441aa80e30612 0x7543c5412189d6 0x4862758121039e 0xd5409080291159))))) (q (q (q (q (w 0x48627580e30222 0x4441aa81511119 0x48627580e30242 0x13aa01ac03509d5) (w 0x1ec2a4412b91ce 0x87c1b6407b8916 0x51403d86b5027b 0xd429d854909d6)) (q (w 0xd1a01ac12b0916 0x122c2a082970156 0x4f429d822d0a7a 0x15240af80fd0d6a) (w 0x50435b81230916 0xd627580e3006a 0x147c2a381b50a91 0x7c35b8113047e))) (q (q (w 0x1ee08884eb006a 0x151c04880eb0a91 0x14f41f7807a8157 0x16c078407b8a9a) (w 0x57c071801f0282 0x1adc0a0812300f6 0x13ac0718035003e 0x14fc37b853a806b)) (q (w 0x40c00d88b70e4a 0x4442a380270d6e 0x22b40718029068a 0x56c351812102d2) (w 0x9e01a84eb02b2 0x153401387a10a79 0x1a8c1d681690056 0x2440ac815b0a92)))) (q (q (q (w 0x484088854709d6 0x9e27588e7006a 0x1322014c3ef0cfd 0x9c158403580e2) (w 0xfdc465407b8766 0x3c61d6839081d7 0x642088c05b0de5 0x17407f41218c96)) (q (w 0x2bc22e81b081ff 0x15942e28930815f 0x48e00384950b32 0x165424a89170ac9) (w 0x9aa095c64309ea 0x13c28c413d8356 0x1da419f4155897a 0x8413241598dda))) (q (q (w 0xe720adc277093a 0x56c2b64135826a 0x5c605784aa82b7 0x12032c0650ad9) (w 0xab400241738d62 0x5a60b4800482f7 0x120d3c3db0009 0xd3c00241b187ba)) (q (w 0x73e1e68354836b 0x120eac2550009 0xaac00241f78552 0x9561e682b48453) (w 0x1aba0b6c16d0009 0xf343544265879a 0x9ae390800484cf 0x1213fc7990009)))))) (q (q (q (q (q (w 0x1f4400242918892 0xa5641580048527 0x1f520bfc17f0009 0xf3443342a9879a) (w 0x8be11780048557 0x12156c89b0009 0xe1c00242b58f1a 0x5760ae8004856f)) (q (w 0x1215cc85f0009 0x1d6400242f9916e 0x9b613680048603 0x12184c7a70009) (w 0x2024002431787ae 0xc9e1b780048633 0x12198c7050009 0xf343a941e583ca))) (q (q (w 0xd163e08004867b 0x17ca1a7c3cd0769 0xf341214355879a 0x2361e6808c8487) (w 0x121aec35d0009 0xf34315417d82fa 0xdb61e688c686d7 0x2c2021c3cd0085)) (q (w 0xf7c00240b1879a 0xd5e1e6835686df 0x1b7a1c2c3cd078d 0x1f740024387879a) (w 0x53e1e6814e8723 0x121d0c74b0009 0xf3418843a38ea2 0xe961e685f68623)))) (q (q (q (w 0x12119c2330009 0xf343f443b58c1a 0xf1e1e687c28783 0x30a0e8c3cd03a1) (w 0xf3436c40c3879a 0xf66344800487af 0x1214ec3cd0539 0x120400242c98592)) (q (w 0xf761e683e287b7 0x60a03ec3cd00f9 0x17e40024183879a 0xf8e1e6841487bf) (w 0x120b5c16b0009 0xf340f54245848a 0x406080800483d7 0x12094c1290009))) (q (q (w 0x88c00241a98352 0x101e1e6850e8447 0x12060c3cd0181 0x121c2454005872a) (w 0xf363078532872b 0x94c23384450439 0x49e22685cb024e 0x194c35187bf1171)) (q (w 0x1c2409f85ad0fb6 0x200c0f081ed08ca 0x21ac018811303ba 0x94e350805700fe) (w 0x1a7a12dc03104b5 0x6c33c441580e6 0x232a211c0370e4a 0xee40034425870e))))) (q (q (q (q (w 0xc2c26e43b9887a 0x2ba214c5370b3a 0xccc29140af8166 0xf741c38176887f) (w 0x11d426e43dd8a0a 0x12a42a644418a9a 0x139c05a8914888b 0x2b4294444781f6)) (q (w 0x19e2224c51f098e 0x1c40e4410b8216 0xd601a853e80e3 0xde201ec03d0b09) (w 0x2cc11b43798cb6 0x8dc4458540846f 0x20a4072423782e2 0x2b426a40e58192))) (q (q (w 0xb4a22bc5950a8a 0x101a169c4eb077e 0xbc1d0835704ca 0x99603f83bf0122) (w 0x541e083310259 0x3a4169412d8026 0x994283807f025a 0xc427580150026)) (q (w 0x199c2a2412d8d36 0x1ba41328507025a 0x13ac01280150026 0x4b600f80310d36) (w 0x996040826304d5 0xb4e29184010a65 0x1362155c07f0555 0x8e2198c5330616)))) (q (q (q (w 0x140c17884f50f8a 0x13fc27884eb0473 0xf060038061094a 0x22bc02a82390949) (w 0x13e427884ff0782 0x8e625c800709d6 0x7d607181f51155 0x7160e2803706fd)) (q (w 0x7d611c81f50555 0x12dc05783350b49 0x19ec2c9811f1286 0x33c005852d123e) (w 0x21242fa80cb01a2 0x33c06880cb0d46 0xaae22e84968473 0x145a19ac6450b3d))) (q (q (w 0xe6a1bfc36506be 0xe6e1b1835f04ba 0x16b442087e70c7d 0xab415a822f1192) (w 0x1a8c1b08365042e 0xd7c06780d10196 0x53e2d2814f0736 0x53409a801f0629)) (q (w 0xd8c1af8717000e 0x34406586a30472 0x4d61cd8567019e 0x23241ce810305e5) (w 0x53c09a85130c76 0xd7c38b8007029a 0x34406586a306c6 0x4d62d28239019e)))))))) (q (q (q (q (q (q (q (w 0x159c11788871191 0x2104151816f00c6 0xab41ec86c90cf6 0x85c1af813507c6) (w 0x344065836106ca 0x16b209ac42d019e 0x1c46480d707aa 0x1c5c289863b02c2)) (q (w 0x74420f837f07b2 0x1a8c1b1835f026a 0x8e406780d10196 0x1f9c420863c81af) (w 0x34406786a30b5a 0x169421688c90196 0x32c06781d3055a 0xd7c1b280c3056a))) (q (q (w 0x4d606880d709c6 0x7c426980ad08b1 0x105c2c9823903c2 0x1a8c2d685130b46) (w 0x30c06884e3056a 0x33c1af80d706ca 0x1e2c3da414f8196 0x4d40a7842b0626)) (q (w 0x30c27186c9056a 0xd7c06880d703a6 0xd8c1b083650196 0x3440b783d881af) (w 0x8e41c98006826b 0x49c1d9834c829f 0x32c10b835f01a2 0x169411c83610436)))) (q (q (q (w 0x74e295837a824f 0x32c351836106be 0x7c62d280cf01a2 0x41c0f886570725) (w 0xd8c1af878f0b46 0x7c611c80070a5a 0x7c432286571195 0xd841af8135024e)) (q (w 0x16b209ac0d70472 0x34432288c90eb6 0xd8406780cb06be 0x7c62d280d70472) (w 0x85e0d682ed0179 0x232c3e583b10acd 0x169406b82390aea 0xe9c464421b87ee))) (q (q (w 0x86c28981270c8a 0x32c1af80d10af2 0x4d42968361019e 0x1a8c10b85ac824f) (w 0x8e406780d10196 0xfd42d280d70b26 0x134c46b84968437 0x86c05180ad016a)) (q (w 0x32c35181f10a26 0x4d42c980cf01a2 0xfcc0a74127824e 0x53c0e9859e829f) (w 0x32c351836106be 0x41c2d280cf01a2 0x1e3c2d18239000e 0x14b41b1835f024e))))) (q (q (q (q (w 0xcd42894127826a 0xd841af83f707e6 0x2d415584d2826b 0xfac2d6414f815a) (w 0x49c1b2835f056a 0xfec31d859e83a7 0x16b20e9c1d30a26 0x4d415a851307e2)) (q (w 0x49c1b2835f03a6 0x1ec41298126826b 0x35c11c81350b4a 0x1c322804083a7) (w 0x2b410b87330a26 0x10ac0f784d30b5a 0xd8c1b0836506be 0x35c2c982390d46))) (q (q (w 0x19ec09a81270b4a 0x32c06880cf03a6 0x3444204041863a 0xcfc0e980cf0196) (w 0x1a8c0a780410b26 0x164c06780d10196 0x8cc1c282548083 0x18c0a340cb84ee)) (q (w 0x34613088be819f 0xd9c1eb876b0251 0x49e14583e481af 0x61a094c3470a81) (w 0x47c3c441358d9e 0xda412a414f84ee 0x17416e8272830f 0x7c602d800883a7)))) (q (q (q (w 0x50408580e30129 0xaba04ac0370cf2 0x1aea085c0410876 0x42c10a821903b6) (w 0x32c159809d012a 0x25602d80370dca 0x165c29487ad01e1 0x10a42c840f18b32)) (q (w 0x7c415180f10d3a 0x8dc02d80cb0516 0x173c114805508ba 0xaf402d81870082) (w 0xb42078c0410b9e 0x984144821f10ea 0x7c4151804d01e2 0x20408540f180aa))) (q (q (w 0x16c07886cf055e 0x21dc1a140f18066 0x42c014859c8217 0x154393809d0146) (w 0x47c00381f100c6 0x1b2c02d803304ee 0xa604a80f10c92 0x15cc14b830b0975)) (q (w 0x232c1f788230cfa 0xa8c2348727013a 0x9dc08f81f100c6 0x1b2c02d80cb0066) (w 0xa404a80f10c92 0x18c3d688ca8053 0x9dc08f80950d96 0xa607886490052)))))) (q (q (q (q (q (w 0x25600380d11195 0x1192065c259029d 0x35413b811f0242 0x134065860701ae) (w 0x32e01982d90052 0x32c019808708c9 0x174014825f04c2 0x20ec04a40878052)) (q (w 0x10dc0f481dc812b 0x252065c629058e 0xcc13b811f0a1a 0x5840d340958036) (w 0x4d406a83770326 0x9dc08f814308ca 0x1b2c00d8033057e 0x32c04a8621028e))) (q (q (w 0xa4026809d0176 0x6401982af04aa 0x98404380570036 0xb5c004408784be) (w 0xa8c026821f05ba 0xb74004861f012b 0x21e04387a90052 0x21c051802903a5)) (q (w 0x25405182728197 0x32c02b800907fa 0xa6014808708ca 0x1f4465408785be) (w 0x32e020821c812b 0xc92068c0410bf9 0x10406940d78082 0x3c6020866a81a7)))) (q (q (q (w 0x9b2085c041115d 0x10448641218082 0x4260208108826b 0x204a0a3c041094d) (w 0x1041cb414f8082 0x74e02084ee830f 0x9120edc0410bf5 0x10409f41dd8082)) (q (w 0x1060208378827f 0x21120f4c3eb0abd 0x83c10586fd0772 0x7c6290838b0292) (w 0x8663be80290f0d 0x83410784130dfd 0x83410483bc8437 0x82c16d830e843b))) (q (q (w 0x8240e0422f841a 0x1e7c2af41c1841e 0x9161f8855e8473 0x6b42ad841b0469) (w 0x157c0d683490abe 0x9b62ad814d03fe 0x14e20e0c1c10aad 0x1722136c4ed04da)) (q (w 0x1552144c20b0412 0x180c2a942ab8b92 0x6d40e042b38766 0x7fc0c582b302fe) (w 0x1564290855b09da 0x86c136824503e2 0x7061368521048a 0x82416782ed0aa9))))) (q (q (q (q (w 0x7fe2a883fd041a 0x61a0e0c1c10abe 0x82411c426d836a 0x155c11cc55b041e) (w 0xaf62ee85568567 0xaae10582090555 0xbf41ab42bf8ab6 0x148415f854f04ba)) (q (w 0x70420980c303a2 0x54406942d18566 0x6d408a8309083a 0x154c0bf81fe82a3) (w 0x54429084190abe 0x5fe0e0818b036a 0x5240b181090381 0x42615982d102fe))) (q (q (w 0x153c0e081b50f71 0xeb42ac82b30762 0x424465821b0ab6 0x15dc02941498fb6) (w 0xf3c0b081d90f72 0x524290811502a2 0xeb41d885590a9e 0x156c106820f1196)) (q (w 0x4240e082b30fb6 0x8241674109848a 0xa241194115841a 0x5262aa81090a12) (w 0x5fe08482f50a11 0xeb427681e30ab1 0x424284817f0766 0xa242a78063057a)))) (q (q (q (w 0x14240a485210016 0x157a0a4c5550212 0x15442ad814907de 0x97c040826a8293) (w 0x5260a482bf0a9e 0x8720bfc05b02f9 0x60408541c187de 0x334334811b0722)) (q (w 0x8cc28440cd82d2 0x155208dc2bf0212 0x6062a8855f0382 0x148420c805b045d) (w 0x153c0a485530236 0x52608485090302 0x155a08dc11b03e1 0x9843928285024e))) (q (q (w 0x6042a7811b0ab2 0x524276814d0abe 0x153c019855b0a72 0x44208dc55b0556) (w 0x1234147873b05ce 0x16c04d80a30172 0x44603981090a12 0x18c093c1e91195)) (q (w 0x46c088811f0a9e 0x156a088c1090a12 0xdc0a4c4ed0766 0x153c147827a8303) (w 0x2e424681110302 0x1cc31a809b003e 0x1424105820900b6 0x36c27641118212))))))) (q (q (q (q (w 0xedc1df85570ab2 0x36e08485090776 0x2dc25682ef059d 0x82406d854f0cea) (w 0x4442a883f5041a 0x14220c0c11b0aaa 0x15441fa8109019e 0x21f20e0c11b0222)) (q (w 0x15441fa820d0412 0x7042a7811b0222 0x766176855e8383 0x44608885510382) (w 0x148417789430959 0x14e40fc84ed0016 0x70643e81090a12 0x4462aa81810221))) (q (q (w 0x13b448f81c10aa1 0x10e408f81f90a42 0x14e410682090016 0x4520c0c1090a12) (w 0x156a08ac11b07ea 0x83c1e741c18b92 0x4520f1c11b041a 0x7042a7411583b2)) (q (w 0x1424105820900c6 0x7a40f141c18212 0x46c2aa81610382 0x22d40f680d28383) (w 0x744290808307d2 0x3cc093811b0826 0x16c0e0819f0346 0x46c0c081150aa2)))) (q (q (w 0x3ce2aa81090a12 0x5c341845b1125 0x38c35b805504a2 0x153c0a480370cd2) (w 0x424284811101b6 0x17bc11c855701e6 0x83c079842f086a 0xa4a00bc11b041a)) (q (w 0xc342a040db8036 0xd4264824d0832 0x7442124035860a 0x2e605c890a81e7) (w 0x19ba084c17d04b1 0x9ba088c0cb03ba 0xa4408883a901b6 0x42608480db836a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1751936541212688390),(1,5963300801112129927959924936359976),(2,8671010163818981802098),(3,11677450286),(4,1753174),(5,516155),(6,15436537953),(8,1277980),(11,67),(14,100615851294873),(19,127005874454574),(20,14161666199),(21,15704932475),(23,118210050842688),(26,5755866086190589935675),(28,62266542601553249636319264),(29,129206173802666),(30,981870487116668955),(32,69823804979456633365512366),(33,8486484176836486152307),(34,8117382631936224346265),(37,118211393020058),(40,35666521691356002297102355),(41,124807254859944),(44,1908873),(48,12416393279),(49,13893034107),(50,927820695592099855),(51,7969808679346279465096),(52,7416487435122425118868),(56,4243161000257375363101),(61,100612898152512),(62,10537099379),(67,972895730905170071),(69,14832607381),(70,113257684557902),(72,524351),(73,968376736504094875),(74,707130020401627198),(75,36574175471427284665638967),(76,102264782405665),(84,10470162465),(85,128651048697920),(87,83569393803297),(88,986391685038006387),(92,118209782194321),(94,2474746159650508610282520186388512),(96,71032029764229323174502515),(97,15704481907),(98,528136512374640449199211136474513553014818),(101,14228750536),(102,70730683667476109621117042),(103,113811735363694),(104,119311441690777),(105,12081004712),(107,14832853192),(108,129204428857489),(109,1058472920454709362),(114,1058445980138340519),(116,974903),(117,549502383840280631),(120,120410617757896),(121,981884782043316286),(125,119859250683968),(127,963870386352750737),(128,571996610391591634844800704626),(130,1035941726299537583),(132,1040449721489907826),(133,8523238036351483216022),(134,129207784300717),(142,837753097937174585),(143,639039),(144,986406526230118514),(145,7600842263874777890858),(146,134704872964285),(148,47834125041696),(149,8486430111096808144983),(150,12550529088),(152,34760712756848120325087279),(154,127008023109782),(156,102815948423322),(157,100612830650426),(158,69519949927283933579821103),(159,12550791322),(163,12550856872),(165,8523229028602338467990),(167,98967926169768),(168,1058472918575865970),(169,102266795671609),(170,819738702582046743),(172,65892213201728762660192288),(173,69520835334979470712504367),(174,1098993770350174322),(177,128655411290235),(179,121502545150032),(180,100617462112370),(181,1058472918575825010),(182,102816619585650),(184,10200817688),(185,1062978720179241074),(186,11745337497),(187,67078129041467),(188,1040432681274695833),(189,120410953375858),(190,120410952876146),(191,120410953146482),(193,981847948068053054),(195,129207784661199),(198,8080583716078418067488),(202,15436013623),(204,12214730809),(206,62264992881413867182833678),(211,134155586650226),(212,968391028141899890),(213,1035927976296177703),(216,134154512908402),(217,96218006110353),(218,129208120270962),(219,1053944577856069660),(221,14429921343),(222,101717040857255),(223,8634112174265387573287),(226,1040455773099253926),(227,8523418198480667705551),(228,4243043903368260198426),(229,4501298320399321505818),(230,927843786075037774),(231,15705333875),(232,14630740083),(233,824257699667894444),(234,134704066871402),(235,8486484154293007827007),(237,1058466322848104590),(238,1058472920589369458),(242,9039972078437486870642),(245,8634116658627051675711),(249,292766964349526048),(250,8523359635189950996526),(251,118211795902578),(253,968388282986971311),(254,981870487184056384),(256,2474753587291223978450729214271520),(264,549504033309048879),(265,12550791334),(267,20273181399470013918718412642582978592),(268,127008090284239),(273,8338910223695779127410),(274,1053962167827308577),(276,120410819158130),(281,102816619053134),(282,12617998496),(283,10470228001),(285,1035945575864393792),(286,127008761258150),(287,128655343706176),(288,977394931881607310),(289,1040455773166624883),(291,8486484154293007597631),(295,18279035125076699032666660217813532742),(296,11812593830),(297,14429937839),(298,119861130453107),(300,15705260155),(301,129208052793519),(306,129207314866290),(307,7986896960),(308,129207784308911),(310,1058472920723611762),(312,995409330659524750),(313,13893157024),(314,102266796171322),(316,119859250684024),(318,70730203781850436070662176),(319,1058448729051447410),(320,15772377245),(321,100617059360865),(328,124259244089458),(330,124259378307186),(332,14564376781),(333,1058459723630903360),(334,986405979695562867),(335,12416573609),(336,819738700904136727),(339,119859250684016),(340,837770147146154099),(342,1099002568590942322),(344,15435948096),(346,1099002566443196530),(347,842274297670320242),(348,1017928976990388338),(349,12282208409),(352,129206509478058),(353,113256207884352),(355,128657491705979),(356,8523287577596651708530),(361,7600896294977154826298),(362,531473140380385302),(368,129206509420719),(379,100616052613262),(380,120410953048178),(384,986407080079573106),(385,129205234262173),(387,1040455773166624918),(389,436899197137412125),(392,1058448728984338547),(395,1058472918307479666),(396,124257096343666),(399,8375353294700285845542),(400,113810192122001),(403,1017933376915914866),(405,508960090381475872),(406,14698537110),(407,12215058489),(408,6862891418540984459346),(409,508960090113040416),(411,4243215057748501389391),(412,463918595744325646),(414,569518312129286171674941251630),(415,53332488683552),(416,53332488618016),(417,53332220182560),(418,124806247628911),(421,15772016806),(423,14362271859),(424,15705358563),(425,129207784628407),(426,15436013683),(430,1099007517198532722),(437,986405978688839795),(438,102262836715616),(439,118210050842738),(440,36574175502955779451183151),(441,7895751452434283102240),(442,508942495175229478),(448,1035941171509780551),(451,12214788211),(452,15638003880),(454,64878568759355),(456,103366643867762),(458,100065222270992),(464,842273747041992818),(465,1058473471284396146),(466,549502383840485438),(474,842273745968218226),(481,120960977658039),(482,851216066922536992),(483,119861331779699),(485,1035894992423862319),(486,102265051283517),(488,4464621008333423632416),(489,1103502318786551962),(490,544971292731129894),(493,1058466873409724530),(494,837769593967460406),(495,8486344547653704138866),(496,120410953392282),(498,4464621029225822289967),(499,69519950026376870955065394),(500,120409141239986),(508,3837386685927263756335),(511,123314861355260900778098742),(513,684626315714240545),(515,981849597671227454),(516,963870386151424142),(517,463919145969770518),(518,4464580493531110973495),(519,3947959048583220944910),(520,517962341498273814),(522,11745337494),(529,1040449725315547311),(532,837755300651688018),(536,100063746310208),(537,837722862441324602),(539,128657491189824),(543,62266542407908912563437600),(544,10469965857),(545,12148154512),(546,9664659489),(547,981886983012835361),(548,102265050841121),(549,4058639516323945988113),(550,15705358447),(551,3350823),(552,128655343607866),(553,963865987970179135),(554,15772115122),(555,126454307012641),(556,4464404833902378016800),(558,1286289),(559,436884901674221593),(562,1490998),(566,806210858115325990),(567,4746653365563557767140825700384815),(568,1035947773545898086),(571,981870488190722141),(573,14698496157),(574,100616052621465),(575,12550791325),(584,117657408823312),(585,977343248056573984),(594,95667712679960),(599,129207784177818),(600,10201727009),(601,1053962169773678616),(605,88518739329040),(614,117658214129692),(623,45943645766381285163786272),(624,64878904459323),(627,119859250684000),(635,927841585306673206),(658,117660227149882),(659,6973414248747798872089),(688,117661569572942),(692,15705161839),(693,96217804783761),(697,119861129699418),(701,4169401059855294529565),(705,113259361976353),(708,1053921484755968033),(711,1035923579995078718),(739,436899196600541213),(741,15436726383),(745,14429692057),(747,118208037330977),(748,15436464239),(749,113261912113209),(750,549504033309384766),(751,119859250684011),(752,12550668445),(754,126451421356128),(755,126454038577241),(756,10201464921),(767,508966138500882511),(775,85769423659067),(779,126456051982448),(780,15436013680),(784,14362787959),(785,15436529783),(786,761200153763561526),(788,1053962171786944566),(791,102266258858047),(792,4353868498943659786262),(793,981897974974726225),(794,118209782169742),(796,118211527385238),(798,4464643552723061112888),(799,544997684231733304),(801,13825605713),(804,15772287183),(806,113811198836890),(810,927825092632346656),(812,8486484158686758821927),(814,120409074057386),(816,516143),(817,6899906535768877908119),(819,463901001410535438),(822,117659958714422),(824,12214599737),(825,14362271840),(826,13892845725),(827,13893066912),(831,67078129041455),(834,120409141239978),(840,113260167282721),(842,120409073827982),(843,118210050629785),(844,299617156619161784526542594073),(846,544988887064903712),(847,11745312918),(848,12550791318),(850,963885227343355936),(854,12214788192),(857,436896997979717657),(859,1040432130981970062),(860,1040443126635159694),(865,113257147269167),(866,113261375512640),(867,963870384003596350),(869,15704899695),(871,14295900304),(872,8671005645374336917646),(874,85769423691809),(875,102816753819802),(880,571996609764109536384279568406),(884,9664077871),(885,14429659281),(886,508960090112655377),(887,15772434587),(889,65289927052778483911098447),(893,13825335343),(896,549505682375499838),(899,4464643538427195088921),(901,96218408771726),(902,7449870383),(903,129758144454826),(905,4169256924873861890073),(908,14765744330),(909,927820692370874383),(910,896281202939060246),(911,972895730905194646),(914,1040449725315760270),(917,14698070158),(918,118211594494102),(921,549504033309073455),(922,14765744338),(923,7986897008),(927,1035928531555958934),(929,10738679953),(932,65894057876123486882488358),(942,292766414593589277),(943,553978492321464352),(944,8080642294215360282803),(945,968389930844643440),(950,396364601467854870),(951,113261912383542),(955,1040449725517127830),(956,4464643538427194843158),(957,12550856879),(959,4169459600052776476686),(960,129207784661197),(962,103916399558768),(967,15839617250),(970,4464621029224748613657),(976,549505682375368766),(977,13892796566),(981,15772385499),(982,10134413408),(983,549502383840256055),(985,436899197540114461),(986,8560329705972183711912),(989,4464621025927757422624),(991,4464548950739855573017),(998,4169401059852140388369),(1001,8523413693231168676015),(1003,128657491189872),(1005,516151),(1016,126455515504777),(1034,4464621029226963197977),(1039,15772377275),(1041,14362271856),(1042,113809990828177),(1046,10738704526),(1049,1058472920455176334),(1063,8523413693780991590574),(1066,1053955574985613390),(1069,508963937866612783),(1070,1053944575439527979),(1072,35667554925223303646330918),(1078,1040432681274695830),(1079,963872585039945786),(1082,10201276503),(1083,14362542169),(1085,15436046432),(1087,12282232985),(1089,508942495779250208),(1090,436899747497443360),(1092,837748703783444496),(1094,127008760987814),(1097,13960339627),(1098,11745362077),(1099,1058472370632253582),(1103,103366643761295),(1109,127008761110703),(1110,1040432681274720431),(1112,8523413693231168676009),(1113,1040449723772100783),(1118,8486430115490425069607),(1121,481917598943272974),(1122,128655343706227),(1125,67078129041470),(1126,10738647185),(1127,15772377231),(1130,128655343706232),(1131,96218006134929),(1132,128657491189880),(1134,61579160985625),(1135,83570400698401),(1138,12214788208),(1140,98967590600816),(1142,927825092632322126),(1147,128655343706224),(1159,14429905056),(1160,837753101829955608),(1169,15435948128),(1170,102262836715632),(1171,14362214489),(1172,102262836756595),(1175,128655343706208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xcfc1a183230c65 0x5c01180008223 0x1764311867e8003 0x2c09d4017825e) (w 0x24437840a8047 0x46e02682d4822b 0x2c29b811d0c79 0x149208ec0910872)) (q (w 0x3429441278016 0x4ee3ed800b0a0a 0x134093876d0011 0x53c3858635019a) (w 0x7ac12880310d6e 0x4ec31780e30696 0x2c04887db0a0a 0x33415181b0819b))) (q (q (w 0x53c0b488ad030a 0xd2c12886b703d6 0x141409d80e30062 0x24431787db0016) (w 0x87c3188528819b 0x134004886f06fa 0x21b40bc88b301fa 0x32421c829f03a6)) (q (w 0x1f6c28280dd018e 0x2c06680910c5e 0x15402d811481fb 0x33406e81a1009a) (w 0x24431787db0a0a 0x246005852f0016 0x6ec437811d0045 0x3f429780910372)))) (q (q (q (w 0x1f6c0058505019a 0xadc07081468017 0x7b405840918016 0x198404881f504aa) (w 0x31c0a340918016 0x198400581f5018f 0x198c08780d2819b 0x3841c8807f0312)) (q (w 0x5740b682b7033e 0x2460058091019a 0x24402d80c70215 0x1a412440918016) (w 0x35c05f82ff0c72 0x2c407b808b0112 0x91c01280e70786 0xf7c04987f10c6a))) (q (q (w 0x16c48782530342 0x1a6048800b0596 0x7c012877f0909 0x284330811f087a) (w 0x1a427882210046 0x1fc08f866109f6 0x13f2011c0910016 0x8c0cd845510c2)) (q (w 0x884005843d0872 0x198427d806909e2 0x8e06a811f0122 0x1292044c6950015) (w 0x140c02680550ef2 0x88421c80230342 0x198427d806909e2 0xad2011c11f0122))))) (q (q (q (q (w 0xe841a8801b07a6 0xe4403f827f03ae 0x8e01180910016 0x8c06e81470015) (w 0x8e011800b0426 0x8c03081bb08a5 0x1fc0054069866e 0x8c0dd80088117)) (q (w 0x24e089800a8123 0x134069871d0591 0x10e40fa83b50dae 0x8c048808b0376) (w 0x2c6330800b021e 0x9dc1da80890679 0x244045800b023e 0x13ec110811b0cc2))) (q (q (w 0x47c21c82f10162 0x8c03084a50122 0x198428180930cc2 0x13ca009c0130126) (w 0x2c08f836b00d2 0x198404880230376 0x22c00583a10142 0x18633084fb0026)) (q (w 0x7d2034c1df0015 0x1a40cb80610272 0x4c1d081bb0cc2 0x18600580230116) (w 0x8c0ef81970d41 0x184045800b0026 0x232c005c7db08ca 0x8e34e85708027)))) (q (q (q (w 0x2492030c00b031d 0x23da034c1d1103e 0x226061802b02da 0x36c0b6877b0e7d) (w 0x10aa045c08900b6 0xb1425e83990a4e 0x95c06580d1052a 0x1cb406b80f10b32)) (q (w 0xa9c3b185bf0602 0x22402d85490116 0x1a604480690016 0x6d41d482910081) (w 0x16fa020c15102e6 0x1a4020854907ce 0x227a044c45502c2 0x22436880150076))) (q (q (w 0x1f5c0e881190082 0x2394465401580d2 0x541df803b8016 0xe92020c00b000e) (w 0x113400940698016 0x22e00586988113 0x60a048c00b08b1 0x2c2c740938016)) (q (w 0x5600a82a68163 0x4ca063c00b026d 0x2c10340cd8016 0x376005820481af) (w 0x80a073c00b0321 0x2c0c940f18016 0x3f600587be81ef 0x1b82003c00b000d)))))) (q (q (q (q (q (w 0x2c001410b8016 0x43e00587488007 0x2f2089c00b0e01 0x2c3d040bd8016) (w 0x46e00585dc822b 0x312028c00b00a1 0x2c10840c58016 0x47e0058406823b)) (q (w 0x4f2091c00b0245 0x2c10b41278016 0x4de00582d28267 0x3aa04ac00b0129) (w 0x2c36340eb8016 0x3ce00580f28273 0x4fa005c00b0795 0x414058413b80fe))) (q (q (w 0x2c209fc617027b 0x5400940b18c2e 0x21604281208293 0x16fa0aec16100c1) (w 0x1a1425e81e101fa 0x2142cc854900ae 0x8cc09f408585f2 0x4fe30c801281fb)) (q (w 0x3f613b821901f9 0x152436a869711bd 0x5407e41698b32 0x18943c240fd810a) (w 0xfc40b681a30722 0x4c2df836711ca 0x5411880db0ad2 0x5e617180fd010a)))) (q (q (q (w 0x5e411585cb027d 0x21417180fd002a 0x11fc1da804081fb 0x21408884d900f2) (w 0x3f417381690b32 0x7dc0e340418ada 0x5409e83070eee 0x10413b823311ca)) (q (w 0x412020c08501fa 0x5405882770466 0x1e613b8233010a 0x5442783450075) (w 0x1e413b8233010a 0x5442b4407984a6 0x5401d40fd8b96 0xee03c80fd010a))) (q (q (w 0x15b41df80850291 0xec00388e500f2 0x14201dc04100b6 0xfbc383404187fa) (w 0x1e61fe80f680a3 0x22a042c11902d5 0xebc1b8408b87da 0x3f613b819c81ef)) (q (w 0xc6a082c3ef0265 0x97c040832d0052 0x152403d80ce8223 0x1a6034800880f7) (w 0x4a067c3ad0025 0x19b41a141338186 0x17e02f84b0827b 0x4402f80a311ad))))) (q (q (q (q (w 0xa6c29d405f814e 0x1c1d988dc814f 0x28c33a405f80be 0x1c0538546827f) (w 0x15241d983ad0762 0x5260ba80a8814f 0xefc247813f0151 0x17c0b88149000e)) (q (w 0x19d40ba86c4827f 0x5c4054813f016a 0x1a4202fc05f0146 0xae209fc6d50762) (w 0x225409f4149836a 0x28c05386fb000e 0x28c016882c827f 0x28c05380ad0022))) (q (q (w 0x1c3a02fc13f00be 0x29e3d58421022e 0x5462b183b10b19 0x13120a5c14b10d9) (w 0xfdc27041698af6 0x5e637d801282d7 0x1ed20c0c0e90025 0x1340734183836a)) (q (w 0x6161d984e081cf 0xb92087c659021d 0x16520c4c2e3078e 0x63e2a28499016a) (w 0x5040a180f9029d 0x50e163801281f3 0x2a20a7c3b10b31 0x28c11b8057119a)))) (q (q (q (w 0x12c20c9c45d0323 0x6460c881930bae 0x4a0c9c45d0961 0x117426b419781f6) (w 0x2b62a38589015a 0xcec143821f0821 0x574015419b8516 0x3bc07680cc82bb)) (q (w 0x3b644185be819b 0x3be0d7815d0025 0x16320aec7d3000d 0x1144009419d820a) (w 0x3e607c886c833f 0x3720acc2ed02b1 0x52c07c40dd83c2 0x1bec10040f981c6))) (q (q (w 0xb9c10c85248297 0xbb410c80088343 0x14a20d1c0bd05ce 0x2f60d08153017a) (w 0x1a0d0c15701ad 0x6d445540f981f2 0xec41c641af800e 0x40c1d581728363)) (q (w 0x354070837501a6 0x14941a14103862e 0x4a6094800882e7 0x17fa0dcc2290291) (w 0x14ca0ddc35906b6 0xeb42df40bd817a 0x215400941c18b76 0x75e08e85be83a7))))))) (q (q (q (q (q (q (w 0xf6a0ecc9290025 0x32a0efc32b063a 0x148a0f1c0d10e3e 0x53c2b241e98866) (w 0x7ae1708006829f 0x165a0eec29903b9 0xc7c0c340ad815a 0x34404381e283db)) (q (w 0x1762043c0cb044e 0x6ec12740d184b6 0xba4146832b0442 0x1bbc25741bb85d6) (w 0x29e053800683c7 0x7c604082630539 0x15c39a831d0ca9 0x179a0bdc17b02fa))) (q (q (w 0x7d643b82e70432 0x2720d3c16f034d 0x45c00341f7803e 0x5060a08006822f) (w 0x1762071c0e3000d 0xc400341f9825e 0xde01b80068063 0x1b2a06fc0df000d)) (q (w 0xd2c00341ff825e 0x81609787b48407 0x213a0fdc1fb000d 0x1adc0034207825e) (w 0x82e13480068413 0x1a106c69f000d 0x6cc00340d981b2 0x83e32680068367)))) (q (q (q (w 0x402086c10d000d 0x4ec0034101825e 0x84644a80068277 0x4aa091c12f0245) (w 0x304003412b825e 0x84e14180068183 0x1a0e2c1c5000d 0x96c003417582ea)) (q (w 0x86e20a8006842f 0x1a10ec70b000d 0x15ac003421f8846 0x2c609780b08443) (w 0x1a097c12f0305 0x64400440078d72 0x89e01988968307 0x1e602680d500f1))) (q (q (w 0x6540c580d10025 0x19d2068c11103a2 0x138428f4229816e 0x8be2e581950457) (w 0x222405d80810365 0x205444181a11222 0x46c0e8807d0892 0x654294852f0a66)) (q (w 0x654270822f035a 0x172c0ec80d10b96 0x85a03ec19501a2 0x220c28f40d18316) (w 0x60a08dc18b02a6 0xe0c068811b081a 0x14bc29985370a3e 0x44407d411b8a52))))) (q (q (q (q (w 0x6ce0ca82b10026 0xa9a0ecc1950015 0x6cc0ec83d10222 0x18fc22b41d981a2) (w 0x11c210bc25d08f6 0x85e0d682170c7e 0xa9c36a825d08f5 0x654176800b042e)) (q (w 0x7b427342178306 0x16640d585e50026 0x7e40ec82170b2a 0x6cc0ca818b01a2) (w 0x13740f381f28357 0x47413c825d08f6 0x89a0ecc5bf029a 0x6ac06881d90322))) (q (q (w 0x46e0ca811b0366 0x220d5c1a10929 0xdca0d9c1df0376 0x14ec00980fb03be) (w 0x6542a085490586 0x220c06840fb8b96 0xca430780908377 0x6ec29982a70f56)) (q (w 0x1f407d8017035a 0x3ee0c580d10236 0x15142a4823b01ed 0x172c0ca867e81ef) (w 0x115c14084708377 0x1b5414082a683b3 0x3dc0dd81d9012e 0x34407d81910306)))) (q (q (q (w 0x17941fc40978236 0x25c2ca85990aca 0x34408d80fb0306 0x10640d98332812f) (w 0xe2c0c5801704f2 0x16d42b885370b96 0xa0413c40f78b7e 0x167407b84410026)) (q (w 0x46c2e580d1012e 0x4a03ec07d032a 0x6a40434097888e 0x34604081da810f) (w 0x88207bc883054d 0x112405a848900e6 0x74205ac5290a3e 0x147c05e803701a2))) (q (q (w 0x34611681ea817b 0x12ac150819b0d65 0xbb444281fd0452 0x62c2a685410a7e) (w 0x6742c840fb806e 0x8a402e821a8237 0x16120cdc18b032b 0x41426e411b8236)) (q (w 0x46c15283310616 0x722082c0090826 0xf608284d1007a 0x44400480fb0336) (w 0x62c03e80e9017a 0x222205ec07d01a2 0x35c0a2815701b2 0x147c0a98533026e)))))) (q (q (q (q (q (w 0x14ec0d8853e81a3 0x138406840d98a92 0x3ee07480bd0316 0x53c47683b10bd1) (w 0x117432181750686 0x1c40084105829e 0x36407d8151020a 0x3a405e80d1014e)) (q (w 0x1eec29d40118316 0x15342a080718a92 0x45c0608202814f 0x5aa00cc20f0032) (w 0x28c00c80b5027e 0x20408f40118022 0x147c1e885328033 0x2f600880b58a6e))) (q (q (w 0x4407481850a91 0x4c43d740c1817a 0x440d6841301ae 0x3a40eb80c1017a) (w 0x2f605e84130022 0x14cc22483b30129 0x25605e801101d2 0x138402fc05f0e19)) (q (w 0x2f400880e9012a 0xcbc16e810a8023 0x36c02680570292 0x1f400881b50316) (w 0x83405d805c812b 0x39437781e302be 0x4340e280df01a6 0x117c2a6405d836a)))) (q (q (q (w 0x2542ce84c1028a 0x17406d80570416 0x440c5807d036a 0x36a04ac0b500bb) (w 0x65a05ac1b50202 0x3a405381b5030e 0x4402e80b50012 0x3c205ec18b00fa)) (q (w 0x35400983d50386 0x6e43c080cb047a 0x1f400881b501d2 0x2f40d680950316) (w 0x25407b8012812b 0x17407480bd035a 0x3241c4812e812b 0xc9c157816f042a))) (q (q (w 0x6d437d81870292 0x3b402e40bd816a 0x406340c18a9a 0x8f406a80c50082) (w 0x6e43c085db0196 0x304009827904da 0x13942d585bf029a 0x3a404a85370a9a)) (q (w 0x6d405e80b50012 0x62c03e801100ba 0xb0c0b387aa8003 0xbb4008807d04da) (w 0x10600081830a82 0x1641d180f50409 0x1040cb4059836a 0x17405e80e90a9a))))) (q (q (q (q (w 0x106008818b00fa 0x39c03580670379 0x405180e901aa 0x1f4008805d00b2) (w 0x7940d340678316 0x19c44680c90f1e 0x62c03e8011036a 0x12c407f823680cf)) (q (w 0x7740d6806700d7 0x62c03e80010322 0xaba04ac0410022 0x1b402381490502) (w 0x2cc0b88067034a 0x10404a859d0882 0x40c880a303ba 0x1f4008805d00b2))) (q (q (w 0x231407540018316 0xfdc04440118002 0x2aa020c001118a 0x11e00088c507ee) (w 0x114408881950079 0x42b481cf0486 0x44023818b0082 0x27c03c821c807b)) (q (w 0x11440b28037041e 0x28c0c180110ad2 0x4a008c001007a 0x2314008803d83fe) (w 0x67a008c00107ee 0x4440bd40418002 0x44421f40118022 0x1042ef80110a4a)))) (q (q (q (w 0x14cc00085310a52 0x862008c18b04ea 0x1140b74041838e 0x894015832900ee) (w 0x4c05180010316 0x114429480990892 0x440c183fd0002 0x422681808023)) (q (w 0x6dc03b8220808b 0x68424d80f103ce 0xb1c0d680ad1106 0x8fc46a88f7082e) (w 0x440008045008f 0x3a400080aa808b 0x6b40d1859680b3 0x4c2b481c1075a))) (q (q (w 0x114074800100b2 0x9cc01f824080b3 0x8b410c821f03f6 0xf34048405d806e) (w 0x6042b4805d032a 0x16fc2a480010316 0x3a40008059007a 0x3a40674045808a)) (q (w 0x1660008045015a 0x152436a803d0421 0x402280a300b2 0x44000804701d2) (w 0x248c1f681768003 0x3429485950b3a 0x46000846500c6 0x1162ca81130b39)))))))) (q (q (q (q (q (q (q (w 0x23a023c00108c9 0x110c367804901ba 0x51401f80bf04e2 0x1540078893041e) (w 0x82410e80070282 0x11c071802701f2 0x83a007c011006e 0x440718031043a)) (q (w 0x400780a308ca 0x9e26f8598801f 0x1a9201bc07b008d 0x98432480330e4a) (w 0x1ccc2cc40338022 0x11c031800f0066 0x1bbc3d14033806e 0x6d40ea835d0052))) (q (q (w 0xde00880298716 0x18c007803303ad 0x1bb42504033808e 0x20cc10c802d05ce) (w 0x1cdc1f5834f0b3a 0xb600880370066 0x3a019c05b0269 0x11c031802d007a)) (q (w 0x7d415d8428801f 0x4442b98367059a 0xcc007800907de 0x1242016c011008e) (w 0x133403988250dda 0x4442b9802d0f66 0xfbc2a686730b7e 0x4402380330012)))) (q (q (q (w 0xbdc11b400f801e 0x154190401188ba 0x19d405180a9046e 0x400784650146) (w 0xb602d8776801f 0x3c000876f07b9 0x16c07182a88067 0x5740064037801a)) (q (w 0x80a01fc00f039e 0xcc01b803f0426 0x16c040820c8067 0x16c15480e30086) (w 0x1a40008511001e 0x3c019814f06da 0xcc37d822a8067 0x4740194037801e))) (q (q (w 0xccc202885a807f 0x104c0e681e91106 0xdc0a6803f1252 0x18d201bc00f0066) (w 0xd4a01fc081119e 0x16c154818906ee 0xaa201fc047007e 0xfc42e837501aa)) (q (w 0xdc1f5826706aa 0xde023805b0066 0x1bca01cc00f0071 0x34023403f8926) (w 0x23140f881d08087 0xfd4007803302f2 0x138201bc0370012 0x14cc01986fb0e6e))))) (q (q (q (q (w 0x134201bc037001e 0xfac2ce40498eba 0xdb400786fb0026 0x3e2019c033006e) (w 0x16c00680378062 0x158202ec04700b3 0x21d40c681430666 0x3e4003821d00aa)) (q (w 0x38c02e80090062 0x10c02381af0ad2 0x4f2003c00f0066 0x2dc01a403189ee) (w 0xc04255853f121e 0x36c2a382e705f6 0x141c2a6833300b6 0x3c000851f0a76))) (q (q (w 0x190c05c8038806b 0x3c37d85710402 0x11c02d8109029a 0x10c0198007006a) (w 0xc06688828073 0x8041ff885d089e 0x36c01c828d02f2 0x534023805b0212)) (q (w 0x1bec0198001006a 0x10c1b3800f000e 0xb0c09480038596 0x19b41994035801e) (w 0xc00780010a16 0x11e00781d28073 0x17600781030009 0x1bec0198561008e)))) (q (q (q (w 0xa340b94047801e 0xc01a8039008e 0x1e3a033c0070086 0x1b60da87ab0842) (w 0x28425d806f0395 0x230c225801f013e 0x53434e885d0b76 0x1a7446a401f851a)) (q (w 0x3c37d806d003e 0x11c14680090066 0x10c00180350072 0x7a036c067000e) (w 0x19c036805d058e 0x2400786fb0066 0xc01a8039008e 0xcca00fc0070086))) (q (q (w 0x11c00f805510ea 0xc00480430072 0x32001c007006a 0x23dc0094007835e) (w 0x208c0038569003f 0x1464019800f00b2 0x103a003c0010006 0x136405c86e900ca)) (q (w 0x16342db824d0b8e 0x146402d817f01b6 0x3c2b685330002 0x23a41d5878e806b) (w 0x3c0da88b10632 0x1bec00f80010a32 0x10c01a8823001e 0xe0018033000e)))))) (q (q (q (q (q (w 0x3c0a7887b0089 0x1eb400940078006 0xdc02d8005125e 0x1444007814f01c6) (w 0x1c01980010006 0x48c05c8048800b 0x16c06d8597020e 0xf200fc599029a)) (q (w 0xd60028003125e 0x14442cc805d0a81 0x7c33980350002 0x14a42a08007000a) (w 0xcc00180010a22 0x940084003801e 0xc23280058146 0x1dc04b40078002))) (q (q (w 0x11141d8801d07de 0x3c2c180a90962 0x400184650306 0x29425e4007800e) (w 0x117401284d905ee 0x21fc201400f8146 0x28c0038549001e 0x6000800308ca)) (q (w 0x2001c05b0241 0x20c00040078232 0x4603f8000801f 0x200ec0750001) (w 0x5b4000401f83de 0xd613f80008067 0x201bc3030001 0xad400040398d0a)))) (q (q (q (w 0x10e15b8000807b 0x2022c36b0001 0x8d400040478722 0x16622a80008093) (w 0x202ec1470001 0x8cc00040658622 0x14e029800080cf 0x2036c3b50001)) (q (w 0x58c000406f87d2 0x1d6042800080e7 0x203bc13b0001 0xdbc00040798446) (w 0xbe017800080f7 0x203ec5e10001 0x19dc000407f8cba 0x20e09680008103))) (q (q (w 0xaa000c03b0001 0x8da01dc0c30066 0x1c1cf40858326 0x2263d5842104c6) (w 0x4a00fc01f006d 0x9c2ce40378e6e 0x221400f8476804f 0x7e2c68599124e)) (q (w 0x1022047c0930305 0x963a180bb004a 0x11200cc3f50031 0x23c051809d0322) (w 0x6600c8182808b 0x4ca002c0050961 0x2c2047c38700ca 0x3c0794091823a))))) (q (q (q (q (w 0x224061408f811e 0x1674146803e8127 0x16c00983eb011a 0x23c049803f80d2) (w 0x23a02dc093006e 0xdc02d81d1007e 0x86201bc05b03a2 0xd541a7802d078e)) (q (w 0xdc03181110026 0x7a016c011011e 0x4403281110096 0xb41d986fb03fe) (w 0x64022401f80ee 0x11f40424019803e 0x17c00c402d8146 0x20200cc077003e))) (q (q (w 0x6403a401f8146 0xfe4418000806f 0x64429d83330001 0x12ac2a0854d05f6) (w 0x1ac05340458032 0x199a022c0450012 0x162025c6e90e36 0x16600c80450066)) (q (w 0x14f202dc31d0e31 0x16401d802f022a 0x11403b86c30a9a 0x640c8803e805f) (w 0xfe1978077005e 0x12f41c080510b7d 0x2bc03b88830a32 0xbc03b8037024e)))) (q (q (q (w 0x11601f8009065e 0x554028c0ef0b7d 0x1ac4418519097a 0xcbc01f80090c42) (w 0xbc03b86fb008a 0xbe40f08038807f 0x64400c82590ebe 0x49417c8038808b)) (q (w 0x1cc12c8761055a 0x220c25e40398056 0x1f5c38984b280b3 0x4c441882280bf) (w 0x38402181a50027 0x6403383bf00ba 0xf41a8803b00ee 0xd400d8719084e))) (q (q (w 0x1fc037802d0006 0xfc019802f001e 0x3401340038032 0xfc0178077006e) (w 0x6403d803e801b 0x4e1df80128037 0x10c02380e100a5 0x1e41a88013034a)) (q (w 0x1dc006803b0036 0x6401f8067005e 0xe01f80050006 0x10c2002c0190051) (w 0x10400883e104b2 0x9dc0338077040e 0x3600180050032 0x3400482a101dd))))))) (q (q (q (q (q (w 0x19c23280e9000a 0x12ac00c800304ee 0x474000400d8a9a 0x4e00c8077008a) (w 0x1dc027871300a1 0x1400680130012 0x19c232832f01d2 0x16400c800304ee)) (q (w 0x9dc033832f00ee 0x7fc00680030032 0x160018077000a 0x19c19787950a91) (w 0x1534255801904ee 0x3600180050a8a 0x1dc13288830029 0x6413b8067065e))) (q (q (w 0x16fa009c003001a 0xcbc44185b10116 0x2403b8005001a 0xc13b80670026) (w 0xcbc03b80590032 0x64001827700ce 0x188c03b8091001a 0xc13b8067000a)) (q (w 0x9dc03384650032 0x17a009c0190006 0x188c03b80910222 0xc13b8067000a) (w 0x16009800d0032 0x6413b806708c9 0xc00f8003000a 0x22f41ea85708007)))) (q (q (q (w 0xd04125805a800b 0x444038400d81fa 0x20c39580570012 0xc2a084370a9a) (w 0x5341e280488027 0x15c0be401580ee 0xf2200dc0030032 0x342cb80fd071e)) (q (w 0x35a006c14d085e 0x5340068021072a 0x340118564801b 0x1dc00a80bb0c86) (w 0x2401b80130006 0x1ba406b40158036 0x184026809b0176 0x1dc00a85190332))) (q (q (w 0xac0b0842d0006 0x44400780370026 0x1dc13e8628801f 0x3e01b8013001e) (w 0x81a009c0110049 0x3c21840158082 0x6e03b803703fe 0x1ab428e84f70295)) (q (w 0x6a400a811d01d2 0x6403b80570002 0x6c09c800f0006 0x1dc01b81ff001e) (w 0x1f400980a8801f 0x3e00780a30322 0x4e00986eb0005 0x56283804b0a89))))) (q (q (q (q (w 0x128200dc6710355 0x8626e85910f9a 0x43c1e881690a15 0x994000801b0042) (w 0x5400180190ba6 0x82000c077001e 0x24095808902b2 0x3c00980770002)) (q (w 0xc05b807c8037 0x2400d815a8043 0x1dc00986430002 0xb02000c021001e) (w 0x6402b8087000e 0x400782270006 0x2ec00887428003 0x11bc46c40078006))) (q (q (w 0x56c0188005001a 0xe40b080090256 0x190c00a80170056 0x1c00783510032) (w 0xf92002c0770002 0x15342a4848b052e 0x2637485410a8a 0x23640df846d0c51)) (q (w 0x444004800b0056 0x188c0008007000a 0x7da000c00f00ee 0x160c3218339003a) (w 0x7c009818f0152 0x3c00080a30306 0x154008806c8003 0x180190002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h67 h69 h79 h95 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1628 u64 64) u160 160),Z3079,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u79 (R u69 Z659 69) 79),(R (R Z2005 u111 111) u119 119),Z3895,(R u79 (R u69 Z659 69) 79)⟩,⟨(R u82 Z1012 82),(R (R Z2270 u112 112) u124 124),Z4031,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),Z2647,Z4121,(R u82 Z1325 82)⟩⟩,⟨⟨Z310,Z1763,(R u128 (R u126 Z3217 126) 128),Z310⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2063 u112 112) u120 120),(R Z3916 u124 124),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2331,Z4051,(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z4143,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1836 98),(R (R (R u63 Z3247 63) u64 64) u191 191),Z401⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),(R Z3938 u124 124),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2459 u64 64) u176 176),(R (R Z4070 u96 96) u112 112),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,Z2865,(R Z4165 u124 124),Z1447⟩⟩,⟨⟨Z597,(R u69 Z1894 69),Z3647,Z597⟩,⟨Z952,(R (R Z2219 u111 111) u123 123),Z3995,Z952⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z4103,Z1235⟩,⟨Z1500,Z2965,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u64 64) u188 188),(R u1 Z104 1)⟩,⟨Z713,(R (R Z2010 u111 111) u119 119),Z3902,Z713⟩,⟨Z1051,(R Z2297 u173 173),Z4036,Z1051⟩,⟨(R u82 Z1332 82),(R (R Z2699 u120 120) u124 124),Z4127,(R u82 Z1332 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1778,(R u126 Z3223 126),(R u69 Z330 69)⟩,⟨Z791,Z2093,Z3924,Z791⟩,⟨(R u82 Z1113 82),(R u126 Z2365 126),(R Z4056 u112 112),(R u82 Z1113 82)⟩,⟨Z1399,(R u126 Z2787 126),Z4148,Z1399⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1850,Z3488,(R (R Z509 u66 66) u73 73)⟩,⟨(R u82 Z907 82),Z2166,(R Z3946 u96 96),(R u82 Z907 82)⟩,⟨Z1187,Z2511,(R (R Z4075 u96 96) u120 120),Z1187⟩,⟨(R Z1470 u157 157),(R (R Z2883 u64 64) u184 184),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z615,(R u34 Z1922 34),Z3765,Z615⟩,⟨(R (R Z967 u67 67) u81 81),Z2224,Z4018,(R (R Z967 u67 67) u81 81)⟩,⟨Z1265,Z2603,Z4108,Z1265⟩,⟨Z1512,(R Z3015 u124 124),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u34 (R Z1729 u2 2) 34),(R u63 Z3136 63),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u79 Z751 79),Z2021,Z3907,(R u79 Z751 79)⟩,⟨Z1058,Z2307,(R Z4041 u112 112),Z1058⟩,⟨(R Z1366 u155 155),Z2717,(R Z4131 u124 124),(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R (R Z1795 u67 67) u97 97),(R u63 Z3239 63),(R u79 (R u69 Z340 69) 79)⟩,⟨Z795,(R (R Z2114 u73 73) u97 97),Z3929,Z795⟩,⟨Z1136,(R u63 Z2388 63),Z4060,Z1136⟩,⟨Z1407,(R u63 Z2814 63),(R Z4154 u120 120),Z1407⟩⟩,⟨⟨Z528,Z1880,Z3613,Z528⟩,⟨(R u82 Z914 82),(R Z2192 u171 171),(R Z3952 u112 112),(R u82 Z914 82)⟩,⟨Z1197,(R (R Z2537 u81 81) u97 97),Z4081,Z1197⟩,⟨Z1479,Z2946,Z1479,Z1479⟩⟩,⟨⟨Z628,(R u98 Z1942 98),Z3823,Z628⟩,⟨(R u82 Z997 82),Z2233,Z4023,(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2619 u179 179),(R Z4112 u124 124),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u126 Z1545 126),(R u63 Z3025 63),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1739 98),(R u63 Z3140 63),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R u79 Z772 79) u111 111),Z2041,Z3912,(R (R u79 Z772 79) u111 111)⟩,⟨(R u69 Z1069 69),(R (R Z2326 u111 111) u125 125),(R Z4046 u120 120),(R u69 Z1069 69)⟩,⟨Z1375,Z2732,(R (R Z4137 u112 112) u120 120),Z1375⟩⟩,⟨⟨Z391,(R u98 Z1826 98),(R u63 Z3243 63),Z391⟩,⟨(R u79 Z805 79),(R u34 Z2128 34),Z3934,(R u79 Z805 79)⟩,⟨Z1167,(R u63 Z2399 63),(R Z4065 u96 96),Z1167⟩,⟨Z1428,(R u63 Z2821 63),Z4159,Z1428⟩⟩,⟨⟨Z548,(R u69 Z1887 69),Z3637,Z548⟩,⟨Z938,Z2200,(R Z3957 u120 120),Z938⟩,⟨Z1211,(R u34 (R u18 Z2557 18) 34),Z4093,Z1211⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u69 Z652 69),(R Z1979 u167 167),Z3855,(R u69 Z652 69)⟩,⟨(R u82 Z1007 82),Z2241,Z4027,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),Z4117,(R u82 Z1316 82)⟩,⟨(R u63 Z1562 63),(R u63 Z3035 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1629 u64 64) u160 160),Z3081,(R u1 Z100 1)⟩,⟨(R u79 Z660 79),(R Z2006 u111 111),Z3896,(R u79 Z660 79)⟩,⟨Z1023,(R (R Z2275 u112 112) u124 124),(R Z4032 u124 124),Z1023⟩,⟨(R u82 Z1328 82),Z2652,(R Z4122 u124 124),(R u82 Z1328 82)⟩⟩,⟨⟨Z319,Z1769,(R u128 (R u126 Z3218 126) 128),Z319⟩,⟨Z777,Z2064,Z3918,Z777⟩,⟨(R u82 Z1103 82),Z2333,Z4053,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2753,Z4144,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1837 98),Z3317,Z403⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3943,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2460 u64 64) u176 176),(R Z4072 u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1454,Z2869,Z1454,Z1454⟩⟩,⟨⟨Z608,(R u69 Z1898 69),Z3649,Z608⟩,⟨Z961,(R (R Z2221 u111 111) u123 123),Z4007,Z961⟩,⟨Z1247,(R u98 (R u82 Z2586 82) 98),Z4104,Z1247⟩,⟨Z1501,(R Z2990 u62 62),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u64 64) u188 188),(R (R Z190 u66 66) u67 67)⟩,⟨Z716,Z2011,(R Z3903 u96 96),Z716⟩,⟨(R u69 Z1052 69),(R Z2299 u173 173),Z4038,(R u69 Z1052 69)⟩,⟨Z1341,Z2700,Z4128,Z1341⟩⟩,⟨⟨(R u79 Z334 79),Z1780,(R u126 (R Z3228 u125 125) 126),(R u79 Z334 79)⟩,⟨Z792,Z2096,(R Z3925 u96 96),Z792⟩,⟨(R u82 Z1115 82),(R u126 Z2374 126),Z4057,(R u82 Z1115 82)⟩,⟨Z1400,(R u126 Z2788 126),(R Z4149 u124 124),Z1400⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1852,Z3496,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z909 82),Z2170,Z3949,(R u82 Z909 82)⟩,⟨Z1190,Z2512,(R Z4076 u96 96),Z1190⟩,⟨(R Z1471 u157 157),(R (R Z2884 u64 64) u184 184),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z616,(R u98 Z1932 98),Z3773,Z616⟩,⟨Z970,Z2228,(R Z4019 u96 96),Z970⟩,⟨Z1268,Z2604,Z4109,Z1268⟩,⟨(R u126 Z1533 126),(R u63 Z3019 63),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u98 Z1735 98),(R u63 Z3137 63),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u79 Z752 79),Z2025,Z3908,(R u79 Z752 79)⟩,⟨(R u69 Z1063 69),Z2309,Z4043,(R u69 Z1063 69)⟩,⟨(R Z1367 u155 155),Z2718,(R Z4134 u112 112),(R Z1367 u155 155)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R (R Z1796 u67 67) u97 97),(R u63 Z3240 63),(R u79 (R u69 Z341 69) 79)⟩,⟨Z796,(R (R Z2115 u73 73) u97 97),Z3930,Z796⟩,⟨(R Z1151 u151 151),(R u63 Z2390 63),(R Z4061 u120 120),(R Z1151 u151 151)⟩,⟨Z1412,(R u63 Z2815 63),Z4155,Z1412⟩⟩,⟨⟨Z532,Z1881,Z3632,Z532⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2193 u171 171),Z3954,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1199,(R (R Z2538 u81 81) u97 97),Z4083,Z1199⟩,⟨Z1481,Z2947,Z1481,Z1481⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1944 98),Z3848,(R u79 (R u69 Z646 69) 79)⟩,⟨(R u82 Z998 82),Z2235,Z4024,(R u82 Z998 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2620 u179 179),Z4114,(R (R Z1286 u73 73) u81 81)⟩,⟨(R u126 Z1546 126),(R u63 Z3029 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1742 98),(R u128 (R u126 Z3214 126) 128),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2044,Z3913,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R (R Z2328 u111 111) u125 125),Z4047,(R Z1071 u81 81)⟩,⟨Z1381,(R (R Z2747 u119 119) u125 125),(R Z4138 u112 112),Z1381⟩⟩,⟨⟨Z395,(R u98 Z1827 98),(R u63 Z3244 63),Z395⟩,⟨(R u79 Z808 79),(R u98 Z2145 98),Z3935,(R u79 Z808 79)⟩,⟨(R Z1176 u95 95),Z2446,(R Z4067 u96 96),(R Z1176 u95 95)⟩,⟨(R Z1441 u96 96),(R u63 Z2823 63),(R Z4160 u124 124),(R Z1441 u96 96)⟩⟩,⟨⟨(R u79 Z557 79),(R u69 Z1888 69),Z3639,(R u79 Z557 79)⟩,⟨Z941,Z2205,Z3958,Z941⟩,⟨Z1214,(R u34 (R u18 Z2560 18) 34),(R Z4095 u120 120),Z1214⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u69 Z653 69),(R Z1980 u167 167),Z3857,(R u69 Z653 69)⟩,⟨(R u82 Z1008 82),Z2242,Z4028,(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),(R (R Z2642 u119 119) u123 123),Z4118,(R u82 Z1319 82)⟩,⟨(R u63 Z1566 63),(R u63 Z3036 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1630 u64 64) u160 160),Z3091,(R u1 Z101 1)⟩,⟨(R u69 Z664 69),(R (R Z2008 u111 111) u119 119),Z3900,(R u69 Z664 69)⟩,⟨Z1025,Z2276,Z4034,Z1025⟩,⟨(R u82 Z1329 82),Z2664,(R Z4124 u112 112),(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1770,(R u128 (R u126 Z3219 126) 128),(R u79 (R u69 Z328 69) 79)⟩,⟨Z789,Z2076,Z3922,Z789⟩,⟨(R u82 Z1107 82),(R u126 Z2361 126),Z4054,(R u82 Z1107 82)⟩,⟨Z1394,Z2757,(R Z4146 u120 120),Z1394⟩⟩,⟨⟨Z497,(R u98 Z1839 98),Z3318,Z497⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3944,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2488,(R Z4073 u96 96),Z1182⟩,⟨Z1456,(R (R Z2880 u64 64) u184 184),Z1456,Z1456⟩⟩,⟨⟨Z610,(R u34 Z1910 34),Z3661,Z610⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2222 u111 111) u123 123),(R Z4013 u124 124),(R (R Z964 u67 67) u81 81)⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),(R Z4105 u112 112),Z1248⟩,⟨Z1502,(R u126 Z2997 126),Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u34 (R u1 Z1668 1) 34),(R (R Z3096 u64 64) u188 188),(R u69 (R u65 Z225 65) 69)⟩,⟨Z720,Z2019,Z3904,Z720⟩,⟨Z1053,(R Z2300 u173 173),Z4039,Z1053⟩,⟨(R Z1363 u155 155),Z2705,(R Z4129 u120 120),(R Z1363 u155 155)⟩⟩,⟨⟨(R u79 Z335 79),Z1789,(R u63 Z3237 63),(R u79 Z335 79)⟩,⟨Z793,Z2102,Z3926,Z793⟩,⟨(R u82 Z1120 82),(R u126 Z2375 126),Z4058,(R u82 Z1120 82)⟩,⟨Z1401,(R u63 Z2808 63),(R Z4150 u124 124),Z1401⟩⟩,⟨⟨Z512,Z1866,Z3498,Z512⟩,⟨(R u82 Z910 82),Z2173,Z3950,(R u82 Z910 82)⟩,⟨Z1191,Z2513,(R (R Z4077 u96 96) u124 124),Z1191⟩,⟨(R Z1473 u157 157),Z2912,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z617,(R u98 Z1936 98),Z3774,Z617⟩,⟨(R u18 Z972 18),Z2229,Z4020,(R u18 Z972 18)⟩,⟨Z1274,(R Z2615 u179 179),(R Z4110 u120 120),Z1274⟩,⟨(R u126 Z1535 126),(R u63 Z3023 63),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1736 98),(R u63 Z3138 63),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u79 Z755 79),Z2028,(R Z3909 u112 112),(R u79 Z755 79)⟩,⟨Z1064,(R (R Z2323 u111 111) u125 125),Z4044,Z1064⟩,⟨Z1369,(R Z2722 u181 181),(R Z4135 u112 112),Z1369⟩⟩,⟨⟨(R u69 Z342 69),Z1799,(R u63 Z3241 63),(R u69 Z342 69)⟩,⟨Z797,(R (R Z2116 u73 73) u97 97),(R Z3931 u112 112),Z797⟩,⟨(R Z1153 u151 151),(R u63 Z2394 63),Z4062,(R Z1153 u151 151)⟩,⟨Z1413,(R u63 Z2817 63),(R Z4156 u124 124),Z1413⟩⟩,⟨⟨(R u79 Z544 79),(R u69 Z1882 69),Z3633,(R u79 Z544 79)⟩,⟨Z917,(R Z2195 u171 171),Z3955,Z917⟩,⟨Z1200,(R (R Z2539 u81 81) u97 97),(R Z4085 u112 112),Z1200⟩,⟨Z1490,Z2948,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z647 79),Z1955,Z3849,(R u79 Z647 79)⟩,⟨(R u82 Z999 82),Z2236,(R Z4025 u112 112),(R u82 Z999 82)⟩,⟨(R u18 Z1303 18),Z2624,(R Z4115 u112 112),(R u18 Z1303 18)⟩,⟨(R u63 Z1557 63),(R u63 Z3030 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u126 Z3215 126) 128),(R u69 Z244 69)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2061 u112 112) u120 120),(R Z3914 u120 120),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2329,(R Z4048 u124 124),(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R (R Z4139 u112 112) u124 124),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z398,(R u98 Z1828 98),(R u63 Z3245 63),Z398⟩,⟨Z814,(R u98 Z2148 98),(R Z3936 u120 120),Z814⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2456 u64 64) u176 176),(R Z4068 u96 96),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1442 u96 96) u124 124),(R u63 Z2824 63),(R Z4162 u120 120),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1892,Z3642,(R (R Z562 u67 67) u73 73)⟩,⟨Z948,Z2211,(R Z3959 u124 124),Z948⟩,⟨(R (R Z1230 u96 96) u120 120),(R u34 (R u18 Z2561 18) 34),Z4097,(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z654,(R Z1982 u167 167),Z3866,Z654⟩,⟨(R u82 Z1009 82),Z2253,Z4029,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),(R (R Z2645 u119 119) u123 123),Z4119,(R u82 Z1322 82)⟩,⟨(R u63 Z1568 63),(R u63 Z3037 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z1631 u64 64) u160 160),(R (R Z3092 u64 64) u188 188),(R u1 Z103 1)⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),Z3901,Z671⟩,⟨Z1038,Z2282,(R Z4035 u96 96),Z1038⟩,⟨(R u82 Z1331 82),Z2683,Z4126,(R u82 Z1331 82)⟩⟩,⟨⟨(R u69 Z329 69),Z1777,(R u126 Z3222 126),(R u69 Z329 69)⟩,⟨Z790,Z2091,Z3923,Z790⟩,⟨(R u82 Z1109 82),(R u126 Z2363 126),Z4055,(R u82 Z1109 82)⟩,⟨Z1395,(R Z2778 u62 62),Z4147,Z1395⟩⟩,⟨⟨Z498,(R u98 Z1841 98),Z3328,Z498⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),Z3945,(R u82 Z906 82)⟩,⟨Z1184,Z2499,(R Z4074 u96 96),Z1184⟩,⟨(R Z1469 u157 157),(R (R Z2881 u64 64) u184 184),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z613,(R u34 Z1911 34),Z3756,Z613⟩,⟨(R (R Z966 u67 67) u81 81),Z2223,Z4017,(R (R Z966 u67 67) u81 81)⟩,⟨Z1262,Z2594,Z4107,Z1262⟩,⟨Z1503,(R u126 Z2998 126),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),(R u69 (R u65 Z226 65) 69)⟩,⟨Z722,Z2020,Z3906,Z722⟩,⟨(R u69 Z1057 69),(R Z2302 u173 173),Z4040,(R u69 Z1057 69)⟩,⟨(R Z1364 u155 155),Z2708,Z4130,(R Z1364 u155 155)⟩⟩,⟨⟨Z336,(R (R Z1794 u67 67) u97 97),(R u63 Z3238 63),Z336⟩,⟨Z794,(R (R Z2112 u73 73) u97 97),Z3928,Z794⟩,⟨Z1129,(R u63 Z2385 63),Z4059,Z1129⟩,⟨Z1404,(R u63 Z2811 63),Z4153,Z1404⟩⟩,⟨⟨Z522,(R Z1877 u5 5),Z3506,Z522⟩,⟨(R u82 Z912 82),(R Z2191 u171 171),Z3951,(R u82 Z912 82)⟩,⟨Z1192,Z2525,Z4079,Z1192⟩,⟨Z1478,(R Z2938 u185 185),Z1478,Z1478⟩⟩,⟨⟨Z618,(R u98 Z1937 98),Z3813,Z618⟩,⟨(R u18 Z981 18),Z2230,Z4022,(R u18 Z981 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2616 u179 179),Z4111,(R (R Z1282 u73 73) u81 81)⟩,⟨(R u126 Z1536 126),(R u63 Z3024 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u98 Z1737 98),(R u63 Z3139 63),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R u79 Z771 79) u95 95),Z2031,Z3911,(R (R u79 Z771 79) u95 95)⟩,⟨(R u69 Z1065 69),(R (R Z2325 u111 111) u125 125),Z4045,(R u69 Z1065 69)⟩,⟨Z1370,(R Z2726 u181 181),(R Z4136 u112 112),Z1370⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1813 34),(R u63 Z3242 63),(R u79 Z346 79)⟩,⟨(R u79 Z804 79),Z2117,Z3933,(R u79 Z804 79)⟩,⟨(R Z1154 u151 151),(R u63 Z2396 63),(R Z4063 u124 124),(R Z1154 u151 151)⟩,⟨Z1423,(R u63 Z2820 63),(R Z4158 u120 120),Z1423⟩⟩,⟨⟨(R u79 Z545 79),Z1886,Z3635,(R u79 Z545 79)⟩,⟨Z935,(R Z2196 u171 171),Z3956,Z935⟩,⟨Z1202,(R u34 (R u18 Z2551 18) 34),Z4091,Z1202⟩,⟨(R Z1494 u95 95),Z2958,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z648 79),Z1958,Z3854,(R u79 Z648 79)⟩,⟨(R u82 Z1000 82),Z2240,Z4026,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),Z2636,Z4116,(R u18 Z1306 18)⟩,⟨(R u63 Z1560 63),(R u63 Z3031 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨Z300,Z1746,(R u128 (R u126 Z3216 126) 128),Z300⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2062 u112 112) u120 120),Z3915,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2330,(R Z4050 u96 96),(R u18 Z1089 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4142,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z399,(R u98 Z1829 98),(R u63 Z3246 63),Z399⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2151 98),Z3937,(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2458 u64 64) u176 176),(R Z4069 u96 96),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u63 Z2826 63),(R (R Z4163 u120 120) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z565,(R u69 Z1893 69),Z3644,Z565⟩,⟨Z950,(R (R Z2217 u111 111) u123 123),Z3985,Z950⟩,⟨(R (R Z1234 u96 96) u120 120),(R u98 (R u82 Z2577 82) 98),(R Z4099 u124 124),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),(R Z1983 u167 167),Z3868,(R u79 (R u69 Z658 69) 79)⟩,⟨(R u82 Z1011 82),Z2258,(R Z4030 u120 120),(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),(R Z4120 u120 120),(R u82 Z1323 82)⟩,⟨(R u63 Z1571 63),Z3042,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
