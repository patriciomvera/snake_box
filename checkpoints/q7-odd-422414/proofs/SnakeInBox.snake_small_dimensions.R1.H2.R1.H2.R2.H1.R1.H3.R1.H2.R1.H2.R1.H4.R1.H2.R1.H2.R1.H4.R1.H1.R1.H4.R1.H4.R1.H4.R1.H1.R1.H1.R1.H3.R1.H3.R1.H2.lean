import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138552827412566) (lf 155655) (lf 155655)) (lf 7046897705) (lf 63228026183699) (lf 3211577)) (node (lf 87420906365067) (lf 106114751783081) (lf 121510733389981) (lf 3178869)) (node (lf 711652314142883974) (lf 136902151184537) (lf 1941613) (lf 131951865233436)) (node (lf 1288046537603203086) (lf 1679561) (lf 2072819) (lf 14362001462))) (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 5839151175) (lf 3293509)) (node (lf 97316511015049) (lf 8855301943827497287824) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 32437673631771) (lf 35738222026805) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 53328528793617) (lf 7047028807) (lf 16980549821) (lf 123157785346106))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 16711950549) (lf 3490139)) (node (lf 10134659219) (lf 12685058227) (lf 2007269) (lf 136349106503696)) (node (lf 120407194837147) (lf 106115557073053) (lf 7718199347) (lf 15033720928)) (node (lf 1368227) (lf 7315496973) (lf 3457297) (lf 128655746220096))) (node (node (lf 112710479093899) (lf 1450033) (lf 14698569883) (lf 3342697)) (node (lf 1237015) (lf 1515577) (lf 132506789404873) (lf 131951596797976)) (node (lf 103914386186389) (lf 12953551024) (lf 991335) (lf 11677491246)) (node (lf 1368103) (lf 7584096337) (lf 3227941) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 8043744303020015894674) (lf 3506491)) (node (lf 96217938927759) (lf 132504104607919) (lf 139103322218701) (lf 3252619)) (node (lf 10330428900450345598996) (lf 1116994424494424216) (lf 110016382146554406048989228) (lf 10940039198)) (node (lf 10671571094) (lf 1876173) (lf 1990891) (lf 1876022))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 14430134423) (lf 3359055)) (node (lf 792713258540826760) (lf 32439284424723) (lf 1859683) (lf 9664118800)) (node (lf 50031738724379) (lf 68723570860085) (lf 132507057660081) (lf 11678277678)) (node (lf 53328528777241) (lf 13490512009) (lf 3187075) (lf 128655343566906))) (node (node (node (lf 9597722763) (lf 133057014022256) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 15101141145) (lf 3408225)) (node (lf 12013723795) (lf 16443187381) (lf 128108608643239) (lf 10939990040)) (node (lf 120407060603019) (lf 9298023808194401697964) (lf 2007157) (lf 15704342563)) (node (lf 368681) (lf 14027432077) (lf 3522841) (lf 138551351017536))) (node (node (lf 918828891648401546) (lf 62126769446959) (lf 68725987057755) (lf 3506539)) (node (lf 47830836387863) (lf 66524816023607) (lf 136905372803241) (lf 86871887822876)) (node (lf 103914386137229) (lf 614467) (lf 942167) (lf 123156980039726)) (node (lf 56628540203047) (lf 132506252353741) (lf 3211559) (lf 16644595832)))) (node (node (node (node (lf 1597579) (lf 136354072559706) (lf 1597579) (lf 1597579)) (lf 12416524425) (lf 1745107) (lf 3408193)) (node (lf 783705509597364358) (lf 132503030833297) (lf 139103053652125) (lf 3375485)) (node (lf 101715094462601) (lf 1414163272303001642) (lf 139104396091597) (lf 13087522846)) (node (lf 18144022470681) (lf 6912925767) (lf 1925307) (lf 16241279030))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 16711868629) (lf 3539279)) (node (lf 1204243) (lf 1089970077883973778) (lf 8929278099347788546210) (lf 117657408552976)) (node (lf 50029859659787) (lf 68723839311901) (lf 132506722107568) (lf 12483584058)) (node (lf 35736342700049) (lf 1908937) (lf 3293443) (lf 138550948364346))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 1008923978503880856) (lf 3539297)) (node (lf 15944596496403) (lf 9002857885867424759956) (lf 127558852821158) (lf 105563317338136)) (node (lf 120407194820747) (lf 1581121) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 1482915) (lf 8707854109071898132620) (lf 3522845) (lf 14631329882))) (node (node (lf 1140973575) (lf 62125695672337) (lf 68725718605853) (lf 3342701)) (node (lf 47832447049751) (lf 66524816023593) (lf 59930564976683) (lf 105563585773596)) (node (lf 990895282651873428) (lf 1663171) (lf 712759) (lf 131953073193006)) (node (lf 127005338427527) (lf 123709085524113) (lf 3408175) (lf 123159664394326)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1745045) (lf 3522881)) (node (lf 82209907429036952849072136) (lf 132504104607889) (lf 9298154428528259072156) (lf 3506557)) (node (lf 12416393365) (lf 12685107371) (lf 9298240007368016167084) (lf 15369224222)) (node (lf 18144022437905) (lf 127008023060679) (lf 1711436585663037532) (lf 12482797626))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 11879686315) (lf 15101255833) (lf 3342675)) (node (lf 5570224147) (lf 7852204085) (lf 958565) (lf 126453501706256)) (node (lf 85231410240267290920763402) (lf 139101174472891) (lf 7852679219) (lf 14362632278)) (node (lf 319523) (lf 129207314784459) (lf 3514795) (lf 119859653066816))) (node (node (lf 9887797121271134789642) (lf 96768768688294) (lf 1558296054712647754) (lf 3342691)) (node (lf 99516339658901) (lf 3691405351) (lf 66528037642343) (lf 123155503644696)) (node (lf 33537051025429) (lf 1441187618644951072) (lf 9150688575524852891828) (lf 16912449571)) (node (lf 1482925) (lf 183623811121166) (lf 3490079) (lf 15435874371))) (node (node (lf 2080497675) (lf 62126769446929) (lf 123709890978005) (lf 3457393)) (node (lf 87421443301511) (lf 136902151184565) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 1302559) (lf 11953940565911115726914) (lf 16712114409) (lf 12482723894)) (node (lf 3288670247) (lf 1080987069898653840) (lf 3162419) (lf 128657222615126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159932829786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 102158438002440724053245970) (lf 3359035)) (node (lf 96216999387275) (lf 97318524493969) (lf 139103053766813) (lf 3277173)) (node (lf 963853893275631750) (lf 136901614182553) (lf 68727060930667) (lf 133051376877596)) (node (lf 87421577519247) (lf 1745097) (lf 2072811) (lf 14630469686))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 47834326425623) (lf 3342661)) (node (lf 114910844559503) (lf 8855301943827363070096) (lf 193520556703776) (lf 86871082516496)) (node (lf 50029859676187) (lf 35738222026797) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 53330676293663) (lf 7047094345) (lf 16980484317) (lf 12483076154))) (node (node (node (lf 5033271307) (lf 133056611369066) (lf 5033271307) (lf 5033271307)) (lf 11879686285) (lf 15101239449) (lf 3539291)) (node (lf 10403094675) (lf 12148170901) (lf 1892455) (lf 138548129792016)) (node (lf 102814874558611) (lf 139101174472877) (lf 16443662563) (lf 1876131)) (node (lf 1400995) (lf 14027432139) (lf 3522833) (lf 131954281152576))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 990912328639266970) (lf 3359083)) (node (lf 17044108140563) (lf 35737953558581) (lf 132506789404841) (lf 133051108442136)) (node (lf 121506572230805) (lf 12953518256) (lf 991319) (lf 13087653934)) (node (lf 30239724216359) (lf 6510223377) (lf 3260709) (lf 16241279043)))) (node (node (node (node (lf 1597575) (lf 128657491050586) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 8929206032956583854226) (lf 3522875)) (node (lf 96217938911371) (lf 132503030849681) (lf 123709890863261) (lf 3449251)) (node (lf 10330428900450345598984) (lf 1531963) (lf 110016824868412175078228012) (lf 10603642910)) (node (lf 10671571086) (lf 1026937276964864194) (lf 1990875) (lf 15435874358))) (node (node (node (lf 11208351879) (lf 16107044965) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 14430036119) (lf 3408207)) (node (lf 936828446616682632) (lf 63225878470707) (lf 106994141352965631956762658) (lf 102264245534736)) (node (lf 32437673615379) (lf 68723570860077) (lf 132506990739664) (lf 442403)) (node (lf 35736342732817) (lf 1712329) (lf 3195139) (lf 131953878499386))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 16711950489) (lf 3473761)) (node (lf 14161207443) (lf 12685058197) (lf 128108608413863) (lf 95667712540696)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 68727329415221) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 3244315) (lf 14362001475))) (node (node (lf 1171471) (lf 62125695688721) (lf 53332555816989) (lf 3539307)) (node (lf 47832447000599) (lf 66524279136281) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 121508719730829) (lf 680003) (lf 942135) (lf 15369355310)) (node (lf 56628003266567) (lf 123709085556881) (lf 3244331) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 14832804051) (lf 3440961)) (node (lf 1187857) (lf 106114751733905) (lf 9298167940976811344076) (lf 3391869)) (node (lf 10268893321) (lf 1414163272303001626) (lf 139104396091565) (lf 117658348077086)) (node (lf 18144022470673) (lf 5839052807) (lf 1794235) (lf 16643981366))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 14430150809) (lf 3162451)) (node (lf 1812111379) (lf 3825639475) (lf 827491) (lf 119856431841296)) (node (lf 50031738740763) (lf 106115557187765) (lf 1990771) (lf 12886237248)) (node (lf 53328528744465) (lf 1646729) (lf 3326211) (lf 12885450816))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 1117010369560772760) (lf 3162467)) (node (lf 46731190542357) (lf 3825655859) (lf 127558852591782) (lf 13087473688)) (node (lf 120409073901723) (lf 1441187618913452080) (lf 139104933028083) (lf 16241680498)) (node (lf 1417385) (lf 5436432399) (lf 3359007) (lf 15033172035))) (node (node (lf 25840603766799) (lf 35737416572945) (lf 68725987057749) (lf 3285391)) (node (lf 84023517546404981246148614) (lf 66524816023577) (lf 1630362445917470794) (lf 13087506460)) (node (lf 990895282651873420) (lf 1728707) (lf 13798705061769037660214) (lf 133052584837166)) (node (lf 783718705347707014) (lf 132505178546321) (lf 3457327) (lf 14362124374)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 16443482325) (lf 3547567)) (node (lf 79724190736521) (lf 8855301943827497320616) (lf 1843297) (lf 3539325)) (node (lf 12416393353) (lf 12550758555) (lf 8855504637150434525356) (lf 126454441230366)) (node (lf 35736342749209) (lf 127008023044231) (lf 1711436585663037500) (lf 13087752250))) (node (node (node (lf 92919001391241) (lf 133056342933606) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 16711868617) (lf 3359067)) (node (lf 3422773267) (lf 4094074901) (lf 1876195) (lf 128652524994576)) (node (lf 87421711769747) (lf 103916399665309) (lf 64329148424243) (lf 14630469667)) (node (lf 352291) (lf 1053962173196812426) (lf 3547567) (lf 123158187999296))) (node (node (lf 86321394720907) (lf 96768768688270) (lf 1558296054712647706) (lf 3178857)) (node (lf 117108525703317) (lf 3691405335) (lf 66528037642313) (lf 15369175064)) (node (lf 85837127663781805736280084) (lf 106115490054320) (lf 9298262528114529304756) (lf 16912769148)) (node (lf 1876141) (lf 183623408467982) (lf 3522847) (lf 15436636262))) (node (node (lf 2080497671) (lf 106114751783085) (lf 123709890977997) (lf 3482023)) (node (lf 118208171548823) (lf 136901614280857) (lf 15906726115) (lf 15369207836)) (node (lf 1288047087694594070) (lf 1646787) (lf 16712114361) (lf 12885426230)) (node (lf 3825541159) (lf 1080987069898621072) (lf 3277107) (lf 131955757547606))))) (node (node (node (node (node (lf 1138823) (lf 14630559834) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 133605361377491) (lf 3391803)) (node (lf 87420906365063) (lf 132503030849705) (lf 139103322218709) (lf 3342709)) (node (lf 963857191810515078) (lf 864792845361676440) (lf 68726792478765) (lf 136349911810076)) (node (lf 87421510402190) (lf 1876169) (lf 2072795) (lf 15033172022))) (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 5839151127) (lf 3211591)) (node (lf 97316510998665) (lf 1466419) (lf 15101305041) (lf 10939924496)) (node (lf 50029725442067) (lf 35738222026781) (lf 1657386792527724592) (lf 138549069316126)) (node (lf 18143888220177) (lf 7047028745) (lf 1139544861982818492) (lf 15369453626))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 16711852185) (lf 3318163)) (node (lf 12013707411) (lf 12685090997) (lf 7047274535) (lf 85772107743256)) (node (lf 120407060603027) (lf 139101174472861) (lf 16309313747) (lf 15435874339)) (node (lf 1466531) (lf 14832771277) (lf 3211543) (lf 133053792796736))) (node (node (lf 112710479126669) (lf 62125695688745) (lf 1810525) (lf 3391851)) (node (lf 17044108140551) (lf 35737953558569) (lf 136904835915945) (lf 136349643374616)) (node (lf 103914386186381) (lf 106115490054320) (lf 991287) (lf 117659421818926)) (node (lf 56628003282983) (lf 7583965201) (lf 3309861) (lf 16241942642)))) (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 7852433491) (lf 3350935)) (node (lf 96217938911367) (lf 106114751766673) (lf 139103322218653) (lf 3187075)) (node (lf 84122774184073) (lf 33539064487963) (lf 110016824881924623227781164) (lf 102265185058846)) (node (lf 10671538318) (lf 1630279) (lf 1990843) (lf 15704342582))) (node (node (node (lf 13355835527) (lf 16108003440) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 118211594469526) (lf 3457359)) (node (lf 936845489248256140) (lf 92487031301390908245950482) (lf 133606435250403) (lf 105562780467216)) (node (lf 50029859659795) (lf 68723570860061) (lf 132506990739632) (lf 1335350)) (node (lf 53328528777233) (lf 15638077641) (lf 3227907) (lf 133053390143546))) (node (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 16711753881) (lf 3490145)) (node (lf 12013756563) (lf 16443220149) (lf 127008828350631) (lf 10200989720)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 68727597867093) (lf 16107044899)) (node (lf 1384611) (lf 14832738445) (lf 3375389) (lf 14362894422))) (node (node (lf 1140973579) (lf 35737416605713) (lf 68725718605909) (lf 3244397)) (node (lf 30238650327059) (lf 35737953542169) (lf 1925227) (lf 10469425180)) (node (lf 846763051944411276) (lf 811075) (lf 843863) (lf 126455514972206)) (node (lf 88859811120682653817520134) (lf 132505178579089) (lf 3309867) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 15033213024) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 1810645) (lf 3473729)) (node (lf 44533509398541) (lf 132504104607913) (lf 9298167940976811344028) (lf 3416479)) (node (lf 12416393367) (lf 1414163272302936090) (lf 132507057627309) (lf 119857371365406)) (node (lf 35736342749213) (lf 6912794631) (lf 1135040162709586106) (lf 16912449590))) (node (node (node (lf 22541666230281) (lf 16913309820) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 15101255881) (lf 3277139)) (node (lf 1812127763) (lf 4094074931) (lf 860261) (lf 123154966773776)) (node (lf 50031738707987) (lf 106115557187757) (lf 7852679267) (lf 1597603)) (node (lf 53330676293657) (lf 7181393995) (lf 3350935) (lf 13087801408))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 1117015867118911640) (lf 3195235)) (node (lf 86321931657363) (lf 3825655847) (lf 127008761233574) (lf 117657945423896)) (node (lf 8043618171440365453450) (lf 1441187618913452064) (lf 136905641320661) (lf 16643981347)) (node (lf 1482921) (lf 183623811153990) (lf 3408159) (lf 15033983072))) (node (node (lf 2080514063) (lf 62126769446953) (lf 68725987057741) (lf 3375473)) (node (lf 87421443301523) (lf 94300641405253634983526424) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 1859779) (lf 2039929) (lf 136351119769646)) (node (lf 1035920284480454790) (lf 132506252353681) (lf 3506479) (lf 15369683030)))) (node (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 14832803989) (lf 3178821)) (node (lf 97316511015053) (lf 8855234388183685070992) (lf 193520556802128) (lf 3383707)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 9298226494919463764140) (lf 128653464518686)) (node (lf 53328528793625) (lf 963880284776317062) (lf 1711436585662906428) (lf 117660227125306))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 14430052505) (lf 3391835)) (node (lf 5570256915) (lf 7852171285) (lf 1908965) (lf 131951059927056)) (node (lf 87421711769739) (lf 106115557138589) (lf 7718330451) (lf 14631067738)) (node (lf 417827) (lf 1679437) (lf 3383707) (lf 15369502784))) (node (node (lf 95117487743115) (lf 96768768655502) (lf 1558296054712582170) (lf 3211625)) (node (lf 954862087250813074) (lf 3691307031) (lf 108807751456828358694338600) (lf 126454038577176)) (node (lf 85837127663781805736280076) (lf 106115490054320) (lf 9298276040562678857908) (lf 11677384750)) (node (lf 1876149) (lf 1712209) (lf 3178789) (lf 15705071722))) (node (node (lf 3154239495) (lf 97318524526737) (lf 123709890977949) (lf 3506545)) (node (lf 118208171532435) (lf 106115288604825) (lf 15906726059) (lf 126454307012636)) (node (lf 1288047087694594062) (lf 1679555) (lf 16712016057) (lf 548918)) (node (lf 7046766631) (lf 1728595) (lf 3309875) (lf 133055269191766))))) (node (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 133605092909203) (lf 3473723)) (node (lf 96216999387271) (lf 106114751783057) (lf 123709890928797) (lf 3211639)) (node (lf 1253401) (lf 1116998273120764072) (lf 68727060930605) (lf 138548935098396)) (node (lf 87421510402190) (lf 1745101) (lf 2072763) (lf 827446))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 14430134471) (lf 3342663)) (node (lf 114910844559501) (lf 32439284441139) (lf 15101296848) (lf 95667175669776)) (node (lf 32437539397643) (lf 68723839311931) (lf 1657386792259289136) (lf 11677319203)) (node (lf 35736342732825) (lf 1646791) (lf 3162371) (lf 126456320278586))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 16711950537) (lf 3375457)) (node (lf 10403111059) (lf 12416622741) (lf 128108608643271) (lf 86871619387416)) (node (lf 102814874558603) (lf 139100905906333) (lf 1099011914909499570) (lf 15436374118)) (node (lf 1859747) (lf 15906513101) (lf 3424537) (lf 136352327729216))) (node (node (lf 112711552966797) (lf 35737416622097) (lf 53332555817045) (lf 3457387)) (node (lf 30238650343447) (lf 35737953558553) (lf 136905372803273) (lf 138548666662936)) (node (lf 121506572230797) (lf 581699) (lf 942183) (lf 119858445107246)) (node (lf 30239724199943) (lf 62128917192721) (lf 3326245) (lf 16643981379)))) (node (node (node (node (lf 1335435) (lf 133055537627226) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 7852433429) (lf 3375425)) (node (lf 711647915559436422) (lf 132504104607917) (lf 139103053717661) (lf 3219847)) (node (lf 10268893333) (lf 33539064422427) (lf 132507057873101) (lf 105563719991326)) (node (lf 87421510402190) (lf 4899528711) (lf 1925339) (lf 16107044918))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 15101255893) (lf 3490127)) (node (lf 936845489248239752) (lf 837768498751226002) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 32437673615371) (lf 68723839311925) (lf 132506990543024) (lf 12482723875)) (node (lf 53330676293661) (lf 14027399305) (lf 3260675) (lf 136351925076026))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 1117015867253227720) (lf 3514795)) (node (lf 1220629) (lf 16443154581) (lf 127558852821190) (lf 102264782405656)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 68727597867061) (lf 16107462768)) (node (lf 1417379) (lf 15906480269) (lf 3391773) (lf 14630469699))) (node (node (lf 17043571204103) (lf 62126769446957) (lf 68725718605901) (lf 3260781)) (node (lf 30238650327047) (lf 35737953443865) (lf 59930565173291) (lf 102265050841116)) (node (lf 990878240020267148) (lf 1630403) (lf 843831) (lf 128654538260526)) (node (lf 127005338443943) (lf 132506252353737) (lf 3359023) (lf 119861129461846)))) (node (node (node (node (lf 873787397950750854) (lf 15369764960) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747504683) (lf 2007253) (lf 3506497)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 9298167940976811278492) (lf 3473789)) (node (lf 101715094446217) (lf 1414162721943142426) (lf 139104127393965) (lf 123155906297886)) (node (lf 53328528793629) (lf 98531217821732469624815622) (lf 2072701) (lf 105565599039546))) (node (node (node (lf 84122371432583) (lf 128658296356966) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 16711950551) (lf 3293523)) (node (lf 3422740499) (lf 4094107701) (lf 893029) (lf 15369109520)) (node (lf 50031738707979) (lf 106115557187741) (lf 7852679251) (lf 14362001443)) (node (lf 53330676293649) (lf 58829979607051) (lf 3482023) (lf 117660629778496))) (node (node (lf 13624500363) (lf 97318524477583) (lf 1794139) (lf 3309923)) (node (lf 99516339626131) (lf 3825655831) (lf 1908841) (lf 119856968712216)) (node (lf 1286173) (lf 1441187618913386528) (lf 136905641320629) (lf 16644333688)) (node (lf 1876137) (lf 183623811153934) (lf 3473695) (lf 1876163))) (node (node (lf 3154255887) (lf 62125695639569) (lf 68725987057693) (lf 3408241)) (node (lf 118207768879251) (lf 106115288703129) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 990895282651824268) (lf 696393) (lf 8121131065) (lf 138550143057966)) (node (lf 1384489) (lf 1008921229187940496) (lf 3522863) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 133055940280416) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 1761367) (lf 3227973)) (node (lf 114908697059469) (lf 8855301943827497320592) (lf 193520556802080) (lf 83572547584016)) (node (lf 1269787) (lf 1548349) (lf 1974385) (lf 131951999451166)) (node (lf 35736342749201) (lf 1035937878814244998) (lf 1711436585126035516) (lf 119859250413626))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 16711868569) (lf 3473755)) (node (lf 5570453523) (lf 12416622771) (lf 1941733) (lf 133050571571216)) (node (lf 102815008792731) (lf 139101174472885) (lf 7718330419) (lf 15033172003)) (node (lf 811043) (lf 7315628109) (lf 3195149) (lf 126456722931776))) (node (node (lf 112709673787531) (lf 96218677297294) (lf 1558295504352788506) (lf 3309929)) (node (lf 954862087519248530) (lf 11437233557518980268054) (lf 136905372803303) (lf 128653061865496)) (node (lf 86322065875085) (lf 12953551032) (lf 991347) (lf 105564793733166)) (node (lf 1026919682631073954) (lf 6510223433) (lf 3195173) (lf 16107044931))) (node (node (lf 3154370575) (lf 132503030849709) (lf 121510733455517) (lf 3539313)) (node (lf 118208171532423) (lf 136902151184553) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 1288047087694561294) (lf 1745091) (lf 136905574121656) (lf 1597494)) (node (lf 3825606697) (lf 63228026216531) (lf 3359031) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215635a826b0ed1 0x215e13582790ebd 0x215c35382690d59 0x21661f083d490af) (w 0x174a42dc3ab0715 0x217630785d38d3a 0xd5a42fc69d0c1d 0x4cc0bd486190ba)) (q (w 0x18662dd861890c7 0x17641ac85b90c2d 0x219e09987a090cb 0xe2a434c4ad099d) (w 0x1a742f7486b887a 0x21b60d184a28bdf 0x180a437c5d30c8d 0x82427546038d3a))) (q (q (w 0x21ce34e867490e3 0x19b22edc5bb0bb5 0xde4285861f0d12 0x187e2f786748a17) (w 0x175a336c26906b1 0x128a43ac5f30cf6 0x5f243bc3e70366 0x21ee0d188798266)) (q (w 0x21f62b185710f25 0x21f43ff85650f01 0x15842b2878a90ff 0x1e4c2b7883c9103) (w 0x87412848819102 0x68c0cf86b49107 0x17e634685f8910b 0x221e0e582ad0bba)))) (q (q (q (w 0x166a444c32706a5 0x14b2445c54f0652 0xfa446c531078e 0x21d40be4025804a) (w 0x674073817e911f 0x224e15f82ae9123 0x77a44ac6030c1d 0x1a54324489785ee)) (q (w 0x3ec0c648998d26 0x62407d87809137 0x1f3439c8016913b 0x2286327864c913f) (w 0x229625088a38c2e 0x18ba316c67b0c59 0x229e2fa862f8c9e 0x1842454c86f0941))) (q (q (w 0x18ea455c6930d2a 0x22be32388ad8d3a 0x1822458c34502ed 0x1a5430248b38b72) (w 0x190245bc5d5116b 0x1cf400b48b39166 0x22b4348473d8fa2 0x1d6c3f680168fa3)) (q (w 0x1ed439980169173 0x1d043ea80168e67 0x1e6c39880168e83 0x1e6e09d813d0e63) (w 0xd7c1b18241069d 0x1224242838a9177 0x12261228360890b 0x21aa44bc2fd112d))))) (q (q (q (q (w 0x228c1ab486b8866 0x17ce2db85f2917b 0xe2c3a1c743002d 0x17fe34e85fe917f) (w 0x230629385bb0cfd 0x1dea461c0c70209 0x1c4a462c7b70ae2 0x5a463c70b0ae2)) (q (w 0x17da464c77f0e5a 0x89412d48cb8b76 0x233e13d8360919b 0xba43ff48d18686) (w 0x1e523ffc7b70f02 0x1a5434948d38ae2 0x16e62dc85d891ab 0x1e143dd82e91041))) (q (q (w 0x1fc42b188208bb3 0x1ddc13d81de91af 0x225a46cc8350eb6 0x1de43c4872d066a) (w 0x236414087768e5b 0x1fd439c81de912f 0x20d43ad81de8e73 0x10e4225887e8eb7)) (q (w 0x1c2c2b2872291b3 0x72c2da85e691b7 0x179e045818a8b6b 0x52c46ec0f50311) (w 0x2386045818e91bf 0x238e1b783730859 0x23963bd85650f8d 0x239e3c285651041)))) (q (q (q (w 0xd72474c5710f09 0x5340c448eb8512 0x23be34e862891db 0x23ce1ec88f18c8e) (w 0x213247ac6950c79 0x213247bc83f09be 0x175a47cc7770512 0x23f61ec88fb8c5a)) (q (w 0x23fe3fd84df0fed 0x1c1a480c28f06c1 0x5fa481c327064a 0x1d8c00b490590ca) (w 0x12040b747298e52 0x94c43a817e8ec7 0x12f4260857e920f 0xeac1d885309213))) (q (q (w 0x24362db86789217 0x1be441184711005 0x1a7634e8662921f 0x2446196821d0629) (w 0x244e0e981d90611 0xc1a48ac0fb0311 0xd5248bc1d303b2 0x1a7434849199156)) (q (w 0x247609d81889237 0x1fea48fc2c5069d 0x1472490c3dd0a5e 0x22541894923897e) (w 0x1a342d3492586aa 0x249e0e580030bba 0x952494c2610a5d 0x28408e492b843a)))))) (q (q (q (q (q (w 0x37e20c80de925b 0x169e2d485a70005 0x19da2d4c66309ed 0x16f42d4466391aa) (w 0x16f60a687408b53 0x17c2497c2390451 0x181630289318d2a 0xba617382e90dc9)) (q (w 0x1dd2499c8950629 0x1de249ac7af043a 0x16ec305493785ce 0x182e19686f68b77) (w 0x18a249cc6030d21 0x21ce293862990e6 0x16de33c85b70c29 0x181c333c67b0ccd))) (q (q (w 0x8ec120825a8cf3 0x24f6101825a9277 0x13da49fc2ab0625 0x19e418a4941843a) (w 0x1a54332467989ee 0x14a6294851a9287 0x199230fc61f04a1 0x1a3431946659262)) (q (w 0x2ba30ec61d0c67 0x99c35e49318766 0x93413489458ee2 0x251642b8944928f) (w 0x1f1a4a4c5030b3d 0x140c29242eb85d6 0x253623d838a9297 0xe2a4a7c32d0de1)))) (q (q (q (w 0x5340c74951882a 0x255620b838a92a7 0x255e21784350715 0x24a24acc4470715) (w 0x11e44a649298a02 0xa840e9829e88f3 0xa861248488853f 0x5a244c8c10bed)) (q (w 0xd822fbc6d30d92 0x2aa364c363058a 0x2040568293007e 0xabc160835e9183) (w 0xaa449348939126 0x73400b42a9854e 0xd7c1058308839b 0xfbc1c5494d86c2))) (q (q (w 0x256e040818a87df 0x114a4aec34102ed 0x632229c381070e 0x129a4afc18b018e) (w 0x4a437a49618756 0x12ec25749638fde 0x25961d3839c895f 0x125a45ec8bd093d)) (q (w 0x128a24ac495070e 0x193c33e449787ce 0x25a6143825a92cf 0x25ae0bd886f093d) (w 0x5f24b6c6950ba9 0x67c189896f916e 0xfac2534971864e 0x25d6198835492e7))))) (q (q (q (q (w 0x14b228ec3cb0a39 0x23c424e4977852a 0x13ca4bcc3e107ae 0xea401f497b8a06) (w 0xea61088027804e 0x18f24bec4df0a61 0x1174431863d92da 0x110c1c5496d8266)) (q (w 0x11044ac497f8892 0xfbe1f483ee92b3 0x26061da812308b9 0x14c429582450a39) (w 0x14b428a838a9307 0x21bc25149859216 0xf8c4c4c17d130f 0x4840bd498b80ea))) (q (q (w 0x1a7c0c986c4931b 0x2b4010803e931f 0x11a422e4991815e 0x24f649e825e9327) (w 0x116c4cac8af093d 0x19364b3864c932f 0x62a4b3c3e10a49 0xf8425049998282)) (q (w 0x267604081849337 0x128c4cfc8f107a9 0x261e4c3817a9343 0x1dc24d1c3e10a41) (w 0xd141af49a587c2 0x26a619b835e934f 0x1342311c62306f1 0x22ac2cf49ab8066)))) (q (q (q (w 0x21be437817a935b 0x127c328861912e9 0x26c61968312935f 0x26ce3b2856d0ed9) (w 0x26d6290864d0939 0x26de34a86930b3d 0x12724dcc8af0941 0x1a4c34a864907c2)) (q (w 0x133c43884d48d27 0x26ee099831690e3 0xde24dec13308b9 0x23c425046218c42) (w 0xf8c0d0807507ae 0xde630e8378937f 0x190230ec8f30945 0x217c31d46418c9e))) (q (q (w 0x129a327c3550c77 0x24e42ce485f882a 0x270626f852a91e7 0xf624e1c07502f9) (w 0xb9c1ac49c5871a 0x1d447e817c938f 0x96103802491fb 0x7ca257c1c7095d)) (q (w 0xdcc20441f38382 0x156626085588813 0x12c22adc4c10ab5 0xdbc1ce44b1838e) (w 0xac60e282b0873b 0x8a2205c3730815 0x7040fa42298386 0xe7e1b7839e83eb))))))) (q (q (q (q (q (q (w 0x1572157c1c5055d 0x12fc28d455d8982 0xdc61b883ba8a37 0x14621ddc4bd09d5) (w 0xd444a244eb897e 0x24be0e1892e8a33 0x8824a2c36f12c9 0xd9c1cb42218376)) (q (w 0x137625a84dc872f 0xab22a8c4b90aa1 0x12dc28642ad837a 0x142625b85088a1b) (w 0x7b2201c36b0805 0x6fc25541ed8372 0x14a625f85288957 0x221a449c1c51125))) (q (q (w 0x6644314887837a 0x16c62d8800292cb 0xa2d9c5b30005 0x16b400145ab8b56) (w 0xe2d780028b5b 0x72a2d7c5dd0395 0x17840e545dd8bbe 0x17862f181ca8bbf)) (q (w 0x15ca0e5c5e50395 0x1a542e745738d0e 0x171e34585c68b9f 0x170a2e0c67b0b81) (w 0x186c2e445c38c36 0x174630d85d08b93 0x19522f1c68d0ca5 0x1a3c2df45e58d1e)))) (q (q (q (w 0x16ae34785aa8b7f 0x16b22eec68f0bb9 0x1a242ef45ad8d12 0x186e339866e8bbf) (w 0x1782001c6730005 0x191431b45e18ce6 0x16c632285b08c6f 0x16ca310c6450c41)) (q (w 0x70400b45b38c1a 0x7460e880168383 0x5a0e3c1c7002d 0x71400b41c38386) (w 0x73e0e78016838b 0x5a306c709002d 0x1d4c00b46458e8e 0x19563a780168ca7))) (q (q (w 0x5a337c6eb002d 0x1d2c00b46738eae 0x5e35280168cf7 0x77a004c00903bd) (w 0x4c0ef400f801e 0x77e39a81de8027 0xdb6259836d0955 0x12ba255c7d70e85)) (q (w 0x12ec25844af86ea 0x71e1ba81c68963 0x14a20efc7d703bd 0x1c443064529878e) (w 0x19163ed86448c1b 0x1952329c7e50ca5 0x1bcc33746558fc2 0x19ce3f486728cdf))))) (q (q (q (q (w 0x5a33dc7dd0cf5 0x6844c540178d5e 0x1a2647a862a8d0f 0x26c2345c8b50625) (w 0x176c4b2468d8252 0x240e2468f8cfe 0xed422f4695801e 0x1bae19283548d4b)) (q (w 0x25b2384c56f0eb9 0x18dc2fe4735876a 0x13da3a1c2ad0806 0x16dc2924747861e) (w 0x18f40be474b86ae 0x17523a9c0750e9f 0x23ec0be468b8d16 0x62a3ebc3db0eaf))) (q (q (w 0x1f7603587db823e 0x914491496588ba 0x117a4b6c52b0a62 0x1f4422e498b8c7a) (w 0xcb423881290b3e 0x1dd42b2875c9363 0x62c024816e8eeb 0xd041b049c9827a)) (q (w 0x260623889809397 0xd5a4e6c90d0a49 0x32c20449cf935a 0x30416580dc8197) (w 0x3060c4816f02e6 0xd5a204c48b12e5 0x25bc18a49d184c2 0x4c004872892df)))) (q (q (q (w 0xf942924729801e 0x1d5e3ab83d693a7 0x1ac0c649d580ea 0x1d41f2875693af) (w 0x276e08f845e93b3 0x27763b285710eb9 0x260a4efc775086e 0xed44d849e189be)) (q (w 0x273a4f2c50313c7 0x14ac298850104c2 0x140c4d849cf89be 0x1d9e2c5876693cf) (w 0xd824f4c39b0859 0x27b613089eb863e 0xe56038839507b1 0x14ba4f7c7d108b5))) (q (q (w 0x27c6130859f0a02 0xcb409489ef0b39 0x1a3429d845a93df 0x15ac3ae453b8b3a) (w 0xac0e049f38ee6 0x27de042818c93eb 0x27ba4fcc3dd094d 0x90414e49ef88e2)) (q (w 0xd824fdc36306be 0x14824fec28f066a 0x23cc34649ff8a06 0x280623885410a6e) (w 0x14ee23881290a75 0x280e1ac85b70a4d 0x2816091847108b5 0x372503c26106c1)))))) (q (q (q (q (q (w 0x28260bb81730186 0x1ca2505c02d0859 0x6bc45e47298ed6 0xde61bc84028ed7) (w 0x1272506c01d072d 0x12441c54a0f9142 0x16d4338448f891e 0x166628185988ce3)) (q (w 0xe661cc84e1099d 0x14b2508c29906c1 0xf521d6c52f075a 0x14c2506c3d7141a) (w 0xddc5064a138532 0x16ac31a86250806 0x74312c0bd0006 0xf5c22e8459008a))) (q (q (w 0x191c47788ad07aa 0xcf40074a0d893a 0x285e14c8362942b 0x19821b2c29906c9) (w 0x226424f46618b6a 0x127a50dc59d1433 0x5ea451c3551146 0xfbc2534a1d9152)) (q (w 0x25b2510c42f143f 0xf5a270c38109c2 0x16d434248fb91f6 0x120423f838a8d0b) (w 0x288e2a4857e88ff 0x23541aa859d05c2 0x128432886490c32 0x8824e7c9cf07ba)))) (q (q (q (w 0x273a512c5df0bd6 0x18a429249cf89be 0x22642cf462987ae 0x226623b832d0942) (w 0x1344267803303e5 0x28a61708358944f 0xe2a273c4e70715 0x28a2515c43b0862)) (q (w 0x11141c54a298c32 0xc041b1444d889a 0x10541e2885a945b 0x28be180835e90b7) (w 0xd5a518c32706a9 0x135c2674a33864e 0x28de459845a946b 0x117251cc3271179))) (q (q (w 0x47c0c44a3b915e 0x28fe2c489f2947b 0x269248cc9190b39 0x1d843b68a0d09be) (w 0x140c4da476d8e4e 0x1c243b649a587c2 0xed44f98533083e 0x1db63ba876f08d2)) (q (w 0x1dc43b684df1365 0x1dbc3ba84d7134a 0x28a42bf476d88d2 0x1ca424f85570ca2) (w 0x9841488297036a 0x1a9c50985310ebe 0xf741f083e30ee2 0x14cc3938761141a))))) (q (q (q (q (w 0x1b2c384877513e6 0x11a420f8775087e 0xc9c32746a7876a 0x1db4353876e8c9f) (w 0x1b2e19389ce8d4f 0x2772384c3ab09c1 0x1da451f87770d4e 0x1282353c9f30b02)) (q (w 0x39c0bd47278c9a 0x27cc35387668ebf 0x1d861f089fe8d4f 0x14ea353c9df0d4d) (w 0x143c1c5453b865a 0x1da632685248ecf 0x15423b6c2b3110d 0xe1c22746858d0a))) (q (q (w 0xb04157476f8702 0x102e208840a8ee3 0x1dd626783b110e1 0x149a3bbc20303e5) (w 0xf9c24b89b38c9a 0x22ce4598314936b 0x277625384470909 0x14aa317c62f0cd1)) (q (w 0x133a4efc38b0796 0x105c2ad49f389be 0x125a506c57f0ab7 0x128a24bc3e70ed2) (w 0x4640bb47699366 0x28a61f085269367 0x21c251fc12908b5 0x11a451c4871895a)))) (q (q (q (w 0x290609d88c89473 0x22f24d7c477135d 0x1e4a521c33108ee 0xc941ab4a4585e6) (w 0x11a44528a32948f 0x292e196859e9493 0x1172526c21504b5 0x4f45204a4f876a)) (q (w 0x16de2db894a9483 0x1672528c2f31145 0xae619783550572 0xcbe19389331465) (w 0x24ce09681310b61 0x294e24584870715 0xbb619082ed06a9 0x1e24009800f1191))) (q (q (w 0xac12b877694ab 0x29560048a548eef 0x97251ac4a91469 0xa2c12d4087810e) (w 0x6dc1338a4894af 0x4cc51d849c94b3 0x974497825e9477 0x296e09f818a925f)) (q (w 0x13e2065c4110195 0x22bc22c4411876a 0x52c4644a5d893e 0x23c41eb4a5f829e) (w 0x29563c48a5494c3 0xa4c531c2fd06c5 0x272e14689ca94cb 0xd7a533c14302e1)))))))) (q (q (q (q (q (q (q (w 0x8340134a69867a 0x2952013c0ab015a 0x299a535c341067a 0x8240fa4a6781ae) (w 0x29be23b86ec94db 0x29c619a833314a9 0x5bc0b8824700d1 0x29d6094891094e7)) (q (w 0x29de17b82fd14a9 0x1b6253cc12302f9 0x176617385d9087e 0xcb448889391291) (w 0x29f6465825094f7 0x187a244c48904a5 0x254a30fc94b043a 0x3fc3a0495381fa))) (q (q (w 0x71606481c494ff 0xe7a476c0fd11d9 0xe9e216839f874e 0x72a540c22f124d) (w 0x16dc519427184e2 0x70412f45b784f2 0x3f439e4a838386 0x8240f94a8581fe)) (q (w 0x1b5a104c4cf09aa 0x17643c24a87836a 0x16f60a885bc8bb3 0x13da544c6050621) (w 0x3f40c446658cca 0x1b5407e85f69517 0x120e2418172951b 0x249a547c40b0859)))) (q (q (q (w 0x252a0f2c1eb03ca 0x11dc53d41eb8e4e 0x2a4e13586aa9523 0x271a54ac9091065) (w 0xb41cf4a9784d2 0xb426a439f885a 0x340814a998056 0x137c2684a9b800a)) (q (w 0xa9c1948310953b 0x1d9e4858766953f 0x34609280d102b5 0x49603b807f0d45) (w 0x2a863df856f0ef5 0x2a8e3c2856f1031 0x149a1c8c39107b1 0x15bc41c4aa587ca))) (q (q (w 0xf9435a48398f1e 0xf8453084a2954f 0x1c3c0d086ac94c3 0x15bc4124aa98f76) (w 0x15b42b787809557 0x1fdc2b8878a955b 0x11dc24f4aaf955a 0x2ace07389049563)) (q (w 0x2ad63c185710fdd 0x2ade41f856f0f29 0x1f1255cc3e107ad 0x194a55dc6bf050e) (w 0x2af6418800f0012 0x2afe140827b0011 0x1e9400780090e61 0x3e4046818c9583))))) (q (q (q (q (w 0x5360a688dc9587 0x1a2622e868907ad 0x240e181c104b1 0x27d2562c1df001e) (w 0x27d612d8259009e 0xac2560c0131581 0x2b12158c31d0b1a 0x3c3064ac58026)) (q (w 0x1c6400987190012 0x2b1e04687328c1b 0x14c4491c3c71245 0x2340e84ac98a5a) (w 0x22c5634acb8116 0x2b3625684d4958f 0x962567c4ad09a1 0x1c1a568c20b040a))) (q (q (w 0x1d02569c46908d6 0x2b563d0814f0296 0x128a393c7270a4d 0xe1c1fb4ad787c2) (w 0x2b6e1f7853095b3 0x7d256ec8ef07ad 0x96c12c808d040a 0x9c6310827095bf)) (q (w 0x16d62da865906d9 0xf5a310c3b507a9 0x4ec5454659876a 0x129c1e4817695c3) (w 0x101c1d34ae38916 0x2a2e0a58a8a874f 0x234044808b002d 0x3fc046818e95cb)))) (q (q (q (w 0xbe417f800895cf 0x2bae1f184a295d3 0x2b4c37b84771025 0x2a3e2c68a8e95a7) (w 0x2bb618e80c90561 0x472577c0770d51 0xe607c803901be 0x97a06fc33306bd)) (q (w 0xc64568431b8636 0x5c41e680688633 0xe0c24c406982da 0x2b4c4874af18702) (w 0x2bc65788960921f 0x1c72579c2ff06c5 0x12c42684af58a06 0xe2a57bc5910b1a))) (q (q (w 0x97257cc3eb07e2 0x2b6257dc029005e 0xe041fd4ad98706 0x15c438543f987f2) (w 0x974028822887f7 0x82c10281d315a2 0x2bfe26f852c95fb 0x1c2a51bc129146d)) (q (w 0x15fa580c7210ad6 0xfcc1c54b0385fe 0x2c1626f871a87e7 0x84c1ddc3b10775) (w 0x87427a4b078afa 0x2c2e23487149613 0xd32586c4e509a1 0x16921a5c34b03b2)))))) (q (q (q (q (q (w 0x211a1a3c48f068e 0xd0c1ae434d876a 0x14412c4b0f84f6 0xd0419e860c9623) (w 0x2c46588825c9627 0x183258ac38112fd 0x2c1258bc295051e 0x2c1638588db0ade)) (q (w 0x183258cc3f50249 0x1d9a58dc2ff05f2 0x1d9e564857f082e 0x2b2258ec0fd1505) (w 0x6443af4b1f89d2 0x3c009867a8ebf 0xbfc17c882915d2 0x1a8c0db87169643))) (q (q (w 0xa3c52a4885910a 0xf843c74b23852a 0xa341498a54964b 0x2ca603f817e964f) (w 0x2322241c1410905 0x12c2595c0f501f2 0x91429444b186ea 0x32e21480ca8a53)) (q (w 0x2aa228ec4bf0a39 0xcec5334885910a 0x1a56009869494cf 0x1762554c0f913ed) (w 0xdac1bc45d986a2 0x290e0d78a4286f3 0xe21a3c1db068d 0x74c58f403983aa)))) (q (q (q (w 0x230600288c0963f 0x7924c2c1db1309 0x77c34a41e58372 0x2a3e2c98a8e8d2b) (w 0x280201cc0070071 0x6d45284a01865a 0x2b063d28ac094a3 0x1a2505c0291415)) (q (w 0x3419e80d70276 0xe764d5839c80d3 0x127a4d5c869095a 0xf8c3614b2d9142) (w 0x2c4411f8228965f 0x12fc296423f84b2 0x23544a44b31897a 0x13d259ac6491667))) (q (q (w 0x6a437844f58a06 0x2ce602a89f4966f 0x22c59dc13d0315 0x198633084dc967b) (w 0x63259fc2cd0afd 0x4c5414b418112 0xa040ef8abf001e 0x4c3394a8384f6)) (q (w 0x2d0e4198009001e 0x2d1629583cf12d9 0x23ea5a3c4690f91 0x22b44c048fb876a) (w 0x122c4ab4b498d22 0x3c00981c69697 0x7025a6c4bb0012 0x77c0078b4f8026))))) (q (q (q (q (w 0x2d4e1f286be96a3 0x2d5638284711021 0x2d5e17f828106b9 0x140c5acc5910f19) (w 0x2cd659a899a96b7 0x198e4a486631295 0x162438e4b5d87ca 0x2832390c72116bf)) (q (w 0x2d325b0c2ff09ca 0x2c0e2bf8b0305f2 0x2d8e20f80ff1519 0x1b6c00780130bed) (w 0x19ea5b2c6db0012 0x20a4009800f0012 0x4c00481c296cf 0x2dae2b3878a96d3))) (q (q (w 0x48437b4b6d8f22 0x2dc60be887916df 0x199610e86651105 0x288a5b9c4df144d) (w 0x15ac55e4a2389ae 0x15d454a80130b02 0x29541af833f0686 0x2dd61af833f0686)) (q (w 0xd7c27485a10afd 0x154c2bf45a196ea 0x19e610e867896eb 0x2dba5bbc3b51005) (w 0x15ac52a4b6f8266 0x3c00980090ca6 0x29542b7864496f3 0x2dee2d082f905fe)))) (q (q (q (w 0xbfc5bec56f14a9 0x2441285a105f2 0x168417f82f916f6 0x2dec555800e96f7) (w 0x168417c82ff14aa 0x4c5be88249557 0x168417c82ff1556 0xbfc5a6824d16e6)) (q (w 0x2b12555c5a105f2 0x2aac39482891662 0x16862d082ff05f2 0x1ca63fe856b0f01) (w 0x2db42b5856f1075 0x3c407386d49557 0x2db62b787f681e3 0x20225bdc56f0db9))) (q (q (w 0x8743c648098ade 0xd0c4804b7d8ef2 0x157c33945a18b42 0x4c004874096ff) (w 0x6a434f4b81801e 0x15ac3c94b83835a 0x15943c84b85909e 0x2e165c28b878abe)) (q (w 0x2e2609481330dd1 0x1e025c5c1230ddd 0x3a607886cd01d2 0x1ad2078c6590f19) (w 0x21e25c6c199033a 0x5a5c7c25110ea 0x205c5c04b91801e 0x4c00486449703))))))) (q (q (q (q (q (q (w 0x2af25c9c825001e 0x229c1eb4abd8026 0x1cc5c748a784a2 0x2cb659685f4972b) (w 0x2e023afc1210ebd 0x1fc38b4b978416 0x2e6e01481889733 0xd525cec26906ad)) (q (w 0x8825cfc2e70336 0x2e861888313008e 0x7f626281fd09b9 0x1ff2262c07f120d) (w 0x1f0a3fec56b0ae2 0x20da42bc94710ae 0x94c441878d03d2 0x211c44487c083d3))) (q (q (w 0x251e4d68888920f 0x25fa14dc20b0535 0x1fd437a848b0f9a 0xa1c1b049ad8872) (w 0x2e960448a569747 0x11725d3c28d06c1 0x11940b94ba99166 0x2eb609e889e9757)) (q (w 0x2eb40c54baf9586 0x2ec61f0894a975b 0x11ce23a84730c45 0x2ec223aca89049d) (w 0x188e1ab8615121a 0x5b20a1c143113d 0x4ec46e4a8980b6 0x2ece10a83169763)))) (q (q (q (w 0x142a5dac0890315 0x89c12d43bf877e 0x142e23484a0844f 0xe5e2d98627072d) (w 0x256a313c203144d 0x15dc4514bb7827a 0x4bc2d348a39436 0x2eee26f857e9773)) (q (w 0xd5a586c1ef1619 0x26f2494c59f1252 0x2e825dec3550c76 0x10244bf45eb8bd6) (w 0x2efe5b687809743 0x2f063588ba10de9 0x66c0cf81950daa 0x184459987fa9787))) (q (q (w 0x68c2348355139e 0x2e7c22586d49667 0xb6c5e18862978b 0x183c2e986030626) (w 0x1fdc59987f1178a 0x1f343fa887f0ade 0x2cce09983270f02 0x67c0ca8bc10fe1)) (q (w 0x2f063e687f50346 0xb5c169868b10c5 0x2ccc17386d51782 0x16243f787f90266) (w 0x1edc19387810b16 0x1e743c087fd0e26 0x2cce4e787fa8d17 0x2a925e0c11f031d))))) (q (q (q (q (w 0x2ec437a4aa584f2 0x227c0d881ab0daa 0x224046808b0d62 0x2f1602a889e9787) (w 0x2f1e07a813b0309 0x23542ef89490bd5 0x192413782d30b76 0xf844cd8a490ca2)) (q (w 0x1cdc3f989cf0ff6 0xb8c1728469064e 0x96c57d8bc48bbf 0x95c26945eb818e) (w 0xf9447f87fb0a62 0xf5c43f838d07ba 0x22435883b507b6 0x23bc26187ef00d6))) (q (q (w 0x11a44a48b3284af 0x167c278845c95f7 0x31c22581029667 0x97c0f8818d0316) (w 0x1fc43ed8315042a 0x235412b887f15f6 0xd5430786110c06 0x1fc212bc7ef064e)) (q (w 0xb9c36a844b0bbe 0x9343c082570ffe 0x1fe42c587ef0f6e 0x1bd212bcbbf0b12) (w 0x6c40d586d5175e 0x2f0c0c6818b018e 0x1fc44fc894a8bbf 0x18542328469121a)))) (q (q (q (w 0x140c1938889128e 0x227c09e834a8fb7 0x1b540878ac305a2 0xb843ff82e70aae) (w 0xa0c3fd87390fb6 0x177c358828b04fa 0x62c06385eb04c2 0x1fe412b8bc3031a)) (q (w 0x1e042c585890fde 0x1a2c3ce87b70b2e 0x25a212bc7810ffa 0xd0439c4283842a) (w 0xc540358a4c85a3 0xbdc1af434b82fa 0x21fa3edc33d0bd7 0xf9c33147ff945a))) (q (q (w 0xa2414387fb0d62 0x16ec1a5494784c2 0x194424f434b8bb6 0x4cc23489470696) (w 0x3a43478522928f 0x15fc22584d70daa 0x140c43f855705f2 0x9ec3fd86b10e72)) (q (w 0x9841448281050e 0x1b2457982d08d1f 0x260437a496986c2 0xd2c321887f12d2) (w 0x1fe44a387f10d1e 0x16242c587ef0266 0x1a3e17c887e8697 0xd7c140827b0e72)))))) (q (q (q (q (q (w 0x1e741a5831f06c2 0x251e38982570697 0x2bf4168c33d05a1 0x1ff24fcc36106c6) (w 0x6024a3c781128e 0x2bee18a8a4d916e 0x64c36a87db0de9 0x9ec35887390332)) (q (w 0x1ffc5d7c281050e 0x2efe12b8713128e 0x64437a858913f1 0x1c4c5d78bbf0daa) (w 0x1e043fe894704ae 0x1fe42388b5c928f 0xcb42c585890fde 0x9843ce87db0dea))) (q (q (w 0xa1c35882890ff6 0x95c140827b0e72 0x40c017892e93f3 0x2b2c0c5818d027a) (w 0x278c37a402f80d2 0x1fbc3fc8503005e 0x1f344fc858b0b12 0x1ce414389470f3a)) (q (w 0xa243fd828104f6 0xf9c285402f84ae 0x251e17c8a688a17 0xbe3c0802f0ff9) (w 0xd8c16882ff10fd 0x252449049e386c2 0x22b4316869107ae 0x1ac1da845d0c7e)))) (q (q (q (w 0x258c124893b08e2 0x2bf416887390dea 0x162c2c487ef0ff2 0x1b243fe831f0f3a) (w 0x1e04017836106c6 0x22c0e2402f84ae 0x95e56181890316 0x15430789d104b5)) (q (w 0xabc44f86031596 0x2b0c08f80cd0626 0xbc15287cd04ae 0x1a2c3ce87b7064e) (w 0x32404681029243 0xc4c08f81890316 0xb9c1aa860f0c06 0xa943c089210daa))) (q (q (w 0x1e743db8327005e 0x4f40e249218d16 0x95e12b8ac3031a 0x1bd436a86b10112) (w 0x1f340d781b5036e 0x248434587b7005e 0x2b2e2c487f893f3 0x1fbc3fd84711292)) (q (w 0x1bd402a815114ae 0x1f345618257038a 0xc4c3018691031a 0x95e152818b023e) (w 0x21fc5aec40912b1 0x1b540d386f5177f 0x2f0c2ef86b104ae 0x1fd449089f90fe2))))) (q (q (q (q (w 0x1edc193802f0f9a 0x1e043fe868b0f3a 0x4cc2348a1c84af 0x9ec15f87388bbf) (w 0x1a2e1b0835f0502 0x1ff4389834b04ad 0x162c3f7434b8f02 0x1ffc36a49218266)) (q (w 0x2ebc4f186f50322 0xd2e12b87130696 0x6224f1caf310fd 0xb0415780c9019a) (w 0xd2c12b802f0d16 0xbc2c08800805f 0x326121816c805f 0x95e30785d31385))) (q (q (w 0x29b21a5c27906ae 0x11ac51f468b8056 0xbe017872893f3 0x287a090c1210625) (w 0x110c57c4a3f8882 0xb4c1894baf894e 0x2a6c0aa4bc386aa 0x16942c18528978b)) (q (w 0xf744e04529894e 0x93c16c83109793 0x1d9c20b89849797 0x1fec47f8aff1776) (w 0x26163fb87cd0fea 0x2b6a565c21d1595 0x1fd43fd88ff0882 0x16243fe4bcd8f9a)))) (q (q (q (w 0x180c5e54bcf8f02 0xb5423a4bcb8bde 0x2f2c307888905a6 0x11341824475864e) (w 0x2b2429883c703b2 0x1fec47f8aff163e 0x11d41308269130a 0x130c5e787f9043a)) (q (w 0x1f343fa887f16da 0xbc3b287810f3a 0xe2a4c2c7b71002 0x2db6297890b0796) (w 0xc5a5dcc12b1771 0x78c2d78bb9149a 0x29360f382dd05b2 0xc3618682db0301))) (q (q (w 0x181c16e85f304a9 0xc5a5e7c31515f6 0x17d445a85b9061a 0xca452682550be2) (w 0x1f2c03f8bcf0656 0x24843c087370fe6 0x20043b28acb0e26 0xc36394879d005e)) (q (w 0xb4439c82f906bd 0xb464b48295051e 0x258c23489490ff6 0x9845e545f58fde) (w 0x258c2fa89690d22 0x17d63c087f90b16 0xf9c23281b303d5 0xa343fd81730d62))))))))) (q (q (q (q (q (q (q (q (w 0x1b5439c828f0486 0x98417c830105fe 0xcb41b0835f0dea 0x1fe410e85f5063e) (w 0x1d943ce811f0b12 0x20043f88985005e 0x11a42ce45f590fe 0xa3c5818a268e53)) (q (w 0x1fec47f8aff052a 0x167c4a485490a02 0x94239bc7f70b3a 0x26644b4806b04c2) (w 0x11a423b87ef0dea 0x1a442c487f90e6e 0xc5430386030be6 0x2b2c3c0856f0eca))) (q (q (w 0x142c3f747f38eca 0x19f403588a11332 0x1fe40d9894b0c3e 0x1fec2c486b107ce) (w 0x1b5439c828f051a 0x98417c830105fe 0xcb41b0835f0dea 0x1e742fa87f3063e)) (q (w 0xc34400802f0eca 0x1ff443f87f1130a 0x8c05445f58f02 0x9ac08182470d62) (w 0x2f340c6895f123e 0x25a41b08a2d06c6 0x93c12a826100d6 0x15bc2c487f9043a)))) (q (q (q (w 0x17d44c2878110fe 0xbc3b2879d061a 0x1ac4135894a8047 0xf741f483eb0ff6) (w 0x1cdc23284a712b2 0x181c301890d0d22 0x1fbe3b287cd0fea 0x256454d83eb0121)) (q (w 0x1cdc23284a711b2 0x8c01485f111aa 0x47c16c818b0312 0x1fd43f783150622) (w 0x1fe410e88010f9a 0x1e0443f856f0b12 0x1e7418685f5130a 0x256239bc02f0eca))) (q (q (w 0xc5a3f7c4a70916 0x8c08f87f385b2 0x1ac46585bb0316 0xf744a5861f0cfe) (w 0x98416887fb0fde 0xc7c19683610dea 0x16243fc821d0e6e 0x1e043e687f510fe)) (q (w 0x1e74400802f0eca 0x1ff418685f5130a 0x1e043fe85810f02 0x148c1d184dc8047) (w 0xbe11882350a4a 0x1c4a11ac3f5094d 0x10545b642d181d2 0xe8e43a8250861b))))) (q (q (q (q (w 0xc522fac3b51751 0xed44de47379666 0x1e76511859a8ecb 0x188e19382690c45) (w 0x14bc298851509cd 0xfce1f683f289cf 0x87418844e789ce 0xc4405d876c8a2b)) (q (w 0x1dc1eb40bb862a 0x1436338850c8edb 0x100a338c07f10f1 0xed44a047f78c72) (w 0xfc61f884848ff7 0x121e24383ef0fdd 0x87444186050629 0x23fe0d586f48c0b))) (q (q (w 0x20423b3c7670a59 0x1f1a490c85308d2 0xe3426949418ac6 0x5fc43a825492c7) (w 0x20f62b3883c90eb 0x265c24f842510dd 0x9241208afe90df 0x1e2c26f878e92d3)) (q (w 0xf8c1f086bc930b 0x25ae091896a932f 0x96a511c4e509a5 0x1c2a13ec22304fa) (w 0x29143664a2780fe 0xbac3684a4585d2 0x7844b142eb85d2 0x3a407586c692c7)))) (q (q (q (w 0x3c5b440eb883e 0x11ac4b54a4d83be 0x2af64188abc92d7 0x259a4e6c9cd0bad) (w 0xf843e1496784d2 0x2cce03b86ac9597 0x259e4b3864d1335 0x268e4cd864d1345)) (q (w 0x264a393c3e10e4d 0x11a43594b69876a 0x2c2c3924b6d8d86 0x17bc16e82529617) (w 0x15bc35c45ef8c1e 0x2f3626f8bcb8d52 0x1e0a5e7c5650d81 0x1e525e8c8110aca))) (q (q (w 0x1c125e9c8530aca 0x176c53c4bd58aca 0x21be099886e97af 0x1aa43ca83e314b1) (w 0x2f665e786a894b3 0x1bb25edc56f0f4d 0xdbc2674bd597aa 0x51c0a1436f86ea)) (q (w 0x240098b908287 0x2f7609987789723 0x21ba5efc06502dd 0x24d4422486f88d6) (w 0xb5416b84c4926b 0x17be2f7890497c3 0x228a5f1cbe106b2 0x183c5e14be588d2)))))) (q (q (q (q (q (w 0x2f0e2ea85d3116a 0x1f5e1b383690fad 0x4e62d685cb0271 0x234c40045ad817a) (w 0x6bc0db86a08b97 0x3e404281849003 0x234e42d816e830b 0x3c00480130cdd)) (q (w 0x267609e899c97cf 0x3c00480130ca9 0x14b41248ac897d3 0x2fb62ab857e97d7) (w 0x26ea5f7c1970de1 0x14444e049bb843a 0x2fce124852c97e3 0x2daa11cc2391499))) (q (q (w 0x2f5c3214b6b8ad6 0x2fd61478b4c97af 0xbf453b85651685 0x6843504bf785ee) (w 0x8744204bf9832e 0x2f5c4c04bfb8f56 0x2ff603f870c97af 0x2fda549ca930f55)) (q (w 0x15943d74bf78602 0xcd45d34bff8ef2 0x300e589835e9803 0x301637081b50f85) (w 0x301e0d1819d0da1 0x30260d181b50d8d 0x302e3c785651095 0x1cf25bdcb7b0d99)))) (q (q (q (w 0x3036009800f0012 0x303e0ce81970d89 0x303c36381a90dd1 0x2fa64168be8981f) (w 0x304640881330f5d 0x1ac2606c8071819 0x1ac2609c6c10ac6 0x2e4260ac6d50366)) (q (w 0x6cc3504c178d6e 0x2f9a5c1cb830d8a 0x2e9a60ccb650352 0x11a459743438686) (w 0x2fa260dc4a3093e 0x2bca60ec28d0532 0x6cc3634c1f8526 0x67434f4c218342))) (q (q (w 0x2112610cc210d46 0x1aca611c84b03d6 0x11a43734c2580ee 0x309e5b681b30dae) (w 0x30a637081a90e01 0x30645b281a90df5 0x5f431e8a4e9833 0x5cc20e80dc8c7b)) (q (w 0xa3c4cb4c2b82da 0x2a5434a4c2d851a 0xd0419e8c0c952b 0x2bae57586b2985f) (w 0xd040644c1b9836 0x1ec409988128193 0x157c2b0883a9863 0x28561a08a149077))))) (q (q (q (q (w 0x211a619c3e30d7d 0x213a61ac7b1043a 0x133a41dc83b107a 0xf8c56e483d897a) (w 0x245a74add8c8e 0x2b220efc00f03be 0x74c14a8b4f89c6 0xc42158944986f)) (q (w 0x1adc3ed8b908063 0xd6a5c8c1a117f2 0xf9c4a54a15942a 0x30e65c485f497f3) (w 0x1bda4dac26b1369 0x9424c6c98d10c6 0x1bec5f3488f911e 0x30ee4a4880c97cf))) (q (q (w 0x62a44cc5031131 0xd8261ec08102a2 0x282a5f9c28f17e6 0xebc01f4c3f880a) (w 0x24021d7c0a9015a 0x4f40c449018682 0x215e12688569883 0x30725b1c0fb16c5)) (q (w 0x7640344c1d8526 0xdee1bd8b1480d3 0x198258ac1d516c1 0x12dc1df44b5896a) (w 0x143625b850c877f 0xaa2017c1c9005d 0x76c27341c9837a 0x139e59887668553)))) (q (q (q (w 0xc321bdc38506f5 0xa44154430d9662 0xe160cb896a8553 0xf5a330c1af135d) (w 0x102c505476787c6 0x26be323849e92d7 0x27ca5b0c5031035 0x1aea1cec4df073a)) (q (w 0x310e10e8bfb04d6 0x1c1a622cbb70e81 0x6643504c478252 0x312e1a08b429893) (w 0x1c1a4c7c98f0d8d 0x1c02626c7250322 0x2af2627c71f0322 0x2e0255ec3350666))) (q (q (w 0x6446244c51867a 0x110c50f4c49931e 0x16d625985b48887 0x264230fc3e50c3d) (w 0x11a424f49319262 0x27ae14389ea9323 0x1b82467c341119d 0x31343734a1f989e)) (q (w 0x313e0c886f8989b 0x293a629c1990d81 0x47c4e14c558252 0x187e135861e98af) (w 0xc32090c32d0241 0x2c6409284a70532 0x2e2423885f49633 0x1c7438a821d065a))))))) (q (q (q (q (q (q (w 0x316638686e90e4a 0x221c2f4800103d9 0x2c22000c1bd0bba 0x7e400084b3096e) (w 0xc5412a8231056a 0x6f610e88831376 0xab4284861b0bf5 0x167410b83c1057a)) (q (w 0x5740ad80d10b3e 0xcb40908471062a 0x7e642386ff0dbe 0x22d44a185f30379) (w 0x6f609985d50bae 0x263c37481a50d45 0xa041b142bd9892 0x266c4578a4e8783))) (q (q (w 0x1426094846b0967 0x6f603f81bd0ce1 0xeba041c083044d 0x1c3a113c25b047a) (w 0x1ab211ecc071812 0x6dc57245fb8366 0x6d4367461b958e 0x286439448af8f2e)) (q (w 0x2edc32a498f88d2 0x53c0a386e89377 0x17ee2fd86d09433 0x1c3a563c0d50239) (w 0x68c3744b0997de 0x19ca584cb09035e 0x228a0a5c14b029e 0x1a7a451c469064e)))) (q (q (q (w 0x1ab25f7c1b7036a 0x200640086f1035a 0x3a4b5c00712d5 0x14aa466ca83119a) (w 0x14ba25fc4bd097e 0x20f43ba4a838a3a 0x16a610a85a88eeb 0xb4241ec0e113d1)) (q (w 0x1fa41c540eb81d6 0xb4621b84351066 0x1de44f4c3e50b6d 0x1e3c3ca878d0d52) (w 0x316e03b861e9893 0x1a7a01ac0350391 0x3fc4fb4c5d8356 0x317e07d8b4093ef))) (q (q (w 0x31860d381b10d41 0x198a62ecc5d0d89 0x9e44e9466384f2 0x318e198894893a7) (w 0x2422632c1b1002d 0x24260ee81d7060a 0x1ea43d58c630f61 0x80c58f4c638dde)) (q (w 0x31a626f84d118cf 0x106c2a34c6b96e6 0x54432944138826 0x31b64f6894a8837) (w 0xd8c1b08913123d 0x20b43f0838a9227 0x247e0a7895a8fc3 0x1e3262ecc6118b9))))) (q (q (q (q (w 0x9a46054c6f8aca 0x98412d8c718d4e 0x2f541968bd298e7 0xbae175877a98eb) (w 0x1e343768a7b0f1d 0x293c4094c778f2a 0x311c4094c79908e 0x2f6e5ed8778988f)) (q (w 0x229a61dcc3b1015 0x30ea63dc3b5043a 0x235447a8c7908b6 0x18d40ff85e098fb) (w 0x28cc15c822d0972 0xd542ce840d0806 0x174c338880a98ff 0xd5c197860f043a))) (q (q (w 0x1f044f287c89903 0x320e3e186f10f72 0x1c7437489e50e3d 0x7243464c858e2a) (w 0x1f5c413880b0dfe 0x79c0f182170436 0x2dbc129888f1106 0x175c2f985d5116a)) (q (w 0x2fc63f41c996e2 0xc5463e83130376 0x183c46a88b51206 0x2dc410bc5d50ba6) (w 0x182a10dcc8516de 0x182e47a8c7d08b6 0x175446a89031251 0x202a3ebc5d30c1e)))) (q (q (q (w 0x2dbc353821d03f2 0x67c0ca86a083f3 0x1b7c4f286d6904f 0x24a66428191143e) (w 0x279640387351051 0x1b6a50fc5651089 0xd5263ec78901ce 0xba61938c4905d2)) (q (w 0x1e0a624c13308b5 0x25941ed48099012 0x22224b2c8ef115a 0xc9c307869113e2) (w 0x287e50f878c93e3 0x2a0e48082991505 0x3034643c21d171d 0xa541308b1716ce))) (q (q (w 0x1b645c687169913 0x2e445c04b8d9842 0xa545c687db162e 0x1e342b78836962f) (w 0x239c0d188e4906f 0x206c0d187c09723 0x2c165c88b049843 0x1a541e28413117d)) (q (w 0x245a6800f075a 0x2b241098a830026 0x285c59886c90a3a 0x16242c082991396) (w 0xc9c5538662875b 0x1eec40e881b0d6a 0x26f43e889488827 0x206c5bb8717064e)))))) (q (q (q (q (q (w 0x14763dd881d1006 0x187a331cc210e39 0x2cec35a86a700d6 0x1d0409e8bb70bce) (w 0x265a30fc81d1036 0x1a9a34ac3e11376 0x19c427b806b0506 0x176c33386b510f2)) (q (w 0x4cc321863f13b2 0x2ddc38b8503137a 0xa0e40e88031036 0x1b8245fc2870159) (w 0x62435e80fb0366 0x26ee32a813d176e 0x14944f6c9ed1291 0x285e28186750d22))) (q (q (w 0x252455389eb0d4d 0x199c3488a170ff6 0x26f44f5c63f115a 0x206c5bb87170a06) (w 0xd8a541c81d1006 0x272c60e8b9197ee 0x68437086bd0fb6 0x1eba610c71f033a)) (q (w 0x15bc2b287a713c2 0x293a645c7790f4a 0x23bc45683d70fba 0x22b452747dd876a) (w 0x28cc5ea860f0252 0x9844728bd3191b 0x10d425f830d14a6 0x160423284a5086e)))) (q (q (q (w 0xc1c78964991f 0x103420183790c6a 0x11642ce8137026a 0x184445688d5149e) (w 0xc341308a330c1e 0x1eec1de83c5064e 0x208c40a87d30e7e 0x107c1da8c8f0926)) (q (w 0x160420a853308ca 0x200c21b8bd08007 0x10dc50f40038006 0xe00185891036) (w 0x270c353828b0d59 0x28cc378870f14ea 0x1f2209acb8904c2 0x16ec09a8707148e))) (q (q (w 0x293c32186190bb6 0x1aca09ac2611712 0x32044e186a70516 0x1ee45b783270fae) (w 0x4de13087151026 0x270c353828b0d75 0x1f0419387d71902 0x2e2409a871d108e)) (q (w 0xc345298261026e 0x11942528435097e 0x98430c8a32826b 0xf144de830d0c86) (w 0x206c3dd8b770e2e 0x4d424988231006 0x162420a84650006 0x3fc33740038b02))))) (q (q (q (q (w 0x4a40c485e701fa 0x18641744135823e 0x146409a8a4f0c86 0x2246384137991a) (w 0x32341308137015a 0x119424c8c83079a 0xba64558a30826f 0x140c17983270b3e)) (q (w 0x1f8416887bd0db6 0x119409b848b14a6 0x10e421b84a5082a 0x18ec5274137886a) (w 0x240c1798c4706aa 0x1f2442986e714a6 0x10dc2328137106a 0x292a09bc4350872))) (q (q (w 0x140c17986f705d2 0x1ee440886d714a6 0xba64038813101a 0x10e421b8465026e) (w 0x3443a14137886a 0x173c30583130aca 0x153430786110c06 0x246451881290a9e)) (q (w 0x294c19382f30dfe 0x202c3e088450dbe 0x10d409b8829108e 0x119420f84370872) (w 0x16242c685810a66 0x18642ec8a30826f 0x207419389490d36 0x4dc411881b0f76)))) (q (q (q (w 0xc2c0858908ca 0x8546398c8c826f 0xc9c10d8ba900d6 0x86e1da8c831712) (w 0x294c38c8c7d13c9 0x86e232821b06f3 0x294c48182f31779 0x1f2442986e70e4a)) (q (w 0x11941da821b106a 0x1e3210dc46505d2 0x2dbc37f82170ebe 0x211c3e086df14a6) (w 0x10d410d88290e3a 0x119420f84370872 0x85e2c485810a66 0x85c10dc51d1045))) (q (q (w 0x16042328003026e 0x31545ea40038b12 0x27c4456813797a2 0x69c37f421797a6) (w 0x291410b86df05d3 0x10d425f8a5311ca 0x119425284370872 0x2a8a10bc5890b02)) (q (w 0x205c1e288e713c2 0x16242c082170926 0x302a10bc003082a 0xbce45686911292) (w 0x1ac28182690cc9 0x4d40c587010d4e 0x293a09ac11f0252 0xc9c1da813505e6)))))))) (q (q (q (q (q (q (q (w 0x1b5c0d386f6826b 0x15943c44135826a 0xe3e2458a5305a2 0x10e420a8465026a) (w 0x1c1a09ac437086a 0x20d43738a53034e 0x4d621a8439026a 0x147664187bd14a5)) (q (w 0x20a436f8a5305d1 0x10e421a851d026a 0xba65da86a6826b 0x1a7452787fb023e) (w 0x140c4a48691115a 0x1eec40e8413064e 0x4d441188031036 0x16242c08465042e))) (q (q (w 0x65437b41358006 0x85e4818c390e2a 0x1bc436881910e1d 0x85e10e82168827) (w 0x85c38e81950dfd 0xaf414586a70826 0x10d425f830d14a6 0x85e23284a50872)) (q (w 0xa2c2a6c21d0d4d 0xc9c099830d1752 0x2ddc38b8885078a 0x208c401881b0f76) (w 0x105423282170926 0x153e0cd86c4842f 0x17666268929190a 0x294c38c819b0db5)))) (q (q (q (w 0x10e421a851d0bb2 0xc09a82170436 0xe2c4858108ca 0xed4094832d1751) (w 0x85e5ea8bd1026b 0x293c03b8a7d0c85 0x85c4098c470d86 0xa243538a1f043a)) (q (w 0xc3452982610532 0x129421b8435097e 0x85e2c4858108ca 0x29a43ed857d08a9) (w 0xc3414a8b810437 0x24041c083c51306 0x85c24a8493102e 0xc20a85890b02))) (q (q (w 0xbce63a82f2842f 0xe3c50f8bd3026e 0x10542328437086a 0x147628189ea826f) (w 0x62407e80ff0c3d 0x207428e8a4f023e 0x125441188031036 0x16042328217026e)) (q (w 0x7e209bc0030b12 0x22d446a8c350392 0x2dbc2ea888f0b9e 0x1a9c58c8c5916e2) (w 0xc3452982610512 0x129421c8435097e 0x16342c485810a66 0x72628f81370006))))) (q (q (q (q (w 0x26f409987530d69 0x206c5bb8717075a 0x11940e484951006 0x4dc00185890b02) (w 0xbcc5278bd08393 0x1e520fccc8516de 0x1b9c392873501ce 0xde450f81f91026)) (q (w 0x119421b8439086a 0x85c1418822842f 0x16242c084650392 0xaf20e4c1370006) (w 0x12fc1868a530532 0x85e2528439086a 0x24041e28b170619 0x85c24a8493075a))) (q (q (w 0x1bfa10bc4150b02 0xe3c62681f91252 0x119421b8439086a 0x2a0c41141f9882a) (w 0x4dc0e4821703f2 0x16242c084650006 0x23944f08aa08007 0x127c32886191466)) (q (w 0x124c1e2838908ca 0x1ee209bc4150936 0x17c419388f5149e 0x1aea0e4c8830c0a) (w 0x1f0433d81b71552 0x4ec30d86a70392 0x624035811f027a 0x2a820e4c0fb031a)))) (q (q (q (w 0x1ee20fccb7b036a 0x6d436f4283950e 0x27840fc42f38f82 0x119409b81c908aa) (w 0xf141c48381092a 0x4de20a849b0926 0x214c1bcc43f0dcd 0x13dc28682f105de)) (q (w 0x1a741ac8c79061e 0xc8c1908619115a 0x127c45e86510c8e 0x22e2178c759108e) (w 0x2edc55480fb123a 0x6dc0da86c30dce 0x204c3e483b505e2 0xc341308137108e))) (q (q (w 0x12542c484650a3e 0x126c24983c5077a 0x4de2c08003082a 0x28e43e183e103d5) (w 0x10342828684861f 0x167c0ff874d1056 0xae451889490e52 0x140c3a3438f864e)) (q (w 0xc3c1c787c31292 0x186452783b508b2 0x191c34e88ad0ca2 0xc3e24f864911aa) (w 0xe3e3dc83271875 0xc3c2ba88a311c9 0x1aec04480ac881b 0x9a413c82610d4e)))))) (q (q (q (q (q (w 0x10343e088411472 0x127c32488d5071e 0x1f0c5548518881b 0x4ec4bc89bb0c36) (w 0x7240c6818900d6 0x1f7432341c981f6 0x3014252c3e1093a 0x1a620e4c3b50392)) (q (w 0x1a4c1c744f7941e 0x247433d438f901a 0x1b7c5db8aa901f6 0x1f040db81b50d76) (w 0x726206838f0392 0x2132206c279138d 0x7244238813094a 0x16242998465026e))) (q (q (w 0x124c1e683c5092a 0x160400184150936 0x1f043b2870e826f 0x18644568a330f72) (w 0x72624f86510c8e 0x72411e843f1609 0x726130849b0b12 0x1c941da81a305e1)) (q (w 0x72442388130f92 0x147c4c1830d04c2 0xef41c4858908ca 0x105424d8493078a) (w 0x72609b85810006 0xc3c4de88a30e1d 0x127c32388ad076a 0xc5405c8c7e85e3)))) (q (q (q (w 0x4cc4318c49064e 0xbc438e87490f82 0x176c2dd88ad11aa 0x194432386490c32) (w 0x13dc4a440b9893e 0xc9c0d1871f07c2 0xc3e1f08a3a85e3 0xed417887c30e1e)) (q (w 0x126c1c780b90cc6 0x1c941da830e8173 0xbc64238813109a 0x107c09b81c90172) (w 0x16242c0853308ca 0x1dc45340b98006 0xed410e801707c6 0x2d9c0048013001e))) (q (q (w 0xa24353821b181a 0xc34480820f04c2 0xe042c483ad1306 0x105424983c50712) (w 0x262c0849b092a 0x62c04280fd0d29 0x1f7408f89970312 0x7aa09bc8ad149e)) (q (w 0x30ec1f0831f140e 0x308a0e4c137101a 0x258c129430f98de 0x1a9c03b83d903d2) (w 0x15244c7438f919e 0x12961af857f063e 0x2c841c789cb0d75 0x1c9c26b830f094a))))) (q (q (q (q (w 0x191c47786511196 0xc3e42083e1093e 0xd045fb8b2108a9 0xc3c130836306c2) (w 0x192446a81c91016 0x72624d849f0c8e 0x1f6c60e8a6317d1 0x307c5f4430f9396)) (q (w 0x272c1878455128e 0xc3e24d83e1132e 0x4dc4068c6d1875 0x272c60f8b66871f) (w 0x251c36f81b30d76 0x7241c78a1f087e 0x2354325890d0c8e 0x726187849d0c92))) (q (q (w 0x72442381371025 0x24187849d0c8e 0xe0424a858908ca 0x1604001849b0926) (w 0x7a2004c0b9082a 0x1f6c22a89e1165a 0xa2435381251912 0xeb41868261051e)) (q (w 0x12542c48465042e 0x124c1e283890702 0x10542c080030936 0x1c7a0e4c0090172) (w 0x31b20f4c80d0eca 0x22b40f4894907c2 0x2354325890d0c8e 0x7a6232849f0c92)))) (q (q (q (w 0x1a9c03588bf0d75 0x4cc33888791386 0x176c0f4871d1016 0x7a6232849f0ca2) (w 0x235410bc9ed1295 0xc3e3258649121a 0xe2661083e1093a 0x1b7c1c7c43f143d)) (q (w 0x7a41c4871d033a 0x240e482f108ca 0x124c1e283cd0172 0x1194001849b092a) (w 0xe20a85890b02 0x1634004c43717fd 0x11542b2889c8173 0x1b409c41c98f5e))) (q (q (w 0x1b61f18767072a 0x2edc0c480ff0389 0x1e9c2a3806d0d56 0x7244f08579095e) (w 0x22b422e811f017a 0x297432383fd11de 0x1054232841f093e 0x5e41da87990e5e)) (q (w 0x55c3d480b90f42 0x216c2c485811306 0x1cc2036c58d0f4a 0x6244ce8aa90276) (w 0x22bc0db80fb0d56 0x4dc32340bd8f2e 0xe0405e849f00da 0x2e424a84930f42))))))) (q (q (q (q (q (q (w 0x1ea43cf841508ca 0x16342c080030b12 0x1e9442d8c8a80db 0x163400185810b12) (w 0x1bbc5a48c62817b 0x96a09bc7b10f52 0x1ac32382610b52 0x25e44cd81eb0d4e)) (q (w 0x1e840d183e112ce 0x1eac28181371696 0x1e5c036870d017a 0x16043d887a508ca) (w 0x16243d4879f076a 0x1252036c58d0006 0xa3c56080b90436 0x260c18683b1041e))) (q (q (w 0x216c20a85890b02 0x285a05cc58d0f4a 0x243d083e10fba 0x1e7c23280b90f56) (w 0x16343d485810f62 0x22fc35540b98b12 0x1ac5fe80750d4e 0x124c3d083cd12f2)) (q (w 0x1c3405e87ab0012 0x216c1da806d0172 0xc3d2879f0f52 0x16242c08465082a) (w 0x159446440038b1a 0x541be849305a2 0xc005837f0022 0x87409a40038b02)))) (q (q (q (w 0xe041c184928013 0x2e656e84a080db 0x1ad205ec3e300ee 0x4de5f786d90362) (w 0x4e642289350be9 0x1b0a0e2c29515e5 0x28c20e4cb2f0eda 0x31220f4c313112a)) (q (w 0x1aa20f5c1331166 0x2e0210dca6b1422 0xa6436442f18d92 0x86c2b786b91726) (w 0x2e0210dc1c51202 0xc360e28901128e 0x13cc3b0838d1469 0x23bc34e890d0c42))) (q (q (w 0x140c1f086910d2e 0x293a1c1c3b51292 0x1c7a1c4c9490fa2 0x26e44de439595ea) (w 0x6542a743ad8346 0x124e5b0881c88ab 0x1972252c5030ff5 0xf8440644af8b7e)) (q (w 0x307c4e58b9289ef 0xf02286c6b9128e 0xed44bd43c185fa 0x68c4ca89bc8a33) (w 0xbce179881a8a3b 0x153e09483251751 0x1c5a2d4c5650dc9 0x2c243dd86f9032a))))) (q (q (q (q (w 0x4dc2fd87ba8b7f 0x176621a84848b9f 0x1a7a1a9c26106a5 0x69c0d585f7123e) (w 0x28644ad8c608beb 0x5e42fa86c50cde 0x1b1c0d386e88beb 0x6340428c5c8bf7)) (q (w 0x17d654585f501fe 0x104e20984550bf5 0x2f222ac8ab1739 0x74c5a740bd876a) (w 0x11403885ac8bf7 0x22b41eb8459149e 0xf8c250864711de 0x7c404345ad876a))) (q (q (w 0x18fc3338518810f 0x187e1da8a608c17 0x135231ac1ef1445 0x208a0f8c39b03e2) (w 0x11544a444938926 0x1d413c890488ab 0x1ba40d586a28c77 0x20840d187228cbb)) (q (w 0x1e140d1870a8cc7 0x1976413865c8ccb 0x199e2b2856b109d 0x2bfc5dd85130ab5) (w 0x156e12d86a68a27 0x16e630485b91385 0x75427482ff1419 0x3ac38546718b42)))) (q (q (q (w 0xcd415740e981d2 0x3ae1ae82c1152a 0xb0663c8c470f61 0x25620fac02b03e9) (w 0x2bfc1b78531078e 0x2b12342cb3109be 0x96a349c2ff05f2 0x2e2a345c2590d16)) (q (w 0x5fa34ac17b10c6 0x784269469780ea 0xa241b0469989ae 0x12c42ca8b73157a) (w 0xeac1fb469b8b42 0xa243428531111a 0x2bfc27e8ba509be 0x13f63388b730512))) (q (q (w 0x2c0c17c82cd06bd 0x13ec57f828f16f2 0x19c426f869b09fa 0xb363338aab1062) (w 0x2f8413485ef0cd9 0x2ca227dc07f04d2 0x149c16e867f0bb6 0x1afc5a9826b0912)) (q (w 0x10fc3fe42dd80fe 0x161442844898cce 0x11ac23b880f09fb 0x19b6198859c8bdf) (w 0x1a1616d82d71249 0x199a34dcb410d4d 0x28aa35cc7fd086e 0x1b6e57f8531078e)))))) (q (q (q (q (q (w 0x212448284df04c2 0x1f9441884fb00fe 0x39c55587fd0cce 0x1224371819b05ce) (w 0x137c14586da89f7 0x1ff433387e51062 0x2aac58084fb0d4e 0x5640ba870289f7)) (q (w 0x2e7c084831f019e 0x47c32886190b92 0x216c4c384a30792 0x199c3f288311456) (w 0x66c17380e70ffa 0x21b2067c4890dc6 0xf840acc6171142 0xaec05989268db7))) (q (q (w 0x2244084807900f6 0x128c32885db0b92 0x1b6c5cf80e7130e 0x1f8c417826f04ea) (w 0x1b8c0cd82e70ea2 0x1ae440f83e10912 0x2cc0ac83588167 0x1224371819b05ce)) (q (w 0x212435c881f07c2 0x14c2059cb0109f6 0x212413084df019e 0x30cc03a863b120a) (w 0x1ae440f80b30d7e 0x2aac33382e70336 0x12243718b0101ce 0x203c2c784b08167)))) (q (q (q (w 0x12841c68469099e 0x199c26f83e307b2 0x207a067c8511556 0x191c0678109886e) (w 0x5fc2eb85d30c5a 0x1ff433380750332 0x33e24486e301ce 0x1afc50983ed1455)) (q (w 0x20c426f85a1019e 0x2aac3fe86670fca 0x21c1138692819f 0x1fc3538abb06c6) (w 0x1afc3e2883100d6 0x1a9c55d825d03de 0x176c4488b2900d6 0x6741f084a30ca2))) (q (q (w 0x1ff43338437103e 0x122437180e71556 0x2cc3e280cf1092 0x251c5bc40879602) (w 0x266c2f78703119e 0x20c431a8437103e 0x191c55587fd0cce 0x18b41ec838d0ba6)) (q (w 0x39c0cc817f0bae 0xf9403a84890dc6 0x1f140678849010e 0x13120accb010166) (w 0x1dcc13582dd0d32 0x18b41ec838d02b2 0xf940cc817f0bae 0x2124043809300ea))))) (q (q (q (q (w 0x2aac05987c5019e 0x12243718b0101ce 0xf8432884a2810f 0x1eb452d87028167) (w 0x1b8c1738a3112ea 0x194a067c0870912 0x2cec0c680ff01fa 0x16cc20787f682b3)) (q (w 0x1a3405f859d02b6 0x203c3d6845b065a 0x194c0208151029e 0x62c07f80fd023e) (w 0x15c43a887e3031a 0x22b446a87fd010e 0x11dc25086470c92 0x17442dd81590e06))) (q (q (w 0x1ac3fe80870166 0x266440740b387c2 0x7be23b84690e06 0x2c54364822716f1) (w 0x186406787c51576 0x1a9c0f784a10ca2 0x64038807d0d7e 0x199c41885970166)) (q (w 0x1ac04384891556 0x14243d6401987c2 0x2edc0a7880f0e06 0x3fc07e865302a2) (w 0x160c421818d0316 0x14240ac870280fb 0x1eb44218585101e 0x6442885870b06)))) (q (q (q (w 0x42403587fd010e 0x106a00cc7fd0cce 0x23b40c6818b01fe 0x62421484628167) (w 0x1194329815100a6 0x622113c0b311da 0x89c0148a0b08c2 0x89e3fe80870166)) (q (w 0x89c407846b0211 0x1a02113c6670ffa 0x34c2a884030c66 0x56c2ce80d1054e) (w 0xcb4094868d13f2 0x160c2c888510f5a 0x23541eb83b51086 0x17442dd88ef115a))) (q (q (w 0x266c32886470c92 0x203c35c881f07c2 0x122437185710aca 0x13f2068c2270032) (w 0x192448688d5042e 0x89c1f0899b0c96 0x424068858f1086 0x30aa068c6670ffa)) (q (w 0x134a069c14111da 0x191c26b88ef138a 0x207c234850b0e4e 0x90c069880f0d72) (w 0x2d4c1b0826b0eee 0x272c1a087730d7e 0x214458a8b79119e 0x642448aab1062)))))))))) (q (q (q (w 0x1c0c4a387fd02b2 0x34e333808701a2 0x161c4078c7b0f59 0x90c3b98b530906) (w 0x9845bc88d10686 0x269c421836105fe 0x251c0698583068a 0x21c41880d10e06)) (q (w 0x2ca068c6670032 0x103435386bf0112 0x1f1404387fd152e 0x2ce24486e301a2) (w 0x34e30b88a10945 0x1ff433381090166 0x5661f081088167 0xed411b8467077d))) (q (w 0x25c285899b0742 0x22841ec83d70a4a 0x280c477890d0b82 0x9e430786150c2e) (w 0x113c2e7081a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,133605495619799),(4,37782879880570133010571293),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,8928737604159041437711),(17,14362820694),(18,109962371203209),(19,7674741834561635860620),(23,111234457600773039487164461),(24,1630359),(26,136123914096138966376498872388426949271558),(28,6789163014883785252999),(52,7121258451406152687760),(54,1135030266232520905),(62,42041744242184325229064048435098558496),(65,1058442681200550027),(67,133051511095351),(89,73148092274061835149697056),(92,29319845686892974311612430),(93,52174511276858908223245567086349860904),(94,32342344757422826727931921),(96,66498742214450520209424524),(100,7121240444704224657556),(101,14631461015),(103,792354770394168390563968507936),(104,8929093389083252023328),(105,176478126473248),(111,106115422945461),(116,117658348617751),(117,58337460004466084392616056),(120,12323478933583933390862),(132,1121529362551554144),(144,11585118260681968443421),(146,86871082655759),(154,37782879880570133010530333),(155,1008889889078911009),(156,41210814413745933865844880044882092058),(161,7896048723000072126550),(165,9150427321111833264248),(166,120407194804371),(172,9187568538022331686993),(194,716157013416091783),(222,2312459644815663473045342135779359),(224,873790146729820294),(225,873792345753075846),(226,136905372475561),(227,124804368777350),(228,100954603745421208274419759),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,1026919682631073959),(242,2089335797133173826439968242941962),(244,309504657079788838461712367642),(245,27808651527886044909617183),(246,10847144912192706764806),(247,73145878790880378921689181),(248,1040455773166362759),(249,95668787273862),(250,126455112851599),(252,1035933477612822561),(254,1621361843598065703),(260,1040455772025503878),(267,940945658153299779342303985744),(269,9187564042674343485456),(272,10994736874783114616842),(275,153823748583610441878666298729485851303950),(276,1053944578930204810),(282,132506252443793),(284,1026919682966642856),(286,864778000075071521),(287,8744810635517526139046),(299,1445673074652561425),(312,153824246902122092289668271055942659096593),(318,842269349196734606),(321,8043645190835213647905),(333,8855301948225745174700),(335,1080969475564880016),(336,15906381997),(340,9187564032778806075537),(342,11289920813158069854226),(343,102266662445202),(344,6936818043812565958802),(348,114859759342597481028821024),(350,711654513233231905),(352,856730678146176985348088758364),(358,73148904399219425383694391),(360,1013428127887097976),(372,87421510361134),(373,1116998270905221177),(374,11806208973589042167833),(376,8265010636518528974944),(377,8634085138375918829601),(390,9187564039375808602208),(391,106694824587215559564427344),(396,851283146326794409),(397,842269348727054478),(407,37781330205425513064038426),(417,139101174341777),(419,76473561164692741804105885),(421,34154552751076428336021521),(422,1135035757280059467),(425,1441249191900184632),(434,1085473625686343825),(438,194621209362531),(439,15571148995),(440,128657491845258),(444,1135044009724444696),(445,15101141145),(449,571966081251154743316080975932),(450,436899193714614294),(452,37783101309053563839152154),(455,128657290109034),(456,1504258906229702670),(458,8855491084563197567006),(459,2069018727022511956627962493747206),(460,1085494518957662409),(462,9187564043226314358984),(463,1035946125889290383),(465,1292559484488859662),(467,8966153565944704819334),(468,109413823348873),(470,240188176272882659873069162527),(471,53198934853679317580349574),(477,136355549880488),(480,106114617516185),(503,8892357587952331268290),(504,76472970819354333076275345),(505,8892357580805304238225),(508,131956429430928),(509,10603913246),(513,12470512451469814947858),(516,123708816728209),(517,133055538421906),(520,1630361895557619754),(521,864778000343957537),(545,8892357587952868016281),(550,1121521665232617625),(553,136353804820632),(554,309519165923766780676683456544),(569,123315045737123898500644930),(570,37781330205429361757511722),(572,8412728729038447247554),(575,8412710713539151020189),(578,9335079445721964413122),(579,75264524628598619060584605),(580,16241598519),(583,9335079443521531822237),(585,9298240005718076661856),(586,1135030266232520860),(587,4169450602747650113553),(594,109412398870107955571154991),(597,125903880405126),(599,2957581),(600,16242262243),(601,34156102444244795526479898),(602,297137347494716228791800496162),(607,16175112400),(622,13282196222757367775272),(624,9298244509318174605513),(627,623997044324478254521815269548),(629,1135039063399415980),(634,13356005721448725102634),(635,1080983763846643793),(644,34156102444244243623182365),(645,106390084321065885076029457),(646,9187514482735060926480),(649,616567288468577138173910843565),(650,11585037196439035723823),(652,13356005721448725102683),(653,1080994218401956012),(654,29319845736432572427624479),(660,9335151503315935133873),(669,940939013525403965817992208413),(678,95664692748331),(679,27808651491859996669722653),(680,13724918087124272185396),(684,1117027414004367540),(685,96768432914478),(686,1135043461982617780),(697,14462787848422581518390),(716,14020088509751939129436),(720,139104932995265),(723,14351864145614343323654),(724,136349642842136),(725,14499438098204019736582),(726,145656971797817563039802907948494673379345),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,34458149440692921592774690),(731,309519165923712737481087778833),(732,1418651476888338449),(733,3547451),(734,8265127720761850642528),(735,1008911880251736097),(737,3547409),(739,3449113),(741,16913186940),(743,1008911879848984609),(744,3547421),(745,3383583),(748,9335079445721964536002),(749,3547423),(750,14499591230488700059682),(751,309514329630138465305336471574),(752,14794739135668052885538),(753,3187043),(754,3219811),(755,96217939001483),(757,106115490029721),(761,3481903),(762,64986662602727998372716577),(763,684627416971264024),(764,3186995),(765,9298244509318174343337),(767,3383607),(769,3383611),(770,32340979549718945017839630),(773,12802603399237438554203),(774,810742502202261534),(780,3547457),(781,58034896418080613427060769),(782,436893149017931790),(783,4169446099150908424206),(784,1504261105521393734),(785,309519165923789298674753200160),(786,3724379633863331451581623441714062134666674182),(787,8560329705971848167591),(788,4169450593403546238990),(790,3481935),(791,2974031),(794,1121523314097250473),(795,3318099),(798,32342160285446053338234894),(800,3514715),(802,1035908187906162790),(806,3023201),(807,12802603372845937917984),(810,1080944184179867760),(812,1504261105521393678),(814,711654512695713825),(816,563003284097794077),(817,9150593953745940783137),(818,1008893182312103969),(819,16644980791),(822,14020088509750529499165),(823,702641815480746012),(824,1121529364297031849),(825,1116972981198831736),(828,32644945066126123295170586),(829,1053922586415644778),(834,19647258443769185967489047),(835,53328394534929),(836,3394610781114079592462),(837,1049465168827113642),(838,11585118278274758623261),(839,117660697698485),(841,75264044855604722401665196),(842,86445058993852977741291542),(843,1288047087694561297),(845,87421241925678),(846,3383659),(850,1558304301049856026),(851,1425454),(860,16242188343),(868,12953493680),(869,5050916748228279694518374927654944),(885,11806208973589243494429),(900,1135039612953878729),(912,86869069873182),(918,7121294494496553648182),(920,837749804301860922),(921,864771402066083904),(922,32342160285460896812359702),(923,63145348290970494991996903881989120026),(924,963869287847886934),(926,981864992377716826),(928,1008886590141939808),(931,109411771653769707727052827),(933,34156139261156903793066016),(935,1562766664964194318),(939,2951812335760220307470),(941,1135006073687965820),(943,10551803352778528759833),(944,13577366650333239771233),(945,8080597228530393317516),(947,1504255606821888014),(948,4169432588351288246304),(949,3579082717203525926941),(951,136354475983053),(952,103916332540050),(954,1117024664487215302),(955,11879637135),(973,6862904954082770862138),(974,114857140170669537115316284),(1005,106115020071065),(1015,9187505493131415535773),(1017,11584821020907001929754),(1022,16242098231),(1023,117660697624729),(1024,864776900026572833),(1028,15436824666),(1051,15705358442),(1052,16108011632),(1053,16644980966),(1054,1040449725516537879),(1066,8264925050529462878257),(1067,1080969473349263407),(1068,1504264404458881094),(1069,125359158337730),(1070,2629919),(1071,15101239504),(1072,1292568831210160160),(1073,10551947470165694996502),(1074,1292568830941724704),(1075,8264979067335235330075),(1076,1094503917638443206),(1077,1026938926232256665),(1078,1585320400517603359),(1079,29319808824921777947009053),(1080,614091710584585833374241325254),(1081,1508768004556062768),(1082,14206428078128464511811598),(1083,1585329197751148561),(1084,10551947470165694996494),(1085,86441775180659589822799886),(1086,2031703),(1087,2031830),(1088,2031846),(1089,11142315338119512449038),(1090,1008911880251637793),(1091,282280554095039643588122443794),(1092,11806479192865622130736),(1093,14020088512500382261301),(1094,132506722082992),(1097,106115355795602),(1099,9298028306845622304814),(1100,309519165923789306921090285597),(1101,118208171548814),(1102,716157013415608374),(1103,963850593868234838),(1104,3514721),(1106,1445708812874547232),(1107,2951812344557387202574),(1108,1292586425543950368),(1110,3383643),(1111,7084387477404552478753),(1112,9335043399328464011404),(1114,3416379),(1115,2580767),(1116,1134987379708313724),(1117,9298028310144627409052),(1118,3579082717203525926944),(1120,515043509754858294182025461899),(1121,963857192078991494),(1122,14362869824),(1123,14362591262),(1124,80273610948662),(1125,3547439),(1126,68915892971990466314748043),(1127,106114617548957),(1128,139101174358189),(1129,68916483330841323259461772),(1130,3416445),(1131,136354475982944),(1132,1843353),(1133,16644292638),(1134,87421510426771),(1135,102815008759955),(1136,788217356300238987),(1137,14430003350),(1138,16644571200),(1139,16644833376),(1140,15033172055),(1141,1085473625686343855),(1142,120410952949907),(1143,3383631),(1144,2892111),(1145,1418702609883824188),(1146,3416411),(1147,9298280537558256320614),(1148,9298028305192797995054),(1149,1292591923034980366),(1150,2951794321361710825489),(1151,7895909072372920229905),(1152,132504104575133),(1153,1134992872366907451),(1155,792357796103220073476047437872),(1156,136904567160984),(1157,16174882992),(1158,3481969),(1159,1135030266030686301),(1160,94905289007684416478355482),(1161,76171477090079192420417688),(1162,118208171557017),(1163,136352328261805),(1165,3121515),(1166,87421711728787),(1167,102815008694411),(1168,9298276025712023183453),(1169,1135037413930442924),(1173,11142315338119445266446),(1174,55617118538808251510825103),(1175,8633913992245169733770),(1176,7674638260566769148044),(1177,122407096840658888262115334),(1178,9150639005139001606187),(1179,837705268711596057),(1180,3121467),(1181,103915594293390),(1182,96218677321870),(1183,11585073225236054728730),(1184,136352327458880),(1185,3416427),(1186,14362927238),(1187,136902151151773),(1188,14020088508102268911676),(1189,13577366650333239574576),(1190,1116998823077904536),(1191,7084252354570109820987),(1192,1026942224767189186),(1193,986406526565638286),(1194,1103507266723184834),(1195,1026944424528675010),(1196,1121521666641985730),(1197,87421510361227),(1198,8117436682278578323596),(1199,10671513742),(1200,15101296841),(1201,127558851551271),(1203,34156139337732941200875552),(1204,1121528813870096557),(1205,1089990971020664967),(1206,9298244509318241714380),(1207,18136064199188913963876366),(1208,309504657042854804172140847118),(1209,123709823754385),(1210,11806479192865420607517),(1211,1085497268139204777),(1212,508960090381434894),(1213,13356005721448725102666),(1214,1121528813870252208),(1215,1026944423790395545),(1216,12765709907790410276893),(1217,76171219020335037466517712),(1218,1121524407836917814),(1219,3579028655864109285398),(1220,3579028655864109285390),(1221,1292583126337929242),(1222,86446239585456102966550550),(1224,1585335794821455904),(1225,12765709902292852490266),(1226,190771777732640),(1227,131951059804241),(1228,120407194837134),(1229,1585329197751697440),(1230,716158662482206859),(1231,194069171617862),(1232,436893149286678560),(1233,4169450606599229636640),(1234,4612194984016132972636),(1235,139101174431901),(1236,106115422945437),(1237,8966176093294126874824),(1238,1013431422461591580),(1239,226505905635360),(1240,4612172457219889520669),(1241,8117414170877511278732),(1242,4169432588349073522705),(1243,1878069771338743868),(1244,1562802403186180128),(1246,12765561280205473407007),(1247,436899746356125713),(1248,1121528814205984976),(1249,1288047087694594065),(1251,11806208971389683367961),(1252,990879339733221515),(1253,106114483200145),(1254,1292595222710714416),(1255,5050916748228279694518374927663136),(1256,1441249191900184608),(1257,1657386792527601681),(1258,2951812335760220307473),(1259,10671538191),(1260,4169297444625050714129),(1261,1558330689328922698),(1262,9335174022963675136194),(1263,596757225045801650684908077250),(1264,623997044324487282064988283088),(1265,117660697624745),(1267,37783101309053012942479389),(1268,37783101309038718284464145),(1271,4612208486017445355549),(1273,1121528813870399686),(1274,7158129430352400441490),(1275,118208171483271),(1277,8855306451275415355536),(1278,132504104689837),(1279,13577366650333239771216),(1280,4612203982417885093917),(1282,12765709898993713274909),(1284,66498742345067553988214924),(1285,118211594018951),(1288,132504104698001),(1290,68915892990005414580166795),(1291,124526480426531339891343440),(1293,4612208489316651335712),(1294,29319845686869884500394006),(1295,16644915306),(1296,8892357587952868188354),(1298,2150183021712667094620374800023562),(1299,86865042857999),(1300,1657386792259428400),(1301,1121521665970897090),(1302,136902151110809),(1303,136902151209113),(1304,11806479192865622130720),(1305,11806479192865622065184),(1306,127006881423459),(1307,11621863147636018077725),(1308,37782510941170765541015584),(1310,10671538203),(1311,9187564041576979857602),(1312,716158662817660982),(1313,563003284097728541),(1314,136349642924089),(1316,309514329630138468605683433504),(1318,1026919682631098536),(1319,1558304301117038618),(1320,4464548965583463874585),(1321,8412728729037172129949),(1322,98967590600758),(1323,1085463728873414798),(1324,623965304708415998803279527983),(1325,102815008792718),(1326,3579082731498653696032),(1327,842260551895662646),(1328,508960089173131278),(1329,106114684625049),(1330,106114214731921),(1331,990894734506696851),(1332,106115221594269),(1333,869298643206905910),(1334,128108541042822),(1335,702630267856855094),(1336,869298644482064438),(1337,66498447057536491931697290),(1339,869296444452053046),(1340,10551947455322220896270),(1341,309519165923766777377276010522),(1343,67707778714526292569571424),(1344,16616688737389691836617105506075492358),(1346,8043748777478558138458),(1348,6936682921528617214091),(1349,118210050646163),(1350,48060409819999336426815512),(1351,968382784086392978),(1352,309519165923789295375412863002),(1353,8855274904080005603375),(1355,96718234826095207838384153),(1356,127008760782983),(1357,117657945956491),(1358,1121528813870399654),(1359,11585118260682304167978),(1361,15436873824),(1362,1657386792259166225),(1363,1008885488952279121),(1364,87421443252359),(1365,1982694),(1366,1753191),(1367,1884374),(1368,1585335794820972573),(1369,160949132097932079029763121166),(1370,14631485530),(1371,16913318012),(1372,1504264404458881038),(1375,8412584591307564245127),(1376,837768498281513018),(1377,96217938993287),(1378,8412526042313250930856),(1379,6789108968389319221384),(1380,9298244509318241452204),(1381,1080969470195408960),(1382,1094503917571063974),(1383,1094503917638443174),(1384,101716571013289),(1385,1135026963334570077),(1386,8264857502583775559738),(1387,193521630584864),(1388,123159598211216),(1389,72846340947976033335263408),(1391,8486335536606225973407),(1392,118208171581587),(1393,1013422628717961364),(1394,788217355763310608),(1395,968370137823658119),(1396,9187505475537685807239),(1397,12987489691781638602784),(1398,6936818043812565958807),(1399,79168461463567),(1400,1135030815786868892),(1401,136902151110825),(1403,1044962120163614886),(1404,8412728724089973784721),(1405,18136064199188363872485390),(1406,1053944579802652841),(1407,1121528814205984944),(1408,16241639454),(1409,9187577554575019221164),(1411,16108036281),(1413,9298140884736309698590),(1414,1121523315976298665),(1415,1139516820946280621),(1416,96768768655499),(1417,7121294485151041167390),(1418,9298280542513239957673),(1421,9187347845151808798750),(1422,532372856252041408883350126726),(1423,9298280541963685331113),(1425,1085473625149415478),(1426,131947905556534),(1427,869293696008462390),(1428,1288055334098952214),(1429,716156463526002742),(1431,1134986279256858705),(1432,16175112368),(1433,864770297587687439),(1434,37783101309056312685330464),(1435,7084252339176946802713),(1436,7158129430351393734795),(1437,87421711663243),(1438,96217939026059),(1439,1121523863249158325),(1440,96217938968721),(1441,1116991675178483832),(1442,9298244509318241714317),(1443,9298023757610624966720),(1445,8412728729038178762909),(1446,124806650757288),(1448,8412526040113757872262),(1450,9150566931049000927325),(1451,1121502422705234089),(1452,12550225974),(1453,842241857379213366),(1454,9187505493130475708561),(1455,133601266843678),(1457,968361341193633816),(1458,810742502202212376),(1459,1053941280395296874),(1460,12765709907790813421594),(1461,1884275),(1462,9298140877039728304144),(1465,9187564043226314031272),(1466,1139547611231748280),(1467,1008926170479853643),(1468,1089996466230231208),(1469,15436283928),(1470,1053944571010342955),(1471,1116972981198831731),(1472,1008905284121591904),(1473,702645114417979425),(1474,2031858),(1475,1982585),(1478,1008893188151312417),(1479,225322920576877649162462814222),(1480,106114684649625),(1482,225322920576877649162462814225),(1483,8264974609920868843616),(1484,1008893184392421391),(1485,87421510344839),(1488,8412728714190879137937),(1489,106115489980561),(1490,1085463728873529489),(1491,106115489964177),(1493,846763051944345693),(1494,64683398121143515860746326),(1495,8412728728487013326993),(1496,87421711753363),(1497,1414224295198343194),(1498,96217939001489),(1499,87421711687819),(1500,117570471193471488694116358),(1501,1121530463808970936),(1503,8412728725188478476433),(1504,87421241901083),(1505,86742825904327642453377050),(1506,539806541522666624701040877714),(1507,716158662683549838),(1508,1121528814205984849),(1509,15436218384),(1510,1121528814003945488),(1511,136349105971216),(1512,16644784218),(1513,16913465468),(1514,16644276252),(1515,37782879876034095910985742),(1516,16644177936),(1517,15436562490),(1518,837719562094108699),(1519,8117490716677812420753),(1521,19647073926784454924427278),(1522,37783396411922195417628704),(1523,810742502202245148),(1524,1080962878159519856),(1525,9298244509318241558704),(1526,1121529913448792245),(1528,9335174030110903369933),(1529,132506721984685),(1530,8892353066758370107560),(1531,106115288629401),(1532,111225787599529899735777297),(1533,8855491099955487432747),(1534,837756396002205711),(1535,16644522042),(1536,106115422855313),(1537,7121271967152904314910),(1539,864774697848676383),(1540,711652310518341665),(1541,16644964464),(1542,981883686357368922),(1543,711654513232846881),(1544,9150566947541339070491),(1545,136353804320784),(1546,7895891089862395871265),(1547,810742502202146832),(1548,54408008319310178454085665),(1549,12987642854854053601312),(1550,869293696008462448),(1551,136902151053457),(1554,981863889644150799),(1555,76170370100764090078830625),(1556,8855139800492855271457),(1557,56826155056903920744022156),(1558,869292046472192081),(1559,8043649714780571410522),(1560,9298140900131283918875),(1561,1089950282312065105),(1562,9298212957725321977899),(1563,9298244509318174482601),(1566,120407194738827),(1567,1094495120403849351),(1568,87421711728779),(1569,594281947880267333963476230187),(1570,67705712670180088998838368),(1572,12765561280206010277919),(1573,74960522110598757613805688),(1575,8264843959342521901081),(1576,67706967192906584519057504),(1577,9150233644879191466009),(1579,1288114707726852113),(1581,4612194984013112664081),(1582,702645114417717281),(1583,968370137823649937),(1584,702640711069343769),(1586,44131105699797613446176793),(1587,9298280541963685273767),(1588,76171514199766513923932329),(1589,76171514199766513923932334),(1594,1135043456008691771),(1595,5111761502066994175337067939487770),(1597,32342123342433154566053902),(1601,623994323983066653078063677499),(1603,264946673646399610962649014286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c3fe815901a5 0x2142069c6b9103e 0x1a9c04480cf00fa 0x207c11386bf152e) (w 0x1f14059880f0d72 0x21c0ac801901a2 0x122437186670ffa 0x42200cc0d30fc6)) (q (w 0x272c5bc407d836a 0x1afc3818947183e 0x1ae440f81b30352 0x20c400c807d0f8a) (w 0x1ff424486e30cce 0xfdc4b48ba68033 0xa24298888d1592 0x137c2588b730732))) (q (q (w 0x163c166407d8b42 0x2aac3fe867100fa 0x199c00c8849010e 0x9f4564407d8936) (w 0x16b435f828b0112 0x1644258884316e6 0x273c36583310f5a 0x5e43a887e308d2)) (q (w 0x6442484df010e 0x1f140da8aab0cce 0x214424486e300fa 0x33e04481ee8167) (w 0x22840678c330945 0x2dcc3658a310c2e 0x163c2c984b10f5a 0xb9c42880b3101e)))) (q (q (q (w 0x2aac03e87c5036a 0x21c33380191092 0x2f22043c4890dc6 0xe3451589a10a22) (w 0x210c40789f3076a 0x2ce2c185850962 0x6d43f28831010e 0x2124555807d0f8a)) (q (w 0x1b8c3fe86670032 0x20c405940878912 0x1f43e281b50fca 0x199c00c88491556) (w 0x2ce24486e30ffa 0x137c2c88c6715ed 0x163c2588c68819f 0x1eb43658469101e))) (q (q (w 0x21c0598851019e 0x1f9403e87c5036a 0x212433384890dc6 0x1ff40848aab0032) (w 0x258c1ec40198cce 0x28c203ec8ef04a6 0xe8c0bf408790ba 0x7c0fd8a808167)) (q (w 0x94c12880b5008e 0x176c465817f02fa 0x9144be401f856e 0x4fc0c440b59382) (w 0x34610084b4819f 0x18641ac801f06ad 0x6600c8790803f 0x2aa069c85b015d))))) (q (q (q (q (w 0x29c0bb410982ce 0x5660068b38814f 0x59e02d813d02dd 0x18720f7c2e706a9) (w 0x11a422c41fb87c2 0x89e0cc86d08403 0x2e2122c60b1301 0xc6c0c740b987c6)) (q (w 0x3fc07e873284bb 0x90412380ae84fb 0xa9e26f836e848f 0xf4215bca4505d5) (w 0x129a02bc04d00ae 0x119452742bb95f2 0x4cc4c58878859b 0x263434a879e85bb))) (q (q (w 0xc6e212817a85d7 0xe660dd81bf09f1 0xccc19d88ff0f6d 0x1edc2f586d48677) (w 0x227a1d1c1ab034a 0xefe5548bb711be 0x237c554891f113d 0xefc38943f78e26)) (q (w 0x1fc40da81a30daa 0xccc347835e877f 0xa4c4f1440d8046 0x8c600840d0e72) (w 0x6541fb86d4881b 0x10343db8023034e 0x1fd43e68bbe87ef 0x2f7a20dc3f70dea)))) (q (q (q (w 0x106c1df44258916 0x8c3db83f70dea 0x2f1c5d643bf881a 0x6b437a81a10e26) (w 0xefc3f88c150d62 0x103619b82b087ef 0x227c02780510046 0x1c4c5d887db07ee)) (q (w 0x1edc0d686f50342 0x1fc460a86b1036e 0x4fc01143f7877e 0xfdc07cc0f90312) (w 0x30540d086f50e26 0xefc35887f1035a 0xcdc4d989a887ef 0x26b425383c90046))) (q (q (w 0xfdc3fa87cd12fe 0x28bc43f441b82ae 0x67c20d87b688c3 0xefc35880f90e26) (w 0x1ce417e803881f3 0x8c230833b066a 0x6ac0c987b70e26 0xefc35880f90dea)) (q (w 0x4fc5cd8a5a8073 0x66437a87130046 0x1ac401c86d5034a 0x2bb40c44039877e) (w 0x66437a8713027e 0xbe436a8239034a 0xefc35887f50602 0xd841af820b0046)))))) (q (q (q (q (q (w 0x227c0a782b081f3 0xcee011803911be 0xc7406480c50561 0x1c4c0c986f50286) (w 0x253439c82390676 0xe41df86b10fea 0xd841af820b0046 0x1a408140c581f2)) (q (w 0x6640a187130312 0xbdc1d186d50dea 0xefc358835f018a 0x1b52034c0230072) (w 0xcdc37a81a511b2 0xefc358802300d2 0x294c221406987ee 0x43c4e440c586f6))) (q (q (w 0x237c0c4889f135a 0x1b5437a87130286 0x1edc0d881ab033e 0xfdc01c80690046) (w 0x26fa01cc3bf0d62 0x3262348069876a 0x14c204fc09f11a5 0x3540b740f989c6)) (q (w 0x1c54284871c8207 0x1ba438687170e3e 0x1fe42b8878c8287 0xcee1628b3e8473) (w 0x232c1ac82d5049d 0x1fc5f1437b8c32 0x1e042c687fc8747 0xbe45f643bf8046)))) (q (q (q (w 0x106e238838887ef 0x7d612d81f504b1 0x9665d784490909 0x2fe2221c46b08b9) (w 0x310c549446184f2 0x110a241c25304aa 0x29040c444438252 0x12d659581888913)) (q (w 0x1eea0cac1950dd5 0x22dc09044c5980e 0x5f2090c2ab0ebe 0xaae03983e7139a) (w 0x2542271c2e71565 0x208a1d9c11d0766 0x67436e44fb9572 0x131227ec71b1032))) (q (q (w 0x131636c87170336 0x15a400c4525847a 0x16b658587168b3b 0x17064cb8aa71039) (w 0x176002805d075d 0x1be22e4c31f06bd 0x200c40d88230012 0x2812004c90f0f42)) (q (w 0x22b42e981230636 0xc6c2c483948637 0x183c30888d50b3e 0x14aa1cac4710b3a) (w 0x1c5c280844107de 0xe544e7859f09be 0x1c64388871b0662 0xc6c46a87230e1e))))) (q (q (q (q (w 0x158c2b6860f0c22 0x1cac2f0439588e2 0x103c25c85510d06 0x19b415c859f046e) (w 0x1734348815d02b6 0x15c41fd81230636 0x7fc23885630ad2 0x1dec4ba833106ae)) (q (w 0xc12091c571072a 0xaa42aa8bbb088a 0xf620adc1d303b2 0x1d4354423787ca) (w 0xc6e2c6859c860b 0x2aba1cac28706c5 0xfbc22843fb883e 0x2eec4be84171216))) (q (q (w 0xa345a8440f9662 0xa2c29844178526 0x11462748530888b 0x1ab225cc0750d81) (w 0x1974378870f0326 0xb4621782d089d3 0x4d20acc01102b1 0x66c271413588e2)) (q (w 0x1760e9805c89c7 0x28920e9c4bf1305 0xa9c0ad41bb8376 0xaae13582aa82b7) (w 0xe0a25fc1d90a25 0x21840be438388d2 0x248a289c07304ce 0x56e57f897d02b6)))) (q (q (q (w 0x1be2298c1410311 0x260442245518252 0x155642987051022 0xb322e6c5811061) (w 0xf742f884a711ea 0x30aa166cc7b1106 0x47c5d545e18092 0x1af22f5c45f08b2)) (q (w 0x16042ce45ef80ee 0x182e1f088988be3 0x200c5bb813313a9 0x22bc3d046158d6a) (w 0x303c62786d88c67 0x194e3a7845a8c77 0x197636b80e70f05 0x199e37285650d99))) (q (q (w 0x8f2336c1330d49 0x2bcc262423d95e6 0x18543d0423d847a 0xdc2262c7171036) (w 0x34047405380a6 0x30b41b0408f800e 0x13ec1a688128c2b 0x198c3e3434d909a)) (q (w 0x198e10e841089f7 0x19c623485191035 0x18be279862f07ad 0x1ee40bf82e7010d) (w 0x1e0c3cf865d0dae 0x1c7c3658722810f 0x2d7c193838314a2 0x16b4386870f0d8e))))))) (q (q (q (q (q (q (w 0x149438a87170e4a 0x3de07b8ac68d03 0x138e3ca84e30dcd 0x15fa1bdc37b0cd5) (w 0xcc43d842fb85f6 0x1ee2341c9030dde 0x216c4ef468f968e 0x6ac35a4695882a)) (q (w 0x1a6640086f90f76 0x1142352c3e10f55 0xf7c2394451850a 0x16ba1efc49f0946) (w 0x7fc2cf82b90466 0x6ea119c35706aa 0xc4c1888047045a 0xc74161816c808f))) (q (q (w 0xb0e2c68b00845b 0xc762cf89390629 0x151a204c40912ad 0x168c0e944738af2) (w 0xc2ca41d38a56 0x165626f86948a57 0x1c4423c8003118d 0xe422d1cb010e32)) (q (w 0x2e121c8c4d910e6 0x15a401144d98006 0x1ac62b187e88d2b 0x1ee235cc3451299) (w 0xd2a35fc6d705ce 0x67c354434b833e 0x2f743c146db8ef6 0x1b8e53c87828dbb)))) (q (q (q (w 0xe9a374c58b0005 0x163400c43a7800e 0x1aa437ac56b0dd7 0x14bc28089b08e07) (w 0x96c035865907ba 0x1af431f82890c5a 0x8741c48a4f0d4e 0x4d41968129042a)) (q (w 0x11c41da87030d56 0xb4c1a98afe8e07 0x1a345ec86a91796 0x190c35e86190b76) (w 0x26c452783890a02 0xcc423883b50252 0x25f21a9c7030d5a 0x138a381caff078e))) (q (q (w 0x138e39287c900fe 0x211c0da837b0821 0xdee3738c350f2a 0x204a389cc3717e9) (w 0x2224319437b86f6 0x87423a471986b2 0x1b640d786d08e4f 0x69c37c47298d8a)) (q (w 0xb141248b808e73 0x1d0e47983148e7f 0x1f1a3a4ca53094d 0x28bc366474d8abe) (w 0xffc20083968e9f 0x293c22c801d008a 0x23bc456865907aa 0x1b6c385401d876a))))) (q (q (q (q (w 0x1ab40628226808b 0x312113c7bd0f6a 0x67c34f86af0d6e 0x1a3a113c2270336) (w 0x5ca1cbc58b0b02 0x3402d80dd0596 0x1f0c42b894a8597 0x99c039801e87ab)) (q (w 0x1b940cd8722803f 0xffe123834880e7 0x5ca1fdc3fb0045 0x92e033824b0796) (w 0x2c42200c2690ed1 0x8a4273800514da 0xa2458f81f50476 0x189422c44e791d6))) (q (q (w 0x15ac37644599326 0x1a3e61e866e8c4b 0xbd235bc55f0e09 0x16c4300855f01ca) (w 0xacc0e585dd110e 0x1d44b840e5816e 0x1cac3c3821f01ca 0x1b6e13682730efa)) (q (w 0xc9c36d85b90629 0xab42b480f28b73 0x16ac17785fd0b8a 0x2dc15980e50b62) (w 0x180c0be831300de 0x183c10f82190ba6 0xc9c2dc8357065e 0xd543be872b0f0e)))) (q (q (q (w 0x2b22037c32704ae 0x2dac5c284df097e 0x107c2b940e58a66 0x7d42ba84c3081e) (w 0x15d458f82f5020e 0x39430082150efe 0x3ce276859705c2 0x13c422f858b0f05)) (q (w 0x3cc3c985770b36 0x39400c82ad017e 0x16bc2ee878f0bf2 0x984139827905c2) (w 0x28cc1aa82190566 0x235430783150626 0x17542e988b511ea 0x1e1c395806f02f6))) (q (q (w 0x144c353859709da 0x1a140bd406f864e 0x1be193806f1786 0x39607f80fd0ce5) (w 0x15ac079c58b0031 0x4e609c87ae820f 0x15ac0fac5890031 0x4f409d86728433)) (q (w 0x2204018877484af 0x6a44ca844284e7 0x28842c088e7121e 0x2f540a587af04e6) (w 0xc1da8b3b0316 0x3fc07d80e50dca 0x642b883bf031a 0x2f4441987e90ad6)))))) (q (q (q (q (q (w 0x159410c8845020e 0xa2434c89ae84e7 0x5645d288ad11ce 0xc09c8a4f1442) (w 0x1543d78b5518ea 0x3fc072814b04ae 0x1fa40c5818d023e 0x21140838bd11066)) (q (w 0x16045e985650432 0x15c41df856b0032 0x52e2c08bd28273 0x15ac0acc5810031) (w 0xace2c687ae855b 0x15ac00c897b0295 0x2d540a542ef876a 0xbbc3348641149e))) (q (q (w 0x63408f80ff04ae 0x12a409c884b0316 0x642b883bf04e6 0x21140838bd10ad6) (w 0x229a09cc5650432 0xf94135862909de 0x20404586c10d4e 0x1514505414b80d6)) (q (w 0x15ac00c81391532 0x95e4408571077e 0x239a139c9210171 0x1fa413982ef9442) (w 0xed4001806b1066 0xefc2b580190272 0x159410c88450ae2 0x9ce156810717a2)))) (q (q (q (w 0x1a24372811f1229 0x239c49083e30366 0x20cc3f482731442 0x4e41da800300d6) (w 0x15c41df856b0032 0x2f442b28219108a 0x264a139c2ad020e 0xf6c31588f5147a)) (q (w 0x19cc203842d071a 0x8d404088e701ca 0x1ac12b82730d82 0x6409c83b50006) (w 0x21142b883bf0ad6 0x41c5e885650432 0xaca11ac2ad17a6 0xf6c3158943094a))) (q (q (w 0x19cc203842d071a 0x21404086a701ca 0x4e41da806b0112 0x15c41df856b0032) (w 0x41c5e88219108a 0x8d442582ad17a6 0x28f422f42578aca 0x19cc1bb80b10806)) (q (w 0x196c4ff808d09ba 0x23d433a86a70c6e 0x9ac32b85e301ca 0x52c31588ef04ee) (w 0x18bc32c862906da 0x140c12b86c107ca 0xab45e982351096 0x211409c806b076a))))) (q (q (q (q (w 0x1c8c0838bd10432 0x15c41df856f0aca 0x10dc2e040b18ad6 0x52e234897881cb) (w 0x18ac47a8a3d08b9 0xefc28f80e507ae 0x233c5c042738ae2 0x1eec58683f704ef)) (q (w 0x274c25484d710aa 0x243c33889ff1296 0x1ad440c881b0926 0x115c28f80e50ade) (w 0x15c41df856b0032 0x250c13984370b2e 0xf5c47786750c56 0x15c41df851f01ca))) (q (q (w 0x6405885890296 0x160441142738ad6 0x15ac00c84370567 0x309a17ac571077e) (w 0x10fc53089790b02 0x15c41df856b0032 0x2c422b827305ea 0x149c0fe825284e7)) (q (w 0x21dc37341fd84d6 0x23bc32385810d86 0x6428f80e507ae 0xbd42b883bf0ad6) (w 0x25ec51a89fe85eb 0xc440c85891036 0x15ac00c856f086e 0x23bc33a862b1286)))) (q (q (q (w 0xefc28f80e507ae 0x6cc00b432f8ae2 0xdde07e80ff16c6 0x3ec17a814b065d) (w 0x15c41df80b104e6 0x23bc45684588297 0xb1c0bb427380e2 0x1bc419d85571776)) (q (w 0x1c9c5a68b45026a 0x1a9c63583f3043a 0xa64148828b1212 0x10fc26f82a7052e) (w 0x115c00182610862 0x15ac00c8571077e 0x2e0c4a3871285eb 0x228444189911666))) (q (q (w 0x104433586691196 0xefc21f821d0e4e 0x12a417a82610ae2 0x1ab41f1849c865f) (w 0x228438c87bb072e 0x103e33586690c32 0x2e222cc07108b1 0x12740d9864704e6)) (q (w 0xe5c35687b30da2 0x642b8856f0f76 0xd408542738ad6 0x10b40f080e105be) (w 0x1ac038838d04be 0x1b643e983d70c42 0x17fc47785c70d6a 0x4dc30786131472)))))))) (q (q (q (q (q (q (q (w 0x27041ee82731112 0x12dc2828215043e 0x13cc27c83990a02 0x15145dd82e1081e) (w 0x642c682890a86 0xefc21f84370ad6 0x12a41da82610ae2 0x2418687ba806b)) (q (w 0xd43538727065e 0x10dc2b580190b1a 0x115c1308571077e 0xc40c6403585ea) (w 0xd426884cf0eee 0x271c3e4403589be 0x186447781c911f2 0x6cc25186510c8e))) (q (q (w 0x1c613086c3165e 0x1a9c63584a906f5 0x1c414c828b0f92 0xed401a86e71046) (w 0x10dc28f830b09da 0x115c2c08261087e 0x15c41df856b0032 0x16244234035846a)) (q (w 0xbcc51c87c080e3 0xa3c5b3410b9036 0x1c40858c3707ee 0x10fc21b8581006a) (w 0x8d426f858904c2 0x15c41df856b0032 0x1c62c5880a806b 0x185c14588a115d5)))) (q (q (q (w 0xa0c3938a330d4e 0x3032085c2610f72 0x42c61b83f7051e 0x162c40185811026) (w 0x10fc21b803500e2 0x6411a84df0b12 0xd62b883bf0ad6 0x1c659887031455)) (q (w 0xa9c2b883bf006a 0xa9c0384035846a 0x77c5a68a9c80e3 0x21c64387c08217) (w 0x162c340807f0746 0x15ac00c852509c6 0x1c4a043c6a70616 0x984256808707ee))) (q (q (w 0x137c2c0843f086e 0x15ac00c803500e2 0x1342043c571077e 0x1c426f80870c4e) (w 0x151a043c571077e 0x1ab20e4c4cf084e 0x241c3dc839700d2 0x306a034c58b06b2)) (q (w 0x162c03486171142 0x1eec099806e80d3 0x200c411881b0d6a 0x12b42c5868100d2) (w 0x2eec17082bf0392 0x242408585810aae 0xa1413f8289171a 0x10dc21f80870516))))) (q (q (q (q (w 0xefc26f807104c2 0xc2c2b580190ae2 0x6841774069806a 0x20cc3f48571077e) (w 0x162449a40878aca 0x2e542c58bd08393 0x239414c86c1010e 0x16045e981c908ea)) (q (w 0x1c8c185856b0032 0x98401a856500d2 0x15ac00c86e90d4e 0x2f4a043c571077e) (w 0x270c2c08bc3064e 0x162c0cf8bd10266 0xa2c14486c10f8e 0x1c8c2b58019010e))) (q (q (w 0x21e01a856500d2 0xbba0e4c3271785 0x1b042c488450192 0x15ac00c8571077e) (w 0x1c8c5e888330fd2 0x1a45e980350aca 0x264c20488e683bf 0x1fa42b883bf0aaa)) (q (w 0x21141da8bd31066 0x96a10fcbd10aca 0x218c03582db1766 0x190c2ed85bb10f2) (w 0x15ac00c8589043e 0x1c8c5e88133010e 0x87e01a856500d2 0x218c16d82d703d1)))) (q (q (q (w 0x77a0f4c3270392 0xf0462541df843e 0x1b241b086e50e0a 0x239c27d819d032e) (w 0x1c8c2b883bf1442 0x87e2b288330fd2 0x6410f858103bd 0xd403480870ad6)) (q (w 0x1b244808b4283bf 0x17ec49a81350e0a 0x15ac00c8589108a 0x15945e880870616) (w 0x21ea043c06917a6 0x4cc47384fb0392 0x28842b287c70e46 0x1fc2c08bd3010e))) (q (q (w 0x15c41df81df0d4e 0x20cc3f4856b0032 0x1594034872317a2 0x15ac00c858b006a) (w 0x642b883bf0dd2 0x10fc5bd40358ad6 0x22042b883bf0352 0x21c21b8818810f)) (q (w 0x22042b883bf0ade 0x1c6c27e8734810f 0x77e1d380e101fa 0x2f2c05c83e308b1) (w 0x110c02086fd176e 0x3fc47788ad0c8a 0x1cd424f871b0c8e 0x20fc23487450fb2)))))) (q (q (q (q (q (w 0xefc2b580190b02 0x15bc01a83b50ae2 0x143437e404181c2 0x21c10fc1b303f2) (w 0x2dec2b788191102 0x293c5e0871a810f 0x191c1cf88ad137a 0xed40ef849f0082)) (q (w 0x162c41b880908d2 0x20fc21f88190b12 0xefc2b580190b02 0xd42b788810ae2) (w 0xefc21b843f010e 0x10601a88810ae2 0xed4043c589106d 0x202423483fd14ba))) (q (q (w 0x160441f8041080a 0x10dc40c856b0032 0xd44408571077e 0x86c37e40418ade) (w 0x1040d981f90352 0x10dc40c843f16f6 0xd44408571077e 0xc9c0f740358ade)) (q (w 0x6410b80868083 0x2354325890d0ad6 0x186402087bf0c92 0x2024234849d0ca2) (w 0xd441c83e1020e 0x10fc5bd84371032 0x15bc2b883bf1102 0x20640d4821e8083)))) (q (q (q (w 0x10fc5bd856f086e 0x21e2b883bf1102 0x21c0208581156d 0x218a020c56b0032) (w 0x187c542408781ce 0x3f407f86550cf6 0xf4415084ea83bf 0x2040248a2b07f2)) (q (w 0x14ac02981df0022 0x1ac21b85810b16 0x198c03b86ba83bf 0x15f44fd41ef984a) (w 0x120c0f084d309ca 0x232c18586a703de 0x128c323869d0ca2 0x15c12f41f98b82))) (q (q (w 0x7641fb84eb0992 0x28ac0fc8635119a 0x10ac1ba84a9038e 0x14ac0ef80fd01fe) (w 0x16242c0830b0b16 0x2c421b803507f2 0x15ac00c804102f2 0x133a02bc571077e)) (q (w 0x2fec18a41f988e6 0x98418f86a70a4e 0x13241d7835f04be 0xc2c26b84e50afa) (w 0x2c0c20b805c8437 0x243410d83f709a6 0xf74328864b0b76 0x230408f8055093e))))) (q (q (q (q (w 0x2edc02f818b121e 0x150c0e380571456 0x10fc21d843706ea 0x77c07e80ff0856) (w 0x5e405880410b12 0x15c41df830b006a 0x15ac00c858b0b02 0x2034346870080af)) (q (w 0x16ec4868a29109a 0x170425186510c96 0xabc1308287128e 0x13942be82a501d6) (w 0x133c10481f909ae 0x15942c0858b00ae 0x2c421b80350616 0x15ac00c804102f2))) (q (q (w 0x3f407f842b0852 0x151a02bc571077e 0x77425d84c1055e 0xefc21480fd00ae) (w 0xc2c2b580190ae2 0x2354234821680af 0x192c3248835121a 0x303456b83e10b9a)) (q (w 0x76c414882d0b16 0x70202ec1dd03ae 0x151c21384d51532 0x63409e813b055e) (w 0x151a075c8e30312 0x13c0aa8407019a 0x3ac066c189031a 0x10402b858b0616)))) (q (q (q (w 0x15c41df856b0032 0x70618588ba81d7 0x13ac1e880a307f1 0xd8c029834102ca) (w 0x7040c4818d06be 0x10dc07585530af6 0x162c00188e31456 0x15c01a858900ba)) (q (w 0x15c41df81790162 0x33202ec56b0032 0x162c02e8557128e 0x15c0bc80b10616) (w 0x15c41df856b0032 0x131c2a2842c80bb 0x1a9c0f783d8819b 0x1a74477830b047e))) (q (q (w 0x265c123861481d7 0x63403583d907ba 0x243c24f864711de 0x63409e80908383) (w 0x70446789cb0312 0x2c0c1c6839b0752 0x15142a1842d0afe 0x10fc21b80350b02)) (q (w 0x15c02e80cd0b16 0x6402081790162 0x15e2b883bf0ad6 0x1b1202ec06712b9) (w 0x1afc17383130252 0x18642dd835505a6 0x320c24f89030ca2 0x1604048c035121e))))))) (q (q (q (q (q (q (w 0x5e4058843f086e 0x12b402b8571077e 0x336020856b0032 0x71c030813d0181) (w 0x33421f80ff01fa 0x12ec515858b0006 0x5e4058843106ea 0x15ac00c8571077e)) (q (w 0xf4407586468383 0xfe42e080530946 0x23845db818f053e 0x13340e38061027a) (w 0x1514216838d0736 0x12a402b8437006a 0x162c00180cd095a 0x2c41ba84bb1456))) (q (q (w 0x15c41df804102f2 0x14e0e0856b0032 0x120c44182d5120d 0x1864465869d03de) (w 0x215c25186510c8e 0x3ae01a830b0b82 0x2384353899d0b02 0x12a402b8437027a)) (q (w 0x2c42c580cd095a 0x15c41df804102f2 0x77e0e0856b0032 0x1ac1e883dd0c39) (w 0x61c06b83490492 0x3ac032816f02e6 0x12a402b84370616 0x12b40ef83710006)))) (q (q (q (w 0x28ac2c580cd0276 0x5e405883750976 0x101c216838d0082 0x15c41df81c100a6) (w 0x642c0856b0032 0x170430e40cd8ad6 0x1a9c497806b0112 0x10b41c684cd019a)) (q (w 0x7040ef8053080e 0xc2c2b58019095a 0x2c421b8041006a 0x14e2b883bf02f2) (w 0xd6442682790d85 0x16dc34f40cd9462 0xb9c37086e70dbe 0x1ee2066c035019a))) (q (q (w 0x35e3e0858b0c42 0x63c4a9813b0121 0x162402b843f086e 0x3f40bc80b10b02) (w 0x15ac00c8571077e 0x23bc06680d681d7 0x128c32886470c32 0xe3407580890b82)) (q (w 0x3f421685890b02 0xd42b58019080e 0x5e4058843f086e 0x35e02b8571077e) (w 0xed44c987470705 0x1f243e087b90a06 0x22b434e80cd0f86 0x128c32886470c32))))) (q (q (q (q (w 0x3ae02080350b82 0x22e40c7c3270705 0x195433d873d0e66 0x160404880eb176e) (w 0x7c406b858b0b12 0x10401a856b0032 0x5e4058843f086e 0x14c02b8571077e)) (q (w 0x19ec311873281af 0xc448e88b90caa 0x2445db89f70412 0x10fc21b8041006a) (w 0x15c41df81790162 0x35c353805300ae 0x642c585810b12 0xf543e040538ad6))) (q (q (w 0x24342c480cd0f92 0x128c328864b0c32 0x1a9c2c080530b82 0x15ac00c805701ae) (w 0x2c421f8437006a 0x14e2b883bf02f2 0x251c4e58c1f1701 0x186454b87bb00af)) (q (w 0x316c25286b50cd6 0x1a9c2c088230012 0x10fc36c8035103a 0xc2c2c588031036) (w 0x10dc029856b0032 0x15c41df81790162 0x2edc58e818c8123 0x251c13b40cd8112)))) (q (q (q (w 0x170435a85b70f76 0x124c4d886f9019a 0x2c345bb85811046 0x162c401809103e2) (w 0x2074020856b0032 0x10dc40d87d5006a 0x15c41df81790162 0x24ec1b0409180a6)) (q (w 0x150c26b8b0304c2 0x16dc3dd894b0a42 0x170435a814b00d6 0x12a44bd869d0cea) (w 0x200c01a881d0a06 0x2442c5881b16ee 0x10dc2b580190566 0x15c41df81790162))) (q (q (w 0x27dc06640d780a6 0x140c4d886f901ae 0x2ddc01a881d0566 0x1f542c588031036) (w 0x10dc029856b0032 0x15c41df81790162 0x2402b86b481af 0xc2c159858118b6)) (q (w 0x186454b87bb1036 0x1a9c10e84f90cd6 0x12a42c58b7701ae 0x15ac00c881b0122) (w 0x10fc36c8035103a 0x15c41df843700a6 0x642c481790162 0xed40a540538ad6)))))) (q (q (q (q (q (w 0x1acc1a986a080af 0x2a7c0df85b48123 0x15ac2b7821d09ea 0x19d434e867f0b76) (w 0xcf41a0801281af 0x3ae4678ac08027 0x2b120dfc0ff0319 0xd8c36489fd0426)) (q (w 0x136c13841c19662 0x7be4b9895883bf 0x134a104c2c702d9 0xeea101c20f0406) (w 0x66434b421b886e 0xad41328000843f 0x17cc18b888304aa 0x2bec2ea85d7116a))) (q (q (w 0x16aa000c21d0302 0x42f4812f0256 0x21d4132826303da 0xd22000c21d0166) (w 0x17840c540b392d2 0x4be2c48b868257 0x2e1a0c0c003170d 0x18644e841ed8b02)) (q (w 0x117428086430a5e 0xc9c23889b10252 0x8fe21b8666846b 0x92600c856b0d99) (w 0x11e212ac5810dcd 0x62131c0030756 0x4ec0e14265959a 0x15c436a4271827a)))) (q (q (q (w 0x9de4cf849c84e7 0x2edc4fb8ae10bed 0xa0e165816684ff 0x3024366827f04e5) (w 0x4dc36c83510e52 0x9ce60f8b64826f 0x952142c1070d99 0xd437083e1042e)) (q (w 0x18fc456890d0d22 0x9242c486df149e 0x1b6436b846b0d9a 0x62c0a786cf023e) (w 0x9264fb85f70102 0x16244bc83b50dbd 0x15ac01a80190dc2 0x1ac362846b0d9a))) (q (q (w 0x2a2c07e86cf031a 0x1b443628c0f0492 0xa1436b86d9026e 0x1e0c05e875c8493) (w 0x2f63c686a90f0a 0x1c8c36081a11041 0x8e410e877884ab 0x24c214fc3bf0ae2)) (q (w 0x12c2150caf90896 0xa9626f8c6b07ee 0x1de415ac1350dd9 0x27741f881ee857f) (w 0xb4e1b28b8c8597 0x7061b081c117d5 0x2bba16ac31b077d 0x15c41df42db964e))))) (q (q (q (q (w 0x16fc46c841285bf 0xbce09b86d085df 0xafa17ac1b30bed 0x8e455a85cb053e) (w 0x1d447d429f8ae2 0x15a41df421f843e 0x90c1208a08857f 0x1a8c0cd869e861b)) (q (w 0x6c40cf86c68337 0x22a434b419b8336 0xa34612431587c6 0x1fcc127431b981a) (w 0x129433588cb0b76 0x62c59d88b9023e 0x15c40118ae1037e 0xcbe10e830b00d6))) (q (q (w 0x2f9a1a4c6f505b5 0xd2456089b1065e 0xb6c130831b076a 0x1d6c60e8b670a06) (w 0x252a18dc28d0526 0x181c33c890d07a6 0x54c5608911065a 0x26645f3818b023e)) (q (w 0x9845b385030636 0xa4c3ad8c1d00d6 0x78c1274153851a 0x87433f80d71196) (w 0x35c2c686aa81af 0x1aec36180e51296 0xefc00c858100ee 0x9842b881390ad6)))) (q (q (q (w 0x76416d822b00d6 0xa3414785ef024a 0x76410c82da81af 0x251c37b40d781ae) (w 0x49623b84690b16 0x1b9c0d489470e0d 0x29ba092c43f024a 0xefc2e58571128e)) (q (w 0x19f4450849d024a 0x135c1f08a290ed2 0x30a4029412587ee 0xefc199843f0f56) (w 0x1e3c4a3857106be 0x1fc13081250e3e 0xa645e6412585f2 0x4e42c081248273))) (q (q (w 0x1de2092c07707ee 0x297c5e986ed1522 0x160450f8c0b1482 0x162414c89f7023e) (w 0x2c446d86a90316 0x1dc035812510fe 0x11c45e8412580fe 0x1de461e8bd314f6)) (q (w 0x160450f8c0b0dda 0xa642048a5f1192 0x1aa408f80ff0b12 0x62c4af818d0efe) (w 0x21fc47380b111b6 0x16f4004422b83ba 0x62c1af89f70666 0xbe410d8717128e))))))))) (q (q (q (q (q (q (q (q (w 0xfdc0ea85890b02 0x11e41998bc4849f 0x257c0c6844b03de 0x1dfc3c2835f0316) (w 0xefc4638571128e 0xec409c829d049e 0x49411582f907ee 0x1ac12681d503ba)) (q (w 0x49603f807701ae 0x35c14984371701 0x4e421b86b48273 0xefc03f80b100ee) (w 0x4e609282db0ae2 0x19dc46a85c90b35 0x1524361894b0a06 0x2dd44cb85ef0d76))) (q (q (w 0x82c14a85890afe 0x35c1308c17041e 0xb6c03f80b100ee 0x54a09cc139024a) (w 0xa4c30685890b02 0x35c03f81250272 0x1e140d4876881af 0xec4460821b07ba)) (q (w 0x232419d804b09ae 0x6341af86cd018e 0x1bb43c7818b13ee 0x2c0453482991136) (w 0x1fc0ea82f90d52 0x15ac1df82db00ee 0x35c00c8b850b3a 0x37a06bc06b04c2)))) (q (q (q (w 0x101400c40df85f2 0x4e62ab8018824b 0x15620a9c5470031 0x14cc258421b8a66) (w 0x93e2a180188457 0x62147c8690031 0x26ac00c429d90e2 0xc6e2998b1485b7)) (q (w 0x25aa197c5331075 0x14cc5c243338a66 0xe00180188693 0x621a8cacf0031) (w 0x56c00c435387ee 0xd56299840a82b7 0x621b2c6e90031 0xacc00c41f983f2))) (q (q (w 0xdd661f80188567 0x1e8200cc2630031 0x15bc40c80690dd6 0x26c457086f884c7) (w 0xacc37584930f42 0xdee0fa826302b2 0x2a3a1cbc08d037d 0x3fc003825d0066)) (q (w 0xa240e04033811a 0x2a2c37a88c88383 0xe6601985e704bb 0x23bc00e83a10c41) (w 0x128428186471346 0x1e0c3c7878d0f2a 0x15ac3be872b0f0a 0x15ac52f401d8ace))))) (q (q (q (q (w 0xce37583990066 0x4a4238832d0e6d 0xe7e51b868c8733 0x2be21d1c23f0e51) (w 0x24f401f80ab085e 0x2ed4025805515e2 0x1bcc37c8089187a 0x31840da86fb0cde)) (q (w 0x3ec07e83a3034e 0x159416843a381fe 0x5c3a080cd06fa 0x2cf45b181b1036a) (w 0x33607e80ff0746 0x1d0415180c50bed 0x73c0e689f50362 0x9c4572861b0956))) (q (q (w 0x234045808915c2 0x318421c823e84e3 0x63404482710d32 0x33606688e30312) (w 0x19b2138cc6b0691 0x10b401142a387fa 0x3841fe838d0846 0x161415687828747)) (q (w 0xd1e28b8346874f 0x1bb21d4c1b5026d 0x31121a3ca55068e 0xf844d043ab93ee) (w 0x9240d486248763 0xeee24d81591706 0x5641eac43f0691 0x161c0ac86950776)))) (q (q (q (w 0x2edc4fb88c88777 0x1c2c35483d795c2 0xd221f8c19d0366 0xfde1a281590e9e) (w 0xeec1fb83f10d29 0x12221ddc1590b0e 0xfc65db8aa91656 0x6bc33286a90dda)) (q (w 0xeec3bd81b70752 0xe6c5b543bb8936 0x14042cd43f7885a 0x101e2c98782880b) (w 0x191c29b88ad140a 0xcc423b8ab11436 0x18ec37685870f2a 0x1e14019870b087e))) (q (q (w 0x2daa205c349086e 0xcc61988477139e 0x96c2c9806b0dc5 0x37c52a822304f6) (w 0x2dac328831b0bb6 0x1dec2c387951562 0x10fc31d86ed0816 0x10dc3c280330e16)) (q (w 0x14d428c42238692 0x101c2c8878d0b32 0x2c8c2c882a4880f 0x1e3c19887030ef6) (w 0x1e243bf8a2b0446 0x6a42c3879516d6 0x10fc36684370f0a 0x1a7446a84070dda)))))) (q (q (q (q (q (w 0x11dc55886470c92 0x1e140d485870f2a 0x1bb421f84370d9a 0x6944b986a88447) (w 0x88e1118348854b 0x1e14203c4370691 0x11ac2c287828817 0x14241d3440f8dda)) (q (w 0x2dac13087030f1e 0x6bc1a4840f0ed6 0x88c3bc86ed064a 0x1e5420585830f1a) (w 0x1e245158348874f 0x49c0dd440f8efe 0xc4c134826f1292 0x1e3c2dd88d50622))) (q (q (w 0x1944324854b0a72 0x2ac450d81ff0662 0x11dc3308a430692 0x1bb41928787035e) (w 0x103c1d382230ef2 0x182c3ca41278816 0x6a411187790b0a 0x1e3437684070f0a)) (q (w 0x1c0c1448c6a8377 0x14243c143118b42 0x8ac188878f0376 0x6a411187790f1a) (w 0x28ac37684070f0a 0x1dec1a487890efe 0x160c093cb6b024e 0x14ec2c787828377)))) (q (q (q (w 0x19242dd88ad11aa 0x1e5455886510c8e 0x1bb40d481270376 0x101c3c282230ef2) (w 0x49c1ea86cc824f 0x53461e88c8824f 0x1b343548aa9029b 0x96435441bb8e16)) (q (w 0x49e09382be8447 0xc461a48437057d 0xcc61c583c90181 0x106454d809f14e5) (w 0x6241988387085e 0x11f44b084a70316 0xf5415f43a78282 0x1840f888c887ab))) (q (q (w 0xb3c2c881770456 0x315c0b842cf94ce 0x1e3c2308b5882e3 0xb3c0b882c71776) (w 0x1e1c354801f0d4e 0x176c3ca877d0e56 0x232200fc0df0ef6 0x47c0a3817b107a)) (q (w 0xd5400f806502e6 0x176c5b5812714ce 0x2644325890d0ca2 0x1e0c3ca83491456) (w 0x1dfc18887850b26 0x164400e401f8f12 0x1944e080e5003b 0x7c50483cf0792))))) (q (q (q (q (w 0x28ac5b58469024e 0xd2421887890efe 0xefc0ce85870f2a 0x164c3c186cd0ad2) (w 0x1e3a00fc3110f0a 0x167c3bd89cf16b6 0x2dac234831f066e 0x264432488d50692)) (q (w 0x1e3c1f0801c81cb 0x10ec072801f0b2a 0x1e542348b6b0692 0x6742b483bf0b0e) (w 0x164c3c183d50d9a 0x1e14093877f0f12 0x10b200ec70b0622 0xc1407083fd004e))) (q (q (w 0x21e44318c4900d6 0x28ac24083cd0f06 0x8c2ed88ad087e 0x127c2b486510c8e) (w 0x1c2c1888785024e 0x216c232801d0ef2 0x1dea00fc7890efe 0x6740d186cd145e)) (q (w 0x2c9c01d80ae81cb 0x1aa40b5833d14d6 0x68407286cd0ef6 0x49c00f819d0346) (w 0x216c38583110f0a 0x7e1a487890efe 0x307c0a3ca6b06c1 0x1e320b5c1b50ef6)))) (q (q (q (w 0xf5c43f417183ea 0x2c9c167c94702e7 0x1aa4376834506c2 0x6cc0d4870b0ef6) (w 0x21fa1eac19d036a 0x69435482cb0bb2 0xf543c2848d0dda 0xf563bf87890d9a)) (q (w 0xd8c1af833f164d 0xefa203c34314ee 0x88c3c2440b8be2 0x1dfc3c481af0356) (w 0x6b42ec87848357 0x1dec20584070d52 0xf543bf87890356 0x158c21e83be8447))) (q (q (w 0x1dec4d383010f26 0x1dfc24783d5036e 0x1bb424687850f12 0x214084440b8446) (w 0x16c5954109830a 0x12d2207c1870156 0x424520840f0102 0x1dfc247803d10b6)) (q (w 0x272c53b41098f12 0x19943bd834506be 0x102c3548109081f 0xf5411186ed091a) (w 0x1e2412c840e8213 0x2aa452042238efe 0x88e1f8822287ab 0x1bb40d584070ef5))))))) (q (q (q (q (q (q (w 0x255c43f41ab8446 0x1e1416589730447 0x1dfc3c486ed0352 0xb2e0d586cd0212) (w 0x5dc2c183cf0a35 0x2c9c16482c70b4a 0xd0c4d383611422 0xc440ac43cf868a)) (q (w 0xf3c3bd81b50f0a 0xb2c0d586cd0212 0xb2408c86b88357 0xd142948ae30af6) (w 0xd1c10d81588593 0x1dfc366874f0fb6 0xe04105834502ae 0xb243c2421b870e))) (q (q (w 0x1aa4084821b0366 0xd141b089a70356 0x25844aa85288437 0xeec3c242c9868a) (w 0xd141b0821b0592 0x426084877f0f12 0x1e1410dc8d90d99 0x4243bd81b70362)) (q (w 0x562084c1ab0d52 0x86a084c109024e 0x22ea0d5c6ed054a 0x7645d382470236) (w 0x1aa40d486cd0212 0xd8a123c6ed035a 0x30c1238a77125a 0x23240c4818d11be)))) (q (q (q (w 0x6a43668aa91656 0x65c38581ad0d52 0x2aa061c6ed0f0a 0x20402f818d0226) (w 0x1aa40cb870b0186 0x1e140d486cd035a 0xa7a061c6ed0356 0xefc52f856903ea)) (q (w 0x28c3ae889b0316 0x2aa40a68109050e 0x4a463b875c8227 0x21fc39681f518be) (w 0x28b41b183610692 0x4243ca84770226 0x1c2c554814d0f06 0x1b340d686a9032e))) (q (q (w 0x30c1f986ed0352 0x6ac3c281ad0d52 0x1bb43bf8789070e 0x31dc09381f48187) (w 0xd7c53887790252 0xa4c1438a770eba 0x1bb40848299051a 0x44e554814d0f06)) (q (w 0x44c516886b10fd 0x1e245d7878508ee 0x1bb408487950efe 0x10bc43f41138186) (w 0x6a43c282bb03de 0x1dfc3c481130d9a 0x25fc3c241138dda 0x1aa40d281ad0d9a))))) (q (q (q (q (w 0x1bb43bf87890226 0x2ebc35440c38186 0x65c0c986cd0f0a 0x1e24061870b0322) (w 0x6ea061c6ed0efe 0x12540d481ad032e 0x1bb406181090f0a 0x31da0a6c8d90227)) (q (w 0x1d743bc812903ea 0x119414c828705aa 0x11ec18880030f06 0x1bb408981090186) (w 0x64c57982a08327 0xf34188800308a6 0x1dfc3c4838708f6 0x5360a681130186))) (q (q (w 0x217c2af801910fd 0x4243bf87890932 0x1e4c0a681130186 0x11e421a887e8033) (w 0x30c3bf87890032 0x1e240a689590226 0x86a00cc1130efe 0x44c00c86a9034a)) (q (w 0x69c10d40198dda 0x643bd81af0f0a 0x10741d940198dda 0xe240b840c3870e) (w 0x53646c87848227 0x21ac0c9c44d10fd 0x1940d5c77f0f12 0x19920d6c0190156)))) (q (q (q (w 0xd6c464877b030a 0x16c0b4815f01aa 0xf240d5415f8032 0x61619e8b2682d3) (w 0x1dec33281671655 0x47442d80a7030a 0x59e00c877f0f12 0x1dec33283d50315)) (q (w 0x2e840b380d9164e 0x1e240d681690152 0x23220b3c0190efe 0x1dea0d5c081010a) (w 0x3540d5866506c6 0x645d081670146 0x2322051c7890efe 0x47402780c70052))) (q (q (w 0x1e240b480a311a6 0x28e0b380190efe 0x5b20b4c42512fd 0x61600c80af030a) (w 0x1dec0c2809d0ffd 0x3dc06381690cca 0x1dfc3c48b2b1192 0x47401480a30032)) (q (w 0x7c1b240f782ce 0x16c027810502de 0xa407b800d0102 0x7e0b38019023a) (w 0x2bc032897f02bd 0x28c00c877f0f12 0x23643324029803e 0x6406c8b270ef6)))))) (q (q (q (q (q (w 0x7c06a81ab0052 0x5da00fc01902ce 0xbf45938a6b01a6 0x643bf878905ee) (w 0xfcc14d40298232 0x5ba027c0a90156 0x4ec3b1805b8006 0x19945a0804f0356)) (q (w 0x157c014877b122e 0x10fc435879300ca 0x1dfc3c484390866 0x7c08c81150032) (w 0x27c16283fe8147 0x33c09d818702da 0x199204fc119022a 0x1dfc3c4809f1742))) (q (q (w 0x1dec00f80190212 0x82c1628a5481a7 0x122c48b80af02ee 0x1dfc3c48b5d15f2) (w 0x29a07bc3870032 0x2ac027885b0482 0x19945a081ab0152 0x1e241c380d301ee)) (q (w 0x46408a80190efe 0x632027c77b003e 0x25fc332809f0356 0x4243bf8789009e) (w 0x1dec00f81150032 0x13c0328192809f 0x28c00c877f0f12 0x29dc0318028809f)))) (q (q (q (w 0x7e00f8019009e 0x6ac07980d500b5 0x29ac2af877b0cca 0x14412540298032) (w 0x36c06a838b1192 0x643bf878902da 0xecc014876e809f 0x3d406a816f0053)) (q (w 0x1dec18386650356 0x1e240ec804f14d6 0x13e3c980190efe 0x19940d580f50051) (w 0x5bc162833d0ef6 0x13c52a80d902da 0x1e4c00c877f0f12 0x29ac08d835a8053))) (q (q (w 0xa452086650ef6 0xec01b803d0032 0xa600f809b0142 0x19940d58a4111b9) (w 0x640148a2d0ef6 0x2e8400f80a1006e 0xa600c877f0f12 0x1e2400c877f1741)) (q (w 0x16e520818a809f 0x64535877b0cca 0xa400f803b006e 0x2a24595403b809e) (w 0x645208187021a 0xec014801f006e 0x5b40c088c28053 0x444086835b014a))))) (q (q (q (q (w 0x1e4c332877b006e 0x1e14014870b01ca 0x6423f803b009e 0x1dfc00f803d0f12) (w 0x1c2c0728348806f 0xec02787850052 0x27e5d38a768137 0x1e2404f80c3089d)) (q (w 0x39404d80030efe 0x1dec01d87850e16 0x11fc02780290cca 0x7c01e87890032) (w 0xd6a01bc0370efe 0x6406c8117164e 0x29453b835a807b 0xf401b817700c6))) (q (q (w 0xec01486650ef6 0x7e00c801f009e 0x27241068b2b0239 0x6840a6402994c6) (w 0xd7c53580290e16 0xa600f86a90032 0xd040bb824306c1 0xa600c802914ee)) (q (w 0xa43bd81b70299 0x294a014c01f0d52 0x6dc3c280378892 0x643bf87890ef6) (w 0xee014801f0d52 0x1e2c3c6831b051d 0x1e4c2b68c5b128a 0xa5410785630f1e)))) (q (q (q (w 0x29ac19b8a630ef2 0x227448a804902da 0x2cf409e8b3b0eba 0x1c2c0848795000a) (w 0xec01b87850342 0x1e243bf80190052 0x113a002c01f0d52 0x105418083490006)) (q (w 0x14c4010806d023a 0x1459588c9031a 0x1e140d0870b1762 0x1e24014803b006e) (w 0x1aa400c81090efe 0x4641af4005803e 0x2cac0c4800502c2 0xe443c540218032))) (q (q (w 0xf7413283bf0f26 0x1e3c18884390896 0x181406284a70f1a 0x6dc13383270f0a) (w 0x4fc3bc80210ef6 0x1e240c4811f02c6 0x2cac08487950efe 0x1aa4561875d00ee)) (q (w 0x2324015802d003e 0x63400c800501aa 0x43c0c440219656 0x8400c813d000a) (w 0x1d7462d81708043 0x29ac3bc83c10053 0xc4408c835f1352 0x6843c280c50f1e)))))))) (q (q (q (q (q (w 0x1e24010870b008a 0x1aa408487950efe 0x1600c8005003e 0x7e3bf87890e91) (w 0x865ae840910fd 0x64015c77f0f12 0x1e245a5887e805b 0x1e3201bc0190efe)) (q (w 0x1e5410b888106a2 0xee34886750212 0x140401d89770f1d 0xc4408487950b3e) (w 0xee34884a707ba 0x2bcc01b8a2110fd 0x1dfc00c836114d6 0x1aa40d8877b0f12))) (q (q (w 0x77a01ec0050d9a 0x140c4ff894b1116 0x11b444083510f1a 0x19d4348803b08de) (w 0xc443be872b0f0e 0xe9c3c181b10ef6 0x1e543c4877f0032 0xf743c981f70212)) (q (w 0x1b340cc870b094e 0x1ac0df403b800a 0x10bc19880f11482 0x1e2c477835110fe) (w 0xf43c785610076 0xdc4b084a707ba 0x84c57987790f26 0xc7c5358337040a)))) (q (q (q (w 0x1dec188836106c6 0x1c2c1d387830362 0x1436686a90332 0xde3c4877f0032) (w 0x5c40848c5b0f29 0xcdc14087790eba 0x64188894d14d6 0x1dec01b8b230f1e)) (q (w 0x1b3401686a90362 0xa43bc403b800a 0xcc452a813f0502 0x1fbc2208a53061a) (w 0x2c8c3c7803b088e 0x6c4385877b006e 0xc4401686a90332 0x4243ca877f0f12))) (q (q (w 0xa600286cd0032 0x1aa4593816b02e5 0x1dec0ce870b0366 0x1b340148785036a) (w 0x1c2a014c019000a 0x64014819d059e 0x6d43bd81b30d52 0xb63c280050d9a)) (q (w 0x29a41638ae30445 0x1dfc3c4833d128e 0xa601680290032 0x1dec0d880210d51) (w 0x643bf87890052 0x1601680050d9a 0xcc200cc08f0201 0x282c00c801f0306))))) (q (q (q (w 0x16a00cc77f0f12 0x1e0c10f870b01fe 0xf7414e80f30f1a 0x38400c84a71442) (w 0x1b3401586a9085a 0x1dfc5a588810622 0x21fc21784350f12 0x8637587788033)) (q (w 0x143c683b505ba 0xff4015830503ea 0xc4400c81250f06 0x23d44ed402990fe) (w 0x1e3431583b50312 0xf74035829d01e2 0x1c2c00f818d1442 0x49406587830052))) (w 0x2204188801907fa 0x10d43c4877f1696 0x1990fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,698902533048504409910094260174072548548156678403346513926),(1,121510666362994),(2,442401),(4,623992510225402346361575964719),(7,1026919682631073931),(9,8412584596254762442899),(11,657604719695413264),(12,9150598479338284449846),(14,102814941339702),(16,7650885686),(17,14362820694),(18,109962371203209),(19,7674741834561635860620),(21,123705595404342),(23,111234457600773039487164461),(24,1630359),(25,118210050777247),(26,16173719607),(28,14362001441),(32,15435522103),(35,52174349017582079009859655311515041832),(41,87415134281760),(43,393708457991703149918168530958),(46,8117490736470296862868),(52,1121528813869031479),(55,309517350985362219609727647761),(56,1121528813870309552),(57,9150296712871999447073),(62,1022629754909434637268208181262),(65,1058442681200550027),(67,86441553675610017862246425),(72,65892213201735360400810000),(83,66498631664601462463430801),(88,16643448862),(89,623997044324473749823011897524),(90,1121528813870252205),(92,3579082722149448949774),(93,52174511276858908223245567086349860904),(94,579423646275020509530112311328),(96,66498742214450520209424524),(100,4612167956919937654801),(101,14631461015),(102,623986766646973886522093658145),(103,102815008792726),(104,297137347494716231541116469282),(107,106114750734351),(111,136902151200949),(116,117658348617751),(117,58337533795945429102469178),(120,12323478933583933390862),(121,1794162),(124,1085494517749383337),(129,8117274542246364078220),(131,1794103),(132,16978984993),(133,75264524642111064458494120),(137,309519468376582627512142970906),(144,37783174879836731571675161),(145,58034269075629479643316253),(146,120410953375858),(147,10469924918),(149,465519862299957406928664150155),(151,1925241),(154,4612167953619255377949),(155,1008889883777048600),(156,136905640812658),(161,4868357728522675976307766825582622),(163,869291496381325366),(165,393708457991631082978281766926),(169,1099002567986659442),(172,2072690),(173,5111783787106199814656589785342066),(184,7651278902),(199,571966081251154743316013654075),(202,11806208973589243486237),(205,711652313672458273),(222,2312459644815663473045342135779359),(223,118208171458695),(224,9298244509315624296623),(225,873792345753075846),(226,136905372475561),(227,124804368777350),(228,86745039536134485736423450),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(233,1085496168627806416),(242,2089335797133173826439968242941962),(244,309512515282083773737479692314),(245,27808651527886044909617183),(246,2072697),(248,1040455773166362759),(249,95668787273862),(250,1925234),(252,75264155684701697733967986),(253,508960088904695822),(254,61151790221315500427210358911792193550),(256,12765709902292852555850),(257,127006882013353),(260,6936809037162194616460),(267,940945658153299779342303985744),(268,1925175),(272,10994736874783114616842),(275,72846082531392026856136735),(276,1053944578930204810),(277,15705333875),(278,56826413419416140163268748),(281,64475265903537215234865257122017591328),(282,4888575735318684794046332956573725),(283,1504264402646474766),(284,15705227370),(286,75263897205082141758783521),(287,123709487775768),(290,37783101309056862373797917),(292,67707778701016043375304728),(295,16443531378),(298,9150593953747551846433),(299,136350113341495),(300,9335079445720152088721),(302,968376734893293702),(305,9187564039370506502199),(312,76171219020334487576100979),(313,75262753524965619140796440),(315,436899746759131206),(318,7932964730244871307328),(319,7932816110357723619352),(321,544757696220778661555605741707),(322,14698086424),(337,12766097217358364368927),(339,136905372786883),(340,9187564032778806075537),(341,279807093454505574191325200401),(342,2072631),(343,102266662445202),(344,6936818043812565958802),(345,123153624744032),(346,47152719132924157069017130),(347,136352327991353),(348,114859759342597481028821024),(349,8412728728488221622417),(350,711654513233231905),(351,1753203),(352,856730678146176985348088758364),(353,12550651934),(358,557105359801668975219615940622),(360,123709488201848),(361,596754805902741702082668199969),(365,8671014676764995158130),(367,1753143),(372,87421510361134),(373,86446239720617418101612566),(374,11806208973589042167833),(375,105563720744993),(376,8265010636518528974944),(377,1008911879848075288),(378,45944568216195854193926161),(381,1121530463204581529),(386,79168461332495),(391,106694824587215559564427344),(392,1843315),(394,3579082699059637698577),(396,851283146326794409),(397,9298280536463375671411),(398,37782916774041237999403034),(407,16644882547),(409,981902925864427635),(413,136904768463029),(417,139101174341777),(420,2031731),(421,4169256927621567168529),(422,827020117424760866123944001550),(425,1121523863517569138),(426,119860928594035),(438,194621209362531),(439,15571148995),(440,128657491845258),(442,986406525491798130),(443,64985629549024475609833505),(444,1135044009724444696),(445,41376765160919001636205379462625837111),(449,69820078277728850502443068),(450,436899193714614294),(452,37783101309053563839152154),(455,128657290109034),(458,106115221545105),(459,118209245339783),(460,940939013525403961419945697309),(462,9187564043226314358984),(463,37782326473739374294351901),(465,102260152000535),(468,1008889885924794401),(469,67707778714529591104512096),(470,240188176272882659873069162527),(471,53198934853679317580349574),(472,508960089173442592),(479,1753174),(491,968361341596344374),(495,123323420671525002857168928),(503,8892357587952331268290),(505,8892357580805304238225),(507,968389378673008755),(508,131956429430928),(509,15436791994),(512,34155991763773754454695968),(513,12470512451469814947858),(514,1711498158918238268),(516,8412728725738234290321),(518,58337570689430827004280978),(520,1630361895557619754),(521,864778000343957537),(525,37783101309053012002709530),(545,12765583798203610259485),(546,1085495067505189009),(552,1121528812326477993),(554,309519165923766780676683456544),(572,8412728729038447247554),(578,9335079445721964413122),(579,75264524628598619060584605),(580,716158662482116662),(585,9298240005718076661856),(587,4169450602747650113553),(594,109412398870107955571154991),(599,2957581),(601,34156102444244795526479898),(604,1116971880478400527),(610,4746638510285410799007433988112416),(620,136354274689239),(624,9298244509318174605513),(627,41875732783973988844782311921958715567),(628,864778000343892001),(629,1135039063399415980),(635,1080983763846643793),(637,9150593972440189042721),(644,34156102444244243623182365),(645,106390084321065885076029457),(650,11585037196439035723823),(654,29319845736432572427624479),(658,1008911880251703329),(678,95664692748331),(679,27808651491859996669722653),(680,8264843959346414444571),(685,96768432914478),(686,1135043461982617780),(697,14462787848422581518390),(720,139104932995265),(721,1013431425616298014),(723,14351864145614343323654),(724,136349642842136),(726,9298167939323516395550),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(731,309519165923712737481087778833),(733,3547451),(737,3547409),(741,16913186940),(743,1008911879848984609),(744,3547421),(745,3383583),(748,9335079445721964536002),(749,3547423),(751,309514329630138465305336471574),(754,3219811),(757,104579020079579251822182474),(761,3481903),(762,64986662602727998372716577),(773,37783101309056310470508573),(780,3547457),(790,3481935),(793,8265006138415116664865),(794,1121523314097250473),(797,8264852999535111446559),(798,32342160285446053338234894),(802,1035908187906162790),(806,3023201),(807,12802603372845937917984),(809,27808651527870649867649038),(810,1080944184179867760),(814,981868287690530839),(822,12765628834200420835359),(823,702641815480746012),(829,1053922586415644778),(833,1135009371148263485),(835,53328394534929),(837,1049465168827113642),(839,66194555391158202903085084),(841,75264044855604722401665196),(843,1288047087694561297),(845,87421241925678),(846,3383659),(850,1080966171660525626),(851,1425454),(856,16644595799),(859,136349911769116),(868,12953493680),(869,5050916748228279694518374927654944),(878,981886976972283931),(885,1532018),(890,1531959),(897,1121528813870227632),(900,1135039612953878729),(908,6490925728341436600939762757861424),(912,86869069873182),(920,837749804301860922),(921,864771402066083904),(924,8264843959344669401113),(926,981864992377716826),(927,8744765601171123798112),(928,1008886590141939808),(929,37783211921946417352228890),(933,34156139261156903793066016),(934,136352327688256),(939,2951812335760220307470),(941,1135006073687965820),(943,10551803352778528759833),(944,13577366650333239771233),(947,1504255606821888014),(948,4169432588351288246304),(952,103916332540050),(955,11879637135),(973,6862904954082770862138),(974,114857140170669537115316284),(1015,9187505493131415535773),(1028,15436824666),(1051,15705358442),(1067,1080969473349263407),(1068,1504264404458881094),(1069,125359158337730),(1073,10551947470165694996502),(1074,1292568830941724704),(1075,8264979067335235330075),(1077,1026938926232256665),(1078,1585320400517603359),(1079,29319808824921777947009053),(1082,14206428078128464511811598),(1084,10551947470165694996494),(1085,86441775180659589822799886),(1086,2031703),(1087,2031830),(1088,2031846),(1090,1008911880251637793),(1097,106115355795602),(1099,9298028306845622304814),(1104,3514721),(1106,1445708812874547232),(1110,3383643),(1112,9335043399328464011404),(1114,3416379),(1116,1134987379708313724),(1118,3579082717203525926944),(1122,14362869824),(1124,80273610948662),(1125,3547439),(1127,106114617548957),(1128,139101174358189),(1130,3416445),(1131,136354475982944),(1132,1843353),(1137,14430003350),(1138,16644571200),(1139,16644833376),(1140,15033172055),(1142,120410952949907),(1143,3383631),(1144,2892111),(1146,3416411),(1147,9298280537558256320614),(1150,2951794321361710825489),(1152,132504104575133),(1158,3481969),(1159,1135030266030686301),(1161,76171477090079192420417688),(1162,118208171557017),(1165,3121515),(1168,9298276025712023183453),(1173,11142315338119445266446),(1177,122407096840658888262115334),(1179,837705268711596057),(1183,11585073225236054728730),(1184,136352327458880),(1187,136902151151773),(1188,14020088508102268911676),(1189,13577366650333239574576),(1191,7084252354570109820987),(1195,1026944424528675010),(1196,1121521666641985730),(1197,87421510361227),(1203,34156139337732941200875552),(1206,9298244509318241714380),(1207,18136064199188913963876366),(1209,123709823754385),(1212,508960090381434894),(1214,1121528813870252208),(1218,1121524407836917814),(1219,3579028655864109285398),(1220,3579028655864109285390),(1224,1585335794821455904),(1225,12765709902292852490266),(1229,1585329197751697440),(1230,716158662482206859),(1234,4612194984016132972636),(1235,139101174431901),(1240,4612172457219889520669),(1242,4169432588349073522705),(1243,1878069771338743868),(1244,1562802403186180128),(1248,1121528814205984976),(1252,990879339733221515),(1253,106114483200145),(1256,1441249191900184608),(1257,1657386792527601681),(1258,2951812335760220307473),(1259,10671538191),(1260,4169297444625050714129),(1264,623997044324487282064988283088),(1267,37783101309053012942479389),(1268,37783101309038718284464145),(1271,4612208486017445355549),(1273,1121528813870399686),(1274,7158129430352400441490),(1275,118208171483271),(1279,13577366650333239771216),(1280,4612203982417885093917),(1284,66498742345067553988214924),(1285,118211594018951),(1288,132504104698001),(1290,68915892990005414580166795),(1291,124526480426531339891343440),(1294,29319845686869884500394006),(1295,16644915306),(1296,8892357587952868188354),(1299,86865042857999),(1301,1121521665970897090),(1304,11806479192865622130720),(1305,11806479192865622065184),(1308,37782510941170765541015584),(1311,9187564041576979857602),(1312,716158662817660982),(1316,309514329630138468605683433504),(1318,1026919682631098536),(1319,1558304301117038618),(1321,8412728729037172129949),(1322,98967590600758),(1323,1085463728873414798),(1324,623965304708415998803279527983),(1330,106114214731921),(1333,869298643206905910),(1341,309519165923766777377276010522),(1343,67707778714526292569571424),(1349,118210050646163),(1350,48060409819999336426815512),(1359,11585118260682304167978),(1361,15436873824),(1362,1657386792259166225),(1366,1753191),(1367,1884374),(1370,14631485530),(1371,16913318012),(1375,8412584591307564245127),(1376,837768498281513018),(1377,96217938993287),(1378,8412526042313250930856),(1381,1080969470195408960),(1384,101716571013289),(1385,1135026963334570077),(1386,8264857502583775559738),(1387,193521630584864),(1388,123159598211216),(1389,72846340947976033335263408),(1391,8486335536606225973407),(1392,118208171581587),(1395,968370137823658119),(1396,9187505475537685807239),(1401,136902151110825),(1404,8412728724089973784721),(1406,1053944579802652841),(1407,1121528814205984944),(1411,16108036281),(1413,9298140884736309698590),(1415,1139516820946280621),(1416,96768768655499),(1417,7121294485151041167390),(1421,9187347845151808798750),(1425,1085473625149415478),(1426,131947905556534),(1427,869293696008462390),(1428,1288055334098952214),(1431,1134986279256858705),(1434,37783101309056312685330464),(1435,7084252339176946802713),(1437,87421711663243),(1438,96217939026059),(1440,96217938968721),(1442,9298244509318241714317),(1445,8412728729038178762909),(1446,124806650757288),(1451,1121502422705234089),(1454,9187505493130475708561),(1459,1053941280395296874),(1460,12765709907790813421594),(1461,1884275),(1462,9298140877039728304144),(1470,1053944571010342955),(1471,1116972981198831731),(1472,1008905284121591904),(1473,702645114417979425),(1478,1008893188151312417),(1479,225322920576877649162462814222),(1480,106114684649625),(1483,8264974609920868843616),(1484,1008893184392421391),(1488,8412728714190879137937),(1489,106115489980561),(1490,1085463728873529489),(1498,96217939001489),(1499,87421711687819),(1500,117570471193471488694116358),(1501,1121530463808970936),(1509,15436218384),(1511,136349105971216),(1512,16644784218),(1513,16913465468),(1514,16644276252),(1515,37782879876034095910985742),(1517,15436562490),(1522,37783396411922195417628704),(1523,810742502202245148),(1524,1080962878159519856),(1528,9335174030110903369933),(1529,132506721984685),(1531,106115288629401),(1534,837756396002205711),(1535,16644522042),(1536,106115422855313),(1537,7121271967152904314910),(1541,16644964464),(1542,981883686357368922),(1543,711654513232846881),(1544,9150566947541339070491),(1545,136353804320784),(1547,810742502202146832),(1548,54408008319310178454085665),(1551,136902151053457),(1555,76170370100764090078830625),(1557,56826155056903920744022156),(1559,8043649714780571410522),(1560,9298140900131283918875),(1566,120407194738827),(1568,87421711728779),(1572,12765561280206010277919),(1576,67706967192906584519057504),(1577,9150233644879191466009),(1581,4612194984013112664081),(1582,702645114417717281),(1586,44131105699797613446176793),(1595,5111761502066994175337067939487770),(1597,32342123342433154566053902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122438588790041 0x141ed86310bb6 0x22041cd838d0622 0xed443f80190856) (w 0x865208186803f 0xa603580750e16 0x1e3400f80f30f05 0xe6c21580290622)) (q (w 0x1aa443f88810032 0x6618881f50056 0x6200fc4d910fd 0x2ba41b1402991b2) (w 0x1d744a388cf157e 0x1e342db8c5b0ef6 0x290409f877903ea 0x1e5406080050f12))) (q (q (w 0xfa41e4878f02b2 0x112c4ac844110b6 0x1fbc1ee802b0d52 0xc443c4877f0052) (w 0x142db81708053 0x1e52016c3e50622 0xc44016803782b2 0x1e32016c02b0d52)) (q (w 0x18d416d875d0002 0x1df4395878709ca 0x2822000c78b000a 0xd7c17c8a5500ce) (w 0xe341c9800114d6 0x1a5c2eb862d046e 0x11041df80e90ada 0x112c223843712b2)))) (q (q (q (w 0xc44002877f0f12 0xc14016877b0d52 0x6014870b0056 0xefc329842111f9) (w 0x11f43c180030266 0xc141f2800108ca 0xa438580050f1e 0xac35487790622)) (q (w 0x1c0c30789d08003 0x1e5455785d3064e 0x256407481590d2e 0x143bf87890896) (w 0xc44385802b0d52 0x43bc877b0052 0x2b6c1a98b228053 0xa41fd844109be))) (q (q (w 0x4188877f0f12 0x10e400c4001886e 0x1bac000887f0002 0x10dc55740018622) (w 0x2ffa014c8810033 0x1544401402b806a 0xee2b88038805b 0x3e17b82fd001d)) (q (w 0x1cca01ec2f91701 0x1165708bb713ee 0x6fc0c683770e81 0x16e07e8a7e809f) (w 0x1ce2031c56b0009 0x2cdc3dd4067836a 0x1c5a033c2f300ce 0x23b43a0406d981e))))) (q (q (q (q (w 0x422047c9f7187a 0xcfc5c0409b855a 0x2861ba88c4813f 0x28402bc0570f71) (w 0x1ac0bc81f50f82 0x1dec2b5877b010a 0x3cc02b87c08143 0x1dec0bc856b03ea)) (q (w 0x1ac05087330102 0x1e3c2cb827080af 0x28ac1df40a18456 0x1e243bf85690692) (w 0x2962c287948147 0x1dc25188f101e1 0x160c3ae800507c6 0x27045b540c38f2a))) (q (q (w 0x1e141f0878f0a22 0xd241ee80a30622 0xc7c2f540c58f2a 0x104429f853d0a2a) (w 0x160c3c68b7d076a 0x191c2dd88ad0d3a 0x19406284a30ca2 0x2943c180c30d52)) (q (w 0xc443c280050ef2 0x28c09387950eba 0x1f2052c7950b0e 0x194432380771196) (w 0xf741f684a30d52 0x1c0c28782611382 0x143c789850142 0x1d7405183110f0a)))) (q (q (q (w 0x2dac2b38349014a 0x94c4fb8a2680fb 0x135c26981e103e6 0x1d7413082030ed2) (w 0x2b5c32888cb07c2 0xf5c51340a1800a 0x1dec535835e8187 0x135c58384e50802)) (q (w 0x51a062c51f000a 0x94c134877b0636 0x28406184d303c2 0x2b5c32888cb0eba) (w 0x8451340a1800a 0xc41cd83d900d6 0xfe406280a1071a 0x2942cb875d024e))) (q (q (w 0xd242b483bf16d6 0x191c47783e10a3e 0x1f4188878515ae 0x942694021800a) (w 0x2ba013c0270156 0xe342698777004a 0x314013806b03f6 0x141f0838100ca)) (q (w 0x16425781fc804b 0x1d9c1d285070086 0x125c03b80970132 0x9435489b504d6) (w 0x170c477890d0042 0x1944323864b1196 0x55c00283e115ae 0xef41888785024e)))))) (q (q (q (q (q (w 0x15d4052875d0146 0xd242b483bf087e 0x27fa010cb6b00fa 0xa2c381402589ae) (w 0xf8c3c786a9004f 0x524464403187c2 0xe8c1d84043828a 0x2b5c32388ad08be)) (q (w 0xed42c1878c80b3 0x14234879500b2 0xc5c117822080b3 0x312452785410626) (w 0x22b42d885ed00b2 0x194432380e30b76 0x1e3c1f08ad7130e 0xc1403d8079004e))) (q (q (w 0x4cc002877d0e56 0xafc21f86cd16d6 0x934385801d0ef2 0x8418887850146) (w 0x1e545f88b24804f 0x174c1ee86471322 0x2dac01388791312 0xc443c280050266)) (q (w 0x743bc870b0146 0xa24519877a804f 0x1614381879504c2 0x16601080a3000a) (w 0x1de4a5858f0f19 0x2c1c267838d046d 0xd7411586a9060a 0xc6c535858f1746)))) (q (q (q (w 0x1f63c78021024e 0x24343b085030f39 0x25e32488d50c96 0xee429c840507a1) (w 0x25c3c3878d008e 0x9e417086a900ca 0xbb41938a3104ea 0x1dc130807d0ef6)) (q (w 0x1b34385824d0f2a 0x16ec0938481087e 0x192c486864711de 0x1643c7864911aa) (w 0xc425186510c32 0x140518021057e 0x1e0c5b583110f0a 0x161400e8779004e))) (q (q (w 0x1e3a00ec0270f06 0x109c4f984cf004a 0x8ac0f8804308c6 0x49c240858f0f1a) (w 0xc4251864b121a 0x1e1400280a30042 0xf0c2c287950622 0x1e0c0518b6b003a)) (q (w 0x761a482bf004e 0x2b9c0a0835507ed 0x8400e800701fe 0x2b844644025824e) (w 0x740938025167a 0x213200ec2bf0042 0xf7459788f7088a 0x1d040db87328043))))) (q (q (q (q (w 0x24844104025802e 0x1a0c4a787c8804f 0x5642b587888063 0xe341f082768087) (w 0x133c23483b5105a 0x1e94403882900d2 0x3cc0fa8833104a 0x15ac2b2856f0dd6)) (q (w 0x1d6c3c484bd0976 0x7740ed81d70086 0x1fd421b88328087 0x205c3c485710aca) (w 0x1a0c3cb40438086 0x1045ed40318062 0x252c326850a8083 0x81c50a404787ce))) (q (q (w 0x1341438b110152 0x3e0218225001e 0xe2a026c0430811 0x10c24240598086) (w 0x1de021886a80d3 0xfba03ec04312ad 0x10c4ac40978086 0x28602189e08133)) (q (w 0x2882051c0431455 0x10c57c40a58086 0x30e0218ae8815f 0x2e82062c0431589) (w 0x10c52640d38086 0x36602185d881ab 0x2d2a06dc04308f1 0x10c52940e38086)))) (q (q (q (w 0x3a602183f281cb 0xaea078c0430d25 0x10c12c40f58086 0x4160218b5c81ef) (w 0x4a084c0430215 0x10c51f40138086 0x10e02184868217 0x4363d080350f09)) (q (w 0x1b241b18afd0189 0x1d0459e86f8818b 0x200c159837b1362 0x15ac47380f3072e) (w 0x15c41df80330f42 0x98c24983b50f0a 0x15ac07981591006 0xce3c2881b11ce))) (q (q (w 0xd8c1af8281013d 0xa04628409f961e 0x43e467836306be 0x233c0878afd0079) (w 0x1bac3d083990df2 0x23542b580f31006 0x19d433b85bb115a 0x208c3c2881b0cfe)) (q (w 0xe640798802807b 0x175445a88f511aa 0xcd43d081210ebe 0x9ec46783610df2) (w 0xc0417f86d91702 0xd4a087c78505f2 0x148c5c084d70ad6 0xd8c130828104f6))))))) (q (q (q (q (q (q (w 0x208c249803d021e 0x207401987170f0a 0xbfc5c040339036 0xcc04f88d105f2) (w 0xce40e0403391ce 0x1a2a01ec28906c2 0x14b411d88e715fe 0xf457e873f1702)) (q (w 0xa241b086c906c6 0x233c06240338066 0x1bd401a8798807b 0xdac1b48200813f) (w 0x44607987ce821f 0x43c31f862d10b1 0xda41b381590fd6 0x4442b5809f0fbe))) (q (q (w 0x10dc3e5409f8ad6 0x1f4c2b287e70ae2 0x5f204fc77d013e 0x5f2087c0790262) (w 0x8ec06a411190ca 0x1ab40cc870e822b 0x1b3a08bc19b0da2 0x186451c8359126e)) (q (w 0x1f208cc9910ca2 0x10fc058411b92e6 0x28c2090c179023b 0x22c2098c469114a) (w 0x27c2d941458922 0x52604f85a6828f 0x7920a6c09f1265 0x27c5dc4157813e)))) (q (q (q (w 0x27e04f83de82bf 0x1b603681790c75 0xc520b0c49b0751 0x10c08541638342) (w 0x59e0d082aa8087 0x4aa0a5c1790295 0x11543d4412b801a 0x5a63cb87ab0f62)) (q (w 0x5ae442822709d1 0x1de43ca85b70d51 0x5b63c7878d0ef6 0x2e8c364803d069d) (w 0x2dac079416f850e 0x172c066805282e7 0x53c3d887c90f2a 0x132406581f8819b))) (q (q (w 0x63412f88930996 0x2adc5e9856b06a6 0x3412680cd112e 0x53c0a880550116) (w 0x1fb44fa408b8f2a 0x360458055001a 0x305a00bc2f5002d 0x157202ac341067a)) (q (w 0x76415781530af2 0x5640fa836f0452 0x70c1bf8373038e 0x70c2b5877e8117) (w 0x10e4080408b8116 0x1bd404540cb91c6 0x15bc3bf408b9192 0x22e0e1808b0c8a))))) (q (q (q (q (w 0x3e2066c64715ad 0x4cc3cb40f9852e 0x159427d414f8f72 0x22e4234873c82a3) (w 0x2b845b68bb713ee 0x27dc476868e82fb 0x140ce80b08303 0x61660f8c028307)) (q (w 0x1bbc60080df1831 0x4fc2064187983e 0x2b844e580d51582 0x307c0d48187128e) (w 0x27461540d58306 0x246c252409d86c2 0x7d45f4867b1292 0x3cc39e817d006a))) (q (q (w 0xc7c1a288b90ad6 0x62c5da86a7013a 0x2edc4a38c1f1396 0x285a04ec9f715c2) (w 0x19ec1f08a4f115a 0x7d45f488b902fa 0x251c2b5803502b2 0x5040becae10e7a)) (q (w 0x272c5db809d023e 0x307c4fb81b3000a 0x25e20c3c18301aa 0x6340358159121e) (w 0x31ea07ec49b01fa 0x98414386a701ae 0x2040c5804b075e 0xf841da80fd0cde)))) (q (q (q (w 0xd40fa87010dfe 0x61c0c086f70ad6 0x144fb8c1f01aa 0xdda06ac1830352) (w 0x42206bc18d1676 0x1af40388901052a 0x1acc35d83b50296 0x15ac5e580f303ea)) (q (w 0x2e0c06b806b128e 0x60c0d9800501aa 0x272c58d818481ab 0x3545c68c0f01fb) (w 0x35624d819d0306 0x11a40fa89a50dbd 0xb4c26b86e70dc2 0xbe419e835302b2))) (q (q (w 0xa1460780630dae 0x2e34139849b01aa 0x2e344e5849b01aa 0x142d48c0f0936) (w 0x9245c1414b81aa 0x22b422d41818936 0x1b5c613849d0c8e 0xd7c08f8165028a)) (q (w 0x282c061818907fa 0x272402e801706ee 0x251c21880a301ba 0xa1403180030da6) (w 0x1a7c57080d707c6 0x3540a5818104fe 0x140a581790162 0x17611f86d8802f)))))) (q (q (q (q (q (w 0x4aa051cae10755 0x62c02d80490412 0x30e1a289a70312 0x207206ac33302b1) (w 0x1e8440d810d18b6 0x35c19981f481af 0x23435380d51046 0x50409e8741009e)) (q (w 0x28c35a8ae1027e 0x86406b404f802e 0x208c05186b5000a 0x16c59e86a70186) (w 0x30e00b804f0312 0x30c19b822d0561 0x62c02d80510092 0x5c570804f0312))) (q (q (w 0x2b544ad87408093 0x13e4fb830b1516 0x15ac53d81f51035 0xb440186f908e2) (w 0x26c411402d8f42 0x284440e8005005a 0x17437c81a50d6a 0xebc14386a7002e)) (q (w 0x1be40d286b503aa 0xca028c01700ba 0xd7a041c2870106 0x208c1a18361172e) (w 0x284440e8051005a 0x13c04789f7000a 0x1a9c040818b0096 0x1be40d286b50106)))) (q (q (q (w 0x14600b805d0092 0x2e04016833f1045 0xa64149828d103a 0x2a41088362805b) (w 0x1a9c028802d075e 0x2040c5804b0106 0x13c04789f7000a 0x12437c81a50d6a)) (q (w 0x22016c01700ba 0x1a9c2b581f502b2 0xb402d818d0112 0x69435a808f009e) (w 0x17400280490df2 0x36408d402d802e 0x12e08380048093 0x2c2027c56b0005))) (q (q (w 0xb40028179086e 0x10bc07180c0805b 0x1af40d2870080a3 0x20e2b2800480b7) (w 0x244a044c37d05a1 0x26e0268287086e 0x30040c8831917cd 0x5c02e809b0586)) (q (w 0xe545d182c5005a 0xc22024c049009a 0x224045857515a2 0x1240058011002a) (w 0x1261ca8ba3058a 0x1541408af3179d 0x305c17c8bce80ab 0x1541b0835f0502))))) (q (q (q (q (w 0x17446780050332 0xb402482bd002e 0xd7c58d80b080ab 0x2bcc0584089919e) (w 0x1540448b130502 0xb40028049057a 0x15ac0fa80328093 0x12600b80050092)) (q (w 0x15600b89cb05e1 0xb400b823d11cd 0x54065405580aa 0x154026800b0113) (w 0x4044714055805a 0x26e026800b002a 0x26c5c080df11cd 0x942054c28d0526))) (q (q (w 0x87433f88cb1732 0x135c40d84930a46 0x20741a981f502b2 0x15ac47387a10d4e) (w 0xa3404d8b810152 0x15413082990526 0x1240168017000a 0x1560c88bd48093)) (q (w 0x10d403e85a312e5 0xb403680550e22 0x10dc024801700ba 0x126016804900da) (w 0x10dc2b28c530e45 0x1740168049171a 0x10e400bc005002e 0x1265328016805b)))) (q (q (q (w 0x15619e83410eb5 0x7d40b7854d16cd 0x7ac32185bb127e 0x17656081331892) (w 0x5c1b083411721 0x5c5fb835e80db 0x1d0a04dc06d051a 0x7d42a48b67043a)) (q (w 0x18c02e83fd02a6 0x12c606813308d2 0x1545608b4d1702 0xcf458980130ee2) (w 0x26c18f8337068a 0x1b4143828d0d4e 0x4e01680050092 0x5c024c11d0009))) (q (q (w 0x5c21f8bd480ab 0x239a009c013032e 0xb40098017087e 0x159412a401380aa) (w 0xb40098005087e 0x5f40aa4013802e 0x27dc049811f0e62 0x4a016c1790162)) (q (w 0x4e00280170242 0x16a00bc1790091 0x8fc05285f500ae 0x6242e78003027e) (w 0x1c00989f7031a 0x1e00b80ff0016 0x1ee43e083e518f5 0x1ac3cb86ad0f86)))))))) (q (q (q (q (q (q (q (w 0xb3435d404990ae 0x1240d886ab0d66 0x8fc05286a710ae 0x173c001806b011a) (w 0x2c00989f7031a 0x47c003801701fe 0x10b409281f5000f 0x62403180ff0736)) (q (w 0x10dc197404981fe 0x5c00980850b9e 0x69437840498092 0x63202acc5d0d5a) (w 0x622024c0ff0092 0x12407f81f5000e 0x132003c04901e6 0x13ea005c1170016))) (q (q (w 0x4c21f80498106 0x149202bc0070872 0x4c02b84130016 0x10bc0574007800e) (w 0x4c00b80668017 0x4da02bc0a3002f 0x4c02281b50866 0x9f202bc057002e)) (q (w 0x16e00980fb02c2 0xfa022c1610089 0xfe05580ad041a 0xa02ec13d0505) (w 0x3ec02d805d00c6 0x5c009804480b7 0x17609d8102808b 0xdc41e8803509d5)))) (q (q (q (w 0x73c00281f502b2 0x2674032805d06fa 0x14025856b000e 0x2674032805d0e62) (w 0x14022804f000e 0x5c025805700b6 0x1cc402e8632808b 0x9a44eb8c7a809f)) (q (w 0x13fc5b38b410d4e 0x7440e781cd0caa 0x1cf439981c70116 0x267402580070026) (w 0x3a41e3804f15c2 0x1141ee83c50786 0x1c009837d00ca 0x12c02b805b133a))) (q (q (w 0x238c03b4045802e 0x4c570873302c2 0x15c02d899d000e 0x28c02280170096) (w 0x2b840124045802e 0x3ec6208013000e 0x5c02280130b9e 0x10e40d88a8c802f)) (q (w 0x443da86af11c6 0x960038013083e 0x142022c055047d 0x13e21c813d00c2) (w 0x8fc0278c650e65 0x1c0098ae10872 0x10e40098044809f 0x114027807c808b))))) (q (q (q (q (w 0x1a9a012c017004a 0xc2534045974a 0x1d340d386b6809f 0x4c00a84a701c6) (w 0x10dc0278b7f086e 0x5621c823f000e 0x541f5808305a1 0x5601280170096)) (q (w 0x9400a80110015 0x17c01f400b802e 0x1c21c843500fa 0x5400580810022) (w 0xbba005c017004a 0x132008c00b0026 0x2c00880070112 0x1c21c8116800f))) (q (q (w 0x542003c0130016 0x1c0098525087e 0x1f1a003c0050016 0x1bac003400b80e6) (w 0x3fc12e400780c6 0x95a008cbb7019e 0x1cc44648093013a 0x2edc07d89f715c2)) (q (w 0x95c60f802c8027 0x5044e588c9002b 0x4c4fb8bb715c2 0x6240a080148027) (w 0x2edc46489cb0026 0x1cc2009c9f715c2 0x2b845db88c900a6 0x46008800713ee)))) (q (q (q (w 0x8e200ac0070471 0x41c3c64017871e 0x39c1f085de804b 0x14c01a871d1082) (w 0x1bac0ac87a9108e 0x54012880b0ad6 0x206c00b86df0f1a 0x5e4338802802b)) (q (w 0x1e143bc886f0dd9 0x960118571156a 0x1bb43c6860b0f1d 0x2f94473402d8ef2) (w 0x23943c98bd3064e 0xd240ac8bff007f 0x2da43d4404b8056 0x124025404f8f42))) (q (q (w 0x8d2024cbd102f2 0xed43548bd507ea 0x2f4c50f806f0002 0x4cc0fa815911ca) (w 0x1241a4802b17fe 0x1c2435880e48097 0xbbc1fa84a7091a 0x12c003803902d6)) (q (w 0x1240bc834903ea 0xe84068404997a2 0xc8c190890d154a 0x23f41a585d70222) (w 0x1b0443c827907ca 0x12e3aa81330972 0x9a024c0491815 0x239c013ca1d02b2)))))) (q (q (q (q (q (w 0x332028cbff0266 0x18e4201866d115a 0x1d5c2338079028e 0x3b442283b5075a) (w 0x1e4c02881f501de 0x239c1f0887d0eaa 0x261a028cbff0266 0xa8c21640558266)) (q (w 0xec4323838d115a 0x7d43c683b515ae 0x1442b2805501c2 0x239c43f8bff07c2) (w 0x146024834917a2 0x13415b81950e09 0x7243078bd301ee 0x1e4c3f4887f0ba6))) (q (q (w 0x21c46c86e4809b 0x4cc3c9804b009a 0x5644f387948097 0x12c2b280010dda) (w 0x287c5e88bff076a 0x130c024805103ea 0x2a024c8e50692 0x235c60987e901a6)) (q (w 0xbbc00380390ac6 0x1240cf81a302f2 0x12400380391282 0xe60e4817a8017) (w 0x3ca024c0ef02fd 0x2e005804b8692 0x16ba026c46b0a9d 0x146099815f100a)))) (q (q (q (w 0x2642005c00b1101 0x16e2e980578c8e 0x208c3618c310d0d 0x17e2b5801c80bb) (w 0x243c01888bd0011 0x243c01889b680c3 0xb1c38c81770c22 0x4e419d857f05c2)) (q (w 0x114403086a680c7 0x18c05981091412 0x9845a280a1016a 0xe1c4e0850112fa) (w 0x137c0ac81f512da 0x19609c82fa80c7 0xc0c5dd824f0739 0x18c21f80650212))) (q (q (w 0x137c05a84e100ba 0x18e005815903ea 0x1aac3cf80c90f51 0x1c0c30c82611466) (w 0x17443680590ca2 0xf7456c84c50e12 0xa9c0bc815900c6 0x166005805f03ea)) (q (w 0x4445fe8035144d 0x2d140308175023e 0x56417082c703a6 0x1a9c09c833b0afe) (w 0x3e4130828b0212 0x137c0bc80b512fa 0x164005805f03ea 0x9419d80a680bb))))) (q (q (q (q (w 0x137c14882970212 0x105420c815902b6 0x16402e80e90862 0x2c153805f03ea) (w 0x16613a8358804b 0x8a02ec2e300a1 0x193c4c940618ae2 0x21ec43183d305ae)) (q (w 0x4cc1f0884d0392 0x18e59284f70d4a 0x8ca02cc2e500b1 0x52432f81cb005e) (w 0xbe09682b9029a 0x13a024c07b0091 0x164024802f03ea 0x22b448688d5021e))) (q (q (w 0x192c32486190bb6 0x11a425086510c8e 0x1cbc3d887ab0ef2 0x44a017c4c30f46) (w 0x1e543c7832708d2 0xb5c2ef404f8266 0x39c1bc40598262 0x1642e5805900aa)) (q (w 0x18c2ba802f009e 0x12402e402f82b2 0x194430c85db1462 0x9d4137803910da) (w 0x7d440585030e96 0x1e7c193880d0e76 0xe421f865c8073 0x204c55a87830016)))) (q (q (q (w 0x17c0ac8063005e 0x1e12012c00b004a 0x200c00b882303d2 0x17c0ac80250f42) (w 0x7d4012cb6b002f 0xed4234851c805f 0x5645ed8837156e 0x5c01780251012)) (q (w 0x5e07980171546 0x46c360402580be 0xed43f48c1113b2 0x287c2b28c0b17a2) (w 0xd240fa80030056 0x7c08d402f90fe 0x1e545eb830510fe 0x43c686ed02b2))) (q (q (w 0x7d4017877f0f06 0xe7a017c04b0692 0xe64f784710a72 0xbc2b884370045) (w 0xc1452b878e805f 0x2f5c10a838900d6 0x1e5409a832d08e2 0x1bb40de86a702b2)) (q (w 0x1b743bc80010f1a 0xc440fa802f0f06 0xbe18880f30986 0x145454f832b00a1) (w 0x79c0f1834d062e 0x22d431681b905b2 0x8742ea85d710ea 0x12601a8b2900fe))))))) (q (q (q (q (q (q (w 0x12e251899109ed 0x174c3168647069a 0x30ba027c17f0bae 0xbac3598ba3183e) (w 0x12c010405190c6 0x174c32384a315ae 0xcc027807500a2 0x130c00a80490d4e)) (q (w 0x860fa8035005e 0x1b8409984690965 0x10fc32e86d90dce 0x840fa80e7002a) (w 0x860ac802f006a 0x2ca435382870079 0x264437786510bb6 0x11a40b186ab070a))) (q (q (w 0x1e840ac87b10f3e 0x1b3a01ec1f5005e 0x8401e80e7087e 0xf84013402180c2) (w 0x8ec1b0402791ce 0xa1c12d800f0452 0x1b04035807f0d4e 0x14244ec875717aa)) (q (w 0x39c42286e5076a 0x30441f0802703ea 0x15945ff8bd11816 0x8401788e70056) (w 0x1e144c88794801f 0x174c32381590f06 0x863bc878310c6 0x8540a380b7062d)))) (q (q (q (w 0x16ec323825b013e 0x22b4035801b050e 0x18f408786a90c86 0x11a402d80c91326) (w 0xed435381590f2a 0x840fa878d037a 0x1e0c01787850986 0x1cac3bc87870dba)) (q (w 0x742b5800f801e 0x74083800f801e 0x865358ba28037 0x3e007801b01e5) (w 0x1400dc0070075 0x9e5b5800f801e 0xd82015c00f02e5 0x22041af82f9164e))) (q (q (w 0x59c18e86a9063e 0x3c3ca84690a06 0x1e143538015043a 0x1e3c01586dd0f06) (w 0x3c020802702b2 0xee0038aae805f 0x2d5c37680210609 0x21e4440831f065a)) (q (w 0xcc3ca800f00b6 0x2cd40158783005e 0x1e0c017803308d2 0x1e3c00a87950056) (w 0x3c3c5856702b2 0x3c01d800f0082 0xae01381f48043 0x3c02040218042))))) (q (q (q (q (w 0xee07986dc805f 0x27541da80f31011 0xbc354803b07c6 0x9e00a800f004e) (w 0x10c427382a901e1 0xa244408aaf0b42 0x3c013802f0efe 0x5cc36e40278042)) (q (w 0x55a01dc02f001e 0x264c49580bf076e 0x22d447a85f3062e 0x17542eb82310652) (w 0x21e45c7865312de 0x1e0c3ca8469144e 0xec44081730b42 0x874017878b0f0e))) (q (q (w 0x5e400a80270d4e 0x2a8c0158021001e 0x3c5574021801e 0x2f6a010c021000e) (w 0x3c0148021001e 0x1bb40948c76801f 0x9e13080468043 0xd7a014c26b008d)) (q (w 0x2fcc08482f90676 0xd8a015c1c509be 0xd82017c28915be 0xa2401786c9022a) (w 0xee14480c4805f 0xd8201ec00f0161 0x3f418f86a3004e 0x2c2c0a18725166a)))) (q (q (q (w 0x54007871f0e2a 0x11e02987b0804f 0xa63cf80290d55 0x14c075404980a6) (w 0x11e02380490d4e 0x14c35380290f61 0x251c0238af30502 0x4e2b880230026)) (q (w 0x4c014c0530f55 0x235410b82c08027 0x192c32488ad121a 0x2b4c1f0899b0c8e) (w 0xf401380130052 0xab410c8015020e 0x9e04780608027 0x23a400480a30045))) (q (q (w 0x1a9c06b86b5004e 0x4c38b80331046 0x2610c800f055a 0x2401e802b0081) (w 0x7d4009c01d0013 0x11a4187899a804f 0x5643ca80f30f06 0x543c2878f164a)) (q (w 0xf5c01d80bc8053 0xce007870b1202 0x1bb422188ad00ad 0xed43bc887f0066) (w 0x1e143c18469002a 0x2df41eb82b48067 0xbc55786a7017a 0x11a401981c50056)))))) (q (q (q (q (q (w 0x5643ca80f30f06 0x9c00a80130052 0x2438587790f0a 0x2b0c353400f801e) (w 0x3600686a68027 0x293a004c01b0011 0x1400740159372 0xc05240098012)) (q (w 0x3e21b82de8007 0x2ab2013c009007a 0x22043c58009086e 0x4a420d4029804e) (w 0xce0798783005f 0xee013812f0f25 0xf601381ed0f25 0xce3ca832d0065))) (q (q (w 0x1de43c7855f007a 0x1e4c00480010dda 0xee013803b0f1a 0x157c079800310fd) (w 0x9c3bf87930076 0x280401c40038012 0x7d42c187830f2a 0x437687790b1e)) (q (w 0x49a01cc009004e 0x564019403b8002 0x1e3c01c878d0076 0x1bb401480030056) (w 0x2401387790002 0x182445089908007 0x2454009879a8013 0x9e23486ca8027)))) (q (q (q (w 0xa600180250f2d 0xe0c015c0f30f3d 0x19fc30c87188067 0x1b3c13c89d305ce) (w 0xc400880130d56 0x1e84014870d0066 0x140c00187970ad6 0x1ea43d582ad0f62)) (q (w 0x2f6c2b883bf0432 0x15c45ff83bf086e 0x259c234802a8027 0x1e8415687b10a06) (w 0x1e5c10c87a90ad6 0x4e00987ab0006 0x4c2b2800f0f5d 0x2c05840138036))) (q (q (w 0xc01240298006 0x53c23480148067 0x1c3c56580f30f72 0x1f04009856b00a6) (w 0x1eec15687c90432 0x1c46240158006 0x1c92003c003002a 0x1a00ac003004a)) (q (w 0x3cc2d640398066 0xc9c01c8721166a 0x1c156856b002a 0x1c7a00ac01300a6) (w 0xc0298015004a 0x1c5a00ac0070026 0xc00a8053002e 0x6c00380130ad6))))) (q (q (q (q (w 0x1e5a003c029001e 0x4e0038003006a 0x98421f81190055 0xefc3d887a100e2) (w 0x1041568571006a 0x15ac00980070052 0x3c01440078036 0x85405d4007800e)) (q (w 0x1aa41f3816c801f 0x4e003878f0006 0xc3bd80170e15 0x1dea00ac05f000e) (w 0xb200bc0070006 0x1c3ca80130022 0x1c00e4013802a 0xc0ac803e802b))) (q (q (w 0x6e07987830ef2 0x540fa81590025 0x1e0c0c787948027 0x1e3455780f302b2) (w 0x54003877903ea 0x1c3c78013002e 0x242009c0070f0a 0x64009401d93d2)) (q (w 0x1c38540199102 0x1e52005c0030016 0xc943c68783005e 0x1bb40fa80f302b2) (w 0x1dec3bc80010692 0x1e3c00980070006 0xdb41224025800e 0x15cc0ac85e50f2a)))) (q (q (q (w 0x1bb42ba84c3083e 0x48c01b40298002 0x3cc3c180290046 0x1bb400a81f50f1a) (w 0x1c00180010e16 0x6600c8013004a 0xa600181590061 0x6600c80070f1d)) (q (w 0x8c00984370049 0x106c37640238ad2 0x34018878302e2 0x56408f80c702aa) (w 0xc34d82e901e6 0x36c07a400d800e 0x1e0a015c441088e 0x119403481690042))) (q (q (w 0x110422380f50052 0x414006802b03ea 0x4c01280070006 0x3ca006c0230032) (w 0x743ca40198046 0x1dec3bc800102e2 0x640ac80070006 0x1e3c0098023001a)) (q (w 0x14003877f000e 0xcc00b4001800e 0x3421b800a801b 0x4e003870b07f6) (w 0x2644e083cb0215 0x2c0008441012e 0x1c3858013001a 0x3ca005c007000a))))))))) (q (q (q (q (w 0x1c00d400d802a 0x540fa4013802a 0x7c052887e802f 0x140098001001a) (w 0x3c2ad4013800e 0x1ac13081ff04da 0xf8c05c81311492 0x2abc00480110d52)) (q (w 0x1e540138469064e 0x7d43c68159076a 0x5400980010016 0x1e1c3bc80030ef6) (w 0x343c18785000a 0x4452c4009800e 0x1dec00a800b02b2 0x1e0c3c287790006))) (q (q (w 0x260048007001a 0x245578027006d 0x54000800d0f06 0x1de4001877b0026) (w 0x260038785000a 0x57425080950d51 0x1744323804506ae 0x22b410a8b7d0c32)) (q (w 0xed4527804d0c86 0x11ac09480170f1a 0x1bb4192800d0f06 0x2c00087850012) (w 0x143bc80030ef6 0x110404b4009800e 0x56411a87948017 0x143bc80030ef6)))) (q (w 0x1e341da80430dda 0x1c0068783002e 0x5400980090016 0x1bac003877f0002) (w 0xbe 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h59 h80 h91 h95 h108 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z985 18),Z2083,Z3582⟩,⟨Z328,Z1213,Z2364,Z3842⟩,⟨(R Z559 u91 91),Z1439,Z2753,Z3957⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R u127 (R u125 Z3151 125) 127),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R u59 Z2184 59),Z3639⟩,⟨Z385,Z1233,(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨Z621,Z1501,(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨Z786,(R u34 Z1802 34),(R u125 Z3210 125),Z4056⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,(R u82 Z1113 82),(R u108 Z2261 108),Z3739⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z648,Z1540,(R u59 Z2928 59),Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1924 34),Z3395,Z4074⟩⟩,⟨⟨Z282,Z1182,(R u125 Z2321 125),Z3800⟩,⟨Z512,Z1394,Z2679,Z3936⟩,⟨Z703,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 (R u59 Z3023 59) 63),Z4020⟩,⟨Z917,(R u39 Z2019 39),Z3491,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z2112,Z3595⟩,⟨Z334,Z1217,Z2369,Z3854⟩,⟨(R Z588 u44 44),(R Z1444 u91 91),Z2776,Z3962⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1740 98),(R u127 (R u125 Z3161 125) 127),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,(R u108 Z2200 108),Z3680⟩,⟨(R Z400 u80 80),Z1247,Z2488,(R Z3901 u91 91)⟩,⟨Z628,Z1507,Z2901,Z3982⟩,⟨Z790,(R u98 Z1829 98),Z3318,Z4060⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),(R u108 Z2267 108),Z3759⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2624,Z3921⟩,⟨Z653,Z1548,Z2965,Z4007⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),Z3439,Z4078⟩⟩,⟨⟨(R Z296 u66 66),Z1191,Z2332,Z3808⟩,⟨Z519,Z1401,Z2691,Z3940⟩,⟨Z714,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3030 59) 63),Z4025⟩,⟨Z935,Z2051,Z3500,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4131,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1010 82),(R u108 (R u98 Z2145 98) 108),Z3615⟩,⟨(R Z349 u103 103),Z1224,Z2375,Z3873⟩,⟨Z599,(R (R Z1469 u31 31) u61 61),Z2793,Z3968⟩,⟨Z778,(R u39 Z1763 39),(R u127 (R u125 Z3165 125) 127),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u108 Z2252 108),Z3688⟩,⟨Z406,(R Z1285 u91 91),Z2539,Z3907⟩,⟨Z633,Z1516,(R (R Z2910 u119 119) u128 128),Z3986⟩,⟨Z794,(R u108 (R u98 Z1839 98) 108),Z3325,Z4064⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),(R u108 Z2271 108),Z3764⟩,⟨Z460,Z1337,(R (R Z2642 u119 119) u123 123),Z3925⟩,⟨Z659,Z1606,Z2989,Z4011⟩,⟨(R u82 Z903 82),Z1955,Z3458,Z4084⟩⟩,⟨⟨(R u39 Z307 39),Z1198,Z2339,Z3817⟩,⟨Z531,Z1412,Z2710,Z3946⟩,⟨(R Z720 u80 80),(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3037 59) 63),Z4030⟩,⟨Z962,Z2055,Z3538,Z4115⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z1032,(R u108 (R u98 Z2158 98) 108),Z3619⟩,⟨Z378,Z1228,Z2380,Z3878⟩,⟨(R u108 Z607 108),(R u125 Z1482 125),Z2801,Z3974⟩,⟨Z782,Z1780,(R (R Z3198 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,(R u82 Z1103 82),(R u108 Z2256 108),Z3706⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z639,Z1530,(R u59 Z2916 59),Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z3337,Z4069⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1177 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3774⟩,⟨Z497,(R u59 Z1356 59),Z2652,Z3931⟩,⟨Z677,(R (R Z1631 u31 31) u64 64),Z3015,Z4015⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3465,Z4091⟩⟩,⟨⟨(R u39 Z315 39),Z1202,Z2356,Z3829⟩,⟨Z543,Z1433,(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),(R u108 Z3111 108),(R Z4034 u91 91)⟩,⟨(R u18 Z971 18),(R Z2061 u103 103),Z3553,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4124,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z2088,Z3589⟩,⟨Z329,Z1214,Z2365,Z3847⟩,⟨(R Z562 u91 91),Z1440,Z2755,Z3958⟩,⟨Z761,(R u98 Z1736 98),(R u127 (R u125 Z3152 125) 127),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1051,Z2185,Z3641⟩,⟨Z389,Z1234,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3897⟩,⟨Z622,Z1502,(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨Z787,(R u34 Z1811 34),(R u125 Z3211 125),Z4057⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4159,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1114 82),(R u108 Z2262 108),Z3741⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2594,Z3917⟩,⟨Z650,Z1541,(R u125 Z2943 125),Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z3399,Z4075⟩⟩,⟨⟨Z287,Z1186,(R Z2324 u111 111),Z3801⟩,⟨Z513,Z1395,Z2680,Z3937⟩,⟨Z704,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 (R u59 Z3024 59) 63),Z4021⟩,⟨Z922,(R u39 Z2020 39),Z3493,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),Z2115,Z3596⟩,⟨Z340,Z1218,Z2370,Z3861⟩,⟨(R Z590 u44 44),Z1447,Z2778,(R Z3964 u91 91)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3162 125) 127),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4145,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u108 Z2205 108),Z3682⟩,⟨(R Z401 u80 80),Z1248,Z2512,Z3902⟩,⟨Z630,Z1509,(R (R Z2906 u119 119) u128 128),(R Z3983 u91 91)⟩,⟨Z791,(R u108 (R u98 Z1836 98) 108),Z3319,Z4061⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R u108 Z2268 108),Z3761⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2630,Z3922⟩,⟨Z656,Z1549,Z2972,Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3445,Z4081⟩⟩,⟨⟨Z300,Z1192,Z2333,Z3809⟩,⟨Z522,Z1404,Z2699,Z3942⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3031 59) 63),Z4027⟩,⟨Z936,Z2052,Z3521,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R u98 Z2148 98),Z3616⟩,⟨Z353,Z1225,Z2376,Z3874⟩,⟨(R u108 Z600 108),(R (R Z1470 u31 31) u61 61),Z2794,Z3970⟩,⟨Z779,(R u39 Z1764 39),(R u127 (R u125 Z3166 125) 127),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u108 Z2253 108),Z3697⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨Z634,Z1527,Z2912,Z3988⟩,⟨Z795,(R u108 (R u98 Z1840 98) 108),Z3327,Z4065⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),(R u108 Z2273 108),Z3765⟩,⟨Z472,(R u59 Z1345 59),(R (R Z2645 u119 119) u123 123),Z3927⟩,⟨Z660,(R (R Z1628 u31 31) u64 64),Z2992,Z4012⟩,⟨(R u82 Z906 82),(R u39 Z1962 39),Z3460,Z4085⟩⟩,⟨⟨Z308,Z1199,Z2341,Z3823⟩,⟨Z536,Z1413,(R (R Z2721 u55 55) u61 61),Z3948⟩,⟨(R Z721 u80 80),(R u98 (R u65 Z1694 65) 98),(R u59 Z3042 59),Z4031⟩,⟨(R Z964 u91 91),Z2056,Z3540,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R u98 Z2160 98),Z3620⟩,⟨Z380,Z1230,Z2435,Z3879⟩,⟨(R u108 Z611 108),(R u125 Z1493 125),Z2802,Z3975⟩,⟨Z783,Z1792,(R (R Z3199 u61 61) u64 64),Z4052⟩⟩,⟨⟨⟨Z184,Z4155,Z184,Z184⟩,(R u82 Z1107 82),(R u108 Z2257 108),Z3733⟩,⟨(R u1 Z423 1),(R u18 Z1305 18),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z645,Z1532,Z2922,Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1904 u103 103),Z3339,Z4070⟩⟩,⟨⟨Z275,(R (R Z1179 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3793⟩,⟨Z498,(R u59 Z1357 59),Z2664,Z3933⟩,⟨Z694,(R (R Z1653 u80 80) u95 95),Z3016,Z4016⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3467,Z4092⟩⟩,⟨⟨(R u39 Z318 39),Z1210,Z2357,Z3830⟩,⟨Z545,Z1436,(R u125 Z2731 125),Z3954⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1730 98),(R u108 Z3113 108),(R Z4035 u91 91)⟩,⟨(R u18 Z972 18),(R Z2062 u103 103),Z3559,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z2102,Z3591⟩,⟨Z331,Z1215,Z2367,Z3849⟩,⟨(R Z564 u91 91),(R Z1441 u91 91),Z2762,Z3959⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1737 98),(R u127 (R u125 Z3153 125) 127),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,(R u59 Z2186 59),Z3644⟩,⟨Z391,Z1235,(R u108 Z2472 108),Z3899⟩,⟨Z625,Z1503,(R (R Z2883 u55 55) u64 64),Z3980⟩,⟨Z788,(R u34 Z1815 34),(R Z3229 u128 128),Z4058⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u108 Z2265 108),Z3756⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),(R u59 Z2603 59),Z3918⟩,⟨Z651,Z1542,(R u125 Z2955 125),Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),Z3424,Z4076⟩⟩,⟨⟨Z288,Z1189,Z2329,Z3803⟩,⟨Z517,Z1399,Z2682,Z3938⟩,⟨Z705,(R (R Z1658 u80 80) u128 128),(R u63 (R u59 Z3025 59) 63),Z4023⟩,⟨Z924,(R u39 Z2021 39),Z3495,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u34 Z2125 34),Z3613⟩,⟨Z343,Z1222,Z2371,Z3866⟩,⟨Z593,Z1453,Z2779,Z3965⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1746,(R u127 (R u125 Z3163 125) 127),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3684⟩,⟨(R Z403 u80 80),Z1259,Z2525,Z3903⟩,⟨Z631,Z1510,(R (R Z2907 u119 119) u128 128),(R Z3984 u91 91)⟩,⟨Z792,(R u98 Z1837 98),Z3321,Z4062⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u108 Z2269 108),Z3762⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2636,(R Z3923 u91 91)⟩,⟨Z657,Z1550,Z2977,Z4009⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),Z3451,Z4082⟩⟩,⟨⟨(R u39 Z304 39),Z1196,Z2335,Z3813⟩,⟨Z524,Z1406,Z2700,(R Z3944 u91 91)⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1669 1) 34),(R u63 (R u59 Z3035 59) 63),Z4028⟩,⟨Z941,Z2053,Z3524,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u108 (R u98 Z2154 98) 108),Z3617⟩,⟨Z369,Z1226,Z2378,Z3875⟩,⟨(R u108 Z601 108),(R (R Z1471 u31 31) u61 61),Z2795,Z3971⟩,⟨Z780,(R u39 Z1765 39),(R u125 Z3175 125),(R Z4049 u91 91)⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u18 Z1094 18),(R u108 Z2254 108),Z3703⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z637,Z1528,(R u59 Z2914 59),Z3992⟩,⟨Z796,(R u39 Z1866 39),Z3328,Z4066⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),(R u108 Z2275 108),Z3767⟩,⟨Z486,(R u59 Z1350 59),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨Z669,(R (R Z1629 u31 31) u64 64),Z2994,Z4013⟩,⟨(R u82 Z907 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3462,Z4086⟩⟩,⟨⟨(R u39 Z309 39),Z1200,Z2343,Z3826⟩,⟨Z539,Z1418,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),Z3071,Z4032⟩,⟨(R Z967 u91 91),Z2057,Z3542,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4137,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R u98 Z2161 98),Z3632⟩,⟨Z382,Z1231,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3881⟩,⟨(R Z612 u80 80),(R Z1494 u95 95),Z2804,Z3976⟩,⟨Z784,(R Z1794 u103 103),(R (R Z3200 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,(R u82 Z1108 82),(R u108 Z2258 108),Z3735⟩,⟨(R u1 Z424 1),(R u18 Z1308 18),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z646,Z1538,(R u59 Z2926 59),Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z3341,Z4072⟩⟩,⟨⟨Z276,(R (R Z1180 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨(R Z509 u66 66),(R u59 Z1361 59),Z2671,Z3934⟩,⟨Z695,(R (R Z1654 u95 95) u128 128),Z3017,(R Z4017 u91 91)⟩,⟨(R u82 Z914 82),Z2011,Z3488,Z4094⟩⟩,⟨⟨(R u39 Z319 39),Z1211,Z2359,Z3831⟩,⟨Z551,Z1437,(R u125 Z2735 125),Z3955⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1731 98),(R u108 Z3117 108),(R Z4036 u91 91)⟩,⟨(R u18 Z974 18),Z2064,Z3560,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z2106,Z3594⟩,⟨Z332,Z1216,Z2368,Z3852⟩,⟨Z565,(R Z1442 u91 91),Z2768,Z3960⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1739 98),(R u127 (R u125 Z3154 125) 127),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u108 Z2198 108),Z3651⟩,⟨Z395,Z1236,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3900⟩,⟨Z626,Z1504,(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨Z789,(R u108 (R u98 Z1827 98) 108),Z3317,Z4059⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R u108 Z2266 108),Z3758⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2623,Z3919⟩,⟨Z652,Z1546,(R Z2962 u123 123),Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3434,Z4077⟩⟩,⟨⟨Z293,Z1190,Z2330,Z3806⟩,⟨Z518,Z1400,Z2690,Z3939⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3029 59) 63),Z4024⟩,⟨Z934,Z2031,Z3496,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u34 Z2137 34),Z3614⟩,⟨(R Z348 u103 103),Z1223,Z2374,Z3868⟩,⟨(R u108 Z595 108),Z1455,Z2782,Z3966⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1753 39),(R u127 (R u125 Z3164 125) 127),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u108 Z2250 108),Z3686⟩,⟨(R Z405 u80 80),(R Z1282 u91 91),Z2537,Z3905⟩,⟨Z632,Z1513,(R (R Z2909 u119 119) u128 128),Z3985⟩,⟨Z793,(R u98 Z1838 98),Z3323,Z4063⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2270 108),Z3763⟩,⟨Z459,(R u82 Z1334 82),(R (R Z2641 u119 119) u123 123),Z3924⟩,⟨Z658,Z1551,Z2978,Z4010⟩,⟨(R u82 Z902 82),(R u98 Z1950 98),Z3452,Z4083⟩⟩,⟨⟨Z305,Z1197,Z2337,Z3814⟩,⟨Z529,Z1411,Z2707,Z3945⟩,⟨(R Z719 u80 80),(R u98 (R u65 Z1689 65) 98),(R u63 (R u59 Z3036 59) 63),Z4029⟩,⟨Z950,Z2054,Z3536,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4134,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1025,(R u108 (R u98 Z2157 98) 108),Z3618⟩,⟨Z377,Z1227,Z2379,Z3877⟩,⟨Z605,(R (R Z1473 u31 31) u61 61),Z2799,Z3972⟩,⟨Z781,Z1770,Z3177,Z4050⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R u18 Z1095 18),(R u108 Z2255 108),Z3704⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z638,Z1529,(R u59 Z2915 59),Z3995⟩,⟨Z797,Z1872,Z3335,Z4068⟩⟩,⟨⟨(R u65 Z239 65),Z1161,Z2276,Z3773⟩,⟨Z491,(R u59 Z1351 59),Z2647,Z3930⟩,⟨Z671,(R (R Z1630 u31 31) u64 64),Z2995,Z4014⟩,⟨(R u82 Z909 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3464,Z4090⟩⟩,⟨⟨(R u39 Z310 39),Z1201,Z2345,Z3827⟩,⟨Z542,Z1432,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R Z723 u80 80),(R u34 Z1720 34),(R u59 Z3075 59),Z4033⟩,⟨Z970,(R Z2059 u103 103),Z3543,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2170,Z3635⟩,⟨Z383,Z1232,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3895⟩,⟨Z618,Z1500,Z2859,Z3977⟩,⟨Z785,(R Z1795 u103 103),(R (R Z3201 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u108 Z2259 108),Z3738⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z647,Z1539,(R u59 Z2927 59),Z3999⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),Z3373,Z4073⟩⟩,⟨⟨Z277,(R (R Z1181 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨(R Z510 u66 66),(R Z1362 u31 31),Z2678,Z3935⟩,⟨Z702,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 (R u59 Z3019 59) 63),Z4019⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2016 39),Z3489,Z4095⟩⟩,⟨⟨(R u39 Z320 39),Z1212,Z2362,Z3832⟩,⟨Z556,Z1438,(R Z2749 u119 119),Z3956⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1732 98),(R (R Z3119 u123 123) u128 128),(R Z4037 u91 91)⟩,⟨(R u18 Z981 18),Z2076,Z3572,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
