import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1540272) (lf 132506990543024) (lf 141838208024582)) (node (lf 12013756563) (lf 12322848423038629232654) (lf 3408183) (lf 12013756563)) (node (lf 127005338427527) (lf 12617996332616565440534) (lf 3506559) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 15101296848) (lf 1917034) (lf 8855234388183685070992))) (node (node (lf 9740205152083657170950) (lf 127008023109831) (lf 138554908754132) (lf 9740205152083657170950)) (node (lf 14429642887) (lf 132505178595533) (lf 3408207) (lf 14429642887)) (node (lf 32438747488267) (lf 123709622395033) (lf 126454038577176) (lf 32438747488267)) (node (lf 12685058197) (lf 1044962122311188646) (lf 12685058197) (lf 12685058197))) (node (node (lf 25839664226311) (lf 1663051) (lf 139104127525053) (lf 25839664226311)) (node (lf 12550627475) (lf 8855378520966094717072) (lf 3162467) (lf 12550627475)) (node (lf 12684992653) (lf 53332555817037) (lf 113262180548666) (lf 12684992653)) (node (lf 1531963) (lf 130307900334251) (lf 1531963) (lf 1531963))) (node (node (lf 113811198697607) (lf 7315497035) (lf 3514795) (lf 113811198697607)) (node (lf 1228942) (lf 6241820755) (lf 3424627) (lf 1228942)) (node (lf 26941189333009) (lf 16980353237) (lf 138552827412566) (lf 26941189333009)) (node (lf 16980091067) (lf 139104127639725) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1105927) (lf 1745097) (lf 64329148555347) (lf 1105927)) (node (lf 954862087250813074) (lf 114363102478478) (lf 3522871) (lf 954862087250813074)) (node (lf 7046766631) (lf 118211661586583) (lf 102264245534736) (lf 7046766631)) (node (lf 63225878470707) (lf 194620672491619) (lf 2064508) (lf 63225878470707))) (node (node (lf 9597722763) (lf 1035941177416278150) (lf 1990871) (lf 9597722763)) (node (lf 828746454143238280) (lf 114912858284177) (lf 3539279) (lf 828746454143238280)) (node (lf 129204361732267) (lf 12765570287955625001034) (lf 100067235512366) (lf 129204361732267)) (node (lf 11437260579666835947542) (lf 1621357445551554600) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 9961593089371192508422) (lf 120410416455883) (lf 139104060407996) (lf 9961593089371192508422)) (node (lf 14698373275) (lf 63228026216531) (lf 3424615) (lf 14698373275)) (node (lf 11142112670088899674126) (lf 123709890978005) (lf 126456320278586) (lf 11142112670088899674126)) (node (lf 11584834534455803985946) (lf 129758144512170) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 44532435656719) (lf 14027432139) (lf 3227913) (lf 44532435656719)) (node (lf 160532187676712) (lf 14564368595) (lf 3309941) (lf 160532187676712)) (node (lf 132503030849709) (lf 6510338135) (lf 1785946) (lf 132503030849709)) (node (lf 16980091061) (lf 1135037413930401964) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 4764917767) (lf 47834058006599) (lf 16443662563) (lf 4764917767)) (node (lf 47832446984199) (lf 53331750412365) (lf 3506491) (lf 47832446984199)) (node (lf 12416524455) (lf 1777753) (lf 126453501706256) (lf 12416524455)) (node (lf 1089971177462849682) (lf 15705358563) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624270987) (lf 7047028807) (lf 1761463) (lf 13624270987)) (node (lf 50031738707987) (lf 132506252353741) (lf 3490135) (lf 50031738707987)) (node (lf 1053944578930204810) (lf 121510733439131) (lf 1425454) (lf 1053944578930204810)) (node (lf 12282290327) (lf 128108541313192) (lf 12282290327) (lf 12282290327))) (node (node (lf 113809185431687) (lf 120410416439435) (lf 8658067553) (lf 113809185431687)) (node (lf 103364428988556) (lf 133605361361107) (lf 3441003) (lf 103364428988556)) (node (lf 97318524477583) (lf 139103053766869) (lf 119860592590926) (lf 97318524477583)) (node (lf 103366643826858) (lf 1941613) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 82209907429036952849072136) (lf 15906513101) (lf 3178789) (lf 82209907429036952849072136)) (node (lf 12081004712) (lf 14564368533) (lf 3219847) (lf 12081004712)) (node (lf 11879702673) (lf 6376054863) (lf 131956428636256) (lf 11879702673)) (node (lf 16980091061) (lf 13577380161132188794928) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 13355835527) (lf 12027736546106405347334) (lf 1675403390463148084) (lf 13355835527)) (node (lf 14429659287) (lf 62127843434513) (lf 3178821) (lf 14429659287)) (node (lf 15637815465) (lf 123709622509781) (lf 138548129792016) (lf 15637815465)) (node (lf 16443154611) (lf 57731273252903) (lf 16443154611) (lf 16443154611))) (node (node (lf 1207006484530044938) (lf 14564335817) (lf 14020102025498824900700) (lf 1207006484530044938)) (node (lf 1532059) (lf 123709085524113) (lf 3318163) (lf 1532059)) (node (lf 12684992683) (lf 120960977551514) (lf 123157516910646) (lf 12684992683)) (node (lf 12416639129) (lf 1630362445917470762) (lf 12416639129) (lf 12416639129))) (node (node (lf 11745222795) (lf 1053955576194228362) (lf 3293443) (lf 11745222795)) (node (lf 120958896734348) (lf 1089988771796639890) (lf 3309933) (lf 120958896734348)) (node (lf 96768768655502) (lf 15101305045) (lf 1687630) (lf 96768768655502)) (node (lf 1548349) (lf 139104396091627) (lf 1548349) (lf 1548349))) (node (node (lf 12013707411) (lf 1695823) (lf 3440943) (lf 12013707411)) (node (lf 56628540203047) (lf 48934106488855) (lf 3383707) (lf 56628540203047)) (node (lf 16174686381) (lf 106390194929471084095537184) (lf 131956831289446) (lf 16174686381)) (node (lf 4228309039) (lf 132507057660081) (lf 4228309039) (lf 4228309039))))) (node (node (node (node (lf 1138823) (lf 1507504) (lf 132506722107568) (lf 1138823)) (node (lf 14161240211) (lf 114912858300559) (lf 3424567) (lf 14161240211)) (node (lf 819750800968704134) (lf 14564384979) (lf 3539327) (lf 819750800968704134)) (node (lf 1466419) (lf 15101264080) (lf 138554169589866) (lf 1466419))) (node (node (lf 900812294115631238) (lf 118211393151111) (lf 138554908754100) (lf 900812294115631238)) (node (lf 7896026202252887867526) (lf 114912858316945) (lf 3440975) (lf 7896026202252887867526)) (node (lf 58827831894059) (lf 977398781112287384) (lf 131951596797976) (lf 58827831894059)) (node (lf 16443220149) (lf 1908841) (lf 16443220149) (lf 16443220149))) (node (node (lf 43433863553039) (lf 50033081294923) (lf 139104597410012) (lf 43433863553039)) (node (lf 14698111123) (lf 8855446076609772716176) (lf 3309923) (lf 14698111123)) (node (lf 15906349229) (lf 68725987057755) (lf 117660227125306) (lf 15906349229)) (node (lf 32439015923739) (lf 130307900137643) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 13892968591) (lf 6241787981) (lf 3547567) (lf 13892968591)) (node (lf 10335993998) (lf 7852433491) (lf 3473779) (lf 10335993998)) (node (lf 62125695688721) (lf 16980353229) (lf 123159932829786) (lf 62125695688721)) (node (lf 139100906021037) (lf 139104396091597) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 2617319431) (lf 1745101) (lf 1666395641519816754) (lf 2617319431)) (node (lf 1237015) (lf 114363102445710) (lf 3391803) (lf 1237015)) (node (lf 7046832169) (lf 14430134423) (lf 113259361976336) (lf 7046832169)) (node (lf 63225610002451) (lf 194621209362531) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 10403029131) (lf 1035945575462789254) (lf 1990839) (lf 10403029131)) (node (lf 972878684850667668) (lf 132506252353743) (lf 3162451) (lf 972878684850667668)) (node (lf 129204361715851) (lf 12765570287955625000986) (lf 102266258800686) (lf 129204361715851)) (node (lf 11437260579666835849238) (lf 132506789404873) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 9731956875) (lf 129206509478091) (lf 1056831) (lf 9731956875)) (node (lf 12684845205) (lf 50033618214931) (lf 3457383) (lf 12684845205)) (node (lf 11142112670088899641358) (lf 123709890977997) (lf 131953878499386) (lf 11142112670088899641358)) (node (lf 11584834533905444192282) (lf 129758144315562) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 44533509398537) (lf 14832738507) (lf 3244301) (lf 44533509398537)) (node (lf 1417385) (lf 14832804051) (lf 3252619) (lf 1417385)) (node (lf 11879702697) (lf 6510338127) (lf 138553095848026) (lf 11879702697)) (node (lf 1548461) (lf 1135039063399170220) (lf 1548461) (lf 1548461)))) (node (node (node (lf 79187223900077411688054791) (lf 56630687948871) (lf 134706483716307) (lf 79187223900077411688054791)) (node (lf 10268893331) (lf 53331750412361) (lf 3522875) (lf 10268893331)) (node (lf 15637749927) (lf 53332287348821) (lf 128652524994576) (lf 15637749927)) (node (lf 7852236853) (lf 16242229475) (lf 7852236853) (lf 7852236853))) (node (node (lf 11476885643) (lf 5973352521) (lf 133056343752886) (lf 11476885643)) (node (lf 50031738707979) (lf 123709085556881) (lf 3539287) (lf 50031738707979)) (node (lf 7315234859) (lf 121510733373595) (lf 102266795671606) (lf 7315234859)) (node (lf 1515577) (lf 131957033337000) (lf 1515577) (lf 1515577))) (node (node (lf 11745239183) (lf 129206509461643) (lf 8657969249) (lf 11745239183)) (node (lf 120956615032972) (lf 120410819158163) (lf 3457387) (lf 120956615032972)) (node (lf 792729753094504590) (lf 139103053766861) (lf 123159127523406) (lf 792729753094504590)) (node (lf 103366643826842) (lf 68727060930667) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 936845489248256140) (lf 14027432077) (lf 3309867) (lf 936845489248256140)) (node (lf 1368103) (lf 16443482325) (lf 3375485) (lf 1368103)) (node (lf 16174686383) (lf 1843297) (lf 1835104) (lf 16174686383)) (node (lf 16980091053) (lf 13577380161131920359472) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 11208417415) (lf 118211393167559) (lf 139104664576213) (lf 11208417415)) (node (lf 12282159251) (lf 53331750395921) (lf 3293509) (lf 12282159251)) (node (lf 15637881001) (lf 123709622509769) (lf 102264782405656) (lf 15637881001)) (node (lf 12685090997) (lf 1612345848116297766) (lf 12685090997) (lf 12685090997))) (node (node (lf 918828891648401546) (lf 15638077641) (lf 14020102025498824769596) (lf 918828891648401546)) (node (lf 1794203) (lf 132505178546321) (lf 3375457) (lf 1794203)) (node (lf 15906218155) (lf 120410617757850) (lf 126456051843126) (lf 15906218155)) (node (lf 12416622745) (lf 1630362445917274154) (lf 12416622745) (lf 12416622745))) (node (node (lf 13892706443) (lf 1053962173263995018) (lf 3326211) (lf 13892706443)) (node (lf 10335993998) (lf 1089990970819895442) (lf 3375473) (lf 10335993998)) (node (lf 96218677297294) (lf 139103322218701) (lf 138552290541646) (lf 96218677297294)) (node (lf 12685107381) (lf 132507057873101) (lf 12685107381) (lf 12685107381))) (node (node (lf 10403111059) (lf 12322848423588720623686) (lf 3457327) (lf 10403111059)) (node (lf 56628540137479) (lf 12617996333166656897094) (lf 3408255) (lf 56628540137479)) (node (lf 11879653521) (lf 106390194929471084095471648) (lf 1884262) (lf 11879653521)) (node (lf 12685090993) (lf 132506789224625) (lf 12685090993) (lf 12685090993))))) (node (node (node (node (lf 1204363) (lf 178126521466952) (lf 1085497268139327664) (lf 1204363)) (node (lf 12147925139) (lf 113813078204559) (lf 3473719) (lf 12147925139)) (node (lf 1035927981128999046) (lf 119311441748119) (lf 83572547584016) (lf 1035927981128999046)) (node (lf 32439284441139) (lf 1859683) (lf 1966192) (lf 32439284441139))) (node (node (lf 5033287691) (lf 127007486173319) (lf 134706416484532) (lf 5033287691)) (node (lf 1253401) (lf 123709085573321) (lf 3457359) (lf 1253401)) (node (lf 10994736881380184383498) (lf 1794139) (lf 1245208) (lf 10994736881380184383498)) (node (lf 1499191) (lf 62129454243881) (lf 1499191) (lf 1499191))) (node (node (lf 43433863536651) (lf 58829979639883) (lf 139104597409980) (lf 43433863536651)) (node (lf 12550627467) (lf 1728595) (lf 3342691) (lf 12550627467)) (node (lf 1433647) (lf 68725987057749) (lf 119859250413626) (lf 1433647)) (node (lf 11584834534455804051498) (lf 129207851638955) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 7600842263877932630150) (lf 7315529805) (lf 3383707) (lf 7600842263877932630150)) (node (lf 53328528744465) (lf 6241853525) (lf 3506547) (lf 53328528744465)) (node (lf 11879702701) (lf 9298167940976811344076) (lf 126458467762266) (lf 11879702701)) (node (lf 16980091067) (lf 139104396091565) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1543626759) (lf 14228750536) (lf 1666395641519685682) (lf 1543626759)) (node (lf 47832447000599) (lf 113813011087502) (lf 3440955) (lf 47832447000599)) (node (lf 7046897705) (lf 14430036119) (lf 119856431841296) (lf 7046897705)) (node (lf 837769598330101906) (lf 194621209395299) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403045515) (lf 1646665) (lf 1892567) (lf 10403045515)) (node (lf 972878684850651272) (lf 123709085573265) (lf 3293523) (lf 972878684850651272)) (node (lf 837765199746654346) (lf 12765570287955624935450) (lf 113261375242286) (lf 837765199746654346)) (node (lf 11437260579116744491030) (lf 132506789404841) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 113809185431691) (lf 129207314784459) (lf 210015311609918) (lf 113809185431691)) (node (lf 12684845197) (lf 63227757748243) (lf 3309929) (lf 12684845197)) (node (lf 11142112669538808283150) (lf 139103322218715) (lf 1523770) (lf 11142112669538808283150)) (node (lf 103916399648923) (lf 1062978719843958954) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 44533509529617) (lf 15906480331) (lf 3211535) (lf 44533509529617)) (node (lf 1482921) (lf 14832836821) (lf 3449251) (lf 1482921)) (node (lf 97318524493969) (lf 6376087639) (lf 126458870415456) (lf 97318524493969)) (node (lf 16980091053) (lf 1974385) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 10134610055) (lf 47834057990151) (lf 1099011914909499570) (lf 10134610055)) (node (lf 10268893319) (lf 62128917192783) (lf 3350935) (lf 10268893319)) (node (lf 12416589993) (lf 53332287348809) (lf 131951059927056) (lf 12416589993)) (node (lf 12416622771) (lf 16242262243) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624369291) (lf 14027399367) (lf 2072701) (lf 13624369291)) (node (lf 1269907) (lf 132505178579089) (lf 3391835) (lf 1269907)) (node (lf 7315365933) (lf 120960977617098) (lf 113261912113206) (lf 7315365933)) (node (lf 12416639157) (lf 1925227) (lf 12416639157) (lf 12416639157))) (node (node (lf 13892722831) (lf 129207314768011) (lf 3162371) (lf 13892722831)) (node (lf 120958896783508) (lf 133605361344659) (lf 3506539) (lf 120958896783508)) (node (lf 96768768688294) (lf 16980353243) (lf 126457662455886) (lf 96768768688294)) (node (lf 103366643761306) (lf 62129722712141) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5570224147) (lf 15906611405) (lf 3359023) (lf 5570224147)) (node (lf 30239724216359) (lf 14832803989) (lf 3416479) (lf 30239724216359)) (node (lf 132503030849681) (lf 53332555800657) (lf 138553498501216) (lf 132503030849681)) (node (lf 4228341815) (lf 132507057856721) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 13355901063) (lf 127007486189767) (lf 139104664576181) (lf 13355901063)) (node (lf 14429642899) (lf 62128917192721) (lf 3342661) (lf 14429642899)) (node (lf 1400875) (lf 123709622509721) (lf 113259898847256) (lf 1400875)) (node (lf 12416622741) (lf 1612345848116068390) (lf 12416622741) (lf 12416622741))) (node (node (lf 1171471) (lf 14027399305) (lf 14020102025498287898684) (lf 1171471)) (node (lf 14698111123) (lf 132506252353681) (lf 3490145) (lf 14698111123)) (node (lf 12685025453) (lf 1810525) (lf 128655075131446) (lf 12685025453)) (node (lf 12416524441) (lf 1630361895557480490) (lf 12416524441) (lf 12416524441))) (node (node (lf 11745222791) (lf 5436448843) (lf 3449251) (lf 11745222791)) (node (lf 1261718) (lf 1089990970954113170) (lf 3482023) (lf 1261718)) (node (lf 1450033) (lf 15101305037) (lf 119861129461846) (lf 1450033)) (node (lf 12685107373) (lf 132507057873069) (lf 12685107373) (lf 12685107373))) (node (node (lf 12013723795) (lf 12322848423588720623630) (lf 3506479) (lf 12013723795)) (node (lf 127005338443943) (lf 12617996333166656897046) (lf 3441023) (lf 127005338443943)) (node (lf 16174686377) (lf 106390194929471083827036192) (lf 138553901154406) (lf 16174686377)) (node (lf 12617973936) (lf 132506990739664) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 9799024774) (lf 1679561) (lf 1990771) (lf 9799024774)) (node (lf 14295408787) (lf 114363102478534) (lf 3506487) (lf 14295408787)) (node (lf 1384489) (lf 14430134471) (lf 100065222246416) (lf 1384489)) (node (lf 32439284424723) (lf 63229100089443) (lf 1982578) (lf 32439284424723))) (node (node (lf 5033517067) (lf 963883583378350214) (lf 1990887) (lf 5033517067)) (node (lf 31338296188951) (lf 132505178595529) (lf 3490127) (lf 31338296188951)) (node (lf 96218878664843) (lf 51133398278171) (lf 138548666662936) (lf 96218878664843)) (node (lf 11437260579666835947558) (lf 1621353597059530792) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 43433863536647) (lf 50033081278475) (lf 139104597278908) (lf 43433863536647)) (node (lf 14698111115) (lf 50033618231379) (lf 3408231) (lf 14698111115)) (node (lf 11142112670088899674150) (lf 68725987057741) (lf 123157785346106) (lf 11142112670088899674150)) (node (lf 11584834534455804051482) (lf 129758144512202) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1187857) (lf 7315496973) (lf 3522823) (lf 1187857)) (node (lf 434221) (lf 7852466261) (lf 3539315) (lf 434221)) (node (lf 97318524526737) (lf 6510338139) (lf 131956025983066) (lf 97318524526737)) (node (lf 1548469) (lf 1080994218401956012) (lf 1548469) (lf 1548469)))) (node (node (node (lf 2617368583) (lf 1630279) (lf 1666395090623021106) (lf 2617368583)) (node (lf 47832446984211) (lf 1712209) (lf 3473723) (lf 47832446984211)) (node (lf 11879653543) (lf 972895731106496662) (lf 123154966773776) (lf 11879653543)) (node (lf 1089973376620331187) (lf 133606435250403) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 11476787339) (lf 5436416071) (lf 1892535) (lf 11476787339)) (node (lf 1269787) (lf 132505178595473) (lf 3424599) (lf 1269787)) (node (lf 1053937981860438154) (lf 12765570287405265141786) (lf 123156980039726) (lf 1053937981860438154)) (node (lf 101717107957911) (lf 131957033582760) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 9731956871) (lf 129207314800843) (lf 8658067569) (lf 9731956871)) (node (lf 14832607381) (lf 12470512453668838203410) (lf 3391851) (lf 14832607381)) (node (lf 97318524510351) (lf 15101305051) (lf 117661569302606) (lf 97318524510351)) (node (lf 846779546229620890) (lf 129207784521898) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 82209907429036952849072140) (lf 14832771277) (lf 3490065) (lf 82209907429036952849072140)) (node (lf 1482925) (lf 16443449557) (lf 3187075) (lf 1482925)) (node (lf 132503030849705) (lf 6376087631) (lf 128657893703776) (lf 132503030849705)) (node (lf 2072765) (lf 13577380161132188991568) (lf 2072765) (lf 2072765)))) (node (node (node (lf 11208351879) (lf 56630687883271) (lf 2007157) (lf 11208351879)) (node (lf 12282175639) (lf 53331750412305) (lf 3547567) (lf 12282175639)) (node (lf 11879653513) (lf 53332287348761) (lf 1179664) (lf 11879653513)) (node (lf 12685058227) (lf 1892455) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624500363) (lf 14564270279) (lf 68727329235005) (lf 13624500363)) (node (lf 1269899) (lf 132506252353737) (lf 3490139) (lf 1269899)) (node (lf 11879686315) (lf 120960977617050) (lf 119858981978166) (lf 11879686315)) (node (lf 12416639145) (lf 59930565173323) (lf 12416639145) (lf 12416639145))) (node (node (lf 113811198713999) (lf 981897982156300426) (lf 3195139) (lf 113811198713999)) (node (lf 120958896783500) (lf 981902380739747986) (lf 3539307) (lf 120958896783500)) (node (lf 96768768688270) (lf 139103322218709) (lf 131955220676686) (lf 96768768688270)) (node (lf 102816283967642) (lf 13429734148749316948012) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10134659219) (lf 14832738445) (lf 3408175) (lf 10134659219)) (node (lf 30239724199943) (lf 1761367) (lf 3359103) (lf 30239724199943)) (node (lf 11879686289) (lf 106390194929471084095537232) (lf 128658296356966) (lf 11879686289)) (node (lf 4228341807) (lf 132507057856689) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 13356032135) (lf 113812943986823) (lf 139104664330421) (lf 13356032135)) (node (lf 12282159239) (lf 123709085573325) (lf 3162439) (lf 12282159239)) (node (lf 32438747504683) (lf 123709622493337) (lf 119856968712216) (lf 32438747504683)) (node (lf 16443187381) (lf 1612345298024710182) (lf 16443187381) (lf 16443187381))) (node (node (lf 25839664226315) (lf 15638143177) (lf 139104664527069) (lf 25839664226315)) (node (lf 14698111115) (lf 8265082710607389065360) (lf 3514795) (lf 14698111115)) (node (lf 15906250925) (lf 53332555817045) (lf 1490998) (lf 15906250925)) (node (lf 833265998702641304) (lf 130307900334283) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 13892706439) (lf 6241755211) (lf 3482023) (lf 13892706439)) (node (lf 1261710) (lf 1744981) (lf 3391859) (lf 1261710)) (node (lf 26941189365777) (lf 16980386013) (lf 1753174) (lf 26941189365777)) (node (lf 1548475) (lf 139104127639757) (lf 1548475) (lf 1548475))) (node (node (lf 14161207443) (lf 12322848423588720590862) (lf 3522863) (lf 14161207443)) (node (lf 127004935774343) (lf 12617996333166656798742) (lf 3473791) (lf 127004935774343)) (node (lf 16174686353) (lf 15101296856) (lf 131957099724906) (lf 16174686353)) (node (lf 1540280) (lf 132506990739632) (lf 1540280) (lf 1540280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14be28781630a5d 0xa222c5c2390419 0x11e22c6c28d046a 0x13e423a458f89da) (w 0x119427b844c88eb 0x164627c84ba88cb 0x113425d84f909ed 0x132a2cac37d0b27)) (q (w 0x93c19a44cb88be 0x1666134858a8b2f 0x13e627b84f909b5 0xaa615182a90419) (w 0x51a237c4bf08dd 0x11d426d459b81f2 0x1406280844c88eb 0xcda2cec09501c1))) (q (q (w 0x48c0a4459f8186 0x168e0ca818c8b43 0x16622d2c3d907f9 0xcdc1bf838105d2) (w 0xf641e345a78672 0x16ae0dd80f08b53 0x80a2d6c3210705 0xaac1c145af82e6)) (q (w 0x16ce04c80dc8b63 0x37a2dac09901c1 0x16400345b780c6 0x12fc25e45b98a52) (w 0x129626e84a4897b 0xe0a2ddc17d0405 0x12fc25345bd856e 0x120a2dfc47d094f)))) (q (q (q (w 0x2fc003445d88ba 0x122a05ec0bd0b83 0x2dc00345c389ea 0xa9410645c5816a) (w 0xe0c1ad83570b8f 0x88414345c986fe 0x171e1a585c68443 0xe0227ec4fd0899)) (q (w 0xc7c106835b053e 0x8322e5c5c90642 0x8022e6c35b06ae 0x7b422485cf827e) (w 0x174e0de85aa8ba3 0x15761b783710ab9 0x83222fc45f08f5 0x118424345d5853e))) (q (q (w 0x121e27684ae88c3 0x113423d84dd09fd 0x2a2257c14b08f7 0x11fa054c1b9012e) (w 0x121c251447f88c6 0x49e09381568947 0x7b42ebc1650401 0x176e1a9820c8bb3)) (q (w 0x3c22eec05b01bd 0x59429545df82ca 0x14ae29985d303f2 0x3c22f0c4990409) (w 0x16406f45e3837a 0x179e04980dc8bcb 0x7422efc16b0bbd 0x17a60ee81fd026e))))) (q (q (q (q (w 0x14b22f5c1e103a5 0x372296c05b00b2 0x13d425a45ed8186 0x11462288572896b) (w 0x120a2f7c4530ae5 0x9ac1c044838b1e 0x163e031829f0512 0x3722f8c1790401)) (q (w 0x7fc04b80a90196 0x94419a40978372 0xffc11d83b08153 0x17bc2c240cb8802) (w 0x8e411f84028bdf 0x17d613883ea8be7 0x67c0df81150401 0x17e6112828a8bef))) (q (q (w 0x6fa2fdc3690ae5 0x37a2fec0eb01de 0x13b427045ff8176 0x96a301c48d0c03) (w 0x9c41f4460584d2 0x46c303c40307fe 0xcec13582588c13 0x17c003460b866e)) (q (w 0x14dc07c85648c1b 0x183e05a80dc8a6f 0x2740034611813a 0x170230ac0a10c27) (w 0x38406f807b0142 0x17b604e85ec8b83 0x170402d805f000e 0xdac2ac855f0ad2)))) (q (q (q (w 0x17062fd857306ce 0x120e0a68483034d 0x11c422ac4ef08a9 0x137a2fdc0e90002) (w 0x27406e461789ea 0x186e04580dc8c33 0x18762af842d0af5 0x37230fc1230299)) (q (w 0x5406e46218136 0x161c214855e8c47 0x189e11a822a8c4b 0x28c1468289085e) (w 0x18a6001800504a2 0x26e04f809b000d 0x38a315c5c3098d 0x7414546298c52))) (q (q (w 0x18a606386288c5b 0x189e14686270511 0x11da317c1370261 0x122e245863189ea) (w 0x18be0ad862f02b1 0x18ce2a681230a61 0x83231ac1d903fd 0x118c2494637854e)) (q (w 0x124e05080e088c7 0x1fc06e4639800e 0x38e04580e28c77 0x38231ec0f9073d) (w 0x1906003863f80be 0x190e0198035079d 0xa32322c0b5000d 0x8ec15f4647849e)))))) (q (q (q (q (q (w 0xf3a324c3ff0802 0xf22325c02f0062 0x764223464d87b2 0xf64221464f882e) (w 0xcc01780de8ca3 0x10ac21783928ca7 0x176e1a885da8cab 0x137a32bc2ef0849)) (q (w 0x176c05444df8c62 0x94414683070436 0x86e26e84d28153 0xc1e22481a30885) (w 0x134e09c813d02ad 0x56a26ec10f02ad 0x109232cc62f0066 0x196e22484430346))) (q (q (w 0xeea32ec189038d 0x13d4267465f8246 0x382330c48109eb 0xfe41f346638036) (w 0x138427684d08ccb 0x13861d583fc89a3 0x133a23ac4750291 0x16c30644cf8c62)) (q (w 0x32606481d68c1b 0x12aa0ebc2f30891 0xd242e344ab89de 0x18c61bf83830b8f) (w 0xfc22cec05f0b39 0x13b4264466787a6 0x13b61a5820c8993 0xec2334c2ed0419)))) (q (q (q (w 0x19ae1fe84010232 0x19b618c831b0419 0x13b2337c2370419 0x4ac0ad44ed8692) (w 0x175615285d48ce3 0x173a339c0bb01b9 0xa322e7c5f50286 0x66c10045f580c6)) (q (w 0x115424c46758406 0x7fa22ac2050002 0x12662d1818d032e 0x17ee0c281870bf5) (w 0x19de2ac836f0ad1 0xdfa33cc0b701bd 0x4540df467b85d6 0x83233ec20103fe))) (q (q (w 0x12c06f467f856e 0xe0c137837e8d03 0x81c10583230d07 0x15441b6854e8d0b) (w 0xd642ea454f8aba 0x3822aec38306fe 0x4f40ff468780f6 0xd3c2d346898406)) (q (w 0xe0411c837e8d17 0x1a3e17784428d1b 0x89a2d3c0bb0b4d 0x93c1434691846e) (w 0x1a5615983808d27 0x13ea34bc59306f1 0x10b41c94699896a 0x91c22a469b8852))))) (q (q (q (q (w 0xd412c469d8486 0xfa234fc337066a 0x5f41ff46a184ea 0xb2c16384548d47) (w 0xb2e18f820c858f 0xac433f46a58642 0xff409f86a08cff 0x13740ad46a78806)) (q (w 0x1aa61ef83c689bb 0x36a355c05501c1 0x118425840db8096 0x7fa356c1a908c3) (w 0x13ec22646af83de 0x1ac60ef81fe89f7 0xdda24ec49d0409 0x12c227bc4f70b22))) (q (q (w 0x118c28144b1897e 0x1ace22681cb0b23 0x80a35ac03101bd 0x122235bc15d0366) (w 0x6a42818489892e 0x17341bf46b9889a 0xa2400c82868d77 0x1af60be82008033)) (q (w 0x80a35fc1d90401 0x5f420186c18236 0x1b1602f828c8d87 0x8aa363c0b903a9) (w 0x113200cc2870032 0xba433d44f989f2 0x1b260ef81d48cf7 0x8342ea824b0031)))) (q (q (q (w 0x1b2e05c80de8497 0x812366c28f0701 0x13dc22642058936 0x13de0f784488937) (w 0x113225bc4bf096d 0x7ac10044bf8b22 0x1b3e1a884428b23 0xf241e3803704ad)) (q (w 0x1b4e04080dc8da3 0x110a25fc4bf038d 0x13fc22646d586ae 0x113434c832a89ff) (w 0xe0417683828657 0xd261a485968d33 0x1a8c360c17d0d81 0x1b66109827a8daf))) (q (q (w 0x1b6e06e802d01c1 0x14aa338c0590ce1 0x16c314452b8372 0x116622c80008c53) (w 0x222dc45b0001 0x119c009400188ae 0x3a623880e88027 0x4a226c5030899)) (q (w 0x13bc2604013892e 0x119e277849e88af 0x11a2000c4f10001 0x12e4256446989d6) (w 0x116625c845888e3 0x116a102c4b90409 0x9c4332445b892a 0x125e1078286892b))))))) (q (q (q (q (q (q (w 0x128224fc2450db1 0x6bc2d144a1896a 0x4be019812e835f 0x832256c4f907e1) (w 0x7bc22344b986b2 0xc412d44c18836 0xfa2275c28b050e 0xfa61fe8403027e)) (q (w 0x111c277c14307cd 0x84422a44f18daa 0x6840444455842a 0x37406980d700ee) (w 0x6861ae869480ef 0x6ec27cc17901e1 0x140e0ff8201037a 0xcd2256c3d30959))) (q (q (w 0x57435f466584d2 0x1b5604583008d7f 0xfaa36cc1b303fd 0x1b761e7813b8276) (w 0x6cc0fe46df878e 0x1332371c15d0dc3 0xf6436844cd840a 0xf5c10284d88dcb)) (q (w 0x38226cc13507af 0x2bc30d46e7809e 0x5e40ee82008c37 0xfbe1e983ee8dd3) (w 0x112236fc24f0dbd 0x45c0c041a38346 0x6e40ff8203027a 0x9ac1e34097812e)))) (q (q (q (w 0x1bb614a849a8dd7 0x1bbe1b083630419 0x196c347c2ed0d1d 0x1bc60bf82008cb7) (w 0x1bce200823b07fd 0x18d237ac38f078d 0x97c13d46358366 0x3422d425f84c6)) (q (w 0x3613f827b004a 0xbec17f8075059d 0x2fc12a833880eb 0x1bde0f380f0859f) (w 0xe2237cc1b30d5d 0x5fc10146fb8986 0x1ad635a83388dfb 0x1bfe11c823f0b49))) (q (q (w 0x1c0619c808305b1 0x1012381c67f0701 0x33c056470587a2 0xc641bf40cf83fe) (w 0xeac1f447078e06 0x1bfc2de43e9840e 0x1c2e12c83388e13 0x1a7c16c80050106)) (q (w 0x37416286d48e1b 0x9d409d46d5866e 0xdea09dc3c7079e 0x13341d345938b26) (w 0xbb4137858a874f 0x1c3e1ed83fc8b17 0x1aa2380c7010669 0x2040c8424d849a))))) (q (q (q (q (w 0xe020c8c1d103aa 0x11222ccc7010b32 0x3c2354c3e103e6 0x1c3a0f8c1f103e6) (w 0x7cc222470f8cfe 0xa541f741f387c2 0x1c461f2844487df 0x3a2389c2350705)) (q (w 0x90424b40e988ae 0x1c5602a80de892f 0x2ec38a4717815e 0xa1c11b80188e33) (w 0x165e17485968033 0x82c380c2490e01 0xbec00882188e37 0xbb42cb401185fa))) (q (q (w 0x81427484188433 0x13a613586688833 0x64e0c982e70831 0x10e2173c2530511) (w 0x18da0c9c43d0326 0x1a3c10645978542 0x37a31bc3d90dfe 0x65c0c64669806a)) (q (w 0x1a3e0a18200831b 0x140a38ec3ad0d45 0xb4c19b450383de 0xb5616a859e85a7) (w 0x40a272c4b109c9 0x9c4277410f821e 0xf9a221c4470886 0xb2417e44ef8416)))) (q (q (q (w 0x1c7e16482fa8b3f 0x13aa390c23709d5 0x1bfe10382370dfe 0xdfa391c34d0701) (w 0x1074223472586be 0x1ca620e84448e4f 0x722395c4a709a9 0x9d41fe472d88c6)) (q (w 0xba434f472f841a 0x1cce0cf81fe8e63 0xffa39ac13f0889 0x1112347c1790d1e) (w 0x4ac1e54737833e 0x1cee01686448e73 0x56239ec0b901b9 0xa8c12d473f82e2))) (q (q (w 0xd7425c42a3851a 0x5c0a8810e8973 0x5460b98154821f 0xb5a3a0c05302b1) (w 0x4140ad474385d2 0x20c19a44dd89ba 0xba419b47458672 0x1054219474785da)) (q (w 0x9b412b47498722 0xe023a5c3cf0792 0x6f4101474d855a 0x1bda3a8c17b0e9f) (w 0x6ec0ff475383d6 0x16423abc1e70eab 0x9ac337475982ee 0x7fa337c2890516)))))) (q (q (q (q (q (w 0xc34051475b83ce 0xe3c36e430d803a 0x3f40aa438f8dea 0x3540a0803a8dbb) (w 0xf441dc414181a6 0x1f400a80068deb 0x3ac0b480ca8ebb 0x1d7e23f814882d3)) (q (w 0x11d6333812308e9 0x37a3b0c269057d 0x18141454763818e 0x122c0e245f58bea) (w 0x180e301840c8917 0x1032302c1630a11 0x9bc16147658312 0x103630b840c8587))) (q (q (w 0x69a3b3c47f028d 0x13d426347698312 0x122e245814c898f 0x1dae00180050145) (w 0x15b23b6c2eb05b1 0x17c2fc476f81f2 0xe0c34c866e8ee3 0x154156874d0ee7)) (q (w 0x1d361b68568855b 0xf3a3bac05b0cf1 0xfca136c3c904da 0x1dbc29c47778532) (w 0x11ce22c84728edf 0x1de60aa81390261 0x1dee04a805d01c1 0x1d4a2f3c0c30bcd)))) (q (q (q (w 0x14a23bec201037a 0x7d40fb85d302ca 0x4dc36345d38372 0x7ec2e9852b01e2) (w 0x7ee0de81bb0efa 0xb6a049c0930c1d 0x1092295c33105d6 0x174e224844505e6)) (q (w 0x552307c19b03a1 0xb5a363c1150222 0x75c212477d85d6 0x183e0ca860e83af) (w 0x54e08a811102a5 0x155a0ebc1d70845 0x100a211c297053a 0x1cec06e477f8cfe))) (q (q (w 0x37c05085c48e77 0xf641ff478181c2 0x16e404e873a8f07 0x7dc294878100ba) (w 0x41204ec1f50862 0x55c0aa805d0222 0x27604e854c8a53 0x4c22dcc65901bd)) (q (w 0x54e06f81530066 0x752060c0c10c31 0x31606280df005e 0x75604e80a10e79) (w 0x75400381df0189 0x73a04ec09d0182 0x1d740e940c1832a 0x1dac05c81cf81be))))) (q (q (q (q (w 0x3740ef81fb013a 0x3140e7409d8172 0x27604e86b0818b 0x73e1238243058d) (w 0xea0eac27507cd 0x7ee06880d504ee 0x90e0ed860f03fd 0x91e002863b0c15)) (q (w 0x111a13bc14f0401 0x67c0eac44503aa 0x10a4198877c858f 0x4040ac4331882a) (w 0xacc15c820c87cf 0x5400d81588567 0x2fe05f83388c33 0xdea31dc20b057d))) (q (q (w 0xbc098473b852a 0x3ac363873d82b2 0x7f23aec1150222 0x19fc1f4478183c2) (w 0x68c32843e98412 0x1bbc22441a387b2 0x1e161ec84448ddf 0xeca15dc2bb0419)) (q (w 0x48c1dc4787847e 0x1e2e2df814a8f13 0x1912228c4510b11 0x374070802d00ba) (w 0x16e23c6c1f70a62 0x6c404d867100b2 0x7dc298853f0f1a 0x7fa04dc1f50382)))) (q (q (q (w 0x8ec1d941b18ea6 0x7de0a180ca83eb 0x188211dc1b50eb5 0xc5c2b943b3816a) (w 0x6dc10145b98a4a 0x82410582c08c43 0x1e3e2dc855e8f1b 0x5522c1c2450b05)) (q (w 0x8f40114791805e 0x8f63c881588047 0x1e4610386a50b79 0xb242cf84e5081d) (w 0x464089815889cb 0x1e5610883a68f27 0x3c23cbc17d09f1 0xc642ea479982f6))) (q (q (w 0x19b41c1479b8702 0x125609f84948f3b 0x1b3a295c0830a55 0x113c33346cf8836) (w 0x167e1b6859e8ccf 0x127a3cfc0950dcd 0x8e437f436f86de 0x1bfe229873a893f)) (q (w 0x19ba1f7c45307dd 0x30c123466f85da 0x1cee1098794848f 0x1c7a376c4530dd9) (w 0xdac37f471f86da 0x1e562c5866e8dff 0x11d21b5c36b0dd9 0x10c13f4475889e)))))))) (q (q (q (q (q (q (q (w 0x1bb61b48213052e 0x79c04280b503f5 0x1cdc0ff4085800a 0x7ee19e8336816b) (w 0x7f239bc3870735 0x2a431447a18bfa 0xe0c3ca83808153 0x1e560da80f08c53)) (q (w 0x84c1ce47a3836e 0x8040f587a28f4b 0x16433c47a38406 0x1ea60f580f08f4f) (w 0xf241e380370259 0x1ce0668072806f 0x33628782990aa5 0x1eae1e4826d07d5))) (q (q (w 0x1e5608a81650f29 0x1eb600182530c4d 0x7fa3d7c0590ec5 0x9141de47b183d2) (w 0x4be09781d28f67 0x1c420e9c3930da1 0x19b2388c3e503ae 0x3bc16347b586ba)) (q (w 0x174c2778424858f 0x4fc2e944ef83aa 0x4fc1e444ef89de 0xb140fd45d38f56) (w 0x1b760b586dc83f7 0x80c1bf8117019d 0x45e0c481a8819f 0x1ede04d809d0a35)))) (q (q (q (w 0x72a3dcc34f0b81 0xcd405782c50c06 0x14d20e5c09b0672 0x102a29ac55501f2) (w 0x6241c3878909a2 0x102c26f814689a3 0x26c0fc853289bf 0x1e2433081a68c07)) (q (w 0x6240fc838701f2 0x98417184cc8cc3 0x102c118810b0752 0xe6c1cf83bd081e) (w 0xe1c0918661028e 0x121410d84cb08be 0x6240d384810c2e 0x17c20a3c1f901f2))) (q (q (w 0xac01d426183da 0x1da2015c0d901aa 0x16fc13e40d58136 0x1d9c22642e38292) (w 0x14fc07c857a8753 0x26c22784fe8997 0x12fe04d84be899b 0x1d922dfc1870359)) (q (w 0x165c2d245f18592 0x3e42bb44218842 0x52c2d0853d0b4b 0x1d960b882008a7b) (w 0x8023b3c2ef0645 0x84c13f417782ee 0x17c10f828a8ed3 0xa64256421f8baa))))) (q (q (q (q (w 0x31406e4789889e 0x14602885f8818b 0xdea3ddc21b0771 0x2dc34047bd8686) (w 0x31605c80c48d03 0x1eec26647bf83be 0xaf420044cd87a6 0x1cb6396844c8f77)) (q (w 0x1f061bf83590565 0x1f0e0d086a50706 0x80410181eb0bc5 0xd2c38047c58eae) (w 0xa743de434b8416 0xa7c3524701889e 0x1f1e37985da8f7b 0x197206cc2f101b1))) (q (q (w 0xc7c159465d8136 0xa22159c37f0702 0x111a161c58d0586 0x1d543c7458d86be) (w 0x17cc13a820c8f93 0x3d42fd45f38802 0x1f2e08f812101ee 0x38e0d6803d01c5)) (q (w 0x1ade0a586b70355 0x10023e6c41b088d 0xaf41c047cf87b2 0x17ce17685f28fa3) (w 0x20e20a80830661 0x71215ac2b50575 0xe1c26642bb8246 0x133604d84648663)))) (q (q (q (w 0x3c232fc2450cbd 0x1d4a3e9c75302ee 0x1f560ff820302f6 0x5de07881f102ed) (w 0x1f5e2c483430ad1 0x18f21f3c06107cd 0x1840ad47d98426 0x142c14a85148fb7)) (q (w 0xa742c244238846 0x55a3eec37b053b 0x3e4257416782ce 0x4be09781d0895f) (w 0x143628c83430a19 0x1e2e07c878b0ed1 0x11aa092c4730249 0x99426c446988d2))) (q (q (w 0xcb2132c4390876 0x13ec2c984b504ba 0x664078425d8682 0x10e631985808333) (w 0x1e9221dc189097d 0x2dc06d446b81f2 0x624164840e81b7 0xffc0a1860688e7)) (q (w 0x2c4059845889b3 0x1f7e09b80f08f4b 0x5f407847e18232 0x1f960f687108fc7) (w 0x3c2376c6ed0a11 0x5f40f847e783d2 0x3bc0f481d48fd3 0x16460bc85908fd7)))))) (q (q (q (q (q (w 0x1fb62a581230afd 0x6023aac1e90ea9 0x122a3f7c0ed01de 0x18142a5448b8246) (w 0x155c0b1850a8a97 0x27430185308a17 0x18160bc81fc8c07 0x15e23f8c3d90e39)) (q (w 0xa5c28b47f38426 0x1ec23fac37b0ab2 0xd0c2c447b1836a 0x15823fac7f50fef) (w 0x16ea2b0c527062e 0xc5c29045bb836e 0x147c1a185268ff3 0x126c286c50d01ca))) (q (q (w 0x126e1b9878f0846 0x34406b82f50111 0x35e07787e48113 0x16523f2c3d9006d) (w 0x95c1e647fb852a 0x1fd63fa8568879b 0x160421c83310b09 0x15342c485870af6)) (q (w 0x18160f686048663 0x7ca0eac73503a9 0x75e0f683e103ae 0x3ac0be83ad0c0d) (w 0x4fe09f818083db 0x80c0f9c1eb0fc5 0x16521f0c75b03fe 0x150a24dc4230936)))) (q (q (q (w 0x4b22a1c51b062e 0x514198412d8ca6 0x1cd604d854c8ca7 0x195409687ab0ca5) (w 0x5140ff81eb085e 0x1d8a1f0c42b07c2 0x27c373404b8096 0x195634080068ca7)) (q (w 0x37c01487a90111 0x1d8e1d98007016e 0x6dc0da859101e1 0x126a3ffc3e10ffb) (w 0x27c31f80dd0176 0x1ffc2a6809b0ec6 0x6d41b984310f1e 0x27e1f081b70372))) (q (q (w 0x6dc04f86530ec5 0x27e1f081b50372 0x7220dcc09b038d 0x26c0e241c78136) (w 0x72604d85a0838b 0xb1a1b8c3710ed1 0x3bc0eb42c78336 0x216077808483af)) (q (w 0x1c02067c1bd019d 0xd5c278436786ce 0xf86077871086e7 0x2a223ac09b08e9) (w 0x7e425740a980b6 0x12be04d86b28937 0x1cb2278c09b0a79 0xda43ee453d8136))))) (q (q (q (q (w 0x54e075815286d3 0x45a10fc209043d 0x26c15d41178136 0xdce20d83728577) (w 0x12b21b6c36d09c9 0x7e43c5441b889e 0x139614b827c895b 0x1c2a2d0c2090c75)) (q (w 0x182c16c82eb0416 0x27e3df809e85b3 0x27a277c7ef09dd 0x39428d460b8d5e) (w 0x13bc10045098a12 0x6dc0da817703de 0x5de04f81450c16 0x8040c086530ca9))) (q (q (w 0x182c0db81ef0766 0x27c0a2817703ae 0x80c0f487e282ef 0x3c21d9c1ff0c0a) (w 0x6dc0da84ef84c2 0x27c0bb83b38766 0x5de0bd8620813f 0x144a04fc42b013d)) (q (w 0x5ee09187ed02c6 0xc8a289c09f0ae5 0xb04302c3830d32 0xdc198460b8d0a) (w 0x7fc101813d07d6 0x1efc28980970d0a 0xcc204bc1450726 0xf22198c1450f7e)))) (q (q (q (w 0x8040c0813f026e 0x5141c983310ea6 0x25e2178097036e 0x25c0ff81770ea5) (w 0x4fc0da87d2827f 0x13e204bc09702ee 0x16ec0ff8201036a 0x16ec078413f812e)) (q (w 0x4fc3ad8203027a 0x1ff404b413f812e 0x3641bf4097827e 0x76c07840d986b2) (w 0x1a941c1413f83ba 0xdfc18f870282ef 0x7763578096836b 0xc7e1bf8657088d))) (q (q (w 0x109407881d703a9 0x8042b9831f06ae 0x1ec404f81dd036e 0xecc04b81ef012e) (w 0x1c843024097812e 0xa641b8409f8706 0x27e342809e836f 0x1eaa0eac29908e9)) (q (w 0x10ac04b41dd8286 0x5ac3ca81b0812f 0x2b204bc0970a62 0x1e8a011c3830046) (w 0x19d40784097812e 0x6c60f585d6815b 0xcc6100823d0ef1 0x14421abc52f0ae1))))))) (q (q (q (q (q (q (w 0x25a1d9c57902c6 0x58c0ea40978862 0x76408e81c483ab 0x10be39e8154884b) (w 0x1c92218c16b0405 0x7bc18f44758622 0x1254224431f86be 0xd7c0f783810402)) (q (w 0x2fe12880be89f3 0xf82026c04d0f59 0xf863f2864d0272 0x1f920b4c3dd02d1) (w 0x1f1a289c64d0272 0xb4313452f8882 0x31c2ee4035806a 0x177c09380f08baf))) (q (q (w 0xb4e06182d2824f 0xb9a310c3810b81 0xd3c31042e780b6 0x31c35a46278b82) (w 0x19b4138865a8c77 0x194e332869e84e3 0x195604581b3022d 0xaac14f83730ba9)) (q (w 0x75602181d486e7 0x188232bc0a10dcd 0x1702310c5c10f6a 0xe02310c6210706) (w 0x284187465b8972 0x18842af42238446 0x1702310c6270e9a 0x12e41bf462786fe)))) (q (q (q (w 0x1704152829f0cda 0x1d342af86770c42 0xc0e18186528ccb 0x189a329c7b90cc9) (w 0x199431086530606 0x18ec13482588607 0x96633286210672 0x171e31085c70b81)) (q (w 0x170414f866d0c4d 0x199418185c70c42 0x199405d82588607 0x2ec3a342598ca6) (w 0xc0c33286270646 0x170412c82a50ca6 0xb2c31343038c42 0x964152829f0ca6))) (q (q (w 0x96618185c10c42 0xadc2e7869b0da1 0x170412c854f0972 0x17041a7862104de) (w 0x19dc2d385c08597 0x192c06f42cb8596 0x12e22a7c6430607 0xb441a445c7856e)) (q (w 0x1d34127838f0496 0xa7c12c84290abe 0x170416582a50556 0x184c070424b8c42) (w 0x4ec111828304a6 0x9641bf85d505d6 0x19b431085c10556 0x1a6c2e08621053e))))) (q (q (q (q (w 0x4ee3a6855f0596 0x1c02f82250c8d 0xe4c27680bf0e8a 0x92c09d824f0dbe) (w 0xa94155829f04b2 0x2fe31085c10596 0x169a09dc0a10c7d 0x19942e080bf069a)) (q (w 0x88e2278584817f 0xd92125c5bd0971 0x53212cc2070412 0xa0e05f80f908f6) (w 0x9be13782750cd5 0x4b203ec07d035d 0x2fc26641af8272 0xa7e1e9865e84eb))) (q (q (w 0xb2e2a882950acd 0x3c4168c1bd0861 0xd963ab81b10693 0x1bca15cc2b90705) (w 0x5e4202438f87b2 0x10c618d85cc87a7 0x16221e9c3e507a5 0x3e428342238446)) (q (w 0x2e42d9444f8a22 0x13360b9820088f7 0x9fc12282950afd 0x25a283c0bf0502) (w 0x2fc1954097817e 0xbee05f82fa8657 0xde21bec0bf06f9 0x2fc1964379817e)))) (q (q (q (w 0xca605f8328865b 0xdda1bdc0bf06f5 0x2fc17f4377817e 0xc0605f830085ff) (w 0xcba17ec0bf05f9 0x2fc13e432f817e 0x9fe05f827e84fb 0xa0213dc0bf04f5)) (q (w 0x2fc34b4281817e 0x159e05f86b88aa3 0x1132232c0bf08c9 0x2fc27e444d817e) (w 0x13ee05f84fa89fb 0x13fa280c0bf0a01 0x2fc00644ff817e 0x12be05f84ae801b))) (q (q (w 0x97a03ac0bf00e9 0x2fc36a425f817e 0x4605f80108aff 0x164a2cac0bf0b29) (w 0x2fc1714593817e 0x12fe05f84be85c7 0x106a2d3c0bf0f11 0x2fc1d4441b817e)) (q (w 0x126e05f849a8753 0x972256c0bf0959 0x2fc29e425d817e 0x10ee05f843a8a7b) (w 0x1fd2272c0bf09c9 0x2fc3fd45c1817e 0x184e25882fe817f 0x188622586ad05f9)))))) (q (q (q (q (q (w 0x3ac08a86a10809 0x5e00b8104880b 0x189e122812305c5 0xf2a31dc5f30705) (w 0x9f40a48241023a 0x2ac04a80228c87 0x2ae0f280c48047 0x8a2062c123095d)) (q (w 0x1a4a0f2c30f085a 0x9f2114c239046e 0xcaa11cc32f0942 0x66c223432b8592) (w 0x6463078190865f 0x112c07c818909bd 0x4d409981c68943 0x4d60c486208267))) (q (q (w 0x14c20e3c5bd0d75 0x6cc0e081470eba 0x152424d85328383 0x176c16944df89e2) (w 0xf6437742d3841a 0xf1c13486d089e3 0x59e09481668b7b 0xcea206c40d09f5)) (q (w 0x188c365424f849e 0x12e40da460f8172 0xeb420146218f22 0x194e10d84fe8c97) (w 0x5e0ab801702a9 0xae20e8c1db03a1 0x76e15985cd0642 0x80a159c1010fb5)))) (q (q (q (w 0x197e0b980170d8e 0xa2a332c4a70a01 0xe02087c3a1021e 0x13b439846778be6) (w 0x13b41bf4693841a 0x27429946938d26 0x9ac14345338136 0x5340bd854a84d7)) (q (w 0xc5424e417b8296 0x19941b742878626 0x127608a87de86df 0xe822a5c20103fe) (w 0x7d234bc427072a 0xfee1d083fb0f26 0x184e10986130a01 0x5041c0827301a5))) (q (q (w 0x124e02e84928283 0x1ab61b8803d0bfd 0x25a359c2b709d9 0x194c1de46b58896) (w 0x50c22086a0877b 0xf940bc80ca8287 0x109c07584510bde 0x11060c484ae8197)) (q (w 0x118617f8461022d 0x17ca257c11d05c5 0xa5420d45f38b16 0x15440fd82fc8837) (w 0x15c20fdc4fd090e 0x9fa066c423019a 0x5c410146538532 0xc5c04682fe8d73))))) (q (q (q (q (w 0x2760d2809c85ff 0x69603186870b6d 0x14ca04ec09d0e69 0xd204ec09d0d6a) (w 0x9a414540358006 0x8ec18f4269851a 0x25c2f782230856 0x8ee11d80f0812f)) (q (w 0x1c8c1c0849f0b99 0x1c6a215c2ab0b92 0x9c42cc435386a6 0x9c61bf872305de) (w 0x1a177c5970805 0x82c387449f8096 0x16660fc859a8a67 0x9ba245c09b0915))) (q (q (w 0x46c202426f840e 0x166e04d8626880b 0xa0a0f2c09903c9 0x114c05f41f983f2) (w 0xa0e2fe85e8817f 0x114e1dd84cf0299 0xac417486370d3d 0x1c9a2e4c7230e06)) (q (w 0x134c10045cd83d2 0x16ec11d44d382ca 0xa4044423b8b22 0x25e11d80968113) (w 0x6da11dc0430a29 0xd0c28f41b78cca 0xdf41bd83170ac2 0xfac36842f785ee)))) (q (q (q (w 0x10043f083fc8ac3 0x9b613683db0b7a 0x15aa00bc129002d 0x9b437241298b06) (w 0x15ae05f858484db 0x111a2c1c72b04f9 0x16222ddc58903e2 0x84c17d45bd883a)) (q (w 0xce43b6833a85f7 0x17a63f985568673 0xbb6176858b0e5d 0xbf429d808d0a41) (w 0x19b43e0453b85f6 0x14fa0d0c1a10f3a 0x58c256458b812e 0xc2fa44ad8086))) (q (q (w 0x189e122827c8beb 0x192a332c1230a79 0x193c2f8464b82fa 0x17c630b85c30cba) (w 0x193e04b81ef0cf9 0x7d63c381f50705 0x15ca197c19f065d 0x7e22b5c5590ad6)) (q (w 0x16fa022c121008a 0xd843e645bf811e 0x137400f85f486c3 0x166200fc06302b6) (w 0x8a410645f58246 0x1a6c1e742198432 0xf6437586e48453 0x12fc3e5853c879f))))))))) (q (q (q (q (q (q (q (q (w 0xe62348038897f 0x11a605d86230bfd 0xebc1d8823f0b61 0x188e00a862c875f) (w 0x93a316c2530e71 0xf22127c07f00f6 0x1ef41bf41dd83ba 0xb2409a46878702)) (q (w 0x1a7e3fc856c826b 0x1ad638386b30f39 0x1aee080805d02b5 0x159a363c19d01a1) (w 0x52c3e584bf0c6a 0x1b46226847f0292 0x7640d984bf0355 0x1b440ae82010406))) (q (q (w 0x6d225fc44d0912 0x1a2a368c79109da 0x93c06e468b8176 0x2ec2d9424f8186) (w 0x78c1f284488dab 0x19de33b85b083c7 0xfea31dc63b0701 0xacc2fc828d078a)) (q (w 0x1841f382250202 0x406297865080c3 0x13c2159c2ab0c51 0x44c21743e7871e) (w 0x17cc125411381d6 0x22604480de87f7 0x181a297c4290b0d 0x25c0b984d90f42)))) (q (q (q (w 0x73e0e7830089b3 0x17822f9c4270b0d 0x1a1a0c33f0682 0x1a0432b85f98c22) (w 0x36e3b580da8c0f 0x17bc28b83690ae5 0x8043f7867c86d3 0xb242b44629812e)) (q (w 0x1c1a180c3010d03 0x4d2218c1c70862 0xd342e446df811a 0x10e22e4c42b038e) (w 0x5403246e5828a 0x25c06e80df0ed6 0x1b9605586e4802b 0x1ba4078817d0c11))) (q (q (w 0x47437282430446 0x1604091854d0d62 0x7340c881fc8487 0x6540784191812e) (w 0x6560be817903fe 0x25c03e86d30b45 0x6560ca822280fb 0x6540ff80ab00f9)) (q (w 0x112c241407d8402 0xe7426383ba832b 0x88c0f7807c839b 0x1f40cb87a88907) (w 0xfec15e8140898f 0x1404080790d86 0x1f40ef8097031a 0x65c0f98483098e))))) (q (q (q (q (w 0x122a03cc48300fa 0x109c2bd80f901c6 0x2040e2848d08ba 0x6340c7853f0a9a) (w 0x60c04b844b03c2 0x1604228819703b2 0x1e6121807d00f2 0x1d3c33a81f701e1)) (q (w 0x17f4304407d872e 0x1f40cd8097037e 0xaac33b407d8406 0x15ec0f687528103) (w 0x4ba03ec20100fa 0x5f403c8145027e 0xe02071c07d02f2 0x4fe15583af0d4e))) (q (q (w 0xa041c382130c49 0x157a0c6c2450f66 0xe04383828f06e2 0xe0c11f83fc831f) (w 0x63c35984ed0d42 0x1564021818d0ad2 0x11f427a84a7027e 0x5f42bd859908ee)) (q (w 0x162c121845102ba 0x1f40bf851702f2 0x1b342cd413f8b02 0x1b443428692831b) (w 0x12e4383818d0ad2 0x145c0ae82790086 0x15342c0807d02fe 0x114409f83e901c6)))) (q (q (q (w 0x1564155865a80fb 0x114409f83e900fa 0x111a071c4f900fb 0x3c410681e9083e) (w 0x3c209fc3e507c6 0x11242008307027a 0x100c1ca810e827b 0x3c41d5821d0b9a)) (q (w 0x192c09e83e5027e 0xe1c2c3418d812e 0x3c41e885cd0772 0x4f60be8179027a) (w 0xf441ce849708a5 0x4f420184010746 0x11dc23c84f50992 0x6342bd80f9029a))) (q (q (w 0x14fc2c082430896 0x4f62ac809700fa 0x4fc38e830701e1 0x90410781cc831f) (w 0x4f401e82890516 0xe8c1e8857b01f2 0x90c20184010c96 0x156404b853f0b02)) (q (w 0x18ac0e2413d82fa 0x1a0cbc1890e6e 0xb4c054869701fe 0x4d42308569041e) (w 0x15a2054c3970c3a 0x167c20482410396 0x12c41dc83bb05fa 0x71424784910436)))))) (q (q (q (q (q (w 0x2a40d981fd03b2 0x1e3c046854d0312 0x161c216861d0156 0xeb438e842707a2) (w 0x25c29f8581072e 0x2a60be874f0a4a 0x123c1ff821b0de9 0x7640cb81c50746)) (q (w 0xe1c0c481c103fa 0x161a07fc17d07da 0x14fc2c080ff0982 0x78409740ff812e) (w 0x15ec26580ff0a9a 0xa84153820d0152 0x51404b80eb027a 0x38c2ac80790486))) (q (q (w 0x78c09740a980fa 0x3c42de858681ff 0x105c1e883e509a2 0x14fc21a85bb0892) (w 0x16042bd81f1012e 0x2a40f880ff0a9a 0x3fe03e814500f2 0x63422482a7027d)) (q (w 0x156403e81f101fe 0x9842d540a98152 0x9843f340ff83fe 0x1b640a340ff81fe) (w 0x16041f6842d0af6 0x25c03e853f03e2 0x51e2038432827b 0x4d20c6c097027a)))) (q (q (q (w 0x157c046878f0df2 0x4d604b853f0a4a 0xeac10e81030741 0xd4c2cb820d0ee2) (w 0x63409a856906a2 0x25c2038395027a 0x3fc0548559028a 0x6aa081c07d01c6)) (q (w 0x11fc24485990dc6 0x1d2416282fd0966 0x3e404680f1083a 0x15ec2af878f0196) (w 0x90c22584270852 0x7c404b853f00f2 0x38c03e80ff0a4a 0x1534141812e8197))) (q (q (w 0x3fc06585870206 0x7c403c8145012e 0x43c20140cb80fa 0x176c2cb83ab043a) (w 0xbba07fc09706a2 0x7f43a4811b05d6 0x5f404b8143087e 0xbcc17587488207)) (q (w 0x109c08184010b2e 0x40e0be80970852 0x3e40ec81970a99 0x46c2bd86ef0f02) (w 0x1a8c38e86f30746 0x43e0be80970a7e 0x157c3c786df0ad1 0x14942bd842d01fe))))) (q (q (q (q (w 0x6cc0de854d0cc2 0xf440a181fd025e 0x25c29f8581021e 0xe542c3817d01d6) (w 0x156405480cb0206 0x90c03c807d01c6 0x1bcc37740a9828a 0x1f40f786bc8197)) (q (w 0x3fe2c183ba81c7 0xe1c0a684cf0771 0x7f2081c44b01f2 0xd54223810f833e) (w 0x7c41f2849501e2 0xa3c07f82450ad2 0x38c2c080a90486 0x2d407840ff80fa))) (q (q (w 0x7c407f80cb02f2 0xbea05ac07d01c6 0x107420a82c50f92 0x11ac1d183d301e2) (w 0x121c26484290abe 0x40c0a6858708f2 0x112c1c8857b01f2 0x160405480790486)) (q (w 0x38c0f880970a7e 0x1c32065c0b500fa 0x10b42b4842706aa 0x11dc27a83bb048a) (w 0xeac201815d0292 0x90c22582070412 0x1f42c080a904f2 0xca207fc0cb016a)))) (q (q (q (w 0x4fc2af833d0592 0x5240ae8401085a 0x135c26a847f096e 0x40e22582450776) (w 0x15a42ed80d7031d 0x2a412184070206 0x3fc071807d0b02 0x32c2f980b50196)) (q (w 0x8040bf8516816b 0x138437740cb8086 0x12842a640ff83e2 0xe1c2228417025e) (w 0x1e40a280ff0af6 0x57404b853f0b02 0x3c439485870486 0x32c05a83d102f2))) (q (q (w 0x1f407181f10152 0x624097854c81ff 0xedc22284170816 0x161c07f828f05c6) (w 0x3c423b86170e52 0x112c0ae81790292 0x160403c8243028a 0x2d41e880970a7e)) (q (w 0x2a407181f10196 0x43c078407980fa 0x101c0f880d7088a 0x161c39484ee81af) (w 0x2d41e8807901ae 0x1f407181f10196 0x1e603e84f90152 0x17ba03ec5fb0389))))))) (q (q (q (q (q (q (w 0x1ccc07840a989f2 0x2a603c80a8816b 0x88a06bc41d0fd5 0x1ada03cc0a900f2) (w 0x2a6225847f0912 0x25c07881bf0d11 0x6ac0d9875a81c7 0x3fe22e858b0896)) (q (w 0xaac21483f903a5 0x1c1c13786b50f3a 0x2342af842d0446 0x19d403c847901fe) (w 0x156207fc58b0a4a 0x52c01e80430566 0x5740bf851701fe 0x3fe111844b0cea))) (q (q (w 0x68a081c1e90401 0x43e07f807906be 0x1d9a097c35f01fd 0x1a5434684470cda) (w 0x1fbc0f4812f06fe 0x3fc0818145021e 0x1384216832281ff 0x15ec2e383830d32)) (q (w 0xaa081c58b01f2 0xac433f837f05e2 0x40c378838101de 0x40e0bf87ba8057) (w 0x18ea015c1e70055 0xfe433a410f857a 0x18ea097c02b0702 0x181209ac3f507ee)))) (q (q (q (w 0x19d41fc8383046e 0x153209ec3a1085a 0x162c0c1818903a2 0xdb41a78568827f) (w 0xc442af808d027e 0x14942c583830f3a 0xe141e085c70b0e 0x4bc2138135027a)) (q (w 0x1e4079802b07b6 0x3fc2c580f90af6 0xdb419a85688057 0xdfc2af831105d2) (w 0x12ba07fc7030e0e 0x4be1e383c90482 0x7c407780b50b19 0x19f2015c02b0446))) (q (q (w 0x4d604b802b03e2 0x5e404b81bf03f9 0x4d4111802b01e2 0xae01580f103d6) (w 0x161c32e818b0249 0x854109857b084e 0x57c13f858b076a 0x9f40a5814d004e)) (q (w 0x1204254845f0b86 0x2bc0d580a9090a 0x112c2af8015011a 0x6cc292858b028a) (w 0x1564021828f0406 0x43c28b863b0556 0x1e4111802b02fa 0x9c1fd8706804f))))) (q (q (q (q (w 0x764015822302fa 0x2a6340840e804f 0x161c0c883850192 0x6e421383a10a9a) (w 0x5410980af0af6 0x90410782290abe 0x170c30b827d04fe 0x1214240811d094a)) (q (w 0x112c01381a7032a 0x6cc0ec858b028a 0xa3c101811b0222 0x18ec15585590086) (w 0xac0be810f0a2e 0x2a2013c0790446 0x3fc24084ed0c2e 0x162c111844b0352))) (q (q (w 0x9fc25183008153 0xe140c580a88193 0x83c10883a10d3a 0xb2411c82410192) (w 0x162c292808d064a 0x2a405d85688153 0x5142af8015015e 0xadc14781110366)) (q (w 0x19fc16f82030236 0x18ec15585590086 0xac0be810f0a2e 0x109c2c380f70446) (w 0x162c01380f90af6 0x9c07c857b085a 0x88c0be82010b16 0xac076864f0056)))) (q (q (q (w 0x8341ef84f6804f 0xd7c1c0868d0f1a 0x9c11181db0b96 0x6d4013402b80f2) (w 0x1d5c01340a98056 0x326015871d01e2 0x3240bc86f30971 0x2b2054c02b0152)) (q (w 0x1a940bb80cf07f2 0x33e0be874e8193 0x2a41ed83dd0191 0x2a6015802700f2) (w 0xbd407881bb0045 0x6d4352820d0206 0x8e3c880cf0192 0x8a064c75501e1))) (q (q (w 0x1e441d885330d1e 0xac06780a900f2 0x7c42784023804e 0x114403c85ef0fe2) (w 0x129432140278046 0x112c27384e308fe 0x32c270828f02ba 0x9c1d584210ab2)) (q (w 0x3c4394844905e6 0x1e141ec83e702f2 0x114403c87f103e2 0x1532015c0230bde) (w 0x14fc20581890156 0x161c3c28417012e 0xf9c0bc80f10e52 0x11441ec87f103e2)))))) (q (q (q (q (q (w 0xac01185ef00f2 0xac1c2812e8057 0x108414785590196 0x1ca401383ab09c2) (w 0x5740bc82f301e2 0x7c422483e70f0a 0x11441ec844b0fe2 0x9e01185ef00f2)) (q (w 0x2bc199832d0ad1 0xdc23b85eb096a 0x5e40be85990332 0xf9c3c2833d02ba) (w 0x25c29f81450892 0x474013857b07b2 0x17bc2d482410c9a 0xae03c802308a2))) (q (q (w 0x51401581e10a25 0x8c22885ef00f2 0x8c0f784508057 0xf9c3948796806f) (w 0x9c0158393006e 0x8c2f7845107b2 0x13342f7402380f2 0x2d2013c0230a62)) (q (w 0x14c4100816502d6 0x9e013858d0046 0x9a015c4110b0d 0x16bc111402783de) (w 0xde01380230a62 0x17141fd808701a5 0x5643bf805d000e 0x1d3c26c85330076)))) (q (q (q (w 0xaf4088823d01d6 0x5cc01b811b0806 0x114411180230a62 0x19d40714037804e) (w 0x14c4013822302e6 0x88c31080370046 0x12b2011c02708a2 0x10c29a40278532)) (q (w 0x8ec2ab4037889e 0x21e20a858680f3 0x161a054c4070729 0x101c16d40b58826) (w 0x34e011837c8197 0xb72071c02306f1 0x8c1f840ed880e 0x40e011843c81ff))) (q (q (w 0xdda087c02306f5 0x8c1f941258046 0x4d62038392825f 0x159a09ec0230aa1) (w 0x8c232413f8046 0x536011844c8287 0x13ea0b5c02309f9 0x8c28041778046)) (q (w 0x62e01184fe8307 0x64a0c6c6cf0b0d 0x8c13a418f8046 0x64e16a85868323) (w 0x14aa0cac0230b29 0x20c2c34197880e 0x66601187768107 0xd2a0cfc0230b25))))) (q (q (q (q (w 0x8c1d441a7880e 0x6d6011849a8353 0x9720ddc02304c9 0x8c29e41c18046) (w 0x736011843a8397 0x17020e8c40703ad 0x101c1f041d38046 0x76e203831e83af)) (q (w 0xcaa0f0c02303f1 0x101c16c41e38046 0x7b601184de83d3 0x184a0f9c0230881) (w 0x8c1de41f78046 0x7f6011836e83f3 0xbda0fdc02303f5 0x101c138420f8046))) (q (q (w 0x856011840c8423 0xce20dbc023036d 0x17342c3421b880e 0x31601180c4843b) (w 0x161a022c0230089 0x8c332422386c2 0x8e01184be846f 0x161a11cc3730b0d)) (q (w 0x35c2c3423b8e52 0x8f6075860881af 0x4a428c84e50ae9 0x4ac26e41298ab6) (w 0x44a02cc00300b2 0x62409f41138232 0x4ae0c480c48233 0x90618781970a5d)))) (q (q (q (w 0x90e106827300ed 0x167c122c48702d5 0x3f40b6874084bb 0x3c43cb874e82db) (w 0x1a132c7570b22 0x24c2ce85c50bba 0x9ce3cd837e84e3 0x12e41ae82a50f39)) (q (w 0xf7c352427384e6 0xdfc27c867d0892 0x73213ac35f03de 0x17d42b6427d815e) (w 0xa0e2fa857a8503 0x5cc1f342898a9a 0xa963f487848543 0x186c09f42a78f06))) (q (q (w 0x25c3db851f03c6 0x1a159c51b0312 0x6cc15942d380c2 0x2ac04b86af0a7e) (w 0x9740c485448567 0x14242a3425d827e 0x26c301876505ab 0xc5c2a342d9812e)) (q (w 0x122437c825d022e 0x14fc04682d9029a 0xacc04b81ef0156 0xcf41af83550abe) (w 0x6d40eb857684bb 0x75e29886290256 0x18c0a7874b058d 0x57401e81d702e6)))))))) (q (q (q (q (q (q (q (w 0x3420a7c0970cfa 0x53c0ce803b015e 0x1a6c216867d0bfa 0xb5431c81ef012e) (w 0x8041b1835f0156 0x1abc1aa861103de 0x97404b853f0c0e 0xa436380888157)) (q (w 0x1abc05580b70cf2 0x2ae0f7825d0c22 0x83a008c2c90021 0x1f5c2b9414f851e) (w 0x78c21b821483af 0x78e0c482c9039a 0x175210ac07f0c19 0x13b43a1425d8cf6))) (q (q (w 0x28c2d683830702 0xc141c142b380fe 0x25c12e86230566 0x82c12482d684bb) (w 0x1e3c12282fc8493 0x974162808b013a 0x16c33442458abe 0xc2c122425b84b6)) (q (w 0x1fc1298006848b 0x96a12ec245012a 0x1fc12280990492 0x944003424984ba) (w 0x1fc12280950492 0x2ec10a80de848b 0x8242f9822a842b 0xc2400e80ed05ae)))) (q (q (q (w 0x1a076c21500fe 0x1dd4362807f80fe 0x14ba076c0ed048a 0x11fc0a640cb8196) (w 0x826298842d03da 0x5f411e83db0d45 0xdc3af42158236 0x7a201bc1a9029a)) (q (w 0x12e438141e98176 0x17ca103c20b040e 0x3840d9808b0232 0x52401e809b0eb6) (w 0x5340d4847f0ede 0x5e429880f10246 0x15bc0ae817302fa 0x151c04b85390136))) (q (q (w 0x76405782368137 0x7bc11e80f082f3 0x8042c886750406 0x80c3ae80f08417) (w 0x8f62c8822b8cea 0x4c204dc09b0415 0x5620abc15709a6 0x100207ec0fd02de)) (q (w 0x4e4078416f856a 0x5e07580168273 0x68a075c6950cd9 0xc5c06941a3879e) (w 0x68e0d1826c81a7 0x21a105c3210971 0x82c34340878bee 0xd6c1c0420b8aba))))) (q (q (q (q (w 0x2740a542458f3a 0x52604e81488297 0x6b20d5c09d0355 0x27409e41ad813a) (w 0x4fe04e813e827b 0xdaa0a1c09d0285 0x2740a64249813a 0x5ae04e816a829b)) (q (w 0x60a0bbc09d02ed 0x2740c54183813a 0x65604e81948317 0x169a0cfc09d033d) (w 0x2740d44251813a 0x70604e81c08353 0x5ea05fc09d017d 0x2740fb417b813a))) (q (q (w 0x7e604e81f883ef 0x7ea0fec09d03f9 0x2740db41fb813a 0x96e04e856a836f) (w 0x8a12ec09d0b7d 0x27420d4023813a 0xde04e803684db 0x462104c09d0411)) (q (w 0x27430f4119813a 0x27604e81e28567 0x1df20f1c0970931 0x1404440cb8196) (w 0x3412f82868113 0xe9a006c08f05f2 0x4bc07f810d07aa 0x14440728520821b)))) (q (q (q (w 0x1741df82c2850f 0xec0688083000e 0x46c0df40838eea 0x34610186750806) (w 0x6fc081811b0e09 0x80c100867503b2 0xa3c14b850502fe 0x50c25e84f3024a)) (q (w 0xd0c12485230306 0x342081c5270a3e 0x198c00340d182e6 0x926029873e8237) (w 0x15438a82af00e5 0xb4a039c17f0de2 0x76413b4297834a 0x62405781c501be))) (q (q (w 0x9fa08ec11d03e6 0x193a0e2c5070596 0x9fe3578277865e 0x181c28b40ab8156) (w 0x29c0d642af81ca 0x14c2053c18901aa 0x18d409f42b58d72 0x1492161c189039a)) (q (w 0x185432042af855e 0x222162c6110eea 0x37c30a80290d8e 0xb1e0f786af01ba) (w 0x15bc04d81d50ae1 0x29c29741d58a8e 0x10b43b7814d0912 0x1c31c805d0a62)))))) (q (q (q (q (q (w 0x14fc05c80b70a8e 0xabc3088525012e 0x143c11481d4814f 0xbc16385750c0e) (w 0x1e9c29880df0062 0x154c05380dd0c2a 0xbc36482af058a 0x29c06e80df0c2a)) (q (w 0x1da0d0c1a1014f 0xeca0eac3190f6a 0x8a4104817b01f2 0xe0c21683590cfe) (w 0x53423f81d506fe 0x6840a280970a7e 0xa4017803d014e 0xa605b80df0062))) (q (q (w 0x13a40be8221075d 0x1c1c31d831b05da 0x17ea018c2ab0b62 0x6e40e5811f0242) (w 0x41c0bdc14d08c6 0x1c2a680f10012 0x2bc0ec81e703d6 0x196c10382430c52)) (q (w 0xc6418d866d0f6a 0xc3a004c611028a 0xd3c06582350c2a 0xdfc1c183590972) (w 0x14fc01486110012 0x260d080a7012e 0x19401780c10111 0x77c307827303fe)))) (q (q (q (w 0x51405386cb0172 0x1a004c0090342 0xbe30880298926 0x2429880898f4e) (w 0x29e18d82b88013 0xd2205cc0eb06fd 0x22060c7550bb2 0x24c00340cb8eae)) (q (w 0x16cc2da802d0127 0x6bc2a540eb8012 0x7b40ae87c4820f 0x25c23d81070e96) (w 0x18fc2d9802d007a 0x16d402e85310132 0x62a016c69b085a 0x3ac36a802d08be))) (q (q (w 0x14c2004c0090196 0x12740ad402d8c5e 0x11a424f40cb82b2 0x14411282a281d7) (w 0x1d5c07840038006 0x6860d2853080a3 0x3b603180ed01c1 0x9fa068c0d10a61)) (q (w 0x119c1a041af867a 0x12c438f822f0022 0x460c1813d032a 0xa4c03a84ab0bc1) (w 0x121c252825f068a 0x5ac0c5813d032a 0x25c0b280168317 0x8143d281c0802f))))) (q (q (q (q (w 0x185c23983890986 0x76413e416582ee 0x160414a81fc8373 0x15642b485850af6) (w 0x5d60ba816e8383 0x13120e5c6ff0ab1 0x13aa0eac38d08b6 0xd1c08741df84d6)) (q (w 0x72c2c241eb8522 0x70e0e181ac8397 0x172410884430e45 0x8e439141ed869a) (w 0x81e3108520840b 0x43c07182330375 0x112405a851281c7 0x1d8419a83d90ca2))) (q (q (w 0x1f3c0b785db0cfe 0x2d61ec818d071e 0x19343f2813707cd 0x934324410f8a26) (w 0x6cc09f413787b2 0x57437081aa827f 0x7820b7c5f501f2 0xa820ddc0f90386)) (q (w 0xac09b420983de 0x5cc15081750202 0x9d2080c3d9031a 0x4de04b835f043a) (w 0x5d615e817f0c75 0x1a9a0c6c7570691 0x17241c08605047e 0xaac36880310c62)))) (q (q (q (w 0x8860cd81be8423 0x80c100835f080a 0x25c15e817f0fa2 0xa1400c42258c42) (w 0x16c41c081df0ee6 0x11b200cc2ab0062 0x55a000c0490002 0x67a018c05702e2)) (q (w 0x4440784049867a 0x5640b382b50cea 0x55e0a2805702e2 0x1f520b3c12103e5) (w 0x1a0efc1ab0366 0x7bc11182a90c46 0x80c3ad879883e7 0x3e40d582238366))) (q (q (w 0xb0c2f987590af6 0x12240ab85310a9a 0x1aac0458717029a 0x1d740cd8126845f) (w 0xad402b80310eca 0xc2e240318a62 0x6cc0d580f90a92 0xc40a684890faa)) (q (w 0x1aac38a808b00aa 0xe2c09980e88007 0x3d401281f90776 0x7240d4800f0002) (w 0x764100816f02ba 0x31411b8185030e 0x22c001812b0246 0x9e438c80310d56))))))) (q (q (q (q (q (q (w 0x534231848908fe 0x1c5c033817709ea 0x191a000c22f0b02 0x167431f805f061a) (w 0x175c04b824f000e 0x69408d86588007 0xa2a007c5b700c6 0x146c2af80d3051e)) (q (w 0x18fc02f801d0142 0xa0a012c0bd0b3a 0x8dc0ec820102ba 0x11fc0c184bd004a) (w 0xc0078531029a 0xc62f980af0bae 0x151c04d83570501 0x150c0fd855e80ab))) (q (q (w 0x17c00385e70bda 0x9406e80df0116 0x962eb8183097a 0x76406e865503fd) (w 0x62409582bb015e 0x15c012854680af 0x16040a684630912 0x175c001800f0a62)) (q (w 0x19e2f38006804b 0x17c0fd81e10d3e 0x37406f808b007a 0x153409180310bae) (w 0x175c00785310b02 0xc2f9852f0abe 0x942f98055004a 0xc2c0800f0a62)))) (q (q (q (w 0x40a6847f0bae 0x22c161854c804b 0x16dc03180af01c2 0x8a412985f88063) (w 0x7440a3812d0276 0xd041b44055812e 0xe2418a810f08ae 0x15a42398011070a)) (q (w 0x1541cb842d0abe 0x60c25e82790a9a 0xed4018816b0c02 0x6e406e40558ae6) (w 0x6b40d9808b03fe 0x132a050c18901aa 0x122405ec0a1012e 0x316298854d029a))) (q (q (w 0x10b42af831302c9 0x1fdc09e819f0466 0x28407b83970ad2 0x53424480c50a9a) (w 0x1541da80310a62 0x1bea069c001004a 0x157c04e84730f4a 0x28407c80f7058a)) (q (w 0x34c2a385630aea 0x53424483b500aa 0x14c4000816b0c02 0x153202ac0250062) (w 0x34e2c0809d80ae 0x1224018853100aa 0x20a018c14d08c6 0x9fc11d819d04d2))))) (q (q (q (q (w 0x1abc0f782090bee 0x1dec30c85df003a 0x16407081e3000e 0x25c03181a5002e) (w 0x1aa42f140558be6 0xcf43c786af043a 0x145a041c19f032a 0x7c422240d5853a)) (q (w 0x1b0c08783d90056 0x14bc041828f01aa 0xc400080550ae6 0x16141b3851680ab) (w 0x60c25e85690b12 0x106407383d68107 0xc5414d80e3031e 0x145c09e819f0626))) (q (q (w 0x60c25e87d70b12 0x20c1f6814309e6 0x157c02a8573076a 0xc401280010a5e) (w 0x3c2978034804b 0x1afc03e40358b6e 0x10401f815f02c2 0x145c31982890566)) (q (w 0x118c23f80f90a9a 0x16042bd8531029a 0xc40128001006a 0x3a000c0310be6) (w 0x7e2db801f0066 0x57406f81790401 0x11fc15981a9007a 0x1a012c123029a)))) (q (q (q (w 0x18b2018c1a500b2 0x18400382e70b9e 0x18640704033834a 0x25c031803102e6) (w 0xfe2ce8092806b 0x5cc26980fd0159 0x22c0fd404180c6 0x162a02ac0c301ba)) (q (w 0x11a400340018002 0x12203ec5ed00c3 0x12602582cf019a 0x4d403e80c70605) (w 0xba03ec097028e 0x1d2a017c09700b2 0x3bc0964083826a 0x153c04140ad820e))) (q (q (w 0x1f409a802f015a 0x25c0a3402f8002 0x20e056874a80fb 0x1a017c02f00f9) (w 0x1ccc3c2407d8ef6 0x9843f881f101e2 0x54421282008187 0x19c3c740d582e6)) (q (w 0x19c02a800680cf 0x31c12a821a80ab 0x11a402a4005800a 0x35429840558abe) (w 0x10b4002805481c7 0x115202ac573005e 0x17c438f80b30162 0x98c1ba833f0022)))))) (q (q (q (q (q (w 0x60c25881770596 0x4fc3574011867a 0x442ac8195001a 0x60c25384bd0396) (w 0xe5c2af854d0312 0x153c0414011885a 0x4600885728107 0x12ea058c1d70395)) (q (w 0x442a680b10322 0x15cc000802f00aa 0x2ce23985688023 0x20a073c54f0e95) (w 0x157c059838501aa 0x62405080f3085a 0x122423186010107 0x3560a6816b0a9a))) (q (q (w 0x352074c7a70a61 0xbc00880550002 0x14c43d780288023 0x118c244854d00ae) (w 0x51c0088581029a 0x40088097048e 0x4bc1cc8564805f 0xf40ae8627038a)) (q (w 0xa54079862f085e 0x50c26d8183094e 0x2bc16140558b0a 0x15436d85e50116) (w 0x28429885d90ab2 0x118c244854d00ae 0x40178581029a 0x15c298402f8022)))) (q (q (q (w 0x53423184890052 0x15ec0dd812a8053 0x37c0458531007a 0xa406386db0f5e) (w 0x53424485ed0a9a 0x1ab42bd40298b02 0x157c2c28559052a 0x2c40c184a70052)) (q (w 0x40c184bd005e 0xdc408640298022 0x80c06f815d007a 0x45c16181b3015e) (w 0x1bfc1728315001a 0x12f425380bf052a 0x136c0a684890306 0xa42b9400d8286))) (q (q (w 0x342c24029885a 0x157c2c0854d0ab2 0x15cc00880010052 0xa604b865e801b) (w 0xa433a81390401 0x5cc115402f82e6 0x3cc0b9833080ab 0x153402b80a10a62)) (q (w 0x16040a6848908c6 0xa92006c00d0022 0x42ac40118056 0x1abc0de827e817f) (w 0x31e10e85d101e2 0x75c024819300c1 0x161437f833d018e 0x12f40068001017e))))) (q (q (q (q (w 0x43a024c5730306 0x4608080b50022 0xac3c286d703e1 0x461ec80110346) (w 0x19c067818b0a4d 0x17cc04b8059005e 0x1d2030c3250a5e 0x11c409e82fb05c2)) (q (w 0xe342a784c300ce 0x18429887d9070a 0x14bc1da821305fe 0x13240c184b1064a) (w 0x11a42ac857b02d6 0x44297855f0be6 0x15cc000800d0092 0x1f641c280e680c3))) (q (q (w 0x1b0a033c531015a 0x15ea03ac0cf029e 0x156403a802f00ce 0x5ac2648183097a) (w 0x157c00880610ae6 0x402485f30a5e 0x57401b4049801a 0x1d3c3a885310872)) (q (w 0x3c43c7809705a2 0xcf42e880d704b6 0x17cc0c184bd0396 0x3402480010a5e) (w 0x1cec2bf40618ae6 0x9b40f580bb0216 0x1614189858907de 0x60c25e84b1032a)))) (q (q (q (w 0x1d619e814309b6 0x72c03a80eb0199 0x91c05f852f0abe 0x42c08183097a) (w 0x1d6006804900c2 0x12c296850b0391 0x17fc234803d000e 0x2d60a6847f0a82)) (q (w 0x1d40c184bd0161 0x1862b980610002 0x14c403ac0f90049 0x1e3c0d7813c8163) (w 0x14205fc5030a5e 0x2ec06e80a3019e 0x14bc23480970b22 0x340248061048e))) (q (q (w 0xc9c29b40518002 0x192c01282370a76 0x66c11e81bf0a62 0x1bf4147813d03b2) (w 0x83c3c786f102fe 0x15342ac826503a6 0x25c0c184b1097a 0x14bc2af809b0b02)) (q (w 0x184028809b017e 0x162c00680010092 0x363aa81da8003 0x126357835f04ed) (w 0x4028c137001a 0x26e0f6820480c3 0x122402b85a50141 0x1534051c14d08c6)))))))))) (q (q (q (q (q (w 0x26c00f8531017f 0x91404f40c7812e 0x26c06385cb0472 0xb2423a853a8137) (w 0x2242af85590ad2 0x7b400680bf0a62 0x26c04b81830962 0x27e14c81fc801b)) (q (w 0x179c29887af00f9 0x1ac048801280fb 0x1f641b881b503aa 0x17a403c8515008a) (w 0x122407c825d0aae 0x156401385168027 0x60c253814d0026 0x2009c16b0992))) (q (q (w 0x79c06c40278d16 0x18642ef803b041a 0x1642c7821f0c7e 0x25c0ab8031002e) (w 0x1e6050854c80d7 0x1ac06240bf81f2 0x5ec0e18598818b 0x14941d28163011a)) (q (w 0xe6c10b85850a2e 0x11fc07c854d0c7a 0x5ac264814d0912 0x7741c2857b018f) (w 0x82c31480cf83b2 0x314297855f055a 0x40358531015a 0x8d416040c580c2)))) (q (q (q (w 0xdfc34183830482 0x26604c831d0b66 0x22429884cb00f1 0x1e60a68489012e) (w 0x56c01e81b70ab1 0x1534124811d0a2e 0x16142af814d08c6 0x25c168877b020a)) (q (w 0x95c1e540898af6 0x1534342811d07d6 0x25c00b80590112 0x14c2044c14d08c6) (w 0x1e42bd8089017e 0x14bc03cc14d0912 0x2fe00b818c8113 0xa6404681cf04f5))) (q (q (w 0x161428b85250ad2 0x3ec124860b045a 0x356109839f01e6 0x15642b083850af6) (w 0x129c00b80bf0d0a 0x5ac26481830962 0x9c06280890abe 0x4a06cc00100c2)) (q (w 0x153403c83b50f86 0x39e044855f0a62 0x2c01082670071 0x47c09081090462) (w 0x52c329806f01fe 0xa6401b819900e2 0x1f0c28883b30086 0x29407385790aaa))))) (w 0x60c253846f012e 0x50c26d814d08fe 0x9c06c85310a9a 0x2e062800100c2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033909280),(1,15772377295),(2,1058466323317743731),(4,1761313),(5,72544220182522573116334112),(6,76473192202803413206851639),(7,1053956124741853322),(8,76473450479737894864371826),(9,326709291727512680798040937118937494511663),(10,7896134300738774040720),(11,129208052736173),(12,8892384612299747049679),(15,70730646931628243818037423),(17,2176963524517500731406),(18,58827831894054),(19,14698364960),(20,132506587619498),(21,16443531378),(22,8633913987295756763182),(23,132506587619496),(24,8671005656369453195398),(25,9298240006268303040687),(26,1085496718249287855),(31,13892788362),(32,132506654990511),(34,3800385095994014294027),(36,16980385944),(37,14698029195),(38,8671005660219421368459),(40,2072801),(42,1085496165540421804),(43,94912114339046875116003375),(44,1058472368484507787),(48,16980066336),(51,59487719717435967126103425195916779575),(53,1058472371370451119),(57,16174932113),(58,481941788937347119),(59,990908476590063756),(60,41875550227431066398144971269519335479),(62,14698094638),(63,116008611299462),(64,132506252337328),(65,4126065307893491459175829980461310013233127479),(66,12147908752),(67,559612373299330689999435923570),(68,41875550227431066398144976218664419383),(73,10268786822),(75,183),(76,8855450583508068802704),(77,76473192202803414616719415),(78,94912114658806849927045167),(79,34156102471265843266838545),(80,1396179110363324454),(81,8634112117636243841071),(83,123709488177297),(84,15705333875),(85,139098422403105),(86,12483674283),(88,783685165947248695),(89,111833681612737175081148471),(90,72543629778625822884454478),(92,123709823836305),(94,11438017216840095686703),(95,129208052736153),(96,16979976345),(97,139104396075239),(98,72544220182534120203018272),(99,39880612778111052470545475997205454895),(100,139099765014681),(101,833264898855452814),(102,1080987069696835665),(103,2810220605137840415146725165787103854544216111),(104,1085481871620636718),(105,94912114875018665240485935),(106,2194789559814179110590520205862591320438739186109102284855),(107,1139542662825025650),(108,72544220182522574592729120),(109,963870386017149067),(113,11585640737063219642414),(115,2810220605137840504288080729210112872201117751),(116,1138734),(118,14161666223),(129,623987672972300099145037373464),(135,9335137998015013798062),(137,1053970418393014441),(139,11437499272096421175318),(140,517946396499173398),(142,11585343502240350429239),(146,1585320401323098192),(148,6774948800129883323955737816694798),(155,16980385906),(160,8302025709759648366730),(161,413),(163,126458199982195),(164,1360113478899417102),(165,1360113478899384334),(166,432),(169,8633913997743332073614),(179,4243016879570935824395),(180,1085496718249025709),(181,420),(182,127005338443921),(186,16175079569),(187,416),(193,428),(203,121510196109427),(208,13892739118),(211,8302021239149329752179),(213,1396146674501730326),(216,1433773),(221,767553956373754371656273543182),(224,72544183289052021440389207),(227,139104395993304),(230,517946946456313882),(232,139103992914035),(234,4206335084793312657414),(238,9298240006267967348906),(239,1396195602769166358),(241,12483715218),(242,65289927305010855409819782),(244,70730241085243671257890931),(248,16980091048),(249,76472195722795628868223090),(250,131957033541800),(251,463919145969901590),(259,1085493969133813784),(261,15101190297),(264,1085496168158027983),(266,1135039611007344809),(268,1058466323519627468),(272,851282046613782680),(273,11543912505),(274,132506856464529),(286,1085496165540429999),(291,128657558978707),(292,11745411217),(293,132506252452056),(296,4612194984014454849553),(300,1135030266232520905),(302,11437373171306787553299),(304,16980517037),(311,132506587996365),(312,1695897),(314,139103321899188),(323,8486186900221437157409),(331,1058472919918043274),(335,896306371543924372040243961903),(339,1139544862318485736),(342,15101190289),(346,12349218862),(360,11745435801),(362,8264979098125117898785),(371,129206576603275),(382,1540279456911474710),(434,1433753),(440,12322888959833724805134),(486,584378731273512068515273982090),(529,1080977169931051089),(533,139104395993295),(535,8633913992795529773222),(536,139104395993303),(556,222652312666118),(561,3547451),(564,1794183),(575,3547439),(580,3547447),(595,3514703),(600,3514711),(604,15101305032),(612,3449191),(617,11745468558),(620,9298244509318241443992),(634,3416427),(641,16980517017),(646,76170370100764090078830625),(660,8486335539904828006570),(663,1761394),(679,15772434571),(688,623994324019996184319509495980),(712,1974445),(718,13892788359),(720,1008923428546789520),(728,132506252411087),(729,14429667481),(731,13892968602),(732,123155503587415),(738,1269894),(739,132506252452049),(741,139103322103961),(745,9298240006267967250602),(747,14698537099),(751,12081045679),(755,14698094739),(761,1892466),(767,1794190),(768,3449203),(780,96768768532615),(784,16175079577),(788,1080967276340117648),(792,123709756735695),(795,1139543212648243404),(797,132506252345520),(802,10403004550),(804,72846488503903778604712080),(811,14429593735),(812,8633913992245169840270),(819,13577366650333239574576),(821,1085497268005109960),(823,995414828620832910),(824,129204361674891),(825,1794198),(826,1482928),(831,132506252378321),(834,123709421101208),(837,1843419),(840,977398780709625990),(853,13892763793),(854,12323411386187062575183),(855,2072760),(860,12349464721),(861,127005338452103),(864,16175145129),(877,1228939),(878,127005338452137),(886,6774785364839402055363476773617711),(891,12684984488),(899,132506252443863),(900,1139543212648308937),(905,123709555286215),(906,13892796561),(933,8670987648019868237962),(940,1417361),(941,1507509),(946,12617900177),(949,963870386017198219),(953,1013431426153570446),(957,11745304711),(962,1139544862318485692),(967,123159664853081),(974,123709488234700),(975,10268844167),(978,1824007880823758854),(979,1433739),(982,8671005660219421343883),(983,14698274955),(986,123709890961623),(991,187),(993,15100747921),(1004,108202661326189092844003375),(1009,132503232192684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x36c1c283eb0799 0x25c00987d90eb2 0x5ac264854d076a 0x15ec2af85590d0a) (w 0x36429880ad0016 0x406280790112 0x1602005c061004e 0x15ec009c0f9004a)) (q (w 0x1a2c00f85310a9a 0x94428b4021812e 0x14c2012c5850b12 0x65c0f2402782e2) (w 0x2e4053852f0cae 0xde04c831d0b66 0x15642b4809f0a2d 0x157c3e185810b0a))) (q (q (w 0x4c2a64037806e 0x8434580368073 0x1be1b28530806f 0x15542bb857d053e) (w 0xdc2a485790aca 0x1a2c010817709ea 0x14c0a98220806f 0x1c604b86b90eca)) (q (w 0x1e9c10181310a51 0x1c4012815d0362 0xdc01085590b02 0x15342c080b1012e) (w 0x400580218af6 0x10c011400b80c2 0x54298808d015e 0xac433540258abe)))) (q (q (q (w 0xf640e387090c6e 0x140c046851a806f 0x14c4009854103ee 0x4da009c26100aa) (w 0x14c400985490146 0x10ac188855f00aa 0x401b81c70862 0x1a009c00b04c2)) (q (w 0x5f402f80f1010a 0x164417383810cde 0x5d415585b10102 0x9bc2e3879c806f) (w 0xbc40a0405f8e0e 0x12e402e837f0b8a 0xadc33f811102b2 0xbc02c863b0406))) (q (q (w 0x1860ba809702e6 0x157c033c0670ab1 0x1a2c0b5805f0992 0x8a038c061006e) (w 0x5403cc08d015e 0x17c2af86210a42 0x15242aa85110086 0xdc030853100e2)) (q (w 0x17e005800102ea 0x92a00cc2110031 0x1362042c7070f6a 0xe4298802f0226) (w 0x15401240398c42 0x8942c880850a22 0x15242aa8207014a 0x17c012c0190072))))) (q (q (q (q (w 0x2e009800b0002 0x18c421681a70431 0xe62e580488027 0x15a40ec87a50399) (w 0xe24261820b0c52 0x153405080b301ee 0x5340b584890c02 0xe401985310abe)) (q (w 0xe5c00182ad085a 0x2b2019c5f3076a 0x153c3a58039823a 0x157c2a680b3070a) (w 0x5ac2318601085a 0x17cc3458033029a 0x17602e853080ab 0x14c202fc14500c9))) (q (q (w 0x56c298406582e6 0x14e0298530810b 0x602031c0630a61 0x19642984089828a) (w 0x2663388530811b 0x14c204fc77b0a61 0x55429840a382a6 0x29e2ef8530814b)) (q (w 0x14c2058c6190a61 0x51408740b98362 0x3660b48530818b 0x14c206dc7650a61) (w 0x16dc29840eb85a2 0x3d6269853081df 0x5207dc1450c51 0x5b42984015828a)))) (q (q (q (w 0x16602c853081fb 0x14c207fc6bb0a61 0x10bc2984101847a 0x32e0658530820b) (w 0x14c2083c6dd0a61 0x5c2984109852e 0x3b60768530802f 0x2b2020c0410a61)) (q (w 0xa429840ad828a 0x42e12485308053 0x14c2007c00f0a61 0x7c29840318062) (w 0xd601a8530803f 0x14c2017c02f0a61 0x304298410d8f5e 0x1ae03585308183))) (q (q (w 0x14c205fc0bf0a61 0x51407340d581aa 0x186030853081cf 0x157a033c14500cd) (w 0x1a40a5410f8012 0x51c043406980da 0x2404b81e30eb6 0x29c14683c503ce)) (q (w 0x6c058801d010a 0x3b401880e10b3a 0x404b80630342 0x13403d81f28037) (w 0x3ea00ec7150d56 0x2400e827103de 0x12242a680f90142 0xc6000801b029a)))))) (q (q (q (q (q (w 0x136355808b03bd 0xa1a02dc05b0f59 0x51c2b6801d04e2 0x400480970062) (w 0x7741c280c6803b 0x13413880fb03b2 0x122400e80ad01f2 0x4087801b029a)) (q (w 0x2542dc401b8af6 0x22c03d800703ee 0xdc401e80df01c2 0x1e7c003401d821e) (w 0x1bda018c04b0bce 0x42c06d82b50222 0x6ec011404b802e 0x1f640ea8091008e))) (q (q (w 0x9740b584c9008a 0x8e0a6848901f2 0x1160a68489017a 0x16402580cd0039) (w 0x25c2a68559008a 0x43c0c184a7076a 0x6e2bd801b0002 0x1e1415386c103e1)) (q (w 0x4401a80c50056 0x40048097028e 0x1a428b40118036 0x243c7850d024a) (w 0x2402d803f01f2 0x11fc0a184bb00e6 0x6c0018035029a 0x762b980010022)))) (q (q (q (w 0x742b6803f050d 0x4004805b00e6 0x1fc19d401d8036 0x2ec23483c301ba) (w 0x44410a810b0c92 0x164014802f0406 0x532014c09700ca 0x19cc04581ab0912)) (q (w 0xae0bf82030366 0x60c25380230dd9 0x154a01ac10f0ab2 0x408785470046) (w 0xa407c802b006a 0x40048097028e 0x74008801b076a 0x5ac26480668047))) (q (q (w 0x74000810f0096 0x96403b40298046 0x17415f85a10b8a 0x85406580d10076) (w 0x80c33a80eb0222 0x19406c8059005e 0x114376402b812e 0x43c0c184a70ab2)) (q (w 0x151c0228552805f 0x8c014802b005e 0x6c1da8001021e 0x462bd801d0022) (w 0x25c36d80c90ed5 0x175c007401b8012 0x194080401d803e 0x28c01881be803f))))) (q (q (q (q (w 0x9c02982b50cea 0x129c3564023812e 0x1a014c10f0306 0x3340148287013e) (w 0x7c12380b50046 0x4400e85730b02 0x1e000810d012e 0x742b981c1021d)) (q (w 0x4400f8007012e 0x199c2c240078002 0x1c03a854c803b 0x1e2bd80110b02) (w 0x14c33a80f501e1 0xb52008c0fd004e 0x304055401f80de 0x1fc19b40238be6))) (q (q (w 0x2ec234833d01ba 0x1f4066878f024a 0x9e04c800901c6 0xa604c809f0125) (w 0xa43c781030a39 0x8c013851701ca 0x12ec0c48009012e 0x26408484630286)) (q (w 0x53424480a101e6 0x1c008801f0be6 0x7a2013c5730002 0x17cc0078009048e) (w 0x740944029821a 0x414211803d02ba 0x3a405c800f005a 0x62405080f301c6)))) (q (q (q (w 0x118c244814309b6 0xa40c184a7029a 0x15cc008801f0046 0x400380270b02) (w 0x3a008c0070be6 0x46200ec0ef016e 0x17c04587590446 0x17fc05d846901ba)) (q (w 0x15340018009000a 0x400385f30022 0x3740278644800b 0x22c00d808901c2) (w 0x6cc1008117022a 0x30c2a686af03de 0x534244801103a2 0x6e00080070be6))) (q (q (w 0x7e0ee85d30401 0x37422c80af02cd 0x1f8a011c08b011e 0x4640d982030eb6) (w 0x8c2f9801f0b22 0x3dc1c283890986 0x6c2a680a10166 0x5340b584890c02)) (q (w 0x440568397021e 0x17cc00283b50002 0x118c04e4001800e 0x162c0814d0912) (w 0x1c2f980110002 0x17ca000c0970a7e 0x3a003c0010026 0x175c00385f3000a))))))) (q (q (q (q (q (w 0x15400540058016 0xb3417e40078002 0xe24261802308b2 0x3dc2a680b30242) (w 0x3e01e814b0292 0x157c188815d0cde 0x16c404080410702 0x180400382ab085a)) (q (w 0x5340b584b108fe 0x41da85f30306 0x16002800b072e 0x15c031808d01dd) (w 0x118c05080f30b02 0x14003c14d0912 0x16005854d0be6 0x3ea008c0510001))) (q (q (w 0xab401b820b019e 0x1ac056810f0022 0x3a009c0050002 0xe043b9831102ba) (w 0xaac02085b10102 0x60c25883b50066 0x5ac300814d08fe 0xe5c002810f0006)) (q (w 0xe00080130be6 0x17ca002c0570b01 0x122400e809b01a6 0x4001814d08c6) (w 0x400c8020801f 0x153400180068027 0xc00780130be6 0x1e34580008007)))) (q (q (q (w 0x405f80e70af5 0x3e0018011000e 0x15841c280d50af5 0x60c25884a7002e) (w 0x156400480010d0a 0x43c0b584c90006 0x1142bd40138016 0x153400785590026)) (q (w 0x43c1da8003000e 0x52007c0110016 0x10c310852100f2 0x5d42a485550a22) (w 0x43c007806100e2 0x4001800b0012 0x2e03280a48013 0x180400380830a99))) (q (q (w 0x5340b5848908c6 0xc00480550be6 0x35c13a40078002 0x404b8007001a) (w 0x2428180488013 0x9401040098002 0x260048001000e 0x10b411386910e25)) (q (w 0x41c07f81f50742 0xe405080f3000a 0x118c24480030152 0x40038009029a) (w 0x600485f30a9a 0x28402b80f30015 0x53423184890072 0x1c00085f30b02))))) (w 0x25c29f854d0012 0xf7e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h60 h61 h78 h79 h96 h97 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2909 u119 119) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R Z1984 u55 55),Z3574,(R u65 Z449 65)⟩,⟨Z962,(R Z2196 u59 59),Z3885,Z962⟩,⟨Z1231,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4160 u60 60) u124 124),Z1231⟩⟩,⟨⟨(R Z165 u2 2),Z1789,(R (R Z3012 u114 114) u124 124),(R Z165 u2 2)⟩,⟨(R u79 Z556 79),Z2040,Z3682,(R u79 Z556 79)⟩,⟨Z1037,Z2267,Z3934,Z1037⟩,⟨(R u82 Z1331 82),(R Z2643 u119 119),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z306,Z1852,Z3223,Z306⟩,⟨(R u79 Z656 79),Z2060,Z3765,(R u79 Z656 79)⟩,⟨(R u82 Z1119 82),Z2331,Z4053,(R u82 Z1119 82)⟩,⟨Z1447,Z2733,Z1447,Z1447⟩⟩,⟨⟨Z345,(R u34 Z1911 34),Z3337,Z345⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z2122 34),Z3837,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1188,(R u78 Z2374 78),Z4123,Z1188⟩,⟨(R u96 Z1530 96),Z2788,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),Z2920,Z88⟩,⟨(R Z509 u66 66),(R (R Z2008 u111 111) u119 119),Z3579,(R Z509 u66 66)⟩,⟨(R u18 Z974 18),Z2211,Z3902,(R u18 Z974 18)⟩,⟨Z1248,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4167 u60 60) u124 124),Z1248⟩⟩,⟨⟨(R u65 Z221 65),(R Z1795 u97 97),(R u127 (R u123 Z3056 123) 127),(R u65 Z221 65)⟩,⟨(R Z612 u80 80),Z2044,Z3688,(R Z612 u80 80)⟩,⟨Z1053,(R Z2297 u61 61),Z4017,Z1053⟩,⟨(R Z1364 u59 59),(R (R Z2673 u50 50) u60 60),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R Z322 u15 15),Z1880,(R (R Z3227 u125 125) u128 128),(R Z322 u15 15)⟩,⟨(R u79 Z660 79),Z2076,Z3787,(R u79 Z660 79)⟩,⟨(R Z1153 u55 55),Z2356,Z4059,(R Z1153 u55 55)⟩,⟨(R Z1471 u61 61),(R (R Z2748 u119 119) u125 125),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z362,(R u98 Z1932 98),Z3353,Z362⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2145 98),Z3848,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1212,(R u63 Z2388 63),(R (R Z4131 u60 60) u124 124),Z1212⟩,⟨(R u96 Z1539 96),(R Z2804 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1751,(R u123 Z2940 123),(R u1 Z103 1)⟩,⟨Z532,Z2013,Z3595,Z532⟩,⟨(R u82 Z998 82),Z2223,Z3912,(R u82 Z998 82)⟩,⟨(R Z1285 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1802 34),(R u127 (R u123 Z3063 123) 127),(R u65 Z233 65)⟩,⟨Z637,Z2051,Z3722,Z637⟩,⟨(R Z1074 u81 81),Z2309,(R (R Z4032 u60 60) u124 124),(R Z1074 u81 81)⟩,⟨(R u123 Z1387 123),(R (R Z2697 u114 114) u124 124),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩,⟨⟨Z333,Z1893,(R u63 Z3267 63),Z333⟩,⟨(R (R u78 Z718 78) u80 80),Z2096,Z3805,(R (R u78 Z718 78) u80 80)⟩,⟨Z1161,Z2361,Z4104,Z1161⟩,⟨(R (R Z1495 u95 95) u125 125),Z2753,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z378,(R u98 Z1943 98),Z3488,Z378⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2158 98),Z3868,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1216 96),(R u63 Z2399 63),Z4137,(R u96 Z1216 96)⟩,⟨(R u78 Z1545 78),(R Z2883 u55 55),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1769 u33 33),(R (R Z2989 u50 50) u60 60),(R u65 Z127 65)⟩,⟨(R u79 Z545 79),Z2021,Z3632,(R u79 Z545 79)⟩,⟨(R u82 Z1009 82),Z2250,Z3917,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2604,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z272 u2 2) u14 14),(R u98 Z1836 98),(R Z3198 u61 61),(R (R Z272 u2 2) u14 14)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2055,Z3756,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z4041,(R u82 Z1107 82)⟩,⟨(R u96 Z1426 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1901 u97 97),Z3325,(R u79 Z340 79)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z2114 u97 97),Z3816,(R (R u78 Z723 78) u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u78 Z2368 78),(R (R Z4112 u60 60) u124 124),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z2781,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z440 65),Z1958,Z3539,(R u65 Z440 65)⟩,⟨Z935,Z2179,Z3881,Z935⟩,⟨(R u96 Z1223 96),Z2458,Z4154,(R u96 Z1223 96)⟩,⟨(R u63 Z1571 63),Z2901,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2910 u119 119) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1988,Z3575,(R u65 Z450 65)⟩,⟨(R Z964 u81 81),(R u123 Z2199 123),Z3886,(R Z964 u81 81)⟩,⟨Z1235,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4161,Z1235⟩⟩,⟨⟨(R Z190 u66 66),Z1790,(R (R Z3013 u114 114) u124 124),(R Z190 u66 66)⟩,⟨Z562,Z2041,Z3683,Z562⟩,⟨Z1038,(R Z2273 u124 124),Z3936,Z1038⟩,⟨(R u82 Z1332 82),Z2647,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z310,Z1854,(R (R Z3224 u125 125) u128 128),Z310⟩,⟨(R u79 Z657 79),Z2063,Z3773,(R u79 Z657 79)⟩,⟨(R u82 Z1120 82),Z2332,Z4054,(R u82 Z1120 82)⟩,⟨Z1464,Z2736,Z1464,Z1464⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1916 34),Z3339,(R u79 Z346 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z2125 34),Z3839,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1192,(R u78 Z2375 78),Z4124,Z1192⟩,⟨Z1535,Z2793,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R u1 Z91 1)⟩,⟨Z512,(R (R Z2009 u111 111) u119 119),Z3591,Z512⟩,⟨(R u18 Z983 18),(R u123 Z2212 123),Z3906,(R u18 Z983 18)⟩,⟨Z1251,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1251,Z1251⟩⟩,⟨⟨(R u65 Z225 65),(R Z1796 u97 97),(R u127 (R u123 Z3057 123) 127),(R u65 Z225 65)⟩,⟨(R Z614 u80 80),Z2045,Z3697,(R Z614 u80 80)⟩,⟨Z1065,(R Z2299 u61 61),Z4018,Z1065⟩,⟨(R Z1366 u59 59),Z2679,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u79 Z328 79),Z1881,(R u63 Z3236 63),(R u79 Z328 79)⟩,⟨(R u78 Z703 78),Z2077,Z3789,(R u78 Z703 78)⟩,⟨(R Z1154 u55 55),Z2357,Z4061,(R Z1154 u55 55)⟩,⟨(R Z1473 u61 61),(R (R Z2750 u119 119) u125 125),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z372,(R u98 Z1936 98),Z3375,Z372⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3854,(R u82 Z906 82)⟩,⟨(R u96 Z1213 96),(R u63 Z2390 63),Z4132,(R u96 Z1213 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z2805 u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩⟩,⟨⟨⟨Z113,Z1763,Z2946,Z113⟩,⟨(R u79 Z539 79),Z2016,Z3596,(R u79 Z539 79)⟩,⟨(R u82 Z1000 82),Z2224,Z3913,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1810 34),(R (R u123 Z3068 123) u124 124),(R u65 Z237 65)⟩,⟨Z638,Z2052,Z3724,Z638⟩,⟨(R u18 Z1083 18),Z2311,Z4034,(R u18 Z1083 18)⟩,⟨Z1394,(R (R Z2699 u114 114) u124 124),Z1394,Z1394⟩⟩,⟨⟨(R u79 Z334 79),Z1894,(R u63 Z3272 63),(R u79 Z334 79)⟩,⟨(R (R u78 Z719 78) u80 80),Z2097,Z3806,(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1176 u95 95),Z2363,Z4105,(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2755,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1944 98),Z3524,(R Z403 u80 80)⟩,⟨Z917,(R u98 Z2160 98),Z3873,Z917⟩,⟨(R u96 Z1217 96),Z2435,(R (R Z4139 u60 60) u124 124),(R u96 Z1217 96)⟩,⟨(R u78 Z1546 78),(R Z2884 u55 55),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1777,Z2997,(R u65 Z128 65)⟩,⟨(R u79 Z550 79),Z2026,Z3639,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),Z2254,Z3924,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1837 98),(R Z3200 u61 61),(R Z296 u66 66)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2056,Z3758,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z4044,(R u82 Z1109 82)⟩,⟨(R u96 Z1432 96),(R (R Z2724 u55 55) u61 61),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1903 u97 97),Z3327,(R u79 Z341 79)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z2115 u97 97),Z3826,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2369,Z4113,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1527 96),Z2782,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1979 u55 55),Z3540,(R u65 Z443 65)⟩,⟨Z937,(R Z2191 u59 59),Z3882,Z937⟩,⟨(R u96 Z1225 96),Z2459,(R (R Z4156 u60 60) u124 124),(R u96 Z1225 96)⟩,⟨(R u96 Z1643 96),Z2904,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),(R u65 Z28 65)⟩,⟨(R u78 Z491 78),Z1997,Z3577,(R u78 Z491 78)⟩,⟨(R Z967 u81 81),Z2200,Z3895,(R Z967 u81 81)⟩,⟨Z1236,Z2488,(R (R Z4163 u60 60) u124 124),Z1236⟩⟩,⟨⟨(R u1 Z207 1),Z1791,(R (R Z3015 u114 114) u124 124),(R u1 Z207 1)⟩,⟨Z565,Z2042,Z3684,Z565⟩,⟨(R Z1048 u17 17),Z2276,(R (R Z3938 u60 60) u124 124),(R Z1048 u17 17)⟩,⟨Z1341,Z2654,Z1341,Z1341⟩⟩,⟨⟨Z316,Z1866,(R (R Z3225 u125 125) u128 128),Z316⟩,⟨(R u79 Z658 79),Z2064,Z3774,(R u79 Z658 79)⟩,⟨Z1129,Z2341,Z4055,Z1129⟩,⟨(R Z1469 u61 61),Z2745,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z349,(R u34 Z1917 34),Z3341,Z349⟩,⟨Z795,(R u34 Z2128 34),Z3840,Z795⟩,⟨(R u96 Z1210 96),Z2376,Z4127,(R u96 Z1210 96)⟩,⟨(R u78 Z1536 78),Z2794,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),(R u1 Z99 1)⟩,⟨Z522,(R (R Z2010 u111 111) u119 119),Z3593,Z522⟩,⟨(R u18 Z985 18),(R u123 Z2216 123),Z3908,(R u18 Z985 18)⟩,⟨(R Z1282 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,(R u127 (R u123 Z3061 123) 127),(R u65 Z231 65)⟩,⟨(R Z617 u80 80),Z2046,Z3704,(R Z617 u80 80)⟩,⟨(R Z1070 u81 81),(R Z2300 u61 61),Z4022,(R Z1070 u81 81)⟩,⟨(R Z1367 u59 59),Z2680,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z330,Z1886,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z330⟩,⟨(R u78 Z705 78),Z2080,Z3799,(R u78 Z705 78)⟩,⟨(R Z1155 u55 55),Z2358,(R (R Z4063 u60 60) u124 124),(R Z1155 u55 55)⟩,⟨Z1479,(R Z2751 u125 125),Z1479,Z1479⟩⟩,⟨⟨Z373,(R u98 Z1937 98),Z3384,Z373⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3861,(R u82 Z907 82)⟩,⟨Z1214,(R u63 Z2394 63),Z4135,Z1214⟩,⟨(R u96 Z1541 96),Z2859,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1764,(R Z2963 u125 125),(R u65 Z125 65)⟩,⟨(R u79 Z543 79),Z2019,Z3613,(R u79 Z543 79)⟩,⟨(R u82 Z1007 82),Z2228,Z3914,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1826 98),Z3177,(R u65 Z238 65)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2053,Z3735,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z4038,(R u18 Z1094 18)⟩,⟨(R u96 Z1421 96),Z2700,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u79 Z335 79),Z1898,Z3317,(R u79 Z335 79)⟩,⟨(R (R u78 Z720 78) u80 80),Z2109,Z3808,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u78 Z2365 78),Z4108,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2756,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1948 98),Z3536,(R u1 Z421 1)⟩,⟨Z922,(R u98 Z2161 98),Z3875,Z922⟩,⟨Z1218,Z2446,Z4140,Z1218⟩,⟨(R u63 Z1566 63),Z2897,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1778,Z2998,(R u65 Z129 65)⟩,⟨(R u79 Z551 79),Z2031,Z3641,(R u79 Z551 79)⟩,⟨Z1023,Z2256,Z3928,Z1023⟩,⟨(R u82 Z1328 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u98 Z1838 98),(R Z3201 u61 61),Z300⟩,⟨(R u78 Z651 78),Z2057,Z3762,(R u78 Z651 78)⟩,⟨(R u82 Z1113 82),Z2329,Z4045,(R u82 Z1113 82)⟩,⟨(R u96 Z1437 96),(R (R Z2726 u55 55) u61 61),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1906 34),Z3333,(R u79 Z343 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z2116 u97 97),Z3830,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1182,(R u78 Z2370 78),Z4114,Z1182⟩,⟨(R u96 Z1528 96),Z2783,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1982 u55 55),Z3542,(R u65 Z446 65)⟩,⟨Z950,(R Z2193 u59 59),Z3883,Z950⟩,⟨(R u96 Z1226 96),Z2460,Z4157,(R u96 Z1226 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2906 u119 119) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1735 98),Z2912,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u78 Z492 78),(R (R Z2005 u111 111) u119 119),Z3578,(R u78 Z492 78)⟩,⟨Z970,(R u123 Z2210 123),Z3901,Z970⟩,⟨Z1247,Z2499,(R (R Z4165 u60 60) u124 124),Z1247⟩⟩,⟨⟨(R u1 Z213 1),(R Z1794 u97 97),(R u127 (R u123 Z3055 123) 127),(R u1 Z213 1)⟩,⟨Z571,Z2043,Z3686,Z571⟩,⟨Z1052,Z2283,Z3939,Z1052⟩,⟨(R Z1363 u59 59),(R (R Z2671 u50 50) u60 60),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z319,Z1867,(R (R Z3226 u125 125) u128 128),Z319⟩,⟨(R u79 Z659 79),Z2065,Z3786,(R u79 Z659 79)⟩,⟨(R Z1151 u55 55),Z2343,Z4056,(R Z1151 u55 55)⟩,⟨(R Z1470 u61 61),(R (R Z2747 u119 119) u125 125),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z353,(R u34 Z1924 34),Z3349,Z353⟩,⟨(R u18 Z894 18),(R u34 Z2131 34),Z3841,(R u18 Z894 18)⟩,⟨Z1211,(R u63 Z2385 63),Z4129,Z1211⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z2802 u114 114),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1746,(R (R Z2938 u59 59) u61 61),(R u1 Z100 1)⟩,⟨Z528,Z2011,Z3594,Z528⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),Z3909,(R u82 Z997 82)⟩,⟨(R Z1283 u81 81),Z2525,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),(R u127 (R u123 Z3062 123) 127),(R u65 Z232 65)⟩,⟨Z618,Z2047,Z3719,Z618⟩,⟨(R Z1072 u81 81),(R Z2302 u61 61),Z4025,(R Z1072 u81 81)⟩,⟨Z1370,(R (R Z2695 u114 114) u124 124),Z1370,Z1370⟩⟩,⟨⟨(R u79 Z331 79),Z1892,(R u63 Z3266 63),(R u79 Z331 79)⟩,⟨(R u78 Z716 78),(R Z2089 u33 33),Z3803,(R u78 Z716 78)⟩,⟨Z1158,(R u78 Z2359 78),Z4103,Z1158⟩,⟨(R Z1494 u95 95),(R (R Z2752 u119 119) u125 125),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z377,(R u98 Z1942 98),Z3397,Z377⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3866,(R u82 Z910 82)⟩,⟨Z1215,(R u63 Z2396 63),Z4136,Z1215⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z2880 u55 55),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1766,Z2965,(R u65 Z126 65)⟩,⟨(R u79 Z544 79),Z2020,Z3620,(R u79 Z544 79)⟩,⟨(R u82 Z1008 82),Z2230,(R (R Z3916 u60 60) u124 124),(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),Z2594,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1827 98),Z3196,(R u65 Z239 65)⟩,⟨(R u79 (R u78 Z646 78) 79),Z2054,Z3739,(R u79 (R u78 Z646 78) 79)⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z4040,(R u82 Z1103 82)⟩,⟨(R u96 Z1425 96),Z2706,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z336,(R Z1900 u97 97),Z3319,Z336⟩,⟨(R (R u78 Z721 78) u80 80),(R Z2112 u97 97),Z3809,(R (R u78 Z721 78) u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2367,Z4110,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2776 u50 50),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1949 98),Z3538,(R u65 Z434 65)⟩,⟨Z934,Z2170,Z3880,Z934⟩,⟨(R u96 Z1222 96),Z2456,Z4153,(R u96 Z1222 96)⟩,⟨(R u63 Z1568 63),Z2898,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1779,Z3010,(R u65 Z130 65)⟩,⟨(R u79 Z555 79),Z2039,Z3642,(R u79 Z555 79)⟩,⟨Z1025,Z2262,Z3930,Z1025⟩,⟨(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z303,(R u98 Z1839 98),Z3220,Z303⟩,⟨(R u78 Z653 78),Z2059,Z3763,(R u78 Z653 78)⟩,⟨(R u82 Z1115 82),Z2330,(R (R Z4048 u60 60) u124 124),(R u82 Z1115 82)⟩,⟨(R Z1444 u124 124),Z2732,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1910 34),Z3335,(R u79 Z344 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2117,Z3835,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1185,(R u78 Z2371 78),(R (R Z4122 u60 60) u124 124),Z1185⟩,⟨(R u96 (R u78 Z1529 78) 96),Z2787,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1983 u55 55),Z3543,(R u65 Z447 65)⟩,⟨Z953,(R Z2195 u59 59),Z3884,Z953⟩,⟨(R u96 Z1228 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4158,(R u96 Z1228 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2907 u119 119) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
