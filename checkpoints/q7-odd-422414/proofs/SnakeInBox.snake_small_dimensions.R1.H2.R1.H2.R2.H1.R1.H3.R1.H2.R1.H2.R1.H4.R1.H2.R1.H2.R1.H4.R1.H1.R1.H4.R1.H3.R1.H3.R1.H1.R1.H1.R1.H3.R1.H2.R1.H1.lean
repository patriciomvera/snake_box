import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2001108 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 94905178124558541550600218) (lf 1990771) (lf 17314168838)) (node (lf 5972893719) (lf 14027399367) (lf 974911) (lf 5972893719)) (node (lf 126455515512999) (lf 6241820755) (lf 3514795) (lf 126455515512999)) (node (lf 8855301943827497320616) (lf 108203214782563847118798918) (lf 1294366) (lf 8855301943827497320616))) (node (node (lf 43432789811215) (lf 106115557187765) (lf 68727597867093) (lf 43432789811215)) (node (lf 12550643867) (lf 119860593524939) (lf 3482023) (lf 12550643867)) (node (lf 58827831877675) (lf 14094483606) (lf 3441009) (lf 58827831877675)) (node (lf 1482805) (lf 136904835915945) (lf 126456051843126) (lf 1482805))) (node (node (lf 97316510998665) (lf 4362592315) (lf 13872496543863466164280) (lf 97316510998665)) (node (lf 17044242358287) (lf 8707854109071898132620) (lf 3522863) (lf 17044242358287)) (node (lf 15906218155) (lf 990912328639266970) (lf 3416479) (lf 15906218155)) (node (lf 101717107859607) (lf 68727060930667) (lf 128656685744206) (lf 101717107859607))) (node (node (lf 10537345173) (lf 12953559217) (lf 68727329366109) (lf 10537345173)) (node (lf 160532187676712) (lf 132505178595533) (lf 3547567) (lf 160532187676712)) (node (lf 96218677297294) (lf 995415378645057692) (lf 128652524994576) (lf 96218677297294)) (node (lf 106115288719513) (lf 7584211051) (lf 133056342933606) (lf 106115288719513)))) (node (node (node (lf 110512261243017) (lf 103366643826842) (lf 111830139851395719213367346) (lf 110512261243017)) (node (lf 972878684850667668) (lf 14564335817) (lf 2072825) (lf 972878684850667668)) (node (lf 7046897705) (lf 14832804051) (lf 3342691) (lf 7046897705)) (node (lf 63225878454323) (lf 127008828350631) (lf 136350046027806) (lf 63225878454323))) (node (node (lf 43433863667727) (lf 139100906021045) (lf 139104664576181) (lf 43433863667727)) (node (lf 14698143899) (lf 6241787981) (lf 3375377) (lf 14698143899)) (node (lf 129204361732267) (lf 1549287205720621080) (lf 3391859) (lf 129204361732267)) (node (lf 12685058227) (lf 1925227) (lf 1523770) (lf 12685058227))) (node (node (lf 936845489248256140) (lf 4228341815) (lf 136904835801273) (lf 936845489248256140)) (node (lf 10671538318) (lf 100949364644900102929432590) (lf 3424567) (lf 10671538318)) (node (lf 15906349229) (lf 1810525) (lf 3383707) (lf 15906349229)) (node (lf 100617260679318) (lf 68726792478765) (lf 128657491050586) (lf 100617260679318))) (node (node (lf 30238650343447) (lf 1679561) (lf 14020088513050138345532) (lf 30238650343447)) (node (lf 12081004712) (lf 132505178546321) (lf 3408207) (lf 12081004712)) (node (lf 62126769446959) (lf 6376087583) (lf 1245208) (lf 62126769446959)) (node (lf 136901614280857) (lf 7449960551) (lf 133056611369066) (lf 136901614280857)))) (node (node (node (lf 1155085) (lf 35738222026797) (lf 134156727894194) (lf 1155085)) (node (lf 32437673631771) (lf 15638012041) (lf 2040001) (lf 32437673631771)) (node (lf 12416589993) (lf 16443482325) (lf 3211625) (lf 12416589993)) (node (lf 133602945179827) (lf 127008761233574) (lf 105564793733166) (lf 133602945179827))) (node (node (lf 113811198828687) (lf 106115557138589) (lf 8121147507) (lf 113811198828687)) (node (lf 121508719730843) (lf 15906480331) (lf 3178789) (lf 121508719730843)) (node (lf 128654538801323) (lf 14564270233) (lf 3375481) (lf 128654538801323)) (node (lf 16443220149) (lf 109412288176133265261412394) (lf 113262583201856) (lf 16443220149))) (node (node (lf 1466517) (lf 4228309023) (lf 8389615675) (lf 1466517)) (node (lf 2080579601) (lf 114363102445710) (lf 3359035) (lf 2080579601)) (node (lf 91277957943850287122169870) (lf 139103053766869) (lf 3506559) (lf 91277957943850287122169870)) (node (lf 66524279136281) (lf 139104396091627) (lf 1884262) (lf 66524279136281))) (node (node (lf 100615985504407) (lf 1630279) (lf 16980484285) (lf 100615985504407)) (node (lf 56628540153895) (lf 63228026200147) (lf 3293523) (lf 56628540153895)) (node (lf 97318524526737) (lf 194620672491619) (lf 119857237147676) (lf 97318524526737)) (node (lf 136901614182553) (lf 7449927727) (lf 138554572243056) (lf 136901614182553)))) (node (node (node (lf 112161729937549) (lf 68723570860077) (lf 2007157) (lf 112161729937549)) (node (lf 50029859659787) (lf 120410416455883) (lf 3187075) (lf 50029859659787)) (node (lf 15637881001) (lf 14497235142) (lf 3342701) (lf 15637881001)) (node (lf 12550856883) (lf 66527500754985) (lf 102266795671606) (lf 12550856883))) (node (node (lf 113261375897743) (lf 139100905971869) (lf 7986896951) (lf 113261375897743)) (node (lf 990895282651873420) (lf 14027432077) (lf 3326245) (lf 990895282651873420)) (node (lf 4094042157) (lf 104576584825608357357961242) (lf 3187075) (lf 4094042157)) (node (lf 93696104730989123407855638) (lf 129758144512170) (lf 131954281152576) (lf 93696104730989123407855638))) (node (node (lf 1466523) (lf 4362575921) (lf 8255266907) (lf 1466523)) (node (lf 4362313753) (lf 62127843434569) (lf 3506491) (lf 4362313753)) (node (lf 97318524510351) (lf 139103053766813) (lf 102264245534736) (lf 97318524510351)) (node (lf 94298575369917379513745432) (lf 132507057627309) (lf 2031736) (lf 94298575369917379513745432))) (node (node (lf 1302679) (lf 15503843527) (lf 1007727) (lf 1302679)) (node (lf 127005875314855) (lf 16309248211) (lf 3473755) (lf 127005875314855)) (node (lf 106114751766673) (lf 16242229475) (lf 102265185058846) (lf 106114751766673)) (node (lf 33539064422427) (lf 13577312605488510795824) (lf 33539064422427) (lf 33539064422427))))) (node (node (node (node (lf 1122313) (lf 94905178124557991190806554) (lf 67627817787491) (lf 1122313)) (node (lf 119309428007049) (lf 14564270279) (lf 909407) (lf 119309428007049)) (node (lf 126456052383911) (lf 6241853525) (lf 3162467) (lf 126456052383911)) (node (lf 8855234388183685070992) (lf 108203214782563847118798886) (lf 128653464518686) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 106115557187757) (lf 68727597867061) (lf 43433863553039)) (node (lf 14698127515) (lf 128656686547147) (lf 3514795) (lf 14698127515)) (node (lf 32438747488267) (lf 1777753) (lf 3457393) (lf 32438747488267)) (node (lf 4094074931) (lf 1117024664621465768) (lf 131953610063926) (lf 4094074931))) (node (node (lf 114910844559497) (lf 4362592311) (lf 13872496543863466033208) (lf 114910844559497)) (node (lf 86441664369572064459407374) (lf 1695823) (lf 3309875) (lf 86441664369572064459407374)) (node (lf 12685025453) (lf 120960977617050) (lf 3441021) (lf 12685025453)) (node (lf 101167352135846) (lf 62129722712141) (lf 131955220676686) (lf 101167352135846))) (node (node (lf 14295441557) (lf 12953526449) (lf 14020088513050675347548) (lf 14295441557)) (node (lf 1417385) (lf 114912858316945) (lf 3195205) (lf 1417385)) (node (lf 1450033) (lf 1135028616763703452) (lf 131951059927056) (lf 1450033)) (node (lf 101717107875993) (lf 7584211047) (lf 136354877866086) (lf 101717107875993)))) (node (node (node (lf 109962438246537) (lf 103366643761306) (lf 111830139851395719213236274) (lf 109962438246537)) (node (lf 7969822186296669536392) (lf 14027399305) (lf 2072817) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 16443416787) (lf 3359079) (lf 12416524455)) (node (lf 63225878470707) (lf 127558852821190) (lf 138549069316126) (lf 63225878470707))) (node (node (lf 96217938927759) (lf 103916399599773) (lf 134706483601589) (lf 96217938927759)) (node (lf 120409073901723) (lf 7315529805) (lf 3490079) (lf 120409073901723)) (node (lf 129205167038635) (lf 16711885013) (lf 3424627) (lf 129205167038635)) (node (lf 16443154611) (lf 67627280850987) (lf 128655343566906) (lf 16443154611))) (node (node (lf 936845489248256136) (lf 4228341807) (lf 8389615731) (lf 936845489248256136)) (node (lf 2080612377) (lf 100949364644899552838074382) (lf 3473719) (lf 2080612377)) (node (lf 8707709976289488486540) (lf 68725718605853) (lf 3408255) (lf 8707709976289488486540)) (node (lf 1515577) (lf 68727060930637) (lf 131956025983066) (lf 1515577))) (node (node (lf 30238650327047) (lf 1745097) (lf 16980549853) (lf 30238650327047)) (node (lf 1368103) (lf 1080978823360118984) (lf 3457359) (lf 1368103)) (node (lf 62125695688721) (lf 6375989279) (lf 86871887822876) (lf 62125695688721)) (node (lf 106115288604825) (lf 7449960527) (lf 138554169589866) (lf 106115288604825)))) (node (node (node (lf 95118293082253) (lf 35738222026781) (lf 134156727763122) (lf 95118293082253)) (node (lf 50029859676187) (lf 1663051) (lf 1974465) (lf 50029859676187)) (node (lf 11879653513) (lf 14832803989) (lf 3359083) (lf 11879653513)) (node (lf 12550840499) (lf 1908841) (lf 1425454) (lf 12550840499))) (node (node (lf 95668115996815) (lf 106115557073053) (lf 8121147495) (lf 95668115996815)) (node (lf 846763051944411276) (lf 13758980237) (lf 3195173) (lf 846763051944411276)) (node (lf 128655344107691) (lf 16711884953) (lf 3424633) (lf 128655344107691)) (node (lf 9002857885867424759956) (lf 109412288176132714901618730) (lf 1572928) (lf 9002857885867424759956))) (node (node (lf 1269911) (lf 4228243487) (lf 8255332459) (lf 1269911)) (node (lf 4362330137) (lf 113813011087502) (lf 3391803) (lf 4362330137)) (node (lf 91277957943850287122137102) (lf 121510733455517) (lf 3539327) (lf 91277957943850287122137102)) (node (lf 66524279119897) (lf 132507057873101) (lf 1917034) (lf 66524279119897))) (node (node (lf 10671562903) (lf 56630151028807) (lf 16980353213) (lf 10671562903)) (node (lf 30239724199943) (lf 185825116192851) (lf 3211609) (lf 30239724199943)) (node (lf 106114751783081) (lf 194621209362531) (lf 1277980) (lf 106114751783081)) (node (lf 9150418326558640242840) (lf 7449731119) (lf 136355683172466) (lf 9150418326558640242840)))) (node (node (node (lf 112161730035853) (lf 68723570860061) (lf 68727597867123) (lf 112161730035853)) (node (lf 50031738740763) (lf 129206509478091) (lf 3293443) (lf 50031738740763)) (node (lf 15637749897) (lf 118761350283414) (lf 3285391) (lf 15637749897)) (node (lf 133603213631667) (lf 66528037642313) (lf 105565330604086) (lf 133603213631667))) (node (node (lf 1187857) (lf 139100905906333) (lf 7986798647) (lf 1187857)) (node (lf 990895282651824268) (lf 15906611405) (lf 3359023) (lf 990895282651824268)) (node (lf 7315365933) (lf 104576584825608357357895706) (lf 3219847) (lf 7315365933)) (node (lf 93696104730989123407757334) (lf 129758144315562) (lf 136352327729216) (lf 93696104730989123407757334))) (node (node (lf 1728667) (lf 4362543153) (lf 8255266875) (lf 1728667)) (node (lf 4362313745) (lf 62127843434513) (lf 3522875) (lf 4362313745)) (node (lf 96768768688294) (lf 139103053717661) (lf 113259361976336) (lf 96768768688294)) (node (lf 106115288719541) (lf 1135039063399416012) (lf 2064508) (lf 106115288719541))) (node (node (lf 1499287) (lf 126457663258823) (lf 1007711) (lf 1499287)) (node (lf 127005875364007) (lf 1794259) (lf 3490139) (lf 127005875364007)) (node (lf 132503030833297) (lf 16242262243) (lf 105563719991326) (lf 132503030833297)) (node (lf 32439015923739) (lf 13577312605488242360368) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 92919001391241) (lf 103916399648939) (lf 64329148424243) (lf 92919001391241)) (node (lf 828746454143238280) (lf 15638012103) (lf 778303) (lf 828746454143238280)) (node (lf 1384489) (lf 7852466261) (lf 3195235) (lf 1384489)) (node (lf 1466419) (lf 108203214782563847118569510) (lf 131951999451166) (lf 1466419))) (node (node (lf 25840603750411) (lf 106115557187741) (lf 136905641320629) (lf 25840603750411)) (node (lf 120409073885339) (lf 128657491869899) (lf 3547567) (lf 120409073885339)) (node (lf 58827831894059) (lf 66526426865689) (lf 3482023) (lf 58827831894059)) (node (lf 4094107701) (lf 1117020816129196200) (lf 136351656640566) (lf 4094107701))) (node (node (lf 792713258540826760) (lf 4362592303) (lf 13872496543862660726840) (lf 792713258540826760)) (node (lf 10671571094) (lf 100949364644900102929465414) (lf 3359031) (lf 10671571094)) (node (lf 15906250925) (lf 120960977551514) (lf 3539325) (lf 15906250925)) (node (lf 101167352135830) (lf 62129722712109) (lf 138552290541646) (lf 101167352135830))) (node (node (lf 99516339658901) (lf 106115490054320) (lf 14020088513050675347516) (lf 99516339658901)) (node (lf 1482921) (lf 114912858284177) (lf 3227973) (lf 1482921)) (node (lf 62125695688749) (lf 1135028616763637916) (lf 138548129792016) (lf 62125695688749)) (node (lf 136901614297241) (lf 7584211023) (lf 138553901154406) (lf 136901614297241)))) (node (node (node (lf 109962438312073) (lf 102816283967642) (lf 133605898215603) (lf 109962438312073)) (node (lf 972878684850667656) (lf 15638143177) (lf 2072769) (lf 972878684850667656)) (node (lf 11342766217) (lf 14832836821) (lf 3424615) (lf 11342766217)) (node (lf 1378164162030895155) (lf 127558852821158) (lf 100067235512366) (lf 1378164162030895155))) (node (node (lf 113810124972175) (lf 139100906021037) (lf 1135043461982863572) (lf 113810124972175)) (node (lf 14698373275) (lf 14027432139) (lf 3522847) (lf 14698373275)) (node (lf 129205167055019) (lf 14564368537) (lf 3539315) (lf 129205167055019)) (node (lf 12685090997) (lf 109412288176133265261609034) (lf 136351925076026) (lf 12685090997))) (node (node (lf 936845489248239752) (lf 4228341791) (lf 8389615723) (lf 936845489248239752)) (node (lf 2080612369) (lf 114363102478534) (lf 3522871) (lf 2080612369)) (node (lf 1433647) (lf 68725718556701) (lf 3441023) (lf 1433647)) (node (lf 35737953558553) (lf 68727060930605) (lf 136354072559706) (lf 35737953558553))) (node (node (lf 12282175639) (lf 1745101) (lf 16980549821) (lf 12282175639)) (node (lf 30239724216359) (lf 1080978823225868432) (lf 3490127) (lf 30239724216359)) (node (lf 62126769446929) (lf 1859683) (lf 100066027552796) (lf 62126769446929)) (node (lf 136902151184553) (lf 7449960495) (lf 133057014022256) (lf 136902151184553)))) (node (node (node (lf 112710479126669) (lf 68723839311931) (lf 1099011914909499570) (lf 112710479126669)) (node (lf 50031738724379) (lf 58829979639883) (lf 138555110064320) (lf 50031738724379)) (node (lf 15637815465) (lf 14564352199) (lf 3391851) (lf 15637815465)) (node (lf 133603213615283) (lf 66528037642343) (lf 126455514972206) (lf 133603213615283))) (node (node (lf 113260302041231) (lf 139101174472877) (lf 8121147447) (lf 113260302041231)) (node (lf 990878240020267148) (lf 14832771277) (lf 3260709) (lf 990878240020267148)) (node (lf 128655344124075) (lf 1117012018828214424) (lf 3449251) (lf 128655344124075)) (node (lf 31339772796951) (lf 129207851638955) (lf 126456722931776) (lf 31339772796951))) (node (node (lf 1466519) (lf 1581121) (lf 8255332443) (lf 1466519)) (node (lf 4362330129) (lf 1712209) (lf 3440955) (lf 4362330129)) (node (lf 91277957943849737030778894) (lf 139103053766861) (lf 86871082516496) (lf 91277957943849737030778894)) (node (lf 66524816023577) (lf 139104127639757) (lf 1966192) (lf 66524816023577))) (node (node (lf 12282175639) (lf 13893181639) (lf 139104664395965) (lf 12282175639)) (node (lf 56628540203047) (lf 16309199059) (lf 3359067) (lf 56628540203047)) (node (lf 106114751783057) (lf 133606435250403) (lf 95668115193886) (lf 106114751783057)) (node (lf 1531963) (lf 13577312605488510992464) (lf 138554706460786) (lf 1531963)))) (node (node (node (lf 1171471) (lf 68723839311901) (lf 66528306159701) (lf 1171471)) (node (lf 10671595675) (lf 129207314784459) (lf 3350935) (lf 10671595675)) (node (lf 1400875) (lf 14497235094) (lf 3375473) (lf 1400875)) (node (lf 16308953267) (lf 66528037642281) (lf 113261912113206) (lf 16308953267))) (node (node (lf 82209907429028706310520840) (lf 9298023808194401697964) (lf 2039929) (lf 82209907429028706310520840)) (node (lf 1302559) (lf 14832738445) (lf 3440943) (lf 1302559)) (node (lf 11879686315) (lf 104576584825607806998102042) (lf 3375485) (lf 11879686315)) (node (lf 93696104730988573316399126) (lf 129207784521898) (lf 1687630) (lf 93696104730988573316399126))) (node (node (lf 1728691) (lf 11806208975238779568176) (lf 8255135803) (lf 1728691)) (node (lf 4362280977) (lf 62127843418129) (lf 3375425) (lf 4362280977)) (node (lf 96768768688270) (lf 139103053652125) (lf 1179664) (lf 96768768688270)) (node (lf 101717107974297) (lf 1135037413930401964) (lf 128658296356966) (lf 101717107974297))) (node (node (lf 12282224791) (lf 5973352521) (lf 1007679) (lf 12282224791)) (node (lf 100067236446375) (lf 1990867) (lf 3539291) (lf 100067236446375)) (node (lf 106114751733905) (lf 1892455) (lf 113260301500446) (lf 106114751733905)) (node (lf 94905178124558541550665770) (lf 16175177905) (lf 94905178124558541550665770) (lf 94905178124558541550665770))))) (node (node (node (node (lf 110511187435657) (lf 103366643826858) (lf 111830139851395719213367378) (lf 110511187435657)) (node (lf 972861642219094152) (lf 13490512009) (lf 14093861976347205419070) (lf 972861642219094152)) (node (lf 3825606697) (lf 14564368595) (lf 3309923) (lf 3825606697)) (node (lf 32439284441139) (lf 108203214782563297027211302) (lf 133051511095326) (lf 32439284441139))) (node (node (lf 25840603750407) (lf 103916399665309) (lf 139104664576213) (lf 25840603750407)) (node (lf 12550660251) (lf 1679437) (lf 3383707) (lf 12550660251)) (node (lf 102816082665643) (lf 66526426767385) (lf 3359091) (lf 102816082665643)) (node (lf 12416622771) (lf 1117024664621220008) (lf 119859250413626) (lf 12416622771))) (node (node (lf 936828446616682632) (lf 4362592287) (lf 16712114393) (lf 936828446616682632)) (node (lf 10671571086) (lf 100949364644900102929465358) (lf 3408183) (lf 10671571086)) (node (lf 12684992653) (lf 120410617757850) (lf 3359103) (lf 12684992653)) (node (lf 101167352037526) (lf 68726792478797) (lf 1785946) (lf 101167352037526))) (node (node (lf 1237015) (lf 178126521466952) (lf 14020088513050675216444) (lf 1237015)) (node (lf 1482925) (lf 132505178579089) (lf 3342661) (lf 1482925)) (node (lf 62125695688745) (lf 6376087631) (lf 100065759117336) (lf 62125695688745)) (node (lf 106115288703129) (lf 7584210991) (lf 131957099724906) (lf 106115288703129)))) (node (node (node (lf 5033517067) (lf 1548349) (lf 134156727894226) (lf 5033517067)) (node (lf 1269787) (lf 14564270217) (lf 2040049) (lf 1269787)) (node (lf 15637749927) (lf 16443449557) (lf 3457383) (lf 15637749927)) (node (lf 102816619602099) (lf 127558852591782) (lf 102266258800686) (lf 102816619602099))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 1135043461982617780) (lf 113811198713999)) (node (lf 1286173) (lf 14832738507) (lf 3277089) (lf 1286173)) (node (lf 102266259734699) (lf 16711885001) (lf 3252619) (lf 102266259734699)) (node (lf 16443187381) (lf 109412288176133265261609002) (lf 138550948364346) (lf 16443187381))) (node (node (lf 1269909) (lf 4228309039) (lf 8389615707) (lf 1269909)) (node (lf 4362330141) (lf 114363102478478) (lf 3211577) (lf 4362330141)) (node (lf 91277957943850287122169894) (lf 68725718491165) (lf 3473791) (lf 91277957943850287122169894)) (node (lf 66524816023607) (lf 13429788193594314162220) (lf 138553095848026) (lf 66524816023607))) (node (node (lf 1253527) (lf 14228750536) (lf 16980484317) (lf 1253527)) (node (lf 56628003282983) (lf 1728595) (lf 3244369) (lf 56628003282983)) (node (lf 106114751783085) (lf 63229100089443) (lf 102265050841116) (lf 106114751783085)) (node (lf 136902151184537) (lf 7449927759) (lf 136355548954736) (lf 136902151184537)))) (node (node (node (lf 112711552966797) (lf 68723570860085) (lf 133605831098546) (lf 112711552966797)) (node (lf 32437673615371) (lf 50033081278475) (lf 3162371) (lf 32437673615371)) (node (lf 12416524425) (lf 14161600663) (lf 3457387) (lf 12416524425)) (node (lf 16308936883) (lf 66527500755017) (lf 131953073193006) (lf 16308936883))) (node (node (lf 113261375783055) (lf 139101174472861) (lf 7986896999) (lf 113261375783055)) (node (lf 990895282651873428) (lf 15906513101) (lf 3309861) (lf 990895282651873428)) (node (lf 1417261) (lf 104576584825608357357961290) (lf 3539321) (lf 1417261)) (node (lf 93696104730989123407855654) (lf 129758144512202) (lf 128655746220096) (lf 93696104730989123407855654))) (node (node (lf 1728663) (lf 4362575929) (lf 8255332411) (lf 1728663)) (node (lf 1946361873) (lf 62127843434573) (lf 3473723) (lf 1946361873)) (node (lf 97318524510375) (lf 121510733389981) (lf 100065222246416) (lf 97318524510375)) (node (lf 66524279021593) (lf 139104396091597) (lf 1982578) (lf 66524279021593))) (node (node (lf 12282224791) (lf 15503794375) (lf 1007735) (lf 12282224791)) (node (lf 127005338443943) (lf 1745107) (lf 3391835) (lf 127005338443943)) (node (lf 132503030849681) (lf 15705358563) (lf 100066161770526) (lf 132503030849681)) (node (lf 33539064487979) (lf 13577312605488510992432) (lf 138555109113976) (lf 33539064487979)))) (node (node (node (lf 25840603766799) (lf 68723570810909) (lf 66528306159669) (lf 25840603766799)) (node (lf 102815008792731) (lf 129207314800843) (lf 3449251) (lf 102815008792731)) (node (lf 32438747504683) (lf 14497136790) (lf 3408241) (lf 32438747504683)) (node (lf 16308986035) (lf 13282160193960348811304) (lf 1490998) (lf 16308986035))) (node (node (lf 97316511015049) (lf 9298010295745849426076) (lf 13872496543863466164312) (lf 97316511015049)) (node (lf 2080595991) (lf 15906480269) (lf 3457327) (lf 2080595991)) (node (lf 12684992683) (lf 120960977617098) (lf 3391869) (lf 12684992683)) (node (lf 101717107957927) (lf 1941613) (lf 126457662455886) (lf 101717107957927))) (node (node (lf 945853788618670228) (lf 12953559225) (lf 2072701) (lf 945853788618670228)) (node (lf 1297071878934036496) (lf 12396576851988690042896) (lf 3522881) (lf 1297071878934036496)) (node (lf 96768768655502) (lf 1135028616763703500) (lf 126453501706256) (lf 96768768655502)) (node (lf 106115288719529) (lf 1135039063399170220) (lf 131956831289446) (lf 106115288719529))) (node (node (lf 1253401) (lf 7047159881) (lf 974943) (lf 1253401)) (node (lf 1035927981531660455) (lf 16309248211) (lf 3318163) (lf 1035927981531660455)) (node (lf 132504104607889) (lf 61029942616163) (lf 119857371365406) (lf 132504104607889)) (node (lf 94905178124558541550665754) (lf 1085497268139327664) (lf 94905178124558541550665754) (lf 94905178124558541550665754))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e62ae816b0b25 0x17ee1f183e50b7d 0xf9c2ca802f0abd 0xa24137455f87c6) (w 0xb4c14082ce8bfb 0x180621983808bff 0x16562ef83e70b29 0x16541f183f10b2d)) (q (w 0x142e2a4850a8b2b 0x14d425e459789ba 0x1bc18e46038a1a 0x17441ca85d88c0b) (w 0x18262a484dc8c0f 0xb3a305c0530411 0x183e017860d85c6 0x14ca26fc4a509bd))) (q (q (w 0x34c2c046118a6a 0x18561ba838a8c27 0x9ba30bc2fd0641 0x152425d46198662) (w 0x914121858c8c37 0xe54219843e8c3b 0x188602a84168c3f 0x129e2538547090d)) (q (w 0x151a311c5490a61 0x142c29846258a92 0xf8c1ca861f0702 0x152426846278866) (w 0x18a603980c889a3 0xe1c287c4a10a1d 0x189631285308c57 0x187c1f1862d890e)))) (q (q (q (w 0x182425d462f8866 0x182631184c48977 0xe9a311c29f067d 0xbe419f4631821e) (w 0x18d615685fc8c67 0x152428e463785a2 0xb9413745478a8e 0x6740e242e585c6)) (q (w 0x72231dc06d0c73 0x18f60ce84170712 0x53a256c4a50959 0x66c0e2463f81ea) (w 0x186e30d851c8c83 0x31a2a8c551090d 0x722321c0c900a6 0x15ea322c38701d6))) (q (q (w 0x169a323c59b04a2 0x1662324c45908b6 0x177a325c2410486 0xb4a326c3e107d2) (w 0x10d42d046378c6e 0x10ec2f145a18866 0x16022d0c5a10b4a 0x5422d2c5c706d2)) (q (w 0x3542ae464f824a 0x914120858e81ab 0x19460e781b68b1f 0x1192329c1af085d) (w 0xfda211c423042e 0xc7a32ac167073a 0x1392144c2810512 0x1cc06244e58a5e))))) (q (q (q (q (w 0x195e01880c68a5f 0x13b2275c52509d5 0x127c26444ed8a02 0x196612485788993) (w 0x16ba27ac54909e9 0x13622d7c5a7089e 0x150426944d98946 0x136626c84fa89a7)) (q (w 0x139a32dc4f50a79 0x197625c8267093a 0x121a32fc2790599 0xcb430c454d8a9a) (w 0x198625084be8c33 0x6ea262c5490989 0x9342bd46638c12 0x14942a746658482))) (q (q (w 0x54c25fc487097e 0x130625284c08ccf 0x9ba334c0fb0391 0x150429f435586aa) (w 0x128e25184aa8cd7 0x167c2d981cf0bb1 0x19b622584668957 0x1276070849d0971)) (q (w 0x12e61058059040d 0x90c2bb466f824e 0x19ce053852e8ce3 0x16ea33ac24f0b21) (w 0x176233bc59b086a 0x71233cc59f086a 0x19f6062867b80b2 0xee233fc0790189)))) (q (q (q (w 0x2a4062468186ea 0x13de2a084f68d07 0x19242d5845d0b91 0x15ec12285748b57) (w 0x91c1298590848b 0xe541c24245848a 0x19261b785d28b23 0x24c2e346858bae)) (q (w 0xf641ff46878ae6 0xbdc18e43d985c2 0x179a345c32d0d13 0x81a346c3e907c6) (w 0x712347c221031e 0x148a348c06d0332 0xfb42e944a18942 0xd2c2e345238b26))) (q (q (w 0x144a349c5730bb6 0x1a5629885138a92 0x1a5e10d81250401 0x7ce07180e703e5) (w 0x149a295c5350a55 0x144c29e45278a92 0x1a6629884448a93 0x14cc233849f0a85)) (q (w 0x14ce03c8682893f 0x150e2de83670b8d 0x42588539092d 0x3342ae468381c2) (w 0x1a6e20d8588819b 0x552294c5410a51 0x1dc062469d824a 0x1a86147800a8d3f)))))) (q (q (q (q (q (w 0x234dc69b0b15 0x147a24bc499092e 0x182422244998cd6 0x4f4099451f8376) (w 0x1a8e06585688c13 0x312252c4a509b5 0x8542d844db80ae 0x1a9e268853c8d4b)) (q (w 0xee2354c66d03fe 0x1112355c11d077e 0xf441dc46ad872a 0x16f41b585808d5f) (w 0x1ac62d2829f06d7 0xcfc1a8c35106a9 0x2b417d834686ab 0x32e06585728d67))) (q (q (w 0x1ad630c806f0635 0x1604068c0d10ab9 0x1ae605683428d6f 0x135c35dc5250a2d) (w 0x1af60c581fe89af 0x135e1d884d70401 0x54228ac5410a29 0x2a42e6461b8c36)) (q (w 0x1ab623f86ac8b9b 0xd1a35fc3c108d1 0xf041fc46c185f2 0x143629a850c8d87) (w 0x14d6080810b0389 0xb4a1c2c6030709 0xc34137460384f2 0xad4144831d0d8b)))) (q (q (q (w 0x1b1e029831c8513 0x1b2613d82830639 0x1b2e0e480590189 0x402366c0fd0719) (w 0x14d40e446cf8216 0x1dc06280590a6b 0x1a0e0c386828da3 0x11d623a81b1085d)) (q (w 0x722369c36d0821 0x14c06446d58336 0x197632e80e08daf 0xd8e1b1826d06c9) (w 0xb321b2c311081d 0xabc1a146d9853e 0x66c20b46db868e 0x121c31284428dbb))) (q (q (w 0x1b7e218841b0c4b 0xcdc370c4f70a95 0xf041d646e3890e 0x32372c44d07c2) (w 0x45e08b86e7850e 0xb7c13384e509dd 0x145c29284f885bf 0x13be24485d889cb)) (q (w 0x9e419044f98bb6 0x149601680c88a2f 0x1ba620c81850825 0x152a375c54b090d) (w 0x14fe243853f0a82 0x139c133454188c6 0x152e29e846489cf 0xc72376c2510b19))))) (q (q (q (q (w 0x1f406446ef80f6 0x1bce02a831c8de3 0x12942a946f58826 0x1be624382030def) (w 0x154c266c4e10999 0x7fa270c4870372 0xc3c37946fb8436 0xc6237ec40f082e)) (q (w 0x1ec0e246ff84f6 0x151e2a384868e03 0xe42300c3950c01 0x80a318c38b0c62) (w 0xdb41c042038136 0x1c0e04d833a8703 0xc6419080750669 0x1c1e1b6840e8e0b))) (q (q (w 0x103c20b81ab085d 0x13ee28084fa8357 0xeda280c6f7090d 0x14040ff42a18542) (w 0x15d637685748a03 0x1b8624386e10671 0xc62376c2250411 0x157c2fd46f784f2)) (q (w 0x11d618884748abf 0x1a2a211c4510845 0x90c328468b80de 0x1a5e22886968ca3) (w 0x382000c49b0001 0x12cc070449b8962 0x12ce25a80e08963 0x99a070c4b701c1)))) (q (q (q (w 0x154c243426789c6 0x121e2a78486896b 0x141225bc5390a05 0x14ec25844e38a76) (w 0x99e29d82668963 0x13c2259c51b0965 0x13fc00044f189fe 0x13fe1f386548003)) (q (w 0x1a5a281c4350ca1 0x25437d45058496 0x14e613e865c8a37 0xe5e1cb83990cb9) (w 0x834104813f0261 0xfe62a383f88a77 0xd92261c0010985 0xc2c20b43658612))) (q (q (w 0x23c063430b8822 0x151e27b86ea818f 0x105a2a7c2ef0e0d 0x27433f455386da) (w 0x195617784128ca3 0x154e0c282ef0aa5 0x80234bc1850da5 0xf041fc46d38d4e)) (q (w 0x146c202833887f3 0x5041ef440588ce 0x127e24f84428df7 0x10c420d834b043a) (w 0x1a54372421d88aa 0x187e20d836f0c3e 0x197234ac0670191 0x4021e5c3cd0796))))))) (q (q (q (q (q (q (w 0x25420243cd83be 0xd2c19c44058696 0x13c05c47078126 0xa5419b47098176) (w 0xfac14a86e28e17 0x1c36039831c8dc7 0x1c3e1ad835d04dd 0x1c4621884550aa1)) (q (w 0xc6228cc49d0a31 0xce2389c31f00ae 0x141a38ac08f05de 0xbce1b982f309e2) (w 0xeda278c3750355 0xbd4207471786ea 0x1d418f4427884e 0xf4c14e83b68e33))) (q (q (w 0x1c7613b83188e37 0xe32354c18b0d51 0x822142c391050a 0xabc15040a5814a) (w 0x83238bc3750e2e 0x16c1a2471f833e 0x1c8e17e831c8e43 0x1c961ab835304dd)) (q (w 0xedc1de82bb0df5 0x1c9e18386348df7 0xcbe197832b04dd 0x17f618682b50bf9) (w 0x101a394c721067d 0x722203c54d0a56 0xac419f472b8332 0x86c202472d8576)))) (q (q (q (w 0x1cbe1838622880b 0xd12398c141025d 0x15c18f47338e4a 0x1cba39ac6f704f2) (w 0x1c84311472f861a 0x18c02f429f853e 0x19b620d866c80c7 0xd82302c2ef0c09)) (q (w 0x3c41c1472184d6 0xabc36240f18732 0x1bbe17e86ee8733 0x1cde17f80ad068d) (w 0xb32306c29b0c19 0xefc1ff47398536 0x1cf620c84128e77 0x145a39fc0570ded))) (q (q (w 0x18c23a0c05b00a6 0x822318c38b051a 0x13641004743833e 0x1d1e25282008e8b) (w 0xe0a3a4c0710191 0xacc00c474b86da 0xace04a83388033 0xf2a3a6c12d0419)) (q (w 0x1b0a3a7c39b073a 0x113435f46c387c2 0x1c0e22e87028d7f 0x103a3a8c29b0c1d) (w 0xc1e1ba830f060e 0x58237dc71b0df5 0x81a0b0c15f0c12 0x165c1c14609832a))))) (q (q (q (q (w 0x12408986e68b2f 0x8c407446e7808e 0x1094208471b8466 0x11f424f4425832a) (w 0x153c37244818902 0x153e07b815a893f 0x33e2b980cf0b01 0x15a23a9c5a50146)) (q (w 0x7360e684ab0666 0x17523a9c7530b65 0x106431387558926 0x176420b841306da) (w 0x175c20d86a88eaf 0xd442ed821b0eae 0xa642ec87290692 0x11ec24286190666))) (q (q (w 0x1d042e88059011e 0xdac190827504e2 0xbec029831d0646 0x2b42d480a30ae6) (w 0x47436943518b4a 0x1a8a354c3bb08ce 0x16042b9875306a2 0xd462cf85a50146)) (q (w 0x1afa1a0c0530681 0x141610d85050d4e 0xe0a369c30d0685 0xd042d247538a1a) (w 0x1d5e16683418bfa 0x188c36c85fd0631 0xe4c075851e8db3 0x104a28fc38b0722)))) (q (q (q (w 0x74428f837b00aa 0xc3c19585690bb2 0x1b6423f8485065a 0x1ec2cf832300ce) (w 0x145c2d282790dee 0x3ac331432b86d6 0x17641c781d10886 0x1064137832f051a)) (q (w 0x121436084130532 0x167c191806708fe 0x15a402a874100f6 0x9e437b832b00de) (w 0x147e1b585170b4a 0x9bc14c83410cbd 0x147c1bd838b051a 0x145c37b86d90656))) (q (q (w 0xcae2d2836b04f2 0xdac18c87570641 0x4740ad85928683 0x144c0dd83b301ea) (w 0x111429b8531099a 0xa341d2810f022a 0x11fc24184850726 0x176419185d108f6)) (q (w 0x62c35c85a88717 0x19c23f84850372 0x167c19785d903a2 0x18642b4832100f6) (w 0x16941b583410532 0x176a222c319061a 0x110c2ea841b0916 0x131428fc5310d5a)))))) (q (q (q (q (q (w 0x1114191853788fe 0x167c19785d903a2 0x18642b4832100f6 0x175c18c83410532) (w 0xcac2e8836b0b4a 0xffc30f85d4888b 0x4fc0ac85db07ba 0x1ae4104820d08e6)) (q (w 0x3d40c585930b52 0x15429b81bb0372 0x111431b863500a6 0x12142eb86850716) (w 0x174c19585d108fe 0xa4c03383230db2 0x167c19785d903a2 0x18642b4832100f6))) (q (q (w 0x16941b583410532 0xc841bb86210632 0xcac2d2836b0db2 0xddc20c86a88683) (w 0x16a420b84130436 0x1c942b980ad00b2 0xcfc04785db0692 0xa6436d872d06aa)) (q (w 0x9d4195847b090a 0xe2e2d2836b0682 0x1ac439786c70d81 0x9d41c5826f0b4a) (w 0x1bf21eec36b0682 0xe2c13783dd06ee 0xdac1a082750656 0x164369831c8717)))) (q (q (q (w 0xd4c06543dd80aa 0x169434585690b02 0xe1c285851e86a7 0x7140e481cb01d6) (w 0x1764222c47f0906 0xd4418e8323065e 0xf741a9834300a6 0x9b42eb82710b4a)) (q (w 0xcac2e8838b0d0a 0x1b1c1a343538682 0x16941a986b10e5e 0x1bec311435386d6) (w 0x123c2ec43dd8532 0x1a142eb8271088a 0xe2c1bc835507ba 0xd4402c832b0ba2))) (q (q (w 0xd1c029831d0646 0x9d41a9826f0532 0x11162d2836b0682 0x1afc29e850b0c89) (w 0x16a410d84450baa 0x14c056805906a2 0xcfc1a487250ae6 0x9c423f8483068e)) (q (w 0xf7434285d30bb6 0xd4c137829906aa 0x16941bc834104ea 0xcac2e8838b06d6) (w 0x1b0c092861a84eb 0x169417d82748533 0xc4299854284eb 0x1e413a432b84ea))))) (q (q (q (q (w 0xcae19582750192 0xcfe1688727063d 0xc821a0c3c908c9 0xbe420b43518d92) (w 0xd5607d81c686a7 0x9d403c87410189 0xf340e4436b8a86 0x1f40628059038a)) (q (w 0xe2e13a836b0656 0xc840a982710709 0x74016805b0bf2 0x121403c8643018a) (w 0x3d42a1847f0906 0x1244303832b0b26 0xe2c2cf84930baa 0xcae13a836b0ba2))) (q (q (w 0x36e2ae80db0ae5 0x324062802d013a 0x16cc2a1827500f2 0x7342cf432b8656) (w 0x37606e855c839b 0xdae1de8731076d 0x9d613a85330655 0x53a176c2b505d9)) (q (w 0x62c0db432b8982 0x180c19f8516870b 0x12ec0a7433f84f2 0xe3e13c838e8717) (w 0x70a1e6c277063d 0x17420e1c1c700aa 0x15c20943dd81ea 0x61c10b81fc888b)))) (q (q (q (w 0xf04232447b8492 0xee415883bc88ff 0x8c01485548563 0x15f400f855a8907) (w 0x19d42cd44838906 0x93c2bb44858c3a 0xf742cf44bb84a6 0x16c4014857a87bb)) (q (w 0x147e32c85768a17 0x14de128824d0b31 0x16a225dc4bb0ae9 0x150e2cf82490ce6) (w 0x3a228fc5370a3d 0x12ec28f85378cde 0x79c0f5825f0a86 0x91c33844bb83c2))) (q (q (w 0xc8c18e451f8c8e 0x120439e85868a87 0x15fc2a1834b043a 0x6fc10680ad00b6) (w 0x162c2b5815b0382 0x83c116822b027e 0x9140e5853701d2 0x19942bc81e303ba)) (q (w 0x15ec28f81e50b12 0x50c33741c18976 0x77412281c101d2 0x19942bc851f03c6) (w 0x49c07441c18976 0x79612385b283c7 0x836208830b0ca5 0x70625d81e50381)))))))) (q (q (q (q (q (q (q (w 0x16ca081c10302b5 0xc408041e58976 0x87606281c08203 0xe32122c3750721) (w 0x42c0ad439186ea 0x1cc10e44818222 0x29c2cc421d8382 0x79412182410382)) (q (w 0x29c2d44241843a 0x7043a482408487 0x1c407d83508977 0x7240e080310482) (w 0x904038805900b6 0x1c60e0821d0976 0x8740e080a70b1d 0x90a038c07103ca))) (q (q (w 0x4020e0c5930496 0x3ec0e041018a2e 0x1bc4085810106a2 0x1f402d80590392) (w 0x15b2080c07d018a 0x155c062809d01ae 0x159c321802b00f2 0x404125858d00e2)) (q (w 0x14241b940718492 0xa541624101893a 0x1c603885a88383 0x190a0f2c2fd06a1) (w 0x29c33f421d8056 0xa8a038c0710483 0x6a121c3470db6 0x6e022804b0572)))) (q (q (q (w 0x12e2c082510b3d 0x894132424b8482 0xb1605082088547 0x90a1a3c4190ca9) (w 0xaa429c424389b6 0xfd409c8107034a 0x41e1fb846508c6 0x4e607181330901)) (q (w 0x21a0d2c39507ed 0x117415942a9800e 0x120614a833a8567 0x1c4a174c2e904dd) (w 0xa341d344bb84f6 0x1126224811909b7 0x1852284c125075d 0xe32146c28d0506))) (q (q (w 0xe9c36643a18742 0x105a29bc0e30252 0x1144243453985fa 0x155e17e81aa8a87) (w 0x114c1b7862b090d 0x926124859e8ab7 0xc722b3c0770d95 0x8cc132456d80b6)) (q (w 0x43c0af457582f2 0xa1c005410f822a 0x35606a85808aef 0x193a2bcc2b70775) (w 0x3542d9458787da 0x16261b4870281ab 0x1c1a23dc45108f5 0x113c28d436986d2))))) (q (q (q (q (w 0x3c621a80f08a37 0x14220e6c2550399 0x2a4121450988b6 0x90e22c86e28153) (w 0xa622adc3e90ab5 0x1154202429987da 0xda62278368880b 0x1b7a284c3ed0a11)) (q (w 0xd9c121458b8896 0x156e21b855a8487 0xc2e185842f0821 0x1a7a2c6c1db01d1) (w 0xa141d3458f813a 0x133c0ec4285871a 0x9342c041d98962 0x17941ca85f6849b))) (q (q (w 0x12c603b867c874f 0x934038824d0492 0x93603884b08493 0x16f2267c12f0771) (w 0x32216dc55d05b6 0x86c33645998056 0xee415883de8b4b 0x17841ca85f287bf)) (q (w 0x185603b867a8bcb 0x1a3a30dc0710389 0x71230ec0e70262 0x66c106461f80ea) (w 0x139627283b28c47 0x11020c7c18f01d1 0x4b425c462b872a 0x1afc24c86c28c6b)))) (q (q (q (w 0x5e40be818e8933 0x190e0cd82068c6f 0x1b12322c2230971 0x191e18e83210506) (w 0x193e07d80530391 0xee232ac1990e01 0x63a32cc3df028a 0x63e0e281c701f2)) (q (w 0x14fe225853f0cd9 0xd1e19c834708cd 0x154425384fb0a7a 0xb541644467889e) (w 0x14fe218853e8593 0x198e09681730a9d 0xb2a0dcc18b0371 0x3a2332c71109da))) (q (q (w 0x3d42ce466f83be 0x2442b8459d8b7e 0x4941f684d68ae3 0x171a26bc24908b6) (w 0x15c2338c5bd052a 0x4740ad45718136 0xe1612483848ce7 0x15ae04a809b0ad5)) (q (w 0x12d20e0c3eb0381 0x191c1a1432b8656 0x150a33ac2f90db6 0x1641a945438492) (w 0x1406124850086a7 0x189c13880530641 0x106424585d509f2 0x11ac1b682f90686)))))) (q (q (q (q (q (w 0x11742e384510bb6 0xc8c1a984570bae 0x11ac17c83430d8e 0x11742e384570bae) (w 0x19d21a9c4510bb6 0xbe4209805900aa 0x115c2eb845d0b8e 0x67c2d4435386a6)) (q (w 0x16c3a6446b86a6 0x3d42cb825c8c4f 0xddc313859302d2 0x11ac208841306da) (w 0x11dc23c847d06fa 0x122c2ea83950b66 0x12ac2cf845f09f2 0x11b41078489091a))) (q (q (w 0x972235c3530b52 0x164c0b480f50716 0x174c1dc811d025a 0x11ac2eb837908a6) (w 0x11f41be820f08e2 0x16cc1a985a908f2 0x12ac2cf848b0baa 0xe0a1c5c489091a)) (q (w 0x184428684410806 0xfda201c47708f2 0x12f4290814f0d56 0xde422985d30806) (w 0x11e423e837d0bae 0x5a422f84f9072a 0x122c2ea848d0b66 0xdb41dc85d28807)))) (q (q (q (w 0xfdc1c183bf0756 0x6dc26584a10a1e 0x11f408e8207030a 0xd4c2d4847708f2) (w 0x12ac22f84f9072a 0x16cc0b4838b0912 0x3d424585d5091a 0x106434b43ab8b3e)) (q (w 0x143422085030706 0x53c25e86110992 0x5a407a84030756 0x16cc23b847908fa) (w 0x13e424585d5072a 0x1234255859f08be 0x2b43a1414f8912 0x116422985c70bae))) (q (q (w 0x53c2c986350ba6 0x53e1a985a90716 0x171c2eb82ff0db9 0xea422c845306ee) (w 0x71408580e88707 0x14c114822d0392 0x174c096874d0972 0x15a2114c1990706)) (q (w 0x184a116c58101a6 0x71403bc56900ee 0x16cc0a781990d22 0xe0e1a985a9091a) (w 0x1b3c395806d00ed 0x16cc0a782290706 0xd4c2d4837d091a 0x19bc095864280db))))) (q (q (q (q (w 0x194a03bc25f03b6 0xed420b414f861e 0x2b439b82ff0e3e 0x171c2eb85d3033e) (w 0x176c227844b089a 0x1b61a985a900da 0x8a61dc83fd0cb1 0x16f202ac0550889)) (q (w 0xc3c21643538052 0x91e12385808707 0x1702129c2530b01 0x14221c5c3f307da) (w 0x44c0c043ab8782 0x56a0c0c049008e 0x1bca1dcc207037e 0x1d1419d43fd80ba))) (q (q (w 0x9d4253440388ba 0x112c3168440885b 0x11ae21684dc888b 0x15e32080570db9) (w 0x15a236c0fb0385 0x141c1b940578c46 0x2840c9820888e3 0xe34087828488ef)) (q (w 0x11e607581c2821f 0x14ba23ec19f0589 0xbfc35c44bd813a 0x132e35d83ae85ff) (w 0xfe622683e107f1 0xe8204bc097092d 0x132c2a143a181ee 0x13e622883e10782)))) (q (q (q (w 0xeea281c7470969 0xd1a283c3d30536 0x125a1a3c66b09ee 0x115c35e449780d6) (w 0xbb416745098492 0x6c413242ed8bfe 0x55406081bc8a1f 0x3b404b849a8183)) (q (w 0x11ec060821901e6 0x133426086f903fa 0x92422884b5094a 0x3cc07686828183) (w 0x9720dec11f0246 0x94000447b89ba 0xa542c44001804e 0x4f40a283ba804b))) (q (q (w 0x51617382e8804f 0xf3a173c12503f9 0x1a342ee42e98a32 0x113c2e443cf8c9a) (w 0x130c0c64519889a 0xd1e2278346831b 0x130e226844b0bd1 0x14861f583e10b85)) (q (w 0x16fa148c2910015 0x174a2cbc3f307e2 0x5c40ae45bf889a 0x140f8808a8b93) (w 0xfc407a86668117 0x11642e941f18876 0x17a60c285008bbb 0x70a2ffc4510b9d))))))) (q (q (q (q (q (q (w 0x4c05c41c381f2 0x184e00a80b48173 0x17fa05cc23b0171 0x64430f423b88ba) (w 0x62c28041dd83ba 0x11642f545ff8872 0x21a28cc5190b9e 0x170a189c30d0626)) (q (w 0x1222e7c5c10782 0x2d2311c163003a 0x80a0a3c23d028e 0x13942c44203824a) (w 0x118a272c3ed024a 0x114c2f546278cb6 0x18b607e82848bd7 0x157416d80230531))) (q (q (w 0x115c2ff40238b7a 0x8ee11d85ae8533 0x3362c080cd0ae5 0xa12240c4590901) (w 0x173c23445af837e 0x5e413245c58b8a 0x15e1ba80568bff 0x130e26185eb0be9)) (q (w 0x10342f5c631063d 0xc7a206c51704f2 0x45e0068117051e 0x1782136c26d0669) (w 0x17ca2f0c4310866 0x162c2f645f3886e 0x9e42f545ed8be2 0x9e4318873e8bd7)))) (q (q (q (w 0x17842f985e28be3 0x178e2f685ee8bc3 0xcd22f6c4a70d31 0x17be18e83210506) (w 0x8322f9c3950bd9 0x66c16245af8b5e 0x42608481d88beb 0x9940c1813d0451)) (q (w 0x106c23f413d8e36 0x76603080848307 0x1a4223fc3c10a81 0x4ac25c463183c2) (w 0x18dc305818e8257 0x12e611282650aea 0x18ba2ffc2230bfd 0xdd42d7460b8836))) (q (q (w 0x124145800c8b5f 0x1f430d400d808a 0xa2e1138476808b 0x8020ffc24903fd) (w 0x9240fe42018492 0x11de124851a83fb 0xe1228dc2490b0d 0xd9c0e043858872)) (q (w 0x6e621c81b88383 0x100a173c45b05cd 0x92412e44038492 0x7c612781f08b0f) (w 0x1392101c4590405 0x92437c445988ba 0x140e124850289cb 0x1992202c2490809))))) (q (q (q (q (w 0x924011461b86ce 0x18de1ba840e8047 0x6e2300c3e30c01 0xf8c0d241b98492) (w 0xd9e1b38480834b 0x80a173c24905cd 0x50407442038492 0x12060c281fe8283)) (q (w 0xe9a321c4050b8d 0x14fa1d3c5ed0b16 0x17642eb85db0d26 0x7c23c81528c9b) (w 0x17540a6855d0bf2 0xe6c16e865c803f 0x3ec142414d873a 0x175430585d085bb))) (q (q (w 0x170a1cdc5db0bae 0x11e62fd85df07de 0xe9e2f683a70bc9 0x170e2e883ef0b79) (w 0x17ca1d3c3a70bc5 0x60c2e945e387c6 0x130c2eb85d50bb6 0x1c603882528307)) (q (w 0x176c20d86070889 0x17842eb85d50bb2 0xddc30e830a888b 0x66402245e58336) (w 0x175c3218572808b 0xc941e581068be7 0x41e0eb81d3064e 0x12720e9c5f10bd5)))) (q (q (q (w 0x139c27f8183043e 0xc941a7851d0a7a 0x4dc23f84a7064e 0xf0420d84310b16) (w 0x15cc2eb856901d2 0x70a09bc4c30ba6 0xa4c319418383be 0x141426b83490d26)) (q (w 0x174c10d80910782 0x70e2b985a90b02 0x75e10d809103fd 0x70e2ed81c30ba9) (w 0xc841c4814f0829 0xbf42b386ef033a 0x3442b4414f80fa 0xc9638e826e843f))) (q (q (w 0x16920a7c14f0961 0x61410143278696 0x4ce099815a869f 0xf2e2d484570bad) (w 0x10562d4845b0ba5 0x116e2e884330bb1 0x71c13880eb0b21 0x127603a81e1063e)) (q (w 0x15a2261c09506cd 0x1c42224107820e 0x127408340718396 0x19ac28684a1020f) (w 0x1bac2a684870646 0x12c412984450736 0x181c036841b00e2 0x17542e885d70bb2)))))) (q (q (q (q (q (w 0x164c2f08493091a 0x12342ed84930b2a 0x63c03a86a280e3 0x16042b980cd0bfe) (w 0x18c425c821e831f 0x8220c7c581031e 0x4dc1c680a1037e 0x3a41c9812b06f6)) (q (w 0x7840ef825f0882 0x18440c781cb03b6 0x106c12082530a9a 0x17641f3844b0862) (w 0x176c24985d50bae 0x4ae2c98071091a 0x179403b807b0c81 0x185a03bc12b091a))) (q (q (w 0xc2c03d86d50712 0x66c03b80570c3a 0x17ca02bc48d0256 0x1de2d4858f0a66) (w 0x1d3c22081cb0e01 0x11940c28189069a 0x15cc10d81d70a7e 0x12d4252841b0baa)) (q (w 0x153430886eb0cd6 0x114412485d70862 0xcfc2de412b8b52 0x3ac0a9801d0052) (w 0x9940b1807b038e 0x7c2ba80e90462 0x175c21885430cc2 0x17541f382490bb2)))) (q (q (q (w 0x16f200fc1830b52 0x9c413c804d0592 0x7403d831f022e 0xc8c10f8013001a) (w 0x98c0f0862501d2 0x4ac00f81cb03b6 0x1c40c180770b02 0x13ac27d84a50cd6)) (q (w 0x150c2a884b50dd6 0x17642eb84310836 0x92424985d507ce 0x15c2c985a908a2) (w 0x18e2006c48d0bb6 0xc8c377401f80f6 0x10cc00f81cb0bc6 0x124c2ea85d90ba2))) (q (q (w 0x15c2d484510492 0x1c6006848d0bb6 0x16042b9863b0d45 0x1234038800d029e) (w 0x15d42fc802280ef 0x3e4206819101d2 0x174c03d81c7038a 0x8e2d485d50b26)) (q (w 0x64407485750279 0x1ec0e381c501f2 0x176c03b802306ea 0x12342498071001a) (w 0xadc1ed402380ae 0x45c02681350296 0x70c068801300f6 0x16342d7825f0ad2))))) (q (q (q (q (w 0x8c13181e103be 0x34038814f0b02 0x124c24680570b26 0x97c0f183b8801b) (w 0x19540ed826303be 0xc8c0834023801a 0x175c1cd84450836 0x129c29e851d0c0e)) (q (w 0xf8c124854d0a1a 0x174421984930baa 0x8c2d484510bb2 0x7e00f848d0bb6) (w 0x7e00f846d0019 0x1ec209830f0bdd 0x15e17e86ef033a 0x72c2e883e3088a))) (q (q (w 0x124c2ea801f03c2 0x8c2d48249091a 0x4a402b837a8047 0x8c07d82dd02b6) (w 0x98c0f081df01d2 0x124c006801f03b6 0x66403d8534801b 0x2dc11c80e8803f)) (q (w 0x14003870f0172 0xd641a1402380c2 0x224350808480e3 0x2e61c9873a80ef) (w 0x34602c805b082d 0x14e207cc36506bd 0x1ec30b4107833a 0xddc1b28556822f)))) (q (q (q (w 0x4d617e86fe8257 0x126209bc0790e45 0xf942f3413d82da 0x90c2c1416d8a42) (w 0xce20c1c57f0afa 0x90a0c7c2750136 0x1adc2b441918876 0x6fe01481f08333)) (q (w 0x157410a82db0279 0x4f62d985d50ba6 0x8542c4865b0d7d 0x171c2e986710b02) (w 0x100a0e1c5b30baa 0xa5413a80950436 0xd9c0fc86be838b 0x1aec27d853d0762))) (q (q (w 0x9242a18551094e 0x16120e3c2750782 0x119a012c5cb004a 0x76e13a82490bd2) (w 0xd7a0e2c1250389 0xcda0efc26904d6 0x49417383b30aa6 0x144c27a84d1052a)) (q (w 0x3742b441e184ea 0x10ec25f815481bb 0x3e20aac27501ea 0x3e638b83750576) (w 0xc4425284810825 0x11a41af85450612 0x8ec1a483bf0576 0xfbc2da41e383ea))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc33c41f18b62 0x8542c0809b03b6 0x7e60fa823b0692 0x13dc37586ef0ced) (w 0x15ec2db809b06ce 0x9241a481f90b62 0x9d424781f50476 0x63c26c820083f3)) (q (w 0x87e2c082018136 0x10cc2a3426b842a 0x16ec2da818f0593 0xeec08e826b0af6) (w 0xc241af82bb055e 0x7e407c86ff05de 0x7d411d82490692 0x9d4247813703be))) (q (q (w 0x16f41f585d283f3 0x47415783ba84d7 0x854100835f03c6 0x1bfc0f882ef0612) (w 0x160404d826b01f2 0x7d411d834903f2 0x124c2e3813703be 0x8542e241e38bb6)) (q (w 0x8542db41f18b62 0x1bac27b81db06ce 0x71a0fcc2750492 0x16e42db81c7852a) (w 0x76c0fc86a48403 0x6860d0842e83f3 0x5b6290816d0b81 0xb762e983c10ba9)))) (q (q (q (w 0x7c4100821508d2 0x8ec12486eb0cd6 0x7c613a816d03ea 0x1f418f814f04f5) (w 0x7c40ef81c30cf2 0x53e0f185c70692 0x7c610d809503b5 0x1bd20c1c18f0305)) (q (w 0x4dc2be818f05de 0x13dc2e785410832 0x9d4124816d0dd6 0x174c0e380248403) (w 0x1bac27b8201026e 0x5b40fa823b0492 0x3433c402584ea 0xd2401281c784ea))) (q (q (w 0x962e3814f03c6 0x9407c81df0269 0x53e04d81da804b 0x76e35f81e10a79) (w 0x70a0f0c2150b65 0x78c1a480f9026e 0xf0431383668403 0xeec08e821e85cf)) (q (w 0xc241af82bb055e 0xd240e186ff05de 0x78c09b81df0402 0xd9a0f1c1f50476) (w 0x78a100c6bf0cb6 0xd3c20841e383c2 0x116427e836d094a 0x87e04d829506ce))))) (q (q (q (q (w 0xc462ef843b0b45 0x171c012849103c5 0x26c2c040258bb6 0x5dc33941e383f2) (w 0xa542c9840301f6 0x16042e9809b043e 0x19e40ee842f04ea 0x16cc24a821501aa)) (q (w 0x7d411d84bd03c6 0xd8c1a485bd04d6 0x77c186833501f2 0x174a0eec5c7004a) (w 0x5b40f085d503b6 0x80401580c683b7 0x164c2ea813d0ba6 0x70c2e381e103b6))) (q (q (w 0x3e40ee848f0b7a 0x31e0fa823b0692 0x4f618684bd0669 0x17442c08433029d) (w 0x170c2ec81e1029f 0x8ec2e38349027a 0x940ef836303ea 0x8b42d9413d818e)) (q (w 0x76e38585828387 0x7360e584b10399 0x129c21d858f0b3d 0x5a40e6858709ba) (w 0x175406e821d0b26 0x17442e18215091e 0x9d419982490b66 0x31c09e823b06c6)))) (q (q (q (w 0x70a063c1f5004a 0x9409e80c70666 0x23c27b8366818f 0x1cc33c80c50dd6) (w 0x9d41f58335001a 0x174c2de82490922 0x4f624881c681bb 0x16042c484f70dd6)) (q (w 0xc34124834901ba 0x16f42e9829507d6 0x7d411d85c704ea 0x376063802503be) (w 0x1cc1a887150189 0x8406f41cd84ea 0x126c25784970186 0x6ac1b680f10966))) (q (q (w 0x85c10c829705de 0x53c04d8589031e 0x128c28681cd0b02 0x1bac2a8854d09ee) (w 0x17442e185d90b3e 0x8ec12485c70b7a 0x168403f825503ea 0x2bc19a8275001a)) (q (w 0xd8c0ef80f90922 0x3741a48025061a 0xa543724021818e 0x8601085da804b) (w 0x130c2b940c78916 0x254109840281bb 0x174c2b98671024a 0x33c2d940df84ea)))))) (q (q (q (q (q (w 0x16020a7c137019f 0x7362e986710b12 0xbbc0eec6210639 0x16ac124818283c7) (w 0x63c0ed418383ea 0x1c642b441db84ea 0x160438780d304ee 0x13dc37586790b66)) (q (w 0xd2419282ef03b6 0x9d41ad835d0492 0x13dc0f1818281a7 0x7d42d582490dd6) (w 0x34c1bb845b04ea 0x16ac01083490b7a 0x5b40a7813703ea 0x151a069c5c7018e))) (q (q (w 0x16ac12481cd04d6 0x21a0a7c27503ea 0x1c5a0c1c06100de 0x109c1b041cd88de) (w 0x76e38b83750576 0x63a0f1c2690e41 0xb24159418f88ba 0x9242ec85730ba2)) (q (w 0x820fcc27508ba 0xe040ee41cd839a 0x63c177831904e2 0x175430381370b02) (w 0x153427d850d0916 0x170c2e884330aa2 0x9241a485d9039a 0x9d422e80d30042)))) (q (q (q (w 0x5a412e40d38b8e 0x8424480d2826f 0x15cc351858081a7 0x8424680d2839b) (w 0x37e06f85b281a7 0x13dc2e980dd0b79 0x117412483490dd6 0x58c12e40dd84ea)) (q (w 0x4740e5815b09be 0x100c1aa80fb09fa 0x164c03a85d106ce 0x10cc33880950426) (w 0x15cc06f8679066a 0x17642e985bd0b66 0xc34124834903c6 0x5b406980dd04ea))) (q (q (w 0x1ba428040dd818e 0x84c17784330c5e 0x17540fc85d1012a 0x9242ec85b30ae6) (w 0x76c23c827508ba 0x31c191834901ba 0x3762e380d30042 0x1f40c284e10b3d)) (q (w 0x1064323841300ce 0x53c121862505de 0x16f422e82490692 0x19e203ec2750ba6) (w 0x16f41f2807d00ae 0x15e2ec856903aa 0xa342e884330bc5 0x18642b481d500ae))))) (q (q (q (q (w 0x17642d985d50e1e 0x31c06983230492 0x117401080dd06ba 0x8424685c704ea) (w 0x15cc06c85b280af 0x84244805680fb 0x145420c849e8043 0xa54375847f0486)) (q (w 0x5542cd405784ea 0x31e129850b0b6a 0x104a069c0210b51 0x3a42a7820505fa) (w 0x89c115848f08ea 0x3540bb80a10e86 0x3661b180d30482 0x27c06ec19f0a75))) (q (q (w 0x63418681a081bf 0x61407983190826 0xb2c27081bb04e2 0x160401480bf0132) (w 0x13ac177836701be 0x121c12184f70992 0x19e414a86eb0a9a 0x16f42e9859f0956)) (q (w 0xe2c2d484010692 0x146413a84850b26 0xa61b180d90042 0x66c2fa80b10a75) (w 0xd8c06c85a90052 0x4ac24785c70042 0x17440c8859e8053 0x6fc2c040998ba6)))) (q (q (q (w 0x2fe13a85d10b3e 0x14ba014c48f0051 0x124c014409f813e 0x1afa06cc4950053) (w 0x174c2ea80250a92 0xd2423e820f0bb6 0x962d485bd06da 0x11f411583a101d1)) (q (w 0x842d48025084a 0x961b180d90052 0x16a206fc2dd0bb5 0x2c406e40fb88fa) (w 0x8401285a901f6 0x11f2012c5c706c6 0x842d480dd844a 0xa8a012c363004a))) (q (q (w 0x37406c40fb83d6 0x3661b180210b52 0x26202bc0570ba9 0x2661bb840f05de) (w 0x144c1d8811d0e3d 0xb9c231808f0a7a 0xc441e080990832 0x5b428c829500ae)) (q (w 0x9042e985db0a3e 0x9401085a90b7a 0x41a010c3490052 0x1244012802106ee) (w 0x1bfa010c5c701b2 0x1c7a012c309061a 0x4b41b1847d0162 0x1672014c0d30042))))))) (q (q (q (q (q (q (w 0xffc0b1832b017e 0x31c0e785ed0726 0x167c2ec82750b2e 0x4d41918335013e) (w 0x176a02bc0250b42 0xeec08e8057089e 0xd7c15a82bb055e 0x77c0698363004a)) (q (w 0x3e401484850b26 0x37424a84930042 0x7a012c36301a6 0xa4012802101f2) (w 0x9040e1401f81a6 0x7c06981350666 0x12440ef802101f2 0x33a00fc5c7003e))) (q (q (w 0x11f2010c0d30482 0x7c01080d3045e 0x9613a86e08043 0x7e00f848d0041) (w 0x11da006c2750019 0x19b2010c3270d4e 0x30a014c1ff0d4e 0x9d419d405784ea)) (q (w 0x27e13a83388133 0xb1a058c2750679 0x9d42c540bf84ea 0x31e13a84e08187) (w 0x1532069c2750969 0x9d437540d984ea 0x3e613a855081bb 0x1392095c275090d)))) (q (q (q (w 0x9d4202412d84ea 0x53e13a855a826b 0x18ba0c6c275080d 0x9d42a0419184ea) (w 0x68613a853e8337 0x119a0dfc2750a01 0x9d427c41cf84ea 0x76e13a83f883ab)) (q (w 0x3020eec275068d 0x9d419540c184ea 0x7e613a850283c7 0xe9a100c2750531) (w 0x9d42f1420584ea 0x87e13a847e843b 0x17b2116c2750c99 0x5742c9425384ea))) (q (q (w 0x976197873484ab 0x1afa135c07b0d11 0x17f402642758692 0x12b40694277810e) (w 0x19ac06e405780ae 0xa66216847a852f 0x16ca13ac20f04e9 0x36c2d94247848e)) (q (w 0xedc15682a081b7 0x45608a83a28567 0x7720f8c34b03e1 0x4a42e441dd8696) (w 0xb2603080b4858f 0x152a093c1270c89 0xb2e22683c1085a 0x3e216ec0f702bd))))) (q (q (q (q (w 0x4c410342e789da 0xc261f8863e8263 0x66a186c2950161 0xe620cdc44b0836) (w 0xa0e16782d10506 0x372006c4910019 0xd0c2e34311848e 0xc96006824a8633)) (q (w 0x4b621c818b0259 0x1602193c4370bad 0x11542e3425184a2 0x22414786c48657) (w 0x284059428f810a 0xcd63a980d8865f 0x15e219bc6490ba1 0xb6c2ea4339855a))) (q (q (w 0x32e06585688677 0x15ca19ec45d0b8d 0x174c2ed85bd038a 0x71634985a90b8e) (w 0x15e05e825100ad 0x2f601886d70cad 0xab616982ad05a1 0x174a08bc279022d)) (q (w 0x33a13cc5d708a6 0x7ac132407180e2 0x8bc05242d182fa 0x82423982fe814b) (w 0x123405280cf0156 0x171a052c41504f2 0x176a052c0a50bba 0x29605280ab8b7e)))) (q (q (q (w 0xc220ebc45103ad 0x10cc10e4209849e 0xa622b8028843b 0x66a0aac3f102a9) (w 0x113c0f8419b8862 0x556127815483e3 0x87a117c3e10595 0x10f4102421f87c2)) (q (w 0x86610c8340840b 0x15ca127c0950ae5 0x176c2d485c703e2 0x176c22885a883e3) (w 0xc9c19b83348597 0x9e613c85d10bae 0x12e123800d0095 0x17640e88069018d))) (q (q (w 0x2da123c5810ad2 0x26c1864147828e 0x167c33c824685a7 0xbfe24881c2848f) (w 0x105a184c1290205 0x10ba186c2fd033e 0xb6c05f430f861e 0x76603781d8817f)) (q (w 0x160216dc6190305 0x1bc02f432786a6 0xcd6271851080bf 0x5061db81410779) (w 0x174219bc33d0b51 0x184197406d80da 0x45c1bb8416865f 0x8208bc19d05fa)))))) (q (q (q (q (q (w 0x15ac2b740218316 0x24e2b885a70126 0x2da19ec12503f1 0x14405a405380a6) (w 0x84c0fc434180b2 0x6743274095812a 0x3461ba80d0833b 0xd1e17a832d0639)) (q (w 0x15a217ac2f50df9 0x494104407d80fa 0xd3611086088697 0x6f60df81bd03f1) (w 0x9ba148c11b0521 0x70a146c307051a 0xaec1ff43078d16 0x5a412a434f856a))) (q (q (w 0x154391416982c6 0xe3408c828480ab 0xd24394869284ab 0xbf431e832086a7) (w 0x1a7c0e5861486b3 0x824000847086b7 0xdca1afc1250a36 0x38425b800102aa)) (q (w 0xd7c0b281670936 0x18da000c1250756 0x11402540e1888e 0x93432540458496) (w 0x1162d9804b008a 0x11412483250b51 0x12e1ce8100808b 0x4741a282750415)))) (q (q (q (w 0xf0437283af0526 0x59602281908203 0x59e218841b045d 0x6461f582e70381) (w 0x1b9a105c2450bad 0x91617182ad002a 0x3061f681250181 0x1aec0c581870001)) (q (w 0x34c09580c10982 0x28c05b400187da 0x61e20b85d68183 0xeb412184610319) (w 0xa54022812b0d76 0x7960f285d6849b 0x7fe04d821503fd 0x9d6278842b0c6d))) (q (q (w 0x175a156c6810bad 0x6542eb42e385f2 0x65e0cb85d6832b 0x175a173c4290bad) (w 0x103c2eb42f98822 0xd1620985d6864b 0x175a1afc3750bad 0x10041bd419f833e)) (q (w 0xbf617e85d686c3 0x175a1b1c40106f1 0x13c42eb41ab8356 0xd9e21385d686cb) (w 0x175a106c20d0bad 0x73c2eb430b8616 0xdce33a85d6839f 0x1782102c4010409))))) (q (q (q (q (w 0x100411643758802 0xde631b85d6845b 0x175a083c1070bad 0x18cc2eb401f803e) (w 0xe061c885d686f7 0x175a1c1c4010705 0x100413c41dd83ba 0x7c60f885d684f3)) (q (w 0x175a1c6c4010795 0xc342eb4117822e 0xd361a685d6861b 0x175a068c0d10bad) (w 0xa342eb435986b2 0x15602a85d6851b 0x175a17ac2f50bad 0x6742eb4347868e))) (q (q (w 0x38607085d6833b 0x9ba13ac2750bad 0xf3c23c81410536 0x2bc09a81f08283) (w 0x19ac27b84d30b52 0x1142ea83e501ba 0x2be2ed85c7089e 0x94a0f8c0450459)) (q (w 0xdbc265422d8646 0x31a095c4370256 0x9a413640c78316 0x9b602c834484a7) (w 0x171a0a1c1430479 0x2bc2b9423d849e 0xa5c35f40af8b7a 0xd6c09b424f87c2)))) (q (q (q (w 0x27a14bc3e708d6 0x1592049c6930126 0x27e2ac85610002 0x19c2063c38d018d) (w 0x7401580bf0a66 0xf8420a80f909da 0x16f42d482490ba6 0x3ac34a81ba817f)) (q (w 0xf8406c84c902c2 0x16a424982490baa 0x342cf85d3082a 0x175401880be82c3) (w 0x4f4120849302c2 0x12f41528352817f 0x83c12780bd0152 0x2ac2ed813d0ba6))) (q (q (w 0x2f419d40a9891a 0x9940b1817503b6 0x4f42e985d50152 0x15a424685db0396) (w 0x342cf85d903a2 0x92c2d440a9817e 0x124c05440bd8492 0x2a6248800d017a)) (q (w 0x106c31582850ba1 0x5d40cc40bd86c2 0x43c2e840bf82b6 0x17540b18159034a) (w 0xdb417c410f8bb2 0x2f405f811d075e 0x3ac24685db01be 0x184426485150376)))))))) (q (q (q (q (q (q (q (w 0x29403480d901ba 0x79c0d781a70ad2 0x2a42c0859f04a2 0x19e42e985d507c2) (w 0x72c24885d9001a 0x18ac20c8324817b 0x95410685d100ba 0x56c08e83af06da)) (q (w 0x3433c85d507c2 0x12340b781cb0bb2 0xebc1b6830a827b 0xc2a0acc48d023a) (w 0xbf41904161891a 0x56408181610712 0x6dc0dd818500ce 0x5bc0e5813d01d6))) (q (q (w 0x364264861101be 0x123405580dd0a2a 0x124433c80bd01d2 0x342cf80a904a2) (w 0x40e2e985d507c2 0x49c07583850b51 0x106c31585d1050a 0x1844264810306c2)) (q (w 0x12342ed80ab01b2 0x2a412880bd01d2 0x174c2ea83e10b3e 0x12442ec800d0cf2) (w 0x23c37640bd8396 0x57a065c0570196 0x91c0c280cb003a 0x15a4034867904a2)))) (q (q (q (w 0x40e006859f0b02 0x2a4081848d0155 0x12442e985d507c2 0x2f408581eb0222) (w 0xc2a05ec0bd0272 0xdb408782f90a1e 0x3ac05f811d03aa 0x74403481850376)) (q (w 0x17642c08569048e 0x364264848d0bb6 0x17541f0842d0a3a 0x342cf82510cf2) (w 0x69402583f6817f 0x9940fb816303aa 0x10640d88219045e 0x108c28e82f90616))) (q (q (w 0x12e1f0842d0a7a 0x1a0c18f839d0459 0x15c033806b036a 0x56c0ae8389003a) (w 0x1b0c0a6855c80cf 0x19c0b1817507ee 0x4840fd822f0842 0xebc007811d03ee)) (q (w 0x12c1b683770dca 0x37428a851d0b02 0x14f42ed85d90846 0x37c2cf8251085a) (w 0x2f424680ab0b52 0xf8400684910cf2 0x3e2e980a90baa 0x106410f834900a5))))) (q (q (q (q (w 0x3a403281b300ee 0x5cc0ba816f04c2 0x19e42ea848d0bb6 0x12e006859f04a2) (w 0x3a408e854f06ed 0x8c411981fd0616 0x15cc0258265041e 0x176c2c0800f03ae)) (q (w 0x167c12880d3094a 0x2ac2d480df017e 0x124433c80bd091a 0x2a42ea83e1001a) (w 0x26c18c400f8ba6 0x6fc02e80590692 0x16a41f0820f049e 0x65c074404b830a))) (q (q (w 0x12c132817302de 0x2ac2ed8581001e 0x174c2ea80bd091a 0x2a412884910cf2) (w 0xa12007c00d0b3e 0x4740ab83af06da 0x69407485d1069a 0xf840b1817302de)) (q (w 0x402025c5d90baa 0xc2c349836d015a 0x83c1108225049e 0x3c0cf804b04ca) (w 0x14f428e80df0bb6 0x2ac06e8515085a 0x124433c80bd091a 0x342cf80a904a2)))) (q (q (q (w 0x3e2e985d507c2 0x1b0c2e881d30675 0x9940b18175034a 0x3c1b08167041e) (w 0x2ac06f842d0a3a 0x176405e848d0bb6 0x17541f084910cf2 0x342cf82510ba6)) (q (w 0x302007c4930152 0xbd41b2404b8e4a 0x1cd42fe865e80a7 0x1ae22585da80cf) (w 0x18a054c2fd0639 0x145c2e8406385ee 0x17541f283e30b7a 0x2fe0718308817b))) (q (q (w 0x3ae137828d0799 0x14dc26780f701d1 0x122c29b40f78916 0x464042410184d2) (w 0xe0408080e90236 0x61c0cb805101ee 0x94c17e830d020e 0xac41ea84890152)) (q (w 0xd7c1b380eb04d2 0xd7c17e805281d7 0x2be33c80ae80a7 0x14c05482fd01c1) (w 0xb9c1bc40e181d6 0xa7435940eb84ea 0x406022815281ef 0x6ea081c04502a1)))))) (q (q (q (q (q (w 0x1140614107808a 0x43e022842c8187 0x362069c04501a5 0x11406e40d9808a) (w 0x3e602280f881bb 0x53a090c0450485 0x1140c64127808a 0x4f602281a08273)) (q (w 0x186a0a6c045039d 0x1140f1414f808a 0x54e022820482a3 0x920abc0450439) (w 0x1140cd4025808a 0x586022822e82b3 0x91a0c6c04504f1 0x1140004197808a))) (q (q (w 0x64602281908003 0x4da0b3c04502cd 0x11414b4137808a 0x31e02280c68337) (w 0x4aa0d0c045049d 0x11434e412b808a 0x6de0228298836b 0x18aa022c045013d)) (q (w 0x1ec1ac409f8866 0x4ae1f4812a80f7 0x9320a9c43102a5 0xe941ec41bb87d6) (w 0x158c0228554839f 0x7561718342808b 0x15b20ebc05b0169 0x1a2c13741db8106)))) (q (q (q (w 0xcac21b810e83c7 0x38c01381ce83ef 0x141c32f812f091e 0x9e14d826905c2) (w 0x3520e7c35f0419 0x31a0b7c17102de 0x15d20b8c1f50872 0xd120f9c00d03e6)) (q (w 0x17620d7c1af034e 0x176a0fac1d10922 0x123411f41fb891a 0x38424681c483fb) (w 0x86c0fd41c583ca 0x164c1f981c50402 0x324292802b0b7a 0x9042d4823d00f2))) (q (q (w 0x15cc06b855d0a66 0x15a4006859f0ca2 0x8601085728057 0x1e60618081018d) (w 0x14c402a8419013d 0xf8c0ab810f0646 0x14c2ea85d100da 0x14e2ec81c70926)) (q (w 0xb72040c2250c69 0xf8c2de85d1005e 0xcd41cf409f87ca 0x27c1bf837104fe) (w 0x14c420484410886 0x6e426384c50a52 0x1ac20d80c70316 0x12340e885db00a6))))) (q (q (q (q (w 0x41424881c70bb2 0x2042d483a90ad2 0x57204fc00f02ea 0x97430181d3076a) (w 0x16f42e8802f048a 0x17540b883e507c6 0x99417e81ae818f 0x12440f980e90462)) (q (w 0x7d406340c982ea 0x16a404f84930192 0x3c0ba80690102 0x167c0cc81cd0b02) (w 0x2060158569001a 0x133404fc3dd020d 0xb2c03c80d3039e 0x17640e885db0b52))) (q (q (w 0x160403482c50b3e 0x164c2ea83e70056 0x167c2b481c70102 0x3a40d38231001a) (w 0x42d4407983e6 0x174c0528131018f 0x8c413281a700f2 0x71c0f985db01d2)) (q (w 0x124c2ea8491091a 0x2042c9800d0b3e 0x27a03cc02b0b02 0x4c42d4409f86be) (w 0x17540cb8001030a 0x123424985db0156 0x174c2c08593001a 0x7b412f81c70a46)))) (q (q (q (w 0x43aa40a581c6 0x176c2e98581038e 0x16a420a823705fe 0x167c05282a304ca) (w 0x2042c9802b001a 0x27c18540a580f2 0x7440c2818b099a 0x71c2ec819701a6)) (q (w 0xbfc2c08069001a 0x15a401580810b26 0x8dc072800d0b3e 0xf9c3aa409f84ca) (w 0x16a411b82cb013e 0x2042c982a304ca 0x174204fc0a500f2 0xfcc1f885bd071e))) (q (q (w 0x133403680d28193 0x5c41c083dd020e 0x1b206bc0c9001a 0xc9a082c44b0702) (w 0x41c06583dd071e 0x34c0cb84cd030a 0x16a424685db020a 0x7b40e380c901ae)) (q (w 0x27c0e581190216 0x16040348079014a 0xac2b4800d0b3e 0x3a203cc0810b26) (w 0x27e0bc817d0516 0x35c266841501a5 0xf7408a80ff020e 0x164c2ea83e7001a))))))) (q (q (q (q (q (q (w 0x176a052c1c70b52 0x174c20a848d0002 0x340fa859e8197 0x32c2ea40d78ad2) (w 0xc5c10540cb8b52 0x29406580eb01c2 0x35c0b88491038e 0xf9c04f85a901fa)) (q (w 0x16042ea80e900d2 0x1e40bf817d02f2 0xac2b4800d0b3e 0xac0e680810b26) (w 0x15a015c02b0332 0x7ac0ec4057892e 0xaa2034c02b000a 0x76c13b40798662))) (q (q (w 0x3a400987090166 0x9940f3806f00c2 0x1a438d80690056 0xe0c141801e8103) (w 0x2cc1ae80590366 0xccc30c804b0e12 0x1c01f80410086 0x19403781d90112)) (q (w 0x1a401580e903ce 0x1a438d808102f2 0xbec1b485c68083 0xc8c27d831d05de) (w 0xb1a021c0c301f2 0x164c2de85d3005e 0x12e1f383e507c2 0x164a021c06b0085)))) (q (q (q (w 0x2ac2e9819f018e 0xbf40298345001e 0x1bc217804b0086 0x12342ea85db0d16) (w 0x72c006859f0926 0x9940f781c70bb2 0xac16880e902f2 0xb8c04985c68087)) (q (w 0x10c020857280a7 0xbf40d540438b02 0x1bc04640698d16 0xf9c07b81f08103) (w 0x5942e886630b26 0x174c04083230c32 0x17642ea841b02ce 0x12342ed823f00d6))) (q (q (w 0xac0f58005041e 0x10402180e90922 0x12c10040818926 0x15cc2ea85a90122) (w 0x167c04082230926 0x10c1078041001a 0x38405f404b8b02 0x3c246806f047e)) (q (w 0x1742040c00d02ea 0x1a4046c6070e96 0x3642e9850d055a 0xb2c0e38001037a) (w 0x4fc0a484910bb6 0x83c006859f046a 0x16042b985a90122 0x12c040859307ce))))) (q (q (q (q (w 0x7f401580410086 0xdea000c0430082 0x135c1a486930526 0x15cc2e980df0a0a) (w 0x1752034c5db0baa 0xb8c13640018002 0xd24349841903aa 0x20610781a102c2)) (q (w 0x24e03780ad06e5 0x2142af80510299 0xec037801b01c2 0x24c2e386930d0e) (w 0x140be85d5091a 0x124401581eb038e 0x2ac04085d28037 0x3a424881c70036))) (q (q (w 0x123411185d50bb6 0x10c10780410002 0x6249804b0b02 0x7741a282e30b8d) (w 0x71c04880dd0402 0x167c2c085730b52 0x6e2ed820f001a 0x232021c2ef00a5)) (q (w 0x47402183df01d6 0x6f40fc84fb0a1a 0xf9c03480f901b2 0x10e2d485d501ce) (w 0x6a42e883e30035 0x1bc13280e10362 0x10c2c98175001e 0x40f3800d0b3e)))) (q (q (q (w 0x71c24985d50056 0x16a410d80910922 0x12342ed85730b02 0xa7c2de400f8082) (w 0x171c1f285d30692 0x8410081670052 0x24410d800f0316 0x176c2c085a90bb2)) (q (w 0x167c2b98491091a 0x10424985d5001a 0x3c24682ca801f 0x7419f8326801f) (w 0x81c037811d0206 0x10241b6862c8037 0x164c072801b030a 0x36429580d30982))) (q (q (w 0x63408e82288037 0x174430383dd0412 0x34c260801b06c6 0xf9c0b1806b0836) (w 0x54200dc5d90b26 0x1bc070806d07ba 0x6541a68131023a 0x164c1f381c70036)) (q (w 0x9942ea816302ea 0x124411084930bb6 0x39c0f3800f091a 0xac006859f0002) (w 0x126c04b80568003 0x48c08f80ed01e6 0x34c26081030202 0x3940378076801f)))))) (q (q (q (q (w 0xac03281e70037 0x332010c001019a 0xa7c01a40298182 0x5cc086815f0266) (w 0xaa020c077010a 0x894020404380de 0xa4119804304be 0xa600080cd0056)) (q (w 0x174404d83e303f1 0x16042ea85a90b8e 0x10d401a811d071e 0x57c0ad823b041e) (w 0x123407d82650bb2 0x5cc248810d0236 0x342cf8077010a 0x4066802b0926))) (q (q (w 0x186418e40358086 0x2ec074805b002e 0xd40f5825f016e 0x4066802b0086) (w 0x992014c0290042 0x1060f580850226 0x5c16d85770d69 0x10c02d804101d2)) (q (w 0x33401580b70176 0x175200bc0210002 0x43c254803d02d6 0x1141c584830676) (w 0xafc1ff83bb059e 0x4600880190572 0xd1406482010b51 0x2d4047805b00b2)))) (q (q (q (w 0xc3c2ec84350022 0x44c04483330c32 0x4bc01981eb021a 0x164c006859f0e36) (w 0x8dc11d820f0052 0xa440018043044a 0x406680170466 0x212001c02b0042)) (q (w 0x5c021800304be 0x28c06640038056 0x2d400c87328023 0x1dc04280090022) (w 0xac119804304be 0x3040018001019a 0xe00080cd0006 0x10c0438287063d))) (w 0x33401587250662 0x4c0030002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12953305233),(1,120959232360596),(4,120409476546708),(6,1581239),(7,20273120532417840286892121383168630798),(13,828761847507353744),(15,121510666289266),(16,12953493662),(17,9334759651111194468489),(18,36876591425294127935930394),(19,8892389103253648261294),(21,1581208),(26,8043649712032262111380),(32,7121289982100834009236),(33,1581207),(42,16376332402),(47,945853788618694804),(49,959364587500806294),(51,127008425763018),(53,16912441459),(56,9335038905077034369178),(59,6789158507985220305040),(60,905307647808536721),(61,15503646834),(62,12886179992),(69,75263602025642968384438417),(74,302093036956004978156319883293),(76,12765696388745191309338),(84,14496743538),(87,623996742056066818919523336348),(88,12765696388194831515674),(92,1085481871217631337),(94,131955489423471),(95,8671005642625155195053),(97,4612231017211601027128),(100,127554489802799),(102,10604478608),(103,12886196380),(104,129208119681138),(105,237502699847790),(106,12886196368),(108,230905630081134),(109,12886179984),(112,129208119640178),(120,108203325463027739284398121),(124,235303676592238),(132,31736664204860319722733592),(135,227057339383918),(139,128656753483890),(144,4353913537139225280591),(147,517972787932479526),(149,4501523527323087593514),(150,36876480744811541320515610),(154,940939013525403965817992208413),(155,11806425149670160793647),(156,36876591452328371359072338),(158,4612231017211601059900),(160,594280740430493567530088857711),(161,9298023808194401697969),(162,132505379938449),(163,623988277804297955955510034580),(167,299616250183069514332228861966),(169,5111761500856814107760605793026104),(170,4501469454986473979918),(171,4501550551669362327608),(172,4612231017211601191004),(180,765690009562390577),(182,131957100494959),(183,97318524526750),(192,594274090083935937876026572940),(193,118757793144968),(195,124258908258418),(199,12765561280206010277919),(200,36876591411782778559782982),(205,453134113681315902990703886383),(206,1040432130981847154),(210,13577348635934797389872),(218,91277958146518317667762190),(219,36876591425279282448367664),(221,2535603293493599347488037953749071),(223,36876591425276533602140186),(224,12322906976431257542726),(225,12886196376),(235,990907927035543692),(236,101165607100552),(239,138553297944777),(240,105561505374267),(241,13691846809),(242,126457662849138),(248,76171477202652686336245820),(251,1860106500589863015),(252,36876591425276533602074650),(255,777464128104497187087668625439),(256,4243246565901516333082),(257,94904624852840169098043423),(285,138553096355963),(288,1532063),(307,216059672625224),(309,14497259703),(310,134154512719986),(315,547222695745580433061920735368),(321,995414828620832910),(324,121510129442966),(327,8154379716068944035988),(328,15637545097),(336,8707921672962785788108),(337,869297544769175709),(340,7969898747490334834833),(344,129207784546474),(345,8707921672962785812686),(356,990878240020308108),(361,856691383370994500845236084767),(365,112160723378312),(367,3099417838839076028432),(370,116562259992721),(372,37480832969660159670714408),(374,8855432564711244300430),(377,513466439257718867),(382,1728626),(387,14295761054),(392,15348555847324408922222),(393,995412625906122888),(403,113260301246479),(407,846779544820195468),(411,14631256187),(412,129206643695786),(414,302093036956077033001578782746),(416,120958292828300),(418,134154512908402),(419,117108257243250),(421,91277847448039477437923375),(423,1085495068377850032),(424,126457931743382),(426,1040432681274695830),(431,129208120270962),(433,15436898419),(437,1058470170803519662),(442,136354877857907),(450,11437499272096421175334),(455,127558852665510),(459,36573880323514957748928556),(460,121510599155912),(487,131957100691567),(510,1769651),(548,131957033476281),(594,3547451),(597,136352328237113),(605,126458334396616),(606,10671595673),(608,3547439),(614,3547447),(615,8707921672960638042284),(617,3416379),(619,32644945066126123295170586),(621,1117024664621359272),(631,2072696),(635,3416411),(637,3514715),(644,11585073225236054728730),(645,7600923336362504347663),(646,3449191),(650,3416427),(659,3383667),(660,3416435),(663,10671571097),(665,1794207),(666,1035928531555958934),(691,12282282143),(716,96217938968721),(742,1116980129165148250),(766,14832836817),(768,13208413754460270772294),(770,14496768083),(771,136354877808745),(774,1058459725644046478),(775,932357836364963985),(776,3449209),(777,8117490716677812420753),(780,14564294809),(783,101167352135833),(785,936828446481719311),(788,10671562894),(808,1302685),(809,1135043461982617785),(814,3099395317540793450536),(820,1040432131183337622),(821,3416445),(822,14020088512500852293692),(828,16644489335),(837,1745049),(845,9298275992726473170974),(855,1139543212648317098),(872,126456119541919),(898,9150539939143084458167),(900,120958896808076),(902,118761349963929),(903,139103053611165),(908,118760544854169),(914,121510733349021),(924,1058460275534569670),(928,15503843483),(936,1058459725644292241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2001108,get4 s2001108 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2001108 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x176a008c48d03bd 0x5e1a4801f0cda 0x5c00cc03305d9 0x32421a810f0a7a) (w 0x164c11d834f0bb2 0xa3c10783330732 0x44c04480350546 0x1c3c0f58041021a)) (q (w 0x167c14880110016 0x4066802b001a 0x2e02180090006 0x8ec1a283cf02a5) (w 0x2840748059017e 0x19c1668019062a 0x7ac0e58009001a 0x17641cc85fd0646))) (q (q (w 0x7bc198870f0ca6 0x186415e80b30626 0x97c0668003010e 0x84021800b010a) (w 0x30a008c02b0002 0x52c2ed812902da 0x176a00bc02101d2 0x164c07e80c90186)) (q (w 0xffc008801f002e 0xc8c0f581cb0012 0xaec198870f0bfa 0xaf400681ef0bb2) (w 0x33400180870c32 0x10c005808504be 0x136a001c02b0002 0x7bc0f580030926)))) (q (q (q (w 0x10c0058087010a 0x2c04282630056 0xac030802b0086 0x9b2000c001019a) (w 0x1244217800385fa 0x123403983470a5e 0x992004c02b0002 0x21400d81b1007e)) (q (w 0x240f3804f0006 0x4039852f0c52 0x4d42b940038056 0x2742e685ad0bee) (w 0x14f427d84a5014e 0x43c07c80d302a6 0xdc07e80c9071e 0x1ac29786290b26))) (q (q (w 0x342cf84390922 0x72c000848d0006 0x1124191802b03d6 0x12f405740038926) (w 0x90401880098a66 0x124424986290006 0xac000848d001a 0xb412080088007)) (q (w 0x18a402d831d0006 0x1cc24884930a5e 0xac000848d001a 0x2601680ae8007) (w 0x14cc25e804f00ee 0x14bc0398629001a 0x2e12084910926 0x12f4027823f0081))))) (q (q (q (q (w 0x14bc03980e30482 0x424680030016 0x2400d40038056 0x90429984bd009e) (w 0x124c248800303ce 0xac000852f0c52 0xaa2000c48d001a 0x1bc03087250c32)) (q (w 0x1c42ed400386ae 0x406782fb0146 0x2dc0d481468013 0x18417d805f0006) (w 0x406a80cf0386 0x33c00480a308be 0x61a001c5330002 0xcf2005c5670712))) (q (q (w 0x34400585d30cf2 0x16404781e50642 0x1abc2ea400b80b6 0x66c08e85d30712) (w 0xcf42b386d10e0a 0x7c4218859f012a 0xcc42ec800b0402 0x1c341f98333065a)) (q (w 0x84c314802d0b7a 0x16c2d985c70ae6 0x164c2d48003011e 0x1f403980db0b32) (w 0x1f403980c50002 0x1602005c6510002 0x70427484f705a6 0xad415c82c8801b)))) (q (q (q (w 0x44135826e8023 0x16c00081c3019e 0x5e18a800b0502 0x660c1805b0045) (w 0xb540c8843100f5 0x9c42de80030b8e 0x5c18e83330bb2 0x70c03a828104f6)) (q (w 0x72200dc00b0002 0x174c15983890682 0x186415c82b70036 0x1d400b831d0512) (w 0x400180cf0386 0x5e140827b0016 0xcb419981450929 0x6e00080d50386))) (q (q (w 0x14b425281ff0b01 0xbbc0c5841b0816 0x1bc21a831d01c2 0xc2e385a90386) (w 0x400585db0b3e 0x403781c28043 0x16c00840238016 0xc7424782eb0053)) (q (w 0x70c01085d90046 0x6c140827b019e 0x860058001002e 0x842e986050019) (w 0x16a40e182d50036 0x42de80030b8e 0x13ba006c2710016 0x23c008401b886a)))))) (q (q (q (q (q (w 0xf942ea4011825a 0xbac19c811d0022 0x16a4159835f0916 0x167c00d81910ba6) (w 0x171c2de82d504e2 0x70c067828104f6 0x46001800b0002 0x4415b83d105d5)) (q (w 0x167c00d81910ba6 0x16f416a8271002e 0xa0400680030b8e 0x33c0148320801b) (w 0x1bc00081c30c32 0x400581c3001a 0x44037831e8023 0x400581c3001a))) (q (q (w 0xc1a006c0010b66 0x354172800b0002 0x36000800b001a 0x78a008c00101a9) (w 0x181401240178ea2 0x8600085b28037 0x8e0e5861f0955 0x4dc0b4802f0b25)) (q (w 0x61408e8023036e 0x43c26e81bf03f2 0x9f418182de804b 0xfec1fb81570556) (w 0x181c012825904ae 0x147401d82c30002 0x152012c433021e 0x1102014c4190836)))) (q (q (q (w 0x58c01484650172 0x7fc0c28023036e 0x175424585db042a 0x4404d801b004a) (w 0x14c4188866b09a6 0x17442ec8433021e 0x16a400685810002 0x8400580030b8e)) (q (w 0x164c00b85d28037 0x4400d83f107d2 0x14d200bc00b0ba2 0xe14054401b87fa) (w 0x2242cf81cb01ea 0x164c03780610036 0x9a400382da8037 0x4400080cf002e))) (q (q (w 0x180417440078016 0x68c0778211042a 0x49c19e836f0256 0x174c08b81250406) (w 0x1434000831109a6 0x26c21983f101b2 0x180401385d4802f 0x5c14d836b06da)) (q (w 0x1c142c085b304e2 0xa9c00185c70b52 0x1434198832d04de 0x10cc2c983f101b2) (w 0x2c00385d10bb2 0xdb415840178002 0x9c40aa8387023a 0x14343068739003a))))) (q (q (q (q (w 0x3d421983f101b2 0xd2c31181b4803b 0x167c07a801d0ba6 0xfc406984c1002e) (w 0x174421985a90b26 0xcc4196826f002a 0x1764067800d0022 0x5e00580070002)) (q (w 0x1c2407482390929 0xa0c002817702de 0x5c01780470092 0xcc4196826f002a) (w 0x1c067800d0022 0x1a6a00bc00b0002 0xd2438784fb031e 0xdbc05a80f90272))) (q (q (w 0x18417e805b07d2 0xbbc18a87390ba6 0x9bc2198015002e 0x16a42e385d10bb2) (w 0x1c1968331019e 0x3400880030002 0x2c00081c30016 0x2c00081c2800f)) (q (w 0x106c0f084648023 0xa8413484ba802f 0x176c00b83bf06c6 0x17441f781f70a7a) (w 0xc2ec80070b7a 0x110200ec0010b52 0x6140c483970046 0xf240dd840905e2)))) (q (q (q (w 0x14a42e9836f078e 0x176420d83ef0622 0x5ec26740218002 0xe4c24a83ff02ee) (w 0x3400e8323087e 0xefc20d80d506c6 0x176429e80170042 0xfbc0fb85310bb6)) (q (w 0x171c00385bd0ba2 0xdd400085a90006 0x197200ec00b0022 0x3c4204841f083a) (w 0x9cc38c859f0316 0xf0c1e2860104e2 0xfbc06c850d06de 0x9ec00c831a8043))) (q (q (w 0x33c150826900de 0xeb200cc00101aa 0xfbc1b782950042 0xca413384f28043) (w 0xb640ab8441060a 0xfd42d9825b05ae 0x174c00c83bf034a 0xd8c03f83950042)) (q (w 0x14c428e85d90b8e 0xc44294851503ee 0xdd42de85d107de 0x4400085a9003a) (w 0x1754001800b000e 0x1840eb83508033 0x1864387801500de 0x7424580190662))))))) (q (q (q (q (q (w 0x2c00080cf01aa 0x79200cc011000e 0x1c008801900de 0x9bc02d8612800f) (w 0x1bc030868b063a 0x34c266801a8023 0xd8c21b81410c1e 0x9ec00881e9055e)) (q (w 0xaa4044826f05fa 0x1a2c045831d063e 0xccc247806f00c2 0x33c06a85a90ba2) (w 0x2c00080070386 0x4841dd85d2800f 0xe4334859f0872 0x3a40a1813f0092))) (q (q (w 0x16c02e80b3035a 0xc74044800505de 0x1bc003800d0306 0x16f400185c700c2) (w 0x125200cc00b0002 0x134023803902ee 0xedc2e9401b8106 0x43c20483eb06da)) (q (w 0xe4c21f85310a4e 0x5dc218832307fe 0xd542cf818b092a 0x176c20d80670b7a) (w 0x42200ec0010bb2 0x15ec285843f001e 0x4ec10b82150a62 0x56409e810f02c6)))) (q (q (q (w 0xe41f980490186 0x10c400d801d0b26 0xc8c19985d90836 0x19c2de801f0032) (w 0x176c00a82bb055e 0x4387826f0b52 0x1fc006800b0006 0xd24003868b00de)) (q (w 0xeb418082f2801f 0x13ec28a80990162 0x167c21a80f90622 0xefc26b8593033a) (w 0xa941f582950582 0x23c1be80d10ba6 0x174a00cc5bd0b8e 0x6e1f580bd07a6))) (q (q (w 0xe42ed83d70301 0x167c3358669002e 0x52400d82010622 0x42de820f077e) (w 0xc9c0a740178862 0x106c21f401b87e6 0x122c1ff85db0726 0x135405e861102ee)) (q (w 0x19a42cf85090402 0xb04149801b0b26 0x9c400c8431002e 0x171c2ec83210b7a) (w 0x1643a0820f0b52 0xc8c199808f00b6 0x5400880b50176 0x403c826f001e))))) (q (q (q (w 0x1bc006800b0006 0x35403080070d16 0x4067800b0002 0x400581c30016) (w 0xc29983368007 0xcdc2288008800f 0xe00180070b52 0x1e03282270165)) (q (w 0xc009822b065d 0x406a80cf0386 0x76408882768013 0x1c05a80e9000a) (w 0xc050806f00c2 0x406a80cf0386 0x64c03140078012 0xaa4002826f01d2))) (q (w 0xb6c050806f00c2 0x2400380150c32 0x40e180cf01aa 0x182410006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h48 h67 h69 h73 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u107 := (R (R (R Z4115 u43 43) u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2001108 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1471,Z2912,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u16 Z572 16),(R u98 Z1826 98),(R u63 Z3243 63),(R u16 Z572 16)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2122 34),Z3763,(R (R Z966 u67 67) u81 81)⟩,⟨Z1230,Z2615,(R (R Z3972 u48 48) u112 112),Z1230⟩⟩,⟨⟨Z309,Z1527,Z2977,Z309⟩,⟨(R u73 Z650 73),(R (R Z1900 u69 69) u97 97),Z3335,(R u73 Z650 73)⟩,⟨Z1032,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3828,Z1032⟩,⟨Z1288,Z2682,Z4044,Z1288⟩⟩,⟨⟨Z391,(R u63 Z1557 63),(R Z3093 u64 64),Z391⟩,⟨Z735,Z1955,Z3543,Z735⟩,⟨(R u82 Z1109 82),(R Z2324 u111 111),Z3875,(R u82 Z1109 82)⟩,⟨Z1375,Z2755,Z4109,Z1375⟩⟩,⟨⟨(R u73 Z486 73),(R u128 Z1647 128),Z3194,(R u73 Z486 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2040,Z3620,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2377 u112 112),Z3913,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1426,(R u63 Z2808 63),Z4155,Z1426⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1496 u95 95) u125 125),Z2934,Z187⟩,⟨(R Z614 u80 80),(R u98 Z1836 98),(R u128 (R u127 Z3291 127) 128),(R Z614 u80 80)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3774,(R u18 Z985 18)⟩,⟨Z1242,Z2636,Z3979,Z1242⟩⟩,⟨⟨Z320,Z1533,Z2998,Z320⟩,⟨(R u73 Z657 73),(R u34 Z1916 34),Z3392,(R u73 Z657 73)⟩,⟨Z1053,(R (R Z2245 u43 43) u48 48),Z3835,Z1053⟩,⟨(R u82 Z1319 82),Z2700,(R (R Z4056 u48 48) u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z403 u80 80),(R u63 Z1566 63),Z3117,(R Z403 u80 80)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1983,Z3575,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2329,Z3881,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2762,Z4128,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R u98 Z1735 98),(R Z3201 u64 64),Z518⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2056,Z3682,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,(R u63 Z2398 63),(R (R Z3931 u48 48) u112 112),Z1191⟩,⟨Z1436,(R u63 Z2817 63),Z4159,Z1436⟩⟩⟩,⟨⟨⟨Z247,Z1502,(R (R Z2960 u123 123) u125 125),Z247⟩,⟨Z621,(R u98 Z1841 98),(R u128 (R u127 Z3297 127) 128),Z621⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3794,(R u82 Z1007 82)⟩,⟨Z1265,(R (R Z2646 u119 119) u123 123),Z4019,Z1265⟩⟩,⟨⟨Z346,Z1538,(R u63 Z3019 63),Z346⟩,⟨Z707,(R u98 Z1937 98),Z3488,Z707⟩,⟨(R (R Z1072 u69 69) u81 81),(R u107 Z2258 107),Z3858,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),Z2724,Z4067,(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u63 Z1572 63),(R u63 Z3128 63),(R u73 (R u65 Z440 65) 73)⟩,⟨(R u16 Z782 16),(R (R Z2009 u111 111) u119 119),Z3589,(R u16 Z782 16)⟩,⟨Z1153,Z2361,Z3885,Z1153⟩,⟨Z1404,Z2781,(R (R Z4135 u48 48) u112 112),Z1404⟩⟩,⟨⟨Z544,Z1746,(R u128 Z3218 128),Z544⟩,⟨Z926,Z2070,Z3704,Z926⟩,⟨Z1211,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3951,Z1211⟩,⟨Z1440,(R u63 Z2824 63),Z4164,Z1440⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1509,Z2965,(R (R Z296 u66 66) u69 69)⟩,⟨Z633,Z1880,Z3318,Z633⟩,⟨(R u82 Z1011 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3817,(R u82 Z1011 82)⟩,⟨(R u73 Z1273 73),Z2656,Z4034,(R u73 Z1273 73)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1545,(R u63 Z3031 63),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z721 u80 80),(R u98 Z1944 98),Z3496,(R Z721 u80 80)⟩,⟨(R u18 Z1087 18),Z2299,Z3866,(R u18 Z1087 18)⟩,⟨Z1364,(R (R Z2748 u119 119) u125 125),Z4075,Z1364⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u16 Z1620 16),(R u63 Z3138 63),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u16 Z789 16),Z2017,Z3595,(R u16 Z789 16)⟩,⟨Z1158,Z2365,Z3902,Z1158⟩,⟨Z1415,Z2795,(R (R Z4139 u48 48) u112 112),Z1415⟩⟩,⟨⟨(R u107 (R u73 Z551 73) 107),(R u107 Z1789 107),(R u63 Z3238 63),(R u107 (R u73 Z551 73) 107)⟩,⟨Z952,(R u107 Z2102 107),Z3738,Z952⟩,⟨Z1222,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3965,Z1222⟩,⟨Z1455,(R Z2883 u64 64),Z1455,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1473,Z2917,Z141⟩,⟨Z611,(R u98 Z1827 98),(R u63 Z3244 63),Z611⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2128 34),Z3765,(R (R Z967 u67 67) u81 81)⟩,⟨Z1231,Z2616,Z3976,Z1231⟩⟩,⟨⟨Z310,Z1528,Z2978,Z310⟩,⟨(R u73 Z651 73),(R (R Z1901 u69 69) u97 97),Z3337,(R u73 Z651 73)⟩,⟨Z1037,Z2223,Z3829,Z1037⟩,⟨(R u18 Z1293 18),(R Z2695 u114 114),Z4046,(R u18 Z1293 18)⟩⟩,⟨⟨Z398,(R u63 Z1560 63),(R Z3094 u64 64),Z398⟩,⟨Z750,Z1958,Z3560,Z750⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z3876,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2756,Z4110,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z489 73),(R u128 Z1650 128),(R Z3198 u64 64),(R u73 Z489 73)⟩,⟨(R u82 Z906 82),Z2041,Z3633,(R u82 Z906 82)⟩,⟨Z1182,(R Z2378 u112 112),Z3914,Z1182⟩,⟨Z1428,(R u63 Z2811 63),Z4156,Z1428⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1497 u95 95) u125 125),Z2935,(R (R Z190 u66 66) u67 67)⟩,⟨Z615,(R u98 Z1838 98),(R u128 (R u127 Z3292 127) 128),Z615⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3784,(R u82 Z998 82)⟩,⟨Z1248,(R (R Z2641 u119 119) u123 123),Z3980,Z1248⟩⟩,⟨⟨Z334,Z1534,Z3001,Z334⟩,⟨Z660,(R u34 Z1917 34),Z3465,Z660⟩,⟨Z1058,(R u107 Z2252 107),Z3837,Z1058⟩,⟨(R u82 Z1323 82),Z2709,Z4060,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z404 u80 80),(R u63 Z1568 63),(R u63 Z3125 63),(R Z404 u80 80)⟩,⟨(R u16 Z778 16),Z1984,Z3577,(R u16 Z778 16)⟩,⟨Z1126,Z2339,Z3882,Z1126⟩,⟨Z1394,Z2767,Z4129,Z1394⟩⟩,⟨⟨Z529,(R u98 Z1736 98),(R u128 Z3215 128),Z529⟩,⟨Z917,(R Z2058 u112 112),Z3684,Z917⟩,⟨Z1192,(R u63 Z2402 63),Z3940,Z1192⟩,⟨Z1437,(R u63 Z2820 63),Z4161,Z1437⟩⟩⟩,⟨⟨⟨Z287,Z1503,(R (R Z2961 u123 123) u125 125),Z287⟩,⟨Z622,Z1852,(R u128 (R u127 Z3299 127) 128),Z622⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3801,(R u82 Z1008 82)⟩,⟨(R u73 Z1267 73),Z2647,(R (R Z4025 u48 48) u112 112),(R u73 Z1267 73)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1540,(R u63 Z3023 63),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z718 u80 80),(R u98 Z1938 98),Z3489,(R Z718 u80 80)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u107 Z2259 107),Z3860,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1337,Z2726,(R (R Z4070 u48 48) u112 112),Z1337⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u63 Z1573 63),(R u63 Z3135 63),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u16 Z783 16),(R (R Z2010 u111 111) u119 119),Z3591,(R u16 Z783 16)⟩,⟨Z1154,Z2362,Z3886,Z1154⟩,⟨Z1410,Z2782,(R (R Z4136 u48 48) u112 112),Z1410⟩⟩,⟨⟨(R u107 Z545 107),Z1752,(R u128 Z3219 128),(R u107 Z545 107)⟩,⟨Z934,(R (R (R Z2088 u9 9) u33 33) u43 43),Z3726,Z934⟩,⟨Z1213,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3952 u48 48) u112 112),Z1213⟩,⟨Z1444,(R u63 Z2826 63),Z4165,Z1444⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1510,Z2966,(R (R Z298 u66 66) u69 69)⟩,⟨Z634,Z1881,Z3325,Z634⟩,⟨(R u82 Z1012 82),(R (R u107 Z2218 107) u111 111),Z3823,(R u82 Z1012 82)⟩,⟨Z1274,Z2664,Z4035,Z1274⟩⟩,⟨⟨Z353,Z1546,(R u63 Z3036 63),Z353⟩,⟨(R Z723 u80 80),(R u98 Z1948 98),Z3536,(R Z723 u80 80)⟩,⟨(R u18 Z1094 18),Z2300,Z3868,(R u18 Z1094 18)⟩,⟨Z1366,(R (R Z2750 u119 119) u125 125),Z4077,Z1366⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u16 Z1623 16),(R u63 Z3139 63),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u16 Z791 16),Z2021,Z3596,(R u16 Z791 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2374,Z3906,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1421,(R Z2800 u114 114),(R (R Z4140 u48 48) u112 112),Z1421⟩⟩,⟨⟨(R u107 (R u73 Z554 73) 107),(R (R Z1795 u67 67) u97 97),(R u63 Z3239 63),(R u107 (R u73 Z554 73) 107)⟩,⟨Z961,(R u107 (R u73 Z2103 73) 107),Z3739,Z961⟩,⟨Z1224,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3966,Z1224⟩,⟨Z1464,(R Z2884 u64 64),Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1478,Z2922,Z184⟩,⟨(R Z612 u80 80),(R u98 Z1828 98),(R u63 Z3246 63),(R Z612 u80 80)⟩,⟨Z970,(R u34 Z2131 34),Z3767,Z970⟩,⟨Z1235,Z2619,Z3977,Z1235⟩⟩,⟨⟨Z314,Z1529,Z2995,Z314⟩,⟨Z654,(R (R Z1904 u69 69) u97 97),Z3339,Z654⟩,⟨Z1038,Z2239,Z3830,Z1038⟩,⟨(R u18 Z1299 18),(R Z2697 u114 114),Z4048,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z400 u80 80),(R u63 Z1562 63),(R Z3096 u64 64),(R Z400 u80 80)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1979,Z3572,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2326 u111 111) u125 125),Z3879,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2757,Z4113,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z497,(R (R Z1653 u80 80) u95 95),(R Z3199 u64 64),Z497⟩,⟨(R u82 Z907 82),Z2044,Z3635,(R u82 Z907 82)⟩,⟨Z1186,(R Z2379 u112 112),Z3917,Z1186⟩,⟨Z1430,(R u63 Z2814 63),Z4157,Z1430⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1499 u95 95) u125 125),Z2958,(R (R Z191 u66 66) u67 67)⟩,⟨(R Z616 u80 80),(R u98 Z1839 98),(R u128 (R u127 Z3294 127) 128),(R Z616 u80 80)⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3787,(R u82 Z999 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R Z2642 u119 119) u123 123),Z4017,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z335,Z1535,(R Z3012 u114 114),Z335⟩,⟨(R u73 Z663 73),(R u98 Z1932 98),Z3467,(R u73 Z663 73)⟩,⟨Z1064,(R u107 Z2253 107),Z3841,Z1064⟩,⟨(R u82 Z1325 82),Z2721,Z4063,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z405 u80 80),(R u63 Z1569 63),(R u63 Z3126 63),(R Z405 u80 80)⟩,⟨(R u16 Z779 16),(R (R Z2005 u111 111) u119 119),Z3579,(R u16 Z779 16)⟩,⟨Z1129,Z2348,Z3883,Z1129⟩,⟨Z1400,Z2768,Z4131,Z1400⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1739 98),(R u128 Z3216 128),(R u73 Z541 73)⟩,⟨Z922,(R Z2063 u112 112),Z3686,Z922⟩,⟨Z1202,Z2488,Z3944,Z1202⟩,⟨Z1438,(R u63 Z2821 63),Z4162,Z1438⟩⟩⟩,⟨⟨⟨Z288,Z1504,(R Z2962 u123 123),Z288⟩,⟨Z628,Z1866,(R u128 (R Z3316 u112 112) 128),Z628⟩,⟨(R u82 Z1009 82),(R u107 Z2198 107),Z3803,(R u82 Z1009 82)⟩,⟨Z1268,Z2652,Z4028,Z1268⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1541,(R u63 Z3025 63),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z719 u80 80),(R u98 Z1942 98),Z3493,(R Z719 u80 80)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2275 u112 112),Z3861,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1344,Z2745,Z4073,Z1344⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1606,(R u63 Z3136 63),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u16 Z785 16),Z2011,Z3593,(R u16 Z785 16)⟩,⟨Z1155,Z2363,Z3897,Z1155⟩,⟨Z1413,Z2787,(R (R Z4137 u48 48) u112 112),Z1413⟩⟩,⟨⟨(R u107 Z548 107),(R u107 Z1777 107),Z3222,(R u107 Z548 107)⟩,⟨Z935,(R u107 Z2093 107),Z3733,Z935⟩,⟨Z1216,Z2525,Z3963,Z1216⟩,⟨Z1447,(R Z2880 u64 64),Z4166,Z1447⟩⟩⟩,⟨⟨⟨Z300,Z1516,Z2968,Z300⟩,⟨(R u73 Z645 73),Z1886,Z3328,(R u73 Z645 73)⟩,⟨Z1023,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3826,Z1023⟩,⟨(R u73 Z1277 73),Z2665,Z4038,(R u73 Z1277 73)⟩⟩,⟨⟨Z376,Z1548,Z3071,Z376⟩,⟨Z724,(R u98 Z1949 98),Z3539,Z724⟩,⟨(R u82 Z1103 82),Z2302,Z3873,(R u82 Z1103 82)⟩,⟨Z1367,(R (R Z2752 u119 119) u125 125),(R (R Z4105 u48 48) u112 112),Z1367⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1628 u64 64),(R u63 Z3140 63),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u16 Z794 16),Z2027,Z3614,(R u16 Z794 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2375,(R (R Z3909 u48 48) u112 112),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1423,(R Z2804 u114 114),Z4153,Z1423⟩⟩,⟨⟨(R u107 Z557 107),(R u34 Z1810 34),(R u63 Z3240 63),(R u107 Z557 107)⟩,⟨(R (R Z964 u67 67) u81 81),(R u107 (R u73 Z2106 73) 107),Z3741,(R (R Z964 u67 67) u81 81)⟩,⟨Z1225,Z2594,Z3969,Z1225⟩,⟨Z1469,(R u128 Z2900 128),Z1469,Z1469⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z1495 u95 95) u125 125),Z2933,Z185⟩,⟨(R Z613 u80 80),(R u98 Z1829 98),(R (R u63 Z3247 63) u64 64),(R Z613 u80 80)⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3773,(R u18 Z981 18)⟩,⟨Z1236,Z2620,Z3978,Z1236⟩⟩,⟨⟨Z317,Z1532,Z2997,Z317⟩,⟨(R u73 Z656 73),Z1905,Z3341,(R u73 Z656 73)⟩,⟨Z1051,Z2243,Z3833,Z1051⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),Z4055,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u63 Z1563 63),(R u128 Z3109 128),(R Z401 u80 80)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1982,Z3574,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2328 u111 111) u125 125),Z3880,(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2761,(R (R Z4124 u48 48) u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3200 u64 64),Z512⟩,⟨(R u82 Z910 82),Z2053,Z3641,(R u82 Z910 82)⟩,⟨Z1189,(R u63 Z2396 63),Z3923,Z1189⟩,⟨Z1432,(R u63 Z2815 63),Z4158,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1500,(R (R Z2959 u123 123) u125 125),(R u1 Z213 1)⟩,⟨Z618,(R u98 Z1840 98),(R u128 (R u127 Z3295 127) 128),Z618⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3789,(R u82 Z1000 82)⟩,⟨Z1262,(R (R Z2645 u119 119) u123 123),Z4018,Z1262⟩⟩,⟨⟨Z336,Z1536,(R Z3017 u114 114),Z336⟩,⟨Z671,(R u98 Z1936 98),Z3472,Z671⟩,⟨(R (R Z1070 u69 69) u81 81),(R u107 Z2257 107),Z3854,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2722,Z4064,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u63 Z1571 63),(R u63 Z3127 63),(R u73 (R u65 Z437 65) 73)⟩,⟨(R u16 Z780 16),(R (R Z2008 u111 111) u119 119),Z3582,(R u16 Z780 16)⟩,⟨Z1151,Z2349,Z3884,Z1151⟩,⟨Z1401,(R Z2779 u50 50),Z4132,Z1401⟩⟩,⟨⟨(R u107 (R u73 Z542 73) 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3217 128),(R u107 (R u73 Z542 73) 107)⟩,⟨Z924,Z2064,Z3691,Z924⟩,⟨Z1210,Z2499,Z3945,Z1210⟩,⟨Z1439,(R u63 Z2823 63),Z4163,Z1439⟩⟩⟩,⟨⟨⟨Z293,Z1507,(R (R Z2964 u123 123) u125 125),Z293⟩,⟨Z632,Z1867,Z3317,Z632⟩,⟨(R u82 Z1010 82),(R u107 Z2211 107),Z3806,(R u82 Z1010 82)⟩,⟨(R u73 Z1271 73),Z2655,Z4030,(R u73 Z1271 73)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1542,(R u63 Z3029 63),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z720 u80 80),(R u98 Z1943 98),Z3495,(R Z720 u80 80)⟩,⟨Z1076,Z2297,Z3864,Z1076⟩,⟨Z1363,(R (R Z2747 u119 119) u125 125),Z4074,Z1363⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u16 Z1618 16),(R u63 Z3137 63),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u16 Z788 16),Z2014,Z3594,(R u16 Z788 16)⟩,⟨Z1156,Z2364,Z3901,Z1156⟩,⟨Z1414,Z2793,(R (R Z4138 u48 48) u112 112),Z1414⟩⟩,⟨⟨(R u73 Z550 73),(R u107 Z1780 107),(R u63 Z3237 63),(R u73 Z550 73)⟩,⟨Z950,(R u107 (R u73 Z2094 73) 107),Z3735,Z950⟩,⟨Z1218,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3964,Z1218⟩,⟨Z1452,(R Z2881 u64 64),Z4167,Z1452⟩⟩⟩,⟨⟨⟨Z308,Z1519,Z2969,Z308⟩,⟨Z647,Z1892,Z3333,Z647⟩,⟨Z1025,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3827,Z1025⟩,⟨(R u73 Z1280 73),(R Z2670 u50 50),(R (R Z4041 u48 48) u112 112),(R u73 Z1280 73)⟩⟩,⟨⟨Z385,Z1551,(R Z3092 u64 64),Z385⟩,⟨(R u16 Z725 16),(R u98 Z1950 98),Z3540,(R u16 Z725 16)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3874,(R u82 Z1107 82)⟩,⟨Z1369,Z2753,Z4108,Z1369⟩⟩,⟨⟨(R u73 Z455 73),(R u128 Z1645 128),Z3177,(R u73 Z455 73)⟩,⟨(R (R u16 Z803 16) u48 48),(R Z2033 u48 48),Z3619,(R (R u16 Z803 16) u48 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2376 u112 112),Z3912,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1425,(R Z2805 u114 114),Z4154,Z1425⟩⟩,⟨⟨Z565,(R u34 Z1813 34),(R u63 Z3242 63),Z565⟩,⟨(R Z965 u81 81),(R u73 Z2109 73),Z3756,(R Z965 u81 81)⟩,⟨Z1228,Z2595,Z3971,Z1228⟩,⟨Z1470,(R Z2908 u119 119),Z1470,Z1470⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
