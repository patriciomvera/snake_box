import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2521109 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11745435815) (lf 1071971074416656526) (lf 3391773)) (node (lf 25840603750407) (lf 1071953480082866318) (lf 1549287205720621080) (lf 3391851)) (node (lf 1253527) (lf 103916399648923) (lf 123709622460577) (lf 105565599039546)) (node (lf 1302559) (lf 7047028807) (lf 1085498367919390896) (lf 1302559))) (node (node (lf 13355835527) (lf 1044931881915957384) (lf 132505178595529) (lf 3359023)) (node (lf 113810124955783) (lf 97318524493969) (lf 51133398212635) (lf 3391869)) (node (lf 119307817394325) (lf 68723839311931) (lf 138004616011947) (lf 131955220676686)) (node (lf 35736342749213) (lf 1663051) (lf 139104664330421) (lf 35736342749213))) (node (node (lf 1812062219) (lf 1053944579064430763) (lf 1728595) (lf 3522881)) (node (lf 7674638247921714299016) (lf 8855301943827363070096) (lf 53332555817045) (lf 128652524994576)) (node (lf 50031738740763) (lf 106115557138589) (lf 132507057873101) (lf 50031738740763)) (node (lf 53330676293657) (lf 981897982156300426) (lf 1711436585663037500) (lf 53330676293657))) (node (node (lf 95117487743115) (lf 15906250925) (lf 14564368533) (lf 3473755)) (node (lf 14161240211) (lf 16443154581) (lf 121510733389981) (lf 123155772080156)) (node (lf 8043492070650799079562) (lf 12953551024) (lf 16040943823) (lf 8043492070650799079562)) (node (lf 106113677861009) (lf 15906611405) (lf 3187075) (lf 106113677861009)))) (node (node (node (lf 9799024774) (lf 1384489) (lf 53331750412365) (lf 3408159)) (node (lf 96216999387275) (lf 35737416622125) (lf 15101272265) (lf 3285391)) (node (lf 10671546503) (lf 102816351084699) (lf 123709555343520) (lf 1523770)) (node (lf 1288047087694561294) (lf 5973286921) (lf 958547) (lf 1288047087694561294))) (node (node (lf 7305658333200028598407) (lf 58827831894059) (lf 132505178595473) (lf 3522863)) (node (lf 7600770206283894702214) (lf 132503030849681) (lf 1558295504352788506) (lf 3539325)) (node (lf 972865490711134344) (lf 68723839311917) (lf 1071986469458493610) (lf 131956025983066)) (node (lf 53328528793625) (lf 12175256455500821782538) (lf 1999080) (lf 53328528793625))) (node (node (lf 11476770955) (lf 3288703019) (lf 14295916691) (lf 3227973)) (node (lf 1543675923) (lf 12550840499) (lf 68725718605853) (lf 86871619387416)) (node (lf 120407194837147) (lf 139101174472861) (lf 130307900154029) (lf 120407194837147)) (node (lf 106113677910173) (lf 1679437) (lf 139105067245757) (lf 106113677910173))) (node (node (lf 112711552835723) (lf 26941189349391) (lf 14564352199) (lf 3318163)) (node (lf 10182981059645284720658) (lf 1458342) (lf 139103322218701) (lf 102265185058846)) (node (lf 85835946946058649289785356) (lf 178126521466952) (lf 1974385) (lf 85835946946058649289785356)) (node (lf 8264866511433774596240) (lf 1695823) (lf 3350935) (lf 8264866511433774596240)))) (node (node (node (lf 2617434119) (lf 3825606697) (lf 62127843434513) (lf 3522847)) (node (lf 113809185431687) (lf 62125695688721) (lf 14564270233) (lf 3482023)) (node (lf 1253401) (lf 1126003273486450858) (lf 16175145161) (lf 1572928)) (node (lf 720663361889681550) (lf 13490512009) (lf 811059) (lf 720663361889681550))) (node (node (lf 110510650499207) (lf 129204361732267) (lf 132506252353737) (lf 3506491)) (node (lf 7600842271574514024582) (lf 106114751733905) (lf 138003407855771) (lf 86871082516496)) (node (lf 17044376608779) (lf 106115557187757) (lf 1941613) (lf 131956428636256)) (node (lf 18143888220177) (lf 113813212455051) (lf 16980599003) (lf 18143888220177))) (node (node (lf 13624270987) (lf 3288702989) (lf 5973385237) (lf 3342667)) (node (lf 10134659219) (lf 4094107701) (lf 105181121517887267174711324) (lf 123155503644696)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 139104127393965) (lf 120409073885339)) (node (lf 106113677910161) (lf 5436448781) (lf 1139548161054703836) (lf 106113677910161))) (node (node (lf 112711552966797) (lf 1360112928808026126) (lf 14497235142) (lf 3490145)) (node (lf 954862087519248530) (lf 11946737814) (lf 139103053652125) (lf 123155906297886)) (node (lf 121506840682651) (lf 14228750536) (lf 1657386792259289136) (lf 121506840682651)) (node (lf 368681) (lf 1504245711217672206) (lf 3211529) (lf 368681)))) (node (node (node (lf 11208302727) (lf 15637749927) (lf 123709085573325) (lf 3326245)) (node (lf 96217938911371) (lf 106114751783085) (lf 15101272265) (lf 3449251)) (node (lf 48932092846101) (lf 1548349) (lf 1630362445917470794) (lf 119860592590926)) (node (lf 87421510402190) (lf 15638143177) (lf 8389566517) (lf 87421510402190))) (node (node (lf 900812294115631238) (lf 129205167055019) (lf 8855446076609906966728) (lf 3375425)) (node (lf 114909770817679) (lf 7084346957107568115856) (lf 1126020867820175514) (lf 113259361976336)) (node (lf 32437673615379) (lf 139100906021045) (lf 68727060930637) (lf 2064508)) (node (lf 53328528777233) (lf 129207314800843) (lf 16846119099) (lf 53328528777233))) (node (node (lf 7453250302387237781643) (lf 11611234445) (lf 16443416787) (lf 3539279)) (node (lf 10403111059) (lf 12148170901) (lf 123709890977949) (lf 102265050841116)) (node (lf 120407194820747) (lf 1441187618913386528) (lf 1135039063399170220) (lf 120407194820747)) (node (lf 123705863938201) (lf 15906480331) (lf 1139544861982818492) (lf 123705863938201))) (node (node (lf 43432789811215) (lf 131403519221927) (lf 14094483606) (lf 3211625)) (node (lf 10268893331) (lf 1414163272303001626) (lf 1585320401323032608) (lf 138549069316126)) (node (lf 8117288054694580748428) (lf 13490512007) (lf 132507057856689) (lf 8117288054694580748428)) (node (lf 1482925) (lf 113813078204559) (lf 3490065) (lf 1482925))))) (node (node (node (node (lf 1138823) (lf 11342766215) (lf 1071971074416623758) (lf 3490077)) (node (lf 43432789794823) (lf 1071953480082833550) (lf 15101272277) (lf 3506539)) (node (lf 10671546515) (lf 138001394393267) (lf 123709823844560) (lf 113262180548666)) (node (lf 10551681742394114621454) (lf 5973352521) (lf 1085498367650955440) (lf 10551681742394114621454))) (node (node (lf 11208417415) (lf 1400875) (lf 114912858284177) (lf 3408175)) (node (lf 113811198697607) (lf 132503030849705) (lf 1558296054712647754) (lf 3416479)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 130307900137643) (lf 138552290541646)) (node (lf 53328528793629) (lf 50033081294923) (lf 138554908508340) (lf 53328528793629))) (node (node (lf 2885902347) (lf 1053937981860438154) (lf 6107603027) (lf 3547567)) (node (lf 7674638256168252850316) (lf 1466419) (lf 53332555817037) (lf 131951059927056)) (node (lf 87421711769747) (lf 139101174472885) (lf 132507057873069) (lf 87421711769747)) (node (lf 53330676293649) (lf 1053955576194228362) (lf 1711436585662906428) (lf 53330676293649))) (node (node (lf 112709673787531) (lf 15906349229) (lf 16443482325) (lf 3490139)) (node (lf 14161436819) (lf 1098981675319574676) (lf 139103053766813) (lf 1277980)) (node (lf 8043618171440365453450) (lf 12953551008) (lf 16040943791) (lf 8043618171440365453450)) (node (lf 123705863905425) (lf 14832738445) (lf 3195139) (lf 123705863905425)))) (node (node (node (lf 2617319431) (lf 3825541159) (lf 53331750412361) (lf 3440927)) (node (lf 113809185431691) (lf 35737416622121) (lf 1843417) (lf 3375473)) (node (lf 10671546503) (lf 138001260109995) (lf 1013430876934635680) (lf 138550948364346)) (node (lf 88521357615255) (lf 14027399367) (lf 958515) (lf 88521357615255))) (node (node (lf 1122313) (lf 58827026554891) (lf 132506252353741) (lf 3473717)) (node (lf 7600842263877932630150) (lf 106114751766673) (lf 138003542139091) (lf 3383707)) (node (lf 972865490711117960) (lf 68723839311901) (lf 9224444023324234301610) (lf 138553095848026)) (node (lf 35736342749201) (lf 12175328519691929477130) (lf 1999064) (lf 35736342749201))) (node (node (lf 13624254603) (lf 4094009387) (lf 14698569875) (lf 3342661)) (node (lf 5570207763) (lf 12148170899) (lf 68725987057749) (lf 102264782405656)) (node (lf 120407060603027) (lf 139100905971869) (lf 139104396091597) (lf 120407060603027)) (node (lf 123705863954589) (lf 5436448843) (lf 139104664527069) (lf 123705863954589))) (node (node (lf 95118293082253) (lf 1360113478899417126) (lf 14564352151) (lf 3375457)) (node (lf 86321931657363) (lf 1458326) (lf 123709890863261) (lf 105563719991326)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 1657386792527921232) (lf 85837127663781805736280084)) (node (lf 8265006124671624773784) (lf 1504246261309063238) (lf 3482023) (lf 8265006124671624773784)))) (node (node (node (lf 4765048839) (lf 7046897705) (lf 62128917192781) (lf 3178789)) (node (lf 96217938927759) (lf 62126769446957) (lf 1777817) (lf 3506545)) (node (lf 48929945346069) (lf 1126003273486450842) (lf 16175145129) (lf 128655746220096)) (node (lf 87971601793174) (lf 14564335817) (lf 679987) (lf 87971601793174))) (node (node (lf 110511187370119) (lf 102815948431499) (lf 123709085524113) (lf 3522875)) (node (lf 1187857) (lf 132504104607913) (lf 1126020867820241098) (lf 95667175669776)) (node (lf 32437673631771) (lf 106115557187741) (lf 68727060930667) (lf 138553498501216)) (node (lf 35736342732825) (lf 129207314784459) (lf 16980598971) (lf 35736342732825))) (node (node (lf 11476885643) (lf 7315365933) (lf 7852433429) (lf 3359055)) (node (lf 10403094675) (lf 3825639445) (lf 123709890978005) (lf 1245208)) (node (lf 102815008776339) (lf 1581121) (lf 1135039063399415980) (lf 102815008776339)) (node (lf 123705863954577) (lf 7315628109) (lf 1139548161054703804) (lf 123705863954577))) (node (node (lf 918820095555379338) (lf 97318524510375) (lf 14497235094) (lf 3514795)) (node (lf 1237015) (lf 35737953542169) (lf 8265136760400524181660) (lf 1294366)) (node (lf 121508719763613) (lf 1630279) (lf 132507192074449) (lf 121508719763613)) (node (lf 160532187676712) (lf 114912858300559) (lf 3293453) (lf 160532187676712)))) (node (node (node (lf 13355786375) (lf 11879653513) (lf 132505178595533) (lf 3162407)) (node (lf 113810124955787) (lf 97318524526737) (lf 123709622395033) (lf 3187075)) (node (lf 119307280507029) (lf 35738222026805) (lf 1630362445917470762) (lf 123159127523406)) (node (lf 1318945) (lf 14564270217) (lf 16980549845) (lf 1318945))) (node (node (lf 900812294652502150) (lf 129204361715851) (lf 8265082710607389065360) (lf 3408193)) (node (lf 114910844559497) (lf 8855234388183685070992) (lf 9224362949183415074970) (lf 119856431841296)) (node (lf 50029859659795) (lf 103916399599773) (lf 13429788191944845393964) (lf 131957099724906)) (node (lf 53330676293661) (lf 120410416439435) (lf 1135045110511911098) (lf 53330676293661))) (node (node (lf 9887797121270329483274) (lf 15906218155) (lf 14295916693) (lf 3211609)) (node (lf 12013723795) (lf 16443154611) (lf 139103053766869) (lf 105563585773596)) (node (lf 120409073901723) (lf 1441187618644951072) (lf 16175194347) (lf 120409073901723)) (node (lf 106113677893777) (lf 14832771277) (lf 2056431) (lf 106113677893777))) (node (node (lf 43433863553039) (lf 96218744414351) (lf 1777753) (lf 3309929)) (node (lf 10671562903) (lf 1414163272302936090) (lf 1585320401054597152) (lf 105564793733166)) (node (lf 8117414157133615939724) (lf 13893165191) (lf 132506789224625) (lf 8117414157133615939724)) (node (lf 12081004712) (lf 131405532684431) (lf 3522833) (lf 12081004712))))) (node (node (node (node (lf 1204359) (lf 11745419399) (lf 1071970524325265550) (lf 3522845)) (node (lf 43433863667727) (lf 1071952929991475342) (lf 1777877) (lf 3539307)) (node (lf 10671546515) (lf 103916399583387) (lf 123709823844512) (lf 119859250413626)) (node (lf 1288047087694594070) (lf 7047094345) (lf 1085497268139327664) (lf 1288047087694594070))) (node (node (lf 13355901063) (lf 58827026571307) (lf 132506252353743) (lf 3457327)) (node (lf 113811198828687) (lf 106114751783057) (lf 1558296054712647706) (lf 3473789)) (node (lf 972865490711134356) (lf 68723570860061) (lf 1126030764565946570) (lf 123159932829786)) (node (lf 18144022437905) (lf 58829979639883) (lf 16443580633) (lf 18144022437905))) (node (node (lf 9597722763) (lf 1053944578930204810) (lf 6107586579) (lf 3178821)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 68725987057755) (lf 138548129792016)) (node (lf 87421711769739) (lf 106115557073053) (lf 139104127639757) (lf 87421711769739)) (node (lf 88521357631641) (lf 1053962173263995018) (lf 1711436585126035516) (lf 88521357631641))) (node (node (lf 95118293049483) (lf 8707709976289488486540) (lf 14832803989) (lf 3539291)) (node (lf 29138736029715) (lf 12013854871) (lf 139103322218709) (lf 131951865233436)) (node (lf 51129237069837) (lf 106115489988768) (lf 16040714415) (lf 51129237069837)) (node (lf 123708011454609) (lf 15906480269) (lf 3293443) (lf 123708011454609)))) (node (node (node (lf 1543626759) (lf 2751782921) (lf 62128917192783) (lf 3473695)) (node (lf 87420906365063) (lf 35737416622097) (lf 15101272217) (lf 3408241)) (node (lf 1302679) (lf 138001260109979) (lf 1908841) (lf 113262583201856)) (node (lf 88521357615247) (lf 14564270279) (lf 7852417075) (lf 88521357615247))) (node (node (lf 9740205152083657170950) (lf 102816082665643) (lf 123709085556881) (lf 3359035)) (node (lf 7600842271574581174410) (lf 132504104607917) (lf 121510733439131) (lf 83572547584016)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1126029664986939562) (lf 1835104)) (node (lf 53328528793617) (lf 120410416455883) (lf 1900760) (lf 53328528793617))) (node (node (lf 10403045515) (lf 7315234859) (lf 119860996235410) (lf 3162439)) (node (lf 1812127763) (lf 12550824083) (lf 68725987057741) (lf 105563317338136)) (node (lf 102814874558603) (lf 139100905906333) (lf 139104396091565) (lf 102814874558603)) (node (lf 88521357598865) (lf 6241755211) (lf 139104664527037) (lf 88521357598865))) (node (node (lf 112710479126669) (lf 1360113478899417102) (lf 14564253847) (lf 3408225)) (node (lf 99516339626131) (lf 11946737814) (lf 139103322218653) (lf 113260301500446)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 1657386792527921200) (lf 85837127663781805736280076)) (node (lf 8265006124671624741008) (lf 1504246261309063182) (lf 3514795) (lf 8265006124671624741008)))) (node (node (node (lf 9597689991) (lf 11879653543) (lf 62128917192777) (lf 3260709)) (node (lf 113810124972175) (lf 62126769446953) (lf 15101272277) (lf 3539313)) (node (lf 48929945346057) (lf 1126003273486385306) (lf 15638012073) (lf 131954281152576)) (node (lf 87971601793166) (lf 15638077641) (lf 2007157) (lf 87971601793166))) (node (node (lf 110511187435657) (lf 129205167038635) (lf 132505178546321) (lf 3326269)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 990912328639266970) (lf 102264245534736)) (node (lf 50029859676187) (lf 139101174472891) (lf 62129722712141) (lf 1917034)) (node (lf 53328528777241) (lf 120410282221707) (lf 16846250203) (lf 53328528777241))) (node (node (lf 13624369291) (lf 11879686315) (lf 14564368595) (lf 3457359)) (node (lf 12013707411) (lf 93091568025198314593337364) (lf 123709890977997) (lf 138548666662936)) (node (lf 120407194820755) (lf 35738221944865) (lf 1080994218401956012) (lf 120407194820755)) (node (lf 123708011454623) (lf 14027432139) (lf 1139548161054572732) (lf 123708011454623))) (node (node (lf 1171471) (lf 97318524510351) (lf 118761350283414) (lf 3539297)) (node (lf 17044108140563) (lf 35737953443865) (lf 1843297) (lf 128653464518686)) (node (lf 121506572181645) (lf 179225227747334) (lf 132507192074417) (lf 121506572181645)) (node (lf 1417385) (lf 131405666967751) (lf 3326221) (lf 1417385)))) (node (node (node (lf 10134610055) (lf 15637815465) (lf 114912858316945) (lf 3309863)) (node (lf 113811198697611) (lf 132503030849709) (lf 15101272217) (lf 3219847)) (node (lf 119307817394327) (lf 35738222026797) (lf 1630362445917274154) (lf 1687630)) (node (lf 18144022470681) (lf 15638012041) (lf 16980549813) (lf 18144022470681))) (node (node (lf 1138699) (lf 129205167022219) (lf 8855378520966094717072) (lf 3473729)) (node (lf 6493974569610265067656) (lf 8855301943827497320592) (lf 1126020317460381850) (lf 123154966773776)) (node (lf 32437673615371) (lf 139100906021037) (lf 13429788193594314162220) (lf 138554572243056)) (node (lf 35736342700049) (lf 129206509461643) (lf 2072701) (lf 35736342700049))) (node (node (lf 9887797121271134789642) (lf 12685025453) (lf 14832836821) (lf 3359067)) (node (lf 14161207443) (lf 12685058197) (lf 121510733455517) (lf 113260167282716)) (node (lf 120409073868947) (lf 106115557105825) (lf 16175194319) (lf 120409073868947)) (node (lf 123705863938193) (lf 15906513101) (lf 2048238) (lf 123705863938193))) (node (node (lf 25840603750411) (lf 792729753094504590) (lf 53332287332377) (lf 3342697)) (node (lf 10268893319) (lf 1414162721943142426) (lf 123709890961569) (lf 1425454)) (node (lf 8117414155484147122316) (lf 113263121064070) (lf 1085498367919587536) (lf 8117414155484147122316)) (node (lf 1368103) (lf 1071971074416656582) (lf 3424531) (lf 1368103))))) (node (node (node (node (lf 1204363) (lf 95668787273862) (lf 1712209) (lf 3359007)) (node (lf 87420906365067) (lf 1450033) (lf 14564368537) (lf 3244397)) (node (lf 1237139) (lf 138001394393259) (lf 123709823778976) (lf 123157785346106)) (node (lf 1288047087694594062) (lf 7047159881) (lf 958563) (lf 1288047087694594062))) (node (node (lf 13356032135) (lf 58827831877675) (lf 123709085573265) (lf 3506479)) (node (lf 6420178585566483398790) (lf 132504104607919) (lf 1558296054712582170) (lf 3506557)) (node (lf 972861642219094152) (lf 68723839311925) (lf 1126030764565946538) (lf 1785946)) (node (lf 35736342749209) (lf 50033081278475) (lf 16376463576) (lf 35736342749209))) (node (node (lf 10403029131) (lf 1417261) (lf 14698586323) (lf 3195205)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 53332555816989) (lf 85772107743256)) (node (lf 102815008792731) (lf 139101174472877) (lf 139104127639725) (lf 102815008792731)) (node (lf 88521357631633) (lf 1053962173398212746) (lf 139105067245789) (lf 88521357631633))) (node (node (lf 112710479093899) (lf 1433647) (lf 16443416725) (lf 3244381)) (node (lf 46731190542357) (lf 11946737814) (lf 123709890928797) (lf 138548935098396)) (node (lf 51131384569883) (lf 12953452704) (lf 1080995317913600174) (lf 51131384569883)) (node (lf 7084274890716363292816) (lf 8707854109071898132620) (lf 3326211) (lf 7084274890716363292816)))) (node (node (node (lf 2617368583) (lf 7046766631) (lf 53331750412305) (lf 3490079)) (node (lf 96216999387271) (lf 62126769446959) (lf 1777865) (lf 3457393)) (node (lf 1237127) (lf 846779546229620890) (lf 197919140020264) (lf 123158187999296)) (node (lf 88521357582479) (lf 15638012103) (lf 811091) (lf 88521357582479))) (node (node (lf 84122371432583) (lf 96218878664843) (lf 132505178579089) (lf 3391803)) (node (lf 7600842271574581174406) (lf 132503030833297) (lf 121510733373595) (lf 85771570872336)) (node (lf 17044376608787) (lf 106115557187765) (lf 1126030764498567338) (lf 128657893703776)) (node (lf 53330676293663) (lf 129206509478091) (lf 16980599019) (lf 53330676293663))) (node (node (lf 11476787339) (lf 4094042157) (lf 6241853525) (lf 3162443)) (node (lf 82814444134824463330082835) (lf 102266662445202) (lf 68725987057693) (lf 113259898847256)) (node (lf 120407060603019) (lf 9298010295745849426076) (lf 132507057627309) (lf 120407060603019)) (node (lf 123705863954585) (lf 7315529805) (lf 139104664395965) (lf 123705863954585))) (node (node (lf 112711552868493) (lf 1360113478899384334) (lf 14161600663) (lf 3473761)) (node (lf 954862087250813074) (lf 1360022) (lf 139103053717661) (lf 119857371365406)) (node (lf 85837127663781805736230924) (lf 1745101) (lf 1657386792527724592) (lf 85837127663781805736230924)) (node (lf 8265006124671490523280) (lf 1504246261309030414) (lf 3547567) (lf 8265006124671490523280)))) (node (node (node (lf 10134560903) (lf 11342766217) (lf 62128917192721) (lf 3309861)) (node (lf 113811198713999) (lf 62126769446929) (lf 123709622493337) (lf 3252619)) (node (lf 48932092846103) (lf 1126002723126591642) (lf 131957033337000) (lf 138551351017536)) (node (lf 87971601760398) (lf 14027399305) (lf 8389566549) (lf 87971601760398))) (node (node (lf 900803498022609030) (lf 102816082649227) (lf 132506252353681) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 132504104607889) (lf 1126020867820241050) (lf 105562780467216)) (node (lf 50031738724379) (lf 103916399665309) (lf 62129722712109) (lf 1966192)) (node (lf 35736342732817) (lf 129206375243915) (lf 16846250171) (lf 35736342732817))) (node (node (lf 13624500363) (lf 12684992683) (lf 14832804051) (lf 3490127)) (node (lf 14161191059) (lf 12685058227) (lf 139103322218715) (lf 86871887822876)) (node (lf 102815008776331) (lf 1441187618913452064) (lf 1135037413930401964) (lf 102815008776331)) (node (lf 106113677893785) (lf 14832738507) (lf 1139548160517701820) (lf 106113677893785))) (node (node (lf 25840603766799) (lf 97318524477583) (lf 14497136790) (lf 3178857)) (node (lf 17044108140551) (lf 1414163272303001642) (lf 1585320401323098144) (lf 131951999451166)) (node (lf 6936696433977169445004) (lf 13893181639) (lf 132507057856721) (lf 6936696433977169445004)) (node (lf 1482921) (lf 131405666967695) (lf 3457297) (lf 1482921)))) (node (node (node (lf 11208351879) (lf 15637749897) (lf 123709085573321) (lf 3326247)) (node (lf 96217938911367) (lf 106114751783081) (lf 1794139) (lf 3375485)) (node (lf 119307280507017) (lf 35738222026781) (lf 1630361895557480490) (lf 128656685744206)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 16443416757) (lf 18144022470673))) (node (node (lf 1006739467) (lf 837765199746654346) (lf 8855446076609772716176) (lf 3506497)) (node (lf 7674566190327676371080) (lf 8855301943827497287824) (lf 1810525) (lf 1179664)) (node (lf 50029859659787) (lf 139100906021021) (lf 139104396091627) (lf 50029859659787)) (node (lf 53328528744465) (lf 129207314768011) (lf 1711436585663037532) (lf 53328528744465))) (node (node (lf 86321394720907) (lf 11879686285) (lf 16443449557) (lf 3391835)) (node (lf 12013756563) (lf 16443220149) (lf 139103053766861) (lf 119857237147676)) (node (lf 120409073868939) (lf 106115489988768) (lf 16175194287) (lf 120409073868939)) (node (lf 123708011454621) (lf 14027432077) (lf 3162371) (lf 123708011454621))) (node (node (lf 43432789794827) (lf 1071953480082866342) (lf 53332287234073) (lf 3359083)) (node (lf 10268893319) (lf 103916399648939) (lf 123709890896033) (lf 131953073193006)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1085498367919587504) (lf 8117414157133615890572)) (node (lf 161630893957126) (lf 936862535504150670) (lf 3277077) (lf 161630893957126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bee14882970df5 0x1bec359828f0d6d 0x1bee1c983708d67 0x1cfe202838b0801) (w 0x18e43a0c6ab0c0d 0x1d1635586388e87 0x6123a3c74306b1 0x13c05347498282)) (q (w 0x25c20e84008e97 0x19062f786408e9b 0x18823a7c49106e1 0x6bc27d47518d56) (w 0x1c9c0a087088ea7 0x1d5e3a0866a8eab 0x1aac31647598312 0x1cdc20b86be8c5b))) (q (q (w 0x18863a286208eb7 0x1bea3a2c01d0805 0x1d7620186fb87aa 0xdc23afc6ab0d15) (w 0x1842211c41d0846 0x1a5c34346118bde 0x14ee1b4853b0c92 0x1a4c2fcc6730bf1)) (q (w 0x1d8e10282ee8ec3 0xd6a3b2c7510d15 0x131c3724767851e 0x1a4430647698e52) (w 0x3fc23b476b8c4a 0x1dbe0a081868edb 0x22c02282bf04c9 0x10123b8c04f013a)))) (q (q (q (w 0x1dc40fd475d8eba 0x1dce114826c8ee3 0x1dd60d781ab0d79 0x6623bbc1d3032d) (w 0xf742bf4779821a 0x11da3bdc5db0b06 0x61a3bec38b0726 0x18b431c477f8ed6)) (q (w 0x1e0e29f857c8f03 0x1e162f5862504dd 0x1e260c487878c1a 0x141428384550df5) (w 0x16b237dc4b9096e 0x14fc292478b8926 0xd643a181888f1b 0x1a84351866c8f1f))) (q (q (w 0x1e4e07d81928f23 0x19c23cac0fb032d 0x1a4432a47978ce6 0x1e6615983668cab) (w 0x195a3cdc4310a11 0x1d5c27c46578ce6 0x1a84351863a8f3b 0x17b431f83588f3f)) (q (w 0x1aac32e47a18ce2 0x18c23d1c66b0cbb 0x1a8c31747a58bda 0x198a3d3c6090c5f) (w 0x197434f47a58f4a 0x17fc34486148f53 0xdc2074c0e903e6 0x13a427285ff883e))))) (q (q (q (q (w 0x17fa30ac5050a12 0x13941b845ff89aa 0xeb425c468989d2 0x1d3a3d5c5b109be) (w 0x17ac3124487890e 0x1d3e3c2863c8c4b 0x181a3c2c41906e1 0x17bc31446078ebe)) (q (w 0x1eb611782808c53 0x1a823d7c4df06e1 0x17b430746a18d46 0x183e24985aa8bdb) (w 0xa023d8c09b0329 0x19141b447b3814a 0x7cc2f486188f6b 0xda4169864b0bd3))) (q (q (w 0x1ede2d985dc8c33 0xcc41b082550621 0xcd42d983148f73 0x1ef622584728f77) (w 0x223dfc09b0011 0x9fa3e0c15702a6 0x2640cc47c38472 0x6623e3c1570f8b)) (q (w 0xa9c1b047c9814a 0x1f362d885dc8f97 0x64a3e7c74f06b1 0x1aac32947d182aa) (w 0x197a3eac66b0fa7 0x195430647d78d46 0xff402880a68fb3 0xb5c17447db8806)))) (q (q (q (w 0x1f7e1dd84b28fbb 0x1f86190831f0dcd 0x1f8e384831f0dc5 0x1c923f2c2d901e1) (w 0xa023f3c6e1026a 0x1fae04e87e9846e 0x1fb6278834d02f9 0xb3a224c44908e5)) (q (w 0xa7c14147ef85b6 0x4cc37147f18402 0xc423f9c7090de6 0xbaa3fac32f0592) (w 0xf5421f47f7859a 0x1fe620184050726 0x1c923fdc5eb0d1d 0x1ff637087330992))) (q (q (w 0x19fa3ffc3dd0ab1 0x8a417d467f8d56 0x1d3c1ad46ab864a 0x7160e281929003) (w 0xf5c1e1480381f6 0xd5a402c4b7097a 0x1a6c2ef48078f3e 0x7cc00086131013)) (q (w 0x896112822b1017 0x1886136862106b1 0x177e2f085df0001 0x222f0c6a10d19) (w 0x954122468d82aa 0x1e063c082fa901b 0xacc407c34f06c1 0xdc2408c1f503ee)))))) (q (q (q (q (q (w 0x17bc31948138842 0x18ce316869e8bdf 0x14ba40ac0a1032d 0x149a40bc04f00a2) (w 0x1d7c32948198a7e 0x1a3c2f5863c8ca7 0x1a3e29f85d08bd7 0x12cc3afc4db0f5d)) (q (w 0x95c12e82808f5f 0x207610a82809037 0x9b2340c6a30d01 0x1a6c32747658eca) (w 0xea61b483a90c8a 0x140a2ffc4d30bfd 0xa34361464f884a 0x99c14786ff8dfe))) (q (q (w 0x1bfe35986fe903f 0xdf2410c5330b89 0x208e23c8473071a 0x2096244837708ed) (w 0xdc2413c5330add 0x134c281482989aa 0xc9436d482b8906 0x8c0138478905b)) (q (w 0x20c622e8370905f 0xb02419c37707f9 0xe6c1b8483583f2 0x12241b8483788be) (w 0xdec23c48398906 0x20f607081629077 0x20a241fc4b10331 0x7d415e484189a6)))) (q (q (q (w 0x14342d642bd857e 0x210e22b844c857f 0x1e12422c21d0b59 0x37c175441f883e) (w 0x211e08181930f0b 0x1912424c3f508e1 0x19161b480011012 0x652218c43106e1)) (q (w 0xf6c2824809810e 0x81c174484b8a12 0xcc418a484d83ee 0xe4c282484f8bb6) (w 0x117c2e848518a0e 0x215628a85a690a7 0x13ea3d0c7a109ed 0x19cc3494857882e))) (q (q (w 0x137c1d984b88d27 0x1db6243876c90b3 0x216e23c838d08e5 0xf8e1ed83e30181) (w 0x21760c2875709ed 0x182242fc2cb05d5 0x1e9c0c348618d46 0xe8c1d3864490c7)) (q (w 0x21962458472874f 0x12dc25980550785 0x14140ee843c90cf 0x21a61b7836d0a06) (w 0x1462435c2b30afd 0xe4401d486d8a66 0x75c1b143918036 0x197e430865e90df))))) (q (q (q (q (w 0x21860a084a70e92 0x21c624d849706e1 0x129a218c42b0861 0x13ea439c3a5026a) (w 0x21d60c387578eae 0xea43bc1330309 0x21e606380c3002a 0x20762b2881d0509)) (q (w 0x21ee201801f0fb5 0x21f602a804d0801 0x129443fc7a309ed 0xebc2a285249103) (w 0x7360e681969107 0x612338c6930ce1 0x10342b546938eae 0x221610a82068eaf))) (q (q (w 0xda2443c34906c5 0x1e7c2e2464b8c96 0x11c401284729113 0x100401083fc804b) (w 0x223619282f89117 0x11c2447c2b306c1 0x16aa448c02506fa 0x122c28148938916)) (q (w 0xbac0118206912b 0x1e8c27c489785d2 0x226e06e82ea9133 0x16fa324c64906d1) (w 0x169a44ec56b0bc2 0x50417e489f88b2 0x228610c851685fb 0x129a451c5950b85)))) (q (q (q (w 0x122c44848a58282 0xfb43ea84f8914f 0x198a455c0791153 0x57c25e46638ce6) (w 0x149402b83c0915b 0x18cc2e148af8a4e 0x22ce03c81869163 0x1f9245ac37307dd)) (q (w 0xd4c37f47e581aa 0x1fb603887ec8dff 0x1d323f5c5650fd5 0x16bc42c474d8aca) (w 0x21a6273886890b3 0x22f2c5e50001 0x178c00045e78bce 0x33e2fe80ce8003))) (q (q (w 0x7ca2f1c61303e5 0x18ac16a41f38c2e 0xda6323836885ab 0x33a2fec6a30c01) (w 0x1a442fb40cf8d32 0x180633986028bef 0x18122fdc6430bf5 0x1a6c32646038c86)) (q (w 0x184e34d861a8c0b 0xda2000c69d0001 0x1a5c32443698d3a 0x17ce33485f28c2f) (w 0x17d22f2c6690bc9 0x18dc30f45f58c6e 0x187e31b86348c37 0x22322f3c6370bcd))))))) (q (q (q (q (q (q (w 0x64103462b826e 0x18d618f83568033 0x90a31bc3e10b01 0x95c121464380a6) (w 0x1c07083170626 0x19262f5856e8c8f 0x155a326c7d9030d 0x19a62be858304c2)) (q (w 0x19ce2ea82630aa9 0x15ba348c3290bd1 0xb7407746978ff6 0x64c0bc817b01a2) (w 0x10b40ee85068d33 0x19241ac469b89d6 0x17862f085c08c93 0xfb234ec86305f5))) (q (q (w 0x1e4208864d8c9a 0xbaa431c1a50d47 0xcd42eb488d8586 0x22e610a82e8916f) (w 0xe9a45dc6a10b85 0x1ea425243a7888a 0x22f63cf85c28f53 0x170a45dc8bb0c11)) (q (w 0x1ea619281370f52 0xd5a1f8c65507e1 0x16aa3a1c1850e86 0x230622e88bf88c6) (w 0x14bc461c25b0ab1 0x3cc23b48c58a4a 0x232600f8008918f 0x65a465c53f115d)))) (q (q (q (w 0x73c3ca48cd811a 0x1ea626487a88f2b 0xd9c1b1825d0575 0x2346299856a919f) (w 0x18aa44fc573113d 0x13242c985891162 0x19ce33985d09163 0xee446248d38b36)) (q (w 0x23562cd85aa918b 0x226a46bc58b0b81 0xb7c2eb489b81c6 0x5ec06980ee91b3) (w 0xf5c292417f82fe 0x1464126853c91b7 0x14f607d8472849b 0x13be27784f106e1))) (q (q (w 0x1132429c45d10a5 0x237623b847101ba 0x15fa46fc5b70bb9 0x11da470c581072a) (w 0xf641e148e38202 0x185c33384d08787 0x15041d9852489a3 0x76c15b83668ccf)) (q (w 0x1e0e2ad878291cb 0x13da33ec5e90cf9 0x12e2473c5c30f22 0x12ea474c15f077e) (w 0x612475c15f077e 0xe643c148ed8f3a 0x53418a47838726 0x141a478c23d11df))))) (q (q (q (q (w 0x38c32348f38862 0xcc411a83148c8f 0x14e629c856a91eb 0x23de47984830a09) (w 0x23e61b6838b11b9 0x3c247dc5b50bb9 0x23f6094812b01a2 0x137627084dd06e1)) (q (w 0x149429783e11185 0x23fe2ad85dc9187 0x15ba480c37908ed 0x1712329c3ed0ca6) (w 0x133c19284f90f22 0x1e4600f82ee8b8b 0x13ea481c54b0ba1 0x1d445a490588f6))) (q (q (w 0x199a45ac19908ee 0x14441b846678b6a 0x123c2428370920f 0x242e28885ac9213) (w 0x622486c5a30b55 0xd6208ac0b7022a 0x16742d4490f8642 0x151c19e85d69223)) (q (w 0x175c182852c9227 0x21661d988590a8a 0x16aa48ac3950b59 0xb7c2d149178b3e) (w 0x246e1a685d69233 0xae248ec5130b59 0xf5c44a491f84aa 0x7dc2d1492187aa)))) (q (q (q (w 0x110c1d349238a2e 0x110e2d785dc874f 0x1612403c8070b85 0x98c2ea4925855e) (w 0x24a61ed8370924f 0xd82468c40d11a1 0x1584221492b8662 0x24be12d823e925b)) (q (w 0x1d161bd874508ed 0x81a498c45906e1 0x166c1b849338a26 0x234e4698370926b) (w 0xc4a49bc56111f5 0x3b4171493981b6 0x24ee338856e81db 0x237249ec4dd0971))) (q (q (w 0x100249fc36d06ee 0xdb42794941809e 0xa4c14a85e89287 0x251e0ed8362928b) (w 0x1d224a4c3d71061 0xe3c1fe494b8c22 0x204e20d8812929b 0xdc421085110cd1)) (q (w 0x108441946698aba 0x1e0c42983708843 0x19c427d47838a7e 0x12d2429c56b1067) (w 0x11321fcc47907f2 0x19c42b8494f88aa 0x254e081819292a3 0x107c4aac8390a11)))))) (q (q (q (q (q (w 0x25662ce85aa92af 0x142428384990d11 0x257632b868292b7 0x15f24afc4191071) (w 0x25862a585d10b4a 0x16a44b1c45f0b45 0x105c49d885692cb 0x259e09b84a49277)) (q (w 0x25a601180dd0011 0xc524b5c37b08ed 0x32c074496d846e 0x94408c845105a6) (w 0x5b40b584a50422 0x180c32e835706b2 0xc7c33a866b0c82 0xf4422886188197))) (q (q (w 0x5b40b5821104a2 0xbec111828081d3 0x11dc22a875c8423 0x243a128c83b06f6) (w 0x17ac41342d39112 0xa2414585e288a3 0xc843c0890e8bd7 0x4ec09f85e48c33)) (q (w 0x13ac27383708ebb 0xd5a4b7c5031113 0xc524b8c31b05e6 0xaa4140497382a2) (w 0x25de14e828092eb 0x20a24bcc09d0809 0x2034142482988ba 0x384259480d8506)))) (q (q (q (w 0x1f541f6497b8972 0x25f621385068fab 0xe424bfc34106c5 0xe4605f80c30436) (w 0x31c10f839d10f1 0xc5406f831090f3 0x260e12e85809303 0x1b5a4c2c135030d)) (q (w 0x16d446249878372 0x16c43d748c58ac2 0x1aac31988208f5f 0x1d7c25b46ab864a) (w 0x7f413749898b62 0x16b449185aa9317 0x11c44b484769247 0x22b62dc88ac92d3))) (q (q (w 0x1d9641382290ec9 0xd624c6c3d50875 0xb5c1a847818f02 0x263e172831686a3) (w 0x224c8c94f08ed 0x115c494499381b6 0x1f42494c4bd0972 0x112c41147d1820a)) (q (w 0x92e125880a932b 0x114614b8451121d 0x11da4cbc55f0501 0x26661bd883b08aa) (w 0x1562346c1590d19 0x24bc292499b87c2 0xe2c494492f8a5e 0x6524cec4050802))))) (q (q (q (q (w 0xb3c175499f82b2 0x2686177820703ee 0x1aaa4d1c99108f1 0x158446f46ab899e) (w 0x16542f0856c934b 0x17862d685ab0a1a 0x11da4d3c2ad1255 0x24624d4c399071e)) (q (w 0xf8429649ab8b9e 0x26b62da83b30972 0x26824d7c2630ab1 0x16e418a47918f22) (w 0xba408489929363 0x15742ee49b385de 0x7d410a880e936b 0xba4084820703ee))) (q (q (w 0x15442eb49b785d6 0x26e613281fa8aa3 0x6524ddc2d7059d 0x14442be49bd828a) (w 0x149c1ec852e937f 0x1ec04286b09383 0x1bb403b86b89387 0x10442b849c39386)) (q (w 0x214e2068852938b 0x1ada3eac7d509f5 0x271e38786eb035a 0x1c0c37681330db9) (w 0x272e26784f69393 0x1c324e6c40d07d9 0x26bc18a49cf851e 0x22de2d988b6935f)))) (q (q (q (w 0x274614f829903f5 0xa0413f804d1191 0x274e11b80089193 0x23224eac1570629) (w 0x8b44ebc3151302 0x210e256884293b3 0x48a4edc55f04fd 0x16e425c40338066)) (q (w 0x103c20b87208247 0x131426386e693bb 0xdf41b6844c8dcf 0x160a4efc94f08ee) (w 0x12d42dd49e18862 0x279607182ce93c7 0x15fa4f3c7d307d9 0xe941f549e98a7e))) (q (q (w 0x27ae1d283ec87d7 0x254a4f6c14312a5 0x9c4c849ef82a6 0x27c0cc4991905e) (w 0xfc4330409f8216 0xbc21f8c4a306e6 0x2340044661840a 0x56c4d849f1810e)) (q (w 0x27ce01081989363 0x264c4fac0ab0331 0x27ce08589f293ef 0x11ca4fcc0211345) (w 0x133c39549fb889a 0x19da373c6e70dbe 0x155233bc1ff0c26 0x1b9c3fe472b87c2)))))))) (q (q (q (q (q (q (q (w 0x1bd629986f48dcf 0x1cae2e9872b0ba9 0xdc2047c08f04f9 0x10e2216c42d0866) (w 0x1ff61ee83950aee 0xf6c344875f09e5 0x25da4fec46309de 0xe6445049ff8ac6)) (q (w 0x16b2500c5a90b56 0x168c22f836d1142 0x2c0164a039402 0x103427c400b8712) (w 0xa0c0278244805b 0x25ce19f8972940b 0x1a3a503c33506c1 0x1612347c53f11b2))) (q (q (w 0x27f42eb48d98a22 0x10c428149fd8ba6 0x282e1d284a69413 0x113446e800506f9) (w 0x9b402082fa941b 0x10611487510c5a 0x1002507c4c50ddd 0x1762508c427012e)) (q (w 0x145a509c4ef069a 0xa7c1b34a158aba 0x279616d89e4942f 0xe5428b857b132d) (w 0xdb41b7843c932f 0x286e16d82e89433 0x1fba50ec9e505d5 0x2250fc2eb01be)))) (q (q (q (w 0xe3c4484a21820e 0xd1c1b04a2388e2 0x13c13f4a258532 0x28a622c844c944f) (w 0xbbc17480db059d 0x110e2b184429457 0xa0a516c3970071 0x21c43cd4a27944e)) (q (w 0xc0c174479b86d6 0x1f043bc4a2f9456 0x28ce1c785ac9463 0x8dc4c94a3588e2) (w 0x1b9a51bc313062a 0x19e251cc4bf096e 0x28ee107850f06d2 0x1dd435881c30de1))) (q (q (w 0x1bee26c86fa8eeb 0x20a22d0c5a106e1 0x118c4d548298912 0x210e07088429357) (w 0x23d2333c55b0ccd 0x1dd44e348f58b6e 0x2e106800a8eeb 0x23a24e3c5651421)) (q (w 0x16dc47548e98b6e 0x23c62db88f091d7 0x27fa489c5af1225 0x156c4f449ff8462) (w 0x1a3e2d7868e93d3 0x19824b9c5b312e5 0xe4c47c4661821e 0x28462478a3491f3))))) (q (q (q (q (w 0x21623c1c5af0f05 0xc05748598b6a 0x157421040ad815a 0x1086247893e815f) (w 0x22c242cc4df10b1 0x4dc06548b1864a 0x155612d85548197 0x28d602a84af0789)) (q (w 0x2672403c32b100d 0x1e5c27b4a3d8772 0x29061a18360947f 0x103c3624a4383f6) (w 0x20e42d54a458e46 0x217e081885e948f 0x208a524c2d705d5 0x141034a4b8882))) (q (q (w 0xb5c5178a4d859e 0x29463508820949f 0x287c0cc466d8cda 0xba406d89ba943f) (w 0x280417749bb85de 0x29560da86da94a7 0x295e37881e50d61 0xdbc22b843d0a05)) (q (w 0x15c11f4a5986da 0x143a11fc5270a4a 0x854515467d8cfa 0x29760e4897e94b7) (w 0x297e4d982050011 0x298608181090011 0x1c6a531c2df0b51 0xb9a532c6bd0822)))) (q (q (q (w 0x24c3bb4a67859e 0x16a416d82ea8eef 0x149c4e0855894d3 0x1e16081878494d7) (w 0x297e52f8a610f92 0xea28fc3a50a3d 0x12142d54a6d873a 0x10a421281e894df)) (q (w 0x29ce04b80c094e3 0xcc453ac32f03f5 0x25964b285ac94ef 0x7e43fa86430625) (w 0x81c1734a79865e 0xbaa173c00501b2 0x14042c24a7b8202 0x29fe2a685d694fb))) (q (q (w 0x2da540c4eb1071 0xb240fd47618ec2 0x2a1614c892a9507 0x29da543c4590b45) (w 0x9cc1b04a778402 0x17723fac32f0fea 0xa7c1b04a898b72 0xc5402a81609517)) (q (w 0x118c4914a8d9302 0x145c1ca894c951f 0x2a462b285dc929b 0x16dc11c856313ad) (w 0x2a4e013840293af 0x4be098812f0bcd 0x133c098c66d0059 0x2a5e07b85e6952b)))))) (q (q (q (q (q (w 0x2a662dc81510971 0x25d2451c8a30b55 0xcec54149758abe 0xc3a54dc317062a) (w 0x2a0a54ec3370592 0xbaa54fc2ab0562 0x2a8601182031506 0x174a551c671104d)) (q (w 0xe344184aa58b66 0x28821c6c47308f2 0x12bc54648318cc2 0x7c00e82ee9443) (w 0xe541c985ac803f 0x2aa616485a2954f 0xbaa54ec14d1539 0x2aae166830f01b2))) (q (q (w 0x149a556c5630a5d 0xbaa557ca6b04c2 0xbfc1b04ab1820e 0x2ad628989649567) (w 0x258c2d184590049 0x16cc19c8312804b 0x2ae62d885d4956f 0xba255dc22d1301)) (q (w 0x7ec4998abd8596 0x3f40f44abf800a 0x1b7a07ec9b305de 0x1e1c0c3876f0266) (w 0x66437989c30e12 0x7c07e81fd0046 0x66c15b82871116 0x16c455f81630012)))) (q (q (q (w 0x144427789490af6 0x1bf444782ad0b52 0x17642e985ab09fa 0x1f2c552836106c6) (w 0x47408681e881fb 0x3f400180071342 0x16ac28884fd09de 0xd8c55285d90b52)) (q (w 0x3f63e58361056e 0xd8407e85790b51 0x13f62d7881881fb 0x7ea2bcc5b30621) (w 0x223c07e87878b3a 0x16a207ec361055a 0xab407e85750f0e 0x7ea07ec88f06c2))) (q (q (w 0x1e1e07e8343068e 0x124c0f48105143d 0x2a9c1b8842f0156 0x161421888130abe) (w 0x16b42e6859b10d6 0xcd400280070b52 0x3f428983670692 0x1cd2055c7870566)) (q (w 0x1e2c0f448198452 0x1e1c159851306ce 0x16a2447c0fd0692 0x144c2ae857f0b9a) (w 0x15fe3c382b301fa 0xc02c818f1045 0x42c4f984789293 0x24a422689490012))))) (q (q (q (q (w 0x62c0c68a1e9253 0x90421d83df1252 0x16142af8aa7131a 0x17342e4859b10d6) (w 0xcd4447857f0b52 0x3f41b389e9068e 0x1e1c28980ab0566 0x2a9c21783708157)) (q (w 0x17342cd85850aff 0x1e1c28982b301fa 0x1e1c28980ab0b52 0x16b42e68a7c8157) (w 0x144c1b380ab0b52 0x2ae07e87870566 0x13f207ec3350af1 0x157c37e44fd8ab6))) (q (q (w 0x1e1e09a86d88af3 0x21ae0d281a90d79 0x223e136876b0edd 0x434175492980ee) (w 0xb404287589293 0x27a614783589367 0x1e2253ec20f0a1d 0x1144dc4aa5810a)) (q (w 0x1acc38a49b9809e 0x69c37946b3903e 0xaac1b2481f8da6 0x2afe03b818686cb) (w 0x1a42494c2291251 0x104c29c4691864e 0x1334265864a8a73 0x2b0e1df852e9583)))) (q (q (q (w 0x9ac136800f03fd 0x15ac1c384fa801f 0x10341d44ac5882a 0x2b1426284cd0996) (w 0x1fec3cb8821104e 0x18ec31e863f0d42 0x16fa1d4c53306b2 0x162626284a30b12)) (q (w 0x3e2f18613001d 0xa0229dc3d30a75 0x2af451545e38476 0x1fa604487e8957b) (w 0xa02563c4c509f1 0x8141414ac9813a 0x5144044acb8146 0x2b361dc888a9013))) (q (q (w 0x22c567c3bb0801 0x2b4e24e85aa95a3 0xa0256ac2971389 0x157c2ee4ad7850e) (w 0x2b6e1a0886e95b3 0x21c2563c417158d 0xe0c32248718832 0xfc22980c9001a)) (q (w 0x13dc27c85c307a2 0x5b40b58187030a 0x18042f687970d3e 0x133c17c86310c5a) (w 0x23b2006c3250266 0x1f2a01fc141098a 0xe5c2c140c985ae 0x14444f0416b873a))))))) (q (q (q (q (q (q (w 0x166c216850a82db 0x125c216439d893a 0x169a229c5050a0e 0x131c51f46018b96) (w 0x13142e146458c62 0x139c275895693c3 0x141c540850892af 0x2a062cd8812947f)) (q (w 0x179256ec28704dd 0x143a56fc08100fa 0x94c2b7856d070a 0x156c2c0424f849e) (w 0x9b2571c53f15c3 0x14c4ce476b8ed6 0x1202297c52f102e 0x1472240c3690cb6))) (q (q (w 0x8a429980410752 0xa3c1ac86390cfe 0x153c48340418642 0x15fc1d4c5810b06) (w 0x205e4c582ee8cb7 0x280a483c22905ed 0x16aa4c5ca0105b6 0x24442ce85170732)) (q (w 0x2b9e1008a2a95cb 0x1772574c0850edd 0x3cc1774aeb8b76 0x2bbe41c850495db) (w 0x2bb60c481fd15d9 0x225a229c1e308a5 0x1d6427d4af1854e 0x23be11b88ee8eb3)))) (q (q (q (w 0x2072579c14d1535 0x1dc3c74af5813a 0x2be619586dc95ef 0xdc457dc5150b59) (w 0x2bfe08e85aa95fb 0x1b0a57bc28d15ed 0x1b0e4ee86b9081a 0x277638e840f0d7d)) (q (w 0x2aa242ec13510b9 0x26ac2d5446388c6 0x131420787189603 0x160a581c4f709f6) (w 0x2c162148513056a 0x2c1e116829b0501 0xa0a584c0850311 0xdc2585c2a10402))) (q (q (w 0x152c2eb4b0d8a2a 0x2172587c4ef06e2 0x1ec310485d898e 0xcf453f4b11851a) (w 0x1a5e34b860c94ff 0xf0e02b85230785 0x34e069846701e1 0x3c620689510059)) (q (w 0x119c3f24523851e 0x283e50786f892a3 0x1cf6372832b0e79 0x15c2589c04d02c1) (w 0x12fc27c4b15857e 0x26163088984962f 0xbea58cc10105dd 0x18c41ac826984d2))))) (q (q (q (q (w 0x2a0c44b4b1b8c7e 0xc0028160963b 0x7ec5418ab6963f 0x25464a8812a956f) (w 0x1292494c28d1251 0x1aba1d3c4a7074e 0x1c82253c1bb0386 0x175a590c71f0a66)) (q (w 0x85c00c4b2389c6 0x85e46a8afc8033 0xbf257ec1a30db5 0x131c43942fd8452) (w 0x2c9612a81fa90e7 0x4cc0c34b27843a 0x68c4c286649653 0x4d4351466590e6))) (q (q (w 0x8a436046a3874a 0x6b435746c18d6a 0x1dcc38f48738346 0x7e415d471f8e06) (w 0x261c358498583ee 0xb6c307487390e6 0x1c0c04286e8930f 0x2cb610a82ee9657)) (q (w 0x1ae639082910d71 0x2cbe0fb821d12c9 0x1b32598c3bf0011 0x1b22599c1af0352) (w 0x1b1a59ac1af0382 0x1b5a59bc1a90346 0x2cde59b86c9036a 0x9ba1b2c1db06c9)))) (q (q (q (w 0x2bb6314861115da 0x45630885fb0229 0x2ce636e84cf0e45 0x13ec27b84c51489) (w 0x2cf653885809677 0xac459fc1db06cd 0x2d0e10c89649683 0x1b225a2c98b05dd)) (q (w 0x1ab25a3c1ad037e 0x2d1e5a386b10352 0x1c8a5a4c34503f5 0x197c5054b4b9642) (w 0x11940774b4d830e 0x1d62232c17702f6 0x251a5a7c9c30d86 0x2c8c0f449478692))) (q (q (w 0xd8c1b082ab04c2 0x156c29f823e9647 0x16cc5918b1c847f 0x9c4114b23866a) (w 0x27225a8c2ef08f2 0x27260c48185010a 0x1dc20b82910ec9 0xd8415881e88ecb)) (q (w 0x7d40fb834f06c6 0x2d56247851696a7 0x2d662d58b578b52 0x2cec5228b030d75) (w 0x29163a0866b09f6 0x16a21b2c34506c9 0xbbc5a8821913ca 0x2cfc5a94b0385d6)))))) (q (q (q (q (q (w 0x50435a4b3b8562 0x6240c280770d76 0x2cfe13388968d77 0x6225a9c8ff16b1) (w 0x15ec3ed89c3148a 0x176c2da8b59056e 0x99c087846d16a6 0x16ac23d85a901e6)) (q (w 0x13ec20786c0948b 0x1894335871f04da 0x270c0c4860d0e82 0xadc2bd85750fb6) (w 0x2914087846d16b2 0x16ac2d4828708f6 0xb3c16b82db06c2 0x6a41338b3f01b6))) (q (q (w 0x53c25a462581e6 0x1c7e53489648d83 0x189c3cb89dd09f5 0x11ec43d89c304de) (w 0xa1c15b857b0aea 0xb5c16d83610b56 0x24cc0028027059e 0x262c15bc1fd04ce)) (q (w 0x1c7e17582ef0e3e 0x13dc27d840d1671 0x6a4312871e8fb7 0x1e4454989a08c4b) (w 0x226c5a8471f85de 0x7dc5a18a2a90f7 0x269c58e46258c4a 0x2916312826713bb)))) (q (q (q (w 0x1d66042840d0eb1 0x24aa53cc2c914f1 0x7ea549ca83153e 0xd82549ca930f72) (w 0x19d4199862915ba 0x1b0c46784fb03d2 0x2b7627a82671386 0x243258ecb45112d)) (q (w 0x259428b836d0732 0x243644b83998592 0x29163128a4504ce 0x1c7259cc1f71569) (w 0x1f6c33a86111612 0x13da3edc0f30e6e 0x1cd437184cf0cda 0x1f6c4d287370e72))) (q (q (w 0xd8417783190666 0x2ce40fb8b2f1406 0x19b60d48625148a 0x1f6e335840f13cd) (w 0x1b7a4f3cb391489 0x192c09785e70276 0x6140c485390102 0x1aa435286110ff6)) (q (w 0xf439b87390b86 0x28e425b80250012 0xc0422c80f3059a 0xc6419989ab145e) (w 0x16542d182ef05d2 0x16ac50183610a1a 0x11ec27a8b2f0b5a 0x11fc52289e703ee))))) (q (q (q (q (w 0x6a4312866d08fa 0x1b7229cc0ab025f 0x1da4206871910ba 0x2cac0a087188c4b) (w 0x19b60c48185010a 0x1a96371885d0e4d 0xba444b821506c1 0x13dc31284fa8ed3)) (q (w 0x19b44a387410cd6 0x29bc2264625969e 0x2d4a336c0e313ca 0x16b24f3c8970fde) (w 0x28ac259821908d6 0x12fc4f381f71662 0x27243a0866b09ee 0x41c5a78625128e))) (q (q (w 0x16bc13380f3021e 0x2d4444d89e69393 0x99c2d789c91606 0xbac3368b509393) (w 0x159c3e6862501e6 0xb3a312c2671392 0x8641038897000a 0x16b42d5859d1456)) (q (w 0x18944f3c47b1393 0x14e409781a904ce 0x2d642ce82ce8c4b 0x1f7c0044a45912e) (w 0xd242e489ab0d4a 0x28ac500821506c2 0x41c2358a4503ee 0x1a964e480f3021e)))) (q (q (q (w 0x1b8c3938645120d 0xc641a487350e12 0x81c3d5821506c2 0x2794167883b01be) (w 0xb0c50089090b3a 0x24b435282eb05de 0x279c13381a91392 0x14e4097862504ce)) (q (w 0x2a6c0b888b68693 0x2a0c0f4825504c2 0x7f410a8adc8c4b 0x191617582ef153e) (w 0xac454f884d1525 0x19140798b4f021e 0xcd42d9826706c2 0x244c0b888f48c8b))) (q (q (w 0x225c54f8a8303d2 0xd841b185ad043a 0x85454146a5866a 0x213650382eb05de) (w 0x11ec3db86a50acd 0x44427a82670c8a 0x4bc1a485390352 0x225c54986248c8b)) (q (w 0xcd41b183610b66 0x1cdc49d86be8c4b 0x123c27788b70a62 0xac410e81e90b5a) (w 0x269453c84f50c4a 0xd8414383630b66 0x1082312c267066a 0x16b410e85171646))))))))) (q (q (q (q (q (q (q (q (w 0x99c19a84f506c2 0x6a429c862508f6 0x4bc32283490222 0x6a659c89dc825f) (w 0x2d22097c12f0de5 0xd0459b434995b6 0x13d43568b3b03f6 0x66c1b1836704ba)) (q (w 0x189613082ba8a73 0x7ea1afc34f06bd 0x1b1c1b281db12fe 0x19161a4886e86cb) (w 0x1a964c282df06c1 0x11cc092845b0fc9 0x1b4a22dc10114f6 0x261c0fd47e5825e))) (q (q (w 0x225c5278361055a 0xd9a437c8ff1672 0x25940eb8645043a 0x280c51541d795b6) (w 0x2c7457f88ce8c8b 0x21bc32281f70d4a 0xd92437c2670fca 0x2cec44b82c3001a)) (q (w 0x13d436586d50a72 0xb5c44b400d8166 0xaac1a4834f06cb 0x7841b383630562) (w 0x4bc133886f001a 0xbbc1bd8206801b 0xd260808b5108f2 0xd7a29cc027040d)))) (q (q (q (w 0xd7e0fb81f50562 0x1b2e44b8a4d1455 0x1ce439a87650d7d 0xd8415987370e12) (w 0x1b560fb81f5069e 0xbba0ebc1d70fc9 0xd8c08e82bb056e 0xb5c2d585a906c2)) (q (w 0x225c36582db03f2 0x1f9400682670daa 0xd8a006c1d710e6 0xd7c44b86cb05ae) (w 0x1f940eb800d03c2 0x1b7a006c6f304ce 0x27220ebc8770e92 0x1f9400682670926))) (q (q (w 0x7dc5018b18801b 0x3413381a9121a 0x2cbc0fd42b78fca 0xd8c1b3832f0662) (w 0x1b563bf826c86bf 0x22dc3dd88430691 0x277415d862504aa 0xadc3f28a0704ce)) (q (w 0x40442642bb801a 0x3415d87e503ea 0x24dc36742bb856e 0x1b54173808502c2) (w 0x29e4111823d025a 0x2a7c0fd80fd0626 0x251c0f082ab0562 0xd8c143819b0576))))) (q (q (q (q (w 0x16cc0978267140e 0x1bcc15b800d066a 0x16b408e884c801b 0x2207ec33506c6) (w 0x1efc200412f8776 0x1c7c5a841e1825e 0x16a42bd810d0cda 0x217c16b87ef06c2)) (q (w 0x99c59c86cb112e 0x23fc2da855b001a 0xd9c15986ca8563 0x78215bc1c914ba) (w 0x20fa0f0c71f0212 0x7840868b510f22 0x15d42bd85dd0b76 0xd8416d885f0b52))) (q (q (w 0x26dc40886cb05ae 0xac40068267056e 0xac60a287b083c3 0x29741b38a5b119d) (w 0x78400682670392 0x261416b8360856f 0x78415b8645136e 0x220f0c00d04ce)) (q (w 0x21c4cf42b7803e 0xb9e08488cc8577 0x27b417388090011 0x340f081d105cf) (w 0xd3c0868a488693 0x7441b183670556 0x78600681e10692 0xaae4f8810d032d)))) (q (q (q (w 0x65c0268847056d 0xe5c01d42b78326 0x64a1a4c0bd0186 0x26c0cc466d828a) (w 0x1b7e2ad88de8d9f 0x29b23b2c3d71469 0xb84069477f843e 0xb8613386b281a7)) (q (w 0x2bc2359c55d1609 0x16bc11f47b18a26 0x1efe0558b38847f 0x5b222ac45514b1) (w 0x6ac57b416d86da 0x1a8e0cf86a28fcb 0x2cf2127c1f1049d 0x288418a48098aba))) (q (q (w 0x4560d28114907f 0x217232dc2af0cb5 0x6a40f0485d8346 0x95442741a984ce) (w 0x2644518484f9256 0x217e086818d02b6 0xbac17782c91405 0x6a40f0800d021a)) (q (w 0xd0c4c283608353 0xd0e09784b883c3 0x213a1cfc373073d 0x1edc42682cd10be) (w 0x21be08682ef05d6 0x8542ee85c906c1 0x11e450086cb07f6 0x37c071877913ee)))))) (q (q (q (q (q (w 0x21bc1678005000e 0x78408682ef05d6 0x6a413381d10156 0x43415b41e1801a) (w 0x78600681e1056f 0xf021fdc5330e5d 0x11e629685270ac2 0x10c240ac1091029)) (q (w 0x125c479486f89a6 0x1ec42d444978a0a 0x29aa3d8c2d705be 0x4dc393487384c6) (w 0x158c3e148cd8dc6 0xb3400447c38402 0xe60b58038919f 0x5ae2848a2d0255))) (q (q (w 0x1afa22ac4550899 0x231a479c7370522 0x158c46f48c786e6 0x14a413a840091bf) (w 0x7dc57342758ac6 0xd1414c836091eb 0xd162b188fa8533 0x23ee192813305f1)) (q (w 0x9fa45cc8b9112d 0x1e8c5054907940a 0x4de09b84c7005a 0x1bf4496c1e10e59) (w 0x1bcc43b86e2928f 0x26165208a2a92ff 0x178a4c3c2cd1561 0x41c3de45e38112)))) (q (q (q (w 0xa0412c83488f7b 0x2ccc59a86ea84b3 0x30402f81ea9323 0x6fc35b499f818a) (w 0x26de0e38952837f 0x26b629689ad135d 0x14a420082610ffd 0x8ec1de809d0502)) (q (w 0x24c0e647ff8ac6 0xee42da897a839b 0xc5419e8ab692f7 0x8cc55b49af8b66) (w 0x1eac1b849af935e 0x233c18949c986ee 0x20ce419857093cf 0x24ba0dfc1bf0d99))) (q (q (w 0x7ea497c3b90ac2 0x2bf437549f78696 0x282e11d8ac2940b 0x28140dd81af0dad) (w 0x1c440d786f2940b 0x8462f782109443 0x178a516c0990ef1 0x119c0be45e38ac6)) (q (w 0x250602b89409463 0x101251ac08912e9 0x277c4114a458aba 0xa8c100827e93bf) (w 0x95c11f4a498abe 0x25b44f34a4d89fa 0x279e2da8a0a92db 0x1f32505c89b1341))))) (q (q (q (q (w 0x204c1fe47cd8abe 0x70c0e086ac949f 0x1b6c0dc86b68387 0x13c3bc41b9894e) (w 0x10a456844a79362 0x223417c49b18aba 0x1594406488d8c62 0x14b2406c2050146)) (q (w 0x20ea2a4c2350a92 0x29664cc8005089a 0x1b3a4fcc00513f1 0x8dc18b4a5d82b2) (w 0x27443d681fa94d7 0x29b61da84b28f5b 0x10f2244c489127d 0x41c4ca443d954e))) (q (q (w 0xed40af84b8932b 0x2a4e1c7837c94df 0x1d3e3b3828f0e9d 0x1c0a433ca6d10cd) (w 0x29b637686dd11f6 0x16aa55bc3770d11 0x6dc3564a8f951e 0x73607d81cc9587)) (q (w 0x1aba568c8430325 0x1b1a56ec1b3037a 0x294431d4ac39586 0x2b9e1c5847094a3) (w 0x149206bc0d701dd 0x2b745614af187ba 0x2b7612f82c09587 0x2bde010801d08ed)))) (q (q (q (w 0x1abe0d581a10d5d 0x1bc2252c1410949 0x21ae5a386d110d6 0x1b6c366819d0dd5) (w 0x2bf60d386c6833b 0x103c03d87db09f1 0x1b440de86bc8fb7 0x1e7445941c38386)) (q (w 0xf6c31b4aff881e 0x2c0e14b86be8c6f 0xd9a37ac6f50ded 0x22644524845908a) (w 0x68457e4899835e 0xfee1fd873095fb 0x2292436c3a510d9 0x14220d7c1af10fe))) (q (q (w 0x1db243fc43303c6 0x684378437986f2 0x1db6502870f0dc2 0x229629f855b11c1) (w 0x24024a1c36b1285 0x6fc3874901821e 0x6cc36b41bf8386 0x6760ce8afd0d92)) (q (w 0x2772502caf90e45 0x27a257cc5ad0a26 0x103c455479f8f3e 0x11dc22083f09157) (w 0x7b423243f188e6 0xb41aa88268883 0x1a0c33f87970d16 0x1e7c4104355881a))))))) (q (q (q (q (q (q (w 0x20860d688aa8f3f 0x117622b845d1121 0x22ae21981d30a11 0x2bf636b81b70d61) (w 0x1cc435e86a30de1 0x1a8e39286e10e5e 0x2c162ad85130af9 0x2832357c6af15f9)) (q (w 0xbc257ec89108ba 0x210457e42f19062 0x2c6614086fc95fb 0xc9637183250e11) (w 0x277444b82d70d95 0x2c8e4208502963b 0x5b424588410c9d 0x1e963d289669657))) (q (q (w 0x1e1a4b3cb010a05 0x16aa3c3c1850e92 0x1e40c44a1d943a 0x2cc603b81889603) (w 0xfba4fcc01d13f1 0xa5c3c748c7918e 0x11fc3254b3780f2 0x286c2d54b3988fa)) (q (w 0x2cee1658ab09437 0x7aa59ec1070891 0x25aa035c0c100d6 0x7ac05e496b821e) (w 0x16ac2888930967f 0x2141f749318b5a 0x102426184f8968f 0x11cc16d8a869693)))) (q (q (q (w 0xbd43484b4f85d6 0x57c4c7827c96a7 0x1f644e6498f846e 0x2d6e4d4851696b3) (w 0x25da5aec0f50bcd 0x54454d49778abe 0x1dae3b5818896bf 0x82c1354b6180ee)) (q (w 0x44105824a84d7 0x9bc13680cd0086 0x18443148189030e 0x10c2f3420b85a2) (w 0x9bc13680cd0022 0x1d043a88b09030e 0x15344c14043810a 0x1ae03580c48497))) (q (q (w 0x19f2136c89b1045 0x9ac00742138426 0xd6c105835884d7 0x18a440b420b8c82) (w 0xe3c45082ee8cfb 0x124c23b88178b5a 0x2d8e1ee852c9307 0x118416c812101dd)) (q (w 0xc4c024817d02f6 0xb660a68007062a 0x17a25b2c39b0075 0xcac4f442498492) (w 0x131c14787a096cf 0x20fe41f852c96d3 0xc5a091c15b0245 0x233a5b5c2cd01b2))))) (q (q (q (q (w 0x2db617782eb040a 0x1d925b7c5b31301 0x1d9620183ff0ac2 0x217c17744ff89fe) (w 0x23420a9c10b02a6 0x143427b866f0ff6 0x19be2d585a908f6 0x12a242fc373168d)) (q (w 0xf5c1e0465f8cbe 0x27fe4ff81fa91a3 0x2bf4504889f0a05 0xc5244fc55d1122) (w 0x27402c4a09867a 0x2d1e1dd887d1282 0x22ca5b8c59b0b4d 0x160a3ecc3ed0fb2))) (q (q (w 0x18042c24b738a22 0x246e2a6891a8c03 0x284c2ed859b0cb5 0x7ea509c54d1236) (w 0x2dd62d685130a9a 0x2dde2d6851303f5 0xec45bcc8d506e1 0x1e3a5bdc09b0802)) (q (w 0xbb407986f30fc6 0x16403a8315059e 0x1a242e3877510fa 0xdc41d883e709de) (w 0xabc14385ab0b36 0x95414e888504be 0x92c0048b7b0b02 0x16b42888b7516ee)))) (q (q (q (w 0x28aa2e3c7110aba 0x15742c0888516de 0x954125829d0b8e 0x15745ba858116ee) (w 0x92e4ac855d0e8a 0xbea2e3c75f1571 0x26c56747458f4e 0x92c46a88129573)) (q (w 0x75c3c387048497 0x1c1629f89fc83af 0x149629283d5115d 0x1e1e2af829d13b1) (w 0x23f2457c24b0e39 0x2a201ac689006a 0x2a63f88201144e 0x2766214855d0b01))) (q (q (w 0x125a567ca190d31 0x13da24bc79b1112 0x16cc2eb479b898a 0x20861d2882096df) (w 0x21fa5bac41709f1 0x103427d487f8936 0x166c01a839c96ef 0xd60f189590b56)) (q (w 0x140c2ea859b083d 0x7e42ce872a83c7 0x125e0ec8496873b 0xc4e18986430621) (w 0xcde19d833703f5 0x1412254c3a50951 0x1e43ec46439082 0x1f664d485ac8e57)))))) (q (q (q (q (q (w 0x26a644a848b15f9 0x2231ac1a10c69 0x1c3a5bdc107021e 0x1e9c47d4b339666) (w 0x1e0e3c188ae96fb 0x29443e8053132d 0x7dc0528a5f0ef2 0x10fe1c9843e932f)) (q (w 0xf162d885af0789 0x19142d481f716a9 0xef411d8aac96ff 0x105c34b81868477) (w 0xee429743bd80ee 0x1a5e31c89e88a5f 0x1c0ae86471009 0x201606c89388c8f))) (q (q (w 0x1b52428c1cb10a1 0x37c58946d580ee 0x275611e89d49273 0x22ca556c1ab1661) (w 0x1afa589c2970e8e 0x2cc638e8711166e 0x1bb4429c8530de1 0x2cde3ba8b310dea)) (q (w 0x2cdc5c0c0890011 0x11ec00e80f30916 0x2e040f44b37821a 0xccc0c7811d0916) (w 0xc642868b37142e 0x144c39b821d0f86 0x259410c82ef003a 0x1f9c36184f88f87)))) (q (q (q (w 0x1a9c30887970306 0x1bcc51c85c30d52 0x2243f58a190a06 0x12ec199831900ea) (w 0x6a4396418380a2 0xfdc44a41a98dfa 0x6a40f280ad0bba 0xfdc0c1873887ef)) (q (w 0x2a1c18083031326 0x281c1b08a8f1246 0x211410e85150336 0x7407982c90f7e) (w 0x60e2d585950b5a 0x29c02687bb1219 0x2a144d38255153e 0x60c1fbc1fb1256))) (q (q (w 0xfda0c1c01d0592 0x1eea1fbc01d0592 0x2a7c3a580a7009a 0x122c0d444bb940e) (w 0x12ee00e81830976 0x1ce413f85650f85 0xa7c5458a0705fe 0xb340c183f70976)) (q (w 0x1ce20c1c2e50592 0x1fac2ed896d0f86 0xb94166804d144e 0x288a00ec2c9003a) (w 0xb244b285ab150e 0x2cc4379427f813a 0x16a225dc31907ef 0x9fc4b1801d043a))))) (q (q (q (q (w 0xa740fd401d8592 0xe643a5c9db04ff 0x8dc17282c9003a 0xb24524874a803b) (w 0x1f0e3df89dc8e97 0x2dbc05f817103d5 0x2c94130825f062a 0x281a035c33d00d6)) (q (w 0x1ae164806b153e 0x2cca0b8ca9f06cd 0x264436886f1034e 0x66c435817104bf) (w 0x2744559827c82e3 0x1a6c0ee8aee8fcf 0x257c4ad469b9112 0x257c46a46158c2a))) (q (q (w 0xcf42a84845883e 0x2d8a274c4e90b66 0x43c46743d587aa 0x1574540887c8aa3) (w 0x68403b8b4d0e3a 0x1b8c38886bf0e4e 0x1bf413282af0e6a 0x57c023814d097e)) (q (w 0x2dbc2e98787025a 0x153419e8233135e 0x68605585b303ea 0x103c2c282b50d7d) (w 0x1d043358753080e 0x152c2ae871d1612 0x242440f85dd0e5a 0x3cc38881010916)))) (q (q (q (w 0x247423d85130156 0x152c2178584856b 0xe6c08f8837006e 0xad437e40378442) (w 0x24742d480370546 0xb240d081fb0a26 0x1bcc2a8800305ca 0x8dc3a540378b66)) (q (w 0xdc11e84fc823f 0x1f6c39640378aa2 0x16438e83a10d7e 0x11ac43c8a39015a) (w 0x4043b686fd03d6 0x1f0c11983010676 0x144c0fd80690916 0x17742ba85730aba))) (q (q (w 0x1544172811f1212 0x2b6164803712ca 0x15d4056854f04c9 0x8cc48480690bba) (w 0xdc4b2851303f6 0xe2034c5510592 0x142c0958573086e 0x2b60cd819d0eda)) (q (w 0x16a095c64f114d 0x7cc27c83d10be6 0xbcc301879702de 0x1aa4353811905ea) (w 0x170c47388070fca 0x1cb437184cf0656 0x40438887390da6 0x144407980ad0256)))))))) (q (q (q (q (q (q (q (w 0x1f0c37e82470a26 0x1772056c5ab0b2a 0x119c57980ad0aea 0x16ac54384631552) (w 0x1bcc01e800300d2 0x259428981fb0466 0x154408f82c9006e 0xcac3f2406985ca)) (q (w 0x1c4439c86e30d7e 0x30208cc2af015b 0x18401d808b0852 0x46405681011446) (w 0xc07985ab150e 0x144c0fd85110de6 0xdc3e186fd12ca 0xb942a8811f0592))) (q (q (w 0xdbc32d80ac8233 0x1bcc07981191212 0x1bf44b2851303f6 0x154408f80370f86) (w 0xb2417280690bb6 0x118c5188aa88233 0x40432d84408257 0x16ac245890906de)) (q (w 0x28bc08c80650256 0x7ec03485db061a 0xdc4b285130f86 0x154408f82c9059a) (w 0x1fe201bc10d05ca 0x2152032c4030a02 0x26bc3af85cf08d6 0x14400e84b9115a)))) (q (q (q (w 0x57c00185b912da 0x26ac53740698aa2 0x8742d685a91212 0x1a44c7825d03f6) (w 0xb242dc815f12da 0xfda034c5510006 0xc6412e81fb0542 0x1f9c01b873701e6)) (q (w 0x8dc13e810d0592 0x1bca08cc2e50aa2 0x1c74351840d0d26 0x87415085ad08f6) (w 0x103447686f2823f 0x2dbc25f871d0d46 0x7ec1cc82610536 0x28dc477812d023e))) (q (q (w 0xa1413e85db0232 0xc17280f30592 0x154411b8737021a 0x25b208cc03700d2) (w 0x7404485b30976 0x3cc08c804d0306 0x1cdc08685510006 0x43446f8171006e)) (q (w 0x16b45148a228233 0x1a408c848b0b56 0xe62034c6fd059a 0x7413e8119843a) (w 0xdc17282c912ca 0x1a200ec551046e 0x34c0b540698202 0x24240ce80350b56))))) (q (q (q (q (w 0x7ec4d784e9029a 0x4342a880030592 0x23f201ac19b06c6 0x12742cd85ad043e) (w 0x34e0cd819d15a6 0x5ec18a83e50aa9 0x23c4276814d16de 0xb242d9803501a6)) (q (w 0xd8c08680370aa2 0x10f428540358336 0x19c02f811f9212 0x5ae0a6888902f6) (w 0x674569849d12a1 0x66c28a821f02d6 0xb2401a89650732 0xd8c01b810d0aa2))) (q (q (w 0x4040b840358336 0x13ba01ac10d006a 0x5ec232811b15f6 0x159c2ee416b82ee) (w 0x68627882d882df 0x8862d988f102dd 0xf842b3823d0a59 0x159a123c5b307ae)) (q (w 0x17741238b6f0a8a 0x1b8a123c5b31212 0x1cd439386f30cca 0xa1638e89c30d46) (w 0xdc034826702dd 0x30414242af8b66 0x151458681fa856b 0x16b45b782af1226)))) (q (q (q (w 0xb2412385ab0b36 0x154401b806904ce 0xb6611e883e855f 0x16b410e821f0569) (w 0x1cec5a68728856b 0x2d34392430d8dee 0xc3407886f10e5e 0x1bdc07886f0861b)) (q (w 0x1aa186c30d010a 0xb240fd85b30efe 0x1c6c0f082bd0202 0x7ec1328287061a) (w 0x11c27983db056a 0xc54096804d02be 0x14342cd80350006 0x172c16c84bf0b5a))) (q (q (w 0x88415782470b56 0xb2401b806904ce 0x1ae2a8810d0b66 0xdc43af83e30509) (w 0x26bc10e8515043e 0xb64035804f0612 0x16b42cd82af0b96 0x16cc11082470b56)) (q (w 0x1a408682670aa2 0x19bc39c406b806e 0x88639687350e6e 0x1c72123c23304c9) (w 0x12fc23182218442 0xa160358037006a 0x16ac090846101dd 0xb34095817d02f6)))))) (q (q (q (q (q (w 0x116423841218592 0x19c48483710b56 0xdf4142814d0242 0x25942a880030a2a) (w 0x11c2142c2c900d6 0x1b9c1108a8712c6 0xdf414285dd0b72 0x154400185150ace)) (q (w 0xdc01a806904ce 0x88603582c912ca 0x1bb43868a050f1d 0xdc1108398850b) (w 0x214c37b422180d6 0x248c142847b015a 0x3041b782e11386 0x145410f855906c2))) (q (q (w 0x1ff41cc81f5043a 0x154023852d0a62 0x8f44788315009a 0x259428682210b6e) (w 0x154407982c900d6 0xd401b8069021a 0x1c5439e835880ab 0x1fec31c856d00d7)) (q (w 0x1782110c60d0e82 0x1c84391870d140a 0x1c62110c2211612 0x1c8c09a8b2111d6) (w 0xa160c28b090dba 0x1ac2b884071129 0x18343a087fb0c72 0x1ae0798221050a)))) (q (q (q (w 0x2254238840710bd 0x3cc584860d0caa 0x8844e787208443 0x2a1c4b2850d00d6) (w 0x2252035c48b0b56 0xd8454f8221887a 0x2aa41b78463006e 0xa1602a848b0b56)) (q (w 0x8f44758a8d0a59 0x178429886f50b6e 0x1b5c37c832b051e 0x1a403586f70dd6) (w 0x118c5438035006e 0x43402a848b0b56 0x21a414282c90aa2 0xdc24585ab1552))) (q (q (w 0xa16157803580aa 0x16ac2e582d902dd 0xa1427686890932 0x154402a80350b66) (w 0x1a4133810d006e 0xf84296816e806b 0x26ac2d5890907ae 0x1774474856680ab)) (q (w 0x253c51485aa850b 0x1541428a23055f 0x99c01a830305fe 0xb342a8803700d2) (w 0xedc29642b58b5a 0x1bc429186ea857b 0x1ca2186c6f70dda 0xcee39886e510ba))))) (q (q (q (q (w 0xd41a881f50731 0x1a413381a9006e 0x1d0434b870e8353 0x1c621a8cb090eb2) (w 0xd4436e871b10ba 0x2da4377433b8676 0x1bdc37886eb0dae 0x6a419a876d0676)) (q (w 0xc6407982b508f6 0xc0c17f8055050a 0x4340348267006a 0xc320d4c551006e) (w 0x1c7215ac6f1141e 0x27a4388430d9366 0xcee58487410c72 0x1c6438d84c50619))) (q (q (w 0xad439b833b0e46 0x159c1ea8438856b 0x1dd402f85dd018e 0x87c10e82b50336) (w 0x2a6c4b285150a1a 0xa140d48333067e 0x15418c80f30592 0xd417f83010606)) (q (w 0xdc086806904ce 0x66c28240c78aa2 0xd417f830300aa 0x122c01b806904ce) (w 0x132445e41a9818e 0x1b5c37c86ef13d2 0x165403586f70dd6 0x122c434848b0b56)))) (q (q (q (w 0x12dc55483190352 0xb2424585ab150e 0x99c17f8055018e 0x154401b810d00d2) (w 0x1ae01a83010606 0x1ac1af81e50441 0x122c2d58aa906de 0xd417f830300aa)) (q (w 0x31c01b806904ce 0x1ae24a88d480ab 0x14541b882bd02dd 0x224c2e6848b0b5a) (w 0x31c02a89af00d6 0xd417f83010606 0xdc2a8806904ce 0x87c10e80bc806b))) (q (q (w 0x1dd40a68a9b00be 0x1cc202ac19b0eda 0x1dd2034c6c314ca 0x2a8a05ec19b017a) (w 0x1c4439c84f9051e 0x31e39a87370e5a 0x5be0af814d0dcd 0x224c24584630a09)) (q (w 0x87c10e80bd0353 0x13c0cd810d12ca 0x154411981fb0092 0x34c3b640bd8592) (w 0x7ec05e816b01a7 0xb3418482330092 0xd8c08685510592 0x18543b640bd8336))))))) (q (q (q (q (q (q (w 0x66c2d98315029a 0x5dc08d85aa82d7 0x1dd40a6805f0256 0x5ac0d481710eda) (w 0x4342a88363017a 0x15205ec19b006a 0x25940d487750116 0xd408685510592)) (q (w 0x2f418182ff0336 0xcfc06989ae80ab 0x4342a882c900aa 0xd7a02ac0bd0602) (w 0xbfc18080550f76 0x212202ac19b017a 0x122c4b385dd150e 0x3439640bd9126))) (q (q (w 0xd418180bd0dfa 0xb9408681830fce 0x4641b0400d8592 0xb2401b8965001a) (w 0x16b450a87b6801b 0x7a45b7811d1286 0x2c94579862502be 0xd8c50385b3135e)) (q (w 0x6840f440bd866a 0x8742d680fd1212 0x281c2d980bd03ea 0x108205ec33506c6) (w 0x122c0f1868909ae 0xcd45038a9f017a 0x60c3f3800d0b66 0xdc2a882e50592)))) (q (q (q (w 0x13fa006c035021a 0x14541c789af0ee2 0x259c28185cb0d12 0x1ac30a85ad083e) (w 0x26ba035c8930916 0x2a9c28a838f0eca 0x1bcc3ad88ec817b 0x2d8435f40d38e5a)) (q (w 0x4b418a82230de6 0x87c1f182e101a6 0x2f450a8371043a 0x16cc2ee85650dfa) (w 0x12fc2d5859b0b5a 0xc0af8342817b 0x4b40bd86e281a7 0x1cb41de81ed026a))) (q (q (w 0x1bcc39386bf11e6 0x1cdc10e83e5133e 0x237450a837107ea 0x1bf4001877f127e) (w 0x34c08085310aca 0x16b42cd80bd0bae 0x177402a80f30b56 0xb2401b800d00d6)) (q (w 0xb342a8810d006a 0xf744fe406b8b66 0xdac1d8846d07fe 0xd42d9806b1212) (w 0xf7c1ff406b8aa2 0x24241d8846d00b2 0x1bcc3f286be817b 0x16403180d38e22))))) (q (q (q (q (w 0x235428a83710762 0xc6407980bd0b5a 0xc044d78af50dfa 0xd4006806b05fe) (w 0x34a035c551021a 0xc5437e80bd8632 0x134027808b013a 0x154407985b300d6)) (q (w 0x1ae086800d006a 0x31a05ec08b0179 0x1c9c396875b098a 0x222409040c78e72) (w 0x1bcc06380ad0912 0x22c05e83150b72 0x3cc0268045009e 0x3437e80550aa2))) (q (q (w 0x7401a89a5021a 0x1c9a027c03700d6 0x88c3ae80590776 0x1afc00781f300be) (w 0x1b8c1938329025a 0xd640c28aad0102 0x18a4308820b16ce 0x14cc2b686950c82)) (q (w 0x1c4439c86f3051e 0xe6410487370e6a 0x143402a855101e6 0x3437e82c912ca) (w 0x7401a89a5021a 0x36027803700d6 0x3e00180610691 0x2d1201ac00d05dd)))) (q (q (q (w 0x3416481fb156a 0x13e2628820806f 0xfba02ac9c30f11 0xe1410940618822) (w 0xd8c19a835e80d7 0x1962368064815b 0xa9403284211245 0x80454140bd84ee)) (q (w 0x31e17782eb150a 0xb6c0fd8a251315 0xbbc1758a530402 0x286c16d8b5681a7) (w 0x7ec100890681fb 0x46e16f86448233 0xd844dd8a010b92 0x4bc4a641219522))) (q (q (w 0x2ac403285ad017a 0x191416f859f06c6 0x8c1728a0104ee 0x8e14f82a50aca) (w 0x28ac50d82db16fd 0x2442011c02305d2 0x1965158a1b16aa 0x194500859d13a1)) (q (w 0x1c74090829f0046 0x122c396402381a6 0x78444b82190b5a 0x3f2032c2e50dfa) (w 0x34e1748a2b03ee 0x744090c9bb06c5 0x4be5be88768257 0x34a09ac7ef1125)))))) (q (q (q (q (q (w 0x36c09a406580ca 0x122c50e847281a7 0x5ae0ef8886826b 0x78439680650269) (w 0x1bb2011c0230dfa 0x224a02ac1d500aa 0x974032c1fb05be 0x1c6c35c805482e3)) (q (w 0x2b940fd40558336 0x1cb20c1ca2502ef 0x78417482ef01a6 0x29a42bd871e81a7) (w 0x22e42ae82e50596 0x6841b283608343 0x6a658e83608343 0x6a40f1c2ad03f5))) (q (q (w 0x8c37e80d30342 0x1b52069c0230f7e 0x2ac01141a18266 0xd9c3d881e28353) (w 0x225a0f1c79906c6 0x18243178a6d0586 0x204437689c31652 0x7940ef81d50dba)) (q (w 0x6a439181e30336 0x34c38186fd0046 0x6a40f0871a8353 0x2782069c6fd01a6) (w 0xbe40d4c4a50b1a 0x182431787d70d42 0x876262876f0282 0x100a10fca251485)))) (q (q (q (w 0x11b453881e9012e 0xbac4cb85ab023a 0x32453182df0682 0xa9c1b387cb0abe) (w 0x232406c81268443 0x168c4d584b508ce 0x121c2d585bb150e 0xe420d83f30a52)) (q (w 0x25c05185811012 0x95c40d82630f66 0x26d411081fb0532 0xd9c3e5855f043e) (w 0x46201cc7bf054e 0xa9c0fb88110a7e 0x150452340d98abe 0x26d2093c4250b02))) (q (q (w 0xb7c0938b2b0b76 0x98c06c821f03f6 0xe421281df0b02 0x157c38e87cb06ce) (w 0x8e01180d3054e 0xe652082c91171 0x8c19a8a8b0305 0x2cbc1cc40d3928e)) (q (w 0xba206cc3610ed2 0x36419880371406 0xba2093c9a514f2 0xc0c19781fb1686) (w 0x1c6c09380d90662 0x8c06986fd03c2 0x16e405e871c824f 0xd843fa859f04f2))))) (q (q (q (q (w 0x80450081fb065e 0x2a14063803705d2 0x8c06980ad024e 0xabc5088922817b) (w 0x9cc2dc8aab0916 0xd843fa859d0b3e 0x80450081fb065e 0x2a14063800d05d2)) (q (w 0x49e05e802301a7 0x284400688a105d1 0xabc2d685ab169e 0x2a243db89870916) (w 0xba20c1c023017a 0x210c1c64035806a 0x13a4130884f0bae 0x262c19a884d140e))) (q (q (w 0x60c2ed80bd001a 0x280a10fc023006a 0x269453c8313066a 0x1ee417580f300aa) (w 0x13d40c185db043e 0x2b40f281270dfa 0x8c01a81fd017a 0xd843e588b880ab)) (q (w 0xdc3df81fb065e 0x15401180ab134e 0x2dac12b88048047 0x2f61d683fe80ab) (w 0x49e1b6859b0b8d 0x26220c1c0a10331 0x240210fc36d088e 0xd2110c3711212)))) (q (q (q (w 0x242412542578406 0xad62ae8a4e850b 0x1b6c375819f0d6d 0x158c4f342bd8d5e) (w 0xbfe05588ae85b7 0x25e2180c5b713a9 0x50c4db43098aca 0xc4e2db8548861b)) (q (w 0x219a198c0051329 0xdac1bc43338fbe 0xd2624a8b708687 0x2d7a1a8c565168d) (w 0x7d4007435f8b72 0x4860568120801f 0x11721b2c1ad15fd 0x16bc465437986da))) (q (q (w 0x38e0718472870b 0x14ba1ccc5b90c8d 0x2ac3c143b78ac2 0xf460ab84a6877b) (w 0xb6212cc1f504b1 0x123c3ec42d991e2 0x25dc028852887ab 0xf5e118855f0a86)) (q (w 0xe121f0c5b5125d 0x36c07143858ab6 0x38e0a982b681b7 0x1c120a9c10710f5) (w 0xa6c12c42b78b5e 0xf8e080898284b3 0xb62054c29f0151 0x1d1c0c3429f8602)))))))))) (q (q (q (q (w 0x71216cc077051a 0x135c58f41c58292 0xf960af8a6a8603 0x296a1f9cb590311) (w 0x5c41b343f583ee 0x5c61b38b2f06c6 0xfa450c83951245 0x22ea1fbc5ad0046)) (q (w 0x225419288b3097e 0x1ce435f87f30de6 0x122c2d5859507ee 0x66c0ea81e503be) (w 0x286a0b8c02302e2 0x29d41b041e58916 0x34c06c43259256 0xcbc50140d382e2))) (q (q (w 0x34e0b8803501a6 0x86406cc48b0b59 0x281c1a3898503f6 0x5c606983611482) (w 0x2b940fd8a250d95 0xc042eb421987ea 0x289413087bb110a 0x7542ce81fb164a)) (q (w 0xcd42d98a01042a 0x5c410c8035015a 0x251c069c0d302d6 0xd1c0fd88f502d7) (w 0x5c61b08a41140e 0x12bc46841d58432 0x22dc2b3852d053e 0x2c940fd87bb04c2)))) (q (q (q (w 0x8542ee82790072 0x75401a83350b66 0xe601183e902e2 0x3f20b8c1f71405) (w 0x5ac01c864511ea 0x171207ec03505d2 0x2ac400441d58a66 0x3f410280391316)) (q (w 0x279450040fd82d6 0x43417582ef1046 0x3f4001802307d2 0x866069872c82d7) (w 0x209c49d81150d29 0xd043698361050e 0x75429986e315b6 0xfa436186450e72))) (q (q (w 0x8c03c80390432 0x78437e83450e6a 0x3cc01f43018432 0xfa44ef87390e4e) (w 0x1c00180390046 0xfa410c86c301fa 0x1afc39b83010046 0x5ae384816b0de6)) (w 0xe410cc6a51405 0xc060b580351402 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(5,1188999232510689289),(6,12550824087),(7,53199119357152700186869899),(12,11678310537),(14,1135009922448482455),(15,1171591),(17,1581134),(18,138554908246151),(22,12987016787981905813536),(25,65289410570967669760229511),(26,1532070),(27,138551015923884),(28,16980508865),(31,309514329630138465305336471574),(32,309519165923789298674753200160),(33,124836680667673518697349151),(39,37782879903088132489469969),(42,1126002722790891667),(48,12322933991431280402446),(50,123707743109288),(52,1080987069696835665),(53,472922494920458284),(71,6494042137350181625991),(79,96217939001479),(84,589321725500782599560494186630),(85,16980517057),(86,12953542816),(87,132505044336841),(94,8080610766820489085070),(99,106115422871702),(100,1085473625216540847),(101,874013476387037888069861900317),(103,127242468005662085500534803),(105,16107970753),(107,954879131560116373),(108,1900769),(109,14496981139),(113,102815008776327),(116,386576056749472643801173466243810168381466),(118,9002857884217955819667),(120,34155991763780352463994912),(126,16107708554),(138,1072082975572320985181528924174),(140,71939720181065430515179692),(141,1135041812379443386),(143,72543851202616101191286928),(144,12953370784),(145,990912328102273183),(147,139102919499964),(149,869296993805262993),(151,37781108803955435071840278),(152,309519165923789313519502458912),(154,15101018262),(155,279806791223248854758038175773),(169,1687699),(181,1080970025924427808),(182,1085498367181136048),(183,9298167922280885215325),(184,138554572611751),(187,139104328450216),(191,544757697290793403921059741836),(193,932332544376094855),(206,864778000343957537),(208,146091433479693359695507202065),(212,63145347823020697107979014712485896223),(215,240188176272918688670088126495),(220,864776900026572833),(223,1008911879848984609),(225,1008889889078911009),(226,986375740105891990),(230,96217938993297),(234,309519165923789306921090285597),(235,86446239720617418101612566),(240,12952805423),(241,16174817440),(242,15100977318),(249,222104838832168),(261,130868618266211813188427790),(264,1072128011601448510448441188378),(265,472917547118133292),(267,139102718099625),(268,76171366621287780806090896),(270,309514329630048393312789061646),(271,139102919499930),(272,14228750471),(274,32340684347767820887670790),(285,1126029113351856267),(287,9335137998012329345196),(291,71333560175304735051579531),(292,1842000838185541672),(293,1139543211373093056),(294,7383693401798483610300883088785451),(295,1657522582549143597),(296,1071970520835145863),(299,12550742151),(300,589312355587743259894876323974),(303,1008911880251703329),(308,94902890714776554564698127),(309,91276002543942477636010026),(310,113259765194886),(314,71335294263840300300902575),(319,1085466478122492072),(322,1139543210769088704),(332,106114617548957),(335,75566571647584535412433035),(341,87971601727633),(343,14631461010),(344,932333094467510411),(346,1085484072322023622),(347,9335137998013873062076),(349,986376289995858059),(350,864778000343892001),(351,1769577),(361,309517654212968340240143351840),(362,128150416794022560659816468),(364,19647258389713345988214801),(365,129207314538635),(368,1080969473349263407),(371,87971601817745),(376,97868280283274),(382,94904624852840169098043423),(383,139104395919438),(384,1080970025119121440),(388,932356186829086859),(390,87421711704209),(393,1058458625931436205),(402,106115422879912),(408,14698528915),(409,9224426000128558121099),(411,103916399558813),(413,475403130154845944299871526934),(417,13490135175),(418,15772377263),(420,139103792013525),(424,8080610766818475344011),(426,7362824205291480153206371719323709),(431,986391134141218973),(434,3579082724898160984081),(436,216059672625224),(444,14832804046),(450,9335137998014477091020),(454,121510129402006),(456,62871485144761566481203340),(460,8634062628076712738963),(462,9335178533160976089269),(463,8560262142083443261511),(467,104575478007445987801645062),(468,8892402616801510686893),(475,1126029114157424779),(478,1139543212648136782),(481,130305953980587),(482,1139548708125892746),(488,986391685037809803),(490,1646742),(491,1085496714558021771),(496,8670956116773820547210),(497,1966233),(498,9224358427989453955211),(501,12322906976431257542726),(504,65287528696793287098974222),(505,279803768244540444497489870862),(508,66499000698578620929720463),(509,8855491120847081283680),(527,123709286916303),(528,14631428297),(529,116562259992721),(534,123709286916241),(536,132506252378321),(542,1080978823360118928),(543,8855446081008154804368),(545,16980467887),(548,118761551216787),(552,309519165923712737481087778833),(553,123709823328401),(554,72543851193611650849718416),(557,118757994496153),(572,75566571647582887218593930),(576,400866551425204248),(579,14564294809),(580,123709689553097),(587,132506251927705),(596,12765628834200420999194),(616,37480131907821365445066780),(622,121510733349021),(628,1139534414541709485),(631,139103053611165),(638,139104396075178),(655,13355924648408021327914),(658,75566645439072128472850638),(668,109413085282471),(669,37480722275694266527842348),(670,118761349963929),(682,1080994218401956011),(700,16175194158),(703,132505379938449),(708,114860718573298112166322250),(720,1139545409590984885),(751,213856219643910),(753,1058442681200550027),(754,222652312666118),(755,224851335921670),(756,224853617901608),(757,1747432393037717551),(758,3514655),(759,3547451),(761,3318029),(762,3350797),(763,3481873),(764,3514641),(765,3547409),(766,3416349),(767,1013431426891784399),(768,76473450466225447386087600),(770,3187015),(771,3023135),(775,1999001),(776,3547423),(777,3186983),(779,218258695880776),(780,37781330205425513064038426),(781,3350823),(783,3350845),(784,19647258394225192691040270),(788,3547439),(789,11585118278274758623261),(790,3383611),(791,3416379),(793,3121467),(794,11806208973589243486237),(795,1085498366912733360),(800,3547457),(801,1013430327178756256),(804,34156139261156903793066016),(805,224306009833544),(806,24181431311140196295327758),(809,34156139261164601313984526),(810,3481935),(811,3514703),(813,1085498366308491409),(814,3383643),(815,1292583126337929242),(816,11946811527),(817,3514715),(819,132506923524301),(820,9298244509316899528908),(822,720663362091008139),(824,3023201),(825,76473782561672416254984396),(827,198464533487622),(830,1950141105245118478),(831,3383659),(832,3416427),(836,139103322218696),(838,120407194820742),(839,1139543212648267957),(840,1842040971433844776),(844,544757696257681158551681302668),(845,123708481183889),(846,18136064199188913963876366),(848,3416445),(853,309519165923789295375412863002),(857,132505044066449),(861,708167595791243854139286085654),(864,8117553796212875042955),(869,102266662404264),(871,932332544376094859),(879,16175161531),(883,1135030266030686301),(893,9224385467178196115610),(895,1080959577744744497),(917,24181431311140196295327761),(927,1071970524325290126),(928,3383583),(929,19647258430245742634549270),(930,1292566082363932698),(932,10551947470165694996502),(933,8892172915076358291622),(934,932357836364963985),(935,34154552733070276633559054),(936,3383599),(938,119859249930267),(939,13577312604388730871887),(941,131951059804241),(943,139103053766856),(944,111526358554691710335696904),(945,11745280135),(946,8154397743114857177230),(947,11806425149669892284448),(949,14508844018487257410486286),(950,1008911880251736097),(953,11142315338119512449038),(954,1008911880251637793),(955,1013406134097330321),(956,10671571086),(957,1130536013192077488),(958,14027399318),(960,19647258443765338347929626),(962,10671579283),(964,14508844000472858901004302),(965,1900697),(966,9335178533711000723658),(967,19647258394216945615552526),(968,837765198270054543),(969,87971601793177),(970,123705729687694),(971,3514721),(973,12987070831177367224352),(974,1292586425543950368),(975,309519165923766780676683456544),(976,29319845722916825407553568),(977,2892123),(978,11621863147636018077725),(979,2580767),(980,4612208486017445355549),(981,1139531116141191322),(982,71938207521027039251513483),(983,1139531116342493384),(986,213310893555784),(987,16980492475),(990,14698610835),(991,16174817449),(992,102815008776326),(994,788217356300238987),(995,842269348257251467),(996,932341340804694166),(997,132504104698031),(998,139104395944111),(999,19647258394225192422604814),(1000,120407261962387),(1001,3383631),(1002,29319698112943136232964110),(1003,3416411),(1006,12685058214),(1008,1134992872366907451),(1009,102265050898493),(1012,8781492448984833335435),(1013,932347939015483531),(1014,9334975834338937225364),(1016,1071962825931694222),(1017,102265185861659),(1018,9224241334399343648935),(1019,12550586515),(1020,594283158208368342341235376270),(1021,3481969),(1023,9298240006266692165771),(1024,19647110820272602746191886),(1025,87421711761561),(1029,1918659564040838266886),(1030,8634008573885262413959),(1031,76169447916702588443394204),(1032,9298244486775166017692),(1033,132505379938511),(1034,113810192195719),(1035,131955892478102),(1036,128646820257835),(1037,1071960626908471438),(1038,932341341543014542),(1039,86871619674145),(1041,115462546571398),(1042,123708951306390),(1043,13577366650333239574576),(1044,123709890978009),(1045,123709756711120),(1046,7084252354570109820987),(1047,14094229639),(1048,97868280160394),(1049,34155991763778153507848224),(1050,8855301946026721869968),(1052,15101272268),(1053,115462613680263),(1054,8043730777923791315082),(1056,123709890977992),(1057,14832787611),(1058,139103322120399),(1059,10738720915),(1061,123709555318944),(1064,1013430875927601309),(1067,12987016787981636993041),(1068,1139539913039519931),(1069,14094508182),(1072,27808651491856696322809878),(1073,34155069322960336895287313),(1074,15101214870),(1078,109412398870107956041179215),(1079,1085491220087267537),(1080,1013429227197423769),(1081,623997346519066715272376721578),(1082,29319698112917294823981070),(1086,1071971074416271499),(1087,123708548259985),(1088,29319845736440270149648410),(1089,9335178532061531726029),(1090,97318457368710),(1092,123709890822301),(1093,1071971074416656519),(1094,1927623107913670682),(1095,225322920576877649162462814222),(1096,118761350349000),(1097,1999073),(1098,15101296848),(1099,11946803368),(1100,240188176272882659873069162527),(1101,1728659),(1102,37783212016548400826384464),(1103,1085498916937072840),(1104,131957033336999),(1105,1711486614045950012),(1106,1139543212648112304),(1107,123709152673992),(1108,29319845686895725909377038),(1109,1013428676904345745),(1110,986403780672577675),(1112,562999986770894877),(1114,100953275647418391828496463),(1116,11946827950),(1119,14832828629),(1120,1810645),(1121,76171551088753261007315146),(1122,9298240006267497734348),(1123,12323397862743259406350),(1126,119857236893723),(1127,102816350814342),(1128,995415378242396298),(1129,76473782543654718270963912),(1130,16980312277),(1131,1711436585125773363),(1132,1085497266528657584),(1133,9224444023324234457293),(1134,119861264679110),(1135,15772115119),(1136,1085498367919333552),(1137,14497136793),(1138,132504104444049),(1140,1058466873409495179),(1146,12483682473),(1147,132506252443808),(1148,14631444681),(1149,11585118260681968443421),(1151,16779190507),(1152,14497161351),(1153,9335178535360469369037),(1154,1585386372356243488),(1156,1777868),(1157,16175005897),(1159,11806479192865622065184),(1161,1139539913106481325),(1162,14497226953),(1163,14497259701),(1164,138554908508349),(1165,9335178533709792256157),(1166,16175005865),(1167,7084346957107501006992),(1168,15101173963),(1169,1135039061989949640),(1170,8892393620597372199057),(1171,9335178535360200933549),(1172,264946673867810079443064709137),(1174,15033966639),(1176,132505648390348),(1177,1085495614979235974),(1178,139104664256712),(1179,15772377295),(1180,8043586647342552670351),(1182,9224358436237267411098),(1184,1071971074416402571),(1186,1842034374364004401),(1188,1458335),(1189,15975290227836303171606),(1191,119861331779730),(1193,87971601793171),(1194,123709018439840),(1195,1013431426086076573),(1196,16980312245),(1198,2974031),(1200,626473226634530954622537433293),(1202,16913334452),(1204,118760544723082),(1205,14497210503),(1207,1013428677374443677),(1208,11806208973589042167833),(1209,1139531114798727325),(1210,1085463728873414798),(1211,1085463729074946190),(1213,1058466873409659027),(1214,1013430876330262673),(1215,10552249264668854714390),(1216,1126003273486385299),(1219,1532051),(1222,8265082710607321956496),(1228,117111881121927),(1229,1135039063399309484),(1230,75566645362495540570570894),(1232,837765198270054534),(1233,119860056211602),(1234,15772278971),(1235,132504104689837),(1236,123709018456264),(1238,5111786262684083769963932477112474),(1239,1139513521337483403),(1240,1085487920612253835),(1241,279803768724178316658479456278),(1244,71333560143779537324466315),(1246,720663362090942603),(1247,1085498367919390921),(1248,1126030764498591914),(1250,13577312602188029493265),(1251,1013423729169260689),(1252,9335038906177552965786),(1253,12987070831177165439005),(1254,12322934001327489499150),(1257,842269349062525062),(1259,1058449279075877039),(1260,1085497266461343889),(1261,1085464278964977830),(1263,981897978531954822),(1265,623997648529079610406241517722),(1266,134704335896755),(1268,11806425149670160719904),(1269,12322906976431257542670),(1270,87971601817747),(1271,102815075917971),(1272,87420973490319),(1273,109412078534791),(1274,510083890325488161882828259462),(1275,1139514621117661341),(1276,14630903943),(1277,981903480250876050),(1279,8892389088408227872910),(1280,16376529063),(1281,138554572701863),(1284,9335178504019824165018),(1285,950361787634729094),(1286,8043753310219270734024),(1289,76473450412170704099451025),(1292,1080981022584717456),(1295,1103484173958693006),(1296,105563720261665),(1297,128107601871054),(1299,1071953480082833547),(1300,134704805863570),(1302,96217939001483),(1305,14497161415),(1306,1085463728873414795),(1309,472924145463132199),(1310,75566645434559732013809806),(1311,123709018079389),(1314,1085481323207377038),(1317,113259765088339),(1318,9335137998012530770094),(1320,11843372707404541820988),(1321,16376529046),(1322,7084252339176946802713),(1323,7121168378859754864656),(1324,119860660191367),(1326,986402128519151755),(1327,113811198828682),(1328,10671546506),(1329,15570804917),(1330,8265069165717538734161),(1331,837768497878712466),(1332,15570739350),(1337,62871780364736984255660168),(1339,869298644482121895),(1341,1458329),(1342,197919140020263),(1343,9335178533709792370861),(1345,102816351092904),(1346,106115422871725),(1348,15973703867),(1351,1135039062325526728),(1352,16778911919),(1353,128106930692230),(1354,309519165923789306371401580573),(1355,15089576277628300705802),(1356,990912328102273181),(1358,842272647530389643),(1360,102815881289863),(1362,23878056036510077672480790),(1363,1712329),(1367,76171551088753261006954666),(1371,1139534415615615175),(1372,8781636581767242834059),(1373,9224218816400804126867),(1374,12483608723),(1375,10551749296938616569873),(1376,1837537373954220104),(1377,702645114417717281),(1378,111234162421339913628229664),(1379,106390084321065885076029457),(1380,8781582520977380950155),(1381,1071970522580246663),(1382,8781708645408662216839),(1383,326707630253518696933628729457309870325900),(1384,995411526864330902),(1386,13577312602188029632529),(1387,1071952929991278641),(1388,16779190447),(1390,8855301943827094438029),(1391,1823983689688825871),(1392,1085497268340654256),(1393,1139543212648169648),(1394,139104328523944),(1395,118761350373577),(1396,86441553765684210439553055),(1397,1135037963686330554),(1398,15975096566455256473614),(1400,9224444022772733681866),(1403,14496686215),(1404,1085486270405632174),(1406,1013431426690433224),(1408,10551893412126692392977),(1409,79172421034033),(1410,1085497268340654249),(1411,8781492448434943303822),(1412,10551893420373096783894),(1413,1071952929924194446),(1415,76473782548146221928120477),(1416,23878683284360327426474001),(1417,279798327561780294207553093649),(1418,1657443417712099376),(1419,1585388571379499040),(1420,1071953479747092526),(1421,1059696320886729280101571313679),(1425,1013430327178821832),(1427,128105185681579),(1428,10551803340134145040398),(1430,11879653526),(1434,711652310518341665),(1436,1837521980254421017),(1437,1482899),(1438,14497259667),(1439,37222278540424197716425408041853223048),(1440,106114214764689),(1444,12986944727088460570656),(1445,9298240005716868702286),(1446,264946977058585738679398121486),(1448,14094549142),(1449,15089999637986056544281),(1453,131957033074838),(1454,15089576277628300640262),(1458,977373488317800582),(1459,96718677764131256539545629),(1462,102816082477194),(1465,1085498366040285360),(1466,12987016787981905428497),(1467,12987016787981637378080),(1468,139102718099656),(1469,1237130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521109,get4 s2521109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc53283fb1139 0x4742d6850d01e2 0xa1c2dc81e90dce 0x7ec19287f5153a) (w 0x31c54288df0402 0xe418082370e6e 0x2b401183e901fa 0xd4500859501a6)) (q (w 0xd7419240c782d6 0x8dc00e8201061e 0x2b401a80390f8e 0x31c10c80fd02ae) (w 0xe40b580351402 0xe40b88206803b 0x31e01a80fd0006 0x31c10082a50649))) (q (q (w 0x2802063c01d006a 0xd8406380390236 0xd3a078c01d054a 0x3c43ee827d045e) (w 0x2241b0836703b6 0x7407e8039054a 0x4bc37040f1818e 0xb0c07981db14ae)) (q (w 0xba417781210256 0x203a08dc7070166 0x22140fb81f51682 0x784399811b040e) (w 0x7406380f10dfa 0x3f4001803901a6 0x85416f87ac803b 0x2804442827904ee)))) (q (q (q (w 0xd8c1b381210006 0x7607e801d0336 0x2a94143891906c1 0x16a422f810d0de2) (w 0x8c1338af91266 0x66c01a81fd1542 0xdc17580f3015a 0xe600e80ab134e)) (q (w 0xd400e8a770f95 0x1bf40f08038815b 0x298c4b24039815a 0xf04217898c815b) (w 0x8c41eb8ae10a52 0x25940fd85110a86 0x157c055802307d2 0x7415387bf068a))) (q (q (w 0x278a063c92d0dfa 0xd92069c0091136 0x1bcc35f86e3099e 0x160405c87390fe6) (w 0x8c14c881b04c6 0xd9c3e5855f0156 0xe449686fd054e 0x1bf205cc01d0e5a)) (q (w 0x224175892d1062 0xbac2d5811d03d2 0x2ac1a780c905be 0x1bf415383670f96) (w 0x2e400e8039125a 0xd0405481fa81e3 0xfa400f80f111ca 0x1bf43e5855f0046))))) (q (q (q (q (w 0x2a605c801d125a 0x124484842f0181 0x18440eb86f28093 0xd1437384f70cea) (w 0x2d940f48049048a 0x16ac079847b023a 0x3241a082df05d6 0xa043f8820503f6)) (q (w 0x2ac05c80a90506 0xd9c0cd87cb0abe 0xe449686fd054e 0x2522024c72d003a) (w 0x157c40d81fb0192 0x1240e488110f96 0x24b437e82a706ce 0x2a600e80ab0072))) (q (q (w 0x263421d863701a5 0x31c131858111c2 0x26417580c903f6 0x2a400f818f031a) (w 0x1240e881c91022 0xa9c56c87cb06ce 0xe449686fd0abe 0x74055802307d2)) (q (w 0x229c21589308073 0xa9c0b6848b1352 0x7401183e90abe 0x78c00e40238072) (w 0x7415388b88093 0x7ec17281e48133 0x7401c82b3055a 0xdc09a40a98132)))) (q (q (q (w 0x2ac15680990152 0xda04cc01d0072 0x2a600e80ab134e 0x2a401188110d95) (w 0xd8405582d703be 0x7401c80490132 0x7405580ac8093 0x192054c09906c2)) (q (w 0xe400e80a90a26 0x225a00ec09906c2 0x12400e81f50046 0x8e2b28ac8803b) (w 0x14942c08b270af9 0x1bf201cc9c10a82 0x5042544049960e 0x26649385d080cb))) (q (q (w 0xfb201cc0390709 0x1a12054c51912ba 0xcac38540ad9296 0x9fa05cc7e10db2) (w 0x24e43b240c78546 0x34e55b84708193 0x15c42b6840d1695 0x3f619082d281e3)) (q (w 0x1af208dc9010011 0x6e4370870f036e 0x48641c85ac823b 0x2b02095c5411609) (w 0x4be27b84fb0816 0x1bea074c38301d1 0x10cc34d413582a2 0x29ec0f34151947e)))))) (q (q (q (q (q (w 0x5c62458b2282d7 0x10641b58a0d114d 0x175c28185b106de 0x24d20c6c25d04c2) (w 0x23e41b8418f872a 0x17640c6818f0692 0x9842eb85030b62 0xe3c46e418d84ba)) (q (w 0x63426b84e50d12 0xac1cf418d8b5a 0x2b5405b80610a1a 0x10443fd85f70caa) (w 0x6ac589402b852e 0x2645148864831f 0x96c188800d1302 0x2662d9833d0bae))) (q (q (w 0x57c46988390235 0x153448984e90132 0x175c12d83151302 0x15ba04cc33d0b66) (w 0x434064411b851e 0x13a41c680d308da 0xc5418884e5089a 0x16cc12d833d1302)) (q (w 0x107c04c84ed09ae 0x34a064c09909ca 0x135c3fb80d39452 0x3242e988390132) (w 0x6de27485b3067a 0x20e40db805501a5 0xcf427480c90ba6 0x1562d9809909ae)))) (q (q (q (w 0x151c11a829f08f1 0x135c19e84e90b66 0x63412340c98132 0xcf427480471072) (w 0x99413c803481a7 0x34c0b0877700e6 0x8b41888315001a 0x16cc2ee85671576)) (q (w 0x135c276833d09d2 0x15602a80c90132 0x96c188800d14a5 0xcf404c80550b96) (w 0x10c446c40558b66 0x20e40c684e50d12 0x13a404c80550a9a 0x1ce23d879a80ab))) (q (q (w 0xd5c27c80e909ed 0x17f431c866b06b2 0x26618f86090e82 0x3261e583cf0a31) (w 0x34e2b085b51479 0xe1c1c487610ae1 0x5860d582d881d3 0x1b1c36881bb0d99)) (q (w 0x6ce0d986e0836f 0x21020dcc9870011 0x236c1c241bb90fe 0x7262ad85af0a7e) (w 0x1ec37988ab0d7d 0x24dc33441d1810a 0x75e26a84d309ae 0x1cdc3cf89370e69))))) (q (q (q (q (w 0x107c284819b03ae 0x135441c84d3097e 0x1b8c26b87390656 0x3cc1ea41d789b2) (w 0x1afc0e986f31612 0x18e431e87410056 0x1ce4284819b16ce 0x245441c81d10dc6)) (q (w 0x75c38e84d909ae 0xae42084d51072 0x20e4015890b0e6d 0x97a015c4d51082) (w 0x74600e819b102a 0x82a0c1c1090305 0x60a0ebc28d00ee 0xcac37141db82b6))) (q (q (w 0x75c35f41df8e72 0x1ce20f1c6f303c3 0x10639687090082 0x253a0f2c48b12d5) (w 0x20ec4458909075a 0x1574002896b021e 0x106c484896a83d3 0x287c2d441e983d2)) (q (w 0x78437980a10212 0x20cc27d850d0cea 0x1d6c39b82670dfe 0x11ec4b540a183d2) (w 0x78c33a40a18142 0x11ec22684fb03b6 0x25ac087883b1332 0x7a4002875b0142)))) (q (q (q (w 0x242421180bc8143 0x43c1bd899914b2 0x246050809112d6 0x1fe401480bb0805) (w 0xa0c4b5810f06f6 0x7942b280a3040a 0x244396402983d2 0xa601486fd03ca)) (q (w 0xa4048c01d0e21 0x744249896a8053 0x2b2a014c1e50052 0xc40640a18aca) (w 0x2f62b08acc8177 0x276a0e8c53908ed 0x76e102822d053a 0x674246819b08b5))) (q (q (w 0x14220f0c01d0eda 0x743b681e38336 0x1db4213819d093a 0x250402c41e5857a) (w 0x22c43e83b100c6 0x7d643f864283d3 0x20d210acad70df9 0x21cc293421983ee)) (q (w 0x141c4388504846f 0x97653e826e848f 0x2242130c48b0a11 0x72c4f6426595ce) (w 0x73e0e7879284f3 0x25520eec1dd02a1 0x275a13fc8f710de 0x8e42b18237155e))))))) (q (q (q (q (q (q (w 0x42f842378b6e 0x16d41db83e08003 0xa660a488028473 0x22a214fc4e31531) (w 0x12f425b83a1097e 0x19ac58b84b2854b 0x61c32687410742 0x175a152c2a5025a)) (q (w 0x1e9c59442a78786 0x229415b42ad91f6 0xade5ae8b388567 0x2b8a161c5b315b1) (w 0x69458042b38566 0x55c086819285a7 0xb7e19088a285af 0x10f2172ca3311b9))) (q (q (w 0x130c3da430187b6 0xb9c0db431f8982 0x70c3688b3506a6 0x7436641b78336) (w 0x67c0d041c3836e 0xc964f284728343 0x67c195c7451651 0xbe20cfc0770266)) (q (w 0x85a162c323058a 0x12740fa42179212 0x6de0db86cc83eb 0x69e35881a70d59) (w 0x69c0de81ab0d91 0x50419082f8834f 0x103c3ce8b00837b 0x111c3d787fe8647)))) (q (q (q (w 0xcbe1dd85650e7e 0x1b020d1c1a303a9 0x1bca19ac3bb09ba 0x6d40d181c3039a) (w 0x1cd419a86e303aa 0x1ebc3848739065e 0x101c2118447115a 0x159439684010e7e)) (q (w 0x1cdc1dd808b138e 0x231439a41a39362 0x1c241b787370d56 0x111c3d78739115a) (w 0x20aa0dac3bb06da 0x26c40da872d084e 0x8e20d1c1a30dfa 0x114a0dac5b50476))) (q (q (w 0x124c19241bb8376 0x70e3078a7b0202 0x9c4b4894f105d 0x56c0028003039b) (w 0x8ee08582ef013e 0x8ec0dc43258f82 0x6e41928a2c8373 0xa8414d81fa8373)) (q (w 0xa863d2862a8477 0x19d2192c1450f89 0x1e8427b82870422 0x27c3e280088423) (w 0x17542a585a0813f 0x2b428e432f8bae 0x1c2437983a5103e 0x1702056c7270e22))))) (q (q (q (q (w 0x16442c382f70c66 0x1a7c46b82f68683 0x146c342867f0bde 0x1c2439c83210682) (w 0x7438885b90b62 0x2b407989de85ef 0xc0038053145a 0x1c7412282410386)) (q (w 0x1cb2056c01d0446 0xdac1ee89a90b12 0x2b42d985570e72 0x1a0c33f86630d3e) (w 0xbdc39383a50a3a 0x88c290871d04b6 0x2b629087350a62 0x9062d6846d14d1))) (q (q (w 0x914185827b05e1 0x250412183d90802 0x148405685570836 0xa12121c25b0bb6) (w 0x90c2a580ab8156 0x25041224243815a 0x15542a983dd0b66 0x148412d80ad0486)) (q (w 0x16cc0e140ad8bb6 0x15bc035856c8487 0x9160fb8ae480d7 0x170212dc5b10e4d) (w 0xf7c34c427b8a62 0xaa45b9428586e2 0xa1c29880fc85e3 0x18ec35085c081fb)))) (q (q (q (w 0xd0621a892485ef 0xd021a3c5b314fd 0x13bc50943498a22 0x8a1a4c54d0692) (w 0x106c2c0434f845e 0xe6c23843538a96 0x6ca1aec0bf0722 0x295438741b38382)) (q (w 0x2b520d9c1b70366 0x20b438b41b7857e 0x123429e41c18172 0xd860878762857f) (w 0x224a1b1c10f14b1 0x11642d5436788b2 0xffa1c1c46b06f7 0x108a1c2c08b0846))) (q (q (w 0x221bdc3ff06f6 0x25ac06e837b0116 0x2745bd437b88d6 0x1c240da88188713) (w 0x1dac0fe8035036b 0x107c284438d8f12 0x23741c6819b0eea 0xe2437e80a705c2)) (q (w 0x25ac00e80f3056a 0x1d4379837b08d6 0xd44f240a78706 0x2a9c2d688a105d2) (w 0x29141ff846b0b56 0x50432f40a7814e 0xeec15742b58e92 0x25ac00480a701ba)))))) (q (q (q (q (q (w 0x29e23780dd08d6 0x2e60e080b90e01 0xb02053c10d014d 0x19c456340dd91ea) (w 0x1e2a0e0c417104e 0x2a8401a42c18a26 0x1720fcc1f905d3 0x17b405a818702ca)) (q (w 0x189c12e405d8bf2 0xda42fa867900ba 0x15c429b85350c96 0xa44074844f0ade) (w 0x334000800a80bb 0x6240c380b70022 0x18442fd811504de 0x13e402e86950c52))) (q (q (w 0x7fa000c29110ae 0x33410685e50c3a 0x6240c380b70022 0x18a430885fb04de) (w 0x614880010cea 0xb7a005c4db11a5 0x4fc0c3401180e6 0x3d454b405d80fe)) (q (w 0x2d62bf858080e7 0x2f2047c29b011d 0x158446283b915e2 0xefc36f89ac816f) (w 0x111c1b840bd847a 0x45625785d681d3 0x97c0ce81dd034d 0x5960e382e6827f)))) (q (q (q (w 0x1baa106c7450309 0x69c36686b7034a 0x1418689f4834b 0x40e0818143000e) (w 0x28220d3c1c90d1d 0xbd412441c98b66 0x92631a897106b2 0x10fa01cc1a70071)) (q (w 0xff4238808b0916 0x76409241a7880a 0x2222075c0eb091a 0x107a092c2470936) (w 0x494284850509ce 0x1274282412583b2 0xe94126851e83b3 0x9360c081e0848f))) (q (q (w 0xc8a12ec5af0f19 0x16e409a41ad835a 0xe62d78038826b 0x56452e80a70979) (w 0x1dc00042918776 0x1adc38986eb0e1e 0x282c03383508003 0x29c22383711026)) (q (w 0xeec0578003066a 0x2740b086fc815f 0x2ae420086f30fe6 0x18444bf41618776) (w 0x47416fc4f90cea 0x133c23980f3021a 0x204c3968447090a 0x1b8c0b08407084a))))) (q (q (q (q (w 0x1afc39c8321015e 0x26c400e87090e22 0x2be2ae8a890aba 0x1c5c36282d90df1) (w 0xb9e0da878082c3 0x4b400e86eb0dd2 0xb9c35a430d82b2 0xb84186812d05b2)) (q (w 0x9ec29542e7803a 0x1a842c585b50ac2 0x8a430482ad0e26 0x1b6c0cf8abf00ee) (w 0xc3417387010d6e 0x2bc1dd816105c2 0x14c096801d0172 0x114439c405382b2))) (q (q (w 0x1c2439b87350d7e 0xd443ff84070e22 0x7405780530dfa 0x68c3714053808e) (w 0x15943a6873f06e2 0x586026812d0776 0x1c2439c828f0c31 0x2bc0968737036a)) (q (w 0x1c4402981610dfa 0x740ac81e5003a 0xaf40fa819c80a7 0x740ca819b0eda) (w 0x26c15e41618336 0x58600e81610116 0x6820cac1b50c41 0x1c0435b86db036a)))) (q (q (q (w 0xb84379801d032a 0x22c04d809d0dfa 0x14c0b080af00ea 0xb62045c01d0172) (w 0x1de435f86f30fe6 0x26e00e80b90e22 0x90205cc01d01b9 0x2e451381191142)) (q (w 0x2b7401140b9845e 0x1cfc05c8059103a 0x741dd85650612 0x26c37e402381a6) (w 0x22c0b080af0046 0x29c4d0402380a6 0xc2ed84bd00b3 0x12d204dc3bb000e))) (q (q (w 0x108c05cc4471182 0x22c1dd809b0802 0x2e2069c02300a6 0x1d3439f83710776) (w 0x22c01180d30aca 0x248a011c3bb00a6 0x1cfc19a8469088e 0xeec04e85650612)) (q (w 0x69a029c023015e 0xeec19a836b06ee 0x2e63be83fc8117 0x26c04580a71415) (w 0x8c029814f0006 0x105c3874023815e 0x1ce2000c6b70002 0x1cdc37e80010f3e)))))))) (q (q (q (q (q (q (q (w 0xda000c7750e6a 0x418c83150466 0x2a3a000c01d007a 0x41c2837708d2) (w 0x605382eb097e 0x201bc8251081 0x2f42238291015e 0x12e445680a7006e)) (q (w 0x8c0af83bb0b72 0x2742b2899c8003 0x8c2dc815f0002 0x242423b40018776) (w 0x1eac10f80a71392 0x41dd815f115a 0x272404d80b88047 0x12e410f80a70ebe))) (q (q (w 0x42d883bb097a 0xe4c23840378046 0x210c3af83770eca 0x14c02c84b280a7) (w 0x16c41dd80070006 0xdc02680230002 0x600085b11522 0x8e000897b0011)) (q (w 0x16ac51189e5112d 0x94201bc91d0b5a 0xe1c1094053821e 0xd641ad8b7705a2) (w 0xcba02cc6390cd6 0xc7a045c34b09de 0x130c15b409b882a 0x18143da40a781ee)))) (q (q (q (w 0xfbc1f683750746 0x29c27c866b0fa6 0x184402e818901ee 0x29e206847f08fa) (w 0xa4c287853b0ead 0x94c02c40af852a 0x2bc1ac85710ade 0x19e40c387410c72)) (q (w 0x13e41b484c50942 0x1a541f689eb1692 0x11f405386590cea 0x15ba053c40d08fe) (w 0x196434a83eb0a76 0x45c3a4832c815f 0x18441ac835b05e6 0x612057c0af0c82))) (q (q (w 0x143c09d85710c0e 0x2bc0f880730bce 0x181430f867906ea 0x130c18f8b3906d2) (w 0x11fc23e84c5098e 0x29c041807f081a 0x13e43d183a6815f 0x394067860a8173)) (q (w 0x1740398184817b 0x33e017812880bb 0x3fc01940d381fe 0xed449e40338922) (w 0x42c0e289f881bb 0x123400e808d023a 0x54085819b0252 0x56085819b032e))))) (q (q (q (q (w 0x42c23a8ad10a09 0x23401081bf0916 0x5600a801d0336 0x2b0c35b81b10db5) (w 0x66c00a81968043 0xd0c26e40158216 0x5400e825f0eda 0x2344148508811b)) (q (w 0x7740d2408d8336 0x1234085c19d01cb 0x740cd808d0a16 0x124c12f408d802a) (w 0x7400a808d0277 0x61657b80be82c3 0x3fc01781610251 0x66c046825f0eea))) (q (q (w 0x612046c015003a 0x22220b0c19b005e 0x5843ba850b0686 0x58600a801d0336) (w 0x142c44480310309 0x66c0b0825f034a 0x2222018c015003a 0x66c12f850b1202)) (q (w 0xca0b0c015003a 0xce285888902ea 0x3fc01980cf0ee9 0x740cd803102c2) (w 0x34c15e4031802a 0x740cd8031033a 0x28843964031802a 0x2fc04689f88067)))) (q (q (q (w 0x121c036819b005e 0x123400e87750eda 0x97a018c0150062 0x5400e80310216) (w 0x123444485048063 0x66c0d28775057a 0xc41cb8015003a 0x10b42418476811b)) (q (w 0x5c046802f04be 0xc400a801d0036 0x6740a881a4802f 0x5400e810a8037) (w 0x3fc2468128805f 0xcc00b819b005e 0x12d200ac01d002a 0x97a00bc44b0296))) (q (q (w 0x762017c01d0386 0x39401784d90336 0xaf2018c02f003a 0xc400e819d0376) (w 0x10b4180402f805e 0x1424269827f0bfe 0x122c0cd85051096 0x1f4400a80088063)) (q (w 0x6fa046c02f0336 0x23414c819b0576 0x2360178031003a 0x3ec0c880870011) (w 0x7404681b3023a 0xc40cd87d1002a 0x54017868d005e 0x384249853c805f)))))) (q (q (q (q (q (w 0x740d9802f02c6 0x6cc07d819b0326 0x108c2004031803a 0xc40438196811b) (w 0x66c0d9811d01f6 0x33e0b28031803a 0x2fc061821b0075 0x30e0cd89ec817f)) (q (w 0x22069c85b06e1 0x19b4061c0150186 0x740df80fb0336 0x2222018c031019e) (w 0x33e245850511f2 0xafc3be845706e1 0x8436940e581f6 0x7406780e50043))) (q (q (w 0x3960cd848b0a0a 0x142a07fc19b12a9 0x42e0cd84eb0916 0x20f2010c01d0041) (w 0xafc3ca8193009a 0x66c010c02101f6 0x3ec08580fe81f7 0x200c47b8ace81f7)) (q (w 0x3fc27580e481ff 0x51415889bd008a 0x8407d819b0186 0x86018802f0336) (w 0x1122022c48b03c5 0x542168009020a 0x8401880450916 0x66c00382aa8063)))) (q (q (q (w 0x782003c0210062 0x3aa010c00703ba 0x4044fd403181f2 0x123401884971432) (w 0x7401081a5057a 0xdf2010c007005e 0x27da017c38b002a 0x8409d4031869a)) (q (w 0xbc471801d000e 0x74003802104be 0xbe00e80328043 0x6ac35f4045800e) (w 0x1bcc0228021084e 0x8600e8711000e 0xca022c0970df9 0x1c00e819b04c2))) (q (q (w 0x205c47140078042 0xaa437e40218202 0x30e1bb8370812f 0xbc0cd81110035) (w 0x774017401b803a 0x39600e86eb049a 0x1424067c135019d 0x1b4c07282bd091a)) (q (w 0x66c003802f0036 0x33c0f0401b803a 0x66c09f848d0a12 0x6c0178007003a) (w 0x66c16b80068037 0x27bc00440cf8036 0x6c00380150336 0xdcc23b4007819e))))) (q (q (q (q (w 0xd7405f401588f6 0x2fe079888c8037 0x1bf2067c29d0df9 0x76c37e40e5845a) (w 0x3e60af89ae81d7 0x1bf207dc31d06b1 0x1e5c58d40ff92ee 0x103402c8570820b)) (q (w 0x102426684f880b3 0x44659c812e8217 0x47608582f30bd2 0x18e407d868b00b1) (w 0x12dc06e80e880b3 0x2af400440dd829e 0x4944be81a481d3 0x156c01c40fb8336))) (q (q (w 0x4963b186fc8073 0x6f2094c5af1105 0x18b432e86a10352 0x4be19086390c76) (w 0x32606485350ad5 0x1bf209ac2f706ad 0x28437e40bb8176 0x4ee15489d88143)) (q (w 0x237204cc099030d 0xb1c05e413f91aa 0x177c02e8945088a 0x130c18f864b056e) (w 0x1fc04180b9015e 0x1fe23f80a708fa 0x1a0430b8687048d 0xad430484c10b1e)))) (q (q (q (w 0x20e1d2874910c2 0x157c178836106f9 0x21423d86fd08ee 0xe940a08b4d035e) (w 0x1942c78246814f 0x1b4a057c7d70d02 0x2bc304805d0386 0x130430b864b0d0e)) (q (w 0x1afc04180f3014e 0x103c0a085690e6a 0x17620384090816 0x2b42ce834b0bb1) (w 0x2b64585897503f6 0x1b8c1a486fd0abe 0x131c35f8075010a 0x2264395864d097e))) (q (q (w 0x1740a08735074a 0x16f401c87090e3a 0x20e59d800880bb 0xd842dd89ff0bc6) (w 0x1afc37e88f515b2 0x243c1b28085050e 0x87409780750e3a 0x50439c8321098a)) (q (w 0x176393805d0e12 0x162053c4430e71 0x2ba43a08737051e 0x2e63cb80be815f) (w 0x1cdc206802d007e 0x1bf40538321098a 0x1c743848141015e 0x1940798a4a807f))))))) (q (q (q (q (q (q (w 0x1963a0865d0e92 0x12041bf837d027d 0x19ac5bb847b00fe 0x226426084c300ca) (w 0x1cdc39a840d074a 0x131444c40658282 0x19439c840d074a 0x1c7438487370e6a)) (q (w 0x2bc38e406586c2 0xfc38480650dfa 0x62201fc72700ba 0x1f4c33a8611118e) (w 0xfc396405d8cd6 0x123c2888600807f 0x95415940658ebe 0x1fe52684fd047e))) (q (q (w 0x60437187f30131 0x29e25f84e30133 0xc643f18127161d 0x80c17640af8b62) (w 0xb3c0fd8009021e 0x16c4045834901ba 0x1b8c3f9832a8117 0x2bc58886bf0116)) (q (w 0x1cd411480850302 0x22e3e686fd00fe 0xd043f18b110d7d 0x25640fd854d1236) (w 0x22c2478511123a 0x1bf42d887350452 0xcc405387cd00fe 0x1f3437e80850e12)))) (q (q (q (w 0xaa405680b480ff 0x157c35f8009146a 0x208c07981ad0117 0x2be25f83790956) (w 0x2f622384851121 0x5ec0bc82dd01ad 0xed40a78067096a 0x26426786e280cf)) (q (w 0x2cc0f68066817f 0x2405e808b06e2 0x49e247890a80cf 0x19c0458079017d) (w 0x2bc05e81810e72 0x1c2456c83610386 0xfc03f81270662 0xbbc00c80c080cf))) (q (q (w 0x24087808b8f22 0x1b42bf84dd01ba 0x11ac01b40af86e2 0xf6408780090d82) (w 0x2bc2ed80b50116 0x1afc143857f00da 0x2fc588862109ba 0x1cd439c82290642)) (q (w 0x2f41b886670662 0x19c37e8085024e 0xde01f807f0e12 0x26402e848f01b9) (w 0x29c2d8840d005a 0x2ce431c824880cf 0x2ca434e88750e82 0xf243f186e30fe6))))) (q (q (q (q (w 0x16c40c088d301ba 0xb54405406d814e 0xc6414a82930b22 0x195407b81170226) (w 0xfcc0be86530152 0xe8402583d3139a 0x4e43f984b909a2 0x127c0c0812d0266)) (q (w 0x12e227803d081a 0x192c26882c51289 0x1d041e6862f00b2 0x12c0c3864d0c12) (w 0x1742ca8b77089e 0xdac1bf848f0ce6 0x35c053806700da 0xb3c2238a7b0da6))) (q (q (w 0x16f42d88245054a 0x1cd439b840d093e 0x12e1b0800905b6 0x1374016848f00b9) (w 0x7ea02ec40d097e 0x11ac5ad822f14d2 0x248c5858281096a 0x3741b885db076a)) (q (w 0x19e044814f017a 0x1b4c2cc82f30269 0x123c5608021128a 0x4c4033c06706fe) (w 0x192435f828700ba 0xc8429980bf08a2 0x1cdc206804b0e72 0xd8400482db0e6a)))) (q (q (q (w 0x2e416f404b8662 0x138c01687e30fe6 0x9f202ec40d097e 0x5f402b80310402) (w 0x16c40a7805f0972 0x3c22380d703d6 0x8ec0fd833314f6 0x16c4122805d059e)) (q (w 0xd8400482db0e6e 0xa1c033400f91ea 0x4c432486e3097e 0x1ce4190853303aa) (w 0x1d403c86bf001e 0x2416d87350096 0xcc4384818106c2 0xdc39b840d007e))) (q (q (w 0x4f41e683aa801f 0x1dcc4e68651005a 0x1f4c0218675030e 0x16410587410ea2) (w 0x3c37e8085051e 0xdc384849f0e6e 0x160a007c71d007e 0x137428889bf01fa)) (q (w 0x3c3964031897e 0x16b44988a22801f 0x13242c582a0806f 0x80437e403f8f52) (w 0x15e11886fc8097 0x1bf202ec2050df9 0xa0c37e405f8146 0x1b615186fc80cf)))))) (q (q (q (q (q (w 0x1bf203cc2670571 0x9dc37e407f8126 0x22e13380b08113 0x1bf2049c09d0df9) (w 0x99c2b3409d814a 0x2962b286fc8147 0x1bf2053c29b0df9 0x1fac37e40a984e6)) (q (w 0x2c61338206815f 0x1e4205ac2671341 0x198437e40b984ce 0x3063e486fc817b) (w 0x1bf206bca910df9 0x99c49940dd94be 0x44e53986fc81fb 0x1bf2099c7770df9))) (q (q (w 0x9d437e41359576 0x4f61338a0a8273 0x1bf209fc2670471 0x96437e41418ffe) (w 0x52e22186fc828b 0x1bf200cc2670031 0x99c48f414f95b2 0x5864ff86fc82a3)) (q (w 0xe620b1cb6d0df9 0xf9437e417584ce 0x46608c86fc82f3 0x1bf20bdc74b0df9) (w 0x1fa437e4181868a 0x31e06386fc830b 0x1bf20c8c26703a1 0xb0c37e4195846e)))) (q (q (q (w 0x67e4e986fc833b 0x1bf204fc09f0df9 0xd3c37e41a18422 0x6960dc86fc8347) (w 0x1bf20d3c3250df9 0x99c081408f811e 0x6a61b086fc8207 0x1bf20d5c8f50df9)) (q (w 0x22c401f413b8276 0x10844848b78807f 0x2dc4618022835b 0x3ea011c5b50772) (w 0xef205bc19b12ae 0x3ee1f4855b0252 0x106c1d781390b01 0x4209cc55b0a82))) (q (q (w 0x18c431687970d3e 0x66e34485028023 0x7820aac1550181 0x2a05bc01d016e) (w 0x30c238400b86da 0x127c12d89090016 0xdac1d687ae8017 0xca4035400b8016)) (q (w 0x33c1d4406b8a66 0x299a067c5790187 0x2402e80a10432 0x65c00e81c70286) (w 0x2860d380c1013a 0x1d448780570429 0x2cec10e812f03f6 0x1c9c0048321098a))))) (q (q (q (q (w 0x1c2438887390de6 0xa40a581ab003a 0x52c0a080a50046 0x50406e40578e5a) (w 0x44a02bc0570296 0x5fc0f68423014e 0xec1b784ef00e2 0x7421081ad0386)) (q (w 0x16c412281ab0052 0x1c61a680a50bba 0x68435f80cb16e9 0x131c04c8075028a) (w 0x1c40f587e30dc6 0x1cb4379875503f6 0x1cdc12187090e22 0x9142ee825b0b62))) (q (q (w 0x6ac01480a5003a 0x101c22886be80e3 0x24241d68401011a 0x400487bd090a) (w 0x2945758029014a 0x7438887090e72 0x1afc3ad8450811b 0x1ce4396808d008a)) (q (w 0x1cd439b87090e22 0x1c602b801d00e2 0x29c211806f0225 0x2841b7803b03de) (w 0x6b40e18421032e 0x7ec014801d021a 0x16c40d5809d048a 0x2201dc0a50bba)))) (q (q (q (w 0x2bac0008a6102aa 0x15c01480710076 0x68c08c403b814a 0x4bc4874057814a) (w 0xee003803a80e3 0x122c2108b3d1245 0x52c01181410012 0x8e01d81a9014a)) (q (w 0x20e41e2818d00ad 0x7ec200892101ae 0x8c01d8245108a 0x112c4324057814a) (w 0x4004808d820e 0x2ec02b85bb0133 0xec06b81ab0046 0x1084422819a80af))) (q (q (w 0x35c2d8809d8916 0x24c00440a18076 0x15c05085bb011a 0x8c05d803b01ae) (w 0x242448b83708047 0x2cf41b8403b824e 0x58202bc1271212 0x22046c1390076)) (q (w 0x8c049802900ae 0x8c0d5808d0272 0x7ec1d88082811b 0x121420d80cf0802) (w 0x2ec01180a50156 0x28605580228107 0x2841a9808901d1 0x2ec05280830126))))))))) (q (q (q (q (q (q (q (q (w 0x7412581ab011a 0x2ec00440838046 0x23404185bb0002 0x7ea041c023029e) (w 0x106c06780899676 0x6ac041805706de 0x37c05a40238046 0x20e086877905d6)) (q (w 0x4fc2b081290359 0x4f4239408d8046 0x1ce426280708143 0x4fc39b828f0e4e) (w 0x234379872d0046 0x274038c7090122 0x1afa046c023027e 0xc8444a82d9084e))) (q (q (w 0x122439c8755151e 0x23404887090916 0x1bcc0388023027e 0x112c0044071800e) (w 0x1c400080290016 0x10602087348017 0x1c401180910016 0x26c27d408d8e6e)) (q (w 0xadc2c985df1102 0x1e5c3a482fd01ea 0x18e431f87410c5a 0x18bc16382fc8137) (w 0x9ac0f9862315be 0xc7404d876705ea 0x1e04040807d0636 0x1d5444786d30792)))) (q (q (q (w 0xf8c0d6872d0e4e 0x1cdc39a828f0452 0x244384802300e2 0x1cda03ec6f3011a) (w 0x1c401180910082 0xb44035404180fa 0x104005809c80d7 0x10401480988017)) (q (w 0x18e4487873880e3 0x3cc35d407d8e82 0x225422c842710ca 0x122454789230b56) (w 0xa3c03e80230916 0x8c38480710122 0x1bcc39b800b0082 0x3ec39c400b800e))) (q (q (w 0x9a448740418016 0x131410e812f0022 0xc843aa872d0e4e 0x4fc38480410122) (w 0x137c4b040418046 0x15742d880ab0836 0x1c6005801d0496 0xc643f182cb01d9)) (q (w 0x1e042d2800903f6 0x15f435981e90cb6 0x106c2a586bf050e 0x2ac242892906a6) (w 0x1d5438887270452 0x92c38480710e6a 0x15740118029003a 0x5a038c0410016))))) (q (q (q (q (w 0x100403a80bf0062 0x2402b841b075a 0x1c2439c872d0e22 0x1574014801d0002) (w 0xbea00bc0710016 0x8a419084c50022 0x1ce43aa872d0e4e 0x5c04887350e12)) (q (w 0x1bcc011804100e2 0x122c48581708023 0x25bc3714017884a 0x1ce42458127007e) (w 0x109404e87090e4e 0x2e0058011002e 0x2e00580b7005e 0x1d6c23d867509f5))) (q (q (w 0x1d404a80db0cfa 0x43404180b505d6 0x1cdc3968711051e 0xa40058023003a) (w 0xbe1d884008023 0x4ac2c081510a51 0x15c1d785410836 0x43404180b5012a)) (q (w 0x2c0148023003a 0x1e2018c0110aba 0xd4c0f787ed165a 0x25442380d501be) (w 0x2d4175813d01a6 0x4340e184850106 0xbfc0148023003a 0x44005855d07d2)))) (q (q (q (w 0xfe427081ee8083 0x4f404a895300ae 0x70c041868d0012 0xa4011801d021a) (w 0x17742dd80010016 0xc402080110aba 0x122c08680a08023 0x4400580230052)) (q (w 0x3c379400b800e 0x46048800b003a 0x2234096889b013d 0x16b423d8b770f2e) (w 0x1c7438487390642 0x244005882316b6 0x4340d4814b0356 0x2c0c02c40238022))) (q (q (w 0xfac37187d302ca 0x543ea4031826e 0x3843bc80750062 0x208c39389df074a) (w 0x1a3404f4015821a 0x1c22018c10d0662 0x1a438e8735002a 0x277c070877900fe)) (q (w 0x8c04888230062 0x4408681a90016 0x43401889de802b 0x1cda011c00b0352) (w 0x41200ac72d002a 0x5241378b770fc6 0x268c096875108f6 0x1de402c81fd08ee)))))) (q (q (q (q (q (w 0x1c7438482ef004e 0x2c0a980b50172 0x54048828f021a 0xb8433e40118022) (w 0x56086807513e2 0x4639680110e6d 0xc60ac80870331 0x10600583310045)) (q (w 0x1662458b5b0b59 0x5a2034c1dd0d7d 0xdfc325805b01ce 0x143428b85910192) (w 0x17a42d682f90be6 0x18bc34087fb03e6 0x89c17982f50bfa 0x8343a186090c1a))) (q (q (w 0x1fcc3f186e312fe 0x1bcc24580b303ba 0x44384801d0e22 0x18343fd81b680b7) (w 0xf402d86bf05a6 0x1c4438e80090e6a 0x16407981810de6 0x743de80210da6)) (q (w 0x2c0d4848b0356 0x16400840218022 0x1b8c0c7806880e3 0x1afa01fc03f0642) (w 0x1cd41d2805b10c6 0xf401f87390296 0x41c08080090da6 0x1c9c3aa807101e6)))) (q (q (q (w 0x1bcc38887090e3a 0x6ac00e81a90042 0x8639b80110016 0xdbc14240418082) (w 0x47c4288507039e 0x16e0e584d90292 0x22d2034c1090249 0x38444684110cae)) (q (w 0x219446687e30d7e 0x8c08682790266 0x1c44384871d0916 0x2c008801d0082) (w 0x2c52010c7370042 0xa3c203820b0d2a 0xac2458895010a 0x1cdc38e86f30e22))) (q (q (w 0x840058011003a 0x1c613288948083 0x2374511838f1419 0xfc39c88d50b5a) (w 0x1c2439387550916 0x4400587370e3a 0xfe37980910082 0x268c4ef802705dd)) (q (w 0x106005810d02a6 0x1e60e988470555 0x10203ec011007e 0x4401f807d00b6) (w 0x83c33b40118016 0x27141c0801314fa 0x18f43e987fb00c2 0x1f8c4f487cf0c72))))) (q (q (q (q (w 0x24400e82e10022 0x1c7403e86bf00f6 0x1c39b80210016 0x2c00e800e8023) (w 0x644177400f8122 0x26a2009c4930582 0x4400580219216 0x10ac01b403f8916)) (q (w 0x44245800b007e 0x10c4010400f801e 0x122c008800b088e 0x8401580708043) (w 0x74388848b0016 0x3e00786f28043 0x442015c77b0241 0x1c00740378216))) (q (q (w 0x4341368022801f 0x8e00780690016 0x2c081810d0169 0x10201fc023001e) (w 0x42405c81990292 0x2c0118103007e 0x272c39c403f801e 0x287c44689030f2e)) (q (w 0x12b4096847b1212 0x20bc3bc84770962 0x2d417780b9004e 0x1c243f186e30e5a) (w 0x10408681530e22 0xfc008800b003a 0x102005c00f0046 0x8c007800b0042)))) (q (q (q (w 0x52c0ca400b800e 0xb24005400f8016 0x8619c800a8023 0x2a011c5b70015) (w 0x8f40054027846a 0x1060af800a807f 0x2a02dc15d0015 0x55c005406182b6)) (q (w 0x1c60a6800a80d3 0x2a03ec1470015 0xc54005407f8622 0x20e2d9800a8103) (w 0x2a043c33f0015 0xc3c005408d862e 0x2662dc800a812b 0x2a04dc3070015))) (q (q (w 0xc2c005409f81ca 0x29e166800a8143 0x2a055c3030015 0xc1400540b3867a) (w 0x2de3e0800a816b 0x2a057c0af0015 0x216400540b991d2 0x2fe489800a8177)) (q (w 0x2a060c9a50015 0x2a0c00540c992e6 0x33e09a800a8197 0x2a069ca9d0015) (w 0x1b7c00540498092 0x35e4c3800a81ab 0x2a06dc3130015 0x2a2400540dd82c6))))))) (q (q (q (q (q (q (w 0x3961af800a81bf 0x2a073c1230015 0xcdc00540e381c6 0x3b60ba800a81d3) (w 0x2a07dc1790015 0xd4005410384ae 0x36006800a806b 0x2a082c17b0015)) (q (w 0x614005410782de 0x15602a800a8217 0x2a088c1950015 0x3ac0054113868e) (w 0x4663db800a81d7 0x2a08fc19d0015 0x67c005412187a2 0x4960d2800a8247))) (q (q (w 0x2a094c1f90015 0xba4005412b919e 0x4ce14f800a825f 0x2a09ac1c90015) (w 0x138c153400b81f2 0x3e604c80870266 0x14e052805f00a5 0x48a025c04b0069)) (q (w 0x27c097805f8112 0x29406f40898096 0x16c05e80088267 0x22404c808d01f6) (w 0xc6454a873881f7 0x37209bc081026a 0x1cd437181370082 0x3ec00680cb0e3a)))) (q (q (q (w 0x39439b800f0132 0x3e04481330096 0x1cb2047c05d011d 0x3e00e8033001e) (w 0x3e0078099029d 0x144fc81cd00cd 0x19e277817c8067 0x2f4019806d0195)) (q (w 0xce07580030af2 0x8c0a5814f0221 0x77c528835880db 0x48c05780d3050e) (w 0x1ce40148b3b0012 0x7438880a50232 0x2940228048815f 0x1afc14b81c08093))) (q (q (w 0x131405781fb0092 0x1cd439387390e22 0x464036804b003a 0x2c62024c737014a) (w 0x25c022813b015a 0x106c0614045814a 0x106c01740af86de 0x12c07f81fb0076)) (q (w 0x24017c093014a 0x2bc0fd403b8246 0xea049cb3b00ae 0x12c02480930052) (w 0x1cb40078007014a 0x27c09781228077 0x7ec05980ce8093 0x23c4ef40938106))))) (q (q (q (q (w 0x1fc395800d0d7e 0xe9409a80b3025a 0x1bcc39381fb081a 0x1cdc036871d0e6a) (w 0x91404980490106 0x163c251408f8096 0xd54335886d0cba 0xe942628131005a)) (q (w 0x1cd439387390e22 0x7439b808f0e3a 0xb6036803b001e 0x153c037863707cd) (w 0x2cec02b81fb085e 0x25c08583c70012 0x1c9c39c804f0d7e 0x1c7439a80330de6))) (q (q (w 0x3c0168579023e 0x1cb401d806d0096 0x3e4064400f800e 0x3e092800e805b) (w 0xd9c47c8a0d04c9 0xb92019c48b04ca 0x122c01989a906da 0x23406b81228067)) (q (w 0x26402980010256 0x108428b85ac8077 0x3c027c04b0916 0x27c02f403b8076) (w 0x5aa02bc04b00a6 0xbc130896f0256 0x14c00e848b0842 0x15c0a78045084a)))) (q (q (q (w 0xec00bc00f002e 0xee0068058805f 0xcc0258099011a 0x116017800f0112) (w 0x1604171859f0861 0xd417580a901a2 0x7ec05680a10136 0x15e4007809f0092)) (q (w 0x79a024c14f0096 0x26a447b843701d2 0x122c0938a7b15fa 0x3c025802f003a) (w 0xbe0228049012a 0x20e41b888bf0a05 0x244dc854f0aee 0x1740b68b190056))) (q (q (w 0x41406380cb0156 0x1240178011014e 0x1142bc804b029e 0x1540bb4011801e) (w 0x16c02080088057 0xbc0278032805f 0x116008800f017a 0x114007804b0075)) (q (w 0xaba00bc0170077 0x5c09388a701c2 0x4401d857901be 0x12e2007c125001e) (w 0x2d408a40118132 0x156c27e853f04ba 0x7ca00bc0390046 0x14b201cc67b049e)))))) (q (q (q (q (q (w 0x9c201dc3bf007e 0x98c4cd4045844a 0x10401f803b0102 0x2a01dc0230172) (w 0x23541108009042e 0x2e06b80bb1212 0x2fc2a388d10a59 0x8c004812f004e)) (q (w 0xc6419d402781ae 0x3cc006807f0e3a 0x9c001803f13be 0x35c011801d0016) (w 0x36a001c737001e 0x2d6c2d389090766 0x4a4097810f004a 0x35c01d80090206))) (q (q (w 0x945ad85a88017 0x9e0818129021e 0x41c38e89b30e59 0x3cc006803f011a) (w 0x2c01389df0012 0x3c00180d70046 0x145445040038e6e 0x122c01585ad006a)) (q (w 0x4a401288928017 0xcc01d8009004b 0x1bcc00180d70016 0x3c05181188007) (w 0x1ac3a7400b8006 0xd2013c28f0f9e 0x132c2df402b83fa 0x9c2098a3b0b2e)))) (q (q (q (w 0x1aa4078811b158a 0x14cc10586750d2a 0x21439a87390e5a 0x74388871d051e) (w 0x1cdc0058003001e 0x28c06f80328017 0xe0058003001e 0xe72005c65913d5)) (q (w 0xc37940218042 0x88c01582708007 0x9e041800d011a 0x4bc015c0510115) (w 0x19409a80c50022 0xb42bf822303d6 0x64157844704e2 0x7401a8b5103fa))) (q (q (w 0x9c007801301ae 0x7c0154027801e 0x7ac03280c50022 0xabc223802d0afe) (w 0x624079801316a2 0x7401386270bda 0xd400c80d7010a 0x244143828d0d7e)) (q (w 0x2cfa008c00f0006 0x24038804d008e 0x9e00e810f0202 0x210c0178113025d) (w 0x440138b51055e 0xa3435f80350032 0xc04880d7050e 0x88c03f4011801e))))) (q (q (q (q (w 0x343c7876b0632 0x59c0c3400d81e6 0x45c37185ed09ee 0x20043e7802d0c4e) (w 0x7f41578aa504de 0x4c369803516a2 0x445768675001a 0x20c04280d70e5a)) (q (w 0x1c7400780030122 0x24744ac81fa801b 0xc00680550916 0x4743488356801b) (w 0x4601b82890516 0x661ad8b5306b1 0x18e433580370022 0x4040c486d30e82))) (q (q (w 0x42013c08501e6 0x9c2008c6390cd6 0x186c03981ff0456 0x7fc022402b81ee) (w 0xb614585eb0c26 0xb4179832706ad 0xac01b86750c82 0x2c2406680f70516)) (q (w 0x2140088741030e 0x62008c0110ea2 0x19d401b80430c72 0x4c369801115da) (w 0x1cd439c872d004e 0x24438e80d5010a 0x1c9c0eb800a8023 0x101c21b80df0d7e)))) (q (q (q (w 0x49c24589a9113e 0x35404280910e6a 0x34008871d001e 0xe3798003001e) (w 0x1c4033400b8182 0x3600d81eb010e 0x3dc07a85e50071 0x1f3c3c4820905a2)) (q (w 0x1b4c0fe80b10e9e 0x2401e83e3006a 0x2bb434a802901ae 0x32008c737051e) (w 0x18c20e80ef089a 0x8404e83e306de 0xa400e8083035a 0xc000842101ae))) (q (q (w 0x280c0fb80b08003 0x1dc35f8001006a 0x2c048801100ea 0xa400780d70012) (w 0x7dc4b240018006 0x46401a80fd0162 0xa400780010aba 0x600386f30006)) (q (w 0x196433a89051169 0x35c0868779002a 0x1c7439b872d081a 0x22001c001001e) (w 0x2e034878501c6 0x22001c0010006 0x3608686cf01ae 0x2dc00180010052)))))))) (q (q (q (q (w 0x1c00080030052 0x1e01188ff0007 0x662008c9f31345 0x7ba00ac109003e) (w 0x48407381730026 0x240c9803100a2 0x54076810d0ef2 0x1c0018001001e)) (q (w 0x1e08689de8007 0x1a008c1090021 0x1e001800101ae 0xc00380050021) (w 0x3400040038002 0xc0c18003000b 0x74000800b0002 0x11dc54980d88007))) (q (q (w 0x4001810d0916 0x122c57b4005800a 0x400a8004800f 0x2e00080b7000b) (w 0x3600080790005 0x2c0848007032d 0x2192003c0030002 0x62c012801708aa)) (q (w 0x1843c28003000e 0x3400080050016 0x1540978008800f 0x143c280690006) (w 0x13241f840098002 0x1ce424583a500f6 0x1cd439386e30d7e 0x2400581090e3a)))) (q (w 0x18403e8003001a 0x3c0038001000a 0x1841b1800a8007 0x18001000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h111 h115 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have u17 := (R (R Z4005 u51 51) u115 115)
  have u81 := (R (R Z4006 u51 51) u115 115)
  have u91 := (R (R (R Z4044 u27 27) u51 51) u115 115)
  have u33 := (R (R Z4091 u51 51) u115 115)
  have u50 := (R (R Z4141 u51 51) u115 115)
  have u114 := (R (R Z4142 u51 51) u115 115)
  have u124 := (R (R (R Z4156 u51 51) u60 60) u115 115)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521109 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u91 Z948 91),(R Z2008 u111 111),Z3452⟩,⟨Z317,(R Z1179 u95 95),(R (R Z2247 u43 43) u60 60),Z3803⟩,⟨(R u107 (R u91 Z548 91) 107),Z1479,Z2479,Z4050⟩,⟨Z724,(R u34 Z1802 34),(R Z2909 u128 128),Z724⟩⟩,⟨⟨(R u65 Z127 65),(R Z1021 u92 92),Z2043,Z3536⟩,⟨Z344,Z1214,Z2285,Z3874⟩,⟨Z604,Z1504,Z2735,Z4110⟩,⟨Z780,Z1852,Z3010,Z780⟩⟩,⟨⟨(R u1 Z205 1),(R Z1071 u81 81),Z2064,Z3619⟩,⟨Z402,Z1234,Z2330,Z3913⟩,⟨Z634,Z1538,Z2782,Z634⟩,⟨Z796,(R Z1900 u97 97),(R (R Z3199 u61 61) u64 64),Z796⟩⟩,⟨⟨Z276,(R u82 Z1115 82),(R u98 Z2158 98),Z3738⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2364,Z3952⟩,⟨Z666,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u127 Z2846 127),Z666⟩,⟨Z820,(R u98 Z1948 98),Z3318,Z820⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z970,Z2013,Z3462⟩,⟨Z329,Z1184,(R u107 Z2254 107),Z3823⟩,⟨(R u91 Z555 91),Z1490,(R (R Z2486 u111 111) u128 128),(R (R Z4059 u51 51) u115 115)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1814 34),(R u59 (R u57 Z2915 57) 59),(R (R Z749 u31 31) u47 47)⟩⟩,⟨⟨Z139,Z1038,Z2047,Z3543⟩,⟨Z348,Z1218,(R (R Z2302 u47 47) u61 61),Z3879⟩,⟨(R Z616 u92 92),Z1515,(R Z2749 u113 113),Z4129⟩,⟨Z784,(R Z1874 u33 33),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z784⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1077 18),(R u107 Z2094 107),Z3635⟩,⟨(R u1 Z408 1),(R u91 Z1262 91),Z2339,Z3919⟩,⟨Z648,Z1542,Z2789,Z648⟩,⟨Z806,Z1905,Z3210,Z806⟩⟩,⟨⟨Z283,Z1132,(R u107 Z2198 107),Z3756⟩,⟨(R Z483 u2 2),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2369,Z3965⟩,⟨Z692,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z692⟩,⟨Z825,Z1958,Z3328,Z825⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z981 18),Z2021,Z3467⟩,⟨Z333,Z1192,(R u107 Z2258 107),Z3830⟩,⟨Z565,(R Z1495 u95 95),(R u124 Z2690 124),(R (R Z4073 u51 51) u115 115)⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),(R u59 (R u57 Z2927 57) 59),(R Z772 u111 111)⟩⟩,⟨⟨Z174,Z1053,Z2054,Z3595⟩,⟨Z352,Z1225,Z2321,Z3897⟩,⟨Z620,Z1528,Z2753,Z4137⟩,⟨Z788,Z1882,(R u127 Z3153 127),Z788⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1088 18),(R u34 Z2132 34),Z3670⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2354,Z3931⟩,⟨Z654,Z1552,Z2799,Z654⟩,⟨Z811,(R u34 Z1918 34),(R Z3224 u128 128),Z811⟩⟩,⟨⟨Z293,(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3762⟩,⟨(R Z510 u66 66),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2375,Z3972⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2884 u55 55) u64 64),Z701⟩,⟨(R u18 Z890 18),(R (R Z1984 u47 47) u55 55),Z3352,(R u18 Z890 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1000 82),Z2039,Z3496⟩,⟨Z340,Z1210,(R u124 Z2266 124),Z3861⟩,⟨Z581,Z1500,(R (R Z2721 u55 55) u61 61),Z4104⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),(R u57 Z2972 57),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R Z190 u66 66),Z1064,Z2058,Z3614⟩,⟨Z388,Z1229,(R Z2326 u111 111),Z3906⟩,⟨Z630,Z1533,Z2767,(R (R Z4157 u51 51) u115 115)⟩,⟨Z792,Z1892,(R u127 Z3166 127),Z792⟩⟩,⟨⟨Z244,(R u82 Z1108 82),(R u98 Z2151 98),Z3688⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),Z2359,Z3945⟩,⟨Z659,(R (R Z1630 u31 31) u64 64),(R Z2805 u114 114),Z659⟩,⟨Z816,(R u98 Z1937 98),(R Z3229 u128 128),Z816⟩⟩,⟨⟨Z309,Z1162,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3794⟩,⟨(R u107 Z542 107),(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3980⟩,⟨Z719,(R u107 Z1781 107),Z2898,Z719⟩,⟨(R u82 Z910 82),Z1997,Z3397,(R u82 Z910 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z951 91),(R Z2009 u111 111),Z3456⟩,⟨Z318,(R Z1180 u95 95),(R u107 Z2250 107),Z3808⟩,⟨(R u91 Z550 91),Z1480,(R (R Z2482 u111 111) u128 128),Z4053⟩,⟨(R Z746 u47 47),(R u34 Z1810 34),(R Z2910 u128 128),(R Z746 u47 47)⟩⟩,⟨⟨(R u65 Z128 65),Z1023,Z2044,Z3538⟩,⟨Z345,Z1215,(R (R Z2297 u47 47) u61 61),Z3875⟩,⟨Z613,Z1506,Z2736,Z4113⟩,⟨Z781,Z1854,(R (R Z3016 u114 114) u121 121),Z781⟩⟩,⟨⟨(R u1 Z211 1),(R Z1072 u81 81),(R u57 Z2070 57),Z3620⟩,⟨Z403,Z1235,Z2331,Z3914⟩,⟨Z645,Z1539,Z2783,Z645⟩,⟨Z797,(R Z1901 u97 97),(R (R Z3200 u61 61) u64 64),Z797⟩⟩,⟨⟨Z277,(R u82 Z1120 82),(R u98 Z2160 98),Z3739⟩,⟨(R u65 Z452 65),(R Z1337 u92 92),Z2365,(R (R Z3955 u51 51) u115 115)⟩,⟨Z669,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u127 Z2847 127),Z669⟩,⟨Z821,(R u98 Z1949 98),Z3319,Z821⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z972 18),Z2016,Z3463⟩,⟨Z330,Z1187,(R u124 (R u107 Z2255 107) 124),Z3826⟩,⟨(R u107 Z556 107),Z1491,(R Z2487 u128 128),Z4064⟩,⟨Z751,(R u98 Z1826 98),(R u59 (R u57 Z2916 57) 59),Z751⟩⟩,⟨⟨Z141,Z1039,Z2051,Z3568⟩,⟨Z349,Z1222,Z2308,Z3881⟩,⟨(R Z617 u92 92),Z1516,Z2750,Z4132⟩,⟨Z785,(R Z1877 u33 33),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z785⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1081 18),(R u107 Z2103 107),Z3641⟩,⟨(R u1 Z415 1),(R u91 Z1264 91),Z2341,Z3924⟩,⟨Z651,Z1545,Z2793,Z651⟩,⟨Z807,(R u34 Z1906 34),Z3220,Z807⟩⟩,⟨⟨Z287,(R (R Z1151 u31 31) u55 55),(R u107 Z2200 107),Z3758⟩,⟨Z486,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2370,Z3966⟩,⟨Z694,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z694⟩,⟨Z826,(R (R Z1979 u47 47) u55 55),Z3335,Z826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z985 18),Z2025,Z3488⟩,⟨Z334,Z1197,(R u124 (R u107 Z2259 107) 124),Z3831⟩,⟨Z569,(R Z1496 u95 95),(R u124 Z2691 124),Z4074⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1836 98),(R u59 (R u57 Z2928 57) 59),(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z176,Z1057,Z2055,Z3596⟩,⟨Z353,Z1226,(R Z2323 u111 111),Z3900⟩,⟨Z621,Z1529,Z2755,Z4140⟩,⟨Z789,Z1886,(R u127 Z3154 127),Z789⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1094 18),(R u34 Z2137 34),Z3680⟩,⟨(R u65 Z437 65),(R u18 Z1302 18),Z2356,(R (R Z3934 u51 51) u115 115)⟩,⟨Z656,Z1606,(R Z2801 u114 114),Z656⟩,⟨Z812,(R u34 Z1922 34),(R Z3225 u128 128),Z812⟩⟩,⟨⟨(R Z295 u66 66),Z1156,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3763⟩,⟨Z512,Z1406,Z2377,(R (R Z3975 u51 51) u115 115)⟩,⟨Z713,Z1746,Z2891,Z713⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1988,Z3378,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1008 82),Z2040,Z3498⟩,⟨Z341,Z1211,Z2267,Z3866⟩,⟨Z595,Z1501,(R (R Z2722 u55 55) u61 61),Z4105⟩,⟨Z777,(R u98 Z1840 98),(R u124 Z3003 124),Z777⟩⟩,⟨⟨(R Z191 u66 66),Z1065,Z2059,Z3615⟩,⟨Z398,Z1231,Z2327,Z3908⟩,⟨Z631,Z1534,(R Z2778 u50 50),Z4158⟩,⟨Z793,Z1893,(R Z3175 u121 121),Z793⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1109 82),(R u98 Z2152 98),Z3726⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2361,Z3946⟩,⟨Z660,(R (R Z1631 u31 31) u64 64),(R u127 Z2834 127),Z660⟩,⟨Z817,(R u98 Z1942 98),(R u127 Z3254 127),Z817⟩⟩,⟨⟨Z310,Z1167,Z2223,Z3799⟩,⟨(R u107 Z545 107),(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z4019⟩,⟨Z721,(R u107 Z1790 107),Z2904,Z721⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2003,Z3399,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z960 91),(R Z2010 u111 111),Z3458⟩,⟨Z320,(R Z1181 u95 95),(R u124 (R u107 Z2252 107) 124),Z3809⟩,⟨(R u107 Z551 107),Z1481,(R (R Z2484 u111 111) u128 128),Z4055⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),(R Z2911 u128 128),(R (R Z747 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z129 65),Z1027,Z2045,Z3540⟩,⟨Z346,Z1216,(R (R Z2299 u47 47) u61 61),Z3877⟩,⟨(R Z614 u92 92),Z1510,(R Z2747 u113 113),Z4124⟩,⟨Z782,Z1866,(R u124 Z3111 124),Z782⟩⟩,⟨⟨(R u65 Z221 65),(R Z1074 u81 81),(R u57 Z2083 57),Z3632⟩,⟨Z404,(R u57 Z1242 57),Z2332,Z3917⟩,⟨Z646,Z1540,Z2787,Z646⟩,⟨Z804,(R Z1903 u97 97),(R (R Z3201 u61 61) u64 64),Z804⟩⟩,⟨⟨Z281,Z1126,(R u98 Z2161 98),Z3741⟩,⟨Z462,(R u91 Z1381 91),Z2367,Z3957⟩,⟨Z680,(R (R Z1656 u95 95) u128 128),(R u127 Z2852 127),Z680⟩,⟨Z823,(R u98 Z1950 98),Z3325,Z823⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z973 18),Z2019,Z3464⟩,⟨Z331,Z1190,(R u107 Z2256 107),Z3827⟩,⟨(R u107 (R u91 Z557 91) 107),Z1492,Z2647,Z4067⟩,⟨Z752,(R u98 Z1827 98),(R u57 Z2922 57),Z752⟩⟩,⟨⟨(R Z165 u2 2),Z1051,Z2052,Z3589⟩,⟨Z350,Z1223,Z2309,Z3895⟩,⟨Z618,Z1525,(R Z2751 u113 113),(R (R Z4135 u51 51) u115 115)⟩,⟨Z786,Z1880,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z786⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1083 18),(R (R Z2115 u97 97) u121 121),Z3642⟩,⟨(R u1 Z417 1),(R u91 Z1273 91),Z2343,Z3925⟩,⟨Z652,Z1546,Z2794,Z652⟩,⟨Z808,(R u34 Z1910 34),Z3221,Z808⟩⟩,⟨⟨Z288,(R (R Z1153 u31 31) u55 55),(R u107 Z2205 107),Z3759⟩,⟨Z491,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2371,Z3969⟩,⟨Z695,(R u98 Z1736 98),(R (R Z2881 u55 55) u64 64),Z695⟩,⟨Z828,(R (R Z1982 u47 47) u55 55),Z3337,Z828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z997 82),Z2028,Z3493⟩,⟨Z335,Z1200,(R u124 Z2261 124),Z3832⟩,⟨Z574,(R Z1497 u95 95),(R u124 Z2693 124),Z4075⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1837 98),Z2965,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z185,Z1058,Z2056,Z3604⟩,⟨Z377,Z1227,(R Z2324 u111 111),Z3902⟩,⟨Z622,Z1530,Z2756,(R (R Z4153 u51 51) u115 115)⟩,⟨Z790,Z1887,(R u127 Z3164 127),Z790⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1103 82),(R u98 Z2145 98),Z3684⟩,⟨(R u65 Z440 65),Z1311,Z2357,Z3939⟩,⟨Z657,Z1620,(R Z2802 u114 114),Z657⟩,⟨Z813,(R u98 Z1932 98),(R Z3226 u128 128),Z813⟩⟩,⟨⟨Z300,Z1158,(R (R u107 Z2220 107) u123 123),Z3764⟩,⟨Z513,Z1411,Z2435,Z3976⟩,⟨Z715,(R (R (R Z1770 u33 33) u43 43) u51 51),Z2892,Z715⟩,⟨(R u82 Z906 82),Z1990,Z3380,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1009 82),Z2041,Z3505⟩,⟨Z342,Z1212,(R u124 Z2268 124),Z3868⟩,⟨Z598,Z1502,(R (R Z2724 u55 55) u61 61),(R (R Z4108 u51 51) u115 115)⟩,⟨Z778,(R u98 Z1841 98),(R u124 Z3004 124),Z778⟩⟩,⟨⟨Z194,Z1069,Z2060,Z3617⟩,⟨Z400,Z1232,(R Z2328 u111 111),Z3909⟩,⟨Z632,Z1535,(R Z2779 u50 50),Z4164⟩,⟨Z794,Z1894,Z3177,Z794⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1113 82),(R u98 Z2154 98),Z3733⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2362,Z3949⟩,⟨Z663,Z1646,(R u127 Z2840 127),Z663⟩,⟨Z818,(R u98 Z1943 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z818⟩⟩,⟨⟨Z314,(R Z1176 u95 95),Z2236,Z3800⟩,⟨(R u91 Z546 91),(R (R Z1473 u31 31) u61 61),Z2474,(R (R Z4028 u51 51) u115 115)⟩,⟨Z722,(R (R Z1795 u97 97) u115 115),(R Z2906 u128 128),Z722⟩,⟨Z917,(R Z2005 u111 111),Z3405,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z966 u81 81) u115 115),Z2011,Z3460⟩,⟨Z328,Z1182,(R u107 Z2253 107),Z3813⟩,⟨(R u107 (R u91 Z554 91) 107),Z1482,(R (R Z2485 u111 111) u128 128),Z4056⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),(R u59 (R u57 Z2914 57) 59),(R (R Z748 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z130 65),Z1032,Z2046,Z3542⟩,⟨Z347,Z1217,(R (R Z2300 u47 47) u61 61),Z3878⟩,⟨(R Z615 u92 92),Z1513,(R Z2748 u113 113),(R (R Z4127 u51 51) u115 115)⟩,⟨Z783,Z1867,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z783⟩⟩,⟨⟨(R u65 Z225 65),Z1076,(R u107 Z2091 107),Z3633⟩,⟨Z405,(R u57 Z1254 57),Z2333,Z3918⟩,⟨Z647,Z1541,Z2788,Z647⟩,⟨Z805,(R Z1904 u97 97),Z3209,Z805⟩⟩,⟨⟨Z282,Z1129,(R u98 Z2163 98),Z3745⟩,⟨Z472,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2368,Z3960⟩,⟨Z681,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2855 u115 115),Z681⟩,⟨Z824,Z1955,Z3327,Z824⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z974 18),Z2020,Z3465⟩,⟨Z332,Z1191,(R u124 (R u107 Z2257 107) 124),Z3829⟩,⟨(R u107 (R u91 Z558 91) 107),(R Z1494 u95 95),(R (R (R Z2671 u50 50) u51 51) u60 60),Z4070⟩,⟨Z755,(R u98 Z1828 98),(R u59 (R u57 Z2926 57) 59),Z755⟩⟩,⟨⟨Z172,Z1052,Z2053,Z3591⟩,⟨Z351,Z1224,Z2311,Z3896⟩,⟨Z619,Z1527,(R Z2752 u113 113),Z4136⟩,⟨Z787,Z1881,(R u127 Z3152 127),Z787⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1087 18),(R u34 Z2128 34),Z3661⟩,⟨Z429,(R (R Z1286 u81 81) u121 121),Z2345,Z3928⟩,⟨Z653,Z1551,Z2795,Z653⟩,⟨Z810,(R u34 Z1917 34),Z3222,Z810⟩⟩,⟨⟨Z289,(R (R Z1154 u31 31) u55 55),(R u107 Z2211 107),Z3761⟩,⟨(R Z509 u66 66),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2374,Z3971⟩,⟨Z697,(R u98 Z1739 98),(R (R Z2883 u55 55) u64 64),Z697⟩,⟨Z829,(R (R Z1983 u47 47) u55 55),Z3339,Z829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z999 82),Z2031,Z3495⟩,⟨Z336,Z1202,Z2262,Z3854⟩,⟨Z575,(R Z1499 u95 95),(R (R Z2696 u114 114) u115 115),Z4078⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),(R u57 Z2971 57),(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R Z189 u66 66),Z1063,Z2057,Z3613⟩,⟨Z378,Z1228,(R Z2325 u111 111),Z3903⟩,⟨Z628,Z1532,Z2757,(R (R Z4154 u51 51) u115 115)⟩,⟨Z791,Z1888,(R u127 Z3165 127),Z791⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1107 82),(R u98 Z2148 98),Z3686⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),Z2358,Z3940⟩,⟨Z658,(R (R Z1629 u31 31) u64 64),(R Z2804 u114 114),Z658⟩,⟨Z815,(R u98 Z1936 98),(R Z3227 u128 128),Z815⟩⟩,⟨⟨Z308,Z1161,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3793⟩,⟨Z517,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3977⟩,⟨Z718,(R u107 Z1777 107),Z2897,Z718⟩,⟨(R u82 Z907 82),Z1994,Z3395,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1012 82),Z2042,Z3506⟩,⟨Z343,Z1213,Z2276,Z3873⟩,⟨Z600,Z1503,(R (R Z2726 u55 55) u61 61),Z4109⟩,⟨Z779,Z1850,(R u124 Z3007 124),Z779⟩⟩,⟨⟨(R u1 Z195 1),(R Z1070 u81 81),Z2063,Z3618⟩,⟨Z401,Z1233,Z2329,(R (R Z3912 u51 51) u115 115)⟩,⟨Z633,Z1536,Z2781,Z633⟩,⟨Z795,Z1898,(R (R Z3198 u61 61) u64 64),Z795⟩⟩,⟨⟨Z275,(R u82 Z1114 82),(R u98 Z2157 98),Z3735⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2363,Z3951⟩,⟨Z664,(R (R Z1653 u92 92) u95 95),(R u127 Z2841 127),Z664⟩,⟨Z819,(R u98 Z1944 98),Z3317,Z819⟩⟩,⟨⟨Z315,(R Z1177 u95 95),Z2241,Z3801⟩,⟨(R u107 Z547 107),Z1478,Z2476,Z4030⟩,⟨Z723,Z1799,(R Z2907 u128 128),Z723⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),(R Z2006 u111 111),Z3417,(R (R (R Z941 u17 17) u27 27) u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
