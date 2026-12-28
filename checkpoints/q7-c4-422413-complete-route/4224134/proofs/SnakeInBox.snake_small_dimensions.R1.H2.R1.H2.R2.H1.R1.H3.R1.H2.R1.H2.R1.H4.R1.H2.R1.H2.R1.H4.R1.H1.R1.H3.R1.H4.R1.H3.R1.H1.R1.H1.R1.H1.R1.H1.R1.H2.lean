import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1951303 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132504104607913) (lf 123160135155868) (lf 3440993)) (node (lf 47832447049751) (lf 136902151184565) (lf 68727060930637) (lf 126453501706256)) (node (lf 88521357615255) (lf 56630151012359) (lf 13872528070710125068344) (lf 1490998)) (node (lf 3825606697) (lf 48934106587207) (lf 3522847) (lf 133055537627226))) (node (node (lf 17043571204107) (lf 133053390684339) (lf 106390194929471084095537232) (lf 3457387)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 13577380161131920359472) (lf 123155503644696)) (node (lf 53328528793625) (lf 1695823) (lf 14020102025498287898684) (lf 123157785346106)) (node (lf 12483674284) (lf 53332287348761) (lf 3424567) (lf 136355146301546))) (node (node (lf 95668115996815) (lf 16443220149) (lf 57731273482279) (lf 3277173)) (node (lf 50029859659787) (lf 139100906021037) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 123705863954589) (lf 53331750412361) (lf 8658034801) (lf 136352327729216)) (node (lf 15906349229) (lf 1794139) (lf 3522881) (lf 15906349229))) (node (node (lf 5570453523) (lf 66524279136309) (lf 132506789404841) (lf 3408255)) (node (lf 103914386186389) (lf 11806492703664571285536) (lf 2040051) (lf 131951999451166)) (node (lf 8264866511433774596240) (lf 131955422773392) (lf 3547567) (lf 131955220676686)) (node (lf 62126769446959) (lf 53332555817037) (lf 3277139) (lf 62126769446959)))) (node (node (node (lf 92919001391241) (lf 32439284441139) (lf 6510338135) (lf 3309923)) (node (lf 118208171548823) (lf 136902151184537) (lf 139104127639725) (lf 136349106503696)) (node (lf 720663361889681550) (lf 5973352521) (lf 16712114393) (lf 123157516910646)) (node (lf 11342766217) (lf 47834326425623) (lf 3309861) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 7852171315) (lf 123709890961617) (lf 3375473)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 132506789224625) (lf 133051108442136)) (node (lf 35736342732825) (lf 12322848423588720623686) (lf 139104127525053) (lf 133053390143546)) (node (lf 1417261) (lf 53332287332377) (lf 3211577) (lf 138554572243056))) (node (node (lf 82208726765350394861289480) (lf 31339772796967) (lf 1612345848116068390) (lf 3408249)) (node (lf 120407194837147) (lf 106115557073053) (lf 2007157) (lf 136349911810076)) (node (lf 106113677910161) (lf 62127843434513) (lf 8657969217) (lf 1785946)) (node (lf 166029477404686) (lf 12765570287955625001034) (lf 3227973) (lf 166029477404686))) (node (node (lf 99516339658901) (lf 66524279136297) (lf 136355549880488) (lf 3539327)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 1990887) (lf 100067235512366)) (node (lf 1482925) (lf 63228026200147) (lf 3522833) (lf 119861129461846)) (node (lf 106114751783085) (lf 51133398229021) (lf 3424599) (lf 106114751783085)))) (node (node (node (lf 1812062219) (lf 63225878470707) (lf 6376087631) (lf 3457383)) (node (lf 1253401) (lf 172627352576050) (lf 138554573168812) (lf 95667712540696)) (node (lf 87421510402190) (lf 50033081278475) (lf 1121530463204868280) (lf 133053121708086)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3440943) (lf 138553498501216))) (node (node (lf 25840603750407) (lf 7852236853) (lf 123709823844560) (lf 3482023)) (node (lf 32437673631771) (lf 68723570810909) (lf 132506722107568) (lf 100066027552796)) (node (lf 53330676293661) (lf 1704143) (lf 139104060407996) (lf 113262583201856)) (node (lf 7315365933) (lf 66526963769369) (lf 3473723) (lf 7315365933))) (node (node (lf 97317584773263) (lf 1396146124410372118) (lf 66528037642343) (lf 3187075)) (node (lf 119857371906203) (lf 139100905906333) (lf 68727329415221) (lf 105563719991326)) (node (lf 123705863938201) (lf 62128917192721) (lf 3195139) (lf 1966192)) (node (lf 11879702671) (lf 1802459) (lf 3162439) (lf 11879702671))) (node (node (lf 17044108140563) (lf 66524816023577) (lf 199018853261410) (lf 100065222246416)) (node (lf 18144022454287) (lf 106115490054304) (lf 1892535) (lf 126455514972206)) (node (lf 56628540203047) (lf 12470404365078758055954) (lf 3424537) (lf 131955757547606)) (node (lf 97318524493969) (lf 68725987057693) (lf 3359067) (lf 97318524493969)))) (node (node (node (lf 24740957921293) (lf 133603213615283) (lf 6375989279) (lf 3342697)) (node (lf 48932092846103) (lf 12685107379) (lf 70926084153393) (lf 1245208)) (node (lf 35736342749213) (lf 6241787981) (lf 68727329235005) (lf 1523770)) (node (lf 12550791341) (lf 53332287348821) (lf 3277107) (lf 136354877866086))) (node (node (lf 96217938927759) (lf 16443154611) (lf 63229100089443) (lf 3391859)) (node (lf 50031738724379) (lf 106115557187741) (lf 64329148424243) (lf 113260167282716)) (node (lf 53330676293649) (lf 1695886) (lf 8658067577) (lf 126456722931776)) (node (lf 1941677) (lf 136904298930329) (lf 3350935) (lf 1941677))) (node (node (lf 7674638256168252850316) (lf 12282290327) (lf 66528037642281) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 35738222010401) (lf 139104933028021) (lf 119857371365406)) (node (lf 106113677861009) (lf 132505178595473) (lf 3350935) (lf 117661569302606)) (node (lf 1450033) (lf 14765744282) (lf 3457359) (lf 1450033))) (node (node (lf 47832447000599) (lf 106115288719529) (lf 1941613) (lf 113259361976336)) (node (lf 10551960966121102983190) (lf 47834058006599) (lf 66528306077785) (lf 136351119769646)) (node (lf 100067236446375) (lf 5973385237) (lf 3408159) (lf 123159932829786)) (node (lf 106114751766673) (lf 123709890977949) (lf 3539291) (lf 106114751766673))))) (node (node (node (node (lf 4764803079) (lf 132504104607889) (lf 138553297944732) (lf 3490145)) (node (lf 47832446984199) (lf 136901614280857) (lf 68727060930605) (lf 128652524994576)) (node (lf 88521357615247) (lf 12027664488512367419398) (lf 13872496542763149099064) (lf 113261912113206)) (node (lf 7046897705) (lf 48934106587159) (lf 3178789) (lf 136354072559706))) (node (node (lf 43431850270727) (lf 1482805) (lf 106390194929471084095537184) (lf 3506539)) (node (lf 7969822190145161576596) (lf 1548349) (lf 132507057856721) (lf 126454038577176)) (node (lf 35736342749201) (lf 44535523139655) (lf 139104664527069) (lf 126456320278586)) (node (lf 15704899756) (lf 66526426882121) (lf 3506487) (lf 138554169589866))) (node (node (lf 113260302041231) (lf 16443154581) (lf 57731273252903) (lf 3309941)) (node (lf 50031738740763) (lf 139100906021021) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 88521357598865) (lf 44535523123217) (lf 8658034785) (lf 138551351017536)) (node (lf 1433647) (lf 51133398278171) (lf 3547567) (lf 1433647))) (node (node (lf 82814444134824463330082835) (lf 35737953558569) (lf 136905372803241) (lf 3441023)) (node (lf 121508719730843) (lf 11806492703664302850080) (lf 2040039) (lf 133051511095326)) (node (lf 160532187676712) (lf 131956429430928) (lf 3383707) (lf 133054732320846)) (node (lf 62125695688721) (lf 68725987057755) (lf 3342675) (lf 62125695688721)))) (node (node (node (lf 10201727113) (lf 63225610018867) (lf 6510338127) (lf 3359079)) (node (lf 117658348617879) (lf 136901614182553) (lf 139104396091565) (lf 138548129792016)) (node (lf 87971601793174) (lf 7047094345) (lf 16712114361) (lf 126456051843126)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3326245) (lf 131956428636256))) (node (node (lf 25840603750411) (lf 4094107701) (lf 123709890961569) (lf 3408241)) (node (lf 1269787) (lf 68723570860061) (lf 132506990739664) (lf 136349643374616)) (node (lf 53328528777241) (lf 12322848423588720623630) (lf 139104597410012) (lf 136351925076026)) (node (lf 4094042157) (lf 66526426865689) (lf 3359035) (lf 136355683172466))) (node (node (lf 82209907429036952849072136) (lf 1396146674501828646) (lf 1612345298024710182) (lf 3424633)) (node (lf 120409073885339) (lf 139101174472877) (lf 68727597867123) (lf 138548935098396)) (node (lf 123705863954577) (lf 53331750395921) (lf 8657838145) (lf 1835104)) (node (lf 1360113478899384334) (lf 12765570287955625000986) (lf 3260741) (lf 1360113478899384334))) (node (node (lf 10470228117) (lf 66524279136281) (lf 1925227) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 106115288670369) (lf 1990871) (lf 1425454)) (node (lf 12081004712) (lf 63228026216531) (lf 3391763) (lf 123159664394326)) (node (lf 97318524526737) (lf 68725718605853) (lf 3473751) (lf 97318524526737)))) (node (node (node (lf 5033287691) (lf 63225878437907) (lf 6376087583) (lf 3506535)) (node (lf 31337759301653) (lf 1414163272303001626) (lf 1974385) (lf 100065759117336)) (node (lf 1318945) (lf 58829979607051) (lf 2072701) (lf 136351656640566)) (node (lf 15637881001) (lf 14564384919) (lf 3457327) (lf 128658296356966))) (node (node (lf 43432789794823) (lf 12416622771) (lf 123709823844512) (lf 3506545)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 1085497268139327664) (lf 102265050841116)) (node (lf 35736342700049) (lf 13960339598) (lf 1139544861982818492) (lf 117660629778496)) (node (lf 1450157) (lf 66526426767385) (lf 3506491) (lf 1450157))) (node (node (lf 114910844559497) (lf 101717107957911) (lf 66527500755017) (lf 3219847)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 13724936103172250435636) (lf 1294366)) (node (lf 106113677893777) (lf 101553901350691461164236816) (lf 3260675) (lf 1982578)) (node (lf 97318524477583) (lf 14765744282) (lf 3342663) (lf 97318524477583))) (node (node (lf 17044108140551) (lf 66524279021593) (lf 199018853261386) (lf 102264245534736)) (node (lf 18144022421519) (lf 106115489988768) (lf 1761463) (lf 128654538260526)) (node (lf 56628540137479) (lf 5973385299) (lf 3375389) (lf 133055269191766)) (node (lf 106114751783057) (lf 68725718556701) (lf 3391835) (lf 106114751783057)))) (node (node (node (lf 11543904397) (lf 102266796671155) (lf 1843297) (lf 3359083)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 13577380161132188991568) (lf 113259898847256)) (node (lf 53328528793629) (lf 7315529805) (lf 14020102025498824900700) (lf 113262180548666)) (node (lf 15772016813) (lf 66526426882133) (lf 3309875) (lf 138553901154406))) (node (node (lf 113810124972175) (lf 12685090997) (lf 194621209395299) (lf 3424627)) (node (lf 32437673615379) (lf 139101174472891) (lf 63228563054643) (lf 117658213859356)) (node (lf 88521357631641) (lf 1712209) (lf 8658067569) (lf 128655746220096)) (node (lf 12685025453) (lf 136354476007638) (lf 3375425) (lf 12685025453))) (node (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 13282160193960348811304) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 35737953509409) (lf 136355885498548) (lf 123155906297886)) (node (lf 123705863905425) (lf 132506252353681) (lf 3449251) (lf 119860592590926)) (node (lf 26941189365777) (lf 1794202) (lf 3490127) (lf 26941189365777))) (node (node (lf 47830836371475) (lf 106115288719513) (lf 68727060930667) (lf 117657408552976)) (node (lf 10551960966121102983182) (lf 56630151028807) (lf 66528306077753) (lf 138550143057966)) (node (lf 126455515512999) (lf 7852499029) (lf 3440927) (lf 126458467762266)) (node (lf 132504104607917) (lf 139103053766813) (lf 3318163) (lf 132504104607917))))) (node (node (node (node (lf 1543626759) (lf 8855234388183685070992) (lf 138553499295900) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 106115288604825) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 88521357582479) (lf 12027736546106405347334) (lf 13872528070709319761976) (lf 117659958689846)) (node (lf 11879653543) (lf 52232775721031) (lf 3195173) (lf 138553095848026))) (node (node (lf 25840603766799) (lf 3825639475) (lf 106390194929471084095471648) (lf 3244397)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 132507057856689) (lf 128653061865496)) (node (lf 53328528793617) (lf 44535523139599) (lf 139104664527037) (lf 128655343566906)) (node (lf 15704998060) (lf 66526426882073) (lf 3522871) (lf 133057014022256))) (node (node (lf 113261375783055) (lf 9002857885867424759956) (lf 1612345848116297798) (lf 3252619)) (node (lf 50031738707987) (lf 106115557138589) (lf 16443662515) (lf 131951865233436)) (node (lf 106113677910169) (lf 62128917192783) (lf 8658034753) (lf 1687630)) (node (lf 26941189316623) (lf 51133398212635) (lf 3178821) (lf 26941189316623))) (node (node (lf 15944596496403) (lf 35737953558553) (lf 131957033582760) (lf 3473791)) (node (lf 121508719730837) (lf 106115557171377) (lf 2040023) (lf 136350046027806)) (node (lf 1417385) (lf 50033618231379) (lf 3391755) (lf 136353267253326)) (node (lf 62125695672337) (lf 53332555816989) (lf 3359063) (lf 62125695672337)))) (node (node (node (lf 11275468937) (lf 63225878454323) (lf 6510338079) (lf 3408231)) (node (lf 117659959230615) (lf 9150418326558640242840) (lf 131957302050988) (lf 85772107743256)) (node (lf 87971601793166) (lf 50033081294923) (lf 16712016089) (lf 128655075131446)) (node (lf 12416589993) (lf 12617996333166656897046) (lf 3359023) (lf 133055940280416))) (node (node (lf 43432789794827) (lf 3825639445) (lf 123709890896033) (lf 3441009)) (node (lf 17044376608787) (lf 68723839311925) (lf 132506990739632) (lf 138548666662936)) (node (lf 35736342732817) (lf 12322848423588720590862) (lf 139104597409980) (lf 138550948364346)) (node (lf 3288702989) (lf 66526963769417) (lf 3391803) (lf 138554706460786))) (node (node (lf 97316511015049) (lf 1396146674501828630) (lf 15571148966) (lf 3449251)) (node (lf 120409073901723) (lf 139101174472861) (lf 66528306159701) (lf 100066161770526)) (node (lf 123708011454623) (lf 62127843418129) (lf 3162371) (lf 1884262)) (node (lf 166029410222094) (lf 12765570287955624935450) (lf 3293509) (lf 166029410222094))) (node (node (lf 12080873621) (lf 66524279119897) (lf 59930565173323) (lf 85771570872336)) (node (lf 1302559) (lf 869298094524989600) (lf 1990839) (lf 117659421818926)) (node (lf 1368103) (lf 50033618214931) (lf 3178773) (lf 126458199326806)) (node (lf 132503030849709) (lf 53332555767837) (lf 3490135) (lf 132503030849709)))) (node (node (node (lf 9814001127880497659915) (lf 11289668611578937106450) (lf 6376054863) (lf 3539303)) (node (lf 31337759301641) (lf 172627352576026) (lf 62129722695761) (lf 102264782405656)) (node (lf 18144022470681) (lf 5436448843) (lf 68727329366109) (lf 138550679928886)) (node (lf 15637749897) (lf 14497276054) (lf 3506479) (lf 131956831289446))) (node (node (lf 43433863536647) (lf 12685058227) (lf 123709823778976) (lf 3539313)) (node (lf 50029725442067) (lf 106115557187765) (lf 1990771) (lf 105563585773596)) (node (lf 53328528744465) (lf 13960339598) (lf 1056863) (lf 119859653066816)) (node (lf 1548461) (lf 136904298930391) (lf 3522875) (lf 1548461))) (node (node (lf 114910844690577) (lf 12416639155) (lf 66527500754985) (lf 3375485)) (node (lf 119859250970779) (lf 9298023808193998979228) (lf 139104933028083) (lf 113260301500446)) (node (lf 123705863938193) (lf 132506252353743) (lf 3293443) (lf 2031736)) (node (lf 11745419407) (lf 14765744282) (lf 3408207) (lf 11745419407))) (node (node (lf 30238650343447) (lf 94298575369917379513745432) (lf 199018786078794) (lf 105562780467216)) (node (lf 17044242358287) (lf 106115221553312) (lf 1117025763931635894) (lf 131953073193006)) (node (lf 100617059377319) (lf 7852433491) (lf 3490077) (lf 136353804124246)) (node (lf 132504104607919) (lf 68725718491165) (lf 3440987) (lf 132504104607919)))) (node (node (node (lf 11544002701) (lf 1089973376620331187) (lf 53332555800657) (lf 3391851)) (node (lf 84628054252200188107210760) (lf 12685107355) (lf 13577380161132188991536) (lf 117657945423896)) (node (lf 18144022437905) (lf 5436448781) (lf 14020102025498824900668) (lf 117660227125306)) (node (lf 15772115117) (lf 53332287348809) (lf 3359031) (lf 131957099724906))) (node (node (lf 113811198713999) (lf 16443187381) (lf 1892455) (lf 3506547)) (node (lf 50029859659795) (lf 103916399665309) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 88521357631633) (lf 53331750412365) (lf 8658067553) (lf 131954281152576)) (node (lf 15906250925) (lf 123159866687640) (lf 3408193) (lf 15906250925))) (node (node (lf 1543675923) (lf 1515577) (lf 13282196226605859799080) (lf 3359103)) (node (lf 85837127663781805736280076) (lf 11806492703664571351088) (lf 138554908754100) (lf 126454441230366)) (node (lf 123708011454617) (lf 131956429430990) (lf 3482023) (lf 123159127523406)) (node (lf 35737416622121) (lf 1810525) (lf 3539279) (lf 35737416622121))) (node (node (lf 47832446984211) (lf 136902151184567) (lf 68726792478797) (lf 119856431841296)) (node (lf 10551960966121102950414) (lf 56630687948871) (lf 13872528070710125199448) (lf 102266795671606)) (node (lf 126456052383911) (lf 1761367) (lf 3473695) (lf 128657491050586)) (node (lf 132503030833297) (lf 139103322218653) (lf 3375457) (lf 132503030833297))))) (node (node (node (node (lf 40133852274697) (lf 1466419) (lf 6510338139) (lf 3539297)) (node (lf 100615985504407) (lf 136902151184553) (lf 139104396091627) (lf 133050571571216)) (node (lf 87421577519247) (lf 7047028807) (lf 16712114409) (lf 119858981978166)) (node (lf 12416524455) (lf 48934106488855) (lf 3260709) (lf 126458870415456))) (node (node (lf 43432789811215) (lf 3557187605) (lf 106390194929471083827036192) (lf 3285391)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 132507057660081) (lf 131951596797976)) (node (lf 53330676293663) (lf 43435743043599) (lf 139104664395965) (lf 131953878499386)) (node (lf 15704998062) (lf 66526963769429) (lf 3178809) (lf 136355548954736))) (node (node (lf 44533509529617) (lf 1499191) (lf 1612345848116297766) (lf 3375481)) (node (lf 102815008792731) (lf 139101174472885) (lf 16376553650) (lf 133051376877596)) (node (lf 123705863954585) (lf 53331750412305) (lf 8657969249) (lf 1753174)) (node (lf 166029477404710) (lf 50033349713947) (lf 3195205) (lf 166029477404710))) (node (node (lf 10182981059645553156114) (lf 66524816023607) (lf 136355080093864) (lf 3506559)) (node (lf 8117288054694580748428) (lf 106115557171361) (lf 2039991) (lf 138549069316126)) (node (lf 1482921) (lf 63227757764691) (lf 3490065) (lf 138552290541646)) (node (lf 62126769446929) (lf 51133398294557) (lf 3408215) (lf 62126769446929)))) (node (node (node (lf 11275534473) (lf 32439284424723) (lf 6376087639) (lf 3424615)) (node (lf 117659959279767) (lf 1531963) (lf 138554371817644) (lf 86871619387416)) (node (lf 87971601760398) (lf 58829979639883) (lf 16712016057) (lf 131953610063926)) (node (lf 11879653513) (lf 12617996333166656798742) (lf 3408175) (lf 136354475212896))) (node (node (lf 43433863536651) (lf 7852204085) (lf 123709622460577) (lf 3457393)) (node (lf 17044376608779) (lf 68723839311901) (lf 132506990543024) (lf 86871887822876)) (node (lf 53328528777233) (lf 12322848423038629232654) (lf 139104597278908) (lf 1572928)) (node (lf 7315267629) (lf 53332287234073) (lf 3440955) (lf 138555109113976))) (node (node (lf 114908697059465) (lf 1396146674501730326) (lf 1908841) (lf 3473785)) (node (lf 102265185861787) (lf 139100905971869) (lf 66528306159669) (lf 102265185058846)) (node (lf 106113677893785) (lf 53331750363153) (lf 3187075) (lf 1917034)) (node (lf 11879702695) (lf 12765570287405265141786) (lf 3342661) (lf 11879702695))) (node (node (lf 1237015) (lf 35737953443865) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 18144022454295) (lf 106115490054320) (lf 1892567) (lf 123156980039726)) (node (lf 56628540153895) (lf 63228026183699) (lf 3211543) (lf 128657222615126)) (node (lf 106114751783081) (lf 53332555702301) (lf 3539287) (lf 106114751783081)))) (node (node (node (lf 15944059559947) (lf 102816619602099) (lf 6376054815) (lf 3211625)) (node (lf 48929945346057) (lf 172627285393434) (lf 62129722695729) (lf 105563317338136)) (node (lf 18144022470673) (lf 7315497035) (lf 68727329366077) (lf 105565599039546)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3522863) (lf 133056342933606))) (node (node (lf 43433863667727) (lf 12148170901) (lf 123709555343520) (lf 3359091)) (node (lf 50029725442059) (lf 106115557187757) (lf 64329148555315) (lf 1277980)) (node (lf 53330676293657) (lf 13960339598) (lf 25636634718) (lf 123158187999296)) (node (lf 1417357) (lf 123709622509721) (lf 3277117) (lf 1417357))) (node (node (lf 6493974569610265067656) (lf 12282388631) (lf 66528037642313) (lf 3391869)) (node (lf 1286173) (lf 1581121) (lf 139104664576181) (lf 117658348077086)) (node (lf 123708011454621) (lf 123709085573265) (lf 3326211) (lf 2064508)) (node (lf 96768768655502) (lf 14765744282) (lf 3440975) (lf 96768768655502))) (node (node (lf 47830836387863) (lf 106115288719541) (lf 1933547) (lf 1179664)) (node (lf 86441664234464075638292494) (lf 178126521466952) (lf 2039929) (lf 133052584837166)) (node (lf 127005338443943) (lf 5704933397) (lf 3359007) (lf 138552827412566)) (node (lf 132503030849681) (lf 139103322218715) (lf 3490139) (lf 132503030849681)))) (node (node (node (lf 1171471) (lf 133053122248883) (lf 53332287299617) (lf 3441003)) (node (lf 119307280507029) (lf 12550824091) (lf 13577380161132188794928) (lf 119856968712216)) (node (lf 35736342749209) (lf 7315628109) (lf 14020102025498824769596) (lf 119859250413626)) (node (lf 15772115119) (lf 66526963769431) (lf 3408183) (lf 133056611369066))) (node (node (lf 113811198828687) (lf 12685058197) (lf 57731273482311) (lf 3178869)) (node (lf 32437673615371) (lf 139100906021045) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 106113677910173) (lf 44535523155985) (lf 8658067521) (lf 133053792796736)) (node (lf 12684992653) (lf 136354006220952) (lf 3440961) (lf 12684992653))) (node (node (lf 3422773267) (lf 35737953558581) (lf 136905372803303) (lf 3383707)) (node (lf 121506840682651) (lf 11806492703664571351072) (lf 138555110105268) (lf 128653464518686)) (node (lf 123708011454609) (lf 123159329751184) (lf 3514795) (lf 126457662455886)) (node (lf 35737416622097) (lf 53332555817045) (lf 3244369) (lf 35737416622097))) (node (node (lf 47830836371463) (lf 106115288703129) (lf 68726792478765) (lf 123154966773776)) (node (lf 10551960965571011592206) (lf 47834057990151) (lf 13872528070710125199416) (lf 105565330604086)) (node (lf 7046766631) (lf 52232775721043) (lf 3490079) (lf 131956025983066)) (node (lf 106114751733905) (lf 138553499295962) (lf 3408225) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec61a2840b0651 0x182a3d9c0250391 0x197c2bb47b58cbe 0x1ee632685908f6f) (w 0x11443c747bb8c1e 0xec435147bd8f0e 0x1f0632f85ba8f7f 0x1e9c3c583b10d4d)) (q (w 0x17062b085c08f87 0x1efe3cc87bf0f0d 0x16fc3e2c64d0c95 0x192c326862c8b7f) (w 0x163632f858c8c5b 0x192c3e3c64d0c01 0x1f2628084270c97 0x17f23e5c45109f9))) (q (q (w 0x197429b47b78f6e 0x197c32347cd8ac6 0x1f4632f85fc8f9f 0x17f43e9c65f0cb9) (w 0x1f5e21387d58a6e 0x1a022d5c65f0b55 0x19ba3ecc79506a2 0x18423edc6e106a2)) (q (w 0x1f4c32346118aba 0x16723eec5370fa7 0x197c31447cf8f9e 0x16023f0c65d0fbf) (w 0x191431245818ac2 0x121617b84850b92 0x71a2b3c6050acd 0x1634314462582e2)))) (q (q (q (w 0x1dfc1f286c48fc7 0x1f9e33385368fcb 0x15f23f4c57f0abe 0x3ea3f5c5930c62) (w 0x48c33f47ed8186 0x8f426f47ef824e 0x182e3ef860a8fe3 0x1f7e282862d0939)) (q (w 0x1fce29c847b08a2 0x14b23fac2330435 0x43a3fbc1b50372 0x54439b47f9829a) (w 0x121c25547fb829e 0x1ffe24384768ffb 0x17fa400c27f02d5 0x43a401c6570cb2))) (q (q (w 0x158c32a48058112 0x201e30286028ac7 0xbd22ecc6310bb1 0x152c36848098402) (w 0x152c350480b8db6 0x18142ed480d8d2e 0x1682408c595101f 0x19642de455b8ab6)) (q (w 0x197c2f845bd8cae 0x204e06587488be3 0x15e42d6c6590b59 0x1de42a58734902b) (w 0x204e4098718902f 0xb4a40cc5f10ca9 0x15642e7481b8376 0x14da40ec58b05ee))))) (q (q (q (q (w 0xa1440046638cc6 0x20862ae8592903f 0x1672411c4150e8d 0x16fc280459d8cbe) (w 0x93c2af85a28b7f 0x19342f448258afe 0xe3c414c57b104f 0x179632f85e49057)) (q (w 0x156c2bd482d8c8e 0x12842b08634905f 0x164c31886649063 0x20d60e588338a6e) (w 0x20de13d80870141 0xbca41cc5610b2d 0x20f6165883b83d2 0x195a41fc5e50bf9))) (q (q (w 0x157c2bf48418cb2 0x157c30184248aff 0x21160f7816a9087 0x5aa423c2b7103d) (w 0x212e37d884983d2 0x212e42581ef0df5 0xbca426c5c505ed 0x15642c5484f8596)) (q (w 0x8b42e7855982c6 0x7bc424422d85ee 0xadc0d982ee8b17 0x214615d82a09093) (w 0x214e3a584070e91 0xbba42ac0cd0e91 0x16b42cf485783ea 0x216e204842490b3)))) (q (q (q (w 0x179c42ec6590be5 0x218629c86e690bf 0x15f2431c32d0da9 0x219e19688658bb2) (w 0x21a629e85390f1d 0x21ae36d85430dc9 0x21b62a085470f1d 0x213e0b5858b109d)) (q (w 0xbca2d0c7b90b41 0x21be16587b983f6 0x39611f80e500d9 0x15f42ed80fd10c5) (w 0x164c2ca855d0abe 0x164e41580fc8abf 0x42c11f80e100d9 0x5741788087106e))) (q (q (w 0x105c3a3406d84f6 0x1f0432e40e18da6 0xabc2edc53705c2 0x1cd41b5873e8f83) (w 0x20de22884488e7f 0x1d62305c60b0941 0x1de2431c38f065a 0x3f2438c6bf0166)) (q (w 0x12b23f5c1cb0fd6 0x7bc0eb487388ce 0x1814333487582ea 0x21de3f480fc8ccf) (w 0x21b43c585430f4d 0x15762ae862e90db 0x1afc3c883eb0ef1 0x186e32f861a8c5f)))))) (q (q (q (q (q (w 0xa5243cc4090e95 0x5a4146487b8556 0x193431d487d82ca 0x220624784ac90ff) (w 0x18da441c1b305e5 0x64c440465f8cbe 0x221e20686d2910b 0x2226044813b0215)) (q (w 0x18da2dec5bd05bd 0xaac25f851f0ac6 0x1d2a2b1c5350422 0x3242024637910e) (w 0x1d24443c3d107b6 0x222e31b874b080e 0x1412446c23b05a5 0x102c3a2488f8c8e))) (q (q (w 0x8cc11d82a09123 0x225642086489127 0x225e0e685a10495 0x68a44cc5a10399) (w 0x153244dc2a1036a 0x42c1889d8ca2 0x1334280489f82c6 0x228626586e4899b)) (q (w 0x1832451c6590c71 0x1b4a31cc6390cb2 0x13bc3ba48a5807e 0x13943b648a78f32) (w 0x1d5a453c8a709c6 0x228437348a98996 0x22ae27587529143 0x22b638284ed0ee5)))) (q (q (q (w 0x22b427984eb0e21 0x153c2a680008e23 0x69c42481a28a9b 0x18362d6860c8a9f) (w 0x942315c8410c55 0x2166108829110b2 0x1f3e12787cf0a09 0x22b60eb81b30349)) (q (w 0x99613282670d55 0x59c10082d305dd 0x5c40e648af82ca 0x15862b085b49163) (w 0x16d60d081b908ed 0x112a459c06f0221 0x16ac32a48b582e2 0x22de1f8851a8b57))) (q (q (w 0x141245cc26705c5 0x13cc3a348bb88a2 0x1cbc1338754917b 0x1d2a460c701117f) (w 0x230e19c88919122 0x33423b84890341 0x222c448803f07b6 0x222e31b88c310a6)) (q (w 0x68c0b484db0fed 0x188631886209123 0x14c4295824109b5 0x231610882928c63) (w 0xbba30ec6590c39 0x129c24648c784f2 0x18ec326861e894f 0x72231dc4bd08de))))) (q (q (q (q (w 0x5b422647e38fc6 0x226c0b4821e9193 0x13cc0d381a3019a 0x222c0e1885309d6) (w 0x1baa429c7470c6e 0x1d2c2058745007e 0x21e4461863710a6 0x214e26587668c6f)) (q (w 0x232243cc44f0899 0xaec297488b889e 0x232623d85209187 0x127a465c26b0e81) (w 0x193430748cd88f6 0x233e21583d08c1f 0x12ac257819108cd 0x234e0a0843491a3))) (q (q (w 0x140246ac5a1038d 0x188423948d7874a 0xf6c083833891b3 0x236e3f1849e820f) (w 0x237623b81b90921 0x16c446fc8210391 0xd5c01d833291c3 0x239601f833891c7)) (q (w 0x1d32473c3550661 0x13cc277870102e2 0x1144418859691d3 0x23a43aa874d0396) (w 0xcec00f84e509de 0x1d440f183310672 0x19dc47286eb11ce 0x1d24207874711c6)))) (q (q (q (w 0x8ec17945978a6a 0x22742e2483185ea 0xbc22e2c2f70002 0x22763fa821b046a) (w 0x826104820f113d 0x11440b8860b088d 0x182e0c6816a841f 0x238e15d82b90805)) (q (w 0x1d12107c535041d 0xa32474c7490822 0x23ae17982f1031a 0x58a411c8230e89) (w 0xfdc1e8481d903a 0x23be0c8820491db 0x942083c1070b2d 0xd44213459791aa))) (q (q (w 0x23c6302863291ab 0x19c2479c3f70a5d 0x108a47ac6e9004a 0x3e247bc0f90f6e) (w 0x15e247cc41700ee 0x1f4c28048fb8cb2 0x23f626587d38a6e 0x19823eac7d50845)) (q (w 0x14dc1e488ff90ba 0xc3418885c49203 0x23e440a82949207 0x20bc07e49058162) (w 0x16fc16f4907849a 0x33415045bf8a8a 0x242e10084ac9213 0x3e2486c45f0961))))))) (q (q (q (q (q (q (w 0x53c178490f8186 0x17ce47d85f29223 0xd961b683650b89 0x23ee18780b30799) (w 0x12c425581bd091d 0x24563db84269227 0x20aa48bc0b101f1 0x246647c80770742)) (q (w 0x246e33581170d19 0x17dc25e86050c79 0x247e0a1810e923b 0x932301c8f10c05) (w 0x1f1c211482f905e 0x20a407e45e98bd2 0x245407c47c7871a 0x23c61a2849a9053))) (q (q (w 0x20ae040882b01f1 0xbc248ac18502f5 0x199c2f64921859a 0x198429b46678a6e) (w 0x24961f887d49247 0x1982493c2b91221 0x195e29b86570cb2 0x173c17b46618a36)) (q (w 0x24a632a851c8b9f 0x197632e87d10841 0x65a2f6c6050bd9 0x1584334400b8016) (w 0x24ae29b8297032f 0x1692496c1130219 0x93433485a58b86 0x1e4135892f8a6e)))) (q (q (q (w 0x24ce12e82f49263 0x804258819305e9 0x24de0ae82f0926b 0x14da49cc08101f1) (w 0x114422247e18fc2 0x17262e482f69277 0x24f624d862b0a35 0x15de2bb87d110b5)) (q (w 0x1f461c7883f0841 0x12122e6c5cd05ed 0x192c27e4485835e 0x112c0bf845c907f) (w 0x197429b417f888a 0x17de30285f68cbb 0x9320cbc1970a6d 0x65c149485b8102))) (q (q (w 0x24fe15182ee8527 0x23fe29b88ff0795 0x250606382b90541 0x1ec24a1c2fd0651) (w 0x117c25547b185fa 0x251601380fa8957 0x219e013886701f5 0x243a3e5c5410f95)) (q (w 0x151c46a490f8826 0x2466206891891ab 0x20a23e8c4090fa1 0x10644334829881a) (w 0x1f0629f87c090cf 0x24a3c11d121d 0x155c00045558aaa 0x15462a880008aaf))))) (q (q (q (q (w 0x52000c5530001 0x15ac03140158aca 0x154e2c1816280c7 0x58a2b2c58502c5) (w 0x16240b1456b8b0e 0x160e2e382f682c7 0x14da17bc5cb05ed 0x199429b45858cd2)) (q (w 0x5632c80148a6f 0x15c2031c65900c5 0x18142ba45718c9a 0x15a62e185688aeb) (w 0x15422c3c6510ba1 0x194c2b245518ca6 0x160e32985828acb 0x22c4c6450b91))) (q (q (w 0x189c2b540018c4e 0xbde31382f68ad7 0x17322aac5fb0aa9 0x16e42ab45c38bf6) (w 0x16e620b89388aaf 0x24622e3c1151209 0xe6c2e145c98242 0x3d419745cb8746)) (q (w 0x209c2ec83cf0722 0x248c331853710ba 0x10ee304843a8b9b 0x17522e8c30f1285) (w 0x119c25845fb90ba 0x123c0de81650c0b 0xc2440e460991a2 0x191644a87ca8c4f)))) (q (q (q (w 0x193622984551039 0x16ea328c0d10541 0x1f8424f46538f9a 0x1404416838c8cb3) (w 0x19a643280fa8ccb 0x7042464905865e 0x1ec2ab49198a5e 0x171249cc0fd00fe)) (q (w 0xbca2e2c2ff05f2 0x194c17149438592 0xd24334832a8ca7 0x2cc47c4669804e) (w 0x252e15d85309293 0x196249fc25d127d 0x2ac1ea465988f6 0x1f9c2bf80f8929b))) (q (q (w 0x254615182f2929f 0x254e25e887f0bad 0x8e01183010659 0xb7a4aac36f1205) (w 0x1e433249578b82 0xf242fb86128ccb 0x184e18782fd088a 0x24ca4acc479095d)) (q (w 0x11b428d493383b2 0x11b642083c9097a 0x19924adc077129d 0x4743e3466584d6) (w 0xcda4aec3a500ee 0x7c19c495f803e 0x258e19d843492c3 0x43a402c1471009)))))) (q (q (q (q (q (w 0x120440e496580de 0x76425044818906 0x120e12e84fb05ea 0xbd417881bb0409) (w 0x191c241850492cf 0x120e32384fd0c52 0x25a60fd82b705e5 0x14aa3f0c7e10935)) (q (w 0xfac1e549199232 0x81c150496b8166 0x24741e4496d8156 0x25be13d8910923b) (w 0xbd40dd818f0409 0x25c6036827b05e2 0x1972480c30f1201 0x60c22d465d868a))) (q (q (w 0x174e2ab85d288b7 0xbca4b9c47b0a35 0x1419749758406 0x14024bbc2ff071e) (w 0xdc222dc4fd08b6 0x25e625f84bd00c2 0x126c250831f0909 0x200c211448588a2)) (q (w 0x132c4b9497b8a3e 0xb8e2dd82e292e7 0x21da4bec2fd0715 0x6cc0d1497f80ee) (w 0x11dc0ce84909303 0xbc407280a89307 0x261e10182f4930b 0x1482421c8430fcd)))) (q (q (q (w 0x7c08648039006 0x262e14482f49313 0x3f24c6c1b50a61 0xb7a025c04b012e) (w 0xafc2974097854e 0x21fc25e498f89b2 0x90426e49918cc6 0x264e168853089bb)) (q (w 0x25f21b4c36912a9 0x25f6333895586d6 0x147a4cac33b095d 0x11e429645bd8b7a) (w 0x266603a80f8932f 0xbba4cdc48b0a59 0x8a4269499d856e 0x14b2114c4bd0986))) (q (q (w 0x2bc49c499f8912 0x180c24f49a181f6 0x2696265851e9347 0x932325c64b0845) (w 0x20407e44b98972 0x26a60a982f0934f 0x86a4d5c27d05e1 0x904178421b846a)) (q (w 0xbca120c4df0fe2 0x11e423b44df827e 0x26b610384c28fe3 0x18f241fc83f084d) (w 0x6140bc463d8bda 0x235430184a0935f 0xdac1c649b186a2 0x26d61b5838a9367))))) (q (q (q (q (w 0x1f1e03b836b0f8d 0x26de1e4885f0721 0x14b24dcc075120d 0x158414a49bb89ae) (w 0x200e4018422937b 0x23524dfc1b30409 0x25ea4d1c3511346 0xf524bdc3f1025e)) (q (w 0x1344b349c18196 0x270e053810f031e 0x8b24e2c0b90795 0x6040d6831d06f2) (w 0x1c4a06ec0dd01b6 0x116424041ad84e2 0x8bc28f422d88ae 0xf6a138c2ad05be))) (q (q (w 0x74c4d742ad819a 0xc76161853083a7 0x164a1bcc2350a5d 0x504086445780ee) (w 0x2702240c0c708b3 0xa1417a459387f6 0xbc24e3c1ff135f 0x250a4e4c2c504fe)) (q (w 0xb14178494383f2 0x273601e81d69397 0x6a4e7c14905e9 0x39e07380e9037e) (w 0x2746059841301f5 0xcd24e9c12f0d5d 0x16ac46449d58082 0x12f22d5c2ab10f6)))) (q (q (q (w 0x8e410f46398c72 0x5940f6887293af 0x2766310847083db 0x6924edc7e31199) (w 0x22b40be89dd82ca 0x22c42d0825093bf 0x100429745a182e2 0x27860f186729163)) (q (w 0xf4a4f1c839038d 0x228c26043d387ba 0x83e0f1820e93cb 0x26724f3c2110495) (w 0x149c26e499d83f6 0x14b40de848c89bb 0x225644a851c8a4f 0x11c24f4c1710f0d))) (q (q (w 0x11ec28e49eb8872 0x27be207874893db 0x6600b8019113d 0x19ba4f8c439097d) (w 0x19e24f9c029006e 0x27ce4f986d5004a 0x21da4fac3490941 0x27a438449f7806e)) (q (w 0x1b44092867493d3 0x31c08549f98e6e 0x1b5405886b893f7 0x2c436249fd8e36) (w 0x241a4ffc7270dc2 0x151c4784a018102 0x11e41ee894a91e3 0x28160da82f29407)))))))) (q (q (q (q (q (q (q (w 0x14b2503c19902d5 0x225427f4a0989b6 0x192e32585009417 0x7b2399c39f0e65) (w 0xd443b041ed8916 0xf943654a0d868e 0x51c0874a0f87c6 0x284e1a487509423)) (q (w 0x12b250ac4f30e01 0x61c0be4a17890e 0x286e18783289433 0xa8250ec0390ced) (w 0x1d2250fc893043e 0x1e12510c85507b6 0x283e50786bd07e2 0x1e7a429c8530ec5))) (q (q (w 0x132c3434a238996 0x100c2194a258d16 0x28a626a852c944f 0x634515c1b302d5) (w 0x28be1798893145b 0xbc22f4c5e91365 0xc341b24a31856a 0x67c246430d8622)) (q (w 0x28d611e8a338a5a 0x1d3a51bc2b502d5 0x7441794a399306 0x28f60cf874e9477) (w 0xbd2317ca0f0c5d 0x12342964a0f850e 0xf741cb8432947f 0xad451a82f09483)))) (q (q (q (w 0xec409a89a2946b 0x8ac18c86269487 0x146c24d81ab0302 0x8ae29d849d0a3a) (w 0x1272313c3450849 0xaec1774a4588a2 0x292622f84ac948f 0xc3c3f3880f0655)) (q (w 0xafc2964a4b8822 0xe040bf4a4d89b2 0xe061438a4682ff 0x11c2527c4870a59) (w 0xc3c1e64a518c3a 0x111631c844494a7 0x18e629d847b0fc1 0x72a3f0c19308d1))) (q (q (w 0xe9433248119022 0x1e442a187ae8ccb 0xdac4db486990d2 0x1cac1d28694936f) (w 0x1be41d286ec94ab 0x1ba434884e709e6 0x1a641d287548d23 0x1a4c279869c8dd3)) (q (w 0x1c4c1d286928ddb 0xfc01c836094af 0xe7c1d286a086c3 0x1aac1d0878e94b3) (w 0xec434e4a5b94b2 0x9e417a4a5d8ed6 0x1dd2530c1ef14bf 0x1d62531ca5b14ba))))) (q (q (q (q (w 0x1b4a532c69b0742 0xb2c1774a67829a 0x1ccc3a04a6983d2 0x2a2399c4e709e6) (w 0xd6c4f94a6b801a 0x18f42614a6d86aa 0x75a31ec36b1366 0x2202537c1910316)) (q (w 0x4544cc4a7188c6 0x29ce14489369333 0x5aa53ac1cf05dd 0x23943a24217842e) (w 0xf741ea862e94ef 0x29e646f853687ab 0x1b6a53dc2b905e1 0x1fbe3f7866f0272))) (q (q (w 0x27423eec7dd0f95 0x1a40544a7d8fd2 0x173c015855694ff 0x129e0de84a69503) (w 0x27e2083c1070c6d 0x53c4e447ef8fde 0x271e0ac89c69393 0x1b4a4fcca5914b9)) (q (w 0x14ec4664a598076 0x269629c89a4919b 0x26ca464c53b1191 0x104447d49b3881e) (w 0x174620885d091f7 0x25124b5c41312d5 0x104c3f649458832 0x255620889548fdb)))) (q (q (q (w 0x269a4a4c1151291 0x151c31349a7882e 0x25f6208897c8c4f 0x28d22d5c53b0b55) (w 0x5945384a3582d2 0x1f762a087dc94bb 0x24f247ec53911f9 0x10544bb493d8a76)) (q (w 0x19762a3865c92ef 0x2572334c4190cd1 0x14fc2de495d882e 0x268e2a389a28b7b) (w 0x25ea138c53f04e1 0x104c3e3497b8a7a 0x115e20b84568f8f 0x290a41fc543107d))) (q (q (w 0x105c49c4a438a86 0x184e20a86129273 0x120a2e6c4190b99 0x103c4da44838a82) (w 0x189e2058626936b 0x19724b9c54112e5 0x1044480440b8816 0x240620789b68cbb)) (q (w 0x12124dbc53b13b5 0x6e424644858a82 0x29c615785bc93b7 0x111a541c3eb1349) (w 0x21f41774a858872 0x9dc16382ee950f 0xd1c3454a8982d6 0xd1c35c4a8b8ece)))))) (q (q (q (q (q (w 0x6e40d24a8d8cda 0x2a4613b82ee951f 0x9dc0b54a9382d6 0x12ba54bc279152b) (w 0xbf42244a8f951e 0x1d9c17e879a8893 0x17fc42088c89533 0x2a76165816a9537)) (q (w 0x2a5a54fc40507a1 0x19ba550c2f3036a 0xd141a486db02be 0x258e1ee89629547) (w 0x2a963cd84510f5d 0x2a9e1ee83d10c5d 0x2aa616282c902d5 0x19f2555c3bf086d))) (q (q (w 0x132c4bd4aad87ca 0x2abe043810a92f7 0x14b2490c13f1241 0x4fc4e542e585ca) (w 0x19fc1a4875c9563 0x2ad615589a49567 0x2ade3cb84510f55 0x1e343bc89b30ed5)) (q (w 0x2aee18783ce9573 0x2af63b984cb0eed 0x11d255fc8a90ea5 0xa6412d4ac1861e) (w 0x2b1602181d69587 0x20664b588190a3d 0x2b1e1ac835502c1 0x68a564c2b7146d)))) (q (q (q (w 0xfdc4a54acb82d2 0x231e10088c6959b 0xf42567c48b0a61 0x136c4cd4ad187ba) (w 0x2b4e0af82f09337 0x1d5256ac4cb0ea5 0x132c3d24abf957e 0xad453a4ad78f52)) (q (w 0x16de2b585b694eb 0xbba56cc8a10dc5 0x1c1256dc28703de 0x2b42ab4add94ae) (w 0x18ac4664adf815e 0x180c466462b9192 0x23361d289b28c07 0x8f4570c4db147d))) (q (q (w 0x2b840de8a0895c7 0x2b9e0f1866e95cb 0x2ba629c86571349 0x2612575c2fd0da9) (w 0x57417a8433031e 0x2bbe0ae82f495db 0x10ac2884af1850a 0x1e43e74af389ba)) (q (w 0x9323e7c26b074a 0xafc1504af58422 0x1f9c407832e95ef 0x1d7c0b8870295f3) (w 0x2bf610082ee95f7 0x69a57fc48b02d5 0x1eec0e541a78b6a 0x10e417e80290896))))) (q (q (q (q (w 0x1d4c3a381710e8a 0x1384272874d0662 0x1d3c27384e30e02 0x1bac0ec8487094e) (w 0x1af23ddc6770a5a 0x3ec3f68b018162 0x80c42b87ba9607 0x13640b547bb85de)) (q (w 0xbbc0fd8afd0f76 0x2a761638a9c8f77 0x84431e4afd8f76 0x1d343a484390102) (w 0x1c643a387010ea6 0x139c1cb83d10e9e 0x14a4271851109ca 0xaec36984ad0a4a))) (q (q (w 0x138410087bb142e 0x18f631b8afd08c6 0x149428884e50779 0x283c31e8145095a) (w 0x2bf410087bb08c6 0x18f60618b00877b 0x12c4292842f0a21 0x118c50783bd095a)) (q (w 0xef63dd8afd0402 0xef4143828115fd 0x10bc17284ac885f 0xb961de850f0a16) (w 0xa041dec28702d5 0x149615d852c885f 0x1eee04080750d39 0x1d2250bc5431085)))) (q (q (q (w 0x2bf635b874b07ca 0x2bfe35b812f0ced 0x2c06097812b0cd5 0x1aba582c5430fad) (w 0x1aca583c0b90186 0x20840e64b098166 0x1dc38e4b0b8afa 0x1c12586c6950d9e)) (q (w 0x1eee3dd869300ee 0x1faa587c2c705e1 0x1b3c03a802502e2 0x2c4634a86730e46) (w 0x27ca470c8e10529 0x2c4e00f8a6d066a 0x161258ac8df0af9 0x5c43cc49e393c6))) (q (q (w 0x10644824b178e26 0x2c6629d8536920b 0x266258dc081049d 0x5241794b1d8162) (w 0x2c862f68ab8963f 0x194a027c04f0019 0x7cc179465384ce 0xfac29f88189647)) (q (w 0xbf41964819855e 0x2c9e01280fa964b 0x5340864b298186 0x2cb601286d69657) (w 0x98613482610ab1 0x145e27f85170939 0x1532597c0390219 0x2c435d40bf817e))))))) (q (q (q (q (q (q (w 0x11ec4ec8b189663 0x2cd61ad84ae9667 0x22324dec9bd0b09 0x205407f4b37836a) (w 0x34c5954b39852a 0xd441f888429677 0x2cf629d86370ed6 0x215a59fc23302d5)) (q (w 0x28211ac2350466 0x2d0611d823f001a 0x251447dc5f311f5 0xdd61ba84d29687) (w 0x1f4a084c06f0211 0x127a5a2c63714c6 0xd8c19a4b4786a2 0x24de13f89369693))) (q (q (w 0x26ba5a5c23d0a5d 0x1fa44a249af828a 0x112c183845c969b 0x2ec05f4307888e) (w 0x5ac14082f08177 0xa041438a2a817f 0x130a223c2f305e2 0x15521bac4bf06ea)) (q (w 0x12ba015c0310056 0xd6c21a445d890e 0x1eec36b4b4f8296 0x2d4e1aa84b096a3) (w 0x14b2599c4391665 0x43a5aac23d0476 0x2d5e41c81c9003e 0x10e4491861d08e9)))) (q (q (q (w 0x156430c830696b3 0x2ba452087dc96b7 0x2d7e0438a1096bb 0x1b2a5a0c1671681) (w 0x7225b0c6c70996 0x14025b1c1df0052 0x146632382df0a32 0x2d9638089a70da5)) (q (w 0x1baa585cb0b01f9 0x7c0b681c503ae 0x2c544d341c583b2 0x20441785b896cf) (w 0xace2db82b296d3 0x1ae22dbc02516cd 0xbf445a4b6b855e 0x7040dd8a48916b))) (q (q (w 0x2dbe1cf87d496db 0x283433c83450d09 0x2dc643a816a941b 0x23da5b9c36b12d5) (w 0xd4442148f78166 0xd441cf87a696eb 0x1e2a5bbc4250846 0x6b43494b798a76)) (q (w 0x232c34b41ad84ca 0x1e4347426584ca 0x3f2465c37d0f76 0x2df603b8b7b806e) (w 0x2dfe0f8817503ad 0x173a5c0c4010a61 0x6740b54b8395be 0x1d2c2a5872e970b))))) (q (q (q (q (w 0x20d60b88834970f 0xdcc18a80311501 0xf2c1e689d106de 0x1f5442e83090b02) (w 0xf9449188430b0a 0x9434440318166 0x1a14243868286df 0x23de1f288f69503)) (q (w 0x253c2f683c30719 0x2b3a5c4c7e70faa 0x26842e74acf8582 0x2e3624381a29717) (w 0x1dfa5c7c1b91411 0x27425c8c6c50166 0xfb42e748fb91f6 0x30c4a743ef87de))) (q (q (w 0x5c44088b249727 0x2ce60588b389023 0x26f25cac4870e9d 0x2043834b978162) (w 0x6e40b54b998ed2 0x2e7658a80fa9737 0x28225cfc1b90039 0x8e40b54ba19736)) (q (w 0x2e960b281a29747 0x3a21ecc40507b1 0x732167c069059e 0x8b425048339066) (w 0x226644c8250974f 0xd4e2c485df06a5 0xcca2c4c2110525 0x4e4336433386b2)))) (q (q (q (w 0xda41e545df8262 0x5c42244ba9879a 0x21c5ab85848893 0x12b40e0888096af) (w 0x2eb61cb80a29757 0x12b25d7c47b1279 0x3bc1e54bb18382 0xf3a077c36b1366)) (q (w 0x2a12060c0c10626 0x8040b5431382e2 0x2ed615d8ae11767 0x266a5dbc1bd0345) (w 0x10e45604bb98596 0x2ef615b816a9777 0x1b4a5dfc4db0a5d 0x2c407d4bc1806e))) (q (q (w 0xa1413f8a2a9787 0x53c17982f1178b 0xbd25e4c2b9178f 0xb943d04847908e) (w 0x1d5a5e5c7a30f3a 0x2cc3344bcd8a7a 0x7ec0b54669861e 0x2f461cf87d2979f)) (q (w 0x1af401b811b1605 0x2f4e38f875b0db2 0x1d125eac5430ea9 0x4943364bc19782) (w 0x2b9c3704bd78236 0x1b94058887a95cf 0x21ee39587af0d92 0x1ea25e9c9d117a5)))))) (q (q (q (q (q (w 0xbca5ecc5470a7a 0x5a41024847908e 0x5644c34bdb82ce 0x2f5c4e9866e930f) (w 0x2f5e4e4816a93a7 0x5aa4f0c9e10e4d 0x2ef41784bdd9596 0x1d840f18678977b)) (q (w 0x2f7e42482048cf3 0x245a3f4c7e91605 0x2f4c3594be18236 0x7e40b54bd39606) (w 0x236e23c88da97c7 0x1b02598cb310e39 0xd443eb4be593d6 0x1dc459e867a97cf))) (q (q (w 0x21da59ec6bb0eee 0x7ec1774be9804a 0x49c090869697d7 0x49c09b868e97db) (w 0xe8403b8b8897df 0x2fc65f4867a9713 0xbc40fc81ff1529 0x2e243a44bf385e6)) (q (w 0x2fde058894e97eb 0x12a5fcc27902d5 0xa52025c5810ad2 0x6cc58f45698162) (w 0x1a3409a866c97f7 0x4ac35b41359602 0x2fea5fec6991603 0x27f447c4bff8596)))) (q (q (q (w 0xfc436449fd8d36 0x300e01280fc9803 0x30163d483f10d89 0x300a600cc010f5d) (w 0x943354c0380ee 0x1b5a603c0fb11f2 0xf62593c67b164e 0x2b1c25743d9819e)) (q (w 0x1ddc4a486ca9813 0x298c3ea4c0b8d5a 0x9e44044c0d8c5e 0x303e31787d49013) (w 0x147a608cab102d5 0x147e3bb8775157a 0x54c609c1f905d9 0x1dc4a6894e982b))) (q (q (w 0x30664af8876982f 0x306260dc33b0661 0xcec60c4c1d80ee 0x54c4ba4c198fae) (w 0x26a616689a8983f 0x4843ea83dd182d 0x943e34c178742 0x2ee60b48bb89843)) (q (w 0x2fd60908c1717e9 0x26da60bc3450fad 0x26de012835103c6 0x250a60ac2c91829) (w 0x2af43ee494382a6 0x298c611c7710eda 0x23f43d24c258eea 0xfc45524c278f52))))) (q (q (q (q (w 0x1f143e9850516c2 0x1f2c3604c298cc6 0x30a46134c2b96c2 0x1e9a614c4231802) (w 0x1eac3cc87a11666 0x11ec4f54b338f5e 0x1a0c34286870d16 0x1a1451287ca985b)) (q (w 0x108a3ecc6890fb2 0x1e7c36383f11536 0x54c1764a9b8f5a 0x80410b4c2f8572) (w 0x2faa618c2ef0542 0x15a43644beb8596 0x1f3444745698e56 0x267e165899e911f))) (q (q (w 0x1d62619c451111d 0x267a61ac771182e 0x305c3a8499f89b6 0x2fd445e4c378e8a) (w 0x30e6230888097eb 0x1b4a61dc1650402 0x30f634c8bf597ea 0x812092c1250ced)) (q (w 0x2cc45934c3f837a 0x310e2f689b29883 0x26fa5e9c9f317a5 0x2a9c3ea4c458386) (w 0x2e9e5d3849e954f 0x21ea623c11b0d6d 0x2dd43444197832e 0x5aa43dc7a71802)))) (q (q (q (w 0x78c2504b7583fe 0x2eca624c45106a2 0x16d2625c2f50592 0x945e14c4d8386) (w 0xe7c39586890d92 0x6825e1c9d31882 0x70c4888c4f8592 0xbd40fc81a098a3)) (q (w 0x1e4c4db868098a7 0x29124dbc7950f36 0x1a2c341868508f6 0x288e23d8a2298ab) (w 0x1e5c3c984cb13d9 0x193262bc7950f36 0x89418b847f06ce 0x11c44c884bf09fa))) (q (q (w 0x10e426588fd16b2 0x1bb453186a90d56 0x191c35686a50d46 0x248c451861d0f9a) (w 0x26dc3d98c54862f 0x18a455482011666 0x7642c288390f9a 0x1bb44e3816a8ddb)) (q (w 0x272448882f50592 0xf6431746ed829e 0x15fc4e98bc30faa 0x2fd418b86ed0fce) (w 0x13cc27682470836 0xf6662684e709e2 0x30ac1f88b970e59 0x1f3432387d50ea2))))))))) (q (q (q (q (q (q (q (q (w 0x30ac36249b78546 0x1f3432389b70236 0x147c1f88776936f 0x26dc4e9c39f0d76) (w 0x5644c382f10546 0xc5c376819707b2 0x13b427387cd0caa 0x91c2788c4d09e6)) (q (w 0x65e3698bf50836 0x65c18bc27b0d31 0x25bc34c419797ea 0x65e5fa8197059a) (w 0x1a221ecc0f50399 0x3ec178802502b2 0x1b242b480b10546 0x15fc2b084e70e56))) (q (q (w 0x9ec0cb87e70b0a 0x253407d4569987a 0x25be4f98bd30ddb 0x1bb64af86ed1605) (w 0xfb4012834f1715 0x25bc37686b30ce6 0xc6618c833b07ba 0x2bf438c894d1379)) (q (w 0xc640ac82f10546 0xe7c3ea87d707ba 0x1f9c2bf84f30e8e 0x9ec0cb841b0ad2) (w 0x1b4c0cb8c47187a 0xc6660287d4832f 0x1d521a7c47b0cc1 0xfc44b943ed89ce)))) (q (q (q (w 0x1d443a986b70e9e 0xe7c60c45698eae 0x1bb643b8bf113e6 0x22da4a6c41b154d) (w 0x1aec55e87770fe2 0x1f3432a894d073e 0x13b44a6c927116f 0x9ec0cb84f307da)) (q (w 0x70c4ce8bdd187a 0x25be0cb8c3d04f6 0x1f5c3ec83511809 0x25ce3e686470faa) (w 0x106c4b9839f1679 0x5645de49b789ee 0x249c4a68acb136e 0x13b40cb8c3d04f6))) (q (q (w 0x13c44b784f307da 0xf543ea494d8386 0x96c14d89d30836 0x195403788810316) (w 0x249c3e686ed116e 0xfb427b84ed032e 0xa8c4e3816509e6 0x9ec4a6820105de)) (q (w 0x25344e389b7187a 0x65c49384ed09e6 0x13c461e827b07da 0xf5615b8c128537) (w 0x46c35b827b124d 0xa6e0cb8c3d0536 0x26740b587ff1595 0x291c0e18bdf0ddb))))) (q (q (q (q (w 0x1e9a440c1970536 0x1f8a45bc689168e 0x76434488b7004a 0xe7c3b847e3948e) (w 0x201c3148427093e 0x27cc0e485950b1a 0xd4433b48b7941a 0x941cf867a929b)) (q (w 0x20e440381c9084e 0x18ce24f86350c66 0x1d44319833b13a9 0x282423c87e3116e) (w 0x80427684f309ce 0x7640e1888102ce 0xaec1788113148e 0x1a62319c1970536))) (q (q (w 0x2fd4178863302b2 0xc5c14d81970576 0x1bb20cbc6d317ea 0x303214dca470402) (w 0x312c17843178836 0x2a32319c13f1562 0x1f543eb8a8b07e2 0x106c44383168c6b)) (q (w 0x13cc2738633026a 0xe843b84317832e 0xd4436246338d4e 0x1f5c49286ed8cda) (w 0x1a2c5f387a88fc7 0xe8435d47e38fc6 0x313c17848818d1a 0x221e0cb81c3027e)))) (q (q (q (w 0x15741d88c490cd5 0x14dc43d87bf0f86 0x106c27884e712e6 0x221c09a84ed062e) (w 0xbd45588b74862f 0x314a3dfc149182a 0x65c18b81490386 0x88448a825a862f)) (q (w 0x21c27889c905ea 0x2d0440d47c3828a 0x13b43e182f105ea 0x34a3e1c087028a) (w 0x42c3e187bf153e 0x70c18b8145010e 0xbca18bc1970836 0x5ac3dfc1fb1762))) (q (q (w 0x3e00780568f87 0x1d343aa8c330ea1 0x1d5447e87569037 0xb243dc487b8ea6) (w 0x13cc531887a8f73 0x9f413d825d0836 0x1a6218bc4ed062e 0x21c34c48878112)) (q (w 0x232e12388ca916f 0x286a48ac4151649 0x10345f0496f8822 0x30620980c0881b) (w 0x267a4e9c2e51771 0xa14576499f82d2 0x286e2a08a4493ab 0x28024cdc1691335)))))) (q (q (q (q (q (w 0x10545be4a01882e 0x20ae20b882a882b 0x1f22334c1170cd1 0x151c4d847c98a86) (w 0x282e29c8a0a9363 0x27da47bc40711ed 0x10245bb49f78832 0x17a620385e88813)) (q (w 0x2d32522c41115f1 0x105c4d04a8b8832 0x12e08e804a882f 0x2e9a077c40f01dd) (w 0x101c018440f8a72 0x101e2088a528063 0x29d24d0c4131651 0x15143294a5384ee))) (q (q (w 0x196629d86588ca7 0x2ea247bc11b11ed 0x46c01844118822 0x46e51b82f08063) (w 0x19dc3aa897b0ead 0xa8c4bdc7530d6e 0x4fc12b82a114eb 0x13b42738a630292)) (q (w 0x65c08081450836 0x26746184257862e 0x298c09f814914ea 0x106c18b84ed09ce) (w 0x96a546c197028a 0xbbc100829f02f6 0x2a340e1825709e2 0x52409f8a75062e)))) (q (q (q (w 0x106c27684e714c6 0xa820bdc197028a 0x5ec173831704aa 0x5ec0668c0e82f7) (w 0x139c531813f0226 0x65c0a2841b062e 0xad45d9417b89e6 0x2a5c4b482f105ea)) (q (w 0x5ee18b817b12d2 0x1d843af88530f95 0x95e1a887d884ab 0x5ec4c181c30a9d) (w 0x44c3f1454f862e 0x5145318149027e 0x106c0cb817b04fa 0x2b5c46b454f8a9e))) (q (q (w 0x1f6635387a70ee2 0x1f8e0858b01116d 0x214e3aa8b6f0e8d 0x13c43e287cb0e99) (w 0x132c1b583cb0bea 0x1d1c3ab8753073e 0x2ac42a87550ea2 0x106c31788530fc6)) (q (w 0x65c53d82ad09ce 0x13b42a7817b062e 0x18bc5fe885282f7 0x5ec13d827d0836) (w 0x17d60cb8317055a 0x31c4a082530215 0x153c18b81970bea 0x1d420bdc4f302f6))))) (q (q (q (q (w 0x1a6433b87551486 0x2edc504425388f2 0x19b218bc2bb1596 0x28222a7c67d07ca) (w 0x1ffc0ec8bdb04a6 0x52415d81c3062e 0x5ec5238197028a 0xd44556425389ce)) (q (w 0x1f543eb87e50dda 0x9dc13e8ba08beb 0x5ec15d825304f2 0x9e413b8b8484a7) (w 0xbcc4d5831704fb 0x70c15d825305e2 0x2f94361425382f6 0x27ac3be43178d8e))) (q (q (w 0xc5c1f2877b0f02 0x1f54491861d062f 0x13c420d8b8108f2 0x4fc08983db0fc7) (w 0x106c0cb814514c6 0xf745df485382f6 0x1ffc5ed88b78faa 0x5ec0e182ef10a6)) (q (w 0x51453181490226 0x26c2429c41b032e 0xf4c3ea494188a2 0x11e418b43d38bea) (w 0x1f5c30e833b095e 0x106c53187d51246 0xba41ed831789e2 0x514531885307a6)))) (q (q (q (w 0x65c09f81490836 0x10e43a648538226 0x5ec3ff83d29357 0x26c64cd816a87a7) (w 0x214c13b82e7116d 0x4fc089817b07a6 0x65c0a28a630292 0x2b443ea43d38836)) (q (w 0x44c2fac5f510a7 0x5145318149027e 0xf4245bc1970836 0x96c0c5890b0a52) (w 0x80418b82ef0442 0x51409f811302ce 0x1ffc0cb83d30202 0x62e129817b116e))) (q (q (w 0x44c0b582c70fc5 0x106c0a28a63027e 0x22dc5f587ff032e 0x44c429818b02f6) (w 0x65c20d814514c6 0x9dc17389b08317 0x5ec45b818b04f2 0x24840ff85f48317)) (q (w 0x5ec0c582f5032e 0x43405589bc862f 0x259c61b87190076 0x70c1298197062e) (w 0xc5e0c582f10546 0xe5c53180871385 0x2d5c5fe43d385ea 0xbd40ec83d3062e))))))) (q (q (q (q (q (q (w 0x5ec0cb841b1242 0x1d4218bc1c30316 0x136c29943d3929a 0x1f8e1e987d68a53) (w 0x11c405584b7052d 0x125408685610c3a 0xec2c289230fae 0x1d3c61b8bd1111e)) (q (w 0x1d4438c87550ea6 0x106c53187e30e8e 0xf741e984208077 0x30fc3e685fd0a52) (w 0x4d609a82cd05e6 0xec09a8bff02d5 0x9e413b827b14c6 0x106c0e1831704ba))) (q (q (w 0x62c129817b032e 0xec4cf81a08077 0xee0bd81c304a6 0x20e405589890391) (w 0x76438c8585137a 0x4d617882f50546 0x9e413b886f02d5 0x65c0c5803b026a)) (q (w 0xee273825302f6 0x4d61638bdb1521 0x297a01dc4ed0075 0x9dc587417b83fe) (w 0x65e12e881a8317 0x686437880902d5 0xea129c17b02d5 0x11ec3c4403b89e6)))) (q (q (q (w 0x13f4116851c862f 0x9b43e2884107e6 0x23f4331892315d2 0x1d2a116c4cb0556) (w 0x12560a683d38076 0x11b642e88a308d9 0x26d427e843f0979 0x196c2f2865f0f8a)) (q (w 0x291a25bc36b0caa 0x83432644bd84f2 0x12fc23e847f06ce 0x132c21c84711322) (w 0x198c43f85370c42 0x1a843fd86be841b 0x8521b3c0770162 0x25fc35642b18562))) (q (q (w 0x228451284cb004a 0x1a1460186e088e3 0x944bf447d8d4e 0x1936336868d0a53) (w 0x1a8a32dc4f10db9 0x1aa232fc6810a52 0x1f8e37186870a52 0x1a2435585290ee9)) (q (w 0x197c32d45298dca 0x160427e847d08a2 0x1f342c284710c8e 0x13c461187e30a52) (w 0x78c53c465b8a52 0x1a3c353866b004a 0x2e0c59347e3874a 0x12c2c08073069a))))) (q (q (q (q (w 0x940f1858517e2 0x19ec3b883ab0766 0x1f8c34e86bb0dae 0x21da025c5290cb6) (w 0x166c000802b00fe 0x12fc11282150b32 0xe3a000c66310fe 0x421f844107b2)) (q (w 0x2bc05884f10cbe 0x1b4c3268c07015a 0x160441387d309fa 0x198c23886471042) (w 0x91c3e685370b0a 0x27dc47387628003 0x437186a900ee 0xa8c57440018096))) (q (q (w 0x173c52a83f50542 0x105c10380ab0162 0x15fc43f84c1180e 0x21dc3f386630706) (w 0x9426583a30736 0x1aa435683a50cd6 0x41d2868d0d1e 0x76c057889e8003)) (q (w 0x15fc00c8049164e 0x1cc03880950ace 0x21dc3f3826d04e6 0x1b5c33d802511fa) (w 0x1304158851e8057 0x173c2cd837107ea 0x2c456f85550bc6 0xecc59389d1015e)))) (q (q (q (w 0x15fc32a887f0756 0x198c015807300e2 0x9443b87e70f9a 0x1aec36b87730cf6) (w 0x434e8777157a 0x5742948001848e 0x44c1e9815702be 0x1b72015c4ed092a)) (q (w 0xe94335404995d6 0xe9435640958d12 0x26cc47686d8815b 0x76e13e829a815f) (w 0x12f210ac4950da5 0x28245cd81b9176a 0x70c56582258576 0x2fa4339426d8056))) (q (q (w 0x193413ec0b1161a 0x1f9c2bf8c41180e 0x57c0ae826d0537 0x125408983d302ae) (w 0xd9c07d426d842a 0x1f9c2bf811310ee 0x72450d836e8563 0x2e6c13c8a4703b2)) (q (w 0x15fc41c862908fa 0x1f9c2c287cd0cbe 0xd9e23c81c3026a 0x28221b7c4db11e5) (w 0xaec0e1813506ce 0x1da40128a7c86cf 0xdbc1b386bb0cf6 0xaec27881db026a)))))) (q (q (q (q (q (w 0x85424a81130386 0x57c0ab802b04da 0x301a015c3d302ba 0x1f9c326857f04fa) (w 0x574015829a826b 0x44c1e9815702be 0xae2768215092a 0xaa0edc077122d)) (q (w 0x186c4f5402b89ce 0x85623d8a1b0c52 0x1df2136c2771461 0x85442086c31506) (w 0x9f626587cb0c92 0x1dfc1f584b71349 0x9f6265827d0d8a 0xcec1a483310ebd))) (q (q (w 0x1e4c3bd83eb0c56 0x9f434086c10f2a 0x1a9c10a86a484fb 0x1d5413e83a50d46) (w 0x7643a982a31306 0xbd415c8757055a 0x23f213ec02b05e2 0xd9e34c8755074a)) (q (w 0xd9a1b7c9bf05e5 0x1d5c3a9827d04ba 0x70c4b884f10e8e 0x10ca13ec02b07a6) (w 0x199c4664367877e 0xdc657486ad0f0a 0x1eb43d288df1631 0x1dc410a876e87b3)))) (q (q (q (w 0xdc210ac7770eda 0x7c1ec821507f2 0xd9c1ee80e3021a 0x11dc12d8b3300de) (w 0x61424882d30442 0xa8c0ec81bb17b6 0x25c417882f512ce 0x70c13e802b07a6)) (q (w 0x2ba452088fc842b 0x26fc59b82f28443 0x2aa41b7437184f2 0x70c13e802b06e2) (w 0x1c7210ac21504f2 0x1ba443d427d94aa 0x8521b7c74704ba 0xfac574421589e2))) (q (q (w 0x1dd43b48aa90d76 0x46a1b8c2a30eee 0xadc5fd43d587aa 0x5ec54a83d487b3) (w 0xf5610a83d90056 0x1b4508804d05e9 0x1b2a026c08704f6 0x304435b43d98172)) (q (w 0x1d5c38c86e9045a 0x1d1c34c87550ea2 0xbc417a81bb0ea6 0x85402683d502f6) (w 0x1341b7802b07a6 0x8561e9802b042a 0x46a1b7c3eb0d6d 0x134006411b952a))))) (q (q (q (q (w 0x2f3a026c80900da 0xf5617882f304ee 0xf741b343f59012 0x110622784ac887f) (w 0x1d4a23ec3f906cd 0xf743ab875515d2 0x13417882a306ce 0xe94220850486cf)) (q (w 0x1d5411086ad0eee 0x7043a987cd0c8e 0x5ac0fd82f30546 0x1341b3825d04ee) (w 0xac1e982151012 0x1dc59087e6809b 0x1dac36d8a630d42 0x223c47e8aa4842b))) (q (q (w 0x1b9408e852886cf 0x1e12220c6890d56 0x311224ac6e71816 0xac17882f304f2) (w 0x12f603b88cc896f 0x9e41798be3096d 0x14a601582f104ee 0x1b6433e811d0d3d)) (q (w 0x1b8c4a486c68acf 0x19b22ccc6a90ee6 0x1abc346859b823a 0x159c2cc8ae907d6) (w 0x15fc24a84410096 0xad412984958fce 0x14a415182b70572 0xbc2294c04d0056)))) (q (q (q (w 0x18bc574456784f6 0x16663c7878d0f22 0x1b2c01280ef13a1 0x2694373868b0f0a) (w 0x3bc1b7874881df 0x21743f3857f072e 0x195433188271246 0x45c4e840ef8f9a)) (q (w 0x1b2c30dc0250bc7 0x18ae373868b0f0a 0x3bc3b483eb0d75 0x1f9c2bf862b15d2) (w 0x1e0430d86c681df 0x1b9230dc6e30d0e 0x1dd4364878316e6 0x2754315861b01de))) (q (q (w 0x248c42e827b12ce 0x70c2cc87e70afe 0x14a42b382a30572 0x94c01d804d0056) (w 0x14a42b382b5056e 0xcec20740ef8056 0xe6c154843704a7 0x23f4110839714aa)) (q (w 0x14a603b8946881f 0x159e356872d0f0a 0x166620786e70d16 0x1c743b4811d1341) (w 0x186e34e86d70cf6 0x1a1c39485290f01 0x1664294c6a90dc6 0x5ac0fc84410c36)))))))) (q (q (q (q (q (q (q (w 0x9e413b81d90fb2 0xac17882f304ba 0x18a401d821501de 0x1f9c2bf87cd0c8e) (w 0x83439341f9809a 0xe5c3e584fd0f3a 0x2ba426583dd0866 0x8342b386e6841b)) (q (w 0x13c423b8c57185a 0x18743e686550c8e 0xa8c3f3857f1246 0x125416484910a52) (w 0x85407784410c36 0x1f9c2bf802b0076 0x8360fc82a3009a 0x1a6210ac43f15d1))) (q (q (w 0x209c3698749097a 0x1d4c1b887550cc6 0xac0fc820d02f6 0x314416941f9809a) (w 0xbd40dd81c317b6 0x7e4015827b05e2 0xdbc57440ef81de 0x2f5c15187490eae)) (q (w 0x6ec077817b0eaa 0xac13d82f105ea 0x1a3a077c75303f2 0x45436541f99236) (w 0x7e410a820d8dce 0x12dc15182b90096 0xf4c026802b0882 0x5ec5648bf28097)))) (q (q (q (w 0x2702025c02b0096 0x12c3a9436f87f2 0x1d5c57487548097 0xbc415183d107ba) (w 0x12c3a9837184f6 0x94a025c0ef0056 0x1c7421b83ab0552 0x23f420783970d3a)) (q (w 0x11c446b42538442 0x1ddc34586ad023a 0x7643ec82530dce 0x18a417882f304ba) (w 0x94e22087cd0c8e 0x2f6c16983f907a1 0x3bc0e182f50376 0x13402583d304a6))) (q (q (w 0x83414d42a98056 0x88416486e70d5a 0xaa412e827717f2 0xf4c22082530546) (w 0x94e015804d0096 0x245a10ac2a30429 0x1dc16286cb041a 0x1ddc356872d02d6)) (q (w 0x15fc0dd82150dce 0x8340ed42158fce 0x1ddc356872d0d96 0x2fe411089430dce) (w 0x85441882f504ba 0x1f9c2bf8bf30546 0x5ec026804b07a6 0x245a106c02b04a6))))) (q (q (q (q (w 0x8343aa4215822a 0x85423e86c6841b 0x1dcc371872900ee 0xec106878d0d52) (w 0x1f9c2bf80ef0056 0x3ba025c04d0096 0x1d4c015804b06e2 0x45410180008097)) (q (w 0x1adc36987550d32 0x2a5417882f50572 0x12c3a5880912d2 0x3be01d802b009a) (w 0x166a106c04d0da5 0x13400081f9022a 0x20241068aa90003 0x110402582030056))) (q (q (w 0xfd401d874b0406 0x7e6015804d0096 0x4d2000c0010419 0x1aac3728689023a) (w 0x2aac1ad80010eea 0x20c417a8bf90f72 0xec3a580ef03f2 0x6025804d0056)) (q (w 0x2ea077c117122d 0x169c07f886305fe 0x29b438c87470e8a 0x10d413a833b06aa) (w 0x23f427e83dd0306 0x1b1a05dc4cb15d2 0x2ec394868701de 0x3405483970eae)))) (q (q (q (w 0x88c11f8b4100de 0x24416b824705a6 0x209c3e68647130e 0x15fc29b85d90cc6) (w 0xbd40dd8a370fce 0xec3a586d31012 0x413d82f10546 0x2aa4015804d0096)) (q (w 0x2024000827b05e2 0x139c3aa802b0096 0x1f7427d84a08003 0x206c3a8874d0676) (w 0x1d1c3aa8aab0dd2 0x1fe201dc7cd0c52 0x76401d404b808a 0xac1e982f509e2))) (q (q (w 0x13606783da8077 0x1adc01281170fd2 0x1b436987190cee 0xbd40bd818f0076) (w 0xbc415d83d3059a 0xbc454e802b0002 0x1ada01dc02b0002 0x267c572406d87fa)) (q (w 0xec13c82f302d6 0x2a74000802b0316 0x684000803b04f2 0x139c01580010316) (w 0xcec555400189da 0x27e43de888e8057 0x1dbc1d286a48077 0x1b0405c877a8123)))))) (q (q (q (q (q (w 0x2ee0f786ea8153 0x3be50d862d0f95 0x25ea09ac1050115 0x1d2c3a38755073e) (w 0x96c09a818382b2 0x21d40d282990572 0xa8c0b286eb02ea 0x9e400080bb05de)) (q (w 0x63e44a87ca826b 0x1bc434884cb08f6 0x1bd437c86f30df6 0x22c12d41a18dee) (w 0x7e60ba82990117 0x55c0a682d30342 0xbbc151813515e2 0x412384f10176))) (q (q (w 0x237413c816502ce 0x10241a886028177 0x1ebc3d387a10d12 0x22a09ac78f0eea) (w 0x3ba045c217039e 0x1e1c077c47b0996 0x1e443c6878b0f12 0x68408989b68343)) (q (w 0x307435341cf83b2 0x283412b87710dc2 0x1f343eb86470676 0x298c0d081cf027e) (w 0x6860f981d90226 0x24442ff88410ad1 0x1ea446a868a839f 0x108c21386ed07e2)))) (q (q (q (w 0x244417781f3039e 0xfc41a8893c839f 0x1aec33d847b08a2 0x1ddc3b8876f0eda) (w 0x7cc0e7839f157a 0x1bac3a5891105de 0x1bac17781130342 0x53c52d41a18002)) (q (w 0x4d423d8c011346 0x1ebc3d387a10d12 0x7cc0d0878f0eea 0x1bac08982ef03b2) (w 0x191c12b41358002 0x44c3e687d7184e 0x30a20d0ca6304ba 0x6840a987cd0bfa))) (q (q (w 0x9ec531825d0226 0x13c409a87550e96 0xe94353413591ba 0xbac04541a18ee2) (w 0xd9c55b408b83d2 0xe9435141cf911e 0x132c356420d8eda 0x13fc55e83a50d52)) (q (w 0x1f640e7820d08a2 0x22c177825d042b 0x1bac05d87cd0c8e 0x409a815d029a) (w 0xe94077408b8eaa 0x1cb439487270e46 0x3be39286950e3a 0x1ab4110c0b111f1))))) (q (q (q (q (w 0x1f7423d8abd0dce 0xaac62b42539436 0x288c3d142578f36 0x95c50d87dd04a6) (w 0x2b43bb42539856 0x2441068a1b08f6 0x23e437040ad84a6 0x2b43b886a713fe)) (q (w 0x18a432386550afe 0x2b607787cd0fce 0x9743e686470429 0x3be05681d905de) (w 0x1b94364807717ed 0x8563ba86ab0e56 0x55c089808b01de 0x22e09a814d02ba))) (q (q (w 0x1a343548ab50d59 0x1aec155851e81df 0xf7407783a50eee 0x1954250833b0862) (w 0xe5c22887cd0c52 0x13c446e808a81df 0x1afc11687208117 0x1e443c6878b0d42)) (q (w 0x4d65318ac9136e 0x298c09a89730f1d 0x44c09f81450292 0x94e54d878c826b) (w 0x228435682210e59 0x30ac3ee82530996 0x88418c878a8443 0x15fc3238a63184a)))) (q (q (q (w 0x1f3432a8c570fce 0x1f7411584fe8443 0x2ba4265847b07e6 0x1e2c35f87890f7a) (w 0x5644db87910f1a 0x191c32a8c570442 0x2aa408987cd0c52 0x1d5409a82a31592)) (q (w 0x22c05d84f111ba 0x2954265818e826b 0x1ca4393872308f6 0x63e392871d0e5a) (w 0x16a413a81db15b1 0x289411781e50aca 0x1f746158181157a 0x15fc3e68647039e))) (q (q (w 0xe1c49d41cf8fce 0x1a3c35489170872 0x1dda0f2c3a50d1a 0x2440f28abd13da) (w 0x183c3e68655039e 0x73e3f3857f0cc6 0x1a9c37081db0d89 0x315c0e787710443)) (q (w 0x1f343f386550afe 0xb5c56480ad031e 0x1b82056c7550546 0x1dc435389ff12b6) (w 0x13c446e80ac831f 0x55c0ae814d02be 0x91c05d808b026a 0x2e6c439408b8226))))))) (q (q (q (q (q (q (w 0x231c42b81f504ee 0x13c4000808b0dd6 0x21d40828ac2815b 0x2ee1738ac902ea) (w 0x1bac05d81f91591 0x2ee05682e70002 0x2ec15c82a30305 0x18d43a540bb815a)) (q (w 0x41600086eb11ca 0x1e3c3d78c011005 0x44c0a48104826b 0x19545b0851c820b) (w 0x1c820c1c7cd124a 0x1a8436d86bf0b8e 0x44c23c81830ed6 0xcec1988a988307))) (q (q (w 0x1dc05888290b92 0x1b2c37386ad0e5a 0x4140c187910eee 0x44c4398479026a) (w 0x22bc53182e90546 0x22c05682e70176 0xcc4251800a820b 0x21d402181a508ee)) (q (w 0xb14164816b02ea 0xba40828153027e 0x405d86eb09e2 0x2e04580ad05ce) (w 0x416151897b0e95 0x1b4c38c8b390d6d 0x75c12d801f00de 0x96405241358546)))) (q (q (q (w 0x4141cb8135001a 0x7041698235047e 0x5140a788af10e6 0x1bac278800b02b2) (w 0x2b417382e90176 0x281a005c08b0002 0x2ee0fa88c71522 0x2b2443a88e70085)) (q (w 0x2ee0af814d0176 0x1472082cac70c09 0x115a09ac65715aa 0x1ab43b38a99004e) (w 0x60e3bb86e70d16 0x1aac37285c70e55 0x60a0e7c7750d92 0x4d43bb86ad074a))) (q (q (w 0x21cc0828479039e 0xa8c17384f1115e 0x1bac0fa80bb015a 0x55c0ae814d02be) (w 0x4089808b0016 0x7bc54a82f08017 0x22e0f78ac903d2 0xbcc17a82b717f1)) (q (w 0x2c375808b1062 0x7bc54a408b8002 0xe7c3ee40ad83d2 0x1d2c3aa8abf0e9a) (w 0x2ee27887470ea2 0x120a082c0010dd5 0x2692015c4510056 0x10cc3d287a907ba))))) (q (q (q (q (w 0xaa077c39701de 0x10fc4d2402b8f9a 0x195401587a50f52 0x2b417882a30f9a) (w 0x2ec00086eb0016 0x1b0411687228057 0x1e6c3cb87950d46 0xae04584f10056)) (q (w 0xf740778a550a3d 0x83432b83970866 0xa8c0ec80bb0056 0x1bac27880ad05e2) (w 0x1d5400580010116 0x7bc05682f11552 0xae00580010dd6 0x27d419d833104a9))) (q (q (w 0x289431486470906 0x1d4422887dd0f9a 0x8fc53583970e9a 0x7cc0f781d905a6) (w 0x2b613d82f103d2 0x1d3455f8b5d0ea5 0x2b416287511096 0x22c37584f10176)) (q (w 0x9ec17882a30002 0xae3aa800b0056 0x2c0158aa105e9 0x7d4418816a8057) (w 0x2812045c8090dd6 0xac04580ad83f6 0x1b72000c0010016 0x1c8c35186c103b6)))) (q (q (q (w 0x884393400b8eda 0x76c372402b8ee2 0x1dd4355872b0d92 0x1c8446a86728177) (w 0x23244b1849a81df 0xbcc420855d0546 0x14140ec86490c9e 0x4d6228847b0fe6)) (q (w 0x20c1c2c91075 0x78c340400189da 0x10e44ec41cf8f2a 0x7e613b89ca83b7) (w 0x412000c4f30001 0x2a44112410589e6 0x96a112c2bb0443 0x85c57b8a530202))) (q (q (w 0xbac0f481ef15ca 0x2502112c2bb044a 0x1d343aa8677073e 0x44c3a3874b0ea2) (w 0x8ae08281f303b2 0x8ac0ab88ed0ca1 0xaec0f481ef042e 0x8840008105044a)) (q (w 0x2b9210bc0010576 0x13cc10b82f304da 0x4082819f0576 0x7d40f68a92842f) (w 0x13b410b4221918e 0x415d81050442 0x8860208338842f 0x8960c5884505e9)))))) (q (q (q (q (q (w 0x298c61b803f1691 0x44c0a68149028a 0x265c50d422b820a 0x1d2a116c1d905d2) (w 0x29a4112814d0456 0x1e3a112c1050002 0x9742fa878b0076 0x9ec0a48a63027e)) (q (w 0x213c089814d044a 0x4112827704f2 0x3bc3934225820a 0x19bc60e866a81df) (w 0x235419d8a0d0cf6 0x8ae3f388070fae 0x1f5c03b8c191419 0x1dc43c586e10d4e))) (q (q (w 0x453481a4847f 0x155a129c217020a 0x1fc03d83ef0042 0x2c4206840901f6) (w 0x1b243728689073a 0x2a03fc7750e56 0x95601580bb1866 0xec61988d50d01)) (q (w 0xee53187e7100e 0x133c3eb834b1039 0x1a142298455099a 0xec3ca87a50f16) (w 0x198c3e28b45111e 0x2354344403b94c6 0x54c01d87a70f1e 0x298c0b581a904aa)))) (q (q (q (w 0x1f9c403857f0226 0x842e983028077 0x24ec545807300e2 0x2cc448b8b030766) (w 0x19ec34e88f30872 0x13243b986d70d76 0x9f404884ff03ca 0x2ec005825508a2)) (q (w 0xec0ab815f0056 0x9dc13d827905ce 0x1f14307825304ba 0x43f386630afe) (w 0xee0898225042e 0x2a8a048c9fd0da9 0x24417e891508ae 0x30d43b541e58226))) (q (q (w 0x24541a286a084a7 0x2c129809103ca 0x15fc40789cd003e 0x5ac3f3817510ea) (w 0x5840f98a630226 0x2442bf802a8123 0x7cc17782c70fce 0xec4cf811302c2)) (q (w 0x410b8105044a 0x1f74264822c8057 0x44c11587870f1e 0x8fc29b855d14c6) (w 0xb341778a630226 0x4112802b1352 0x1f5a015ca63032e 0xb1c5b84091929a))))) (q (q (q (q (w 0x1dac15882ef003e 0x1e1c3ee84c9045a 0xb5c048878f0db6 0x157413d8105044a) (w 0x1f9c40380ef0a6e 0x564000803b133e 0x24610b81130056 0x3ec19d895f1419)) (q (w 0x1e2c4ff86e10fae 0x8943f3857f0122 0x44c0158159029e 0x121450b4091842e) (w 0xe7c3b6867b06a2 0x15fc03f83a7075a 0x14dc2ae87e7100e 0x7141a684a080ff))) (q (q (w 0x1ec2a68837109a 0x860028021070e 0xac41d1839b122e 0x1afc36d867f0f7a) (w 0x1c843b587870f1e 0x1f9c2bf811300fe 0x14dc2ae86630c1e 0x1dc41cf878a80ff)) (q (w 0x53c048807f0f4e 0x144c16b802b02b2 0x42358225042e 0x2c3443b402b8076) (w 0x2bc371407f8d9e 0x81c12d806f10ee 0x21d400f807f0522 0xbbc1518a9d02ea)))) (q (q (q (w 0x1f2c12e84c9045a 0x157412a80bb0016 0x15fc2f685610f8a 0x1f9c2c286630a6e) (w 0x2e0ae81570226 0x6417782a301b1 0x1cc0388093045a 0x9cc26485730c52)) (q (w 0x1f344a7825d045e 0x1a745988c330fba 0x1db436b86bb0cf6 0x55c089800b0eea) (w 0x44c0c7815f02ba 0x41410b815d02ae 0x2e0158001044a 0x15744a7802101f5))) (q (q (w 0x14dc058857f0c1e 0x1a3c33587e70cc6 0x8341d284510d1a 0x2a2200cc3a30736) (w 0x7c2648875045a 0x157404c80fb09fe 0x14dc4a7857f0f8a 0x1a7459887e70cc6)) (q (w 0x83400c84510dae 0x6613e8113042a 0x2c00c81a10f4d 0xac0ab815d02be) (w 0x85c000803b133e 0x2e2768225020a 0x5aa00cc1ef05e9 0x441e80218316)))))))))) (w 0x13cc082800b14c2 0xae47387448017 0x4140f687ff0349 0x600082170016))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150620994589386866782),(7,53198934889711963091353740),(10,15384917838140782247947),(12,869295894897696928),(16,9334921796641973665952),(17,100949106390483070995275783),(21,16175079502),(24,38689869415704281575841821),(36,8486430102296889712670),(37,68009678281171655678148752),(38,120409006784668),(39,114910240563337),(49,126033542186047456325828627),(54,139103322218524),(69,8892199938872944361518),(74,9150269686874108518416),(75,96718788498638895130804256),(84,8486484144393913065499),(86,132504104575136),(95,9187347846801076322464),(96,12765628834200420605963),(110,386576056749472643801173466243810168381466),(112,14362591327),(114,14832607381),(115,8117288054694580748432),(131,113810125021279),(132,720663361889615895),(141,7121285486199063249056),(146,79171347030047),(154,306286201099745415230191760204443134132280),(177,222104838832168),(189,869295344739156113),(191,59822521210098784730594247303014015048),(193,869290946961080477),(211,1523886),(214,1116992773347090489),(231,8855473062466562695215),(233,100067437764751),(237,1914093070799691879),(246,9335169526511208620205),(252,869295345544462493),(260,17833685210871661313736710),(263,2454451367624186462040841685164049),(269,103916332564659),(272,113811131711632),(276,921139219441970303187357958226),(282,1085473625216540847),(288,1135043461982462112),(304,1842038771873669164),(306,1116998270905163831),(312,114859759342597481028821024),(329,4722789854223926706202),(342,14698373279),(345,37478951172067865624117276),(359,76472675473257231524511897),(369,15200693613226860347424),(370,139104932995265),(379,220457719136328),(387,891425031574052344718489354278),(390,27506272503543844001349638),(393,108203104088588605979025455),(395,8634085101539662078048),(398,1139540462862295197),(409,132505043869838),(423,38690238436166247341867100),(425,33853465102418673146593296),(432,1080978821279375503),(434,27506272503542194532073478),(436,34759974995184208725999622),(439,123709756498077),(442,921139219441970303187357696050),(444,1139544860908757171),(448,9335174003719671251113),(478,1121502422503948460),(490,8892199941622461694112),(492,9297861642867312123931),(502,1499256),(515,12765628834750780792858),(517,508960090381549647),(520,856689267197407851383156326406),(522,86441406191725022686732313),(523,123623216985036756825120782),(535,136902151184556),(541,222109000089699),(546,35063091988392191936053318),(547,136902151209120),(548,108202698242195238399959087),(555,26599578080260235488075790),(556,1013397337870123150),(557,7627077366491404415415201427030088),(558,1139543212648169648),(566,69288605738238080202272175032671887442),(576,1013412731167154318),(595,130307833077937),(597,1121528814205984976),(604,93696068076206599713513494),(622,134706416558269),(623,869298093987979421),(651,62481180045575623294736281731837919280),(652,68461732470946769442532983246665744416),(658,1139544861982597307),(659,9335151511563211866289),(667,28455207006),(678,213856219643910),(679,8043483056850581823504),(680,216055242899462),(681,213308745809960),(682,222652312666118),(683,224851335921670),(684,224853617901608),(685,3449143),(686,3481969),(687,6146080188958679938119440619716622),(688,3547451),(689,2535588437305806314868764947439645),(693,220455571390504),(696,3449113),(698,3514653),(699,86745150360732260159324192),(703,3514655),(704,3547423),(705,216059672625224),(706,28992077918),(707,3187015),(708,38689869402176441069002778),(709,106114953126063),(710,3383599),(713,139102919286941),(715,2029367054480852697110),(718,3383607),(720,3800277004654618001422),(722,3547447),(725,37783101309053561691414554),(726,3416379),(730,15772106926),(731,26296165934664915385311249),(732,10551929453568162258970),(734,37783211921949166198521888),(735,36574286084320138514333728),(736,3547457),(737,222656742391880),(738,26297235985448724523532298),(739,3210003717240777842713),(741,1824024375511933004),(742,316940156329556390618482655263),(743,224306009833544),(744,100949254004974105169363023),(748,3481935),(749,4722789856972772868128),(751,702640713217089569),(753,10551947454772330766350),(754,3383639),(756,2596433184796295188168745448374294),(758,3514711),(760,3383643),(761,2842911),(763,3514715),(765,2842959),(770,9150670554527931170984),(772,9298276038364058403024),(773,101716906614956),(774,2941243),(775,3449191),(776,3481959),(777,2170475350252355925755882562535503),(782,3416427),(784,3481963),(786,1360143716006101039),(787,12987016787981905813536),(789,708177872841365309530366246959),(791,1135030266030686301),(792,1139547061408858332),(793,8855401009271242760281),(795,1835103),(796,4612194984016132948048),(797,35063092006408789468790858),(798,981870484633411611),(802,14056963983500848717912),(805,2596448045819348736855267885908000),(808,8043627195683594027164),(809,4464535439940503601184),(812,4612194984015461744688),(814,4722848418613416312911),(816,4722929496601989464156),(817,28186771550),(818,316949224343168704206558650393),(820,34156102417216046910119953),(828,8855364976073895190575),(884,136349643120727),(904,7651115062),(921,864791740279365696),(927,8929206021953145167936),(984,100949475365906288218857546),(985,1360113478899326993),(986,3383655),(987,2892063),(989,963870386016215063),(991,1085495066498539680),(992,4612109392529710120989),(993,8892375584756506886304),(994,3449209),(995,284753715345052483775252078606),(996,299616551934922587820161171488),(998,27717009502),(999,38690090808156164995727385),(1000,316941969902780279295553617942),(1001,4722911482202540408888),(1002,4722803383716721393696),(1003,4722803383716452892704),(1005,8855148803293056737310),(1007,316949224232551299505336025136),(1008,136355549880505),(1010,8855419025868775497821),(1011,28723642462),(1013,232747236229651964539936358414),(1014,10551947470165694996494),(1015,1008911880251637793),(1016,1925229),(1018,102266998014131),(1019,16980541613),(1020,1013416029701980302),(1022,1139543212648366288),(1023,16980517099),(1024,869296444452176025),(1026,1013428124329910414),(1027,3514721),(1028,1085473625350676640),(1029,1008911880251514910),(1030,1008911879848861720),(1031,3514703),(1032,2089320948200596116642836349575182),(1033,86322065391674),(1034,2580767),(1035,1008926176184377434),(1036,37783211917454912755327005),(1037,74962256289160678764904504),(1039,106115288629401),(1040,3481903),(1041,14362984543),(1042,1292563883072208918),(1043,3449175),(1045,26599578080272879938953242),(1046,3088727),(1047,1292563883072307222),(1048,106115020226720),(1049,576512432504356878),(1050,38689426680315922522431502),(1052,3547439),(1054,1139516820342284448),(1055,299616552193190518950048956448),(1056,3416445),(1057,4722803383716721328160),(1059,869297544232173721),(1060,106115422945453),(1061,9298028306845622304814),(1064,1139516821147631770),(1065,8080250418369709932576),(1066,102815008776282),(1067,1085473625686343855),(1068,4243021385370123419670),(1069,11437373169657520209951),(1070,3416411),(1071,2842967),(1072,1134993976173994014),(1074,2744607),(1075,24181431293125797785845777),(1076,138555109933185),(1077,1117015863494451230),(1078,136355549806721),(1079,1139543209829310624),(1080,8265123215508995563547),(1081,9150670557827942449320),(1083,4722789838828884639758),(1084,15503507561),(1086,1116994424628682904),(1087,3449203),(1088,7895909108658951888924),(1089,106115489964192),(1090,76171219020309195453202601),(1091,118208171532312),(1092,968361341596418201),(1093,15503007783),(1094,9298010295746184970396),(1095,4722911475605470642232),(1096,1139547061408841902),(1097,102816753819802),(1099,2066283061725920280590),(1100,2029367053930492772366),(1101,1053945129088696474),(1102,869296994879168672),(1103,1918659564040838266886),(1105,3416435),(1106,113811198697502),(1107,8053899350),(1108,138546586230899),(1109,1761394),(1110,1053944579131490446),(1111,76171218835662161023672476),(1112,9335151502766045102236),(1113,87421510336535),(1114,108202661326189092844003375),(1116,96718788480624496352821280),(1117,113643749955255696299327544),(1118,1499222),(1119,136352327213111),(1120,136352328237113),(1121,1139544860908855483),(1122,11585073225236054728730),(1123,1085473625686335657),(1125,711652309847171095),(1126,103367622207080622914215958),(1127,123709756743841),(1128,1117025214578606288),(1129,1013430876397363357),(1130,106389641527148872540094481),(1131,113643749955257344492765209),(1132,233653469536330),(1133,71633577687600389826142222),(1134,16913400043),(1136,2213875027614594449422),(1137,995415377369866427),(1138,13892968607),(1139,16175079631),(1140,14631419999),(1141,74960522106096258303393944),(1142,16980386011),(1143,8855486591412219510928),(1144,13577312604388730871887),(1145,1139544861244612796),(1146,6715398548333900587023),(1147,38689205305894379926560790),(1149,264946977058585738679398146062),(1150,4612231017210527285304),(1151,4722789871818260496410),(1152,34760011924705551143452694),(1153,27506161805062804009533446),(1154,23879015370781403396653070),(1155,232749654376493142173167042574),(1156,986391685037965471),(1158,1121528813870252208),(1159,10551947470165694996502),(1160,869298094524833945),(1161,1135039612953886928),(1162,12322888959833724805134),(1164,1139544862251368668),(1166,287236849347507371761057022026),(1167,716156463458951310),(1168,1139516820946149533),(1169,27918336094),(1170,38690238350587407785787421),(1171,869297544769020057),(1172,15200693646216236204092),(1173,576512433309761562),(1174,87421510336545),(1175,4722789852024635015190),(1176,38690090763120168722120729),(1177,106113609965617),(1178,1085481872358973600),(1179,1013416031648391321),(1180,123623216985036756824997898),(1183,106114683740217),(1186,10551893412126692425745),(1188,10551947485558790660121),(1189,1139540462862344379),(1191,4722789838828884672534),(1192,106114684551229),(1193,1508769654561849426),(1194,103367400792108542938767439),(1195,15975456864322930016288),(1196,132505111232621),(1198,36573216146123571549315086),(1200,1695759),(1202,87971601694743),(1204,1085473625619144864),(1205,12765709898993713274909),(1206,103366642786331),(1207,12322906976431257542726),(1210,1085473625686147217),(1211,103375480398456633684475911),(1212,916177787583101432530488442964),(1214,38689869442725882091987023),(1216,15704924334),(1217,138554573152443),(1218,66801121396443998319747208),(1219,1085473625417654417),(1220,87971601793039),(1221,1121502421899804825),(1222,139104060407981),(1223,1139547609687875765),(1224,4722888963654916227154),(1225,1139540462862180509),(1226,132506990280785),(1228,86441664338046867269173273),(1229,9335169527061702738093),(1230,1085473625619234989),(1233,279807093454717274161278091281),(1235,10551929453568162258958),(1237,126451555590243),(1238,1666430276136091730),(1239,869291496448450713),(1241,12618090910408166268950),(1244,232749654376493142173167067150),(1245,1139544312226742453),(1246,576512433376944154),(1250,104575551798932480008347677),(1251,106114214731921),(1252,106115020071065),(1255,869295894964723857),(1256,10551947455322220896270),(1257,1139543762806513837),(1258,1013428676367556761),(1259,134706416238771),(1261,16108069098),(1262,15704998057),(1263,8634112156677162000526),(1264,8855274904080005603375),(1265,576512432571539494),(1266,1878064824006098994),(1267,11437499272096421175334),(1268,8486511180284925698087),(1271,14630510679),(1272,13651113095330943262770),(1273,927828394320977935),(1275,4722722293080878473238),(1277,842261101920100502),(1280,26296202859679909463449614),(1281,1139516821147066461),(1284,9335169527061367193780),(1285,37783396497499936803749944),(1286,1080977169931051089),(1287,1121502421899878560),(1288,1013397337601654926),(1289,131946831798289),(1290,1761334),(1292,126456253825191),(1293,13577348635934797389872),(1294,96217938911248),(1295,8929070911222122463386),(1296,12550660186),(1299,9298172442927036629148),(1300,1139547611231781052),(1301,12081045672),(1302,12416614577),(1303,7121289991998586224794),(1305,76473561182700542774075564),(1306,76473413397078220452782240),(1307,869298644482097320),(1308,138554572759146),(1309,869298093920878735),(1310,12550791274),(1311,9335151511563211866284),(1312,123705796304985),(1314,4722776353871411855374),(1315,1139516821147680944),(1316,1121528814205984944),(1317,4722848418062922276878),(1318,1139547610761617589),(1319,1139544862318485692),(1320,229255423025250),(1323,9150404799260976144438),(1324,113809185431582),(1326,9298280541963685331113),(1329,1117015867252736089),(1330,7896134288640320413774),(1331,123708011454494),(1335,128104850071694),(1336,37783211921949165929889821),(1337,1121520015226929305),(1339,11745353806),(1343,65288783476248604570755208),(1344,9335119933581074186256),(1346,13208386729564038815782),(1347,74960522106096258035064984),(1351,1085496167016906928),(1356,9298194954321929101383),(1358,139101174472872),(1359,138553499279516),(1367,824246703410593945),(1369,8265069165717538734161),(1372,846824135148410040490903928854),(1373,104576031423285595711594522),(1376,1630361895557619791),(1378,7600851288121161269392),(1380,106115557187752),(1381,15704957102),(1382,9335115474518849102011),(1383,1139543211641364653),(1385,1013416031648415889),(1389,1121502422705234089),(1390,9150548930945954291766),(1392,626472622208523650349258932396),(1393,5132063722038993922395282962063532),(1395,8855148803289835233310),(1396,4612231017210527318076),(1399,1013416031379914905),(1400,1013416030842986649),(1401,616567288136508743590943850657),(1402,11437499272096421175318),(1403,1139513522210095258),(1405,8486430115490425069607),(1406,123159933321309),(1407,85771571437601),(1410,4464548966684519170080),(1411,711654509138894875),(1412,6862891406993494630427),(1413,28411490926041094410125326),(1416,313090685323162480354054090190139173494816),(1417,8892344040315244896271),(1418,157783140196366),(1419,9150620988537844391975),(1421,11437373169657520111647),(1422,86441664356074460052430873),(1423,869298093987979409),(1425,869298093920878737),(1429,1013416029702013070),(1430,7895918079570966880271),(1431,788217906391629969),(1434,1085497267669303441),(1437,68010121003036021777203342),(1439,101716839465128),(1441,2170445636063934371261629612638225),(1445,1139531664621772981),(1447,1085491220019667089),(1448,7896026205551489368087),(1449,1085495068646301872),(1450,139104060121269),(1452,4722884455657577889866),(1453,7261399777570449922909246547361830),(1455,1013410532143865998),(1457,1360130522537648145),(1458,10552357352161302282254),(1459,26296165934664915385311246),(1460,26296202859679909463449626),(1461,7600761188634916823101),(1462,1121528813870096557),(1465,104576695600647841765384221),(1468,1080987064529297504),(1469,86441664446142054620454934),(1471,824254950418817166),(1475,15033958529),(1476,316941969976580766386052390937),(1478,1139543212782108844),(1479,9335169527058145902765),(1480,8855419025868774957083),(1481,38689094625413994817773590),(1482,139104396091498),(1484,8043744286519219970071),(1485,15906275496),(1486,28411527860061638475595790),(1487,15906078861),(1489,134702188298408),(1490,15704899753),(1493,9298244509318241558704),(1494,6789122479188201341017),(1495,37783212016547851070570576),(1501,13355960682153648021583),(1504,113260301246479),(1506,106115288670361),(1507,106115489833113),(1508,106115422724249),(1509,8633945489401927565418),(1510,16912490593),(1511,1085473625149415592),(1514,16644055137),(1516,138554572284001),(1517,1080963428250927248),(1525,1139543209829400749),(1526,864774697848676383),(1527,711652310518341665),(1540,596758433196655324194147631256),(1547,38689795628729638756933664),(1549,1695825),(1551,1085473625686122641),(1552,2332702436106670014641409597054993),(1559,7121285486749087408273),(1564,76171219020334484220641449),(1565,9298244509318174482601),(1567,8855504605810728960144),(1569,15827824379233628250134),(1571,85768416796703),(1574,15772106799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951303,get4 s1951303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d417984a70a61 0x2005c3fd059a 0x2fbc368400189e2 0x4e450e403b97da) (w 0x4dc34c40738e5e 0x43a048c72f00ff 0x1ce089808700e6 0x1b4a049c39f1179)) (q (w 0x247a04cc72f024e 0x1cc04840af8072 0x24607280a480e7 0x1b4a05dcaaf0da5) (w 0x31c35b4087810e 0x4dc05d869881b3 0x1a62072c1270177 0x3943974087810e))) (q (q (w 0x1cc2072c0010226 0x3be39d87351576 0x1d12039c0730131 0x8e41bc41058662) (w 0x1f5c60d874482eb 0x1d4c3a688bd12fa 0x24c42980930e92 0x396072809389da)) (q (w 0x44c07680bb0e5d 0x1cbc09880d88177 0xc3c2da874e8317 0x29643a282fd065e) (w 0x14dc08785d9003e 0x4e409b8677010e 0x22f4397874d0e92 0x44c00080ed0316)))) (q (q (q (w 0x404c8092810f 0x21e04980e5010e 0x324072c1310d6d 0x21c04c80bb0e5e) (w 0x19d2043c0010126 0x2ee2ef86b5025e 0x21c049800100e5 0x2e0ab800a80e7)) (q (w 0x21e1bf83850889 0x24e1e883f9019d 0x33e36984190e89 0x4be36984130e91) (w 0x191209bc8ed0c6d 0x146c2288439010e 0x1d343a984cb08f6 0x1d443a387550e9e))) (q (q (w 0x4dc46e85350eae 0x13cc1e883dd09da 0x27bc45e408789ce 0x239c31b4087810e) (w 0x13c42798823010e 0x4de1e8812e810f 0x33a0c5c8cb16a1 0xed43aa418f8662)) (q (w 0x132c2288bae832f 0x1d4c3aa874d0e9e 0x13bc46e87570ea2 0xf74067835509ca) (w 0xcec09b863707ee 0x102067c4eb031e 0x33c070413783a2 0xf4447440cf825e))))) (q (q (q (q (w 0x4be043870081c3 0x1d3c3ab81350e99 0x16fa09ac6090ea2 0x1adc26582af0252) (w 0xfdc1cb87530eae 0x4d20c7c63707f2 0xfdc21583970a6a 0x74430241358c6e)) (q (w 0x4d446e85b5126a 0x43c085872f019a 0x13ac2778393031e 0x33c1fb819704d6) (w 0x18dc1db86990856 0x4be070812f11d2 0x10dc1ca810107b5 0x23a409780cf0c6e))) (q (q (w 0x208a097c3311046 0xcc4097813589ca 0x63e0a38432825f 0x65e0678637076e) (w 0x41e06781070729 0x18dc09783550ea1 0x4bc19d820e8343 0x1d3438086770872)) (q (w 0x1d54375874f0ea6 0xd5c067808711ca 0x13bc0d0812f0c6e 0x27bc3a388e909d6) (w 0x6864f7874709ca 0x10e438c85630d6d 0x33406484cb07ba 0x1d4c1e8874d0e02)))) (q (q (q (w 0x21c3aa874f07b6 0x13bc27581a1019e 0xbcc43e888c838b 0x7143ab41e585ea) (w 0x7160d0863711da 0x4bc31b8429020d 0x208c27281c4841b 0x3342d58718838b)) (q (w 0x1d3c1ed86b70156 0x7141aa87510eae 0x18dc1ee83f707f2 0x7160d0812f019e) (w 0x6860e283d10341 0x208a0e2c08d0215 0x4a4538420f89d6 0x1d5c3a986b70996))) (q (q (w 0x21c0d6820f0eaa 0x1a6447483f907ba 0x7d446e420f8c6e 0x83c39781e50b6a) (w 0x68404388e907f2 0x4d431b812f085a 0xab447440e181c2 0x16d2070c0e1019e)) (q (w 0x3840d080cf11ca 0x4bc31b83551306 0xe52070c1a101c2 0x33c31b83b70112) (w 0x2372070c82301c2 0x4bc31b80e106aa 0x23b447440e18342 0x1d1a09ac0e10c6e)))))) (q (q (q (q (q (w 0x4d20d0c9ef09d6 0x11e43ef41e5841a 0x11441cb826b03c6 0x1bac38086310cee) (w 0x41c34c874d0ea2 0x139427788e50eaa 0xd5406780870a6a 0x684097813506ae)) (q (w 0x18dc07081e5032e 0x38447689ef0e8e 0x99437f40878c6e 0x150429c87a8819f) (w 0x41e1ec878481c3 0x4be29c853b0f4d 0x4d609181190cd9 0x101a0cbc201141d))) (q (q (w 0x5c441941a18be6 0x13e431c41e5810e 0x21c1a2840b069e 0x38607087ae841b) (w 0x19da107c3170f15 0xa1400c42158052 0x85e0fb81d68033 0x896043882501f1)) (q (w 0x8ae36a83450dc1 0x8b63b285410ec1 0x8be3c185410efd 0x1b8211fcbd50e95) (w 0x19da129c6e50a82 0x15043ca4255822e 0xd2434442578f32 0x2cc5a142598a82)))) (q (q (q (w 0x1c9435986cf0ce6 0x2dac3b3425b8e36 0x38609780e084cb 0x4be35c896b0da9) (w 0x9b634081710ce1 0x3ea139c1651871 0x1d9a0d0c0870342 0x11a213ac75d0a7a)) (q (w 0x83c3c8427994de 0x9ee0a7828c841f 0x9f65ec8b790f21 0x1d4043882516f5) (w 0x1abc096866e8537 0x226044891e8553 0x1e4c35281710535 0xaec328429b8dbe))) (q (q (w 0xb1604388fe8563 0xaa2164c201179d 0x44c21b835b026a 0xaa6043864a826b) (w 0x3f207cc08701f1 0x21c1c540fd810e 0xc0e043842685a7 0x3ea18bc0870845)) (q (w 0x21c07b40fb810e 0x3fe04380fe81ef 0xf2a18cc0870799 0x21c1e4434b810e) (w 0xd3e0438424869b 0xe3a1b3c0870841 0x21c1c84371810e 0xdfe043838c86f3))))) (q (q (q (q (w 0xcaa1c2c087079d 0x21c196432b810e 0xca60438328865b 0x157a197c087065d) (w 0x21c43b4387810e 0xe3604387ea8717 0x241a1c7c0870f81 0x21c3ea4391810e)) (q (w 0xe9e04388d48727 0x24ba1d5c08711f9 0x21c49843ad810e 0xf2604387cc8767) (w 0x16121e5c0870fa5 0x21c33143cd810e 0xf4e0438922879f 0x14da1ecc0870fcd))) (q (q (w 0x21c48e43ef810e 0xfd6043866487e7 0x253a204c0871255 0x21c011440b810e) (w 0x103604389a28047 0x2712207c0870fad 0x21c4c84413810e 0x1086043883e8833)) (q (w 0x210a211c0870f91 0x21c4cc4425810e 0x10fe0438660884f 0x2ba2220c0871621) (w 0x21c1494445810e 0x114e0438b1c8527 0x2c1222ac0870ca5 0x21c32c4471810e)))) (q (q (q (w 0x120e04385da88fb 0x278a242c08716b1 0x21c41a4495810e 0x12de0438810894f) (w 0x2e2225ec0871379 0x21c4dc44cd810e 0x13e60438588899f 0x2c2a27dc0871739)) (q (w 0x21c40d451f810e 0x14d6043888e8a53 0x11b229bc0871249 0x21c000446d810e) (w 0x1ce04380728003 0x305a077c08701dd 0x21c5c9455f810e 0x158e2fb83d8810f))) (q (q (w 0xdc22b2c1710719 0x62c36645678bda 0x110437e418b8f76 0x1d5c29f872e8883) (w 0x15ce27087528ad3 0x16163478a010d25 0xfe61e883f90099 0xcaa2c4c4a9086d)) (q (w 0x147c2be8afb0bb2 0x2c5407e459981fa 0x22d22d3c6dd0b37 0x183c12883790976) (w 0x72c2c8855b104e 0xbf42cd86cd02e2 0x2bec1c686d48397 0x1c142b286d68977))))))) (q (q (q (q (q (q (w 0x27cc2d384bb0396 0x72c09b83368397 0x138c2b983d1085a 0xbbc0ec815f0226) (w 0x5340c588570dd6 0x139c53984e505e2 0x1340e08a36826f 0x2bcc2168463095e)) (q (w 0xf441748157029a 0x72e2b984b5026e 0x10dc26e84a90a21 0x4dc0e582f507a2) (w 0x16d209bc573096a 0x10a40b58913056a 0xf440cb87bf03ea 0x233c17282f505e2))) (q (q (w 0x12b209bc1370a1a 0xa1c17581cb9736 0x1f0c09b850f0502 0x4dc14382810a1e) (w 0x10a60be8ac4826f 0x1c8c36e85c70d81 0xbbc28784ac8953 0x215a25dc1b50372)) (q (w 0x5ac0d282811592 0x12ee1728a5d0976 0xd2a254c4a90d45 0x10a226ec57910ba) (w 0x55c0af88af11ce 0x138c17282f5029a 0x66c21784bb033e 0xdac09744298976)))) (q (q (q (w 0x4be3ac87670eb6 0x158446284e70d99 0xfac15584130bf2 0x1b9c367836b160e) (w 0x104e17286d90d5e 0x2c2225dc1370e91 0x1b02286c0f9121e 0x4bc54c82fd12d6)) (q (w 0x239c097c36b06fa 0x15ec42e882706f2 0xdac271850d0af2 0x15cc09b841305ca) (w 0x104e089814d02ae 0x12ec20984e70315 0xdf60ae814d06fa 0x17640e6832d15f5))) (q (q (w 0x13943a344139042 0x1c321bec37d0977 0x166457d830f0536 0x2cb433d429b8a3e) (w 0x2454097877a8acb 0x2bec42e85d90826 0x3f428f85790afa 0x5c41c381cc825f)) (q (w 0x4bc36686dd0092 0x12c44f9833b0093 0xad40b5846316a6 0x57c0ab811305d2) (w 0x139c0c5813705ca 0x5740a6857306fa 0x2262097c4e309ca 0xfac0b8834b12da))))) (q (q (q (q (w 0x1abc36686dd06d6 0x15fc07e862b0db2 0x7242c7859510ba 0x4bc17781d91626) (w 0xb940af81570226 0x15cc273818b026e 0x2674272815d029a 0x147a097c4e306fa)) (q (w 0x1db42b2838782e2 0x138c09786d70e0a 0x139c0c5815f0226 0x1bac272815d029a) (w 0x1da414d86d6825f 0x27cc4ca818b0092 0x2e6c0ce8a491812 0x9742b9811302d6))) (q (q (w 0x4bc143828105d6 0xb940af81570dd6 0xdf427284e7026e 0x10a2024c14d02ba) (w 0x126273804903ea 0x4be0cc842f148d 0x173a0cec02701f9 0xcb2143c3a9075e)) (q (w 0xf841a7429b806e 0x219419642eb867a 0xea6012859a86fb 0x6f625581bd1219) (w 0xebe063813d0215 0xe7c1ec880706cd 0x16041e643678a86 0xf4a214c0ff0827)))) (q (q (q (w 0x160407e44ab9082 0xec418b45998bde 0x169e2a384cc8763 0x27ea2d4c1e30f65) (w 0x17ec19545ab8282 0x16fe26588d68b6b 0xe12162c36b0589 0x8ec29745c786d6)) (q (w 0x1cbc2a487508b93 0x1d3c21c86128a93 0x17742c080fa8ba7 0x9c1be819c8bb7) (w 0x15241aa8b86833b 0x152c39d437d8662 0x152c37f45dd8f12 0x23b45c3454b8e12))) (q (q (w 0x1d542a2872e8bbf 0x17ce61086a08a8b 0x18ea2fac5f7080d 0x21fc1e1822906f6) (w 0x1d12114c46f0c3e 0x15cc2a2437b86fa 0x33a2fdc4b50787 0x188456040cf835a)) (q (w 0x1d344aa84390bd6 0x1d3c3a384e30e92 0xed43a9839706f6 0x15a44768b870a8a) (w 0x17ec2b487ff170e 0x55421941ad8a92 0xc34195437b87fa 0xbe441385d906fe)))))) (q (q (q (q (q (w 0x6742bd857d05fe 0x254a0cec02701fa 0xc361b585d10872 0xfce187843907e5) (w 0x10ca2f5c3dd080d 0x15122fdc3fd0282 0xdac2ffc74709ca 0x23b43a443c38786)) (q (w 0xf0e5c383c30ad2 0x1532301c1bb0959 0x25bc19583010022 0xf7431f84310676) (w 0xe141a6805f0452 0x21fc40785f70986 0x10e4237861f0c46 0x229a02fc30f09ee))) (q (q (w 0x10c419d896f0b8a 0x2dc1ee83e707d2 0x17dc1c2834d016a 0x17ec360830f101e) (w 0x2d43118472816b 0x13dc289830f00be 0x2e1c2b984e308f2 0x1d242b481ad0786)) (q (w 0x15a42a484870e9e 0x2d65c3856911da 0x1d1c3a4830d0e9d 0x2de27283d108ee) (w 0x1d32114c4770e9d 0xcec29584c9016e 0x1d3a05bc5730862 0x1ffc3a6874907e6)))) (q (q (q (w 0xf742b983c30992 0x152405a80b707ee 0x2de2b48b87035a 0x14b425686030c15) (w 0x15a405b851116aa 0x138c05a8549035a 0x1d342e98746816f 0xf741fb87490ffe)) (q (w 0x117c22784e50a56 0x15cc05a80b70a0e 0x15a42a483c3170e 0x21944a240b58a8a) (w 0x176c19540b78656 0x56c4a486988603 0x17e42c086770d6e 0x15cc1b5830f069a))) (q (q (w 0x15a41fe83dd0a8a 0x2d436980270e92 0xe1407a837882b7 0x17542eb885d104e) (w 0xf0e18782fd0ba2 0xdac1e184e30d01 0xd6c36980270cfa 0x6b40ad84310676)) (q (w 0x15242a28573016a 0x1a0c540847682b7 0xd6c36980270787 0xf0a1f9c4930862) (w 0x11743a743c38926 0x9c37583c303ee 0xfcc369842d006e 0x2d40d6856902b6))))) (q (q (q (q (w 0x9c33b415b8a92 0x10dc1ad86d30787 0x2d42a481ad02b6 0x177c2a284bb170e) (w 0x122c4c9415b8ad2 0xec08f873687e7 0x29a01dc80b101a 0x2427280a7811e)) (q (w 0x15a2145c4e70516 0x544358445d8bbe 0x62c2a580b30866 0x3f44d380fb1732) (w 0x6b4273845d02b6 0x117e2a280b50da6 0x1ff440b830f0bb9 0x2454197833b0862))) (q (q (w 0xbf422f857d0bb2 0x11740ad81ad0ad2 0x1d342a2854908c6 0x13942a284e30bfe) (w 0xc3c480445f8a8a 0x1ffc17e80810e9e 0x1d1c3a4874d0e02 0x117c1ee84e50ea6)) (q (w 0x2d436984e708ba 0x15142a484e109c6 0xff409a445f8ad2 0x6b42b4872f170e) (w 0xea09ac0b50a92 0x2d40d687ef0516 0xee22f81130a8a 0xec09ac1350865)))) (q (q (q (w 0xee0d6845f0226 0x44c0d68135170d 0x1b4c47d86b6826b 0x30c12d428b87fa) (w 0xd6c36982c10342 0xa2c218853107e6 0x56c05a81ad06fa 0x15a42458b87026a)) (q (w 0x1d3212dc46b0a92 0x2db426484bb061a 0x10c4298852b0676 0x15cc0d6825b07ba) (w 0x15a42458545170e 0x15a424582290a92 0x2e54114425b8a92 0x1d341b5805e8517))) (q (q (w 0x144c23c84e30976 0x15145c385730516 0x17e2b481ad0a92 0x293448280c30e31) (w 0x12ec3a6816b05fa 0xa2c187805f09c6 0x2d42b4825b0da6 0x151409a803b02b6)) (q (w 0x1d1422e87490a92 0xf24171403b86fa 0x2d61b5834a80bf 0x129a09ac36b06f1) (w 0x1cbc380867703be 0x24e20adc03b0e9a 0x21742bf85cf0182 0xf7c1f08383073a)))))))) (q (q (q (q (q (q (q (w 0x103c1e983d90716 0x15dc07d40c1884a 0xf6c1e880ab07ba 0xce400f80c10e92) (w 0x1d2c19d82290976 0x29441e940c186aa 0x1d3c27087530872 0x1b4c0608479090e)) (q (w 0xd543f7803b0e9a 0x30619884e306b2 0x139c1ac896102b5 0xcc406088e50dd6) (w 0xfba060c74509c6 0x79c24f415b8aba 0x96e2f68378835b 0x7e2145c9e507a5))) (q (q (w 0xc9c1bc41f982ae 0x109a171c38501fe 0xd64257430d8166 0xdf64ab83cc864f) (w 0xfba1f0c8d907dd 0xf2449443f38c42 0xd3a22ec47b0a76 0x280c24f445f86a2)) (q (w 0x14921a8c35108be 0x2b6c0b544a788f2 0x5a426c8a3e8977 0x11840bb844c8a0f) (w 0x92612483068a57 0x2fa183c80f07b1 0x2d522a2c1971592 0xc3c1f04549971a)))) (q (q (q (w 0x152e0a6818a87c3 0x215a2b4c8610dc9 0x1cfc077427f84fe 0xdac187838481df) (w 0x1c1c381870d0aef 0x1b7c2bb86e28b03 0x8a22bbc6d50db2 0x12ac2904487890e)) (q (w 0xe641ce85ce8957 0x2de01380b68b8b 0x1c4c2a088bb0e15 0xc1e18385d08ba7) (w 0x17461798a2d05e1 0x175629e83f10849 0xbcc17a81b5085d 0x159e2b383d88baf))) (q (q (w 0xa9c25545db85fa 0xb4e1b282d28957 0x11d21ebc3f707ad 0x99c38b43f387e6) (w 0x122c43944758e56 0x84420445dd82ca 0x17e60f081c68bbf 0x1eaa2ffc81501fd)) (q (w 0x2482301c5390ae6 0x31c161813f145e 0x182601284fa8c0b 0x182e1fe81510869) (w 0x5aa309c81f1221 0x21fc25f461b9126 0x1b842a386da8c3f 0x4d617e81348c47))))) (q (q (q (q (w 0xf62315c9f10d85 0x18cc3c5462d8076 0x2834559878a8c67 0x1b741d486808c6b) (w 0xaa62a182a88c6f 0x299231cc14505e9 0x1fb231dc633068a 0x27cc1c644138826)) (q (w 0x18fe29e86e6871b 0x186a1abc3570e89 0x7cc17a4645830e 0x1e41b8464b82be) (w 0x2327c3a10c9b 0x209c1e7465189ce 0x195e26a85268ca7 0xe360a6838d0da9))) (q (q (w 0x19663a885410ea9 0xe3232dc65109ce 0xe36089875d0cf2 0x197e3a8853b0ead) (w 0x1822330c6590ca1 0xd5408246098162 0x1592331c86906ab 0x1eb204ac025012a)) (q (w 0x198c32845658c06 0x1942301c65b09ce 0xb9411f466390d2 0xb94333c0010ccb) (w 0xefa301c65b0c06 0xd5430143bf89e6 0x14e43b243558cb6 0xd561aa87448c07)))) (q (q (q (w 0x196e3a585470ea1 0xc5a33cc8571595 0xa14176467b873e 0xb94060428583fe) (w 0x126024803a8183 0x25a142c1590509 0xff446940978a7e 0x4de09b803a8d1b)) (q (w 0x1ca22fc54708bd 0x14e42df40738a86 0x184e15c86128b7f 0x1522044c0890e8d) (w 0x3b404a454982d2 0x46e08d803a812b 0x14da266c1210999 0xb045c745378a7a))) (q (q (w 0x145e2a085168d23 0xb82106c5430419 0x1ca16bc2d70076 0x28dc01d407389ee) (w 0x12ae29f84aa8d3b 0x169a29fc5470abd 0x5a4348455f8242 0xc62a180308b4f)) (q (w 0x5c4348c4510f9d 0x1d2c1cf82a88d47 0x21b433386628553 0xf5407046638002) (w 0xf5629c875681c3 0x1d54331800107ee 0xf561ea87548ccf 0x1a1212cc2590ea1)))))) (q (q (q (q (q (w 0xf42357c6890a82 0x299c33146678cce 0x1e0c29c87848d73 0x1a2c29c86888d77) (w 0x159442e8b728d87 0x1dd44e884ed0af2 0x55c08985390d92 0x9c27986670d76)) (q (w 0x198c0af80010d86 0x522b2c6b906aa 0xbfc00ac365002e 0x115c19f83430646) (w 0x1dc4ae8579033a 0x1ddc05989d1074a 0x15943d786ad0d96 0x1aec361802709e6))) (q (q (w 0x44c33383550002 0x198c0af815702ba 0xd0c00a40178d72 0xe9405b897707d2) (w 0x1dcc354830f0342 0xd5427686870f3e 0x15ec41385790166 0x564e8857d0bb2)) (q (w 0x1dbc352895d0d05 0x217400a8385061e 0xd5405989d10af2 0x2de27686c6802b) (w 0x540d0c4ed0f01 0x5740898667016e 0x1ae4331815f02ae 0xe9403b819c802b)))) (q (q (q (w 0x1ffc2a086af0d4e 0x57c0ae811306aa 0x1de00b86b90cc6 0x57c1aa87ff04b1) (w 0x1dc05bc0170cc6 0x676123871080ef 0x540ce80770341 0x1c9a00ac4f30cce)) (q (w 0x18c10382130562 0xf9c481807100ca 0x8c17d83690822 0x13bc42e85d904ae) (w 0x219c3b885790afa 0x1b1403b89450602 0x8bc3578b910d4e 0x574089866706aa))) (q (q (w 0x198c0af8157029a 0x542a080170d72 0x8e00b87ff016e 0x231c031c2bb13b9) (w 0x19e2032c0170046 0x1940b58277058e 0x5425a801713a6 0x1d542a087510046)) (q (w 0x1ae41aa83c30002 0x5aa00ac66302be 0x25d402c8831037e 0x19640bd835b0406) (w 0x22a00bc0150cc6 0x7c00b8355042a 0x6d40704017802a 0x54404801710de))))) (q (q (q (q (w 0x1cb2000c0010cb2 0xc6200bc72b0a72 0x5405640238b6a 0x41c29c86c880cb) (w 0x5c47086bb0172 0x40b5883103b2 0x202408d80e10546 0x19404586510cce)) (q (w 0x1944048021002a 0x7e40b54001802a 0x5440486630002 0x1504362400180ca) (w 0x45c30440158d92 0x60008660802f 0x8639385410e55 0xf42000c4e70001))) (q (q (w 0x19602683db01c6 0x1b6c43583b10dc9 0x1de0ba816a80e3 0x22e34f80750e0d) (w 0x147a056c14f0305 0xdc09080b780ea 0x1d14369869902e2 0x386380874b0e9a)) (q (w 0xf82071c63f0db5 0x1de43ae8789041e 0x11d437e410784fa 0x46e29f87a6822f) (w 0x25a0bdc57f01f5 0x354074409784ce 0x6765cd847681d3 0x1afc39b812d0cfd)))) (q (q (q (w 0x6bc2a940bb8176 0xb7c0c0852104e2 0xc2406e418185c2 0x20c03e889e81bb) (w 0xdac1fa41a184d2 0x1b4c12a86b6835f 0xa40f184b6837f 0x19c4334870c83f3)) (q (w 0x1e82107c70f0d62 0x95639d870d1172 0xcaa12bc4eb1411 0xa9414a4271861e) (w 0x2cc58386b284ef 0xb7e31e871f052b 0x20421482590045 0x3e2011c20f061e))) (q (q (w 0x102c2bb40f989ba 0x9da107c3d90bee 0x1ada12cc3cd0ac2 0x3ba13bc72f0232) (w 0x19c2077c03b0ac6 0x2042bf8703128a 0x2312170c40b07b2 0x15e42d68af5127e)) (q (w 0x1c0217dc57b0ab6 0x123431842ff8002 0xcec24d87508603 0xd240d6431988f2) (w 0xc142c3856c835b 0xddc113800700ce 0x1842b8809b013a 0xe9407e895d0af6))))))) (q (q (q (q (q (q (w 0xc2b8809c800f 0x133c07e80070af6 0xe13583a500ea 0x1e3a003c23d0b91) (w 0x962030c7650236 0x4e434440678172 0x12e41bf409b8f1e 0x11ba04ec5e50b3a)) (q (w 0x10fa08dc3150636 0xe7c20742278a7a 0xc16407832e84b3 0x17a191c8db08ed) (w 0xe3c35e432b83b2 0x1b82197c5c70f0a 0x1b6a19fc685004a 0x1de43c6876b0be6))) (q (q (w 0xe9c39e43438cfe 0x2f2a1aac7370cea 0xda601d85430a7a 0x17bc2f285c10a31) (w 0xd2e42f834a86ef 0x1e3a1c2c14b165d 0xe3e38486a10f9e 0x1d4213826b105d)) (q (w 0xf0e0f183a88763 0x173a1f3c3b913a9 0xe4c20783df0682 0xf6440382eb050e) (w 0x774137805e850f 0xbf41cf837084df 0xdf42ba80dc87bf 0xfc41ec85370baa)))) (q (q (q (w 0xfa61d2864c81bb 0x1ee1b6807b05c5 0x18e2171c3dd0725 0x53c00c43f183ea) (w 0x53e265845c8033 0xdc2208c2bb088d 0xb943534371883e 0x1ab42a185470d56)) (q (w 0x17f41a8441f8a7a 0x14ac57043518c52 0x1a7a213c5a7051a 0x17f406685f1016a) (w 0x1d4c20d845f02c2 0x2d605581130cd6 0x131a214cae3147d 0xa7c21fc16b09ae))) (q (q (w 0x1d9222ec645030e 0x140a22fc689004e 0x8942bd84430f8a 0x132436980f71056) (w 0x131c00f81030e9a 0x117414f81d709d2 0x1d54179811304ba 0x1a6403c84e10dd2)) (q (w 0x1d1c15d82ef103e 0x3de05580010e02 0xbf42a183470fa1 0xab43a2874b15fa) (w 0x22940a68605143a 0x1d3410384cf0da6 0x75c2748851003e 0x1ba403c845d01ee))))) (q (q (q (q (w 0xbbc12e881f0d32 0x1c0415d82f30226 0x13843aa80010e8e 0x135c51940f78332) (w 0x7d40f781e902d6 0x28ca07bc2bb01ee 0x1b4a221c1f50576 0x44c3a3800105c2)) (q (w 0xb84066840085c3 0x21b418080ab01be 0x136451a81f301ee 0x7d415d82390542) (w 0x7bc0b58443033e 0x1e0c22f802285c3 0xe943d087650dca 0x9c3e340238e8e))) (q (q (w 0x94c357822f045a 0xf740118753041e 0x1a640c5894b159a 0x55c0a6815d091a) (w 0x43a380f705c2 0x7d451a811303e6 0xa8405584d9033e 0x7bc0b584430472)) (q (w 0x8e0e883390576 0xbcc0a688f30561 0x150c1c941ef8576 0x7bc53187550e96) (w 0x8f446183dd01be 0x44c21382351126 0x67c214881f05e6 0x8c1778001025e)))) (q (q (q (w 0x4bc27a82bb01ee 0x66407b80010046 0x1c3c2a387088047 0x7be20f86a081ef) (w 0x6e4504850b0fed 0xaec0d982ef02d2 0x1dfc1e1867c841f 0x1354543422d8db2)) (q (w 0xaec00087f70366 0x8d615d88828367 0x1742170c1b3041d 0xb840b482bb02ba) (w 0xaec0a285d085c3 0xf74154430182d2 0xb843a381b91296 0xaa612e82350226))) (q (q (w 0xaa615484c90fed 0x156c58d84e9162d 0x20401280fd0af6 0xaa438986e50d12) (w 0x83c3a3825d0512 0xc0401180010dd6 0x212411a81590226 0x11da0d9c20f0366)) (q (w 0x6cc01181a30a46 0x4270821e841f 0x138c19a80e0846b 0x30fc0af805500a2) (w 0x59c1198a4705e2 0x8c00086eb046a 0xb9415d820f0a4a 0x8d6140824481c3)))))) (q (q (q (q (q (w 0x7fc288842b02c1 0x5ac1c0818d0322 0x111c06f806b046a 0xaec10780e10542) (w 0x534458406b8366 0xaec3028909088e 0x53415688b081c3 0x83e15d86050ba2)) (q (w 0x291c1788149187d 0x38410781670466 0x38617282bb0a4a 0x5344eb89090801) (w 0x181407084d90ba2 0x8c15d800100d6 0xf9405a406b89c2 0x18cc1d088810d3e))) (q (q (w 0x10341368494816b 0x1d1c05a87510a8e 0x1bac3a5811308f2 0x18140a6890909c6) (w 0x7fc0ec85d105ca 0x6cc150816b0702 0x1ac4c7894b0046 0x2d615d84e10002)) (q (w 0x38633f83a90db5 0x1a3c37083a10819 0x157c337420f8752 0x8b4107866b0d0a) (w 0x3840ab80d0841f 0x44c4a58479041e 0x1bac15d898f0ba2 0x2d40c583d105ca)))) (q (q (q (w 0x401187470542 0xe040ff81d90576 0x6cc035898f02d6 0x1e2c0fc875c816b) (w 0x1bbc3c387090cfe 0x275c05a40e18c6a 0x4270806b1186 0xbcc5ed88ea80d7)) (q (w 0x1a4434040b58002 0x19ac34486af04da 0x166c0fcc33f004a 0x94c35186dc841f) (w 0x1a3c36686e10dca 0x156c12e8b1a846b 0x73c2bd82ef02e2 0x7e410780fd03b2))) (q (q (w 0x129a0e7c001046a 0x157427e849d0992 0x78c2bd857d0f8a 0x1c2c07e84510a82) (w 0x23d438986710e1e 0x62c11a81cf14ae 0x2d4089814d0dd6 0x1ac01182bb0e8e)) (q (w 0x239c38140b58002 0x1a4c385845705fa 0x1ac3a38a5711ea 0x40118113016a) (w 0x1d34589838681fb 0x1bac08980b501fa 0x40a6818b0046 0x23aa07ec14d0da6))))) (q (q (q (q (w 0x2d407e82f10a92 0x1ac01182bb0002 0x8cc26384f4816b 0x3f617888eb047a) (w 0xaec00080b502be 0x407e40b580d6 0x102a07ec06b0576 0x7e615081cf8156)) (q (w 0x1d9434d8afb0d21 0x83e3b087030ebe 0x91626b8219098d 0x62c07e81130b35) (w 0x1ac01186eb046a 0xe3a154c0010e8e 0x27a43c3878b08a2 0x83a170c86d0f1e))) (q (q (w 0x8d4154803712c2 0x2d443680230dd6 0x83e000874700d6 0xaa646184c509e9) (w 0x1c3a180c00100d6 0x16943e2885b0ba6 0xf7418b86070c02 0x764177825d0602)) (q (w 0x44c53182bb041e 0x2d4170886d01fa 0x1ac01186eb046a 0x7e410380010e8e) (w 0x44c15d818b046a 0x8c375886d01fa 0x43a3806b016a 0xa84081833883f3)))) (q (q (q (w 0x4154420f8576 0x44c531820f05c6 0x8c37582e110da 0x43a3806b016a) (w 0x103a107c1f901fa 0x7e40a4820f0c6a 0x43a386eb05c2 0x21b407e811314c6)) (q (w 0x2d601180b500d6 0x6cc01187ff0345 0x115a05ac0b501fb 0x1132001c0250006) (w 0x7fc17781870326 0x201c03841f98576 0x93c11285a30d1e 0x5b4234844c80e3))) (q (q (w 0x2ac46183dd00e2 0x44c12e8893047a 0x1c60af816b0292 0x21c442882e300ed) (w 0xf6a0ffc40b0156 0x21b453181ff039e 0x62c0fc81b300d6 0x52400080b50226)) (q (w 0x17f20a9c15f02a6 0x8ac2118303013a 0x1b9436d826b066e 0x14402a81530d1e) (w 0x1d4c4368071148e 0x62c0fc816b048a 0x44c0af814914c6 0x1d1c03580b505fe))))))))) (q (q (q (q (q (q (q (q (w 0xbba028c1b30002 0x5ac02882030a92 0x6cc01182bb03f2 0xc33e4051816a) (w 0x30843c14003899a 0xe00180558d12 0x19ac4d980250b31 0x27dc00140718d3e)) (q (w 0xc2a180548007 0xe441d286e48007 0x64422640558b0a 0x1b6204ec205030a) (w 0xe4402a85a31886 0x274177825d049a 0x1563a982bb0002 0x1a3c37282530765))) (q (q (w 0x61605983b082a7 0x94038866d0d12 0x1541168153012a 0x13a43a9829f07ae) (w 0x1ac0d98747040e 0x3f40288113016a 0x8c37582ff02ae 0x156000814d0316)) (q (w 0x93c0b687e10899 0x1ac04e82ef04ba 0x5340c580fd00a2 0x156c05a80230366) (w 0xa8405585b90af6 0x43a382bb00aa 0x233202ac2ff0226 0x1b9412986d90ca6)))) (q (q (q (w 0x1d4c47680550d1e 0x1d1c0a6818b09d2 0x3f405a800100d6 0x1b6c3ed847080ab) (w 0x153c18b40958dca 0x1e455c409d874e 0x2743f241538d42 0x17b44038153062e)) (q (w 0x1d1c04a860507b2 0x298c028811305fe 0x3f4035805510da 0x164c1568160812b) (w 0x13a402a8051012a 0xc0384095816a 0x1d1c27487530686 0x298c08980b5087a))) (q (q (w 0x1bac00087bb00d6 0x58406b802305fe 0x14402a809501da 0x25407681610b26) (w 0x1132001c05100aa 0x1524028c46902f2 0xbc417988eb031a 0x403580b50006)) (q (w 0x1b82001c0230576 0x27cc02ac4fb0646 0x1041b183370c6a 0x21b40d180ab0dd6) (w 0x13ec2a386e080d7 0x18d44f980e100aa 0x138c02089810672 0x764375874700d6))))) (q (q (q (q (w 0x44c52380010156 0xbc40a2815902ba 0x8c15d81b3103e 0xd42020c0fd0006) (w 0x1562a385a90b1a 0xd42035c26d0b2d 0x1b8436d85470792 0xc411640718cde)) (q (w 0x138c3a9868907b6 0x19b4040806b09d2 0x1bac00080550ce2 0x2d9a018c851040e) (w 0x4018870f067e 0x16dc33f40318dd6 0x403880310e12 0x2602018c1d90dd6))) (q (q (w 0xc41648239149e 0x5640a2804110a2 0x291c178811302ba 0x6cc0018613103e) (w 0xe3a382bb0046 0x1d9a018c54706d1 0x14ec34240418c06 0x14ec38740558d16)) (q (w 0x1ae01d80010e2a 0x1c601d89690a89 0x256373853b0dc1 0x1c4a04ec0750d31) (w 0xec000870f0a82 0x1e1c29e879a816b 0x1ab429c86aa81af 0x38601d886902ba)))) (q (q (q (w 0x3f6345853d0cfd 0xea0a9cac90075 0xc43c4416183de 0x1c2429e87148063) (w 0x1d1a0bcc03b0002 0x130c22584e50712 0x183c2c788a30872 0x18942c8855b04a2)) (q (w 0x5e42b9818d82e2 0x81c43484e301ae 0xec018866503b2 0x166c04e87008323) (w 0x57408981d90002 0x61433e41b38076 0x94335866d0d12 0x70c00081b311ea))) (q (q (w 0x55c0ae82e50406 0x81c36988f30076 0xbc20c2c03b029a 0x2e8c0c88185167e) (w 0x61601d820103f6 0xec0fd8201167d 0x1c5429c87128367 0x1b0c1d48075039f)) (q (w 0x53402480e10ad2 0xbc401d80010226 0x80c0c881850366 0x9320c2c1d90076) (w 0x7242c8855b013a 0x43fa4191804a 0x7be0c2865e8367 0x8741408ad317b5)))))) (q (q (q (q (q (w 0x7e601d80010cae 0x57c00a86090d5d 0x227401d811302ae 0x40fc802104a6) (w 0x6140ec81c30076 0x2f1447541f983de 0x7fe01d800105e2 0x57c04e83a90d5d)) (q (w 0x2d40ff811302ba 0x13940ec803b04a6 0x7e400185270472 0x7e60f781850076) (w 0x8cc0d9841103fd 0xec0fc814d05e2 0x275c29341b383de 0x21b432b803b0002))) (q (q (w 0x6160f781850366 0x8cc01d8001043d 0x13ac00187f48367 0xec17780010366) (w 0x133c35341b3830a 0x6460c8802503c6 0x38401284cf039d 0x44c00085690d86)) (q (w 0x7be01d815f029a 0x1ac04a819100a9 0x5340af81ef0092 0x1ae089803b02ba) (w 0x9413a833301f9 0x9f4267801f006e 0xce413a419182f2 0x38c0a480fd0052)))) (q (q (q (w 0x21a414481610322 0xbbc12e806b0226 0x81c01d818505e6 0x35a071c01f0366) (w 0x225c0b880d789c6 0x1ac434817901c6 0xec17982ef04ba 0x1ae0d98185040e)) (q (w 0x38e3cd853b0f29 0x73a07ec4b5043d 0x12a20a4c03b0002 0x14f439641858b42) (w 0x410d41918e42 0x1ae03582990076 0xec434820114b9 0x73e27088688367))) (q (q (w 0x1844189844f1755 0x1d4c10882910b62 0xc401d82e9039e 0x54c0c881790546) (w 0x24cc4f340318366 0x16bc410855b0c4a 0xec10882910b62 0xc42b981cf82e2)) (q (w 0x644151817910d2 0x21a406b81b302a6 0x35e0e18aca8063 0x5ac0fd850f05dd) (w 0xc401d886908c6 0x7ec0e5403181ae 0x35c01881b302d6 0x4843a540318076))))) (q (q (q (q (w 0x5ac0e0887281af 0x574578898b1062 0x54e21e80310076 0x4146887d1109) (w 0x73c38041798076 0xa8c00081790ae6 0x1c6411d803b05ce 0x9405b415382a6)) (q (w 0x524361856902e2 0x44c02480e1029a 0x54c17a40b78076 0x38601880b70076) (w 0xbd415a82b70779 0xec01880b701c2 0x12e025803a82a7 0x1bc025809d0ad1))) (q (q (w 0x7342c8855b049e 0x64c5a980410052 0x1a74361817115e2 0xbd412e81530292) (w 0xec05b80e1056e 0x1d32014c0310386 0xf54014804189c6 0xec0af88308053)) (q (w 0x5ac0e08b348097 0x12e01880290096 0xec0af819707a9 0xa602580310052) (w 0x574024887d0345 0xec00082f305de 0xa601480310386 0xea025c0750d29)))) (q (q (q (w 0x5c438040b785fe 0x10601d80010082 0x4dc3a28ac10e91 0x18742b9843911ce) (w 0x1d3c3a681c70b1e 0xc40ec84e30082 0x21ba014c3d50052 0x5a40b28beb04f6)) (q (w 0xa42018c2e50002 0x1061088a850c1a 0xa4172802b047d 0x274c0d140e18076) (w 0xec2758002826f 0xec33280288293 0xbbc0ae828c82a7 0x5e601d800105e6))) (q (q (w 0x6464dd803b05ca 0x34c00b8b2b0da5 0x19dc35b8719008a 0xc0c881d90406) (w 0x14c41fb83fd09d6 0x10fa00bc1c30076 0x54c00b848b00d6 0x5e01480e10642)) (q (w 0x11601d814d05e5 0xa401d81c3026d 0xec0148a9d002e 0x5c0e18ba4802f) (w 0x1c9c2a38720802f 0x1b142a386be8053 0x1b3c539804a80d7 0xec00080210dfa))))))) (q (q (q (q (q (q (w 0x15401280948043 0x12e1638506804b 0x1e5202ac2110319 0x1d82070c7870a8e) (w 0x260209bc75d0a8e 0x2b9c02a41538386 0x114a0c6c0170dba 0xa5c2d986990afe)) (q (w 0x78c02a41918162 0x64436286c10cda 0x5c10884e3031a 0x57c02282ef0512) (w 0xec0a982f302ae 0x278401083a8831b 0x63400b86730d9e 0xbcc0af80450226))) (q (q (w 0x13843a9803b02a6 0x54e27280028043 0x5c32d803b0042 0xec00087010e9e) (w 0x15424c80408043 0x1d3c38c874d02e2 0xaec15180170ea2 0x138c05b803b0042)) (q (w 0x197c00b86590ae6 0x866268017802e 0x8403881530cbd 0x129423b40218076) (w 0x38c03a83868083 0xea012c025012a 0x2784220405582a6 0x1b4a038c03b0002)))) (q (q (q (w 0x61204ac25d1402 0x62c3a381570546 0x1d4c108800109ca 0x9402a807109c2) (w 0x44c02484e30d32 0x840a6815f13e6 0x12dc1c640e38076 0x76419d863702e2)) (q (w 0x142c28482ef0862 0x9427287470a5e 0x27cc20d81130092 0x54e01d814d02be) (w 0x25428888ef05dd 0x10ac23b84890a46 0x70c4f980e302a6 0x4272818b0e8e))) (q (q (w 0x13843a98211002e 0x1a64012805500e2 0x57c0a6804909c6 0x88401081130076) (w 0xec0af814d0386 0xec00087010042 0x962a086a68043 0xf542a084870ea1)) (q (w 0x1aaa02ac46b0eaa 0x8402a4025804a 0x15400b4021802e 0x2614029800c802f) (w 0x262c4ea8433086e 0x5c14483b902ba 0x1d2a006c03b0042 0xec1728017979a))))) (q (q (q (q (w 0x2c417d4021801a 0x34010865a80e3 0x136a006c00d047e 0xbbc461823d0292) (w 0x1544ee40218076 0x2d2c010823f02f2 0x119a010c03b05de 0x1bac0c9802309de)) (q (w 0x12c4547803b001a 0xbcc21682ef0ffe 0x8e11f80210076 0x443e80550349) (w 0xec179815d05de 0x93410382b1047e 0x1d4186857b0ab6 0x941298015045e))) (q (q (w 0x841fb8023016a 0x11412e815d02ae 0x8fc01d82ef05e6 0x540fa8658802b) (w 0x5601d800d0dd6 0x2b6c0b582e50a0d 0x34375801503d2 0xb9432d40218076)) (q (w 0x52011c03b002a 0xbec38c402589c2 0x44c144809d0a1a 0x9409782950ea6) (w 0x8c0ab801505de 0x34375802105e6 0x8605b80ed0076 0x1a7c16f82fb08a5)))) (q (q (q (w 0x1c1c35e808b0e3e 0x23b4076803b0002 0x7a4012812f0ea6 0x2c00a8a730042) (w 0x5ac01d800d0dd6 0x54172804b15b6 0x196c01d800d0dd6 0x2e01d801505ca)) (q (w 0x1bac01d8a671079 0x86011800b001a 0x2fa005c00b0da5 0x8c010800b029a) (w 0x5400686eb15b6 0x10bc00a400b8076 0x12ec37540218076 0x8e01d8015001a))) (q (q (w 0x10ac27184650a21 0x3437582f115b6 0x14bc01d801505ca 0xb9401184d90cb6) (w 0x66c010803b002a 0x2e00686eb0016 0x16cc2bf89a714cd 0x1d4c10882a30522)) (q (w 0x5ac507811309c2 0x7c00582c70596 0xec02a84e50e8e 0x18d448a8136802b) (w 0x540708623007e 0x16cc2ec857f134e 0xb9415182910b62 0xb2c0b58a0f0226)))))) (q (q (q (q (q (w 0x2c163800d0dd6 0xec272874709c6 0x13843a98211003e 0x2c15d871900aa) (w 0xec00087010076 0x62c0388452802b 0xa4035862302c2 0x192c4e7815901ee)) (q (w 0xb3400686eb0002 0x8601d800b0576 0xec31189af02c1 0x8c1f3854a8047) (w 0x1d1c507808100f2 0x8e01d800109ca 0x5b401188590e31 0xaec151801503ae))) (q (q (w 0x139427087530042 0xb2c0b58a0f085e 0x2c163800d0dd6 0x1c0401d805505ca) (w 0x1bac2c5803b0002 0xec00582c7001a 0xec54e800a802b 0x54031800a8043)) (q (w 0xf54005c03b0042 0x86005865e802b 0xec0fa85d70029 0x5a006c00d0dd6) (w 0x8400680490016 0x5ec1ec400b802a 0x5649b85d0801b 0x1d0c39d814f0e79)))) (q (q (q (w 0x2c01b800c802f 0x86072872e801b 0x8e005815b0941 0xeb2012c0bd00f5) (w 0x177c10880ab0212 0x8543a240298016 0xee00585de806f 0x13b43a940458156)) (q (w 0x12e10c87528093 0x1d4a02ac4d70ea5 0x12d426d4063898e 0x1c600582dc80d7) (w 0x141203ac00b0a01 0x2c27e407b8016 0x25600584fe8117 0x146a04ec00b093d))) (q (q (w 0x2c29040b18016 0x2de005849c816b 0xd3a05ec00b0a39 0x13a43a940bf8016) (w 0x38e005838a81c3 0xe4a072c4b51121 0x2c1d640f78016 0x4be00583b28213)) (q (w 0xf2209bc00b0b99 0x2c1e541498016 0x54e005845a829f 0xf3a0abc00b0799) (w 0x2c1e941598016 0x57e00583d882b7 0x19720b0c00b07dd 0x2c1fa41798016))))) (q (q (q (q (w 0x616005840882f7 0x25f20c5c00b0815 0x2c525418d8016 0x65e25a8a1e8323) (w 0x10920d9c00b0831 0x12d44cd41c18016 0x72e5148752838f 0x2b820e7c4b51411)) (q (w 0x2c14941e3896a 0x7be0058a4483d3 0x12120fcc00b0905 0x2c24a41ff8016) (w 0x81600588f68403 0x17a2107c00b0979 0x2c27c42158016 0x86e00585288433))) (q (q (w 0x14d210ec4b513a5 0x2c236421f8016 0x21e00580868443 0xbaa0f2c00b03c9) (w 0x2c16242258016 0x17e005805e8457 0xfca116c00b0bb5 0x2c1f0422f8016)) (q (w 0x8d600583068467 0x159a11dc00b0cf5 0x2c145423d8016 0x3be25a80ee847f) (w 0xdf2033c00b00cd 0x2c0d642458016 0x9360058412835b 0x6020d7c00b035d)))) (q (q (q (w 0x2c12a41818016 0x956005831884a7 0x9ba136c00b0655 0x2c143426f8016) (w 0x37600580dc84eb 0x96213dc00b06ed 0x156c0ac400b8016 0x9f60e0874a84b3)) (q (w 0x57a140c3e30381 0x8ba143c3eb0bea 0xa2627788ab1356 0x2154145c745061e) (w 0xa36472819f0e9e 0x28f451088e50515 0x7e42fe83548517 0x5d415042938292))) (q (q (w 0x5820bac169034a 0x35407541db83b6 0x35e06b8698852b 0xa664d9882702b1) (w 0x5dc0f8803903ad 0xac628a81c08553 0x384468833b06cd 0x1d2c45587470eaa)) (q (w 0xade24583dd07ee 0x1082162c0e10bb9 0xadc4c642c7873e 0x25e215bc5730916) (w 0x160c2f0861702fe 0x6cc08d837305ee 0xc24307887f0c42 0x5640b0843901ee)))))))) (q (q (q (q (q (q (q (w 0x1d2c3a681310382 0x138c11486b70e5e 0x1fdc26484f70926 0x122c1ee83fb07ee) (w 0x263415b821d0782 0x4c405f411b8916 0xf741fb86b70e96 0x5fe0da81c68263)) (q (w 0x73a08dc2b70236 0x1d020d9c1690582 0x5a4515409b8136 0xe7c0a741cf82ca) (w 0x73c26f809b0e96 0x122c29684c90e8e 0x44c43780bb0fde 0x2ee0fe82c48137))) (q (q (w 0x1b4c39781270e95 0x5fc05d809a824f 0x1b409686768137 0x2ee1ad806d8e5e) (w 0x2ec25781fd00d9 0x122c298886f0136 0x6ec162406d8226 0x95a036c17f00da)) (q (w 0x1b40da848b02d2 0x44c43788be80db 0x2ec219406d80da 0xb9408983b9086e) (w 0x1adc09486988137 0xb9404d80bb8e5e 0xc9c56087448137 0x58433b862103fa)))) (q (q (q (w 0x1cbc3a681390872 0x1d2427182290e96 0x6d424581cb05ca 0x1d1a094c11b00da) (w 0x138c015874d031a 0xff42198397076a 0x72c09487490136 0x122c089806d036a)) (q (w 0x84430f409b8236 0x1d3438c843902b2 0x132424584e30452 0xff4094cacf0a66) (w 0x4e6168848b0396 0xb4424581290395 0x1d3418781fe8253 0x72c0de87490452))) (q (q (w 0x30408d82d10916 0xcec1ee827c8183 0x4a409c809b0182 0xcec05f874a8183) (w 0x254136844f0966 0x1f142fe872f04ce 0xf7404d81590292 0x14b4264853107fa)) (q (w 0x3043aa848b05a2 0x10b420040318062 0x7ec2458531095e 0xc408d82cb10de) (w 0x4a605c803a8183 0x190430c824906e9 0x97c131856b0ab2 0x5c40ee8b5a8273))))) (q (q (q (q (w 0x124c02f81990dd6 0x4e40ac860f0352 0x14b426484bf0416 0x144c24987190582) (w 0x183c04d848b0352 0x1d3a02fc15910fe 0x1ffc27b805f0872 0x1c5a02fc0c10e5e)) (q (w 0x6cc08b82a3048a 0x1d3208bc48b038e 0x26c123811700be 0xa9410c405f8182) (w 0x2a605486c10e72 0x158410882a50521 0x1cd208bc05f02ae 0x46c06081170252))) (q (q (w 0x1ffc315411780be 0x6d4245852d0992 0x56443f80a9022e 0x304018805f0422) (w 0x138c0bf405f8236 0x914397405f80be 0x30404d8573117e 0xe0c127409b80be)) (q (w 0x1bac3a385a502e2 0x7b44558157029e 0xac070874d02f2 0x1d241148755117e) (w 0x17c0e580c10236 0x14b4264853107ba 0x1004245809b0546 0xc404d82a30a62)))) (q (q (q (w 0x32018c48b0236 0x1d2a02fc1190166 0xbb204dc6d3188e 0x2a610182851002) (w 0x2a4060c1250e95 0x1b404d82cd0226 0x35c000870105ca 0x26ca036c6d3024e)) (q (w 0x1b22054c36b0696 0x134a06bc689025a 0x31426081e90462 0xa1c3a741178426) (w 0x36442a8a770eae 0x5ea08dc0ab033e 0x18ec07b41258996 0xdac0bc41298382))) (q (q (w 0x2b6056816a8273 0x8a0a7c39f0755 0xec38c402383ce 0x5fe27183ba82f7) (w 0x41e3178129020d 0xc3c125896d0b8d 0x56c3a4855b10ba 0x5ac15682bf02b2)) (q (w 0x5b453b874f117e 0x1c042718177033e 0x4b422a412989e2 0x6a63978a1d0d6e) (w 0x171c3a7830f0e89 0x1d220d9c0ab10aa 0xf743a787450272 0x56a09cc2bf02ea)))))) (q (q (q (q (q (w 0x284a0bac1b310ba 0x1d240b581910a56 0x7c3a78a1d0e8a 0x5d409c81bb807e) (w 0x5d41ed8747007e 0x1cba01fc747007e 0x764278870108aa 0x67c01f812903ae)) (q (w 0x432094c0030e8e 0x71e08981bd82ea 0xfc0e381290ea9 0xce43a384e3033e) (w 0xfe375819f007e 0x432094c1750221 0x4a404681450236 0x67c47280010e8e))) (q (q (w 0x9cc30d408d807e 0x215c1798103033e 0x67c61d411b83ea 0x41a08dc11b1592) (w 0x714089814d07b6 0x40cf829d135e 0x46c472816b0572 0x11f43a74107856a)) (q (w 0x19dc3a8819f0692 0x41c0ec884b0e8a 0x46c01c88e5056a 0x65a01cc03f011a) (w 0x74417782f30206 0xe6000808d0072 0x1d24265836b047d 0x81c0ba875707b6)))) (q (q (q (w 0x138c3aa81750542 0xfc472819f0e8e 0x91402381a8811b 0x99c0dd8191057a) (w 0xf6c3a287490e9e 0xa8c00f8a1d0e5e 0x1c043aa819f053a 0x239404684f109c6)) (q (w 0xfac22240478072 0x9143a187350d6a 0x9143a0408d8546 0xf6c08988c1011a) (w 0xaf4151829d021a 0x55c2e08070811b 0x14ac0ec82928207 0x5ac531817703ae))) (q (q (w 0xb54240813d0276 0xa740868113011a 0x91400b408d8546 0x298c0b5852b00c2) (w 0x67c089813b019e 0x239424080c7021a 0x41e00b874080c3 0xb5c038826701ad)) (q (w 0x1c040ab85c1020e 0x5dc0eb852b03b2 0x5ac03082a9033e 0x5d4496824480c3) (w 0x63c39b40719182 0x16fc1cb839f0d2e 0x4c0d040d78756 0xc2c11e832d0652))))) (q (q (q (q (w 0x172c0a9808b05f2 0x9a413081630c32 0x5643e2849301ae 0x5c26581610bb2) (w 0x2f41ee831f08fe 0x1d0439d84cb088a 0x1c439886ff0e86 0x88c21e815b1082)) (q (w 0x67c3a388e500c2 0x1c0412c824e8027 0x4a4460806f02da 0x1d2a00bc19f0e8e) (w 0x1d5c3aa88c1029e 0x1e0c103890880c3 0x113c380821f0212 0x1d1a038c299089a))) (q (q (w 0x1624234406180c2 0x81c22682a10202 0x1c41cb8add0212 0x6f2038c747019e) (w 0x1d1c0308071028e 0x1860eb8167033e 0xcbc132830f0f05 0x3bc2c0825308aa)) (q (w 0x2ac06680c70226 0x56c42e8111021e 0x182038c1570b82 0x67c3a3807100de) (w 0x5e00b81d703b2 0x5ac0bb8a6f0899 0x23940468013002e 0x4e01f8039008e)))) (q (q (q (w 0x1ea00bc47b03b5 0x57a01cc37f105a 0x241af403f84b6 0xe2778002808f) (w 0x6600c89c90159 0x1b4a00ec1b70039 0x18634c872f023e 0x1c613a826f0ab1)) (q (w 0x1ee1a6841d0651 0x23614d880f0c59 0x2cba056c7b70475 0x439940bd827a) (w 0x33e000889c819b 0x4a06bc4e7077d 0xaac10740138516 0x2a14308816081df))) (q (q (w 0x113427182788203 0x1d340bd80e0820f 0x46e3a28397045a 0x17ec3ab82a7041d) (w 0x46e38c872f0236 0x226c3ff88a90129 0x81c3aa844d089e 0x5b4084875109c6)) (q (w 0x7240e682db03c2 0x5240b086471042 0x43400f8b2f0dd6 0x444369411f8226) (w 0x944022806f0102 0x116108816d04b2 0x1134456804103ad 0x1c040708045020e))))))) (q (q (q (w 0x261c02140418e32 0x9ac45f869907e2 0x1cba022c75504ba 0xa8c153869904fe) (w 0x11457a8a0b00f2 0x67419884cb04b2 0x1ffc23084a30eae 0x11dc23c8755089e)) (q (w 0xd24011872e820f 0x1a6450e89af0e8a 0x20403c86d3114a 0x26bc4e380428047) (w 0x2bd409788bf0d32 0x138c3aa821104b2 0x30c2ff82968087 0x22941b188ed0e92))) (q (q (w 0x1244021803d0662 0x5944ee802308ee 0x1c64108875108d2 0x8e22784e3003e) (w 0x239c3a580c1058d 0x562021c03d114a 0x10c02280950f8a 0xc419d87570996)) (w 0x8c08381a5151e 0x1134271844f0eaa 0x1c6402081d503a2 0x23848e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,139103724642491),(3,139102986379445),(5,544988887064903712),(6,355810211233259546),(7,53198934889711963091353740),(9,5030609566527761580877169369702446),(10,1013416031648219289),(11,563013182924087399),(12,106114617417881),(14,1278093),(16,105563586043937),(17,8523233527799489421367),(18,856757880895007686586643243027),(20,48362899488774979590750263),(21,16175079502),(27,113259361722383),(28,36573843362474465589395478),(29,63225878470682),(31,47834259308566),(35,8265082710605039870089),(36,1499250),(37,102816485367922),(38,120409006784668),(39,114910240563337),(40,9150666051476314767528),(42,139104664068210),(47,3357663241522982936605),(48,105563720712225),(49,16376021106),(50,120409208340638),(51,50032141623325),(53,136355884990579),(54,1139543211909562401),(56,1967619060520045218664445557080089),(57,126456119107681),(58,1693419988130136120),(59,1139531664017686696),(61,7018540696129529434651006299881542),(63,83569393803297),(67,409860003831472150),(68,716156463123382358),(69,1693419988130267224),(70,7083910055710064762911),(72,66801121378429599340478600),(73,1013430325165146267),(74,1693419988130267192),(75,96718677800160054364004384),(76,105563720261665),(77,123155906789409),(78,1657386792527724592),(83,534854781291855223646099546248),(84,34760011924706101771321366),(86,10588976087196683132960),(87,788217356233130129),(88,1711436585663037532),(90,1711436585126035516),(91,1657386792527921200),(93,105563586494497),(94,788217356501598353),(95,1585320401323032608),(96,123154966257695),(102,100611824230464),(103,106115355795616),(107,14564122776),(108,102815008776220),(110,309514328670817695982334222362),(112,1892466),(113,17594266599438),(114,1139547060871479411),(115,8117288054694580748432),(116,544759510679549847462653173908),(119,68723436396570),(123,53332488683552),(124,27808651527870649867649046),(125,1288047087694594062),(126,100067639189619),(127,1288046537603203086),(128,517972787999858726),(129,35738154893360),(130,1704014),(132,30790016974870),(139,61816606602597340968607646540515205139),(141,37388716033254307172496740935618740246),(143,38385251582596810179346528713469861910),(146,37783396492984790827851801),(147,123158188507169),(152,106394807174004589049020481),(154,103367400792108542871592982),(155,27506272499040244306853919),(156,5132029051556316245055612178554967),(164,413),(171,432),(172,420),(173,416),(175,428),(176,424),(188,481935743771099215),(191,127008627171542),(192,960756330244797690802749276192),(193,869290946961080477),(194,3959832602),(197,17594266632214),(198,4243215057748501389391),(203,6936818046562150334579),(211,1523886),(214,13577312604387052888081),(215,36574286205931623916429337),(217,856725236946831424957145047127),(223,86871888756769),(224,53332488618016),(233,100067437764751),(237,63229167231079),(241,626472622134709627167352127603),(242,56628540203022),(247,409871001766641678),(252,35738154827808),(256,3221610534),(258,3579078226246335963158),(260,17833685210871661313736710),(262,37783396483988587696324687),(263,4027015194),(266,284755528881373903497283764246),(267,1085463728604979342),(269,1117024664418975800),(272,1032479775976032704315389599826),(274,12986944727088460570656),(275,563013732344275036),(277,517964540790104090),(278,463919145969901590),(279,7181451338),(281,59380809293903),(282,3948067152569081397327),(285,12987052816778924843040),(288,1135043461982462112),(294,409860003831472142),(298,1657456620174188648),(312,12322906976431257542670),(314,15052980063343929983001),(315,105563585519647),(317,849264650346164774728439889952),(320,563003285842821152),(324,14429282378),(325,118210050777247),(326,968376735967207579),(330,544759510679549847462653173900),(342,14698373279),(344,4612212999513684181024),(345,37478951172067865624117276),(359,76472675473257231524511897),(361,6936809416135599331503817682403334),(383,1581110),(386,1932087675817869326),(398,1139540462862295197),(406,1504246261309030414),(425,33853465102418673146593296),(427,123709085065294),(432,1080978821279375503),(434,27506272503542194532073478),(439,123709756498077),(440,103366736637258796590440470),(444,1540278906820018198),(445,1139534415279661201),(450,1013406134097363089),(471,842260552030011537),(495,103367622153040725921095702),(500,12618117929805699014681),(502,1499256),(508,123709756489886),(515,12765628834750780792858),(522,86441406191725022686732313),(523,123623216985036756825120782),(541,222109000089699),(547,136902151209120),(548,108202698242195238399959087),(556,1013397337870123150),(576,1013412731167154318),(597,563009333223759931),(651,7627097172625338603273428251639856),(678,213856219643910),(680,216055242899462),(682,222652312666118),(683,224851335921670),(685,3449143),(688,3547451),(697,2039922),(698,3514653),(703,3514655),(725,1013412731167154326),(732,10551929453568162258970),(734,37783211921949166198521888),(737,222656742391880),(738,1837521980254511180),(744,106115490021536),(753,10551947454772330766350),(754,3383639),(757,12766142253354638237722),(758,3514711),(763,3514715),(764,1360149214235320358),(773,1139534414742790297),(776,3481959),(784,3481963),(786,1360143716006101039),(787,12987016787981905813536),(805,1013416031379906705),(807,12618009843414642122777),(838,1139534414742806685),(884,136349643120727),(984,100949475365906288218857546),(986,3383655),(1014,10551947470165694996494),(1016,1925229),(1019,16980541613),(1020,1013416029701980302),(1023,16980517099),(1026,1013428124329910414),(1027,3514721),(1031,3514703),(1033,86322065391674),(1036,37783211917454912755327005),(1040,3481903),(1043,3449175),(1046,3088727),(1052,3547439),(1056,3416445),(1059,869297544232173721),(1084,15503507561),(1087,3449203),(1091,118208171532312),(1092,968361341596418201),(1093,15503007783),(1109,1761394),(1113,87421510336535),(1114,108202661326189092844003375),(1118,1499222),(1119,136352327213111),(1134,16913400043),(1137,995415377369866427),(1138,13892968607),(1139,16175079631),(1142,16980386011),(1144,13577312604388730871887),(1153,27506161805062804009533446),(1162,12322888959833724805134),(1164,1139544862251368668),(1168,1139516820946149533),(1171,869297544769020057),(1179,1013416031648391321),(1192,106114684551229),(1196,132505111232621),(1200,1695759),(1202,87971601694743),(1216,15704924334),(1217,138554573152443),(1220,87971601793039),(1226,132506990280785),(1238,1666430276136091730),(1241,12618090910408166268950),(1261,16108069098),(1263,8634112156677162000526),(1280,26296202859679909463449614),(1288,1013397337601654926),(1290,1761334),(1292,126456253825191),(1293,13577348635934797389872),(1294,96217938911248),(1299,9298172442927036629148),(1308,138554572759146),(1309,869298093920878735),(1311,9335151511563211866284),(1312,123705796304985),(1315,1139516821147680944),(1343,65288783476248604570755208),(1359,138553499279516),(1399,1013416031379914905),(1403,1139513522210095258),(1406,123159933321309),(1407,85771571437601),(1423,869298093987979409),(1425,869298093920878737),(1429,1013416029702013070),(1434,1085497267669303441),(1437,68010121003036021777203342),(1447,1085491220019667089),(1455,1013410532143865998),(1457,1360130522537648145),(1458,10552357352161302282254),(1460,26296202859679909463449626),(1471,824254950418817166),(1487,15906078861),(1494,6789122479188201341017),(1501,13355960682153648021583),(1504,113260301246479),(1507,106115489833113),(1508,106115422724249),(1551,1085473625686122641),(1559,7121285486749087408273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x69c01184ef0e8d 0x8c27887008047 0x20e40ab402381c2 0x67c3ff80508063) (w 0x1d1c1ee822a8083 0x10e4ed84ef063a 0xf741fe812701f1 0x5fc02780a4808b)) (q (w 0x41401586990672 0x90c11981af0e8a 0x14bc00384790992 0xdac0408045063a) (w 0x13bc0018747011e 0x1b4c3a782bf02ce 0x1043aa80430e02 0x8c278816709c6))) (q (q (w 0x2bdc055828f1026 0x68c07081c30026 0x13c40b384e30082 0x16e2021c1690046) (w 0x1d1c022c3dd015a 0x1d2c04d84ef07a2 0x1b4c02180d111da 0x2bdc05580e10026)) (q (w 0x68c0e187550e02 0x59c271804102d2 0x2da2021c02309e2 0x13e35b80b304ee) (w 0x1b450089610271 0x1d1c45f804f07fa 0x13bc0018077147e 0x4c36983db0e92)))) (q (q (q (w 0x81c025829f0472 0x1040d181c30086 0x59c0b482bf09c6 0x10601184f10e02) (w 0x24641cb80910dd1 0x654040803903c6 0x23c22784610326 0x5dc009844d0da6)) (q (w 0x1d5438081c3033e 0x4e0b5806b0e8e 0x18a40b68879016d 0x1d440f081490402) (w 0x39423b87ff08f2 0xdac3fb80130dd6 0x1d1c035872f117e 0x8c27780e10006))) (q (q (w 0x10427887010e92 0x264022401389c6 0xc3a387550156 0x13bc27183db07a2) (w 0xab447686d30e96 0x13c438080230026 0x1d1c040818a8007 0x24dc34c401389de)) (q (w 0x44c13b81150ba2 0x32c20286b70026 0xf6c1e880ab053a 0x1b4c00184f10e02) (w 0x49a009c023055a 0x85434c86b71792 0x2041cf8125040a 0x3843a3875506d6))))) (q (q (q (q (w 0x1d2c1f184ef09c6 0x1d2427887010046 0x3b400187570026 0x2cc5e486b68073) (w 0x289c4718bc68083 0x10405483970866 0x1a64040802302ba 0x1d543a4836b024a)) (q (w 0x1d5c277874709c6 0x10627887010006 0xd6c1ab81791471 0x3f411b80a28087) (w 0x16f415182a1032e 0x2ac02186770246 0x132c1b584370456 0x26cc41680748087))) (q (q (w 0x1adc0a88043072e 0x10439788bf1032 0x20426581250d32 0x1d1c047875506d6) (w 0x1d5c01184ef09c6 0x3b400987490006 0x10627887010072 0x1d412e8927117d)) (q (w 0xe5c4d985e50c8e 0x49434c81510866 0x1d541b580810996 0x1adc27784e30e8e) (w 0xe402083dd07d6 0x4c3a480030eae 0x13c4380802301c2 0x39c08f827a8073)))) (q (q (q (w 0x27c39788bf1366 0x3642d58bc900de 0x51c1ee83eb0d6e 0x138c3aa81250d32) (w 0x1c04277874706d6 0x1fc43a74041872e 0x10e42082210162 0x11343fc81d315dd)) (q (w 0x113c12e88bf00de 0x179c04580751366 0xe5c02080430c92 0x1d5409286990996) (w 0x13bc3a3836b09c6 0x222c12740418e02 0x19242cf88bf012a 0x16ac0218bc900de))) (q (q (w 0x1042198a2707ba 0x49434c84cb028e 0x1d241b584e30eaa 0x1c043ab84ef0e8e) (w 0xf8c021815a8083 0xdac26580410e96 0x13bc27187470eaa 0xe436987570e92)) (q (w 0x13c4011801301c2 0xaec58f40038006 0x8e0f080138e5e 0x3605582770019) (w 0x113c24b84ad0ea1 0x76c08081b90402 0x5c43a781a31302 0x1bac001874d0e02)))))) (q (q (q (q (q (w 0x1cbc03f80708073 0x134415181ab163e 0x19541f18227016a 0x10634c81d90292) (w 0xab42408403169d 0x50c4b281348087 0x10c3a580410112 0x2f0401b82ad0e92)) (q (w 0x17b400f83390e8a 0x1d5c0af81e50402 0x11e437581710ffe 0x764011404188ee) (w 0x1bac5e080370402 0x1d44375817103ca 0x792011c0411306 0xe4011804192c2))) (q (q (w 0x1bac001874d0e02 0xd640824023834e 0x7840ef87510cee 0x208419c801f0392) (w 0x1cbc375832102c2 0x54421b40398002 0x23435b83970676 0x1cbc3a4805f031a)) (q (w 0x341ed404385fa 0x10c45e400d86de 0x105445e40438002 0x10c2bf869900c2) (w 0x4369800d02be 0xc540f08352801b 0x7bc1968b630392 0x203c410839b0746)))) (q (q (q (w 0x5843aa82fd031a 0x139c3a4874702be 0x106c00682ad142a 0x36000872f048e) (w 0x343a5807307d9 0x69c01180390e8a 0x36001874d0dd6 0x2ac0a58afd0455)) (q (w 0x1bc08883af021e 0x1d1c17e836b007e 0xdc1568a150e92 0x1d14006801f1782) (w 0x69c01182470072 0x36001874d0dd6 0x3402481e50e01 0x8e37580030e9a))) (q (q (w 0x113c19d84b30ea1 0xc3c22482350f62 0x10e45587468073 0xab43a4874b0072) (w 0x114422480888073 0x52c3aa8751001e 0x184401c8573166a 0xdc0af8161101e)) (q (w 0x6e4011801f1782 0x68c4c08165036e 0x12438086eb0e9e 0xc3a6800d034e) (w 0xdb41bc400f8642 0xab42aa874900fa 0xc845e0802f006a 0x95422887508047))))) (q (q (q (q (w 0x15cc02c875506b6 0xdc240814b173e 0x7340ec801f1782 0x1ed441c86290c4a) (w 0x10ea017c1710c2a 0x1d1c17e88b50046 0x11dc017846b1156 0x1243808321001e)) (q (w 0x1d34375800d034e 0x1c042f681e50006 0x1d34375800d0092 0xdc2011c15f0006) (w 0xbf448a8b650102 0x209c2bf880f0086 0x2f040e685910b2a 0x1bac38081710da6))) (q (q (w 0x23c2017c74b0642 0x17e4009403588a2 0x942009c7ff0ea2 0x18c103829f1166) (w 0x89c0ac84c90ab6 0x764009875707c6 0x7c01b80310c4a 0xbc156874903ca)) (q (w 0x11dc23c80230e96 0x1c040b88321001e 0x1d3400681a70092 0x1c02007c6eb0006) (w 0x1d3400680490082 0x3c3a286eb0006 0x1a6400a872e801b 0x30408e81230546)))) (q (q (q (w 0x19dc126820f0226 0x3040e0400f8186 0xf4404983dd0e96 0x1b4c007874907b6) (w 0xce401e801f11ca 0x1cba009c719001a 0x4740918699108e 0x10a00ac6770226)) (q (w 0x540af857f16ca 0x74401e80130092 0x41419c833b003e 0x343a288e50da6) (w 0x8e05583da8027 0x57c2bf86d301f6 0x23740c181a4805f 0x48c00a802b0e5e))) (q (q (w 0xbc08980c1037e 0x19dc0e888e50da6 0xae0068745007a 0x8843a589950561) (w 0x1d441e383c511ce 0x10e40ed8017045e 0x543a7848f01f6 0x3c38c819f0332)) (q (w 0x56c2bf802b0e92 0x2394369875702be 0x744001874d0026 0x5e0068745007a) (w 0x8bc15083c71359 0x1adc21c80ab0586 0x542f1874f01f6 0x1c642bf887f033e))))))) (q (q (q (q (q (q (w 0x1d24007815f02b2 0x1d3400988e50da6 0xf433b81d10006 0x3e00b800d0e8a) (w 0x3c47680c1005d 0x2394369803d002e 0x1d1419c800d0e8a 0x240a007c74512c2)) (q (w 0x9409b839d0732 0x15fc17e818d06d6 0x4e0af85f70bda 0x4e00982750109) (w 0x5541bd82cf01ad 0x1adc0b5875707fa 0xa945bf82a70e96 0x42b7872f0026))) (q (q (w 0x84c38085510aae 0x21c01d8185041e 0x66c38c80d50186 0x18845dd874f033e) (w 0x1d34007800d02c2 0x4e07687490006 0xfa00ac0810085 0x8b418d830906ca)) (q (w 0x1d1c119823505fa 0x1c640cf88ab0e9e 0x1d3400680f50186 0x3c01680330006) (w 0x540248700802f 0x4c3a480170316 0xcc01680270cee 0xe52009c01f001e)))) (q (q (q (w 0x2bc33b4017872e 0xf7c005806f068e 0x193c34c85730eaa 0x57c2f682fd001a) (w 0x2e001874d001e 0x1c0403985730ea9 0xc45587470016 0x101a005c0130da6)) (q (w 0x1bc055822d1482 0x1a640a38a11021a 0x1d543a382fd07d2 0x15cc14587010e9e) (w 0x17b43a48049033e 0x3c006815f0bee 0x46a012c0030e9a 0x34c10782a3178e))) (q (q (w 0x2844086806f0156 0xbf41f48699028e 0x15cc3aa88ab0e8e 0xc840af85ed0e02) (w 0x1c64001874d001e 0x1d2c0248025804a 0x4c369801f0016 0xae0a0810e8017)) (q (w 0x240c3218281022d 0xe6403d85c3064a 0x1d2c112839f073a 0x1adc03780050056) (w 0xbf40c6836b026a 0x13cc397874700ce 0x17b4407801f0002 0x56443f815f0bee))))) (q (q (q (q (w 0x155c13a8698800b 0x9443a381731112 0x11643a588b3026a 0x4406280b90d6e) (w 0x1c0401d82110156 0x1d3c0cf8719000a 0x17b4310855b1776 0x57c0b081590bfa)) (q (w 0x4c369800b0292 0x7c001874d001e 0x2622002c00d0e92 0xf7c3a3400b8226) (w 0x15cc3a588ab0eaa 0x31c38c803b004a 0x57c2f6800b0156 0xc3a6800f0e02))) (q (q (w 0x122005c005003e 0x1d1c17e803f06d6 0x1d34007800b09e6 0x1d2a005c7490006) (w 0x401080bb16be 0xe140cf81b28023 0x19dc38c80250e8e 0x4b4033874b100a)) (q (w 0xc8439780210176 0x57c2fb86b70e92 0x4e007800d0022 0x2cec09a828d0e8d) (w 0x17b43a480251656 0x1d34007800d02be 0x11c02b40218006 0x75c00e817d00b2)))) (q (q (q (w 0x2bfc09581f30d32 0x4400980210e96 0xc84001800b0d6e 0x14089801f001e) (w 0x44c00f8965001a 0x6434c400b800a 0x1d2c04d81270242 0x28640eb40118da6)) (q (w 0x29a009c1f30c96 0x61c45f84e50772 0x5b40be824f0012 0x2841db808e8013) (w 0x8b200cc06914fe 0x763a3808f175a 0x2eec01d8a390e31 0x14c305801d1156))) (q (q (w 0x1a438081130032 0x660f581f102d6 0x6c428b82090565 0x1d540b78a1b08a2) (w 0xa0c0848103049e 0x5ac111801904ba 0x7640f581f10ea2 0x46400481d7042e)) (q (w 0x4c397806104ee 0x18a436981130e02 0x58431081490c8e 0x1d3400881590ab6) (w 0x1d3c2f582948013 0x66c0cc81b7036a 0x663a4800f001a 0xa8c3ab83fd01d1)))))) (q (q (q (q (q (w 0x7638c820f054e 0x1240cf8bbb0e9d 0x640b58069003a 0x2dfc397806104ee) (w 0x17dc31080090002 0x3c008815f02c2 0x343a480030e9a 0x3c433b86d30226)) (q (w 0x9c019802d01e6 0x3c002800b0da6 0x40094005803e 0x83c153872e8013) (w 0x4447687570012 0x2413b400b8e32 0x3c4005801106de 0x1532005c6d3003e))) (q (q (w 0x36c0c0818b00ba 0x16ec32a80ab07ba 0xf6c1e882af0aea 0x1d5c35b815f0292) (w 0x7e2008c8ed06de 0x2562009c2af01ba 0xc943a8847303ee 0xf7409886270676)) (q (w 0x1884009875707a2 0x1adc0af8161100e 0x67c008874b0e9e 0x3401386770016) (w 0x143698033005a 0xf6a008c003001e 0xa3c1e080111026 0x1401180050e5e)))) (q (q (q (w 0x291c6178a9e8023 0x240eb817d030e 0x7c008800103e6 0x1436980270cee) (w 0x26001800d001e 0x1d5c38082a70199 0xfec2dc820f01ee 0xf4402680ab07ba)) (q (w 0x9c33b800b07b6 0x1c6400680050da6 0x3c0af857f0012 0x1bc00b40118006) (w 0x2ac1ee818b01ee 0x443a383db07a2 0x1b4c01386770016 0xc006800f000a))) (q (q (w 0x2c1fc874a8017 0x18a004c0050012 0x277c01d84770a46 0x81c39780010e02) (w 0x10141078185054a 0xf4405580c90d6e 0xab438c801f07b6 0xc00680050012)) (q (w 0x3bc3ab400b8836 0x3243a586b711da 0x1c641ed800b0156 0x160028009055a) (w 0x32410782ab0d6d 0x23b43ab83db0156 0x1742004c2ad0e32 0x1d1c02a823b0226))))) (q (q (q (q (w 0x15cc45580630eaa 0x1cbc00087010076 0x201c15182a5040e 0x10140af820f030a) (w 0x2ac06483dd0d6e 0x243a583db07a2 0x132004c2ad0e32 0x2e00483d107f6)) (q (w 0x23743aa820d0e9d 0x30460f84470ea2 0xf7406f80fb0132 0xf4402680650156) (w 0x15fc005875707b6 0x1b4c002800f02be 0x2e00483f90e96 0x106c1ed80cb153d))) (q (q (w 0x1d1c20b85c48023 0x1bc19e8397072a 0x26c07180bf01ee 0xf441ee83fb0d6e) (w 0x1b4c002841b0022 0x57c403857f0012 0x6fa008c00f0016 0x3ec08982771646)) (q (w 0xdbc1ed80ab053a 0x57c2bf80110e96 0x2c00486d3000a 0xc140af4009801a) (w 0xa243a3400b85fa 0xc3a6830f0016 0x67c3a78005001e 0x460048749001a)))) (q (q (q (w 0xc441a0808305a5 0x24541cf83df062a 0x1d1c3aa82fd0016 0x12445585730e02) (w 0x1d340af85ed101e 0x3c0048749000a 0xec17f40138006 0x1b4c3f680c30132)) (q (w 0x3ac05e801a802f 0x11e401a401987fe 0x643ff84770ea2 0xa8c09f84470eaa) (w 0x2ac05c82910d6e 0x4380803b0422 0x15840a486290836 0x2eec3a7819b02ae))) (q (q (w 0x4c00b81610c42 0x4438c815f0afe 0x140048749001a 0x66001874d001e) (w 0x13cc02d818902f9 0x7643a3813d03ae 0x27448a8677143a 0xd7423c8345035a)) (q (w 0xc843ff84770ea2 0x12aa00dc41b0e9a 0x6c3ab83e30fe2 0x6439780670d6e) (w 0x4c5dd874f002e 0x15fc40786290c42 0x1c640af814902c2 0xc3a6800f0022)))))))) (q (q (q (q (w 0x340048749000a 0x1d5409980968027 0x5e2728a15110e 0xbf400583c7007d) (w 0x19dc03780170e8e 0x1b4c0a083850216 0xa9c10780ab0186 0x2e3a681490b76)) (q (w 0xe5c1dc835b0435 0x10cc21a867705b2 0x44c0308123041e 0x15fc36987ed0186) (w 0x5e397871902be 0x1ffc45f83610051 0x1d3c27288ab142a 0xcec48a82710e8e))) (q (q (w 0xff400b81410d1a 0x19c35b800b0eae 0x1d340af880f0e5e 0x1c2e8400b8e32) (w 0x53449082cd07fa 0x7444a8820e800f 0x1c6435b8b3b0172 0x1d2c008800b029a)) (q (w 0x1400487490026 0x5e001800d001e 0xa4459582a31475 0x53401d82110156) (w 0x15cc12080628033 0x33c00b80070032 0x1c640ab8561029a 0x4400580010e02)))) (q (q (w 0x243a480130e96 0xc006800f000a 0x3fc01d8014800f 0x1c0400386d30186) (w 0x4438c800b0002 0x4c3a5815f0afe 0x3c00280090e92 0x3001a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  intro h31 h55 h59 h61 h67 h69 h73 h85 h95 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951303 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1226,(R (R Z2377 u102 102) u106 106),Z3760⟩,⟨Z531,Z1433,Z2767,Z3912⟩,⟨Z751,Z1765,(R Z3094 u59 59),(R u97 Z4037 97)⟩,⟨(R u18 Z981 18),Z2172,Z3467,Z4130⟩⟩,⟨⟨Z302,(R (R Z1286 u73 73) u81 81),Z2456,Z3806⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),(R Z2884 u55 55),Z3931⟩,⟨Z784,Z1958,(R Z3201 u61 61),Z4056⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2230,Z3575,Z4160⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1332 82),Z2598,Z3847⟩,⟨Z633,Z1535,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z807,Z2016,(R u63 Z3269 63),Z4077⟩,⟨(R u82 Z1120 82),Z2276,Z3619,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1398,Z2680,Z3882⟩,⟨Z703,(R Z1630 u31 31),(R u127 (R u123 Z3045 123) 127),Z3977⟩,⟨Z825,(R (R Z2060 u100 100) u102 102),Z3339,Z4110⟩,⟨Z1191,Z2331,Z3703,Z1191⟩⟩⟩,⟨⟨⟨Z184,Z1236,(R u63 Z2388 63),Z3773⟩,⟨Z545,Z1439,Z2788,Z3916⟩,⟨(R Z771 u95 95),(R u34 Z1810 34),(R u123 Z3100 123),Z4041⟩,⟨(R u82 Z999 82),Z2185,Z3495,Z4136⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2472,Z3826⟩,⟨Z617,Z1507,Z2904,Z3937⟩,⟨Z789,(R Z1979 u55 55),Z3223,Z4062⟩,⟨Z1076,Z2236,Z3582,Z4164⟩⟩,⟨⟨Z374,Z1343,(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨Z648,Z1540,Z2965,Z3959⟩,⟨Z811,Z2021,(R u63 Z3273 63),(R u97 Z4084 97)⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),(R Z2297 u61 61),Z3635,(R (R (R Z1153 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z497,Z1403,(R (R Z2699 u100 100) u114 114),Z3886⟩,⟨Z720,Z1646,(R u127 (R u123 Z3055 123) 127),Z4017⟩,⟨(R u82 Z910 82),Z2070,Z3399,Z4114⟩,⟨Z1210,Z2338,Z3719,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1248,(R u63 Z2396 63),Z3789⟩,⟨Z565,(R (R (R Z1469 u21 21) u31 31) u61 61),(R (R Z2805 u102 102) u114 114),Z3922⟩,⟨(R (R Z776 u95 95) u111 111),Z1867,(R Z3123 u128 128),Z4047⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3539,Z4140⟩⟩,⟨⟨Z317,(R u18 Z1306 18),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨Z621,Z1519,(R (R Z2910 u119 119) u128 128),Z3944⟩,⟨Z793,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4067⟩,⟨(R u18 Z1094 18),Z2242,Z3594,(R u18 Z1094 18)⟩⟩,⟨⟨Z387,(R (R Z1367 u31 31) u59 59),Z2652,Z3866⟩,⟨(R (R Z666 u69 69) u73 73),Z1546,Z2972,Z3966⟩,⟨Z816,Z2031,Z3319,(R u97 Z4096 97)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3642,(R u85 Z1158 85)⟩⟩,⟨⟨Z513,Z1413,(R (R (R Z2722 u21 21) u55 55) u61 61),Z3901⟩,⟨Z726,(R (R Z1655 u95 95) u128 128),(R u127 (R u123 Z3062 123) 127),Z4028⟩,⟨Z935,(R Z2086 u33 33),Z3434,Z4120⟩,⟨Z1214,Z2345,Z3733,Z1214⟩⟩⟩,⟨⟨⟨Z261,Z1268,(R u63 Z2402 63),Z3800⟩,⟨Z575,(R u85 Z1478 85),Z2877,(R u97 Z3927 97)⟩,⟨Z780,(R u34 Z1916 34),Z3196,(R u97 Z4052 97)⟩,⟨(R u85 Z1051 85),Z2224,Z3559,Z4156⟩⟩,⟨⟨Z334,(R u82 Z1323 82),Z2499,Z3835⟩,⟨Z628,Z1529,Z2922,Z3949⟩,⟨Z797,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u63 Z3265 63),Z4073⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2268,Z3613,(R u85 (R u82 Z1109 82) 85)⟩⟩,⟨⟨Z403,(R u123 Z1387 123),Z2665,Z3875⟩,⟨Z692,Z1618,Z3004,Z3971⟩,⟨Z820,Z2047,Z3328,Z4103⟩,⟨Z1182,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3684,Z1182⟩⟩,⟨⟨Z522,Z1425,Z2753,Z3906⟩,⟨(R Z747 u31 31),Z1751,Z3085,Z4032⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2132 34),Z3462,Z4124⟩,⟨Z1222,Z2359,Z3741,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1228,(R (R Z2380 u102 102) u106 106),Z3762⟩,⟨Z532,Z1436,Z2768,Z3913⟩,⟨Z752,(R Z1768 u33 33),(R Z3095 u59 59),Z4038⟩,⟨(R u18 Z985 18),Z2174,Z3488,Z4131⟩⟩,⟨⟨Z307,Z1288,Z2458,Z3808⟩,⟨Z614,Z1500,Z2897,Z3934⟩,⟨Z785,Z1959,Z3220,Z4059⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2231,Z3578,Z4161⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1334 82),Z2604,Z3848⟩,⟨Z634,Z1536,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨Z808,Z2018,(R u63 Z3270 63),Z4078⟩,⟨Z1129,Z2283,Z3620,Z1129⟩⟩,⟨⟨Z429,Z1399,Z2691,Z3883⟩,⟨Z707,(R Z1631 u31 31),(R u127 (R u123 Z3049 123) 127),Z3978⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2063 u100 100) u102 102),Z3341,Z4111⟩,⟨Z1192,Z2332,Z3706,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1239,(R u63 Z2390 63),Z3784⟩,⟨(R (R Z560 u67 67) u73 73),Z1440,Z2794,Z3917⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1811 34),(R u123 Z3101 123),Z4044⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3496,Z4137⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2474,Z3827⟩,⟨Z618,Z1510,(R (R Z2906 u119 119) u128 128),Z3938⟩,⟨Z790,(R Z1982 u55 55),(R (R Z3224 u125 125) u128 128),Z4063⟩,⟨(R u18 Z1087 18),Z2239,Z3589,Z4165⟩⟩,⟨⟨Z378,(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z654,Z1541,Z2966,Z3960⟩,⟨Z812,Z2026,(R u63 Z3274 63),(R u97 Z4086 97)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2299 u61 61),Z3637,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1404,Z2700,Z3895⟩,⟨Z721,Z1649,(R u127 (R u123 Z3056 123) 127),(R u97 Z4021 97)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2076,Z3403,Z4115⟩,⟨Z1211,Z2339,Z3721,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1254,(R u63 Z2398 63),Z3791⟩,⟨Z568,(R (R Z1470 u31 31) u61 61),Z2859,Z3923⟩,⟨Z777,Z1872,Z3177,Z4048⟩,⟨(R u82 Z1011 82),(R u123 Z2206 123),Z3540,Z4153⟩⟩,⟨⟨Z318,(R u82 Z1316 82),(R (R Z2484 u111 111) u128 128),Z3831⟩,⟨Z622,Z1525,(R Z2911 u128 128),Z3945⟩,⟨Z794,(R (R (R Z2006 u99 99) u101 101) u111 111),(R Z3229 u128 128),Z4068⟩,⟨(R u85 (R u82 Z1103 82) 85),Z2243,Z3595,(R u85 (R u82 Z1103 82) 85)⟩⟩,⟨⟨Z398,Z1370,Z2655,Z3868⟩,⟨(R (R Z669 u69 69) u73 73),Z1551,(R Z2991 u50 50),(R u97 Z3968 97)⟩,⟨Z817,Z2037,Z3323,(R u97 Z4098 97)⟩,⟨Z1161,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3651,Z1161⟩⟩,⟨⟨Z517,Z1414,(R (R (R Z2724 u21 21) u55 55) u61 61),Z3902⟩,⟨Z729,(R (R Z1656 u95 95) u128 128),(R u127 (R u123 Z3063 123) 127),Z4029⟩,⟨Z937,(R u34 Z2119 34),Z3451,Z4121⟩,⟨Z1216,Z2348,Z3735,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R (R Z1282 u73 73) u81 81),Z2435,Z3801⟩,⟨Z588,Z1479,(R Z2880 u55 55),Z3928⟩,⟨Z781,(R u34 Z1917 34),(R Z3198 u61 61),Z4053⟩,⟨(R u85 Z1053 85),Z2226,Z3560,Z4157⟩⟩,⟨⟨Z335,(R u82 Z1325 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3837⟩,⟨Z630,Z1530,Z2932,Z3950⟩,⟨Z804,Z2011,(R u63 Z3266 63),Z4074⟩,⟨(R u82 Z1113 82),(R (R Z2270 u100 100) u106 106),Z3614,(R u82 Z1113 82)⟩⟩,⟨⟨Z404,(R Z1388 u95 95),(R Z2670 u50 50),Z3876⟩,⟨Z694,Z1623,(R (R Z3015 u106 106) u114 114),Z3972⟩,⟨Z821,Z2057,Z3333,Z4104⟩,⟨Z1185,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3686,Z1185⟩⟩,⟨⟨Z525,Z1426,Z2755,Z3907⟩,⟨(R Z748 u31 31),Z1752,Z3086,Z4033⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2134 34),Z3463,Z4127⟩,⟨Z1223,Z2365,Z3756,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1231,(R (R Z2381 u102 102) u106 106),Z3763⟩,⟨Z536,Z1437,(R Z2778 u50 50),Z3914⟩,⟨Z755,(R Z1769 u33 33),(R Z3096 u59 59),Z4039⟩,⟨(R u82 Z997 82),Z2175,Z3489,Z4132⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2459,Z3813⟩,⟨Z615,Z1503,Z2898,Z3935⟩,⟨Z786,Z1962,Z3221,Z4060⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2233,Z3579,Z4162⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1337,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z637,Z1538,(R u123 Z2942 123),Z3957⟩,⟨Z809,Z2019,(R u63 Z3271 63),(R u97 Z4080 97)⟩,⟨Z1135,Z2285,Z3632,Z1135⟩⟩,⟨⟨Z460,Z1400,(R (R Z2696 u100 100) u114 114),Z3884⟩,⟨Z716,Z1643,(R u127 (R u123 Z3050 123) 127),Z3979⟩,⟨(R u82 Z906 82),Z2065,Z3363,Z4112⟩,⟨Z1198,Z2333,Z3716,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1242,(R u63 Z2392 63),Z3786⟩,⟨(R (R Z562 u67 67) u73 73),Z1444,(R (R Z2802 u102 102) u114 114),Z3918⟩,⟨(R (R Z774 u95 95) u111 111),Z1854,(R u123 Z3105 123),Z4045⟩,⟨(R u82 Z1007 82),(R Z2193 u59 59),Z3536,Z4138⟩⟩,⟨⟨Z315,(R u18 Z1302 18),Z2476,Z3828⟩,⟨Z619,Z1513,(R (R Z2907 u119 119) u128 128),Z3939⟩,⟨Z791,(R Z1983 u55 55),(R (R Z3225 u125 125) u128 128),Z4064⟩,⟨(R u18 Z1088 18),Z2240,Z3591,Z4166⟩⟩,⟨⟨Z385,(R (R Z1364 u31 31) u59 59),(R (R (R Z2643 u99 99) u113 113) u119 119),Z3861⟩,⟨Z660,Z1542,Z2968,Z3964⟩,⟨Z813,Z2027,Z3317,(R u97 Z4092 97)⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),(R Z2300 u61 61),Z3639,(R (R (R Z1155 u21 21) u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1410,Z2706,Z3896⟩,⟨Z724,(R Z1653 u95 95),(R u127 (R u123 Z3057 123) 127),Z4023⟩,⟨Z917,Z2077,Z3412,Z4118⟩,⟨Z1212,Z2342,Z3722,Z1212⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z1256 u17 17),(R u63 Z2399 63),Z3792⟩,⟨Z573,(R (R (R Z1471 u21 21) u31 31) u61 61),Z2871,Z3924⟩,⟨Z778,(R u34 Z1906 34),Z3194,Z4049⟩,⟨(R u82 Z1012 82),(R (R (R Z2218 u99 99) u105 105) u111 111),Z3542,Z4154⟩⟩,⟨⟨Z319,(R u82 Z1319 82),(R (R Z2485 u111 111) u128 128),Z3832⟩,⟨Z625,Z1527,Z2912,Z3946⟩,⟨Z795,(R (R (R Z2008 u101 101) u111 111) u119 119),(R u63 Z3235 63),Z4069⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2255,Z3596,(R u85 (R u82 Z1107 82) 85)⟩⟩,⟨⟨Z399,(R u123 Z1371 123),Z2656,Z3873⟩,⟨(R (R Z670 u69 69) u73 73),Z1552,Z2992,Z3969⟩,⟨Z818,Z2045,Z3325,(R u97 Z4100 97)⟩,⟨(R u85 Z1167 85),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3682,(R u85 Z1167 85)⟩⟩,⟨⟨Z518,Z1415,(R (R (R Z2726 u21 21) u55 55) u61 61),Z3903⟩,⟨Z735,(R (R Z1657 u95 95) u128 128),(R u123 Z3068 123),Z4030⟩,⟨Z948,(R u34 Z2125 34),Z3456,Z4122⟩,⟨Z1217,Z2349,Z3737,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R Z1283 u81 81),Z2446,Z3803⟩,⟨Z590,(R u85 Z1481 85),(R Z2881 u55 55),Z3929⟩,⟨Z782,(R u34 Z1918 34),(R Z3199 u61 61),Z4054⟩,⟨(R u85 Z1058 85),Z2228,Z3572,Z4158⟩⟩,⟨⟨Z336,(R u82 Z1329 82),Z2594,Z3840⟩,⟨Z631,Z1532,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z805,Z2013,(R u63 Z3267 63),Z4075⟩,⟨(R u82 Z1115 82),(R (R Z2271 u100 100) u106 106),Z3615,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1394,(R Z2673 u50 50),Z3880⟩,⟨Z695,(R Z1628 u31 31),(R (R Z3016 u106 106) u114 114),Z3975⟩,⟨Z822,(R (R Z2058 u100 100) u102 102),Z3335,Z4105⟩,⟨Z1187,Z2329,Z3688,Z1187⟩⟩,⟨⟨Z528,Z1427,Z2761,Z3908⟩,⟨(R Z749 u31 31),Z1763,(R Z3092 u59 59),Z4034⟩,⟨(R (R Z967 u67 67) u81 81),Z2170,Z3464,Z4128⟩,⟨Z1224,Z2371,Z3758,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z1235,(R u63 Z2385 63),Z3764⟩,⟨Z544,Z1438,Z2781,Z3915⟩,⟨Z761,(R u34 Z1802 34),(R u123 Z3099 123),Z4040⟩,⟨(R u82 Z998 82),Z2179,Z3493,Z4135⟩⟩,⟨⟨Z309,(R u18 Z1296 18),Z2460,Z3823⟩,⟨Z616,Z1504,Z2901,Z3936⟩,⟨Z787,Z1971,Z3222,Z4061⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2235,Z3581,Z4163⟩⟩,⟨⟨Z373,Z1341,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨Z647,Z1539,(R (R (R Z2963 u105 105) u113 113) u125 125),Z3958⟩,⟨Z810,Z2020,(R u63 Z3272 63),(R u97 Z4082 97)⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),Z2294,Z3633,(R (R (R Z1151 u21 21) u31 31) u55 55)⟩⟩,⟨⟨(R Z484 u2 2),Z1401,(R (R Z2697 u100 100) u114 114),Z3885⟩,⟨Z719,Z1644,(R u127 (R u123 Z3051 123) 127),Z3980⟩,⟨(R u82 Z907 82),Z2067,Z3397,Z4113⟩,⟨Z1202,Z2336,Z3718,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1247,(R u63 Z2394 63),Z3787⟩,⟨(R (R Z564 u67 67) u73 73),Z1447,(R (R Z2804 u102 102) u114 114),Z3919⟩,⟨(R (R Z775 u95 95) u111 111),Z1866,(R u123 Z3106 123),Z4046⟩,⟨(R u82 Z1008 82),(R Z2195 u59 59),Z3538,Z4139⟩⟩,⟨⟨Z316,(R u18 Z1303 18),Z2479,Z3829⟩,⟨Z620,Z1516,(R (R Z2909 u119 119) u128 128),Z3940⟩,⟨Z792,(R Z1984 u55 55),(R (R Z3226 u125 125) u128 128),(R u97 Z4066 97)⟩,⟨(R u18 Z1089 18),Z2241,Z3593,Z4167⟩⟩,⟨⟨Z386,(R (R Z1366 u31 31) u59 59),Z2647,Z3862⟩,⟨(R (R Z665 u69 69) u73 73),Z1545,Z2969,Z3965⟩,⟨Z815,Z2029,Z3318,(R u97 Z4094 97)⟩,⟨(R u85 Z1156 85),(R Z2302 u61 61),Z3641,(R u85 Z1156 85)⟩⟩,⟨⟨Z512,Z1411,(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨Z725,(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3061 123) 127),Z4025⟩,⟨Z926,Z2083,Z3424,Z4119⟩,⟨Z1213,Z2344,Z3724,Z1213⟩⟩⟩,⟨⟨⟨Z249,Z1262,(R u63 Z2401 63),Z3794⟩,⟨Z574,(R (R (R Z1473 u21 21) u31 31) u61 61),Z2872,Z3925⟩,⟨Z779,(R u34 Z1911 34),Z3195,Z4050⟩,⟨Z1021,Z2223,Z3543,Z4155⟩⟩,⟨⟨Z320,(R u82 Z1322 82),(R (R Z2486 u111 111) u128 128),Z3833⟩,⟨Z627,Z1528,Z2921,(R u97 Z3948 97)⟩,⟨Z796,(R (R (R Z2009 u99 99) u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4070⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2256,Z3602,(R u85 (R u82 Z1108 82) 85)⟩⟩,⟨⟨Z400,(R u123 Z1383 123),Z2664,Z3874⟩,⟨Z671,Z1606,Z2998,Z3970⟩,⟨Z819,Z2046,Z3327,(R u97 Z4102 97)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3683,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z519,Z1421,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),(R u97 Z3905 97)⟩,⟨Z746,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,Z4031⟩,⟨Z950,(R u34 Z2126 34),Z3460,Z4123⟩,⟨Z1218,Z2358,Z3739,Z1218⟩⟩⟩,⟨⟨⟨Z300,(R (R Z1285 u73 73) u81 81),Z2453,Z3805⟩,⟨Z595,(R u85 Z1490 85),(R Z2883 u55 55),Z3930⟩,⟨Z783,(R u34 Z1922 34),(R Z3200 u61 61),Z4055⟩,⟨(R u85 Z1064 85),Z2229,Z3574,Z4159⟩⟩,⟨⟨Z346,(R u82 Z1331 82),Z2597,Z3842⟩,⟨Z632,Z1533,(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨Z806,Z2015,(R u63 Z3268 63),Z4076⟩,⟨(R u82 Z1119 82),(R (R Z2273 u100 100) u106 106),Z3616,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1395,Z2678,Z3881⟩,⟨Z701,(R Z1629 u31 31),(R (R Z3017 u106 106) u114 114),Z3976⟩,⟨Z823,(R (R Z2059 u100 100) u102 102),Z3337,Z4108⟩,⟨Z1190,Z2330,Z3691,Z1190⟩⟩,⟨⟨Z530,Z1432,Z2762,Z3909⟩,⟨(R Z750 u31 31),Z1764,(R Z3093 u59 59),Z4035⟩,⟨(R u18 Z974 18),Z2171,Z3465,Z4129⟩,⟨Z1225,(R (R Z2376 u102 102) u106 106),Z3759,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
