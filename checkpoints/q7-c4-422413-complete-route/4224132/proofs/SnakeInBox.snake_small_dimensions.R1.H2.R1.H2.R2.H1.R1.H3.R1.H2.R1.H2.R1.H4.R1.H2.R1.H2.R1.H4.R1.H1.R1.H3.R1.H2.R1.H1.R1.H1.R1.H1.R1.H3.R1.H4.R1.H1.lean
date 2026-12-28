import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416639155) (lf 1990771) (lf 141838208024582)) (node (lf 7674638256168252833928) (lf 1532079) (lf 3162411) (lf 7674638256168252833928)) (node (lf 121506572181645) (lf 131955422757008) (lf 131951059927056) (lf 121506572181645)) (node (lf 7315234859) (lf 139103053652125) (lf 7315234859) (lf 7315234859))) (node (node (lf 84122371432583) (lf 106115288703129) (lf 134706483601589) (lf 84122371432583)) (node (lf 117108525703317) (lf 6912925767) (lf 3506497) (lf 117108525703317)) (node (lf 2214830097) (lf 16443416787) (lf 1425454) (lf 2214830097)) (node (lf 792729753094504590) (lf 1908841) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 12685107379) (lf 136904768684216) (lf 11476787339)) (node (lf 119307280507029) (lf 14027399305) (lf 3318163) (lf 119307280507029)) (node (lf 12081004712) (lf 118761685926038) (lf 136352327729216) (lf 12081004712)) (node (lf 132503030800529) (lf 1117024664621220008) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1171471) (lf 139100906021037) (lf 3326211) (lf 1171471)) (node (lf 3959660571) (lf 14027432077) (lf 3252619) (lf 3959660571)) (node (lf 11342766217) (lf 1117012018962530504) (lf 11342766217) (lf 11342766217)) (node (lf 3825639475) (lf 15906480301) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 9799024774) (lf 1515577) (lf 134706483716307) (lf 9799024774)) (node (lf 10134659219) (lf 35737953509409) (lf 3506479) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 14430150867) (lf 117657945423896) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 16242229475) (lf 12685025453) (lf 12685025453))) (node (node (lf 92919001391241) (lf 136902151184553) (lf 1135043461982863540) (lf 92919001391241)) (node (lf 5838675991) (lf 127008023044231) (lf 3359055) (lf 5838675991)) (node (lf 35736342732825) (lf 16443482325) (lf 117659958689846) (lf 35736342732825)) (node (lf 35737416622097) (lf 136905372803303) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624500363) (lf 103916399583387) (lf 942139) (lf 13624500363)) (node (lf 119307280490633) (lf 8560262142083443769480) (lf 3359079) (lf 119307280490633)) (node (lf 127004935774343) (lf 1777753) (lf 1966192) (lf 127004935774343)) (node (lf 1466419) (lf 15839543498) (lf 1466419) (lf 1466419))) (node (node (lf 3154239499) (lf 106115557073053) (lf 3514795) (lf 3154239499)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 3506553) (lf 102814874558611)) (node (lf 15637881001) (lf 14832722075) (lf 15637881001) (lf 15637881001)) (node (lf 12148170901) (lf 1135039063399170220) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 66524816023607) (lf 134156727763122) (lf 13355786375)) (node (lf 14161207443) (lf 12953559225) (lf 3424567) (lf 14161207443)) (node (lf 2214813711) (lf 16309215443) (lf 136349643374616) (lf 2214813711)) (node (lf 15906218125) (lf 1612345848116068390) (lf 15906218125) (lf 15906218125))) (node (node (lf 1138699) (lf 9150449853405433594024) (lf 1693419988130267224) (lf 1138699)) (node (lf 118207768879251) (lf 7047094345) (lf 3539279) (lf 118207768879251)) (node (lf 106113677893777) (lf 1540279456911474758) (lf 136351656640566) (lf 106113677893777)) (node (lf 106114751783085) (lf 136904835915945) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 95118293049483) (lf 846779546229620890) (lf 139104597410012) (lf 95118293049483)) (node (lf 7969714099905612644488) (lf 1663115) (lf 3539303) (lf 7969714099905612644488)) (node (lf 1035927981531660455) (lf 12691900403601361141784) (lf 131956831289446) (lf 1035927981531660455)) (node (lf 133602945179827) (lf 15168258218) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 96216999387271) (lf 139100905906333) (lf 3440927) (lf 96216999387271)) (node (lf 12550643867) (lf 183623408467982) (lf 3383707) (lf 12550643867)) (node (lf 1342104577746755594) (lf 14765605018) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16443187381) (lf 1657386792259289136) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 136901614297269) (lf 136905641320661) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 1745097) (lf 3350935) (lf 7748434236364146507923)) (node (lf 157232310435854) (lf 1089988771796639890) (lf 1277980) (lf 157232310435854)) (node (lf 1360113478899417102) (lf 127558852821190) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 5033517067) (lf 4094124059) (lf 136905641238713) (lf 5033517067)) (node (lf 963870385950048390) (lf 15638012103) (lf 3473751) (lf 963870385950048390)) (node (lf 160532187676712) (lf 119311441748167) (lf 117660629778496) (lf 160532187676712)) (node (lf 132504104607917) (lf 136904835670185) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 112711552868493) (lf 68723839311901) (lf 1139544861982818492) (lf 112711552868493)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3375473) (lf 7969822190145161560200)) (node (lf 7046832169) (lf 119311441666201) (lf 138554572243056) (lf 7046832169)) (node (lf 133603213598867) (lf 16175177933) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 6493974569610265067656) (lf 1581243) (lf 3178789) (lf 6493974569610265067656)) (node (lf 1286173) (lf 132505178579089) (lf 102264245534736) (lf 1286173)) (node (lf 12550758539) (lf 16980353229) (lf 12550758539) (lf 12550758539)) (node (lf 1499191) (lf 1085497268139327664) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 12416639143) (lf 7852679219) (lf 1138823)) (node (lf 1812127763) (lf 1499311) (lf 3359023) (lf 1812127763)) (node (lf 121508719730837) (lf 131955422724240) (lf 138548129792016) (lf 121508719730837)) (node (lf 11879686315) (lf 1859683) (lf 11879686315) (lf 11879686315))) (node (node (lf 110510650499207) (lf 136902151184565) (lf 139104933028053) (lf 110510650499207)) (node (lf 954862087519248530) (lf 127008023060679) (lf 3522881) (lf 954862087519248530)) (node (lf 4362346525) (lf 14295916693) (lf 131953073193006) (lf 4362346525)) (node (lf 1450033) (lf 66528037642343) (lf 1450033) (lf 1450033))) (node (node (lf 13624270987) (lf 12685107371) (lf 1121530463204868280) (lf 13624270987)) (node (lf 101715094462601) (lf 15638143177) (lf 3514795) (lf 101715094462601)) (node (lf 1368103) (lf 972895731106496662) (lf 1753174) (lf 1368103)) (node (lf 132504104607889) (lf 15906660555) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 3154255887) (lf 139100906021021) (lf 3350935) (lf 3154255887)) (node (lf 3959644179) (lf 15906611405) (lf 3375481) (lf 3959644179)) (node (lf 15637749927) (lf 977398781112287384) (lf 15637749927) (lf 15637749927)) (node (lf 4094107701) (lf 139104396091597) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 133605898215603) (lf 1105927)) (node (lf 14161191059) (lf 1441187618913452064) (lf 3522863) (lf 14161191059)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 1245208) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 1892455) (lf 15906250925) (lf 15906250925))) (node (node (lf 110511187435657) (lf 136902151184537) (lf 1117027414004367540) (lf 110511187435657)) (node (lf 47832447000599) (lf 117661167575174) (lf 3440975) (lf 47832447000599)) (node (lf 35736342700049) (lf 14832803989) (lf 1490998) (lf 35736342700049)) (node (lf 62126769446959) (lf 132506789404873) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 7453250302387237781643) (lf 12550824107) (lf 207816020082746) (lf 7453250302387237781643)) (node (lf 119309428007061) (lf 1663051) (lf 3424615) (lf 119309428007061)) (node (lf 127005338427527) (lf 66526426882133) (lf 1982578) (lf 127005338427527)) (node (lf 63225610018867) (lf 15839543466) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 3154239495) (lf 139101174472877) (lf 3547567) (lf 3154239495)) (node (lf 10537361555) (lf 183623811153990) (lf 3187075) (lf 10537361555)) (node (lf 15637749897) (lf 14161633435) (lf 15637749897) (lf 15637749897)) (node (lf 16443154611) (lf 1657386792527921232) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 133605831098546) (lf 10134610055)) (node (lf 12013756563) (lf 12953559217) (lf 3473719) (lf 12013756563)) (node (lf 2214780943) (lf 14430134419) (lf 138548666662936) (lf 2214780943)) (node (lf 8707709976289488486540) (lf 1612345298024710182) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 1812062219) (lf 1531963) (lf 1693419988130267192) (lf 1812062219)) (node (lf 100615582834823) (lf 7047159881) (lf 3342675) (lf 100615582834823)) (node (lf 106113677861009) (lf 1540279456911474710) (lf 138550679928886) (lf 106113677861009)) (node (lf 132503030849709) (lf 136905372803273) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 112710479093899) (lf 1548349) (lf 139104597409980) (lf 112710479093899)) (node (lf 7969822190145161576596) (lf 5436448843) (lf 3211625) (lf 7969822190145161576596)) (node (lf 1035927981531652230) (lf 136903762043093) (lf 136354877866086) (lf 1035927981531652230)) (node (lf 102816485367955) (lf 1941613) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 95667176464522) (lf 7084401006900703232156) (lf 3473695) (lf 95667176464522)) (node (lf 12550627475) (lf 1712209) (lf 85771570872336) (lf 12550627475)) (node (lf 102815948431499) (lf 14094516378) (lf 102815948431499) (lf 102815948431499)) (node (lf 12685058197) (lf 132507057856689) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 13355901063) (lf 101717107875993) (lf 136905641320629) (lf 13355901063)) (node (lf 86321931657363) (lf 1745101) (lf 3375425) (lf 86321931657363)) (node (lf 157231907782670) (lf 5973385299) (lf 126454307012636) (lf 157231907782670)) (node (lf 1360113478899384334) (lf 127558852821158) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 10403029131) (lf 3959840811) (lf 136905574121688) (lf 10403029131)) (node (lf 1253401) (lf 13490512009) (lf 3490135) (lf 1253401)) (node (lf 1417385) (lf 118211661586583) (lf 1572928) (lf 1417385)) (node (lf 132503030833297) (lf 1117024664621465800) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 3162371) (lf 112711552966797)) (node (lf 1269787) (lf 13758980237) (lf 3457393) (lf 1269787)) (node (lf 7046897705) (lf 136903762043033) (lf 138555109113976) (lf 7046897705)) (node (lf 837769598330101906) (lf 16175177901) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7674566190327676371080) (lf 1581239) (lf 3195173) (lf 7674566190327676371080)) (node (lf 86322065875085) (lf 132505178546321) (lf 105562780467216) (lf 86322065875085)) (node (lf 837765199746654346) (lf 14832738461) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1396146674501828630) (lf 132506990543024) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 12282388631) (lf 7718199347) (lf 1204359)) (node (lf 3422773267) (lf 105565600006318) (lf 3440943) (lf 3422773267)) (node (lf 6936696433977169445004) (lf 1728595) (lf 100065759117336) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 23757471843) (lf 12684992683) (lf 12684992683))) (node (node (lf 92919001325703) (lf 136901614280857) (lf 139104933028021) (lf 92919001325703)) (node (lf 1237015) (lf 118210990497927) (lf 3547567) (lf 1237015)) (node (lf 4362346521) (lf 14832836821) (lf 102266795671606) (lf 4362346521)) (node (lf 35737416622125) (lf 13282160193960348811304) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 11476885643) (lf 12685107355) (lf 1024115) (lf 11476885643)) (node (lf 119307817394325) (lf 14564270217) (lf 3228003) (lf 119307817394325)) (node (lf 56628540203047) (lf 118761685827734) (lf 131955757547606) (lf 56628540203047)) (node (lf 7084346957107568115856) (lf 15906660523) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 139279) (lf 106115557138589) (lf 3449251) (lf 139279)) (node (lf 3959644171) (lf 14832738445) (lf 3424633) (lf 3959644171)) (node (lf 12416589993) (lf 14832787659) (lf 12416589993) (lf 12416589993)) (node (lf 12416622771) (lf 139104396091565) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 35737953558569) (lf 134156727894226) (lf 2617434119)) (node (lf 10403111059) (lf 1441187618913386528) (lf 3309875) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 118211795902611) (lf 126454038577176) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 1612345848116297798) (lf 12684992653) (lf 12684992653))) (node (node (lf 110512261243017) (lf 136901614182553) (lf 1135043461982617780) (lf 110512261243017)) (node (lf 3691175943) (lf 126457260597382) (lf 3457359) (lf 3691175943)) (node (lf 88521223381137) (lf 16443416725) (lf 126456051843126) (lf 88521223381137)) (node (lf 62125695688721) (lf 132506789404841) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 86321394720907) (lf 12550824091) (lf 2072701) (lf 86321394720907)) (node (lf 119309428007049) (lf 181424519471114) (lf 3457383) (lf 119309428007049)) (node (lf 127005875298439) (lf 66526426882121) (lf 2031736) (lf 127005875298439)) (node (lf 32439284424723) (lf 15839346858) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 122887) (lf 139101174472861) (lf 3326235) (lf 122887)) (node (lf 102814874558603) (lf 183623811153934) (lf 3219847) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 14765670602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12685090997) (lf 1657386792527921200) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 66524816023577) (lf 2007157) (lf 11208351879)) (node (lf 14161240211) (lf 869298094524989600) (lf 3506487) (lf 14161240211)) (node (lf 157232310468630) (lf 133605092909203) (lf 100066027552796) (lf 157232310468630)) (node (lf 1433647) (lf 128108608643271) (lf 1433647) (lf 1433647))) (node (node (lf 2885902347) (lf 4094124083) (lf 1693419988130136120) (lf 2885902347)) (node (lf 118207768879239) (lf 14027399367) (lf 3359063) (lf 118207768879239)) (node (lf 105563922071704) (lf 1540279456911376406) (lf 1523770) (lf 105563922071704)) (node (lf 97318524493969) (lf 136905372803241) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 139104597278908) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 3342697) (lf 7969822186296669536392)) (node (lf 1384489) (lf 119311441764505) (lf 138553901154406) (lf 1384489)) (node (lf 133603213615283) (lf 1639378441399271468) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 95667176464518) (lf 9298023808194401697964) (lf 3490079) (lf 95667176464518)) (node (lf 12550627467) (lf 7583965261) (lf 95667175669776) (lf 12550627467)) (node (lf 12550774955) (lf 16980353237) (lf 12550774955) (lf 12550774955)) (node (lf 16443220149) (lf 132506990739664) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13356032135) (lf 136901614297257) (lf 139104664576213) (lf 13356032135)) (node (lf 117108257235091) (lf 14228750536) (lf 3440961) (lf 117108257235091)) (node (lf 1318945) (lf 14564368595) (lf 136349911810076) (lf 1318945)) (node (lf 1360112928808026126) (lf 127558852591782) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 11476770955) (lf 3959840795) (lf 136905574121656) (lf 11476770955)) (node (lf 84122774184073) (lf 14564335817) (lf 3539287) (lf 84122774184073)) (node (lf 1482921) (lf 118761685926086) (lf 126456722931776) (lf 1482921)) (node (lf 106114751733905) (lf 1080992019110232232) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 918828891648401546) (lf 139100906021045) (lf 3227907) (lf 918828891648401546)) (node (lf 1946378259) (lf 14832771277) (lf 3482023) (lf 1946378259)) (node (lf 11879653543) (lf 136903762026649) (lf 11879653543) (lf 11879653543)) (node (lf 1089971177462849682) (lf 16980484301) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 7674638247921714299016) (lf 1581231) (lf 3309861) (lf 7674638247921714299016)) (node (lf 103914386186389) (lf 131955422757064) (lf 1179664) (lf 103914386186389)) (node (lf 1417261) (lf 16980353181) (lf 1417261) (lf 1417261)) (node (lf 1396146674501730326) (lf 132506722107568) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204363) (lf 100617327796375) (lf 63228563054643) (lf 1204363)) (node (lf 5570256915) (lf 1581121) (lf 3457327) (lf 5570256915)) (node (lf 8117288054694580748428) (lf 1522279351851835410) (lf 105563317338136) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 16309346531) (lf 15906218155) (lf 15906218155))) (node (node (lf 110511187370119) (lf 106115288604825) (lf 1135043461982863572) (lf 110511187370119)) (node (lf 3691192343) (lf 127007083520135) (lf 3244363) (lf 3691192343)) (node (lf 4362346513) (lf 16443449557) (lf 105565330604086) (lf 4362346513)) (node (lf 35737416622121) (lf 13282196222757367775272) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13624369291) (lf 103916399648939) (lf 1024059) (lf 13624369291)) (node (lf 101715094446217) (lf 15638012041) (lf 3342691) (lf 101715094446217)) (node (lf 127005875314855) (lf 118211594469526) (lf 1884262) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 15906463915) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 3154255887) (lf 139101174472885) (lf 3482023) (lf 3154255887)) (node (lf 10404224881745549475850) (lf 15906480269) (lf 3449251) (lf 10404224881745549475850)) (node (lf 15637815465) (lf 14832787611) (lf 15637815465) (lf 15637815465)) (node (lf 12685058227) (lf 139104127393965) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 35737953558553) (lf 134156727894194) (lf 9597689991)) (node (lf 12013723795) (lf 1441187618644951072) (lf 3359031) (lf 12013723795)) (node (lf 2214813719) (lf 16309199059) (lf 131951596797976) (lf 2214813719)) (node (lf 15906349229) (lf 1612345848116297766) (lf 15906349229) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 7084382990303170461848) (lf 2039929) (lf 900812294115631238)) (node (lf 5838921751) (lf 5973352521) (lf 3490127) (lf 5838921751)) (node (lf 106113677893785) (lf 47834326425623) (lf 131953610063926) (lf 106113677893785)) (node (lf 62126769446929) (lf 136904835915977) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 95117487743115) (lf 12550758555) (lf 139104127525053) (lf 95117487743115)) (node (lf 6789122479188201341064) (lf 1679563) (lf 3506535) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 66526426882073) (lf 2064508) (lf 819750800968704134)) (node (lf 11289920815357093109778) (lf 129757540335786) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 385039) (lf 139100905971869) (lf 3359007) (lf 385039)) (node (lf 10537361547) (lf 183623811121166) (lf 3342715) (lf 10537361547)) (node (lf 1400875) (lf 14765670554) (lf 1400875) (lf 1400875)) (node (lf 12416622741) (lf 1657386792527724592) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 101717107974297) (lf 139104933028083) (lf 13355835527)) (node (lf 14161436819) (lf 1679561) (lf 3522871) (lf 14161436819)) (node (lf 157232310468622) (lf 16309182611) (lf 105563585773596) (lf 157232310468622)) (node (lf 1360113478899417126) (lf 128108608643239) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 5033385995) (lf 4094124075) (lf 136905641238745) (lf 5033385995)) (node (lf 819738705199775878) (lf 14564270279) (lf 3424599) (lf 819738705199775878)) (node (lf 105563922071696) (lf 1540278906820018198) (lf 131953878499386) (lf 105563922071696)) (node (lf 106114751766673) (lf 132506789159081) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 112710479126669) (lf 35738221912093) (lf 139104060407996) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3244397) (lf 7969822190145161576584)) (node (lf 3825541159) (lf 136903762043081) (lf 136355548954736) (lf 3825541159)) (node (lf 133602945163411) (lf 16980517101) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 114908697059465) (lf 9298010295745849426076) (lf 3522847) (lf 114908697059465)) (node (lf 837755303000948874) (lf 7583965201) (lf 100065222246416) (lf 837755303000948874)) (node (lf 11745452171) (lf 14832803997) (lf 11745452171) (lf 11745452171)) (node (lf 9002857885867424759956) (lf 132506990739632) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 7305658333200028598407) (lf 136901614297241) (lf 139104664576181) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 1630279) (lf 3473729) (lf 99516339658901)) (node (lf 2214830105) (lf 14832804051) (lf 105564793733166) (lf 2214830105)) (node (lf 11879702699) (lf 127008761233574) (lf 11879702699) (lf 11879702699))) (node (node (lf 13624254603) (lf 3959775259) (lf 136905573990584) (lf 13624254603)) (node (lf 101715094462613) (lf 15638077641) (lf 3293529) (lf 101715094462613)) (node (lf 1482925) (lf 972895731106496662) (lf 131954281152576) (lf 1482925)) (node (lf 132504104607913) (lf 1117020816129196200) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 918828892453707914) (lf 103916399599773) (lf 3293443) (lf 918828892453707914)) (node (lf 1946378251) (lf 15906513101) (lf 3539313) (lf 1946378251)) (node (lf 12416524455) (lf 136903761928345) (lf 12416524455) (lf 12416524455)) (node (lf 1089973376620322962) (lf 16980484269) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 7674638256168252850312) (lf 1532087) (lf 3326245) (lf 7674638256168252850312)) (node (lf 103914386137229) (lf 114912656949392) (lf 126453501706256) (lf 103914386137229)) (node (lf 4094009387) (lf 139103053717661) (lf 4094009387) (lf 4094009387)) (node (lf 1396146124410372118) (lf 1085497268139327664) (lf 1396146124410372118) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def p2568132 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b60d681af0a3d 0x6b427a81ab09f5 0x6be15e829c835b 0x11ba264c4f10991) (w 0x13d624d846f89e2 0x132c28fc4e70909 0x151c1d1854c8abb 0x1586278849a8abf)) (q (w 0x1282251c46b0945 0x128623a828f08d2 0x1274272c4e709c9 0xe622b1c28f0866) (w 0xd6414e4565870e 0x15a627884828acf 0x120a218c3a30861 0xb540d744838ac2))) (q (q (w 0x15ae27884d88ac3 0x65a23bc46b08ed 0x15a426c4197828a 0x15be0d5828e8adb) (w 0x15c624384dd08e5 0x13f22b9c0b50689 0x7640044575824e 0xad415e83448aef)) (q (w 0x15ee2b881168af3 0xfd22bec1e503b5 0xd6c220457f87ae 0x160e20b84108b03) (w 0x4622c2c3d70791 0x33a2c3c28d09ea 0x137425645898436 0x12be26184ae895b)))) (q (q (q (w 0x119424844dd8912 0x3ac077800888cb 0x159e1aa85668b17 0x121a2c6c3110679) (w 0x127c0cd848788ce 0x126c278848e8b1f 0x16462348494891f 0x12da2c9c47503fa)) (q (w 0x165623884b789ce 0x138c25ac4f10969 0x166623284708b2f 0x164623a859103fd) (w 0x122a2cdc08d0171 0xde414e446b88d6 0x11a623484748917 0x14ec23ac2110a99))) (q (q (w 0x118c23f459d8a56 0x105c21f44638272 0x167e189834088ff 0xf2a2d0c0930011) (w 0x163c14645a3870e 0x13c627884a88b4b 0x11ca2d3c4170875 0xfea2d4c2ef095a)) (q (w 0x147c24845ab87c6 0xcac08180a28923 0xe8c1c841f383e6 0x128625081188657) (w 0x46228fc37b020d 0xff22d6c19b0ae2 0xefa2d7c15d02c6 0x16c61fd83f7057e))))) (q (q (q (q (w 0x16ce15e82c307f9 0xf322dac46709b5 0xeac16445b7808e 0x15b62b683ec8b73) (w 0xf601e804100f1 0x8c2020c309067d 0x71219fc13b027e 0x57c0a845bb82ca)) (q (w 0x16f60b482c882a3 0x116a248c4910339 0x4e4000847909d6 0x16fe1d0843288b7) (w 0xa322e0c2c5005d 0x14422e1c1990906 0xe4a2e2c20f0422 0x119c2494393828a))) (q (q (w 0x11402383d08b8f 0x172e1eb83ca8b93 0x127a254c56b0951 0x1054228446788ce) (w 0x119e23384da8ad7 0x122a26dc3d708a1 0x17361b6848b86ea 0xdca2b6c56d0331)) (q (w 0x7ea2e7c0f30626 0x15aa247c28b091e 0x7d4228456b87a6 0x171c26645d188ae) (w 0x171e1d583f4899b 0x14022e9c32908ad 0x6ac280c5230352 0x6b42804523832a)))) (q (q (q (w 0x84e10985408a03 0x132a2eac31106e5 0xc9414e44cb89ce 0xfec0b383be89cf) (w 0xc9c14e43bf87ea 0x17661a784348baf 0x13361c884cd03f9 0x10ec21f81690779)) (q (w 0x177616883728bb7 0x4122efc46503f5 0x11422f0c05104d2 0xc441a045e3864e) (w 0xde416783708bcb 0x17a62b385728bcf 0xdbc2f5c3290819 0x5a421f45ed861e))) (q (q (w 0xadc1a045ef8876 0x165419945f1868e 0xdba2fac1150be7 0xe722fbc37305ae) (w 0x10322fcc2bf056a 0x166408c45fb870e 0x6fc1fb459983f6 0x17fe07081148bfb)) (q (w 0x33a300c3dd0791 0x130c25d46038042 0x130e156833c8977 0xd0224bc4a5092d) (w 0x130c252c33d0036 0x181610e84408987 0x181e17182d906d9 0x1102304c0af0229)))))) (q (q (q (q (q (w 0x182e1d8839b02be 0x18361cd801d0555 0xc3c14e460f8732 0x184e20b84508c23) (w 0x10b230ac2cf06d9 0x10b6206841303d6 0x114230bc35d087d 0xb3c14e461986ea)) (q (w 0x18761d483f48c37 0xa3a2cbc5970661 0x16a408b461f841e 0xa1c280406580ca) (w 0x117e22f80008a03 0x2230c4610001 0x11e409c400188ba 0x11e623d813888bb))) (q (q (w 0x112a09cc47d0271 0x13ac240444b89de 0x11e6276847888f7 0x223ec4e10989) (w 0x130425f400189c2 0x117e260845e8903 0x1182236c49908d9 0x1142db44618932)) (q (w 0x12fe2cb84308933 0x123212ac2550515 0xc7c2f5445f88be 0x103c1908412891b) (w 0x131627a828a8983 0x12a61f584a905d5 0xfa2270c32108a9 0x134c1d244eb830e)))) (q (q (q (w 0x108c22843a588f2 0xa3c23383f088f3 0x134e150838c88cf 0x10aa276c1f508ad) (w 0x5c1a344ef83ea 0x114427784568b2f 0x16a619285e289df 0xa8c2dbc3ab0731)) (q (w 0xad41fa45e3870e 0xafc1fb45eb8572 0xaa42b9462187f6 0x188e1c3842c8ae7) (w 0x744312c41f081d 0x18a616883708c4f 0xb3c1e4462b81de 0x502317c3d90c5b))) (q (q (w 0x2d41a3426584ca 0x18ce16d807a8c63 0x1772231c46309a9 0x3d431444d581ea) (w 0x18a6014816c8bbb 0x18d61cf82b90735 0xcf2122c24508ad 0xb0c2bf46378bd6)) (q (w 0x100c0fd4639857a 0xf5c31c86368c77 0x18f616885d48c6f 0x18fe20f81d5081d) (w 0x19061b880950631 0x35c06c80890145 0xdec1bb829c8c87 0xf4417184ea86ef))))) (q (q (q (q (w 0x740a744eb8792 0x80c00ec39b0732 0x80e1cd860b0882 0xa72322c3b30539) (w 0x183a323c35706a6 0xa72307c399056e 0x6ba1aec35f06ba 0xdb20d7c32505ba)) (q (w 0x7b40a046418c82 0x192e11584408c93 0x115a326c0eb06dd 0x86421e464f84da) (w 0xb3c3004651884a 0x179c1ee82448c03 0xf7c1388456848b 0xfdc0b284408ca7))) (q (q (w 0x35a32ac3d7076a 0x60c0e246578052 0x196e18b84128cb3 0xffa32ec48b0c25) (w 0xde430943ff8376 0xc4430386468cbf 0x198616e829c8c0f 0x198e20d81d50821)) (q (w 0x181e32386070cbd 0x1e2101c3870405 0xf94229465f80aa 0x199e0b383bc8ccb) (w 0x176a334c18702f5 0xa722edc2990846 0xdc223cc48b08f2 0x27404c466b86ee)))) (q (q (q (w 0x19b605781188133 0x1032337c2d709cd 0x3cc1b946718832 0xea410140f3862e) (w 0x18e42d4829c8407 0xa6c1b045a987ae 0x79c0ed4361852e 0x193618b864c8c73)) (q (w 0x13be14d83e309dd 0x10ea339c425087d 0x115233ac451035e 0x107c2294677883e) (w 0xa7417183f48cf3 0xb0c0b383c08cf7 0xb6e16d805c8cfb 0x19fe00c80910011))) (q (q (w 0x149210ac2150a61 0x120c0cc4525888e 0x38c07284608907 0x16ae17c85aa81cb) (w 0x4e60d281a70271 0x69e193831d0819 0x79c22a4681870e 0x1a16161829c8d07)) (q (w 0x1a1e1c386810c1e 0x1a260ea841b081d 0x502345c18907f5 0x142a346c221044e) (w 0x1a3e107859d06b6 0x16c2348c48b06dd 0xbfa349c13b0366 0xc941b7469585aa))))))) (q (q (q (q (q (q (w 0x23c0044697853a 0xdc418f86608d33 0x7ac0ed466186e6 0x1a76209840d0d37) (w 0xd1c1a082b70559 0x1a7e1888412855b 0xc4420681eb0825 0x1a8e0bf845a8d43)) (q (w 0xc4435081db0825 0x1a5e2fb86968d43 0xe641cf8163029d 0x1a3e347852a82c7) (w 0x19a61e886690791 0x1a5e1a085f10d2d 0x1172352c2a30539 0x6ac30f445d88f6))) (q (q (w 0x5400b839e88f7 0xa8e15183448c3f 0x151a18fc31f0631 0xc3c34846a7828a) (w 0x138434846a9853a 0xe6a270c29906ea 0xf7c0a046ab8752 0x15f40f2824b0796)) (q (w 0x1152356c43f0bde 0x92c12083d106ca 0x1abe20b840d081e 0x1a162be86850879) (w 0x103404b86ad0d5e 0x76a356c417081e 0xb5c0f383cf048e 0x79e1ee845108a6)))) (q (q (q (w 0x5041ef826108a5 0x10fc2f7857d03ca 0x91c0d386ac848f 0x103c206809703ce) (w 0xff41f441e7882e 0x10f4117813b02ca 0xd7414e85610586 0x1a2413c83cb07a2)) (q (w 0x25c0f386850496 0x91e0d3840f081a 0xf3e1e582d907a1 0x14de29b84470ab1) (w 0x13e4032c2f700c9 0xe7c154836285ef 0x4fc004817b0296 0x13e604b824b03b6))) (q (q (w 0x5dc0b183390555 0x111c28141638006 0x47429b82f700ca 0x7a42be84f9019e) (w 0x4403e801b053e 0xdc406d861f033e 0x5ec004814b073e 0x25c12581db027e)) (q (w 0xb9c1ec83bd02c6 0xa5c17182df05b2 0xf3c12581db027a 0x15f421e862d012e) (w 0x79c12383cf0496 0x69c207840d012e 0x1960d5856c8037 0xf2a0a5c6a70a55))))) (q (q (q (q (w 0xf3c308416387b6 0x7940a0857d02ea 0x25c00d85ef087e 0x14ea0bbc40f081a) (w 0x474040819f8aea 0x7c05284a0848f 0x82403780730a02 0x14bc3368544803f)) (q (w 0x127c23785b507da 0x1662173c28f0936 0x14bc2a282f7815e 0x1f403082e70356) (w 0x5442908209003e 0x9e4004853b048e 0x15f40e482d10502 0xf4c207840d012e))) (q (q (w 0xae416382bf0622 0x6440c58177075e 0x58c1d083d10796 0x7940a0857d02ea) (w 0x6c21d85ef087e 0x6e207840d012e 0x115c22983290855 0x1f631a82aa803f)) (q (w 0x14e20a8c387073d 0xe6a0bbc53d0542 0x174c215418b870e 0x91e01380d08323) (w 0xf2a173c3e50d25 0x64421444f987be 0x16602c80808323 0xab2214c3d707ed)))) (q (q (q (w 0x105c2294501862a 0x1fc170805e8a07 0xf6c1e6453780f2 0xc0414b83028a73) (w 0x6ac1d183ec8603 0xe6415a85ae8607 0x3421ccc3b70736 0x151609983a38056)) (q (w 0x13b61eb84ed09b5 0xfda2acc48b08ad 0xf94345456d8752 0x16be02380f68aeb) (w 0x174e212825d08a5 0xa72308c3d708a5 0x9bc22a462d85f6 0xb0c15b856484df))) (q (q (w 0x1a2626e819a8d0b 0x6e20781d10035 0x150c2a6834f0a15 0xcf415c84c283a3) (w 0x23c102869a869f 0x69c1858341081a 0xae422042058982 0x107c137468b867a)) (q (w 0x1a4e1ee845684df 0x36234dc06f0235 0x1bc08c46ad813e 0x115416f85d68d5f) (w 0x175e15e81af0ab2 0x1ac614b829b06c5 0x186201fc03f05b5 0xa1c34742db883a)))))) (q (q (q (q (q (w 0x18661ab868a850f 0x1ce039800300e9 0x165a03ac3790489 0x1407b42458026) (w 0xe1c30640f78006 0x18d41e045658aca 0x1240bd45978736 0xe9a0bdc3cb0792)) (q (w 0x7d421e43a788c6 0x1f603e839e83eb 0x6461f281910cc9 0x1292206c3110819) (w 0x3c41b844638622 0xd1c15b84e68c1b 0xaf422042b78682 0x1242ea44e7857e))) (q (q (w 0xed42144049808a 0x175c1fe4665837e 0xf8c2ac468b8882 0xecc3088423053a) (w 0x15740cd468b8d16 0x1a3e1d4801c8abb 0x199430884250281 0x502308c68b0372)) (q (w 0x1994308826704d6 0x199620b843c8c23 0x184411482230281 0x10e621c84288d17) (w 0x142605780a70a11 0x6e4308843908a5 0x10e61eb868b04d6 0x172266c1450999)))) (q (q (q (w 0xee08681090076 0x142428280a90a51 0x66426e82ec80bb 0x14c40a2855285db) (w 0x1426188869689bb 0xae615c82c30b19 0x14a615a82bd0b19 0x12342c68395069d)) (q (w 0x175415c829d0cde 0x1236188836f0bee 0xa84298c06f05e1 0x19be05781fc8c23) (w 0xa3227cc17509f1 0xb3c1e6468b8356 0x2c405a80088d67 0x1ade03785ac8d6b))) (q (q (w 0x18e0d480630941 0x1de1608077005d 0x6a629181ad0a7d 0xaaa0d6c2a105dd) (w 0xaae31a839f0c3e 0x1aca1cfc3a90879 0xeb4214452387b2 0x16fe20a85be8853)) (q (w 0x122a35cc09b0171 0x8d42ef46bb8c42 0x115211ac11508e2 0x18842ac45df882e) (w 0x16cc171829c8d7b 0xe1c0f346bf87f6 0x171e2fc85c68d83 0x1afa2fcc3d707f5))))) (q (q (q (q (w 0x15c40cc46bf864a 0xbe617c862c8d87 0x18b60e081bb0281 0x1b160f881ed08a5) (w 0x11fc33282c30ccd 0x189e1c386268ccf 0x145210bc2170d59 0x117c0e746c78422)) (q (w 0x117e2b8819c839f 0x11b425945718232 0x21e043830701ce 0xf32042c085039d) (w 0x82c09c40e787c2 0x73e15083928273 0xf8614e83b90881 0x11b60c781890ad9))) (q (q (w 0xba073c17501cd 0xb0c1b146c9858e 0x1b2e21f843d064a 0x8562e282150a09) (w 0x84e2e282130a0d 0x10fa0b1c17502c5 0x72282c425044a 0x15741c846cd82ba)) (q (w 0x51434481ac8723 0x1a261d484408abb 0x1af232bc21b0cad 0x4e414546cf87ae) (w 0xf7c13885028273 0x124624881fe8da3 0x64a369c04d00f5 0xf6e02a817507b6)))) (q (q (q (w 0x1b56112841b087d 0x35a28ec6c70a39 0x176c1f046c78462 0x10f620d843c87c3) (w 0x6422edc1830281 0x48428c46d784d6 0x1b6e16880088db3 0x154236ec6cb08a9)) (q (w 0x6dc14a46df8542 0xee41b141318262 0x1b86332847f034e 0x5ea36bc13f0dad) (w 0x69c21646e387ae 0x4c61348130834f 0xf42372c26904c9 0x1b9414a46e782f2))) (q (q (w 0x15ec0cc46e9825e 0x3e00780768af7 0x1b5a03bc1950351 0x6ec1ed41a98872) (w 0x64609f819087b7 0xf6a031c12700c5 0x61c0a043db84be 0x2a605485fe830f)) (q (w 0x146221cc6d909f9 0xc441b645ff823e 0x14d4224854a8daf 0x18f6077863c8db3) (w 0x1bae04d812d019d 0x1042376c3c308ad 0xdf41b746ef8616 0x34c2e080ce8de3)))))))) (q (q (q (q (q (q (q (w 0x75e0eb865a81a7 0x1b8c2e581850321 0x172c0c286e28b83 0x1aee22786ba8cb7) (w 0x104a0f5c1eb0d05 0x1bba341c093012a 0xcec1b9441d883a 0x15bc0d5858e8677)) (q (w 0x1b8e168836c8b1f 0x183a377c6a50b19 0x84c29346f38752 0x5c00983448427) (w 0x49c09184f28deb 0x142c09584fc824f 0xb7417183be8257 0x18161da860489e7))) (q (q (w 0x14622f4c2a50bd1 0x45237bc53b0246 0x2c406846f98b26 0xf5c31046fb8136) (w 0x76c2be86ac8dfb 0x143c107852e83b7 0x13fc0a284f68dff 0x6ac037819889ef)) (q (w 0x164e2c986ae89ff 0xe141ea847d09ad 0x11f60b2866687ab 0x15f226bc3b507e9) (w 0x51424842018402 0x16562ca83368afb 0x14820f8c1f1045d 0x13d408b46678506)))) (q (q (q (w 0xbbe03782ee89eb 0x462380c2d505f9 0x55c35146c38d86 0x6640418035001a) (w 0x11ac08c81170336 0x11820abc1e308ee 0x664041800d006a 0x15a435781170336)) (q (w 0x18a2006c06f08de 0xd60a383ad0436 0xa32041c15b074d 0x51e251828f02ae) (w 0x55e06881af0101 0x2020adc2df0799 0x115a064c1070192 0x634040421b878e))) (q (q (w 0x8940a0418d8312 0x85410943a7845a 0xa0614085208427 0x10ea051c0a301a1) (w 0x49429d434f869e 0x35c00c86b88c53 0xa42c0816d01b2 0xed430281c1045a)) (q (w 0x14d412a85188c0b 0x4ac29d42558a76 0x119e0d584668257 0xbc2351c44f0799) (w 0xcbe257811b065e 0x162601280b30b11 0x1fc07d801301a1 0xa02009c0210102))))) (q (q (q (q (w 0x1bc25040fb8d5e 0x126c09c85868d73 0x28a09cc11908de 0x7d2051c299057a) (w 0x88c21e41f583da 0x10f6307860a8447 0x7c621d81f10881 0x6ac2b7806f0905)) (q (w 0x120e00a81528877 0xe9204bc09703b9 0xd74221415982b2 0x68c1d08562874b) (w 0x1952221c3fb07ea 0xf5c22b801f035e 0xe241d6857f027a 0xb0409b80a28ac7))) (q (q (w 0x4de167860c8147 0xb061b685af06dd 0x16be12e82610281 0x16c609d83e50b61) (w 0xcd419b831b060d 0x15ec11c85c2860f 0x8fc27a828c8c17 0x6ac037860b046e)) (q (w 0x183e16a863289eb 0x15fa1d1c12d0745 0x352319c5f902ce 0x160418c80910116) (w 0xa5c016835d045a 0x17a2045c3b90532 0x29c2504091852e 0x3a408243b9841e)))) (q (q (q (w 0x10941ee83a48bd3 0x2021d2c2250ba6 0x165433644258266 0x6bc35f4595815e) (w 0x18a6314850a8d7f 0x56a381c4450a9d 0xafc380415b85aa 0x1c161c386828e03)) (q (w 0xd8a041c2b10105 0xe7c34483270b66 0x15042ec85068563 0x11bc272849b0516) (w 0x4d4040436388e2 0xa641848690826b 0x16ce37886f6873f 0x17660de82270529))) (q (q (w 0x49c28b812109f5 0x49e09985d88243 0x13ba054c11f0151 0x70401a411f86f2) (w 0x4ce09283b8806b 0x4a0e0c29709e5 0x4b43024013825a 0x22604480b88773)) (q (w 0x19da0acc1a502b1 0x111c29a41a584ce 0x142a279c54f09df 0x76420944fb8bfe) (w 0x7840424517862a 0x14fc1088556810b 0x10ec2a441e18a5e 0x177c0c786128bb3)))))) (q (q (q (q (q (w 0x181605886ea8bff 0x104233bc5670df5 0xcc20ecc31703b2 0x84424743178542) (w 0xdc418f83728d13 0xf240c383d0863f 0xf26057852c830f 0xa5c36c85a90b4d)) (q (w 0x149429946eb8766 0x14ce37584f28a4b 0xc9619281af0cf5 0x14ce299848b09e5) (w 0x7d41de86270d81 0x7940a043bd827a 0x17419b41e58b06 0xa841c684cf0976))) (q (q (w 0x8940f383830a8e 0x150c18281410432 0xe8415c83af03ca 0x105c2d3847f0bde) (w 0x4a412a42198db2 0x128c28c853b0a16 0x2ac2864129897a 0x4a418b83330a5a)) (q (w 0x19440f280ab860a 0x82436c813d0446 0xdcc04982008253 0x79c1e180ab0b06) (w 0x4a40a0821d0452 0xb0c2a186cb0412 0xd24342835f06ae 0x1b6420b83df0432)))) (q (q (q (w 0xdf436c85030916 0x8a41be82728157 0x4a622786c50282 0x11bc29a80a90a31) (w 0x9541ab85430936 0x63409540a98412 0x2a4285412b823a 0x4a4138826b0256)) (q (w 0x122c1af82bd058a 0xbd41ea40a98156 0x6ac233838d07da 0x151c14185210542) (w 0x127c26485b50a92 0x1134200828b0936 0x14ec36c85a70742 0x94c299822f0256))) (q (q (w 0xb1c15f83af0412 0x17bc0a0826b02fa 0x2ac22786c5082e 0x169c24582b90a86) (w 0x151a094c6d90152 0xa2c24d84c909a6 0x150c2d383a10a76 0x4ae36c81e70706)) (q (w 0x4ac08e818d0241 0x94c15c8129043e 0xb1c15f83af0412 0x50413582710b4e) (w 0x1b1420b80a90bde 0x2ac36c848b089e 0x2ae161847e8153 0x1b6424580a90cca))))) (q (q (q (q (w 0xc6c1a840a989e6 0x9f40da819e8253 0x6e20d801a8257 0xd041b7808d0011) (w 0x1b5c18884a505a2 0x6e00d8186827b 0x17406d83050be9 0x5f61b8836d0c52)) (q (w 0x24e04a80930b05 0x8740f383c302f9 0x150c1ae83490452 0x184c1ee85ef0c8e) (w 0x13cc05486d9082e 0xa7418e836c812b 0x199437082c30786 0x17bc1ae8647012a))) (q (q (w 0x13cc30983dd082e 0xef204ac0a90db2 0x5040f681f50156 0x184c2ef83d7012a) (w 0x1b6405484f30bfe 0xcc415083c8812b 0x26c2f440a98666 0xa8405784cc8157)) (q (w 0x35c0f780d082fb 0x63620b85ee830f 0x5020f2c469065d 0x1428041ed831a) (w 0x11fc0c6864883df 0x47c2d441f58bbe 0x87618882448433 0x1a3a0fac5ff03e9)))) (q (q (q (w 0x576355856d02ba 0xa7210fc16b0d91 0xdb2111c6810d0a 0xc4417f869505ba) (w 0x69c25242298a52 0xb1c0b583c0834f 0xd4c18584c284ab 0xdf430642738532)) (q (w 0x32609680c8857f 0x136a112c22503ed 0xda422b42c38d76 0x10cc14483f0858b) (w 0xe1c31786868513 0x5460a8854a858f 0x152a0f3c1e70a95 0x88c09e42dd8d3e))) (q (q (w 0x101c209854a85eb 0xe6a18dc3050706 0x9e40bd431d8d9a 0xcc62c1854a865f) (w 0x19ca199c64707c1 0x7bc2a543518c8e 0xf040b480d883df 0x10842fd416984aa)) (q (w 0x168c2a543538c46 0xc46188854a86af 0x152a0eac1d50a95 0x103c2a54369883e) (w 0xef6208854a871b 0x109a1c3c3870a95 0x100421543d58802 0xfc62bb854a87c3))))))) (q (q (q (q (q (q (w 0x152a203c40b0a95 0x10040ee44098812 0x102e20b854a83bb 0x152a185c30b0a95) (w 0x100418c430f861e 0xc5618a854a8633 0x152a0efc40103bd 0x17542a5440f8832)) (q (w 0xe2620083888823 0x152a209c5ed0a95 0x184c2a54417885a 0x106e311854a8833) (w 0x152a20fc5e30a95 0xb6c2a544218982 0x80e101854a85b7 0x152a213c58d0a95))) (q (q (w 0x1004320442b8c0e 0x3ce079854a885b 0x152a233c64d0a95 0x1aa42a5449f8d42) (w 0x13062b2854a8947 0x152a231c4630a95 0x10040c8440d881a 0x1326281854a8323)) (q (w 0x152a102c2050a95 0x100400f44cd8c4a 0x133e331854a803f 0x152a269c69d0a95) (w 0x19742a540498092 0x1236246854a8a03 0x152a281c5290a95 0x18fc2a545098a12)))) (q (q (q (w 0xae615c854a8a53 0x152a23fc47f0a95 0x17ec2a5452d8d82 0x6a620081a88a67) (w 0x152a2b2c4010db1 0x10742a541d783ae 0x15de20085c0883b 0x152a08fc401023d)) (q (w 0x1b5c2a545838d06 0x168e368854a8b1b 0x152a2d3c6ef0a95 0x62c2a5447d88fa) (w 0x158e20085628317 0x152a045c4010115 0x100418f45c18ce2 0x17562ff854a863f))) (q (q (w 0x152a049c0930a95 0x4f42a541ed83da 0x6960d2854a827b 0x152a137c26f0a95) (w 0x18f42a5418d831a 0x145e28b854a8bbf 0x152a0ecc1d90a95 0x1c142a5401b8036)) (q (w 0x88e111854a8bc7 0x152a0fac1f50a95 0x8a42a545e58bca 0x25e20080968453) (w 0x152a0d3c1a70a95 0x100410c427384e6 0x87610e854a8433 0x152a163c2c70a95))))) (q (q (q (q (w 0x19e42a542f585ea 0x17a636a854a8803 0x147a1a9c3530a95 0x164408d412d825a) (w 0xfbc04183ec8a97 0xfbe1ee86b28107 0xa6c16783790859 0x4f42d482fc8537)) (q (w 0xbf62c6850305aa 0xfd213ac18904e9 0x110a15cc2b90a06 0x10b62a6853b0b3a) (w 0x19c2ae83870a8d 0x150c21682f309fa 0x148422984150572 0x6e40d981890242))) (q (q (w 0x7e431081a30376 0x19e245837d07ca 0x4ec09f85db0b95 0x19e033848b0dfa) (w 0x19c22b81890b61 0x115c0c2835707ca 0xfe2033c3e500ce 0x62423c83b30cea)) (q (w 0x175420584c906f2 0x172a033c3e500ce 0xbec1ff41218712 0xe240b180948573) (w 0x6405142fb80ce 0x6cc0f8814f000a 0x18742b685c7035e 0x4ec09f81f905f6)))) (q (q (q (w 0xf9424583b30572 0x1603381a906fa 0x115c23681850241 0x1603383e5000a) (w 0x9841c482e70aed 0x28e03380050322 0x19b406a821306c5 0x3c07b859b0a86)) (q (w 0x684348833d00c2 0x7e409f82310dee 0x98412981a90276 0xe5410c857504e2) (w 0xfdc0c283cb072e 0xa74190832d082a 0xf941618621023e 0x140c881890146))) (q (q (w 0x984142400f80ce 0x7e400780050322 0x1af2002c0670352 0x3e0cf83e50372) (w 0x3e00781bb0d9d 0x3c138826b0ded 0x19e2f585b6801f 0xbe414e802b0849)) (q (w 0x1c02f83750386 0x3560e185aa8147 0x10e406a80a309f5 0x28e1be86f7001e) (w 0xfdc0a0816b01b1 0x113c0f982670d7e 0x3c27d868d052a 0x47437b84390386)))))) (q (q (q (q (q (w 0x1592007c37d0146 0x35637b80a384f2 0x1422090c5f30231 0x23e16e8583011e) (w 0x19c14e414f893e 0xe1c31783d705b6 0x9601280ce80cf 0x5c20c2c2110515)) (q (w 0x9f419741718302 0x64609781068313 0x686029812f0a3d 0x2e406080ef0ace) (w 0x30613d8003016e 0xa7418483770dc5 0x2dc05c81a1005a 0x7da0d0c27b0006))) (q (q (w 0x109c0ef837d07aa 0x13413e81c68353 0x1ba4372810500a2 0x2dc09780c30342) (w 0x1a320d0c27b0006 0x4bc0d080d90bc2 0x30413d8003016e 0x1cc168804a8343)) (q (w 0x6c402881830262 0x1b6a025c12f052a 0x40431540738006 0xc0419d82c88203) (w 0x1cc080810b06ee 0x5040b38127017a 0x4bc05f8295013e 0x2fc06080b90096)))) (q (q (q (w 0x9ec00180b70342 0x1ce081862a8097 0x12e07781a10096 0xbfa05ec3b50b01) (w 0x362060c02d0052 0xf642b380c100e6 0x6fc14a85fd07fa 0x362039c12f044e)) (q (w 0x159c14e84c30646 0x3040e0862a8183 0x1cc1d683b702d6 0x1ce0978227017a) (w 0x159c02984990209 0xc10f83f30d5a 0x14c08640bd813e 0xbc3568567064a))) (q (q (w 0x6a2017c09f0006 0xd6401d80d90576 0x160401782970532 0x6e40a0809f017a) (w 0x9ec37482790386 0x14e2017c6e5025e 0x1440828047008a 0x1b9401780bf0d1a)) (q (w 0x2dc097804b00e6 0xbe13d80030172 0xee1bb80eb0211 0x1160d182530d9d) (w 0x103414e832905e9 0x11e1c3841f0c5e 0x19a2025c37d01a9 0x9e429d4051859e))))) (q (q (q (q (w 0x4ec1e084c080a7 0xbe41fd407387d2 0xc9c1bf84588173 0x2fe2628114817b) (w 0x50c12985c70ab1 0x10ca060c19b051a 0x35627284650c76 0x406092820f0b25)) (q (w 0x40e2b2806f0501 0xe3204cc30d0131 0x50c1c3818b0b7e 0x13940fd81fd0392) (w 0x88c151412588ca 0xc441a3412f853a 0xc2c1a041318552 0xb72097c223025e))) (q (q (w 0xf3c02485090b42 0x1261c38131025e 0x4be1a983690a65 0x5ae058835b0b3d) (w 0x4020a8c2a902a1 0x640a84101814e 0x2340f740198262 0x4c605882b6811b)) (q (w 0xba0a8c0b10681 0xdf421c402f800e 0x686188836e8307 0x183a0d4c517029d) (w 0xe1c26941b18042 0x2d401081868367 0x6ee050829c8373 0x53a0dfc2330ac9)))) (q (q (q (w 0x9b41be858d0dda 0x9ec11981bf09e6 0x6fc13c8534837f 0x7061c3801c837f) (w 0x220dfc1bf09f5 0x77e05a81c7805e 0xd642b382d50cc1 0x35c0f980ff0192)) (q (w 0x18140ef80cf01fa 0x6f40938029044e 0x1bd2064c11d037e 0x154004810d0196) (w 0x3fe06486e48197 0xa5411080c90281 0x6f60df811d01fe 0x24432f83770195))) (q (q (w 0x202065c0090042 0x4141bb80c70af2 0x32c01780ef0216 0xa540df81bd00aa) (w 0x1512017c11d01fe 0x2c404d803b06b2 0x4740df80ff005e 0x31e05a8602805f)) (q (w 0x27c302802b0075 0x13407781048077 0x27c063803b0012 0x4740df81410442) (w 0x99401781b70192 0xbe064802f036e 0x159c06685d700b1 0x28c18a83410077))))))))) (q (q (q (q (q (q (q (q (w 0xa5405884470a9e 0x14d40df811d036e 0xf9c14e405984f2 0xf40408193056a) (w 0xcf400480c3009e 0xec18884a50682 0x8040df80a3083a 0x4740db829504f2)) (q (w 0xf6223854e8077 0x9e429a80590076 0xee0df81270282 0x18e2027c35b0319) (w 0x190c06c841d013a 0x54c001853680b3 0x2761dd816d0906 0x2741ee83870311))) (q (q (w 0x16402783590ace 0x9ec0a082770052 0x6fc01780a304fa 0xec1498291023a) (w 0x13c135803c809f 0x13e13c803b0a6a 0x81419e83950985 0xfec17c83550616)) (q (w 0xec0c783f70c42 0x13c13c81c30146 0x159c02c409d837e 0x9dc01482270b56) (w 0x70c13c809d0282 0x47401d80a3009e 0xbe01781bf04f6 0xac1de81e901b1)))) (q (q (q (w 0x159c1b4848b0622 0x28c0d2840105c6 0x6fc017822104ce 0xbe13c811d09e6) (w 0x159427981830349 0x50201dc02f04f2 0x9605a868d004a 0x10e40df80b1038d)) (q (w 0x162c21c404f805e 0x64401f866a80b3 0x34c067802d00b2 0x9a4012804f0522) (w 0xbc21c81bf023a 0x10414e402d8076 0x159c06880270022 0x16405a802500b6))) (q (q (w 0x4740168109021a 0xec0178439037e 0xd6405a8246804b 0x34415d8344804f) (w 0xddc1ac8027009e 0xbc21c81bf023a 0x9e42774025804a 0xd14008821e804f)) (q (w 0x8ac32581df01ae 0x9404d811d06b6 0x460178439037e 0xb60df80b5009d) (w 0xf8434985670bc9 0x44050837d08aa 0x9b401d8025005a 0xbc013854f0872))))) (q (q (q (q (w 0xb8403c4011837e 0x6c42b3402580fe 0x4742c68629033e 0x9e10e84630022) (w 0x9c1bb83590c51 0x9e00886f708c6 0x18a437b809106ed 0xe24334402d8022)) (q (w 0x5c00a8003073a 0x3c4013824506d6 0x159c02b807b00e2 0x18a4010811d0dee) (w 0x19f200ac011033e 0xdac174801507e6 0x2041ad802d048a 0x1bdc2b3805700f6))) (q (q (w 0x67c3148021023a 0x4dc37b40158022 0x179c13a40178022 0x4b4085809f002e) (w 0x159c02b8081002a 0x8437b802d023a 0x560088629033e 0xa740a082a50b79)) (q (w 0x1ea00bc05700aa 0x35c05080170dea 0x8400a81b901a2 0x18a437b819f016a) (w 0x67a00ac011023a 0x8431440178022 0xf3200bc011002e 0x5942ed82df0c1e)))) (q (q (q (w 0xa7401281b901ae 0x34405086f50122 0x1bdc3148017016a 0x474008819f002a) (w 0x6bc19c836c802f 0x18a400b83550ac2 0x18a2013c011002a 0xc42016c0110c62)) (q (w 0x1834013802d0aca 0xd542b081af0dee 0x4400a8629002e 0x3ac2d9854e802b) (w 0x5e00886f70626 0x14ea013c5f10539 0x2c40f7402d8606 0x5c2ef8008805f))) (q (q (w 0x159437b8535088e 0x1b4a00bc0150022 0x2401585030086 0x10442fb813106ee) (w 0x47407883110342 0x67c37b8629002a 0x412015c0170022 0x94201dc09f04b6)) (q (w 0x10613f803f83ba 0x2ac00480ed02e6 0x47409f805504be 0x1bdc3148017002a) (w 0x10e0158011033e 0x47400b803b0081 0x10413187028083 0x1bdc07680070056)))))) (q (q (q (q (q (w 0x5e400b80110c52 0x5940ab4007802e 0x41c0a080290c0a 0x3a4058809b0076) (w 0x5408e80070012 0x67c37b8629002e 0x262003c0430022 0xa414e814103a6)) (q (w 0x3a4058809b0746 0x15c00485670cee 0x67c0218007009a 0x4408e86290dee) (w 0x92003c017002a 0xf7420c401182ce 0x425382cc802b 0x7fc0e4831a8003))) (q (q (w 0x146200bc145039e 0xc3c2e0402586fa 0xae057852a8053 0xd7c1ae83dd0a01) (w 0xe1423084c68077 0x2bc02485428083 0x13d43334043814a 0x18d40dd8168809b)) (q (w 0x13e11183870316 0x11c40c282390c11 0x19c2794055893a 0x1342a440578aca) (w 0x49402a8542809b 0x14ac2ce814f0086 0x14d42a68057009a 0x123202ac565070e)))) (q (q (q (w 0x81c34c818b0b92 0xe1c024801905ba 0x15602a853a80af 0x165c039813b02f5) (w 0x24167814d0c6a 0xe1c0eb80570cd2 0x178c0d940578506 0x1661c38413061e)) (q (w 0x16e37b837d0079 0x85c0a0862d0cbd 0xe1c30f8021006a 0xbe415385b8806b) (w 0x18bc01a8059053a 0xd60108387058e 0x15c0a68601009d 0x13343634057870e))) (q (q (w 0x13c0ed867f0292 0x6cc1c386010446 0x8401a84f300ae 0x16c31584670012) (w 0x1bdc29a8629023a 0x159402a8007033e 0x1560568118806b 0x146202bc5090a85)) (q (w 0x102432d405b8de2 0x19e1eb84db08ae 0x36c141805b004a 0x1594026854f01c2) (w 0x2bc02b405b8a6a 0x1c62478057814a 0x1c2039c51d0a2a 0x1c62ad85250422))))) (q (q (q (q (w 0x153401586890a55 0x1c41be81a10a86 0x8f411c805b00e6 0x159406d853501c2) (w 0x1c611a80be80b7 0x1ce1eb8637077d 0x122c17e83d7077d 0x9a03cc3110be2)) (q (w 0xb0416783c3017a 0x61424585cd04a6 0x14242f285f1011a 0x206188852b029e) (w 0x122c34a806706d9 0xb6c37e85f90172 0x8dc146406787ae 0x68c033408d8c16))) (q (q (w 0x45c237849b011a 0x1bc2b282830a42 0x16c29a82830a42 0x19c026853480cf) (w 0x1674038404d8a9e 0xc44114807280cf 0x1e40158542811b 0x1c429a4079814a)) (q (w 0x84424d8081014a 0xb6c14e40718a56 0x17c42e682cf0786 0x1c42378115014a) (w 0x1c6188814f0a9a 0xac29a80670a55 0x16c01a80710a86 0x1362a78565009a)))) (q (q (q (w 0xbc416980370001 0x13bc0264001835a 0xb6c17c40378a76 0xc1a026c3d70c66) (w 0x425984ab096e 0x43c08880e301ca 0x600385430542 0x1bc1c880b30295)) (q (w 0x6d40b2852101ae 0xc142d980130346 0x47419a83370692 0xa840cf86290042) (w 0x4e00385430a8e 0x184290812b00fd 0x12f423b811b0d36 0x18a4010811d0026))) (q (q (w 0x13a42184013833e 0xb2c22a81e5082a 0xc142d9836d01fa 0xb202dc0070a86) (w 0x10542da845107a6 0x16c18b84bf0972 0xa0c32b85210692 0x294089802b0b12)) (q (w 0x240cf8629023a 0xa8437b84670c56 0xa22016c0070a86 0x139426c8451082a) (w 0x12a425584f107a6 0x15ac144405b85d6 0x12d42da84e307d6 0xdb418283370972))))))) (q (q (q (q (q (q (w 0x4c179805b0596 0x150c1508001005a 0x14d42a68547000e 0x119c31580090016) (w 0x50402685490abe 0x48c012826f0ca6 0x1594279819f0dee 0x629d8035006e)) (q (w 0x15fc33a842305f1 0x108c14e400b87ae 0x9603680548027 0xd3a016c34903e9) (w 0xd6188840b0856 0x1a92005c3a90015 0xde1a083450612 0x1594021404d8ace))) (q (q (w 0x67411d81fe8087 0xa74001805080ab 0x1540a1863500fa 0x9ec1c38059029e) (w 0x119424385350a42 0x1abc037847108e6 0x10c2b2827d0a42 0x185a021c27b0a56)) (q (w 0xe640e04051881e 0xd8411140558756 0x59c380807e80b7 0xe6c2cb866b0042) (w 0x19e31a807d0556 0x44411e823f0921 0x1b60038543015e 0x152c08d823b08bd)))) (q (q (q (w 0x1b403ec06f00e3 0x180414e86350286 0x14ac0578059007a 0x148402180070a86) (w 0x9f413d8565070e 0x10e1c38054807b 0x193a01ec03d0a69 0x36c02b405586fa)) (q (w 0x151c037857c80b3 0x112411e823f00b2 0x159c02a851280b3 0xddc2c686150786) (w 0x3dc156406d8622 0xc442f285f100da 0xf413d8057029e 0x2bc2a180a5014e))) (q (q (w 0x10202bc4470892 0xe3c0358069039a 0x52c2af807103fe 0x132c22485470a92) (w 0x15c08a847108ca 0x9f4290827b00b2 0x9ec2958095007a 0x9f42be85208083)) (q (w 0x44411e823f0a8e 0x1c2a180af007a 0x15e13d80410a56 0x9f4290814b00f9) (w 0x150c29580af00ae 0xf413d8041000e 0x1bc03c80708083 0x38413e85210296))))) (q (q (q (q (w 0x13cc1eb80550a32 0x112401e827b0a56 0x7f201ec041012a 0x51403581ff010a) (w 0x125c08a81190066 0xf429a403388ee 0x1061898150807b 0x16ea02ac1950389)) (q (w 0x6541014057832a 0x760ca801c80b3 0x1962034c1950d1d 0x6540ae406b832a) (w 0x1c60ca831c80db 0x10a03cc1950381 0x1c2a14043832a 0xebc009843e80fb))) (q (q (w 0x601e80008027 0x1ca01ec29f0655 0xb6c046831105f2 0xccc0a0407387ae) (w 0x168c2f481ec80ff 0xd741c080148103 0x25400040158102 0x14432284408003)) (q (w 0x58400e405186ba 0x761c382550316 0x61c19f815f0281 0x4c220408181ae) (w 0xec421e401386ba 0x2360d583ec810b 0xc6204ac3d30105 0x1bc408483230136)))) (q (q (q (w 0x191c158409986fa 0xf8c32a815f0026 0xe6c036806900e2 0x8cc00040698752) (w 0x1c613c800080db 0x204dc2810001 0x974000409d83aa 0x2860ba8000813f)) (q (w 0x2051c1790001 0x3d400040ab87e2 0x2c60788000815b 0x2059c2510001) (w 0x9fc00040b984c6 0x2fe1258000817b 0x2061c24d0001 0x90400040c7849e))) (q (q (w 0x32e12180008193 0x2066c2610001 0x177400040cf8492 0x34e036844a81a3) (w 0x203ac0750001 0x174c00040d781e6 0x38e26a800081c3 0x2072c4cf0001)) (q (w 0x39c00040e98a52 0x21e036808681cf 0x2075c3db0001 0x16bc00040ed8dce) (w 0x3c627c800081df 0x2079c1630001 0x76400040f5874a 0x3f6036817081ef)))))) (q (q (q (q (q (w 0x207fc1370001 0x173c000405380a6 0x41e15f8000820b 0x207dc0fb0001) (w 0x1b40194001807e 0x41c1be821a8067 0x69c004403f8172 0x115a036c3110352)) (q (w 0x9c24585cd05b2 0x27c0a041078be2 0x96012845a8213 0x24618f80910011) (w 0x24410985d90a75 0x28c0b7809b020a 0x5dc2ca85268123 0x192082c54300de))) (q (q (w 0x244082806f0abe 0x11541b9804b060a 0xf8414e83d3078e 0x5bc04d84e1003e) (w 0x152403880cb0bce 0x1a9c2c740658e06 0x1a5a048c09b0422 0x94c2a180b3012e)) (q (w 0x1adc2d280a5015e 0x26c0d5809109ba 0x26c029806500de 0x1bda085c5490a56) (w 0x16cc04b80b30172 0x1c0c03280710216 0x150c1d3833280cb 0x15c405380af0a0e)))) (q (q (q (w 0x5bc050814100de 0x14f40a285e700ca 0x25e04d80710a4e 0xa74066808b0281) (w 0x5ac1cf83410002 0x2bc283854306ba 0x149c2f380a5014e 0x414066807e8117)) (q (w 0x7fc0e484050166 0x164c238820908ca 0x51404b808b0d5e 0x1c404d853d0a4e) (w 0x19b203fc5e700ca 0x824199854300de 0x15a4234849b0ade 0x6ac2f381970912))) (q (q (w 0x37c012408b8136 0x15ec105825701ba 0x10ec28d84690b86 0x13fc01f848900de) (w 0x2840a081550116 0x1fc0d5806502de 0xc4c08340258136 0x94c2a184e10002)) (q (w 0x16b42d280a5015e 0x26c0d5806f0136 0x26c03f80250296 0x117407e40018a56) (w 0x42a440258302 0x2e404c40018e06 0x1c08e86f70c52 0x4222854f007f))))) (q (q (q (q (w 0x32c00f400180e2 0x7e1c485cb07ae 0x1c0a032c06f0135 0x68c176401f803e) (w 0x135c16586fd05e6 0x161423c816f0282 0x3cc04d85cb07ae 0x7c037862f0e06)) (q (w 0x600083890136 0x23428683a101e9 0x1b0c1e48542803f 0xd942f5806f067a) (w 0x16a42c2816f0916 0x26c2e583d709da 0x137c00f407f8bce 0x14f41e981470266))) (q (q (w 0x154404d807101c2 0x1c4048853c803f 0x1fc2a8801f0aa6 0x1c429e401f80ca) (w 0x68c36785510356 0x26c2aa809f003e 0x18dc3088542803f 0xd940cb8489095e)) (q (w 0x16140b7848b0596 0x26c38185cb09da 0xd1401e854080cb 0x14fc28385670a0a) (w 0x8241a8859c807b 0x126c2a1803d051e 0x29405380af0996 0x16b403884850ad2)))) (q (q (q (w 0x51438185e70336 0x19404d806f0136 0xe240008445003e 0x1c0c04f86ce803f) (w 0x1960d58548807b 0x401e809b00a6 0x7e295801f0346 0x7ac2e883c70165)) (q (w 0x1c0c0258371013e 0xcda000c01f0002 0x33c1624017802e 0x7e2e583d70b0a) (w 0x82c12b80950795 0x1a2c0d5816f0122 0x14f428d84ff0ade 0x121c2da809b0aa2))) (q (q (w 0xf6237849b08e6 0x41419b81ab0dbd 0x5142a5819b080a 0x1c4058809b007a) (w 0x2bc1c48703003e 0x11cc2438471096e 0x406d85430c12 0x14c2025c09b00de)) (q (w 0x26c323833d053e 0x2942b3834280ff 0x78408086f90a1e 0x14ea045c09b0a7e) (w 0x14c414f808b0356 0xf44165836b00fe 0x5140cd819d02de 0x11cc24384ad007a)))))))) (q (q (q (q (q (q (w 0x18040258103022e 0x1c405880db0136 0xe240008703003e 0x86401b40018a56) (w 0x424367401f823e 0x126c06081a30852 0xf6239846f090e 0x26c00f80a50232)) (q (w 0xa2a00fc3d7000a 0x19b2022c4a1008a 0x26c00f8543007a 0x402983d7000a) (w 0x56a00fc09b00de 0x158c273829d0196 0x19d402a80570846 0x15b430e83a90016))) (q (q (w 0x141eb801f00d2 0x1600080710136 0x142c005c3ef0099 0x29c2a4843b02de) (w 0x56200fc09b014a 0x139406a84350566 0x11c40d584030396 0x7c08c84a10b32)) (q (w 0x2a00fc09b0716 0x12840b78511014a 0x155c0d5843b0266 0x20a005c09b003e) (w 0x161c018817f004a 0x10405280090d86 0x1d42b3804d0ae6 0x17140d5814709be)))) (q (q (q (w 0x784108820d0416 0x26c038838b0016 0x562005c001000a 0x155c21a8433069a) (w 0x12842b784030396 0x11c427280af05ee 0x11d4336846f0936 0x41c5800b0a86)) (q (w 0x1bc029809b000a 0x4c285400b8136 0x15bc23d80138412 0x464237849b0a92) (w 0x1d43238037014a 0x2c000809b000a 0x96032809a803f 0x940998013051d))) (q (q (w 0x19b4237849b0536 0x2c002801f0a86 0x26c03780530002 0x605e87030a56) (w 0x401f80b10ded 0x5a000c0710e06 0x1a8c05940058542 0x38c16880d1080e)) (q (w 0x79c07b80090146 0x1b72005c0010816 0x12842c3820904a6 0x18a4205806f00ee) (w 0x22009c0010136 0x40058093015a 0xdcc20380b28017 0x102c22983c3078a))))) (q (q (q (q (w 0x11f415e8134803f 0x2e407781ed00be 0x8c00f809f019a 0xc00085e70946) (w 0x1bc2cc852a8007 0x26c20586dd0412 0xcc40e4862900ba 0xd419880c90002)) (q (w 0x17d200fc0010a5a 0xc06d8367005a 0x4c005801f060a 0xd42a1805d0a76) (w 0x4314852d03ce 0xf141b380b28007 0x8bc229809d01ca 0x11fc0c681f501de))) (q (q (w 0x16a2005c1e70816 0xd400580030d62 0xe00080bd0a5a 0xe1c024808f016d) (w 0x400680d28017 0x15bc24d809b0356 0x84c226809b0a76 0x362a486290006)) (q (w 0x2a009c00100e5 0x4009800b8032 0x11bc24d80448027 0x17429d86af00de) (w 0x26c314800d0026 0x164a001c0030426 0x149c29e80a7028a 0x6ac35c400d8a0e)))) (q (q (q (w 0xe05e80028027 0x4e2a4805d0025 0x78c2da809506ad 0x161c239816f02fe) (w 0x403786af0d86 0x1bfc04d81ab0716 0x17404d853b0026 0x7e31480010016)) (q (w 0x10bc00f86f300b1 0x400583870136 0x18a4009853a803f 0x3ec09284708027) (w 0x8e00085270a82 0xa640a083ad0981 0xe1c0798417025e 0xc140378120804b))) (q (q (w 0x84c0e88013004a 0xc04d8629003e 0x4005805d0a86 0x6c1d7861a8007) (w 0x14ba005c08500f2 0x11c40d58557024a 0x26c03786af0942 0x163a009c0230002)) (q (w 0xc006806f0296 0x362a486290136 0x6e04d814b0d6d 0x6c05282870bc9) (w 0x152404d81ab0002 0x18a4001800d0a76 0x6e0a58592801b 0x29c285401f8a56)))))) (q (q (q (q (q (w 0x8e04d801f0a56 0x18640b785230539 0x14340a283110ae2 0x824000809b041e) (w 0x26c03782150a56 0x9c0638522804b 0x294013c3110a12 0x8541398001004a)) (q (w 0x18a4000800d0046 0x26a006c0030a76 0x14286401f803e 0x12dc232809b041e) (w 0x1abc238852b0996 0x150c02e801f0136 0xc314853b001a 0x13aa001c071017a))) (q (q (w 0x4f402385a705ae 0xe1c014800306b6 0x14b4014800b0002 0x41c380bd0136) (w 0x6407180aa800b 0x41c3831105ba 0x362ce80128017 0x4e20980c30841)) (q (w 0x2c2a1802b0019 0x18bc021829c8017 0x41c380130136 0x2f4002800b001b) (w 0x3bc1ef84c88017 0x42f4818d03da 0xc000803b0006 0x179407186b48033)))) (q (q (q (w 0x4001835b0622 0x15240d585ac803f 0x2bc29d814b00de 0x7c011c5430136) (w 0x3fa012c52b0016 0x31c1e6402986f6 0xd741af82df0cc2 0x119400b402b8006)) (q (w 0xcc23884bd09a2 0x1bc29e81770cda 0xb605780010136 0x164c27b80eb0281) (w 0x144104822d00c6 0xc000809b0052 0xa600f8543015e 0xbbc24082af0251))) (q (q (w 0x12c425e8595066a 0x96401982a10272 0x14642a7854700de 0x26c057802d0052) (w 0x10bc00180bb0002 0x42f4801f0a86 0x2f401280190006 0x1840cc40198016)) (q (w 0x31425e807b08d6 0xb9401082250152 0x68c0358437060a 0xfd42fb83710282) (w 0x32c00484d707f6 0x5bc05180bf018e 0x148c07380d70056 0xd241ae83d9059e))))) (q (q (q (q (w 0x150c04d80010006 0x14aa00fc0bd003e 0x2f4012801f0032 0x1ad42f240198016) (w 0x418880e30006 0x11dc03781168043 0xd1c14f839309a2 0x1b40048383016a)) (q (w 0xb3c2fb85cd01b6 0x151c010856706b2 0x4188802f01c6 0x2c04d80190006) (w 0x86295800b0046 0x118c05a8355004d 0xc4401780e30012 0x6a004c0030002))) (q (q (w 0x150c04d80af0b3a 0x2c00c80210012 0x3b2004c0bd0a56 0x400a400b85a2) (w 0x3c22b40158006 0x44027400f87ae 0xe1c001818b0556 0x22406c40118002)) (q (w 0x440a4815f0102 0x7407880e90282 0xc04d838700b6 0x540cf8007023a) (w 0x2437b80b9001e 0x157c0be40118002 0x14ec10880110a8e 0x542a6807d0a56)))) (q (q (q (w 0x1bdc05c800f0a92 0x202007c09b0012 0x4c033841b0cfe 0xe1c00180b10016) (w 0x404d801d00b6 0x67c37b8007023a 0x340048005001e 0x12dc2658016800b)) (q (w 0xa840cd848508ca 0x6ac04d807d00de 0x52c295807d015e 0x2400285470a76) (w 0x17a40a040078136 0x7c00180010772 0x1bdc003854901d6 0xe0048005033e))) (q (q (w 0xcdc01c834b010d 0x184434d819d066a 0x11a425d806f0542 0x124c24a8487095a) (w 0xc2a6859d0cde 0x2bc00285470296 0x437b80f90136 0x2f4004807d0a56)) (w 0xe2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568132 : (runProg 5 (evenMask 217) (s2568132,get4 s2568132 0) p2568132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h103 h109 h112 h117 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1368 95),Z2912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z405,(R u127 (R u95 Z1594 95) 127),Z3517,Z405⟩,⟨Z715,(R (R Z2061 u103 103) u112 112),Z3914,Z715⟩,⟨(R u18 Z1083 18),Z2375,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨Z172,Z1432,Z3001,Z172⟩,⟨Z498,(R u39 Z1763 39),Z3618,Z498⟩,⟨(R u15 Z779 15),(R u98 Z2151 98),(R (R Z4025 u48 48) u112 112),(R u15 Z779 15)⟩,⟨(R Z1178 u119 119),Z2647,(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1474 95),(R (R Z3122 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z595,(R u98 Z1838 98),Z3756,Z595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2219 u111 111) u123 123),Z4077,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,(R Z2699 u114 114),Z1227,Z1227⟩⟩,⟨⟨Z300,Z1535,Z3327,Z300⟩,⟨(R u15 Z621 15),(R u98 Z1944 98),Z3854,(R u15 Z621 15)⟩,⟨(R u82 Z999 82),(R Z2270 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),(R u117 Z2789 117),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1394,Z2946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z434 65),Z1623,Z3542,(R u65 Z434 65)⟩,⟨Z720,(R u109 Z2091 109),Z3929,Z720⟩,⟨(R u82 Z1113 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z184,Z1438,(R Z3013 u114 114),Z184⟩,⟨(R u15 Z519 15),Z1792,Z3680,(R u15 Z519 15)⟩,⟨Z789,(R u98 Z2160 98),Z4039,Z789⟩,⟨Z1190,Z2678,Z1190,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R u63 (R u61 Z3137 61) 63),(R u65 Z239 65)⟩,⟨Z606,Z1850,Z3784,Z606⟩,⟨Z953,Z2223,(R (R Z4137 u48 48) u112 112),Z953⟩,⟨Z1235,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z314 15),Z1540,Z3337,(R u15 Z314 15)⟩,⟨Z650,Z1955,Z3863,Z650⟩,⟨(R u82 Z1011 82),(R u109 Z2311 109),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R Z2805 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1401,(R (R Z2961 u123 123) u125 125),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R u95 Z1633 95),Z3575,(R u65 Z447 65)⟩,⟨(R u15 Z726 15),(R u109 Z2102 109),Z3938,(R u15 Z726 15)⟩,⟨(R u82 Z1121 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z194,Z1442,(R (R Z3092 u59 59) u64 64),Z194⟩,⟨Z542,(R u34 Z1811 34),Z3688,Z542⟩,⟨Z817,(R (R Z2191 u47 47) u59 59),Z4048,Z817⟩,⟨Z1210,Z2682,Z1210,Z1210⟩⟩,⟨⟨Z281,(R Z1498 u125 125),(R (R Z3224 u125 125) u128 128),Z281⟩,⟨Z613,(R u117 (R u109 Z1898 109) 117),Z3792,Z613⟩,⟨(R Z965 u81 81),(R Z2249 u48 48),Z4154,(R Z965 u81 81)⟩,⟨Z1265,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z332,Z1546,Z3463,Z332⟩,⟨(R u109 Z654 109),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3881,(R u109 Z654 109)⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R u82 Z1329 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1424,Z2994,(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1736 98),Z3613,Z455⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z2114 u97 97),(R (R Z3952 u48 48) u112 112),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u61 Z1457 61),Z3112,(R u1 Z213 1)⟩,⟨(R Z564 u79 79),(R u98 Z1828 98),Z3721,(R Z564 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2198,Z4068,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1223,Z2693,Z1223,Z1223⟩⟩,⟨⟨Z289,Z1516,(R Z3228 u125 125),Z289⟩,⟨Z617,(R u98 Z1937 98),Z3826,Z617⟩,⟨(R u18 Z983 18),Z2258,Z4164,(R u18 Z983 18)⟩,⟨Z1280,(R u117 Z2782 117),Z1280,Z1280⟩⟩,⟨⟨Z400,(R u127 (R u95 Z1583 95) 127),Z3488,Z400⟩,⟨Z671,Z2053,Z3902,Z671⟩,⟨(R u117 Z1069 117),(R u109 Z2363 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1341,(R Z2908 u119 119),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1372 95),(R u61 Z2919 61),(R u65 Z24 65)⟩,⟨(R u1 Z417 1),(R u127 (R u95 Z1597 95) 127),Z3536,(R u1 Z417 1)⟩,⟨Z716,(R (R Z2062 u103 103) u112 112),Z3917,Z716⟩,⟨(R u82 Z1103 82),Z2488,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z174,Z1433,Z3003,Z174⟩,⟨(R Z510 u66 66),Z1780,Z3619,(R Z510 u66 66)⟩,⟨(R u15 Z780 15),(R u98 Z2152 98),Z4030,(R u15 Z780 15)⟩,⟨Z1182,Z2652,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1475 95),(R Z3123 u128 128),(R u65 Z233 65)⟩,⟨Z599,(R u98 Z1839 98),Z3763,Z599⟩,⟨Z917,(R Z2220 u123 123),(R (R Z4115 u48 48) u112 112),Z917⟩,⟨Z1228,(R u117 Z2732 117),Z1228,Z1228⟩⟩,⟨⟨(R u15 Z308 15),Z1536,Z3328,(R u15 Z308 15)⟩,⟨(R u15 Z630 15),(R u98 Z1948 98),Z3858,(R u15 Z630 15)⟩,⟨(R u82 Z1000 82),(R Z2271 u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z2793,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z88,Z1395,Z2958,Z88⟩,⟨(R u65 Z441 65),(R (R Z1629 u31 31) u64 64),Z3543,(R u65 Z441 65)⟩,⟨Z721,Z2093,(R (R Z3931 u48 48) u112 112),Z721⟩,⟨(R u82 Z1115 82),Z2594,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z185,Z1439,(R Z3015 u114 114),Z185⟩,⟨Z522,(R (R Z1794 u97 97) u103 103),Z3683,Z522⟩,⟨Z794,(R u98 Z2161 98),(R (R Z4041 u48 48) u112 112),Z794⟩,⟨Z1191,Z2679,Z1191,Z1191⟩⟩,⟨⟨Z244,(R u95 Z1484 95),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z244⟩,⟨Z607,Z1852,Z3787,Z607⟩,⟨Z962,Z2226,(R (R Z4138 u48 48) u112 112),Z962⟩,⟨Z1239,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1239,Z1239⟩⟩,⟨⟨(R u15 Z317 15),Z1541,Z3339,(R u15 Z317 15)⟩,⟨(R u109 Z651 109),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3866,(R u109 Z651 109)⟩,⟨(R u82 Z1012 82),(R u109 Z2320 109),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R (R Z2964 u123 123) u125 125),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u95 Z1634 95),Z3577,(R u65 Z449 65)⟩,⟨(R u15 Z729 15),(R u109 Z2103 109),Z3939,(R u15 Z729 15)⟩,⟨Z1126,(R (R Z2620 u55 55) u59 59),Z1126,Z1126⟩⟩,⟨⟨(R u1 Z205 1),Z1447,(R (R Z3093 u59 59) u64 64),(R u1 Z205 1)⟩,⟨Z546,(R u34 Z1813 34),Z3706,Z546⟩,⟨Z820,(R (R Z2193 u47 47) u59 59),Z4049,Z820⟩,⟨Z1212,Z2690,Z1212,Z1212⟩⟩,⟨⟨Z282,Z1500,(R (R Z3225 u125 125) u128 128),Z282⟩,⟨Z614,(R u34 Z1906 34),Z3794,Z614⟩,⟨(R Z969 u81 81),Z2252,Z4156,(R Z969 u81 81)⟩,⟨Z1267,Z2753,Z1267,Z1267⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1547,Z3464,(R (R Z350 u79 79) u103 103)⟩,⟨(R u109 Z663 109),Z2011,Z3896,(R u109 Z663 109)⟩,⟨Z1057,(R (R (R u109 Z2328 109) u111 111) u125 125),Z1057,Z1057⟩,⟨(R u82 Z1331 82),Z2898,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1428,Z2995,(R u65 Z129 65)⟩,⟨Z486,(R u98 Z1739 98),Z3614,Z486⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z2119 34),Z3955,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u61 Z1465 61),(R (R Z3118 u123 123) u128 128),(R u65 Z225 65)⟩,⟨Z565,(R u98 Z1829 98),Z3722,Z565⟩,⟨(R u82 Z906 82),Z2211,(R (R Z4070 u48 48) u112 112),(R u82 Z906 82)⟩,⟨Z1224,(R Z2694 u114 114),Z1224,Z1224⟩⟩,⟨⟨Z293,Z1532,Z3317,Z293⟩,⟨Z618,(R u98 Z1938 98),Z3829,Z618⟩,⟨(R u18 Z985 18),Z2259,Z4167,(R u18 Z985 18)⟩,⟨(R Z1282 u81 81),(R u117 Z2783 117),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z401,(R u127 (R u95 Z1586 95) 127),Z3489,Z401⟩,⟨Z702,Z2056,Z3903,Z702⟩,⟨(R Z1070 u81 81),(R u109 Z2364 109),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1379 95),(R u61 Z2931 61),(R u65 Z25 65)⟩,⟨(R u1 Z423 1),(R u95 (R Z1600 u79 79) 95),Z3539,(R u1 Z423 1)⟩,⟨Z718,Z2064,Z3923,Z718⟩,⟨(R u82 Z1107 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z175,Z1436,Z3004,Z175⟩,⟨Z512,Z1781,Z3620,Z512⟩,⟨(R u15 Z783 15),(R u98 Z2154 98),Z4034,(R u15 Z783 15)⟩,⟨Z1184,(R Z2670 u50 50),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1476 95),(R u63 (R u61 Z3125 61) 63),(R u65 Z237 65)⟩,⟨Z604,(R u98 Z1840 98),Z3769,Z604⟩,⟨Z935,(R (R Z2221 u111 111) u123 123),Z4120,Z935⟩,⟨Z1229,(R u117 Z2733 117),Z1229,Z1229⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1538,Z3333,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z632 15),(R u98 Z1949 98),Z3860,(R u15 Z632 15)⟩,⟨(R u82 Z1007 82),(R u109 Z2307 109),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),Z2794,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1399,(R (R Z2959 u123 123) u125 125),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R (R Z1630 u31 31) u64 64),Z3560,(R u65 Z443 65)⟩,⟨Z723,Z2094,Z3934,Z723⟩,⟨(R u82 Z1119 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z187,Z1440,(R Z3017 u114 114),Z187⟩,⟨(R u15 Z529 15),(R (R Z1795 u97 97) u103 103),Z3684,(R u15 Z529 15)⟩,⟨Z814,(R u98 Z2163 98),Z4044,Z814⟩,⟨Z1192,Z2680,Z1192,Z1192⟩⟩,⟨⟨Z275,(R u95 Z1485 95),Z3177,Z275⟩,⟨Z611,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3789,Z611⟩,⟨Z963,Z2231,(R (R Z4139 u48 48) u112 112),Z963⟩,⟨Z1247,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1247,Z1247⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1542,Z3449,(R u39 (R u15 Z318 15) 39)⟩,⟨Z652,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3868,Z652⟩,⟨Z1021,(R (R (R u109 Z2323 109) u111 111) u125 125),Z1021,Z1021⟩,⟨(R u82 Z1325 82),(R (R Z2881 u55 55) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1413,Z2965,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R Z1658 u128 128),Z3578,(R u65 Z450 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2106,Z3944,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1129,Z2623,Z1129,Z1129⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1454 61),(R (R Z3094 u59 59) u64 64),(R u1 Z211 1)⟩,⟨Z547,(R u98 Z1826 98),Z3716,Z547⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2195 u47 47) u59 59),(R (R Z4056 u48 48) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1214,Z2691,Z1214,Z1214⟩⟩,⟨⟨Z287,Z1503,(R (R Z3226 u125 125) u128 128),Z287⟩,⟨Z615,(R u98 Z1932 98),Z3800,Z615⟩,⟨Z970,Z2253,Z4157,Z970⟩,⟨Z1268,(R (R Z2778 u50 50) u53 53),Z1268,Z1268⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1548,Z3465,(R (R Z351 u79 79) u103 103)⟩,⟨(R u109 Z664 109),(R u39 Z2014 39),Z3900,(R u109 Z664 109)⟩,⟨(R u117 Z1058 117),(R u109 Z2361 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u82 Z1332 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1429,Z2997,(R u65 Z130 65)⟩,⟨Z489,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3616,Z489⟩,⟨Z777,(R u98 Z2145 98),Z3959,Z777⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2645 u119 119) u123 123),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),(R u61 Z1466 61),(R (R Z3119 u123 123) u128 128),(R u65 Z226 65)⟩,⟨Z593,(R u98 Z1836 98),Z3724,Z593⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z4073,(R u82 Z907 82)⟩,⟨Z1225,(R Z2696 u114 114),Z1225,Z1225⟩⟩,⟨⟨(R Z296 u66 66),Z1533,Z3321,(R Z296 u66 66)⟩,⟨(R u15 Z619 15),(R u98 Z1942 98),Z3830,(R u15 Z619 15)⟩,⟨(R u82 Z997 82),Z2265,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1285 u81 81),(R u117 Z2787 117),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1588 95) 127),Z3495,Z402⟩,⟨Z703,(R (R Z2058 u103 103) u112 112),(R (R Z3909 u48 48) u112 112),Z703⟩,⟨Z1076,(R u109 Z2365 109),Z1076,Z1076⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1381,Z2932,(R u65 Z28 65)⟩,⟨(R u1 Z424 1),Z1606,Z3540,(R u1 Z424 1)⟩,⟨Z719,(R (R Z2089 u33 33) u45 45),Z3925,Z719⟩,⟨(R u82 Z1109 82),(R u117 Z2525 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z176,Z1437,(R Z3012 u114 114),Z176⟩,⟨(R u15 Z518 15),Z1782,Z3665,(R u15 Z518 15)⟩,⟨(R u15 Z785 15),(R u98 Z2157 98),Z4035,(R u15 Z785 15)⟩,⟨Z1187,(R Z2671 u50 50),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z238 65),Z1478,(R u63 (R u61 Z3128 61) 63),(R u65 Z238 65)⟩,⟨Z605,(R u98 Z1841 98),Z3774,Z605⟩,⟨Z952,(R (R Z2222 u111 111) u123 123),(R (R Z4135 u48 48) u112 112),Z952⟩,⟨Z1231,(R u117 Z2736 117),Z1231,Z1231⟩⟩,⟨⟨(R u39 Z310 39),Z1539,Z3335,(R u39 Z310 39)⟩,⟨(R Z643 u45 45),(R u98 Z1950 98),Z3861,(R Z643 u45 45)⟩,⟨(R u82 Z1009 82),(R u109 Z2309 109),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),Z2799,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1400,(R (R Z2960 u123 123) u125 125),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R (R Z1631 u31 31) u64 64),Z3572,(R u65 Z446 65)⟩,⟨(R u15 Z725 15),(R u109 Z2096 109),Z3936,(R u15 Z725 15)⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1441,Z3071,(R Z190 u66 66)⟩,⟨(R u15 Z531 15),(R u34 Z1810 34),Z3686,(R u15 Z531 15)⟩,⟨Z815,Z2185,Z4046,Z815⟩,⟨Z1202,Z2681,Z1202,Z1202⟩⟩,⟨⟨Z276,(R u95 Z1487 95),Z3223,Z276⟩,⟨Z612,(R u117 (R u109 Z1886 109) 117),Z3791,Z612⟩,⟨(R Z964 u81 81),Z2233,(R (R Z4140 u48 48) u112 112),(R Z964 u81 81)⟩,⟨(R Z1260 u17 17),(R (R u117 Z2751 117) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1545,Z3460,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u109 Z653 109),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3872,(R u109 Z653 109)⟩,⟨Z1023,(R (R (R u109 Z2325 109) u111 111) u125 125),Z1023,Z1023⟩,⟨(R u82 Z1328 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1423,Z2992,(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z3579,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u109 Z2109 109),Z3946,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2624,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u61 Z1456 61),Z3111,(R u1 Z212 1)⟩,⟨(R Z559 u79 79),(R u98 Z1827 98),Z3719,(R Z559 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2196 u47 47) u59 59),Z4061,(R (R Z827 u79 79) u112 112)⟩,⟨Z1222,Z2692,Z1222,Z1222⟩⟩,⟨⟨Z288,Z1514,(R (R Z3227 u125 125) u128 128),Z288⟩,⟨Z616,(R u98 Z1936 98),Z3813,Z616⟩,⟨(R u18 Z972 18),Z2257,Z4163,(R u18 Z972 18)⟩,⟨Z1277,(R u117 Z2781 117),Z1277,Z1277⟩⟩,⟨⟨Z386,Z1551,Z3467,Z386⟩,⟨(R Z665 u79 79),(R u39 Z2021 39),Z3901,(R Z665 u79 79)⟩,⟨(R u117 Z1065 117),(R u109 Z2362 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1337,(R (R Z2907 u119 119) u128 128),Z1337,Z1337⟩⟩⟩,⟨⟨⟨Z139,Z1430,Z2998,Z139⟩,⟨Z497,Z1746,Z3617,Z497⟩,⟨(R u15 Z778 15),(R u98 Z2148 98),Z4019,(R u15 Z778 15)⟩,⟨(R u95 Z1157 95),(R (R Z2646 u119 119) u123 123),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z227 65),(R u61 Z1467 61),(R (R Z3120 u123 123) u128 128),(R u65 Z227 65)⟩,⟨Z594,(R u98 Z1837 98),Z3730,Z594⟩,⟨(R u82 Z910 82),(R Z2218 u111 111),Z4075,(R u82 Z910 82)⟩,⟨Z1226,(R Z2697 u114 114),Z1226,Z1226⟩⟩,⟨⟨(R Z298 u66 66),Z1534,Z3325,(R Z298 u66 66)⟩,⟨(R u15 Z620 15),(R u98 Z1943 98),Z3832,(R u15 Z620 15)⟩,⟨(R u82 Z998 82),Z2269,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1287 u81 81),(R u117 Z2788 117),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨Z404,(R u127 (R u95 Z1592 95) 127),Z3496,Z404⟩,⟨Z714,(R (R Z2059 u103 103) u112 112),Z3912,Z714⟩,⟨(R u18 Z1081 18),Z2374,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2911 u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568132 ok2568132)
