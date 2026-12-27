import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2082678 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335326) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 56630687899719) (lf 134706483585203)) (node (node (lf 43431850270727) (lf 12214452278) (lf 43431850270727) (lf 43431850270727)) (lf 3154468879) (lf 132505178579089) (lf 3326211)) (node (node (lf 17044108140563) (lf 16912449622) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 68725987057741) (lf 3350935)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 9150666052578913616040) (lf 3391869))) (node (node (node (lf 2617368583) (lf 16912449566) (lf 2617368583) (lf 2617368583)) (lf 3825541129) (lf 14027399367) (lf 136905641320629)) (node (node (lf 44533509398543) (lf 12483076154) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446957) (lf 6241853525) (lf 3522841)) (node (node (lf 88520954929301) (lf 16242221170) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 1585320401323098192) (lf 3359055)) (node (lf 18144022437905) (lf 106115557187765) (lf 68727060930605) (lf 9664380944))) (node (node (node (lf 9740205152083657170950) (lf 1876003) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 7315529805) (lf 1693419987324829752)) (node (node (lf 936836693155217544) (lf 131954281152576) (lf 936836693155217544) (lf 936836693155217544)) (lf 100617462112403) (lf 1540279456911474758) (lf 3260709)) (node (node (lf 17044376608787) (lf 138554572243056) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 1908965) (lf 3490145)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 925803) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (lf 4094009357) (lf 44535523106831) (lf 1711436585126035516)) (node (node (lf 14161207443) (lf 827470) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 136903761928345) (lf 3326259)) (node (lf 51129237069845) (lf 9150418326558640242840) (lf 127008761233574) (lf 3359091)) (node (lf 1482915) (lf 581699) (lf 7583965233) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 12885426206) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 56630687883271) (lf 134156727763122)) (node (node (lf 25840603750411) (lf 15369420854) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 63227757764691) (lf 3547567)) (node (node (lf 30238650327059) (lf 15704342624) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828630) (lf 68725718491165) (lf 3506497)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 130307900334283) (lf 3383707))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 14564335817) (lf 139104933028053)) (node (node (lf 82209907429036952849072140) (lf 131953878499386) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 14564368595) (lf 3440925)) (node (node (lf 119307817394327) (lf 16913309820) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023607) (lf 1859683) (lf 3277139)) (node (lf 53328528793617) (lf 103916399665309) (lf 132507057873101) (lf 126453501706256))) (node (node (node (lf 900812294115631238) (lf 15704342563) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 7315496973) (lf 136904835801273)) (node (node (lf 5570207763) (lf 639043) (lf 5570207763) (lf 5570207763)) (lf 133602810945683) (lf 1777753) (lf 3211559)) (node (lf 32437539397643) (lf 101717107875993) (lf 7047274595) (lf 3309923)) (node (lf 319523) (lf 35738222010417) (lf 876647) (lf 10201333784))) (node (node (node (lf 15944059559947) (lf 11677728814) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 1712209) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 16107044942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 1810635) (lf 3506487)) (node (lf 85835946946058649289785356) (lf 1414163272303001626) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 1482925) (lf 630857) (lf 16175169768) (lf 10469621788)))) (node (node (node (node (lf 1335443) (lf 786462) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1646665) (lf 68727329415253)) (node (node (lf 43433863667727) (lf 133053121708086) (lf 43433863667727) (lf 43433863667727)) (lf 11745411214) (lf 16309199059) (lf 3244301)) (node (node (lf 47832447049751) (lf 16912449632) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 16980353229) (lf 3195205)) (node (lf 1288047087694594062) (lf 35738221977629) (lf 129758144512202) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 14564270217) (lf 9298276040563618513076)) (node (node (lf 88520417992841) (lf 12885450816) (lf 88520417992841) (lf 88520417992841)) (lf 63225878454323) (lf 16443449557) (lf 3408159)) (node (node (lf 119309428072601) (lf 136354877866086) (lf 119309428072601) (lf 119309428072601)) (lf 35737953542169) (lf 1053968771944571042) (lf 3424599)) (node (lf 35736342732817) (lf 139100906021021) (lf 130307900154029) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 13758980237) (lf 136904768684216)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 66526963769431) (lf 3326251)) (node (lf 102814874558611) (lf 136902151184565) (lf 6912794663) (lf 3309929)) (node (lf 1368227) (lf 1441187618913386528) (lf 843823) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 1062952877763674252) (lf 44535523123217) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 786518) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 1728715) (lf 3277113)) (node (lf 85837127663781805736230924) (lf 103916399583387) (lf 136904835915977) (lf 3424633)) (node (lf 1368103) (lf 1745097) (lf 1990771) (lf 15369207836)))) (node (node (node (node (lf 1543577607) (lf 15704342558) (lf 1543577607) (lf 1543577607)) (lf 7046766631) (lf 5436416009) (lf 112434528969722038816768052)) (node (node (lf 79174434898054) (lf 12482797626) (lf 79174434898054) (lf 79174434898054)) (lf 35737416622097) (lf 1744981) (lf 3178773)) (node (node (lf 100065692762246) (lf 15705350250) (lf 100065692762246) (lf 100065692762246)) (lf 101167352135830) (lf 139103053652125) (lf 3342661)) (node (lf 18144022470681) (lf 68723839311901) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 704547) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 15772246155) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 12885729344) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3522847)) (node (node (lf 7969822186296669536392) (lf 136355146301546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 860261) (lf 3318163)) (node (lf 53330676293657) (lf 139101174472877) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 11476770955) (lf 16912449571) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 14832738445) (lf 68727329235005)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3309873)) (node (lf 12550643867) (lf 136902151184537) (lf 127558852821158) (lf 3309933)) (node (lf 434217) (lf 106115490054304) (lf 7584194641) (lf 10469228572))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 53331750395921) (lf 3195139)) (node (node (lf 117110136316053) (lf 15704342614) (lf 117110136316053) (lf 117110136316053)) (lf 16443187381) (lf 120960373571738) (lf 3391803)) (node (lf 121506840682645) (lf 103366643761306) (lf 132506789159081) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 1876181) (lf 1666395641519685682) (lf 133051376877596))))) (node (node (node (node (node (lf 155659) (lf 11677319198) (lf 155659) (lf 155659)) (lf 127005875314855) (lf 47833655336967) (lf 133605898215603)) (node (node (lf 25840603766799) (lf 12214517814) (lf 25840603766799) (lf 25840603766799)) (lf 3154436111) (lf 132505178546321) (lf 3350935)) (node (node (lf 30238650343447) (lf 827488) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 53332555702301) (lf 3375425)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1925227) (lf 3416479))) (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 14564270279) (lf 139104664576213)) (node (node (lf 44533509398541) (lf 15369453626) (lf 44533509398541) (lf 44533509398541)) (lf 35737416572945) (lf 7852466261) (lf 3244315)) (node (node (lf 84122774184073) (lf 16643981413) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136309) (lf 1585320401323098144) (lf 3440975)) (node (lf 35736342749209) (lf 106115557187757) (lf 68726792233005) (lf 9664462864))) (node (node (node (lf 84122371432583) (lf 1876131) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 5436448781) (lf 136905641238745)) (node (node (lf 1204243) (lf 133053792796736) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 1540279456911474710) (lf 3309861)) (node (node (lf 17044376608779) (lf 136355683172466) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719529) (lf 1941733) (lf 3514795)) (node (lf 106113677861009) (lf 9298010295745849426076) (lf 925799) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 11677491246) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 5436465167) (lf 139104664527069)) (node (node (lf 12013756563) (lf 1876046) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 136354006204616) (lf 3359031)) (node (lf 51129237069837) (lf 9150449853405299277976) (lf 1908841) (lf 3391859)) (node (lf 1417385) (lf 614467) (lf 62129454063665) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 98531217785703672605851654) (lf 133605831098546)) (node (node (lf 43432789794827) (lf 126456051843126) (lf 43432789794827) (lf 43432789794827)) (lf 11745444006) (lf 63227757748243) (lf 3383707)) (node (node (lf 47830836371475) (lf 16107044960) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3522881)) (node (lf 18144022421519) (lf 33539064438813) (lf 130307900334251) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 15638077641) (lf 139104933028021)) (node (node (lf 82209907429036952849072136) (lf 133053390143546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494582086001678942224) (lf 14832804051) (lf 3490077)) (node (node (lf 101715631349909) (lf 128658296356966) (lf 101715631349909) (lf 101715631349909)) (lf 31339772715033) (lf 63229100089443) (lf 3342675)) (node (lf 53330676293663) (lf 139100906021045) (lf 132507057873069) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 14027432139) (lf 136905574121688)) (node (node (lf 1812127763) (lf 704579) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 53332287348821) (lf 3309863)) (node (lf 32437673615379) (lf 136901614297257) (lf 7047274567) (lf 3342691)) (node (lf 352291) (lf 35738222010401) (lf 876623) (lf 15369175064))) (node (node (node (lf 24740957921293) (lf 11677769774) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 53331750412365) (lf 139104597410012)) (node (node (lf 46731190542357) (lf 16241279054) (lf 46731190542357) (lf 46731190542357)) (lf 4094074901) (lf 1810587) (lf 3522871)) (node (lf 85837127537679366701088780) (lf 1414163272302936090) (lf 136905372803303) (lf 3252619)) (node (lf 1876141) (lf 696393) (lf 16175169744) (lf 10469687324)))) (node (node (node (node (lf 89070240874630) (lf 827422) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 5436416071) (lf 68727329415221)) (node (node (lf 81605370723237347941498886) (lf 136351656640566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218677297294) (lf 14295916691) (lf 3244303)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 14832738461) (lf 3227973)) (node (lf 1288047087694561294) (lf 68723839311925) (lf 129758144512170) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 15638012041) (lf 9150688575524852891828)) (node (node (lf 114909770817679) (lf 12885540928) (lf 114909770817679) (lf 114909770817679)) (lf 63225878470707) (lf 14564368533) (lf 3440927)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023605) (lf 1089997568963535010) (lf 3490135)) (node (lf 53328528777233) (lf 106115557138589) (lf 139104396091597) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 14832771277) (lf 1121530463204868280)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3522863)) (node (lf 10537361555) (lf 136901614280857) (lf 128108608643239) (lf 3342697)) (node (lf 1400995) (lf 1441187618644951072) (lf 647215) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 62128917192783) (lf 1139544861982818492)) (node (node (lf 99516071190675) (lf 827478) (lf 99516071190675) (lf 99516071190675)) (lf 12148170901) (lf 1728667) (lf 3309881)) (node (lf 103914654638235) (lf 102816351084699) (lf 136904835915945) (lf 3449251)) (node (lf 30239724199943) (lf 1876169) (lf 64329148424243) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 16107044894) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 7047159881) (lf 112434676557187076642734132)) (node (node (lf 95667176464522) (lf 12482887738) (lf 95667176464522) (lf 95667176464522)) (lf 62126769446959) (lf 5973385299) (lf 3277077)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 1135028616360984732) (lf 3162439)) (node (lf 18144022470673) (lf 68723570810909) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 1335382) (lf 1122313) (lf 1122313)) (lf 96218878664843) (lf 128656552321162) (lf 1693419988130267224)) (node (node (lf 936828446616682632) (lf 15369502784) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3178789)) (node (node (lf 7969822190145161576584) (lf 138554169589866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94300641436780481642561560) (lf 893029) (lf 3375457)) (node (lf 53330676293649) (lf 139101174472861) (lf 8855504637150434525356) (lf 95667712540696))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 15906480269) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 8929061901273685835922) (lf 66526963769417) (lf 3162419)) (node (lf 12550627475) (lf 136901614182553) (lf 1044962122311188646) (lf 3342701)) (node (lf 10773348927599370633250) (lf 12953551008) (lf 7584194609) (lf 10469269532))) (node (node (node (lf 17043571204107) (lf 102266795671606) (lf 17043571204107) (lf 17043571204107)) (lf 3288719399) (lf 62128917192777) (lf 3227907)) (node (node (lf 954848893111279762) (lf 16107044950) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058197) (lf 1810525) (lf 3506491)) (node (lf 121508719763613) (lf 102816283967642) (lf 136904835670185) (lf 3187075)) (node (lf 100617059377319) (lf 125358554317000) (lf 1666395090623021106) (lf 136349911810076))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 56630687948871) (lf 134156727894226)) (node (node (lf 43432789811215) (lf 12214599734) (lf 43432789811215) (lf 43432789811215)) (lf 11142049619144025096206) (lf 114912656949392) (lf 3449251)) (node (node (lf 47830836387863) (lf 1876064) (lf 47830836387863) (lf 47830836387863)) (lf 31339772796951) (lf 68725987057693) (lf 3408193)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 7315742819) (lf 3506557))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 15638012103) (lf 139104664576181)) (node (node (lf 44533509398537) (lf 126456320278586) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446953) (lf 6241820693) (lf 3326235)) (node (node (lf 88520954929289) (lf 16644874360) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558569) (lf 1585320401323032608) (lf 3457359)) (node (lf 53328528793625) (lf 106115557187741) (lf 110016382146554406048989228) (lf 9664503824))) (node (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 7315628109) (lf 136905641238713)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 1540279456911376406) (lf 3326245)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 2007269) (lf 3539297)) (node (lf 88521156264080) (lf 9298023808193998979228) (lf 925775) (lf 10201186328))) (node (node (node (lf 13624500363) (lf 11677581358) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 5302181903) (lf 139104664527037)) (node (node (lf 14161240211) (lf 15435874382) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 119311240331416) (lf 3408183)) (node (lf 51131384569883) (lf 1531963) (lf 66528037642313) (lf 3506547)) (node (lf 1482921) (lf 680003) (lf 132507057856721) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 639006) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 127007083520135) (lf 2007157)) (node (node (lf 25840603750407) (lf 128655075131446) (lf 25840603750407) (lf 25840603750407)) (lf 96218677297294) (lf 12470386349580669698066) (lf 3211529)) (node (node (lf 30238650327047) (lf 16241279072) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 16980353237) (lf 3547567)) (node (lf 17044242358287) (lf 68723570860077) (lf 130307900137643) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 14027399305) (lf 136905641074869)) (node (node (lf 79724190736521) (lf 136351925076026) (lf 79724190736521) (lf 79724190736521)) (lf 1466419) (lf 16443416787) (lf 3522845)) (node (node (lf 119307817394325) (lf 131956831289446) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 35736342732825) (lf 103916399599773) (lf 139104127639757) (lf 131951059927056))) (node (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (lf 6862972516324592599178) (lf 14832738507) (lf 136905574121656)) (node (node (lf 3422740499) (lf 786499) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 66526426882133) (lf 3326247)) (node (lf 32437673615371) (lf 136901614297241) (lf 7047274535) (lf 3211625)) (node (lf 417827) (lf 1441187618913452080) (lf 876591) (lf 126454038577176))) (node (node (node (lf 9887797121270329483274) (lf 15369355310) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906349229) (lf 44535523155985) (lf 139104597409980)) (node (node (lf 10182981059645284720658) (lf 16643981390) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852171285) (lf 14832787659) (lf 3178809)) (node (lf 85837127663781805736280084) (lf 1414162721943142426) (lf 132506789404873) (lf 3375481)) (node (lf 1876149) (lf 11953940565911115726914) (lf 16175136976) (lf 10469769244)))) (node (node (node (node (lf 1105927) (lf 1875998) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 5973352521) (lf 68727597867093)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 16309182611) (lf 3457297)) (node (node (lf 100615582834823) (lf 15436914790) (lf 100615582834823) (lf 100615582834823)) (lf 100617327796375) (lf 16980353181) (lf 3260741)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 129758144315562) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 639011) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 1663051) (lf 9298262528114529304756)) (node (node (lf 114909770817673) (lf 12885606464) (lf 114909770817673) (lf 114909770817673)) (lf 63225610002451) (lf 16443482325) (lf 3473695)) (node (node (lf 7969714099905612644488) (lf 131957099724906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 1089999767986790562) (lf 3539287)) (node (lf 53330676293661) (lf 139101174472885) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 16643981347) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 15906513101) (lf 2072701)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 8929061901273753084066) (lf 66526426882121) (lf 3178801)) (node (lf 102814874558603) (lf 106115288604825) (lf 128108608413863) (lf 3359083)) (node (lf 1466531) (lf 106115490054304) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 133052584837166) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349415) (lf 53331750412305) (lf 3162371)) (node (node (lf 99516339658901) (lf 1876054) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 1663131) (lf 3326265)) (node (lf 121506840682651) (lf 103366643826858) (lf 136905372803273) (lf 3473785)) (node (lf 56628540203047) (lf 1745101) (lf 1666395641519816786) (lf 128653330300956)))) (node (node (node (node (lf 4764803079) (lf 16241279006) (lf 4764803079) (lf 4764803079)) (lf 3288670217) (lf 5973286921) (lf 139104933028083)) (node (node (lf 95667176464518) (lf 12482953274) (lf 95667176464518) (lf 95667176464518)) (lf 62125695688721) (lf 6241820755) (lf 3326229)) (node (node (lf 84628054252200188107210772) (lf 16108003440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617260679318) (lf 53332555800657) (lf 3211591)) (node (lf 35736342749213) (lf 68723570745373) (lf 68727060930667) (lf 9664225296))) (node (node (node (lf 22541129293831) (lf 786467) (lf 22541129293831) (lf 22541129293831)) (lf 129204361732267) (lf 1679437) (lf 1693419988130267192)) (node (node (lf 936836693155233932) (lf 126456722931776) (lf 936836693155233932) (lf 936836693155233932)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3195173)) (node (node (lf 7969822190145161560200) (lf 133057014022256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 958565) (lf 3408225)) (node (lf 88521223381137) (lf 139100905971869) (lf 9298226494919463764140) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 100067235512366) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 8707854109071898132620) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 704590) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 66526963769369) (lf 3277107)) (node (lf 12550627467) (lf 7084382990303170461848) (lf 1044962122311188646) (lf 3285391)) (node (lf 1384611) (lf 12953518240) (lf 7584161873) (lf 10940022812))) (node (node (node (lf 43431850270731) (lf 105565330604086) (lf 43431850270731) (lf 43431850270731)) (lf 3288719375) (lf 53331750363153) (lf 3260675)) (node (node (lf 954862087519248530) (lf 16241279062) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 68725987057749) (lf 3522875)) (node (lf 121508719730837) (lf 1548349) (lf 8855486620552901755048) (lf 3219847)) (node (lf 96218610196615) (lf 1630279) (lf 134706483716307) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 12482723870) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 47834057990151) (lf 134156727894194)) (node (node (lf 43433863553039) (lf 12214640694) (lf 43433863553039) (lf 43433863553039)) (lf 96218744414351) (lf 1728595) (lf 3514795)) (node (node (lf 47832447000599) (lf 15435874400) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 68725718556701) (lf 3440961)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 13355929156955920744490) (lf 3539325))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 13490512009) (lf 134706483601589)) (node (node (lf 82209907356971112272592904) (lf 128655343566906) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62125695639569) (lf 7852433429) (lf 3391773)) (node (node (lf 101715631349911) (lf 16912449637) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558553) (lf 1585320401054597152) (lf 3162451)) (node (lf 35736342749201) (lf 139101174472891) (lf 139104396091627) (lf 15369109520))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 6241755149) (lf 136905641107641)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 1540278906820018198) (lf 3162407)) (node (lf 32437539397651) (lf 136902151184567) (lf 1892455) (lf 3162467)) (node (lf 105563922071696) (lf 1581121) (lf 925743) (lf 10201251864))) (node (node (node (lf 7453250302387237781643) (lf 11677646894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 12322785372643846045710) (lf 139104664395965)) (node (node (lf 14161436819) (lf 15704342606) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 1810643) (lf 3424567)) (node (lf 51131384569869) (lf 1414163272303001642) (lf 66528037642281) (lf 3309941)) (node (lf 1876137) (lf 811075) (lf 132506990739664) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 704542) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 13423403142) (lf 68727597867123)) (node (node (lf 43432789794823) (lf 131953610063926) (lf 43432789794823) (lf 43432789794823)) (lf 11745443982) (lf 12470512450370236071954) (lf 3260681)) (node (node (lf 47830836371463) (lf 16643981408) (lf 47830836371463) (lf 47830836371463)) (lf 101717107957927) (lf 14832803997) (lf 3178821)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 129207851638955) (lf 9663922192))) (node (node (node (lf 10134610055) (lf 12885426211) (lf 10134610055) (lf 10134610055)) (lf 1044936279962468488) (lf 15638143177) (lf 139104664330421)) (node (node (lf 114908697059469) (lf 138550948364346) (lf 114908697059469) (lf 114908697059469)) (lf 63225610018867) (lf 14832836821) (lf 3359007)) (node (node (lf 119307817394313) (lf 133056342933606) (lf 119307817394313) (lf 119307817394313)) (lf 66524279136281) (lf 133606435250403) (lf 3408215)) (node (lf 53328528777241) (lf 139100906021037) (lf 139104127639725) (lf 133050571571216))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 8633859947400709554314) (lf 15906480331) (lf 136905573990584)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 53332287348809) (lf 3244331)) (node (lf 10404224881745549475850) (lf 106115288703129) (lf 57731273252903) (lf 3228009)) (node (lf 811043) (lf 1441187618913452064) (lf 843855) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 53331750412361) (lf 139104597278908)) (node (node (lf 10182981059645553156114) (lf 16912449614) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622771) (lf 14832787611) (lf 3211577)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 132506789404841) (lf 3408249)) (node (lf 1026919682631073954) (lf 1679561) (lf 132506990739664) (lf 10469810204)))) (node (node (node (node (lf 1006706695) (lf 15435874334) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 7047094345) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 105565599039546) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 133055135768722) (lf 3522833)) (node (node (lf 83573018345606) (lf 15704342629) (lf 83573018345606) (lf 83573018345606)) (lf 101167352135846) (lf 139103053717661) (lf 3293509)) (node (lf 1318945) (lf 68723839311917) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 1335374) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 15772262603) (lf 9298276040562678857908)) (node (node (lf 720655664502898824) (lf 12885688384) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225878437907) (lf 14832803989) (lf 3490079)) (node (node (lf 7969822190145161576596) (lf 133056611369066) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 827491) (lf 3244381)) (node (lf 53328528744465) (lf 106115557073053) (lf 132507057627309) (lf 10200793112))) (node (node (node (lf 10403029131) (lf 16644333688) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 15906611405) (lf 68727329366077)) (node (node (lf 10403094675) (lf 16241279043) (lf 10403094675) (lf 10403094675)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3244337)) (node (lf 10537361547) (lf 136902151184553) (lf 127558852821190) (lf 3244397)) (node (lf 1859747) (lf 12953551032) (lf 7584194665) (lf 138548666662936))) (node (node (node (lf 918828892453707914) (lf 136351119769646) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719403) (lf 62127843434513) (lf 3187075)) (node (node (lf 117108525703317) (lf 15435874390) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 14161633435) (lf 3359035)) (node (lf 103914386186389) (lf 103366643826842) (lf 136905372803241) (lf 3506553)) (node (lf 56628540137479) (lf 1876173) (lf 1666395641519816754) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 16643981342) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 99135754527527676485877768) (lf 136905641320661)) (node (node (lf 1187857) (lf 12483035194) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 7852433491) (lf 3490073)) (node (node (lf 84628054252200188107210760) (lf 16241279077) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 53332555735073) (lf 3457353)) (node (lf 53328528793629) (lf 95509714816837451367415836) (lf 68727060930637) (lf 9664315408))) (node (node (node (lf 9740205152083120300038) (lf 1335392) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102815948431499) (lf 6241787981) (lf 1693419988130136120)) (node (node (lf 936836693155233928) (lf 128655746220096) (lf 936836693155233928) (lf 936836693155233928)) (lf 102816619602099) (lf 47834326425623) (lf 3227941)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 1876195) (lf 3440993)) (node (lf 106113677893785) (lf 139100905906333) (lf 9298240007367613317292) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 102266258800686) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 5436465223) (lf 1711436585662906428)) (node (node (lf 12013723795) (lf 786510) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 136903762026649) (lf 3309875)) (node (lf 1286173) (lf 9150449853405433594024) (lf 127558852591782) (lf 3482023)) (node (lf 1417379) (lf 106115490054304) (lf 7584161841) (lf 95667980976156))) (node (node (node (lf 17043571204103) (lf 12214362166) (lf 17043571204103) (lf 17043571204103)) (lf 3154468903) (lf 62128917192721) (lf 3293443)) (node (node (lf 1237015) (lf 16643981398) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 53332555767837) (lf 3277117)) (node (lf 121508719730829) (lf 35738222026805) (lf 9150634525732254580904) (lf 3375485)) (node (lf 127005338443943) (lf 47834058006599) (lf 134706483716275) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7614e82a910c1 0xa743ca829b0f35 0x170c2e288e4853b 0x252621483fa928f) (w 0x252e49685c710dd 0x252c2e185d110e5 0x1abe3c486ae9297 0x253e0c7894d8e06)) (q (w 0x1c22385c6890e15 0x254635b83d30d0e 0x1dc24a9c13f06ed 0x255e38389558ee6) (w 0x1a243bc49598c7a 0x155a4adc6b90c7e 0x1dcc39f495d8a5e 0x18fc293895f8ee2))) (q (q (w 0x258e0d5852692c3 0x64c4b2c6af0e75 0x25a63c4876c92cf 0x1bda4b5c7890e75) (w 0x25a437146f78f12 0x25b618f831892d3 0x18fa4b7c2290b01 0x1a2435c497192be)) (q (w 0x25ce12382928d73 0x25d608a82070635 0xdd24bbc5fd0b21 0xe0c3fb4979859a) (w 0x200c123880692f7 0x17042e4892c92fb 0x6ac0d387a292ff 0x75416880129303)))) (q (q (q (w 0x1b6e3bd86da9307 0x26160ed82bb0d76 0x15fa4c3c329060d 0xf322aac4250aaa) (w 0xbe431b4989870a 0xa3c03085949317 0x263e11e85ab131b 0x64a4a9c37d12a5)) (q (w 0xb4a4c8c1a50206 0x9a4336499385de 0x1bdc381499584ca 0xe141e78367132f) (w 0x169c2f349998356 0x267610485589337 0x25340c9499f8ad6 0x7ba4d1c3d11343))) (q (q (w 0x1d7438a49a5869e 0x1e0c39e49a78d36 0x15d432549a98f02 0x26b641d80129357) (w 0x1d024d7c68b0efd 0x26c638487418e86 0x1d7c39249b38a4a 0x1a1634286e68e4b)) (q (w 0x1c12373c9650a49 0x1be24dac7810f06 0x26de35886f98f06 0x4a4dcc85b0025) (w 0x20fc00948319062 0x20b64168012907f 0x269e1f689a701d9 0xfb44ddc6830e31))))) (q (q (q (q (w 0xee41ed49bd8d8a 0x26961aa89a4937f 0xf424e0c2090515 0x210c00949c39362) (w 0x27163c486e29087 0x1c0a4e3c9570c7d 0x1a1c37449c9938a 0x273635b830b1397)) (q (w 0x273e2a185450cd5 0x1acc398c7730e61 0x1cb24e9c4c513a3 0x27563b6872d8f12) (w 0xc324ebc6850d65 0x4624ecc6b71396 0x20a400949db81ba 0x1b4e34486d293bb))) (q (q (w 0x22d4441832911fd 0x2786104831c93bf 0x224a4f1c51107f5 0x2796442888309a2) (w 0x1e024f3c72d0e75 0x1a1c35b47818f06 0x1ade11481ee8d0f 0x221445b8329121d)) (q (w 0x1bbc3be86bc93d3 0x216c4d246ef83b6 0x27ae1d183a71252 0x222441483a31349) (w 0x20ec0f7482990f6 0x1c3c1f6483b91ea 0x74c0ea837493db 0x150c2a2866c93df)))) (q (q (q (w 0x27be4f789a513e3 0x216e494885b03dd 0x27ce1a7835513de 0x27d640d85c51019) (w 0x27de46085c51165 0x1a0e0ed86830d89 0xf5a362c61d0c9d 0x188435b49f98746)) (q (w 0x74432786510a8a 0x27ee2a286068d6f 0xdd24fec3a706ed 0x20fa4ffc37700c6) (w 0xa2a500c869048a 0x91c2ca4a03848e 0x281e37c86e4940b 0x164a504c61d0c0d))) (q (q (w 0x1e243904a0b8a5e 0x24cc2b589408e43 0x283e30e864a941b 0x23da392c7250d69) (w 0x157a508c8fb0ad6 0x21ca509c1ff0ade 0x3f250ac86f0ad6 0x5f617d84b702fa)) (q (w 0x206250bc9d30325 0x157a50cc81b0b82 0x8241494a1b8412 0x205c2e7880c943b) (w 0x20342e58818943f 0xe141c187fc9443 0x1fd41cc893a9447 0x21842e988b2944b)))))) (q (q (q (q (q (w 0x25464a88192944f 0x28a650f856b13e9 0x23da515c8250025 0x4a516c8dd0b9e) (w 0xbcc07e4837906e 0x14fc2a28604945f 0x28ce122828e9463 0x15fa108c1d10421)) (q (w 0x28d62f585e90856 0x28de2e485c31269 0x1fca51cc1fb0521 0x28ee4528817028a) (w 0x28f61d082bf06e9 0x28fe2a085450c99 0x290608982cb0631 0x290e214842f0bd9))) (q (q (w 0x291649a85cd10e5 0x29142e385c110e1 0x219c2688876948b 0x21a42e68908948f) (w 0x99413685949493 0x1d563c487549497 0x29360f181e906c1 0x712527c29907a5)) (q (w 0x17c05b4a5182b2 0x1e243b04a5380b2 0x78c0f4835e8f13 0x26d64da83ce94ab) (w 0xf0a4d7c9af0ec1 0x150c2de4a5785ee 0xbbc17b837694b3 0x29763c0876e94b7)))) (q (q (q (w 0xa3a52fc9c50efd 0x265c1b44a618472 0x19d2532c3cf14c7 0x1435d8a678ef6) (w 0x158c31e4a6983b6 0x29b6307881e94d7 0x1d8a537c37d06ed 0x1d842fb47638f06)) (q (w 0x29b441047618d16 0x19dc33a800494db 0x1a2c37183088ceb 0xd9c503830c8cef) (w 0xc2c4b486408d17 0xc9c19487d4940f 0x265e4cb836a94e3 0x8d6456823510ed))) (q (q (w 0x14ca344c6890df9 0x196a299c1d70a7e 0xdec44f46fd8a0a 0x1212539c2ad0566) (w 0x29d62f485eb0856 0x29de02f80610b31 0x164a53cc32907a5 0xe41484a7b8b4e)) (q (w 0x29fe123828e94fb 0x2022540c5a70cd5 0x14344f14a838652 0x2a164e4830893c7) (w 0xa3a543c60d0cdd 0xacc1b44a8984ca 0x2a3625684969517 0x179a547c34307ad))))) (q (q (q (q (w 0x12d43384a918ada 0x1c9e3bd87269527 0x183c4774a958e1e 0x2a662b18640952f) (w 0x1eb254dc3a70cdd 0xa7614e88730532 0x231254ec59d0cc1 0xe3c3f24a9f865e)) (q (w 0x2a8e25783fa9543 0xd8a552c44f0875 0xbe431a4aa783c6 0x18fa554c64b0ca2) (w 0xab41bd4aab89ae 0x1ee63dc8012955b 0x2abe1ee82f707b5 0xfb40028a670e1d))) (q (q (w 0x7760ee80128e1f 0x299e32585451551 0xdea558c2cd0639 0xe8c1bc4ab3859a) (w 0x26f64de81da956b 0x19aa55bc37d0ce1 0xbf41e24ab98962 0x14fc2984abb8cce)) (q (w 0x2af6211840e8a63 0x149a4e1c9c30a45 0x12d43024abf88fe 0x192c115864e9583) (w 0x114c22c80ba9587 0x2b1e4b28522958b 0x182a564c105031d 0xb0418c4acb859a)))) (q (q (q (w 0xda44db8190959b 0x157a567c385034e 0xdaa568c42b0842 0x5145648ad3936e) (w 0xc244eb819295ab 0x2b661cc83ce95af 0x2b6e17a86010c65 0x16f24e3c9c7079d)) (q (w 0x15ac2f645bd88ae 0x13144f3852695bb 0x2b860df83d895bf 0x1904571c5630bd9) (w 0xfea573c33915cb 0x2ba652185e90b6e 0x2bae17a82fd06e9 0x644576c9650a4d))) (q (q (w 0x2bc6042847515df 0x274a579c145031d 0x2bd6564810509a6 0x160257bc2cd0c0d) (w 0x189c30f81ef0b56 0x2bee21c859895f3 0x189c1694afd8a5e 0x2bf4302860b0496)) (q (w 0x2bfe00688250a5e 0xc224e5c9cb0e65 0x2c060c789d793ae 0x2c0e26189d10325) (w 0x63a582caed031d 0x2c1e08889d393a6 0x2c2643785cf10c9 0x92c5594aff95fe))))))) (q (q (q (q (q (q (w 0x2c362b785589617 0x7bc2df8b0f8406 0x181412186270c46 0x21b4412852f15fa) (w 0x11bc2934afd87ea 0x2bfc57e8b089623 0x2bfe2a8830c95fb 0x16644c182690499)) (q (w 0x14bc5844b138c16 0x2bf64128afd1626 0x2be2589c5cf10dd 0x103c2ab85610452) (w 0x2bf42c486051612 0xc6a57ec86d104a 0x2b82100c2010692 0x1c641f64b15874a))) (q (q (w 0x16fc1028b0c8e33 0xe42ac420583de 0x8140f18af90aae 0x14bc30286270c46) (w 0x209457e8b0907ea 0x25ac3714af990da 0x25ae18485230dc7 0x148457ec9a90cb5)) (q (w 0x41c0dc8ade961b 0x1cce3a18732962f 0x93258cc24b1305 0xf7258dc2d3001a) (w 0x1c2c56c49a5934a 0x1c343754b1d8e8a 0x2c7e52388688dd7 0x148a590c38510c1)))) (q (q (q (w 0x1bac1864b1d963a 0x2c9626486509647 0xc5c18c80350421 0xfec2d4894a8423) (w 0x2c6a593c86d15f2 0x156401c82031632 0x7bc31b85730aae 0x1814305859905ea)) (q (w 0x16b42d88b270a5e 0x209457c83fb089e 0x4440c74af990da 0x6ac1ed88609637) (w 0x12441fd4b27832e 0x21844d287ba9653 0x20940cb81ab034a 0x1cc426149a590da))) (q (q (w 0x16a45944b2b8e7e 0x158401b831c9653 0x15641128650965b 0x80c2ac4b2f8ae6) (w 0xb0c3034b318ae6 0x1c4c1f64b338c42 0x21cc2e288648e27 0x156401c840e966b)) (q (w 0x158259cc557166f 0x192a4b7c55712de 0x2ca459a4b3b8ad6 0x19aa57ccaf910da) (w 0x2cf64f18b298c3a 0x182259fc2290af9 0x196a5a0c6210586 0x279c2904b438c1a))))) (q (q (q (q (w 0x1c5c1f64b45898a 0x182c17a86368e2f 0x26ec3664b478c0a 0x257c31d46cd87da) (w 0x2d2624085ea9377 0x200a54aca9507d9 0xee44304b4b820a 0x2d3e0888308969b)) (q (w 0xf5a5a8c50d0cd5 0xe941bb4b5386fa 0x2d5e2b185e896ab 0x2d661b782650499) (w 0x291c5adc5630c75 0x149a5aec8771672 0x2c9c2f58b5f88d2 0x200c3b887730e7e))) (q (q (w 0x1945ac8a4716ba 0x21a430f8b35104a 0x282c30586050c1a 0x2c2457c852f0b22) (w 0x1dce21b83fa8ee3 0x14bc2c8886d0ee2 0x179a3b8caf91612 0x2140c848258ad6)) (q (w 0xc6401a83169613 0x2d661a3864e966b 0x14c2517c0d9145d 0x75416c453183ae) (w 0x83e0e8820e85b3 0x18d2319c5450c65 0x75c29a46358a8a 0xb5e0ea82d68a6b)))) (q (q (q (w 0x942126c1d30499 0x74c127425183a6 0x84e0e88212849f 0x155216dc1d505b5) (w 0x151431845558a82 0xb560ea82d48c63 0x262a169c1d505a5 0x151431b498b8a8a)) (q (w 0x16ee2a185ba8c6f 0x16022bec5410af9 0x150c2df45818a82 0x15fe2a0857e8b7f) (w 0xa724c9c1d51325 0x151456d429d878e 0x8de0e5823695b7 0x186a2b4c5390ad1))) (q (q (w 0x14f430c461b8a7a 0xaf60e682bc8c33 0xae215dc1cd0575 0x14ec2d242b9839a) (w 0x123e1f2848e8b4b 0x7e2246c3e50919 0xf8420541f98392 0x73e0e7852c8817)) (q (w 0x802296c3451051 0x27ac4f94201822a 0x26160e689849053 0x8124f5c4d3162d) (w 0x19fc00242058016 0x1a0634080048cff 0x1233cc6790009 0x19f4002467b8cf6)))))) (q (q (q (q (q (w 0x19f635d81da800b 0x76a35dc6bd03b5 0x1b040ed46bd8d7e 0x76e36181da8d7f) (w 0xfb2360c71107d9 0x1c7c20f43ed8e2a 0x1a9e3c186a6883f 0x107a34ac75f0d29)) (q (w 0x1d0c34f441f8ebe 0x1aae3a186aa8d3f 0x1a8234bc70d0d2d 0x1c3435646a18e1a) (w 0x1b0e3bd87468d5b 0x1b1a386c77b0e35 0x1df433c46c78ef6 0x1aee3be86ba8cf3))) (q (q (w 0x1d3a360c77d0d81 0x1dac33d47118ed6 0x1af63b586bc8cf7 0x1a3a389c76b0e25) (w 0x1d74002468f8eba 0x1afe3ae86be800b 0x19fa1f6c75d07d9 0x1ce438b467f8e72)) (q (w 0x1a76380869c8e2b 0x1b42352c7010d49 0x1c0437046d18e02 0x1bd638086f48dc3) (w 0x4a340c7010d01 0x78400941d183a2 0x75e0eb801283c3 0x4a0e9c1d30025)))) (q (q (q (w 0x77c00941d583aa 0x1c06419801283bf 0x4a38bc8010025 0x214c009471b908e) (w 0x1ce642780128e3f 0x4a3a1c7dd0025 0x212c009474790ae 0x4e3c980128e9f)) (q (w 0x7ba005c00b03dd 0x440f7400f801e 0x14dc1f381ce8023 0x7be29f8534839f) (w 0x2b6a29ac2290aa9 0xe9c4f74537895a 0x1d760cc8ad48aab 0x2bd23afc1a915e1))) (q (q (w 0x150c102476b834a 0x13542668714840b 0x1df610682d28ef7 0x29640f1857f0bd9) (w 0x3c00581d48f07 0x1f761c183ce8f27 0x1b7a400c063049d 0x1dec0ed48338cfe)) (q (w 0x1acc4aa8640908f 0x12ae2558ac09097 0x213e30384ad0c15 0x64c087810b0d01) (w 0x215e1cb868290a7 0xf6a4f7c61f1675 0x255c32049f3876e 0x2c5154ac187a6))))) (q (q (q (q (w 0x182256ac00f0022 0x154c18b4adb890e 0xab44b64af18c9a 0x2c5e18f8b5295eb) (w 0x1f7c1c2815910bd 0x18125b0cad9079e 0x1c2c1e74b638c1a 0xd441ab8ad496cb)) (q (w 0x166c2f54b6790da 0x2dae2d585ea96d3 0x16fa5b6c2b31601 0x130a5b7c59904d2) (w 0xc40e84b71820e 0x169438a875896e7 0x1aec3a685688eb3 0x1acc4aa8ae696eb))) (q (q (w 0x16842cf89bc96ef 0x16861d183da8b3f 0x19aa5bcc13f031d 0x4fc58d4b7b8c52) (w 0x2dfe2b58b3896fb 0x19c25c0c5ab0bd1 0xbf43194b8385fa 0x2e1e1568376970b)) (q (w 0x2e143384b89827e 0x21b456a4b858cd6 0x2e2e111856895ab 0x145e28b851907f5) (w 0x1f7c43083bb0ce2 0x2e36436819f0356 0xed41ee835515a9 0x2ae62578ab8971f)))) (q (q (q (w 0x16925c8c1b9079d 0x2e4e32d865f04c6 0x155a5cac7570b49 0xbd41bb4b978ada) (w 0x2e6e4d288029733 0x1f7c5cec3bb07b5 0x65c0dc81af10c2 0x15a41f48b92973f)) (q (w 0xb9434187530eb6 0x18ec31f82630446 0x1e044aa865b0cbe 0xfa6290873d0e7e) (w 0x1d6e21284210bcd 0x2e862f5842b0bd1 0x16425d1c52f168d 0x18943034ba58a5e))) (q (q (w 0x2ea6101831a974f 0x2d2e5708b4b0f75 0x18345d5cb570c75 0x123a5d6c8770cd6) (w 0x33e26084c5019e 0x6d44308b8f07b5 0x2e3e5cf87bb032e 0x25720c5c18b1005)) (q (w 0x25725d7caf90ada 0x2b541fd856f0eb6 0x99417e8623086e 0x19c43358a0b174a) (w 0x214a5d8c86d0b4e 0x200c4d2852708c6 0x1cc402586b90e7e 0x12542608a2b0e6a)))))))) (q (q (q (q (q (q (q (w 0x10345a38719090e 0x2ebc1f8841107fa 0x21ac4368af90b56 0x291c433882310c6) (w 0x172c4388bb10a5e 0x11bc54a80ce9767 0x12443b84bb588be 0x28aa5dbc86d07f6)) (q (w 0x2d1c4ae8495081a 0x10dc5db83f10ada 0x2ecc5058ba500ca 0x14bc5d888790a02) (w 0x172c43884fb10da 0x2ee623485ea9767 0x149c0da8b4d171d 0x1c4c39b850b1772))) (q (q (w 0x2d3643c886310d6 0x4d401d8b57083d 0x1eec1ff84c501fe 0x11bc2938197173e) (w 0x149c5c688028077 0x1d0401d8b4d087e 0x1db43ba87770e5a 0x2eb425884b907e2)) (q (w 0x169c338866b170a 0x291c43384fb10f2 0x18ec5c5863e8077 0x2d2c59082b8883f) (w 0xb841be831f060a 0x2d841bb885e8573 0xf6a182c37d070a 0xc1443087758382)))) (q (q (q (w 0x122c1be82ad0572 0x147c3ca84c1098a 0x14143ef845f08ea 0xc165cd85268573) (w 0x1d042fb865d0572 0x1c2c39687890f02 0x1de43b6876f0eee 0x1d2436f81cf083e)) (q (w 0x21ac36087150e9a 0x183c28085d510c6 0x172c43885ab0b36 0x147e2c484f88573) (w 0xe1442f8b5d02b2 0xdf418f8b4b10c2 0x1e044aa865d0c7e 0x219c43b873d0e7e))) (q (q (w 0x291c182859b148e 0x130426284870b56 0x2182182ca4710ce 0x65c18f83cb07be) (w 0x1974293863f06fa 0x1cb43c0873f0eda 0xffc182872f0e62 0x166c15c841108de)) (q (w 0x183c523886709f6 0x14143ef887710ea 0x172c4388bb30076 0x200a15cc5cf10de) (w 0x62c2334305964e 0xdf4182418b898a 0x2e6c12985a50cba 0x1ddc3c087410a4e))))) (q (q (q (q (w 0x1d343ab841f0ede 0x218c43586c10e26 0xf2e30785cb0baa 0x1cfc1efc9551755) (w 0x21dc3078a470a4e 0x2e6c13283048b4b 0xf7c39143058b2a 0x169418284350316)) (q (w 0x219c5dc83cb07fe 0x21d43078501148e 0x21c45d9803b10ee 0xae42e7886f0b96) (w 0x1b043a6841e8317 0x1cb43b68baa8797 0xec30782b90316 0x291c43b8bb310ea))) (q (q (w 0x172c43885cf10de 0x169c5d88b848077 0xec24c84fd10f2 0x173c43785cb10e2) (w 0x1cdc285403b89f6 0x1714439418b8e26 0x123201dc03b0573 0x3562fb85f501aa)) (q (w 0xf7e2d484370b21 0x2e4a285c1c107b9 0xf2c3ab876f0f02 0x1d5a2d2c60f0e26) (w 0x1db45c9841f0e22 0x1304397872d0f02 0x11bc23585a50912 0x183c2e585cf08be)))) (q (q (q (w 0x172c2e7860f07d2 0x1d045dc852087d3 0x21e42d38bad0eee 0x21ac2e5887107d2) (w 0x21cc43b882310c6 0x169601d85c510ce 0x169c36fcba113c5 0x172c1f4887110f2)) (q (w 0x208c431886b10da 0x1714439886710ee 0x2ed21f4c5a50076 0x11bc2e783cb13aa) (w 0x1a0c3a943cb88d6 0x107c13182e50446 0x196c32f863b0c7e 0x1cbc39687810eda))) (q (q (w 0x12645d184870982 0x11bc22f85cf0796 0x2e6c2d58ba48797 0x21bc2e5887109e2) (w 0x1cc439f85230b9e 0x183430a8605176a 0x21ac436846b0796 0x219c43b882310c6)) (q (w 0x21c45d888790a5e 0xec2e288730b96 0x173c43783e910ea 0x88c2088b748797) (w 0x18fc5ae826305ca 0x21ac32d865f0c76 0x104643788771046 0x15b45d28437176d)))))) (q (q (q (q (q (w 0x2d8a2d2c95d175e 0x25542608411090e 0x1cf439f872d0f02 0xf2c43c85210e76) (w 0xff429788671762 0x21bc2e588710b4a 0x21cc1f488750b9e 0x1e521e5c03b0b8a)) (q (w 0x65c02c805f0172 0x14842918a2b08ea 0x1cfc2138421081a 0x2e942cc873115f2) (w 0x121c24a84ed0982 0x1d6a208c3fd0a5e 0x10445d187710b4e 0x14bc2d283cb0956))) (q (q (w 0x173c2e5886f10e2 0x1714439886710da 0xee1f488750076 0x21c21e5cb650e89) (w 0x2a5406a43e98b96 0xee523803a81ab 0x10460ae843909f1 0x7e2213c58b0aad)) (q (w 0x10942ac44ab8d96 0x18041bb45a58ac2 0x19fc25546158cde 0x1b2e59585228957) (w 0x1c462d389771501 0xb5a391c31f1531 0x1cde1bd837905e2 0x266a3abc6e7031d)))) (q (q (q (w 0xde23b7c429085e 0x208e125877182aa 0x16fa435c0f101d1 0x21ce2cc85910482) (w 0xe8c43bc24106f1 0x27562b685ec92ef 0x266a523c2cd062d 0xec4344a958ada)) (q (w 0x144c28783fa8077 0xc7c306864c95f3 0x1c2c3c083cf0cbe 0x11a429287450e7a) (w 0x1b3c11b4b2195ba 0x15ac59046cf8d7a 0x2c9e1a383d69643 0x1494595c9a90cc1))) (q (q (w 0x2d36282838f1697 0x19aa5abc039041d 0x2d5c2ab4b5d8b66 0xbbc16c4b578ab2) (w 0x193a5b0c31d0636 0x15d41fd4b638992 0x157c1fe876a96cb 0xd6c112813f0f76)) (q (w 0x16ac2c48ad509f2 0xfc42568b390bd2 0x2cec55486510c5a 0x219c434886d0ad6) (w 0x25dc159885e895b 0x217e1a38b6710ba 0xec40184ad0571 0x155c2118b38895b))))) (q (q (q (q (w 0x2e2e2c485e896eb 0x2e3627084df07f5 0x2c125c7c46915b9 0x1eec09f81a5020a) (w 0x132425484df09f2 0x2e6e17a86349727 0x21741a6864d0632 0x3fc08281110f76)) (q (w 0x26942d583048f77 0xc1627c813f160a 0x1834430885f0c99 0x1cfc2fa85fb12c6) (w 0x130c39787310ec6 0x1eec182848709e6 0x132443a88671726 0x14a45c58b8f0ad6))) (q (q (w 0xec434856b16ea 0xc1640184ad0572 0x2c4a256c35907b9 0x11a42f64305860a) (w 0x2cec25a8aa88e5f 0x114c4a447bb8ad6 0x25262f6885f895e 0xec436856b0f76)) (q (w 0xfc42ba8aa8934b 0xae44d28b129717 0x15ac2f44305860a 0x19c25c7c5a7134b) (w 0x2e7e2d78b939496 0xae601d8b8f0571 0x2c4a5d6c3590ca1 0xf3a15cc3050572)))) (q (q (q (w 0xe141e84305870a 0x18ac1a0864c975f 0xae615c83e89763 0x2ece31583ab0cdd) (w 0xb5a364c6c903f1 0x2ed61ba837901c6 0x2ede0d2810515bd 0x10ae1f8842b1551)) (q (w 0x193a554c5630aad 0x2ef63168bbb8682 0xdda43bc3ad10ed 0x18d25dfc3a9057e) (w 0xefc3384bc185fa 0x17a25e2c5af1787 0x2f262d38bc78aee 0x28562e785c51429))) (q (q (w 0x2dd25e5c0371579 0x18845dd4bcd8a5e 0x26d64da865e9777 0x2f3e166824106e9) (w 0x16625e8cb2f16ad 0x12542788a2b0486 0x2eec1878ad50c16 0x12543054bd38ca2)) (q (w 0x2f5e1c28b2097ab 0x63a5ecc26d0cdd 0x11cc5824bdb8206 0x454106831a97bb) (w 0x2f861a6864e97bf 0xea5f1c2cd06ed 0xb1c3044be5942a 0x2f345894be78c42))))))) (q (q (q (q (q (q (w 0xfa61f48be50572 0x15645ab840d17a5 0x25742978b39165e 0x172c50a886f10e2) (w 0x1c405b486f8b9e 0xec43782b8816f 0x16d4336403b87d2 0xfa62d483fa8573)) (q (w 0x19b2437c2690499 0x134c5b848718b5e 0x278c5bd83fa942b 0x2dc606f83769627) (w 0x2dee0c8814310a5 0x183c31d85d70cb5 0x1dbc55c84e28baf 0x25542eb4bcd8b4e))) (q (q (w 0x148439e873f0f02 0x19042ef83d28baf 0x9740268a6897a7 0x2fa6307865e97cb) (w 0x1a0a4afc95f0a45 0x18ea150c2a1054a 0x17642ee865b14ba 0xc22152c60f0bae)) (q (w 0x4440c945d78be6 0x266e234899a97d7 0x186216fc2df1309 0x2c2a4c2c7150ece) (w 0x187c3024b0b82ba 0x2fbe248860497db 0x2fc633e80d10ce9 0x169c3b78ab907f5)))) (q (q (q (w 0x1e0e22787829573 0x2fce2f5826d07b5 0x17a23c1c7830bd5 0xb441bd4bf58ade) (w 0x2fe6268852697ef 0x1d924ddc9bb0a4d 0x16cc5c24bfb8e66 0xd6c3284b8587ea)) (q (w 0xfd42dd4bfd8ae6 0x300630789c697ff 0x64a601c98306ed 0xec4324c05820a) (w 0x301e0818ad68077 0x179a604c6250cdd 0x179e2d9866b0c86 0x181a605c4b10c69))) (q (q (w 0x114403a4c0d8a5e 0x25be297896e88a3 0x303e01a80e103a1 0x2202608c24b06f1) (w 0xde2609c88d0b96 0x6ac4024c15848a 0x2c762828b1c982f 0x30661cc85051385)) (q (w 0xdea60dc3391125 0xaa44474c1d848e 0x30862978598983f 0xa3a611c38f0cc1) (w 0x159c2cf4c258462 0x174c42e45658aca 0x309e2e988808acf 0x30a60a5814d0d01))))) (q (q (q (q (w 0x30ae1998393079d 0x19f2174c2e90cbd 0xf3a616c295052e 0x76a198c37f0662) (w 0xdea617c295052e 0x2202618c37905e2 0x2772619c88b0b9e 0x30d64448011001e)) (q (w 0x259a61bc15906f1 0x30e62938105010a 0x10bc2e285ed111d 0x30d261dc8810852) (w 0x9b41aa8c3d8016 0xf6c1d985eb07ba 0x67c3de887d0fc2 0x65c44481a50356))) (q (q (w 0x18ec2948aa8987f 0x2b7444545f58bea 0x2ab2554c8810b9e 0x17ac2fb887b0b1a) (w 0x4fc0e7814d09f2 0x1c640c886c310a6 0x1404237846313da 0x1e243a085230a4e)) (q (w 0x1de43b687770d72 0x12a42f685630c76 0x138c3078499095e 0x173c61f8aa91126) (w 0x22044428883100a 0x1324443882710fe 0x224460985831876 0x304c5548bcc955b)))) (q (q (q (w 0x1812554caad112a 0xfec556c4b10952 0x30cc61fc52f07be 0x31066098c3b1112) (w 0x2aa2621c2290515 0x17144404aa99882 0x2aa65548c41911e 0x19a622c0970521)) (q (w 0x15ac2714c478492 0x30ec1fa84550bd2 0x223c2e7888b1552 0xecc1ed4c498b8a) (w 0x258c282887d0fc2 0x201461a87410a42 0x18ec04b80b30eee 0x15bc2a9860f0522))) (q (q (w 0x2e942f488910ac6 0x173c44584690b22 0x171444785d310ba 0x312c2f284269897) (w 0x223c2e7888b047a 0x109e2e9885d0b8a 0x14143f0815309f1 0x27743078b0d0bcb)) (q (w 0x14bc04a80971122 0x16542cc828f0b36 0x173c4458469084e 0x2f5a213c5d310ba) (w 0x20140d5887b0bca 0x25443e837513ba 0xa3c1a882f705de 0x82c2d5858b186a)))))) (q (q (q (q (q (w 0x155c2af85e903fe 0x109c449856b0c9a 0x2a044428485112a 0x222c554885f0992) (w 0x21742e2888f0b9e 0xfec25484b10ba6 0x109e4448c3b1892 0x224c2f4860f16b5)) (q (w 0x1ef414784df0b1a 0x13240c88ac900f2 0x11940c68ade8bcb 0x224c30785f4831b) (w 0x41425f87bd09be 0x17940c6819308ce 0x1ae4390878912aa 0x149c3a2873b0e7e))) (q (q (w 0x220c2e9885d086a 0x2a0444a8885100a 0x222c61f88910962 0x109c2e2888f0b9e) (w 0x217c61d8c4907f6 0x132455484691112 0xecc1db8c3c831b 0x6ac3f0887d030a)) (q (w 0x20140c68197033e 0x217444284f51426 0x222c21384b30ba6 0xfec2e2888f0b9e) (w 0x2aa442f8c3b1892 0x91c1bc418d9112 0x10d62978aac884f 0x636609818d1101)))) (q (q (q (w 0x258a25fc2f10cdd 0x41450b45e593ce 0x103c0198a7c8beb 0x174c42e8c3b031a) (w 0x65c1ed418d9102 0x279e0ff85588e43 0x30f250bc0331579 0x6944424a7d9112)) (q (w 0xd541ee4aa9900a 0x2d6e1a783d8961b 0xb441bb4c358766 0xec40a881849877) (w 0x30fe1d983d8987b 0x31261db83b314f9 0x2dba625c2290425 0xfea5b7cba50a5e))) (q (q (w 0x14bc21a8b75085e 0x27744c18bd4886b 0xb1c3108606989b 0x31460ff828a989f) (w 0x314e1d183a114f9 0x31561bc80e306e9 0x1f6262bc73b0a45 0xacc2fb4c598366)) (q (w 0x158c0f88a0698b7 0x28d262ec5570ac2 0x112c2424c5f83c6 0x265e4cb83d08897) (w 0x752630c2f10789 0xbd41694c6381be 0xc6a632c60b0c0a 0x7441494c678412))))) (q (q (q (q (w 0x9a42f44c6983a6 0x1584114820e98d7 0x6c41e8420f8aae 0x115c2df4c6d8706) (w 0x1664437859098df 0xacc1bd889a90df 0x14543f44c71855a 0x31d628a87ea98e7)) (q (w 0x28fc4924c778706 0x31ee159830698f3 0x1582333c6671781 0x2eba5e0c0310066) (w 0x297432e4c7d8532 0x31fe2b5855894bb 0xfa2640c3971379 0xdbc16943e99486))) (q (q (w 0x19b422682f10b2e 0x165a641c5ad0cd6 0x19ac33684ed06de 0xdbc273866e89db) (w 0x19344c984f10b32 0x39c64183fb085e 0x2ab430e86070c0a 0x150c27682d29907)) (q (w 0x18140738c8303da 0x19b2276c61d0c0e 0x15043c985af075e 0x2b0c325899305de) (w 0x181407384ed0c9e 0x1662276c61d0c0e 0x1e3a641c593089e 0x1e7a043c0870122)))) (q (q (q (w 0x21e043880d0106 0xb4c642c2471295 0x39c217857d03ca 0x130a643c6070c0a) (w 0x6a43cd4c898222 0x320a645c8b71012 0x2ab421783fb190e 0x9042cb4c878a82)) (q (w 0x13941ad87930b62 0xbbc1f783f7086e 0x32360d2880e8b2f 0x13b42cb84f110e5) (w 0x321c3268993155a 0x165e303860501ce 0x9340038abd041d 0x171426088dc90e7))) (q (q (w 0x1fa255ec73b0e5a 0x321e44d880d028a 0x22a440d81450fed 0x324664385c5191f) (w 0x324e48585c511bd 0x2af464ac5050a45 0x2af62e288ef0fd2 0x206c64489d11635)) (q (w 0x32446498abd1422 0x32462e2888e957b 0x4cc0cb8abd1881 0x15841fe8037005a) (w 0x21cc12481d50416 0xbc416382f30312 0x19242b984e50f26 0x150c22d85b107de))))))))) (q (q (q (q (q (q (q (q (w 0x2e945b7859916ea 0x151c27884f309ce 0x1814073848709da 0x165c55684c90c0e) (w 0x16c652183fa8b2f 0xf7c27885910a86 0x165e3028aad0b2e 0x2b5a324c5ab0b25)) (q (w 0x13c430248738222 0x1e4c4c982410b32 0x1504561864f05de 0x181407385970c96) (w 0x2c38f45978c0e 0x20b2556c921001e 0x20b6451800f0016 0x2c0e981d10515))) (q (q (w 0x20540074abd801e 0x325e40a800a9927 0x324e64b8c930e2d 0xa3c145805d16e5) (w 0x20b6008882c96e7 0x2af264bcc5516e5 0x325c1bc4abd8022 0x2af464cc239192f)) (q (w 0x56c5b94c9b902a 0x324a64fc37b193b 0x18ca649c8150022 0x3286338866d096a) (w 0x20c252eca5d0c79 0x9140058ca38022 0x328a652c8bb0472 0x328e45d800b001e)))) (q (q (q (w 0x329e10381150639 0x32a6303884f1315 0x17b4655c45514b1 0x257c31f4cad8bd2) (w 0xdec132837692bf 0xbbc187835e995f 0x16942074cb1844a 0x32d629785609967)) (q (w 0xdd265bc52f0ab1 0x8941454cb985ee 0x32f61d78bb49977 0x19aa549ca930c65) (w 0x16d462f4bd997b2 0x33062d78592997f 0x2a241bc4cc3847a 0xbbc65c4cc58472))) (q (q (w 0x18c654986309973 0x2a4e23a847f11d1 0x149a663c5a70bd1 0xb5c1bb4cc988ea) (w 0x2a5c4754ccb94b6 0x1ecc30787ae999b 0x334602f8378999f 0x16ea669c61d0cd9)) (q (w 0x91c2cc4cd588ae 0xe8465d8abc99af 0x150459c4cd98746 0x18244614cdb87e6) (w 0x337e1238cba99bb 0x32a2670c35707b9 0x338e00680091306 0x1822672c4950c11))))) (q (q (q (q (w 0x19ba673cc3b01ca 0x32b266ac66d19aa 0xa42674c28b048e 0x3112675cbc10416) (w 0x74c6498ced83fa 0x742677c239048a 0xa3c1458097012a 0x25438b4cef99de)) (q (w 0x25c1444cf1812e 0xa42679c1fd0513 0x324a67ac02f006a 0x33d46314cf784d2) (w 0x33ee18d831719f3 0x9a467ec9e30ce1 0x7a464d4cff84ca 0x1922680c26d03c6))) (q (q (w 0x442998d03847a 0x2cfa682c2cf0582 0x341e326864f085e 0x12c41f88b3f0ca1) (w 0x1212684cd070c6a 0xdda685c3f107ea 0xbd417e8aeb00c6 0x343e134828a9a1b)) (q (w 0x942688c4730a49 0x32ec689c29100be 0x30da68ac22503c6 0xe9c1eb4c378762) (w 0x346640a89e29a2f 0x2a0268dc57113c5 0x200a5c1c5a71706 0x16d45d04d1d8ba6)))) (q (q (q (w 0x348628a81c49a3f 0x2882691c5d31019 0x12142258453173e 0x13444074b9f9a3e) (w 0x207c2f485631376 0x2c4c286866b0c1a 0x120440883fb036a 0xee43ec8809173e)) (q (w 0x11a468f8cfd077e 0x278a5cfc5b5102a 0x198c2f44d1f8aea 0x17b2692c5771586) (w 0x34a642f8d278aee 0x2062692cd25102a 0xd5c68b4d2b8b92 0x27ae4f587b69a5b))) (q (q (w 0x1c243a0872f0a4d 0x20243db81b9079e 0xc7c1ab835b06fa 0x13242bb864d0cde) (w 0x16cc40a85b09a5f 0x349469786290bd2 0x287a2d8c8110aee 0x187411281ef0ab2)) (q (w 0x18a65e48ac30ca2 0x16c664985770b62 0x18a2692c34b0ca1 0x18ac32546298aee) (w 0x34c62d3866c9a5f 0x3464699ca811a55 0x2cec40b8d2f0aea 0x18a63148c930c56)))))) (q (q (q (q (q (w 0x15ac40b86431a65 0x18a440a857513c6 0x18a440a89489a33 0xbdc32646299a32) (w 0x18a42d8862b0cde 0x120c4f145b19a32 0x252624183fa8c53 0x21ba68cc3bd0cdd)) (q (w 0x80c0ff82d3001a 0x182c3108b191926 0x1562437c52f0c0a 0x7fc6594d2f8ae6) (w 0x1942978c93049a 0x2d5c212840e9a67 0xb3c69981e3047a 0x109629780090592))) (q (q (w 0x3472699c22b0635 0xb4c6998c93047a 0xfec24886050c4e 0xe401b8b39086e) (w 0x20542128717081a 0x1096032880d0a5e 0x4e4404847313d5 0x181425c83d71022)) (q (w 0x10dc1fd84350922 0x20341fe852f102a 0x15bc115881b101e 0xb401b8c931672) (w 0x260c1208805081a 0x109416382cd06de 0x1c5a016c0650a5e 0x213c3b9840d092a)))) (q (q (q (w 0x2054032802d0c16 0x10e438b402d8a5e 0x169c4fa4425892a 0x10342128b4713d7) (w 0xb42c9881507e2 0x242074d338a5e 0x78c32485809a6b 0x34d438b82051672)) (q (w 0x124430286270c46 0x34cc1fd85930872 0x14bc40a802d1906 0x189c3118204805b) (w 0x8161fa84910c0a 0x8141fd83df13e9 0x2e941348815081e 0x816297802d0b32))) (q (q (w 0x166440682491a39 0x13e268ec52f005a 0x182c5a380e30cc6 0x347438b84950c0a) (w 0x2e9410283f1081a 0xb62978815005a 0x9a4102cb2f1925 0x10342128ba50b32)) (q (w 0xb4310852f0846 0x2e942b98cf69a3b 0xfec3b98b391906 0x187c29788151a3a) (w 0x21ba67bc02d0c42 0x324c2b985590072 0xb42978ba504d2 0xe4167871690df))))) (q (q (q (q (w 0x21ba01cc55916ae 0x20541fd8c83086e 0x14bc01686210c3e 0xe468189f490df) (w 0x15c4102852f03c6 0x33dc305886f0846 0xe6016852f0c42 0x1c5c2068a291671)) (q (w 0xe4302860701ce 0x2bea01cc02d0a5e 0x324c29780390486 0x14bc01682c31662) (w 0x2f446808c92840b 0xfec2118571165e 0xb4c58c85931906 0x14bc40a861f0c42))) (q (q (w 0xb401c800d000e 0x14bc1028597040a 0x10942cc4205805a 0x8143058039000e) (w 0x290c597440d8a5e 0x324c4fa85a907f6 0x10340328243174a 0x814303884f0c42)) (q (w 0x14bc40a802d0072 0x16a42b683fa805b 0x16041f78b6e8073 0x1884102c6250072) (w 0x324c1618607109e 0x9241218ba5041e 0x8a440a800700ca 0xb44ae852f0ac2)))) (q (q (q (w 0x39c10587168487 0x313c3028607049a 0x82c126440d8c42 0x181c07382c70e2e) (w 0x189c102486f8c0a 0x1634649840d10de 0x1584114881504d2 0x90c016895d0a5e)) (q (w 0x93427b8376840b 0x2d1c17e8205174a 0xbd431288150c4e 0x90c0f4840d10de) (w 0x13de297802d0ac2 0x13dc212c20b0849 0x21bc3138625168e 0x158440a81e9081a))) (q (q (w 0x2e94121802d0a5e 0x1df438b440d840a 0x1dca3bec0e709ef 0x181c42786370ae2) (w 0x2e9412188150efa 0x324c32a8241040a 0x14bc2b08229081a 0x83a3b9c02d12ba)) (q (w 0x158427b8009059e 0x1df65cf85ea89ef 0x20843be85c71035 0x200c27b860b0ee6) (w 0x1034649823d0482 0x15841148243040a 0x816016895d0a5e 0x18142e384251005))))))) (q (q (q (q (q (q (w 0x16bc40d8c930c4a 0x25742b082290b4e 0x8142c98599005a 0x340416942438a5e) (w 0x200a206c1e90412 0x18dc303840d0b8e 0x1584114858107e2 0x7a440d802d12ba)) (q (w 0x164c1218c830b7e 0x2fba121c52f040a 0x90c2b883fb0c3e 0x320c016895d102a) (w 0x2fba121c52f040a 0x192401c8c930c4e 0x158411488150486 0x8142c9802d12ba))) (q (q (w 0xb2442742438a5e 0x205432480391926 0xb44ae85610452 0x90c29782050b26) (w 0xfc430f896e881b 0x2d1c2b883fa884b 0x181464985af084a 0x8a440a80e70592)) (q (w 0x164c016895d0ac2 0x90c29782051906 0x16bc31b4243881a 0x18942df44259926) (w 0xfec2b8842503d2 0x10341218607109e 0x8a410285931906 0x14bc016895d0ac2)))) (q (q (q (w 0x194440f402d902a 0x27e2102c4c909a2 0xefc3394243868e 0x135c3de440d8a2e) (w 0x134463c44259126 0x135c3e444f7920a 0x134c487477389a2 0x1f1a3b9c7730faa)) (q (w 0xf72437c8f109ba 0x39c16c496f8686 0x23fa58cc2f50c02 0x23723b9c77310de) (w 0xc5a437c7c509a6 0x26bc32e4b3185ea 0x242426987ce935f 0x1f4c269890c96df))) (q (q (w 0x2fbe1dc83d697a3 0xb6202fc05f0515 0x33de18d831701be 0x34061db83b31925) (w 0xa424c6c2491319 0x116c03a405f80be 0xd5c1a88c929a3b 0x193425883e89a67)) (q (w 0xa421f4c651195a 0x15dc6564d358452 0x2f6e0cc8bda9a6f 0x34e60ff8cdb1579) (w 0x14fc29881ff1579 0x1504272864a9a77 0xfe61f9854507f2 0xddc1bc824518c5))))) (q (q (q (q (w 0xd641d283d89a7b 0x1e3c0dd88109a7f 0x91c57541bb9302 0x350623a88809303) (w 0x350e2d484370b29 0x22126a2c62d07f5 0x3d409e4d478352 0x18be31783fa9a93)) (q (w 0x35226a3cd471009 0x13926a5cb8d06a6 0x199a6a6c3ef07ea 0x16c2284667896a) (w 0x11462a185bc80b7 0x322a2dec541167d 0x6fc61a4b3f8376 0x322e0e18b0c986b))) (q (q (w 0x2d4269fc1bf1a7d 0x443c94b518c46 0x32fe0f58cbe8f27 0xe25c5c3f31715) (w 0x28c45a340398a86 0x261629e8984968f 0x341a5dbc4d3176d 0x6d460c4d07947e)) (q (w 0x10360f5840c9833 0x352a69bc1e31a6d 0x7ac5744d4b83da 0x167e29d859e95d3) (w 0x2722b2c5390ac9 0x339a04dc09b000e 0x7ac62f409d85a2 0x19ec349809298bf)))) (q (q (q (w 0x24440cf87fc8127 0x20b6451882c8d27 0x228e42786370c0d 0x26d2673c20716c1) (w 0x14bc59b4d4f8732 0x34d455e4b3792ba 0x354e52683d69aa3 0x355647784750f65)) (q (w 0x355e3c684750fd1 0xa2c02f826904a1 0x356e19e83d69ab3 0x11d44064d5d957a) (w 0xfbe1f78a589abf 0x358603c81f10521 0x358e1a1833d15a9 0x35962a085430bd1))) (q (q (w 0x359e47784051265 0x317a6b4c5271021 0x35ae13682651382 0x35b610481fb1469) (w 0x20321f7c3ef0afd 0x8ec0ef457f880a 0x35be16182cf1946 0x16026b8c06316e5)) (q (w 0x20322c0c5590b4a 0xed46494d7388e6 0x1644032824c9aeb 0x3ac4de4d778b26) (w 0x35e617e864c81d7 0x35ee3d1847711bd 0x35f632682f50631 0x35fe2c98c830b7d)))))) (q (q (q (q (q (w 0x1d1a6c0c01118d1 0x360e005800f0022 0x32cc2b04d85924a 0x23f430789009967) (w 0x36261238c969b0f 0x1df26c5c5150cdd 0x8f4145477d8b6a 0x363e24984f89b1b)) (q (w 0x36461d183a11579 0xdda6c9c0dd06ed 0x7a451e8d959002 0x162c2f44d978742) (w 0x366e2da86709b33 0xae26cec5051021 0xdd26cfc5b50c62 0xe740ed4da184d2))) (q (q (w 0x248430789289b47 0x183c5564da5924a 0x3c00887471372 0x75a6d2cda50016) (w 0x14fc005800f0022 0x36a615f87929b4f 0x24f26d5c01103a1 0x36426d6c9410c1e)) (q (w 0xdbc1eb828b03f6 0x22026d7c1e707ae 0x1afc37f4db1810a 0x1bfe1fa843a8d7f) (w 0x22446d9c60f1125 0x50c0a086809b6b 0x36e610185329b6f 0xf726ddc15d06f5)))) (q (q (q (w 0x36f60da8809032e 0x36fe52089750e2d 0xdec6d483ad06f1 0xdea6e1c1fb1b83) (w 0xd418c4dc581ba 0x1c5a6e3c2cd148e 0xdf41ba4dc999ea 0x32845ff86329b97)) (q (w 0x11fc4b04bff99aa 0x2ffe17c8bfe9b9b 0xc6a6e7c1150271 0x17e26e8c031005e) (w 0xafc31a4bfb97f6 0x81c1494dd3859a 0xfbe1f78cac9bab 0x36a26ebc209062d))) (q (q (w 0x376618c831b0406 0x376e29189a917d1 0x200a6eecd231005 0x28642e3897d18a2) (w 0xd543db4ddf9036 0xe943ec81af1b7a 0x36f61d183a11926 0x377c6f0c5c3102d)) (q (w 0x280c40c4ddf9036 0x205c2e885c91006 0x2d2a401c2290ade 0x17a42f6859b08d2) (w 0xd946de8ddf1006 0xe8c1d08c9306fa 0xe9c41088110a0a 0x1942401c3a50fb2))))) (q (q (q (q (w 0x15cc5a5c64d1816 0x91c6284dbd86ae 0x159426a863a9bbf 0x41c50345658b3e) (w 0xc22503c32f09ae 0x26bc2fb4de38566 0x32e465d8da6935f 0xd041a58da69bcb)) (q (w 0x37a61d583769bcf 0x1f2c00780110f71 0x26f23dcc7cb0016 0x984110841d0996) (w 0xf4c4b18525088e 0x1cec05480ab07a2 0x1ad435786950e06 0x3c005874e8157))) (q (q (w 0xc6a110c9190022 0x74a130c34903f6 0x89420ec0110016 0x1a5618e831905ee) (w 0x20da35acda71145 0x238c008800f0016 0x17442e6892a8e9f 0x2d5e2b58b568f97)) (q (w 0x8842e6828b15a9 0x7446d381d314f6 0x31e4008800f0016 0xf5c1da83b90c72) (w 0x193433285e89bd7 0x37ae6f583d70aee 0xfea6f6c61d0c99 0x17345b34def8902)))) (q (q (q (w 0x8840e881d30516 0x16d400780110016 0xd5c1a885430b4e 0xe9c1ba4b679bd6) (w 0x37ce2e8871a9be3 0x24526fac3a70cd9 0x37cc0058df78ba2 0x37ce6f5835706a2)) (q (w 0xd5c6f98df7001d 0x426f9cdeb06a2 0xd441ab8df31bee 0xd1c1398b571bd6) (w 0x37ac1a883571b4e 0x2b546b28abc9be7 0x37ac1ab83511be6 0x7c4118828a95ab))) (q (q (w 0x1f1c60388829be7 0x44408187c69bef 0xf6c3148d209bf3 0xd6433686450bde) (w 0x2b541dc81eb1bd6 0x2b541dc867116ce 0x2c41f45ef96ce 0x4a314c00f0022)) (q (w 0x4400587430366 0x9441474ad5801e 0x22725b3c0070062 0x34863df8807020a) (w 0x37e43de81051105 0x6840d287a29bd7 0x37e600780128343 0x1c6a314c9050c51)))))))) (q (q (q (q (q (q (q (w 0x245400780110016 0x37f60088aac9bf7 0x37fe688809112cd 0xc2a4adc95b17b5) (w 0x5145ed4e018222 0x381608889d89c07 0x2042703c11518c5 0xb1c5d34e09833a)) (q (w 0x33061208cc09c17 0x383619381a3079d 0xc5a707c45b0b7d 0x174c46f4e11868e) (w 0x74270ac8691c27 0xd417e8d0d1b26 0xbd417c83170632 0x26942b583e89c2f))) (q (q (w 0xa6404189509c33 0x186437087689c37 0x1faa15dc2e30576 0x2d8a370c9011b16) (w 0x2d8e32f85230c1a 0x38762a285410c95 0x174c70fc5cd11cd 0xdd4187828a9c43)) (q (w 0xd4c1ad874e9c47 0x389e16686089c4b 0x2db2553c1e9154d 0x23ea5b6c8831bd6) (w 0x2f142da88f90b82 0x38ae1048d0e9c53 0x203a716c1fd0521 0x22d44788e2f8356)))) (q (q (q (w 0x38ce2a38a2c9c63 0x2e4271ac4fd0e29 0xe4c42b4b918672 0x38de2e8886690af) (w 0x255e32089570799 0x1c6271cc26d192d 0x237271dc50109fa 0x38fe47d8e3d8b8a)) (q (w 0x38d2588c4db1621 0xb0c41d4e358a02 0x390e2e988dc9c83 0x17c467b4e4590ce) (w 0x39262e588dc9c8f 0xdda725c5cd10cd 0x10e47034e4d858a 0x156469a85809c0f))) (q (q (w 0xcb419186829c9f 0x394e2e088f89ca3 0x26b272ac5c311ed 0x361c62d4e5782a2) (w 0x14bc47b4e5991fa 0x19f436381f89cb7 0x8f450546c7804a 0x397e124828e9cbb)) (q (w 0x16942b08bc1081d 0x2540378c469cc3 0x28ca623c1570872 0x6a44074a33812a) (w 0x39963408e3a9cc7 0x228a733c5050fd5 0x14bc5164e6983d2 0x39b604881909cd7))))) (q (q (q (q (w 0x23da737ce4911f1 0x39ce47c8e718b92 0x1d6273ac5c911f1 0x1e2406a4e7788fa) (w 0x1c0c26c84db0a02 0x3561e78c01136a 0x19d226cce6b0c0d 0x14bc72a4e6b829a)) (q (w 0x39e62b5864c9cab 0x178447d85a90bd5 0x13245c6896308d2 0x26641e889df0c9e) (w 0x1bec3a088f50356 0x1bdc3818e0d0f8e 0x220c45a838506ce 0x136626c88f89cf7))) (q (q (w 0x43418580210325 0x271437b836b1852 0x136c3818e3b0d5e 0x277c4e383cf136a) (w 0x20e447988cb11fe 0x22d40d583851106 0x14bc0ff8d2e9cfb 0x188441d8a2d1a5f)) (q (w 0x8c426c860d1cfa 0x2e5226cc8f9047a 0x97c2ed85010d7a 0xf44306865d0cbe) (w 0xc84381877f1cf6 0x266437b831f064a 0x136447e82b306ce 0x220c41c88f30356)))) (q (q (q (w 0x23e411888b5070a 0x1faa26cc80f11e2 0x9a46564b95828a 0x392426c4e7d934a) (w 0x10842f644d9913a 0x213c1fd803912ba 0x28b4505852f0b52 0x39a46bf4e7f91ea)) (q (w 0x195473f88fb1caa 0x39a66a18b8c9cab 0x38fa73fc5c511f5 0x165c310883b0b56) (w 0x28b4505852f1a5e 0x1d2a72ac8f91caa 0x396401281cf1852 0x1e244c38de306d2))) (q (q (w 0x20e446589c50dee 0x23f415983850caa 0x11142ed87589cb3 0x197412f84a10836) (w 0x262431f863d17d2 0x3964381876d0efe 0x232c47f89df1b0e 0x22d41c2865511e6)) (q (w 0x17ea20dc88311fa 0x30a4294872b091a 0x7c401281090ab2 0x1e241838de306d2) (w 0x13f438189c50dee 0xe140d58b21079e 0x232c478856b0566 0x28b471f88fd1072)))))) (q (q (q (q (q (w 0x15ac7348650804b 0xc9c3e38e3f11ea 0x151c20d8025063e 0x220c47c88b5145a) (w 0x106e72a8025901e 0x106a246c13f09f1 0x106e44e84d91c92 0xc32250c1ab11e1)) (q (w 0x9242cc44d983e2 0x12544c4c4f1135a 0x23e4297860b19d6 0x395646e8a2d0b96) (w 0x309272cc3b71075 0x30960c8836b00f2 0xedc734c3551075 0xa42740c3db07ba))) (q (q (w 0x30d47404e8380f2 0x89441d4e81837e 0xf6c1ee8aaf076e 0x21414887a10382) (w 0x1a246124e8580f2 0x3144d34e878d72 0x105430886130882 0x197c330816d031e)) (q (w 0x1aac34385250a46 0x3a1c37d87450f0e 0x1fac0a2850506d2 0x23cc465811b1d02) (w 0x264474287ea8c27 0x37cc18649a795e6 0x1acc37c868506ce 0x37ac46e89a70d62)))) (q (q (q (w 0x220c15986130f8e 0x184e47e889d11e2 0x1e846fb808511b9 0xf5c74081c1063e) (w 0x220c47e82b307b6 0xdf41c787eb113a 0x184e407889d0c26 0xa4411881f10d15)) (q (w 0xecc72c468b851e 0x106c72a8612934f 0x1fac74087c69bef 0x65272ac19f034a) (w 0x39544784195936e 0x106e20d880f1bee 0x37de31083510c9d 0x373647887731b99))) (q (q (w 0x319272cc3270611 0x32cc69c82c91312 0x23ec2978d0319d6 0x28b42e585c511f2) (w 0x38324c4c41b11ba 0x1f1c6f58327150a 0x39ec47c4a859106 0xbbc012823111e2)) (q (w 0x262416a8e4905ea 0x203c44e841b055a 0x26260868674804b 0x120c5c689ef07f5) (w 0x1c3a69ccadd0902 0x129c062801f082a 0x149432f8443009a 0x5b40c8818f0a46))))) (q (q (q (q (w 0x1a1c3a0877f02de 0xda437d86f70d56 0x7e1c781450a0a 0x23fc47c8d2f134d) (w 0xc7c19785cb07ae 0x1e456b88dd145a 0x37ac3e388830d16 0x395400f87eb1d02)) (q (w 0x31646588f31072 0x237418f8e8515ad 0x220c062837d07ae 0x7c3f58e811bd6) (w 0x232c47988391caa 0x227420d82ad101e 0x9472a8613004a 0xf5a012c8f1101e))) (q (q (w 0x20ea062c2f105de 0x362a20ac3bd077e 0x1bdc612441b8c4a 0x15bc66344a78d5e) (w 0x1a2e2d38e6e8c27 0x145a612c0251202 0x39ee3388d8b9742 0x16bc72e4e858b6a)) (q (w 0x17042e188f911ee 0x397647a8e8511f6 0x35642e481ff11ed 0x39ec6acc5a711f2) (w 0x106c41d4e7b91ea 0x3a1e3068a6a8837 0x3a262f4856f1459 0x2e9a745ce3f1ab2)))) (q (q (q (w 0x16ec2e188f70a5e 0x19b428c8c2511f6 0x397441d86250cde 0x944808e8b082a) (w 0x309633486de974f 0x17aa625c0311895 0x169c540845388a6 0x15ac3278531171a)) (q (w 0x277c6f6861d1412 0x1c0a746c8f5063e 0x240474683cf094e 0x1fac0a28383004a) (w 0x277a746c8b5113a 0x23dc1e7852f1412 0x17042e1870311f2 0x3a3447d88b5094e))) (q (q (w 0x22d41c180251202 0x2e9c44e87eb028a 0x3a2c20a44a7901e 0x106a5d3c0251202) (w 0x24045d38e8b1cba 0x1c0c706441b804a 0xe0c0a28bdb0d5e 0x129c3e3841b0fd6)) (q (w 0x203c45a8883113a 0x23ec6638e748837 0x7fc11488f70b86 0x1054604883a894f) (w 0x170c72d88f8974f 0x110c3874e5b8b82 0x186e24f861a9ceb 0x378c2a682190d8d))))))) (q (q (q (q (q (q (w 0x23fc4ef863d130e 0x23f4159883911e6 0x22d41bf83811106 0x3a14315883a8433) (w 0x105447d89df0dc2 0x7c42538e3d18f6 0x1bdc1b382310516 0xacc48088f5138a)) (q (w 0x15360af888311fa 0x19ac20a8d591c7d 0x19945e346c78cde 0x39ec41d46e1882a) (w 0x18ac47a86e11d0a 0x39ee5fe883a8dc3 0x23dc4b18bc50992 0x17042e185e111f2))) (q (q (w 0x3a3437088fa9d1b 0xf444ef86c70c56 0x1534381873b079e 0x22d40128901113a) (w 0x3d4180454d91e2 0x8643708e3e8d8f 0x27144aa866f0c1a 0x240413987030e0e)) (q (w 0x8661be889d004a 0x1d2c3b681cf0ec1 0xf4c2ef82a10c7a 0x20e447988ff13be) (w 0x177e2e185c1116a 0x177c5c6862b1cf5 0x170c47c88f70b5a 0x38a434588fb0b82)))) (q (q (q (w 0xacc012890111ea 0x183444e888311fa 0x240410c866f0ce2 0x15341bf837d004a) (w 0x194210cc89d116a 0x16cc2bb837f971a 0x86440745df86b6 0x178447d42198836)) (q (w 0x13245c689630b66 0x23d4335864f11e2 0x1d8601289010dc3 0x20ec13282690ce1) (w 0x129c14787610c56 0x129e01289010522 0x177c3b0c5b51075 0x1e425345df91ea))) (q (q (w 0xf440c8831f13be 0x1bdc3818741079e 0xacc1b486fb0d0e 0xe0c0a2888311fa) (w 0x129e44e88b50fd6 0x86620d880f0432 0x1bdc4c38df306cd 0x277c1e78703138a)) (q (w 0x22d4441889d11fe 0x396c3024df3855a 0xb4c2ef80e711f6 0x1874594866f077a) (w 0x94480854d1be6 0x277c30e86e08a9b 0x1c0c1e783d1063e 0xda437d86f70e82))))) (q (q (q (q (w 0x15343f584a7028a 0x22d40128901113a 0x129e10c82ad101e 0x153672e8e8b174d) (w 0x62433981bd1a39 0x3640f482f5030a 0xb6c16a800d01c6 0x6f41378d1c85b7)) (q (w 0x38c06c81850312 0x17fc58c8c65001a 0x1fac16d866f0ce2 0x864253837d0706) (w 0x22d40128901113a 0xacc20d88fc8433 0xb6e441889d055a 0x240220dca85101d))) (q (q (w 0xe0c3f5837d0a9a 0xb6c10c88b50836 0x16ea253c89d004a 0x113c345828f0b1a) (w 0x2db403c813f09f2 0x944808e2915ae 0x1d8c30685f9090e 0x220c6f58de30dca)) (q (w 0x23f43378671113a 0xdf41c187eb094e 0x8643e383270836 0x944808883113a) (w 0x86616d880f116a 0x19d220dc14514c5 0x644084810d009a 0x97433e814515e6)))) (q (q (q (w 0x1bec355868702de 0xf3c192832106d2 0x20e447988cb07a2 0x51427d88b51106) (w 0x203c28a87eb0836 0xb6c10c88b518ee 0x12840128901113a 0x19ba026c8b5101e)) (q (w 0x1bdc54542198c3a 0xbe433742db8e06 0x8ac6638d148837 0x23ec5438dcc8943) (w 0x1e8420d883b0942 0xf5c0e0831f149a 0x24041dd8e8107b6 0x23c472a88ff004a))) (q (q (w 0x106c1eb44a7809a 0x3564335441b876a 0x177e25087608a9b 0x19ce41d85af1ca5) (w 0xd543e3877312b5 0x18342ef88fb0ce6 0x23fc441866f0ce2 0x129c3f581450836)) (q (w 0xc7c44e80251202 0x1b7a20dc04d07ae 0x380c63a44a791ea 0x1dcc29187450d72) (w 0x23c427d88830f8e 0x1a2e2da86de8ce7 0x199474446ab91ea 0xee41da883b0a9a)))))) (q (q (q (q (q (w 0x106c48088dd1cfe 0x106e4078025009a 0x1d1446e86b91611 0x1e8423fc47f0a4a) (w 0xd5447d83dd0386 0xee4334883b094e 0x51472a84fb076a 0x129e44e8e810fd6)) (q (w 0x20ec355847f11f5 0x70c1a783550f42 0x51425383db07ae 0x39543398e810fd6) (w 0x2404026841b09f6 0x203c478889d004a 0x106c2f78e3e8837 0x9602680251202))) (q (q (w 0x258c30684c91675 0x17b42cd84690cba 0x23dc47d8a11134a 0x19442588ae8809b) (w 0x28444d28e7907d2 0x106e47b88f511f6 0xfea012c0251c89 0x11fe2f58a4308ae)) (q (w 0x29aa253c60d18b5 0x52c735454d92aa 0x1aae08489888ce7 0x73a370c35107b1) (w 0x2cea3b0c67d0d86 0x186c2fd495b96ea 0x186e3b481cf0bee 0x1562276c52f09d9)))) (q (q (q (w 0x1da629786071d0e 0x19fa4c4cad11521 0xb4a531c08d0112 0x1d2c30d42d381ce) (w 0x1d2e2d385ea8c37 0x11fa535cdeb101d 0x8243b4447f895e 0x2872542c025145a)) (q (w 0x28b4104852f1cc2 0x2a1415689990462 0x6ac1e7870712aa 0x9444e88f1070a) (w 0x391440788ff1cde 0x15240e74a1d9202 0x18f43a4c7490b0a 0x1e044aa8e350cba))) (q (q (w 0x354382870709b6 0x6ac1e789b51802 0x287447e8d87101e 0xe1447888f31196) (w 0x35647f889d1202 0x45450ec52f1965 0x172c1048c6711f2 0xc7c01288dd145a)) (q (w 0x391447f83390f8e 0x166c4d74a8581aa 0x32cc12485290b2a 0x4541568c630872) (w 0x8246338dd711f2 0x9446e8a2d0b96 0x2a1e47e889d070a 0x3912574c02b0271))))) (q (q (q (q (w 0x1f1c5428d87150e 0x23fc06a831f0672 0xd2c41d40d59202 0x8f42ca4a858682) (w 0x17b42db8b64950f 0x12044a445b78bd6 0xb7a2dbc5b71293 0xb7e1b5836701a2)) (q (w 0x1e043a08e330099 0xe1447887050e12 0x38cc20d404d8baa 0xe1402683cf063e) (w 0x175406a889d1202 0x26b2026ce3f101e 0x158c4ce40d599ea 0xc5c02f8cf88837))) (q (q (w 0x23da58cc20918ce 0x13445a4b658ba2 0x2db60f88558809b 0x2e9e68382f51a11) (w 0x23c445a8e2f0099 0x340c1158e40809b 0x824297899d0ed2 0x23fc3838955145a)) (q (w 0x1faa3b4c025063e 0xdf41c186711b16 0x23d42d38769079e 0x1da6737831f113a) (w 0xd2441d8d6b1b3d 0x1b7c3354c5b867e 0x17ac23489610c1a 0x23d42d38c5b0ee6)))) (q (q (q (w 0xc7c47f802511e2 0x33ea36fc7691cde 0x23d42d38d6d131a 0x1b7e36f8e6f004a) (w 0x1da617c82f70cd9 0x23ea62dc05f19f5 0x2e8467e46df8dbe 0x13436f88b498eb)) (q (w 0x149427d8bd88dbf 0xe0c1e787090e82 0x1914234840d0fd6 0x177c2f485eb1742) (w 0x227418f8341150a 0xf7c589440d804a 0x132436285330bbf 0x51418c80ff160a))) (q (q (w 0x10544d687eb1a0a 0x15dc67d8cfd040e 0x331c4c68ba108d2 0x23d42d38b190e96) (w 0x10562068025113a 0x23e40128b191ce1 0x203c47d840d082a 0x13445a88f10dbe)) (w 0x9b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,20771215915279992755492794126762762269),(18,12483739734),(22,133606435250206),(28,8892398125847945208020),(29,1425454),(38,7084387490049943060512),(45,111611974123661),(47,11745411211),(67,9664061455),(73,1582191371073917348503010435743750),(77,11678122127),(78,1099011912359174291),(85,214768032062890090241803503869556212477074084810858510),(91,6383294111765278867592),(98,12953493683),(103,103375628089503363965288518),(106,788212957716758614),(117,136125575894832257351907518491613175422997),(190,121508719665298),(197,307039356319737415769300418588),(198,14564114486),(202,1418650926796947470),(208,79167052046361),(221,9664208929),(231,194620672491619),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,16242262243),(252,10847144907794660253702),(256,100616656593031),(258,8560117965864955469854),(263,8523413684433464967302),(264,8486331036855090659496),(265,1035927981128999046),(268,1139547611231649980),(272,1053941280395296874),(282,9150422825756194070571),(283,10994736874783114616842),(289,1121502422638190765),(294,837765199746654346),(295,1053937981860438154),(296,1053944578930204810),(304,824254950418882710),(324,788223404419457159),(334,1080959577744744497),(336,123616834470152191827386402),(338,37783396492999085485949016),(348,1139544862318100653),(349,36272091640008663909163026),(350,11289920815357093109778),(361,950361788171845811),(362,1089973376620331187),(363,1089971177462849682),(364,1089973376486105234),(365,11843327642267988451354),(367,52174511276858908223245567086349860904),(372,14020088496554242416693),(386,11806479192865622130720),(408,11806208973589042167833),(447,9187523509178923942041),(485,1589806406616678432),(495,132506923581645),(500,623997044324500793413625905324),(502,14794739153262386675778),(503,623996742093045890855977975976),(508,16711983256),(517,12027736546106405347334),(520,1058466872805515403),(525,1040455771018879081),(526,8412526040113959207050),(527,931039717331005828323848421448),(530,9150404799260976144438),(531,1058449279075868826),(533,76171514204266814009647305),(538,8966176092744169758924),(549,114912589840528),(552,1135037413930541228),(553,132506990649549),(575,1085492869354692816),(582,120960373571611),(583,1522279351851835410),(592,9335137971074227364009),(595,13651694059682269716535),(597,2068969201561778894192116961984518),(598,136902150979737),(607,1139544860908757171),(620,1396207697397170198),(630,9335174031210683621558),(635,125906430140503),(645,106115221397649),(651,1139536064882999453),(655,8744815161660094955674),(662,7121294494496553648182),(664,15705358563),(665,16242229475),(666,136355079839911),(667,136355885244595),(678,1896143544348737592),(682,9334921798841869369497),(690,4192710258614144095408718211193115768867061794),(691,100067235717174),(692,13282160193960348811304),(702,1080992019110232232),(703,56630687883294),(704,9150666051479267508390),(715,9187577560622870315190),(719,2535581007851665260734022372622370),(720,106115422855328),(722,127008761258150),(728,1139547611097038878),(731,9187564041576107057297),(733,1080994218401956012),(734,1080992019110232231),(735,1135039063399170220),(747,93696068076206599713513494),(751,626472924403067052013064569032),(754,12654903332112488210463),(755,76473745654662473696542925),(759,139104932995265),(762,26599578080260235488075790),(777,1139543212648358057),(778,76473524199153047258488986),(780,13724918087124272185396),(781,8276139231400080858977336694308914),(788,98967590600800),(791,9335156008563756302517),(792,9150688575525389566132),(793,1117027414004367540),(794,1135041812513849524),(795,1135043461982617780),(804,1085496717980573866),(819,134706416558269),(825,117570471193471488694116358),(826,14351864145614343323654),(827,1860017436120989718),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,3514655),(836,3547451),(837,1139543212178514093),(839,3285257),(841,1134992876326101023),(842,564557786411420262863350186122),(843,3547409),(846,3350805),(847,3514649),(848,3547417),(850,3350811),(851,3416349),(853,117570471175457090184601610),(854,3547421),(855,3383583),(858,76171477315255875388407976),(859,9187573042176412975271),(860,3547423),(861,14499591230488700059682),(862,14647165183078376472610),(863,11695686131284848214050),(864,14499591248083033849922),(865,3187043),(866,1139547611231617208),(867,73751411801025943633633433),(868,14462706746241732370438),(869,29319845722928921511723030),(870,10884029409635961733186),(871,2150183021712667094620374800023562),(872,3350827),(873,3547439),(877,3186995),(880,1121502422705283232),(881,2892087),(883,1292586425543950368),(885,3547447),(887,11548112178695171801122),(890,3350841),(891,3383611),(892,3416379),(894,14020088509751603503133),(895,128657156300938),(896,80273610948675),(901,3547457),(902,3187015),(903,2028448957264014187361744988487686),(904,76473524293741835720483018),(905,14647165200672710262850),(906,14942313105852063088706),(907,80273610948638),(908,15052993570294320398402),(909,1035908187906162790),(911,1089951383434608754),(912,12953550881),(913,1693481565412073560),(914,2744607),(915,3187027),(918,3383639),(919,16175136849),(920,3449175),(921,3514711),(923,8929066404872709161106),(924,1080944184179867760),(928,3514721),(929,702641815480746012),(931,1116972981198831736),(932,222108664537187),(933,139104396075216),(935,98967590600782),(938,3383659),(939,29319845686869884500394006),(940,2271899778577775247328590166507564),(941,132506990485703),(942,26296350451642499535708185),(943,3579064710499651502097),(944,262474119626695491017844785186),(945,3416435),(948,139104060121269),(949,3579060201952221806617),(951,1139543212648243401),(952,846779545692643467),(953,16644243545),(954,106115489833105),(957,122408203798455938494070850),(958,139104395567134),(960,3416445),(961,623996742093032377856596467912),(964,3383667),(969,1026919683100868776),(988,810742502202212376),(989,623997044361412295409798979800),(997,15705358383),(1006,11806208973589243494429),(1024,1053937981860438171),(1025,106115557187614),(1041,1058449279075721355),(1042,1121528814205984976),(1044,7121285487298574753916),(1046,837768498281513018),(1048,864771402066083904),(1049,11326598117525976858630),(1051,80273610948686),(1053,98967590600790),(1055,80273610948704),(1057,125903880405126),(1059,20106601897586841678289148997976522786),(1061,1292599620488855608),(1063,133605831123122),(1065,8296213655892576140887563882840074),(1067,123617277192009961460531234),(1069,1135006073687965820),(1071,125359158403281),(1077,63475173277808086433841299),(1079,83569393999950),(1080,1139544861915447469),(1081,26296202859679909463449614),(1083,1058448728380383386),(1105,9298276039463032750258),(1187,1884273),(1188,1085492868750647441),(1189,16108011694),(1190,2629919),(1191,1445673074652561430),(1192,19647110820264355939139598),(1193,102816283074587),(1194,3449209),(1195,36573843362462369485094960),(1196,1445722008624889912),(1197,9187577559523157401826),(1198,1094503917638443206),(1199,36574286124867380446691360),(1200,36574286124865180886564896),(1201,12986944725439260139551),(1202,2892063),(1203,1589788262728384526),(1204,3088695),(1205,240188176162094098593387642902),(1206,100617260548153),(1207,106115154387104),(1208,1589837196700614712),(1209,1058448728514674830),(1210,828762948495417479),(1211,1058452027854921882),(1212,1094478076094898346),(1213,8855139778499468304443),(1214,1058439924568932382),(1215,16108011627),(1216,1103511113872875695),(1217,1094477525801844870),(1218,297140974714950986839901093940),(1219,11437526296992653131814),(1220,1085497268072161446),(1221,1135043461982617785),(1222,129758144094347),(1223,1085496714558021771),(1224,10551974489564368805902),(1225,837771247731761298),(1226,139104596893867),(1227,19647258443765338347929626),(1228,309514328670813196232205615135),(1229,1139543212648366161),(1230,1044962122311065775),(1231,9187564043226314105007),(1232,1445673074652528654),(1233,19647258394216945615552526),(1234,136905372827879),(1235,869298643206905942),(1236,3121505),(1237,1121530463808848073),(1238,80273610948694),(1239,37783212025555599678210098),(1240,2892097),(1241,1445708812874547232),(1242,37783211921949166198521888),(1243,2580767),(1244,1134987379708313724),(1245,36574286156395326617550880),(1246,2028448957264014187371642338213922),(1247,139101174341792),(1248,127005875364010),(1249,29319845722916825407553568),(1250,3383607),(1251,36574286084320138514333728),(1252,2629943),(1253,2810167),(1254,1292563883072208918),(1255,16980418780),(1256,2810143),(1257,26599578080260235488083990),(1258,132506654998729),(1259,1292563883072307222),(1260,1292563332980850710),(1261,100065961238662),(1262,819735405792378934),(1263,1116998272918667321),(1264,1040432131183337622),(1265,139103523545288),(1266,136351656386614),(1267,1044962122311000233),(1268,1116998272918749241),(1269,139104127639582),(1270,14315123807345938333762),(1271,9187573055923462799573),(1272,16980418748),(1273,106114483224733),(1274,1966110),(1275,16107700288),(1276,106115422945453),(1277,133606032556210),(1278,1139516821147631770),(1279,103366643826827),(1280,6899852479376994861102),(1281,129205167055014),(1282,1062978718233223343),(1283,4464580488031405129753),(1284,1139547611231699122),(1285,1094504467595583658),(1286,9298280537558256320614),(1287,1139547611231748312),(1288,1121524407836917846),(1289,1085494517078286505),(1290,12618009843415447429145),(1291,14564253839),(1292,16108044318),(1293,1044962120432017583),(1294,1094503917570801798),(1295,1884190),(1296,1916958),(1297,1134992872366907451),(1298,9298212941231439749181),(1299,12886327360),(1300,16712015902),(1301,783706608773414958),(1302,1884246),(1303,116560246309013),(1304,16309330130),(1305,102816082436235),(1306,9150670557827942875304),(1307,16108044391),(1308,100617059377294),(1309,1035930179346415643),(1310,869297544702107818),(1311,16711983288),(1312,842274297670213779),(1313,16175014089),(1314,16108044462),(1315,1094477526137757862),(1316,15704899680),(1317,129206173802669),(1318,1116994424628682904),(1319,11806208971939372072977),(1320,842261651407437968),(1321,770203506942501000),(1322,1116998273120780461),(1323,9298010295746184970396),(1324,1135037413930401964),(1325,102816753819802),(1326,37783396497499936803749944),(1327,3121463),(1328,102816082665614),(1329,122406174417886809864421391),(1330,19647258443769736931311642),(1331,9298280542513307254996),(1332,2028404384168011861222355525255174),(1333,100065759379479),(1334,1135043453391888414),(1335,102816283836477),(1336,1116976274834137143),(1337,6272586602632224104499),(1338,132506990510224),(1339,129207784038539),(1340,11806461178466844147744),(1341,1139543212648317098),(1342,819754099772031030),(1343,129205167054990),(1344,1139544862318485724),(1345,864757652734271518),(1347,1062978718233125037),(1348,103915594293390),(1349,11585073225236054728730),(1350,134706416476306),(1351,106115490046121),(1352,1085497268072218825),(1353,131947905556497),(1354,9335137998015349522633),(1355,1134973634403524686),(1356,1693481561116835896),(1357,1139544860908855483),(1358,14020088508102268911676),(1359,9150449786876590481433),(1360,7084252354570109820987),(1361,1026942225639637192),(1362,130307833028746),(1363,1116998273120706712),(1364,100059182276633),(1365,13872496542762007986201),(1366,8929034874177625145458),(1367,12953493664),(1368,1094477526070509718),(1369,1094477526070542490),(1370,869297544030929050),(1371,139104060407869),(1372,9335137998015148269772),(1373,9039899997201130422428),(1374,1026919682832433320),(1375,12987016787981636993041),(1376,36573843362462369216593952),(1377,136905573990569),(1378,995408227322675336),(1379,1292586425544015904),(1380,10551929440923711389721),(1381,1094498968359362743),(1382,828762948898046099),(1383,309504657042854804172140847118),(1384,127007620407462),(1385,1292566082363932698),(1386,564555065922452715531917860897),(1387,16926990841650492131688462),(1388,11806479192865420607517),(1389,134156727500883),(1390,136905372786896),(1391,29319698144468883111936022),(1392,869298094524833945),(1393,16174940265),(1394,13873037025297109286968),(1395,113647919311233919278915609),(1396,65288783350142316842180743),(1397,134702725243050),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,75264635322574957228515506),(1401,10551803340134145040406),(1402,100615380738099),(1403,1099011914909311159),(1404,125359158263965),(1405,129207784259723),(1406,1589839395724034140),(1407,11437445235497895346198),(1408,16926990841650492131721238),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,26599578080272879938953242),(1412,10551893412126692425745),(1413,1094503914618151051),(1414,106114214789273),(1415,1085494518957400233),(1416,12987052816778052313120),(1418,869297544769020057),(1419,12952510521),(1420,127005942538415),(1421,10551929453568162258970),(1422,37782510927659966457446429),(1423,136351119515694),(1424,5050916748228279694518374927663136),(1425,1950088878576943126),(1426,136904768421977),(1427,136902151209143),(1428,1139547611231781084),(1429,1589839395187032124),(1430,8523413676186859257991),(1431,1121523315976634537),(1432,1103483076057931942),(1433,1121529913046130869),(1434,101167352135815),(1435,1094503917638443208),(1436,127558852821192),(1437,1121530463808970968),(1438,9335174031210750705864),(1439,12886081569),(1440,1121529911972389045),(1441,1711502556964683868),(1442,29319845722928921377816598),(1443,9298276039463033012434),(1444,132506990518417),(1445,9298280542513306992820),(1446,37782916796570231252451357),(1447,11437373169657520209951),(1448,139104530301141),(1449,12953518141),(1450,869297544366366874),(1451,75264524642109965081100456),(1452,1121530462130938039),(1453,869298094323531929),(1454,1139544862318362829),(1455,1585381974309797920),(1456,8929061901822569136274),(1457,7708187234437712904646561622360096),(1458,15435743279),(1459,8633913992245572591751),(1460,16174940269),(1461,132506923434157),(1462,127558852821031),(1463,1053925882802675799),(1464,846779544618852499),(1465,96218677207186),(1466,127558852821209),(1467,86749319824808420141703193),(1468,1288114707726852118),(1469,8296213655892576140887563882962958),(1470,10552235715936553009183),(1471,1121528813870399688),(1472,132506923630765),(1473,1139543212648267957),(1474,9335169527061703000269),(1475,103366643630131),(1476,103366642786331),(1477,9298280542513911234761),(1478,1121521666105114777),(1479,1139547611097555175),(1480,11806461196059701379097),(1481,9335115480016474423469),(1482,702608824829468699),(1483,1085494518957547718),(1484,1103485275349622938),(1485,1135041812513849523),(1486,139101174235293),(1487,1139543210903052318),(1488,16175169737),(1489,623996742166823858302160109778),(1490,1094504467595583690),(1491,5111783787408652626005323712716967),(1492,1040432681274646678),(1493,13873037040690272305240),(1494,1121523865061171353),(1495,11806479192865622065184),(1496,1139547610493149365),(1497,1139547609687875765),(1498,8929070911221921120426),(1499,3579060207452397232153),(1500,16175169617),(1501,1121529912375042229),(1502,1121515068766740661),(1503,842273747780214938),(1504,127008760782983),(1505,1139540462862180509),(1506,1139539913106366621),(1507,136905372827817),(1508,1139547611097555113),(1509,14564253847),(1510,1139547061341741273),(1511,8966176069101918019757),(1512,1089954680358510679),(1513,931027628072796158036596424736),(1514,133605830836371),(1515,5050916748228279694518374927654944),(1516,139104597278893),(1517,10551785325185745502233),(1518,279803768576604355822398685206),(1519,1040432681274515591),(1520,1121530462130856089),(1521,1094478076094898330),(1522,16616688715105864324408054749694369798),(1523,1121529911972421813),(1524,14020088512500852293692),(1525,10551929453568162258958),(1526,1121529913046376658),(1527,139101174431917),(1528,16616688715106468934918845048620662790),(1529,1085481872359006368),(1530,132506990731433),(1531,1094477525197996179),(1532,12987052816778589241376),(1533,1544798451580682290),(1534,1121523315305160857),(1535,5132063722038993922395282962063532),(1536,309521584070535900715876286496),(1537,8965964399367460831366),(1538,10551929440923711381518),(1539,16926990841650492131713038),(1540,1139544311153000629),(1541,1135041812513890484),(1542,1099011915513651378),(1543,116009685147786),(1544,1058449279075696779),(1545,15704965174),(1546,846779546028163211),(1547,819708462857895969),(1548,4612122915974116933661),(1549,9150404751430072582169),(1550,1058448728716075162),(1551,8855256846250518388753),(1552,1094503917571096746),(1553,14020088505352482938909),(1554,1139543212178514109),(1555,12214255663),(1556,123615100291544634567647238),(1557,11806479223652350337056),(1558,117269494144196338226946082),(1559,122105197422654854925770786),(1560,102816485294234),(1561,15436529718),(1562,106115020071065),(1563,139100771664029),(1564,1967611635298214669523208527618065),(1565,1094478076094660755),(1566,76472675500278829288685715),(1567,869295895300276381),(1568,16107618358),(1569,128104850079913),(1570,96218408689799),(1571,1058442130236776587),(1572,7121294492848293650486),(1573,1049465169229701263),(1574,73450582312183234219262006),(1575,1121529913046163637),(1576,127005338452137),(1577,7121294495598012334134),(1578,103366643761299),(1579,1855536378965327904),(1580,702614870398582801),(1581,101167352111270),(1582,571996609764109550677930729494),(1583,1117025214578606253),(1584,9298023808193931870364),(1585,98416425255046),(1586,8966135548799832473746),(1587,1040432681274695830),(1588,788210208669253766),(1589,132506721820843),(1590,11806208973588706598929),(1591,1135039063399309484),(1592,6272586602631016144947),(1593,139103052611612),(1594,1139543212715442364),(1596,15369437304),(1597,11437499272096421175334),(1598,96718677547955175890878481),(1599,1121528813870399654),(1600,170157800514327138535910310766060564185122),(1601,129207784546474),(1602,1080993118621753515),(1603,102265051004955),(1604,12617969311018801094687),(1605,106114214731921),(1606,53332085579801),(1607,1080966175620202523),(1608,131953609793590),(1609,98967590600734),(1610,12987070831177165439005),(1611,103366643802282),(1612,103366643802285),(1613,6936818043812901617694),(1614,102816082641051),(1615,102816284008618),(1616,9335169527061367193780),(1617,864790096045736000),(1618,58035339234529919429312576),(1619,824256600088977543),(1620,9298276039463032791218),(1621,1135037413930442924),(1622,1135039612953886892),(1623,102816283992218),(1624,1116998273120755879),(1625,127008760971398),(1626,1094503917571063974),(1627,1094503917638443174),(1628,102816753819818),(1629,101716571013289),(1630,76473487157030168680571050),(1631,1139547061341700269),(1632,1139539913509134509),(1633,1139539913509036205),(1634,842269349196808334),(1635,139104396075240),(1636,12986944725439192760337),(1637,73146948904731627220058258),(1638,1135040155125456974),(1639,9298248963432396005392),(1640,846779544618786955),(1641,1139547611231781052),(1642,9335151511563211866284),(1643,1058470170803527855),(1644,68915893012529461171970218),(1645,15504023778),(1646,9002956969457071571008),(1647,1058448729185837225),(1648,136902151053472),(1649,76171477315281164759933075),(1650,134156727500947),(1651,73146875099735434166681735),(1652,76171219011303095642980518),(1653,127008761045127),(1654,96218610016391),(1655,6899893027717365506078),(1656,788210208870621214),(1657,788223404620783751),(1658,11745288327),(1659,8929061902373466046630),(1662,1139540463399272636),(1663,1139536063473492139),(1664,869298643206905886),(1665,1085496717980590253),(1669,14295900304),(1670,134702725243019),(1671,130303873360038),(1672,12987016787981905813536),(1673,8633913992245572624550),(1675,139101174456504),(1676,1139544860908757149),(1677,9335174025712857022685),(1679,9335174030111037751517),(1680,102264782405655),(1681,385054),(1682,1121523865061089449),(1683,136905372598441),(1684,9187564041576711397545),(1685,15704317982),(1686,1139547607875936425),(1687,9187573052624927580329),(1688,1139544862318485692),(1689,1121502422503882782),(1690,128104850071694),(1691,1135044011470176425),(1692,75264598474125008058917009),(1693,8634098642579275219111),(1694,6936818041062713122950),(1695,1121502422637977753),(1696,819708463931637777),(1697,132506923409578),(1698,9187582055974079889589),(1699,100059182276625),(1700,65288783476248604570755208),(1701,75263159357832243644145800),(1702,14564303000),(1703,37783211921949165929889821),(1704,8597209658031483486350),(1705,9150454358654328348824),(1706,1134986279256858705),(1707,702640713217220636),(1709,106115490046133),(1710,68915893008023661850230952),(1711,53331750010897),(1712,11744370703),(1713,7121276478999942758446),(1714,1974501),(1715,1135033558256771143),(1716,1585315452715008030),(1719,4929100957977402469016370397888576),(1720,96217670500491),(1721,62128917192734),(1722,9334921799940508549150),(1723,8707921672960638042284),(1724,1121523863249158325),(1725,79172421288017),(1726,9187523484988258820246),(1727,9298240006267967209642),(1728,564555066033151200969620537478),(1729,9150611980242568675448),(1730,1116991675178483832),(1731,1135040155125456982),(1732,129205234262191),(1734,129204361732262),(1735,990909029567119507),(1736,8412584596256037658792),(1737,846779546229465235),(1738,70729097265498520043225259),(1739,70729281732942006387622062),(1740,1085496718383669419),(1741,1139543211641372845),(1742,68725718106141),(1743,76473708765689468830515373),(1744,1067456478330634413),(1745,1000293334364073782189368819741),(1746,76171477310752275358351477),(1747,124806650757288),(1748,8412557571359201657000),(1749,68915413320611904489603206),(1750,9298249016208954138736),(1751,58337570707452373815910569),(1752,819684821075894287),(1753,9150404784419448447030),(1754,9150675031733708955702),(1755,123615100178952994481725446),(1756,1089995916675719335),(1757,102816283967627),(1758,76171514204268461733347497),(1759,56524071293057988377526302),(1760,68915671624569631903293594),(1761,564557181948496943650100715674),(1762,842270998262898835),(1763,1094477526137757831),(1764,788212957716758558),(1765,102816283967549),(1767,65288783485251954930679943),(1768,101167351849095),(1769,9298262511619103187123),(1770,824254950485901447),(1771,1040432681274720431),(1772,69823878640316744065187990),(1773,309521584070576447957808676896),(1774,1425438),(1775,1058472918575866025),(1776,15435964446),(1777,11437499272096421175318),(1778,8375664084311025746090),(1779,1121521114201645228),(1780,1139513522210095258),(1781,100065758928919),(1782,1139547611231748280),(1783,8892357580805304287377),(1784,1139516821147631786),(1786,1139544861982597307),(1787,1121529912375124149),(1788,564555065922452710034360025104),(1789,1035926881885814886),(1790,8929251051358054056050),(1791,279803768724178316658479456278),(1792,11437373169657520111647),(1793,10551803352778528759833),(1794,10588822941716789379103),(1795,8670884045985173151895),(1796,52780920479773),(1797,1139544311555645621),(1798,11806208974138932191257),(1799,1135039063398908045),(1800,1121502422369714342),(1801,786479),(1802,1425504),(1803,134702725259445),(1804,76171514199764864454820012),(1805,19647110815760756311769105),(1806,16711983320),(1807,15704113199),(1808,1916975),(1809,6936818046562217615530),(1810,1121498023584800846),(1811,1099011913835569335),(1813,1067480117562171565),(1814,96218609991815),(1815,53332085841953),(1816,12885606433),(1818,122408351372412926619615298),(1819,11677786198),(1820,1067455927769473194),(1821,123315045737123898500644930),(1822,925782),(1825,704559),(1826,1425494),(1827,6863017558368784269427),(1828,876630),(1829,11677818966),(1830,846779546430816403),(1831,74962256293718159898493070),(1832,123617129618052973334986786),(1835,6899789433930282745942),(1836,11437274089915626496022),(1839,129204361478283),(1840,127008760971407),(1841,53332085579793),(1842,20771215915288153484462596383238602758),(1843,702630267856855126),(1844,7121276477350540943446),(1846,10551893420373096783898),(1847,1917014),(1849,15705358422),(1850,16617053870286204615721217694883725318),(1851,152464613262206036424844822986513319297041),(1852,1121530463808970936),(1854,76171514199766513991082155),(1856,106113409425494),(1857,11745411087),(1858,9335137994164172857501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082678,get4 s2082678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132206c1131359 0x2a02026c8671c7a 0x3fc09c441589f6 0x136721804c8c8b) (w 0x1b7e2b684830bd9 0xd342b884e10ca1 0x23c4717804c950b 0xbdc18b404d916a)) (q (w 0xb3c5ea4b1385e2 0x31de0fd8cf697ab 0x17a267cc0f50781 0x269c1ed43e987d2) (w 0xf74012804d0686 0x183c3fe49a7809a 0x261c4484cfb8ff2 0x172c4764d059186))) (q (q (w 0x28dc4954d079272 0xca41e7497f92fe 0x34264638895146f 0x345649b85cb11d5) (w 0xf3c1548329111d 0x148c3a2870b1386 0x35946a88cac9a3b 0x91c1be83a91a3a)) (q (w 0xaf268ec28f0472 0x2e1c4c348339066 0x1bac14881f11a3a 0x2faa68ec5230e8a) (w 0x347440488b3010a 0x347629187450d72 0x300469d88a31a29 0xa441bb837d0752)))) (q (q (q (w 0x35661478239048e 0x1db41e786590c7d 0x261c4e287031ad7 0x7c41948d59055a) (w 0x172c45f4d598522 0x35646c5c8b31adb 0x38026acc28f048e 0x208419485270dc6)) (q (w 0x34746ac88c71aaa 0x91c609829103e2 0xa3c1238d07051e 0x172410589308dc7) (w 0x35660ac86e29a3b 0x17244984dcd832e 0xa441d48d8303fe 0xa3c12389390472))) (q (q (w 0x1d1c16287929be7 0x1724498820b03fe 0x54468e87469c53 0x24e46f98e2906ee) (w 0x8e46e684d109ee 0xa441478247048a 0xeb453e4d1d838e 0xa2c1bc81ff0752)) (q (w 0x304c2e782471116 0x8e46564dcd9102 0x206c1bc8d891c53 0x1904154837d0ac6) (w 0x38be19483d3079e 0x25546e68beb1012 0x1d1439f870b0d72 0x2fac2b1884a9b9b))))) (q (q (q (q (w 0x220440685ed0652 0x11a423a8a931166 0x373603c8dcd0a4e 0x149c719c47511d9) (w 0x207c5f586af0e76 0x5646e64e3f9126 0x76a6e6c0791c7e 0xf441908325053e)) (q (w 0xa8c0554e41879e 0x39041cb83930d06 0x1c0c2928e3b1c6a 0x39065f586af0e76) (w 0x251440f8e539c66 0x23644918855118a 0x373426884cf13ca 0x71c0cb8d1d00f2))) (q (q (w 0x29e614c8a789cab 0x1d045f58d5f0a4d 0x357e38187090d5e 0x22cc5f5847515d9) (w 0x21c6af8a791012 0x38fa72ecc271cb7 0x397672e881f0106 0x11e419083251901)) (q (w 0x44472089511346 0x251440f82990106 0x23644918855118a 0x134426784cb13ca) (w 0x65c72a803b1cba 0x39064b385269903 0x36a272ac08511d9 0x81c4218dc10472)))) (q (q (q (w 0x3fc18c831b04c2 0x29040c88193027e 0x8c40f882849087 0x4fc07f83790636) (w 0xf440c8819306fa 0xa1638586d30d72 0x268c01385d10815 0x18ec3078659019e)) (q (w 0x1b042b187290e3a 0x233c33d402787da 0x53c6e086a31082 0x42c025824504c2) (w 0x64c42180ff021e 0x5640af83650322 0x370412288368097 0x238c62d81fb040e))) (q (q (w 0x1abc39d852708ea 0x1b4e0ac8a410096 0x17b447088c9004d 0x11a423a847d1526) (w 0x148c293850109fa 0xa1439a87450ef2 0x9e369803b0532 0x2c64420c5d30075)) (q (w 0x9c40685cf102e 0x20dc0428dbe804f 0xa441478207048a 0x9c03c80870076) (w 0x1b4c51340279482 0x9c40488b3010a 0x210e14c8284804f 0x149c36987450076)))))) (q (q (q (q (q (w 0x207c4768475010a 0x316a013c027118a 0x370c02f46d3840e 0x26e4467c24502aa) (w 0x149a6e1c9290da6 0xa6414287451aaa 0x20846e1803b0106 0x9e5208027118e)) (q (w 0x37023b8c2450ee1 0x1d1c0fd824502aa 0x23b26e1c6d318b6 0x370c01d8e6b8ba6) (w 0x290401384d109ee 0x13de0cb81c71902 0x18fc1e786590a45 0x2554381873b0cb3))) (q (q (w 0x1962640c6b30d5e 0x27143a087030eda 0x358470046598dd2 0x185c15e4dc397d6) (w 0xdf436e8c01138e 0xab40688377000a 0xc2409f804f0042 0x4445f58b1b1c02)) (q (w 0xca464086590f1e 0x1e740cb83650f2e 0x13443cd87b30f22 0x1b4c46780129ce3) (w 0x174c3ca48cf8f4e 0x71c3cac79f119e 0x1ec473888cf9482 0x37346ac44f789ee)))) (q (q (q (w 0x39ee72e803b1ab3 0x4fc37486871635 0x32c41bb8e7f9c02 0xc7c1488df303e2) (w 0x23647294df3924a 0x2c7a729c8551246 0x394c03c80831be6 0x134426789e5103e)) (q (w 0x7c473f4b1f9cf6 0x21e46e682910dc6 0x225441084d11cba 0x1b8e18f8b1f128a) (w 0x134472d8d5910c1 0x71c37188c510fa 0x1ec2371c4f7032e 0x1b8e3718b1f9ce2))) (q (q (w 0x369c6348ce31241 0x258234ac6951802 0x8e46d2874f08ea 0x1a52558c28b1562) (w 0xdf41d68287048a 0xc3c103837706f6 0x65c0ac831f1562 0x11d42f688e88d2b)) (q (w 0x2afc293856308d2 0x1c244aa87410c82 0xec14c83d30e0e 0x71c18f81970d2a) (w 0x8e41d68e228d2b 0x74418e4ab1957a 0x36a4008800b001e 0x2ac64948ab099c7))))) (q (q (q (q (w 0x149c2b1872f1281 0x25543a08641157e 0xa641e987070e12 0x134434a8ab10076) (w 0x1a560e3831f032e 0x1cbe11c81591b81 0x3704558c2670311 0x1abc0c8813f1ab3)) (q (w 0xa6404183d30e06 0x36141d6872f0076 0x65c34a8925103e 0x35626e6c1c7063e) (w 0x37ce0ac8d59875a 0x71c6e688bb1946 0x14942688e329b9b 0x49c6e64e338a46))) (q (q (w 0x1b8c19f83490256 0x37cc0e34dcd89ee 0xcfc6e687a719c6 0x49c09586e30692) (w 0x300440e44f789ee 0x33bc3ec8c3b0732 0xca464086591b86 0x13441bc82471826)) (q (w 0x2544ee46e383ca 0x91c1478c5519e6 0x2c743ec4c3b9826 0x30ec1948c811636) (w 0x1b8e26886e3027e 0x2c6c2918165079d 0x271434387410e06 0x2a641174c3b8dd2)))) (q (q (q (w 0x380435981f112aa 0x20841948c3b1b86 0xf1437188950ffa 0x13440f281e3008a) (w 0x2c6c5c483088dc7 0x4441948c810cb2 0x13441e28c9314fa 0x224415282aa9533)) (q (w 0x30640ad8bf70dae 0x1f844ee86bd0a0a 0xccc19b8887104e 0x260c6824b898652) (w 0xdec1be82ad1802 0x64438b4c5586f2 0x196462a813f02b6 0x2540f88b891902))) (q (q (w 0xa3c1458079012e 0x9cc04f82530472 0x31561238c129713 0x37361638d0586f6) (w 0x5bc087810b17c9 0x373409f8191031e 0x1ab43c08be91122 0x148c3a2873d0d72)) (q (w 0x201428283991832 0x221c413887f0fc2 0xb742688329066e 0x3734600889097cb) (w 0x32046e187e10732 0x1f845be84d10cb2 0x2f946408b1d0fb2 0x2a662688b891532))))))) (q (q (q (q (q (q (w 0xddc1bd82650789 0x2e262f6894096fb 0x19041e985630bc6 0x1abc23489550e06) (w 0x178e0c78b050d66 0x2fac26284610a4d 0x1c24357872d0e82 0xdf468488ef0e06)) (q (w 0xab42f1813f06ee 0xca40888c3b0612 0x2a6444a87fd1042 0x341a371c4d10dc6) (w 0x1e41478a99848e 0x1d1435c8be597d6 0x251428288930a46 0xf1454c8c969a13))) (q (q (w 0x4e254cc1e503c6 0x2c43a38c6301b2 0x36146628097012a 0x24e26e6c1bd16fa) (w 0x113c27c4df38b96 0x17ac070824714b2 0xb1449f813906f6 0x23b43a38d1101e6)) (q (w 0x65c04b80950162 0x25140de87fb0a0a 0x2da449f40f383d2 0x91c49c8a9d0cc2) (w 0x149423480f3051e 0x1ac435787810e76 0x141440f819717ca 0x37344a281bd0ff6)))) (q (q (q (w 0x224c4a283991532 0x1fec40f8d090992 0x65c27b81bd0dc6 0x97422189bc81e7) (w 0x1494079813f02de 0x1a9c381873b07a2 0xc845f286b10d5e 0x215449188d9064a)) (q (w 0x25141cc85051126 0x207c68484cb099e 0x13dc0de86e30ff6 0x27146e140f3832e) (w 0x3cc56c87030d5e 0x25143fd8893103e 0x13dc0de81970dc6 0x131423288b281e7))) (q (q (w 0x1cec35c872d17d6 0x141408885230e8a 0x23143f2887d09a2 0x19fa12ec809118e) (w 0x644087810b0286 0x1ae444080910326 0xa54199874503b6 0x306458e8523052e)) (q (w 0x209c43f87e10a0a 0x53a227c4d1110e 0x34452cc67b0d46 0x1f6c0f98089153b) (w 0xc240c9818f0fce 0x320432c8b1d1c02 0x134422783290222 0x1f641948b1c889f))))) (q (q (q (q (w 0x2da6268844f100a 0x23bc617809112a1 0xab433f8b7d05ba 0x4fc0a1814103e6) (w 0x30ec2f18e010612 0x1ff441083290222 0x236c493889510b2 0x7ce1b284d116d2)) (q (w 0x2fac58d814114c5 0xc843a28c2f0d72 0x141460c8b1d0a46 0x2fac04888ec97cb) (w 0x1c5422086609a23 0x149456c8321185e 0x1e04381873b07a2 0x132c68886b10d5e))) (q (q (w 0x14141cc8be5099e 0x25143fd8893103e 0x7cc46c892310aa 0x65c12e80f30076) (w 0xa3a079c4f7037a 0x28cc3a14d11812a 0x291c02f871e9ce3 0x1c7c04a8cc49cf7)) (q (w 0x2ab65be82cd155a 0xbf42988af70e3d 0xdec1bb8247048a 0xa3a556caad057e) (w 0x3fc03c831906e6 0x39fe09f818f0322 0x2ab473f815d1b7d 0x2fa473d81fb0412)))) (q (q (q (w 0x1d1439e86b90f02 0x39c428283990a46 0x26e2556c9751482 0x29042688aad1466) (w 0x3fc5bc4aad92ea 0x2ab4519874696f3 0x1fa2556ca4112ea 0x39c6556803b0ba6)) (q (w 0x1824428891f14d1 0x2340a0848707ca 0x64c0c784c30112 0x2df41bb80ff05fa) (w 0x304438f4e7b8632 0x30460f18201078a 0x17a42a98e070635 0x9043248595146a))) (q (q (w 0x24dc6088da90b56 0xb3415f8921127a 0x92c40c49379482 0xdec73d81150e2e) (w 0x24de52089370632 0x247c46b867f185d 0x42c18c82cd10a2 0x63c044808d01fe)) (q (w 0x371c38b40898322 0x4fc044881d02ba 0x1e045f485cd126e 0x1cec39e86b90e5a) (w 0xa5c14a83330e8a 0x306458e85230536 0x290473885050732 0x2262688aad0076)))))) (q (q (q (q (q (w 0x9b4428c26906f1 0xf1421c8a4a91af 0x23ba48fc24b06f2 0x2ab401d89378ba6) (w 0x173449c40898112 0x4540e8824b1823 0x290418b831906f6 0x8342e889309833)) (q (w 0x3042703c1150636 0xafc7038747123e 0x2ab401d8a411832 0x2ab60cb81bd0112) (w 0x291c6e3815d03a1 0x17402b80ba948f 0x4543ab874708d2 0x207c0cb80ff024a))) (q (q (w 0x172449c4057827e 0x13d449885330b32 0xdcc0ae8747041a 0x291c02b83190636) (w 0x25143fd8505155a 0x29040de81970112 0x2fa42438cdc80af 0x3fc17e837d0986)) (q (w 0x231c18c8b7d06ee 0x88c2a487608177 0x18ec1ce839b0b0a 0x2fa437e863f0bee) (w 0xab416688c30c1e 0x1cec3c4882f1172 0x1cfc4aa873d0f02 0x2ea111c5050a46)))) (q (q (q (w 0x1ae4111831916f2 0x1e0439d872d0e8a 0x141426885230e7a 0x2ee46288c70fca) (w 0x65c07980571012 0x1f7a079c4f7037a 0xd945b487e11b86 0x2c743ec8c810cb2)) (q (w 0x29121cdc31f09a2 0x9a411c82410bd6 0xdf42348379073b 0x1fe467d8c0112c2) (w 0x152658e8b7d059a 0x14a411880510b0d 0x32a44bc87f50cfe 0x33ec5e781db059a))) (q (q (w 0x18fc1be8657043e 0xf3c1e98c2b0c82 0x1cfc385875512aa 0x1f9c18f87450e76) (w 0x14612987db0fde 0x1fa4045846f1cc9 0x42c02885230a4e 0x4fc0c78191021e)) (q (w 0xd2419f8ce30a92 0x1f6c3f887d90736 0x2c7464087e70fde 0x389a028c4d1063e) (w 0x183430788c309e6 0x2df439f89550c7e 0x1414111833f0a46 0xc7c02887e504ba))))) (q (q (q (q (w 0x296c5be405189a2 0xc2409f82ad0447 0xc7c0888c3b0bc6 0xe6e3fe88c709a2) (w 0x90401d85cd1275 0xf3c1be83790472 0x17aa2a4c7450e16 0x23bc239894111ae)) (q (w 0x231c2a4852708d2 0x298c53088788a93 0xe4410f807903b6 0xf3c1e981910c82) (w 0x1cfc38586b912aa 0x216449388db0e8a 0x212c0c8458784a6 0x1a042f6808b0ac6))) (q (q (w 0x11bc23987191282 0x13fc281846911de 0x42c2c385230a4e 0x152409f85e3021e) (w 0x22541a4833f19c6 0x21643fe88210736 0x236c49388c71252 0x14618f84d100a2)) (q (w 0x166c2ec85eb127d 0x1d0429284690cc2 0xe6e38287090f02 0x1fec56c85050732) (w 0x49c02888c5128a 0x13dc0de80f3063e 0x121c64440f3832e 0x1c0c306872d0c12)))) (q (q (q (w 0x30041e789c7121a 0x13de408837706fa 0x21cc2a4c08511bd 0x15245f545879022) (w 0xdf41e787030d5e 0x161c156881106ee 0x22dc44289e902b2 0x80c12587ca8a93)) (q (w 0x290418b883f1402 0xeb431483490402 0x161e1bd83770752 0x2142e9804b0075) (w 0x3564314404b91be 0x1766482812b0692 0xf44222825f108d 0x1c0c615877f0cba))) (q (q (w 0x25d41048cb2888b 0x174c2e7803b120e 0x178e2fb852911be 0x176402586b10ec6) (w 0xb3415f890d0c1e 0x243c0cb8587055a 0x6422c3c8110f46 0x5642c345d9929a)) (q (w 0x1e8c48881970a92 0x2fa22c3c1c701e6 0x135415e87190a12 0x13dc36e82dd099a) (w 0x36dc156800516fa 0x13c010813f0282 0x2fac58d8e010612 0x1c1435789c50f02)))))))) (q (q (q (q (q (q (q (w 0x27a40888ad90e06 0x20f44818365110a 0xe64408890f119a 0x133648888b70fda) (w 0x91426ac24b1491 0xdec18c811503c2 0x178a27bca4116fa 0x2eac48545e38f12)) (q (w 0x141c2cd8565088a 0x30ac32f865d066e 0x1c0c3b6877f15b2 0xb34486860f0bc6) (w 0x240c27b8445855a 0x1fb41cc88cd107a 0x1d22283c911116e 0x17dc32e863d0ef6))) (q (q (w 0x2fa43078c010a12 0x1e243c08955121a 0x1c1438382ad059a 0xcfc56c8b7d0e06) (w 0x23344818507063e 0x244445b87ed0732 0x4540ae883e8a0f 0x1114284ca410632)) (q (w 0xe64466883d1206 0xea222c9110fda 0x237c41f85d3194e 0x17e22b2c15d02b6) (w 0x24343078c01097a 0x63c2b282ad059a 0x2b6438186af0f12 0x141c09f8445063e)))) (q (q (q (w 0x1fb44088399099a 0x243c4888587037a 0x3ce0cb80f3116e 0x9f403c8d510075) (w 0x270c25ecbeb088b 0x193c32684c9031a 0x15dc4474565947e 0x194425e858794fa)) (q (w 0x148c29284c90bc2 0x1e14385874107a2 0x1594306865f0f0e 0x251c2c34565947e) (w 0x29f40c68bfd0ca2 0x53c352872a8caf 0x2bfa36ec0d3091e 0x1c340a7840b01a2))) (q (q (w 0x14ec38c89ed0d4a 0xf4438287810cba 0x8c3288985088a 0x132426783e108ca) (w 0x13c36e8c89098e 0x4441908beb1636 0x159428084fd0cae 0x28fc31c89c50e5a)) (q (w 0x1b766a087968d4b 0x2fac05084630f3d 0x161a36ec5270dba 0x12f625e87970552) (w 0xf4436e84c90ca2 0x28fc35287030e76 0x1ac43c08b628b0f 0x76a352c6af0e76))))) (q (q (q (q (w 0x97c2f58e35109a 0x1bf632e859b0a76 0x17841f28413130a 0x149c64484c508d2) (w 0x1d2608884fd0a02 0x1d561f083e5098d 0x76c422856b1099 0x1d543ac8e350b92)) (q (w 0x197429d825f0bb6 0x133c32786510c1a 0x44419087490992 0x1a9428084fd0cae) (w 0x1c0c39d83d10436 0x1acc35787810e62 0x161e31c85870d62 0x19ec0e681c90619))) (q (q (w 0x8c245814f0d46 0x32243aa84c5009e 0x195c0888beb1636 0xf4233dc9c50e5a) (w 0x19ec381873b0dba 0x122c06885f88cf7 0x14ec38986a3029e 0xf4438287810cba)) (q (w 0x2c6c3aa804f088a 0x1e2432b811117d6 0xf420a7ca3f0e5a 0x18340a78703097a) (w 0x1324267864f0ca2 0x159428084fd0cf6 0x102a0a7c587147e 0xc3438680290aa2)))) (q (q (q (w 0x1bf429e85f313da 0x11a42f0845f0826 0x14042938c89098a 0x1116088875509fa) (w 0x1a0c2c281cd0bed 0x97c2ed8e3b0eb2 0x193c306865d0a76 0x1d5422284c9099e)) (q (w 0x195c10d81110642 0x1cec28084fd07a2 0x1e0434287310e06 0x1acc35786a50ec6) (w 0x53e2c3814f0d62 0x13c0e480211539 0x2c6c70083090eaa 0x1cb432b811117d6))) (q (q (w 0xf3c38186af138a 0xa4401d414f829e 0x97e03c81f104f2 0x9e60e680d11065) (w 0xdf41d483ad029d 0x11160af836506ee 0x16c26f849709f1 0xbd416281890c9e)) (q (w 0xea424bc0f5058e 0x21447344bd83d2 0x21c01d82470f56 0x29145ab87ca8b0f) (w 0x18d42fcc5ff0bb7 0x62409680f70c9e 0x8e412082670076 0x53c0f183ad06f2)))))) (q (q (q (q (q (w 0x6f4222815f06ca 0x6f422284bd032e 0x25fa0a7c19701e6 0x19445fe8577190a) (w 0x19ee02d84f8897b 0x4b42618189090e 0x1acc39884bd0992 0xde40de819717d6)) (q (w 0x19ec0c446a38222 0x1944605812d0c02 0x21c01d8d350c9a 0x1e4c0de86a300f2) (w 0x132462b4601947e 0x2fac25e86af0cf7 0x125c30080f28d47 0x125e1be81bd01e6))) (q (q (w 0x3c432785f905ad 0x99c01d8189025a 0x7a40f182390482 0x3cc0de8445092e) (w 0x53c1be8379032e 0x17e60c684bc892f 0x90401d85cd1119 0xbd43c986018472)) (q (w 0x125c2fc818d0c9e 0x11140a7837d06f2 0x3cc51f81bd032e 0x132c23c8718829f) (w 0x38ea222c525099e 0x125e291852708fa 0x7c413d828b0075 0x1494220865a8dbb)))) (q (q (q (w 0x133c2658e3b0e32 0x1d2615183d28dfb 0x5640a74761864a 0x206c0168de0829f) (w 0x173440c477b9432 0x8e4120803b0fbf 0x20ce2e6803a905f 0x1934328802d1815)) (q (w 0x211e5108a29143e 0xbd4425ca290c99 0x56442383a906ee 0x2c6a0a7c14f01e6) (w 0x29f2423c11113ae 0x44433b46018c02 0xeb41e78a7d0e06 0xfdc03a467786fa))) (q (q (w 0x62413380590f26 0x1d6156867706f2 0x8458d804f1539 0x1cb45f58e010eaa) (w 0x1c0c08886af138a 0x19dc1e78a7d039a 0x1d41bb837d075a 0x57c0cb836502b2)) (q (w 0x5645588378839b 0x4ac0e68c93075a 0x53c18f835306b6 0xe7a0a7c1bd01e6) (w 0x15dc6bf41cd8d7e 0x99e32786510bfe 0x2ff4133857712fd 0x1b741e842678ca2))))) (q (q (q (q (w 0x1abc3428703061a 0x1714506439f8d66 0x173c29384c90ca2 0x2145f586af0e76) (w 0x3cc0cb88ef1aaa 0x225441081bd0f66 0xeb41bb43f7829e 0xd6c095807510b6)) (q (w 0x5641fb831f06a6 0x3cc0cb814f1042 0x8343e54075837a 0xc6c6e0803b0482) (w 0x45410089750016 0x8a46ac8da88257 0x1934094812d0636 0x4b61a68a3f0c9e))) (q (q (w 0x53e1008d590015 0x1661bc80590311 0xec14e80871345 0x15dc18d80ff0516) (w 0xeb41b78da90452 0x53c0ea805906fa 0x374c60580f70ca2 0x65c16682bf025a)) (q (w 0xd345208a3f037a 0x8a400781d287ef 0xeb409481150ca2 0xddc18c83170752) (w 0x28fc0ac83f706f6 0x1d4079834d1482 0x15dc145894a87ef 0xdbc64982290ae6)))) (q (q (q (w 0x53c38b8059075a 0x374c60580f70ca2 0x28fc16682bf025a 0x194202cc34d1482) (w 0xeb40948c930452 0xddc18c83170752 0xd341fb815900b2 0x268a02cc0f300ea)) (q (w 0x187c51740758106 0x320a1fbc64f0272 0x174471088e50a5e 0x176a33bcb8d0ba6) (w 0x19dc32785ff0b32 0x1afe51f82890076 0xfdc33b8c9d0075 0xdcc51f86bf006a))) (q (q (w 0x10c07182d709ea 0x19dc0f18266806b 0x28fc01a8cf30076 0x260c07182d706e6) (w 0x1fa201ac0e305ae 0xe64133c4c508be 0x2c14359839f0e62 0x13240c681111636)) (q (w 0x4fc01a82f50c9e 0x65c0ae8373055a 0xd60798059038e 0x14c45b98d391489) (w 0xea1cfca3f0c16 0x78c64e86778bb6 0x1afe0f784f51496 0x13cc0ad8a4b073e))))))) (q (q (q (q (q (q (w 0xe7e1ba83c509ea 0x8e412085b71489 0xe643f446dd947e 0x1d5c35284631173) (w 0x24a60888b1b0d46 0xe642b2c6a50ac9 0x1b7400589290fc2 0x14bc3fa46dd947e)) (q (w 0x1fa42e785cb0fe6 0x75c30f86dd0a0a 0xe7236ec60b0c12 0x24a43ab800b08d2) (w 0x19da1ceca3f0222 0x78c11c824103de 0x1f841ce87428cef 0x1fda1cec5650732))) (q (q (w 0x171460587f31cf2 0x1fa400584bd0b9e 0x19dc1ce85050e86 0x15dc1f4439d947e) (w 0x56c36e839c9253 0x4fc1cf806309e6 0x1cc42828266873b 0x2c6c58286b30d4a)) (q (w 0x99e264818d0222 0x11ac32787591685 0x133c26585c50b96 0x148c3f787e90992) (w 0x1cec1cc83970eaa 0x1abc35287810e62 0x2c6c3ab86b10d66 0xbfc322439f8222)))) (q (q (q (w 0x99c352864f031e 0x1f844ee83990086 0x38643fb4267873e 0x1fa42e785c50fe6) (w 0x7a451f82670a0a 0xd41ce815d02b6 0x71c09f80f3032e 0xdc1fb403580b2)) (q (w 0x17fc2ac85610c86 0x13245ee8a0c84cf 0x24cc133864f0c9a 0x7c4144803b03ea) (w 0x4fc1568373061a 0x14bc49d42678086 0xe762e785cb1266 0xfde11c829b0075))) (q (q (w 0x131423984051419 0xe74305446b960a 0x1acc342811104ce 0x99e477813f1636) (w 0x2c140fa84731419 0x193414484c90076 0xc3417a81f10c9e 0x4fc156837305ae)) (q (w 0x292c35f4289912a 0xe7627a8375078a 0x24cc4a08c0b1cf1 0x216c2e785c5097a) (w 0xe761ce88ef0cee 0x193c32684c908d5 0x24ec123887888d7 0x2bac25ec5cb0ba6))))) (q (q (q (q (w 0x99c144839d08d6 0x13cc0ad88ef1372 0x1acc342873102ba 0xd444a81111636) (w 0x71c09f80f3032e 0xfdc3fb403580b2 0x187c1be85b706ea 0x2b641e983cf1b4e)) (q (w 0xab4381860b0c12 0x28c458d88470d5e 0x42c0458e7484cf 0x63c0c8816f0a4a) (w 0x1c2435786a70e82 0x133c26587030e0a 0xe6458e8ad9002a 0x1f844ee88810a0a))) (q (q (w 0xa26443882710fe 0x574279815b04ce 0x19dc1ba4267827e 0x1fc43a1837d0016) (w 0x1abc3818ad9079e 0x56c14482d71636 0x99e09f826702ba 0x7d44a089a51265)) (q (w 0x8e4134803b0536 0xf4c1e7837d06ea 0xab434287031c02 0x2c6c42386b30d5e) (w 0xd6c133889510b6 0x65c01a831f06a6 0x1640e3813f01e6 0x28840168a1e806b)))) (q (q (q (w 0x28a41028522805b 0x183432f87850e82 0x1f641cc8d9d1096 0xbb44da42059042) (w 0x1a6c036800301da 0x110c38983ed0d22 0x1d040b6816f0a4a 0x1c1438482530d4e)) (q (w 0x2b6464984cf0996 0xc7c1a9835b163a 0x1f646ce8399040a 0xd440588131042) (w 0x65c09f81c7013e 0xe02c80f30236 0xe5c29d86830df9 0x1ac43c086a50cb6))) (q (q (w 0x148c264864f0c1a 0xc2201ac6af0e76 0x1acc01a8685064a 0x1b61228742806b) (w 0x90411c88330fe9 0x121c26486ca82df 0x8163108be70c9e 0x26d419283210cf9)) (q (w 0x132433a864f0c1a 0x331401d8be5011a 0x1a945f5807904a6 0x97c59142678732) (w 0x132429189c30e8a 0xa2615682f50c9e 0x9143c98e2d0e85 0x1e4048803b198a)))))) (q (q (q (q (q (w 0xe4c1bc803517d6 0xab40888a3f06fa 0xea176c7db0fce 0x1e40488397998a) (w 0x1a942b28beb073b 0x99a176c7e905da 0x244464883511c2 0x2fac03c8cc50076)) (q (w 0x504352856504cf 0xe7c17683990286 0x8145be82d185a2 0x23c52c42058222) (w 0xc8401a42ed8116 0x30c176819315ae 0xd945be82d7055a 0xfde3ed87e70222))) (q (q (w 0x34c39d872d1911 0x2fac26482ed0a46 0xab417a80350c9e 0x2d1201ac2dd0222) (w 0x2fac23184650992 0xdf417e86a50c9e 0x1fa41fb803506ee 0x4441b287e70fb6)) (q (w 0x1a941334035873e 0x17cc68a42678732 0xc34261865f048e 0x1bac39687810076) (w 0x1cec39e827d04be 0x132429189c30e8a 0xdec1bb82fd0c9e 0x2fac13385650512)))) (q (q (q (w 0xe640a181410d4a 0xd6088839f006a 0x91c1bc8c6106f5 0x816102803484bf) (w 0x17143f98d390fed 0x118c29342678b9e 0x99e51f82668513 0x1fd465985891349)) (q (w 0x172c0f887f30fee 0x1a1418685cf0b8a 0x2faa1cfc7e90d66 0x13e41cf8b1b05da) (w 0xab400480c301ce 0x4441b28b7d05ae 0xe7e3f487db0fce 0x1fd401d89811cf1))) (q (q (w 0x172c2e987f30fee 0xe7c1fbc5cf0b8a 0x81428287e904ce 0x1640e38003032e) (w 0x2c84447420581e6 0x22042e785c51116 0x1f841cc850504cf 0x3cc0cb8205073f)) (q (w 0x5bc1bc420580b2 0xf3c3f8837d0f26 0xc244e2870315b2 0x99a0b7c2ad0222) (w 0x5bc1cf42678732 0xc7c1a9835b16fa 0x1640798197040a 0x34d43a742058006))))) (q (q (q (q (w 0x2c844744443998a 0x11ae2e885c711ca 0xe644fa8b21143d 0x11aa29dc1970fb2) (w 0x15ac495446b8ba6 0xde43268247126a 0x3ca2b2c2f105ea 0x190e10280590a76)) (q (w 0x26d43068a290c95 0x19160cb87d90732 0x190c33bc5050fb1 0x2692102c059040a) (w 0x25041e2864384da 0x173c2e283791266 0x159443c4691897a 0x17142e585d306f6))) (q (q (w 0x23bc34884bd0b9e 0x21cc1ce88ee8acb 0x216c15688210d7f 0xc7c1a9835b16fa) (w 0x2faa2b2c1970aca 0x11bc56f46cb958e 0x225236ec3ff099e 0xc10285658aca)) (q (w 0x2102001c0f300b2 0x29043f4874312ea 0xa3c235803a840b 0x3fc03c831906e6) (w 0xd34352818f0322 0x8141cc8505027e 0x2102102c34d02ba 0x814406815d1b7e)))) (q (q (q (w 0x1b2102c34d032e 0x373a036ca4112ea 0x374c25c81d50086 0x1bf61a68a410c9e) (w 0xc6417e81290c9d 0x1c161a68b7d06ee 0xde43f4806d1081 0x1fd2036c37d0732)) (q (w 0x1fa43a185cb123e 0x4a4633871a8e27 0x28cc41b86fd0b9e 0x65c235803b12ea) (w 0xea3acc34d1482 0x29042e9871312ea 0x71c3ac85050fd2 0x1c1415f834d00da))) (q (q (w 0x16dc2de406d840a 0x302c18d864d041a 0x80400584e109be 0x5744dc86fd022a) (w 0x290451f82cd057e 0x5744dc4205869a 0xd345208319022a 0x1b40e3820500da)) (q (w 0xafc34888ee840b 0x1b410287050d23 0xe07980590006 0x214292896517d5) (w 0x3314430405988ea 0x21cc65180790106 0x21f418f835306b6 0x149c2b58b24840b))))))))) (q (q (q (q (q (q (q (q (w 0x171439d88bd1182 0x2145f586af0b9e 0xab410288b308ea 0x20243cd887d02b2) (w 0x289c12388be840b 0x8141bd88b30b96 0x8160cb81bd02b2 0x91c6628c6106f1)) (q (w 0x22cc2e58a27117e 0x1c4e10281c68dfb 0x20c45138097051d 0x1d661b980e302ba) (w 0x22f446080b315b9 0x22cc2e785c50dfa 0x23023acc7590dfb 0x11a445e884b95ba))) (q (q (w 0x21e63ab85cf0b8a 0x4fc1bd82471ad9 0x1d644598a2710f2 0x231c3f28505032e) (w 0x23023acc8090222 0xe7465148798aee 0x8143ac8712873b 0x81600180f310fa)) (q (w 0x5546868d591945 0x194432788310452 0xc5c0948121022a 0xd3452088bb0632) (w 0x37042e088788243 0x20c42088065117e 0x3dc32884f9029e 0x4b46e98c0b151a)))) (q (q (q (w 0xd3452088bb02b2 0x71c09082cd057e 0x486001820501e6 0x29044188975144d) (w 0x57437e412d869a 0x1a92096c1bd025a 0x20c40c780631b96 0x1c1407f8115027e)) (q (w 0x29040cb812d0632 0x1f942828809069a 0x484096c8c7037a 0xe0798003040a) (w 0xa4a090c68509b1 0x7c4328855f142e 0x2424186856b048e 0x1a1401d89071216))) (q (q (w 0x174c2e785c50b96 0x2fac56b86b3063e 0x65c15688df010a 0x221440881110f46) (w 0x1d614c8074829f 0x242c483856b1959 0x91c48485c10b92 0xdf41d680750076)) (q (w 0x53c0ac837b06ee 0x65c40881c70222 0x1e8c44288b701e6 0x2cc147414f8006) (w 0x24242b582470bda 0x17142e589071216 0x384c01d88df0b9e 0xc079814f040b))))) (q (q (q (q (w 0x13660fd8c5a829f 0x20fc50081551b82 0x2414709803b12ea 0x3cc1a68a410006) (w 0x20fa37ec1c7029e 0x384c01d89751466 0x1bf443cc34d1482 0xe0a780f30006)) (q (w 0x15ac357867b1759 0x2394474850517d6 0x17442e387e91102 0xec04389370ba6) (w 0x48609086b281e7 0xa3c0a7c07917d5 0xf5c1be836f0d4a 0x377c3c9467b832e))) (q (q (w 0x172c1fb87f30fea 0x27e451f87e90b9e 0x195c17a864e8dfb 0x27e4282867b031a) (w 0x195e0df83590dfa 0x24cc6288d9107ad 0x195c47784bd0b9e 0x65c0798359147e)) (q (w 0xa2a32bc1c3037e 0x200c1eb467b86de 0x195e1ac8657123f 0x1e7c39d85051c65) (w 0x174c35787e911de 0x21c613893797d6 0x261626887b092f3 0x23a250bce330a46)))) (q (q (q (w 0xc32518c5cb0b82 0x1ae43758beb1ac2 0x291e08881970e8a 0x298e3fd8d5717f1) (w 0x14144a28d5517f1 0x314a531ca1714c6 0x91c44583791bbe 0x2c2460985cf027e)) (q (w 0x291c35c87971102 0x25e401d8a630e8a 0xab40e181bf032e 0xa9440e46578cae) (w 0x326a152c81b0ef6 0x37741eb80c506aa 0x1a9232bc6571006 0x34dc5184a4796a6))) (q (q (w 0xddc12385871b22 0x2fac58d813f06f6 0x18e463c81c3032e 0x35542924a9d86b2) (w 0x291e3578a470e76 0x1714445856b111d 0x6344408bad0b9e 0x70c0cb8a47153a)) (q (w 0x377c55e4a4786b2 0xfdc2e787f50fe6 0x18e463c87e90b96 0xdd46ef8d9087ef) (w 0x173c25e893b1266 0xfdc28288ef0b96 0x6fc0cb80f3148e 0x27e431c8c790386)))))) (q (q (q (q (q (w 0x122079c65706b2 0x3cc48f40498866 0x25e401d40f386b2 0x28c42218cac87ef) (w 0x91c2c383a10b96 0x4fc1bd8377198a 0x65c5f58b1b00f2 0x1d7c09f8d048867)) (q (w 0x10cc4f287971102 0xfdc53187450d72 0x1c8c65643f7832e 0x2554691897d07ae) (w 0x148c152873f105e 0x207c33b837509a2 0x3cc1fb88211006 0x6fc0cb83650cae))) (q (q (w 0x11cc3d640f38386 0x36a2152ca930f3e 0x2eb4121c2430aee 0x10ce686800e87ef) (w 0x148c15284c907ed 0x8a418d43f78a4a 0x18345ac864d0252 0x36a4593837d0cbe)) (q (w 0x1e041a28a3f13f2 0x70c0cb83f70e7a 0x21021fbc345147e 0xfdc28287e90dfa) (w 0xea1fbc345037e 0x174c25e89331382 0xfde1fb88ef0b9e 0x2d64114843303a1)))) (q (q (q (w 0x27e40948115175a 0x29041fb8319062e 0xc0798345147e 0x27e451c8abc87ef) (w 0x10ce03c80830076 0x174c221c5d111c9 0x37640fd803b097b 0x3fc18d89f91b52)) (q (w 0x10ce15f84330326 0x238c59c85cf1229 0x161e29f83f30a82 0x1ea401d85290835) (w 0x173c2e985f70c76 0x1e7c3d78ccf09a2 0x25542c384330f62 0x1cec39f86b90f12))) (q (q (w 0xb341568a630e8a 0xdec12281d08837 0x63c043813f0076 0x298c3a286b90326) (w 0x10ce18c80ff062e 0xfdc20d8319022a 0x29040e181bf032e 0x247c00180f3068a)) (q (w 0xfde00180f3068a 0x237a32bc67b07ad 0x195c01d467b8b9e 0x1a1418681f10ba6) (w 0x237c0428beb0d66 0x204444281110f46 0x21c1cb4657855a 0x21cc314813f00f2))))) (q (q (q (q (w 0xc7c1aa834f108e 0x221440882ad0cae 0x24241238c9e872f 0x237c2e985cb0076) (w 0x15642b986288caf 0x195a37ec52f189e 0xc0e183f7072e 0x9045244723832e)) (q (w 0x18a44bcc2390f5f 0x27e46d78abc9473 0xafc48285d30076 0xdea523c34511be) (w 0x18a40fd850909aa 0x45441f89ff0742 0xc5c4fc8a410632 0xfdc3918a47068a))) (q (q (w 0x17fc73c40038006 0x7bc2ed8a450f96 0x8e4120803b0bb6 0x1a8c2fc43f783c6) (w 0x2962284c08309ab 0xc343aa80d30392 0x6340888b1b1912 0x1cb43a286eb0d72)) (q (w 0x194426485230e76 0x1e403f807b1a6a 0x17e62b9855e8bb7 0x142401d85db09a9) (w 0xab41b282c70f26 0x63226ac3f7147e 0xbd432784c90d96 0x28fc04185090f26)))) (q (q (q (w 0x7242a884aa8a13 0x131403f807b01a6 0x2c6c1868c890eaa 0x1bac396876117d6) (w 0x1d1439d870b0d72 0x13240c685230222 0x193c25a8b9a8957 0xab426a85090956)) (q (w 0xfde0af84fb07ee 0xec12385cb0f55 0x1c4c1fb879f0ba6 0x5ec0ba8379032e) (w 0x23121fbc003038e 0x134426789e51ca6 0x8e401d80831cba 0x347467a8ae889ab))) (q (q (w 0xec25582451306 0xde40bc82ad09f6 0x71c001817b02ea 0x2db20bcc3f7032e) (w 0x24e4186852f0ade 0x24946c18931127e 0x17442e385cd0d0a 0x2fac43986b30652)) (q (w 0x135415681790106 0x5ec0ba837907ee 0xb1c0cb81c70006 0x65c02c88b30222) (w 0xea0bcc00309f6 0x5e44f28e5d18aa 0x5ec0ba8379032e 0x5e61fb8003038e))))))) (q (q (q (q (q (q (w 0x394a255c0791a39 0x21cc1948e3f099e 0x1112255c1970956 0x248c42a8e3f10ae) (w 0xca4192873b11b2 0x1d45f588730d5e 0x22cc255803b0106 0x13ec0cb811100b2)) (q (w 0x161444640598006 0x1e0412385f70cb6 0x1cec39e803b0f12 0x27946da85231cba) (w 0x65c0bc80591122 0x5d41bc82ad09f6 0xfdc00181c702f6 0x1344194896a80b3))) (q (q (w 0x231c44a89450222 0xab41fb805902f3 0x2c7c0cb800309f6 0xb1c168405987ee) (w 0x6f40cb8759006a 0xb461cf887c806b 0x13ec0de8197006a 0x1594001805909d6)) (q (w 0xc02c81bd09d6 0xe7e1238df2806b 0x13246e682f106f2 0x1fec4768a991a12) (w 0x6f412e84eb0dc6 0x65c001803500b2 0xec5b48e6a87ef 0x6f412e836507ee)))) (q (q (q (w 0xab401a817900b2 0xd60cb800309f6 0xd9422786e30075 0x269440b405984ba) (w 0x206450c84510b92 0xd944178d2312fa 0x71c0bd817506f2 0x5e40de853a82f3)) (q (w 0x2024410800309f6 0xea1fbc03502f3 0x5d43c78e5b1c5e 0x1f643858955037a) (w 0x148c58e87450e7e 0xfdc40f84d10652 0xd44108809100a 0xd600184fb032e))) (q (q (w 0xfde0bd817506ed 0x1ae45f580791589 0x13ec0cb85230e8a 0x146c2b2819705a2) (w 0x193c26484af025e 0x7a41bb8abb038e 0xd41fb84eb16fa 0xe7c01d412f8006)) (q (w 0x16602c88ed0ba6 0x251437181f30075 0x65c097825d00b2 0xfdc275837b038e) (w 0x26d202cc003006a 0x14ec40f8a6d0652 0x20744108809100a 0xdf455d860900b2))))) (q (q (q (q (w 0x13ac5be837703d2 0x65c01a83f709ce 0xa7201ac00309f6 0x1e4c11c82690bd6) (w 0xf4c23480a10f4e 0x27143a087030a4a 0x44443983090dd2 0x5d41bc8601055a)) (q (w 0x65c0e3871302f6 0xd4c18f800309f6 0x22ca02cc03506b6 0xab40b78873073a) (w 0x21f413387e0825f 0x1afc42d412f825e 0x6f4275812f112a 0x13ec0cb82ad00b2))) (q (q (w 0xd6c1a9831f0006 0x13ac5be4059806a 0xc1a9805907ee 0x20c4c24059806a) (w 0xa443a0803b0a46 0x21cc18480790dd2 0x307c1e9412f8222 0x1d1401d870b19d2)) (q (w 0x1e5c4f285231cba 0x65c0de812f10fa 0x295418f800309f6 0xd7c1158cb1055a) (w 0x4be01a805905de 0x21cc0488a990075 0x4bc028889311da 0x65c15682ef06be)))) (q (q (q (w 0x16401a8127063e 0xfdc275822280b3 0x1c2c4aa8e2e825f 0x148c01d87450e7e) (w 0xd6c40f84d11cb6 0xde43c7882f1926 0x65c0bd81bd02ea 0x207a0b7c80909f6)) (q (w 0x1f6458e84d10c8a 0x2084404880502de 0x4c409782ef00b2 0x13ec0cb8035063e) (w 0x12d46e940358006 0x20c42188be80b3 0x148c3a287950b9a 0x36a411c82410076))) (q (q (w 0x1324094831b0452 0xd3463c864f0c9a 0xb2c27d81970c72 0xde40de803500b2) (w 0x4c6001817502f6 0x4c3a384d1004d 0x285a0b7c9750ee2 0x20c14c82850e8a)) (q (w 0x233a0f9c4d10f62 0x6f401a8197004e 0x13440f988c48447 0x5bc01d84fb0446) (w 0xc01a817b037a 0x304401d416f832e 0x24946c2872f0482 0x333c4b841f3857e)))))) (q (q (q (q (q (w 0x7cc26886950a46 0x6f415f84fb032e 0xc0ba817b06f2 0x5bc1a48127063e) (w 0xd41658131059a 0xec2e688be83e7 0x7cc6518ca50482 0x5d40bd8379057e)) (q (w 0x4c40b783490006 0x4b2098c0350596 0x1a440e3803500da 0xc098803509d6) (w 0x2ee02b80ba825b 0x4c40e38035032e 0xe6c56c416f825a 0x23144a287fb0732))) (q (q (w 0x5bc18f812700a2 0xc09884fb032e 0x1c1405d4127825a 0xfdc09781c709d6) (w 0xd40018197024e 0x1f62093c1790177 0x18fc1cc831f0446 0x1cfc3c0895517d2)) (q (w 0x29b426885230e7a 0xb3440e8127103e 0x208401a84fb032e 0x49e00180bb1012) (w 0x4bc0e3806d00ad 0x2084404812707ee 0xd600180350176 0x90c18d8dd90b79)))) (q (q (q (w 0x193451f812909c2 0x247a02bc3450c9e 0x65c02c80570836 0xc0df89f90386) (w 0x15e01a80f3068a 0x10cc35b86670c9d 0xddc09481151006 0x27e402b8319062e)) (q (w 0x3cc1a284eb1482 0x65c01a81bf0386 0x12bc5cd40358006 0x242c37e87bb1cf2) (w 0x7d452485c7120e 0x1acc342830d03e2 0x2414434808317d6 0x237a02bc111055a))) (q (q (w 0x91c036c9090b96 0xde43d1897900ae 0x65c0bd81bd02ea 0x15e00180351022) (w 0x20e01a8205038d 0xde452d835b1471 0x20c0bd817500ae 0x280202bc003006a)) (q (w 0xc6c1bc803b040e 0x4a40bd81751c26 0xd3443c864f038e 0x15c44282cb00b2) (w 0x1e8a02bc003006a 0x65c2668549037a 0x208c4844059806a 0x17dc0958585107e))))) (q (q (q (q (w 0x1dfc358865b0ec6 0x204448285e30096 0x12e3d1890f0c1e 0xd24314872f0f5d) (w 0x6f40ba83790096 0x241427d819702f6 0x12c27585068097 0xb3416582bf121a)) (q (w 0xab402b890f00b2 0xc01a8911032e 0x13dc10284cc8097 0xfdc09781c709d6) (w 0xc01a81970096 0x195c52383968007 0x65c01a80030386 0x12bc21784e48007))) (q (q (w 0x252a01ac64f0c9a 0x23a2025c5770ae6 0x1662e980578b8e 0x239c041c5c51269) (w 0x3ce02c803a8177 0x49e3de88730f6d 0x4b65388c1b0f79 0x4be5388a9f0f81)) (q (w 0x4c66f581070f6d 0x1f140b7c5cb0f9d 0x7ce120864882f3 0x374a102ce210075) (w 0x15ac73c86510962 0x1d3c1208dc08447 0x16447282230696 0x56415f8e210ba2)))) (q (q (q (w 0x97604881928487 0x3c20e4267820a 0x18ac1a9864e853b 0xa1418f8a4e85a3) (w 0x24e2142c2990e16 0x20621cbc93f0b4e 0x171c2e6881b0b4e 0xd2419f8ce28737)) (q (w 0xe7e1d78da0873b 0x257a1cec39d0631 0x19b4338860d09f6 0x1645c788e487ef) (w 0x174c20dce210ba2 0x10ce4e88bea883b 0xdda222cd9506e9 0x37f2227c67109d6))) (q (q (w 0xa742c944519242 0x107400144ab9b4e 0xebc42844cd8076 0x171c2d388e889ab) (w 0x366a27bc5d31c42 0xca43cb4507875e 0x163412745098f62 0x14dc26a84f900ca)) (q (w 0x56433783770ce2 0x14de61b85150762 0x1d3a29dc4f70075 0xfdc1d783ab0c26) (w 0x23b4472832909a2 0x174c71085d11102 0xec29d8059032e 0xe7c12743f7944e)))))))) (q (q (q (q (w 0x113c1ba89ff0b4e 0x242c38183cf06fa 0x2fac156829b0d5e 0x2440888ad712a2) (w 0x22dc46f888513d2 0x65c26683f71022 0x2a92127c03b0006 0x13e4032c0650b1a)) (q (w 0x19bc10c8671151a 0x30dc28a83b102b2 0xe7e21c85948537 0x3c1fbc1d1062d) (w 0x1354650444f8016 0x27c41bb8793059a 0x19c229dc3af09ab 0x32822a4c4eb09ee))) (q (q (w 0xddc16682bf09ee 0x23922b2c03b0a92 0x174402c874f0c26 0xeac2c2c5d31c42) (w 0xec2b283af0b7b 0x93e12784cd0006 0x14ea266c54909a9 0x12e451744d583c6)) (q (w 0xec1278e428a77 0x15261d48b98849f 0x176e28184ff0e31 0x1d21cecda90739) (w 0x16c22f1c3850222 0x206c40b8825173e 0x18062e385d10736 0x1c0c1b5827707a1)))) (q (q (w 0x191635886af0df2 0x226c3cf85e311dd 0x348c02685d31102 0xdf403a45e3832e) (w 0x22043cf86710222 0x71c28a85d309ee 0x195e2f1804d032e 0x93c01d85e30c02)) (w 0xbc7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1135009921240342615),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,20771215915279992755492794126762762269),(18,12483739734),(19,188591442671487147958897045299344754879494768822583313),(22,1990686),(26,1121530462466408600),(28,8892398125847945208020),(29,1425454),(36,1049431081818857606),(37,136904835449001),(38,12886425686),(40,2810231487028109254308088269959878723219677216),(43,16106766383),(44,1966127),(45,111611974123661),(47,11745411211),(50,15906463915),(54,1917024),(58,19647258389713345988182033),(65,131957099675727),(67,9664061455),(68,188591442671487147958897042823464713310313705302925344),(73,1582191371073917348503010435743750),(77,11678122127),(78,1099011912359174291),(85,214768032062890090241803503869556212477074084810858510),(91,6383294111765278867592),(93,16108044394),(98,12953493683),(103,103375628089503363965288518),(106,788212957716758614),(117,136125575894832257351907518491613175422997),(121,1966254),(144,1292624905967648790),(147,450656116691009473866453155854),(149,4624852434824613610220960223535239),(150,1116992773347090489),(151,1116998270905163831),(152,819738700904062999),(167,10552181672741024563231),(183,128653061644312),(188,15704719384),(190,121508719665298),(197,307039356319737415769300418588),(198,14564114486),(202,1418650926796947470),(208,79167052046361),(221,9664208929),(230,2515266397298923014271456770277404),(231,194620672491619),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,16242262243),(249,1085496717980688557),(252,10847144907794660253702),(256,100616656593031),(258,1917102),(263,8523413684433464967302),(264,8486331036855090659496),(265,1035927981128999046),(268,1139547611231649980),(272,1053941280395296874),(273,623997044324473747073897259187),(282,9150422825756194070571),(283,10994736874783114616842),(289,5111783783175456690786186054713391),(294,837765199746654346),(295,864793944470593689),(296,1053944578930204810),(302,10551893420373096783894),(303,623992811276126011666770133146),(304,824254950418882710),(307,86441406191725022686732313),(316,282270278373146871828672757766),(322,8782746403266620561577615816794126),(324,12986944725439192760335),(333,1139547607473037458),(334,1026919682631098536),(336,123616834470152191827386402),(338,131951059804241),(348,1139544862318100653),(349,36272091640008663909163026),(350,11289920815357093109778),(360,1139547609419391129),(361,950361788171845811),(362,1089973376620331187),(363,1089971177462849682),(364,1089973376486105234),(365,11843327642267988451354),(367,52174511276858908223245567086349860904),(372,14020088496554242416693),(374,1602473784304346536324238242103311),(386,11806479192865622130720),(408,11806208973589042167833),(447,9187523509178923942041),(459,9335169524304802873450),(461,139104126099486),(462,68915671624570731414888598),(463,129758144053387),(485,1589806406616678432),(495,132506923581645),(500,76171514199765414210633900),(502,14794739153262386675778),(503,623996742093045890855977975976),(507,6789226075723257692294),(508,16711983256),(517,12027736546106405347334),(518,6752197464743073595478),(520,1058466872805515403),(522,1139544862318485597),(525,139104931659823),(526,16980582447),(527,931039717331005828323848421448),(530,9150404799260976144438),(531,1058449279075868826),(533,76171514204266814009647305),(537,12654858277971051143182),(538,8966176092744169758924),(545,15435677743),(546,8633923006042299809964),(549,114912589840528),(551,564556275254154755074738684050),(552,1089970077414260850),(553,132506990649549),(565,616531922075065051264999350304),(575,1085492869354692816),(582,120960373571611),(583,1522279351851835410),(587,8276094665860160089353457924046865),(592,9335137971074227364009),(595,13651694059682269716535),(597,8707921674059747000488),(598,136902150979737),(606,1884207),(607,1139544860908757171),(614,626472620216036571570293243951),(618,76473708517959602951004314),(620,101167352111273),(630,9335174031210683621558),(635,16980484143),(643,1139543211641364653),(644,9150404794861318774800),(645,106115221397649),(651,1139536064882999453),(655,8744815161660094955674),(662,7121294494496553648182),(664,15705358563),(665,16242229475),(666,136355079839911),(667,1139547057717362845),(669,134702188167317),(676,1103484725190959258),(678,1896143544348737592),(682,9334921798841869369497),(690,9335169497371264868526),(691,100067235717174),(692,13282160193960348811304),(702,1080992019110232232),(703,56630687883294),(704,9150666051479267508390),(706,139100301918255),(707,229),(715,9187577560622870315190),(719,2535581007851665260734022372622370),(720,106115422855328),(722,127008761258150),(728,1139547611097038878),(731,9187564041576107057297),(733,1080994218401956012),(734,1139514622124326959),(735,1135039063399170220),(747,93696068076206599713513494),(748,1445673074652561422),(749,123314123386407213708361757),(751,626472924403067052013064569032),(753,616552174718859436786543886401),(754,12654903332112488210463),(755,76473745654662473696542925),(759,139104932995265),(762,26599578080260235488075790),(764,1121523314097201318),(777,1139543212648358057),(778,76473524199153047258488986),(780,13724918087124272185396),(781,8276139231400080858977336694308914),(788,98967590600800),(791,9335156008563756302517),(792,9150688575525389566132),(793,1117027414004367540),(794,1135041812513849524),(795,1135043461982617780),(801,1121528813870096557),(802,86742825904327641916506138),(804,1085496717980573866),(811,475425196851538107357370638367),(812,770036487831918451533405421600),(825,117570471193471488694116358),(826,14351864145614343323654),(827,702630267856855070),(828,14499438098204019736582),(829,843872),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,3514655),(836,3547451),(837,1139543212178514093),(839,3285257),(841,1134992876326101023),(843,3547409),(846,3350805),(847,3514649),(848,3547417),(850,710652844971044110869247524896),(851,3416349),(853,117570471175457090184601610),(854,3547421),(855,3383583),(858,76171477315255875388407976),(859,9187573042176412975271),(860,3547423),(861,14499591230488700059682),(862,14647165183078376472610),(864,14499591248083033849922),(865,3187043),(866,1139547611231617208),(867,73751411801025943633633433),(868,14462706746241732370438),(870,10884029409635961733186),(871,2150183021712667094620374800023562),(872,3350827),(873,101167352111239),(877,3186995),(878,3579060206902842753046),(879,132506654941329),(880,1121502422705283232),(883,1292586425543950368),(885,3547447),(887,11548112178695171801122),(890,3350841),(891,3383611),(892,3416379),(895,128657156300938),(896,80273610948675),(901,3547457),(902,3187015),(903,2028448957264014187361744988487686),(904,76473524293741835720483018),(906,14942313105852063088706),(907,80273610948638),(908,15052993570294320398402),(909,1035908187906162790),(911,1089951383434608754),(912,12953550881),(914,2744607),(915,3187027),(918,3383639),(920,3449175),(921,3514711),(923,8929066404872709161106),(924,1080944184179867760),(928,3514721),(929,702641815480746012),(931,1116972981198831736),(932,11806208971938969419793),(933,139104396075216),(935,98967590600782),(938,188022327369750),(939,29319845686869884500394006),(941,132506990485703),(942,26296350451642499535708185),(943,3579064710499651502097),(945,3416435),(948,139104060121269),(949,3579060201952221806617),(951,1139543212648243401),(952,846779546028187787),(953,16644243545),(954,106115489833105),(957,16309420062),(958,139104395567134),(960,3416445),(961,623996742093032377856596467912),(964,3383667),(969,1026919683100868776),(988,810742502202212376),(997,15705358383),(1006,11806208973589243494429),(1007,15703859230),(1024,1053937981860438171),(1025,106115557187614),(1041,1058449279075721355),(1042,1121528814205984976),(1044,7121285487298574753916),(1046,837768498281513018),(1048,864771402066083904),(1049,1425515),(1051,80273610948686),(1053,98967590600790),(1055,80273610948704),(1056,1425487),(1059,26296202859679909463449626),(1061,9187518994583374397504),(1063,133605831123122),(1065,8296213655892576140887563882840074),(1069,1135006073687965820),(1071,125359158403281),(1077,63475173277808086433841299),(1079,83569393999950),(1080,1139544861915447469),(1081,26296202859679909463449614),(1083,1058448728380383386),(1105,9298276039463032750258),(1116,702630266581557309),(1131,130304678666394),(1172,76171514199763212234490025),(1179,343045835088587757783777504812436321198094),(1187,1884273),(1188,1085492868750647441),(1189,16108011694),(1190,2629919),(1191,1445673074652561430),(1192,19647110820264355939139598),(1193,102816283074587),(1194,3449209),(1195,36573843362462369485094960),(1196,1445722008624889912),(1197,9187577559523157401826),(1198,1094503917638443206),(1199,36574286124867380446691360),(1200,36574286124865180886564896),(1201,12986944725439260139551),(1202,2892063),(1203,1589788262728384526),(1204,3088695),(1206,100617260548153),(1207,106115154387104),(1209,1058448728514674830),(1210,828762948495417479),(1211,1058452027854921882),(1213,8855139778499468304443),(1214,1058439924568932382),(1215,16108044518),(1216,1103511113872875695),(1217,1094477525801844870),(1219,11437526296992653131814),(1220,1085497268072161446),(1221,1135043461982617785),(1222,129758144094347),(1223,1085496714558021771),(1224,10551974489564368805902),(1225,837771247731761298),(1226,139104596893867),(1227,19647258443765338347929626),(1228,309514328670813196232205615135),(1229,1139543212648366161),(1230,1044962122311065775),(1231,9187564043226314105007),(1232,1445673074652528654),(1233,19647258394216945615552526),(1234,136905372827879),(1235,102265320087638),(1236,3121505),(1237,1121530463808848073),(1238,80273610948694),(1239,37783212025555599678210098),(1240,2892097),(1241,1445708812874547232),(1243,2580767),(1244,1134987379708313724),(1245,36574286156395326617550880),(1246,2028448957264014187371642338213922),(1247,139101174341792),(1248,127005875364010),(1249,29319845722916825407553568),(1250,3383607),(1251,36574286084320138514333728),(1252,2629943),(1253,2810167),(1254,1292563883072208918),(1255,16980418780),(1256,2810143),(1257,26599578080260235488083990),(1258,132506654998729),(1259,1292563883072307222),(1260,1292563332980850710),(1261,100065961238662),(1262,819735405792378934),(1263,1116998272918667321),(1264,1040432131183337622),(1265,139103523545288),(1266,136351656386614),(1267,1044962122311000233),(1268,1116998272918749241),(1269,139104127639582),(1270,14315123807345938333762),(1271,9187573055923462799573),(1272,16980418748),(1273,106114483224733),(1274,1966110),(1275,16107700288),(1276,106115422945453),(1277,133606032556210),(1278,1139516821147631770),(1279,103366643826827),(1281,129205167055014),(1282,1062978718233223343),(1283,4464580488031405129753),(1284,1139547611231699122),(1285,1094504467595583658),(1286,9298280537558256320614),(1287,1139547611231748312),(1288,1121524407836917846),(1289,1085494517078286505),(1290,12618009843415447429145),(1292,16108044318),(1293,1044962120432017583),(1294,1094503917570801798),(1295,1884190),(1296,1916958),(1297,1134992872366907451),(1298,9298212941231439749181),(1299,12886327360),(1300,16712015902),(1301,783706608773414958),(1302,1884246),(1303,116560246309013),(1304,1966187),(1305,102816082436235),(1306,9150670557827942875304),(1307,11806461178467179749408),(1309,1035930179346415643),(1310,869297544702107818),(1311,16711983288),(1312,842274297670213779),(1313,16175014089),(1314,16108044462),(1316,15704899680),(1317,129206173802669),(1318,1116994424628682904),(1320,842261651407437968),(1321,770203506942501000),(1322,1116998273120780461),(1323,9298010295746184970396),(1324,163425615864559321056148537350),(1325,102816753819802),(1326,37783396497499936803749944),(1327,3121463),(1328,102816082665614),(1329,871585959133831136440144814112),(1330,19647258443769736931311642),(1331,9298280542513307254996),(1332,2028404384168011861222355525255174),(1333,100065759379479),(1334,1135043453391888414),(1335,102816283836477),(1337,6272586602632224104499),(1338,132506990510224),(1339,129207784038539),(1340,96718529974000387191210001),(1341,1139543212648317098),(1342,819754099772031030),(1343,129205167054990),(1344,1139544862318485724),(1345,864757652734271518),(1346,1121523314298642585),(1347,1062978718233125037),(1348,103915594293390),(1349,11585073225236054728730),(1350,134706416476306),(1351,106115490046121),(1352,1085497268072218825),(1353,131947905556497),(1354,9335137998015349522633),(1355,1134973634403524686),(1357,1139544860908855483),(1360,7084252354570109820987),(1361,1026942225639637192),(1363,1116998273120706712),(1364,100059182276633),(1365,13872496542762007986201),(1367,12953493664),(1369,1094477526070542490),(1370,869297544030929050),(1371,139104060407869),(1372,9335137998015148269772),(1374,1026919682832433320),(1375,12987016787981636993041),(1376,36573843362462369216593952),(1377,136905573990569),(1380,10551929440923711389721),(1381,1094498968359362743),(1382,828762948898046099),(1383,309504657042854804172140847118),(1384,127007620407462),(1385,1292566082363932698),(1386,564555065922452715531917860897),(1387,16926990841650492131688462),(1388,11806479192865420607517),(1389,134156727500883),(1390,136905372786896),(1391,29319698144468883111936022),(1392,869298094524833945),(1393,16174940265),(1394,13873037025297109286968),(1395,113647919311233919278915609),(1397,134702725243050),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,75264635322574957228515506),(1401,10551803340134145040406),(1402,100615380738099),(1403,1099011914909311159),(1404,125359158263965),(1405,129207784259723),(1406,1589839395724034140),(1408,16926990841650492131721238),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,26599578080272879938953242),(1412,10551893412126692425745),(1413,1094503914618151051),(1414,106114214789273),(1415,1085494518957400233),(1416,12987052816778052313120),(1417,103916131229862),(1418,869297544769020057),(1419,12952510521),(1420,127005942538415),(1421,10551929453568162258970),(1422,37782510927659966457446429),(1427,136902151209143),(1428,1139547611231781084),(1429,1589839395187032124),(1430,8523413676186859257991),(1431,1121523315976634537),(1432,1103483076057931942),(1433,1121529913046130869),(1434,101167352135815),(1435,1094503917638443208),(1436,127558852821192),(1437,1121530463808970968),(1438,9335174031210750705864),(1439,12886081569),(1440,1121529911972389045),(1443,9298276039463033012434),(1444,132506990518417),(1445,9298280542513306992820),(1446,37782916796570231252451357),(1447,11437373169657520209951),(1448,139104530301141),(1450,869297544366366874),(1452,1121530462130938039),(1453,869298094323531929),(1454,1139544862318362829),(1455,1585381974309797920),(1456,8929061901822569136274),(1458,15435743279),(1459,8633913992245572591751),(1461,132506923434157),(1463,1053925882802675799),(1464,846779544618852499),(1465,96218677207186),(1466,127558852821209),(1467,86749319824808420141703193),(1469,8296213655892576140887563882962958),(1471,1121528813870399688),(1472,132506923630765),(1473,1139543212648267957),(1474,9335169527061703000269),(1475,103366643630131),(1476,1135034663405846640),(1477,9298280542513911234761),(1478,1121521666105114777),(1480,11806461196059701379097),(1481,9335115480016474423469),(1482,702608824829468699),(1483,1085494518957547718),(1486,139101174235293),(1488,16175169737),(1489,623996742166823858302160109778),(1490,1094504467595583690),(1491,5111783787408652626005323712716967),(1492,1040432681274646678),(1495,11806479192865622065184),(1496,1139547610493149365),(1497,1139547609687875765),(1498,8929070911221921120426),(1499,3579060207452397232153),(1500,16175169617),(1501,1121529912375042229),(1502,1121515068766740661),(1503,842273747780214938),(1504,127008760782983),(1505,1139540462862180509),(1506,1139539913106366621),(1507,136905372827817),(1508,1139547611097555113),(1509,14564253847),(1510,1139547061341741273),(1512,1089954680358510679),(1513,931027628072796158036596424736),(1514,133605830877331),(1515,5050916748228279694518374927654944),(1516,139104597278893),(1517,10551785325185745502233),(1519,1040432681274515591),(1520,1121530462130856089),(1521,1094478076094898330),(1523,1121529911972421813),(1524,14020088512500852293692),(1525,10551929453568162258958),(1526,1121529913046376658),(1527,139101174431917),(1528,16616688715106468934918845048620662790),(1529,1085481872359006368),(1530,132506990731433),(1531,1094477525197996179),(1532,12987052816778589241376),(1533,1544798451580682290),(1534,1121523315305160857),(1535,5132063722038993922395282962063532),(1536,309521584070535900715876286496),(1537,8965964399367460831366),(1538,10551929440923711381518),(1539,16926990841650492131713038),(1540,1139544311153000629),(1541,1135041812513890484),(1542,1099011915513651378),(1543,116009685147786),(1545,15704965174),(1546,846779546028163211),(1547,819708462857895969),(1550,1058448728716075162),(1552,1094503917571096746),(1553,14020088505352482938909),(1554,1139543212178514109),(1555,12214255663),(1556,123615100291544634567647238),(1557,11806479223652350337056),(1558,117269494144196338226946082),(1559,122105197422654854925770786),(1560,102816485294234),(1561,15436529718),(1562,106115020071065),(1564,1967611635298214669523208527618065),(1566,76472675500278829288685715),(1567,869295895300276381),(1568,16107618358),(1569,128104850079913),(1570,96218408689799),(1571,1058442130236776587),(1572,7121294492848293650486),(1573,1049465169229701263),(1574,73450582312183234219262006),(1575,1121529913046163637),(1576,127005338452137),(1577,7121294495598012334134),(1580,702614870398582801),(1581,101167352111270),(1582,571996609764109550677930729494),(1583,1117025214578606253),(1584,9298023808193931870364),(1585,98416425255046),(1586,8966135548799832473746),(1587,1040432681274695830),(1588,788210208669253766),(1589,132506721820843),(1590,11806208973588706598929),(1591,1135039063399309484),(1592,6272586602631016144947),(1593,139103052611612),(1594,1139543212715442364),(1595,73146875104243433854066857),(1596,15369437304),(1597,11437499272096421175334),(1598,96718677547955175890878481),(1599,1121528813870399654),(1603,102265051004955),(1604,12617969311018801094687),(1605,106114214731921),(1606,53332085579801),(1607,1080966175620202523),(1608,131953609793590),(1609,98967590600734),(1610,12987070831177165439005),(1611,103366643802282),(1612,103366643802285),(1613,6936818043812901617694),(1614,102816082641051),(1616,9335169527061367193780),(1617,864790096045736000),(1619,824256600088977543),(1620,9298276039463032791218),(1621,1135037413930442924),(1622,1135039612953886892),(1623,102816283992218),(1624,1116998273120755879),(1625,127008760971398),(1626,1094503917571063974),(1627,1094503917638443174),(1628,102816753819818),(1629,101716571013289),(1630,76473487157030168680571050),(1631,1139547061341700269),(1632,1139539913509134509),(1633,1139539913509036205),(1634,842269349196808334),(1635,139104396075240),(1636,12986944725439192760337),(1637,73146948904731627220058258),(1638,1135040155125456974),(1640,846779544618786955),(1641,1139547611231781052),(1642,9335151511563211866284),(1643,1058470170803527855),(1644,68915893012529461171970218),(1645,15504023778),(1647,1058448729185837225),(1648,136902151053472),(1650,134156727500947),(1651,73146875099735434166681735),(1652,76171219011303095642980518),(1653,127008761045127),(1654,96218610016391),(1655,6899893027717365506078),(1656,788210208870621214),(1658,11745288327),(1659,8929061902373466046630),(1660,623979815212880184710983262357),(1662,1139540463399272636),(1663,1139536063473492139),(1664,869298643206905886),(1665,1085496717980590253),(1667,16644915320),(1669,14295900304),(1671,130303873360038),(1672,96218677125259),(1673,8633913992245572624550),(1674,16242262130),(1675,139101174456504),(1676,1139544860908757149),(1677,9335174025712857022685),(1679,9335174030111037751517),(1680,102264782405655),(1681,385054),(1682,1121523865061089449),(1683,136905372598441),(1684,9187564041576711397545),(1685,15704317982),(1686,1139547607875936425),(1687,9187573052624927580329),(1688,1139544862318485692),(1689,1121502422503882782),(1690,128104850071694),(1693,8634098642579275219111),(1694,6936818041062713122950),(1695,1121502422637977753),(1697,132506923409578),(1698,9187582055974079889589),(1699,100059182276625),(1700,65288783476248604570755208),(1701,75263159357832243644145800),(1702,14564303000),(1703,37783211921949165929889821),(1704,8597209658031483486350),(1705,9150454358654328348824),(1706,1134986279256858705),(1707,702640713217220636),(1709,106115490046133),(1710,68915893008023661850230952),(1711,794786824919358591621904080910),(1712,11744370703),(1713,7121276478999942758446),(1714,1974501),(1715,1135033558256771143),(1716,1585315452715008030),(1717,8357145076113027251948350610014240),(1719,4929100957977402469016370397888576),(1720,96217670500491),(1721,62128917192734),(1722,9334921799940508549150),(1723,8707921672960638042284),(1724,1121523863249158325),(1725,79172421288017),(1726,9187523484988258820246),(1727,9298240006267967209642),(1728,564555066033151200969620537478),(1730,1116991675178483832),(1731,1135040155125456982),(1732,129205234262191),(1733,15705047104),(1734,129204361732262),(1735,990909029567119507),(1736,8412584596256037658792),(1737,846779546229465235),(1739,70729281732942006387622062),(1740,1085496718383669419),(1742,68725718106141),(1743,76473708765689468830515373),(1745,1000293334364073782189368819741),(1746,76171477310752275358351477),(1747,124806650757288),(1748,8412557571359201657000),(1749,68915413320611904489603206),(1750,9298249016208954138736),(1752,819684821075894287),(1753,9150404784419448447030),(1755,123615100178952994481725446),(1756,1089995916675719335),(1757,102816283967627),(1758,76171514204268461733347497),(1760,68915671624569631903293594),(1762,842270998262898835),(1764,788212957716758558),(1768,101167351849095),(1770,824254950485901447),(1771,1040432681274720431),(1772,69823878640316744065187990),(1773,309521584070576447957808676896),(1774,1425438),(1775,1058472918575866025),(1776,15435964446),(1777,11437499272096421175318),(1778,8375664084311025746090),(1779,1121521114201645228),(1780,1139513522210095258),(1781,100065758928919),(1782,1139547611231748280),(1783,8892357580805304287377),(1784,1139516821147631786),(1786,1139544861982597307),(1787,1121529912375124149),(1788,564555065922452710034360025104),(1789,1035926881885814886),(1790,8929251051358054056050),(1791,279803768724178316658479456278),(1792,11437373169657520111647),(1793,10551803352778528759833),(1794,10588822941716789379103),(1796,52780920479773),(1797,1139544311555645621),(1798,11806208974138932191257),(1799,1135039063398908045),(1800,1121502422369714342),(1801,786479),(1802,1425504),(1803,134702725259445),(1805,19647110815760756311769105),(1806,16711983320),(1807,15704113199),(1808,1916975),(1809,6936818046562217615530),(1810,1121498023584800846),(1811,1099011913835569335),(1812,76171219020335034714677419),(1813,1067480117562171565),(1814,96218609991815),(1816,12885606433),(1817,106394622148047674540294161),(1818,122408351372412926619615298),(1819,11677786198),(1820,1067455927769473194),(1821,123315045737123898500644930),(1822,925782),(1824,29319698112917294823948302),(1825,704559),(1826,1425494),(1827,6863017558368784269427),(1828,876630),(1829,11677818966),(1830,846779546430816403),(1831,74962256293718159898493070),(1832,123617129618052973334986786),(1834,1116958680366063631),(1835,6899789433930282745942),(1836,11437274089915626496022),(1839,129204361478283),(1840,127008760971407),(1841,53332085579793),(1843,702630267856855126),(1844,7121276477350540943446),(1846,10551893420373096783898),(1847,1917014),(1849,15705358422),(1851,152464613262206036424844822986513319297041),(1852,1121530463808970936),(1854,76171514199766513991082155),(1856,106113409425494),(1857,11745411087),(1858,9335137994164172857501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa300c5d31135 0x174c47787e90a0a 0x10743008a230cb7 0x384c0de803b032e) (w 0x178e12785e30076 0x20442688d5f14f1 0x65c043881f0f1e 0x13401d8657100a)) (q (w 0x2bca2f1c5e3049e 0xe0c3f48c870c8a 0x44430085d30fd2 0x348c32bc04d184e) (w 0xec0cb85e3037a 0x6422f1ca27049e 0x2e4c3c946678c8a 0x14442d984370406))) (q (q (w 0xc6c18c8d7d0c6a 0x2cdc09484df171a 0x2a142b58e790ca2 0x38842e8805911ca) (w 0xec1a68a3f0ba6 0x1df42d846358bc6 0xc5c2a98cc68d23 0x18c40f482f51aee)) (q (w 0x80c67b46958cda 0x1a541df83bd0956 0x1bdc140836a8d2b 0x64461484968d47) (w 0x1c2408786af0e82 0xe1463e80750e06 0xd242978694892f 0x2e0c5e2874f1aee)))) (q (q (q (w 0x125c47784f70a2a 0x65c0e380870f3e 0x38842c385e30c02 0x238441a88c900b2) (w 0x23b426885d111ca 0x13431a803b0ba6 0xa044cb45e3849e 0xe0c322819104fa)) (q (w 0x178c0de87e9190e 0xec30081970ba6 0x14e431d424f849e 0x93c70942818a7a) (w 0x93e5138ddd0076 0x33da29cc2c30a65 0x35dc255853d9b72 0x169c5e28b831652))) (q (q (w 0x1d2c5d0844a8bc7 0x19122cac5a70b2a 0xab453746018706 0x1a14381830d07a2) (w 0x194231ac6b30d5e 0x2f7c39c46958ad6 0x29044a58a451046 0x24ac411871a8d7f)) (q (w 0xddc15f82230256 0x17342e885c70d7e 0xd3451f8a410076 0x38842c585588257) (w 0x11a415288250ad6 0xde405588ed11ca 0xb9419481f103ea 0x1d470d863506fa))))) (q (q (q (q (w 0x6ac440811117d6 0x21c47088351192 0x1d3a0fac79f0532 0xea41d683170406) (w 0x1744095824311ca 0xd340ac88e30076 0x4ae1a68a410536 0x23a4111c46915c9)) (q (w 0x9c55f8963063e 0x4ac476853709a2 0x7d414287450ef2 0x2374043879f02b2) (w 0x148a013c1ab0076 0x11f42ed87150996 0x2ac34181db08f2 0x1cec1c88395064a))) (q (q (w 0x44435780751c36 0x1fa44408beb0532 0x20d447080870f3e 0xec0d588dd1192) (w 0x266c4b14075804e 0x2cdc70b84c91816 0x2a142b58e790ca2 0x38842e8805911ca)) (q (w 0xec1428745069a 0x13dc55b40ab8356 0x2dec357870307a2 0x13ec4b1847d0bb6) (w 0x23b47198a6309a2 0xa6414287450156 0x2384043879f0fd2 0x1d446e88c9106a)))) (q (q (q (w 0x9e0d5803b004e 0x9ec03ac6851c01 0x4445f589510d66 0x272470040ab8356) (w 0x7d61a98da68257 0x60432784591719 0xd4c1d48549030a 0x4ac1e9424381ea)) (q (w 0x2cdc605412b8356 0x15ac73c865109c2 0xa1443b8e24850b 0x238c0ac82430836) (w 0x174447280591c42 0x196c1cc88ee8487 0x90c20d82998fd2 0x9f4141812a8487))) (q (q (w 0x90c47683290156 0x93c44088dd0356 0x8fc1bc412b8076 0x395a1c8c3af0537) (w 0x9042c9439582aa 0x12cc517453791ae 0x45459a813b0266 0x8fc3a7413b8086)) (q (w 0x8fe5df88e31b82 0x8046e880b70015 0x8ba259cbbf0086 0x164472856f0406) (w 0x8fc02285498ba2 0x238c52084b3106e 0x90470f423f82b2 0x8fc1a48dc10e9e)))))) (q (q (q (q (q (w 0xec0ac8bbf11c6 0x1441d784cc847f 0xe741a6833f11da 0x238c08a82010276) (w 0x5740ad883680a3 0xec0d582428277 0xe442de4243849e 0x90c47680890aca)) (q (w 0x14409d8a41106e 0x9c09588dd047e 0x226127803b0356 0x134426a8b1d11dd) (w 0xd2419f88ed0e9e 0x4ec044831f069a 0x237411f87e900a2 0xec12780270256))) (q (q (w 0x185c4e340278356 0x210401340518666 0x2c0088df8804f 0x4ae17a87928113) (w 0x4ee5d0844b0bd5 0x23bc1c286451635 0xec0d5889b1102 0x8fe09f8027009a)) (q (w 0x193a121c37d04e1 0x352c5c680471a8a 0x3d417e818484e3 0x2e0471282851cf2) (w 0xe14235856b09f6 0x226c4778e2111ca 0xec12785d100b2 0x8fe11f80270356)))) (q (q (q (w 0x8fe11f841b0075 0x60a142c5770ca1 0x8fa1c8c18719f2 0x1e4c108423f9082) (w 0xd3451f8a850af6 0x3dc25a81848837 0x1944327841b07f6 0x28fc1388b8d0782)) (q (w 0x15ac25e441b869a 0x132402c865108d7 0xec043879f092e 0x238441a88c90356) (w 0x110a24bc8ef1136 0x55c0a9883717be 0x15c01d4443869a 0x143c07b818280af))) (q (q (w 0x12cc2db80568967 0x28fc01d80710886 0x8040ee4057869a 0x106c3a7815702a6) (w 0x9c61a68a3f04e2 0x10c00580f50265 0x54c41b81150402 0x144c039839102ae)) (q (w 0x93c24b805704e2 0xd3451f8027009a 0x16e43384057847e 0x33da127c3bf0a32) (w 0x9c632886c50452 0x6121c8c793089d 0x388220dc0f5077a 0x145451f80590bc6))))) (q (q (q (q (w 0xd34013803b00ae 0x7541fb4057847e 0xfde0ab8153047f 0xa6202bc84100ad) (w 0xa6601d85d30356 0x321c3f486010321 0x110e0d585d31136 0xec02b841d0531)) (q (w 0x19641418e0080af 0x23b426883290156 0x6ac2e9888111de 0x1612055c04d0076) (w 0x388402c8bc51706 0x195c055803b0a2a 0xd9a055c1ab0076 0x130c1e482df0be6))) (q (q (w 0x1cc414086410c76 0x1ac435986f912aa 0xa0626881ab0326 0x1c0a14cc1ab0ccd) (w 0x6ac1e882990d46 0x8d611a893885bf 0x2342098c291c75 0x1cb44e189a3098a)) (q (w 0x1c243a089630e06 0x2361c281ab07a2 0xab40ed823306cd 0xc7c19983370632) (w 0x8cc20b89568467 0x43c33f8c291c76 0x1d044b1808d01fe 0x1c240a6814b0dee)))) (q (q (q (w 0xf444e182df0e06 0x2361c284d10356 0x15a439884030989 0x43c0c982810d66) (w 0x30bc35d867f0e9a 0x13442e885c70356 0x9dc13e8297052a 0xa640a6814b00a2)) (q (w 0x6ac1c2808d04fa 0x19c2028c4d10606 0x2361be838318e6 0x1c243a08bb912c5) (w 0x13dc02c81ab07a2 0xef43a742338076 0x31d43098443077e 0x13dc046823304fa))) (q (q (w 0x2394268805111de 0x232441a88e111da 0x388402c85871136 0x13401d85d30ba2) (w 0x9e01380570156 0x1462f588d71b51 0x2ea2013c0271c29 0x8942ac40578692)) (q (w 0x9c6ee408d8456 0x2ae1ad8284804f 0x8ce1a986210c9d 0x190213bc5a91691) (w 0x324a140c32909a2 0x60a142c3ad0752 0xea441d429590be 0x220419488ec8533))))))) (q (q (q (q (q (q (w 0x2c008874285bf 0x28fc4944403801e 0x2c0088738882f 0x23544de4443801e) (w 0x32b2227c84d1236 0x60a24bc5e904da 0x35da25ac3c104d6 0x264a266c59304ca)) (q (w 0x39e302860701ce 0xb4e30282d30c0d 0xcea26ac26d0b25 0xab4186450f8dde) (w 0x1596310864c8a33 0x289a2bdc48709f1 0x13a43384027804e 0x1f92266c591099a))) (q (q (w 0x5544184585833e 0x16f61dc8d9e8b73 0xddc1bd83a30539 0x18060a281908bc7) (w 0x369a31ac5551a2d 0xf6c322c3b9076a 0x1e3232bc3dd06aa 0x361232cc19f0352)) (q (w 0x181a32dc3b9076a 0x2082333c2f105fa 0x1e4c35a46a38d26 0x1aee1d08b5a8d6b) (w 0x8ba35fc0110721 0x80c02b856f024a 0x8be0e183dc824b 0x1b2e32c8c590f1d)))) (q (q (q (w 0x195e2d386570999 0x2bca371c3dd004d 0x17f427c46ef833e 0x9345408b8500c6) (w 0x163c13289e3090a 0x16543a583d71742 0x169c266853f0bde 0x16ac09d8a4a80c7)) (q (w 0x23ac253866c8277 0x2fd4294852f0c8a 0x93644d85a7099a 0x128c22082591ced) (w 0x19841b585250a46 0x23bc1c785050cbe 0x1d8c3c0873b049a 0x64435886af0df2))) (q (q (w 0x1fa4643879f11ca 0x23244708881101a 0x171c2e880591136 0x65c10285830ba6) (w 0x1b8c0e18087037e 0xec70980270076 0x16545d08cfe849b 0x13340e1853f1b4e)) (q (w 0xd3c1aa85a70cae 0x67c159801e8883 0xedc50587e911d6 0x238441a88c904ca) (w 0x21c49b8024890b 0xf6c0cb81bf0386 0x23bc47285ab090a 0x226c440880d0e9e))))) (q (q (q (q (w 0xd5401d85d30ba2 0x9341ac8441069e 0xec7098027040a 0x13d42f1424d81e6) (w 0x369c14e87930b32 0x2c3435d85a11aca 0x6fc1ed44418386 0x9042ca4485874a)) (q (w 0x128e2208d170aaa 0x128c1ee80031c85 0x2ed46108a34894f 0x25dc12085ab09ea) (w 0x35941ed80031076 0x20ec56a89368aab 0xe8c29688030c52 0xd641aa834f0aaa))) (q (q (w 0x21c24284a3094e 0x110622083651aca 0x1e9a242c96514c5 0x174c3a744a38352) (w 0xec2208204894f 0xec02c824d004e 0x169c32284cc849b 0x359409d86be8883)) (q (w 0x12140c9413b85e2 0x21c2e9880d11ba 0x34042518390890b 0xe461a286cb186a) (w 0x30d417e8e790909 0x8bc1c885d30e9e 0x1fb21c8ca4b068a 0xe4470944858336)))) (q (q (q (w 0x3fc08981d10872 0xc6418b8211166a 0xd1411784410276 0x9c102824d0076) (w 0x74209dc03b00b2 0xc6418b8b350226 0x11065ca889c8723 0x9341a2813b07ad)) (q (w 0xdbc108413b804e 0x15042a18b390b26 0xe8c35f8da707e6 0x81409d83d70742) (w 0x4ee013824d068a 0x128e1a281bf07b9 0x162266c43903b9 0xf0c645834500c6))) (q (q (w 0x814126803b0946 0x4ec0f281e3004e 0x9c126834507ae 0xc0928a2c80c7) (w 0xe1d3834507ba 0x92c1cf8e0f00cd 0xe9c00181dd02ba 0xd1452084cd03c6)) (q (w 0x26c03183d70402 0x9341a2813b1916 0xf62001c027040a 0xd433740279a02) (w 0x6ac0d287c080c7 0x6ac0dc87b68137 0x15cc6f68cf6824b 0x67c3da413b8406)))))) (q (q (q (q (q (w 0x6bc3ec41b9834a 0x110a0dcc1b90f6e 0x110473641dd923a 0x1f1426e88ec8403) (w 0x1d3c1dc8c74849b 0x174c4728bf511c6 0xf0e02c84f70ba2 0x110619e83b507ad)) (q (w 0x13743c543c38786 0x149412684750f62 0xf0c513424d8a46 0xa9429343c384e6) (w 0x128e14e8df08887 0x2e92296c7a70111 0x20822aacc2104d2 0x64a2cac7d704ce))) (q (q (w 0x1f140828775010e 0x1d1435c85d3101a 0xa945b58e208bc7 0x11a42e9874f0eea) (w 0xc72185e30a4e 0x203a2f1c33d04e6 0x2402100c8dd0402 0x1ae410046579cce)) (q (w 0x1aee32b85230e8a 0x1b8e3e28c871591 0x1bf62e986f7901a 0x1dcc35d87450d72) (w 0x1ed235dc2730006 0x1654282867704ce 0x1fea382c2730006 0x141447747138a0a)))) (q (q (q (w 0x1c8e2e9871b8fd2 0x178c35d872f8a46 0xd1c13980030ee6 0x30143e245e38e42) (w 0x21c72185d3101a 0x1e823a1c7450d72 0x33223a6c8dd08ea 0x178c1eb475989a6)) (q (w 0x250428287f68bc7 0x178e54785e28ec3 0x5641bb8d6500a1 0xd1c221874d14c6) (w 0x2512028c52708d2 0x1dd439147138e26 0xc3b9852300a2 0xf5c1a385e304e6))) (q (q (w 0xc6459a811680a3 0x1d3c133883a8e47 0x38823cacc930f72 0x41446e47af92ee) (w 0x6440c780910f8a 0x1e543d7813f1a46 0xcf435c82730006 0x178c028874507ae)) (q (w 0x10ea028c721151e 0x3742df84f91aee 0xd41fa84a9001a 0x39e42b884e5022e) (w 0x2cd45ac864d0aa6 0xbf458983190422 0x148a108c1e905e2 0x178e2e9886f0e36))))) (q (q (q (q (w 0x8023cac2730006 0x1e543a286b90dfa 0x1441db82730006 0xc51f82110d7e) (w 0x1cba100c05104e6 0x1aec13980030ee6 0x1aee02883b30423 0x84625383b70421)) (q (w 0x80602882010d76 0x141426e8ddb1241 0x15143f88c7915ee 0x1afc42d87b91b4e) (w 0x8041d083a50746 0x1441be82730006 0x8441d184a68403 0x144100833d068e))) (q (q (w 0xedc0d287b88403 0x8040dc83b31a02 0x80602882730006 0x162108c1c119c1) (w 0xd0c0f381e31252 0x183432e44a78402 0x13e43c185890c0a 0x1e0439884c3090e)) (q (w 0x3fc0c986b10d66 0x33dc043874d1aaa 0x15e40b981c10636 0xf742cd82290ade) (w 0x7941be85eb0bda 0x1441d282010686 0x148c27d852708d2 0x9cc00184a70ee6)))) (q (q (q (w 0x8041a1850b0886 0x9cc00184a70ee6 0x142c13980030e86 0x21e69182010686) (w 0x110e32b87050e35 0x129e480859511dd 0x9cc00180870bc5 0x8b42e985488b2b)) (q (w 0xd0c330859b0bd2 0x110c39e878106fa 0x16543a286b9094e 0xc0288201010e) (w 0x1eda028c05904e6 0x1e2a043c1a9036e 0x21e043878f034a 0xd0c02881b90a16))) (q (q (w 0x14613980030402 0x37f20dbc4d30f99 0x14451342018d6a 0x1e4a028c2730786) (w 0x1e4c50443c398f2 0x2f641da86450887 0x142253c61d0432 0x7a42de4549878e)) (q (w 0x16f62d38d768b2b 0x321a29ec1e50a79 0x178e0c9818f0122 0x27ca32bc1c1134d) (w 0x11cc72046b58382 0xafc6cb46bb8122 0x3c0058daa8dfb 0x18c41dc88708e0b)))))))) (q (q (q (q (q (q (q (w 0x206a318c3b90b5e 0x30d4044472f9ae6 0x2260d486590f4e 0x376a32cc1131599) (w 0x1ee23a1c505071e 0x1fc4201474d876a 0x35542828d568807 0x1f4426988fa8f07)) (q (w 0x1e9e5b788f88f2b 0x132098c3030261 0x17bc2ca46578cae 0x18c60f486308b2b) (w 0x364a3d7c3411af9 0x7946de47bb81be 0x20be6b28a349047 0x367a1f9c3f30855))) (q (q (w 0xd2c138442b83d2 0x20de0d38e1a84e3 0x105a09dc34b0275 0x67c00f441783c6) (w 0x16de0f585b6803f 0x3a12421ca3f174d 0x17bc494485183d6 0xfa66b283e890ab)) (q (w 0xfca42bc52f0c09 0x79413843f38852 0x4ee0f2813a84e3 0x2c7223fcd6508fd) (w 0xefc4284869836a 0x21560f3885490a3 0x128a134c2690539 0x2e1431744a38f26)))) (q (q (q (w 0x18be0f689e30cde 0x2d52438c5d1120d 0x15fc40b487782b2 0x21e62e3890a8aff) (w 0x1fda467c10515e5 0x361246bc81b0332 0x384a48fc3a30742 0x152443c49258a92)) (q (w 0x24a63aa88ca90f3 0x32ca49ac26d1afd 0x2c007801103a2 0x255e0fd8a02926f) (w 0x16024b5c2cb03a9 0x134444f49718412 0x173c474489d913a 0x45a4bbc947125a))) (q (q (w 0x233c3fb497981be 0x20ba4c2c7d11036 0x19ec48343ef87de 0x264e2e788ee8cf7) (w 0x2144cbc5cf0f51 0x269e1a283dc9337 0x1b2c3d184851021 0x14cc2c9897e890b)) (q (w 0x1fcc4678816936b 0x26f647b88a50f9a 0x261647d89851151 0x270e48884d11201) (w 0x1f42500caaf03b9 0x64c6b44a0991ae 0x1de43bb86b90e82 0x285e0cc87ec8eef))))) (q (q (q (q (w 0x28be307852b135d 0x31da51ac23d051d 0xedc1eb4a3983ca 0x291e0a283689483) (w 0xcf461f4a4f871e 0x21c62a4887094df 0x239252bc26d14ad 0x264c4994a718b96)) (q (w 0x2a666f0881a950b 0xd9a492c9250075 0xa2a54ec37d0462 0x2a960fd8a9f9a26) (w 0x20ec6c284d10c51 0x176c03d8680955b 0x23ec268890a9563 0x22744564ab7927e))) (q (q (w 0x205c57987f2913b 0x45c06e8d3c9577 0xa72563ccf5158b 0x7ec02f4acd8472) (w 0x2b9604a8e5e95ab 0x2ba604d81251011 0x36ea57bc1ab1035 0x5442dc4aff848a)) (q (w 0x16e6404819f0fca 0xde41bb82cb03a5 0x5740ad8738963b 0x3c40de8132963f) (w 0x16162c288089643 0x60257dc24915f5 0xb2c1bd4b23837a 0x25545e94b25848e)))) (q (q (q (w 0x2d0e3a2873f0e16 0x149c2f085dd1581 0x6ac3ec45dd9686 0x1c5a2c2c585036a) (w 0x6ac40645e18356 0x6ac40b4ac19166 0x17844184b43917a 0x16e40a885e0968b)) (q (w 0x11459045b98b0a 0x2d2628a87fa8bc3 0x207a3a3c15b0e8d 0x19246304b538356) (w 0x22f42e488be8c93 0x91c0ea837a96ab 0xcdc3a44b57964a 0x1d260fd828a866f))) (q (q (w 0x2c725adc5ab18bd 0x173c4594b1d982a 0x173c4734b63917a 0x29c449545c98b92) (w 0x173c44d45c98b92 0x173c4754a71914a 0xbd425f4b69925e 0x2dae1c1836a897f)) (q (w 0x2db646385050fc9 0x182a5b7cd2b102d 0x16e2072c0e301ca 0x37ba0aac58502aa) (w 0x294c25980bd008e 0x2f6688806f012a 0x1bec1e78af506d1 0x4c453545b98e12)))))) (q (q (q (q (q (w 0x294e2b58b748263 0x20a097c12f10f9 0x2143c640839462 0x69c0ce878c94d7) (w 0x2de604287b295eb 0x21c3e481a11021 0x2b0656088de810f 0x22fe48481ab117d)) (q (w 0xecc3704b7d9032 0x1f040cc88088dc3 0x68c3da4b8f8fca 0x2e5604289909727) (w 0x253a5ccc32f18b9 0x2c225cdce0d0206 0x1e5a5cfc4750dce 0x18a25d2cc490eea))) (q (q (w 0x28c405d4ba7955e 0x322c61a885a8177 0x2e4e0ce8b929463 0x30d44f98b0d1b4d) (w 0x38243f64ba9837e 0x63a5d5c585116e 0x169c5d049cd939a 0xcce199867c975b)) (q (w 0x23025dfc0951689 0x4b41e9497b92f6 0x1edc0d687d8979f 0x23ba5c7cb8f1726) (w 0x8e43c948b99172 0x1dc46014b93858e 0xde45c9837697a7 0x2f4e5e98ced1727)))) (q (q (q (w 0x17e25eec20b1889 0x9140e945f983fe 0xf3c1be8c9697bf 0x115c2268a0497cb) (w 0x2141548950889b 0x1f640d8878e88af 0x1fdc0da890a8363 0x25465a9890e836b)) (q (w 0x33f25a9cc171109 0x300e4f88bf58b4e 0x6c2221cda70885 0x333447641b195ea) (w 0x23bc2e5893a95eb 0x1e40f8828c980b 0x1ae437581930616 0xc7c1568a64851b))) (q (q (w 0x29961048c67063a 0xea605c02f1ba9 0x1ccc2624c11851e 0x37ac0988804982b) (w 0x305e4e884c68263 0x237444088731019 0x205c439888a9833 0xc41094c1b91ee)) (q (w 0xd5c1a88abc983f 0xa2c625828e984f 0xe9c1a88bb4985f 0x8e441d4c379a2e) (w 0xd444f88acc9877 0x345c1d38d2d186e 0x30de0428192959b 0x193a61fc2f906b9))))) (q (q (q (q (w 0x7ba625c3411662 0x2f741458cb3047a 0x5142ec8c6c98ab 0x315e13781888bb3) (w 0x39e262cc7410a4d 0x45a598c3411662 0x1c3a630c007001a 0x1c3a639c49d01a6)) (q (w 0x17aa252c4a5018e 0x16ac4d2470f8b6a 0x474063818e98ef 0x252405c40c78202) (w 0x114205cc12301ee 0x4f2080c355069e 0x31f60c1812390be 0x1142640c00d1ae1))) (q (q (w 0x9543414c83867e 0x1d603a86b2990b 0x371264fc09514c1 0x134c45b4ca58596) (w 0x15861048560999b 0x2aaa667c051116d 0xcfc18c4cdd8c1e 0x2cb61068b2c99c7)) (q (w 0xff4202855f120d 0xacc0a2884699e7 0x33ee5c680aa99f3 0x193c67ec2f70cdd) (w 0x2ecc41d4cff8c56 0x2c6c04d05809a 0xa3a684ca35001e 0xd4c14e4c6b98d6)))) (q (q (q (w 0x32e45da4d0d86b6 0x34764e884c29a27 0xdaa691c42f0c99 0x4ba12cc26304b2) (w 0x3f409a412d825a 0x98e2d385de825f 0x22da1b5c5b51785 0x7ba2efcae90346)) (q (w 0x15dc5078b2f1792 0x1d3c2da89a49787 0x2f0e59d862b1786 0x12ea695c9e30cdd) (w 0xbee17d81e10926 0x22dc44f87dd0fd9 0x192c68f866a9a6f 0x12f468188648cd7))) (q (q (w 0x18743354d1f8b92 0x17242d388e30a66 0x15d4329466b9786 0x2f1c3a782630ed2) (w 0x1d3a131c5a711c6 0x347c131862b1792 0x98e5e185c90cd6 0x2e6a329ccb90c9d)) (q (w 0xd2c26c466b8346 0x2f0e1238be49737 0x155e59c84210aad 0x22ca5e3c23d0539) (w 0x41426142df85be 0x34d42ac4bc989ae 0x220269cc5811cc2 0x14bc4bb4d418566))))))) (q (q (q (q (q (q (w 0x68c5644d458176 0x1c2c35c83cf12a6 0xc3c32849538346 0x18226acc5710b4a) (w 0x13526afc2fd05e2 0xe841eb44d5847a 0x1ed40828c369ad3 0x35c61d287749adb)) (q (w 0x35ce18d8bcb0ca1 0x91c64b8cd907b9 0x35de2a9828a99b3 0x20ea6bec52511e1) (w 0xa2c62885531702 0x10c05f4d81848e 0xe547264d83812e 0x1dc46c18d93935a))) (q (q (w 0x1141158b209b2b 0x326469e89ad053a 0x23d43b88c971b2a 0x360e6c183950bda) (w 0x23c26cacb0d1b21 0x1fac1aa87c7035e 0x1fac0cf88f0835f 0x23c232bc657101e)) (q (w 0xf641a787c7191a 0x323632b81970742 0xf6c1ee83a5035d 0x195c2d08c8d1076) (w 0x2b409a41af832e 0x38c232bcd3d0302 0x398c47841af835e 0x1320d7c1af0f42)))) (q (q (q (w 0x2c52646c1591d02 0xeb414c4b1586aa 0x34f60ac80248533 0x7fc6cbc2471ce5) (w 0xc0128291051e 0x2be05782949b37 0x23f4306898319c9 0xdf44808c01138e)) (q (w 0x26b40d78185187a 0x257c5e98d86852b 0xa5427d817f0a2a 0x1cc5c688ff13be) (w 0x23d426480af0182 0x11447881bd035e 0x34f40128b15116a 0x25404b89ad01e2))) (q (q (w 0x3fc4d083ce82ff 0x4f409a837d063e 0x26b4078817f0cae 0x366c03c8097012a) (w 0x1140de81af0006 0x34f40128b15116a 0x25c722417f901e 0x195e2b785ec852b)) (q (w 0x120603984810181 0x2fc20c1c0f10305 0xc2c010804f05c2 0x1ae437581930612) (w 0x13ec29287570e8a 0xf3c1be825b030a 0x360c47d42e187a6 0x3d40c285c110be))))) (q (q (q (q (w 0x23e466582d71a92 0x23d421383771726 0x940bf8299037a 0x268664680430012) (w 0x1dc41bc8d931875 0x5fc14c8c8d1342 0xa6c4d649a1804a 0xa64038818101e2)) (q (w 0x6f4646802502fe 0x2f4e42f80be8537 0x3d40c0806f1b25 0xa640de8c8d1076) (w 0x1be14d802502fe 0x1c2c1e9829705c1 0x2fa14bc5250e8a 0xd3c45a829708d2))) (q (q (w 0x232c41c88f3063e 0x219c4078883035e 0x1c441d84fb01fe 0x6040c2806f0086) (w 0xa640de89a1191a 0xa5e478802502fe 0x20ec14b8bd31a91 0x23d40c2818100e2)) (q (w 0x3234012817f0532 0xa5e0378043037a 0x13ec47d8dff11b9 0x20ec03881870172) (w 0x23d407f829701ea 0xa6440788f1035e 0x3234433802502fe 0x20ea05cc1bd1342)))) (q (q (q (w 0xa5e0de80f5016e 0xa5c0c28bd30269 0x23d403780430172 0x3234012817f0532) (w 0x2dc408c406f837a 0x5fc14c802f072a 0xaaa05cc06f004a 0xaf42ee898704f6)) (q (w 0x73436d86d70c1e 0x42410f867d0d7a 0xf3c0c9864104b6 0x1ae4375895507a6) (w 0x257c3a2873f0e16 0xc7c47f88b50a46 0xb746a5834f0992 0x2b441d81350266))) (q (q (w 0x60427d845900e2 0x6bc41c88f3030a 0x57c1b28883013e 0xa6440788f1037a) (w 0x1bc03c802502fe 0x33444d640ad8172 0x34f405680f1052a 0x940bf829900de)) (q (w 0x2b625b80fc80df 0x2e61f88429025d 0x2d7a084c2f71af1 0x34145078d270992) (w 0x325a097c1af0a0e 0x15920bfc2390746 0xcc20741cd86a2 0xe841d1883a843f)))))) (q (q (q (q (q (w 0xa5e5ba8b2e852b 0xa6e3258c3f0ca1 0xf5a170c6431931 0x3584185439586a2) (w 0x6bc35789c50326 0xddc279860a8853 0x362222cc2c70cce 0x307c145450784da)) (q (w 0x327460e4565851e 0x20a40e185a08cfb 0x1b5e1a78e688d7b 0x261e2d684371409) (w 0x39ba4d0c2471cdd 0x38f447d89a114f6 0x91c53d4b5f804a 0x2f4e3b48ca096e3))) (q (q (w 0xa442ad8421043d 0x2fc62b781ff0cae 0x256e47f856b12b5 0x23fc3238b8b16fd) (w 0x191c5ba86948c8f 0x23fc2b58b5f12b6 0x23ea323ce3d11f6 0x29724adce3d0bda)) (q (w 0x325c1be829513be 0x166c31c80250ac6 0x29742ab895a94bb 0x94123859318a2) (w 0x17a471c8cac92b7 0x24044ad8e6e94bb 0x277c4ac8ad892b7 0x256631c81af116a)))) (q (q (q (w 0x2d7c3238d8712b5 0x256e6cb80248c8f 0x19f2323c6471459 0x360433ecc9705e2) (w 0x91c71e88fb0a66 0x3914012864703de 0x2b660ac84f88c8f 0x20022a6c54d0e0d)) (q (w 0x1da465c8a5b0b4e 0x331c72588f89003 0x941d383d70456 0x203a5afce3d11f6) (w 0x149c3a286b91322 0x1f1c0d788f10ee6 0x17b42348c1f80f2 0x8ac1aa85ef0522))) (q (q (w 0x2d7c1d383d7044a 0x23ec01288831076 0xc5264b5f9c7a 0x941d38c9917de) (w 0x30ee71e88fb0bde 0x2a6c277c4ef0c11 0x30fe3128de91537 0x191c61d8b5f058e)) (q (w 0x13bc5c94b5f804a 0x307a277c1e5058e 0x71c5218475026a 0x14544f188f1015a) (w 0x25c01587a111ba 0x9144d68cf51c5a 0x274277883b192e 0x2e2015c8f50cde))))) (q (q (q (q (w 0x13e204ec42d038e 0x35404e40b98c2a 0x1dcc05c815902b6 0x11a44a489610876) (w 0xfec2bc85ed11e2 0x23d40d785b30cc6 0x914311860d11fe 0x31d43128c97048e)) (q (w 0x277c01586251076 0x9432388f51106 0xae71e88fb16be 0x2e4a04ecd291585) (w 0x187410c809d09d6 0x38f447d88f50056 0x4ba015c0250c8e 0x27418f88f10796))) (q (q (w 0x23d40d785771bda 0x4346db409d916a 0x10a205cc1910326 0x237405c808b0d56) (w 0x136c38c89ed101e 0x1494293850309fe 0x6bc465883911e6 0xdbc42740b98d5e)) (q (w 0x15e4617853107f6 0x23c206ac5ed0cae 0x220c06a84690172 0xec43f5864711ea) (w 0x23fc71e88fb004a 0xf3c38487410e06 0x22d40d7837d13be 0x2745408b5d16be)))) (q (q (q (w 0x9471e88fb0c8e 0x35f205ccb5f06fa 0x13ec33485eb08d2 0xf3c38487410172) (w 0x191c0d7809d13be 0x941be8b5f116a 0xf3a04ece3d11f6 0x23fc4ef85e90a9a)) (q (w 0x274306861d0cca 0xac1be83ab1076 0x38f447d81af004a 0xae5af88b50c8e) (w 0x1e8447889b314f1 0x17ac27d84691292 0x27647a81af0ce2 0x23fa015c02b1c89))) (q (q (w 0x334c3118867013a 0xebc2da82b91932 0x38f447d88830056 0x2d7c45a80250c8e) (w 0x2762b78b648057 0x23e205cce3d11f6 0x17442e688f7181a 0x181c1b7864881ab)) (q (w 0x23e42e888f70a5e 0x191c05c82990b9a 0x9471e88fb0056 0x2e404e82948173) (w 0x2760128e3d11f6 0xa542b78d97185d 0x27401d8e3d11f6 0x91c2b240b9804a))))))))) (q (q (q (q (q (q (q (q (w 0x27401d8e4911f2 0x199c1e2410d804a 0xa64086852f09aa 0x27401d802b0c8e) (w 0x392447c80b9004a 0x392447c82471886 0x276012809d0076 0xa5414c89590fd5)) (q (w 0x23dc508856f11fe 0x240471e88fb004a 0x27430685630056 0x228a086c5d10173) (w 0xdbc41d85310aee 0xec6178239048e 0x23ec0158647021a 0x27417e80251c7a))) (q (q (w 0xa04ec0b90a8e 0x9404e86d71932 0x25543b986408173 0x296c09f818f0d66) (w 0x203c05c813106c2 0x940d783d7063e 0x2e647f809d0ac6 0x1e8206ac0d50c8d)) (q (w 0x1fac385806f14f2 0x6bc31e89590ef2 0x158c01589011106 0x34415e406f916a) (w 0x9ec13e89cd180e 0x30ac5e78c2d0db6 0x8430b8278821b 0xc24185863d009e)))) (q (q (q (w 0x27144aa818f0326 0x43438187070d5e 0x232c41c88f30262 0x17c41b28883035e) (w 0x9401589010c8e 0x277c45a88ff0ac6 0x7ca086c80f0f8e 0x173447b88f90a5e)) (q (w 0x354163883b0ba2 0x191c086806f0c1a 0x23fc0128e3d11f6 0x268464b406f93be) (w 0x9405c806f0076 0x256c64b406f813a 0x23ec2b7809d004a 0x23dc71b806f1c7a))) (q (q (w 0x1bc71e88fb0ade 0x1bc2e88a1080df 0x14c462740b99c7a 0xec64c8d891076) (w 0x1bc2bb856b0172 0x943238e3d11f6 0x14bc2ab406f813a 0x2e67148a5c813b)) (q (w 0x33641bd81510789 0x2cc0f28983135a 0x2cdc572856503fa 0x36242f688f50906) (w 0xa3c14585e90b56 0xac03780b9048e 0x219c71e88fb0c8e 0x26206ac0251c86))))) (q (q (q (q (w 0xa32086c28f1902 0x31f43a289df0262 0x5f40bd8525074a 0x342c27c84fb0a36) (w 0x180c40783e911e2 0x260c53b806100aa 0x6bc0868c1d17ee 0x11a422a88f51106)) (q (w 0x17a42d58d890bda 0x32ec147803101aa 0x91c1458565044e 0x191c015806f0172) (w 0x390c4338e3d11f6 0x17b405c809d004a 0xac0378e4310ce 0x9471e88fb0c8e))) (q (q (w 0xa44568821e804b 0xae55e8d3b1426 0x2af202ac34f07ad 0x1c62037c3ad0752) (w 0x2b9a04ec4cb099e 0xbac53440d58eda 0x47410e801704b6 0x64c08f83d3018e)) (q (w 0xa7c1518332821b 0x27b2097c3d1079e 0x230209ac47908fa 0x6ac3d687f71ae2) (w 0x5ee48581a9033e 0x1ce20e3c19d0fb9 0xbdc18c421f82ba 0x7ec48e8da903ba)))) (q (q (q (w 0x9e41328c9c84f3 0x9ec55989b484f7 0x82413c826d04ca 0x9e41038b1c84f3) (w 0x9e61458207163e 0x9e613c82470175 0x9ee19f834903b9 0x17d2086c10d079d)) (q (w 0x1e41fe88fb09ae 0x68c4bf82910abe 0x8ac46089571036 0x9e418981dd0686) (w 0x9f649f827b0fa2 0xbdc13d8ac704f1 0xd2c0ee427b84fa 0xf3a13dc27b0682))) (q (q (w 0x8e4145427d929e 0x9ee13c831304f6 0xa4c605805d0e71 0x81c10f428d84f2) (w 0x9e4652837b051a 0x87c18a828a843f 0x375c4bf421f84f2 0x87c1b7824704f6)) (q (w 0x1ce40898ac484f7 0xa4413c8245005e 0x25fa13cc21f04f6 0x87c12382790412) (w 0x23140ce87fa843f 0x26e04d88b684f3 0x293a13dc5c11215 0xa361598e03136e)))))) (q (q (q (q (q (w 0x357201fc21d007d 0xcf46b442959b22 0x8e41d18e228533 0x272c6f142b993f2) (w 0xbae08382bd898a 0x65652781450329 0xc12189cab904c5 0x123a199cde31392)) (q (w 0xf1626284c70936 0x1a521e5c4650989 0xca43e98943171a 0x10a6490831f064e) (w 0x301a206c1150819 0x2a8a216c3270346 0x10c609981370862 0x2c609c80b1026d))) (q (q (w 0x30221dc72d1429 0x305c5f540c18386 0x217c23f449b8222 0x131e18a805e88ff) (w 0x25aa26dcbfb0985 0x2042188c3110da6 0x13be57487c90bbe 0x219228dc3111081)) (q (w 0xc4428d854d897a 0x157c2b580f28a37 0xdc18a83110a36 0x134c3c5403792d6) (w 0xc56340809c8623 0xda28dc7951215 0x45a263c03b098e 0x1c16581178006)))) (q (q (q (w 0x1e2638273006e 0xde1528d7b1215 0xb2e1a585771695 0x210a263ca4b0b91) (w 0xd2c165831b1bb2 0x1c15f82cd0f26 0x28fc1a683f88597 0x173615c892487f3)) (q (w 0xe9c4f88a8f0f25 0x36422e8c5cd057e 0xdbc49287491aca 0x8842ce8a2e8c0f) (w 0xf0c4b88d7f122a 0x1e4c42d84511b4e 0xb3410f8749055a 0x21e401d43c3857e))) (q (q (w 0xdf41b786070786 0xf0e2e885cd07ae 0x24642cec2470b25 0x1db43c485f70a56) (w 0x137448a8d630c7e 0x15042a185590a92 0x18a46c28da50f72 0xd0c3c984511b4e)) (q (w 0xf0c18f830f068a 0x173415f82cd055a 0x31e416543c38ba2 0x17441e18639068e) (w 0x7ec35f42cb8b9a 0x1eec0f042998532 0x28f41d086fd0496 0x18e463c82990d7e))))) (q (q (q (q (w 0x290c4a5424b868e 0x3494326861f09ca 0x79411482031696 0xc18c8b350496) (w 0x18e463c89f90532 0x92e1a382cb1c22 0x1eec41f85491455 0x92c1d383c393fe)) (q (w 0x27e418c8b350532 0x18e41a38e1118f2 0xf0c18c424b8596 0xea1e1c2cb166a) (w 0xe8435f820310e2 0xc5c4fc82990786 0xfbc4bf42998596 0xf0e0f380dd164a))) (q (q (w 0xc5c1e18aff03a1 0x37d44fc8b350632 0x21b46eb85450a86 0xb2c14c89050a92) (w 0x170c48e424b8496 0x358c4ce89151aca 0x7ac2a089050a92 0xa5214cc24b0a7e)) (q (w 0x358a14ac3430572 0xd0c19e86290a92 0x9042a48a488573 0xa5415c83a306ea) (w 0xec12582cb0532 0x92e1258299052a 0x257a14acbef0d7d 0x1c8414a831f0c1a)))) (q (q (q (w 0x110414a83450ee6 0x2a3c336867109f6 0xd0c62d429593e2 0x171448e429983f6) (w 0xee41da8abd1aca 0xed414c8abd11c6 0x2af214ac2950772 0x150c1dc83b50532)) (q (w 0xb2e10489768573 0x150c54784411579 0x25fa15cc2950572 0x226a1a1c5af0b6a) (w 0xd0a1e1c8a90b8a 0xa5415c83439c56 0x207c4678b48852b 0x148c3a286b911fe))) (q (q (w 0x26fc0cb824b115a 0x1dcc14a84fb0faa 0xd141dc83430ce2 0xa6432d42b997de) (w 0x2a3c6ad8d848687 0xa5614a82b90686 0x1dcc46789651929 0x207c0cf88ff0faa)) (q (w 0xae40e189a68573 0x5140cf8b9f0f62 0xae6476881f0a0a 0x29bc4b789f31b09) (w 0x1dcc23a8c388687 0x7040df87b10faa 0xae43fd8343032e 0x251440f88ed11fe))))))) (q (q (q (q (q (q (w 0xae614a824b115a 0xd0e0dc8197134d 0x36321f7c2c319c5 0x20bc4bb44dd8412) (w 0xa641eb826d0a57 0x1ad461b87a88a93 0x1f3440b89bd020a 0x148c3a286b90b9e)) (q (w 0x65c4f983428b87 0x14ae687852a8687 0x1f1457a8adb1791 0x257c2e1860d101a) (w 0x152418f830f068a 0x148c39d872d0a56 0xae41a1829909a2 0xc3e516824b052a))) (q (q (w 0x19042b185e90175 0x1dcc291873f12aa 0x316c11e831f068a 0xc3c71582090516) (w 0x13e2187c3430572 0x182406e898b0dfe 0x14ae24a82cf063a 0x149c23485eb0549)) (q (w 0x158c32089550e7e 0xc7c04b80331436 0x31522a4c20918b6 0x15240ef80990a56) (w 0x316c02f8e2b09f6 0x824148828b047a 0x316c1a287730686 0x2d6c4bb43438412)))) (q (q (q (w 0x8f41458209068b 0xa5418783430b92 0x112c26342958572 0x9b45d085eb0166) (w 0x2a241a383dd0596 0x2c9c132828b0412 0x18044104295852a 0x1cba165c8af0ffa)) (q (w 0x1b2187c4690bd6 0xa5614a867b09ba 0xcf41788dd70cf5 0xf5c14a82990c52) (w 0xa5414c8629067a 0xc641788d5a8687 0x134464a4347867a 0x1a9439d82b9098f))) (q (q (w 0x2aec47b85050d5e 0x92c45289330fe6 0x321c0c744dd8686 0x1cec64a87e88a57) (w 0x173c406852b0d5e 0x65c516899309a2 0x13741a1824b0572 0x11041eb837d0766)) (q (w 0xcf40cb834701fe 0x23bc38d86a48573 0x28b42e7880d0dc6 0x137415c8b590252) (w 0xd1c07f83430496 0xecc1be8441032e 0x2c6419e83d705fa 0x4a619e83dd067a))))) (q (q (q (q (w 0xa64125c5871579 0x4a64928129052a 0xd7214ac197155d 0x187c4f78e7909be) (w 0xa660f181e90b6e 0xae61128a5b0539 0x8246598bc10521 0x12c452184e4867b)) (q (w 0x13121a1ce790d2a 0xf5a1a3c4d3020e 0xa3c6c88239184e 0x13765528abc8883) (w 0x27ea003c0070635 0x2acc13282b91b4e 0xc6e17b8225059a 0xf3c4628aab0f81))) (q (q (w 0x1acc35789550e06 0xc7418d8be28a57 0x327218dc2cd0632 0x7a465e431d86e2) (w 0x14462888b8486e3 0x148a2a4c20b0b49 0x1c18b45a589a2 0x16de20288e6800f)) (q (w 0xa134c54304d1 0xd541ea45439bae 0x20240cd879a8b87 0x177a0cdc1b10fca) (w 0x70c2e141b18236 0x6660cc88ce8b87 0x33ea2e6c33f0cb1 0x347c4bb41e783ce)))) (q (q (q (w 0x141e283859c8ba3 0x215223fcd6508fd 0x28244c2435786ae 0x181e0d48b9e8bbf) (w 0x17620e5c1cb0d9d 0x7a4400419d833a 0xbee17e82fa8bb3 0x2f230ac3e518e5)) (q (w 0x78c1ab40bd837a 0x69e0d3845686af 0x2faa05ec1570179 0xfa20abca59009e) (w 0xa6465544578ad6 0xdda14cc9a515ba 0x257a30bc3a71536 0xeac6d3462389a2))) (q (q (w 0x2a0c4024647875e 0x19664d885a48c93 0x102a323c6470cdd 0x28d401d454f8a9e) (w 0x302232dc0790122 0x2a241ed4663876a 0xe9c4f884a28ccb 0x19a65bc88208947)) (q (w 0x1f2222bc64308ad 0x2012336c1b9142e 0x12fc3c946ab8252 0x12d625a8184897f) (w 0x1592367c1bf13e5 0x3404c46d7847a 0x5ec40d46db8012 0x1b8e4a888c482f7)))))) (q (q (q (q (q (w 0x24fa324c649103d 0x1bf644788c10652 0x2cfc001809714c1 0x65c2d0815515d2) (w 0x12c431b45a1995e 0x1bfe0cb89f28963 0x1ce610c826d1651 0x1e3a3c4c3290609)) (q (w 0x26423d0c81b0552 0x30dc3d147bb80f2 0xe6445741a18342 0x34621ccca230fc6) (w 0x173c49847e58c4a 0x30d424247eb91da 0x346c67f47fd810e 0x7b60f6862b0c96))) (q (q (w 0x1662400c2e51b45 0x30522c8c59104d2 0x8fa2ccc6e907fa 0x8fe19f85cd12ea) (w 0x17364458111102d 0x13602681290049 0x20e62978b2f0b21 0x20ee0cb8b0d167d)) (q (w 0x210e3108b330b2d 0x9540e548558b22 0x14e1b4836700a6 0x2e3a0e5c83b010d) (w 0x13ba1d8c3a70762 0x65c1d8883b87b6 0xdbc65d81328763 0x30f2099c0df01b2)))) (q (q (q (w 0x2eac67780f10a2a 0xec431a81970762 0x200c2e143b183c6 0x28644be828a90bf) (w 0x9cc112822b19d2 0x3072432c36503c6 0x25c67781550266 0x65c42f804514fe)) (q (w 0x205c32b8a188267 0x219409e80af0b9e 0x3c40a88045102a 0x20340cb885f1756) (w 0x7fc05c8a98815f 0x33bc05782911a6a 0x2e61d888110266 0x25c04a80af0e2d))) (q (q (w 0x48c0c240af9b12 0xa440a880f1044a 0x11405f881519de 0xec45d580b9015e) (w 0x6e2057c19710be 0x2e640884ef074a 0x2e605c81971075 0x326a05fc1b91021)) (q (w 0x324a091c3d5069e 0x217c09183a10746 0x2e40f280ae8247 0x2e40918baa815f) (w 0x37242184123832e 0x296c0c28073058a 0x3d40ac818106ee 0x1dc405c8815032e))))) (q (q (q (q (w 0x326c0578123050a 0x2be09180af050a 0x10e04b8043016d 0x2b0a05bc5cf0f89) (w 0xe0c45941238c3a 0x24460841338fd2 0xac2f6415180f2 0x172401d856f13ce)) (q (w 0xae0f181e51c42 0x2a2a0aac4d701a9 0x1ac437c8de3162e 0x2ea0c0c6b30d0a) (w 0x80c003402b8056 0xa1617c8cfc800f 0x1cc4262845f12c5 0xec6357873b0d66))) (q (q (w 0x10c62f48d770b25 0x2e2a1cec2610739 0x115456e47718be2 0x67444f4455934a) (w 0x6763f68811116e 0x48c70e82f70885 0x392091c2190d8a 0x159400140e58a5e)) (q (w 0x129620c84a48887 0x307240bc2491a85 0x214c04e483b9306 0x48e39c812290a7) (w 0x260a024c22d0091 0x273c25f422d99da 0x217e26884c0897f 0x23dc4988bf9120d)))) (q (q (q (w 0x219e0048ce690cb 0x1fa2121c243079d 0x1fa2436c7f70b8a 0x38043f048718b96) (w 0x2f041058e4e90f3 0x1cb43858d6a9107 0x45443348af8e6a 0x233e49a859290cf)) (q (w 0x238e3828da718fd 0x23c61d983b70021 0x2af20dbc1b7120d 0x1566b28d9100aa) (w 0x19ca479cd9507b5 0x23d60c9818f00fe 0x233e12388cf1b11 0x275a48cc5d311d5))) (q (q (w 0x24760818bdb065e 0x250a080c10107b9 0x1344262492589a2 0x246443a4935880a) (w 0xa06140889090eb 0xdfa48cc32f0615 0x2bac326437f86a6 0x2a024a7c2471972)) (q (w 0x2eb45fa4951984a 0xc661a6831892af 0x4024acc62d0975 0x1f4c46187f90d9e) (w 0x65c0d281ab033e 0x256e1a48c828203 0x24bc4b2c5ab0861 0x17142e7823d127a)))))))) (q (q (q (q (q (q (q (w 0x25be43a88eb1a2a 0x307462882f108a1 0xec24b8c875048e 0x2fac22b88c3124a) (w 0x224417b83b30222 0x10c410484510b4e 0x21d41458c5102a2 0x24bc2e2893d0202)) (q (w 0x118c62c49258b9e 0xec41e781930e12 0x250c08884d10652 0x2c6422b88c31122) (w 0x21d417b83bd0766 0x173c49785c5127a 0x15bc6cc497d86fa 0x25f42288bf112ff))) (q (q (w 0x22ac0a287f9124a 0x25bc09f887512e2 0x243408088fd1a2a 0x173c49785c5127a) (w 0x25fc628492591d6 0xa04461497197e2 0x190418f83d71632 0x1344293873f12aa)) (q (w 0x269423485631286 0xa0643a85eb0bd2 0x15b401c8af91b1d 0xe42ab85ec8073) (w 0x1942c58ceb0e3e 0xe643a89210492 0xc7c21483d71185 0x2fac35986850616)))) (q (q (q (w 0x7c410488910222 0x16a401c828b02a2 0x22ac0a287f90502 0x24f449789251b12) (w 0x23f42e285cf0202 0x21d44758d15121a 0x256c6334039827e 0x41408887d31122)) (q (w 0x1a52032c87501fe 0x2f44268894306a6 0x117c58242818992 0x114414089d30853) (w 0xe443a806512e2 0x24f44b78d1516d2 0x23f408088eb0b8a 0x15ac2ab4039921a))) (q (q (w 0xbbc4f0406595ba 0xe601c881c8203 0x315a140c56b1cf9 0x6fc58644518972) (w 0xf1639583c48e3f 0x1f4e5ee840f1435 0x16923fcc2471381 0x13ec45b84ef12ce)) (q (w 0x379c2c788c509f2 0x8f407f8dd71966 0x3740708209116a 0x92440488310226) (w 0x1e409489e11382 0x278467a82090522 0x2d8467a8830903b 0x21d609487f90412))))) (q (q (q (q (w 0x1e41fe81b10be9 0xd8c11582911436 0x82409482c119ee 0x6c608d881d0ff2) (w 0x6c45b08c6110e9 0x4a445a87f90412 0x4a440486390236 0xd2c6c68ca28363)) (q (w 0x207410482c119ee 0x4a40d888c50ff2 0xb6459889f690eb 0x8240d888c510ea) (w 0x333409487f9103a 0x2f1a0d8c129116a 0x2c6414582ef0692 0x82445d81b10f82))) (q (q (w 0x6c60948861103a 0xa2c675822b1add 0x14bc10481291632 0x6c440e8209196e) (w 0x362c0d8c12910c2 0x44c55342d98252 0x946094825103be 0x63a2e0c5c11181)) (q (w 0x17143e8415782ae 0x125c6a98cac903b 0x32d401c44978252 0x31ec13a836690c3) (w 0x4943e442758566 0x21d610887b8824b 0x1ee205bc0b70f99 0x1b8610886b50dc2)))) (q (q (q (w 0x2942448cbff19a9 0xd8411585ed0166 0xf6c094861705f2 0xf5c4f8817f184e) (w 0x2ec1d38c9706e6 0x221230bc3a71b12 0x223c306847712c2 0xf5c18f812919aa)) (q (w 0x11de1d383db032e 0x284c2fa84051835 0x1094449879708ee 0x49c4f88c27180e) (w 0xf6c0cb8025055a 0x4a41d383d7063e 0x13142af857e884b 0x135c18486e90e66))) (q (q (w 0x49c212881f100a 0x8ac67680331832 0x27f45c982ad1306 0xc7c03c82870c2e) (w 0x9146c483db032e 0x5fc6138025192e 0x4c41d383d713e2 0x30fc25140338252)) (q (w 0x27c415c822506e6 0xcc1484127874e 0xf5c0bf8c97024e 0x36c43cb4033874e) (w 0x91672a87b0824f 0x19540bf88290065 0xa12019c3a707ae 0x332a142ca5b09d6)))))) (q (q (q (q (q (w 0x2cc0e286db02b2 0x8ac11285ed0522 0x91c4488285157a 0xf6c5668d131052) (w 0x27c432a812907ae 0xdc2059c033074e 0x4a401980b30472 0x9042ca8a450067)) (q (w 0x354a059c12906e2 0xe9c09489950c3a 0xa1e0198002850b 0x7a41b084eb0431) (w 0xa1468b8ab503c6 0x4a41d380b3050e 0x86669684a28167 0xa1e31582858166))) (q (q (w 0xa1c14282ef0069 0x12dc06b80fa850b 0x8641a8830081af 0xddc1ed817501ae) (w 0x2cc1d38287050a 0x35c5d9821881af 0xc7c70040d78166 0x2104019854c81f7)) (q (w 0x4a444041758066 0xcc09485668433 0xff42af42198432 0xc243748733098a) (w 0xa163098445055a 0x17fc18485990ab9 0x111466a8891055a 0x2c6c1cd4287863e)))) (q (q (q (w 0xc241568377027e 0x131439a86b90dd6 0x2f4c2c5855b07fa 0xa141438cb71a26) (w 0xf5c18f82250456 0xa16094803b074e 0xf5a143c03301e5 0xa1425182870bb2)) (q (w 0xe9c01287730262 0x4a406b80b30066 0xf6c0cb821902ea 0xce0598635074e) (w 0x4aa059c5d31191 0x182c01c40d78a8a 0x5d60c0818e8257 0x8661c382b106d1))) (q (q (w 0x2faa142c4230abd 0x15c4142428793b2 0x23fc7028bea850b 0x824449881f04f2) (w 0x247c1d6828b03e2 0x30c41bc87eb1b0a 0x1e4123837b055a 0x91c3f58c5114fe)) (q (w 0x9e436d8b7284f3 0x25c3a342b9848e 0x341c13c805d0572 0xae6115813c80bb) (w 0x2ff46518d0313ed 0x134c46287c11086 0xc0629788b509a2 0x1ae439683cb17d5))))) (q (q (q (q (w 0xdc608887450e76 0x23045b684690e95 0xdc42e285230a4e 0xc045b143739166) (w 0x134c3e080030992 0x22dc45a887d06e6 0x333c0d88b628603 0x20245d58d8b0602)) (q (w 0xdce60e803a8603 0x1e4730812117d5 0x28cc11641218222 0x65c2568b3f1946) (w 0x21d43c5422d858e 0xb1c116809b0cda 0x26c4f9866c845b 0x10c4c142c7832e))) (q (q (w 0x5fc59f8585193e 0x6ac0cb822d058e 0x1c82116c1a9034a 0xc04d866d074a) (w 0x1f7c04dc1ab045a 0x4943e0422d8076 0x12b40578b3e858f 0x65c04d822d0172)) (q (w 0xd6c20b85c08137 0x2bc0d588bf1946 0x2e604d8b3f0b42 0x18842c283a90d8d) (w 0x12b404d80b906a6 0x35c404340b9832e 0x2e605c84ef0372 0x1112116c00309dd)))) (q (q (q (w 0x8b40dc83a50dfe 0x26e04d80b90006 0x1b840d28d33004d 0x6e404386ff0422) (w 0x13bc0018027832e 0x9c27740b98006 0x32042788066845b 0x182c1c8823b012a)) (q (w 0x2e458c8b6e80cf 0x2d1204ac22d069a 0x4a41678d6f1a22 0x13745cd807100ce) (w 0x16141a6897507f2 0xb642988b330252 0x26c04a81ab04e6 0x4a459f822d0172))) (q (q (w 0x1bfc0448c9280cf 0x2cfc36587fd0396 0xa645b74089845a 0x22425680670ef6) (w 0x2d5204ac197045a 0x6ac45f85c10532 0x2242568067012a 0x7ba033c197045a)) (q (w 0x2265bf89a50b56 0x220444d828d0fd1 0x25640688ef0f8a 0x215a04dc3a91b4d) (w 0xc3205ccba30c4e 0x28b4156888b0b9a 0x74418e8c1d164a 0xa2c0188a7703e2))))))) (q (q (q (q (w 0x1ba42998d8914fe 0xec2e5892b048e 0x20ea0e5c5cf0ba6 0xc46c48a77063a) (w 0x8b6123828b14fe 0x11fc0be81390f99 0x1044113842d0232 0xab43018abd1116)) (q (w 0x2fdc6188ab31076 0x24544bb831d183a 0x29fc01880791b12 0x91c1168de50516) (w 0xec2e585cf1256 0x32944b6417d8ba6 0x2eac12181d71306 0xeb4135898f0aca))) (q (q (w 0x8b40be81e304da 0x362453f828b0062 0x91c1e3870912ee 0xec2e585cf1256) (w 0x14a0bec1cb0ba6 0x14e10d82b30642 0x64c232846315bd 0x41426981cb8762)) (q (w 0x14cc16783188437 0x37ec68185ab18be 0x86c3e68113047e 0x24ac4bb8a2d0cf6) (w 0x7ec09488bd0b96 0x174c01d820703a2 0xd2426c422d8b9e 0x363411f8dfb0477)))) (q (q (q (w 0x1f342e5892b045a 0x173c516867b0436 0xc5a116c5d30076 0x9241498a770a72) (w 0x263c56a8dfb067e 0x25dc2e9803b045a 0x86c3e685cb1256 0x90e2e78a2d0cf6)) (q (w 0x1cec26486b710c9 0x3fc0c986af0762 0x266c57d853307de 0x263c56a8dfb067e) (w 0x11d4516821b0f9a 0x24ac1248d110f52 0x174c01d89770b96 0x90c33d85cf045a))) (w 0x45b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(2,14794586003383372562438),(3,9187518983037966016681),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,2535548817783202240660741470543901),(18,1491030),(19,1121502420288675873),(21,15705342121),(22,1990686),(25,16980123835),(26,1121530462466408600),(27,16107307089),(28,1982578),(29,1425454),(31,9740205157030922625030),(33,52896887902251792209158279),(36,128102769434758),(37,136904835449001),(38,1523798),(40,100611824025647),(41,427413762655321143917864083924467887513646),(42,72844901917263208792785049),(43,1040432130579177622),(44,1966127),(45,111611974123661),(46,1116995523670302840),(47,11745411211),(49,9335174031757284933784),(50,136905372786914),(51,9298280543063196311585),(54,1917024),(55,8412566580757211185309),(58,10588822942266880737311),(65,16108044367),(67,10201727009),(68,9187568552323835297965),(70,127008761127081),(73,1582191371073917348503010435743750),(74,76169189644257962249576526),(77,8375673092609590755485),(78,123314123386405015691821122),(85,1121528812863299737),(86,995394484165582994),(87,842269347316768798),(88,65288783350142316842197135),(89,548911),(91,15436283928),(92,623996742166823858302160093365),(93,1966314),(94,72846193135295276053045387),(95,85772107784222),(96,7674714813513627435144),(98,12953493683),(99,708186330525489717430808944659),(103,103375628089503363965288518),(106,124528251687765581851271193),(107,134702188298408),(114,1094503917570711699),(115,9003105606937009922230),(117,136125575894832257351907518491613175422997),(121,1966254),(125,11437814539463432650783),(128,8523229028602338467990),(132,136904768463029),(134,239478555724302879372056982676053456799775627191435274),(139,95667646251142),(144,571996607734814562040204754975),(145,1139547611231650008),(146,83567246057496),(147,819734300642762767),(148,1581239),(149,124258908258418),(150,1116998272919207993),(151,7870367244415686452791706793541649),(152,12215058455),(153,864776895597092923),(154,117269494288329120636485649),(157,9335174024610325127337),(167,10552181672741024563231),(168,93463790215183),(170,124528251687765581784162329),(171,3189124992620875076991142087282901425968005126),(183,128653061644312),(186,477879613958434222971333853206),(188,15704719384),(189,131953945608225),(190,15791448857819310727199),(191,106115422871725),(192,86747548518508491603918870),(193,66496823744058005826723980),(197,307039356319737415769300418588),(198,14564114486),(202,37781108803954885181751310),(204,10551929455767118389273),(205,105563586428961),(206,58035302232911941988392974),(208,86443509197128211359801366),(211,34155069282441684479819793),(215,704545),(216,1058472918306521134),(218,1080949679992610849),(219,1035911484024758359),(220,85772108308513),(221,9664208929),(227,11806208973589243486237),(229,240186967199484584104573526038),(230,1121529913448865973),(231,194620672491619),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,1080962878159519856),(239,95117554827398),(240,99515601338502),(243,1121528812057993369),(246,1139547610426310837),(247,16242262243),(249,1085496717980688557),(250,9187500967539139477657),(252,10847144907794660253702),(256,76171477247701880575164530),(258,1917102),(263,8523413684433464967302),(264,1121502421430018193),(265,1035927981128999046),(268,11585073224685896048666),(269,29319661214943689786515481),(271,1080966727188471920),(272,1053941280395296874),(273,13873036977466138828856),(278,8486326476073274179615),(279,106115221364881),(281,1121529912375025817),(282,9150639005139001606187),(283,10994736874783114616842),(285,100617059377305),(287,824258249356419210),(290,1116971880478400527),(293,98967791960232),(294,106394622395774242019573792),(295,139101979648157),(296,5030616993865876554747850454548614),(300,1414190210337841178),(302,10551893420373096783894),(303,623992811276126011666770133146),(304,824254950418882710),(305,1139547611097399374),(307,86441406191725022686732313),(308,130304208887976),(312,9335174016363987919017),(314,6369444173129812637842476311650351),(315,132506923409553),(316,9150643509288452178040),(317,16107004000),(318,19647258430245742634549270),(320,9298280541963685781675),(322,1121523315372531878),(323,215418191410521430734661664782),(324,12986944725439192760335),(330,12953493537),(331,1121523866068074665),(332,5111783787710920992413176739315857),(333,75264192533143952200892568),(334,1026919682631098536),(336,123616834470152191827386402),(338,131951059804241),(348,70427898747188300177637512),(349,36272091640008663909163026),(350,284752808613717738307371589654),(355,105563317084184),(357,86447494099214436525146126),(360,1139547609419391129),(361,9003105606937009897652),(362,1089973376620331187),(363,1089971177462849682),(364,127005874454574),(365,11843327642267988451354),(367,1116998272918601785),(368,9187564043223696793773),(372,14020088496554242416693),(373,284752808613717738307371589657),(374,1602473784304346536324238242103311),(381,66498890031615083761713286),(384,133603548954688),(386,11806479192865622130720),(391,129748882300958),(392,5608458770086332391440),(393,76473745654670720771915854),(394,16617317561422626556905373725637033990),(396,1121496924475826326),(397,1094477526070411414),(408,11806208973589042167833),(409,309519768837001462063827255318),(411,11806461178465904492561),(414,127008761110703),(417,1121528813870055576),(418,136355214311597),(419,12618009843414642122777),(427,136905372475561),(437,1139543211641249949),(440,106690950599804599530684447),(441,1058448728715903022),(447,9187523509178923917465),(456,828762948696744074),(458,136902151209141),(459,9335169524304802873450),(460,1135009371148263485),(462,68915671624572380950765718),(463,129758144053387),(472,710606902247952746125117874198),(481,16107651130),(482,123323051687096784127180818),(495,132506923581645),(500,9298280541963551178924),(502,14794739153262386675778),(503,1094475326912929942),(505,1135044011537080521),(507,828762947287474310),(513,810742502202245148),(517,12027736546106405347334),(518,824242854582894678),(520,1058466872805515403),(522,1139544862318485597),(523,1135044011469766825),(525,76472675473257231524511897),(526,16980582447),(527,931039717331005828323848421448),(531,1058449279075868826),(532,240186966904300631986192728086),(533,9335169527061702738093),(534,2398324455051618361358),(536,8892393622248183161002),(537,12654858277971051143182),(538,8966176092744169758924),(541,15237447501882203758617),(544,75264044855605821846126734),(545,1035927981263224985),(546,8633923006042299809964),(549,114912589840528),(550,1058467422225785007),(551,594245071879327059109264850984),(552,606662256222175263997708968090),(553,132506990649549),(554,136905372786893),(555,9298280541963484111032),(556,133605830910133),(565,136905372803119),(575,16175046873),(576,8892253969423082332296),(578,10470162465),(582,120960373571611),(583,1522279351851835410),(587,76171477306278366571667608),(589,26297162157928485549760526),(592,9335137971074227364009),(594,136128400686889749762659555718424179056646),(595,76473745663674071198998696),(597,8707921674059747000488),(598,136902150979737),(600,1135043461982658740),(601,7859033637662647066764),(602,5111711971772808855189187672096916),(606,1884207),(607,1139531664017686696),(611,106390084357094681826557981),(614,1058457524204880006),(618,1058470169931014317),(621,35063091916325800731099158),(622,70730573000523566361731244),(630,9335174031210683621558),(631,12886147105),(635,16980484143),(643,1058470169796796589),(644,9150404794861318774800),(645,106115221397649),(647,2434136759790973803798492227059736),(648,1139547061408899277),(651,1139536064882999453),(652,1396214294466838550),(653,131951596798041),(655,8744815161660094955674),(661,5821665632541562634455208732065824),(662,810742502202146832),(664,15705358563),(665,16242229475),(666,136355079839911),(667,1058470169796780186),(669,134702188167317),(670,8929246551057766998185),(673,1040432681274720409),(676,1040455772226838663),(679,98531328466168114862940166),(682,1094503917571096749),(683,127558852821201),(688,1040455772025577647),(690,1035927981598785704),(692,13282160193960348811304),(701,120959836307539),(702,1080992019110232232),(704,9150666051479267508390),(706,105563586043937),(707,229),(712,1058470170803470504),(714,1139543762806513837),(715,9187577560622870315190),(718,1062978719843836079),(719,2535581007851665260734022372622370),(722,12987052816778924843040),(728,1139547611097038878),(731,1053900593833893959),(732,1059731987518848873676346228762),(733,1080994218401956012),(734,76473450479738993033724076),(735,1135039063399170220),(737,869298093518168209),(740,1917158),(742,1035927976699158551),(744,126459005214798),(747,93696068076206599713513494),(749,123314123386407213708361757),(750,36574175444400737622622240),(751,10552618576337484054640),(752,55616823408919120069157009),(753,86445058993828788485480470),(754,12654903332112488210463),(755,76473745654662473696542925),(759,139104932995265),(762,26599578080260235488075790),(764,1121523314097250473),(768,10551803340134145040398),(771,3579082724898160984081),(777,1139543212648358057),(778,2028471242300489109506482273075206),(780,13724918087124272185396),(781,8276139231400080858977336694308914),(785,36574286124867380379582496),(788,98967590600800),(791,76473708765689469635887285),(792,9335169527061300125869),(793,1117027414004367540),(795,1135043461982617780),(801,1121528813870096557),(802,1139535513248047272),(803,9335151504415446753448),(804,1116998272918429726),(809,9187577545776241746090),(811,132506654998697),(812,11843354684208932642848),(813,1058441025489723407),(817,1139544311153041589),(818,869290946961080462),(819,133605830926517),(820,1134986279256711183),(821,2398346975798534291481),(822,85772107784223),(825,117570471193471488694116358),(826,14351864145614343323654),(827,702630267856855070),(828,14499438098204019736582),(829,1884256),(830,1058448728917401770),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,3514655),(836,3547451),(837,1139543212178514093),(839,3285257),(840,139104932995102),(841,1134992876326101023),(842,1121528813870317752),(843,3547409),(846,3350805),(847,3514649),(848,3547417),(849,138548935098401),(850,710652844971044110869247524896),(851,3416349),(853,12952453150),(854,3547421),(855,3383583),(858,106114483200145),(859,9187573042176412975271),(860,3547423),(861,279803768576604364068803043350),(862,7121285487297299619964),(863,8412544060560386654376),(864,14499591248083033849922),(865,3187043),(866,1139547611231617208),(868,14462706746241732370438),(870,10884029409635961733186),(871,106114483200153),(872,3350827),(873,101167352111239),(875,8671005642625088069800),(877,9866182799),(878,3579060206902842753046),(879,132506654941329),(881,136352327729185),(883,1292586425543950368),(885,3547447),(887,10551974491763392094230),(890,3350841),(891,86445058993886516537311264),(892,3416379),(894,9150666030035837517881),(895,106114483200033),(896,80273610948675),(898,1026919682631073959),(901,3547457),(902,3187015),(903,139104395853997),(904,76473524293741835720483018),(905,9298275991627162722397),(906,14942313105852063088706),(907,80273610948638),(908,15052993570294320398402),(909,1134992874514653262),(911,106114214764697),(912,12953550881),(913,828762948696735890),(914,2744607),(915,3187027),(918,3383639),(919,131947905556510),(920,3449175),(921,3514711),(923,8929066404872709161106),(924,1139547611231649965),(928,3514721),(929,309521584070576445756839034909),(932,100617059385513),(933,139104396075216),(934,76471679385112646035636248),(935,98967590600782),(938,188022327369750),(939,29319845686869884500394006),(940,106389051186294267465375761),(941,132506990485703),(942,26296350451642499535708185),(943,3579064710499651502097),(944,9298239962829606887517),(945,3416435),(948,139104060121269),(949,3579060201952221806617),(951,1139543212648243401),(952,9298280541962477576307),(953,16644243545),(954,106115489833105),(955,13909241392326823297038),(958,139104395567134),(960,3416445),(961,9297861653862831333457),(964,96718677800160054364004384),(969,1026919683100868776),(970,1080947480969617497),(976,1080943079768596510),(979,128653061865561),(983,1121523862846480534),(988,810742502202212376),(989,10552181678238582693913),(997,15705358383),(1001,8560329691678599667857),(1006,11806208973589243494429),(1010,1139544311152943261),(1013,16644882552),(1020,1058472918575931567),(1022,106115019964449),(1024,1000293334364073784938147889181),(1025,106115557187614),(1035,1085496716571304075),(1038,131951596527640),(1041,9298280542513239957673),(1042,1121528814205984976),(1046,837768498281513018),(1047,1117025214578606248),(1048,864771402066083904),(1049,1425515),(1051,2398328957001978265617),(1052,75264598447103409489789108),(1053,73450914353572713774268550),(1055,80273610948704),(1056,1425487),(1057,1121529913650462901),(1059,26296202859679909463449626),(1061,9187518994583374397504),(1063,133605831123122),(1064,139104395567261),(1065,3189142692455342283396361881810283811928391690),(1066,9187573052624592257192),(1067,1099011915513651410),(1069,1135006073687965820),(1071,12618117935304398225478),(1072,1058472919313989746),(1075,8929061901823173140615),(1076,4612122915974116999197),(1077,63475173277808086433841299),(1078,16107405340),(1079,83569393999950),(1080,10469859356),(1081,26296202859679909463449614),(1083,106115422896285),(1084,767577836237504231018743455772),(1089,9150666051479267565703),(1102,136351924822074),(1105,9298276039463032750258),(1111,849264650346164774728439889952),(1116,1134992873239355453),(1127,9298240006267967332527),(1131,1080949679992348697),(1137,75264524642111064458494120),(1144,8412584596254762442899),(1145,8412584595155720601753),(1146,7890565457472423925014783756255249),(1164,11437526291493953937430),(1166,36572035410387666330664985),(1172,22951780374),(1178,103367622153040725921095702),(1179,8523422707025748263080),(1187,1884273),(1188,1085492868750647441),(1189,16108011694),(1190,2629919),(1191,9187537022175688433839),(1192,9335151512113035116733),(1193,1072112597870639041122626953241),(1194,3449209),(1195,1139543212648333500),(1196,75263749811297729922900116),(1198,1094503917638443206),(1199,36574286124867380446691360),(1200,36574286124865180886564896),(1201,12986944725439260139551),(1202,8892389116445774422186),(1204,3088695),(1205,842273747645841542),(1208,1085496718316134569),(1209,1058448728514674830),(1210,828762948495417479),(1211,1966310),(1212,98416492470406),(1213,8855301932278463569979),(1216,1103511113872875695),(1217,1094477525801844870),(1219,1139539912099848367),(1220,1085497268072161446),(1222,129758144094347),(1223,1085496714558021771),(1224,10551974489564368805902),(1227,126453501517840),(1228,309514328670813196232205615135),(1231,9187564043226314105007),(1233,19647258394216945615552526),(1234,136905372827879),(1236,3121505),(1237,1121530463808848073),(1238,80273610948694),(1239,37783212025555599678210098),(1243,2580767),(1244,1134987379708313724),(1245,36574286156395326617550880),(1246,86446682442475195184496672),(1247,139101174341792),(1248,127005875364010),(1249,138546787590233),(1250,3383607),(1251,36574286084320138514333728),(1256,2810143),(1257,26599578080260235488083990),(1258,132506654998729),(1261,100065961238662),(1262,819735405792378934),(1264,1040432131183337622),(1265,139103523545288),(1266,136351656386614),(1268,1116998272918749241),(1269,139104127639582),(1270,14315123807345938333762),(1273,106114483224733),(1274,1966110),(1276,106115422945453),(1280,8855306444677942870128),(1281,129205167055014),(1282,1062978718233223343),(1283,4464580488031405129753),(1285,1094504467595583658),(1286,9298280537558256320614),(1287,1139547611231748312),(1290,12618009843415447429145),(1294,1094503917570801798),(1295,1884190),(1296,1916958),(1298,9298212941231439749181),(1299,12886327360),(1300,16712015902),(1302,1884246),(1304,76169447853639547732762748),(1306,129204361732238),(1307,11806461178467179749408),(1308,8929061902373466005673),(1309,1035930179346415643),(1312,106115221528733),(1313,16175014089),(1315,11584825526706189361181),(1317,129206173802669),(1318,1116994424628682904),(1321,1121528813870399705),(1322,1116998273120780461),(1323,9298226470177633411228),(1324,163425615864559321056148537350),(1325,102816753819802),(1327,3121463),(1328,102816082665614),(1329,871585959133831136440144814112),(1330,4685689757393953241241532473016346),(1331,9298280542513307254996),(1333,5756032712776511356943),(1334,1135043453391888414),(1336,15436562490),(1337,6272586602632224104499),(1338,132506990510224),(1341,1139543212648317098),(1342,819754099772031030),(1343,129205167054990),(1344,1139544862318485724),(1346,16913318012),(1347,1062978718233125037),(1348,103915594293390),(1349,11585073225236054728730),(1350,134706416476306),(1352,1085497268072218825),(1353,131947905556497),(1354,9335137998015349522633),(1355,1134973634403524686),(1356,16108011550),(1358,1414234198319259698),(1359,1053944579131539622),(1360,7084252354570109820987),(1364,100059182276633),(1365,13872496542762007986201),(1366,1116991675178483801),(1367,12953493664),(1368,1115169304938632429110081844723050369817632774),(1369,1094477526070542490),(1371,136355548889177),(1372,9335137998015148269772),(1374,1026919682832433320),(1375,12987016787981636993041),(1376,12885540897),(1380,10551929440923711389721),(1381,1094498968359362743),(1383,309504657042854804172140847118),(1385,1292566082363932698),(1387,16926990841650492131688462),(1388,990907380299948189),(1390,136905372786896),(1391,29319698144468883111936022),(1392,869298094524833945),(1393,16174940265),(1394,129204361502859),(1396,105563317608481),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,75264635322574957228515506),(1401,10551803340134145040406),(1402,1135043461780512846),(1403,1080925489730166817),(1404,125359158263965),(1405,129207784300683),(1406,1589839395724034140),(1407,102816284008587),(1408,16926990841650492131721238),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,26599578080272879938953242),(1412,10551893412126692425745),(1413,1094503914618151051),(1414,106114214789273),(1415,1085494518957400233),(1416,12987052816778052313120),(1417,103916131229862),(1418,869297543762387097),(1420,127005942538415),(1421,10551929453568162258970),(1424,55616380669045303061651592),(1425,56825306493165181198278796),(1429,1589839395187032124),(1430,1040455771018903687),(1432,9187564043223428407462),(1433,1121529913046130869),(1435,1094503917638443208),(1436,127558852821192),(1437,1121530463808970968),(1438,9335174031210750705864),(1439,12886081569),(1440,1121529911972389045),(1441,1035933474257379361),(1442,7084207325725359611937),(1443,9298276039463033012434),(1445,9298280542513306992820),(1446,37782916796570231252451357),(1447,11437373169657520209951),(1448,139104530301141),(1449,100059920646177),(1451,71031291808897980798419078),(1453,1117025214511497389),(1457,15436611648),(1459,8633913992245572591751),(1461,11584848044703789326362),(1464,9335137998015013806255),(1465,96218677207186),(1466,127558852821209),(1467,86749319824808420141703193),(1469,8296213655892576140887563882962958),(1470,128655746220065),(1471,1121528813870399688),(1472,132506923630765),(1473,1139543212648267957),(1475,103366643630131),(1476,1135034663405846640),(1478,1121521666105114777),(1480,11806461196059701379097),(1481,73450656103665879947215002),(1482,86441775126610894857117713),(1483,1085494518957547718),(1484,571996609764109550677863374870),(1485,136901480013993),(1486,139101174235293),(1488,16175169737),(1490,7121262959953581621264),(1491,869289297358094432),(1492,124807523049625),(1493,12886179873),(1494,139104396075209),(1495,11806479192865622065184),(1496,1139547610493149365),(1497,1139547609687875765),(1498,8929070911221921120426),(1499,3579060207452397232153),(1500,16175169617),(1501,1121529912375042229),(1502,1121515068766740661),(1503,475421870977296535680889659425),(1505,96722736381154319414001696),(1506,1139539913106366621),(1508,12618117929806504124441),(1509,14564253847),(1510,1139547061341741273),(1514,133605830877331),(1515,5050916748228279694518374927654944),(1516,139104597278893),(1518,127005338247303),(1519,842269349062525062),(1520,1121530462130856089),(1522,96720965439677298989531168),(1523,1121529911972421813),(1524,14020088512500852293692),(1525,10551929453568162258958),(1526,1121529913046376658),(1527,139101174431917),(1528,1085494518957334697),(1529,1085481872359006368),(1532,12987052816778589241376),(1534,1121523315305160857),(1536,309521584070535900715876286496),(1537,1139543212648104124),(1538,16913350780),(1541,824254950485975175),(1543,116009685147786),(1545,15704965174),(1548,6714966154390892969998),(1550,1058448728716075162),(1552,1094503917571096746),(1553,14020088505352482938909),(1554,1139543212178514109),(1555,9187505475537685831852),(1556,123615100291544634567647238),(1559,1049465169229766826),(1560,102816485294234),(1561,15436529718),(1562,106115020071065),(1563,10551893412126692392977),(1568,16107618358),(1570,96218408689799),(1571,1058442130236776587),(1572,7121294492848293650486),(1573,1121515066753458342),(1574,73450582312183234219262006),(1576,127005338452137),(1577,7121294495598012334134),(1578,8929264559408224190609),(1579,71636972226331059042861204),(1580,1932097572362125344),(1582,571996609764109550677930729494),(1584,10201784459),(1585,98416425255046),(1586,8966135548799832473746),(1587,1040432681274695830),(1588,788210208669253766),(1589,1085495065290580110),(1590,11806208973588706598929),(1591,1135039063399309484),(1592,6272586602631016144947),(1595,1121528814138876077),(1602,123616354638624696568184866),(1603,102265051004955),(1604,12617969311018801094687),(1605,106114214731921),(1607,1080966175620202523),(1608,131953609793590),(1609,98967590600734),(1610,12987070831177165439005),(1614,102816082641051),(1615,842269349196734603),(1619,824256600088977543),(1620,9298276039463032791218),(1622,1135039612953886892),(1623,102816283992218),(1624,1116998273120755879),(1625,127008760971398),(1629,101716571013289),(1631,1139547061341700269),(1632,1139539913509134509),(1633,1139539913509036205),(1634,842269349196808334),(1635,139104396075240),(1636,12986944725439192760337),(1639,105565397712943),(1641,1139547611231781052),(1643,1058470170803527855),(1645,15504023778),(1646,113643639274792352479641625),(1647,1058448729185837225),(1648,136902151053472),(1652,76171219011303095642980518),(1653,127008761045127),(1654,96218610016391),(1656,788210208870621214),(1657,8560036900521772703815),(1660,284752505349182113926925770781),(1664,869298643206905886),(1665,1085496717980590253),(1667,16644915320),(1668,8670996634326321660046),(1669,14295900304),(1670,9187505471138766872729),(1671,130303873360038),(1673,8929070911222122463402),(1678,1292581477406097430),(1680,102264782405655),(1681,1121530462198112440),(1683,136905372598441),(1685,1139544861445783740),(1687,9187573052624927580329),(1688,1139544862318485692),(1690,128104850071694),(1691,96721149956649937485103136),(1692,9150666051479267565734),(1695,1121502422637977753),(1696,819718359335002163),(1697,132506923409578),(1698,16309420259),(1699,100059182276625),(1702,14564303000),(1703,37783211921949165929889821),(1704,8597209658031483486350),(1706,1134986279256858705),(1707,702640713217220636),(1708,75264155684704996470218931),(1711,133604757184693),(1714,1974501),(1715,1135033558256771143),(1718,5801155429879026014521381324292113),(1721,9187523493234663153830),(1722,9334921799940508549150),(1732,129205234262191),(1733,15705047104),(1734,129204361732262),(1736,8412584596256037658792),(1742,68725718106141),(1747,124806650757288),(1748,8412557571359201657000),(1750,9298249016208954138736),(1753,9150404784419448447030),(1755,123615100178952994481725446),(1771,1040432681274720431),(1774,1425438),(1775,1058472918575866025),(1777,11437499272096421175318),(1779,1121521114201645228),(1787,1121529912375124149),(1789,1035926881885814886),(1792,11437373169657520111647),(1797,1139544311555645621),(1798,11806208974138932191257),(1801,786479),(1803,134702725259445),(1808,1916975),(1811,1099011913835569335),(1813,1067480117562171565),(1818,122408351372412926619615298),(1821,123315045737123898500644930),(1827,6863017558368784269427),(1830,846779546430816403),(1832,123617129618052973334986786),(1836,11437274089915626496022),(1840,127008760971407),(1847,1917014),(1852,1121530463808970936),(1857,11745411087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90e23a86e7186d 0x210a135ca0b0071 0x1c6c4af428d8a5e 0xb0c01c429395ea) (w 0xb2616480388587 0xe218ec6210071 0x181401c437b8c4a 0xe6e3048038870f)) (q (w 0x18ca1d3c52f0071 0x260c01c43cb8be2 0x7be2f881ee87f3 0xe2211c5ff0071) (w 0x17f401c44258c06 0xb5e2f882d688ef 0xe2251c61d0071 0x125401c44918922))) (q (q (w 0xb361668038892b 0xe216ac5f105a9 0xb3c01c44b78c3e 0x135e35b8038859f) (w 0x14ca26cc5f11519 0x17c4533452f8be2 0x14e656580388a67 0xe22a2cb470071)) (q (w 0x257401c454d9682 0x157642780388ab7 0xe22b3cb510071 0x17c41f9457f8e22) (w 0x16665dd803887e7 0xe22cbc5970071 0x32a401c45a1989a 0x176645180388b83)))) (q (q (q (w 0x10aa2fecb370071 0x17c46d6442b8be2 0x180e66980388bff 0xe2302c5f11045) (w 0x2f9c01c46099c4e 0x185e63280388c17 0xe230ecb3d0071 0x1b1401c461f9c16)) (q (w 0x189659980388c43 0xe2276c4ed0071 0x34bc01c46279842 0xb601680388c67) (w 0xe231ac5f11769 0xb4c01c40e781ce 0x199e333803885a7 0x18c22aac5550071))) (q (q (w 0x215c01c46318be2 0x18be2f8862e8d6f 0xe22cac5f10b29 0x17c429e44a7894e) (w 0x1b162f88a388a7b 0x1442363cbd50071 0x2e4c01c45118be2 0x1b8655980388d97)) (q (w 0xe2373c5f11a25 0x37dc01c4711941e 0x1dee2f88c548e8f 0xe222cc4590071) (w 0x357c01c41cd839a 0xa6614c80388fbf 0xe2411c5f11695 0x17c439b431b8636))))) (q (q (q (q (w 0x20a65f680388e6f 0xe239cc7390071 0x198c01c48399072 0x1f963f280388cc7) (w 0xe2421c8430071 0x39401c484f90aa 0x10d621a803881cb 0xe242ac5f110cd)) (q (w 0x20ec01c41238246 0x215e58580389077 0xe2432ca1d0071 0xfbc01c42338466) (w 0xc06180803887df 0x222033c0670071 0x351401c40898be2 0x2e605c803890cf))) (q (q (w 0xa4a01cc28d0071 0x14243cd428d8be2 0xbe406b83168527 0x156218bc1e903ca) (w 0x14263c98da70a82 0xf5a2a0c97b1151 0x20ea2acc5ef08ae 0x17222f8c2470e6e)) (q (w 0x229a41dc0bb0ad6 0x337243ac89b0b96 0x67c40c489192aa 0x134c57648a38fea) (w 0x2aa43de426784ce 0x20140cf88849157 0x21f41dd8774916b 0x22d43f048bb96a6)))) (q (q (q (w 0x1e5a45dc8bb116b 0x21f245dc8bb1a8e 0xbdc1af48bf96a6 0x27cc5868a7c86bf) (w 0x22fc45a8197186a 0x22fe2438386916b 0x18fa455c8b51155 0xe9c46748b58c1a)) (q (w 0x1ce461286029187 0x23ae2da81eb0c07 0x26ea345c1eb0d15 0x940368d0709a2) (w 0x11a44a485630336 0x32fc135870f0bd2 0x2f641dc82650c1a 0xc0c345867106d6))) (q (q (w 0x180c2da856703d6 0x15ea0cdc5b503d6 0x29ec2e443b9827e 0x19c432182650a5e) (w 0x15ee0cd85b50d16 0x9d41e64603997e 0x1c2c01d82350652 0xacc34483670dd6)) (q (w 0x2a240908024846b 0x16541818bab0efa 0x15ec2158603077e 0x9d60cd82b303de) (w 0xca45ec860d0c79 0x20cc3bc8939184a 0xdf40f58275046a 0x16d42f48563075e)))))) (q (q (q (q (q (w 0x362c0cd857b0856 0xebc43a819b0b2a 0x8d60cd857b0856 0x180c2da82650861) (w 0x66c2bd842b046a 0x178c001852a84eb 0xebc1be877d0222 0x8d44a8860d077e)) (q (w 0xec2bd842b03d6 0x940cd859504ea 0x174c16f41eb8606 0x7aa11ac3030076) (w 0xefc13a82351756 0x66c2ca857b0856 0x8d63ad8b9683d7 0x207c4568cf90ff5))) (q (q (w 0x1de43208d0684eb 0xefe4f48d36875f 0x2cfa1e6c5a30cc1 0x67c3f8452b8ffa) (w 0x3022bdc905102a 0x14344a483fb008e 0x3060068077008f 0x19b2229c5b308a5)) (q (w 0x1214229857b0182 0x2eac09488bb03d6 0x11c0dc40c18a2a 0x114c03b80c11022) (w 0x4a445d81eb0af6 0x3428a8bab090a 0x20fc0d48012808f 0x1de2b887108027)))) (q (q (q (w 0x35d2060cb0d1925 0x6e61ed89bf161a 0x14ec07e80db0255 0x222a06dc4b905fe) (w 0x27440c840fd8b9e 0x1a04393808b019e 0x43c38c89ed1852 0x2a5444a40cf8216)) (q (w 0x33c24c84fd07f6 0x2c44293843f08d2 0x21fc41388870b4a 0xf7c01288891156) (w 0x8d41fd40cf874e 0xe9c1ef85a70ace 0x158c1f885fc846b 0x183411a863b0a8a))) (q (q (w 0x255426084870d6e 0x33c39d873f0e5a 0xe9c032889313ca 0x223c07e80251112) (w 0x26aa067c87b0b8a 0x169c30e84a30ede 0x33e067888485ff 0x35c0048d03041d)) (q (w 0x12442ae86b70c2e 0x32441ef856d07f6 0xe9c430855b0452 0x33c1fe84051116) (w 0xb5a067c0251112 0xddc0c282f301b2 0x8a617882d4841f 0x1492146c28d11d9))))) (q (q (q (q (w 0x24443d98d550366 0x2b740f785568367 0x7ba16bc56b12ae 0xa441458e61047a) (w 0xb5c32188e285e3 0xbc455e42d79aca 0x114e1a482f38412 0x12662348a0d1711)) (q (w 0x2fc225cc94f03dd 0x336a29dc97103de 0x1344683453f8a7e 0x11541fd454580da) (w 0x21bc46f44e389c6 0x157666782d88ab7 0xbca188c3110f45 0x7bc73042f38a7e))) (q (q (w 0x15b61458291048e 0x290c56e8d0b09c5 0xd046f389368af7 0x22e229fc53f0696) (w 0x1dc22d1ca250b96 0x14ca2d9cb7f14a6 0x231a2f1c3f10ae2 0x28da2fec3991542)) (q (w 0x13442ee46038cb2 0x270c4a2463d8652 0x17f41cc88968c87 0x17962f284c28733) (w 0x1c5a2fec3270665 0x1b3c55e40138026 0x161c1fd46598b0e 0x1a2e2c389e287f7)))) (q (q (q (w 0x3a008c5870021 0x161c005400f8b0e 0x1c462c38ab88017 0x2e32393c58715f1) (w 0x161c28b475b8b0e 0x1dc62c387928a2f 0x36423bec5871b51 0x161c30e47938b0e)) (q (w 0x12ae2c384aa8c3b 0x80214ec5870539 0x161c35f42018b0e 0x129e2c384a68d7f) (w 0x1b2a05ec5870179 0x161c68446cb8b0e 0x1ff62c38d0c8fe3 0x34aa40ac5871291))) (q (q (w 0x161c61348338b0e 0x1be2c3806e90c3 0x1102189c5870625 0x161c26e44418b0e) (w 0x1c162c3870489bb 0xaa1cec5870739 0x161c21a402b8b0e 0x22262c38956886b)) (q (w 0x238a45cc58711e5 0x161c47848bb8b0e 0xdfe2c3837e91c7 0x8d205cc5870171) (w 0x161c17f42358b0e 0x23c62c38d5085ff 0x138a229c58708a5 0x161c2bd44e38b0e))))))) (q (q (q (q (q (q (w 0x341c2a286408af7 0x24622c3c73f12aa 0x9ec4844107820e 0x23ce306839a84f7) (w 0x10fc08e84a5023d 0x12543ef8184894b 0x30d406047df82a6 0x6ea060c1bf0d9e)) (q (w 0x172c46440af815e 0x30d458686588377 0x6ac0d288b10f86 0x30d432c48fd832e) (w 0x293452046598e3e 0x119a482cc770e3f 0x21423a8b950e4a 0x2321f1c3e307c2))) (q (q (w 0x15bc2f48c510b16 0x1dd428583b30496 0x1f0c48283e30f3a 0x6ec46983030cb2) (w 0x1bc6c4408d9192 0x1c0c396892880df 0x236a1f1c1031c1a 0xf8c1be83851112)) (q (w 0x234c4b8806f1132 0x1be04688b10376 0xf941f0849b1195 0x1c9c0a9818487c7) (w 0x1b7c38080f108cf 0x1e74124820b037a 0x1e404281510522 0x1f0c47e88c907c6)))) (q (q (q (w 0x1be0dd88d300de 0xbdc51b845711b1 0x1cd43f8870b077a 0x44424d875500f2) (w 0x1bc1be88cb12e2 0xf8447e808d1162 0x23340dd88d307ca 0x2bcc53f889880df)) (q (w 0x1d5403c87350d72 0xf941f081110936 0x1bc3f3819f1196 0x1be46681bb11a6) (w 0x232403785d310c5 0x156463b886080df 0x28dc1be8888811b 0xef63c98d8885ef))) (q (q (w 0x202a1f1c0b310c5 0x173c464406f80de 0x1be037845791a2 0x149a24dc46915c5) (w 0x1cb439d876d0446 0xf941f084d10982 0x142e2e788d08447 0x162e1f283e110bd)) (q (w 0x232403785c511a9 0x3144382858080df 0x91c276861f1982 0x23222c0c3a71186) (w 0x2a1a30fc8d50b8a 0xe9c4cf47018b56 0x21fc1f188c90a16 0x234a285c61f00de))))) (q (q (q (q (w 0x115a0ddc50b0376 0x187c111831f1632 0x233440588cb0356 0x1bc43f81291162) (w 0x6ec46c422387c6 0x171c46a41bb8446 0xd34633869510c6 0x132426988d90f86)) (q (w 0x24a4260858b01fe 0x21fc1f283e11196 0xe0c523422380de 0x1d94399822287c3) (w 0xf941f382ad0bf6 0x6ee22b88cd0376 0xf8e35c8e830325 0x3fc1f187350445))) (q (q (w 0x202c0d581bb13c2 0x82446681291162 0x2cc431806f10fe 0x56c0e8406f88ae) (w 0x2ce1038afb16ae 0x6ee4888033116d 0x72406886810789 0x321c232808b011e)) (q (w 0x2fac7008b4f0222 0x346037802d1636 0x2bcc06684cb0575 0x7c64a85051a9e) (w 0x225443d88850fc2 0xb40688887104e 0x2714396874100de 0xf3c38187090d5e)))) (q (q (q (w 0x1341cc83011756 0x170406b80e6819b 0x2344b883a71a06 0x223c445888d046a) (w 0x22042e285cf0b96 0x174c42e80d18252 0x262073c1291102 0x10e410583db0386)) (q (w 0x189c145828f04da 0xc11e856504d6 0x72609481e3149a 0xa42111c3a91c99) (w 0x26c365426b83fe 0xaee40a85ea8137 0xe662b9834b1045 0xfea10fc21f1151))) (q (q (w 0x99414e43a98c5a 0x33841ed8565155e 0x9a14ec129011a 0x421e2c197095a) (w 0x2b945ee8c690766 0x1e432d87750422 0x30dc0c98c8f0f5a 0xa2a108c5c5031e)) (q (w 0xc7c0f883d7153a 0x1be43428de3061a 0xd9410886b10d66 0x4a42e2888f0566) (w 0x223c088804c87cb 0x4aa1f3c1290b8a 0x219427881f10a32 0xe43428ceb0b22)))))) (q (q (q (q (q (w 0xf9435988670c66 0x223c1e283e70422 0xd9409485c51216 0x482108c9f512ee) (w 0x8f4095828f055a 0x1d3c01283c589e2 0x219c31980390b22 0xa1a1f2c88112ee)) (q (w 0xbc414781f100f2 0x18143a74287847a 0x21841eb83b30776 0xbc414388dc85e3) (w 0xf941598175190e 0x4a44bb82111102 0x78c36b421186ca 0xf96569818e85e3))) (q (q (w 0x15dc14bc3a7052d 0xf9e0158059097a 0xd2c1018d730abd 0x349c4bb42038ae6) (w 0x91c26b828a88af 0x1f72260c1e319be 0x88c3b841ad835a 0xddc1bc8cc517be)) (q (w 0x2e41bd86b68447 0xde6260824a8173 0x3642c98c570199 0x77c11e84d5063e) (w 0x152406b865107f2 0x12dc1fd812b0ae2 0x10dc27484f109ea 0xe9c41c859715f6)))) (q (q (q (w 0x6dc47b40cd89da 0xfec25b839a81af 0x20bc5d0852f059e 0x13c4104820703a2) (w 0x1c046818d8d086e 0x6de2d581e3131e 0x34dc18f857b0ca1 0x1b4485808d0ad6)) (q (w 0x1c0c00185c50cf6 0x227c0a28b090d5e 0x237c3d188110fda 0x13543338628840f) (w 0x4441eb8181074e 0x13458c8885077e 0x20443f6889f028a 0x242c4b886af0e06))) (q (q (w 0x1b433d88df0b8a 0x18a467c81c88303 0x34dc0d8834f110a 0x9cc026831f0fba) (w 0x25c43f6889f1022 0xc46f85c51216 0xc0c0806d0cf6 0x51458486af0e06)) (q (w 0x237c40887ed113e 0x60624287a3040e 0x24c451d84d115dd 0x114c36241b18b9e) (w 0x1eb2103c1e50006 0xefe2e28c8f0ebe 0x27d41df85c5156d 0xb64099812e877f))))) (q (q (q (q (w 0x1c2c33a88810252 0x1fc03d81110216 0x2afc5778b050e8a 0x1e7c47688e909a2) (w 0x238441a889b190e 0x1344fa8977077e 0x6040018273090a 0x1c3a03dc06f006e)) (q (w 0x25c425583cb1a16 0xe5c5408b83046a 0xe5e2ea85cb0a8a 0x1d7c27d87130362) (w 0x9140a284750c0e 0x22b440f87fb0f62 0x6040018485009a 0x29b44dd43bf80f6))) (q (q (w 0x17a453a85630a22 0x169c5a6882088a7 0x206401684530b36 0x121403d88070fb2) (w 0x12ae0c0804d09a2 0x15c4f0833f0a11 0x15e10481b718ce 0x21ea25bc7e10fea)) (q (w 0x12dc300887500ae 0x21461b81b101fe 0x15e2e58003009a 0xb6407f838314c9) (w 0x1e5c37781450363 0x15c3cc878d0f52 0x172c2e784ab06e2 0x121429387450d72)))) (q (q (q (w 0x134403d800304e6 0x15e02683bf0302 0x2c1c4e981b10f2d 0x9cc2e7845f0f52) (w 0x11d43cc878f028a 0x134402b81b19aae 0xc242804d077e 0x2ac42d240578302)) (q (w 0x16e434387410c02 0x220409488b30266 0x3fc088810f0216 0x203441a88e1009a) (w 0x1bc64387e91136 0xefe3a585c885b3 0x19bc2f9837d06d1 0x107c000860d091e))) (q (q (w 0x1c741df85470816 0xfb436087510e52 0x169427d84ff0e2a 0x1cc439d84c314c6) (w 0x1acc35786f912aa 0xb640c789d30d62 0x1214234847908fa 0x2034470807b0baa)) (q (w 0x1e7c64387e91136 0x60402b88ed09a2 0x16e203dc06f009a 0x220409488b30266) (w 0x2c143a080ff0222 0x23b4268807b0a4e 0x15c406889b190e 0x15e0c08485009a)))))))) (q (q (q (q (q (q (q (w 0x4a415683e11165 0x2c6c07f88810632 0x1ee35c86890dde 0x149426482630e35) (w 0x350430c41338a4e 0x7c30682e317c2 0x6cc3b3838f0cbe 0x132c28e82630e2a)) (q (w 0x20d447086390992 0x1bc3cf847d08f2 0x98c2f3875a85b3 0x325429188ef09f6) (w 0x1fa4099846905b2 0x82c36d81d08267 0x16bc1cf828b051e 0x1d3c05d82d9847a))) (q (q (w 0x132438d81ed17fa 0x23a42938525128e 0x1d143c38133006e 0x226c3f48c8700f6) (w 0xc242804d101a 0x77203dc0570302 0x20c2e28bfd05b2 0x4ce00182d112ee)) (q (w 0x19a42828a6b0ced 0x4cc2e2876085b3 0xdc29385250992 0x31dc1254133890a) (w 0x2a14171c69506a6 0x1fd21c7c0ab180a 0xe3c28287f305c6 0x149c2e584c90156)))) (q (q (q (w 0x24aa171c7830b9e 0xb5c6fd852f1a06 0xc05582d10246 0x13240d8852685af) (w 0x1342e585cf05ae 0x15c0c08003090a 0x121427d82e300f6 0x15c03d81330006)) (q (w 0x1c3c29641b18302 0x265a16bc0ab05a2 0x6cc611859b104a 0x355c23a879905ae) (w 0x148c29284c908d2 0x12143c381330362 0x4ce03d80570302 0x2c6c07f8319024d))) (q (q (w 0x5143778601055a 0x1e3c3c887a5003e 0x355c23a8d550f32 0x214c29341b180de) (w 0x1f8c3ed8191029a 0x141433b85010fde 0x6c429282d90596 0x15c0c08485009a)) (q (w 0x1bc09986b900f6 0x87434680408323 0x43c05480a70cf2 0x30dc22380cb029a) (w 0x1e340c580851612 0x1f643f787e30fb6 0x1a5c35c807b0236 0x14940c886550266))))) (q (q (q (q (w 0x121429384cb099e 0x106037804d0302 0x22c3c887a50629 0x1804584810f0216) (w 0x22e03781450dde 0x20ac04e808516f5 0x1bc04588a10f32 0x4a414f88088117)) (q (w 0xacc15888050d06 0x1722065c8130ffe 0x8dc13882f30b06 0xc341b3880504aa) (w 0x6401e801b0196 0x59434080a9014e 0x9cc0a3814902c6 0x13ec09182d10006))) (q (q (w 0x1bc36887ff100e 0xda412b836c8033 0x204c3ff80cb0d06 0x206c2ca8808807b) (w 0x85415382a31926 0x2a2c355403d807a 0x2a463681671012 0xb4400c8219007a)) (q (w 0x6640384fb0246 0xdb41c585cb046d 0x1a040a382b706d2 0x1b4400c807d0102) (w 0x1ffc409878f013a 0x104281808b100e 0x149426484fb0246 0x9cc242804d0a4e)))) (q (q (q (w 0x1ec02b81810006 0x1bac34b86b90e16 0x1bc0c881330d12 0x1d6c34585e68033) (w 0xa9423a82d709c2 0x6040c8801908d2 0xf8200cc07b00ae 0x4a418c879b055a)) (q (w 0x180458d80ff024e 0x1e3c3c681450dde 0xd34633403d8f32 0x3fc43d8a3b0083) (w 0x30dc5f586010b9e 0x14ca03ec0851612 0x331c2bd8add1a16 0x27d45108a29005a))) (q (q (w 0x1ec001807d143e 0x1d1435c8689007a 0x12140c080570032 0x1043f0407d809a) (w 0x2fac2e78a3b01fe 0x1f640428b09186e 0x1ae4344803d00fa 0x15c03d80190e8a)) (q (w 0x121402680030302 0xf66b687d88033 0x21461b86011a41 0x1e8418f83428083) (w 0xea02bcc6d0fba 0x174c4fa8a21053a 0x173c4de80571012 0x134c29387450e16)))))) (q (q (q (q (q (w 0x204440387b708ea 0x13437b803d0082 0x15e00c81c5090a 0x1eda03dc4d30a4d) (w 0x1f6408880d0eb2 0x1b401d808d1215 0x242a040c5d30b8a 0x34dc154831f0686)) (q (w 0x241c04088b7033a 0x13404285cf00f6 0xa8c07581688117 0x31b419880a3053e) (w 0x1c0c35886a70706 0x19ea051c06f0d5e 0x51405188b70102 0x11b441e8903113e))) (q (q (w 0x1c0c045847508e2 0xd72040c6af0e76 0x25c463b862b0a7e 0x2cec34a87d7011a) (w 0x141401d87cf0f2a 0x172c2e284c901ae 0x149c29285cf0ba6 0x1f404087c908ea)) (q (w 0x6402b86af0e76 0x22ca040c04d090a 0x11f447780a30bde 0x1ec1528c9508f2) (w 0x238441a889b190e 0x20446f886f0f8a 0x1cec00c8485009a 0x1ed2040c0570d5e)))) (q (q (q (w 0x2043f68d5700f6 0x13402b86af0e76 0x34da02bc019090a 0x2aaa040c8b70672) (w 0xcbc15682b311e6 0x2040948885123a 0x2c0c3bb8703090e 0x243c04281450d5e)) (q (w 0x237c44f87ed0342 0x41402b877300f6 0x134242801900fa 0x22e22f89d28103) (w 0x237c44f87ed028a 0x153a053c04d020a 0x41c19783af0052 0x1c3409488810e96))) (q (q (w 0x274c4f688b30d0a 0x13fc05186b30d72 0x226c64386f711da 0x11e423e88e1106a) (w 0x11d41268a631aae 0x2042348037014e 0x1214026807d020a 0x1bc00c80570ee6)) (q (w 0xb42d3845280fb 0x204423a881f1442 0xb43a189f51042 0x104403881f1022) (w 0x1d1435c86f7007a 0x15c3b98485009a 0x33243e2403d8032 0x1dcc01e807d0f92))))) (q (q (q (q (w 0xf600c848500ae 0x414582808b0099 0x1e643c7878d028a 0x1e8c3cf83110f16) (w 0x1342428019007a 0xf4419a8c84807b 0x1060e383310eba 0x244c45e85db0706)) (q (w 0x1bc2f78add108a 0x15c56e893280af 0x1cc422f834680af 0x1504020407d8d66) (w 0x176c44781290aba 0x15c496884d1236 0x11bc23984690b9e 0x1cec64a85230e06))) (q (q (w 0x1bc026807d0d5e 0x1cbc34888208083 0x229456e88a880af 0x325402b80410b9e) (w 0x11cc23486af0e76 0x173c56e8a3a8083 0x20602688071592 0x1e04611859b061d)) (q (w 0x15c2828c950e7a 0x1042ef80810332 0x1062398469009a 0x1fdc2e78add0fe5) (w 0x10623984690082 0x2b7402bc5cf0f99 0x11a423980410fa2 0x8c45b587c08083)))) (q (q (q (w 0x180409881510252 0x1ed43db814515e6 0x17bc410408b8f7e 0x166c0d68b4d1012) (w 0x287c1a189a5063e 0x1d1435c870b0332 0x3ec43d40a38a4e 0xa443e9834303e2)) (q (w 0x28ec01d80790ad6 0x99c2e781930906 0x201c6908081160a 0x22c375803d009a) (w 0x149c3a286b90d12 0xc7c43c40818082 0xa441a181f10412 0x64c51d803b00f2))) (q (q (w 0x41458282670b9e 0x22c04080a30fb2 0x1a2437586b9009a 0x20602085270e8a) (w 0x1ae404085c50bbd 0x10602085270e8a 0x206293837113e9 0x26b2045c1c30959)) (q (w 0x29fa051c5a10d8e 0x18d2053cbeb00f2 0x242a054c3ad0482 0x32e3fb881b033e) (w 0x19aa075c9e10075 0x40c0ba88c10a82 0x3ee454881b11ae 0x2802083c08b0031))))))) (q (q (q (q (q (q (w 0xf40e18c8b137e 0x3ee09f80fb0fa2 0x3ec4a0801f1215 0x1fdc40d891b109a) (w 0x56c0a988a90566 0x2c6c47d40fb80de 0x6d41f086fb0d0e 0x206c09f80fb1182)) (q (w 0x22a415981530fee 0x2ea07dc88f02b6 0x3ea072c97701ca 0x25dc07180dd13c2) (w 0x4d2071c0e501e6 0x4aa072c06f11ea 0x241fc80fb90ce 0x3ea085c495001a))) (q (q (w 0x9bc2c940fb892a 0x135411e84e90312 0x25dc31981dd109e 0x7c3fb80f30106) (w 0x213421184a31282 0x242c47480e31236 0xab408588a91036 0x1bc07d80d90592)) (q (w 0x48c43383868247 0x1d4c2b44123892a 0x18ec72883ff065a 0x1db412984c50c7e) (w 0x1ba44e281dd0e66 0x7c401d830d03fe 0xb4c659860d00b2 0x2adc2e7892d10ce)))) (q (q (q (w 0x223c0888123127e 0x3ec15682cf0592 0x23a448d884d0012 0x3ee085881b11f6) (w 0x772085c22907ad 0x42c16289f91bbe 0xc07d81ef0a5e 0x774467802a8247)) (q (w 0xc16289f90066 0xcbc3e881230216 0xc0c07d831f0dfa 0x19140c2410b927e) (w 0x65c06584fb1182 0x2fac290896303fe 0x164232845f0076 0x17fc2b18c5d0abe))) (q (q (w 0x18fc320892d07fa 0x1d043b68935098a 0x1ba44e286870e66 0x24fc55b810b169e) (w 0x36415680fb01c6 0x206c088890b11d2 0x118403d410b91f6 0x1f440138991068e)) (q (w 0x1d0439986871036 0x186c4cc88a88247 0x151c04185cb14fe 0xaac10a81d90426) (w 0x1a0414882310daa 0x23c01d81510cea 0xf3c12d804f00f2 0x211c439825d186e))))) (q (q (q (q (w 0x30c00481ab07a6 0x242c47480fb109a 0x1ba434381110606 0x271438186e50ec6) (w 0x1bc47d881b169e 0x1eb40d48c368187 0x30c46081230116 0x23a45a786e90d0e)) (q (w 0x23ec40d81111216 0x110411440c38c72 0x2fac03c8d3507ae 0x1b340fc41238606) (w 0x101c2028489087e 0x32242918527042e 0x1cc439d830d098a 0x48c35986af0d0a))) (q (q (w 0x444156891b0dba 0x48e0378273063e 0x5ec065822908cd 0x4ce06c80fb032e) (w 0x48e47d81231081 0x29843bd85530241 0x24b401b857303ba 0x23ec16285cf0102)) (q (w 0x230419387d10006 0x23a4485881b0246 0xab408580c301f6 0x1fdc0398b22826b) (w 0x20cc01b8941003e 0x4d445482290102 0x230419387d10eb6 0x132421781330246)))) (q (q (q (w 0x30c18f864f0c9a 0x246c42683030216 0x36415680fb01c6 0x206c48588fb11d2) (w 0x86c3e8410b80de 0x48e48581ab11f6 0xc13082f312ed 0xb0446081338246)) (q (w 0x206c085888f0252 0x3463180fb11d2 0x1641b9410b8012 0x68c19941358106) (w 0xbd416a41478206 0x51a0a4c0fb0216 0x2c344714163864e 0x2ea0b3c1bf15c2))) (q (q (w 0x3ce07180f3084e 0x4d6071813511d1 0x29fc2fb85290241 0x1ac44bb80bb0ec6) (w 0x16401d815117d6 0x5ec47d881b11d2 0x25ac1b7860d111e 0x3cc09a82ad0216)) (q (w 0x3ce07d800d0012 0x206c07d813311d1 0xbd4004800d18c6 0x52409488c10216) (w 0x164075400d81e6 0x118c4c840eb92ee 0x4a4447808100fa 0x48c28d81a51182)))))) (q (q (q (q (q (w 0x23ec40d88e90fa2 0x2f140ee410b9216 0x26dc1f041218a2a 0x118c04041238dde) (w 0x4441d881ab0326 0x118c21984c48267 0x444040813588be 0xd541a781dc8103)) (q (w 0x223c08980ea8293 0x1bfc0a4816681d7 0x23a409980811182 0x42c48588fb1036) (w 0x76c71a82428267 0x7740de82530f5a 0x10dc1fd8959096a 0x25042f1872709f2))) (q (q (w 0x6ac5fe891b109a 0x526037890b1182 0x122090c1ed0241 0x38409c8137037a) (w 0xc9419081210292 0xc7c0b386511182 0x2adc5fe84cf0186 0x2407881330992)) (q (w 0x42c48588e901c6 0x22a415980bb12ee 0x23ec08880fb01e6 0x41c55b40499036) (w 0x32c09180811182 0xacc08880490fee 0x23ec40d88a911d2 0x3ec079810b1216)))) (q (q (q (w 0x36085800d01d6 0x19fa002c06f0009 0x1bc340404980de 0x32e03783ec8187) (w 0x27b2070c06f0e29 0x1bc38c40e380de 0x3ce037867481d7 0x167a07dc06f0cf1)) (q (w 0x1bc614410780de 0x59e0378db68267 0x38ea0b4c06f1c69 0x1bc00f417580de) (w 0x6060378672803f 0xbb20c5c06f14b1 0x1bc086419180de 0x276037809c821b))) (q (q (w 0x23d2049c06f0125 0x1bc0ab419980de 0x1be03784a482af 0x23020cec2ad0611) (w 0x160405d41a195ee 0xd9402641a392ee 0x6c60948c48835b 0x15720d9c12918a5)) (q (w 0x19b405f41b58252 0x7160d48242817f 0x86a0e3c1291749 0x69413341d9834a) (w 0x2a60f480a883db 0x13120fccb67153d 0x5540c9872d08c2 0x11a4082894516ee))))) (q (q (q (q (w 0x23bc0ec87d68427 0x4a44638365009a 0x8761a68b188437 0xdc444a42378006) (w 0x8dc54242419202 0x208447785270482 0x1f5c1c784c91222 0x126404688c703b2)) (q (w 0x24042e28c051282 0x151c48888ef1042 0x1f5c04588c6846f 0x6a40d281ab0f66) (w 0x90c11b8a848487 0x23bc42088211222 0x157c1fe8bb6846f 0x1aec10989408487))) (q (q (w 0xc3eb810503da 0x6ac32189010076 0x8241f1424d9222 0x2edc03d8d670e8a) (w 0x41409488c70356 0x11cc109821e84af 0x24043eb821b04ae 0x4a446381ab11de)) (q (w 0x45402f89b88427 0x363460241158226 0x319c13082ef10b6 0x2a14104811513c2) (w 0x4a4463824d0426 0x190c48888ef1042 0x118c5f54115846e 0x44412085270762)))) (q (q (q (w 0x23bc44a81ab1202 0x45411b86431222 0x90429342139042 0xf6c35e8a568437) (w 0x35542f5822f0386 0x1964349821b08d2 0xa4210fc91111de 0x1de40f886b9029e)) (q (w 0x17b42b18641140e 0x694197821b08d2 0x84c463821f0fae 0x244447788211202) (w 0x225411b8643128a 0x1f40f6414f822a 0xc04887d71322 0x28c203ec9110076))) (q (q (w 0x1ecc3eb88c70dfe 0x6a40d281ab0d46 0x86a048c9111042 0x1f40a7894108e6) (w 0x244447788211202 0x45444a82370c86 0xcbc037407d8122 0x53e1048b30822b)) (q (w 0x7b619485d70c7d 0x23c0c081670321 0x38c1d88193031e 0x10f40d586dd01d6) (w 0x2164493875b1222 0x23e24584890992 0x1f5c48881d911dd 0x6ac2318b028303))))))))) (q (q (q (q (q (q (q (q (w 0x60404789110bca 0xea2047c4c911de 0x1d6c1a9864f0bc6 0x64630688be8303) (w 0x1982109c2db07a1 0x55a10dc38d04b2 0x47c06384c5003a 0x1ba434f86870e66)) (q (w 0x62a0abc103169e 0x13c08f80c7002e 0x1064052803e802f 0x17b41158360807f) (w 0x1702052c3dd155e 0x25c447140c7874e 0x27d450f8a210eea 0x34020c5c29119e2))) (q (q (w 0x62c50f877503fe 0x46c2778087017e 0x62e0d28ddd034a 0x201a10fc097177d) (w 0x2e0a115c8970356 0x6ac4634047808e 0x18b46d342379042 0x1d6c59d8b7f0bf2)) (q (w 0x1642120c3f507e2 0x307425a424d9b4e 0x1c4408989db01be 0x3dc09e8b21095e) (w 0x1c4415c8cc6827b 0x2d0c2e78ac084af 0xf0212dc56f04b3 0x78c0f2846719d2)))) (q (q (q (w 0x87c09e822507e2 0x3dc12b81e5012e 0x2cfc2c280450902 0x4f612d819715d2) (w 0x4f609e826b04b1 0x20541fd85790bd9 0x16140228481027a 0x1160cb8b3f15d2)) (q (w 0x4f618689690c75 0x2c0210fc9eb1441 0x319a081c32f0206 0xacc08141018202) (w 0xc7c0f883068207 0xdf411883d70516 0x1ba437d8a8b06da 0xd2c00342578566))) (q (q (w 0xe6a003c3990276 0x2e9a09dc2f905de 0x67c314425b8d6a 0x242212ec4031926) (w 0x67c43842679146 0x99e133806d04d7 0x3e005800f0025 0x4e0eb81d50bb1)) (q (w 0x227a0eacb43120d 0x8dc488422b8456 0x9c60c58e12846f 0x206214ec2170a1d) (w 0x88214fc7cf034a 0x2df41db83b31916 0xa8c0cb83d48547 0x1ad411042a796fa))))) (q (q (q (q (w 0xa8c2e182a7069e 0x206214fc29f16fa 0x228c14f87ab0352 0x338417e82208353) (w 0xea14fc3d90c9e 0xdb4186827f04ae 0x1acc34386f90d0a 0x4440d48b1b0d62)) (q (w 0x229c159881911f2 0x16ea13fc129111a 0x9bc22d83cb0bde 0x61c338866f01ee) (w 0x6fc1dd841b030a 0x9fc09f81450fea 0xa7207bc8a71032 0x86418685a50716))) (q (q (w 0x1be4342873b1516 0x33e435886b30d5e 0x14543fa81450dde 0x245c42480f709f6) (w 0x44408d83c70352 0x229c159881911f2 0xa7207bc129111a 0x86c18685a50712)) (q (w 0x1e04342873b1516 0x1ac435986af0df2 0xacc0888b1b108e 0xe341e680ca830b) (w 0x61e19d850f0de2 0x61e0c382e505d1 0x148c10b84cb099e 0x1cec6f1830d0b4a)))) (q (q (q (w 0x1acc35787810d0a 0x136a10cc2b30d62 0x86e24486110996 0x4440d486dd11cd) (w 0x2064094888d11f2 0x118c072809284df 0xc3429282830042 0x1e1c3c286eb0e82)) (q (w 0x149423188e684ff 0xc3414ec6e90e82 0x9fc1378187042e 0x52c0a6821917d6) (w 0x86c1e3811b030a 0x229c15980f71276 0x223440c88f90222 0x212448b81a90252))) (q (q (w 0xc340108048830f 0x1d141c686eb03b6 0x1694196832317d2 0x8645f5827f030e) (w 0x46c0c2814b029a 0x3dc49d821b078e 0x23e408888a70566 0x6a4094888d1032)) (q (w 0x2d3a0c2c849122e 0x8645f58185053a 0xf1c0d489171092 0xacc07b893b0236) (w 0x4a44468111114e 0x1eaa0c2c8f91032 0x38c0cc81878116 0x6a448b8849099e)))))) (q (q (q (q (q (w 0x4a444688f90222 0x8c30a41999032 0x322410cc5270826 0x21cc0278111057a) (w 0x1ba43a08733108e 0x24e2137c2b3169e 0x9bc0ccc4d10332 0x21245a786e90d0e)) (q (w 0xacc10d81a9122e 0x4a44468111114e 0x61428088f91032 0x23e2137c0f71276) (w 0x4cc12b41998332 0xc3414180210076 0x66435986870d0a 0x86c48b8849013a))) (q (q (w 0x223408888a70566 0x140447c88190252 0x66607b893b030a 0x1314293846111cd) (w 0x1acc35787310e76 0x196401d42578352 0x9fe374830d0506 0x1d0464482190989)) (q (w 0x2c6c0a6827f0e66 0x4440d4819904ae 0x206400f87f511f2 0x229c15989171092) (w 0x6142808129111a 0x149a0ccc0f71276 0x5d404e84c50826 0x1b3c14f42198a02)))) (q (q (q (w 0x131426484d11272 0x223447c81110052 0x95e0df88190252 0x2a2c1c683890d05) (w 0x85c10c82570266 0x1a14398873b061a 0x1ac435986af0df2 0x9bc18f819917d6)) (q (w 0x24ec00f87f5030a 0x212445382b301ee 0x23e408881a9122e 0x7e40c8129111a) (w 0x24e410784fb0b49 0x6fc69f83a502b2 0x7c47c81290352 0xb9c172816c81ef))) (q (q (w 0x211c18682170676 0x1a1435886a70222 0x1eaa0c2cb1b0d66 0xdf403483d90386) (w 0x30c076816d02d6 0x1bd40c282b5055e 0x46c1e388490d3a 0x223458d86b10d4e)) (q (w 0x1a649c83590252 0x5ae23c822f0f55 0xdd4222815b17bd 0x3b40b6837d06ee) (w 0x415682af13f2 0x1a6c0348185002a 0x384065809d0de6 0x1d5c265835902d6))))) (q (q (q (q (w 0x131c28284cf1272 0x1cec07b87f5192a 0x2c6c35886af0d4e 0x46c1e381a9122e) (w 0x4a444688f90222 0x7c019893b1032 0x380434286a88003 0x1eac03581f702e2)) (q (w 0x8bc19d86831256 0xe84110821517fa 0x27e41bb80ed06fa 0x245c42482ad055e) (w 0x46c094888d078e 0x34fc3fa86f50d3a 0x8418640159272 0x44435789c517d6))) (q (q (w 0xcec40082e88043 0x4445a7830d042e 0x1ae03f818680d3 0x5ac34280e100d1) (w 0x1cec5f585250d66 0x54010877f00d6 0x34fc3fa814102ce 0x132c26884cf1272)) (q (w 0x6a448b88490992 0x46c094888d078e 0xcc49d88f91032 0x1bd4000813f003e) (w 0x122c01180c2802b 0x2fac64484c5009e 0x1d1439d86b90e5a 0x24e203fc1110a46)))) (q (q (q (w 0x1fc268801506b2 0x4a444681a91092 0x5600088f91032 0xd6449c860f0c45) (w 0x24ec47c81a9063e 0x239a03fc01f0066 0x13442d280cb86e2 0x2064094888d0352)) (q (w 0x32c29140e191f2 0x23e4094888d0352 0x112433040cb9032 0xddc076837d02e2) (w 0x1bb403482ad055e 0x1ac07980490d32 0x1ab4375878117d6 0x14943a2873d0d72))) (q (q (w 0x32c265809d02d6 0x34fc3fa81430282 0x5403f80e11272 0xf1c0d489171092) (w 0x206408d8129111a 0x7c019893b11f2 0x83a00ac001027e 0x14143fa81bf074a)) (q (w 0x409f801509f6 0x4a400f80331276 0x1fd432c82048003 0x2c3411040158a0a) (w 0x433181bf137e 0x7e27d80151276 0x2f64268831f1169 0x129c110893917de))))))) (q (q (q (q (q (q (w 0x255427d80010cc6 0x7c3fa86ef0d66 0x5449d8033114e 0x4a444688f90222) (w 0x8bc00c40699032 0xcc00f806906aa 0x239a00ac0151276 0x24e404587ab038a)) (q (w 0x1194205401f89a2 0xfac07d871d0b6e 0x13c0028729091e 0x13145f580231092) (w 0x1ae458d80d30002 0x1cec39684c30e8a 0x44400a81a90a46 0x23e440c8129111a))) (q (q (w 0x23e40888015003e 0x6094888d1032 0x11a4002c74100f5 0x1e4c43083d6802b) (w 0x6741cd401f82fe 0x188c3a2860d0dd6 0x118c2fa404f8a46 0x1a61b8807b08be)) (q (w 0x1c2c337837d146d 0x149c4b087450c1a 0xc3452f865c80d7 0x1fac08883f9152e) (w 0x23bc44081f10062 0x1d246178a0307d2 0x32ec628897716e2 0xab42cd837d0ee2)))) (q (q (q (w 0x30742ce84271862 0xc629b824714fe 0x2f5c54884fb0a3d 0x37444d83fb102a) (w 0x303c6a68e170c5a 0x19341068c61022e 0x14fc59887af0d2a 0x1645c084bd00a2)) (q (w 0x237c13980031c42 0x55c0ac8b8680a3 0xccc434889b0fd2 0x237c0d28835064e) (w 0x289a03fc8dd020a 0x144440807f072a 0x12f401c81090b66 0x156c47780591c42))) (q (q (w 0xc3e288df034a 0x11a4121405184e6 0x1d3c20b8d27044a 0x2e0425e88dd00a2) (w 0x1f1446f8e2100b2 0x14ca028c2730006 0x193a04ec64b0c5a 0x182c18e84f314b6)) (q (w 0x31dc17c824a8197 0x1e9c59d89710d2a 0x172c28d803b01ae 0x156c2e285d30b9e) (w 0xf92069c7730992 0x260432940d784aa 0x11ac02c40dd848e 0x27441d80dd0076))))) (q (q (q (q (w 0x174c3fc803a813b 0x13446e8e6f145a 0x1ae4350810c81c3 0x2c143a2814d0e16) (w 0x76440f40ed80f6 0x158207bc8c511da 0xec0f785c907fa 0x1cb427b85a7098a)) (q (w 0xf2086c1550bd6 0x19bc2868515102a 0x18343858b9106fa 0x11a403d89610e8a) (w 0x226a08bc339021a 0x30041c2880703b2 0x45e19c811700fa 0x13ac015877d06ed))) (q (q (w 0xdf4215866f1a62 0x1d14306870b1722 0x434234807b12c2 0x4a407b81170672) (w 0xfc347869a821b 0x131406480ef003a 0xf4c08e811f0986 0x1c2c350872d09fa)) (q (w 0x1db44af89610726 0x183c60088690ef2 0xce4086807d19ba 0x324a00ec12901ee) (w 0xec0db853b0202 0x20345108a1f0ba6 0x42c00e80ff020a 0x38407b83390bba)))) (q (q (q (w 0x2d8a00ec12901a6 0x33ca01fc129036a 0x1de426286410ac6 0xec10483e30e6a) (w 0x19ec08283390ba6 0x74408890f11be 0x7606980e1007e 0x3b44e2846902a9)) (q (w 0x1cb40aa40c99bc6 0x207c03488ec81c3 0x10a43b540ef9126 0x6cc3f0887b028a) (w 0x222c29d83d70362 0x31042e985cf0076 0xcbc0968881100a 0x940778131063e))) (q (q (w 0x226a086c0d3003a 0x238441a88810192 0x34c2ee81d90216 0x226a064c131004a) (w 0x29f208bc87b00d2 0x46e2ca8889076a 0x25843f08475038d 0x46c03e8db30e86)) (q (w 0xec445888d0a76 0x21f42e985cf0b96 0x148a08dc8811882 0x1d04011807b00de) (w 0x1ba456b814d0d3e 0xacc08188e1106a 0x46c03482eb1bc6 0x3bc09880c9022e)))))) (q (q (q (q (q (w 0x434069801d004a 0x17ac00a870880df 0xd1a00ac5a705ee 0x3261fe842101c2) (w 0x18bc0648b990b91 0xac0f7874f0756 0x1fa064c1eb002a 0x32403e8c0106fa)) (q (w 0x17740ec810b1102 0x7401280ef0262 0x326037810d01a6 0x222c446853b0779) (w 0x174c2e785cb0076 0x3864408c4110fa 0x57c43b82ad02ad 0x20d44598033051a))) (q (q (w 0xd9406480e100d2 0x7401280d300de 0x14374406f821a 0x161758de308be) (w 0x2f0c03e88910e0d 0x200c6c44015802a 0x1440380151012 0x27d451085d30076)) (q (w 0x4340378805101a 0x4c401280d301de 0x119456b4015803a 0x6ea037c2eb0566) (w 0x25543818cdd1786 0x227c05386b30d5e 0xcbc2e9803b00de 0x243c442806d11be)))) (q (q (q (w 0x9409880151022 0x96a00ac0d3003a 0xec2e2890b12e2 0x9c403688df0cf6) (w 0x62c27780bf010e 0x5600a801d832e 0x2aac30684870c11 0x254c39a87791792)) (q (w 0x31a037c339059a 0x6dc58c82010586 0x34e4043c3a7161e 0x28a063c209074e) (w 0xb3418183a7165a 0x23fa051c04d10ae 0x28c51640c981ee 0x127c31140a39cde))) (q (q (w 0x30c395848f093a 0x52c5e484c50046 0x2b240c9872d029a 0x3b42348b7702aa) (w 0x238441a889b11d2 0x28c08281d900de 0xb406483390bba 0x4a400a80d3007e)) (q (w 0xec11a808680df 0x19ec2e285d31216 0x54037806d11be 0x3172037c12909de) (w 0x121c21d4087874e 0x13e291804f0e76 0x28e2a58551140d 0xc2c291801b0229))))) (q (q (q (q (w 0x1a84375873b023e 0x2edc39a872d029a 0x29a00dc347160e 0x195a061cbc3129a) (w 0x7cc53e856f0aae 0x230c35d803a8193 0xe9c22c80c9111e 0xf5a064c0331102)) (q (w 0x340c0688a7d0cce 0x222c4b883a70192 0x174c2e7887d0076 0x304c4408c4103b2) (w 0x2392064c02d004a 0xcbc1fe80870146 0x5c0b085228147 0x1ae4350873b023a))) (q (q (w 0x17d400d87350e5a 0x5e1978347160e 0x53401186151429 0x35458d8beb0e5a) (w 0x11a4209843f16ee 0x92a00dc32f01da 0x2a7a068c6630336 0x125c38d85530e3e)) (q (w 0x45c00d8d8b01a2 0x172462e80bb0056 0x13ec710803b07fa 0x20d400b80a3009e) (w 0xcbc016806911c2 0x9409880c901de 0x6e069801500de 0x66c323837b0e9d)))) (q (q (q (w 0x26c1d686ca81a3 0x34438d81590137 0x317401d84fb0036 0xac05d8e21009e) (w 0x5c1fe80a30b92 0x1a419788e1106a 0x34c01680ef0192 0x1bc0988025002a)) (q (w 0x124436f83fa802f 0x18a404280b90f46 0xff41ef8d030bea 0x21c485803b17e2) (w 0x19ec2e285d3074e 0x237c408832f00da 0x4c400b890f110a 0x1bc012801501a6))) (q (q (w 0x92a00bc18b002b 0xec485829512e2 0x1bfc138867b0b8a 0x5c46f84ef017e) (w 0x5600b806d002a 0xec0c982091d05 0x34c2e9822d0762 0x5409287c90f8e)) (q (w 0xdc41448192802f 0x7b4261401b8762 0x13e4aa86850e62 0x34c00d80170f79) (w 0x1f243e287b70f8e 0x1d2c3e84017824a 0x101456f846908e6 0x5400b87c080df)))))))) (q (q (q (q (q (q (w 0x2166338840802f 0x4c407f87b7045a 0x21e00a87c5024a 0x1da41b186130459) (w 0x17143e885a7010e 0x1f0409287c50f6e 0x21e00b8131002a 0x216116831f0109)) (q (w 0xec3df870b1785 0x18fc2e983850ef2 0x34c30780851802 0x21600a81250faa) (w 0x21411680c71081 0x3fc098808700fa 0x1edc3e28125002e 0x316200bc0150f82))) (q (q (w 0xbdc2f5870908d2 0x184c3a68888810b 0x21e31885c50fa2 0x1f3404382351039) (w 0x1f1c069813100de 0x5400b87c90252 0x2fa037c0150f8a 0x5c0378197173a)) (q (w 0x2940e0878a80df 0x131c23484750f6a 0x1f5404083710a4e 0x21e3db81290f7a) (w 0xa543dc89711081 0x2fc37f85cf0f9a 0x1bc3eb87c9010e 0x5c06980150f8e)))) (q (q (q (w 0x543e28015103a 0xd200ac01502f2 0x2ecc31584eb14b6 0xb0c5784017802a) (w 0x14fc35f831d0c4a 0x124421783fa80df 0x15341a08d4d0c9a 0x1bc6fd8599063a)) (q (w 0x35641fd406f802a 0x28e1a18014810f 0x13cc2728a5b1a45 0xc74065860b0952) (w 0x15cc14b40a5802a 0x4044bc8dd6817f 0x8642048132818f 0x1a94398873b098a))) (q (q (w 0x5406986b30d5e 0x1f2c2de88228193 0x1c01d894b0096 0x7941a5853d0d8a) (w 0x12e3b78c02800f 0x32e1f181f10615 0x193c1568e590319 0x130c243813b0736)) (q (w 0xc7406986850e62 0x12341f240d1802a 0x226c118858f070a 0x15842e28c0b0952) (w 0x18c047828509ca 0x42c05d80c7006a 0xc5c5898c4b1796 0x824080814f0682))))) (q (q (q (q (w 0xd60268015036a 0x227a03fc07f1165 0x1fc03488b70bfa 0xa6c025818d00fa) (w 0x54069856b0212 0x12e0f2804d020a 0x52c54980230125 0x211c07682eb029a)) (q (w 0x22cc46f842d064e 0x171415988e1106a 0x4140858c410786 0x7bc5294069809a) (w 0x1a42b5804b0536 0x5406981e5006a 0x1fe139804d020a 0x28a047c20305e5))) (q (q (w 0x23c034853b06ba 0x54069827300fe 0x14fc5d883e880d3 0x15ac71081e90096) (w 0x54034803b00b2 0x1fe63b80148097 0xc9c0a3841d00f9 0x1fc45d82031102)) (q (w 0x388402c889b0096 0x1a401d8a270ba6 0x12e42d9404b802a 0x13d461840698ad6) (w 0x2ec2df8247140a 0x15ea047c1e900d2 0x174c02c856b00a2 0x2746a6808f0076)))) (q (q (q (w 0x22ea00bc015002e 0x35629d80c785c2 0xc9c053894d17c9 0x237445989c11102) (w 0x42c05d85c5048e 0x12c00b801501aa 0x1e7c20e805081ab 0x80c4408327106e)) (q (w 0x15ac082807f1176 0x174c710805911ba 0x5c06a803b144e 0x24a025c0150096) (w 0x11a404f8bb70812 0x64c2c685eb14ea 0x3240a6814b09f2 0x41411883e5027e))) (q (q (w 0x12f4472883511c2 0xf7c189807d070a 0x19ec0ec85c90a5e 0x12c5b18977145a) (w 0x2ef425484af0682 0xcd41554051802a 0xf9413e86d904aa 0x100406486a502d2)) (q (w 0x17d40c989a3013e 0x1b4c14780790132 0x34c2ba83fb00a2 0x20d44708105128e) (w 0x12f401d8afb11ca 0xf7c189807d070a 0x19ec0ec85c90a5e 0x12c5b18977145a)))))) (q (q (w 0xd041f480150682 0x14bc1ef83130ba2 0x19ec0ec85c9002a 0x12c4bb8b63145a) (w 0x58c44080070e9e 0xc4c03e85d114e2 0x172400a852f07be 0x2d8c516867b03b2)) (w 0x3c04b12ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053948425945301089),(1,1425561),(2,156546007458148055864755836975851614969878),(3,58035302214907987765747737),(5,98967590600839),(6,16107331696),(7,6641602578040122114081),(8,98967590600851),(9,76171477031510404481728626),(10,2031768),(11,8523238034700134932511),(12,102265051619472),(13,1967611635298177712997310776205334),(14,10200817689),(15,1121502422638125224),(16,124824800856404757194203143),(18,1491030),(19,1121502420288675873),(21,1917097),(22,933918),(24,4766925862279638662551785473425439),(25,16980123835),(26,38385231359616489769628061803338784790),(27,16107307089),(28,1121525515335147634),(29,1425454),(30,12483526800),(31,1499200),(32,616550360370800208629348294688),(33,52896887902251792209158279),(34,72846451466283398330064929),(35,9335137998011993579553),(36,1823976541990764550),(37,69822550317079506733752345),(38,1523798),(39,1042382087327481035551121268758),(41,427413762655321143917864083924467887513646),(42,72844901917263208792785049),(43,126454038388760),(44,1966127),(45,111611974123661),(46,1116995523670302840),(47,11745411211),(49,9335174031757284933784),(50,136905372786914),(51,9298280538107340922913),(52,623997044324473747073695866995),(53,42041297796421577053251128640680681504),(54,1917024),(55,6752283042482781831270),(58,10588822942266880737311),(59,9335174024612338540658),(61,12986944724889504055321),(62,2064508),(63,1085496718316118168),(64,594240538555127000283929116703),(65,16108044367),(66,42041724011791171932305882169767026720),(67,616563963369103337132756754611),(68,9187564043224569192563),(69,136902150922385),(70,9187564045425672986799),(71,623997043955417268409565831283),(72,16912449569),(73,193132550029904561722414415878),(74,76169189644257962249576526),(77,68613440133636077340803186),(78,9298280528216635908211),(81,132506654802072),(82,102816485146738),(83,708172733763010338040922243103),(84,8670811987840976789619),(85,1121528812863299737),(86,995394484165582994),(87,842269341948059678),(88,65288783350142316842197135),(89,8670987630975894544551),(91,15436283928),(92,9150643533480057020530),(93,1966314),(94,8892118859784725340299),(95,1121525515335049330),(96,106113409425438),(97,4766829299326549916224033975959583),(98,12953493683),(99,75264524642088524470149288),(101,1072149772228772109439874621462),(102,338960288211402358088949577634190474543218),(103,581888040229869106081342677015),(104,8539345108021154788120424570101782),(105,1245273),(107,148570638178068547569256185878),(109,1103506163989913714),(110,9187537013379595411631),(113,1747451636638908488),(114,389299645075102643614248539636182877913105),(115,869296995079962678),(117,1837523629186318408),(118,9135466939254122107373613117001444179679960571926),(121,1751918947952836614),(125,1769933346462318598),(126,126456051654710),(131,309519165997517732022256468002),(133,16107372656),(144,5132066196407656923678220764815472),(145,29318849468124207614500886),(147,819734300642762767),(148,1581239),(149,124258908258418),(151,7870367244415686452791706793541649),(152,12215058455),(153,15089702383366206349318),(154,217903744039531901117022855190),(157,115461137539186),(158,299616552193149965110375399446),(164,466930023380976053004215780932647188936995415229207862018732329033555719097671702),(167,9187564043223428407471),(168,93463790215183),(183,128653061644312),(186,15053106169082507141192),(189,131953945608225),(190,15791448857819310727199),(191,106115422871725),(192,76171514154714021619769459),(193,66496823744058005826723980),(198,14564114486),(200,124252666609747),(202,37781108803954885181751310),(208,1080969471202172961),(209,1080966727121363058),(211,34155069282441684479819793),(214,704571),(215,704545),(218,15503646784),(219,1085496715094909101),(220,1139516819335487518),(226,3579082724898160951313),(228,9150643512587658305650),(229,240186967199484584104573526038),(230,1121523863517569138),(231,194620672491619),(232,91819019944070),(233,94018043199622),(234,126456722931745),(235,124804368777350),(236,3579060206902305873945),(237,14905419600110310195234),(238,1080962878159519856),(239,95117554827398),(240,99515601338502),(243,1121528812057993369),(247,15705333875),(250,9187500967539139477657),(252,1053944579131539591),(259,8523233532201160351859),(264,5050914273559636051829105581350934),(265,284745856294081232413839851546),(269,37783175050991113221849110),(270,1121523313090617497),(271,16980484126),(273,465521978510487084133728239750),(276,851282596369686643),(277,105565598990369),(278,8486326476073274179615),(279,106115221364881),(281,1121515066619011186),(283,138551351017505),(285,100617059377305),(287,824258249356419210),(288,616566985868106295945379283097),(290,1116971880478400527),(293,98967791960232),(294,1058456975187476648),(295,139101979648157),(296,5030616993865876554747850454548614),(300,126456722890785),(302,810742502202245153),(303,623992811276126011666770133146),(304,824254950418882710),(305,1139547611097399374),(307,128653329702943),(308,130304208887976),(309,702620372251713567),(314,5030498142552763128111198561034272),(315,132506923409553),(316,9150643509288452178040),(317,16108044384),(318,19647258430245742634549270),(320,9298280541963685781675),(323,319903809913910487753864589295495464345622),(329,9150449851753615007760),(332,5111783787106199814656590187995250),(336,123616834470152191827386402),(338,131951059804241),(349,132506990575761),(350,284752808613717738307371589654),(353,100617462112370),(355,105563317084184),(358,102816619585650),(359,100617327632498),(360,1139547609419391129),(361,9003029023752843591794),(367,1116998272918601785),(368,9187564043223696793773),(376,1058472368484507821),(377,8523220019753413574771),(379,792358098593123057195991621664),(381,66498890031615083761713286),(383,1139547611097555058),(384,105563586183232),(386,11806479192865622130720),(391,129748882300958),(395,134702456807590),(397,842273745968218226),(398,136905640812658),(409,309519768837001462063827255318),(411,11806461178465904492561),(414,127008761110703),(417,1121528813870055576),(418,136355214311597),(427,136905372475561),(431,9150449855604658192552),(437,1139543211641249949),(440,106690950599804599530684447),(444,616565171925857448304414392434),(445,139104664068210),(447,1121523864255766681),(456,828762948696744074),(459,344406966280491766692574626412835040321615),(461,134154512908402),(462,6899906538517992513686),(467,129208120270962),(468,1121531011081502901),(471,15939103901042480971832),(476,120959835725851),(478,1058452027854938280),(481,16107651130),(482,319903810948387672079517303666135414341663),(495,132506923581645),(499,136900539990063),(503,824258247879999602),(505,1135044009322422387),(507,828762947287474310),(508,842271545871089778),(509,14228750536),(518,824242854582894678),(520,1058466872805515403),(522,1139544862318485597),(530,124808731189362),(531,1058449279075868826),(536,8892393622248183161002),(538,1058472920589369458),(545,1035927981263224985),(549,114912589840528),(550,1058467422225785007),(551,594245071879327059109264850984),(552,606662256222175263997708968090),(554,136905372786893),(555,136904634400937),(556,124257364779122),(563,7379544394185233825939),(571,134705409843314),(575,16175046873),(578,10470162465),(584,14295916658),(586,14161174642),(589,16174096465),(592,9335137971074227364009),(600,1135043461982658740),(601,7859033637662647066764),(606,1884207),(607,1139531664017686696),(614,1058457524204880006),(618,1058470169931014317),(620,134704335569011),(622,8633913996644156039340),(625,1085494518353658056),(631,12886147105),(643,1058470169796796589),(651,139103053611165),(661,12147884065),(663,15436898419),(664,15705358563),(666,136355079839911),(668,1017928977057505394),(669,1085494515534733427),(673,1040432681274720409),(674,136355146047575),(678,1121511768218574962),(682,1058472919582482546),(684,1121528813870129336),(690,1035927981598785704),(691,139104060350578),(694,1040434330005192819),(701,1121528813870325904),(702,1080992019110232232),(703,76473450479735696176791666),(707,13024518337396371808312),(712,1058470170803470504),(716,1121515066753458290),(721,1135035759427330109),(722,12987052816778924843040),(728,1139547611097038878),(740,1917158),(742,1035927976699158551),(752,55616823408919120069157009),(754,240186967199498103152007438358),(759,139104932995265),(760,581888342461598770553766887558),(769,299610809352780439751368302624),(770,9298280536463375671411),(778,2028471242300489109506482273075206),(779,8338874179505261527154),(782,1139547610761724018),(784,1139547609419415666),(787,1058472919582457970),(788,98967590600800),(795,1135043461982617780),(798,36574175444400187866800160),(804,1116998272918429726),(812,106114617417881),(818,869290946961080462),(829,1884256),(830,1058448728917401770),(833,15089887040847405711394),(835,3514655),(837,16980353224),(842,1121528813870317752),(855,3383583),(860,3547423),(865,3187043),(868,14462706746241732370438),(871,106114483200153),(877,9866182799),(879,132506654941329),(880,842273747041992818),(881,136352327729185),(883,6936818046562150465651),(885,3547447),(891,86445058993886516537311264),(892,3416379),(898,98967590600871),(901,3547457),(907,80273610948638),(909,1134992874514653262),(912,12953550881),(913,828762948696735890),(915,14832697501),(920,3449175),(923,6899902032168378056819),(924,1139547609687761010),(928,3514721),(929,309521584070576445756839034909),(931,1121515067424546930),(933,139104396075216),(935,98967590600782),(941,136903761952921),(943,3579064710499651502097),(952,98968060395688),(954,106115489833105),(957,8523183987107499745395),(964,96718677800160054364004384),(983,1121523862846480534),(988,810742502202212376),(989,10552181678238582693913),(1007,66497598520821549441900658),(1010,1139531664151781490),(1013,16644882552),(1016,1058444880223993998),(1022,1121498023584948377),(1025,106115557187614),(1034,132505379938449),(1035,1085496716571304075),(1038,131951596527640),(1044,1121520566325100658),(1046,837768498281513018),(1047,1117025214578606248),(1048,864771402066083904),(1053,16712024297),(1055,80273610948704),(1057,1121525514999603314),(1061,9187518994583374397504),(1064,139104395567261),(1066,6863013050369298194547),(1072,1121502422503907500),(1074,1058472917166243954),(1075,16107987058),(1077,63475173277808086433841299),(1078,16107405340),(1082,15704997946),(1089,9150666051479267565703),(1092,139104396075196),(1102,136351924822074),(1109,12214255649),(1111,849264650346164774728439889952),(1116,869297544165064857),(1117,9187564043223227007144),(1141,1139547611097047154),(1144,1049437680969285774),(1190,2629919),(1194,3449209),(1199,36574286124867380446691360),(1202,8892389116445774422186),(1208,1085496718316134569),(1209,1058448728514674830),(1210,828762948495417479),(1211,1966310),(1219,1139539912099848367),(1220,1085497268072161446),(1222,129758144094347),(1236,3121505),(1239,37783212025555599678210098),(1247,139101174341792),(1248,127005875364010),(1250,3383607),(1251,36574286084320138514333728),(1258,132506654998729),(1262,819735405792378934),(1264,1040432131183337622),(1266,136351656386614),(1268,1116998272918749241),(1274,1966110),(1276,106115422945453),(1281,129205167055014),(1295,1884190),(1296,1916958),(1302,1884246),(1306,129204361732238),(1313,16175014089),(1317,129206173802669),(1322,1116998273120780461),(1328,102816082665614),(1334,1135043453391888414),(1336,15436562490),(1337,6272586602632224104499),(1338,132506990510224),(1342,819754099772031030),(1343,129205167054990),(1356,16108011550),(1359,1053944579131539622),(1366,1116991675178483801),(1367,12953493664),(1376,12885540897),(1383,309504657042854804172140847118),(1387,16926990841650492131688462),(1388,990907380299948189),(1390,136905372786896),(1394,129204361502859),(1405,129207784300683),(1406,1589839395724034140),(1407,102816284008587),(1408,16926990841650492131721238),(1410,29319698112917294823981078),(1414,106114214789273),(1417,103916131229862),(1418,869297543762387097),(1420,127005942538415),(1429,1589839395187032124),(1436,127558852821192),(1437,1121530463808970968),(1439,12886081569),(1442,7084207325725359611937),(1453,1117025214511497389),(1457,15436611648),(1464,9335137998015013806255),(1465,96218677207186),(1466,127558852821209),(1470,128655746220065),(1471,1121528813870399688),(1485,136901480013993),(1492,124807523049625),(1493,12886179873),(1494,139104396075209),(1495,11806479192865622065184),(1500,16175169617),(1505,96722736381154319414001696),(1506,1139539913106366621),(1510,1139547061341741273),(1518,127005338247303),(1524,14020088512500852293692),(1525,10551929453568162258958),(1529,1085481872359006368),(1532,12987052816778589241376),(1534,1121523315305160857),(1541,824254950485975175),(1545,15704965174),(1548,6714966154390892969998),(1550,1058448728716075162),(1560,102816485294234),(1561,15436529718),(1562,106115020071065),(1568,16107618358),(1570,96218408689799),(1571,1058442130236776587),(1582,571996609764109550677930729494),(1588,788210208669253766),(1589,1085495065290580110),(1591,1135039063399309484),(1592,6272586602631016144947),(1595,1121528814138876077),(1604,12617969311018801094687),(1605,106114214731921),(1609,98967590600734),(1610,12987070831177165439005),(1614,102816082641051),(1615,842269349196734603),(1619,824256600088977543),(1622,1135039612953886892),(1623,102816283992218),(1624,1116998273120755879),(1625,127008760971398),(1629,101716571013289),(1633,1139539913509036205),(1635,139104396075240),(1643,1058470170803527855),(1653,127008761045127),(1654,96218610016391),(1660,284752505349182113926925770781),(1665,1085496717980590253),(1667,16644915320),(1671,130303873360038),(1678,1292581477406097430),(1688,1139544862318485692),(1692,9150666051479267565734),(1697,132506923409578),(1702,14564303000),(1732,129205234262191),(1733,15705047104),(1742,68725718106141),(1747,124806650757288),(1771,1040432681274720431),(1775,1058472918575866025),(1777,11437499272096421175318),(1779,1121521114201645228),(1798,11806208974138932191257),(1808,1916975),(1813,1067480117562171565),(1827,6863017558368784269427),(1852,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082678 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c01884f519ad 0x12f40ec803b15f6 0x19ec29785c916c6 0x1f2003c04b145a) (w 0x139c18286f70fca 0xc9c09d87070d66 0x304c32680d103b2 0x20ec6c5887500da)) (q (w 0x7a418e803900de 0x151c003801503ca 0x332018c04d020a 0x10d4414812b010e) (w 0xe9c2c8843709e2 0x2702025c639017e 0x23ac051835d0502 0x12c05d802b1176))) (q (q (w 0x1fc3a74051802a 0x174c71083e700b2 0xc4028c0510076 0x142018c007002a) (w 0x1c00a8031014a 0x379c24a87228063 0x7a400a854d0586 0x3443838e0c80a3)) (q (w 0x5442180511102 0x2e6c3a74051820a 0xec4bb85c9036e 0x1e43f8406f897a) (w 0x11a435784570326 0xc9c70680ed0e06 0xe14028806f1102 0x12f401d810501a6)))) (q (q (q (w 0xbfc03e883511c2 0x54516867b03b2 0x30a028c5c912ee 0x2940378881064e) (w 0x76401d80511136 0x19ec2e48b63097a 0x540038031145a 0x4c41938004800f)) (q (w 0x53c4088807100a 0x174c2d8803b00d2 0x5406981e913ea 0x324a002c80d101e) (w 0x174c01d853b18ee 0x20340028a2113ea 0x160038809002a 0x160028007143d))) (q (q (w 0x13bc00280070059 0x18ac1da8062800b 0x1b22003c01506a2 0x20ea018c0fb0656) (w 0xd0a028c1cd0072 0xc32031c01506a2 0x1bac01083090062 0x1d1439d814d0296)) (q (w 0x1dd4152807b160a 0xf0c04a82b30766 0x237c41a81291882 0x23c6a6809c8063) (w 0x42c01d85c50062 0x1c03189f500b2 0x151c012801501a6 0x1e00281290262))))) (q (q (q (q (w 0x1d3c45d85c503b9 0xf0c108803a8063 0xd5c01989f500b2 0x4c400a802b0c0a) (w 0xfcc04440638252 0x226a034c5ef15ba 0xec2e28211003e 0x2ec4fa80590216)) (q (w 0x1c031803100d2 0x140948131002a 0x7e05f802a800f 0x1d1463586b90f75) (w 0x3884609807b0076 0x19423483a700da 0x18e012856b15ba 0x31042aa83c50075))) (q (q (w 0x18c05d886700b2 0xb4028801f0062 0x4a40128015000e 0x10404a4007800a) (w 0x92c12383d70766 0xec681856510c2 0x12f433d85ef06ae 0x34c29785c912ee)) (q (w 0x1c0028129002a 0x146248839a8083 0xc740628a4309ca 0xec178824b0e8e) (w 0x17244bb84bd06ae 0x4a400a80070082 0x4c2002c01d000a 0x1e00a80ff0f5e)))) (q (q (q (w 0x5c01d80350f79 0x15ac00385d30036 0x5406985c50fa2 0x1f143db87c70f82) (w 0x31dc3dc4007800a 0x174c3e7803b0a76 0x143e280150b96 0x1f243e28007103a)) (q (w 0x1405b8005058e 0x5401c816e800f 0x1f1402b80050f8a 0x12c01d4017800a) (w 0x542e585d30f9e 0x1400380170f8a 0x5e0028056800f 0x143e2800700ad))) (q (q (w 0xec04687ce800f 0x34c2e985cb0102 0x1edc3e287c70f7a 0x1c00a80270252) (w 0x1f1400b80050f92 0x82c0e84005800a 0x9e44b9815b02ba 0x5440c9400780ba)) (q (w 0x31dc0fa4015848e 0x145fe869500ca 0x761e48052802f 0x15ac13182e11959) (w 0x8fc62381ee804f 0x21543148cb3006b 0xc104877b040e 0xc104856d000a)))))) (q (q (q (q (q (w 0xd4649403b800a 0x81c42a877b1966 0xea01ac0050412 0x8fa01dc1b50356) (w 0x6dc416804180be 0x226c10385c51152 0x14001820910ea 0x1514268800680a7)) (q (w 0xafc19f8542800f 0x15b40294057800a 0x14e00280030412 0x10610480410009) (w 0x141b2820705e6 0x14001805300b3 0xd7c05886da80a7 0x109c39b80df01b2))) (q (q (w 0x91c64e8a7f183a 0x4ba02ec18d000a 0x12407981db0702 0x1ae419b8193021e) (w 0x52c0a687450e16 0x1e5c23a875f0a4e 0x22044138887024e 0x12ec27580e88093)) (q (w 0x1407c82f905de 0x1d0c03e40638926 0x6f405a87e10e96 0x3e403181370272) (w 0x2b9413b83fb13ba 0xb7402486df17ba 0x18e0c68025000a 0x18c53e823d12c9)))) (q (q (q (w 0x17443d81cb01fe 0x21f44408c410a76 0x224c44289e51826 0x14c01280050006) (w 0x226c00d889680bb 0x1fa2031c111113a 0x1e40b28ceb0446 0x14ec0f7837d027e)) (q (w 0xf3c0c781930b4a 0x1acc39f88e91786 0xb7c027863d0e0e 0x94088801b11da) (w 0x1cc422f84c480d3 0x541b886b317f2 0x1a446288b31b16 0x4440028003000e))) (q (q (w 0x1a6029802500ba 0xe5c00e8baf00f9 0x1abc27d86f90e06 0x2fac56b81c50d62) (w 0x44413982450f62 0x171449f89230566 0x119a00ec4d111da 0x1c9c07a81e105f6)) (q (w 0x1ec1438aac80f7 0x9dc05e81bd07f6 0x14ec00e86df17ba 0x48c2e287fb127e) (w 0x13442c188c511da 0x1400184c90a8a 0x1a403182b30222 0x7602e8053004a))))) (q (q (q (q (w 0xf4c5fc80a10125 0x1cfc011814b029a 0x13c15e8b010e0e 0x20d447682df1832) (w 0xacc01281110036 0xdc409a8bf88047 0x7401188c51166 0xc139806900c6)) (q (w 0x9402e8111000a 0x25345e1401d80a6 0x1c0c17b4015802a 0xccc6f1807d138a) (w 0x17144858015113e 0x22dc46f89e900da 0x174088801d121e 0x140018053004a))) (q (q (w 0x7610e8004802b 0x72c45484c9002d 0x226c44b81110b8a 0x14e012887b10ea) (w 0x1766098017111d 0x5c0068b730e6d 0x1940414063848e 0x1714031806983de)) (q (w 0x3274638828680c7 0x9406e82470062 0x18c440800517fa 0x1fc01380ba80ff) (w 0x121c56c402780c6 0x1cec64a84c30fd2 0x1acc357807d0e62 0x29c4c3844d086e)))) (q (q (q (w 0x7bc5bf80ba80ff 0x6c3ad807f0107 0x9c26484e1031a 0x2202043c025000a) (w 0x350a031c18d00c6 0x362c040875b048e 0x9c04384c91166 0x9402980630222)) (q (w 0xa00ec005003a 0x84a013c00500b2 0x10f409f844f01ae 0xd9407a81810292) (w 0x13641928321070a 0x1f4199831f0c9e 0x4440028bfd0242 0x14e00688c1035a))) (q (q (w 0x14c018c2870061 0x5c46081230fee 0x4440028bfd0b8a 0x1a400e82b3035a) (w 0x132426584cf00ba 0x14e2e2801d035a 0x212a02cc18d00b9 0x6c1b8852708d2)) (q (w 0x171402980590222 0x26ba029c01d035a 0xc943618107039e 0x18341c2833301c6) (w 0x604327807d087a 0x1416e835305a2 0x23a401882b30a8e 0x20d44708583002e))))))) (q (q (q (q (q (q (w 0x2ff415981ad0222 0x19405d4059800a 0x16602c805d83de 0x6b426484cb099e) (w 0x2c141dc85e480c7 0x86c02c847b00d3 0x60403e84370a26 0x48c3f4800505a2)) (q (w 0x18c0d681110566 0xacc018801711d2 0x145fe81ad0222 0x1384271403180ba) (w 0x176002805989be 0x84c38180210265 0xe1415982a1175e 0xccc10d832101d6))) (q (q (w 0x1cc22e85ad00fa 0x1a4234803708f6 0x238421b805d11d2 0x13843938063106a) (w 0x44415981230fd2 0xc43ad843d035a 0x138404180050006 0x14c45988810062)) (q (w 0x14001801d004e 0x16400b401d802a 0x1714010c90b002f 0x5400e88df00da) (w 0x15c6494015800a 0x1054536401d836e 0x1d0431f85a50c1a 0x2f0c383870912aa)))) (q (q (q (w 0x1344404801d0c92 0x26ba00ec80f103e 0xab4536807d070a 0x26346eb8d310b36) (w 0x8fc19f83171626 0x6dc6598c930a52 0x14ec002820910aa 0xbdc03e4027900e)) (q (w 0xc602783330e0e 0x27d4510821f0109 0x271a027c80f09a2 0x13c536807d070a) (w 0x201c0138649100a 0x202440f84d1003a 0x27d429d880f1442 0x28844fa8811002e))) (q (q (w 0x560028003002a 0x14026840d0739 0x391c1a4882c802f 0x14ec3b8401d800a) (w 0x2a40bd8c1d1862 0x2b0401d85c502b2 0x91c00a8b3f1756 0x10c2013c0050006)) (q (w 0x4f2027c5890b1e 0x32cc5ba81f10ac6 0x1ec11b860f009e 0x13e4038824b008e) (w 0xfec0a984930966 0x2f7413b87271062 0x68429d86df017a 0x1400181ab09a2))))) (q (q (q (q (w 0x44456085c5032e 0xec45582b3035e 0x9c1158b3f1756 0x132403d4027802a) (w 0x1c4027824b18ba 0x54c24984b309f2 0x103c393883f07f6 0x1b7c05e8bdd04ee)) (q (w 0x9c4f4890b0a76 0xec2e288ab0222 0x65c00280031582 0x1b8c59f8bab035e) (w 0x172c5604027802a 0x54013803b96fa 0x31dc1bf824a804f 0x684022856b08aa))) (q (q (w 0x2b042e28021000a 0x9c00a80050006 0x3172010c0150076 0x1b8c32480ff09a2) (w 0x8a4027824101d2 0x12cc23384f900e2 0xfec07881530926 0x9dc20787270e2e)) (q (w 0x1b7c05e88ab17ba 0x6bc0cb89f5006a 0x2bc4088b3f1756 0xc0108809002a) (w 0x560108a21000a 0x7200bc0170049 0x25ca00ec82d03f6 0x2cc1ce8c0b0132)))) (q (q (q (w 0x1411f801d048e 0x1b6c39b401d95f6 0x91c66b84f514fe 0x742978a710043) (w 0x44c130401d8a5e 0x1411f8c690fe2 0x2bec00288550132 0x13440118c32804f)) (q (w 0xd940138b630fd6 0x9cc5ad8017003a 0xc00a852f15f6 0x19ec00a8977000a) (w 0x32c42f0401d802a 0x97c2f8856501be 0x327404b80b3183a 0x91c5b88a7f1406))) (q (q (w 0x8e5ad8afb000a 0x1411f823b0495 0x72a01acafb004f 0x1fac2e784d10b9a) (w 0xc201dc01516c6 0x220416f84d10222 0x5c01d88b311da 0x8c01a8a7115f6)) (q (w 0x54297801d16b6 0x5433d80050006 0xd200bc01512ee 0x15d41d4401d9a06) (w 0x92c3fe837f0c9e 0xc0f3875b0886 0xf7c00e8023800a 0x1400180171a06)))))) (q (q (q (q (q (w 0x544bb80150a5e 0x5c00a8a1e802f 0x5c00a85c8802f 0x5c00a8258802f) (w 0x10c200ac0150cf6 0xf6c125826d047a 0x1411781c3069e 0xef400c401792e2)) (q (w 0x1432c8971002e 0x33e41e1401d802a 0xf7418f886d1882 0x9400280190386) (w 0x32ca018c0150252 0x2c34005c00b0e0a 0x30d436781bf1752 0x377c1de4035800a))) (q (q (w 0x5400e80350062 0x196400b8484803b 0x440074017800a 0x2c3429584850d9e) (w 0x652007c005032e 0x13d40cf889f14e6 0x292c048886d00f2 0x1b3c4df823d146a)) (q (w 0xf6c45c8aaf0496 0x22ac5868111002e 0x94002801d032e 0x1b9a008c0150252) (w 0x4a44fc83a30472 0x9d44f24017802a 0x161c234852717f2 0x2ce4125856317e6)))) (q (q (q (w 0x70c045831f069e 0x1400c822f0dbe 0x1b40f78129004a 0x7629d8015006a) (w 0x14ec00e801700a9 0x4405d8015000a 0x5c01a8266802f 0x140018011002a)) (q (w 0x20bc1ac83d68023 0x110c125826904ca 0x2abc00280030252 0x5e0028c8b0386) (w 0x4400a8659007a 0x25da00ec0050006 0x92a00ec01d0022 0xf6c557844304ca))) (q (q (w 0xc0948197161a 0x842e44031800a 0xc2978129002e 0x54008801d000a) (w 0x257a008c01112ee 0xc7c41084d11b3a 0xf740dc881f14da 0x1f6400c81c30116)) (q (w 0x4a401288110182 0x5e0028011002a 0x2fa418789a90a41 0x208413684d11b3a) (w 0xdf4557824b103e 0x3c390808b0372 0x2c3440880c10fb2 0x4a40128017032e))))) (q (q (q (q (w 0x140018011002a 0x200c6c48a20802f 0x540028003002e 0xc7473c40118022) (w 0x56008800506a6 0x32a00bc23b0009 0xa430a401d8dd6 0x322418585270826)) (q (w 0x5344e28741098a 0x1c0c38488af0a02 0xe143c4860304fa 0x1d6c03b40218652) (w 0x1439c824f0a2e 0x168c30140298022 0xee6c58d071826 0x440f2809b08b1))) (q (q (w 0x189c67581d2808b 0x2e457d84f1092a 0x140018011074e 0x205425f8050808f) (w 0x32b42f6868b06f6 0x3172027c1e90022 0x304c08880518652 0x154c01685451a0e)) (q (w 0x2a7c0fc840f009e 0x7a4180804d0dbe 0x11c00880030082 0x11c05d80050032) (w 0xe400a80ba809f 0x13e008804f00a7 0x74409580df0161 0x295466180db0962)))) (q (q (q (w 0x34e444184f1146a 0xcf468182d315f6 0x441d385910016 0x15e00280190006) (w 0x77c12882cf13c1 0x311426e805f1382 0x16610480111632 0x16d402ec5670575)) (q (w 0x6c38d40638022 0x1514609803b0222 0x441808bab005a 0x18c125403b809a) (w 0x2a039c0050006 0x1cc05d40779b4e 0xc02b80590076 0xee02780050032))) (q (q (w 0x87400880630531 0x2ec031c0050006 0x1dc01d804b00e7 0x1400c8003009e) (w 0x219454f403b8022 0x440f181ff19da 0x13c03dc0050006 0x1b2027c0050032)) (q (w 0x6403d803b00ae 0x9ea02bc04f000a 0x18a402b804b00c6 0x6403d803b009e) (w 0xee00280030022 0x13e00885150fc9 0x21ec4f280491125 0x341a024c04d10fa)))))))) (q (q (q (q (q (q (w 0x4442a28d8b00a2 0x10416e804d0092 0xb459f80050006 0x2a7c65685350aa6) (w 0x1400181e90022 0x782020c03b009e 0x1b7c39381f90fbe 0x7a402081bd017a)) (q (w 0x14001803b01ea 0x14c02380bb0022 0x11c03640418022 0xe403640478082) (w 0xe60088041008e 0x13d427484510c6d 0xb4c26a8cc30b26 0xe9c2c8823d067a))) (q (q (w 0x1dc00280030022 0x207c56787b08083 0x161c5fc4047915a 0x109427c813f008e) (w 0x1f404c8ca7055a 0x144c2b184690896 0x262418f885100be 0x2c6453a85e90bd6)) (q (w 0xcf40da804d0022 0x82414880791c56 0x2cfc05d80050006 0x1dc002800300b2) (w 0x11e01d80390082 0x12628a836b0175 0x1c9c292846913a9 0x20d4010404f89f6)))) (q (q (q (w 0x21d4088801b11c2 0x15146c58d071826 0x54c0c1401b805a 0x134008801a80a3) (w 0x1c9c028401b80fa 0x1c405e86df168a 0x6c0cb8b3f0086 0x2ec01d80050006)) (q (w 0x10403b80470092 0x104036803b0072 0x13a00dc0390076 0x18427c84fb15fa) (w 0x82c30684770132 0x166c6878b3b16e6 0x17a42bd82810db6 0xc032856b18d6))) (q (q (w 0x44033807d000a 0xc02580bb0052 0x1dc01d8011000a 0x12c039801b0072) (w 0x1dc00880050006 0x12c036801b0072 0xc00880390036 0x25c469c401b800a)) (q (w 0xc0ff8011074e 0x6c0158029800a 0x6e008801b003e 0x4aa01cc5a7105d) (w 0x369c3b8824d09e2 0xe44bb403b8022 0x13443f540398036 0x2d8c01b8a9900d2))))) (q (q (q (q (w 0x5c01c4041967e 0x9a01cc0050006 0x644bb8b5b15ca 0x9e00d80050006) (w 0x392023cb2b0b49 0x13e403484871a3a 0x134402384fb09fa 0xe1447088350f3e)) (q (w 0x134538822d0fd6 0x126008802c808f 0x6c024804716c5 0x166c33d807d167e) (w 0xfdc07f8439131a 0xcfc1f7823f12ea 0xe400d80050006 0xd1401d40478022))) (q (q (w 0x11e013801b008e 0x140018ae5047d 0x44c0a9886a8097 0x10c0098495059e) (w 0x6f4025803b15ca 0x140018027008e 0xc00b80110072 0x5dc09b4013800a)) (q (w 0x26427c802f02e6 0x263422588f10afe 0x1d2c5d68cc71112 0xc5e684a10b4e) (w 0x1f945e2803b000a 0x5e008803d0a2a 0x9e08880cf1101 0xf441e782a90525)))) (q (q (q (w 0x64c5fc8244805f 0x1c0c38486af0e82 0xe40178b628073 0x34078818906fa) (w 0x10427a84cd00b6 0x1340088005004e 0xf459f80130036 0x1344035400d806e)) (q (w 0x202440f88050c92 0x185c2c7828a805f 0x10400481fd09e2 0xc0178027001a) (w 0x4c00d804d000a 0x1f945e2803b167e 0xdc008803d0a2a 0x9c0d34009802e))) (q (q (w 0x237c4f487a31216 0x5c00488b71022 0x26009804d0022 0x3600885a700b9) (w 0x5e00282f10005 0x6c004800d12ed 0x23b426880208013 0x3647088351136)) (q (w 0x1343f584d10395 0x2d8c03e804d001a 0x13400880271866 0xb400480130036) (w 0x173c0ea40098022 0x6c004800d9582 0x1872004c01b0cf6 0x1884270875b0b5a)))))) (q (q (q (q (q (w 0x1d6a009c011000a 0x1bc2cc823f102e 0xc008822d12ee 0x2400d803f000a) (w 0x19346a1857c8043 0xc74270875b0492 0x440f28599047e 0xbe002834d0006)) (q (w 0x2b940ef82cf0721 0xde00289750022 0xbc01b8b9b0075 0xbe002834d0006) (w 0xbc59f80210091 0xea010c0090036 0x5c009835b06a6 0x2ee40344013800a))) (q (q (w 0x1c9c21b8b630b52 0x1324270875b12ee 0x9c00d8009000a 0xf4008804d0042) (w 0x2ac178803a802f 0x1400882330006 0x8400b802792ee 0x8a00bc01b0012)) (q (w 0x1400182f104ee 0x6c004801712ee 0xb400d800d0042 0x172400d867b0022) (w 0x13cc37040098036 0x440eb81d30a72 0x44c0ad831a802f 0xb3457f8ca7002e)))) (q (q (q (w 0x5e00280030022 0xe9c01485070075 0xc046c58159008a 0x2400280030022) (w 0x141c22c800a8037 0xc00883a70052 0x126c293400b800a 0xca400e8745075e)) (q (w 0x6c6098d070222 0xc00880070346 0x2c00b8025000a 0x2c03680490012) (w 0xfe465740078012 0x327c5308097193a 0x1400180110472 0x68c00a80c68037))) (q (q (w 0x140018011003e 0x1e0048007002e 0x1400182470cf9 0x2400b80fc802b) (w 0x5f45b1401f800e 0x1400180a70d0e 0x5c012801f000e 0x7e00385c90012)) (q (w 0x1de426181910c7d 0x30c00e85310e6a 0x220416f84d10222 0x4400f88b311da) (w 0x1c01280050006 0x19ec0248009002e 0x1324013401d800e 0x740038009002e))))) (q (q (q (q (w 0x1a0c12983788043 0x1fc20081750eb6 0x1cec01084c50a46 0x1abc19283210e62) (w 0x54061807d0d66 0xc0088013014e 0x2384459801d000a 0x44400388e5106a)) (q (w 0x5c012801f1102 0xb400385c90012 0x1e003867b0022 0x1dc0ff8a030055) (w 0x5640228b3f0036 0xc00480071756 0x1e003800d000a 0x7c4016807517d5))) (q (q (w 0x99403c828b01ce 0xf74125831f0cca 0x322c0e183db155e 0x1400180110032) (w 0x260038129004a 0x1400181c31171 0xac02a400d800e 0x240bf800b0346)) (q (w 0x1400180350022 0xf2005c0070252 0xd6404585590346 0xc00880350016) (w 0x2e0038129000a 0x1c00286590005 0x11fc09c40098012 0x109420880ad18de)))) (q (q (w 0x26408c8afb131a 0x32740fe8227183a 0x32ec58a86db1406 0x54123803b14fe) (w 0x5fc01981290022 0x340028003000e 0xe00585c90012 0x1b4000826b0059)) (q (w 0xf74557825d0392 0xc4586808b006a 0x1c0018197001e 0x11000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h88 h95 h97 h103 h109 h112 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have good : Claims4 f s2082678 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3962 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,Z1754,Z2948⟩,⟨⟨Z307,(R Z4038 u103 103),Z307,Z307⟩,(R u55 Z1145 55),Z2053,Z3327⟩,⟨⟨Z513,(R Z4123 u107 107),Z513,Z513⟩,Z1337,Z2343,Z3613⟩,⟨Z718,Z1502,Z2699,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z984 18),(R u98 Z1826 98),Z2995⟩,⟨⟨Z363,Z4057,Z363,Z363⟩,Z1197,(R u34 Z2128 34),Z3439⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,Z1395,(R (R Z2456 u47 47) u64 64),Z3680⟩,⟨Z782,Z1527,Z2768,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4002,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z405 u88 88),Z4075,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1264,(R (R Z2191 u47 47) u59 59),Z3493⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1424,(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨Z817,Z1548,(R u63 (R u55 Z2808 55) 63),Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4019,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1093 18),Z1965,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4106 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),Z2269,Z3561⟩,⟨Z678,Z1444,(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),(R u55 Z2869 55),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3966 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z1766,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z314,Z4043,Z314,Z314⟩,(R (R Z1176 u88 88) u95 95),Z2067,Z3339⟩,⟨⟨Z524,(R Z4136 u112 112),Z524,Z524⟩,(R (R Z1364 u31 31) u59 59),Z2349,Z3618⟩,⟨Z722,Z1507,Z2732,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R u98 Z1836 98),Z3003⟩,⟨⟨Z377,Z4061,Z377,Z377⟩,Z1202,(R u98 Z2145 98),Z3454⟩,⟨⟨Z598,Z4152,Z598,Z598⟩,Z1401,Z2488,Z3703⟩,⟨Z786,Z1532,Z2782,Z3912⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u34 Z1924 34),Z3117⟩,⟨⟨(R u1 Z415 1),(R Z4079 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1271,Z2223,Z3500⟩,⟨Z626,Z1428,(R u55 Z2595 55),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,(R u63 (R u55 Z2817 55) 63),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z249,(R Z4025 u112 112),Z249,Z249⟩,(R u82 Z1109 82),Z2011,Z3223⟩,⟨⟨Z455,(R Z4110 u103 103),Z455,Z455⟩,(R u18 Z1303 18),(R u111 (R u109 Z2304 109) 111),Z3578⟩,⟨Z692,(R (R Z1470 u31 31) u61 61),Z2670,Z3849⟩,⟨(R u82 Z910 82),(R u34 Z1719 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3972 u79 79) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1799,Z2971⟩,⟨⟨Z320,Z4047,Z320,Z320⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u109 Z2096 109),Z3375⟩,⟨⟨Z531,(R Z4140 u112 112),Z531,Z531⟩,Z1370,(R u109 Z2363 109),Z3633⟩,⟨(R (R Z748 u31 31) u47 47),Z1512,(R (R Z2747 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R u98 Z1840 98),Z3013⟩,⟨⟨Z384,Z4065,Z384,Z384⟩,Z1242,(R u98 Z2157 98),Z3462⟩,⟨⟨Z610,Z4156,Z610,Z610⟩,Z1406,(R Z2537 u97 97),Z3719⟩,⟨Z791,Z1536,Z2789,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,Z2229,Z3525⟩,⟨Z650,Z1433,(R u55 Z2613 55),Z3799⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z3936⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R Z1126 u88 88),Z2018,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z486,(R (R Z4115 u107 107) u112 112),Z486,Z486⟩,(R u82 Z1319 82),(R u111 (R u109 Z2313 109) 111),Z3585⟩,⟨Z697,Z1481,Z2681,Z3860⟩,⟨Z917,(R u98 Z1736 98),Z2912,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3976 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z974 18),(R u34 Z1812 34),Z2989⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4051,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1190,Z2117,Z3412⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4144,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R (R Z1390 u95 95) u123 123),Z2375,Z3641⟩,⟨Z778,Z1516,(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3995 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u109 Z1898 109),Z3071⟩,⟨⟨Z401,Z4071,Z401,Z401⟩,Z1256,(R u98 Z2163 98),Z3467⟩,⟨⟨Z615,Z4160,Z615,Z615⟩,Z1413,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z796,Z1541,Z2799,Z3921⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),(R u98 Z1949 98),Z3196⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,Z2235,Z3550⟩,⟨(R u109 Z654 109),Z1439,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R u18 Z891 18),(R (R Z1655 u95 95) u128 128),(R u55 Z2862 55),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,Z1135,Z2026,Z3319⟩,⟨⟨Z501,(R Z4119 u107 107),Z501,Z501⟩,(R u82 Z1329 82),(R (R u109 Z2327 109) u125 125),Z3591⟩,⟨Z710,(R (R Z1497 u95 95) u125 125),Z2692,Z3864⟩,⟨Z940,(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3963 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z952,Z1755,Z2958⟩,⟨⟨Z308,(R Z4039 u107 107),Z308,Z308⟩,(R u55 Z1148 55),Z2056,Z3328⟩,⟨⟨Z518,(R Z4133 u112 112),Z518,Z518⟩,Z1341,Z2344,Z3614⟩,⟨Z719,Z1503,Z2700,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u98 Z1827 98),Z2997⟩,⟨⟨Z369,Z4058,Z369,Z369⟩,Z1199,(R u34 Z2131 34),Z3445⟩,⟨⟨Z593,Z4149,Z593,Z593⟩,Z1398,(R (R Z2458 u47 47) u64 64),Z3683⟩,⟨Z783,Z1528,Z2773,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z172,Z4004,Z172,Z172⟩,Z1059,(R u34 Z1918 34),Z3111⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,Z1265,(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨⟨Z620,Z4165,Z620,Z620⟩,Z1425,(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z820,Z1551,(R u63 (R u55 Z2811 55) 63),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u55 Z1968 55),Z3220⟩,⟨⟨(R u65 Z449 65),(R Z4107 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),(R (R Z2270 u107 107) u112 112),Z3572⟩,⟨Z680,Z1446,Z2647,Z3835⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2878,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z1769,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z315,Z4044,Z315,Z315⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2080,Z3341⟩,⟨⟨Z525,(R Z4137 u112 112),Z525,Z525⟩,(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3619⟩,⟨Z729,Z1508,Z2733,Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),(R u98 Z1837 98),Z3004⟩,⟨⟨Z378,Z4062,Z378,Z378⟩,Z1205,(R u98 Z2148 98),Z3456⟩,⟨⟨Z603,Z4153,Z603,Z603⟩,Z1402,Z2499,Z3706⟩,⟨Z787,Z1533,Z2783,Z3913⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,Z1069,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4081 u107 107),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,Z2224,Z3505⟩,⟨Z630,Z1429,(R u55 Z2600 55),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),Z1618,(R u63 (R u55 Z2820 55) 63),Z3933⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,(R u82 Z1119 82),Z2013,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z472,(R Z4111 u103 103),Z472,Z472⟩,(R u18 Z1305 18),(R u111 (R u109 Z2306 109) 111),Z3579⟩,⟨Z693,(R (R Z1471 u31 31) u61 61),Z2678,Z3854⟩,⟨(R u82 Z912 82),(R u34 Z1720 34),(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3973 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,(R u34 Z1800 34),Z2972⟩,⟨⟨Z323,Z4048,Z323,Z323⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2097 109),Z3385⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1375,(R u109 Z2364 109),Z3635⟩,⟨(R (R Z749 u31 31) u47 47),Z1513,(R (R Z2748 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u98 Z1841 98),Z3015⟩,⟨⟨Z388,(R Z4067 u103 103),Z388,Z388⟩,Z1248,(R u98 Z2158 98),Z3463⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,Z1407,(R Z2538 u97 97),Z3722⟩,⟨Z792,Z1538,Z2793,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R u98 Z1942 98),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,Z2230,Z3543⟩,⟨(R u109 Z651 109),Z1436,Z2624,Z3800⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2826 55) 63),Z3937⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,Z1129,Z2019,(R Z3229 u128 128)⟩,⟨⟨Z488,(R Z4116 u107 107),Z488,Z488⟩,(R u82 Z1322 82),(R u111 (R u109 Z2315 109) 111),Z3586⟩,⟨Z700,Z1490,Z2682,Z3861⟩,⟨Z934,(R u98 Z1737 98),Z2922,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3977 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),(R u34 Z1813 34),Z2991⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4053 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1191,(R u34 Z2119 34),Z3417⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R (R Z1392 u95 95) u123 123),(R Z2381 u112 112),Z3642⟩,⟨Z779,Z1519,Z2753,Z3903⟩⟩,⟨⟨⟨Z141,(R Z3996 u107 107),Z141,Z141⟩,Z1052,(R (R Z1901 u97 97) u103 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z402 u88 88),Z4072,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1259,Z2166,Z3488⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,Z1420,(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨Z797,Z1542,Z2802,Z3922⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1287,Z2240,Z3553⟩,⟨(R u109 Z663 109),Z1440,(R Z2643 u119 119),Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2863 55),Z3941⟩⟩,⟨⟨⟨Z302,Z4034,Z302,Z302⟩,(R u55 Z1136 55),Z2028,Z3321⟩,⟨⟨(R Z507 u66 66),(R Z4120 u107 107),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1331 82),Z2329,Z3595⟩,⟨Z713,(R (R Z1499 u95 95) u125 125),Z2693,Z3866⟩,⟨Z948,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3964 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,Z1763,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z309,(R Z4041 u112 112),Z309,Z309⟩,(R Z1150 u31 31),(R (R Z2059 u103 103) u112 112),Z3333⟩,⟨⟨Z519,(R Z4134 u112 112),Z519,Z519⟩,Z1344,Z2345,Z3615⟩,⟨Z720,Z1504,(R u55 Z2701 55),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2998⟩,⟨⟨Z372,Z4059,Z372,Z372⟩,Z1200,(R u34 Z2135 34),Z3449⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,Z1399,(R (R Z2459 u47 47) u64 64),Z3684⟩,⟨Z784,Z1529,Z2776,Z3910⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,Z1063,(R u34 Z1922 34),Z3112⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨⟨Z621,Z4167,Z621,Z621⟩,Z1426,(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨(R (R Z825 u79 79) u112 112),Z1552,(R u63 (R u55 Z2814 55) 63),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4022 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R u55 Z1977 55),Z3221⟩,⟨⟨(R u65 Z450 65),(R Z4108 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R (R Z2271 u107 107) u112 112),Z3574⟩,⟨Z681,Z1447,Z2664,Z3840⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2897,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3969 u79 79) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z1782,Z2965⟩,⟨⟨Z317,Z4045,Z317,Z317⟩,(R (R Z1178 u88 88) u119 119),(R Z2086 u45 45),Z3352⟩,⟨⟨Z529,(R Z4138 u112 112),Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3620⟩,⟨Z735,Z1509,Z2736,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u98 Z1838 98),Z3007⟩,⟨⟨Z380,Z4063,Z380,Z380⟩,Z1235,(R u98 Z2151 98),Z3458⟩,⟨⟨Z604,Z4154,Z604,Z604⟩,Z1403,Z2511,Z3716⟩,⟨Z789,Z1534,Z2787,Z3914⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1070,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4085 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,Z2226,Z3506⟩,⟨Z632,Z1430,(R u55 Z2601 55),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),Z3934⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4027,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1120 82),Z2015,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z483 u2 2),(R Z4112 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1308 18),(R u109 Z2307 109),Z3581⟩,⟨Z694,(R (R Z1473 u31 31) u61 61),Z2679,Z3858⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3974 u79 79),Z88,Z88⟩,Z970,(R u34 Z1810 34),Z2977⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,Z1184,(R u109 Z2109 109),Z3395⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,Z1381,(R u109 Z2365 109),Z3637⟩,⟨(R (R Z750 u31 31) u47 47),Z1514,(R (R Z2750 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3993 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,Z1852,Z3016⟩,⟨⟨Z397,(R Z4068 u107 107),Z397,Z397⟩,Z1251,(R u98 Z2160 98),Z3464⟩,⟨⟨Z613,Z4158,Z613,Z613⟩,Z1411,(R Z2539 u97 97),Z3724⟩,⟨Z793,Z1539,Z2794,Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4013,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z3177⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1283,Z2231,Z3545⟩,⟨Z652,Z1437,Z2630,Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1653 u88 88) u95 95),Z2859,Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4031,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1130,Z2020,Z3317⟩,⟨⟨Z497,(R Z4117 u107 107),Z497,Z497⟩,(R u82 Z1323 82),(R u111 (R u109 Z2317 109) 111),Z3587⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2690,Z3862⟩,⟨Z935,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3978 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z982 18),(R u34 Z1814 34),Z2992⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4054 u107 107),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1192,(R u34 Z2122 34),Z3420⟩,⟨⟨Z588,Z4146,Z588,Z588⟩,(R (R Z1393 u95 95) u123 123),Z2446,Z3644⟩,⟨Z780,Z1520,Z2755,Z3904⟩⟩,⟨⟨⟨Z147,(R Z3999 u112 112),Z147,Z147⟩,Z1053,Z1905,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4073,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1260,Z2174,Z3489⟩,⟨⟨Z617,Z4162,Z617,Z617⟩,Z1421,(R u34 (R u18 Z2561 18) 34),Z3759⟩,⟨Z814,Z1545,Z2804,Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4017,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),Z1955,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),(R (R Z4103 u103 103) u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2242,Z3559⟩,⟨(R u109 Z664 109),Z1441,(R Z2644 u123 123),Z3823⟩,⟨(R u82 Z901 82),(R (R (R Z1657 u88 88) u95 95) u128 128),(R u55 Z2865 55),Z3942⟩⟩,⟨⟨⟨Z304,Z4035,Z304,Z304⟩,(R u55 Z1139 55),Z2029,Z3323⟩,⟨⟨(R Z510 u66 66),(R Z4121 u107 107),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),Z2341,Z3596⟩,⟨Z716,Z1500,Z2696,Z3868⟩,⟨Z949,Z1746,Z2946,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3965 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,Z1764,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z310,Z4042,Z310,Z310⟩,Z1167,Z2064,Z3337⟩,⟨⟨Z522,(R Z4135 u112 112),Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),Z2348,Z3616⟩,⟨Z721,Z1506,(R Z2725 u61 61),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u98 Z1829 98),Z3001⟩,⟨⟨Z375,Z4060,Z375,Z375⟩,Z1201,(R u34 Z2137 34),Z3452⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,Z1400,(R (R Z2460 u47 47) u64 64),Z3697⟩,⟨Z785,Z1530,Z2781,Z3911⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,Z1064,(R u34 Z1923 34),Z3113⟩,⟨⟨(R u1 Z411 1),Z4078,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,(R (R Z2196 u47 47) u59 59),Z3498⟩,⟨Z624,Z1427,Z2594,Z3765⟩,⟨(R (R Z827 u79 79) u112 112),Z1606,(R u63 (R u55 Z2815 55) 63),(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z244,(R Z4023 u107 107),Z244,Z244⟩,(R u82 Z1108 82),(R Z1980 u47 47),Z3222⟩,⟨⟨(R u65 Z452 65),(R Z4109 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),(R u111 (R u109 Z2303 109) 111),Z3575⟩,⟨Z691,(R (R Z1469 u31 31) u61 61),Z2665,Z3848⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3970 u79 79) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2966⟩,⟨⟨Z318,Z4046,Z318,Z318⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2089 u45 45),Z3355⟩,⟨⟨Z530,(R Z4139 u112 112),Z530,Z530⟩,Z1369,(R u109 Z2362 109),Z3632⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,Z2745,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3987,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1021 u88 88),(R u98 Z1839 98),Z3010⟩,⟨⟨Z383,Z4064,Z383,Z383⟩,Z1239,(R u98 Z2154 98),Z3460⟩,⟨⟨Z609,Z4155,Z609,Z609⟩,Z1404,Z2525,Z3718⟩,⟨Z790,Z1535,Z2788,Z3915⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1072,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,Z2228,Z3521⟩,⟨(R Z643 u45 45),Z1432,Z2604,Z3795⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),Z3935⟩⟩,⟨⟨⟨Z275,Z4028,Z275,Z275⟩,(R u82 Z1121 82),Z2016,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),(R Z4113 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1316 82),(R u109 Z2309 109),Z3582⟩,⟨Z695,Z1478,Z2680,Z3859⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),(R (R Z2911 u88 88) u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3975 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),(R u34 Z1811 34),Z2978⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,Z1187,(R (R Z2114 u97 97) u107 107),Z3399⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4143,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1389 u95 95) u123 123),Z2374,Z3639⟩,⟨Z777,Z1515,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3994 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u109 Z1886 109),Z3017⟩,⟨⟨(R Z400 u88 88),(R Z4070 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1254,(R u98 Z2161 98),Z3465⟩,⟨⟨Z614,Z4159,Z614,Z614⟩,Z1412,(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨Z795,Z1540,Z2795,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4014,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z3195⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1285,Z2233,Z3547⟩,⟨(R u109 Z653 109),Z1438,(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u55 Z2860 55),Z3939⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4032,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1133 55),Z2021,Z3318⟩,⟨⟨Z498,(R Z4118 u107 107),Z498,Z498⟩,(R u82 Z1325 82),(R u109 Z2320 109),Z3589⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),Z2691,Z3863⟩,⟨Z937,(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3979 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z1824,Z2994⟩,⟨⟨Z353,(R Z4056 u112 112),Z353,Z353⟩,Z1196,(R u34 Z2125 34),Z3437⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,Z1394,Z2450,Z3656⟩,⟨Z781,Z1525,Z2767,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4000 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z404 u88 88),Z4074,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1262,Z2185,Z3491⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1423,(R u98 (R u82 Z2577 82) 98),Z3760⟩,⟨Z815,Z1546,Z2805,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u55 Z1964 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4105 u103 103) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),Z2265,Z3560⟩,⟨Z671,Z1442,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u82 Z902 82),(R (R Z1658 u88 88) u128 128),(R u55 Z2866 55),Z3943⟩⟩,⟨⟨⟨Z305,Z4036,Z305,Z305⟩,(R u55 Z1142 55),Z2031,Z3325⟩,⟨⟨Z512,(R Z4122 u107 107),Z512,Z512⟩,(R u82 Z1334 82),Z2342,Z3602⟩,⟨Z717,Z1501,Z2697,Z3873⟩,⟨Z950,Z1751,Z2947,(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
