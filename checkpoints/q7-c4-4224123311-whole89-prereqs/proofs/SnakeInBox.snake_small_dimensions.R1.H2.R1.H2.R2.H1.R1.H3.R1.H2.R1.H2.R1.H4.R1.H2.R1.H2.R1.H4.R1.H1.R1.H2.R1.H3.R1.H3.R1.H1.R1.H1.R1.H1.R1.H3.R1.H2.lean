import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16644595832) (lf 548871) (lf 548871)) (lf 12953460909) (lf 119311441764505) (lf 3522841)) (node (node (lf 1204243) (lf 16913465464) (lf 1204243) (lf 1204243)) (lf 106115288719529) (lf 1585320401323098144) (lf 3457383)) (node (lf 7969822190145161576596) (lf 127007083520135) (lf 129758144512170) (lf 1277987)) (node (lf 1400995) (lf 50033618231379) (lf 134706483601589) (lf 105565330604086))) (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 8855301943827363070096) (lf 9150593986187843240088) (lf 3211569)) (node (lf 117108257235091) (lf 9150449853405299277976) (lf 8634112179769926238370) (lf 3424633)) (node (lf 1288047087694561294) (lf 15638143177) (lf 9298226494919463764140) (lf 16241623154)) (node (lf 1324114368157466630) (lf 8043744303020015894674) (lf 16577781975) (lf 12482797626))) (node (node (node (lf 92919001391241) (lf 16913219674) (lf 92919001391241) (lf 92919001391241)) (lf 8929061901273753084066) (lf 1810525) (lf 3522881)) (node (lf 47832447049751) (lf 106115221553312) (lf 128108608643239) (lf 13087408144)) (node (lf 53330676293663) (lf 14832738507) (lf 132506789224625) (lf 131951999451166)) (node (lf 12416589993) (lf 14832803989) (lf 1121531563521802424) (lf 12885540928))) (node (node (node (lf 9731956871) (lf 2064485) (lf 9731956871) (lf 9731956871)) (lf 101717107957927) (lf 123709890863261) (lf 3539287)) (node (lf 118209782145159) (lf 1679555) (lf 136904835915945) (lf 102264782405656)) (node (lf 106113677893785) (lf 62128917192783) (lf 134706483585203) (lf 14362001443)) (node (lf 8633913990596238000266) (lf 8191327264458147414166) (lf 3252619) (lf 14630469699)))) (node (node (node (node (lf 1335431) (lf 14630469710) (lf 1335431) (lf 1335431)) (lf 11879653521) (lf 136903762043081) (lf 3490079)) (node (lf 417811) (lf 136901614297257) (lf 123710025212065) (lf 3309935)) (node (lf 3959676947) (lf 1646665) (lf 139104396091627) (lf 12886179904)) (node (lf 1384611) (lf 63227757748243) (lf 139104664330421) (lf 117659958689846))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 11289920815357025861650) (lf 1794139) (lf 3424567)) (node (lf 117110136316053) (lf 12550815914) (lf 860261) (lf 3187075)) (node (lf 87971601760398) (lf 50033081294923) (lf 925775) (lf 100066161770526)) (node (lf 100616656707719) (lf 6241820755) (lf 2039929) (lf 119859250413626))) (node (node (node (lf 900812294652502150) (lf 131956428636256) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416622771) (lf 123709890978005) (lf 3260741)) (node (lf 87421443301511) (lf 680003) (lf 127008828350631) (lf 123154966773776)) (node (lf 53330676293649) (lf 15906611405) (lf 132506990543024) (lf 12214255651)) (node (lf 15637881001) (lf 1540279456911474710) (lf 139104597410012) (lf 12885729344))) (node (node (node (lf 711647915559436422) (lf 133056342933606) (lf 711647915559436422) (lf 711647915559436422)) (lf 1107986675685277862) (lf 9298167940976811344076) (lf 3490139)) (node (lf 84628054252200188107210772) (lf 1876169) (lf 132506789159081) (lf 10201186328)) (node (lf 123708011454621) (lf 62128917192721) (lf 1108019665060905138) (lf 15033720928)) (node (lf 129754184655018) (lf 9076798001593970114710) (lf 3350935) (lf 827459)))) (node (node (node (node (lf 1597579) (lf 15435874382) (lf 1597579) (lf 1597579)) (lf 16174686353) (lf 123709622493337) (lf 3227941)) (node (lf 14161191059) (lf 136901614280857) (lf 1013431976714764496) (lf 3506547)) (node (lf 155037179789330) (lf 5973286921) (lf 139104127639725) (lf 14362574934)) (node (lf 1482921) (lf 118211795902611) (lf 9298276040562678857908) (lf 15369420854))) (node (node (node (lf 10134610055) (lf 123159932829786) (lf 10134610055) (lf 10134610055)) (lf 102816485367955) (lf 122610379350219) (lf 3244349)) (node (lf 17044108140563) (lf 2588730) (lf 1941733) (lf 83572547584016)) (node (lf 999887088878010510) (lf 129207314768011) (lf 1648379043383132238) (lf 13087522846)) (node (lf 15503646887) (lf 14564368595) (lf 1693419987324829752) (lf 126456320278586))) (node (node (node (lf 111062084075659) (lf 15436914790) (lf 111062084075659) (lf 111062084075659)) (lf 16443187381) (lf 139103053766869) (lf 3342667)) (node (lf 118207768879239) (lf 1728707) (lf 1108013067185733798) (lf 131951059927056)) (node (lf 123705863954589) (lf 44535523106831) (lf 64329148424243) (lf 12885426211)) (node (lf 15772000427) (lf 119311441748167) (lf 139104597410012) (lf 131954281152576))) (node (node (node (lf 88520417992841) (lf 133056611369066) (lf 88520417992841) (lf 88520417992841)) (lf 1515577) (lf 15101321431) (lf 3375457)) (node (lf 119307280507029) (lf 1026937276964864194) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 123708011454609) (lf 132506252353737) (lf 66528306159701) (lf 16107044899)) (node (lf 11476983951) (lf 66526963769431) (lf 3547567) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 16643981390) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 136904298930329) (lf 3162407)) (node (lf 945853788350218387) (lf 136901614182553) (lf 1013430876934635680) (lf 3309941)) (node (lf 14765260957) (lf 13490512009) (lf 132507057627309) (lf 1876124)) (node (lf 1876149) (lf 120410953375891) (lf 16712130743) (lf 133053121708086))) (node (node (node (lf 13355901063) (lf 128657491050586) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 122060556427474) (lf 3408193)) (node (lf 47832447000599) (lf 12953518256) (lf 7047274535) (lf 100065222246416)) (node (lf 35736342749209) (lf 1679437) (lf 7583965233) (lf 123155906297886)) (node (lf 11879653543) (lf 14832836821) (lf 136905641107641) (lf 136351925076026))) (node (node (node (lf 1216014781417381894) (lf 16241279077) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1396146674501828646) (lf 139103053766813) (lf 3408215)) (node (lf 118209782145171) (lf 696387) (lf 136905372803303) (lf 10470227992)) (node (lf 106113677910161) (lf 12322785372643846045710) (lf 1666395090623021106) (lf 1335363)) (node (lf 12550758539) (lf 122609976631495) (lf 3187075) (lf 639043))) (node (node (node (lf 936836693155233928) (lf 136355548954736) (lf 936836693155233928) (lf 936836693155233928)) (lf 66524816023577) (lf 14967038111) (lf 3539297)) (node (lf 119309428007061) (lf 47834057990151) (lf 130307900334251) (lf 133051108442136)) (node (lf 319523) (lf 1080987069898653896) (lf 136905641320661) (lf 16644333688)) (node (lf 11409866894) (lf 66526963769417) (lf 3178773) (lf 16107724912))))) (node (node (node (node (node (lf 1161964990027153414) (lf 2064451) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11879686289) (lf 123709622509769) (lf 3277083)) (node (lf 172051) (lf 106115288719513) (lf 1585320401323032608) (lf 3211625)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 129758144315562) (lf 1335452)) (node (lf 1466531) (lf 63227757764691) (lf 139104933028053) (lf 12214362166))) (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 1466419) (lf 9150562459341049888920) (lf 3309875)) (node (lf 99516339626131) (lf 1531963) (lf 8929260084949279064226) (lf 3449251)) (node (lf 122606352326807) (lf 14564270217) (lf 9298240007367613317292) (lf 16644276344)) (node (lf 12282306727) (lf 8929188018558074372242) (lf 16577781943) (lf 13087752250))) (node (node (node (lf 110511187435657) (lf 15369764960) (lf 110511187435657) (lf 110511187435657)) (lf 8929043885775664726162) (lf 53332555817045) (lf 3547567)) (node (lf 87421443301523) (lf 1597507) (lf 135805324288167) (lf 9664315408)) (node (lf 35736342700049) (lf 15906480331) (lf 132506990739664) (lf 133051511095326)) (node (lf 11879653513) (lf 16443416725) (lf 1121531562716496056) (lf 117660629778496))) (node (node (node (lf 10671497359) (lf 2064613) (lf 10671497359) (lf 10671497359)) (lf 101717107957911) (lf 139103322218653) (lf 3359067)) (node (lf 7895918115861830975622) (lf 1745091) (lf 128108608430249) (lf 105563317338136)) (node (lf 123705863938201) (lf 53331750412305) (lf 133605898215603) (lf 14362632278)) (node (lf 11879686315) (lf 9076798002144061571222) (lf 3260675) (lf 14631329882)))) (node (node (node (node (lf 1597575) (lf 15033172046) (lf 1597575) (lf 1597575)) (lf 16174686377) (lf 119311441666201) (lf 3522847)) (node (lf 679955) (lf 136901614297241) (lf 123710025179297) (lf 3482023)) (node (lf 6107160595) (lf 5436416071) (lf 132507057873101) (lf 1278019)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 9298276040563618513076) (lf 119858981978166))) (node (node (node (lf 9597689991) (lf 133055269191766) (lf 9597689991) (lf 9597689991)) (lf 102816619602099) (lf 6107586635) (lf 3506487)) (node (lf 954862087250813074) (lf 1532082) (lf 958565) (lf 3219847)) (node (lf 999887088878010510) (lf 58829979639883) (lf 876647) (lf 102265185058846)) (node (lf 127005875314855) (lf 7852433491) (lf 1693419988130267224) (lf 123157785346106))) (node (node (node (lf 11476787339) (lf 133055940280416) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 123709890977997) (lf 3293509)) (node (lf 100615985504407) (lf 811075) (lf 1108013067185963206) (lf 15369109520)) (node (lf 88521357631641) (lf 1062970472298815690) (lf 132506722107568) (lf 12215148598)) (node (lf 15637749897) (lf 1540279456911376406) (lf 16980541676) (lf 15369502784))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 1107986675685277846) (lf 8265136760400524181660) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 1745101) (lf 136904835670185) (lf 117657945423896)) (node (lf 106113677861009) (lf 132506252353741) (lf 1099011914909499570) (lf 1335397)) (node (lf 11879669927) (lf 1777753) (lf 3449251) (lf 1597541)))) (node (node (node (node (lf 1335443) (lf 15704342606) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 136903762026649) (lf 3260709)) (node (lf 12013723795) (lf 106115288604825) (lf 1013431976714764448) (lf 3539315)) (node (lf 10738704532) (lf 14027399367) (lf 130307900154029) (lf 14631010394)) (node (lf 1876137) (lf 133605361361107) (lf 16712130803) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 14630559834) (lf 11208351879) (lf 11208351879)) (lf 133603213615283) (lf 121510733439179) (lf 3277117)) (node (lf 47830433718291) (lf 2588736) (lf 2007269) (lf 10470162448)) (node (lf 122056462221454) (lf 1053962173263995074) (lf 1974385) (lf 10603839518)) (node (lf 15503515783) (lf 14832804051) (lf 136905775554777) (lf 128655343566906))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 16443154581) (lf 121510733455517) (lf 3359055)) (node (lf 118209782161559) (lf 1859779) (lf 1108012517094375590) (lf 133050571571216)) (node (lf 88521357598865) (lf 5436465167) (lf 1666395641519816786) (lf 12886237248)) (node (lf 102815948431499) (lf 119311441748119) (lf 2023647) (lf 133053792796736))) (node (node (node (lf 114908697059465) (lf 136355146301546) (lf 114908697059465) (lf 114908697059465)) (lf 35737953558553) (lf 15101321375) (lf 3440993)) (node (lf 101715631349911) (lf 1630279) (lf 1925227) (lf 126454038577176)) (node (lf 8264866511433774596240) (lf 123709085524113) (lf 1675403390463279188) (lf 16107462768)) (node (lf 11812552870) (lf 53332287348761) (lf 3178761) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 2064462) (lf 1006706695) (lf 1006706695)) (lf 132504104607913) (lf 136903761928345) (lf 3211559)) (node (lf 151738241949714) (lf 7084382990303170461848) (lf 1859683) (lf 3342709)) (node (lf 14765236372) (lf 14564335817) (lf 139104127393965) (lf 15436316774)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 16577880295) (lf 136351656640566))) (node (node (node (lf 13356032135) (lf 131956025983066) (lf 13356032135) (lf 13356032135)) (lf 133602945163411) (lf 122060556427466) (lf 3440961)) (node (lf 30238650327059) (lf 12953518240) (lf 6912794663) (lf 102264245534736)) (node (lf 53328528793625) (lf 6241787981) (lf 132507057856721) (lf 15369224222)) (node (lf 12416524455) (lf 16443449557) (lf 136904835801273) (lf 16912957498))) (node (node (node (lf 87420906365067) (lf 16242221170) (lf 87420906365067) (lf 87420906365067)) (lf 1396146674501828630) (lf 139103322218709) (lf 3424599)) (node (lf 100615985488007) (lf 630857) (lf 132506789404873) (lf 86871619387416)) (node (lf 123705863954577) (lf 1712209) (lf 135806129692851) (lf 1597603)) (node (lf 15772115115) (lf 118211661586583) (lf 3195139) (lf 1597518))) (node (node (node (lf 936845490254913678) (lf 16913399920) (lf 936845490254913678) (lf 936845490254913678)) (lf 106115288719541) (lf 1008928926708973726) (lf 3162467)) (node (lf 119309428072601) (lf 98531217785703672605851654) (lf 130307900137643) (lf 136349643374616)) (node (lf 417827) (lf 1008921229187940496) (lf 136905641320629) (lf 2064419)) (node (lf 1450033) (lf 66526963769369) (lf 3375385) (lf 16241279043))))) (node (node (node (node (node (lf 1138823) (lf 2064579) (lf 1138823) (lf 1138823)) (lf 16174686381) (lf 136904298930391) (lf 3359007)) (node (lf 3422724115) (lf 136902151184567) (lf 1585320401054597152) (lf 3342697)) (node (lf 7969822190145161576584) (lf 963880284776317062) (lf 1062978719843958954) (lf 12215091254)) (node (lf 1859747) (lf 63228026216531) (lf 139104933028021) (lf 13087719478))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 63225878470707) (lf 9150593986187843141784) (lf 3359031)) (node (lf 99516339658901) (lf 483379) (lf 8929278099347788546210) (lf 3506553)) (node (lf 122606352326799) (lf 15638012041) (lf 925803) (lf 2064540)) (node (lf 11342766215) (lf 8929206032956583854226) (lf 16577650871) (lf 12482887738))) (node (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 8929061900174174208146) (lf 53332555817037) (lf 3178821)) (node (lf 100615582834835) (lf 581699) (lf 128108608413863) (lf 117657408552976)) (node (lf 53328528744465) (lf 14832771277) (lf 132506990739632) (lf 136350046027806)) (node (lf 15637815465) (lf 1761367) (lf 1121530463204868280) (lf 119859653066816))) (node (node (node (lf 10671480971) (lf 128658296356966) (lf 10671480971) (lf 10671480971)) (lf 100617327796375) (lf 139103053717661) (lf 3391835)) (node (lf 7896026202252887867526) (lf 1679561) (lf 136905372803273) (lf 10201096216)) (node (lf 106113677893777) (lf 62127843434513) (lf 1108019665061036242) (lf 14630469667)) (node (lf 15906218155) (lf 9076770979996205891734) (lf 3293443) (lf 15033172035)))) (node (node (node (node (lf 1204363) (lf 827470) (lf 1204363) (lf 1204363)) (lf 12953460881) (lf 136903762043033) (lf 3178789)) (node (lf 10134659219) (lf 106115288703129) (lf 123710025113761) (lf 3359091)) (node (lf 6107389983) (lf 7047094345) (lf 132507057873069) (lf 1597596)) (node (lf 1482915) (lf 120410953392339) (lf 9150688575524852891828) (lf 123157516910646))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 100617462112403) (lf 1558296054712647754) (lf 3522871)) (node (lf 954862087519248530) (lf 1532074) (lf 1876195) (lf 3416479)) (node (lf 122056529404054) (lf 12175328513094859710530) (lf 876623) (lf 105563719991326)) (node (lf 127004935774343) (lf 6241820693) (lf 1693419988130267192) (lf 12483076154))) (node (node (node (lf 13624270987) (lf 136354475212896) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 139103322218715) (lf 3342661)) (node (lf 118208171548823) (lf 1630403) (lf 1108013067185963174) (lf 126453501706256)) (node (lf 88521357631633) (lf 5436465227) (lf 1085497268139327664) (lf 12482723875)) (node (lf 12550774955) (lf 1540278906820018198) (lf 16980541660) (lf 126456722931776))) (node (node (node (lf 44533509398543) (lf 16913317990) (lf 44533509398543) (lf 44533509398543)) (lf 1107986675685179542) (lf 9298154428528259072156) (lf 3342685)) (node (lf 84122774184073) (lf 1876173) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 123705863905425) (lf 123709085556881) (lf 1108019114164240562) (lf 15436374118)) (node (lf 11879669903) (lf 53332287348821) (lf 3482023) (lf 1876163)))) (node (node (node (node (lf 1597587) (lf 16107044942) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 136904298930377) (lf 3309861)) (node (lf 14161207443) (lf 136902151184553) (lf 1013431976714698912) (lf 3178869)) (node (lf 120957017759892) (lf 14564270279) (lf 139104396091597) (lf 15033663584)) (node (lf 1482925) (lf 120410819158163) (lf 16712130791) (lf 128655075131446))) (node (node (node (lf 13355835527) (lf 15369715802) (lf 13355835527) (lf 13355835527)) (lf 133602810945683) (lf 122610245066955) (lf 3350935)) (node (lf 30238650343447) (lf 1581121) (lf 1892455) (lf 86871082516496)) (node (lf 1318945) (lf 981896882577490058) (lf 7584161873) (lf 117658348077086)) (node (lf 127005875298439) (lf 16443416787) (lf 136905641238745) (lf 131953878499386))) (node (node (node (lf 43432789811215) (lf 16107044965) (lf 43432789811215) (lf 43432789811215)) (lf 1098979476296319124) (lf 139103053766861) (lf 3342675)) (node (lf 100615985488019) (lf 598083) (lf 1908841) (lf 136349106503696)) (node (lf 106113677910169) (lf 5302214727) (lf 1666395641519816754) (lf 548899)) (node (lf 129205167038635) (lf 122610110881991) (lf 2015454) (lf 136352327729216))) (node (node (node (lf 114909770817679) (lf 16913350762) (lf 114909770817679) (lf 114909770817679)) (lf 66524816023607) (lf 14967070935) (lf 3490145)) (node (lf 119307817394327) (lf 47834058006599) (lf 7181459531) (lf 128653061865496)) (node (lf 8265006124671624741008) (lf 132505178546321) (lf 1675405039932047444) (lf 16241279011)) (node (lf 11812552846) (lf 66526426882073) (lf 3244303) (lf 15705071722)))) (node (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 9150593986187843240136) (lf 3309863)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 120957017759892) (lf 15638077641) (lf 9298240007368016167084) (lf 15704752234)) (node (lf 1368103) (lf 133605361344659) (lf 16577880279) (lf 16912924726))) (node (node (node (lf 1188989885655097350) (lf 133055537627226) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 133603213598867) (lf 120960977617098) (lf 3473729)) (node (lf 30238650327047) (lf 12953452704) (lf 13208337187768711561254) (lf 105562780467216)) (node (lf 35736342749201) (lf 761933) (lf 132507057856689) (lf 126454441230366)) (node (lf 11342766217) (lf 14564368533) (lf 1121531563521933528) (lf 12885450816))) (node (node (node (lf 9731956875) (lf 16643981413) (lf 9731956875) (lf 9731956875)) (lf 1396146674501730326) (lf 123709890928797) (lf 3473751)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 132506789404841) (lf 10939990040)) (node (lf 123708011454623) (lf 53331750412365) (lf 134706483716307) (lf 639011)) (node (lf 15771984011) (lf 122609976533143) (lf 3219847) (lf 14362001475))) (node (node (node (lf 7674638256168252850312) (lf 136355683172466) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107974297) (lf 1843297) (lf 3309923)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 129207851638955) (lf 16912678936)) (node (lf 811043) (lf 1080978823225868432) (lf 139104664576213) (lf 2064547)) (node (lf 62126769446929) (lf 123709622509781) (lf 3424537) (lf 16241942642))))) (node (node (node (node (node (lf 1204359) (lf 14362001486) (lf 1204359) (lf 1204359)) (lf 12953460905) (lf 123709622509721) (lf 3440927)) (node (lf 188435) (lf 101717107875993) (lf 123710025212113) (lf 3285391)) (node (lf 7969822190145161560200) (lf 1035937878814244998) (lf 129207784521898) (lf 12483526714)) (node (lf 19596607522) (lf 50033618214931) (lf 136905641074869) (lf 12214452278))) (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 63225610002451) (lf 9150593986187708924056) (lf 3408183)) (node (lf 117108525703317) (lf 12550815914) (lf 827491) (lf 3539321)) (node (lf 122606218043535) (lf 1663051) (lf 925799) (lf 10940039198)) (node (lf 15503532199) (lf 1744981) (lf 9150697582724241866934) (lf 117660227125306))) (node (node (node (lf 900812294115631238) (lf 128657893703776) (lf 900812294115631238) (lf 900812294115631238)) (lf 8929061901273685835922) (lf 1567303803656110156) (lf 3227973)) (node (lf 118207768879251) (lf 614467) (lf 135805190037671) (lf 119856431841296)) (node (lf 53330676293657) (lf 15906513101) (lf 1085497268139327664) (lf 16912728094)) (node (lf 12416524425) (lf 1540279456911474758) (lf 139104664527069) (lf 123158187999296))) (node (node (node (lf 10671480967) (lf 131956831289446) (lf 10671480967) (lf 10671480967)) (lf 135801968320663) (lf 139103053652125) (lf 3440987)) (node (lf 1253401) (lf 1745097) (lf 136905372803241) (lf 13087473688)) (node (lf 123705863938193) (lf 53331750395921) (lf 1108019665061036210) (lf 14631067738)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 3326211) (lf 15033983072)))) (node (node (node (node (lf 1335435) (lf 1876046) (lf 1335435) (lf 1335435)) (lf 16174817457) (lf 136904298930389) (lf 3195173)) (node (lf 12013707411) (lf 136902151184565) (lf 123709890896033) (lf 3391859)) (node (lf 6107389971) (lf 5436416009) (lf 139104127639757) (lf 1278030)) (node (lf 1417385) (lf 133605092925651) (lf 9298262528114529304756) (lf 12214640694))) (node (node (node (lf 13355786375) (lf 16913186902) (lf 13355786375) (lf 13355786375)) (lf 133602945179827) (lf 122610379350227) (lf 3178813)) (node (lf 1237015) (lf 12550815914) (lf 1908965) (lf 3383707)) (node (lf 122056529404046) (lf 129207314784459) (lf 843855) (lf 10603749406)) (node (lf 12282290311) (lf 7852433429) (lf 1693419988130136120) (lf 15369453626))) (node (node (node (lf 13624500363) (lf 16913268832) (lf 13624500363) (lf 13624500363)) (lf 12416622741) (lf 123709890977949) (lf 3342663)) (node (lf 100615582834823) (lf 1663171) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 106113677910173) (lf 5436465223) (lf 1990771) (lf 12483584058)) (node (lf 11611234443) (lf 122610110882003) (lf 16980476124) (lf 128655746220096))) (node (node (node (lf 82209907429036952849072136) (lf 131957099724906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1107986125593821334) (lf 15101321435) (lf 3318163)) (node (lf 101715094462613) (lf 1876181) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 123708011454617) (lf 132505178579089) (lf 2007157) (lf 15704809578)) (node (lf 11879637135) (lf 53332287348809) (lf 3514795) (lf 15435874371)))) (node (node (node (node (lf 873787397950750854) (lf 16241279054) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030833297) (lf 123709622395033) (lf 3326245)) (node (lf 14161436819) (lf 136902151184537) (lf 1013431976446263456) (lf 3277173)) (node (lf 120957017759892) (lf 15638012103) (lf 139104396091565) (lf 1278053)) (node (lf 1876141) (lf 133605361377491) (lf 16712130775) (lf 131953610063926))) (node (node (node (lf 11208417415) (lf 126458467762266) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 999920078253867210) (lf 3375425)) (node (lf 47830836387863) (lf 1441187618644951072) (lf 7047274567) (lf 10939924496)) (node (lf 18144022437905) (lf 1053954476615417994) (lf 7584161841) (lf 119857371365406)) (node (lf 8486322021408760414342) (lf 14295916693) (lf 136905641238713) (lf 133053390143546))) (node (node (node (lf 43432789794823) (lf 16108003440) (lf 43432789794823) (lf 43432789794823)) (lf 1499191) (lf 121510733389981) (lf 3359063)) (node (lf 118208171532435) (lf 630851) (lf 13282160193960349040712) (lf 16912613392)) (node (lf 123705863954585) (lf 5302181903) (lf 1666395641519685682) (lf 1597475)) (node (lf 129204227498123) (lf 122610110881943) (lf 3162371) (lf 16913006656))) (node (node (node (lf 792721505079378056) (lf 133057014022256) (lf 792721505079378056) (lf 792721505079378056)) (lf 66524279136281) (lf 14967070879) (lf 3514795)) (node (lf 101715094446217) (lf 56630687948871) (lf 130307900334283) (lf 131951596797976)) (node (lf 1335331) (lf 132506252353681) (lf 139104933028083) (lf 16241680498)) (node (lf 11812520078) (lf 66526963769429) (lf 3457297) (lf 16107044931)))) (node (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 8265118743802991411352) (lf 3178801)) (node (lf 99516071190675) (lf 9150418326558640242840) (lf 133606435250403) (lf 3375481)) (node (lf 1302559) (lf 14027399305) (lf 8855504637150434525356) (lf 16107405424)) (node (lf 1324087979878400006) (lf 8929206034056162730178) (lf 16577880247) (lf 105565599039546))) (node (node (node (lf 84122371432583) (lf 136354072559706) (lf 84122371432583) (lf 84122371432583)) (lf 6863008549520194945170) (lf 122060489244874) (lf 3506497)) (node (lf 47830836371463) (lf 106115221553312) (lf 128108608643271) (lf 9664225296)) (node (lf 53328528793617) (lf 14027432139) (lf 132507057660081) (lf 128653464518686)) (node (lf 15637749927) (lf 16443482325) (lf 1121531563521933496) (lf 13087801408))) (node (node (node (lf 87420906365063) (lf 16644874360) (lf 87420906365063) (lf 87420906365063)) (lf 1396146124410372118) (lf 139103322218701) (lf 3490135)) (node (lf 118209782210711) (lf 1646787) (lf 136904835915977) (lf 100065759117336)) (node (lf 88521223381137) (lf 53331750412361) (lf 134706483716275) (lf 1335374)) (node (lf 129205167022219) (lf 9076798002144061571270) (lf 3227907) (lf 14362894422))) (node (node (node (lf 936845490254913672) (lf 16913416306) (lf 936845490254913672) (lf 936845490254913672)) (lf 136901614297269) (lf 1585320401323098192) (lf 3342691)) (node (lf 7969714099905612644488) (lf 118210990497927) (lf 129758144512202) (lf 10604478494)) (node (lf 1368227) (lf 1728595) (lf 139104664576181) (lf 102266795671606)) (node (lf 167133284016144) (lf 136903762043093) (lf 3490073) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220e29385291021 0x1812442c31b05e1 0x1abc31b46058d5e 0x21241fd86f6910f) (w 0x4343dc488990f2 0x1902445c83f0e8a 0x223615b86418be2 0x182415b85ef0c7d)) (q (w 0x224635186a0911f 0x4343d548938c76 0x225e24f84ca912b 0x19ca44cc40b05e1) (w 0x1a86350889b8d46 0x121244ec5af090a 0x1814338489f8282 0x1a7a451c1211143))) (q (q (w 0x1abc33848a58d5e 0x192c3378614914f 0x1a0230ac2dd030e 0x229431245ed8bda) (w 0x229608687a68d03 0x13fa454c1db0551 0x13c2455c2cf05a6 0xcfc44248ad837e)) (q (w 0x22c604e811c915f 0xac22f8c5f10c15 0x61c30885e10c62 0x182e0ed81f88bc3) (w 0x184606781af04d9 0xaa22afc55f0551 0x4d409746318472 0x22d611e82aa9167)))) (q (q (q (w 0x20c445bc10d0e71 0x22ee086873c9173 0x22f61b481450909 0x219a45fc0d107cd) (w 0x1b22460c5250a56 0x5a461c141027a 0x4c2462c183047a 0x37c09948c782b6)) (q (w 0x232e13a82589193 0x122466c2510b21 0x134281402d805a 0x81428688cf83ea) (w 0x2d409048d183a2 0x92411f48d38276 0x235e0f285ca91ab 0x150a46cc44d0fad))) (q (q (w 0xec445748db8a12 0x10ec21c8493092a 0x6c426648af88de 0x13fa46fc4d911bb) (w 0xa340cd48e18a12 0x239620b849691c7 0x1752473c4e50b79 0x33409648e98b42)) (q (w 0x1f7c3b1801691d7 0x23aa477c06511db 0x19400b48f188f2 0x23d63c2874b11e7) (w 0x23ce3be880511e5 0x18fc33ac6770ce9 0xafa47cc48311ef 0xdc424b48fb8436))))) (q (q (q (q (w 0x17ae2f5862891fb 0x19c4314c6af0cc5 0x23fe231811c8cc7 0x1d9e3f18767002d) (w 0x5a480c459109d 0x5a481c77d100a 0x5a3a9c7bf0ea6 0x5a3b4c7690fce)) (q (w 0xbc23a7c7a30e9e 0xaf2482c45f08b6 0x238a483c5cf03ce 0x100444c48e38526) (w 0x24260d881f29133 0x242e1cb859d07bd 0x243625884b30b95 0x243e16782d1086d))) (q (q (w 0x18aa488c6af0c49 0x12cc2e449138bde 0x1a8c32d49158962 0xf2c48cc607122f) (w 0x247635786569237 0x17ac303491f8d3e 0x1824489825e9243 0x1e143a580169247)) (q (w 0x24960e781f48e97 0x20b2493c2010579 0x24a63e1878904ea 0xbc2495c1b104dd) (w 0xfc43cd492d88aa 0x19c2497c78d0f12 0x17bc3044931923a 0x182644386568bdf)))) (q (q (q (w 0x1e343e382751099 0x1df4100819a8caf 0x2454457488790c6 0x221e10388869267) (w 0x1d8e41187630335 0xaa249ac64505b9 0x238a49bc1810306 0x66a471c937121a)) (q (w 0x238c3bec8630efa 0x1cca471c28d0526 0x185a49bc7410a52 0x17522f4c1870bd2) (w 0x73415646178b3e 0x24ee032812e9273 0x170249ec0c30259 0x76c0f9493f8aee))) (q (q (w 0x250e03281329283 0x251616682d107d1 0xae24a3c1db0a05 0x15dc2b34949841e) (w 0x253624f85009297 0x2412329c6af0ca5 0x1ab4332494f86e2 0x1d1c4a787408ccb)) (q (w 0x136443d494f8e76 0x16f24a9c86d12a3 0x20924aac5930aee 0x13424abc82909b2) (w 0xaf24acc1a709ba 0x5bc15d495b842a 0x246e48d812092bb 0x257e3f885270ff1)))))) (q (q (q (q (q (w 0x25863a085250e7d 0x7e24b1c1b109a1 0x14bc39949658362 0x14b439f49678e7a) (w 0xb4c26949698e66 0x223c090496b859a 0x259c26c8936911f 0x25be0ec82ac92db)) (q (w 0x25c6403852f1049 0x1d7e3ed875f002d 0x15924b9c24b0159 0x7d24bac4ad0966) (w 0xe441f1497783b2 0xc7427744018802 0x21ba4bcc5490a8a 0x16fa4bdc52b0a4e))) (q (q (w 0x152a4bec4af0966 0x148a4bfc31b0642 0xa7a4c0c4b1068e 0x1a324c1c18f032a) (w 0x52c096468d8d5e 0x174c4c2c0cd0d5f 0x63c0ca829c930f 0x262e11b82aa9313)) (q (w 0x263634786ad0c4d 0x263e16782d1087d 0x12c429049918ba6 0x16842ce88689327) (w 0x20942cd882a932b 0x9241554995932a 0x266635485d6932f 0x266e0c380030c1a)))) (q (q (q (w 0x16ba2d6c4d50b59 0x176c00145718ae2 0xfec2d745db8bba 0x1a3e356868e8bbb) (w 0x20b2356c323008d 0x20924cec86b0b42 0x26764ce85950b2e 0x175e2ec85d70005)) (q (w 0x176612e86810b61 0x7e40fb81e303c1 0x267e04982aa8d03 0x1a040bf818103f1) (w 0x9cc13a86fa8d03 0x177613b85dc9343 0x268e0c284ad0945 0x15142a4831d06f5))) (q (q (w 0x12c0268506934b 0x26a62848500934f 0x17224d5c56f0b99 0x9d439649ad8a12) (w 0x16642cb8788935f 0x1efc13a88009363 0x26d6065812c9367 0x26de2cf85a30945)) (q (w 0x24b24dcc5d30259 0x116421c492d88a2 0x26f612685cc9377 0xae24dfc1b903e9) (w 0x14fc28f49c18502 0x27160a787109387 0xae24e3c4db0a85 0xefc2e749c984e2))))) (q (q (q (q (w 0x27360ae812c9397 0x1f524e7c19d04b9 0xe5c21f49d184ee 0x275622582f093a7) (w 0x10ea4ebc3b905e1 0xd0421c49d98896 0x27760ca822093b7 0x150c2a481c509dd)) (q (w 0xff420182f089df 0x27860a8849493bf 0xf9c19f831305e1 0x105417849e38922) (w 0x279e0c782a093cb 0x16f42e182510b1d 0x112622489d493d3 0x1f5a4f5c3f50b5d))) (q (q (w 0xe5c21c49ed88b2 0x27c6124829a93df 0x16f42e081c909d9 0x27d60ee81f893e7) (w 0x5a4fbc0d50259 0x191236ec6e70dba 0x191616e80031332 0x5a4ccc05b025d)) (q (w 0x70414f41898312 0xbc24fcc2bd0576 0x12cc4f449fb86e2 0x37409649fd8b7a) (w 0x125c1a2849293ff 0xb9417584231403 0x281614282ba9407 0x281e24a831b0925)))) (q (q (q (w 0x4ba504c3bb0b91 0x283602d8a0b82b6 0xc12250c4ad0941 0xda42424a0f862a) (w 0x284e11c82aa9423 0x115450ac32f0875 0x22fe44c88be942f 0x24fa50cc3bf0ac9)) (q (w 0x77c156493f8b26 0x287622685cc9437 0x287e27584090b79 0x28862de81c90b81) (w 0x10fa4e9c47513a5 0x8b413549db93b6 0x16742d084a29447 0xca619486448947))) (q (q (w 0x289618e831309a1 0x248612d89210241 0x1244249816706f9 0x1482513c2eb05ce) (w 0x86c2a245218692 0xbc18c80489453 0x28b626c854a9457 0x28be1e589310909)) (q (w 0x1912518c1610575 0x16fa1c0c3870702 0x104417843878b2a 0x13542a54a33882e) (w 0xadc2d881fb146b 0x103c4f24a3784f2 0x27ee1b589fa93cb 0x152c2a181e70a41))))))) (q (q (q (q (q (q (w 0x5c0e7819a8a43 0xaa251cc1b3034e 0xe3419a4a3b849a 0x7e251ec2cf05e2) (w 0x19dc34849bf937e 0x194251fc6690aa6 0xc19685e70c6a 0x194628784fe865b)) (q (w 0x4a2520c1530261 0x291602d8a4382a6 0x96c489c9130cbd 0x196c44d8480948f) (w 0xf2448c81208cb7 0x77e0ef86309137 0x6ac318c4dd0999 0x292e1af84849493))) (q (q (w 0xaba526c219057d 0xa1c1364a4f89f2 0x193416e41a98352 0x294602f81288c9b) (w 0x66c29181ad0c61 0x18c601d84cc835b 0x1752312c8a70c49 0x51c51748a78b26)) (q (w 0x4d40964a538172 0x197e33b865e94ab 0xf8a316c6430c59 0x97a52bc3df0072) (w 0xc1c1ef4a598c5a 0x10142484a5b94ae 0x192c337869894bb 0x9b234cc2dd0ae6)))) (q (q (q (w 0x245c1e44a5f8382 0x2541354a618ce6 0x134c01c826e94c7 0x13340dd85c294cb) (w 0x6ac2664a6789c2 0x159a535c4e114d3 0xb72536c57b045e 0xec18246478c8e)) (q (w 0x134a537c4cb099a 0x16f2456c4cb115a 0x15dc2e54a7189b2 0x29d62bb85c894e7) (w 0x10de197844b086d 0x15a2225c1bf09d9 0x45253bc57b045e 0x24c423f4a798156))) (q (q (w 0x192c16e4a7b8796 0x15b412685908c97 0x157c2e54a7d8aca 0x29fe1b785488abf) (w 0x19a2540c48b0575 0x30412d46698cee 0x2a1622885c89507 0x140427f804f0669)) (q (w 0x15f422d85c8950f 0x12541dc84969513 0x2a3623784389517 0x2762547c4d90a85) (w 0xb4c4d149d9865e 0xb60de802c9347 0x12824b9c08f12e5 0x60c12244a1830a))))) (q (q (q (q (w 0xe8616883a0848b 0x163a2c6c4b30b19 0x614252458f8966 0xc161668304894b) (w 0xe92121c1830485 0x6040f043a585a2 0xcd6167833483c3 0xe8a1cfc2d1073d)) (q (w 0x5fc0db43a385a2 0x91e0c18246836f 0x162a183c2cd060d 0x60c120458b8966) (w 0x8fe0c1823e8483 0x1642466c4b31199 0x12c428f45918966 0xcde16783368a3f))) (q (q (w 0x13b2199c2cf0665 0x12bc27844ed895e 0x148e258852289e3 0x235228ec4b10a39) (w 0x168c4b148d58306 0x26de0c289b692c7 0x128a507c2cd141d 0x165453844a3830a)) (q (w 0x29762388a5c94e3 0x15ca26bc4a909ad 0x12ac2ba45738956 0x8a60bd82288aeb) (w 0xe2a0cfc179033d 0x5e40d0438b8592 0xbee16282fa8343 0x10020bec17d0939)))) (q (q (q (w 0x12c44e14401818e 0x270e2cb8a1e893b 0x27d2506c4731419 0x33c0d44a1f80ca) (w 0x29ae2cc8a6a8353 0x299a4a7c731129d 0x11745134a678b2a 0x28e60c08a38944f)) (q (w 0xca2196c2c70659 0xb241c04329858e 0x294e1f98a528703 0xa0d6c0090359) (w 0x179c00145e58bca 0x177e2ef80028bcf 0x61a001c5e30005 0x183c0c345e38c1a))) (q (q (w 0x61e30981868c1b 0x14c216ec64905b9 0x1a8c2fe45318d12 0x17de34585f68bfb) (w 0x18022ffc6770bfd 0x1aa433d46018c86 0x184e35486188c1f 0x177a306c6ab0c19)) (q (w 0x1a7432345df8d3a 0xe34380028c33 0xb720c3c687030d 0x19bc2f242dd8d0e) (w 0x190e337864a8bcb 0x5a2f3c6350bcd 0x63400b417f82fe 0x6160c28016831b)))))) (q (q (q (q (q (w 0x5a0bbc177002d 0x60c00b41818302 0x62e0c580168307 0x5a31ac759002d) (w 0x1c9c00b46478ed6 0x192e3b680168c93 0x5a337c777002d 0x1c0c00b46778ee6)) (q (w 0x1a1e3bc80168cf7 0x5a344c76f002d 0x240cd40178d6e 0x3e007819a8013) (w 0x66a009c0130335 0xb2c0be419b8eb6 0xb4c250417d894e 0x129625684a48d17))) (q (q (w 0x128a34ec2d3136d 0xb4c0c244a385a6 0x5de3ab8176830b 0x191a31ac2c30c69) (w 0x1fb40cd46478fd6 0x12761a3849c8337 0x192a324c7310c91 0x1ff4337464b8fe2)) (q (w 0x19de3fc86768cdf 0x1a1a33dc70d0cf5 0x1fd434446879002 0x5e36080168d13) (w 0x27620d6c4b10359 0xc0c1d046a388de 0x159a354c0970306 0x240c146ab812e)))) (q (q (q (w 0x1aac1d046b7801e 0x14542e746ab8aca 0x188a393c45f0e07 0x247c1e446238bca) (w 0x15f42e647598b5e 0x1dae28a84ee8eb7 0x15b23b6c3b31431 0x264a3b7c567076a)) (q (w 0x1dce2a1854b03ce 0x6123bbc57914e1 0xe823bcc0db01aa 0x59c24a49b7812a) (w 0x16c24ecc46106da 0x1354449c2b71126 0x28662a4854303f6 0x1732548c3470b9d))) (q (q (w 0x13041344a938aee 0x13642904a958b7e 0x2a5e1bf84388a43 0x6023bbc40f0eed) (w 0x2e43ac4a9981ae 0x2a6e13882ba8eb3 0x148a304c609056d 0xf2254ec50703ca)) (q (w 0x2bc0964a9f8172 0x1d6613b87589543 0x247434f89ab0b5d 0x2a962d185d49547) (w 0x1a0e306868309ad 0x10e2553c05f0261 0x18dc51b4aa9871a 0x2aae30386051122))))) (q (q (q (q (w 0x10b2556c5830b91 0xa0c5184a3f947e 0x2ac601a83e8955f 0x13fa559c4410b99) (w 0x14542e54ab58682 0x2ae61a7847e956f 0xbc255dc5090b9d 0x282255ec46508ce)) (q (w 0xee42e64a098772 0xf7c04a83a4957f 0x136c2654ac187ce 0x2b1617e85a11587) (w 0xaf2563c24d0555 0xbf42654ac9843e 0x15762ae85ca9597 0x150a566c49f1589))) (q (q (w 0x1512567c3170626 0x152a568c549063a 0x127c53e4ad3843e 0x127c27f4ad58b36) (w 0x15f41c7856495af 0x15cc2d54ad98b3a 0x2b6e10f82c08ae7 0xbf42684add82ca)) (q (w 0x2b862bf856695bf 0x111a571c1ab04d9 0xcda30cc6190cd6 0xcbc27f466b8686) (w 0x11d44f74ae58a16 0x2b9e28485ca93df 0x10ea574c4590231 0x180c0884aeb8662)))) (q (q (q (w 0x10c42e740038006 0x180e30e81a08223 0x1752576c22b0555 0xc5c2664aef8b36) (w 0x29842404af189a6 0x2b5c1a08a8694c3 0x184c0cf4af3893e 0x168418183e6833f)) (q (w 0x2bde56783de95eb 0x2be618d832111b5 0x2a1a57bc50915ee 0x27ec24a455d8aba) (w 0xcd400683a095f7 0x2bfe17b83c695fb 0x148a44bc59b112d 0x2c0628384ff03aa))) (q (q (w 0x124a581c1d50559 0x2c162388afb07fa 0xb9c2d082fd1581 0xb9426d87729583) (w 0x2c1e57c88fc8ee7 0xe8c00683370875 0x136c4d143378872 0x2c2628488db150e)) (q (w 0x2b2585c4db11b5 0x2c360828107011a 0xbc2587c5950ba9 0xaea588c45708a6) (w 0xa1415c4b13852e 0x2c5e54b8558962b 0x9bc13682490489 0x2c6e06d81b51633)))))))) (q (q (q (q (q (q (q (w 0xbc258ec2710b7d 0xffc1784b1f89ca 0x137c56544098812 0xc545374acb8b2a) (w 0x104c1784b218996 0xa5c15f4b238836 0x29c41df89e8964b 0x2212593c4d90b2a)) (q (w 0x27a2442c3b9068a 0x150a594c2e709ca 0x14442e74b2b8a16 0x173c28782f0965b) (w 0x146e28d85ce965f 0x2cc62c2827f0b7d 0x1732328c32f0ca1 0x186c0d04b338b0a))) (q (q (w 0x2cde27c82ac966b 0x2ce609d80b7145d 0x27a6173831d13d1 0x170259dc23704dd) (w 0xa242e14b3d84fe 0x170a59fc59509c2 0x142427385450382 0x2d0e4fd88da9683)) (q (w 0x283a5a2c1350231 0x110455d4b478072 0x2bfe1c28afe9693 0x2cf2595c9fb1655) (w 0x15b259ec5930af6 0x143c2e54b4b873a 0x2d3e28885ca969b 0x170253ac92d14e9)))) (q (q (q (w 0x24b42e64b518516 0x15ec119856896a7 0x2d5e23b812e96ab 0x2b2a5acc5170b95) (w 0x9241544acb893e 0x2d760e284ec96b7 0xbea5afc50b05e1 0x179c196864f05b6)) (q (w 0xf1c2168027010e 0x183431040278792 0x15d42a9408783fe 0xbee2c182f085b7) (w 0x172a196c15f0225 0xfcc54f46218b0a 0x24b455682f08c9f 0x2ab60e18046953f))) (q (q (w 0x9a5b0cb110875 0x282420e4027870a 0xada5b1c50915f2 0x120229bc5b10a6e) (w 0xb9c23546a18d42 0x2d9e09a82ba96cb 0x4825b4c55104b5 0xd044eb4b6b8182)) (q (w 0x2dbe2bc856496db 0x142457c8a0905e1 0x2dce446867896e3 0x10725bac1c10a95) (w 0x53c15e4b778642 0x28a626e8a2896f3 0x9a11ec23d055d 0x1204338891d0c52))))) (q (q (q (q (w 0x2dee26f85bc804f 0x12125bec2230ab1 0xe5421c4b7f87e2 0x2e0e1d883a49703) (w 0x45a5c2c1b909a1 0x173a5c3c09d02be 0x197c34844f789ee 0x138414c85c29713)) (q (w 0xbac28f4b8b8b2a 0x2e3e0f282ac971b 0xe141e44b918a3e 0x2e5605381169727) (w 0xaea5cbc385078d 0x23141554b998526 0x2dc1c2889a9737 0x2cbe4828b2e973b))) (q (q (w 0x14542a185b50ba1 0x2e862c285c0973f 0xbea5d1c5b50b99 0x174217dc5cd0a2a) (w 0xefc1784ba58b0a 0x2ea62c285be974f 0x125c24a84151209 0x2eae05a8920882b)) (q (w 0x172a5d6c57f0b99 0xd242a14baf8afe 0xa542e14bb185e2 0x2ed60f385ca9767) (w 0x163a5dbc2510b95 0x16642ea4bb98776 0x3e607c811c9777 0x2ef619081c509e1)))) (q (q (q (w 0x22b25dfc5990b85 0x2540bf4bc1893e 0x3740994bc3806e 0x1ae40a68704978b) (w 0x1e1a5e4c363178f 0x12125e5c7950a5a 0x266a5e6c27916e6 0x9e43cd4bcf803e)) (q (w 0x2f4e24f850697a3 0xbc25eac1090bcd 0xaba5ebc46108ba 0x76c1564bd98466) (w 0x4c007874a97b7 0x166c2684bdd8f22 0x2f8610781f297bf 0x1c125eec00917b9))) (q (q (w 0x1e445b8870308ce 0x1e1a5f1c79d0f0a 0xec42b24be58a5e 0x7b42814be78776) (w 0x2fae03081f697d3 0x2f9a5f6c1dd00a1 0x15040fb4bef893e 0x8140fa4bf18982)) (q (w 0x2fd61d883a097e7 0x2fde4df81b703f1 0x1dfc5fcc10d0f15 0x2fbe2cd8bee97f7) (w 0x27525fec931113d 0x83c15e49d58772 0x246e05b891a97ff 0x30062078b2b13c9)))))) (q (q (q (q (q (w 0x1332601c21103ed 0x2f8c3cb4c05834e 0x1e1c29685290f2a 0x11cc0a8812e97c7) (w 0x30261d889b6980f 0x1286250856b0b4d 0x10b2605c0671735 0x1c12331c4810cc6)) (q (w 0xd0c19a4c0d8296 0x1092607c5070a02 0x2f72210c42105ce 0xa4c15f44258f22) (w 0xa3415d4bdd8432 0x304e10982bc9823 0x28aa60ac4630f39 0x28ae03c807b0386))) (q (q (w 0xfec1f989b10f35 0x305e0f385ce9363 0x2a7260cc1bf036d 0xbc254ecad7093e) (w 0x2fbc5908c1b8642 0x23145a54c1d893e 0x159a60fc7850e96 0x7ca610c2330af6)) (q (w 0xa4c2124c23834e 0x24b45544c25851a 0x13540ce85d89553 0x60a613c4cb09a6) (w 0x25e2614c0930062 0x1c52615c18f040a 0xcfc1bd4c2d88b2 0xbc41dc8438985f)))) (q (q (q (w 0x30ce5c183e69863 0x60a61ac0dd0ed1 0x93411f4c378126 0x4b261cc56d0aca) (w 0xc541834c3b81ae 0xe6461ec3e907c6 0x31061cb856c987f 0x30c25e2c0671789)) (q (w 0x6c413649db93b6 0x6040bf81f89863 0x31160f285449887 0x1e92623c1470dd9) (w 0x31261118225055e 0x1b72625c32109a1 0x11aa626c6eb01ae 0x17342e58c4f8692))) (q (q (w 0x314e112855698a3 0x172a62ac97d10bd 0x89412c4c578962 0x316e10a82b898b3) (w 0x3176190831707cd 0xab262fc4550e05 0xd42694c618096 0xbf44ed4c638066)) (q (w 0x276e4a283e907c6 0x319606d80d511d9 0x10fc1d183b30875 0x1400680e498cf) (w 0x31ae0a7871498d3 0x9b413480db186d 0x31be26c84cc98db 0x2d7a51ac35b1469))))) (q (q (q (q (w 0x13942a14b5f92fe 0x66460d85be98e3 0x173260dc23f11aa 0x102435585d5085e) (w 0x15dc2b28b4d05a2 0x15dc62b859317ce 0x12bc5a786b698af 0x170451085bd0492)) (q (w 0x1594168809718ae 0x2d3e2c985770ace 0x315e28083430a0d 0x31ce2ea83cf0d55) (w 0x13b40c881db047d 0x159c2b280970642 0xab411f4c758b26 0x159c04b84ed0322))) (q (q (w 0x31de2c985650642 0x1af263cc0c10791 0x31ee3e3872d027e 0x175263acc7518ed) (w 0x31f62c98c7788de 0x1adc28981d50a09 0xbb4197841f0532 0x1752282c24905ca)) (q (w 0x31f42828b01086a 0x2f9c1688b4f072e 0x25c63a85bf11aa 0x31cc2c985670aca) (w 0x14162c98be70aca 0x2c0638785290e3d 0x138435b824b0236 0x2a7459084b10a26)))) (q (q (q (w 0x1aac21a842f15ae 0xb445a78aef079e 0x2f9c2b38565012e 0x16fa282c5050b26) (w 0xbc4275897f0382 0x30840ea84b10d6e 0x10d460d84ff0a0e 0x17541e786ab15ca)) (q (w 0x25c1688be70a0a 0xf3e2c985670aca 0x1ada282c50d0a01 0x235451082491606) (w 0xb442b380970b82 0x15941e785bd095e 0x230c63d43cf8b26 0x248260dc13500fe))) (q (q (w 0x8343e94c738182 0x243374c758da6 0x2263ec85b001e 0x1d3a63fc2070402) (w 0x32063d7800f0012 0x324641c0670261 0x6040bf81f2990b 0x321e0cd800f0012)) (q (w 0x3202644c6750d21 0x78c1564c818026 0x32360e982ac9917 0x1922643c013190d) (w 0x4c39d8009001e 0xefc2c64c8f8e76 0x324e2e78c918b96 0x2400780130ea5))))))) (q (q (q (q (q (q (w 0x9841534c958f96 0x1dbc4664c9783e6 0x19c3a948cd8ace 0x152c1a389929933) (w 0x19c0c64c9b8a8a 0x19464c4c9d80ca 0x73c03381809933 0x327e10281f303ee)) (q (w 0xc12350c6a10b5d 0x127c2694ca195e2 0x329624f84cc9947 0x329e0e081bb03e5) (w 0x32462888c911659 0xe82654c2f309a5 0x272c2c64cab8766 0x7e40e886809397))) (q (q (w 0x32be28b8c2a995b 0x32c60e885110a01 0x20522c5c9cb0b15 0x1bb24e5c36306d2) (w 0x152a659c83f07f6 0x19c0994cb593f6 0x32e60a78704996f 0x151265dc479025d)) (q (w 0x6ec0db4cbd8a12 0x32fe0fa81f300ce 0x44a660c59d0ba9 0x18c0974cc3849e) (w 0x331e23c8c3a998b 0x19c0318065002d 0x332e23c8bc49993 0x33362d281af04dd)))) (q (q (q (w 0xaaa464c4791191 0x1c92121c9970486 0x31840974ccf829e 0x4bc61482aa99a3) (w 0x196e32d8b929853 0x4a2614ccd11851 0x4ba668c0670192 0xd2428f4cd388e6)) (q (w 0x17342e581db0a3f 0x335e033812e99ab 0xab266cc0c30251 0x2940894cdb83da) (w 0x337e0ed8c0e99bb 0x1282670c1db0a0d 0xb9c23644a18b36 0x76c653446d85ca))) (q (q (w 0x339614a82be99c7 0x147e2e5851f0b99 0x6cc0fb4ce784a2 0x6945f54ce998c6) (w 0xdb41b982f099d7 0xc7429d837899db 0xdc0fb453b868e 0x33be61b80378062)) (q (w 0x33c62e9826d04d2 0x33ce1058205191d 0xd14482892d08d5 0x141267ac3bf157a) (w 0xc842254cf783a2 0xf2225c5bf0b82 0xdea01ec311003a 0x7042a2431185d6))))) (q (q (q (q (w 0x7940f381f299f3 0x33f61b0848299f7 0x33fe0fb804b03c1 0x7040dd818f194e) (w 0xb7c4fd87729a03 0x6e46474d0385ce 0x34162a1854b0a2e 0x33d62e58cf50b9d)) (q (w 0x33d2683c4d90a89 0x1bfa684c73b0e62 0x14ac39e4d0b957a 0x1202687c5951a1b) (w 0x1b6c396814716e6 0xfac5918271051e 0x1cc468785bd0b7e 0x2dce22085850e76))) (q (q (w 0x28842e185c719f1 0x139c5ba4d1189ce 0x344e398873b110a 0x344c2df85c70a85) (w 0x1cec3988d11110a 0x14ac39f4d1189ce 0x1cf46798d13997a 0x139c6888d158b2a)) (q (w 0x345e14a82b89a23 0x259a68cc9fb0921 0x346e0dd84a5099a 0x170a686c4cd1a19) (w 0x139c3988b411a36 0x139c0c88d150aee 0x346e1448bbe9a2b 0x171439e81c11a25)))) (q (q (q (w 0x344e2738d1514e2 0x172c2848d0f0e7d 0x1732687c5850b7a 0x139439d87311a16) (w 0x344c64785851a1e 0x13946858ba29a1f 0x2e8e687873b0e62 0x1ce42a581fb16e5)) (q (w 0x236c39f851513ca 0x172c398873b110a 0x34446474b738b0a 0x2dce5d18d0f16e6) (w 0x16cc2528d051a19 0x236c39f85cd0aee 0xc6c68445b38e62 0x1512682c5b30a7e))) (q (q (w 0x1cec3988d0505f6 0x2e8c68785b30636 0xbee5b98b3316e6 0xbc22d9c2330555) (w 0x7ec4464b7386ea 0x72419084f0911b 0xc5444b45bb8b76 0x13842664ba38642)) (q (w 0x15942be87469a0b 0x276e23a89da9a13 0x69c26684dd126d 0x74424f859b191e) (w 0x173c53e4d0b846a 0x2bcc19a82eb0d52 0x166c02784fb0e76 0x3422686c49f0e62)))))) (q (q (q (q (q (w 0x343419782f10726 0x1cc468586490602 0x13c24f859b0e76 0xc1400383a09a13) (w 0xc0c1cd86489a17 0xbc41978d0a9a1b 0x2a1c1ce86489a1f 0x343468782e50602)) (q (w 0x13c684856d0ede 0x166c39d873109f6 0xcc43244a87893e 0x24da57ecafd073a) (w 0x2bf453e8d098a12 0x1cec17382fd0602 0x2a1c62b85010b36 0x276c1824afd893e))) (q (q (w 0x13c2686c0070126 0x6b4537818f0a0a 0x15f468686490606 0xcc41c985650b02) (w 0x2bf4178876f0a02 0x1cc439d8a8718ae 0x1d1a686c59b093e 0xcd4002830515b2)) (q (w 0x315c57e82f11a1a 0x127c39d8731150e 0x2b5c68487468e77 0x15fc3a3473b8e76) (w 0x1d661fa8758950f 0x1d1c57ec49f169d 0x136c178473b8e76 0x6cc3244d0d8a16)))) (q (q (q (w 0x166c2b28567012e 0x127c2cd84d3150e 0x323a543c1dd0e76 0x134c0df8a8703a2) (w 0x1cec44b849f0b36 0x1cec68485008e77 0x174239dc747093e 0xfd437045d1957a)) (q (w 0xfd436f4a878f72 0x9ec15d4d0f8f36 0xfc41fa86ee9a23 0x1bec1f9884c9a27) (w 0xfec37546fb9a26 0xa0415f4d15903e 0xc745d34d1d840e 0x11cc24b8a010926))) (q (q (w 0x347e23c812c974f 0x348617382eb06f9 0x348e37d8d151059 0x349637483f3100d) (w 0x1bfa693c24d04d1 0xc5c52d4d2982d2 0xfcc37a4d2b87be 0xfcc4254d2d908e)) (q (w 0x80415c4d2f8df2 0x12e02581f29a63 0x9b413480930489 0x34d618f80469a67) (w 0x7da467c1dd119d 0x28cc47e404b8096 0x8546474d3785ca 0xa3c6474d398436))))) (q (q (q (q (w 0xeec5af4d3b852a 0x2d7e2e18c9b0b7e 0xe145c98b890ab1 0x7140df81f69713) (w 0x34fe06b8c429a7b 0x326a6a0c5930ad9 0x16746204d4389ce 0x351629788649883)) (q (w 0xaaa6a3c06512ed 0x69c6434d498462 0x16f26a5c4ad0d16 0x12cc17784af083e) (w 0x76461b4d4d85d2 0x1ce26a7c2ab055a 0x230e46186b50292 0x125a457c44f115d))) (q (q (w 0x2940834d5193be 0x355622c87049aa7 0xbc26abc0a50239 0x100c4ea4d598b12) (w 0x30c064874a93ab 0x3576175841e9ab7 0xb4c2524d5f85ca 0x1a76256869c894b)) (q (w 0x1272251c4ad0945 0xb445e1449d83ce 0xf4e1e98c089787 0x2cc2485c4751215) (w 0x37c6324b318b32 0x30961418c249813 0x3042461c8c318f5 0x5ac5ee4c6582c2)))) (q (q (q (w 0x31ee6898d1497bb 0x252a5b6c2cf16d9 0x32c6ad494b8b26 0x29de2cc8a769a27) (w 0x1ada542c57d1509 0x11dc49e46b78026 0x32be0cb8cae9a2b 0x33326adc1d117e5)) (q (w 0xb443544ccd81c2 0x2ca61748b288d53 0x3432648c1951921 0x2c45f4d0d8962) (w 0x25d64ba8a7c917f 0x2ce253ec0071635 0x47c60d4b1b87e6 0x2e9e2578ba69673))) (q (q (w 0x1742225c97d0895 0x63c6a145d1832e 0x350e0a58cdc9837 0x2f02584c2df1611) (w 0x166c60e4bc18b36 0x278e4a289e2983b 0x13fc280804f0669 0x10de23784369ac3)) (q (w 0x308235bc19b0d6d 0x168c53e4c218b26 0x30ae0cb8c2a94fb 0x278a584c2e51611) (w 0xb442ae49e388e2 0x177c2fa80588abb 0x177e4c182b880b3 0x159a2fac7af1901))))))))) (q (q (q (q (q (q (q (q (w 0x2ac2640c76f0b22 0x6bc58c4ab18062 0x359610682bc9ac7 0xc12051c0a30225) (w 0x225c2cd849f0c62 0xec2628c188c63 0x359e0ae82bc898b 0x321c6b4c27b0571)) (q (w 0x206c1b186d69ad7 0x1acc1b1870e9adb 0x35c60f281e09adf 0x35c26b9c4fb009e) (w 0x1d4a6b8c1f30096 0x288a6bac011002a 0xcfc19a4d7781aa 0x35ee23b85d49af3))) (q (q (w 0x35826aecd5d06f5 0x35fe1768d7d8962 0x12c42a24d81895a 0xbdc4364d83895e) (w 0xc1c1f34d859036 0x6c40d189789b0f 0x16640d8844a9b13 0x35411d826e9b17)) (q (w 0x32540e7818a9b1b 0x35d66ba822f0476 0x362e2cc8d8b04d9 0x363e2668af109e1) (w 0x4a4e6c4731399 0x1940944d779aee 0x364e23989f69b23 0xaea6cac0651191)))) (q (q (q (w 0x6bc0bf4d97829e 0x36c6214d9998da 0x5746694d9b81aa 0x1b241b2880a99a7) (w 0x231e03188c69b3b 0x16642df824d04d5 0x30c62d18c309b3f 0x36862808c570a45)) (q (w 0x3c6d1c0131885 0x804103819b18fe 0x3c009868698ff 0x134a42fc85f0012) (w 0x11e44a24ca19942 0x369600588ed1812 0x369e4188b93103d 0x183430d4da99096))) (q (q (w 0x2641d881028c1b 0x7440f9461b8142 0x36b61ca843c9b57 0x15124e0c21b1381) (w 0x145c2e74daf89f2 0x154e1c285529b63 0x2d626d9c4750ba9 0xaa26dac5170b16)) (q (w 0x11844ef4db783ca 0x3c00981849b73 0x1ada6ddc4ad0012 0x4c0bf4dbd8456) (w 0x370610382b89b7f 0x343c3c44dc3852a 0x371e6de82aa9b8b 0xaf26e4c21103e9))))) (q (q (q (q (w 0x8dc1534dcb82ca 0x339e0ca8ce6854f 0x16326e6c3f51725 0x2e3628f8c93171a) (w 0x373e345830309a1 0x9b21b4c3691139 0x170a6e8c0330062 0x7e26e9c31d0636)) (q (w 0x79c6494dd5835e 0x79c2804dd7971a 0x6c41344dd99b42 0x9b40d58dbc9bb7) (w 0x32826eec5a304d6 0x81c6114ddf8356 0x378e293873c9bc3 0x36ca6f2c2f70e65))) (q (q (w 0x1cec39f4de78b3a 0x2ee42e14de98e86 0xa542ca84e1070e 0x37860ed8de09773) (w 0x17626f5c16f057d 0x176613b83f50172 0x96a6f6c0df1861 0xa246dd4def844a)) (q (w 0xa6c2e04df184fe 0xf1406e8c4c9be7 0x37d629486e8989b 0x1bc400780130db9) (w 0x33a26fbc6f10012 0xfb430a4df98ba6 0x3c00486888c2b 0x9b26fdc8530026)))) (q (q (q (w 0x37f62e982870346 0x37fe00980090301 0x2022700cdbb1901 0x243af4e0388ea) (w 0x38164078013001e 0x1c4a703c22d04d1 0x15dc2df4e09821a 0x6045f04e0b8b26)) (q (w 0x4c004819b02fe 0xa3c2588517001e 0x321a5f0c949052a 0xa54147820f1b06) (w 0x6dc0254e0d9292 0x16dc5ac4e0f8316 0x383410a89490a8a 0x2d43754be197c2))) (q (q (w 0x2433d4e0d8182 0x1da2708c00f0026 0x384e00780130012 0x1401981e103e9) (w 0x1e9a70ac1bb036e 0x385e370872b016e 0x383436f80b70f11 0x118c38c89049c1b)) (q (w 0x4dc09d86c89c33 0x387600780169c37 0x192a709c8431c25 0x214400780130012) (w 0x4400a867a9c3f 0x388e4828e218016 0x1cfa63ec01318f9 0xc6c4854e25821a)))))) (q (q (q (q (q (w 0x56415e490b8626 0x38a6018812c9c4f 0x20c2715c5d31bb5 0x11d445c4e2d821a) (w 0xe1462948b988f2 0x17045d385c298a7 0x1cc0234ba78832 0x12bc2de4073863e)) (q (w 0x1f7c5194e2f8966 0x101c411871108c2 0x38ce006823e9c63 0x325e0e68201192d) (w 0xb4c16882e312e9 0xa4414c8e049c6b 0x38e60318dc89c6f 0x279a472c15711c9))) (q (q (w 0x2f3c1e549e7832a 0x19c4300891d01d6 0x19ca5e7c4810cf2 0xcec07484850bfa) (w 0x19b42fc84470136 0x4240868bd50bae 0x48430285fa888f 0x111c00f802301d6)) (q (w 0x2a8c1e483cb0752 0x2dc5e784411082 0x43441987e10eca 0x207441881390212) (w 0x9c40738c7b021a 0x17f60d88cfa888f 0x207c4168d231799 0x30a4096466d8dd6)))) (q (q (q (w 0x2f3e1988506979b 0x1d8a525c3f91495 0x33c1364c29845e 0x153c6994c7b836a) (w 0x9601281a09c77 0x38f62668d3d1b1d 0x1cd471fc10d1039 0x390e30981a09c83)) (q (w 0x7d2722c1d11299 0x39264d38e4783ba 0x2fb6198805d17d9 0x32824bbc05d12ed) (w 0x13641c34e4b98c6 0x393e20c85c09c9b 0x127c682c1a71a09 0x394e68685489ca3))) (q (q (w 0x395668381e51935 0x395e10582050ec5 0x33b272cc62d18b1 0x396e24b849308ba) (w 0x1baa72ec9d91466 0x1b144768143127a 0x4d4031806700ca 0x15b43b783a09cbf)) (q (w 0x398e0ce825e9cc3 0x27ea459ce5f1165 0x14c0fb47778eee 0x39960b082bc9cbf) (w 0x472733ccff1845 0x8043b14e69849e 0x39ae7328c65040e 0x39b609d87110dd6))))) (q (q (q (q (w 0x201a737c52d104d 0xa3c2e04e718a52 0x348c1b44e738af6 0xc4c1824369903e) (w 0x39de239881e9ceb 0x125a73cc5291051 0x2f42eb4e7b99da 0x39f61248948817b)) (q (w 0x201a73fc4dd1979 0xada740c8270a5a 0x2b4455e4e8391f2 0x145c743c5cf1d0b) (w 0x20942888e449d13 0x20a42928527104e 0x39163ef88231d12 0x35c429581a71049))) (q (q (w 0x208c7438509104e 0x39c44144e878fbe 0x39143b18e871d17 0x16b62b785ac9c8b) (w 0x44a71fc4591c7d 0xc7c2a54e87813a 0x2b444964e8d864a 0x3a460198c189d1f)) (q (w 0x28ca749c52b104d 0xeac2ba4e95868e 0x20a455d88268aeb 0x20bc40385290a5a) (w 0x3a6629588249d2f 0x170a12ac0a504a9 0x145c3b14e9b9646 0x3a7e2728cb49d3b)))) (q (q (q (w 0x3a5c71fce3f0e21 0x3a8639a882f0f4e 0x4b409780c311dd 0x52473b88b291df) (w 0x52c64288ee9167 0x12542088cec91df 0x29c474c4e778926 0x1d8c46d8585104e)) (q (w 0x3a8e102820b09ca 0x3a8c4148cfd100d 0x120c1f58d2306b6 0xadc31f86750902) (w 0x1f7c55e844103f6 0x118c40f81471046 0x2652751c8ef0dd6 0x120429586791cb2))) (q (q (w 0x29c470a85c4932b 0x6744ca8d2309ca 0x145c2ea88271ae2 0x25fc56885c70a12) (w 0x208c3ef8abd0882 0x3a8c231881f028e 0x1e2447786eb04e6 0x20bc3e18ea11d2e)) (q (w 0x1e263888e8b0f4e 0x22ce45983631d05 0x22cc36282111cf1 0x39ba477c81f03f6) (w 0x23bc73c8ad10a12 0x11043ef8823157a 0x1f0c41789290e22 0x1e2423988071d2e))))))) (q (q (q (q (q (q (w 0x2c7445948ef9d42 0x8443b186c50b0a 0x7ec27282050416 0x1f7c4118abd1cf2) (w 0x16f2459c7110882 0x13944bf8ad10b8e 0x1f7c4118abd1cf2 0x207c47788b30e22)) (q (w 0x1e242e98473100e 0x20bc3e18ea11d2e 0x22ce146895c8f13 0x23be3c4820f1d15) (w 0x3402494c2510b99 0xda24cac1c9197a 0x1d8c4ca88291356 0x9c44c186c51252))) (q (q (w 0x39ac15e82b902ca 0x207c736882d105e 0x265474e43698f12 0x23bc1b48710963b) (w 0x1cd44e282bc86d3 0x23bc3c48369138b 0xaf40b4871086d3 0xda61b4878911de)) (q (w 0xda44178e3f0f4d 0xda64778789138a 0x1e241b48be11d15 0xd241784369905e) (w 0x175a3c4c54912fe 0x27162f188ef8212 0x11fa05dc0bb0179 0xa3c15d40bd87f2)))) (q (q (q (w 0x125c23089e49c2b 0x2b4467a4461892a 0x15542ba85589c7f 0x17a4307869b02fa) (w 0x16b426645758bc6 0x16b62cd849f0ace 0xaca34dc097047d 0x1d8441081870c66)) (q (w 0x14242a44187856a 0x18ce70687348567 0x152a3c4c3b90f11 0x3a542e74e598436) (w 0x39b622684950926 0x3282737c9050925 0xa243b14e83893e 0x7442814e9584fe))) (q (q (w 0x29b62cc8a6c9d2f 0x3a760f181e70a05 0x15242a58519163d 0x2dce1b78b72963f) (w 0x30c4134804b19dd 0x18c0944cef8362 0x7246144ea18196 0x127c46e85ad19ee)) (q (w 0x18ec44889710362 0x16b61b48271105a 0x7ec2e78e850e21 0x208c28485ad056e) (w 0x16b674082710fbe 0x9f41438db50ec5 0x7ec74785c89853 0xd6c44e866d0ade))))) (q (q (q (q (w 0x1bac69184471432 0x1f7c41185091852 0x20b41b4881f0f4e 0x1cd42d68e8104e2) (w 0x1d8c1058e44888f 0x14242e587110afe 0x36244678cf08b5b 0x268c0f589a88b93)) (q (w 0x172c1268e2b04d2 0x81410587630b5a 0x208c2ea85090b92 0x172a2d6c3690fbe) (w 0x93425288dd0a7a 0x8141058763045e 0x20940d88cef04d2 0x111c2d688270a56))) (q (q (w 0x25c2223c3690fbe 0xda422385ad8b46 0x19b61058994888f 0x8140e88d8903e5) (w 0x26545db8762932b 0x26da614c8230a12 0x15a4135842f0766 0x33c24dbc22f0afe)) (q (w 0x36260d18cf18096 0x3a02223c4471051 0x30a61b4866d1852 0x7740d889a31351) (w 0x2aec6cc89b7143e 0x26541058e571aee 0x208c2ea85090b92 0x30a41b48e810fbe)))) (q (q (q (w 0x174c0f681328b93 0x26561b481dd1812 0x2b4469e8063185d 0x26541598cbd12f2) (w 0x208c28489a909fe 0x3a4c1b4869d0b46 0x111c2e485a3104a 0x20a441787c306d2)) (q (w 0x16dc2e88710888f 0x395c58e854515a2 0xda43ef827f1d2a 0x139455e87108b93) (w 0x208c72b8b311576 0x2a7a2e8c3690fbe 0x38fc159499595ca 0x1f7c41185090ba2))) (q (q (w 0x2cc429589568ba3 0x209c1b488291cae 0x16646778e9892af 0x255c41387df06d2) (w 0x111c41485c90ba2 0x3144764447905e 0x111e73884468b93 0x24fc705832116b9)) (q (w 0x13b419085c08ba3 0x255e2cc8b310b0a 0x26de0ca85850a3d 0x29a62d181c914d1) (w 0x127c570c22f15c1 0xdd44e34b1d8b46 0x2b862cf8ae09663 0x2d7626d83750a95)))))) (q (q (q (q (q (w 0x1632524c5a31491 0x106c5df4c098786 0x1b12614c28b09be 0x52439a86eb1d42) (w 0x111c09a8141028e 0x111e3e1881f06d2 0x3902617c1c90a89 0x282a6bbc47308de)) (q (w 0x16b41b44a0b80c6 0x13a417845ad8baa 0x2d2e11d8b4a89d3 0x34ca71fc44d1575) (w 0x35dc2d64e418346 0x2872223c4470f4e 0x279424943b5876a 0x35de0b68e768b5b))) (q (q (w 0x1512722c463105d 0x25ec4324b5f96be 0x14b440b48c19182 0x188c114497b90e2) (w 0x188e0e68c9a8453 0x33c22abc3850aad 0x1842738c00b035e 0x52c39246118ba6)) (q (w 0x3c0bf826e9cef 0x36f40cd80130012 0xb241e64e858ba6 0x2241144e8f858a) (w 0x139c2a5408982f6 0x8a61d1843c82f7 0x25843a0873b1bc5 0x144e28985028747)))) (q (q (q (w 0x21d24b0c4e716bd 0x14bc296886d093e 0x25a439d89669bc7 0x3a5602b80029d27) (w 0x15862b08563079d 0x3a6637f84770e25 0x28ba750c19d0c15 0x3a8e17a83ef06be)) (q (w 0x398e30385eb1cc5 0x2052752c05316d5 0x2582753c52d0a4a 0xc9402349618436) (w 0x1b0c1b086d0864b 0x14bc4284ea99396 0x12bc3f6880f14de 0x25823f6c4ad05d2))) (q (q (w 0x138426849618ba6 0x3ab6190841e9d57 0x3abe2e085bf0772 0x734758c20303e9) (w 0x26845e886de9d67 0x26844e886e297a3 0x383405c86da9343 0x3c6ff49d1878a)) (q (w 0xa442e04dff8336 0x46a75ac5d30b0a 0x15dc3554eb7813a 0x2a4c6278a729d73) (w 0x3aee28b8548989f 0x3af655e870305e1 0x3afe43c850910e5 0x9ac143827d1d09))))) (q (q (q (q (w 0x24645b54e858ba6 0x3b0642d8c7c9233 0x3b0e6dd8dff0a01 0x211a762c35b0565) (w 0x13ec3354ec78a5a 0xcc4281466b809e 0x3b2e0bf82689d93 0x324a766c009001e)) (q (w 0x11ac48a4ecf971e 0x1a22768c2ed05de 0x25ca769c64b0a56 0x37fc15749738786) (w 0x2e3c2e74ed58d6e 0x3a166de8e849daf 0x3b66420810d0f75 0x1c1a76dc10d0d75))) (q (q (w 0x4344204edd9c12 0x3b861ad8a189dbf 0x1cb2771c10d0e0d 0x1782772c7c5021a) (w 0x34ca773c7ad0e9a 0x38b43d54ee98356 0x3bae22c8aba9c5b 0x3bb625584a90b55)) (q (w 0x1f12777c1b90a89 0x3b943cf4ef1821a 0x3bd626c85c29de7 0x3bde40e80c10f15) (w 0x36de1548db71bfd 0x2e3e6db8b8f0d6d 0x36de16982cd0995 0x198277cc2911b75)))) (q (q (q (w 0xa8c2f04a5994b2 0x3bf656385c09df7 0x1da158c62f0561 0x1d842f0462f807e) (w 0x4c70e47619042 0x93435b4e1d8012 0x1d9c086874e9dff 0x3c0e27385c29e03)) (q (w 0x2e52782c3bf022d 0x119c28d445388a6 0x174c35b8ecc8a37 0x3b2e0c18eca9d9b) (w 0x3772783c10d107d 0x3bea6eece85050e 0x1e9277dc7490f1e 0xa1c5714f09821a))) (q (q (w 0x262e4c5876895c7 0x377e2e9849f1bbd 0x3c2e0ea850d03d1 0x1332786c3350a05) (w 0x3c3e2e981c90376 0x3c4639984771011 0x1aca725c5d31c95 0x3143244f138292)) (q (w 0x2f61af80bc9e2b 0xd7e2e982991e05 0x3c0e148857b0b81 0x16c253fc50b14fd) (w 0x3fa78bc27507e2 0x192a78cc3b90782 0x37fa78dc011002a 0x32452846218c42)))))))) (q (q (q (q (q (q (q (w 0x206c296887494a3 0x3c6dd8c0e9e3b 0x206278fc4771bfe 0x402790c78704ea) (w 0x44a791c413014e 0x4c33b4f25814e 0x1562793c00f0012 0x2352794c225070a)) (q (w 0x174c2b28567012e 0x159434d856691ab 0x14bc422469b8ba6 0x43c2f24f2b9016) (w 0x3cb6111825e821f 0x10f2797c57b0b7d 0xb945e04f3186fe 0x32a60ce8ca89783))) (q (q (w 0x3cce2848a731345 0x2b8a79ac515151d 0x78c6ff4ae38ba6 0x1d1a79cc1c51e6f) (w 0x4c7304f3b821a 0x4343994f3d8d6e 0x2c4a7a0c7a51e7f 0x3bc0894f4382aa)) (q (w 0x3d1609f86b281df 0xaf27a3c1950a3d 0x1adc7304f4982d6 0x11e42e98f3c9e97) (w 0x380279ecdbb08ee 0x28c2700c5d30d6e 0x32c1364f4d91c6 0x66c0098ecc9e9f)))) (q (q (q (w 0x2b6e0b58ada9d9b 0x1bfa7a8cf450dfd 0x3d4e3838e099c12 0x3d5632585270ced) (w 0x36ec6078d7f1bfd 0x3d5e33a84829aff 0x3d6616783310311 0x1d1a783cf070f71)) (q (w 0x3d6e3dd8edf9dbe 0x3d760ca857f0a3d 0x16147afceaf0b99 0x1bdc0a387d09ec3) (w 0x50409d86e29ec7 0x5040a386da9ecb 0x4c6dd8f4a9ecf 0x3c00487669e97))) (q (q (w 0x4ec36c47678026 0x28a27b5c6ff1ed3 0x4343da4f6d8a12 0x3c9e42b8f269edf) (w 0x3dc637483fb1031 0x20ea7b9c1651825 0x1d9a7bac7b5021a 0x17d40868767906a)) (q (w 0x1b541fd86b09eef 0x12042418f7106c6 0x1e9408688089ef3 0x1bac0a286c49ef7) (w 0x3dfe3658e1c9efb 0x3e0636c81450d65 0x3e0e5e981e515ad 0x3e1637e83fb1101))))) (q (q (q (q (w 0x32ca7c3ce03100d 0x32ce23e8d2308ea 0x20ba7c4cd6d0909 0x3e227c5c6fd07e6) (w 0x5946724f859f0a 0x51436d4ce58432 0x4ec3584f8d827e 0x1bca7c6cf8d0d6a)) (q (w 0x380463e4f8f87e6 0x380638c8e1098fb 0x44c08c83c10155 0x384662a86b68157) (w 0x3e460b282130581 0x107a4a5c6b71295 0x382c49f8be709d6 0x36d60ca8db49f27))) (q (q (w 0x372e1098dcb0e49 0x20227cac11b0e49 0x45a79fc7a51e7e 0x168c7744f97811e) (w 0x246df4ee98322 0x147a6dfc00f0336 0xc542134bb5976a 0x912213c3e307d2)) (q (w 0x16942ea4f99849a 0x3e7626e8c9a9f37 0x38727cfc18f0436 0x4fc7a286cb18ca) (w 0x3d160b082c09c3b 0x1bb2511c0c51445 0x7142664fa1821a 0x20a27d1c5a30356)))) (q (q (q (w 0x209a7d2c6f707e6 0x36c5534d2d9a5a 0x1ec18f80489f4f 0xac0394fa980ee) (w 0x1ce0668c4c8057 0x340a4e8c25713a1 0x446d24c4d85d2 0x239623988e49a07)) (q (w 0x39426d2c14b19b1 0x2f846da4e518b2a 0x3eb60a689989f57 0x2caa7d7c4771331) (w 0x9fc6cf4b2b85da 0x34de16f8d369b3f 0x373a5dcc1911771 0xa4c4ae4dcf8946))) (q (q (w 0x3c2e10b8f0a92bb 0x27a24bccd8312f1 0xb9c74f49e985d2 0x39760af8e5c9d3f) (w 0x276a5b0c98f16c1 0x65c58f49db8b42 0x383e0c78e0e963f 0x3a22736c46f1cd9)) (q (w 0x2f844b04e89832e 0x2d7e6c18b5e92c3 0x3ec624f859b0ac9 0x231a681c0151a05) (w 0x168c46e48c788e6 0x2d562c98b5491bb 0x28a595c2e11655 0xba469b40a3829e)))))) (q (q (q (q (q (w 0x33be2d18cee9a6f 0x3a7a4f4c31b13d1 0x360c3c44e9f85be 0x25860c989608f13) (w 0x602188c2e70621 0x1f727d9c0db01aa 0x3ed616287fb172e 0x30ca7dbc05b0cf5)) (q (w 0x37fa558cab1006a 0x1c0c6ac41e583ca 0x5143704c338b9a 0x379439e4d598d76) (w 0x3ee61fa86b09bcb 0x15927ddc1690e49 0x2a2c2114fbd85a2 0x280e501837d092e))) (q (q (w 0x1df2545c1370d65 0x2a2c36c4fbf8502 0x124c2088afa9517 0x24ce226893295f7) (w 0x3282747ce8f0fb9 0x24007801302fe 0x3f0e6dd8fc18336 0x20ba7e2c2370305)) (q (w 0x6c46c74fc787e2 0x149c4364fc98b46 0xfc43d54fcb90f6 0x14bc40a47a78f4e) (w 0x3f2a7e6c88310ce 0x149c38d4fcb954a 0x3f4604980e29f9f 0x3f4e0d8896b19dd)))) (q (q (q (w 0x3f5643a852b10d9 0x1c3c7ebc52f0e35 0x21c429588689fb3 0x321c2868fd490e3) (w 0x83c13d89791b06 0x2a947e589c11292 0x3f6e297881a9f97 0x1b32746ce8d008d)) (q (w 0x1c527eec0550a5e 0x34d40834fdf9ea2 0x3f1c4274fe1892e 0x1ecc29587b09f8f) (w 0x1c6c295871c9fc7 0x20dc29588389fcb 0x3fa6294881a9fcf 0x6447204feb90f6))) (q (q (w 0x3fb61408ee89c83 0x20427f7c1690e45 0x3f6c4364ff18a5a 0x83c6578d6a9fb7) (w 0x2a2c37f4d6b9382 0x1ed429387b09517 0x212429388449fe7 0x33fe67f81f29feb)) (q (w 0x1d8c42f83f11c25 0x3f3e7e7871e9fef 0x21e441483f11091 0x1e9e3d387b89ff3) (w 0x1c7a6e0c2811b81 0x360c6b54ffb82d2 0x2a947e58fcd041e 0xaf424e85ce9ad7))))) (q (q (q (q (w 0x28427e5c463092a 0x8341604a11827e 0x3ffe0e68dfe9ffb 0x12a800c52710f5) (w 0x17472350038346 0x401e0898724a00b 0x40267b28f670e59 0x3322805c1450d79)) (q (w 0x27da664cc990292 0x5043a3500d829a 0x18c520500f8fae 0x9bc04b8b189483) (w 0x186619e8618a023 0x74e15681d31b8d 0xab415582370301 0x172606985c8a027))) (q (q (w 0x298278ac0cb1e29 0x10fc21d837f0882 0x405680586e294c3 0x405e09a89b51332) (w 0x406604e815f01f9 0x1b743248f150259 0x111c2d283e29e2b 0x1c7a80dc3eb07e2)) (q (w 0x7745e7501d8296 0x407e1c78568979f 0x14da153c1db054d 0x19e433986411122) (w 0x14e429a88928a6f 0x2d2a29ac537090a 0x50437f45378b3e 0x50439945398e12)))) (q (q (q (w 0x50439e48938f82 0x51c78a4b4b8f9a 0x40435680fc9e2b 0x1d4c0a086488d5b) (w 0x408e22c8722a043 0x46a812c52b0f9d 0x52c4da50278786 0x40ae17b8816a053)) (q (w 0xe9417383b11b0d 0x409681287cc9b0f 0x60a6e4c05d1b91 0x76c1578507059e) (w 0x5476942a7854e 0x25bc4d182a72026 0x40ac43442a79426 0x30f2157cb930796))) (q (q (w 0x40a437a4c3d9b0e 0x40a43794d878e7e 0x28dc6c3852b0e7a 0x1a7c086848506b6) (w 0x198448e86410ce2 0x38926c3c3f11726 0x250c45dc8bb0a56 0x21c47f28d87015e)) (q (w 0x21c62238fe3204a 0x3f344388d951175 0x21c66b582a71fc6 0x259c436852f1e11) (w 0x247415780af1286 0x111c1f88f890ce2 0xabc6ca8f5a855f 0x21c40ee89a91b92))))))) (q (q (q (q (q (q (w 0xa9c7e68d6b1346 0xabe3b582f0854f 0x1eea153c617054d 0x82c801476b9692) (w 0x14ac297881290e3 0x22ec7f888649177 0x2d261a083349177 0x3f6c28484ff1576)) (q (w 0x268c7e682a71176 0x361e13c89ea854f 0x2022153c617054d 0x7ca6cac8370a5e) (w 0x30aa6e4c20b0346 0xa9c6ca4e258a1a 0x1ec429787a4854f 0x298e04b8a629fcb))) (q (q (w 0x3fc618a83190205 0x3f6c801cabb1175 0x11647ec50139f9a 0xa9e1538fdb2026) (w 0x1f363e6852f0f81 0x404e0a481470d61 0x4d480b80cb1332 0x266478a87529333)) (q (w 0x4d408f89f7025a 0x3c5609a81129333 0x230c10890051175 0x408280bc47d1ad6) (w 0x402429c90171d0e 0xa9c09a8d6b1332 0x3c4c38442a79f9a 0x2064297886a9333)))) (q (q (q (w 0x3c4e0b48fca90d7 0x1ba27e5c13d0dad 0x1c55850178272 0x113422787249563) (w 0x407e2be901ea057 0x40b616882cd07bd 0x3b2c13780cb0541 0x6340c4817f0306)) (q (w 0x12bc2588542a05f 0x169406c8c3ea063 0x40ce227870e987f 0x18ca774ca691dd1) (w 0x1014816463393a2 0x3cc49f846c93a3 0x54438f40f382c6 0x2a9e06e8aa688db))) (q (q (w 0x40d61fe8915165d 0x40de35981430db1 0x1ba2520c0cd1481 0x1c64224503987ea) (w 0xe4099503b889e 0x40fe17f83e0a07b 0x170451089f10acd 0x136459049f18b26)) (q (w 0x55e0ab8492a083 0xbc2821c15d0925 0x15a242bc8570ff2 0x5461c44a18942) (w 0x4ba822c2d305a2 0x9cc37e5047934e 0x412e2848d60a093 0x1e02826c5090b15))))) (q (q (q (q (w 0xd0419949a19342 0x3a9c294886e8667 0x41466b88548a09f 0x414e01a803107cd) (w 0x1b5a82ac13d0d65 0x386c39c505780aa 0x202a70dcf8d0dde 0x5043e748939126)) (q (w 0x5043e24f8d908e 0x1f040a486c2a0b3 0x5243e2505b9016 0x524367505d8d8e) (w 0x416682c8736a0bf 0x1b62830cf8d0e7d 0x311c3e250638272 0x1f3c0a386f4988f))) (q (q (w 0x419e1478d96a0cb 0x1efa834c277184d 0x12b46be506b8272 0xb9417384689afb) (w 0x417e82f8846a0db 0x1b22837c57b14e1 0x404e80986ef0286 0x17524c2c4791309)) (q (w 0x1f3a838c59d08f2 0x2022839c7c10a5a 0x20c241cc8390a5a 0x38547095059a0b2) (w 0x3b7e8388edea0eb 0x3a9c838d04f1025 0x41de1b984969d4f 0x15924f9ce2f13e5)))) (q (q (q (w 0xf7e1ef85bd097e 0x1df225fc52910f5 0x20ea83ccbdd18ca 0x36ea83dc80906c2) (w 0x58463289271732 0x41fe296871ca0fb 0x5b424b50818e1e 0x4f4361508386e6)) (q (w 0x22fa842c7c10e66 0x419442342ff85fe 0x419629c8714917f 0x202a843c10d1d25) (w 0x8445ae50899d8e 0x330423c908696bb 0x27406380fea10f 0x42368438838a117))) (q (q (w 0x2b422aec55d15ed 0x2b642354af78a12 0x423e579849f0692 0x1d025b2c2e516c9) (w 0x3822848c73306c2 0x14a441d4e0988f2 0x43484ac8092127 0x11e439d8acd212f)) (q (w 0x119c6be846505e2 0x3b7c8468cc11c12 0x38265d78dba8e77 0x1cee39d90871b29) (w 0xbc276fd0370e11 0x16742848d7d0aba 0x35f602e90208abb 0x3cc2b3826313e1)))))) (q (q (q (q (q (w 0xc7462e868b082a 0x38bc49f890509be 0x3ce2ce85770b7a 0x314218ec59d07bd) (w 0x1f1a18ec31d0766 0x41da1efd013202a 0x33d427749f182e2 0x359470d50158a12)) (q (w 0x3592843c13520ef 0x100c482416582ca 0x2124294880aa11b 0x426e5e882b6a133) (w 0x386a84ec5291091 0x2af284fc1351592 0x11c44e850a1921a 0xb8c2ce8e3508d2))) (q (q (w 0x434398446985c2 0x1cec3f190451a06 0x1cee2ce83c50546 0x274638490630dfd) (w 0x1eea851c73b0e0d 0x73435b50a58e76 0x429e15582ad0466 0x42a63d2852d0f65)) (q (w 0x2e6a7cec18f1f39 0x11e452050ab92de 0x148681885209483 0x3e325f5c1b317d5) (w 0x3e3644989690a5a 0x4bc663805f0ea5 0x101c24b50ad9f5a 0x42c623888e8a15f)))) (q (q (q (w 0x134a755c1a71d55 0x602859c3030366 0xd044a350b583b2 0x2f6c78e43418692) (w 0xee452d4947a14a 0x14a43e84a5b8766 0x2d545108df2a14b 0x3b9a6f9c3b3077e)) (q (w 0x56c24b50b78e76 0x7f444750b986e6 0x42c484750bb80aa 0x11c42ae508f928e) (w 0x3f344a3845b08be 0x1e5a2aed081211e 0x2d9480a50b18a52 0x423c7e689471da2))) (q (q (w 0x22ea2aec55d2102 0x50439450bd91d2 0x33ec2af50bf8f1a 0x138c7ae8009039a) (w 0x6cc8598dcf09b6 0x22ec486859d2156 0x157485b890d157a 0x138e85b8bdb128e)) (q (w 0x172a2aec90d2029 0x1014079455f89f2 0x17460e085d081e7 0x167462883b91be5) (w 0x3cc2bb90b71b9f 0x31426f9c94709c6 0x15dc2ce8a5b94b6 0x40565b2894709c6))))) (q (q (q (q (w 0x40524a5cdbb1295 0x3cc6f9840d063a 0x3ce4a384e30aee 0xc7623885771b9d) (w 0x3ad451089391da9 0x11c4768831d081a 0x15dc85b859d01e6 0x29ca079c94709c6)) (q (w 0x16f46958561149e 0x15dc85b859d080a 0x138c0798b4f211e 0x2d9452d431d928e) (w 0x423c2bb859d063a 0xc764a384e301e6 0x3b52527c471189d 0x2d5451089f316b2))) (q (q (w 0x2d9452783b30772 0x2d3c256831d08e2 0x42dc2ce80f3211e 0x3ce4a384e30aee) (w 0x24fc510828f171d 0x172c48683490812 0x15dc85b859d01e6 0x2e42079c94709c6)) (q (w 0x243420485bd09ca 0x36ea18ec5770b3a 0x2d3c28884f917b2 0x15dc23389c3063a) (w 0x3cc539890d157a 0x3ce4a390b709c6 0x1cca18ec73b2151 0x3ca271c7c1111e)))) (q (q (q (w 0x1ed218ec31d1426 0x1e9456689c38a52 0x428c55e8fe50e76 0xc744a3873b0f5e) (w 0x29ca079c0f31426 0x13fc3fa431d8692 0x171c16982cf0a5a 0xb443ed84690aca)) (q (w 0x3ce2ce80f305a6 0x21ca234d0550dfd 0x251e40c873b8a5a 0x9bc66680d90301) (w 0xc46ea49f38b4a 0x296e2738bb2949f 0x1ca2566c2d31f79 0x27ea319ce0d0c66))) (q (q (w 0x3d2a5a7c2d3095a 0x16f42e1857b0382 0x3a7c63884e503ce 0x24144f285931c5e) (w 0x113435584ad169e 0x15dc566845b08be 0x13944824b8f8b26 0x2e3c2028e2f0b7a)) (q (w 0x2e3e2c98577159a 0x201c3c38c730e65 0x1cf463987929767 0x31cc36f4c4f904a) (w 0x164c7394c718db6 0xce01981b69a57 0x1e4c3d88225189d 0x373e1478948836f)))))))))) (q (q (q (q (q (q (q (w 0x37562e9848b0b81 0x37ce14a828f190d 0x38360f98e9103e9 0x3ffa739c5970ba9) (w 0x345c156828f121a 0x1540904d178572 0x2ac60188ab09d23 0x7a274fc471092d)) (q (w 0x228424141e9839a 0x3ef6128829a9143 0x17027ffc36b1e69 0x129280ac27f1a4e) (w 0x2fac0f98ca103a2 0x1e2424b50558406 0x428e4778934a11f 0xd761ae84450905))) (q (q (w 0x390261fc475187d 0x349c72650b78382 0x340714d2784fe 0x22c32250c1800a) (w 0x20c322408b8752 0x160c53843ad875a 0x2a3c0f38a2c8b07 0x430e0a6812c8c8b)) (q (w 0x3a2862c50d1a0d 0x452041c0b10106 0x25fc07f40b188b2 0x50452a8742a18f) (w 0x17c02d866e94ab 0x3247d6866ea193 0x1c843698a550186 0x51c0a487430df2)))) (q (q (q (w 0x4d449d4a558282 0x324061866ea197 0x4d4864812ea19b 0x433437c81450da6) (w 0x110408a50c9a196 0x43360468112a197 0x432639081352192 0x433e149828d1d81)) (q (w 0x337476050d18582 0x3e42869d0d10432 0x1b4c39090d301de 0x1d0c09d813f0df2) (w 0x29543e981352192 0x2945268ec081df 0x1c840898c13219e 0x4b43a1813f0da6))) (q (q (w 0x3bc52a87d3026a 0x3fc442807e949b 0x4ec096874294ab 0x4d40778a4d0df2) (w 0x2936231887e81df 0x4d4077884b092a 0x43244428b44a193 0x124a864c85b0ffa)) (q (w 0x212c09a90c9149a 0x2fca077c72101de 0xd1c2814a4d80ca 0x434e13e8ec0a193) (w 0x2afa183c5a1060d 0x28cc24c4abf8776 0x554096416d82da 0xfc475a887ca1ab))))) (q (q (q (q (w 0x435e42583eb1a5e 0x436628881111d39 0x1b8a86dc05d1d65 0x293c07150dd826e) (w 0x43862d184d2a1bf 0x134a871c0e10ea5 0x26fc00750e58b36 0x10b2873c1d91272)) (q (w 0x438232cc6590cca 0x7c415650e98362 0x37406b8752a1d7 0x174c0da8a64a1db) (w 0x97c65483cc94cb 0x32a62e985eb122e 0x43be273820b0a89 0xbcc17b84d11089))) (q (q (w 0x244c1e550f18ba6 0x43d6591835ea1e7 0xdac59584dd055d 0x2d0a595c2e505d6) (w 0x197c5cb50f789d2 0x16145db85c0a1f3 0x25cc08050fb8ba6 0x43fe108807aa1fb)) (q (w 0x368a5a8c59916a1 0x356c6d1c00f0012 0x8146228bf29ab7 0xa641488dfe988b) (w 0x2dee2ca8b7aa203 0x36da820c5952081 0x1282881c59509b2 0x12862b585690d3a)))) (q (q (q (w 0x441637180b90f01 0x3ae24d0cbd11341 0x59c2494eb98b26 0x42e4737510788c6) (w 0x2b407f415b82b6 0x118c0a88492a173 0x442e81687dea213 0x1fd2737c8fd1cdd)) (q (w 0x12cc4fd510d9156 0x271c482510f951e 0x2c22888c4910b8e 0x444e2268905091e) (w 0x136488acdb714dd 0x14244ca51178b2a 0x299c5a084a4932b 0x2d0627389550b2a))) (q (q (w 0x443e5388583221d 0x381428b82051a0d 0x446653885851682 0x2e06178892d1701) (w 0x3b4a88dc52b2219 0x171288dd11b0a12 0x33d267cc4e719f2 0x358288ec5091156)) (q (w 0x22ea88fc4ff067e 0x3a24387512199ee 0x446479988baa247 0x2edc27285c49e67) (w 0x33e45a48e05132a 0x13fc40787db135a 0x82c65e45c58a12 0x17142c28e0509ce)))))) (q (q (q (q (q (w 0x3ccc89089a903ba 0x17022e2d1191176 0x137c5a9499596b6 0x56a67cc5850b7a) (w 0xa246c4415b88e6 0x29bc18984ca9e67 0x44662e6881a94df 0x3772890c1d11bfd)) (q (w 0x3c843e04ddd818a 0xfd405b83c89e43 0x20242398f40a24b 0x2f6c7534f4188de) (w 0x392c69e84cca24f 0x3c22894c5d31b1e 0x20242398733224e 0x127c7e6512b88de))) (q (q (w 0x744758512d9d4e 0x44be63f81f69d63 0x2dc09c81fb09c5 0x1f04374805303e6) (w 0xa1414589650362 0x241a271c2710e66 0x170a483c46302d2 0x174c26f8af104c2)) (q (w 0x44ce0b48d10a263 0x44d636c80b71d21 0x4d40b8816f0d66 0x39e672b8e78a26f) (w 0x2d1e1368b470b85 0x15062a084c103e5 0x44e6030803f00f9 0x1c4289dcc6100f5)))) (q (q (q (w 0x44f609a82bb1986 0x44f43b182190579 0x23b210cc1351826 0x2834861805f219a) (w 0x1c4409a8473180e 0x433678a8710a187 0x4e43758e8711d9 0x8643e190c30e6a)) (q (w 0x1e289ec1350e22 0x1d8c89d81c318c2 0x433405380a519da 0x208c3ef913d191a) (w 0x1bac3888447026a 0x1f0c86187350272 0x18403c47638432 0x1d8c01f813518c3))) (q (q (w 0x4e437580a719da 0x8643e190c30e6a 0x44c41187df0e22 0x353a3b1c711026a) (w 0x1cd403181290192 0x207c0a381410dd6 0x86422387c30ec6 0x1c4210cc1350fbe)) (q (w 0x5247be87c31cd6 0x1d8e10c86c5103e 0x28c2735c1351909 0x1d8c09a8e3101f2) (w 0x3e4722849281f3 0x39ac39a813d0f86 0x1d8c10c86c5026a 0x38c679b82ac81f3))))) (q (q (q (q (w 0xda4722ca310526 0x1f0c6328e65155e 0x3e42398735027a 0x1d8c10c86c51046) (w 0x38a460340f98e22 0x1d8c09b873508e6 0x3e43758711026a 0x35aa07cc2190d8a)) (q (w 0x38c2557c135140a 0x70455783691046 0x301e09a82bd0576 0x1cd409680a301c9) (w 0xa343758711026e 0x1b1409a82bb180e 0x3e655780f90432 0x399445288231c89))) (q (q (w 0x4dc38886eb18ca 0x11cc2378735103a 0x1d8c10c86c501f2 0x34dc5eb8afa81f3) (w 0x1cd42398bcc9047 0x3e422387c3027a 0x4d410c86c50ec6 0xa4c51840f98fbe)) (q (w 0xda415187608433 0x1b1626e854a86d3 0x2b23b0c36f00fd 0xc6c85c47638782) (w 0xa3c79748a585ce 0x2f3601a8304955f 0x301e2de8fbd0b85 0xce0fa803303e5)))) (q (q (q (w 0x420a722cb23127d 0x35dc4828e6b882e 0x3df61b084849e5f 0x7dc26783131799) (w 0x3ef626e81a70d8a 0x2d02411c1631045 0x14242e78c93110a 0x268c26e88db0322)) (q (w 0x188c1565083894a 0x7dc5128bcc8c47 0x2f366438d4b12b2 0x2aea85cc28d1291) (w 0x118c38250c388c6 0x344e689812ca19b 0x1932152c2a50ab1 0x28da326c3ed07de))) (q (q (w 0x1e6a51bc6370d3e 0x3cda89dc7930b2a 0x44f615e82bb0382 0x44fe2cd84a5099d) (w 0x450624289311725 0x2aec3ce514387e6 0x45460a8704a28b 0x4b4033874b011a)) (q (w 0x5442e9812f1276 0xbdc89d4c158e0a 0x44ee1c283cd1b9a 0x1a0a8a3c20f16f1) (w 0x26840a385b11d46 0x1e6c38291470f02 0x1e4c29485950f2e 0x26c43a4878f0a5e))))))) (q (q (q (q (q (q (w 0x247434f8c150f1a 0x44ee3c386df2276 0x4d45e4cbc90909 0x10b28a4cb931262) (w 0x1e74194856f1566 0x2684059857113d6 0xe143a4878f0dbe 0x165465c8c0d0f36)) (q (w 0x2e5c3c982f505f2 0x2474314889115fe 0x2f248a486710ce6 0x303436f40b3826a) (w 0x1e1c05982f99362 0x1e32059cc150f1a 0x1c1217ccc1505f2 0xca62e9879d1376))) (q (q (w 0x2e042848be915ed 0x1e44219879d142e 0x23d419485d30f0a 0x2bc099914500ce) (w 0x174c194837f0792 0x1e5c2968795123a 0x4d424286710a52 0x1e1c60a878d06c6)) (q (w 0x2f1c059878b05f2 0x19c04a88f48167 0x174c5ab812d0652 0x24ec68942f98166) (w 0x44ea194c0b30ba6 0xbe43c583291542 0x1e4a059c0b30ba6 0xda42d082f98a5e)))) (q (q (q (w 0x1e4a059c7870166 0x1e642cd832997ca 0x6c4cd40b38166 0x10ce09080eb0106) (w 0x303a1c0c381078d 0x100c81a48f5893e 0x24ae2d1892a9363 0x2e32550c9391e4d)) (q (w 0x1741104ab399ce 0x3dba57fc04b03f2 0x92404c4bc7a24e 0x1ee413a879e9793) (w 0x2fa64598ed497cb 0x3bd2606cf650f8d 0x16646b54c158b2a 0x63c28b897899cf))) (q (q (w 0xc0618084ce9a27 0x171c22c8a1d02e5 0x3bd61058c22943b 0x329264bcc971a61) (w 0x244c6f74ca58b36 0x2e47b7c3cb1ecb 0x171289dc3f5206b 0x2ea443f514596e2)) (q (w 0x45261ab83ca9753 0x1be443e8b231829 0x216c138827304ea 0x289c1bc514b8ffa) (w 0xacc0e288daa29b 0x365c4cb913ca29f 0x223a8a8c2ad029e 0x12528a9c273016a))))) (q (q (q (q (w 0x182a8aac46302c6 0x455e0ed81f50372 0xab22e4c0cf0b91 0x4e45d55159a27a) (w 0xc8c4eb515b84e6 0x4024ebc0fd0202 0x2cba038c10300e2 0x193a208c411082e)) (q (w 0xdbc6b0515d923a 0x1fa1b7c5090566 0x22143c4515f82d6 0x458610286b68f13) (w 0x458e1158dc903e6 0x257e325911b12bd 0x61425a8ce11da5 0x25ac78d4ed3859e))) (q (q (w 0x60c13285991da6 0x82c4604237846e 0x293c2528f371f46 0x8ac11c860b1ce2) (w 0x25f411b8dd104ca 0x447a11bc2630b32 0x4e460649819302 0x40243778739149f)) (q (w 0x207c5c48830981b 0x8de11b8bba9ce3 0x2f5c4ec81670b59 0xcfe19f90c88b5b) (w 0x16644be81d922c5 0x2304132823704c6 0x3b4e7d2884884c7 0x133453584af03a5)))) (q (q (q (w 0x8dc132859904c6 0x8dc50d8239094a 0x8de0028d4e83a7 0x98e7548d9d1091) (w 0x16644be828b1a99 0x24346e086b694d7 0x221a6a6cc970456 0x3efc15c8d4d0456)) (q (w 0xaac6a68c970456 0x268c28088c0910f 0x9a4715894903d6 0x15fc5db8d69049a) (w 0x3b3264bc5cb0ba6 0x379c0794d4d9a62 0x9c42b786a09a9f 0x249c79e4d9d9a9a))) (q (q (w 0x348c6ce8135210e 0x162c6a682831a9e 0x172c2e78441192e 0x1aaa64bc90d1b82) (w 0x174c3b68565085e 0x68c1408cf09a9b 0x363c7aa4d9d840e 0x66c6dd820f02fe)) (q (w 0x240098c87001e 0x287423d4de78ba6 0x35a410680cf01c2 0x325c688826d0246) (w 0x9ec2e98269137a 0x17c40908936943b 0x14c75484830cf2 0x4d450e8ecb13ea)))))) (w 0x2bc7038d69041a 0x3d1c688826d0246 0x26f42208949049a 0x287613d85d304d2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3320711202731244797958),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,161635054706711),(19,1282437145588709876344517400990511179273355296),(21,114910240563337),(22,109962371203209),(25,1035927981665894568),(27,11812397191),(30,1188999232510689289),(37,11812520075),(44,23576488605835282576695302),(56,65288783350142316842197135),(57,968361341193633816),(65,84628054252200188509888531),(67,504458137135497232),(68,513446645296685062),(69,247616118444883924502450552838),(81,869294244556415123),(85,810735904394248338),(88,1139531112986681492),(89,135801901146166),(93,14351864157160289329175),(94,12987052816778924777545),(119,133055806062625),(121,133605495619799),(124,14362001441),(135,14942272563558670942214),(136,1139540463063883979),(171,8302034753247350349977),(173,76472970819351583290286225),(178,12953297041),(182,564568668108990981562980049041),(187,80273610948643),(189,1121528812326486185),(190,194620672491619),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,14362878038),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(207,213858635800582),(208,161635054706694),(212,1107986124989735047),(214,5111776358256927579784468160151687),(219,38219645775040219372098202912975749134),(233,1121499123834839191),(239,1094503914618151051),(240,1053944578930204810),(242,1067478468093370536),(244,129754922877101),(268,106114214764697),(276,73148129640483477639479442),(283,106665178488971),(286,133603213525139),(287,837769598330101906),(288,1089973376620331187),(289,1089973926577488018),(290,1089973376486105234),(291,1089973376620322962),(298,9002839869819446337689),(305,131956428898385),(338,1666395090623021115),(339,74961887318280646809296993),(343,5132063720829625326867595944067266),(344,3178554),(345,1139543212648169648),(365,112443752355270242096283730),(366,14794739153262386675778),(380,126456051654710),(381,9335174030106943537182),(383,609135416291447883923929112711),(384,8560329705973458714759),(386,117661167575174),(387,1112507318883901574),(392,123159598211216),(398,1139547611231658189),(402,1049431081818857606),(404,15436529718),(406,86321931649169),(409,128657693294795),(410,119860459298954),(411,599233709365916789913845137612),(415,129206643695786),(416,129207449002171),(430,12986944727088460570656),(431,9187564038827596390553),(436,14362787926),(439,76473450479738995181224081),(448,56826525286097205461726660409856114694),(451,1121530463204991160),(453,12470512453668838203410),(463,1089990970954121427),(464,981902380739747986),(465,133606770196510),(466,1089990970819895442),(470,247616118186611489771324874758),(474,1139534415481446611),(487,9187577560622870315190),(489,119861331779735),(495,1008911879848984609),(512,9076798001594171072659),(516,9187505488733838868674),(520,76473229087284363452235929),(522,626472923923402159352547131552),(528,1117015867454570648),(530,819754099772031030),(531,5030646715912979893412611723821206),(537,389329552765864932019075665589778470084630),(539,1058469622188753101),(547,117660630597718),(548,8412728729038447247554),(549,75264709168105197135134887),(553,986405427121201305),(560,616563056637872157411526312093),(564,711654512695713825),(566,1080987616432873584),(590,130307833077937),(592,614092012926716688527108096178),(593,16577749207),(594,16242262243),(607,16913399887),(610,128106460790951),(619,1621357445551800392),(625,616563961856321681208038318158),(628,72846377841457033391915177),(630,1080992019110232232),(631,74962293209726508034818248),(632,1117024664621220008),(635,1139539913576513739),(642,1085496717980573866),(649,1058458625931321514),(653,139101979648157),(654,1135039063399415980),(655,1139544862251368620),(656,76171514199766513923891408),(657,1135039063399170220),(664,1819515829223211086),(666,36574175444400737622622240),(667,1094498968963309715),(668,864778000343506977),(669,130307766091985),(672,8892380109250009637034),(681,13651113095330339184727),(683,13651113095329869389874),(686,76473708761182573486997698),(687,1139544861915766955),(688,9187573052623585460403),(696,13872496542212319518776),(697,113652751966364216383438932),(698,916111901088998416896095567906),(705,9335174030110903435477),(709,1117027414004564148),(710,1117027414004367540),(711,1135041812513849524),(712,1135043461982617780),(726,616563056637872153013479776401),(729,16308986037),(733,131957033476281),(738,1139547611097399374),(740,824242854582894678),(744,76473745663680668939722921),(747,1751936541212688390),(748,4464580488031405129753),(749,1769950939722170374),(750,13872496542762679066649),(751,9150454355355390812312),(752,6711361570),(753,26039058466),(754,1823994135250616326),(755,1842008533760098310),(756,27448344610),(757,3449143),(758,3481959),(759,3514655),(760,3547423),(762,837768498281513018),(763,3481873),(766,130307631538349),(767,3514649),(768,3547417),(769,222108194234374),(770,3383583),(772,1544770410074472480),(773,129205166981262),(774,19797934114),(775,3187043),(776,1004403884255551623),(777,3186983),(778,247617327592114009811467124770),(779,16309272759),(780,3689767698990916763714),(781,64382089098022985047105672),(784,76473745632148870585999528),(785,9298244509318241542320),(786,2892087),(788,3383643),(790,3547447),(791,6493974574008512921735),(792,8966176093294126874824),(793,963870386419859479),(794,80273610948675),(800,3547457),(801,14942313105852063088706),(802,1121528813870252205),(803,80273610948709),(804,711649014735487006),(805,1035908187906162790),(806,123314123386405015691821122),(807,12618009843415447429145),(808,1139539913509396685),(809,3383631),(811,9150593972441799458873),(812,1544785255830536266),(813,284755528881373903497283764246),(815,3514711),(817,29319845736440270149992480),(818,3416411),(820,3514715),(821,15906463915),(822,1139543209359646889),(823,1089951383434608754),(826,3514721),(827,1080944184179867760),(829,85771705991302),(832,1053944578527314058),(833,4132543606553617956898),(835,1116972981198831736),(836,1053922586415644778),(837,15705358563),(838,3383667),(839,3416435),(844,35365286531782856464203842),(845,73753441132048326315131060),(846,16577749175),(848,36574286124867380446691360),(849,129207717552333),(852,69823509818040105039192202),(853,74357941011906633402073300),(854,455612715245090992391564951686),(855,999886538988003478),(859,1026919683100868776),(866,1085494517749383337),(878,684627416971264024),(893,1117015863091470423),(897,139104395952333),(915,139104395993293),(925,136355146301519),(933,819735405792378934),(935,837749804301860922),(937,864771402066083904),(940,4464634531228745654297),(941,139104530170069),(943,80273610948686),(944,8892253978219376681096),(945,995394484165582994),(947,981883686357368922),(948,1008886590141939808),(949,1085496715295563834),(950,1108019114164330709),(951,1108019114164265138),(953,9298244509318174605513),(955,616567590700032066023480500418),(956,1022417731398590602),(958,138550546104488),(964,8892357585753643434160),(979,9150593984536695742522),(998,15436611648),(1014,16510656726),(1041,72846193360510994301034649),(1052,15705260122),(1067,1080980472493310064),(1071,1116991675178483832),(1077,16644882552),(1080,132503433453707),(1089,1884273),(1090,1026942225639678146),(1091,12953542839),(1092,9150666047626010296409),(1093,1117012566838853752),(1094,1950155949793017888),(1095,19647110820264355939139598),(1096,3449209),(1097,1008911880251097121),(1098,1008908577555570719),(1099,1094503917638443206),(1100,8412692696941886718105),(1101,26599578134303431016497166),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1104,1292586425543950368),(1105,1589788262728384526),(1106,4239521313466557384883049461858440),(1107,16712098014),(1108,15772115122),(1109,15839617219),(1110,614092617278932528298211213510),(1111,8412728727937257570461),(1112,990879889489076371),(1113,123708011618457),(1114,16308986003),(1115,1008893184392781883),(1116,1008928926506680379),(1117,1917158),(1118,12987016787981636935697),(1119,8634085138375918829601),(1120,16108044518),(1121,1008911880251637793),(1122,8965991420966902775942),(1123,123705729663121),(1124,118209782210702),(1125,11437526296992653131814),(1126,76171477328801312108126386),(1127,129758144102539),(1128,132506923147403),(1129,10551974489564368805902),(1130,73753441132048326315155638),(1131,139104596893867),(1132,1013431426891644992),(1133,1139543212648366288),(1134,127558852821175),(1135,9187586566722344992951),(1136,1139543212648317130),(1137,869297544836251801),(1138,1013424278857834649),(1139,9187586568372283441353),(1140,15503966423),(1141,999917325514956953),(1142,963850593868234838),(1143,14351864159359312584710),(1144,118208238706841),(1145,1134994527070838918),(1146,8966176092743498285194),(1147,2892097),(1148,1445708812874547232),(1149,1085473625417785504),(1150,8892344075504450085024),(1151,1139534411521564820),(1152,1008927827263987808),(1153,138548264124550),(1154,9335079445721964413122),(1155,1139534413736288413),(1156,127005875372202),(1157,1094495120404390089),(1158,2072805),(1159,122060556427459),(1160,3383607),(1161,2810167),(1162,16980418780),(1163,3449175),(1164,12654858277971051143182),(1165,26599578080260235488075790),(1166,3383639),(1167,3088727),(1168,16926990841650492131688462),(1169,1292563332980850710),(1170,96768634241163),(1171,12953428128),(1172,139102986379445),(1173,127005875388566),(1174,9335079443522806939842),(1175,9150593984536427307062),(1176,2892119),(1177,1139534415481290912),(1178,14315123807345938333762),(1179,16107421726),(1180,1532077),(1181,122056529404043),(1182,999887088878035091),(1183,1139547611231617208),(1184,129205167063206),(1185,122056462221451),(1186,1108007568553828502),(1187,16644915320),(1188,16174817464),(1189,76473745663674068514472104),(1190,1094504467595583658),(1191,8302030243596516327454),(1192,1135044010933280880),(1193,1135044010932306022),(1194,1139547611231748312),(1195,626472924366146514227314466984),(1196,1108018014988058793),(1197,132504104575136),(1198,123708011520153),(1199,9335088436423511064710),(1200,616566985572872819624931328169),(1201,127558852591799),(1202,127005875323022),(1203,15436333086),(1204,15704768542),(1205,135255433961638),(1206,136904835317790),(1207,1532043),(1208,15436791894),(1209,134702188167317),(1210,76171477328801312108347602),(1211,102816149545099),(1212,9150670557827942449320),(1213,16242262130),(1214,136905708314808),(1215,132505715417264),(1216,76171182131347190468714668),(1217,1116994424628682904),(1218,118208171581593),(1219,1112507316132094105),(1220,1116998273120780461),(1221,8264983618766773469280),(1222,3039543),(1223,14899962051),(1224,16577683651),(1225,1135037413930401964),(1226,75264709168092000109895850),(1227,12550873269),(1228,864776900026572833),(1229,450396248902615046),(1230,135797739929686),(1231,12550594707),(1232,1116998272919207993),(1233,16242229475),(1234,8892393616199057277072),(1235,129207784038539),(1236,1139543212648317098),(1237,16980344949),(1238,1139544862318485724),(1239,7084261359569871495198),(1240,76473229073770815791227074),(1241,1116999922856960055),(1242,999899733328912537),(1243,1139547611030438069),(1244,135800424751254),(1245,1139532766213980317),(1246,139102986346675),(1247,11409891470),(1248,132504104657065),(1249,131953878229050),(1250,3689646084755191750662),(1251,1085497268072218825),(1252,12953452601),(1253,131947905556497),(1254,123708011438230),(1255,1396207697464320022),(1256,864778000343957537),(1257,133605361377482),(1258,68917073748282960992985282),(1259,4624936620792319960538468557439124),(1260,1013431975707648145),(1261,8523422703179806687382),(1262,8855301946026721869968),(1263,8412728726839155589314),(1264,8302034753246813479069),(1265,4990037331166419951307432337694870),(1266,9187505493132019597506),(1267,1116998273120706712),(1268,9298280544713001541833),(1269,13872496542762007986201),(1270,995415927058309184),(1271,133605428519127),(1272,8302034751047320739985),(1273,64986920965243517267132554),(1274,129203757498507),(1275,999899733328912531),(1276,9150454355355659141272),(1277,8892357587952331268290),(1278,76171514222288910174322900),(1279,999917325514956935),(1280,1013431976446238880),(1281,5030631860934739919242770175426704),(1282,136902151168160),(1283,1013431976714641568),(1284,139104060383445),(1285,123709957595281),(1286,123705729622155),(1287,119311374540934),(1288,12987016787981636984849),(1289,16308986039),(1290,1058467972988494029),(1291,1139539913240961229),(1292,596758433233301074223644999712),(1293,15772115083),(1294,344406965935670988532514094086823030497377),(1295,129203757637771),(1296,1121531563521802409),(1297,9076626847213997465747),(1298,1108012515953549478),(1299,8855450587357031080093),(1300,1085497268072095913),(1301,7674741838960152158350),(1302,1121528813870252208),(1303,29319698144468883111936022),(1304,106115221397657),(1305,8412728726838417309849),(1306,132502963167313),(1307,1020135437826175646525613670425),(1308,69823878671839741628178578),(1309,134702725243050),(1310,68916704768357243251392650),(1311,35063091961364546388115530),(1312,118208171548817),(1313,716156463458951310),(1314,716156463458951307),(1315,1544765462205054998),(1316,1085494518957400233),(1317,12987052816778052313120),(1318,1085462629361901707),(1319,8265006119715432816665),(1320,720663361822531719),(1321,29319661219450040407744537),(1322,37887480772766443279360020708420886664),(1323,9076798002144061571207),(1324,1544764912113598486),(1325,9187586566721338089641),(1326,1121520017039089872),(1327,9076622340315030012054),(1328,549711573584254246329390465046),(1329,1108001519159402643),(1330,8523413698177427456135),(1331,1121523315976634537),(1332,1040455771153162409),(1333,1121522216330772663),(1334,1121529913046130869),(1335,74357498236005668575912130),(1336,1121530463808970968),(1337,139104933011692),(1338,626472924476854024459007885506),(1339,1121529911972389045),(1340,66498742309027761852973202),(1341,29319845722928921377816598),(1342,8929264565456209174663),(1343,1085496716571312273),(1344,1013432526269063352),(1345,11437373169657520209951),(1346,1139544312226996437),(1347,9150422813659485626426),(1348,1139544312227045589),(1349,711654513233231905),(1350,123709823869138),(1351,1121528814205984976),(1352,139102986576077),(1353,139104933011676),(1354,616568497505077240885111349426),(1355,122060556427347),(1356,64986920911189875035816070),(1357,12953321529),(1358,76171292834334579537576138),(1359,626472924218563573681246240962),(1360,1080966726987087984),(1361,12655605966224877092920),(1362,15503966391),(1363,8191322730618527293575),(1364,626466576841461228219145978050),(1365,710650428004830577800832614425),(1366,900817241917956230),(1367,9187586567821923459253),(1368,74357867130350348140667015),(1369,76473708765688922161750188),(1370,1062978719844114637),(1371,139104597450957),(1372,12986944727638820380743),(1373,139104396075228),(1374,9335079443521531822237),(1375,16980320469),(1376,73148535482366097423524041),(1377,9076883578784056942790),(1378,1085494518957662409),(1379,16443203765),(1380,132504104468625),(1381,9187573052624927908041),(1382,135256306770115),(1383,132506990485703),(1384,132506990485680),(1385,1085495067505336465),(1386,623996742166823858302160109778),(1387,1094504467595583690),(1388,1139544311555875029),(1389,1085473625417654417),(1390,1085473625417687185),(1391,9076843046386672410790),(1392,1139544311555612853),(1393,8523400165387373060246),(1394,1085496717980950733),(1395,139104597450987),(1396,139102919065757),(1397,1058467972988493963),(1398,12550856885),(1399,16309346526),(1400,1108012517094400166),(1401,73450951463264434129682626),(1402,8523395679932774531207),(1403,1139543212648112304),(1404,1139543212648243401),(1405,596756016009306079610210091161),(1406,1139547611231772903),(1407,72542633501314660621926539),(1408,1966236),(1409,15772115117),(1410,72846193360509896198996128),(1411,76473450479738445694050464),(1412,76473487400253688167137481),(1413,9335137998015349522633),(1414,534854176828936409132123234440),(1415,16711999710),(1416,8412710713539151020189),(1417,136902150979737),(1418,136902151168176),(1419,111833829659634247964311602),(1420,74357866968201516813566098),(1421,3579060207452397232153),(1422,9335147005214604058805),(1423,75264524556531677361733805),(1424,74357498236005668777279682),(1425,9187505488733100589209),(1426,1121502421899804825),(1427,623997044361412295409798979800),(1428,76171514222288910778302665),(1429,5132063720829809794315479663788201),(1430,139103993299117),(1431,76473229087284363116740802),(1432,1085497268072161425),(1433,139104932823221),(1434,215511124467718),(1435,130307900334267),(1436,67707520608741791562473503),(1437,9076640358011872919699),(1438,1121529912375042229),(1439,1121523315305275561),(1440,9335174030110903435433),(1441,626470506330048875623198916802),(1442,14765236257),(1443,616568497062278806529254023334),(1444,121510666264714),(1445,8486367051903113371681),(1446,139104597401805),(1447,1085492319867273425),(1448,1121530462130856089),(1449,9335151504965135564994),(1450,1121529911972421813),(1451,120407261962382),(1452,139104597450925),(1453,102816753819818),(1454,132506654941329),(1455,5111783788617615348096607863570604),(1456,8412715217138912657565),(1457,76473708761182573084483798),(1458,1008927827197239452),(1459,12953518113),(1460,93696068076206599713513494),(1461,10551929453568162258958),(1462,1026942225639629000),(1463,9187586567821520969938),(1464,76473450479740094625972418),(1465,8892357580805304238225),(1466,1085495067505270953),(1467,9150634522432981614804),(1468,106114684543133),(1469,1121530463137759433),(1470,1666430276136091730),(1471,12987052816778589241376),(1472,626466576841461222170959560851),(1473,1089990971155439762),(1474,9076843046385531363497),(1475,990878239953150097),(1476,34760233285634986286137366),(1477,1121523315305160857),(1478,76473708765688922161709228),(1479,9335174031211086225629),(1480,1080994218401956027),(1481,12618090910408166268950),(1482,990909026748571801),(1483,12618090910408166268998),(1484,106114214789273),(1485,1094481374629412998),(1486,284753715345052483775252078606),(1487,76473745654662473696542925),(1488,9335174032858675609781),(1489,1094503917571219657),(1490,1139547610761887925),(1491,616568496803934309256824873113),(1492,75264709159093596746850418),(1493,16926990841650492131713038),(1494,139104530170037),(1495,139104530301109),(1496,596757225045801650684908077250),(1497,529893348768457662137108791310),(1498,1139544862251368625),(1499,139104060121269),(1500,9298280542513239957673),(1501,16711925943),(1502,1117024664621359281),(1503,1121523865061097655),(1504,614091710584585833374241366214),(1505,116009685147786),(1506,122060220391559),(1507,131948912271391),(1508,7748465776404945076371),(1509,15704965174),(1510,334877896790232313108420069519769459884204),(1511,129207784661131),(1512,1116992773347090489),(1513,1094503917571096746),(1514,15089733922307694649350),(1515,8412728729037172129949),(1516,133603213615274),(1517,1925307),(1518,106114214731921),(1519,1094502268303622310),(1520,139104932995265),(1521,14564114486),(1522,9150449853946866901047),(1523,1108019114164297941),(1524,68917073622164576220283033),(1525,127005405356167),(1526,129207314292875),(1527,1094503917571219669),(1528,8892380109250009637006),(1529,132502762373262),(1530,981904030141407378),(1531,1035927981263011974),(1532,981884778284761119),(1533,981886985562406943),(1534,12654903332112488210463),(1535,16174817440),(1536,616566986015765833424005963970),(1537,132502292406414),(1538,1108013067185963177),(1539,616568497062287809880083726488),(1540,1117027414004105365),(1541,8965991420965560639626),(1542,1008911880251703329),(1543,1058470171877130378),(1544,106115020095641),(1545,106114483224721),(1546,1121528813870317752),(1547,139102986313901),(1548,1049465169229701254),(1549,9298280541963685331113),(1550,601709892008019875145216262338),(1551,4990074469669792943508653083770934),(1552,1121529913046163637),(1553,127005405561001),(1554,869296444452053046),(1555,4990044759108075033841701747089430),(1556,1121523314298642585),(1557,1117025214578606253),(1558,1139533865859899488),(1559,1085497264984948905),(1560,127005942538390),(1561,76473450448210498046935221),(1562,67707778714526292569571424),(1563,873796744135131270),(1564,74357904041848494076903570),(1565,999917325514956947),(1566,4990071994998751012456905913286790),(1567,8486488680434569994374),(1568,1094498968963571890),(1569,873778601589293190),(1570,132506721820814),(1571,8043645190835213647905),(1572,765675163806523443),(1573,9076838535089524097190),(1574,9298244509318174744777),(1575,4665484102188652763256395961466894),(1576,9335151502766045298844),(1577,111829918476942290041921591),(1578,135255299653752),(1579,129207784546474),(1580,11437499272096421175334),(1581,132504104665261),(1582,9076847545038497456278),(1583,139104395944141),(1584,936836693155184775),(1585,1108012517093924999),(1586,106115020071065),(1587,8929224051203585425554),(1588,963870386017198219),(1589,1008912430208901216),(1590,74356096071763241441943690),(1591,9187586566722344992934),(1592,3691789782859409328379071029248014),(1593,26296202859679909463449614),(1594,1089968424253653008),(1595,16510623963),(1596,12617969311018801094687),(1597,9076838516946373910663),(1598,623996741613367464854040150130),(1599,1026926829993599118),(1600,76171477328801312108085426),(1601,999887088878010503),(1602,999887088878035079),(1603,1026919682899542184),(1604,3039585),(1605,12550807725),(1606,12550774923),(1607,810742502202261534),(1608,1139547061408850093),(1609,1139547061408858292),(1610,864790096045736000),(1611,5132063719318246668891979785379937),(1612,864778549428609088),(1613,9298244509318241452204),(1614,873797844183695503),(1615,8892204436974610931858),(1616,9076838540038198575238),(1617,9076892588182670459046),(1618,1094503917638443174),(1619,12416532649),(1620,8539466439748039542110470267093014),(1621,995415378779332754),(1622,837764649587949706),(1623,1139547061341700269),(1624,139103993348269),(1625,9150589446846235230297),(1626,72846340947976033335263408),(1627,122056462221447),(1628,869294794446463030),(1629,118208238706830),(1630,1139543212648366256),(1631,8486335539904827965599),(1632,16309272791),(1633,101716973584541),(1634,122056529404049),(1635,118208238706835),(1636,7084265876919165919265),(1637,14429708423),(1638,118209782366343),(1639,138551418429599),(1640,87971601784967),(1641,123708011438222),(1642,9335151511560057618603),(1643,122056529404039),(1644,720663361822548110),(1645,12550807695),(1646,99516541018265),(1647,1058470171877269642),(1648,129207784521915),(1649,129205167136937),(1650,1121502421430018193),(1651,135804585779383),(1652,1108012517094195335),(1653,96768365830279),(1654,8412728724089973784721),(1655,1040438178900009136),(1656,8228121656369522016422),(1657,1085466478122352670),(1658,9335115476167445512386),(1659,132506923581613),(1660,5132066198220898065638428457320629),(1661,15906218150),(1662,12987016787981905813536),(1663,1053944579198648486),(1664,128655344214185),(1665,1107992722999074902),(1666,1121531562649469097),(1667,1121528814205984944),(1668,1139541013624504350),(1669,8043744303020015943879),(1670,72846525446946367144100034),(1671,9150404799260976144438),(1672,106115154485408),(1673,9335169526511208628397),(1674,986376289995923603),(1675,1139547607875936432),(1676,596756016009306079611686912194),(1677,1121523865061089449),(1678,106115154387104),(1679,118208238706838),(1680,131955691233424),(1681,1117015867252736089),(1682,963853889651286094),(1683,75264709154589447296557222),(1684,1013416029836263454),(1685,1121529912375124149),(1686,8634085150470546735193),(1687,8929233021562488823895),(1688,12953518253),(1689,74357866968202067710476454),(1690,941344690761965702),(1691,8892344075503443116185),(1692,8892199937224012447774),(1693,9187347845151808798750),(1694,15637749902),(1695,64986920857142280856879238),(1696,1121529913046352050),(1697,99516473909401),(1698,128658296356943),(1699,102816149659787),(1700,12550840467),(1701,8634098642579342327975),(1702,9003105606939493245142),(1703,16309264599),(1704,564568668182809485254904529056),(1705,65288783476248604570755208),(1706,1139532216457936950),(1707,990891434562527385),(1708,6862873421734660751393),(1709,72846451628423431014645902),(1710,67707852749232456374354064),(1711,1008925627905581208),(1712,1062978719844090060),(1713,74357866968201515739791495),(1714,12953321617),(1715,123708011577503),(1716,106115154485424),(1717,136354341593271),(1718,138548129570897),(1719,85771571437649),(1720,1067481767030948006),(1721,130305752514731),(1722,601696894284350885131875041344),(1723,68917073752787108832157841),(1724,119860794843274),(1725,16510574751),(1726,475416733042563173506897158177),(1727,8670951598329846628490),(1728,15772459226),(1729,16175112368),(1730,138553900851271),(1731,13872496542762008059929),(1732,8228121656369522016425),(1733,9187577558970179969174),(1734,9076892559591005741203),(1735,74962477695182193261084838),(1736,87971601760395),(1737,1013410532211024019),(1738,15436824666),(1739,106115221414045),(1740,74356096071763240972075146),(1741,7158160946752423837834),(1742,1004409382485024937),(1743,1121523862846480534),(1744,9298240006267967209642),(1745,8412589094906856013966),(1746,716158662683549838),(1747,846818694760842776950768074774),(1748,846824135148410040490903928854),(1749,129204428841126),(1750,990912328840593555),(1751,8892389116999019921579),(1752,139104395952301),(1753,16510574807),(1754,1139547061408899245),(1755,135255501365443),(1756,68917073748281861346967709),(1757,124806650757288),(1758,8412557571359201657000),(1759,1026919682631073959),(1760,12953510057),(1761,16711688361),(1762,9150548930945954291766),(1763,1026923531660001448),(1764,132503433461929),(1765,138551418527889),(1766,103367622207080622914215958),(1767,136905372475573),(1768,1107986675684991111),(1769,1121531561172869304),(1770,9187577550726460014753),(1771,76473708765688922161709233),(1772,9298240006267967250602),(1773,1108012514275680434),(1774,571997215149653851487989866643),(1775,601709892007997355495731306630),(1776,1058472918978617513),(1777,138554774413391),(1778,1035914781552861214),(1779,74961813535813452244025512),(1780,1040418382992457758),(1781,1013416031379914905),(1782,1040449723772100767),(1783,11437499272096421175318),(1784,1121521114201645228),(1785,9187505475537685840044),(1786,10201473048),(1787,810742502202212376),(1788,1040455773703241863),(1789,1053941280395296874),(1790,1004403333560213654),(1791,1026919682631098536),(1792,98967590600860),(1793,122609975640142),(1794,98967590600782),(1795,9076626847213997572243),(1796,9335147005764091347112),(1797,1139547611231748280),(1798,1049465169229775018),(1799,69520392784293677667336326),(1800,74355727118865170120900728),(1801,1008905284121591904),(1802,136902151151776),(1803,7896044219949998620695),(1804,1139534415615557826),(1805,1008893188151312417),(1806,477896845173195353846318374943),(1807,1035926881885814886),(1808,1597596),(1809,9335079445721964413084),(1810,1117025214511497389),(1811,106114684543121),(1812,999887088877953159),(1813,1040454121818611890),(1814,1008926175781453855),(1815,136905708314840),(1816,1026923531458715816),(1817,837769598330101899),(1818,1135043462049980611),(1819,1121498023584800846),(1820,132502560956561),(1821,74355800923858063028699251),(1822,74962477695182193261068430),(1823,1139543212648308955),(1824,9076888057641853968553),(1825,213861857026054),(1826,626472924476817982466171535513),(1827,129204428587147),(1828,129207784308875),(1829,8523413698179507732623),(1830,1121530463808970936),(1831,9187586568371209437337),(1832,1121529913650503849),(1833,596758131924678838390158278832),(1834,623997044324487282614945054891),(1835,1085485170021507158),(1836,1085495067505336489),(1837,564568668182813981154997411985),(1838,68917073752772812697968785),(1839,11812519951),(1840,74357904041852894002430098),(1841,1292624905967648790),(1842,106114684526745),(1843,70730683680984159791423654),(1844,990893634995093661),(1845,1013431975439179921),(1846,76472970819353232557736089),(1847,626470506071762930094734590112),(1848,4543799557756877142689200296312854),(1849,16711925975),(1850,117661771554950),(1851,138549270929561),(1852,963869288182759503),(1853,564568668182813991052883787921),(1854,132504104640691),(1855,9335137998015349260457),(1856,15705227350),(1857,74357904082392437474246790),(1858,564568062428483457798947152022),(1859,87971467567251),(1860,9335137975471669878941),(1861,16107880534),(1862,8892123369431062618246),(1863,188030850195478),(1864,10551893412126692392977),(1865,16308748318),(1866,222853085791537283609869303823),(1867,129758144315565),(1868,122606016217118),(1869,616568497062341859673487376537),(1870,129206173704365),(1871,1013428677844271264),(1872,129205166784551),(1873,3579060206902842753046),(1874,10552181672741024563231),(1875,1966314),(1876,131951059804241),(1877,1121531562649239721),(1878,8597191663976556691608),(1879,616568497505045712391198146712),(1880,129204227285134),(1881,102815948218510),(1882,9335174020214291865753),(1883,120956816400531),(1884,76473745663672971553325268),(1885,1139543210835968173),(1886,76473450448206100000424093),(1887,9335169524304802873450),(1888,1089970077414260850),(1889,8707921674059747000488),(1890,1139543212647907409),(1891,128657893621839),(1892,1062978719373934731),(1893,74356096071763240099594374),(1894,68916999794653686249390248),(1895,9335169527058078793901),(1896,1139536614840287388),(1897,8855446079355061403737),(1898,1026923531458674856),(1899,139102986395821),(1900,138553096355871),(1901,837748701635272720),(1902,119859250954271),(1903,864776900563828769),(1904,596758430023418982762189094944),(1905,102265051111455),(1906,981890282486759483),(1907,1523770),(1908,8929264587446643253417),(1909,1139543212648259741),(1910,206716307021912),(1911,1085497268139008167),(1912,981890276178485279),(1913,981890284366577728),(1914,132506654687401),(1915,8043744286519219970071),(1916,9187500967539139477657),(1917,12550848566),(1918,9187586552975496511669),(1919,1103507265045233832),(1920,8043618165941666365471),(1921,9187586567820849619097),(1922,1103499017432834196),(1923,1117012566838542367),(1924,102260688928799),(1925,1085496715363328145),(1926,8707921668563799457930),(1927,1040455773703315625),(1928,122601586933790),(1929,9335106467319795687581),(1930,10537304097),(1931,113643491624268673533354039),(1932,8154420235271450837128),(1934,2064618),(1935,71032804622058760063746207),(1936,1116998272918601785),(1937,75263491412736369298186390),(1938,117108727062681),(1939,1080962878159519856),(1940,111829881506892948957519927),(1941,15436873824),(1942,1396214294466838550),(1943,76472970819354881825120401),(1944,120960977551443),(1945,9187482958089170583721),(1946,9335174030110903369933),(1947,1026919682966642856),(1948,1049464069583937707),(1949,138549069045819),(1950,73450656261288018413158559),(1951,119859250970702),(1952,123710024925262),(1953,136902150971545),(1954,869295894964707481),(1956,106114684493969),(1957,609139949984645883962880000168),(1958,869297543963713689),(1959,9076626847212990881945),(1960,711654512695975969),(1961,119859250970780),(1963,1932097572630560800),(1964,8670956114573656211590),(1965,138553096355998),(1966,1139544312495554741),(1967,626472924587570515498925228184),(1968,626472924587480438006806388888),(1969,8855301930079440609313),(1970,12654984380961251581974),(1971,711652310518341665),(1972,702645111263338527),(1973,711654513232846881),(1974,9335137998015349399721),(1975,284752808613717738307371589654),(1976,1116976276981882958),(1977,106114483200145),(1978,1080983769819512863),(1979,8043618184635646017567),(1980,106394622395774242019573792),(1981,119859250315295),(1982,12987016787981637378080),(1983,810742502202146832),(1984,702645114417979425),(1985,1094503917571096749),(1986,106394770402076797124223008),(1987,122601586999374),(1988,12987642814168969183264),(1989,1135024764042879065),(1990,1053965470993203233),(1991,8486186877131357364311),(1992,869295894763380881),(1993,42041886295829223657404390413010542744),(1994,16913236116),(1995,990890335050899603),(1996,1103514962096447634),(1997,14899929271),(1998,9298244509318174343337),(1999,9298244509318174482601),(2000,981868285610156056),(2002,8855401009271242760281),(2003,8191178615430451437703),(2004,53198934889711963091353734),(2005,1139543762806513837),(2006,999886538987937931),(2007,986376289995858059),(2008,1099011915513651410),(2009,7158160953350030549130),(2010,12618662935181008764995),(2011,5866767257255587995782),(2012,5608458783280471924752),(2013,138553566175393),(2014,8892371099301103141033),(2016,609136323207223068872374845608),(2017,74357461329000122922926248),(2018,7158178974346951868550),(2019,1135030265761964121),(2020,9150666051479267631272),(2021,1134986275296911391),(2022,1966310),(2023,16108011676),(2024,7896012694752607789190),(2025,1108012514275680432),(2026,16913350886),(2027,15436316751),(2028,1884316),(2029,2064614),(2030,1035907084434268175),(2031,1008893188419747873),(2032,37389040611228483354066910387989774470),(2033,128658297012282),(2034,15436562490),(2035,128658297274458),(2036,2064497),(2037,2064624),(2038,8929264569304701395113),(2039,1117016415599337592),(2040,7416487435122425118868),(2041,131956831895610),(2042,131956832206944),(2043,74961665921321318558793817),(2044,9150666047630171045977),(2045,1080987618580373616),(2046,106115221422225),(2047,9335174030110903509197),(2048,16913399911),(2049,139104396034268),(2050,129204428611723),(2051,16912744596),(2053,7084198295981418356761),(2054,8191178614880561422481),(2055,1135012669817626657),(2056,74357867080793157906251926),(2057,1008889889078911009),(2058,9187586552975228051622),(2059,684590028676145183),(2060,55616380669045303061651592),(2061,4503214924862473048370571058618457),(2062,1080952431926517872),(2063,9335160520410459185330),(2064,58034269170230913495998497),(2065,1139547059999432824),(2066,128658297061440),(2067,134704940097693),(2068,999899733261787289),(2069,15101305051),(2070,1108007568621101251),(2071,5030646706844929297514140911353990),(2072,16175112400),(2073,123709890977870),(2074,284752808613717738307371589657),(2075,702645114417717281),(2076,684613669787197518),(2077,1013431426891710658),(2078,999908529354686599),(2079,67103352950441143818174599),(2080,75264524642109967430238402),(2081,8302034753247350628511),(2082,1108019112083669174),(2083,8670987650215804395659),(2084,1134990673343619127),(2085,9335137998015014060236),(2086,76473708779200821025661108),(2087,16108044367),(2088,8892384600202501554342),(2089,9076798002144061022343),(2090,74357867170880542945362065),(2091,1134986276236419087),(2092,8265123235304366096417),(2093,1008911879311573025),(2094,8043645186437167136801),(2095,8634085111984552419361),(2096,8634085138376321482785),(2097,702645109115854879),(2098,1008911880251736097),(2099,1121502422235340957),(2100,4990044759108075033841701679734806),(2101,878307482668359705),(2102,1135030266232520905),(2103,9187573055923462799541),(2104,16108044394),(2105,15705047104),(2106,75263897281644985362677856),(2107,8265010627721496297505),(2108,9298028302446233854097),(2109,1080983763846643793),(2110,124807523049625),(2111,15704752207),(2112,1917084),(2113,76473487400249840480305321),(2114,864777999538044961),(2115,1008912430007517217),(2116,15705309280),(2117,65289927079803932852248712),(2118,76472970819354333613318338),(2119,596755109204256393999374745760),(2120,1080950778497736734),(2121,131956025802831),(2122,16107913306),(2123,131956025548831),(2124,16107962464),(2125,96723215973969593341706272),(2126,131956428505167),(2127,8892339555958011396129),(2128,1139532215182966941),(2129,2028448957264014187375489957748742),(2130,131954280882240),(2131,133605965127848),(2132,15704997946),(2133,133603683426438),(2134,549710364289783516039910400064),(2135,8302034750498034417817),(2136,131953609793590),(2137,1108012517094514823),(2138,873801143523885190),(2139,9076888057641786810537),(2140,132504104640665),(2141,279798327561762279809043578897),(2142,15705293015),(2143,8264961087019841667105),(2144,963857191877664907),(2145,1139543212648308893),(2146,9187564045425672847533),(2147,596747853951963501626255376520),(2149,87971467526237),(2150,1139534415615410230),(2151,8929093428119875035250),(2152,73147133322625620112515186),(2153,73146838206245638688153714),(2154,999905230819893398),(2155,626470808155634851416262778967),(2156,9335110969819709972653),(2157,102815948218507),(2158,7084234306634415071249),(2159,64684283623412446816034962),(2160,1040455772025577638),(2161,64986847178252377344000064),(2162,1094501718212264102),(2163,1026923531458429067),(2164,127008761233591),(2165,12550725775),(2166,7932964730244871307328),(2167,136905372827817),(2168,574471886302310373981977960519),(2169,1400667868462891030),(2170,616566985757470870799205605529),(2171,5132046387855612801634709605466281),(2172,15827824379233628250182),(2173,9335174027361587495093),(2174,606655908033303576105819775126),(2175,1085481870144184462),(2176,9187505471138766872729),(2177,136905372786883),(2178,7084369463005371957271),(2179,9335065933273478963345),(2180,9335065933273478979741),(2181,1108007568620937302),(2182,15839289450),(2183,626472924403067049813839904962),(2184,42041805153807781954201532282149929154),(2185,5132048865549338369752181948039329),(2186,9076843046387410714824),(2187,9187564043226314358984),(2188,16376365134),(2190,9335137998015148204232),(2191,1062978719844090065),(2192,1058471268838629544),(2193,9335137975471669878862),(2194,12618117929806504124441),(2195,1966267),(2196,74962256293718163120111782),(2197,131956496654414),(2198,16309420259),(2199,1026926829993509006),(2200,616563963369134864528970277043),(2201,1013416031312847005),(2202,708148856186404542788254556177),(2203,708169711669759217893015937055),(2204,7674638256168789745799),(2205,299616249334424700353090347033),(2206,1026926829993549984),(2207,9113745542284175786150),(2208,284755528844466904000756973590),(2209,284755528844462396549617623062),(2210,626472924403062544563535626318),(2211,132504104460445),(2212,12617969311018599497743),(2213,599235825318070393513273925687),(2214,594278322209923965346588983453),(2215,1139543212648169641),(2216,1026926830463213725),(2217,19647073926776208520060942),(2218,9335065933272942092441),(2219,129205167005838),(2220,1026926830463385760),(2221,2398324455051618361358),(2222,15237447501882203758617),(2223,7674714826158548066440),(2224,8892357563211104788648),(2225,72846193189352766977687718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c008896b12bd 0x9ec2e98e07143a 0x25240d88fcc943b 0x37046f3827b143a) (w 0x230250ecc970962 0x1e926f3c5170a22 0x379a78dc7b50a52 0x325c50e8de78bfa)) (q (w 0x325e811847a943b 0x80464b8b790e45 0x172c2c58d4f143a 0x162e6f385cf032a) (w 0x325e43c85291031 0x370442f827b1292 0x22042c5ca1d0b16 0x390471a8cf0943b))) (q (q (w 0x174c10381a30502 0x3cea6f3c77d0503 0x379c13d87251b2e 0x162c3dd88870b16) (w 0x55415f4f47910e 0x221c2c587ba9eab 0x162c66789269f47 0x40260d88daa9f7f)) (q (w 0x3e8c7df858b1e75 0x4d44934f3b9e8e 0xd6c2a48ea89e8f 0x16c44488673090a) (w 0x18401a896309aa 0x174c4b58cf104e2 0x372c0344fa38362 0x49402585fd1f46)))) (q (q (q (w 0x6c48978201057a 0x32cc7a38195032e 0x25ac1008cf10506 0x3f32141c1b10ba6) (w 0x162c14188bb1c4a 0x80458a8a1d1e76 0x3cac80490888507 0x3f22141c2830402)) (q (w 0x40544fa822f094a 0x9ec2e981b11c56 0x287613d894893eb 0x3674709880b213a) (w 0x2302659c2830fce 0x268c2c581eb1b42 0x9341178d8b1ad2 0x9b41358c311cfa))) (q (q (w 0x9ec65982830ba6 0xae41078fcc9183 0xd241144d6984f6 0x11ec281852305d6) (w 0x3f240f6804d094a 0x63480a89f50b16 0xa0c30880d301ea 0x230409181911966)) (q (w 0x25ac677820f1c0e 0x38ac11781b10ba6 0x3faa07ac27b1ad2 0x1a0487084f90b96) (w 0x430486f8dd10072 0x83c703888701c6 0x48c07a8e2b049a 0x174c4b58cef1182))))) (q (q (q (q (w 0x38e13d8d690362 0x162c278906d0235 0xf741eb8963202a 0x3d40b980e308ea) (w 0x38ac107820d0496 0x35a40d8896b19de 0x32cc2e988c10246 0x9ec15d827b0322)) (q (w 0xa145358ecc81c7 0x3b3207ac0e30506 0x16a41428c551b82 0xa043b341738ba6) (w 0x11d40b9858b1e76 0x38c6598283110e 0x221c2c58de682e7 0x38e0718cb30506))) (q (q (w 0x5cc0718dc101e9 0x6e42e88d3281c7 0x203c3ed82f081eb 0x38bc73d417386e6) (w 0x65c3bb86448453 0x6ec4cb8dfe84f7 0x9fc2bd8e4c8503 0x146318cac8507)) (q (w 0x3ff21ebc1b11942 0x440c3fc458b82e2 0x25fc4fd841e8ba3 0x393460a8a2d0776) (w 0x168c7e947779b06 0x133c27c913e9183 0x69c26e89591846 0x2e41e549f59452)))) (q (q (q (w 0x170a535c3f31453 0x38c2ea4cb393ca 0x339e2e98ce699df 0x68c67f4d698baa) (w 0x31ac39c4d8b990e 0x36762738b5e98d7 0x38c68884891575 0x35a47a080e29b83)) (q (w 0x74c1364887910e 0x35a680b873283a7 0x2bc2274c4e91969 0xfc42404dcb8366) (w 0x38be108854a9bcf 0x74e2cc81d304d1 0x3412554c2e71551 0x267c0994d058b2a))) (q (q (w 0x79625881e4933f 0x1a22258c4690e11 0x16547554e7b9f5e 0x3cee2d090b29d57) (w 0x3532527c0e7149d 0xdb40b94d4d9a9e 0x376e2d18dda82e7 0x30fa511c27d1445)) (q (w 0x118c4f04c3f800e 0x29360e78a4c93c3 0x24f27a0c14d0229 0x2c4af4fa38296) (w 0x3efe23b843e92bf 0xbfa13dd10304f5 0x64c87a42ff85ca 0x3ff62cc90149fa7)))))) (q (q (q (q (q (w 0x349a804d103221d 0x26444574d278b32 0x405609c91529323 0x2aa23c4cd830f11) (w 0x40c427742ef85de 0x2aa66db8b2089df 0x2582590c90d19e9 0x64c87b4961852a)) (q (w 0xbb61768b2a99eb 0x368a537cdb714dd 0x11c46a8419b8336 0x1a0e25486829657) (w 0x22926a8c2772275 0x168c1eb48a5863e 0x22e164808a87af 0x45326d1c20b1f79))) (q (q (w 0x12b48414fbd85ce 0x3e4e2c98f92a02f 0x2d1a818c4b32221 0x76c0fa4b478b32) (w 0x407e2ce901ea107 0x2782859c4732211 0x164c55749e188e6 0x257e008895e955f)) (q (w 0xbfa153c5a9054d 0x11d417742ff85d2 0x25860c7896085df 0xbb285dc13d2175) (w 0x9fc4ab42ed85c2 0x4106881904092af 0x2e02864c06521cd 0xbac7de4b8188ee)))) (q (q (q (w 0x3b3e0ca8ece9f7b 0x437e149828d0011 0x1a2a65bc0c9196d 0x11dc35750e789c2) (w 0x2a5e54b83c88d5f 0xb4c2b550f59546 0x113454644a18942 0x43de55183c88ad7)) (q (w 0x1732350c3f10d41 0x15dc26f82f1063a 0x26be4d78728863b 0x43d2884c9ab1139) (w 0x7ec72f50f588de 0x443e0b484929cbf 0x1c8a071c0e31ad5 0x11bc6b55111889e))) (q (q (w 0x574694511b81c6 0x44dc3884d2981c6 0x38a897c47102d2 0x270470051379f76) (w 0x44ee29488869383 0x1c7c6e0904d1359 0x35ac244913702d2 0x3d2a826d13b01c6)) (q (w 0x3704159914f042a 0x446c89d904d1ff6 0x2454246847119ce 0x35ac89b80e30912) (w 0x316c72c8ecc99cf 0x27ac2d5827109aa 0x14b437a4dc187ea 0x181c4488dc11cb3))))) (q (q (q (q (w 0x221c89789ab110e 0x24542468d2902de 0x35ac89b80e30912 0x11c40b4871119ce) (w 0x413c5d680e31ad6 0x339c3918489226e 0x221c07181691ad6 0x3eac50e89c08913)) (q (w 0x221c6738489209e 0x122689b80e302d2 0x1c467bf8055191d 0x3a443c90d1da9) (w 0x1df24d5cd7f1b02 0x65c8ac49c1910e 0x270250ec4891a22 0x12246888a1d1a3a))) (q (q (w 0x28764938e009383 0x122468884891a3a 0x7047a58c0899cf 0xaec48685cd022e) (w 0x174c2318907057a 0x122488d8f5b08e2 0x339c89984731382 0x3ddc64740e381c6)) (q (w 0x38e0718d6a8913 0x38c142859901e9 0x382c7f640f58322 0x2706071828509c2) (w 0x31547088dbf04d1 0x38c2cc82850b52 0x3d64e080f49813 0x270615f8d111812)))) (q (q (q (w 0x1d1a673cb1501c5 0xa144e04d11a0ae 0x281407149c181c6 0x34c46044a059f76) (w 0x38c14280f512ae 0x6e42c28e3092af 0x339c4ab81d30896 0x166414285a918aa)) (q (w 0x74a225c0e3140a 0x112c07182850362 0x16146ea8b0e92af 0x3d469889c11812) (w 0x2814071828512ae 0x3d60718b150896 0x3d4071859919dd 0x38e07182851292))) (q (q (w 0x315a07acf6b0e29 0x394417889ab03a2 0x36042e88acb093e 0xa162bc857b08ea) (w 0x1ada225c9a722ad 0x79c6ec8957937a 0x269c4a681f51a1a 0x43940c181a703ba)) (q (w 0xe3c2b38f3b112e 0x3ec424f839b07b2 0x2b3423a8d811a9e 0x112c66f49bd8b3a) (w 0x3f344d6886c8897 0x27062978d4f137a 0x3f344368d4f1575 0x34346d04a058a5e))))))) (q (q (q (q (q (q (w 0x63444b81dd129a 0x2b5471a839b07b2 0x16740ca85810afe 0x127c79d84751b02) (w 0x26ac26e8c049597 0x9dc5d54b1599ee 0x1c411186f70276 0x19dc034856d011e)) (q (w 0x1e5c1ee83d507b2 0x33c4269804b00a6 0x69c78781c51a7a 0x11e4749859d180a) (w 0xf6629487f91e76 0x32c447a8e331901 0x26ac7e481d117b6 0x2122604c49f162a))) (q (q (w 0x2c5443c8c0907b2 0x2704502849f1596 0x14a423884750b3a 0xa1614289bc87b3) (w 0x8142a48d790a05 0x281628681d111a2 0xa144e0857710d9 0xa16297852907b2)) (q (w 0x20e408689390f65 0x407c17843d98a5a 0x35c40258515118a 0x15147ce82fd0606) (w 0x13741058959034e 0x429c3d949c18b3a 0x14b44298839021a 0x22ec42987f51382)))) (q (q (q (w 0x11d429682851d4e 0x3c72142c4791d26 0x27046a78e05175a 0xa143ed880f1176) (w 0x1f6c89148539d4e 0x3a9c4298f1d040a 0x2aec40d4853850a 0x27066a7828510a6)) (q (w 0x358262aca1b19bd 0x25d41758ce78a46 0x7446ff839b1ca2 0x11d42ce88f50ebe) (w 0x127c79d8285101e 0x33be42989c11f9a 0x34764d38dd903e9 0x3f3424f8cef03ba))) (q (q (w 0x3c22677c8531382 0x33bc65889ab0896 0xa1440484791d26 0x27047e6849f08ea) (w 0x15ec565428590a6 0x27047e689bd050a 0x3ce42a1428590a6 0x315c285911f0a92)) (q (w 0x1b8413c87b890a7 0x27060b08926937b 0x2b2e26e8eef0999 0xca677c1d111e9) (w 0x353e4d58d2983a2 0x297a68ecd1d181d 0x3403441b98372 0x4648324a5f800e))))) (q (q (q (q (w 0x26bc3a24d6b826a 0x2f965f2877e9aff 0x1e5c3e8827510f1 0x1c7c51886f69b43) (w 0x214e429904a9b83 0x33aa1ddc3bb0b21 0x31c80c4dd58412 0x152c27c8e0c9c23)) (q (w 0x2f6c3dd4e0d8a92 0x30ba718c841021a 0x68c6e48cf109f2 0x4472617c20b05a6) (w 0x352c7334e3395ee 0x234a733c18f0d16 0x5ac6b24eef80a6 0x3dde10591609e73))) (q (q (w 0x3f7a7cec14d1f4d 0x3eee70d8fab98ca 0x33e62e9819919f1 0x13fe27f81e50a0d) (w 0xf3612f89130799 0x268c2ac82231255 0x3b2a7f6c54f0936 0x174c13e8a230c22)) (q (w 0x35ce6b985449ff7 0x40663c980c10e79 0x2ec280fc0451619 0x111a5d8c3b9110a) (w 0x24344964187830e 0x26664cc8714888f 0x41363e883610f81 0x415e24f8a6709fd)))) (q (q (q (w 0xf3a0bdc20b02f5 0x3fa872c57b14da 0x219a88dc03f02a6 0x77457f51238a5e) (w 0x1b6c13c874495ff 0x44ce0b78e6ca25f 0x16b26c4c20b1b11 0x147a2d6c46106e6)) (q (w 0x1843175137958e 0x33b41bb8fbc8c5f 0x27664ec8b2b13be 0x1d840b6845d09d1) (w 0x91a274c04106ee 0x118c3a342478126 0x16641458e4e8ec3 0x3ef62318fce9c9f))) (q (q (w 0x33d45c78e251c11 0x1424825910d1346 0x117c22d88bb09e6 0x24125c7cfbd089a) (w 0x64c1498a33203e 0x117c22d84630322 0x1b3429786c28327 0x1ed429287b29c13)) (q (w 0x2e3c8048b009f7b 0x305e0f38c1708c6 0x3fa0abc47302ad 0x3d4a7e7c105049e) (w 0x118c7a9c46f08e6 0x2d260268b48a03f 0x388a140c90d0501 0x1fd2711c4630e32)))))) (q (q (q (q (q (w 0x15dc510513b8a5a 0x2f6c2319080a27f 0x14c0fa501fa03e 0x82c5e6854aa29b) (w 0x64445d84dd180a 0xfd451b4bcd831e 0x127c0d39128a2a7 0x45860ce84d0a2b3)) (q (w 0x20e42948abb1ee9 0x11cc80f8f3f021a 0x2aec4b4516588de 0x11cc80f9165126e) (w 0x459e07189f8a2cb 0x3f328b4d01f1525 0x26b64d69159a2b2 0x4566238916922b1))) (q (q (w 0x45644298b4f229d 0x11bc23889ad0afa 0x407c5d69169122a 0x214e5e68ea68afb) (w 0x245423885d30afa 0x2a2467a457da03e 0x127424c49ad8a12 0x7042dc828f1356)) (q (w 0xaf415d85cf0b9a 0x407c237890702d2 0x1bb413987c4893b 0x14245b89008920f) (w 0x14a43d987b51ffe 0x407c48a8fe50a5a 0x2d3e8b287a50f46 0x14b42be8c090f65)))) (q (q (q (w 0x2eb43d2846f0ba6 0x1edc17b87b1203e 0x26f45518b930796 0x1e7c5a78a870f72) (w 0x11bc3d48187203e 0x11c48b28e170f4a 0x9448b3457d88e6 0xaec24e87b18b9a)) (q (w 0x3d4c80f857d02d2 0x12740b18118893b 0x1b1a24ed01f1ea6 0x37ea2bec7c5027a) (w 0x38144d589bd8a5a 0x2d3e7cb82449547 0x152a67ac9151da9 0xbc457884db03d6))) (q (q (w 0xaa470bc58913f6 0x2f344ab8e050b9a 0x11c42e98509094a 0x1c0c3ed849d122a) (w 0x173c80f912b2006 0x82c73f4ed5a03e 0x385a5e6cbcd1ea7 0x173415484a50fea)) (q (w 0x2f344ab8aa31576 0x11c42e987032006 0x127480f891508de 0x12748938ed50a5a) (w 0x20fc6c386ec8e07 0x127240ec81d0f8a 0x2f3624e82ad03b6 0x17342bf885319e9))))) (q (q (q (q (w 0x1c0c5e6901f122a 0x3b5c2e98471093a 0x2b0224ed01f093a 0x168c63d470393be) (w 0x31ee6b487c0979b 0x227a5e6c28b1799 0x181c48b83cb069e 0x140267ac6050ce2)) (q (w 0x15062a285490a82 0x28b26b4cdfd1d09 0x153c5944d87841e 0xab4119913c9653) (w 0x2da41e44e178556 0x28b2742c91d1222 0x363a76acd07068e 0xa145774ed794d2))) (q (q (w 0x1c540a387089f2f 0x3a843cf50038db2 0x236c3eb4ea180a6 0x293c1fd848506b6) (w 0x37bc750500988fa 0x17c431688d304ba 0x40248264ea1816a 0x1a9c24285b109aa)) (q (w 0x1f541fd8ea10cf2 0x11f452789a10f02 0xc3c1d64ea18dc6 0x128e2518506a013) (w 0x407e06380d10ea5 0x22a2651c59b1945 0x39ac224504d918a 0x453e22789d0a27b)))) (q (q (q (w 0x2ad62848ab52095 0x391449f89e51d5d 0xc92722c5770b26 0x4f43a041cb8396) (w 0x4372192c7d10da2 0x1f2c3df86bd1046 0x1b043658822a1bb 0x437409c813d0d62)) (q (w 0x2fbc5d182f08d97 0x437688e88da9747 0x38a623b8e2916ad 0x1f5a5cac45d1729) (w 0x24544ab515995ce 0x21642a98820922b 0x154e25584a71066 0x1cda410c3f1078d))) (q (q (w 0x2434431457d8afa 0x358a431cd690e6f 0x30bc7614d63800e 0x3cbe24e8f2e9ad3) (w 0x11a483190650e4a 0x1bfc3868719056a 0x11a60c889dc856b 0x38f24eec50d0a05)) (q (w 0x9b271ecc630366 0x363a0dac1b51dae 0x1c2276bc4cd0392 0x33c6b142b5856a) (w 0x459600c89c4a0c7 0x37606e80d70d0d 0x4352660c2851981 0x36ec6375169819a)))))))) (q (q (q (q (q (q (q (w 0x2dd42e1516b9b7e 0x34fc0984b7589ce 0x4c6031814d1f5a 0x40f269fcf8f1089) (w 0x6c48748ca1006a 0x92479b4f8f8b46 0x76454c8ca0a07b 0x2a6626981f90072)) (q (w 0x45b60c280670d01 0x366413781b92079 0x364e0a88d92a07b 0x3982334c6690859) (w 0x7ac81e516f845e 0x45c60a78cc6a07b 0x27628b9cabb1101 0xbcc8b049d982ce))) (q (q (w 0x2e413b8a6b04ba 0x34dc2248afaa2c3 0x2b9c43f4afb88de 0x423c24a51758ade) (w 0x45de78b8798a11f 0x21dc8bcc529102d 0x23a46348942a2f7 0x77400280e317ee)) (q (w 0x534662517d80ca 0x460613b825ca2ff 0x6c43cc86830bb1 0x460e4348775033a) (w 0x3b5454781eb067d 0xa4474d433f8a16 0x2dc443f4a8f8ba6 0x356c19f8a8f180e)))) (q (q (q (w 0x216c26c81b1034e 0x1e6274dc5d30ffa 0x461605780b91b3e 0x76c5ad8a3b0b7d) (w 0xfd45144b5b8ba6 0x28ee0ed8a3a9453 0xdc431f8f571095 0x376c3cc914b056e)) (q (w 0x2edc12682e50882 0x2b9c88e8abb10d2 0x14fc40b897b0a5e 0x1f4c0fd885b06b6) (w 0x82c1028ec1041e 0x271c2c48ebc86e3 0x14bc2848ae710d2 0x1ff442d881712f6))) (q (q (w 0x14fe10582051d82 0x9aa159ce330565 0x4342135c28b0b32 0x1f4c63a87211382) (w 0x4ec0a0813f0df2 0xa1c8694589826a 0x38ce102917a98eb 0x21a42a0c50d0a81)) (q (w 0x14a429781d110ee 0x38ce719881712f6 0x4343db8bdb12f5 0x3bd426e8dae8f6f) (w 0x45dc3e94ebd9b46 0x16c413882b91182 0xfc424286731122 0x341c1ad84d510fa))))) (q (q (q (q (w 0x36b277ac5490a8a 0x343626d8d0d1622 0x19bc6868a6f0a95 0x77433584f91bf2) (w 0x11d42e987fd10b6 0x452c15c87d28cd7 0x181c2f5825d04e2 0x6c43cc80c116d6)) (q (w 0x19ac0f9914d033a 0x21a43908ef50a16 0x14a4297858910ee 0x205c4bd884b1056) (w 0x1edc41e846f08ea 0x1e6463a8c308b13 0x2bc05b80c10df2 0x12940f584cc8cd7))) (q (q (w 0x31d62e98bdb055a 0x205c415866b1d21 0xcf430a4d0d88ea 0x19c42428ea30906) (w 0x20ac30283630cd6 0x11d468688171096 0x4f43db883d08de 0x84410786d30fa6)) (q (w 0x38cc42c87fb0eea 0x205a19ed17b0b12 0xcf619e88690a5e 0x162632284d914dd) (w 0xd7c76090d710fd 0xfac69783f110fa 0x11cc42584791056 0x1856719833d0e86)))) (q (q (q (w 0x2ea2335c20b1d79 0x19ac76085d30522 0x1364719847912f6 0x1d0c40b852f10d2) (w 0x452c3e94775867a 0x1e64390825d20ce 0x13444b1819d067e 0x1be48c28a2f05e6)) (q (w 0x20ac2e984d90eea 0x3b0424286790c5a 0x25ec29788690cd6 0x212c40b83630c2a) (w 0xcf43a1847908e6 0x92449547759c66 0x287c63687790f6f 0x45843cc81b111ba))) (q (q (w 0x11e441585d30ffa 0xcf43a184731096 0x1e6407187d28ff7 0x13542d8827704f2) (w 0x32c61847fb8ff6 0x83c8678f548ffb 0x227241ec33d0e86 0x11cc425897b22ea)) (q (w 0x1e6242cc33d0e86 0x216413882750ffa 0x1fec37c883d0fa6 0x19ac760877510fa) (w 0x21a4316891d1122 0x14bc33c86710ce6 0x11e430a848512f6 0x11cc425881706c6)))))) (q (q (q (q (q (w 0x1856719833d0e86 0x1f4c37c820f21a1 0x185409a8149028a 0xcf43a184731096) (w 0x14a443b46159c66 0x185640b86150eeb 0xcf43a182111c4d 0x460a3fdc6150da6)) (q (w 0x1e6443e80b91d46 0x14bc43481b11d36 0x1fec3e9814712f6 0x1be48bc88771806) (w 0x212c23c882b102e 0x1854369806308e6 0x21fa37cc33d0e86 0x19bc0d989a306de))) (q (q (w 0x1c846d2897b200a 0x18c23b82111806 0x1d0c30a86d30df2 0xcf640b8775067a) (w 0xa9a1b7c4d91ca9 0x14fa153c1af0362 0x21fc19e80ef06e2 0x205c29488770e42)) (q (w 0x216c159887e81df 0x14a443b897b01de 0x14f426740ef902e 0xdc60e28b84867b) (w 0x133e172851509dd 0x258c2ea83dd2181 0x88464a853d04fa 0x168c07185031d3a)))) (q (q (q (w 0x329c0d881f31256 0x2594026805d1bb6 0x38c4b28c990ea6 0x14fe10890a487bb) (w 0x3406a87c100d2 0x6c44b281f307ba 0x379a1eec92b01c6 0x11bc3e38c0d1146)) (q (w 0x1f5421e843f0882 0x168c6508df109fa 0x1f0c0e880af1bb6 0x31404a81b113e6) (w 0x7747d9872d0ea6 0x38c49583dd0f7e 0x2f6c3cf8ef1087f 0x7743df8fb30e5a))) (q (q (w 0x14c071892b07ba 0x15429f86bc8c2b 0x7dc772843f0f82 0x7747d9872d0c2a) (w 0x1e7c0d887bf07ba 0xf7649580e317b6 0xd5c35e81370241 0x24743e883cb0422)) (q (w 0x1a9c34f85290be2 0x1f043ea83f50b62 0x1b8c3e184d51be2 0x32b426890e10e5a) (w 0x36c01880cf199a 0xf7400280370072 0x24ac6ed80af04e2 0x2f6c0d885a301c6))))) (q (q (q (q (w 0x1d448b28752806f 0x2f6c3cf87c90f7a 0x453c52743dd81c6 0xbcc3e2891b087a) (w 0x7dc4b18b8900a6 0x724653849b09fa 0x34cc1508a690372 0x38c11680970126)) (q (w 0x88c5ed81b10b46 0x47c07380ef006e 0x43041ee443f816e 0x168c08f843f1632) (w 0x38c3e18bdb0362 0x42921eec5a901ce 0x258c18283130a8e 0x72465387c109f2))) (q (q (w 0x9241508a690372 0x29f450f8c3718da 0x1efc2d483dd0e5a 0x2f6c01b81b10b46) (w 0x1f021eec0e701c6 0x13f63e8843f8a52 0x7440f9853f9eee 0x34cc1448547992a)) (q (w 0x6c42d187cb045a 0xf743ea8bdb006e 0x349c27e461581c6 0xf743ea8615048a) (w 0x38c5ed80370362 0x3ff459f854687bb 0xf741f583f50faa 0x1f0c01b81b10f96)))) (q (q (q (w 0x8b429f43dd81c6 0x14fe07180370f96 0x6542a3d15915fd 0x14fc7cc82450306) (w 0xdc0d887bf216e 0x2f6c1ee86e320c6 0x4482122c5a301c6 0x23040f98249050e)) (q (w 0x1f2c1ee86e3048a 0x91607180370362 0x7cc67481c91ae9 0x6c42d180e31182) (w 0x32540f3894c87bb 0x8bc1ee81c51e6e 0x38c3e58ca5093e 0x30da1eec0370362))) (q (q (w 0x92458c8dd10a8e 0x1efc35b822d049a 0xdc0d885a30f96 0x14fe0718bdb07ba) (w 0x259429f820509f9 0x2f6c1ee90b701c6 0x438c58c453f8b46 0x14fc0ee8f37045a)) (q (w 0x168c07187cb216e 0xf7401b8bdb0362 0x1f446b48aa48a7f 0x29a43e084f90a52) (w 0x7cc12481d10d6e 0xf74122853f1182 0x38c0d887cb006e 0x9160719073006f))))))) (q (q (q (q (q (q (w 0x7840c580c513cd 0x8bc7bb43dd81c6 0x1bda29fcddb1182 0x185637485478a52) (w 0x326a337c1690db1 0x177e071820f0bbe 0x1ba4369c52f0de5 0x1c8623888e90df3)) (q (w 0x1126079890b0891 0x142457c8a090845 0x127c5728c1c8847 0x14ec5f88d608e87) (w 0x14ec6d791148a77 0x29fc016807d0a77 0x2d7471c82111806 0x1bd437986f700c6))) (q (q (w 0x1ba4296852f0a52 0x33142e9847708f2 0xfac60386fa805b 0x1d4665180ee80fb) (w 0x1dd622184451269 0x404c377802d1ecd 0x331c36e4799826a 0x1f4e7d687c9954e)) (q (w 0x3ba3fdcae90df9 0x4d43fd48179882 0x3e047d787c88ff7 0x4d423a87fb1ed6) (w 0x38546fb47c98dde 0x3e823fdcce51ee6 0x265c8b3482b8f92 0x3da470d82bb0ff6)))) (q (q (q (w 0x20f608f86ef026a 0x2e3478788e91b45 0x265c2528ecf053e 0x227424e878c9097) (w 0x15bc2ad83650baa 0x9c4071851f0f2e 0xd9615e81350572 0x27d448d82f7189d)) (q (w 0x343c3cd86b906ca 0x31c44868df31756 0x4d466083690446 0x38c15c8271057a) (w 0xf2c5ef8de486cb 0xfd412d862b0cbe 0x31c41b287450e52 0x72467580351766))) (q (q (w 0xaac8538223118a 0x4d4138805303e2 0xab40ec8bdb057a 0x243449c8df306d2) (w 0x330407186330572 0x76414081f71816 0xd9615c8939055a 0x156e35c80550f0d)) (q (w 0x216636a80551031 0xae449c88e306c9 0x329c5ec86b686cb 0x454433d485b8552) (w 0x14c1118bab0e62 0x216c14081f70556 0x9c448688e30dce 0x2c15e81350572))))) (q (q (q (q (w 0x38c3c280150022 0x63c853428186ca 0x3352140c90d0502 0x8044438bd90afe) (w 0xa06140820f040e 0xd9616982cf19c1 0x2b1c1078bdb0a3d 0x212a42dc207110e)) (q (w 0x345c15681db11c6 0xa0442d82b901c6 0x1d452f82429097 0x6ec2a581f7024a) (w 0x17544cb8c870392 0x76c559884b0b4e 0xae415e8d17055a 0xa0448680e310b6))) (q (q (w 0x32445240759272 0xa062ca84cc8487 0x212e37b80b90f2d 0xaac5c6824d0a3d) (w 0x1bbc05c8da890b7 0x1cf4293874090d3 0x39bc8468b048e7b 0x2bbc0774877893a)) (q (w 0x21fe2598efe90fb 0x3ba443cb210a91 0x1d6c077456d8ada 0x15245688b208eb7) (w 0x238e2a78c929147 0x242e24e844d121d 0x1fc2487cd4101dd 0x113c08c49639b6e)))) (q (q (q (w 0x279e1bb8ad292f7 0x3ba4f9c49d0e49 0x248c5b549f595e6 0xf942e983e09247) (w 0x229e45380ee87cb 0x45aa11ec23d01dd 0x3c0a504c64520de 0x2f6c8394a4f8b26)) (q (w 0x24748a48b6a94d3 0x30433c86710be2 0xbac29e8d609567 0x32942b083a11c7a) (w 0x33a40d98e611872 0x127c14285d3000e 0x358429e81f4958f 0xbac0ee89a7115a))) (q (q (w 0x8d4355818d05ce 0x127c6c08c09049a 0x174c74184c5034e 0x74468e44c5850a) (w 0x36045e08ce6934f 0x398c5b54ad3893e 0x2bbe06080531c96 0x1b72579c7990dc5)) (q (w 0x34ec15d4b85828a 0x386c7a387fb0276 0x1fee23e81351ed6 0x66a5c6c20d1649) (w 0x27ca5d4c2090406 0x121e24684870232 0x123623885d31f85 0x445c683850d0949)))))) (q (q (q (q (q (w 0x2f6624e877c9783 0x3d6a5efc87f0555 0x2fc6239849d08de 0x302e24e846f1db1) (w 0x307635a81390d61 0x30740a1813d0db5 0x31062948f74983b 0x313e239849d0e8d)) (q (w 0xda2638c49d1035 0x3ec2649c1871426 0x2ad22c0cad50b02 0x2aec5d784591346) (w 0x1c6c70f8fdb0a12 0x21947e6820b040a 0x3f6a64ac52d0a5e 0x28ba64ccfcd0566))) (q (q (w 0x33d4090835706a6 0x335605b83f31947 0x3f92670c2051b55 0x325464c4d0d821a) (w 0x14b4297886510a2 0x32561438d8890a3 0x22861b188a11d21 0x3ba02ec05d00a1)) (q (w 0x127c872494d929a 0xe5e1cb80ee9933 0x3ba2cfc59f01dd 0x164c077459d8b3a) (w 0x8be11780ee8b27 0x3ba119c23301dd 0x15ec0774235846a 0x15fe2bf80ee8af7)))) (q (q (q (w 0x3ba2b3c56701dd 0x15a407745658aca 0x127e24f80ee8ad3 0x163a2c6c54f0b19) (w 0x2314077458f8a9e 0x12962a784a4918b 0xe922b1c56301dd 0x15dc07743a58a9e)) (q (w 0xe3e1c780ee8aef 0xe7a1c9c39301dd 0xe74077439f8a9e 0xe6e1cd80ee873b) (w 0x169a2cdc59b01dd 0x8e407745a78a9e 0x9062a782408473 0x3ba2bcc57901dd))) (q (q (w 0x274c077423b8476 0x268e2a789a293a7 0x3ba4fec54f13f9 0x185c077497592ea) (w 0x77e0ef80ee8c2f 0x3ba53bca7701dd 0x2b540774a899512 0x2b6656c80ee95ab)) (q (w 0x3ba44bc89701dd 0x1dbc077476d8eda 0x2a1654280ee8edf 0x3ba593c54f164d) (w 0x29cc0774ad795ae 0x2b062a78ac094e7 0x29f219bc54f066d 0x153c4f44a7d8a9e))))) (q (q (q (q (w 0x1aae35580ee93d3 0x2c2259ecb3d01dd 0x2f9c0774b098a9e 0x2fbe5f780ee97cf) (w 0x3ba58cc54f1631 0x2a7407743cf879e 0x308661080ee953b 0x3ba60fcc1f01dd)) (q (w 0x153c64848b5916a 0x233646680ee9923 0x3ba640cc8101dd 0x153c6da46318c62) (w 0x345e71a80ee9a1f 0x2ee2697c54f1bad 0x382c0774bb98a9e 0x2d565aa80ee9a67))) (q (q (w 0x3ba61ccc3901dd 0x2a4c0774a7594ea 0x24fe49f80ee9527 0x3ba58ecb1d01dd) (w 0x29b40774ae195c2 0x34ee73080ee94db 0x3ba57ecafd01dd 0x39440774bd397a6)) (q (w 0x35a674980ee9a83 0x3ba1d1c3a301dd 0x23540774d759bc6 0x1a6e34d80ee91ab) (w 0x3ba6c0cddf01dd 0x3cf40774da99f06 0x36b67ae80ee9b57 0x3ed26dacfb101dd)))) (q (q (q (w 0x3e4c0774db78a9e 0x375e2a78e409ba3 0x2ac229bc53701dd 0x153c8084ab18a9e) (w 0x30f62a78c3c9bbf 0x3ba6f1c54f1dd1 0x42ac07740f381e6 0x284e50980ee9bcb)) (q (w 0x3ba705d0a701dd 0x41140774e27a0de 0x15862b080ee9c67 0x42da5cdcb9b01dd) (w 0x3d2c0774e358a9e 0x394675c80ee9c83 0x3ba250c4a101dd 0x25540774acd959a))) (q (q (w 0x34ae69580ee92ab 0x444a72ac54f20a9 0x16cc0774e618a9e 0x23d647a80ee8b67) (w 0x3ba652cca501dd 0x153c80b4aaf955e 0xa0e14180ee9cc7 0x3ba6a6cd4d01dd)) (q (w 0xc74077427b84f6 0x2e0e2a78b82863b 0x319a5b7cb6f01dd 0x33bc0774c678a9e) (w 0x91e2a7824699df 0x3ba4a5c94b01dd 0x26b407749ef93de 0x3a4e82b80ee935b))))))))) (q (q (q (q (q (q (q (q (w 0x3ba381c54f0e05 0x43940774bad975a 0x302660480ee9d37 0x3ba70bce1701dd) (w 0xa140774eb9a27e 0x2d3e2a78b4e850b 0x3ba660ccc101dd 0x39140774ebd9f2e)) (q (w 0x3b068b780ee9c8b 0x154a5d1cba301dd 0x153c6b145538a9e 0x3b3e2a790629ac7) (w 0x3ba772d04d01dd 0x153c63a4d8d9b1a 0x14fe29f80ee98eb 0x3ba741ce8301dd))) (q (q (w 0x1d0c07744498892 0x216e2a7885a8e87 0x3ba434c54f10d1 0x28240774baf975e) (w 0x293e52780ee9413 0x3ba563cac701dd 0x2b4c07744c5898a 0x153e2a78bc095a7)) (q (w 0x3ba5e0d12d01dd 0x16040774c939926 0x3be64c80ee8b03 0x9a264cd13d1aed) (w 0x6442e9825110fe 0x12bc2664ee9832a 0x3bc62e986b71b76 0x262a77ac1472015)))) (q (q (q (w 0x3c324c5c06700ca 0x3bfe28d851103a2 0x9444958ae71fe9 0x3bfc38a4f038492) (w 0x35423b8f031c26 0x3c0e03380650ed2 0x384c658869d0ba9 0x3f3234ed0891e06)) (q (w 0x924128892b15ce 0x1a74336909c9e07 0x202c4c590891e06 0x19c032876901aa) (w 0x1a746188f2a8d3b 0x19c032876901aa 0x262e23c83e68d3b 0xa2413f8cad0025))) (q (q (w 0x342cc826d1676 0x53c49d4b3b81aa 0x76c23c90bc9e07 0x136445d4f0d855a) (w 0x80c0074f3d9d4e 0xe644ed4f4b8412 0x1940ee8bf69eab 0x17444004bf7800a)) (q (w 0xb4c3ed90690a52 0x25144a1817e9ebb 0x7d24a1c479178a 0x12946504bc59472) (w 0x168c7b4c1dd1ecf 0x19400289650362 0x8fc6a58d3a9ed7 0x30ce0cc8c329a97))))) (q (q (q (q (w 0x2e5a7c1c53d0999 0x51c3cc49319262 0x127443b8a269f27 0x1094493829c944f) (w 0x3e660a8897a9f2f 0x69c104806303ed 0x35566aa879c9f43 0x10e27d8d0cd0f19)) (q (w 0x14a43c34fb5872e 0x1ae45648fc38f2e 0x4d40a381450f02 0x3e5a7d8c6df1f62) (w 0x365c63282970526 0x4fc0a487290f02 0x118c3c68fb1026a 0xdd48584f978e0a))) (q (q (w 0x10c3c3806300f2 0xdd63c88785157a 0x1e0415d8f731849 0x3e5c35c8375217e) (w 0x4d47d8870508c6 0x35da1bac705168a 0x275a0b6c16d090e 0x1e721e0c2eb0782)) (q (w 0x28e47074c2586ea 0x3e5e89c8de49c1f 0x396a7d8c49d0f39 0x1e147d88be302ce) (w 0x246c3944e5b8f22 0x1e727fac369184a 0x544457500ba166 0x402e5f1900aa023)))) (q (q (q (w 0x1e722c1c5830f39 0x160c84d81fb0566 0x160e3c08c250f22 0x346280bc8e90651) (w 0xca45f1910f0b06 0x1e5c411852d0f2a 0x41163c887850a52 0x2c9c3c58dc51739)) (q (w 0x18dc8228463089e 0xda43198e910c0a 0x1e4441186df202e 0xca45f18c250f0a) (w 0x1e5c72d855b0d72 0x402c39487870a52 0x118c5494b279f62 0x3ca80bcb270f3a))) (q (q (w 0x143c5195045889e 0x443c78989f90b9e 0x27e6231849d02d2 0x118c24e8be30925) (w 0x160c3ca4f138f3a 0x1e4c31b852d1a32 0x42ec17b86050f2e 0x18cc6e28ff51d22)) (q (w 0x58c36f8be31342 0x1e1c61283c51e26 0x396c2ad86b9093a 0x27e43c0900b0e52) (w 0x1e745938463175a 0x160e3c88785202e 0x12743bf8fb517f1 0x2c9c231900b0e52)))))) (q (q (q (q (q (w 0x27e62c183690f3a 0x2a4624e8a9122a9 0x1e4a4fccefb13f1 0x8144514bf9893e) (w 0x396e24e887c9b8b 0x7a2789cdc50fce 0x1adc2cd8e331eee 0x2b2c35b8dc503d3)) (q (w 0x15b42cd84b30afe 0x145c53944b38b36 0x37161028ad09597 0x3ed60cb892d0a2e) (w 0x274e7da82cf13a5 0x54719859b12bd 0x26cc15a86a09feb 0x15bc7fa80751f7e))) (q (q (w 0x1f9c4e9836916b2 0x3ed416882cf1002 0x95c2208459089a 0x2d662cd8d1293a7) (w 0x29cc28b89d30b9d 0x371449649d38a2e 0x145c0cb84590e1a 0x238a496c5170b9e)) (q (w 0xaac7194a73832a 0x85c68988a303d2 0x174c0cb818f032a 0x8144d241e98a2e) (w 0x256c0f489990a36 0x4d428b8257093a 0x8145ac85d483d3 0x257a0f4cd0f03d2)))) (q (q (q (w 0x22ea5acc0150ba2 0x65c1028d070566 0x37160f48d138a2e 0x2212744c2051d11) (w 0x2b3c5614b5996b2 0x2b3e6898d0e9587 0x12ca689cd13195d 0x172c12b82d305a2)) (q (w 0x344c7448517159e 0x1524247846a8967 0x2d94443448f85c2 0x123c62d829f02de) (w 0x6542e785cb077e 0x8545f08517031e 0x12cc496825712b6 0x1a9c2d88946891f))) (q (q (w 0x63c0e68032910f 0x3c4c295864a98b7 0x2c0088015221a 0x344e23e8517159e) (w 0x27ec48289c7171d 0x173c2e583bf1a26 0x15220cbc517032e 0x65c2358345040a)) (q (w 0x12cc2e785cb077e 0xaca0cbc517125a 0x9412c446b841e 0x3eec461402584b6) (w 0x4481087e684b3 0x4d474344b38016 0xa4c009492d981a 0x271e00a89d7051a))))) (q (q (q (q (w 0x24b45648e871c35 0x10c8af492d826a 0x275e10f8b7305e2 0x2b2606380751dc5) (w 0x1c4c56480a1138d 0x28600a89d708a2 0x87c28a83450a91 0x1c6405080f4938f)) (q (w 0x7a409a8fdf138e 0x4194071837517c2 0x28649686ff125a 0x24b61468293001d) (w 0xc403b4ac98582 0x2c01f89d71e32 0x7a407a8ac90cf6 0x2f8410f89c706ea))) (q (q (w 0x41947ef871901c6 0x3c02018c0a1026a 0x87e10f82c121be 0x271e3b4813f002d) (w 0x271c86f88fb0011 0x4d410f8113014a 0xc47a684590142 0x38c1ba8be103d2)) (q (w 0x87c49682ba843f 0xdd45f081e9026a 0x2ce210fd09f01c6 0x8444618c0d0086) (w 0xbc44618b731186 0x119423380a10966 0x128210fc21f0062 0x84403f492d8466)))) (q (q (q (w 0x230c6068b730086 0x87c39882f1026a 0x275e018846508ce 0x192259ccc651a71) (w 0x2ce456482c121be 0x2f8484f837503d2 0x4d410f89d701c6 0xc648680310142)) (q (w 0x323a050c4df12a9 0x249c84381e99732 0x4d46b28259026a 0x96618a8c4a843f) (w 0x47c4e880751db9 0x275e08f80f5089a 0x275c3868ced1655 0x3d422d845f0e32))) (q (q (w 0x275e08f81351516 0x275c23190871819 0x83c30a49d7823e 0x2bcc59cc2bd1593) (w 0x451c0184c4b826a 0x9c45234d1388c6 0x3b4c6cb82251726 0x1d43a087b51076)) (q (w 0x2e4c45e86c6948f 0x22f632f86751b4e 0x384a6accd590f55 0x22f41f98d23051e) (w 0x9c46ac8def0c56 0x359415e82bb0382 0x1d409a8a47124e 0x3e407183750172))))))) (q (q (q (q (q (q (w 0x11646258d131ab3 0x2122689c9d708c6 0x202c795852916ba 0x210c3e382f12026) (w 0x2dcc5844da78fce 0x14a42968f630f9e 0x3a263e587bf0f82 0x119c6898f931b4d)) (q (w 0x3bd26d3c46308ca 0x1f2c3e382f11d12 0x312c6898da70f7e 0x119c22c846508c6) (w 0x3bd423c90ac88cb 0x4d46068af30f8e 0x2aa3e5c46508c6 0x4d48b88d971986))) (q (q (w 0x118c4eb821f08ca 0x275e06b8c34843f 0x331c23c8aa70ed1 0x30d623c81351276) (w 0x2bcc3e59013028e 0x118c232821f181a 0x1e2232c709043f 0x4d424b832300c6)) (q (w 0x40dc801849d13a2 0x400c386871919da 0x119438c8905206e 0x87c386900308b6) (w 0x12743818b8e8647 0x1c3438c844d08be 0x2dea232ce23043e 0x155c39183eb0ade)))) (q (q (q (w 0x197c3478dcd1726 0x2a6c6f7862b0c4e 0x2e43838225171e 0x388c23280f900ea) (w 0xc8c0718375026a 0x1b6410f844d0e26 0x4d46b24465843e 0x30ea191c3230f97)) (q (w 0x1c52482c479026a 0x87c23283231f02 0xc8e5b38998843f 0xc8c149828d1439) (w 0xc8e10f81351332 0x123c6488bb50579 0x11945cc8e0088cb 0xdd422d88b30b1a))) (q (q (w 0x87c1918b1301c6 0x90c0c44375826a 0x4d471182df11ca 0x123e50f851e88cb) (w 0x1634247893d08c9 0x11458681bb0532 0x380471184171a6e 0x116c24e821f026a)) (q (w 0x327472340458646 0x88428f8465831a 0x94c7f0448f8322 0x123a50ec19104a2) (w 0x287406182df1a6e 0x239418f8fcf0192 0x1141ba8e23082e 0x4d410f8323093a))))) (q (q (q (q (w 0x123e49e818a808b 0x2492121c0070485 0x32c4c48c1700ca 0x90c247800d114a) (w 0x105c472831f161a 0x1140ca8e2305be 0x127410f813506ea 0x12c2022c32308b6)) (q (w 0x1222121c0451e8e 0x1c0c03a82bb051a 0x113424e82e9171e 0x4d4710819308be) (w 0x90c02284b1043e 0x1161918e230646 0x87c24e8e6b1c45 0x2442b64193808a))) (q (q (w 0xf0c1298973015a 0x2b64fc87048123 0x35544f742438f1a 0x30540dd84248647) (w 0x166c7138c6f0b12 0x116e05f90a286eb 0xe9c1788b0b0f39 0x121419d835b08b6)) (q (w 0x1d243c78de71496 0x1e443c28c250f06 0x127c572832306d2 0x2a1456182f0874f) (w 0x127c572859b0a12 0x1226173863088b7 0x116c2d5897509aa 0xf1c1bf8db50ade)))) (q (q (q (w 0x19c4339891d1122 0xdd43cd892f074e 0x1e142cd849f0e86 0x11f419183690f22) (w 0x15dc57c88e686eb 0xe9e284859314ea 0x14a43cb837505f1 0x21fa121c2430efe)) (q (w 0xe4c3b78db519ee 0x42c457284db05e2 0x127c3a88897037e 0xbcc17b87930b36) (w 0xda43c887850486 0x236c83642438646 0xbde4428bb11802 0x66a17cc2111da9))) (q (q (w 0x33243b443239a7a 0x13fa1bac06500ce 0x204c2e08a210522 0xc9c27a856f0936) (w 0x1a3c2168c531e52 0x20241c285d30cca 0xb841bc448f88ee 0x383c60c84c1222e)) (q (w 0x7dc317807b0086 0x66c5d4807703ea 0x34f423c8da519ba 0x11cc2e985c300c6) (w 0x163c048810080ef 0xb8451c8b210186 0x3054260837905d6 0x17042e1897d08e6)))))) (q (q (q (q (q (w 0x43f4135458f8ba6 0x94c586426b8196 0x1ea076c3c301da 0x7dc0f28c190b1e) (w 0x34f44be8ba903ea 0x10c064826b0b86 0x18c52180ed020e 0x3b60a985d30b82)) (q (w 0x174c0768ba10e49 0xba4257911481db 0x94e3ec8026820f 0x3b44580846b2101) (w 0x333c239814f08ee 0x27045cc877c84d7 0x35443dd42e998ca 0xf0e3ce86fd1102))) (q (q (w 0xafc0e484d105e6 0x2ee46f081a7040e 0x9ac39282e90ba6 0x3c7423c80e306d2) (w 0x22f45c9883a895f 0x2e46f7862b0cbe 0x9c478d8fc30dfa 0x2f6c106820f1a46)) (q (w 0x26ac15e90671b2e 0xba44938f1d095e 0x38c1b4826b0e4a 0xba623b847308f2) (w 0x12be5bc8c651591 0x12bc2c7c9271545 0x11dc6cb8b790382 0x3db45cc8614895f)))) (q (q (q (w 0x1b62317c7ed10a6 0x249c3178aa31822 0x9ac23b85d3095e 0x18aa257c47905d2) (w 0x2e45238def117a 0x83c78d8fc31602 0x9c41478d23041a 0x38c1b482bd0576)) (q (w 0x163a317c0e700ea 0x365c8b38295852a 0x3db4580458f88ee 0x38c14a829f10a6) (w 0x18bc2c785d30fda 0x47c23b847908e6 0x9ac17484af01ce 0x37ba135c26b0576))) (q (q (w 0xa563c687ab0172 0x1e942fa8acf1385 0x1e9433689c2853f 0x1ecc57387b485d3) (w 0xa7c128852d0a52 0xa7e3dd87a505d2 0x245c3388ab9172d 0x384a174c6670c52)) (q (w 0x12be4248a050cd6 0x163e62c898d1e51 0xd341aa893108fd 0x22041f882e9085a) (w 0x2814335877d0522 0x14b443a852910f6 0x12bc8444629870a 0x110473444af8a52))))) (q (q (q (q (w 0x11e431487250296 0x18a623b8473109e 0x21ec502866b0ef9 0x11dc3148f1d0a52) (w 0x11dc4208479030e 0x39541018bc48c53 0x11e42e980631b4a 0x1bf4314881a8c5f)) (q (w 0x19b45db89aa8c53 0x1bd437b8a050a12 0x29ba332c52d0a52 0x13641598a2d094a) (w 0x19362f4864c8ccf 0x1c7c28888cf1dfd 0x1292381c5291d4e 0x7dc0f98e4b03a2))) (q (q (w 0x11dc3818c868e87 0x126c2c74703921a 0x3a9c41d87971962 0x11e40c384770a52) (w 0x2d2474e84a48f23 0x1e440ce81f9099a 0x79c2e585cf0b6e 0x1c0c79b84770ba6)) (q (w 0xa6414882710516 0x18c11044cd921a 0x243438184cd0336 0x133614c829104d6) (w 0x41a333cd830ccd 0x199c102916b1b76 0x19941488299099a 0xa7c23c84770ba6)))) (q (q (q (w 0xfc47b744cd8c52 0x14b44a390890f2a 0xc640a58fcf015e 0x445455482f316ca) (w 0x2b9c29e84a50996 0x9f44948251176e 0x11e42e982051546 0x704239827108ee)) (q (w 0x4a40578a7a8633 0xba4216834d06aa 0x212441d8ff9070a 0x11dc23984790a52) (w 0x11040a9806305d3 0x238a1a6c92908d2 0x6c44958ef10bfa 0xc641a6829d0196))) (q (q (w 0x321a18cc26b0382 0xa1c1a6c1b10e86 0x340427c88e2885b 0x10b414e8f0f1846) (w 0x1c0e1358479121a 0x1e460f984f92251 0x258a1d9c3b3073d 0x1fb62e982df09e2)) (q (w 0x1194452c0c30131 0x147c3c881b30fda 0x6540c88479096a 0x4a40a5907e88cb) (w 0x2ddc4b1451f83e2 0x49464e8fcf1e32 0x147c71c81f51d1a 0x64423c85d3096a)))))))) (q (q (q (q (q (q (q (w 0x147e23984a51bf2 0x147c091811320fd 0x11941598d71114a 0x9245db824f0766) (w 0x1c0c0cc892904a2 0x11e40c384770632 0xa7c23b84cd0cca 0x1a3415241138c52)) (q (w 0x9c331867109ea 0x9e1f883851bce 0x66a0ccc24f0659 0x18c7d081990c5e) (w 0x1104013905b0e1e 0x11dc404880f096a 0x202c3ed87d90eba 0x2d3a0ccc47304d6))) (q (q (w 0x1c3c065892b0296 0x24a438181c1053a 0x11e40c388190332 0x1104247419984d6) (w 0xadc7538639165a 0x2c8c82d86c303fa 0x203c239851b0c5e 0x205413587c10fb6)) (q (w 0xa443c3870f159e 0x1ba40cc8e370516 0x61c14f86290226 0x1292089c27108f2) (w 0x7047878c2303b6 0xa7e49c8e048333 0x7346dd81071bfd 0x174c0cc8997055a)))) (q (q (q (w 0x35e44ee42a588f2 0x16242528a1b03aa 0x11e423b85d30c8a 0x44e152811283ab) (w 0x151c0ea8d0f0df9 0x13846fb42a58dd2 0xc662e985c31742 0x37dc5548e630a8d)) (q (w 0xc647af85850b6a 0xc6637386e90ba6 0xb9c88a8b370949 0x11e42e988e30b1a) (w 0x2f6c37a43b3849a 0xcae1c286630656 0x255c1d984dd0a8d 0xaac19584410b9a))) (q (q (w 0x1bc437783191a46 0x1bf415286eb0dda 0x44c1358af30dd2 0xa9623b847908e6) (w 0x19c448e8355172d 0xc661c284810cc6 0x1a5c16d852d02f9 0xbd43ba82dd0c1e)) (q (w 0x1a345cb8db70aa6 0xe142d484b5123a 0xb6e222844306d2 0x35b44a98e2f10f5) (w 0x3e8413142dd86b6 0x2c8c5548f351b76 0x25f423984790b86 0x3c9a195c35b0ba6))))) (q (q (q (q (w 0x2ccc19584d909c2 0x3df424285d105ba 0xc6422082db0ce2 0x1ff41b48477096a) (w 0x26aa16dc93908f2 0x12945ad83198cd6 0x75460a84d92082 0x20ea0eac47908ee)) (q (w 0x75423b884905b6 0x2d6c25242db88e6 0xd560318a428657 0x3b216dc52905b5) (w 0x174c4be815300ee 0x254c2c28aa080ef 0x17042e18b8b0a52 0x174c25a82db07d6))) (q (q (w 0x161414f40ed83aa 0x12940339156853f 0x2e2c7558d05141e 0xa7c40d42db88f2) (w 0x3a9c1a09118853f 0x25f414f85c11646 0x75407682db0fb6 0x1a345be40ed8ba6)) (q (w 0x198c33884f50556 0x2b9c22088130902 0x12946d141d58b9a 0x2f7c0ea429f8cd6) (w 0x14d440a8acf053e 0x20641c283f11036 0x202440587c11e42 0xda4135847708e6)))) (q (q (q (w 0x6545ef42db88f2 0x351c67486868683 0x174c26a853d0b62 0x3fc405783ca8767) (w 0xecc265911505e6 0x19c4339891d1122 0x1ff41b485d30902 0xfc439d43b388f2)) (q (w 0xb6c23c83690766 0x3b1c25287fd01da 0x110415582310496 0xb6c1a085cd0b96) (w 0x11cc14f87fd01da 0x2a420e424b88f2 0xbc73b80fd020a 0x3240d98dcb09a6))) (q (q (w 0x11cc25284790ba6 0x290c746861a805f 0x2640f581f1073e 0x30c04f8231055a) (w 0x174c0178ca11206 0xa7c076896f08ee 0x1d2a017c4a508f2 0x37e21d9c18d1366)) (q (w 0x8c41d981b31f06 0xd0412585cb0556 0x25bc13585d3005e 0x11e414f80ed0ffa) (w 0x6cc64f402f894a 0x92e003800b0012 0x92c65089391b7d 0x174c2528107005e)))))) (q (q (q (q (q (w 0xbe5ed8479053e 0x38f40d9860b0949 0x66a1a0c5d300ce 0x5fc87589391a92) (w 0x41c89481a70fda 0xbc1a08bdb094a 0x11e42e984b501da 0x1884402402f92de)) (q (w 0x1fb45c882ad1272 0x25bc66c817f05c2 0x69c0d990eb026a 0x11e42528107096a) (w 0x2a6409440ed8ba6 0x1294076896b1c96 0xbc09a84790ba6 0x4d466e40ed97b6))) (q (q (w 0x3364674867a8683 0xd044cc80630422 0x41c15681cd1bfe 0x3b414f8bdb094a) (w 0xa944b7802f026a 0x9ac23984790ba6 0x14ec03d402f8226 0x2d7483f80ed94fe)) (q (w 0x1c3c4cc80630422 0x11cc23c84770ba6 0xcb2152c13504d6 0x5243a943b3814a) (w 0x3694232c0170ed2 0xa92247c1b303e2 0x3a32152c13519ba 0x4a407e806703da)))) (q (q (q (w 0x49c0648c42899b 0x52c05284cd0186 0x11cc0ee87e70e2a 0xb3c470890289eb) (w 0x3240c281810a3f 0x6122a9c1dd0186 0x13340f88e4b013e 0x1c92266c4790252)) (q (w 0x3a3408187891576 0x16367ab86908207 0x126c55d8f290882 0x40c0f58ca10e4a) (w 0x13d42e987071ade 0x541528553053e 0x7740a5867b013e 0xbc23c81870226))) (q (q (w 0x1c140a584770e26 0x40e0a581130ffa 0x154c14f81dd099a 0x3ca2152c4790226) (w 0x5f4241861b9912 0x43c55d867d0882 0x1c2c3828d6f0e4a 0x6423c81870e02)) (q (w 0x13d40a5813509e6 0x54c110800503c2 0x19c0d981f7032a 0xbc3fe826b0322) (w 0x52c38384b50226 0x11dc0a58713005e 0x20e4152883a821f 0x3c4407384770a52))))) (q (q (q (q (w 0x281418c44f5823e 0x14a441c883b0633 0x154c66884cc8c43 0x188441d866b03ba) (w 0x39c08985291072 0x11dc08f8f1108f2 0x2d740768e38899b 0x14a441c883b0422)) (q (w 0x3c4423b84790ba6 0x11cc0318153023e 0x12141f8857481db 0x18ac31386750d1e) (w 0xcfc5914553844a 0x154c465883f182a 0x20d425a81f9033a 0x1f143f188330eca))) (q (q (w 0x41743c587a9044a 0x20e429686c706c6 0x20c407685291076 0x44c3fe802f030e) (w 0x47c788826b01ce 0x15d623b847908e6 0x49c64e809f0d59 0x1f8c266857500ce)) (q (w 0x20ec41c866b0c42 0x39c08980ed0a52 0x11e423b811f1e22 0x15d408784f4899b) (w 0x3b431084cd024a 0x39c23b811f1e22 0x40c38e40ed88f2 0x14b4073810f0296)))) (q (q (q (w 0x1c3c0a585290e3e 0xc6438f41038296 0x1c3c29685290e3a 0x11e423b8103021f) (w 0xbdc2e141038296 0x2aec46584c10e46 0x11a438e85531352 0x894392810f0a5a)) (q (w 0x1c0438687051ade 0x1c3c38387170e12 0x61c2e984b50e32 0x32c468e44cd833a) (w 0x170c1108ea70982 0x1332110c5d3182a 0x9ac08987fd08ee 0x4d423c80e7005e))) (q (q (w 0x40c0fa81f90296 0x11cc0a58715024a 0x305417b81168207 0x422423480a509b2) (w 0x1f9c4058843095e 0x42244d4846885ef 0x40227ac80b095e 0x49c23480a516c6)) (q (w 0x163c0ce81f9095e 0x1c54405849b094a 0x3b4081884f0f1a 0x1eac23b8479030e) (w 0x11cc3fe8657005e 0x13d413580e70226 0x11e4239826b109e 0x11dc38a82f708ee))))))) (q (q (q (q (w 0x39c135811308e6 0x88217bc10308f2 0x18ac32f8b9307d6 0x11a227ac0af04be) (w 0x154e120824d1c9a 0x27404c8f23073d 0x26623c84770186 0x1940f781851941)) (q (w 0xe7e23c85d300ce 0x26fc094819d09e9 0x11dc04c839f03f2 0x40c0768479030e) (w 0x44c01787fd0aa6 0x7e204cc26b01ce 0x1ff423c8477099a 0xbdc073802f0226))) (q (q (w 0x133613584731332 0x35bc1ae864d0909 0x1c3c38b87010e16 0x126c79486910cea) (w 0x334426681ef1942 0x9ac23985d31332 0x39c017818701da 0x133617b810308f2)) (q (w 0x40407e82591559 0x49c0f7839f013a 0x339a0f7c5d300ce 0x14a40f38ebf0a7a) (w 0x132c279850118ae 0xfc424d89471032 0x197c3478b931e52 0xf34315862705e6)))) (q (w 0x67409480af04be 0x133404c81ef03f2 0x44c23b85d3044a 0xbc0c380ed070a) (w 0xbdc081847901ce 0x133 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3320711202731244797958),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,11438305440069220491314),(19,1349351631349510899553809200360296665841942560),(21,114910240563337),(22,8264862008383634546712),(23,8523400167585724915736),(24,9335137991967364071457),(25,1035927981665894568),(27,129208119910464),(30,1188999232510689289),(34,9335047882586253582369),(37,11812520075),(44,23576488605835282576695302),(46,111062084100235),(56,65288783350142316842197135),(57,968361341193633816),(58,139102583791803),(59,616561545148385094716445892753),(62,4990047234383469608629616620806231),(65,84628054252200188509888531),(67,504458137135497232),(68,513446645296685062),(69,30226576958603994689978374),(72,9076901590429089308786),(76,38385981793913219273713953512027021367),(80,9335174024612338540658),(81,869294244556415123),(85,810735904394248338),(86,15100985398),(88,1139531112986681492),(89,135801901146166),(93,14351864157160289329175),(94,12987052816778924777545),(110,9150553421901131235448),(113,1581239),(118,8523400152192159473754),(119,1121525515335147634),(121,121510666362994),(122,1008893188419813409),(124,14362001441),(129,69823694055768670749196403),(131,1108012517295931606),(135,1040451375052783772),(136,1139540463063883979),(137,8523400166486213287960),(152,67103315962349363724951686),(171,1013430876934234265),(173,76472970819351583290286225),(178,12953297041),(182,68917073743771113484394641),(185,1013426478417846350),(187,80273610948643),(189,136905372598441),(190,194620672491619),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,14362820694),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(201,9335065932719696273441),(203,139104395567159),(204,8523400167587470188659),(205,1026919682631073934),(207,213858635800582),(208,161635054706694),(212,1107986124989735047),(214,5111776358256927579784468160151687),(218,614092617278932527195813494919),(219,38219645775040219372098202912975749134),(220,1107986125526737046),(229,128102769434758),(233,1121499123901980838),(234,344406301666384903774000365377226344611872),(239,1058448729051324530),(240,1053944578930204810),(242,130304208887976),(244,58337312398979500560556062),(247,38385981811246495480814119856230236303),(268,106114214764697),(271,1139532211961094177),(272,2776757235180750010907695304252860953148055696),(276,5050929125818863023243814822477969),(279,100617462112370),(281,102816485367922),(282,99517816004722),(283,106665178488971),(284,102816619585650),(285,100617327632498),(286,102815746908274),(287,837769598330101906),(288,837769598330101875),(289,4766908530817115286564888622915607),(290,15503646784),(291,837769598262763635),(293,72846304054463143951458439),(297,156547503123621811077211596800599508926496),(298,9002839869819446337689),(300,1108012516490420390),(305,131956428898385),(309,1040454122422394995),(317,9187564043226246914162),(320,1121523866068074662),(321,9187564043223428407410),(322,14967038066),(330,6288101630491383426676629151612953),(335,1085494518151979123),(338,2687559700233827574527751443437012793378627608),(339,999899733798363233),(343,5132063720829625326867595944067266),(344,3178554),(345,1139543212648333488),(346,105563720744993),(365,5030609577408278456367616650493984),(366,9298280471036326322257),(372,41210936199806888881688143795814326351),(374,76473708761182573151494313),(375,1139531116678127810),(379,4685788793202297274623285340823648),(380,1121528813870227601),(381,9335174030106943537182),(383,9076798001593365766279),(384,8560329705973458714759),(386,117661167575174),(387,1112507318883901574),(392,123159598211216),(396,8892389116448660439220),(398,626472924107896624986210189426),(401,1049464069583896718),(402,8855301933380123099169),(404,15436529718),(405,75264192582700590867849331),(406,86321931649169),(409,128657693294795),(410,119860459298954),(411,579423041886100378984556101747),(414,72846525428928118129041574),(415,9187564045425673085095),(416,99516339658785),(422,4685801186506960475573992893513843),(426,87421443293329),(430,12986944727088460570656),(431,9187564038827596390553),(434,15772180667),(436,14362787926),(439,76171514199766513923522731),(440,1108012515215155369),(442,8265006123571307733025),(448,56826525286097205461726660409856114694),(451,1121530463204991160),(453,12470512453668838203410),(455,118211795902578),(457,120410819158130),(459,120410953375858),(461,118211661160562),(462,120410684416114),(463,8523400162088167030927),(464,981902380739747986),(465,131951999467550),(466,981901281160478835),(467,626472924403062544564542259314),(470,247616118186611489771324874758),(473,99516339658897),(474,1139534415481446611),(477,1135043461982658740),(480,564567458924853888509690454166),(481,623996740063656299680726966342),(486,26297162157928486757777430),(487,9187577556224219463794),(489,119861331779735),(491,8523413693229826498733),(492,1053962171182604319),(494,41210814433556603670356409465697288326),(495,1008911879848984609),(498,972895731106496662),(512,9076798001594171072659),(516,9187505488733838868674),(520,76473229087284363452235929),(522,626472923923402159352547131552),(528,1117015867454570648),(529,76473708761182572614697112),(530,819754099772031030),(531,5030646715912979893412611723821206),(534,38386083319865020289702639076946157683),(537,389329552765864932019075665589778470084630),(539,1058469622188753101),(543,12885827648),(547,1139532216458084546),(548,68917073748280761432686706),(549,1058470171877269673),(553,986405427121201305),(557,626470506330044372023168745586),(560,616563056637872157411526312093),(562,67706930105748257946779681),(564,1080969475833340048),(565,1139543212648333505),(566,1080987616432873584),(579,15101321425),(580,8671014676764995264626),(582,69823878811474970180681896),(583,314458129313475187757675505992000907329569),(590,16980386015),(591,129208120270962),(592,74962403881174953736159346),(593,1112518315006836906),(594,15705333875),(599,69823731205992235309727823),(600,864778000343892001),(601,8265019652512937033761),(607,16913399887),(610,337599158784320571014081312101531881881714),(615,9335169526511208890573),(619,1621357445551800392),(625,616563961856321681208038318158),(628,40047618319541880326771391138073092241),(630,1080992019110232232),(631,9150670557827942711496),(632,1117024664621220008),(635,1139539913576513739),(638,16107700288),(639,1058470170803470504),(642,1085496717980573866),(649,1058458625931321514),(653,139101979648157),(654,1135039063399415980),(655,72846451619416779233771654),(656,76171514199766513923891408),(657,1135039063399170220),(664,1819515829223211086),(666,36574175444400737622622240),(667,1017933924591100018),(668,864778000343506977),(669,22473275233662866215330212218812541983297851711630),(671,8892371100398601560178),(672,8892389116445841531050),(675,131951596527640),(679,616566985868110800644585398387),(683,13651113095329869389874),(685,819734300642762767),(686,76473708761182573486997698),(687,1139544861915766955),(688,9187537010630480781426),(689,124808731189362),(690,1108019663920054386),(691,1108019663919792242),(692,1108019662846050418),(693,139103322202322),(694,1108009767241400434),(696,13872496542212319518776),(697,113652751966364216383438932),(699,139104933027954),(700,136905641074802),(701,136905640812658),(702,8043645194136902647841),(703,139104664068210),(704,623996741871657937073822146674),(705,1013409982253293622),(708,75264709154589450182508717),(709,123708011643025),(710,1670888794243072032),(712,1135043461982617780),(713,16712130674),(717,16577781874),(718,16577650802),(719,16577388658),(723,9150697576126098096243),(726,616563056637872149712663191697),(729,12550840434),(733,131957033476281),(738,1139547611097399374),(740,824242854582894678),(744,136904701403248),(747,1751936541212688390),(748,4464580488031405129753),(749,1769950939722170374),(750,13872496542762679066649),(751,76171477306278366571667608),(752,6711361570),(753,26039058466),(754,1823994135250616326),(755,1842008533760098310),(756,27448344610),(757,3449143),(758,3481959),(759,3514655),(760,3547423),(762,837768498281513018),(763,3481873),(766,130307631538349),(767,3514649),(768,3547417),(769,222108194234374),(770,3383583),(772,1544770410074472480),(773,129205166981262),(774,19797934114),(775,3187043),(776,1004403884255551623),(777,3186983),(778,16107372568),(779,14899667058),(780,3689767698990916763714),(781,106691946773530774965018679),(784,8523377664432404119631),(785,9298244509318241542320),(786,2892087),(790,3547447),(792,8671014676764995158130),(793,963870386419859479),(794,80273610948675),(800,3547457),(801,14942313105852063088706),(802,1121528813870252205),(803,80273610948709),(804,711649014735487006),(805,1035908187906162790),(807,12618009843415447429145),(808,1139539913509396685),(809,3383631),(811,9150593972441799458873),(812,1544785255830536266),(813,284755528881373903497283764246),(815,3514711),(819,626472924587557008548333748339),(820,1932094823784398922),(821,1085496718316454057),(822,1139543209359646889),(823,1013416029836214296),(826,3514721),(827,1080944184179867760),(829,85771705991302),(832,1053944578527314058),(833,504460889471647778),(836,1053922586415644778),(837,15705358563),(838,3383667),(839,3416435),(844,35365286531782856464203842),(845,73752813929218680074698866),(846,9335061408229549531232),(848,36574286124867380379582496),(849,129207717552333),(852,69823509818040105039192202),(853,74357940935341041421811826),(854,455612715245090992391564951686),(855,986375740105891990),(859,1026919683100868776),(866,1085494517749383337),(869,596755109204125761569277878303),(873,126454038388760),(878,684627416971264024),(892,15436283928),(893,1117015863091470423),(904,54408008319311277428695055),(912,123709487775768),(915,139104395993293),(923,229),(926,131956831666206),(929,69823694294468798191026291),(933,819735405792378934),(935,837749804301860922),(936,1058472919313989746),(937,864771402066083904),(940,4464634531228745654297),(941,139102986608754),(943,80273610948686),(944,1013431422797717534),(945,995394484165582994),(947,981883686357368922),(948,1008886590141939808),(949,1085496715295563834),(950,1108009767979884658),(951,1108009767442727026),(953,9298244509318174605513),(954,117269494288334069109948482),(955,616566985868110797346587410584),(956,1022417731398590602),(958,138550546104488),(972,1008889883777048600),(979,9150593984536695742522),(984,76473708666583888547807384),(987,1040433231030558870),(996,8265127751547974066200),(997,12953198625),(998,15436611648),(1001,549710363109187390623024554008),(1021,9187347830307059146785),(1022,1040432681274564761),(1035,1017933926738837618),(1038,931005870987166365753912754266),(1040,12618117935304398225478),(1041,72846193360510994301034649),(1045,67707778682950510058922008),(1052,15705260122),(1054,67706967183888381087309848),(1061,8855256894083166822423),(1064,1884239),(1065,1108014166496166057),(1067,1080980472493310064),(1068,1116971880478400527),(1069,76473708756678421217902707),(1071,1116991675178483832),(1073,8228090130621636223126),(1076,56829040619362911808916063675453464631),(1077,16644882552),(1080,132503433453707),(1083,76473450448213247832637600),(1086,15503966322),(1087,134702188298408),(1089,1884273),(1090,1026942225639678146),(1091,15939103901042480971832),(1092,9150666047626010296409),(1093,1117012566838853752),(1094,1950155949793017888),(1095,19647110820264355939139598),(1096,3449209),(1097,1008911880251097121),(1098,1008908577555570719),(1099,1058473471284658290),(1100,8412692696941886718105),(1101,26599578134303431016497166),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1104,29319845682366284872990737),(1105,1139543212715163824),(1107,16711925874),(1108,15772115122),(1109,15839617219),(1110,614092617278932528298211213510),(1111,8412728727937257570461),(1112,990879889489076371),(1113,123708011618457),(1114,12550561906),(1115,1008893184392781883),(1116,1008928926506680379),(1117,1917158),(1119,8634085138375918829601),(1120,127005942538416),(1121,1008911880251637793),(1122,7158178972145177116786),(1123,123705729663121),(1124,118209782210702),(1125,11437526296992653131814),(1126,76171477328791963507769458),(1128,132506923147403),(1129,10551974489564368805902),(1130,73752813929218680276041842),(1131,139104596893867),(1132,1013431426891644992),(1134,127558852821175),(1135,9187586566722344992951),(1136,1139543212648317130),(1140,15503966423),(1141,999917325514956953),(1142,963850593868234838),(1143,14351864159359312584710),(1144,118208238706841),(1145,1134994527070838918),(1146,8671010166015588909170),(1147,2892097),(1148,1445708812874547232),(1149,1085473625417785504),(1150,8892344075504450085024),(1151,1139534411521564820),(1152,1008927827263987808),(1153,138548264124550),(1154,118208171499553),(1155,8043645190834743615543),(1156,127005875372202),(1157,139103322202307),(1158,2072805),(1159,1121520566123511922),(1160,3383607),(1161,2810167),(1162,1139531664017686696),(1163,3449175),(1164,12654858277971051143182),(1165,26599578080260235488075790),(1166,3383639),(1167,3088727),(1168,16926990841650492131688462),(1169,215418191410521430734661664782),(1171,12953428128),(1172,139102986379445),(1173,127005875388566),(1174,614092012594585221007221891186),(1175,9150593984536427307062),(1177,1139534415481290912),(1178,14315123807345938333762),(1179,16107421726),(1180,1532077),(1181,122056529404043),(1182,999887088878035091),(1183,1139547609419415666),(1184,129205167063206),(1185,9076766450004876509330),(1186,1108007568553828502),(1187,16644915320),(1188,16174817464),(1189,76473745596093685287944306),(1190,1062978720179241074),(1191,8302030243596516327454),(1192,1135044010933280880),(1193,1135044010932306022),(1194,1139547610493419634),(1196,1108018014988058793),(1197,132504104575136),(1198,123708011520153),(1199,139103657549970),(1200,9187564038826120192169),(1201,135255501070438),(1202,127005875323022),(1203,15436333086),(1204,15704768542),(1205,135255433961638),(1206,136904835317790),(1207,1532043),(1208,15436791894),(1211,102816149545099),(1212,9150670557827942449320),(1213,123709756276893),(1215,132505715417264),(1216,76171182131347190468714668),(1217,1116994424628682904),(1218,118208171581593),(1219,1112507316132094105),(1220,1116998273120780461),(1221,9076770979995400265878),(1223,14899962051),(1224,9113718516837315248285),(1225,1135037413930401964),(1226,75264709168092000109895850),(1227,12550873269),(1228,1008911880117420065),(1229,450396248902615046),(1230,135797739929686),(1231,999901932284960910),(1232,1116998272919207993),(1233,15436898419),(1234,8892393616199057277072),(1235,9298240006267967586477),(1236,1139543212648317098),(1237,1058465771280498856),(1238,626470506330017337229587062898),(1239,7084369466306188484638),(1240,76473229073770815791227074),(1242,999899733328912537),(1243,1139547611030438069),(1244,135800424751254),(1245,1139532766213980317),(1246,1053941280395296847),(1247,11409891470),(1248,106114483200153),(1249,131953878229050),(1250,3689646084755191750662),(1251,67705232996282978609143839),(1252,12953452601),(1253,131947905556497),(1254,123708011438230),(1255,1396207697464320022),(1256,864778000343957537),(1257,9335137989215363416119),(1258,68917073748282960992985282),(1259,8265109706363072757856),(1260,68917073752784360053121169),(1261,8523422703179806687382),(1263,8412728726839155589314),(1264,1139534414742806685),(1265,4990037331166419951307432337694870),(1266,9187505493132019597506),(1267,1085495068646187153),(1268,9298280544710786883699),(1269,13872496542762007986201),(1270,995415927058309184),(1272,8302034751047320739985),(1273,15101321372),(1274,71335294367430789385699442),(1275,999899733328912531),(1277,8892357587952331268290),(1278,76171514222283411542409331),(1279,999917325514956935),(1280,1013431976446238880),(1281,5030631860934739919242770175426704),(1282,132506923516077),(1283,1013431976714641568),(1284,5050929130654898397141053784522866),(1285,123709957595281),(1286,123705729622155),(1287,119311374540934),(1288,12987016787981636984849),(1289,12550856818),(1290,1058467972988494029),(1291,1139539913240961229),(1292,596758433233301074223644999712),(1293,15772115083),(1295,129203757637771),(1296,1121531563521802409),(1297,1107986125795041427),(1298,1108012515953549478),(1299,5132014198391834065817773072973981),(1300,12618117929805699014681),(1301,7674741838960152158350),(1302,1121528813870252208),(1303,29319698144468883111936022),(1304,106115221397657),(1305,8412728726838417309849),(1306,132502963167313),(1307,1020135437826175646525613670425),(1309,134705946517685),(1310,68916704768357243251392650),(1311,35063091961364546388115530),(1312,118208171548817),(1313,716156463458951310),(1314,716156463458951307),(1316,1085494518957400233),(1318,132502762283147),(1319,1121515066619011186),(1320,720663361822531719),(1321,29319661219450040407744537),(1322,37887480772766443279360020708420886664),(1323,9076798002144061571207),(1324,1544764912113598486),(1325,9187586566721338089641),(1326,1121520017039089872),(1327,86871284777103),(1328,549711573584254246329390465046),(1329,1108001519159402643),(1330,8523413698177427456135),(1331,1121523315976634537),(1332,12886433856),(1333,12618009843414642122777),(1334,1121520564311597170),(1335,9076843046387410714833),(1336,1121530463808970968),(1337,1139547061005688947),(1338,626472924218563573680977756274),(1339,1121511768218574962),(1340,66498742309027761852973202),(1342,8523233532200489115763),(1343,1085496716571312273),(1344,1013432526269063352),(1345,11437373169657520209951),(1346,1139540462795399282),(1347,9150422813659485626426),(1348,1139540463198052466),(1349,711654513233231905),(1350,123709823869138),(1351,616564265674376737883562614937),(1352,9335065932173229138073),(1353,139104932823154),(1354,616568497505077240885111349426),(1355,103371348922331841929338902),(1356,4990044759107927757169575343612046),(1357,12953321529),(1358,76171182131349938308202610),(1359,626472924218563573681246240962),(1361,119858848432296),(1362,15503966391),(1363,8191322730618527293575),(1364,9076843046387410739414),(1365,710650428004830577800832614425),(1367,1121523863517569138),(1368,74357129242571347149774963),(1369,106690950599804599530684447),(1370,9335137998015014084826),(1371,139104597450957),(1373,139104396075228),(1374,9335079443521531822237),(1375,16980320469),(1376,69823657419017042332819571),(1378,1085494518957662409),(1379,581901642158441217897450758258),(1381,1139547611097047154),(1382,135256306376818),(1384,132506990485680),(1385,5111781310923926682494825240297586),(1386,623996741871657937073956601970),(1387,1062978720179503218),(1388,1139534964968824946),(1389,1085473625417654417),(1390,1085473625417687185),(1391,9076843046386672410790),(1392,1139534962821079154),(1393,8523400165387373060246),(1394,1085496717980950733),(1395,139104597450987),(1396,139102919065757),(1397,1058467972988493963),(1398,12550856885),(1399,38386042755045811436402874698680238111),(1400,1108012517094400166),(1401,1008911879848075288),(1402,8523395679932774531207),(1403,1139543212648112304),(1404,1139543212648243401),(1405,72846193360509345033617561),(1406,1139547610694869106),(1407,72544220011378091702403211),(1408,1966236),(1409,15772115117),(1410,72846193360509896198996128),(1411,76473450479738445694050464),(1412,76473450479734596463829107),(1415,16711999710),(1416,8412710713539151020189),(1418,74357830295416143441772724),(1419,111833829659634247964311602),(1420,74355800919345115539062899),(1421,3579060207452397232153),(1422,9335110974215340597362),(1423,75264524556531677361733805),(1425,9187505488733100589209),(1426,1121502421899804825),(1427,1013409982253522998),(1428,76171514222288359344644211),(1429,68917073721255315042222240),(1430,139103993299117),(1431,76473229087284363116740802),(1432,1085497268072161425),(1433,139104932823221),(1434,215511124467718),(1436,106113610743832),(1437,75264044810558279626416270),(1438,1121515066753458290),(1439,1121523315305275561),(1440,9335174030110903435433),(1441,626470506330048875623198916802),(1442,14765236257),(1443,75264192524140601371189414),(1445,8486367051903113371681),(1446,139104597401805),(1448,1121530462130856089),(1449,9335151504965135564994),(1450,1121511768487010418),(1451,120407261962382),(1452,76473745596116228296548464),(1454,132506654941329),(1455,5111783788617615348096607863570604),(1456,8412715217138912657565),(1457,76473708761182573084483798),(1460,93696068076206599713513494),(1461,10551929453568162258958),(1462,1026942225639629000),(1463,9187586558474799693938),(1464,76473450479740094625972418),(1465,8892357580805304238225),(1466,9187586566721338212521),(1467,9150634522432981614804),(1468,106114684543133),(1471,12987052816778589241376),(1472,626466576730713201534865498259),(1473,981904029939548275),(1474,45944568216195854193926161),(1475,990878239953150097),(1476,34760233285634986286137366),(1477,1121523315305160857),(1478,1121502420826005649),(1479,139103657795805),(1481,12618090910408166268950),(1482,1013427024885424281),(1483,12618090910408166268998),(1484,106114214789273),(1485,873801141309194354),(1486,284753715345052483775252078606),(1487,76473745654662473696542925),(1489,71032915325061543570718834),(1490,1139547610761887925),(1491,616568496803934309256824873113),(1492,1026919682966429838),(1493,16926990841650492131713038),(1494,139102986346610),(1495,139104060088434),(1496,72846340947973834647601346),(1497,529893348768457662137108791310),(1499,139104060121269),(1500,9298280536463375671411),(1501,16711925943),(1502,1117024664621359281),(1503,1121523865061097655),(1504,16107987058),(1505,116009685147786),(1507,131948912271391),(1508,7748465776404945076371),(1509,15704965174),(1510,1121523313090437255),(1511,129207784661131),(1512,1116992773347090489),(1513,1058472919582457970),(1514,15089733922307694649350),(1515,8412728729037172129949),(1516,1013432523785863336),(1517,1925307),(1518,106114214731921),(1520,139104932995265),(1521,14564114486),(1522,9150449853955188408377),(1523,1108009767711449202),(1524,68917073622164576220283033),(1525,127005405356167),(1526,129207314292875),(1527,1058472920589443186),(1528,15101321402),(1529,132502762373262),(1530,981904030141407378),(1531,1058472368484376715),(1532,8670992131822111735862),(1533,981886985562406943),(1534,12654903332112488210463),(1535,16174817440),(1536,616566986015765833424005963970),(1537,132502292406414),(1538,1108013067185963177),(1539,616568497062287809880083726488),(1540,614092617094465082060470288498),(1541,123710024925215),(1542,1008911880251703329),(1543,1058470171877130378),(1544,106115020095641),(1545,106114483224721),(1546,1121528813870317752),(1549,9298280541963685331113),(1550,711652313672458273),(1551,4990032377591656442090800385245238),(1552,1121520564580032626),(1553,127005405561001),(1554,12214255649),(1555,4990044759108075033841701747089430),(1556,1121523314298642585),(1557,1117025214578606253),(1558,1139533865859899488),(1559,8892389114249972474025),(1560,127005942538390),(1561,9335137989766931824821),(1562,8265109706362669760545),(1563,873796744135131270),(1564,74357276780479199505956978),(1566,4990042282019808936601927029932147),(1567,1035948325248360595),(1568,1080983769819242527),(1569,873778601589293190),(1570,132506721820814),(1571,8043645190835213647905),(1572,765675163806523443),(1574,9298244509318174744777),(1575,15101321246),(1576,9335151502766045298844),(1578,129207784652987),(1579,129207784546474),(1580,11437499272096421175334),(1581,1035930730847666349),(1582,9076847545038497456278),(1583,139104395944141),(1584,936836693155184775),(1585,1108012517093924999),(1586,106115020071065),(1587,8191340774706736414835),(1588,963870386017198219),(1589,1008912430208385054),(1590,74356096071763241441943690),(1591,9187586566722344992934),(1592,15101321294),(1593,26296202859679909463449614),(1594,8560329704323251839091),(1595,16510623963),(1596,12617969311018801094687),(1597,864778000074915873),(1598,623996741613367464854040150130),(1599,1026926829993599118),(1600,76171477328791963172225138),(1601,999887088878010503),(1602,999887088878035079),(1603,1026919682899542184),(1605,12550807725),(1606,12550774923),(1607,810742502202261534),(1608,1139547060938580083),(1609,14362230870),(1610,8892335052909817700505),(1611,16644964472),(1612,68917073752786559076343953),(1613,9298244509318241452204),(1615,8892204436974610931858),(1616,9076838540038198575238),(1617,240186967199484584104573526038),(1618,1058473471284396146),(1619,12416532649),(1620,8539466439748039542110470267093014),(1621,995415378779332754),(1622,837764649587949706),(1623,1139547061341700269),(1624,139103993348269),(1625,616568497062341871219030638776),(1626,72846340947976033335263408),(1627,122056462246023),(1628,869294794446463030),(1629,118208238706830),(1630,1139543212648366256),(1631,8486335539904827965599),(1632,1761394),(1633,101716973584541),(1634,122056529404049),(1635,118208238706835),(1637,14429708423),(1638,118209782366343),(1639,138551418429599),(1640,87971601784967),(1641,123708011438222),(1642,29319661214943689786515481),(1643,122056529404039),(1644,720663361822548110),(1645,12550807695),(1646,99516541018265),(1647,1058470171877269642),(1648,132506923147430),(1649,129205167136937),(1650,1121502421430018193),(1651,76171182131347190468673708),(1653,96768365830279),(1654,8412728724089973784721),(1655,8671010166015790235762),(1656,8228121656369522016422),(1657,1085466478122352670),(1658,710606902247952746125117874198),(1659,132506923581613),(1660,626472924034073614946819129525),(1661,15906218150),(1662,12987016787981905813536),(1663,1053944579198648486),(1665,1107992722999074902),(1666,136904701657257),(1667,1121528814205984944),(1668,1139541013624504350),(1669,8043744303020015943879),(1670,126456320188447),(1671,1139547061341233267),(1672,1134993977180282895),(1674,986376289995923603),(1675,1135043462049587314),(1676,596756016009306079611686912194),(1677,1121523865061089449),(1679,118208238706838),(1680,131955691233424),(1681,1117015867252736089),(1682,963853889651286094),(1683,9187564043223428407462),(1684,8671005642625155178664),(1685,1121515067424546930),(1686,8634085150470546735193),(1687,76473708756678420748181619),(1688,12953518253),(1689,1139547610493157490),(1690,941344690761965702),(1692,8892199937224012447774),(1693,74357276816523389419274354),(1695,8486511163792654278743),(1696,1121525515335049330),(1697,99516473909401),(1698,128658296356943),(1700,12550840467),(1701,2743310199940508426173541440842294233683607666),(1702,1099002568859426930),(1703,71032878386518156813664424),(1704,36574249186331140179812377),(1705,65288783476248604570755208),(1707,990891434562527385),(1708,2821370975909173905497106984473583443417219097),(1709,72846451628423431014645902),(1710,67707852749232456374354064),(1711,1008925627905581208),(1712,1062978719844090060),(1713,9076635854411171684467),(1714,12953321617),(1715,123708011577503),(1716,10604134430),(1717,1008927275696242721),(1718,138548129570897),(1719,85771571437649),(1721,8892375590254467743915),(1722,138553699745871),(1723,68917073752787108832157841),(1725,16510574751),(1726,475416733042563173506897158177),(1727,9150449851754554531870),(1728,581901642158423201848801411186),(1730,138553900851271),(1731,1121528813870252225),(1732,8892335052909884924073),(1733,70730573000523566361739436),(1734,9076622334267044814962),(1735,74962477695182193261084838),(1736,87971601760395),(1737,1013410532143898771),(1738,15436824666),(1739,106115221414045),(1740,74356096071763240972075146),(1741,7158160946752423837834),(1742,5111783788617615176954323928449193),(1743,1121523862846480534),(1744,9150666030035837517881),(1745,1085494518957654185),(1746,716158662683549838),(1748,1058472919582482546),(1749,68916999776633239620542578),(1750,1139542662825025650),(1751,8892389116999019921579),(1752,139104395952301),(1753,16510574807),(1754,1099007517198532722),(1756,68917073748281861346967709),(1757,124806650757288),(1758,8412557571359201657000),(1759,1026919682631073959),(1760,1080970025789947928),(1761,16711688361),(1762,1139543208486166561),(1763,1026923531660001448),(1764,132503433461929),(1765,1108012517094400135),(1766,103367622207080622914215958),(1767,136905372475573),(1768,5132066192176010650078611258933362),(1769,1121531561172869304),(1770,11342585991),(1771,9076635854963142369395),(1772,9298240006267967250602),(1773,127005942538418),(1774,571997215149653851487989866643),(1775,74356723270068946821365875),(1777,8523413677836462268531),(1778,106665178349682),(1779,12987052816778924843040),(1780,1040418382992457758),(1781,1013416031379914905),(1782,1040449723772100767),(1783,11437499272096421175318),(1784,1121521114201645228),(1785,9187505475537685840044),(1786,10201473048),(1787,810742502202212376),(1788,1040455773703241863),(1789,1053941280395296874),(1790,1004403333560213654),(1791,1026919682631098536),(1792,98967590600860),(1793,122609975640142),(1794,98967590600782),(1795,9076626847213997572243),(1796,15436218384),(1797,125356876300402),(1798,72846451637448774090408112),(1800,64986551913254707258335368),(1801,1008905284121591904),(1802,136902151151776),(1803,1026926830463221874),(1804,1139534415615557826),(1805,1008893188151312417),(1806,477896845173195353846318374943),(1807,1035926881885814886),(1808,1597596),(1810,1117025214511497389),(1812,120407261962375),(1813,1040454121818611890),(1814,1008926175781453855),(1816,138554237468703),(1817,1107992723200589938),(1818,9076635854412983902323),(1819,1121498023584800846),(1820,132502560956561),(1821,74355800923858063028699251),(1822,9150693078025170075783),(1823,1139543212648308955),(1824,609135416143869414538539761778),(1825,213861857026054),(1826,5132066192780362879432480383238258),(1828,129207784308875),(1829,8523413698179507732623),(1830,1121530463808970936),(1831,1121530462734835865),(1832,76473745587107379573063794),(1833,596758131924678838390158278832),(1834,74357461265927187211624563),(1835,1085485170021507158),(1836,128653061644312),(1837,139103724904562),(1838,68917073752772812697968785),(1839,11140472847),(1840,5132046387855612801639656736432243),(1842,106114684526745),(1843,8634098645878145679529),(1844,990893634995093661),(1846,76472970819353232557736089),(1847,626470506071762930094734590112),(1848,4543799557756877142689200296312854),(1849,16711925975),(1850,117661771554950),(1852,963869288182759503),(1853,579422132977856125801994436714),(1854,132504104640691),(1855,9335137998015349260457),(1856,15705227350),(1857,74357608916463510541615218),(1858,1022573837773095336522956595222),(1859,87971467567251),(1861,16107880534),(1862,8892123369431062618246),(1863,188030850195478),(1864,10551893412126692392977),(1865,75264303281175584350568562),(1866,222853085791537283609869303823),(1867,129758144315565),(1868,122606016217118),(1869,1121525514999603314),(1870,129206173704365),(1871,1013428677844271264),(1872,5030619471559233034823523358998559),(1873,3579060206902842753046),(1874,10552181672741024563231),(1875,1966314),(1876,131951059804241),(1877,136904701427881),(1878,8597191663976556691608),(1879,616568497505045712391198146712),(1880,129204227285134),(1881,102815948218510),(1882,9335174020214291865753),(1883,120956816400531),(1884,9335174032858675486834),(1885,1139543210835968173),(1886,15503908978),(1887,9335169524304802873450),(1888,609134811680959608873823649906),(1889,8707921674059747000488),(1890,1139543212647907409),(1892,1062978719373934731),(1893,74356096071763240099594374),(1894,68916999794653686249390248),(1895,9076635854411373011059),(1897,8855446079355061403737),(1898,1121528813870227632),(1899,74962477695182193261224102),(1900,138553096355871),(1901,837748701635272720),(1902,119859250954271),(1903,864776900563828769),(1904,596758430023418982762189094944),(1906,8670843515784798453874),(1907,1523770),(1908,1103504516534673574),(1909,1139543212648259741),(1910,206716307021912),(1911,10552181678238582693913),(1912,69823694141348060060778662),(1913,981890284366577728),(1915,8043744286519219970071),(1916,9187500967539139477657),(1917,12550848566),(1918,9187586552975496511669),(1921,999905230819926155),(1922,1103499017432834196),(1923,1117012566838542367),(1924,102260688928799),(1925,1085496715363328145),(1926,14429937823),(1927,1040455773703315625),(1928,122601586933790),(1930,10537304097),(1931,113643491624268673533354039),(1932,8154420235271450837128),(1933,16107651130),(1934,2064618),(1935,71032804622058760063746207),(1936,1116998272918601785),(1938,117108727062681),(1939,1080962878159519856),(1940,111829881506892948957519927),(1941,15436873824),(1942,1396214294466838550),(1943,9335079445720152088721),(1944,120960977551443),(1945,9187482958089170583721),(1947,1026919682966642856),(1948,12953264273),(1949,127008761372807),(1950,16712024297),(1951,119859250970702),(1952,990879339733221521),(1953,136902150971545),(1954,869295894964707481),(1955,12953428001),(1956,106114684493969),(1957,1026919682966429835),(1959,9076626847212990881945),(1960,711654512695975969),(1961,1139543212648358057),(1962,8523422703179806195859),(1964,8670956114573656211590),(1965,138553096355998),(1966,609136322100278743583730901014),(1967,626472924587570515498925228184),(1968,626472924587480438006806388888),(1969,8855301930079440609313),(1970,12654984380961251581974),(1971,74357572022975363122511987),(1972,609136322690466510437971181683),(1973,8523359632990055522419),(1975,284752808613717738307371589654),(1976,1116976276981882958),(1977,106114483200145),(1978,1080983769819512863),(1979,1085492866602918065),(1980,106394622395774242019573792),(1981,119859250315295),(1983,810742502202146832),(1984,702645114417979425),(1986,106394770402076797124223008),(1987,122601586999374),(1988,12987642814168969183264),(1989,1135024764042879065),(1990,1053965470993203233),(1991,8523413697629752058015),(1992,869295894763380881),(1993,1008889885924794401),(1994,16913236116),(1995,515041696144844508945997504626),(1996,123709756268701),(1997,14899929271),(1998,8191178614880561406087),(1999,9298244509318174482601),(2000,127004935708817),(2001,999886538988003475),(2002,8855401009271242760281),(2003,8191178615430451437703),(2004,53198934889711963091353734),(2005,67706967156870089911959585),(2006,999886538987937931),(2007,986376289995858059),(2008,123710024892470),(2009,7158160953350030549130),(2011,5866767257255587995782),(2012,5608458783280471924752),(2014,131957100331066),(2016,609136323207223068872374845608),(2017,16107618358),(2018,7158178974346951868550),(2019,1135030265761964121),(2020,9150666051479267631272),(2021,1134986275296911391),(2022,1966310),(2023,7969808679346279465096),(2024,7896012694752607789190),(2025,75264524606069074239496345),(2026,16913350886),(2027,15436316751),(2028,1884316),(2029,2064614),(2030,1035907084434268175),(2031,1008893188419747873),(2033,128658297012282),(2034,15436562490),(2035,128658297274458),(2036,2064497),(2037,2064624),(2038,13651613032275862511698),(2039,1117016415599337592),(2041,131956831895610),(2043,74961665921321318558793817),(2044,9150666047630171045977),(2045,8228121655819631796362),(2046,1121515066753458342),(2047,9335174030110903509197),(2048,16913399911),(2049,1008911880117485601),(2050,129204428611723),(2051,16912744596),(2052,2028471241696026172677569518837766),(2054,8191178614880561422481),(2055,1135012669817626657),(2056,8412728727937257562269),(2058,2398324453952106733582),(2060,8486322015906839584791),(2061,4503214924862473048370571058618457),(2062,1080952431926517872),(2063,7932964726946336424000),(2064,58034269170230913495998497),(2065,1139547059999432824),(2066,128658297061440),(2067,134704940097693),(2068,999899733261787289),(2069,15101305051),(2070,1108007568621101251),(2071,5030646706844929297514140911353990),(2072,5132056293189426494568793181388994),(2073,123709890977870),(2074,284752808613717738307371589657),(2075,702645114417717281),(2076,684613669787197518),(2077,1013431426891710658),(2078,40878385740151845802541248073220374666),(2079,67103352950441143818174599),(2080,9187564043226314383574),(2081,8302034753247350628511),(2082,1013431426622922866),(2083,8670987650215804395659),(2084,1134990673343619127),(2085,9335137998015014060236),(2087,16108044367),(2088,8892384600202501554342),(2089,9076798002144061022343),(2092,8265123235304366096417),(2093,1008911879311573025),(2095,8634085111984552419361),(2096,8634085138376321482785),(2098,1008911880251736097),(2099,1121502422235340957),(2100,4990044759108075033841701679734806),(2101,878307482668359705),(2104,16108044394),(2105,15705047104),(2106,75263897281644985362677856),(2107,8265010627721496297505),(2108,9298028302446233854097),(2109,1080983763846643793),(2110,124807523049625),(2111,15704752207),(2112,1917084),(2113,129205167063182),(2114,864777999538044961),(2116,15705309280),(2117,65289927079803932852248712),(2119,72846082666528056580374688),(2120,1080950778497736734),(2121,131956025802831),(2122,16107913306),(2123,131956025548831),(2124,16107962464),(2126,131956428505167),(2128,1139532215182966941),(2130,131954280882240),(2132,15704997946),(2135,8302034750498034417817),(2137,1139534415279677597),(2138,873801143523885190),(2140,132504104640665),(2141,34155069282441684479819793),(2145,1139543212648308893),(2146,9187564045425672847533),(2147,596747853951963501626255376520),(2148,1026923531458568331),(2149,87971467526237),(2154,999905230819893398),(2156,9335110969819709972653),(2157,102815948218507),(2158,9335137998015416795336),(2160,1040455772025577638),(2163,1121524965713928361),(2164,127008761233591),(2165,12550725775),(2166,7932964730244871307328),(2167,136905372827817),(2168,574471886302310373981977960519),(2169,1400667868462891030),(2170,5132006769240551336075187836092438),(2171,626464155262989654142744985622),(2172,15827824379233628250182),(2173,9335174027361587495093),(2175,1085481870144184462),(2176,9187505471138766872729),(2177,136905372786883),(2178,7084369463005371957271),(2179,9335065933273478963345),(2180,626464155263030187089012916256),(2181,1108007568620937302),(2182,15839289450),(2184,1117016417478860920),(2186,9076843046387410714824),(2187,9187564043226314358984),(2189,65287861012938631364616327),(2191,1062978719844090065),(2193,131956831289423),(2194,12618117929806504124441),(2195,1966267),(2196,74962256293718163120111782),(2197,131956496654414),(2199,9150296712868308394014),(2200,616563963369134864528970277043),(2201,76472970819353232558006425),(2202,708148856186404542788254556177),(2203,9335133493863013327020),(2205,15705071695),(2208,284755528844466904000756973590),(2209,284755528844462396549617623062),(2210,626472924403062544563535626318),(2217,1020135437826175645975857856537),(2219,129205167005838),(2221,2398324455051618361358),(2222,15237447501882203758617),(2225,72846193189352766977687718),(2227,1116998822540869784),(2228,999917327729549465),(2229,616568497394396776992341328040),(2230,70730536107026071684268170),(2232,968380033428332691),(2233,1117025214511415416),(2238,8670969619874309144715),(2239,122056462278801),(2240,11437526291493953937430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1336612892f2281 0x26fc09480af0442 0x9ac23b81ef03f2 0x3b423c802f030e) (w 0x1e1c1b18be30206 0x44c23987fd0d72 0x26438282f701ce 0x26607381130ffa)) (q (w 0x196c1f582210f4d 0x1e7c35d8149030e 0x173c0f38dbe8443 0x88422087bb1aae) (w 0x7e44df8129015e 0x2643d7870703de 0x11cc23c847705ee 0x39c017826b0226))) (q (q (w 0x310a04cc10301da 0x4a20f7c96b1ed2 0x3240f7422183da 0x7ac0f682210186) (w 0x40c23c85d30132 0x73c66e800e8133 0x13fc2a48ea68443 0x11c1bd8d5303ca)) (q (w 0x61416f82cf05c2 0x39c089822102fe 0x69c06480c30206 0x11cc04c812703ee) (w 0x2e4c1128a588443 0x41a170c3eb17c6 0x77483f4107895a 0x251a17bc70f0cf6)))) (q (q (q (w 0x26aa1bdd08907e2 0x15bc1bd81d104aa 0x197c3478b930aae 0x89412f862b0c4e) (w 0x3f0c1ad90fe84ab 0x1dc12a878d099a 0x11dc17082f70442 0x2bc0768187020e)) (q (w 0x1ff401782470246 0x69c0ce80e70226 0x30c09380c903de 0x88623985d308f2) (w 0x8843a781dd2151 0x39c01780c30192 0x54c01f81048443 0x19c0d981f70132))) (q (q (w 0x43a123c0e70226 0x258c0c0809d013e 0x4040828d910396 0x11dc2e984b50206) (w 0x91c23c80e70226 0x91e11083550442 0x7c407e81cb09a1 0x52c6d2809d00c6)) (q (w 0xa9438e41cb8ba6 0x14a4087852d0e3e 0x39c23c83550e1e 0x612087c22108ee) (w 0x392c0878d910396 0xd54081812903e2 0x91c1108479141e 0x3342081c0e70226))))) (q (q (q (q (w 0x6cc0fb809902a6 0x7e2081c10300ce 0x270a087c0670366 0x110417441cb85c2) (w 0x61c0e58077022a 0x54c0fc819d08f2 0x1de05281f50422 0x18ac19384410cd1)) (q (w 0x1d7c12f805d1e82 0x29403b87871892 0x290c05780c31602 0x67404c8ba90422) (w 0x174c08381f903ea 0x3b41c281130ffa 0x11e4073802f030e 0x2dda017c103021e))) (q (q (w 0x303c02381051e7a 0x62c0c282df12c6 0x3374643809d014e 0x19423c84770ba6) (w 0x18c09281270d5a 0x3b54178404788e6 0x25fc02ec41d2206 0x1de08383bd1602)) (q (w 0x1dc0828e8d1601 0x26461186ad008e 0xbc0318125024e 0x39c0898103021e) (w 0x11e40838473096a 0x2d044fe402f8ba6 0x1364516807d0622 0x4222023c3691a46)))) (q (q (q (w 0x199c4fe407797b6 0x1f626c8a2d0622 0x14a404ccd251015 0x174c691807d1da6) (w 0x174c083834c80fb 0x9247d9826e81db 0x6c446089090096 0x66407641038ba6)) (q (w 0x11e40c38aed1182 0x3b44b581028227 0x40e23c85d30362 0x3c420e5c479053e) (w 0x6447f683850c42 0x40c894896b1f66 0x47c0d889090096 0x1a3423b84790ba6))) (q (q (w 0x72c13184850ce2 0x11cc135802f07be 0x7dc34e884e8397 0x72e23981cb0362) (w 0x1f40e58b3f0205 0x11cc01784790226 0x76c2528e4a80fb 0x3cf2089c1f303ee)) (q (w 0x44c0d38c0717b6 0x1f423c802f0ba6 0x37d442541cb84d6 0x19cc48e8ca90c9e) (w 0x3f0c24282250ce2 0x136426082631e36 0xf7c2e981a7180e 0x3f0c30d84848443)))))) (q (q (q (q (q (w 0x126c68382631e36 0x7dc0f08e4b09f2 0x8843a1804b03e6 0x8861b483df070a) (w 0xd8c6f786250909 0x241c3d486c70172 0x8843c58f110dda 0xf7c23b811f0396)) (q (w 0x11e41b48473005e 0x3e920e5c26b00fa 0x88602380990a52 0x1bf429682b30de9) (w 0x14a42e981070dee 0x1e741598794848f 0x247429683850c9e 0x9561b184850ce2))) (q (q (w 0x1e2c40e80b91d09 0x224433889a106d2 0x954425426f8ce6 0xd8c242826f2286) (w 0x43da12ac3690a52 0x1b5c32d826f8882 0x1b5435c83850172 0x41c12382550d8e)) (q (w 0x9564d083690ba6 0x2e4013826f1035 0xb6c40c87a5070a 0x1d743ec86e90f0e) (w 0x72c4d082551012 0x11dc2e984b50442 0xda4239802f07be 0x9e135807d08f2)))) (q (q (q (w 0x198403b862d0529 0x1e343e3827310d2 0x3b4a0e5c6ef06d2 0x72c02382218a52) (w 0x11dc2e980271016 0x1f4239826b005e 0x28b4131402788f2 0x2f6c3d4404786b6)) (q (w 0x450c48388391bde 0x121433c862d0172 0x1f412386e880fb 0x11dc1b48be30396) (w 0x11c1f5826b07be 0xbc23c80270842 0xa24081404788e6 0x9c21080471182))) (q (q (w 0x9e239802f08f2 0x3054538825122d5 0x884023c20b040a 0x11cc1f58d230132) (w 0xbc2e98479020e 0x11e47454103804e 0x30c413882b68443 0x2bc42582478c82)) (q (w 0x1f4424291430cf2 0x956424883b0dee 0x19e405782470f0d 0x1ba4242914300fa) (w 0x14a4404880b0f82 0x11dc131822104aa 0x11cc135802f07be 0x1f6081802703f6))))) (q (q (q (q (w 0x7545738a7d1ecd 0x174c0d88ee91036 0x202c23b880908f2 0x182432741d588e6) (w 0xe140ea878704e6 0x202c3e086e91c0a 0xbc1ef84771012 0x40c0fd847304d6)) (q (w 0x9c03e82050416 0xd3c5cb86c683ab 0x247433a848506c6 0x88615b86370c7e) (w 0x2f8c8b585852091 0x9c44d08c151c9a 0xd8c8a142478442 0x1f1437186bd220a))) (q (q (w 0xf7c08381cb048e 0x11e47b58c6c8397 0x91e2e981b112d6 0x42247748ae7109d) (w 0x91c1388aa30442 0x7540e582450362 0xf7c23b84790ba6 0x7ec239826b005e)) (q (w 0x1f4102820b0206 0x371c0c34103804e 0x82c102810306d2 0x174c23c810700fa) (w 0x5345804027804e 0x9c10880630252 0x7ac51584d280fb 0x8442e98dd91302)))) (q (q (q (w 0x53409441038406 0x120443441cb80c6 0x42020eac65f0cea 0x21a424287251d8a) (w 0x3164315865f0cea 0xda469189a10e0e 0x2ec46034221a006 0x14ec4c981e51252)) (q (w 0x341c3bb84d90a9e 0x174c08382f9145a 0x1c12123cb5d03ea 0x7dc0ce84770442) (w 0x72c580847300c6 0x11e4017802700fa 0x440c123422184d6 0x37fc6a4867a848f))) (q (q (w 0x91c11089771d66 0x2fac0fa81cb1602 0x9ac23b847300fa 0x11e401785d3020e) (w 0x1f60138fa100c6 0x2a620e5cbeb1f51 0x8445804221894a 0x9c7d080630396)) (q (w 0x91e017807d0246 0x9c0318bdb0441 0x3c42110c5d312d6 0x2f8c1128b892126) (w 0x121212ac36907d6 0x2e2433a8c4720f6 0x37bc112862b1ce2 0xda469189a11f86))))))) (q (q (q (q (q (q (w 0xfcc016426f9e36 0x3f0c11288411712 0x95413790fb109e 0xda408f849b09f2) (w 0x11e423984771e36 0x2bc455e8b32805b 0x78401691290206 0x11dc4b581f90442)) (q (w 0x31a409180af04d6 0x2ea4123802f00fa 0x18c2e98479020e 0xb601382030422) (w 0x126c110c255180d 0x26dc55e8c0f09be 0x174c08385850b9a 0x126c260822084ab))) (q (q (w 0x40c75342218ba6 0x31a405782550442 0x8442e981071752 0x6cc072801503d6) (w 0x3a9c24d8c0e81cb 0xab478d80e504de 0x47c108802d03d6 0x18c135847708e6)) (q (w 0x48c05780271f42 0xbc23c807d18d2 0x1f409181cb048e 0x9c01780631f42) (w 0x1f65a08c06805b 0x39688182170eed 0xa2413f8df11f81 0x140f74103820e)))) (q (q (q (w 0x41c59d81031b32 0x11e42e98e5512d6 0x18c01681b103f2 0x366c3db4123804e) (w 0x3f2425281dd18da 0x300c0fc819b0246 0x18c7d0896b1caa 0x174c23c81070362)) (q (w 0x267a013c02d004e 0x9c2ea410783e2 0x1d7c29686888247 0x41e08382ac8397) (w 0x6cc5ed896f0396 0x26f47024221804e 0x956753820b048f 0x72e15582310395))) (q (q (w 0x37ec135cda310b5 0x9ac702426f894a 0x12940e5826f0a5a 0x66a135c96f00ce) (w 0x9be4868d2f0416 0x72c2e580390679 0x9c09982ab049a 0x25bc1379137094a)) (q (w 0x16545ed826b03ee 0x42d2091c1230442 0x368c75341cb9a92 0x23cc1188247094a) (w 0x48c0f981db0556 0x8868758cdb00ce 0x286c083810f02fd 0x3c740ed83650c16))))) (q (q (q (q (w 0x368c1234107804e 0x88408342479d4e 0x410459441078246 0x27f2091c595222e) (w 0x3a9a110c2e709be 0x14d2135c9471b0e 0x358a137c27507e2 0x242c797429581c2)) (q (w 0x40843b442a58e6e 0xf2448f85b085b7 0xba624b8c0c85c3 0x220217bc1410fa1) (w 0x1cdc70b43279f8e 0x20ec2938836867b 0x2ff41e4434d821a 0x12b64e386488843))) (q (q (w 0x1336395813b0dc1 0x3ef2269c10d1fcd 0x88c2b344f5821a 0x67417984c9079a) (w 0x13260a5893a879b 0x2762280c3a501e5 0xa4c47d453b8e6e 0xbac22b85008aa7)) (q (w 0xbc639b82f088af 0x277a2abc7371131 0x1cdc4f145758e6e 0x182639b8a3c8b1f) (w 0x27ea30dc7371159 0x1cdc4f246258e6e 0x18be39b8a328c53 0x4a31cc73715a9)))) (q (q (q (w 0x1cdc00740138e6e 0x2639b8008801f 0x1022326c737153d 0x1cdc5b844098e6e) (w 0x198e39b8b048cb7 0x2212332c7371685 0x1cdc58846678e6e 0x19f639b8b2e8cd3)) (q (w 0x2c8a20ac7370829 0x1cdc60046878e6e 0x1a7639b86b68d2f 0x33b235bc73713b5) (w 0x1cdc68c46f18e6e 0x1c0e39b8b6c8e03 0x321a38cc7371969 0x1cdc63f473b8e6e))) (q (q (w 0x1dde39b8dbc8e9f 0x39b23c4c73714e9 0x1cdc6bb47918e6e 0x118639b84608f5f) (w 0x3b0a3f6c7371cb9 0x1cdc6ff480f8e6e 0x20d639b8c7c903b 0x3b32421c7371e3d)) (q (w 0x1cdc6d5485b8e6e 0x221639b8b6090d3 0x382a157c737055d 0x1cdc6dc48998e6e) (w 0x22b639b8bd6914b 0x440245ec7371ab5 0x1cdc5b948cf8e6e 0x238e39b8b5291b7)))))) (q (q (q (q (q (w 0x66a472c73714a9 0x1cdc720419b8e6e 0x23ce39b8df291cf 0x5b20adc73702b5) (w 0x1cdc864416d8e6e 0x241e39b8e6e91f7 0x3982486c7371701 0x1cdc411491f8e6e)) (q (w 0x249639b8ddc9047 0x2caa498c73717d1 0x1cdc4c849578e6e 0x25ce39b8f2e92df) (w 0x45124bac7371e6d 0x1cdc6c549778e6e 0x260639b8dbe92fb 0xc724c6c73722c5))) (q (q (w 0x1cdc457431d8e6e 0x104639b8410915f 0x252a4c8c7372265 0x1cdc274494b8e6e) (w 0x267e39b8bb089d3 0x16b24d9c7371965 0x1cdc7bb45ad8e6e 0x214e39b8852937b)) (q (w 0x2e8a4e1c7371c89 0x1cdc86e49c78e6e 0x276e39b916a93b3 0x2bea4eec7372079) (w 0x1cdc54749df8e6e 0x21de39b887693c7 0x12324f2c7371931 0x1cdc5d4448d8e6e)))) (q (q (q (w 0x112639b844893df 0xaca2c0c7370b01 0x1cdc29f42b38e6e 0x27e639b8a088a7f) (w 0x3d524fdc7371e95 0x1cdc5134a098e6e 0xf0639b83c0941f 0x2d6250dc7372021)) (q (w 0x1cdc2354a1d8e6e 0x275639b89d488d7 0xe9a22dc73708b5 0x1cdc19143a78e6e) (w 0x10b639b842c8647 0x172125c7370495 0x1cdc023405d8e6e 0x1cde05c9180808f))) (q (q (w 0x3aa18ec31d0d15 0x289e19d80e92012 0x5844e08c6503d1 0x36ca515c6ff03d3) (w 0x14b43ec4a338b2e 0x28f647480749473 0x34c2521c20f1cc9 0x36bc60249839306)) (q (w 0x291e2e984dd1846 0x110422c8a3f0fc1 0x15bc40785cf175e 0xacc57385090416) (w 0xb2416582c7032e 0x292e3348116947f 0x28e43f98a3f1005 0x12744014a3f8e16))))) (q (q (q (q (w 0x252486288f294ab 0x7ec1594a59841e 0x1ef253ac275056e 0x152c0fd820f056e) (w 0x12142d8835b09aa 0x247432086710d3e 0xb141f883c70cc2 0x24748a94a7b8592)) (q (w 0x2a6629787ee951f 0x1f6254fccbd1005 0x1fca550c7ef0a5e 0xb14410452b8a56) (w 0x255440148218592 0x2ae622c870a955b 0x1f6255ec0671dc9 0x28fc561c7f70a52))) (q (q (w 0x1e0c2cf8c76947f 0x2be43804ac9947e 0x2b3e173846f089a 0xa144018ab90871) (w 0x167c6bd4397872e 0x2baa55cca3f0f06 0x143474b4ad588ee 0x167c24f88de95db)) (q (w 0x28fc3c187d91532 0x28e43f948df9586 0x2a8246fc8df1533 0x2b0c53d82710a7e) (w 0x1cbc1cb87dd0282 0x1ef456487e51572 0xe5e51f878301c6 0xe5e1cb88df0ffd)))) (q (q (q (w 0x2b6246fc4d91559 0x2eb46d888e71b76 0x1e0c2cf84411006 0x7da556c397147e) (w 0x2b844664ab98416 0x127c58a853f045e 0x1e0c2cf852d0fe6 0x2b263ec8397147e)) (q (w 0x2b6651f86170f05 0x2a9246fc8df1591 0x2b2651f8783090e 0x2a6646f8bef1531) (w 0x2a6420e828515b1 0x2a4c56488df0636 0x200c46f82c30cce 0x252c0e08d328637))) (q (q (w 0x13641418a2d0c8a 0x239c2ab82a08507 0x1e0c2cf80e30586 0x24aa4a5c397147e) (w 0x8bc2bf856907a6 0xe5c2cf81c11296 0x28fc3c1828311be 0x150c28a85170a96)) (q (w 0x1e0c29f88030636 0x2afc20e43d3947e 0xf4c26d8e5b1982 0x237c401831b0506) (w 0x1a52141ca3f0f06 0x1a7c25e8573033e 0x208432e891d0bda 0x416582c507e2)))))))) (q (q (q (q (q (q (q (w 0x19620cfca3f05b2 0x1b92163c2c9058e 0x1e0c1f583f316a2 0xb1c1c042d9947e) (w 0xbc416c84e7155a 0x67c3ff857709ca 0xb5c16182c509aa 0xb5400087550fd2)) (q (w 0xa0c3f783970fc2 0x67e5f386aa8003 0x25542bb865b0d16 0xb56220847e858f) (w 0x203a16bc52b0fdd 0x32f4284820b175e 0x41638caf05ae 0xa0c1cb859f0586))) (q (q (w 0x185c24e87e50fba 0x2adc000ca3f0f06 0xb5c617911e858f 0x15fc65784cf11ce) (w 0x428a82c70aee 0xa0c1cb859f0c2e 0x64018a3f0f06 0x1e0c00082850c2d)) (q (w 0x1e0a000cac3147e 0xa0e23c8a3f1f36 0x1ffc4fb813514f5 0x37c43bc82711632) (w 0x338450f8c6d020e 0x168c01381b11f1e 0x14b43fb87ef0fe6 0x416185290a5e)))) (q (q (q (w 0x1f643ee8a3f0f06 0x30c2141c7e50506 0x1ffc37282c78516 0xf1c41080af07e6) (w 0xb2416287dd1d1e 0x10e2162ca3f0f06 0x2baa16bc32f0c12 0x38461b84750cd2)) (q (w 0x43461887e10e16 0x1ddc34e87a10492 0x1cbc16184db09ba 0x28e43f98ce10506) (w 0x28fc3c18aa10362 0x84474886be81c3 0x50461888c1015e 0x38c3de82830e5e))) (q (q (w 0x2a843f28a3f0f06 0x9244de8a9e8587 0x14a43fb80e10586 0xb143ec8a390fe6) (w 0x1a4c34885f10cbe 0xb2416582230ab2 0x655087e50002 0x17c415b8e5f0241)) (q (w 0x14c44740e18c82 0x12c4b282c383f6 0x333406c863503ba 0x9c40708661058a) (w 0x44958ddb015e 0x1ef4141872f0282 0x1e0c0d887e501c6 0x28e43f98aa1147e))))) (q (q (q (q (w 0x366567855c8003 0x2a8451f8aa50f05 0xdf2000c00114aa 0x25cc54884951046) (w 0xa0e231849d140e 0x1312162c1b30ea1 0x127c61c8d3b0ac2 0x2b4a164c59b1c66)) (q (w 0x8d4077876f1ca6 0x33bc60789ab03d6 0x2f6c71982c9001a 0x3af443e8487093a) (w 0x225c0df849f0b36 0x1d440d882c50ea2 0x26cc2888638858b 0x25340d5826110fe))) (q (q (w 0x166c62b82f115e2 0x2f6c61c4261893e 0x34ec1d082610593 0xbf419a86ab001a) (w 0x2f4c2cd82f1062e 0xb14166849f18ae 0x185c08d89f284c3 0x1dbc5b78561076e)) (q (w 0x127c2cd82610eda 0x63c27886308597 0x1418242d98a46 0x315c5e9838f066a) (w 0x127c13082e7058a 0x6b475e83048637 0xb1462b894d0a0a 0x127c2cd826105ce)))) (q (q (q (w 0x6b6165831b0b02 0xf8c6c782650591 0x148c16c818f050a 0x315c4e3894d035a) (w 0x1dbc17382c5059a 0xb2c24f859b04c2 0x3419a41ad8636 0x127c62b8bd3035a)) (q (w 0x166c130876d0eb6 0x1d6c17841ad893e 0x127416684910626 0x171c07986aa84c3) (w 0x271c24f82610eda 0x166c16282cd0a1e 0x9961e88d0a84c3 0xb3413089f50b9d))) (q (q (w 0x16d43184261858a 0x9942b2863914ba 0x984162849f0b36 0x16dc136823e84cb) (w 0x15b4003803b0072 0x342c18286311606 0x299c52e88e70d56 0xb1424f859b1d36)) (q (w 0xe6c0c6403984ca 0x1aa46858c810606 0x27d417280390c72 0x127c2cd911f1ac2) (w 0x13c13082c5059a 0x3582027c1ad15ae 0x13e24f804f05d6 0x318c01d853d03ed)))))) (q (q (q (q (q (w 0x124414283050c62 0xbac54e82e7058a 0x6b402784fb04c2 0x166c24f8be70eda) (w 0xec24385d48077 0xa14248403b8b36 0x99401c86391a16 0xb341788349068e)) (q (w 0xec0278261058a 0x2a740f587188073 0x166c1728af1062e 0x98416282cd093e) (w 0xec0d6804f09f6 0x21fc46a40398072 0x19ac24f8cf7119a 0x1e4c3ca845b14b2))) (q (q (w 0x14a4297852d0f2e 0x38c3c385d31c66 0x329407783228077 0x13e0fc81f703c6) (w 0x1d4a0d6c1a71571 0x78e8068f9d1f5a 0x11ea0f5c8db0a91 0x449c3da4261850a)) (q (w 0x9b622385ce84cb 0xbc2162c6830b61 0x136c26842c98b0e 0xc0c57a8bc30c12) (w 0xbc2165c5a114ae 0x42842e742d9871a 0x274429d8c1c8607 0x29647ed4317981a)))) (q (q (q (w 0x310449b431b97c2 0xa8c23784732256 0x4d459287fa8647 0x1c7c0b286d0866b) (w 0x37ba1a4c5291d22 0xd2430385eb1392 0xe0607185290f2e 0x3040c38a331ee9)) (q (w 0xe3607185290f2e 0x10d40ce8f2d121d 0x17ac6fc84ff1d06 0x9846a080ef050a) (w 0xd241c086071782 0x21243cb8335071a 0x3f3415180e30a52 0x2bba191c9370646))) (q (q (w 0x243c0fa83358446 0x38141b4843503a2 0x3504077828509fe 0x1e1c7e68bc104c2) (w 0x67402989228693 0xe060e8874303ea 0x3e1a1c6c8f30571 0xe340868e030702)) (q (w 0xc8c3c38349044a 0xc8e2e980e31f9a 0x32921a4c18f1a51 0x2aa4533438f89c2) (w 0x122c08c4397893e 0x126427588ac8737 0x174c4f984190b86 0x4dc39643b78532))))) (q (q (q (q (w 0xf1e60e86e30d7a 0xf46398906b0dcd 0x1b021e9c0150965 0x10763f387bf0292) (w 0x42d462181dd1a95 0x7dc4df8da5034a 0x63c0c882850ba6 0x35041058fcc8917)) (q (w 0x19c11e817e897b 0xd94841894103b6 0x38cc6ce8fcc847b 0x63c2e98bf7047a) (w 0x8f625e8d410532 0x68e2e981a31e9d 0x15dc5668b4d0d0d 0x68c2e9823d1d72))) (q (q (w 0xc7435541a38532 0x15dc6998413159a 0xa6414285d31d72 0x8f460d8ea6847b) (w 0x6440d182550346 0xeda0d1c261031e 0x121c4f98163100a 0x13420d1c1a3093a)) (q (w 0x174c14481ab168e 0x174c42941ab89c2 0x3f3218ec285047b 0x121c18e803902f6) (w 0x2584171841e82f7 0x174c10d8a5b12fe 0x37448738d3285c7 0xd961dc8a92863b)))) (q (q (q (w 0x174c75c8259083e 0x68c0bd831d0376 0x2f9c7284259850a 0x1a2a18ec2850ba6) (w 0x174c75c831d04b2 0x174c1b28eb884b3 0x34cc2af8ca686cb 0x9641b2841f0642)) (q (w 0x174c75c8577063a 0x9660bd81a3050a 0x16e456689c71f99 0x68c0bd8d5f0ba6) (w 0x13e40f9431d850a 0x7241e7831d0a8a 0x7262dc81c10376 0x67e14285d3033d))) (q (q (w 0x72614281c90479 0x8f6273820b16bd 0x15e420f83151d55 0xa142e984e10b7e) (w 0xc760d1817b0392 0x174c293823d10f5 0x8f64368805031e 0x72612c81c9063a)) (q (w 0x20142938d8910f5 0x724144825910da 0x7260e482850356 0x2efc0e288051e65) (w 0x7160e482590512 0x14944368d4110e9 0xd1c877431d8a4e 0x21ea1b2c5d316ea))))))) (q (q (q (q (q (q (w 0x28947ed431d863a 0xd942e182f10376 0x38cc18e84e716ea 0xc762e98a210af2) (w 0x6ec529838f1b09 0xd942e1835b1326 0x174c0c784e716ea 0x3a4c671823c86cb)) (q (w 0xd94291851d0686 0xa141b4818f0322 0x21d211ec79d0fae 0x43bc43d852517b6) (w 0xc7442786fd047a 0x370c12c81c9038a 0x1a620d1c1a302f6 0x71600084450886))) (q (q (w 0x4dc427853b0dad 0x20143a387250276 0x2ee00080ba8393 0x8f640a80272245) (w 0x24e485a8d490d39 0x359a12cc2ab055a 0x554608431d841e 0xc8438185128687)) (q (w 0x24fc46b89c30d16 0x15dc5498d4d1a66 0xe3e55a8aba86cb 0x22621dbc0271f1d) (w 0x15fc6da43b98346 0x269c43444438b02 0x2bf424f80ef162a 0x12f623b81a30ba6)))) (q (q (q (w 0x3429e84890741 0x11e423b8c0f03ea 0x12260138f2a8743 0x21fc0c5808f1f29) (w 0x15e4178890f1b96 0xb3c1978431086a 0x127c74983cf179e 0x4621e7c5d315fa)) (q (w 0x1940a580510666 0x2092028c1cf04c2 0x15e42b441cf9a7e 0x2b444d1823b05e2) (w 0x6c40d7817f12f2 0x814502832f086a 0x23445768cf719c2 0x1434455818f0ba6))) (q (q (w 0x131623787148667 0x174c6eb8e350859 0x3fe2216c19108ea 0x3afc2e744cf8a52) (w 0x1bfa273c5330a5a 0x9f477844eb88ee 0xccc6188ae31256 0x2bc382871d0362)) (q (w 0x1acc2968e911fae 0x19e42f884eb1566 0x11bc23b8fdf090a 0x1c8c26283f11602) (w 0x13146b78475030e 0x431439d44eb8e1e 0x3f6c60a80470522 0x13c61af85d31e3a))))) (q (q (q (q (w 0x3ad47bf82051d75 0x1c5c30c435f86be 0xfb41f784830852 0x11bc23b8fdf090a) (w 0x423a8187098a 0x1a1c2238b9e87db 0xd8c1af86c10836 0x1c941f6835b1d52)) (q (w 0xd7e38784eb098a 0x1c6c05782c70e09 0x1547488b6b0a5e 0x19e42f886b31d32) (w 0x10a4275870f06be 0x11dc7ef8475030e 0x44d474c42c788de 0x11d40c384290e1e))) (q (q (w 0x11dc23782c71fbe 0xfb61f9848486bf 0x19c438a8d6f0db2 0x11d40c3835f0c0a) (w 0xb1c23784771fbe 0xd3c535435f8d66 0x24da1f7c607122e 0x2e321f9c4851566)) (q (w 0x6fc0e9416b82d6 0x22ea0dfc2891a36 0x3f6a262c9a318aa 0x22ec7e684eb871e) (w 0x14dc47644fb9346 0x14164628c1f102e 0x2122286ce071c75 0x144e220844d1bce)))) (q (q (q (w 0x14762d08c5d15bd 0x58c84581c70201 0x1f420e3c09d080e 0x15dc43d4523841a) (w 0x14ae4dd887a8a4b 0x150e1ce853d8e3e 0x15b22a4c56b10f5 0x150c2e9839d1782)) (q (w 0x14945e085648abb 0x14962a185d3073a 0x17a417a868509ad 0x197c34f83cb0b56) (w 0x67412f862b1222 0x2f0434d8ca10ade 0x21e47fc852f10ce 0x8d43cb80c10a4a))) (q (q (w 0x1c2ae82230476 0x11bc2e988550ee2 0x1d0423a8829102a 0x135e45a854308ee) (w 0x9c46d082771b81 0x1c7a292c87904ae 0x2dac23f81352196 0x19d41e58357069e)) (q (w 0x2a0c31585ef0cbe 0x23c1118ff90a4a 0x3042378849102a 0x11d441484770e82) (w 0x29ac1a883ec88ff 0x1d0437b87fb11a6 0x149633a865f0bde 0x15c2eb861f03fd)))))) (q (q (q (q (q (w 0x50415b8c731d22 0x212440a87710102 0x18ac2f780c108de 0x1d0454189110c6e) (w 0x423a882908ee 0x1b4409f8e908103 0x2043e8852502d6 0x2054541862b0bde)) (q (w 0x1d04060846f1092 0x20623a882908ee 0x16fc19088e310f5 0x11fc04082710b82) (w 0x2062e98223002a 0x5044148cd50ded 0x297c65641ff9092 0x3407681b10406))) (q (q (w 0x37f4793847f9f9a 0x3f1411687d103fe 0x1d04040879701c6 0x11d42378477102a) (w 0x3400a8c3709ae 0x25c29e4081800e 0x30fa040c081045b 0x3400a8c370d6e)) (q (w 0x902292c097000e 0x90626b8081049a 0x7fc6fe847f10fd 0x1d0426b881508de) (w 0x1c0068015186e 0x1f442928081049a 0x8b4893824101c6 0x9064958fcc8103)))) (q (q (q (w 0x2740b1844f022d 0x2542a441178e3e 0x9360408fcd1256 0x1f44368805522b5) (w 0x2054457816902ce 0x1bdc38f8797044a 0x1ed400a824d022e 0x45e3a084d7224e)) (q (w 0xfcc1f7835311a5 0x4ec3e880e30f2e 0x205437b81ff1da6 0x7fe42488290e82) (w 0x10e450a839505e1 0x3c9a126c0150cd2 0x9441f7c459165a 0x137c2e189fd0b7a))) (q (q (w 0x3a9c26b824d05ce 0x3f345c58fcd0b2a 0xfac7fc871f049b 0x4841a983f285cf) (w 0x11fe0608cf50282 0xd3c1a989190795 0xfce06083f30a4b 0x150e149828d1e4d)) (q (w 0x7442a18f450e3d 0x4fc368820d03e6 0xb9c23f87d107e6 0x20a43a08815033a) (w 0x3a9c08b81ff1092 0xd3c16a843883e7 0xb561e483cb06fe 0xb541f5824d1ff1))))) (q (q (q (q (w 0x18ac32f86750e3e 0x89406081f304be 0x20a43a087b5102a 0x449c08b81ff1092) (w 0x31412041f389ae 0x7fc0f9824d8f2e 0x14f208bc081022e 0x28c208bc1170732)) (q (w 0xfcc3e88f470a86 0x20a43a0881508fe 0x11d423781ff1092 0x174c11041f3822e) (w 0x21ec67c83ee8443 0xfac7fc8b8b05cf 0x11bc0ff801503e6 0x45c23a8ea71f9a))) (q (q (w 0x7fc040824d0e3e 0x20608b847508de 0x2740a580b110f5 0x282441440b18e3e) (w 0x45e7e680af1096 0xc2416281511111 0x2c3c50b8879121a 0x11dc3b8801510f6)) (q (w 0x20542978ea71f9a 0x244438f869f0102 0x135c07381171bde 0x449c3da879704e6) (w 0x4b404a852a83e7 0x20423b871f03e6 0x7cc05886f683e7 0x902058c7d10102)))) (q (q (q (w 0x20423b80d5045a 0x3b4c16a882883e7 0x20544e68a091092 0x37bc31586750cbe) (w 0x9dc89387b5022e 0x2c458788790dee 0x135c04084771f9a 0x144a116c1f30f2e)) (q (w 0x10e4414887b043e 0x19d4116809501ae 0x45c13b8def0c56 0x449c3da84d70dee) (w 0x7cc58788790f2e 0x45e04084771f9a 0x2c408b80c321a9 0x2c6040847703e6))) (q (q (w 0x45e80e8e870e3d 0x28ba0f9c1b11b19 0x21e2116c8291f4a 0x21f417984bd20d2) (w 0x1e5c2cd86f7045a 0x8b6414884b093e 0x3d8c0a28d650da1 0x2124769822d026a)) (q (w 0x2c475380391982 0x166c0f981170dee 0x15ec39b8878845b 0x8d433085670c5a) (w 0x20a40ce819b14d6 0x32840318eb11f42 0x2f04131834f1982 0x1bdc00388151d4e))))))))) (q (q (q (q (q (q (q (q (w 0x166c0f98797022e 0x21ea116c47d045a 0x3f3411688491cb6 0x3d8c6ac887a845b) (w 0x8d623e86f7023e 0x212c3468fed076d 0xfb48a18671015e 0x1bdc7e6917f04c6)) (q (w 0x20a411e847d070a 0x20ec1168117046a 0x23fc43d42358162 0x11cc0a8812d011a) (w 0x23638f82351092 0x1a341ac842b1fd9 0x98c24286710ca6 0x237423688151092))) (q (q (w 0x18c09a83eb05e6 0xf8c1f485bb00a6 0x25c61888c913ee 0x20ec2d28fcd0482) (w 0x11e406b822d0162 0x11b40964097811a 0x8d6046847901ae 0x9211eccc70119)) (q (w 0x90633c862d0c1a 0x9cc5878889090a 0x45c409887d104c6 0x212411e81350e3e) (w 0x3c343da8225046a 0x1c40a8fcd0a5e 0x1bdc42a8771002a 0x23423c822d022e)))) (q (q (q (w 0x1a0a046c0970f2e 0xe4753409785ea 0x449c7ba41179f9a 0x4c6058808d0e82) (w 0x125211ac4710a75 0x8f624e895708be 0x179a126c0010bc9 0x432142c58002)) (q (w 0xbd6000893485ab 0x176a184c0010bad 0x45ea43598002 0x10ae000899a87df) (w 0xa22fc00111dd 0x404440038002 0x11b60008e948113 0x27121d6c0010759))) (q (q (w 0x4219447f8002 0x16600080588867 0x289a26bc0010ee9 0x88c12d40018002) (w 0x17c430084328a27 0xa8c0c3452b8cf2 0x14f624e91068a77 0x31ba2a1c49d140d)) (q (w 0x11cc50545498b2a 0x157e23990428abb 0x2c1a2b0c47d1f25 0x127420a4565893a) (w 0x159e24e8906882b 0x276a2b5c59316dd 0x11e455345738b2a 0x160623789e48af3))))) (q (q (q (q (w 0x32aa2c9c13f1141 0x165402345018a02 0x78e07181e2808f 0x26c22dac90b0f21) (w 0x242c4c845b793aa 0x16ee0c88e668b73 0x27e22e3c59b1d05 0x4ec66a45d78b36)) (q (w 0x12f601384bc8bb7 0x36020f9c59f03e5 0x38c80d4285850a 0x179e071902e8bcb) (w 0x1a2a2f4c49d2061 0x167c76045ed9c1a 0x40e2cc81028b3f 0x6d2304c5d31629))) (q (q (w 0x188440441b58b46 0x91e12388ba8c1b 0x2aa30cc59b1811 0xf140ea40ab801a) (w 0x230c36584b083ab 0x188622387248c3f 0x1b5c3a3813f109d 0x24741a883ca8c63)) (q (w 0x220455591530242 0xb721a8c35b016e 0xd8443d83510a5e 0x38c3eb81411036) (w 0x18d60c386fd1f16 0x17c4090805708fd 0x2dc31a889f0cf2 0x1dec43086fd1f16)))) (q (q (q (w 0x50415181871036 0x8ba23fc0e30fae 0x38ac062897503de 0x6ac5e68c311182) (w 0x174c14589650362 0x2acc3ce41ef88ea 0x2bc0904635905e 0xa2c0f78c3100a6)) (q (w 0x19e42f886351fb6 0x1d1c23a881b090a 0xfac237884f08ee 0x1f5c2ed86fd09e2) (w 0x3c7443d82dd14b2 0x1d1c23a882f0a52 0x11bc427881b08ee 0x5ac3eb42dd896a))) (q (q (w 0x4ec0a086d70dfa 0xb747ed416b827e 0x1d1c237884f02d6 0x6c4070416b88ee) (w 0x2c6c1f68d850cf2 0x2dc07187d70282 0xd841a8826485bb 0x1bf423f827905ba)) (q (w 0x504440881b105e 0x12a16ec0e30fae 0x3a4448186d70422 0xd4605780c5019e) (w 0x12c33882111f11 0x33c1a889030c0a 0x1f5c0a0881b018a 0x338478e40cf81c6)))))) (q (q (q (q (q (w 0x30c46fe82490efa 0x3f6c0d880cf1256 0x1d1c16e8fe910f6 0x5ac193884f08ee) (w 0x2daa067c46f08ea 0x18d42428cf506a6 0x1e740a0882f0182 0x5ac193884f1036)) (q (w 0x11dc3a380cf08de 0x18d424242dd88ea 0x11fe521872486a3 0x6742f88ea51805) (w 0x13542d885d90d4e 0xd441ad8d6d0a96 0x11fc37e813b04ee 0x20bc16e87d7041e))) (q (q (w 0x213c40d84770e8e 0x11d40b583271102 0xb76067879d08de 0x1bf43eb8f4720f1) (w 0x4ec0a087250dae 0x11fe4278747027e 0xb7443d836106a1 0xc9c427881b0e8e)) (q (w 0x11fc067847502d6 0x2067c47708de 0xc2417a416b84ee 0x89e12d8571044e) (w 0x3eb216ec47108fd 0x298c5fa432788e6 0xd4659e8a7704fe 0x16ba1b0c1b11a4d)))) (q (q (q (w 0x11b223fc27516d2 0x33d4090805708be 0xce40a08ea305ea 0x218420c8687109e) (w 0xe0c1f5877b100a 0x3c7202bc3850712 0xdfc1e28d5f086e 0x206a19cc3851082)) (q (w 0xbe425f44378bb6 0x14bc44d886d1a22 0x10dc42786290672 0xfac40286fd0272) (w 0x226a17cc81b023e 0x213c210814106a6 0x206c17c841900ae 0x4e437e405787d6))) (q (q (w 0x42c18482b085f3 0x127400c877b0e8e 0x21045f882a308e6 0x300a085c46f093a) (w 0x1ddc15542b180c2 0xaa221bc20b0673 0x1fb437b42a9931a 0xc940a081391092)) (q (w 0x1f443a087f90e3e 0xf2c00f8002864b 0x17fc32f80eb0106 0xe05a8a830c56) (w 0xc3c00d84450759 0x3ac0748481090a 0x96c31585ff0cea 0x7e05a813b1756))))) (q (q (q (q (w 0x1204242801b0001 0x17bc33a80eb11a6 0x6e05a813b0bfe 0xebc04d83090bf1) (w 0x3ac074801d010a 0x89c04440838276 0x12140108445061a 0x181433c88d30902)) (q (w 0x97404185fb0c02 0x1a9431585dd0b62 0x4ec05a801f0036 0x2e1400b401b87f6) (w 0x206413b86e8803f 0x21623784948107 0x1b42044c49f1199 0x1b0c04dc52917fe))) (q (q (w 0x11f409a83df016b 0x110a074c14501ce 0x4bc04a84bd005a 0x40145f587530252) (w 0xaf483987cd006e 0x3e8445e402d80c6 0x41cc3e68f630f7e 0x14a4031814701ce)) (q (w 0x69c56e8866812b 0x74482741298376 0x254094873b12b6 0x51c09a81f5005a) (w 0x14a429780e900c6 0x2561088522805b 0x25401682bd0e11 0x3a40a381350a52)))) (q (q (q (w 0xb46b287c0805b 0xb60a3813501d2 0x7dc106843f0129 0x51436140e980c6) (w 0x26c0a3802d01d2 0x4d401680e907be 0x51c0a280e708fa 0x26e83b8c0c805b)) (q (w 0x39c23e8135005a 0x744632873a805b 0x3a60fb81f5034e 0x3f340748c650e9d) (w 0x2ce45218ea71486 0x1d7c294867681d3 0x33bc5cc8aa28253 0x3e8c68a80a3005e))) (q (q (w 0x19c7538fcd0252 0x3a459c8a4300ca 0x3dfa051c02d026a 0x4fc63289271732) (w 0x28c23e8e1b026a 0x11f40518e1b03d2 0xa344ad8e008147 0x4d40518f810aa6)) (q (w 0x1b0a074c1350576 0x2c020ddc6d10a52 0x6ea051c0a301d2 0x3a605184fd0292) (w 0xbc47a81f10b8d 0x36940618cc7025a 0x110a0ddc0171a2a 0x127c4a680ef0742))))))) (q (q (q (q (q (q (w 0x11dc017866b1546 0x132403281dd130a 0x277456341f191a2 0x174c01781f70c16) (w 0x6cc714810f0192 0x6ec0038c8500ce 0x14bc36786cd03e2 0x230c09a905b0a5a)) (q (w 0xb45798999083a 0x43e074847d0146 0x230c24f80270259 0xdc56341bb826a) (w 0xbc47a848f1942 0x337c09685d308f2 0x230c09a81f10d5e 0x1d4a01bc1bb1332))) (q (q (w 0xdc06480c303e2 0x43c0a487cd20e6 0x2bcc461899901d2 0xde016847d0146) (w 0x45fa074c0c306a9 0xb448818443004e 0x3ac47d08c430336 0x4012087c67b00c6)) (q (w 0x2bcc074810f0422 0x43c1088bea821f 0x43e01b847d005a 0xbc0278bbd1949) (w 0x32140d98beb2236 0x30e2027c0630192 0x174c0178cab093e 0x2bfc49d8f410362)))) (q (q (q (w 0x2f6c052804f0252 0x3a40cd8b0116ae 0x18c5208eb11f42 0x2bcc01b8135021e) (w 0x1d02017c47d005a 0x1846be404f85ee 0x1ec79288da81d3 0x14e40168af3026a)) (q (w 0x13c10880e90966 0x11f444980370a52 0x50439540e9805e 0x36ec27f410f8f3e) (w 0x27486382f08337 0x6020ddc0150186 0x7dc6d281dd034a 0x240a0d2c20b137e))) (q (q (w 0x61428f41f1832e 0x89c0f881e0844f 0x1e120f0c1810252 0xb340c281e121d2) (w 0x5dc2f041e18302 0x7840bbc2a30c8e 0x89e29687da83e3 0x6040f8895f1205)) (q (w 0xbde237898e83e3 0x240c21e84591c41 0x6060c082cf05a2 0x3b22168c52f0c95) (w 0x540f841dd83ba 0x11042e787468613 0xeb623c89368743 0x30c469380d3225d))))) (q (q (q (q (w 0x9c44b381b119e6 0x11e4071872d056e 0x103460a43af83f6 0x9c41398d7f0db6) (w 0x259c107872d056e 0x19041d683af0e52 0xebe0fd84790cf2 0xd8c84882110d69)) (q (w 0x1ce439983af0906 0x24da1d7c47108f2 0x25a221fc969140a 0x1d1c1d084459a12) (w 0x228a1d0c479075e 0x11e439883ad088a 0x102453843a18742 0xe843a343ad9daa))) (q (q (w 0x102460a43a188f2 0x3c6a1d7d1031daa 0xe8422fc10d17b6 0x11b623a90951d4e) (w 0x11d413084fb075e 0x15ca1d7c47108f2 0x2602247d0c5148e 0x3c742a48f0f0a2e)) (q (w 0xeb4128848f094a 0xebc27d91031a0e 0x11d4238847904c2 0x425422f8ea6875b) (w 0xeb623a83a1075a 0xebe52389a30895 0x112e2528c051175 0x76c79e8c751175)))) (q (q (q (w 0x11e423a8261055a 0x134222fc3ad08e2 0xcfe1ea8409067e 0x174c08690a9008e) (w 0x11b41d084d92206 0x117c686845f075a 0x136419f43d58742 0x20242978837008e)) (q (w 0x11d42e987e31072 0xcfe1d6846d07aa 0x20c41d08bdb1129 0xeb6238908908ea) (w 0x30c21eacbdb0f55 0x2b9c76c445f8f6e 0xe8423a81b11dd2 0xf4242448f8546))) (q (q (w 0x17dc33a88cb00de 0x18f431f85f31222 0x248415b80bb0c6e 0x15413a9015044a) (w 0x1f14363878b06c6 0x43479f8765107e 0x268c275403d8546 0x98401e848f00df)) (q (w 0xe84238847908ea 0x20e201ec3ad067e 0x844551803d021a 0x11d4102820b041e) (w 0x2a8a01ec1fb0742 0x425a247c2070402 0xf61d08475007a 0x20e484a82b31db1)))))) (q (q (q (q (q (w 0x11d401e82a3021a 0x1374225403d8742 0x112e61181db1d4e 0x112c45d83af1f99) (w 0x8c485a43af8ba6 0xab41558f3b1546 0x129445d89390897 0x9841d787db17b6)) (q (w 0x12ce23a847108f2 0x22ec4d18e4919bd 0xf425987a489a3 0xf643fa844a8967) (w 0x14b41d08bdb094a 0x11e413084b3075e 0x984268847508e2 0xebe238847908ea))) (q (q (w 0xbd41a980bb0241 0x17bc33a835d0906 0x42a415987ba86bb 0xf41d78f1b07b3) (w 0x19045f282b6875f 0x120c057867908be 0x1aec3b583630b26 0x83c1088aa30f3e)) (q (w 0x3f9485482050416 0x112e0fd8f1b0f4a 0x12943fa8f3b04b1 0x98410582ad03b6) (w 0x112c296847108f2 0xe8419f83ad007a 0x13ec89383af08ea 0x112c238847904c2)))) (q (q (q (w 0x11d419f803d075e 0x10da259c3ad0742 0xf41d7844b040a 0xcfc23a83a1075a) (w 0xf41d7844b224e 0x11d41d0833f075a 0x14c425a89a2886f 0xab2268c4f318aa)) (q (w 0x22ec79d87db0396 0xd9c16a84d1094a 0x120424183f907ee 0x1f0415b863f0cea) (w 0x83c55186c31e42 0x984102820b0422 0x112c0fd847108f2 0xe841d6803d075e))) (q (q (w 0x12cc40c880d08ea 0x11b42998437067e 0x82c48a82aa8397 0x206c2e781e7224e) (w 0x112c0e584410966 0xcfc1d6803d075e 0x30ca01ec3a108ea 0x322c43141cba142)) (q (w 0xcfe23888b883cf 0x11c419f80770f55 0x80c10088c2867f 0x3d4470e81e886cf) (w 0x2e6415e820d06ce 0xfc7e741e9826a 0xc416e436781a2 0xb7623c8471007a))))) (q (q (q (q (w 0x224c16e8529009d 0x11c401e833f03d2 0x419409a811908f2 0xf4238833f03d2) (w 0x29c17842dd88f2 0x4d409d8b388743 0x11e416e8c0d067e 0x1b6a1d6c471007a)) (q (w 0xcfc16e83ad005a 0x459a01ec479007a 0x4d410f8d971cd2 0xcfe09a8cba85bb) (w 0x2ac400fc0ab003d 0x9441248568875b 0x1b6c23e882a8493 0x20f426643af805a))) (q (q (w 0x11f401686db075e 0xb7616e86fc875f 0xb742cb90670759 0xcfc663847d0f92) (w 0x1b6409a803d0fa6 0x7a16ec3af005a 0x1f4c19f8cc720a6 0xb742ce8135007a)) (q (w 0xb41d786d920ce 0x7c1ff8a78803f 0x1f2416e80f320ce 0x4d436c8cc708fa) (w 0x365a00fc02d075e 0x3cc00f86fd0f62 0x1f241d786d905ba 0x7e09a847d005a)))) (q (q (q (w 0x2aa16ec7210ddd 0xf409689d71986 0x1c5400f81351b2e 0x229408c40ab803e) (w 0xeb611e8724867f 0xebe2d084a31175 0x7c4167803d205a 0xfe600880150016)) (q (w 0x2c0f882cf075d 0x1fc21d7c011002a 0x2514057852f1eba 0x1f6c1fc83eb075e) (w 0x38c612803d059a 0x459a1d7c01f05ba 0x331c2028ccb031a 0x240a1fcc03d1e06))) (q (q (w 0x3c0c1fc90b31996 0x1c921fcc03d198e 0xebc1fc8449043e 0x157c09a803d092e) (w 0xfe41d6421f8156 0xeb609a80ab075e 0x3a9c20183fd0cf9 0x15d41d6836b0e4a)) (q (w 0x2ac09a83f9043e 0x4dc05a40ab875e 0x1f2c00f82dd026a 0x93c3b0811c803f) (w 0xaf415d8207191e 0x1f2c545801f124e 0x4d483b80ab026a 0x2b047e6401f8156)))))))) (q (q (q (q (q (q (w 0x113c41188ad208a 0x201401e84070926 0xf4203849308c6 0x124c0c987248157) (w 0x7c055803d080e 0x112424940b5826a 0x2d401e8407092e 0x4d400f80ab1c42)) (q (w 0x8347a4801e8157 0x7c0558fab016b 0x2d478a8fde823b 0x4fc70941938156) (w 0x86c10a8d391efe 0x2400784ac827f 0x4d46e282c10526 0x18c409f80e3184a))) (q (q (w 0x7c0c9809d023a 0x3e05580b51fbe 0xf429388e91089 0x47601e88e8816b) (w 0x2ac00780b51091 0x45a400f80ab03d2 0x213a007c01f007a 0x7e3eb86d70292)) (q (w 0xf42cb840d20a5 0xf409a89fe8157 0x262c5c183e8816b 0x4d468f413f807a) (w 0x7042d2829c8293 0x1e403f80ab20a6 0xf401f8367020a 0x2ae068800f026a)))) (q (q (q (w 0xf405584971185 0xba405a800f026a 0x2d40078135007a 0x64e5a588448157) (w 0x3182087c10f0f55 0x4d420388c3007e 0x7a605580b5001e 0x7a4606833f13a1)) (q (w 0x2c00781350156 0x22b424940ab816a 0xf1c46184b1080e 0x2c0078135007a) (w 0x7a6055831f016a 0xfc606823513a1 0x2d4005800f03d2 0xff450781c8807f))) (q (q (w 0x27441e387210de2 0x2c0078135007a 0x25d20f4c0ab016a 0x7e60fb81f90382) (w 0x113c4568501207d 0x1c01e80a70926 0x101c06880ff0016 0x86e01f813503d2)) (q (w 0x3fc10d87630925 0x7a406884071f9e 0xfc0038135007a 0xa740e08cea83d3) (w 0x4141b385a50b2e 0x303401f813501a2 0x3c05a81e91186 0x7a40078d6a8437))))) (q (q (q (q (w 0x295c1788457016a 0x1c01e821b05fe 0x4d406880ff014e 0x7a48328c0d007e) (w 0xfe005800f016a 0x2ac00586671ad5 0x3c0f480b5007e 0x2ae3338118807f)) (q (w 0x2ba405ad00f109d 0x3460079065026a 0x3fe068844f1689 0x274425882a50e49) (w 0x346068800f01fe 0x19ea07fcf990e49 0x7a609a8cc7007e 0x7a44788faf206d))) (q (q (w 0x25ec0078709026a 0x1cc35741e9826a 0x1da43a9814715e6 0x4d4663803f001e) (w 0x1aba039c0d103d2 0x3ebc1ef421b819a 0x3c039821b026a 0x4aa039c0d103d2)) (q (w 0x400c4cc80cd1f6e 0xfc007803d00e6 0x3440f48135198e 0x400c066814880e7) (w 0x158487640d1801e 0x30d40a4800f019a 0x4ae068803d1f5a 0x1e403d81c30091)))) (q (q (q (w 0xfc48284648093 0x428400f4079801e 0x261c61e813f05fa 0xf40798079001a) (w 0xf7c066841d007e 0x4ac0398119001e 0x3b7a00fc0d1026a 0x1c8203cc8eb001e)) (q (w 0x1d4c00b8143130a 0x4d4663803f001e 0x1e409a803d1276 0x1e600f8135007a) (w 0x4a203dc1351d3d 0x240a066c1f11c72 0xfc482867b13c2 0x126201804881a3))) (q (q (w 0xe441f1830707c9 0x56c481803d01ae 0x35e1b9803f0de2 0xfc06b80150199) (w 0x5cc294885681af 0xdb41b980d707fa 0x1e400f80d106ee 0x56c193872481a3)) (q (w 0x344008836d0aea 0x42ba06bc01f00f2 0x12424b412b807a 0x16c01f803d0256) (w 0x1e406880d7026a 0x14f40e4401f803e 0x3c01e89d10e42 0xdb40088575003e)))))) (q (q (q (q (w 0x1bc409a8b948093 0x3c15a80110092 0x4c433b4049803e 0x31ec2d0840080b7) (w 0x14a4441812902e6 0xf41bb804900b6 0x12600f803f001e 0x31c84581c71a69)) (q (w 0x1e6203803f026a 0x192400b813d0ea5 0x15f409e8eda802f 0x3c00f804900e6) (w 0x3443b0849281a3 0xf1c2588407026a 0x3c00f8049007a 0x3c00f80731de6))) (q (q (w 0x37a409e86ce8093 0xd1445883a481a3 0x12405a40d785d6 0xc0a098c01f001e) (w 0x3c83282cd0626 0xde209fc01f0092 0x418409f83470a12 0x3c00f88930a5a)) (q (w 0x4c602483130262 0x199c2e7800f0169 0x3c6068557068e 0x22da09fc01f0092) (w 0x14b40c9906101d2 0x1cc82c810f0a5e 0x3c00f80491126 0xe4406b82f081d3)))) (q (q (q (w 0xf9c1f080430b3a 0x4fc07480c72116 0x1cc09a803d0262 0xf4c4619065181a) (w 0x126007801f0092 0x428405a407b80f6 0x1c8411e81c881af 0xf4074cc0d07a2)) (q (w 0x12400f800f026a 0x12409a812a8263 0x14bc0c9412b8262 0x4ac00781319126) (w 0x14bc449412b803e 0x3cc56080d6827f 0x168401e83c52216 0x3c03d807320ca))) (w 0x1ec6b5801f0256 0x39c01f001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,381132868187880385596724469939787968724998),(1,122516275364204734410660073199990510706713),(4,98967590600839),(7,14429986849),(9,98967590600851),(11,58034269170234212299620385),(13,20106601917395090568547027024315932697),(15,14429708321),(18,11438305440069220491314),(19,127008559587443),(21,114910240563337),(22,6509830169),(23,8671010151721199214625),(24,9335137991967364071457),(25,1035927981665894568),(27,9664471073),(28,1058472921126355058),(29,552187454105979264095092621366),(30,1827031),(31,14429511713),(34,9335047882586253582369),(35,1121528813870317745),(36,118211527262241),(37,11812520075),(39,8855301933377975492641),(40,4746638511797748732707582929625202),(43,623997043438507558995495215126),(44,2877845207782699163654),(45,131950657454192),(46,596756922666754781139208569008),(55,1085496718249377907),(56,65288783350142316842197135),(57,118761685729313),(58,139102583791803),(59,15033917536),(60,557138005152671582097341808673),(62,42041886295828619415887038280378007704),(64,1080984317696565360),(65,1116976275706552375),(66,1013430877135962272),(67,504458137135497232),(68,623996742277504322741531459698),(69,30226576958603994689978374),(70,131952066846832),(72,9076901590429089308786),(74,97316510761024),(75,33853797224880091947393058),(76,1008923974476439630),(77,1008894288065658913),(80,9335174024612338540658),(81,106112536551457),(85,977396031124930717),(86,15100985398),(88,131956093378672),(89,135801901146166),(90,1135030264285872161),(93,1751930493898842135),(94,12987052816778924777545),(102,716152614832652422),(103,16913260763),(104,579425759681460421805465935905),(107,554663938130955504791961444385),(108,626472622171607642007163068610),(110,9150553421901131235448),(112,130872344585080843985477654),(113,1581239),(114,616566985868110791848290877585),(116,549710364880223442136514887713),(118,571995703660319923827241189491),(119,1121525515335147634),(122,1008893188419813409),(124,14362001441),(127,138553566388383),(129,9187518997881440100524),(131,8523359635189951357043),(133,15101321351),(135,8265006138415519318049),(136,1139540463063883979),(137,69823694294474845706305651),(139,131956496613490),(142,1892567),(145,76171514199764864320847987),(148,131951194357894),(152,1035951072483721249),(159,1008911880251301921),(171,1013430876934234265),(173,9335065929973467701393),(178,12953297041),(181,3122269041077113403337834539496895646804393990),(182,8302025737250526142609),(187,102814136221830),(189,9187491981233692680306),(190,194620672491619),(191,873790146729820294),(192,986382336437338246),(193,873796743799586950),(194,124804368777350),(195,14362820694),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(203,139104395567159),(204,8523400167587470188659),(205,1058456975187476648),(207,9003029044096224927858),(208,161635054706694),(209,1121518917392867442),(210,596758130485553548323435257998),(212,1107986124989735047),(213,9187519002831188582569),(214,132506654679182),(218,74962256293718160435232903),(219,38219645775040219372098202912975749134),(220,1107986125526737046),(221,40047293748989299493529522600487837832),(223,1121515067021910185),(226,35365286531790004430790728),(229,9335137978771412787357),(231,8486511197880870289497),(233,1121499123901980838),(234,71284395073505132211378290059744043040),(238,129758144454795),(239,1058448729051324530),(240,8523233525602546958470),(241,8191178614880561406016),(242,130304208887976),(243,8228090130621971767446),(245,8892393609601316421777),(247,75264155671195845647343758),(248,94018043199622),(249,1040432129908039794),(252,101716906524814),(255,8855446079355464384624),(268,106114214764697),(272,76171514154724469329436787),(275,1597547),(276,5050929125818863023243814822477969),(278,1080951331609264240),(279,100617462112370),(281,102816485367922),(282,1013428126678753425),(283,106665178488971),(284,102816619585650),(285,100617327632498),(287,837769598330101906),(288,106691467167172814170374178),(289,4766908530817115286564888622915607),(290,15503646784),(291,1053966571981406380),(292,1108000969470681202),(293,8892371074009248555143),(294,222653386473478),(297,156547503123621811077211596800599508926496),(298,128654941495468),(300,106665178628230),(304,1008928926708514930),(305,131956428898385),(306,16107044922),(309,1053969320357929080),(310,1139540462795292866),(311,36574175444400187866800160),(317,9187564043226246914162),(320,1121523866068074662),(321,9335065917876558078105),(322,71032915302524851386892402),(330,9076766460451847463027),(335,1085494518151979123),(338,1139534415480955025),(339,999899733798363233),(340,1085470326815801510),(343,626472622171585114112280559810),(344,132502292406407),(345,139104396075184),(346,105563720744993),(353,53500243579517186164908054),(354,224852409729030),(355,8228234247457905778832),(356,9187582042779671871669),(357,4888632709881555368296136372732039),(360,1035908187906162767),(362,1824012830304206920),(363,581898921964671140083506151562),(364,8080642294216836841666),(365,67706930159792552986853409),(368,36573843362474465589395478),(369,616566985609896923707020222616),(371,338961119060066509647695708832501685526640),(374,76473708761182573151494313),(375,1139531116678127810),(376,116561924391106),(378,1747451636638908488),(379,15101288643),(380,1134990673343422495),(381,9335174030106943537182),(384,8560329705973458714759),(386,117661167575174),(388,107213860454534),(392,123159598211216),(395,549710364363714606972732448801),(396,8892389116448660439220),(397,136905372819649),(398,132506252222623),(401,2776769487339922870158838191333675672317190166),(402,8855437060061581410337),(404,15436529718),(405,75264192582700590867849331),(406,86321931649169),(409,1085496717779329197),(410,38386042755045812764820667177422290975),(411,579423041886100378984556101747),(412,102816619528360),(414,106115422748786),(416,99516339658785),(417,106115020087449),(420,1058472368484516013),(422,1080990369036328991),(424,75264709050997310018199666),(426,87421443293329),(428,216056316706822),(430,4783645974150342695150915339024680305775869983),(431,1004423125910388880),(432,1121528813870047413),(434,5132066193384899576210591579480178),(436,14362787926),(439,76171514199766513923522731),(440,1108012515215155369),(442,8265006123571307733025),(445,1117021365481447511),(448,21468381337935498610586276521025255709665195712534),(451,1121530463204991160),(453,12470512453668838203410),(454,136902151110828),(455,1139543212648317146),(457,120410819158130),(459,616568497173040353359003197554),(461,1013432526470586525),(462,120410684416114),(463,8523400162088167030927),(464,7527172408662136397973),(465,131951999467550),(467,76473745654670720167854194),(473,99516339658897),(474,1139534415481446611),(475,8523413693229624975475),(476,1121518917393014898),(477,1135043461982658740),(480,66801010720483155689808022),(481,623996740063656299680726966342),(483,864778000075456545),(486,40878710350317902470473003848541069334),(487,41376988307058068531616606807097933938),(488,878307491057958945),(489,1008913531800895521),(490,129207649435706),(491,8523413693229826498733),(492,132503634837562),(494,41210814433556603670356409465697288326),(495,1008911879848984609),(502,12986944724889504055321),(503,1842004685469507590),(505,4868169523248513226382540781387807),(512,9076798001594171072659),(516,1121515618656944322),(520,9335110970919087521945),(522,9335174021313266729120),(526,1008913531800780833),(528,240186967199498103152007438358),(529,76473708761182572614697112),(530,819754099772031030),(531,5030646715912979893412611723821206),(533,54977863237638),(534,571995703844800877012016373875),(537,47525580171614371215325860694117785622),(543,119858378555422),(545,9150643533480057020530),(546,139104127008798),(547,1139532216458084546),(553,986405427121201305),(557,76473450479741744027549810),(559,127005875413142),(560,75263934305757314929655965),(564,1080969475833340048),(565,139104396075201),(575,7626953570371634206016490975977494),(579,15101321425),(580,1008928922748739680),(581,303568096691600374848562497936620113739890),(582,8523409194577598709928),(583,119859720913073),(590,16980386015),(591,129208120270962),(592,74962403881174953736159346),(594,15705333875),(599,69823731205992235309727823),(600,864778000343892001),(606,1121525515335491743),(607,16913399887),(610,126458468458611),(612,999886538988003467),(615,9150666047630170857551),(617,1053968771272106015),(619,14315123814493904920648),(625,616563961856321681208038318158),(627,9335169526510537080911),(628,4888617846137127259714761394430097),(629,1085496718249443546),(630,1080992019110232232),(631,9150670557827942711496),(634,1080992565912363039),(635,1139539913576513739),(637,15436824691),(638,16107700288),(639,1058470170803470504),(642,40878345237232965378259603094080503862),(646,74355800923858062089019507),(649,1396214294534086678),(653,139101979648157),(654,8523395679382079324310),(656,76171514199766513923891408),(658,217903744039531901117022855190),(661,7159938204695330955706438439346198),(666,36574175444400737622622240),(667,1017933924591100018),(669,14362001467),(671,1085494516138827890),(672,8892389116445841531050),(673,1139534415548457120),(675,131951596527640),(679,616566985868110800644585398387),(683,977399330331181209),(685,819734300642762767),(686,15100797073),(689,124808731189362),(690,9335137998014946812064),(691,9335137992516784636064),(692,1108019662846050418),(693,1121520566325100658),(694,1108009767241400434),(696,13872496542212319518776),(697,9187564043223227007144),(699,139104933027954),(700,968361891486376071),(701,136905640812658),(702,8043645194136902647841),(703,139104664068210),(704,1013430325701976209),(705,1013409982253293622),(708,75264709154589450182508717),(709,123708011643025),(710,1670888794243072032),(711,609134509523300706304889806998),(712,1135043461982617780),(713,3579082724898160951313),(717,16577781874),(718,16577650802),(719,68312352552513623454531698),(723,9150697576126098096243),(726,75263934305749616066535569),(729,12550840434),(730,1139534415481012377),(731,76473229073770266035413186),(732,1139534415481282713),(733,1053967119858139305),(738,1139547611097399374),(739,8671010163816297185394),(740,824242854582894678),(744,136904701403248),(747,75264524642104469267742834),(748,4464580488031405129753),(749,3579060206902305873945),(750,13872496542762679066649),(751,76171477306278366571667608),(752,6711361570),(753,26039058466),(754,549708852911251646710138282073),(755,614092615581615862796298305670),(756,626471715477224913887389417666),(757,3449143),(758,8892366596250828980400),(759,3514655),(760,3547423),(762,837768498281513018),(766,130307631538349),(767,3514649),(768,3547417),(769,222108194234374),(770,3383583),(772,72846451641951824968892596),(774,1040451375052783706),(775,3187043),(776,1004403884255551623),(777,3186983),(778,16107372568),(779,14899667058),(780,74962071826273025092026482),(781,74962477695182193261347014),(783,72845971850928134354640927),(784,995415927595483292),(785,9298244509318241542320),(786,1085491219483205826),(788,1121520016837673154),(790,3547447),(791,1013429226861772953),(793,963870386419859479),(800,3547457),(802,1121528813870252205),(806,76473745632143924931395778),(807,12618009843415447429145),(808,1139539913509396685),(811,9150593972441799458873),(813,9335137998014409965762),(815,3514711),(817,8892344074404871291040),(818,76473450479742294186164418),(820,995415927595483293),(821,1085496718316454057),(822,1139543209359646889),(823,1013416029836214296),(826,3514721),(827,1080944184179867760),(830,9335110970918752026818),(832,1053944578527314058),(835,1121515617918664857),(836,1053922586415644778),(837,15705358563),(838,3383667),(839,3416435),(843,75264524660127665011499202),(845,73752813929218680074698866),(846,98968060395688),(848,36574286124867380379582496),(849,129207717552333),(854,455612715245090992391564951686),(866,1085494517749383337),(873,126454038388760),(878,684627416971264024),(888,1013426478418247825),(892,15436283928),(893,1117015863091470423),(896,72846082666534655126831298),(904,54408008319311277428695055),(912,123709487775768),(915,139104395993293),(923,11437526309087280939033),(925,98967859069096),(926,131956831666206),(933,819735405792378934),(937,864771402066083904),(940,4464634531228745654297),(943,80273610948686),(947,981883686357368922),(948,1008886590141939808),(949,1085496715295563834),(953,9298244509318174605513),(964,76473745632143924662911090),(972,1008889883777048600),(979,9150593984536695742522),(983,8302034753245873905809),(984,76473708666583888547807384),(998,15436611648),(1021,9187347830307059146785),(1022,1040432681274564761),(1038,98967590625448),(1041,8892344075502973329561),(1050,76171477225183882438312050),(1052,15705260122),(1057,8670974116327983480991),(1061,8855256894083166822423),(1064,1884239),(1065,135255635443881),(1068,1116971880478400527),(1069,8228076619823291138216),(1071,1116991675178483832),(1073,8228090130621636223126),(1076,8228058599376662290546),(1077,16644882552),(1080,132503433453707),(1083,9335137992516717527200),(1086,15503966322),(1087,134702188298408),(1090,999919527357120669),(1091,15939103901042480971832),(1093,1117012566838853752),(1094,1950155949793017888),(1096,3449209),(1097,1008911880251097121),(1100,12550733938),(1101,26599578134303431016497166),(1102,36574286124865180886564896),(1106,8302030247998388715677),(1107,16711925874),(1108,15772115122),(1110,1013431425616593053),(1111,1013430325702033565),(1113,123708011618457),(1117,1917158),(1118,8892389096105144811662),(1119,8634085138375918829601),(1120,127005942538416),(1121,1008911880251637793),(1122,7158178972145177116786),(1123,123705729663121),(1125,11437526296992653131814),(1127,1121498023584948377),(1131,139104596893867),(1132,1013431426891644992),(1133,1085484072456175761),(1134,127558852821175),(1136,1139543212648317130),(1137,1139544860841803970),(1138,4482892896340901601519490431066248),(1139,74356981650585119456821362),(1140,15503966423),(1145,1121502422503915692),(1147,2892097),(1148,1445708812874547232),(1149,102816418095243),(1150,8892344075504450085024),(1152,1008927827263987808),(1153,138548264124550),(1156,127005875372202),(1160,3383607),(1161,2810167),(1162,1139531664017686696),(1163,3449175),(1165,26599578080260235488075790),(1166,3383639),(1167,626470506330017346575435833459),(1168,16926990841650492131688462),(1170,69823694172875456475504787),(1171,12953428128),(1172,139102986379445),(1173,127005875388566),(1174,614092012594585221007221891186),(1175,9150593984536427307062),(1176,8301904130713262031001),(1177,1139534415481290912),(1179,16107421726),(1180,1532077),(1181,122056529404043),(1182,999887088878035091),(1183,1139547609419415666),(1185,9076766450004876509330),(1187,16644915320),(1188,16174817464),(1190,1062978720179241074),(1191,8302030243596516327454),(1192,1135044010933280880),(1193,1135044010932306022),(1194,1139547610493419634),(1196,1108018014988058793),(1197,132504104575136),(1198,123708011520153),(1201,135255501070438),(1203,15436333086),(1204,15704768542),(1205,135255433961638),(1206,136904835317790),(1207,1112512817716789405),(1208,15436791894),(1209,1139534413803233425),(1210,98967926169768),(1211,76473745654670719161221198),(1212,9150670557827942449320),(1214,8633913996644156047532),(1215,132505715417264),(1216,98967590600871),(1217,1116998822675194008),(1218,118208171581593),(1220,1116998273120780461),(1223,14899962051),(1226,75264709168092000109895850),(1227,12550873269),(1228,1008911880117420065),(1230,135797739929686),(1231,8892375600152152965314),(1232,1116998272919207993),(1233,15436898419),(1234,8892393616199057277072),(1236,1139543212648317098),(1237,1058465771280498856),(1238,626470506330017337229587062898),(1239,7084369466306188484638),(1242,999899733328912537),(1243,1139547611030438069),(1244,135800424751254),(1245,1139532766213980317),(1246,132503232209073),(1248,106114483200153),(1251,8671010165468115255410),(1253,131947905556497),(1255,1396207697464320022),(1256,864778000343957537),(1257,9335137989215363416119),(1260,1139543212648366280),(1263,8892344073853705912473),(1265,75264192564675747467665561),(1267,1085495068646187153),(1268,9298280544710786883699),(1269,13872496542762007986201),(1270,995415927058309184),(1271,98967925956750),(1272,8302034751047320739985),(1273,15101321372),(1275,999899733328912531),(1277,98967925956747),(1278,76171514222283411542409331),(1280,1013431976446238880),(1281,5030631860934739919242770175426704),(1282,132506923516077),(1283,1013431976714641568),(1286,123705729622155),(1288,12987016787981636984849),(1289,12550856818),(1292,596758433233301074223644999712),(1293,1013430325702025373),(1294,9335174019114847576176),(1295,129203757637771),(1297,1107986125795041427),(1298,1108012515953549478),(1300,12618117929805699014681),(1301,106113476534302),(1302,1121528813870252208),(1303,29319698144468883111936022),(1306,132502963167313),(1307,1020135437826175646525613670425),(1309,134705946517685),(1310,1139537714217492667),(1313,132504104444057),(1314,716156463458951307),(1315,8892389116448995672233),(1316,1085494518957400233),(1317,8080574730873624305812),(1318,132502762283147),(1319,1121515066619011186),(1320,720663361822531719),(1324,1121528814138876097),(1328,549711573584254246329390465046),(1330,8523413698177427456135),(1332,12886433856),(1333,12618009843414642122777),(1334,1121520564311597170),(1335,9076843046387410714833),(1336,1121530463808970968),(1337,1139547061005688947),(1338,792358098593123057195991621664),(1342,8523233532200489115763),(1343,1085496716571312273),(1344,1013432526269063352),(1345,11437373169657520209951),(1346,1139540462795399282),(1347,9150422813659485626426),(1348,1139540463198052466),(1350,123709823869138),(1351,849299712404793168039778713625),(1353,139104932823154),(1354,616568497505077240885111349426),(1355,103371348922331841929338902),(1357,12953321529),(1361,119858848432296),(1362,15503966391),(1365,710650428004830577800832614425),(1367,1121523863517569138),(1369,106690950599804599530684447),(1373,139104396075228),(1374,71031550081320614410403954),(1378,1085494518957662409),(1379,581901642158441217897450758258),(1381,1139547611097047154),(1382,135256306376818),(1385,5111781310923926682494825240297586),(1386,1058466873409265803),(1389,1085473625417654417),(1392,1139534962821079154),(1394,1085496717980950733),(1395,139104597450987),(1397,1058467972988493963),(1401,1008911879848075288),(1403,1139543212648112304),(1404,1139543212648243401),(1406,1139547610694869106),(1407,72544220011378091702403211),(1408,1966236),(1412,76473450479734596463829107),(1415,16711999710),(1419,111833829659634247964311602),(1420,74355800919345115539062899),(1421,3579060207452397232153),(1422,9335110974215340597362),(1423,75264524556531677361733805),(1427,1013409982253522998),(1428,76171514222288359344644211),(1430,139103993299117),(1432,1085497268072161425),(1433,139104932823221),(1434,215511124467718),(1445,8486367051903113371681),(1450,1121511768487010418),(1454,132506654941329),(1457,76473708761182573084483798),(1461,10551929453568162258958),(1466,9187586566721338212521),(1468,106114684543133),(1471,12987052816778589241376),(1475,990878239953150097),(1477,1121523315305160857),(1479,139103657795805),(1481,12618090910408166268950),(1483,12618090910408166268998),(1484,106114214789273),(1485,873801141309194354),(1486,284753715345052483775252078606),(1490,1139547610761887925),(1491,616568496803934309256824873113),(1494,139102986346610),(1495,139104060088434),(1497,529893348768457662137108791310),(1499,139104060121269),(1500,9298280536463375671411),(1501,16711925943),(1504,16107987058),(1505,116009685147786),(1507,131948912271391),(1508,7748465776404945076371),(1509,15704965174),(1510,1121523313090437255),(1511,129207784661131),(1512,1116992773347090489),(1513,1058472919582457970),(1516,1013432523785863336),(1517,1925307),(1518,106114214731921),(1520,139104932995265),(1521,14564114486),(1522,9150449853955188408377),(1525,127005405356167),(1526,129207314292875),(1528,15101321402),(1529,132502762373262),(1530,981904030141407378),(1531,1058472368484376715),(1532,8670992131822111735862),(1533,981886985562406943),(1535,16174817440),(1537,132502292406414),(1538,1108013067185963177),(1539,616568497062287809880083726488),(1541,123710024925215),(1542,1008911880251703329),(1545,106114483224721),(1546,1121528813870317752),(1552,1121520564580032626),(1554,12214255649),(1555,4990044759108075033841701747089430),(1556,1121523314298642585),(1557,1117025214578606253),(1558,1139533865859899488),(1559,8892389114249972474025),(1560,127005942538390),(1563,873796744135131270),(1564,74357276780479199505956978),(1566,4990042282019808936601927029932147),(1567,1035948325248360595),(1569,873778601589293190),(1570,132506721820814),(1574,9298244509318174744777),(1575,15101321246),(1576,9335151502766045298844),(1580,11437499272096421175334),(1581,1035930730847666349),(1583,139104395944141),(1586,106115020071065),(1587,8191340774706736414835),(1589,1008912430208385054),(1592,15101321294),(1593,26296202859679909463449614),(1595,16510623963),(1596,12617969311018801094687),(1597,864778000074915873),(1600,76171477328791963172225138),(1601,999887088878010503),(1605,12550807725),(1606,12550774923),(1607,810742502202261534),(1608,1139547060938580083),(1609,14362230870),(1610,8892335052909817700505),(1611,16644964472),(1613,9298244509318241452204),(1615,8892204436974610931858),(1616,9076838540038198575238),(1617,240186967199484584104573526038),(1621,995415378779332754),(1623,1139547061341700269),(1624,139103993348269),(1627,122056462246023),(1628,869294794446463030),(1631,8486335539904827965599),(1634,122056529404049),(1635,118208238706835),(1639,138551418429599),(1640,87971601784967),(1641,123708011438222),(1643,122056529404039),(1644,720663361822548110),(1646,99516541018265),(1648,132506923147430),(1650,1121502421430018193),(1651,76171182131347190468673708),(1656,8228121656369522016422),(1657,1085466478122352670),(1658,710606902247952746125117874198),(1659,132506923581613),(1661,15906218150),(1662,12987016787981905813536),(1663,1053944579198648486),(1665,1107992722999074902),(1666,136904701657257),(1671,1139547061341233267),(1672,1134993977180282895),(1674,986376289995923603),(1675,1135043462049587314),(1680,131955691233424),(1681,1117015867252736089),(1682,963853889651286094),(1685,1121515067424546930),(1686,8634085150470546735193),(1688,12953518253),(1697,99516473909401),(1698,128658296356943),(1700,12550840467),(1702,1099002568859426930),(1703,71032878386518156813664424),(1704,36574249186331140179812377),(1705,65288783476248604570755208),(1710,67707852749232456374354064),(1714,12953321617),(1716,10604134430),(1717,1008927275696242721),(1719,85771571437649),(1721,8892375590254467743915),(1722,138553699745871),(1727,9150449851754554531870),(1737,1013410532143898771),(1738,15436824666),(1739,106115221414045),(1743,1121523862846480534),(1745,1085494518957654185),(1746,716158662683549838),(1748,1058472919582482546),(1750,1139542662825025650),(1752,139104395952301),(1757,124806650757288),(1764,132503433461929),(1766,103367622207080622914215958),(1767,136905372475573),(1769,1121531561172869304),(1770,11342585991),(1771,9076635854963142369395),(1773,127005942538418),(1775,74356723270068946821365875),(1777,8523413677836462268531),(1778,106665178349682),(1779,12987052816778924843040),(1780,1040418382992457758),(1781,1013416031379914905),(1782,1040449723772100767),(1783,11437499272096421175318),(1787,810742502202212376),(1788,1040455773703241863),(1789,1053941280395296874),(1790,1004403333560213654),(1794,98967590600782),(1796,15436218384),(1800,64986551913254707258335368),(1801,1008905284121591904),(1802,136902151151776),(1804,1139534415615557826),(1805,1008893188151312417),(1807,1035926881885814886),(1810,1117025214511497389),(1812,120407261962375),(1813,1040454121818611890),(1814,1008926175781453855),(1816,138554237468703),(1817,1107992723200589938),(1819,1121498023584800846),(1820,132502560956561),(1821,74355800923858063028699251),(1822,9150693078025170075783),(1823,1139543212648308955),(1825,213861857026054),(1830,1121530463808970936),(1831,1121530462734835865),(1834,74357461265927187211624563),(1835,1085485170021507158),(1836,128653061644312),(1849,16711925975),(1850,117661771554950),(1852,963869288182759503),(1853,579422132977856125801994436714),(1854,132504104640691),(1855,9335137998015349260457),(1856,15705227350),(1858,1022573837773095336522956595222),(1859,87971467567251),(1862,8892123369431062618246),(1864,10551893412126692392977),(1870,129206173704365),(1872,5030619471559233034823523358998559),(1875,1966314),(1878,8597191663976556691608),(1879,616568497505045712391198146712),(1880,129204227285134),(1881,102815948218510),(1882,9335174020214291865753),(1883,120956816400531),(1893,74356096071763240099594374),(1895,9076635854411373011059),(1897,8855446079355061403737),(1898,1121528813870227632),(1899,74962477695182193261224102),(1900,138553096355871),(1902,119859250954271),(1903,864776900563828769),(1904,596758430023418982762189094944),(1907,1523770),(1908,1103504516534673574),(1909,1139543212648259741),(1910,206716307021912),(1911,10552181678238582693913),(1915,8043744286519219970071),(1916,9187500967539139477657),(1917,12550848566),(1918,9187586552975496511669),(1922,1103499017432834196),(1923,1117012566838542367),(1924,102260688928799),(1925,1085496715363328145),(1926,14429937823),(1931,113643491624268673533354039),(1932,8154420235271450837128),(1933,16107651130),(1934,2064618),(1936,1116998272918601785),(1939,1080962878159519856),(1940,111829881506892948957519927),(1941,15436873824),(1944,120960977551443),(1948,12953264273),(1950,16712024297),(1951,119859250970702),(1953,136902150971545),(1955,12953428001),(1961,1139543212648358057),(1964,8670956114573656211590),(1965,138553096355998),(1967,626472924587570515498925228184),(1968,626472924587480438006806388888),(1970,12654984380961251581974),(1975,284752808613717738307371589654),(1976,1116976276981882958),(1977,106114483200145),(1978,1080983769819512863),(1980,106394622395774242019573792),(1981,119859250315295),(1986,106394770402076797124223008),(1990,1053965470993203233),(1992,869295894763380881),(1995,515041696144844508945997504626),(1996,123709756268701),(1999,9298244509318174482601),(2000,127004935708817),(2001,999886538988003475),(2003,8191178615430451437703),(2006,999886538987937931),(2008,123710024892470),(2009,7158160953350030549130),(2012,5608458783280471924752),(2017,16107618358),(2020,9150666051479267631272),(2021,1134986275296911391),(2022,1966310),(2024,7896012694752607789190),(2025,75264524606069074239496345),(2026,16913350886),(2028,1884316),(2029,2064614),(2030,1035907084434268175),(2033,128658297012282),(2034,15436562490),(2036,2064497),(2037,2064624),(2039,1117016415599337592),(2041,131956831895610),(2043,74961665921321318558793817),(2044,9150666047630171045977),(2045,8228121655819631796362),(2046,1121515066753458342),(2047,9335174030110903509197),(2048,16913399911),(2049,1008911880117485601),(2050,129204428611723),(2051,16912744596),(2054,8191178614880561422481),(2060,8486322015906839584791),(2063,7932964726946336424000),(2065,1139547059999432824),(2066,128658297061440),(2067,134704940097693),(2068,999899733261787289),(2069,15101305051),(2073,123709890977870),(2074,284752808613717738307371589657),(2075,702645114417717281),(2076,684613669787197518),(2077,1013431426891710658),(2080,9187564043226314383574),(2083,8670987650215804395659),(2085,9335137998015014060236),(2087,16108044367),(2088,8892384600202501554342),(2092,8265123235304366096417),(2095,8634085111984552419361),(2096,8634085138376321482785),(2098,1008911880251736097),(2100,4990044759108075033841701679734806),(2104,16108044394),(2105,15705047104),(2106,75263897281644985362677856),(2110,124807523049625),(2112,1917084),(2114,864777999538044961),(2116,15705309280),(2119,72846082666528056580374688),(2122,16107913306),(2123,131956025548831),(2124,16107962464),(2126,131956428505167),(2128,1139532215182966941),(2130,131954280882240),(2132,15704997946),(2137,1139534415279677597),(2138,873801143523885190),(2140,132504104640665),(2141,34155069282441684479819793),(2145,1139543212648308893),(2146,9187564045425672847533),(2156,9335110969819709972653),(2157,102815948218507),(2160,1040455772025577638),(2164,127008761233591),(2166,7932964730244871307328),(2168,574471886302310373981977960519),(2169,1400667868462891030),(2170,5132006769240551336075187836092438),(2171,626464155262989654142744985622),(2172,15827824379233628250182),(2177,136905372786883),(2180,626464155263030187089012916256),(2181,1108007568620937302),(2182,15839289450),(2184,1117016417478860920),(2186,9076843046387410714824),(2187,9187564043226314358984),(2194,12618117929806504124441),(2195,1966267),(2196,74962256293718163120111782),(2197,131956496654414),(2200,616563963369134864528970277043),(2205,15705071695),(2217,1020135437826175645975857856537),(2219,129205167005838),(2221,2398324455051618361358),(2222,15237447501882203758617),(2227,1116998822540869784),(2230,70730536107026071684268170),(2233,1117025214511415416),(2238,8670969619874309144715),(2239,122056462278801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c20580d71ad5 0x7c039840720ca 0x14a402d4073801e 0x12403980e880b7) (w 0x3c09a803d003e 0x274411a83c6803f 0xb6a039c3d10093 0xfc09a8e87191a)) (q (w 0x3c8328c0d003e 0x764156801e80f7 0x70447240d7803e 0x45400980411c22) (w 0xb6c063809d19ba 0x303401f813501ae 0x3c1e988c320ca 0x265c00f407b80f6))) (q (q (w 0x634063809f0202 0xfc09a83410e1a 0x125a04fc07b080e 0x442c09a84010de2) (w 0x240c203803d078a 0xf41e2910b12e6 0x3a603d8407007e 0x5406383c10de1)) (q (w 0x124c24b829d02ee 0xf407485a50b2e 0x7c01f800f026a 0x27e04f807b080e) (w 0x540638f190de1 0xf4249849702ee 0x27c020801f007e 0x10609a807b080e)))) (q (q (q (w 0x12c400b8079092d 0x4d401e84070082 0x1cc03d803f001e 0x12200bc07b001e) (w 0x5c008807b01ce 0x4411a4041801e 0x1f5a024c07b002e 0x1c8400b801112e6)) (q (w 0x1ce03d800f0082 0x1cc25882830fad 0x3c09a80410e42 0x10600b801100f6) (w 0x1d1c09e80490dad 0x12c2024c0410e4a 0xf418b828312e6 0x4403d800f026a))) (q (q (w 0x3e0248041002e 0x331c01f80d702ed 0x3e00f800f026a 0x15e46638fad0199) (w 0x39ea00bc14d007a 0x8dc522401f9c52 0x1a240318cd8807f 0xfe3fa8a51007e)) (q (w 0x144020c3b31bf5 0x14bc4328fa1004e 0x30c00f86891f5a 0x351200fc81306aa) (w 0x17c40986810366 0x4d401f801f000a 0x1f3c82f871d20c2 0x10200fc47d117e))))) (q (q (q (q (w 0xfe00f8bdd1f22 0x3dc03f88db20e1 0x37ec109832d014e 0x4d43fa803f051a) (w 0x1bd200fc01f17ba 0x1c7401b801f005a 0x3a9c521871c803f 0x10601e85d4807f)) (q (w 0x10602085a11175 0x121418580230115 0x31cc0608f6f18f2 0x2a0c31586750cbe) (w 0x19d41f64049844a 0xe3202fc35b00a3 0x144c25040739272 0x1a8433c856f0c5a))) (q (q (w 0xd4c48d40798902 0x1ee55983ed069e 0x1fe1078b792101 0x14a4437807b0e7e) (w 0x1e5401f86f5104e 0x390a00fc01f01c6 0xc3c00e84d70972 0x3ac39b8de70b62)) (q (w 0x180431686710d3e 0x28a45178661123a 0x204a04fc2770172 0x21ca00fc041003e) (w 0x34b41fd803d1ce6 0xfc37a847d003e 0xfe22c8bac803f 0x174c10b821d11cd)))) (q (q (q (w 0x313488a4041807a 0xf42e984a51176 0x161c4fe40a7893a 0x97a063c5d30b7a) (w 0x9fc77e40cd844a 0x174c4cb8efc81af 0x35e2e980d681cf 0x2a4c4aa84df088d)) (q (w 0x4314128873a81d3 0x29c43358c15008e 0x14b476981cf1a5a 0xfac04c85290a5e) (w 0x2fc404cc03d1a46 0x3de01e882e81e7 0x127407b83f51101 0x26424e86fd0132))) (q (q (w 0xf44548e8081ef 0x35c7ad41158456 0x3dc239849d07d6 0x2f6206bc09908de) (w 0x35c07981bf1272 0x35e04c80f707d6 0x1274294852f12a5 0x31c23784731e7e)) (q (w 0x19144d540f3893a 0x3dd48548fe516ea 0x3c2429485d3021a 0x20da095c46f090e) (w 0x2dd429789ab0c8a 0x4ac84a88091072 0x121c23785d301e6 0x31c5ba857281e7)))))) (q (q (q (q (q (w 0x25b449b843f12ce 0x28ec4ca412b8ba6 0x31c79e85d303b6 0x52624e89508287) (w 0xa6c6dd820100e5 0x5242e191150332 0x174c29484c50442 0x4ac0798143007a)) (q (w 0x35c237848708e6 0xfac04c849d01ee 0x44aa06bc09918e2 0x324a079c5330a52) (w 0x127437e40f7807a 0x251c01c886a8287 0x3a0401c89708293 0x5ec2eb8fda829b))) (q (q (w 0x121c1f583f50292 0x11bc0a68117093a 0xe437a4149807a 0x1ba4297852d0de6) (w 0x35c04c846f0292 0x1f1c750872c8133 0x52601e847a81af 0x25c40d881db0551)) (q (w 0x9e429a88291d02 0x20b40c3881f0f86 0xfb20b9c0e3007a 0x9c27d41778a56) (w 0x176c3a2418d8292 0x43a20c9c7d51032 0xf2c25288bb05e6 0x454c50c891d0a12)))) (q (q (q (w 0x236c1af419984f2 0x17344b1845108b2 0x22442d884d5096e 0x28bc44e86730ade) (w 0x174c0cc835b07da 0xce20dfc0cf04f2 0x15bc6878ae710a6 0x174c0cc835b113a)) (q (w 0x11dc0c981bf04f2 0x666067803d01c6 0xccc14f845f191d 0x2bc05b896912ce) (w 0x9e429a81ff0332 0x63423b8193007a 0x666071809902e6 0x6fe07182450f99))) (q (q (w 0xf2c2d884d521e1 0x6c407086610d4e 0x202c79580b704f2 0x6fc0cc8739109a) (w 0x2640b9818d08ee 0x24441ad915282e7 0x6a0cccdef02ee 0x4342548bfb0e9a)) (q (w 0x12200dc38505c2 0x19d40ea83ed0676 0x1e2c3d48def0c56 0x6e00d87651066) (w 0x2062024cf651725 0x7063cd874500f6 0x9dc4d089491f85 0x11dc0e081c384e2))))) (q (q (q (q (w 0xf40b98369031a 0x6643d241c78132 0x7fc406875d0f0e 0xda404c85350bb6) (w 0x1e920ccc03d0c66 0x33a0e4c77f00f6 0x14b43ca820f0566 0x73e3c38fc30f02)) (q (w 0x8c1f680010901 0x18ac49085ff0cea 0x37bc112880d0eba 0x7240e7807b206a) (w 0x11dc0e086330332 0xf40b98369031a 0x18fa0ccc1c70132 0x142453a8a1900be))) (q (q (w 0xc4c5478a6a80bf 0x88c00141c985e6 0x3bec03d875d0556 0xda404c81990546) (w 0x634214803d02e6 0x1443154003838e 0x14681a8def069e 0x25a40288bdb0e55)) (q (w 0x71c00187290e66 0x11dc31983690132 0xe0b9803d031a 0x40d411283571241) (w 0x4224405827707aa 0xc39c884d0f1a 0xda40c684770c66 0xe01e809902e6)))) (q (q (q (w 0x4d401684890135 0x2532001c0030137 0xa144c0851103ae 0x1401e8b1d0b8e) (w 0x5ce509888a800b 0x127c30481f30b3d 0x5cc4358947192e 0xc1304173807a)) (q (w 0x19e444689788333 0x28641ad83ed185e 0x9e41c78509093e 0x1471e8128838f) (w 0x71c1168fcd1782 0x71e13c85350ba6 0xa841248cab1251 0x3a9c45d81f30a7e))) (q (q (w 0xf42e981c710a6 0x18620e3c0e30132 0x127c01e81f30b3e 0x127c894803d0cd6) (w 0x3c740e7c1b1007a 0xf40c381c71fb6 0x5cc0cc81bf1426 0x8bc04441738006)) (q (w 0x174c199853f106a 0x14120e3c49f1492 0x95c2e9849f14ca 0x61c0ef82390fbe) (w 0x64c41641d5807a 0x3a040ea89708327 0xeac35041d5807a 0xb1432a838b0752))))))) (q (q (q (q (q (q (w 0x42489283cb0046 0x2aac8a98121123a 0x1e9440a817706b6 0x176c509880d0eba) (w 0x9e429a81d5016e 0x11dc0df8d690326 0x26401e81730852 0x1ce20b9c0e30006)) (q (w 0x4224418810d039e 0x5cc00187ab1e56 0x71a0c9c0031426 0x3cac294884908b6) (w 0x1f9c0c990891016 0x3caa0b9c00302e6 0x51c23b9089039e 0x5cc0718c0d037e))) (q (q (w 0x127c61341738006 0x6fe24f838e8327 0x22044a38c9710d6 0xbcc04f41c78006) (w 0x14bc5fc409fa0d2 0x3f0c0eac787071e 0x2f0442a809e83af 0x174c0eb805f1f9a)) (q (w 0x17e29a803d06d2 0x17c05c81d51095 0x26429a803d06d2 0x218405c809e80bf) (w 0x1e7440d8fdb1aea 0xda404c85d300be 0x724182405f807a 0x20dc563849f20d2)))) (q (q (q (w 0x1e2c84a852f0172 0x2642e9805f1012 0x2f4401e83690006 0x457202fc1c702e6) (w 0x120403c867106fe 0x11045d64079807a 0x27c05c8078813f 0x3c745e5819711ce)) (q (w 0x71c02f88531d4e 0xc04c85d317a2 0x17e01e817306d2 0x22673e80890571) (w 0x127c1c7820f0c12 0x174c3ea8c9710d6 0x12dc25d85d8813f 0x120400e816a838f))) (q (q (w 0x18b433880eb04ba 0x2c6c330891d0c02 0x174c0c9401d94d6 0x64e0b981c282d7) (w 0x127c212838f0111 0x1e4c502820f0cd6 0x1e047e187870a5e 0x7120e1c03d0ba6)) (q (w 0x120477689eb061e 0x1804338869f01d6 0x29ac5178661123a 0x11ac7ed40eb8172) (w 0x5ac7e687cd038b 0xda405c80eb05e6 0x11ac04440eb807a 0x14bc41b860d041e))))) (q (q (q (q (w 0x3ac40487c5212a 0x174c04f81930386 0xf40b980030132 0x1fc839408980be) (w 0x17c04481991d4e 0x226203fcbdb00bf 0x174c03f808990a6 0x17e02f803d0006)) (q (w 0x1cdc563819d0b8d 0xbcc51486610c5a 0xda405c8f2b02d6 0x42243c68277007a) (w 0x26402f884d00ee 0x252202fc1730006 0x176c3c08bdb0076 0xda45e587871f86))) (q (q (w 0xee23b8d69007a 0xbcc0b581c71021 0x9dc00e407784ee 0x8c045864e803b) (w 0x2aac51b8b6b123a 0x5dc1ad830b0676 0x274c39d407f84ee 0x33fa045c20f175a)) (q (w 0x22c2ef84c11306 0x214c03f9073041e 0xbcc45d8c271d4e 0x1dc03c84410ba6) (w 0x1ec406875d003a 0xec0e082771ad2 0xda402f84770c66 0x264001803d02e6)))) (q (q (q (w 0x7403b88531132 0xec03d880d0eba 0x2642e98d690382 0x11dc31983690006) (w 0xee0b9803d00be 0x1b241c98b5d05e1 0x246c70980550886 0x368c1798ae519ee)) (q (w 0x14a424f816b1092 0x1ce413b90891e56 0x1f9c426878d1016 0x17c23b86330076) (w 0x5cc1b480030132 0x17e016803b807a 0xdfc1e6856f0eb1 0x12bc56384430b8e))) (q (q (w 0x2f6c4058f2b02d6 0x2e400180990ba6 0x213413b803d06d2 0x5cc01d8c2500be) (w 0x213c01f916680ef 0x1dc23b8c0d01ea 0xec02f81350006 0x3d6a001c05f2112)) (q (w 0x11bc239849d17b6 0x127478e403b8006 0x522001c0030076 0x1ac201dc0030286) (w 0x3a440d880531806 0x1bdc4288cf50242 0xf437580990a52 0x1b6c00187990dde)))))) (q (q (q (q (q (w 0x17e001846f0dd2 0x2acc09083530909 0x11fc1e4407799ea 0x1e644885eb122e) (w 0x26403b805f0dbd 0x1ba436d803d0dd6 0xc23787990dde 0x17e00186e30076)) (q (w 0x30c44d1811111c1 0x1bdc2848633015e 0xc374803d0a52 0x21440dc8e7e80f7) (w 0x142403d8bb70542 0x1ba42e985290dee 0x18cc05780030076 0x1b7203dc03d00be))) (q (q (w 0x116c0028537036a 0x1b4c00186e7093e 0xc01d86e900f6 0xf402f8633015e) (w 0x1bca002c03b019e 0xee374852f004e 0x1bdc1c7849f0da5 0xec37484770a52)) (q (w 0xc37e8003000a 0xd6c33a8484800b 0x17e53a8a190c7e 0x14294846b0ded) (w 0x1bf400186e90006 0x160018e590006 0x1ba203dcdd51bc9 0x10ca001c003000a)))) (q (q (q (w 0x10ca002c5ff0bde 0x265c757407f84e6 0xf42e98b330b0a 0x2a52045c46f0006) (w 0x216c2bd8a6d045e 0x27e01e85d30206 0x2aa075d13105e1 0x191460a835f02ea)) (q (w 0x11bc001803d01ca 0x30546e98d5c8157 0xf42e9864501ca 0x174c1a840e58006) (w 0x3ab42df416b807a 0x2d5407389970762 0xc01e85d30af6 0x13841cb40e788de))) (q (q (w 0x376a0b9c03d0ba6 0x5220bac45f1fa2 0xa246eb4193823e 0x4346ca41998ba6) (w 0x2a8c13f81751fca 0xc0cc81930216 0x2762085c03d023e 0x19145e3417595f2)) (q (w 0x654001803d0c1a 0x22ec67b8fcc8333 0x121c07981991346 0x22ea085c10b0326) (w 0x64c08b827b140a 0x42c0d1816b11ce 0x42e001803d0ba6 0x1eb42f8860100fd))))) (q (q (q (q (w 0x19843bf879f0e9a 0x1fe05b8b93021a 0x9cc6f780050c55 0x20cc3e2878b0f52) (w 0x1605b807f0eca 0x96a03fc9cf01c1 0x17041118be304e6 0xf241bf82490ad2)) (q (w 0x2642e985eb122e 0x3c720b5c0030af6 0x64c24e8fdb0072 0xf40c3810b000a) (w 0xd247ea40058132 0x6665ed80048217 0x29e79e80a71d4d 0x66600181930332))) (q (q (w 0x8cc61088a90d15 0x6e66458032836b 0xe42eb85210735 0x45c24e84870346) (w 0x6d450288e68383 0x27cc08b81c11176 0x140cc81a30326 0x16001803d0ba6)) (q (w 0x3ba47fe8f5f00ad 0x174c12281b104fe 0xf40c3846f0006 0x301c0ba80ce80af) (w 0x1400185d309b2 0x8c02c41758322 0x5dc81a81091396 0x1f04405915b04e6)))) (q (q (q (w 0x14a4112880d0eba 0x47c0ff8fc31e36 0x41020bbc187016e 0x13640ba8c07094a) (w 0x174c0c8805702ee 0x1423780030132 0x5d601e8187016e 0x3b413882c303f1)) (q (w 0x9140d881ab1c76 0x2aa0c8c03d0ba6 0xa7c88185730536 0x2640ba819102ee) (w 0x14237811f0006 0x2ae01e8187016e 0xf426c832b0245 0xc0459127016f))) (q (q (w 0x48e49c85728117 0xc893803d053e 0x2ae00280ab0116 0x268c5728977019d) (w 0x176c3ed88bb0006 0xf44b8846f1e56 0x140558fcd0f9a 0x10bc5d680ce8157)) (q (w 0x3bc79e85bf0492 0x1400185d30af6 0x3ac1e741758156 0x10d44e3856b0ada) (w 0x127c27f82cf065e 0x138a075c5d302e6 0x394102829b06de 0x214c2ed85731596)))))))) (q (q (q (q (q (q (q (w 0x3ac83990891d4e 0x47c001803d0ba6 0x61c0ba817788de 0x5d60558005007a) (w 0xf407581771d01 0x140ba80e70006 0xe9c06740e78156 0x11bc79585db0fb6)) (q (w 0x3f34001803d12e2 0x2ac07387cd1176 0x9cc0284005800a 0x1ce439587290c66) (w 0x31c34b80b706c2 0x25a449b896d05f6 0x1cd40018099032a 0x9c3998731007a))) (q (q (w 0x33cc8628c8e8157 0x2ac4b48937053e 0x1cb40138003007a 0x13aa055c005004e) (w 0x259c45d8fcd08ee 0x2ae05589a3000a 0x190415b81fb1211 0x3abc24082710cf2)) (q (w 0x15dc54988d70882 0xc04c803d0ba6 0x284c1eb40b7848a 0x31e0d1809f007a) (w 0x3c744aa8a1d1525 0x127c29984d90c8a 0x68c04f80c71782 0x27e0018d6908ee)))) (q (q (q (w 0x107c15b81fb12fd 0x9240b583b10c76 0x301c2df80b904e6 0x3cf48398ea71796) (w 0xf42e9857b01de 0x11dc0d1847301ee 0x2ac04f80031ad2 0x12f475340c7800a)) (q (w 0x2a8c14d80e501cf 0x11dc0d1809f018e 0x140018d6908e6 0x15ec573409f8156) (w 0x28144348fdb0006 0x22ec7e684770346 0x14001809f12ce 0x11dc60640058156))) (q (q (w 0x12f4844409f88de 0x140168003181a 0x25b434b89368157 0x11cc24e84870256) (w 0x25451640c7814e 0x31c6f440f78fa2 0x31ec29680f70272 0x11cc07983c707a2)) (q (w 0x27c00180ab090e 0x4e43e6409f800a 0xb4795847312ce 0x33a002c005013e) (w 0x3dcc36b402d80ea 0x34ac1478a80813f 0x174c1478f608157 0x2cd2095c003007a))))) (q (q (q (q (w 0x13d41d1416b86b2 0xf45f0807515fa 0x3bc79e41758006 0x4945f94177955e) (w 0x8544ad849f06de 0xf42e98be10b12 0x2a8c0738191804e 0x52401381a302ee)) (q (w 0xa0ccc0050006 0x3fa40ff41b59b9e 0x66423b812b036a 0x3c9a0e1c005007a) (w 0x71e70285730a52 0x24dc78d82070645 0x214c5dc82e300ea 0xf431980030ba6))) (q (q (w 0x27a42a741c981c6 0x174c5f08645042a 0x1cc3d241d5807a 0x7fc29482010646) (w 0x71c0ea8ea7126e 0x18cc00181c30392 0x38c01e819908ee 0x5cc4294073800a)) (q (w 0x3bba0b9c03d0ba6 0xfb433c8c450be2 0xd6c24f90891796 0x174c26c86450b12) (w 0x15b20e1c03d06d2 0x74410081f5066a 0x2f047e18da9086a 0x5cc0e381c31d4e)))) (q (q (q (w 0x11dc0398d6902ee 0xda400185d30332 0x1ce01e800501c6 0x4ac43681b52001) (w 0x353a095c073000a 0x22ec7e682e3091e 0x38c001803d0256 0x2522095c073000a)) (q (w 0x3f341078cf711e6 0x1400189a31176 0x2524276419980e6 0x34ac557828f0642) (w 0x42a0e1c0030346 0x42e10a8be101c6 0x107c0e4c3930ad1 0x34ac2bd8e7d12fe))) (q (q (w 0xb8c10783490e76 0x66409588bb1f9a 0xc01e85d300e6 0x3052039c00501c6) (w 0x1b42095c4d90d2e 0x42545ce80550b16 0xda404c812b2256 0x29c01e800501c6)) (q (w 0x11bc07985d1018e 0x3dd2095c00300e6 0xa3c24681d51272 0x2ee42e880c70256) (w 0x3cc24e846f0006 0x3f32063c00500e6 0xc05380c70636 0x9aa053c073000a)))))) (q (q (q (q (q (w 0xc6c45d40c78072 0x121c0538117018e 0xc2d4807308de 0x339483a4073800a) (w 0x1fec07a8e1b1e8e 0x1cc09a80050006 0x26e04d8072814f 0x1cc09a8e150009)) (q (w 0x75443d40c78006 0x2ee407980c7091a 0x26c24e80050006 0x3ce5ff8fcc8137) (w 0x1403981350136 0x2abc4ad88e68137 0x68c01e85d309b2 0x4d4002800301ce))) (q (q (w 0x29c23b809b00e6 0x3cac0a28e0881eb 0x1cc09a82bd0426 0x31c47380f5000a) (w 0xc0d1803d0ba6 0x29e05384770136 0x123409b809f13e5 0x1403980ab0e8e)) (q (w 0x26c0bd8473093a 0x27e00180a708de 0x31c4738c130dad 0x5ec04f8967026e) (w 0x29c237849d08e6 0x1403981350136 0x16001803d0ba6 0x1ce002803b0291)))) (q (q (q (w 0xf40578d9f0c65 0x15c36f409b8006 0x136404d80770116 0xc04c85290dee) (w 0x1b6c01e86eb0dc6 0x15e00286e90076 0xa7c6fb82052189 0xc01e852d0dea)) (q (w 0x151c045c0050dd2 0x1bbc03986e900ae 0x1437c800515e6 0x3962039c26100af) (w 0xc02b809b81de 0x1bf204fc0050dd2 0x21a4072829b016e 0x2bcc3778073013e))) (q (q (w 0xc02b81a3000a 0x1437c80050c2a 0x1ba404d800280e7 0x1437486d3000a) (w 0x14b407586f48137 0x1cc04d86e90006 0x1b4a02bc00500ae 0x15c3694073800a)) (q (w 0x22a02bc0050dd2 0x1bac36f83f3036a 0xc3fd80e30dd2 0x1bbc02b803b0db6) (w 0x1b4c002803d0132 0x1bf201dc0050dd2 0x1bb401d805702ea 0x64437b408b800a))))) (q (q (q (q (w 0x1ba40bb852910d2 0x68c02b80050116 0x1bda045c0030076 0x70c2938df70216) (w 0x15c002808b0de6 0xee001803b0346 0x14b41f98a590de9 0x1ba437586df0132)) (q (w 0x1fec071803d0db6 0xec02b800308ee 0x1ba403980050dde 0xe0028143000a) (w 0x13640238a6f1459 0x3be2002c03d0ba6 0x11c60a8005218a 0x188a01dc0031716))) (q (q (w 0x11e26c80470b8a 0x33d41088e910d75 0x117c7fd80af0096 0x14a43da83330bea) (w 0x42a43d387a5085a 0x9c01e847b030e 0xc0d8896b048a 0x395c7fc40578ba6)) (q (w 0xf440381150a52 0x22e5ed837a80e7 0x45473c407380e6 0x38aa04cc03d100e) (w 0x26e001822b04fa 0x48414f82050e21 0xf42948cf504ca 0x17f4539409f804e)))) (q (q (q (w 0x98c1798a2e814f 0x381412a866b06e2 0x33a055c03d0ba6 0x91404f80ab014e) (w 0x6c4089809900e6 0xf423d80570136 0x24940944073804e 0x27ec72a821100c2)) (q (w 0x44c00185d313de 0x79a04cc1b1007a 0x26c04c8073015e 0x6c401e80570226) (w 0x2b9c06740578006 0x3fec7748aff00e7 0x6c44b58003032a 0x77403440998ba6))) (q (q (w 0x36ec0fc85fd0406 0x129404c8e3b01da 0xa8c2168ecf1942 0x9c001803d0ba6) (w 0xaa442440998362 0x42243d5852903b6 0x6c404c80571016 0x15e013803d08f6)) (q (w 0x17c409080bf0855 0xd8c24281090cf2 0x1d243c7855b0d72 0x2a45e4409b8f0e) (w 0x1c1204fc3950006 0x2a404f810102be 0x401453f82f10e96 0x26c1088b5d17d6))))))) (q (q (q (q (q (q (w 0x2f8c01e83690006 0x7442a0409b8f0a 0x2bc04d8425040a 0xa7c5ed877f1946) (w 0x2f2c3c087871f86 0x9c23d878d125e 0x26e01e805706d2 0x1e9c3d280770f3d)) (q (w 0x37e412c409f8182 0xadc14f84a503f6 0x9bc31d881517b6 0x1f6c40c8f2100f2) (w 0xf41b480c100ee 0xda404d808b14d2 0x33a053c03d00ae 0x1b542c9844109ce))) (q (q (w 0x206429488790182 0x29452540a987e2 0x2941c08ff6814b 0x2a41088b5d02be) (w 0x14a43918879053e 0xdec1f888011032 0x304013847b0006 0xda4053809f044a)) (q (w 0x29604d803d00ae 0xadc5bf806d00b1 0x18ec33980230212 0x3c845d980791ede) (w 0x30403b875d1032 0x2dfa036c22506d2 0x1f04054cab30a4a 0x27c052806d0faa)))) (q (q (q (w 0x26c0608027014e 0x27e01e805706d2 0x33c488863714e9 0x21245ed87ab1bde) (w 0x202c32b90890a52 0x30404f884d0f8e 0x11ec02b83690136 0x2bfa02bc027007a)) (q (w 0x30dc854819506c2 0x376c0e98e3b12d6 0x6c45e681ab1862 0xc01e85d30516) (w 0x1ed41f5803a8137 0x1e7c06085291946 0xda43bf90a90f4a 0xec3cb409f807a))) (q (q (w 0x1482740a59796 0x2ae5ed80a7894a 0x2ac5ed80471d4d 0x129488b8ea6808f) (w 0x11c20d8bdb0157 0x26c04f803d0006 0xf404c847a808f 0xb9c38f4099804e)) (q (w 0x2e2c29485d10076 0x26e1f580a70006 0x1af204fcbe30149 0x12141ad836301ee) (w 0x27c06080771566 0x11c29d85290136 0x3ad40674077807a 0xe8408d409b8006))))) (q (q (q (q (w 0x436419784310442 0x26c0e383811d3a 0x14ec060809b8fb6 0xc5c58225007a) (w 0x12940028ea6813f 0x1c3c1f5809f000b 0x2967988420813f 0x304112809b0e1d)) (q (w 0xc5c5803d0a76 0x173c0674005800a 0x143c067409b8a16 0xcbc052835b0696) (w 0x1c3c20d8669013e 0x14343853b0182 0x1f6c013803d08f6 0x1420d80ab0006))) (q (q (w 0x26403b87c10f0e 0xf423d8003008e 0x26a002c057004e 0xec20d8687133e) (w 0x14a442484d90077 0x143f3880b2112 0xf423d800300ae 0x3ba40394005804e)) (q (w 0xa7c0d88333191e 0x33a023c027007a 0x15e03c863b14ea 0x24dc4b4844500bd) (w 0x33c01e873507e2 0x1d140238d7f0e52 0x9c49b89690e5a 0x11c4b6803a808f)))) (q (q (q (w 0x1cc44b489370e72 0xc01e847b000a 0x17244314005804e 0xee001803d030e) (w 0x291a023cde31f91 0x9bc41d405f8416 0x1de8508b3280e7 0x2d7453f845305e1)) (q (w 0x504027809500f3 0x14a423d81350006 0x230c832803d1126 0x13e013800507a6) (w 0x212403cc21100f1 0x224c23d8529009e 0x419401e81350006 0x1401383d31186))) (q (q (w 0x256086810e809f 0x9c002804f1f19 0x11ec03c8936809f 0x230c832803d026a) (w 0x9c027800507a6 0x9c02789690006 0xf401d8368800b 0xee5ed8fe4804f)) (q (w 0x310c45e80c51bf9 0x141a027c0031ff6 0x1e600a82cf0302 0x174c7678069009e) (w 0xca2027cbcf0006 0x1f3443583f100da 0x9c01d82a3009e 0x47c23d8bcf1c4a)))))) (q (q (q (q (q (w 0x3f3400289a3007a 0xee0028f2b000a 0xc7fd8c950e75 0xc2e98ecf00f2) (w 0x3040664069979e 0xfc480c8ca28133 0x143e6886b0a5e 0x30402b409b823e)) (q (w 0x1f0440c878707e2 0x1a45e780270136 0xec1088e2517b6 0x268c01e811f08f6) (w 0x3f340028f2b000a 0x2f6c0344027800a 0xb2201dc21119ee 0x278c2e0805789ca))) (q (q (w 0xee01d804e80d3 0x170c2e080571c3d 0x1fc41388fd30d0e 0x174c7ee852f036e) (w 0x13e08f803d0006 0x170459482c91c09 0x38dc4bb8fd30d0e 0x15e00185d30fb6)) (q (w 0xcc39d88cf00d1 0xc2e98fd30d0e 0x1e6005807880d3 0x15c0348211009d) (w 0x33dc5728bdb0076 0x11ec5e78079004e 0x144d1803d023e 0x1ba013c0051f9a)))) (q (q (q (w 0x11dc4b3403b800a 0x3f3401380050076 0x7c42834027800a 0x1d0201dc015059e) (w 0x1cb43a28d7f0a6a 0x9c00288ba809f 0x15e1028c5a804f 0x13ea034c13f1695)) (q (w 0x9c002806908ee 0x38c2002c0051e56 0x3c74002846f093a 0x11cc3a38005093a) (w 0xb1a002c005093a 0x1a600180279e72 0x2604650406f800a 0x41f45cc80098012))) (q (q (w 0x174c63289c102c2 0x2ffa03cc003007a 0x24c204dc00302de 0x27e0b78b991272) (w 0x2203ac0750e49 0x1ba004c03d0ba6 0xf40c98079005a 0x27c002406f800a)) (q (w 0x11bc03c8edd0006 0x2522037c00500de 0x42e4001409f8526 0x25e414b8d30814f) (w 0x38c019873b03ca 0x29c04f8003041e 0xce001800500de 0xce019806f1f99))))) (q (q (q (q (w 0x140c684771455 0xcc62780030066 0x9f41178268800b 0x1400185d30362) (w 0xa442bd8e4c8067 0x7c2037c0050006 0x6a44388dc9018a 0x27e00185d31bfa)) (q (w 0x1fa053c1f91861 0x1a1c050407f8c5a 0xc549851b2142 0x270447340a1800a) (w 0xc01e85d318ca 0x327c47340ab800a 0xcc04f81f312d6 0x1401e85d30362))) (q (q (w 0x420400281be816f 0xf418c40bf8e4a 0xc6a18148818b 0x16ec6d140c7817e) (w 0x1ab2066c03d0416 0x30c6d2809d00c6 0xa741258a4d0316 0x31c06280cd10d2)) (q (w 0x2dc71980bf0296 0x52400180050ba6 0x15fc6a685cc817f 0xb9418240c5800a) (w 0x2b1c0628ad319ce 0x654002803d093e 0x31e05f8ea70066 0x45b4025839f03f1)))) (q (q (q (w 0x6c43fe81f31dae 0x1400185d3039e 0x2b1c0d385c681cb 0x3a9c002803d0c32) (w 0x52405f80c701ca 0x31e2bf8ae6817f 0x1406380bf1fb5 0x39405f88ba81cb)) (q (w 0x82c159872481cb 0x3940a48a051086 0x8ec0d7818281d7 0x30ac68b8c8119f6) (w 0x27c4348a4d195e 0x22ea076c0050ba6 0x33fa075c0bf01d6 0x3f408081bd16c6))) (q (q (w 0x1940938189013a 0x19b4719848b00ce 0x32bc473809f0416 0x52c002803d0ba6) (w 0x62204ec0030292 0x69403380651d0e 0xc0a58a051086 0x8fc0478f0481eb)) (q (w 0x3b434d8c810b22 0x27468b80f50d16 0x174c07280eb0296 0x2fc0a48003000a) (w 0x522047c0bf1f9a 0x276001808f0686 0x1404e892710d1 0x52404781551732))))))))) (q (q (q (q (q (q (q (q (w 0x26dc803408f8006 0x18c3408a4501e2 0x130467f846902a6 0x3bc0378387033e) (w 0x654527857b0522 0x23c0a48003000a 0xc440dd8724813b 0x3b5409280630a2e)) (q (w 0x31142a2818b0056 0x440c1258645040a 0x21a400184d9149a 0x23c0d18149013a) (w 0x39c047402b800a 0x3142015c1490056 0x293c20d841300ee 0x23c2bb8acd0006))) (q (q (w 0x3f3203bc0050ba6 0xd941458cbf040a 0x2b3403b886911ae 0xf400185d30aee) (w 0x1404781a30292 0x8440f540778056 0x1dc0158fda813b 0xc0a4808f1e86)) (q (w 0x1de0028a128057 0x172047c0050b65 0x41407e897f077a 0x2fcc7468125024e) (w 0x92c0e682051c72 0xf42e9829d11ce 0xc05b802b000a 0x1b140338e7480bb)))) (q (q (q (w 0x1740d6820b12b2 0x23c893803d0ba6 0x293a02ec02b0292 0xf45aa8d4917ea) (w 0x17205bc0050006 0x17601580050772 0x239c0e680770371 0x23c002803d0ba6)) (q (w 0x1a2c55e9156817f 0x91a072c00505a6 0x63c47d80e517b6 0x524047803d017e) (w 0x1d402ec02b00ba 0x2aa015c03d0056 0x17401580030432 0x38f41088df88057))) (q (q (w 0x10d41ce8bd303c2 0x174c24f8443179e 0x72202ec02b000a 0x111c2bf88db122a) (w 0x142e98c9b0a96 0x3143924075832a 0x84467f80750982 0xcc719819516ba)) (q (w 0xb1c02e85d3000a 0x1c92019c02b0006 0x1402e80331b5a 0xce001802b058e) (w 0xce019806f1601 0x5fc2b6809300e1 0x262465880910776 0x38f416784351d62))))) (q (q (q (q (w 0x33dc34d8bcf2252 0x127c27f800907ae 0xb1c002803d0ba6 0x24aa02ec02b0006) (w 0x1c60c583dd0476 0xac44be804b1212 0x25ac002853f0422 0x1c203ac5d30362)) (q (w 0x12c678890917d6 0x1d47e48dbb0406 0x142e981b112d6 0x1c6542809c8097) (w 0x1cec01580050a2e 0x36ec00440758422 0x1c7c13787228013 0x1c2415a8fc30123))) (q (q (w 0xf40c3802b08ee 0x38cc39280750127 0xb1c2e9805d0096 0xcc01580050006) (w 0x17614588c08097 0x3a454984550d0d 0x38cc39280050006 0x24101804b00ba)) (q (w 0xc16385d30066 0x33fa019c02b000a 0x69c1048dd50b8e 0x12e002803d031e) (w 0xb1c02580330e29 0xfa019c02b0006 0xac01980cf000a 0x10c481385908097)))) (q (q (q (w 0x13fc1eb869b1962 0x24002803d093e 0x36c4753405d8056 0x24067802b08b2) (w 0xcc025805d0056 0x158c026843c80bb 0x25ac334823b0306 0x30a41eb81ef1c56)) (q (w 0x174c1458bcd0362 0xac0018005007a 0x38cc05080ce809b 0x12c004805d009a) (w 0xcc01580050ba6 0x127c02f91288067 0x12e0d38005007a 0xcc02580cd1d4d))) (q (q (w 0xce002803302e6 0x2b843088bed0309 0x142e9827d1446 0x15b2025c02b0006) (w 0x36ec34e819b086a 0x140a026c0050ba6 0x1340e885110222 0xac00182c70096)) (q (w 0x2eb4596804c8097 0xac002804b08b2 0x2941f8886a8097 0x1763e682630e7a) (w 0xcc025809f1f99 0xaca025c02b019e 0x2eb4596804d0416 0xac002835f08b2)))))) (q (q (q (q (q (w 0x304121878680bf 0x17475b8f5880eb 0x61c002800300ea 0x11dc0258033007a) (w 0x442204fc02b06be 0x2863a28d7f07e2 0x1c21a84f71871 0x28403a809f00ba)) (q (w 0xcc01e81870ba6 0x13423b88c30096 0xd7c22c8bad165a 0xac02f8263000a) (w 0x212403a90ba800f 0x1ce440586570d92 0x1402f80070f8e 0xf40c3802b08ee))) (q (q (w 0x142403840078096 0xd2202ec02b000a 0x24a02fc02b21b2 0x12c719800700ba) (w 0x17638a85d3000a 0xac002804d007e 0xfe019804b00be 0x1c667e8de71031)) (q (w 0x62402e8459170d 0xfc1048dd5200a 0x38cc0158003000e 0x33c2e980050096) (w 0x143c3c440078056 0x24fc566841b0d0e 0x1400185d30aee 0xa64148804c807f)))) (q (q (q (w 0xac001805f007e 0xcc003804b019e 0x1e01988bb0056 0x8cc4de403394d2) (w 0xd6c2b7854b0942 0x12142d784d506fe 0x19e435388870792 0x30413a807f0cc2)) (q (w 0x449c0198bcb128e 0xf41b480050116 0xce0038bdb00ee 0xcc23b80051ad1) (w 0x1c5ed90890056 0x3acc0308b9a8067 0x48a01fc00521b6 0x140b9912700de))) (q (q (w 0x1a019c0070066 0xce01988bb17b6 0x230c01f807b0011 0x11dc019808f07a6) (w 0x4c400380050056 0x1e01584770066 0xb400380690055 0x1c01e802b00f2)) (q (w 0xc5218fcc8013 0xc01380070012 0x1c01680070056 0x302c003c02b007a) (w 0x9e5f880068013 0x11bc002809b022d 0x82c473402b800e 0xf42e980570bda))))) (q (q (q (q (w 0x1c243846f000a 0x15bc49688e6805b 0x28642d7837f0a32 0x18bc33086a70792) (w 0x9d424c807f07d6 0x214c68b8947115a 0x174c01c87730382 0x29a408b849d090e)) (q (w 0x3ec4060800302c6 0xac01389f300ee 0x14003846f029a 0x23c016402b807a) (w 0xac5ed88ba805b 0x11cc24e8747004e 0x142c277402b800e 0x127468b862f090e))) (q (q (w 0x1c20b85d3000a 0x16446a640338006 0x1c24e800508ba 0x12641dd819e807f) (w 0x3bb442e403f807e 0x10427488e68097 0x14001803d0ba6 0xac09a800708de)) (q (w 0x354c6558248809b 0x22b4021804d1a92 0xf40198f0b0932 0x4d4243846f0006) (w 0x1c24e8d170056 0xfa019c5d3000a 0x121c23780050b66 0xac09a8007093a)))) (q (q (q (w 0x3441088f96807f 0x11cc24380030072 0x1408b802b026a 0xb4296800708de) (w 0x12742e98d17007e 0x11bc002811700ee 0x15c551402d800e 0xb40d180b70382)) (q (w 0x11bc002811700ee 0x174c044402d800e 0xca01ec005007a 0x1408b803d0072) (w 0x2c7a019c00708de 0x1264551804108ba 0xcc20c81a3016e 0x29a401687db210a))) (q (q (w 0x11bc0018009022e 0xac09a8473090e 0x1d1c002800713e6 0xe0038473093a) (w 0xac09a80050679 0x29a001c0270006 0x185a002c1b108be 0x201441140078006)) (q (w 0x9e0018aa48013 0x1c4c09c88230dd9 0xae00187c50fc6 0xb60698ddf0bc9) (w 0x120405e83f706b9 0x29d431f876b0cea 0x14b43d9874d0f5a 0x1e7c3dc877f0f76))))))) (q (q (q (q (q (q (w 0x254013810d0f56 0x18147484033823e 0x159a01cc6370d76 0x1c9c32d8abb123e) (w 0x1ecc01fc7bb007b 0x434019852d0f46 0x1ecc0df87ba8067 0xce08680330a5a)) (q (w 0x674389851d0395 0x37bc62c80af1dee 0x29d46dd86371222 0x1f8c1c781971ea6) (w 0x2104001878b04ea 0x10641f87a9004e 0xae08f802b20b1 0xac02081bf1081))) (q (q (w 0x3dec01987c51072 0x20640168f708057 0xc2ea402d8006 0x106001887c8067) (w 0xac021d0971e35 0x13605d85e28057 0x38b202bcb270e09 0x2cc4136405d8282)) (q (w 0x1104241405f8a12 0x29d431f86751576 0x1eac35d83630f76 0x9c3d287b90efe) (w 0x1a68118aba80c3 0x1c146b788f914e9 0x14242e7844108b2 0x1c52034c06900df)))) (q (q (q (w 0xac01380691dd6 0x9d4026892080d3 0x1e743bd8861044a 0x9c03080691102) (w 0x206c034811f1a22 0x1e8c02f404d80d2 0x13401587bb00c3 0xc4c7805e80d3)) (q (w 0x2bac16b888480bf 0x1c9428e86690006 0x2a0c0ce80af030e 0x18dc48888cb1bde) (w 0x201413a8225056e 0x14cc04340758006 0x1d4430877b00d6 0x1a402f88810f3a))) (q (q (w 0x1360158027009a 0x64215405f9e36 0x1c7c22c8aeb0cee 0x2c442a87710212) (w 0x17c026802b0006 0x68446540698a52 0x5f42ac86930c5a 0xfbc126867f0c3a)) (q (w 0x2bac1bf86770032 0x42438f89bb08b2 0xc058877109e6 0x3b2c76786e88033) (w 0x1ae13882790a1a 0x20641f8802d030d 0x375c0ca8afe805b 0x14d4138806b1c76))))) (q (q (q (q (w 0x206440a81b1005a 0x1a3c58b402d8b46 0x184c0be80250c4e 0x1c3c2f184590c1e) (w 0xb43c38f21044a 0x263c034880d0eba 0x13401584f3096a 0x12fa02fc00300be)) (q (w 0x17c40d805f009a 0x116a026c04d2132 0x21f202fc003131e 0x10ea026c003009a) (w 0xac001870913da 0xe643a94069809a 0x155c80f82cb07c6 0x1ae00187bf0b42))) (q (q (w 0x61c1f880c10151 0x9143c080d700d6 0x47c034832f0662 0x1f043e387d50056) (w 0x17c3eb4069809a 0x4294026802b00d2 0xaa026c04d0f82 0x44448b9405fa056)) (q (w 0x29d4030803880d3 0x1e943bf80c10f76 0x9c08e8069030e 0xf0a01cc02b009a) (w 0x894639881b06ae 0x1c944118b271342 0x61c81580391576 0xac02682f7023a)))) (q (q (q (w 0x289201cc003004e 0x163c33e83311786 0x1684177843b151a 0x3fac00185b70922) (w 0xac02682f700be 0x2a1c87a40618072 0x1aec3dd80c1054a 0x2f94060902b2176)) (q (w 0x1a63d287b50efe 0x15c11285290031 0x325c030818700d2 0xac0138039096a) (w 0x7f43614019809a 0x18dc45782b702ce 0x3046f7870f1222 0x6440a87871e42))) (q (q (w 0x1840c3806905ee 0x1340138039192e 0x10401c8feb0056 0xe655d87d68033) (w 0x13401590a511b2 0x2d200cc0190f82 0x2aec05a404d8062 0x427400c811f009a)) (q (w 0x6408f88930282 0x12c42c089d0809b 0x187c1bb808480af 0x1860018135023e) (w 0x16d4192852918f5 0x15c2278061026a 0x64026811f05ee 0x62030c0030056)))))) (q (q (q (q (q (w 0x62034c0611f96 0x113c0b6406b85f2 0x15c030806900d6 0x64351811f05ee) (w 0xe200cc04d0056 0x6401cc70913da 0x643e090a50056 0x136001898e8033)) (q (w 0x2f2c844837b00d9 0x18608f818700af 0x42a40308ac50c41 0xac0268019094a) (w 0x18600c8ea7004e 0x1a625284db11b9 0x1a40c380570f75 0x64252811f158a))) (q (q (w 0x379c038887880af 0x19a402b8ea680d3 0xac0308459100a 0x50448040578032) (w 0xac08f805720ca 0x1861ed8dde80af 0x263c62f82d90871 0x1ae2528ac50006)) (q (w 0x47c0c383f100d9 0x1b40358f1c80db 0x422485480271796 0x640158ea7128e) (w 0x6408f8f8d00ae 0x3b2a02bc01920e6 0x1b62d181b10a1a 0x22ba02bc0570081)))) (q (q (q (w 0x47c02682b5026a 0x17e02f8056809b 0x1ac21c83b5066d 0xac78e800318be) (w 0x3a9c02f801900ae 0xae001887d0032 0xac4d1838f1175 0x3bac0158fd880af)) (q (w 0x15e01588bb00ae 0xbd202fc06f1e55 0x169414a406b8c26 0x15c0158fcc80e3) (w 0x15c0158fda80af 0x1d617689ac80af 0xaca03bc44d1859 0x82c2fa40798422))) (q (q (w 0x15c65780c70566 0x1eec0158fe31fe6 0x2e3c544870080f7 0x82c3b3407f8006) (w 0x1ec08680c70566 0x134c0158caf00ae 0xaba042c02b00f6 0x1fc31286650642)) (q (w 0x13cc284910d1512 0x1ec042834c80ff 0x1ba03dced90056 0x1fc5428f2b013a) (w 0x21ac45d80070a12 0x15c03d898f0056 0x3f6c0158fcd0006 0x1ec01c80578056))))) (q (q (q (q (w 0x15c812805709fa 0x15e02e80398056 0x1b8402ec9731db1 0x4e409e87a30d76) (w 0x15f402e86ec80df 0x4e4037810d0fc6 0x15e01c811f00ae 0x2600180090df9)) (q (w 0x46202ec0030649 0x47c832813500ee 0x15c0a0811f016a 0x13401c406f8072) (w 0xac3e6806f00ae 0xe60018b0e8057 0x2692026c0031775 0x5aa02bc5090ca2))) (q (q (w 0x1be12f810902f2 0x5c424989f12075 0x89403740778006 0x1ee0718bfa80df) (w 0xa419d82d50c05 0x121424083830616 0x12e44d804b0796 0x16aa042c16912dd)) (q (w 0x67426a825f0aa2 0x2dfc1ad90510a96 0x181444885eb0ce2 0x3045b5889b0c0e) (w 0x4242408787e2 0x5942ff86751ef2 0x97c00e862b0046 0x290c0ce86e90106)))) (q (q (q (w 0x20343ae870f03ee 0xfc4043852d00a6 0x83c1128947003e 0x3a9c0718bcb0182) (w 0x37ac3374001a152 0x761388277057e 0xd5c61380850e1d 0x19ba042cf6f05e6)) (q (w 0x2141fa82bd02de 0x4844801d18e6 0x2f2c11280c1041e 0x251c75390a9094a) (w 0xacc3ce400181c6 0x38c7e18085841e 0x19c40258098810f 0x181444885eb122e))) (q (q (w 0x12e0608b6b0c0e 0x16431586751421 0x97a02cc10900de 0x86010802321e6) (w 0xfcc3ae80591029 0x12d40258021023e 0x2982011c0c1044a 0x7dc0fa84c31ae6)) (q (w 0xc060820f0baa 0x12d402580530046 0x21e452187228047 0x1bec1f888190a52) (w 0x61c00080870046 0x1494242400188fa 0x1dfc3d38ab30182 0x38c23e80010f4a)))))))) (q (q (q (q (q (w 0x5bc4ef4001830e 0x1e342c187048047 0x5aa025c18701c6 0x2641e581790052) (w 0x181c1c485eb122e 0xa60608b6b1136 0xdfc1ab90330871 0x18ac32f8c790796)) (q (w 0x304112802100de 0x2b6a010c0290006 0x3dbc36486ef04e2 0x42641ab80551aa2) (w 0xa4010880b109a 0x16e443d40218182 0xa643c83f50dee 0xfd437485b91035))) (q (q (w 0x426401485291032 0x1bec52187148053 0x1be81c881880b3 0x9c400e8fef057d) (w 0x216402a8fb8803b 0x8c037801d18e6 0x83c4c7805900ee 0x89401083eb0052)) (q (w 0x7600181870096 0x181c2a8889113d5 0x3045b5889b1242 0x130c4f3402184ee) (w 0x14c02a81f70d76 0x8c54386e10042 0x14a43da85d5041e 0x1ee43d2877f0f56)))) (q (q (q (w 0x38c000801d0f46 0x23a40018187096a 0x4262000c0030082 0x9dc00d401d98ee) (w 0x4341f88a430dda 0x11f40718f071dba 0x484b401b8182 0x23a40c340219e36)) (q (w 0x84000807b0036 0x8410783d90006 0x38b400dc00310fa 0xb3430d40238002) (w 0x2102014c2d305be 0x4343f18839007a 0x601180210002 0x1e8c3d5803f2151))) (q (q (w 0x10400d80210002 0x37ba000c003161e 0x3ce4374401b9536 0x401409480810a52) (w 0x28c09d820d17d6 0x408f90991d4e 0x25bc38740218086 0x8345f5900500b6)) (q (w 0x11f400e8ea7026a 0x1254503837c803b 0x1a8c00e902b0006 0x40108ea7026a) (w 0x2ffa00ecf1b212e 0x600e8001026a 0x3f3200ec01f108d 0x445d401f8002))))) (q (q (w 0x840e2801e8043 0x4401d40018002 0x201200fc2d30016 0x8616982cf11c2) (w 0x1d1a011c003025d 0x3454692403b8002 0x26e469280c90ebe 0x10e0019046807f)) (q (w 0x24da025c0030259 0x133c01f40538002 0x1a42208ad5152e 0x6c315865f0cea) (w 0x61c78d804b015e 0x2c3c02985d511d2 0xdc00301e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953534495),(1,223),(2,127005875159182),(3,1499250),(4,1135039612349292568),(7,1761313),(9,98967590600851),(11,118208171581585),(12,9150643533478849101855),(13,326710122860279134121321049831929763258400),(14,128657894416490),(15,1925315),(16,16175161539),(17,10738720910),(18,11438305440069220491314),(19,1892535),(20,1117027963626119363),(21,136352328269855),(22,22655951787956629206257432600009619672626415280160),(23,8671010151721199214625),(24,9335137991967364071457),(25,246),(27,9664471073),(28,2040039),(29,138551418634398),(30,9335137998014946754675),(32,1892466),(33,1058470167984726155),(34,9335047882586253582369),(35,74962256293718160636829811),(36,284753715345052498620337020950),(37,10738720918),(38,2039991),(39,5030631850959625915637973905571870),(40,156546007458148055864755836975851614969878),(41,131954348867742),(43,626470506330021851826008490128),(45,131950657454159),(46,1080969474289303585),(47,344405803084298522599746546520521731219488),(48,609131486876633699266650751091),(53,1328616871293452360),(54,571986937915114554884334076019),(55,1116976276444995662),(56,968376186748067955),(57,4868318083307114444611828096360480),(58,626472622171607639256303214706),(60,139104396075153),(62,42041886295828619415887038280378007704),(63,76473708761182573487202418),(65,1116976275706552375),(66,1085496715766054966),(70,131952066846832),(72,614090800790546542094801362976),(75,33853797224880091947393058),(86,15100985398),(88,131956093378672),(89,135801901146166),(108,626472622171607642007163068610),(110,9150553421901131235448),(112,130872344585080843985477654),(113,1581239),(121,15436619936),(124,14362001441),(127,138553566388383),(129,9187518997881440100524),(131,8523359635189951357043),(142,1892567),(148,131951194357894),(171,1013430876934234265),(173,9335065929973467701393),(193,873796743799586950),(195,14362820694),(197,873793445264703622),(203,139104395567159),(214,132506654679182),(229,9335137978771412787357),(238,129758144454795),(241,8191178614880561406016),(275,1597547),(276,5050929125818863023243814822477969),(288,106691467167172814170374178),(290,15503646784),(297,156547503123621811077211596800599508926496),(305,131956428898385),(311,36574175444400187866800160),(320,1121523866068074662),(339,999899733798363233),(345,139104396075184),(360,1035908187906162767),(376,116561924391106),(384,8560329705973458714759),(386,117661167575174),(388,107213860454534),(392,123159598211216),(398,132506252222623),(404,15436529718),(436,14362787926),(442,8265006123571307733025),(445,1117021365481447511),(455,1139543212648317146),(475,8523413693229624975475),(483,864778000075456545),(495,1008911879848984609),(516,1121515618656944322),(520,9335110970919087521945),(522,9335174021313266729120),(526,1008913531800780833),(529,76473708761182572614697112),(531,5030646715912979893412611723821206),(546,139104127008798),(559,127005875413142),(560,75263934305757314929655965),(565,139104396075201),(591,129208120270962),(594,15705333875),(600,864778000343892001),(612,999886538988003467),(629,1085496718249443546),(631,9150670557827942711496),(638,16107700288),(673,1139534415548457120),(686,15100797073),(690,9335137998014946812064),(691,9335137992516784636064),(696,13872496542212319518776),(697,9187564043223227007144),(710,1670888794243072032),(717,16577781874),(718,16577650802),(723,9150697576126098096243),(726,75263934305749616066535569),(744,136904701403248),(750,13872496542762679066649),(752,6711361570),(755,614092615581615862796298305670),(756,626471715477224913887389417666),(788,1121520016837673154),(790,3547447),(800,3547457),(806,76473745632143924931395778),(813,9335137998014409965762),(817,8892344074404871291040),(826,3514721),(827,1080944184179867760),(835,1121515617918664857),(838,3383667),(848,36574286124867380379582496),(888,1013426478418247825),(915,139104395993293),(937,864771402066083904),(943,80273610948686),(948,1008886590141939808),(972,1008889883777048600),(983,8302034753245873905809),(984,76473708666583888547807384),(998,15436611648),(1038,98967590625448),(1041,8892344075502973329561),(1052,15705260122),(1061,8855256894083166822423),(1071,1116991675178483832),(1077,16644882552),(1083,9335137992516717527200),(1086,15503966322),(1087,134702188298408),(1091,15939103901042480971832),(1096,3449209),(1097,1008911880251097121),(1100,12550733938),(1102,36574286124865180886564896),(1106,8302030247998388715677),(1107,16711925874),(1110,1013431425616593053),(1113,123708011618457),(1117,1917158),(1121,1008911880251637793),(1122,7158178972145177116786),(1123,123705729663121),(1137,1139544860841803970),(1140,15503966423),(1147,2892097),(1150,8892344075504450085024),(1153,138548264124550),(1160,3383607),(1161,2810167),(1162,1139531664017686696),(1166,3383639),(1173,127005875388566),(1177,1139534415481290912),(1179,16107421726),(1180,1532077),(1181,122056529404043),(1182,999887088878035091),(1185,9076766450004876509330),(1187,16644915320),(1188,16174817464),(1191,8302030243596516327454),(1196,1108018014988058793),(1198,123708011520153),(1203,15436333086),(1204,15704768542),(1209,1139534413803233425),(1210,98967926169768),(1218,118208171581593),(1228,1008911880117420065),(1230,135797739929686),(1231,8892375600152152965314),(1232,1116998272919207993),(1233,15436898419),(1236,1139543212648317098),(1237,1058465771280498856),(1239,7084369466306188484638),(1242,999899733328912537),(1246,132503232209073),(1256,864778000343957537),(1275,999899733328912531),(1280,1013431976446238880),(1281,5030631860934739919242770175426704),(1286,123705729622155),(1293,1013430325702025373),(1295,129203757637771),(1298,1108012515953549478),(1306,132502963167313),(1310,1139537714217492667),(1316,1085494518957400233),(1333,12618009843414642122777),(1336,1121530463808970968),(1338,792358098593123057195991621664),(1342,8523233532200489115763),(1373,139104396075228),(1394,1085496717980950733),(1395,139104597450987),(1401,1008911879848075288),(1403,1139543212648112304),(1408,1966236),(1412,76473450479734596463829107),(1415,16711999710),(1420,74355800919345115539062899),(1471,12987052816778589241376),(1477,1121523315305160857),(1483,12618090910408166268998),(1490,1139547610761887925),(1491,616568496803934309256824873113),(1495,139104060088434),(1509,15704965174),(1517,1925307),(1520,139104932995265),(1522,9150449853955188408377),(1525,127005405356167),(1531,1058472368484376715),(1535,16174817440),(1537,132502292406414),(1538,1108013067185963177),(1546,1121528813870317752),(1554,12214255649),(1566,4990042282019808936601927029932147),(1567,1035948325248360595),(1569,873778601589293190),(1580,11437499272096421175334),(1587,8191340774706736414835),(1589,1008912430208385054),(1601,999887088878010503),(1607,810742502202261534),(1608,1139547060938580083),(1611,16644964472),(1627,122056462246023),(1628,869294794446463030),(1634,122056529404049),(1639,138551418429599),(1640,87971601784967),(1641,123708011438222),(1643,122056529404039),(1648,132506923147430),(1663,1053944579198648486),(1665,1107992722999074902),(1666,136904701657257),(1680,131955691233424),(1681,1117015867252736089),(1700,12550840467),(1714,12953321617),(1737,1013410532143898771),(1739,106115221414045),(1745,1085494518957654185),(1764,132503433461929),(1766,103367622207080622914215958),(1769,1121531561172869304),(1775,74356723270068946821365875),(1779,12987052816778924843040),(1782,1040449723772100767),(1804,1139534415615557826),(1820,132502560956561),(1823,1139543212648308955),(1830,1121530463808970936),(1831,1121530462734835865),(1854,132504104640691),(1858,1022573837773095336522956595222),(1875,1966314),(1903,864776900563828769),(1904,596758430023418982762189094944),(1907,1523770),(1926,14429937823),(1931,113643491624268673533354039),(1933,16107651130),(1934,2064618),(1940,111829881506892948957519927),(1941,15436873824),(1961,1139543212648358057),(1970,12654984380961251581974),(1976,1116976276981882958),(1986,106394770402076797124223008),(1996,123709756268701),(1999,9298244509318174482601),(2001,999886538988003475),(2003,8191178615430451437703),(2006,999886538987937931),(2009,7158160953350030549130),(2017,16107618358),(2022,1966310),(2028,1884316),(2029,2064614),(2037,2064624),(2047,9335174030110903509197),(2049,1008911880117485601),(2054,8191178614880561422481),(2068,999899733261787289),(2074,284752808613717738307371589657),(2075,702645114417717281),(2085,9335137998015014060236),(2105,15705047104),(2112,1917084),(2116,15705309280),(2119,72846082666528056580374688),(2122,16107913306),(2124,16107962464),(2132,15704997946),(2137,1139534415279677597),(2138,873801143523885190),(2145,1139543212648308893),(2160,1040455772025577638),(2166,7932964730244871307328),(2171,626464155262989654142744985622),(2172,15827824379233628250182),(2177,136905372786883),(2205,15705071695),(2238,8670969619874309144715),(2239,122056462278801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x426201fc0031275 0xcc4633401b8036 0x6a006c003001a 0x3e8c3d8401b97fe) (w 0x94c38784411b2e 0x14a43ae881907e2 0x4a202ac003011a 0x287a02cc00319ae)) (q (w 0x15402c8043098e 0x13cc0008937212a 0x2c3c0c385d5096a 0x3fac84c800311d2) (w 0x3a9c5ff80f30036 0x10e057804a8037 0x6a01dcbe10075 0x21f47e6401b97fe))) (q (q (w 0x6e5ff80030036 0x6c04280e31f86 0x38c00d8bcb01c6 0x2c00881288037) (w 0x3a142ee4015802a 0x15637480830172 0x212c028c27700a1 0x224402a85290dee)) (q (w 0x325c24286710ce6 0x2c3c47481871a46 0x5540718fcd1e36 0x6c029815904c6) (w 0x14c0a787150006 0x1047e640558036 0x166235805580aa 0x6c66780010e8e)))) (q (q (q (w 0x2e4028405980b2 0x14637e88811036 0x4ca034c0591175 0xc1f140778006) (w 0x206001893c80f7 0x23f2041c0031401 0xc4fb40858006 0x22600187ae810f)) (q (w 0x109a045c00308c1 0xc501408f8006 0x2560018fac8127 0x30f204cc0031f4d) (w 0xc4da409b8006 0x27e001900c813b 0x3312050c0032051 0xc7d140a38006))) (q (q (w 0x29e0018822814b 0x32da054c0030451 0xc45340ab8006 0x2de00185ac816b) (w 0x423a05dc00322f9 0xc15340bd8006 0x31600184c8817f 0x78a063c0031479)) (q (w 0xc8bf40c98006 0xe0018c82819b 0x33e000805912d1 0x19d44438a350909) (w 0x3dc462c862b0c5a 0x6744a482712152 0x104296820f19fe 0x7400d80cf02aa))))) (q (q (q (q (w 0x2f840cb806900b2 0x33c0a7872500aa 0x400d8c6b0036 0x365c23187b0803b) (w 0x2ebc647405582ba 0x38fc1c789a300ea 0x16628481970002 0x159432d836b09dd)) (q (w 0x142402c815d0ace 0x229404288ac80b3 0xc7401d40698cc6 0x3fc0ae89328077) (w 0x22cc4ae89aa80eb 0x19c02d870e810b 0x21402a8cd30176 0x15603a80411922))) (q (q (w 0x2e00580110611 0x240a008c00f01f1 0x1c5202dc725014a 0x1d66688769014a) (w 0x359401b8bff2131 0x16a00ec01d026a 0x3ca424f403799a2 0x32e400d405b8936)) (q (w 0x38c00e8c250e52 0x1547e6401b8002 0xe475380530036 0x2b9a00ecfeb1f9a) (w 0x2aec32d894f0bd2 0x6c00080590e4e 0x43a3801d0a66 0x14c000896880a7)))) (q (q (q (w 0x7418e801a8003 0x10445d40018002 0x7401d800080a7 0x7c3fa40018036) (w 0x6c0568001044e 0xac4b3400181c6 0x7b403b401b8002 0x4876801d8566)) (q (w 0xcc2d389a917ee 0x17a01dc9a304ae 0xcc2d3800f00f2 0xec4d1838f04ae) (w 0x7201dc01b1f9a 0xcc2d3803b01ba 0x268c7e689a917ee 0x310a00ec01b04ae))) (q (q (w 0x43e6403b86ea 0xfc47708b7e80ab 0x18fc33a8f2b00b3 0x142402a827514ea) (w 0x3f34019859d06d2 0xea00ec257003a 0x51c3cc8cd10102 0x154795803b826a)) (q (w 0x2fdc00f8001003a 0x3f6c43582570036 0x2c71c841c803b 0x4d403a400b8076) (w 0x1a405384228077 0xe3a02ad0b302a2 0x3f3403f89a301b2 0x1d4a00ec01d003e)))))) (q (q (q (q (q (w 0x17e668804b0186 0x155200ec01d1fb5 0xdd203ac4ab094e 0x2d400e40798186) (w 0x25d42c28ae680ff 0x26a43268af70416 0x3f6c00f8ae50a12 0x13ac7e689a3003a)) (q (w 0x7603f8fcd1346 0x1d1439c83f1009d 0x20c4039883e809f 0x3140a5805e80e7) (w 0x1fe08e801c80bf 0x3a1433b80ab1095 0x9bc44e86710162 0x325c13a83f116fe))) (q (q (w 0x13c06682632132 0x7400c825709fa 0x24484c40858002 0x13f400680850123) (w 0x36000825706d2 0x22445cb80971e2d 0x2dfc3388673123a 0x1dc440a80cd04c6)) (q (w 0x426464b83f104de 0x34039804f096a 0x400c836909fa 0x13f40488257003a) (w 0x1fc12b800106d2 0x7400c8936801b 0x286c580404f8002 0x3344040812880e7)))) (q (q (q (w 0x118c87b4081807e 0x1bc37480b91fd6 0x3d946e6406f992e 0x14a437b884b010b) (w 0x42541c2808100de 0x2c0412b8151192e 0x1bc13a8c9680df 0x13c78d84fd00e6)) (q (w 0x1fc1b4800d0002 0x4262006c01504ae 0x340278001005e 0x2bc463406f803a) (w 0x150c1f580930092 0x42547f590b308c6 0x55a039c0811436 0x1162088973008a))) (q (q (w 0x3faa03fc55d206d 0x9d4039807f008a 0x1bc78d84fd192e 0x3c09a8001009e) (w 0x3600f800d0022 0xda4008c8f700b1 0x14240088a74808b 0x4741b440118e8e)) (q (w 0x1d144d78011009f 0x4639c872d04ae 0x443a380311575 0x1bfc86187468023) (w 0x400e80190022 0x4740224011801a 0x6612b850914ea 0x1ee43cf8be50f76))))) (q (q (q (q (w 0x400e82570f56 0x15bc3504031801a 0xda455d844115ce 0x1163eb8257023a) (w 0x95c022805f1341 0x743e387090faa 0x116008800d0002 0x1a34418805b2095)) (q (w 0x18dc1b4845908ce 0x29d408e80191576 0x3e1202cc27504ae 0x12d4430877b0482) (w 0x213c4c2822504ea 0x31401b4017802e 0x213c1f880510296 0x95c02c801706d2))) (q (q (w 0x9d400c8714802f 0x3400e80170e4a 0x5e02280110062 0x412c1ad858d00b5) (w 0x11642338b09107e 0x267455d81cb0882 0x65c7a9803310be 0x21343918881096a)) (q (w 0x3400e8031002e 0x6601787c6802f 0x2c01d80a307bd 0x5c09a803f0032) (w 0x44006801d0002 0x3402a87ba8017 0x5e383800b0022 0x2442080b90109)))) (q (q (q (w 0x268450d83691102 0x54402a80a700d2 0xf4392400984ae 0x4400580170012) (w 0x340108001001a 0x2e00084fc8013 0x2600480410039 0x72006c91304b9)) (q (w 0x15ca004c0090072 0x1a1c60a8b8b0522 0x22b408c4011a206 0x12c03c83de802f) (w 0x6609a80a30046 0x1fd200ec0091d4d 0x48394021844e 0xac4b440238012))) (q (q (w 0x22ea017c0090002 0x28d45bf40318012 0x18ac3168675110e 0x65c67f819d18b2) (w 0x9d47738009003a 0x1ac01240378046 0x12045bf830d0676 0x19d444380750ae2)) (q (w 0x1904488868d1122 0xadc31b863b0c7e 0x8941bd803703f6 0xc48448275096a) (w 0x13c00480231dce 0x244a3803104ae 0x66000802f0032 0x20e41b480430091))))))) (q (q (q (q (q (q (w 0x42cc7cc887707d6 0x4204010825702a2 0xbc004801d04ea 0x251c0118ee70032) (w 0x2402940198012 0x9c472640198032 0x15cc0ce858518b2 0x65c2528d050502)) (q (w 0x34535402189b2 0x363d586e10172 0x40d431590f90dd9 0x10241b4800d0042) (w 0x238c4cf8ba50a2a 0xfac18a82710522 0x15cc2c28a711c9a 0x132c602819d05e6))) (q (q (w 0x2412b84a50502 0x14cc2e88595032e 0x10400e801909b2 0x4403e400d8062) (w 0x174426c8fff0c52 0x400680310b2a 0x740cb853304ae 0x84405e400d8032)) (q (w 0x29c258401186ee 0x240068f1c8033 0x2405980328013 0x7600480ac801b) (w 0x1c52010c4a5008d 0x8e1ef8769012a 0x9600480270e51 0x24da017c28b174d)))) (q (q (q (w 0x3f0a018c0010056 0xde0048031009a 0xb201dc0091f85 0x8458c808d0a52) (w 0x3f3406f8d030362 0x8600083c50b4a 0x14a42d180290059 0xec00580011f9a)) (q (w 0x12941db8fcc8053 0x19dc53e8fcc805b 0x21e404680bf143e 0xec010802d0052) (w 0xec026800b006e 0x37c61f89428017 0x37c58c81b10136 0x2c84c402180e2))) (q (q (w 0x2c003803a8017 0x19c03281828017 0xca2002c0051256 0x169401040298012) (w 0x2e00e800a8043 0x179c001c0db0005 0xb60a88d93007e 0x9200bcdd3002d)) (q (w 0x3f32012c0010056 0xf7a005c00b004e 0x4015c9990142 0xde004800b184a) (w 0xee04f80950bcd 0xec000809d2005 0x3f342d181350132 0x240058c250062))))) (q (q (q (q (w 0x168c04385e68077 0x4d401d8099141a 0x2c6128fcd0062 0xdc018403b8012) (w 0x32c00240378076 0x9140168087206e 0x3f3401b85a3026a 0x2c0048c250062)) (q (w 0xefc05440058076 0x274420c8e4f0112 0x20c178402d816e 0x10641458d211ba6) (w 0x230c25883c70116 0x142cc81350002 0xc6004800b184a 0x2c02e85291125))) (q (q (w 0x4018802d0002 0x30940028599026a 0x8a016c0090016 0x400c04f80c9028e) (w 0x4d404c809d15e6 0x2461280010056 0x105420786f08047 0x4d405b872502b6)) (q (w 0x2c002802d0046 0xbe2cc802e8057 0x5e0458599002d 0xc01f818b0205) (w 0x3c6c980171f9a 0x3094002802d0046 0x3b7c00581350012 0xb4011802b005e)))) (q (q (q (w 0x309409a8001000a 0x1600a80090016 0xa2005c0250035 0xe40058015809a) (w 0x3ecc03b400b8016 0xcc1338076802f 0x18c108802903ee 0x5a00dc0050016)) (q (w 0x26a40ee805703da 0x140058509071e 0x6c01489a31fb6 0x6c438240179176) (w 0x2c0318c03019a 0xa82004c0050012 0x23c182401b81f6 0x13e42a68311144a))) (q (q (w 0x256426e82871492 0x377c00989bd1b92 0x179c06a845f1256 0x146708a1f00da) (w 0x6c40058a7d0b46 0x117c00d80868027 0x846f6806100f6 0x292487083b701be)) (q (w 0x168c0d88013094a 0x2c0008009001a 0x1d7a000c005002e 0x21c001803f05a2) (w 0x3f64000800b02a2 0x740138001003a 0xe400a40018002 0x1c01440018002)))))) (q (q (q (q (w 0x402040038002 0x44ec00f80018006 0xa8c000c0010fb6 0x165ed80008007) (w 0x2003c2ad0001 0x76c00040098462 0x3646280008017 0x2009c2ab0001)) (q (w 0x7640004015839a 0x6e49c8000802f 0x2001c0030bc1 0x42d4000401d9132) (w 0x867868000803f 0x2011c1070001 0x35240004025818e 0x4400c83c68003))) (q (q (w 0x1445d4011826a 0x1c0058ea6800b 0x207473e80128033 0x6400280251f3e) (w 0xc02012c00b002a 0x379c38a402989b6 0x1c2413a80e10cf2 0x2f2c4a384450182)) (q (w 0x6cc0148e190396 0x242e58441003e 0x368c40e887f122a 0x64002811d06d2) (w 0x9400584a5002a 0x260058f1d0026 0x368c00f80011039 0x44461821117d6)))) (q (q (w 0x2409a800f17fe 0x140058015094a 0x2562000c0070032 0x3400e81ad006a) (w 0x4c00b80050b36 0x9c00380190002 0x60028039000a 0x4010801b0045)) (q (w 0x1040024001800a 0x163ab80018002 0xa000c7eb0001 0x1000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h87 h95 h103 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4100,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u87 Z1210 87),Z2253,Z3439⟩,⟨⟨Z406,(R Z4167 u62 62),Z406,Z406⟩,Z1425,(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨Z614,Z1782,(R (R Z2748 u119 119) u125 125),(R Z3941 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2065,Z3001,Z4035⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1234,Z2272,Z3546⟩,⟨Z489,Z1446,Z2537,Z3860⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1839 98),Z2804,(R Z3958 u14 14)⟩,⟨(R (R Z940 u20 20) u23 23),Z2112,(R u127 Z3061 127),Z4051⟩⟩,⟨⟨⟨Z184,(R Z4132 u62 62),Z184,Z184⟩,Z1283,Z2329,Z3619⟩,⟨Z531,(R (R Z1658 u94 94) u128 128),Z2624,Z3905⟩,⟨Z787,(R u98 Z1936 98),Z2904,Z3977⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),(R Z3120 u128 128),(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R u87 Z332 87),(R Z4151 u62 62),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1369,Z2370,Z3724⟩,⟨Z558,(R u98 Z1731 98),Z2682,Z3924⟩,⟨Z815,Z2019,Z2948,Z3995⟩,⟨Z1074,Z2218,Z3322,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4104 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z1214 87),Z2257,Z3465⟩,⟨(R u13 (R u1 Z423 1) 13),Z1429,Z2465,Z3824⟩,⟨(R u13 Z630 13),Z1799,Z2781,(R Z3946 u14 14)⟩,⟨(R u82 Z901 82),Z2080,Z3010,Z4039⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1260 u26 26),Z2276,Z3575⟩,⟨Z501,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R (R Z771 u77 77) u95 95),Z1854,(R u63 (R u55 Z2814 55) 63),Z3964⟩,⟨Z951,(R u34 Z2122 34),Z3071,Z4055⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4137,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1316 82),Z2356,Z3637⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z2636,Z3909⟩,⟨Z797,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),Z3983⟩,⟨(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),(R (R Z3224 u125 125) u128 128),Z4071⟩⟩,⟨⟨⟨(R Z348 u103 103),Z4155,(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1389 u95 95),Z2376,Z3739⟩,⟨Z588,(R u98 Z1737 98),Z2692,(R Z3928 u103 103)⟩,⟨Z819,Z2031,(R Z2961 u125 125),Z4000⟩,⟨(R (R Z1126 u70 70) u94 94),Z2222,Z3328,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4108 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1218 87),Z2262,Z3491⟩,⟨(R u65 Z441 65),Z1436,(R Z2482 u128 128),Z3840⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u34 Z1814 34),Z2788,(R Z3950 u14 14)⟩,⟨(R u82 Z907 82),Z2094,Z3017,Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1267,Z2304,Z3601⟩,⟨Z513,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R Z775 u95 95),Z1898,(R u55 (R Z2829 u23 23) 55),Z3968⟩,⟨(R u87 Z961 87),(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64),Z4059⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4142,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,(R u82 Z1329 82),Z2361,Z3670⟩,⟨Z547,(R u98 (R u65 Z1694 65) 98),(R Z2645 u119 119),Z3914⟩,⟨Z807,Z1965,Z2922,Z3987⟩,⟨(R u87 Z1053 87),Z2198,(R (R Z3229 u94 94) u128 128),Z4075⟩⟩,⟨⟨⟨Z384,Z4159,Z384,Z384⟩,Z1394,(R u127 Z2414 127),Z3758⟩,⟨Z595,(R u98 (R Z1745 u66 66) 98),Z2699,Z3933⟩,⟨Z823,Z2054,Z2968,Z4009⟩,⟨(R u87 Z1167 87),Z2229,Z3339,Z4092⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4112 u103 103),Z88,Z88⟩,Z1225,Z2268,Z3498⟩,⟨(R Z455 u77 77),Z1440,(R Z2487 u128 128),Z3848⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1829 98),Z2795,(R Z3954 u14 14)⟩,⟨(R u82 Z914 82),Z2103,(R u127 Z3051 127),Z4047⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,(R (R Z2325 u77 77) u125 125),Z3615⟩,⟨Z522,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u55 Z2601 55),Z3901⟩,⟨Z783,Z1905,(R u55 Z2869 55),Z3972⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z3113,Z4063⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),Z4147,(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,(R (R Z1363 u31 31) u59 59),Z2365,Z3718⟩,⟨Z554,(R u34 Z1716 34),Z2678,(R Z3918 u14 14)⟩,⟨Z811,(R Z1980 u47 47),(R (R Z2938 u59 59) u61 61),Z3991⟩,⟨(R u87 Z1063 87),Z2207,Z3318,(R Z4079 u103 103)⟩⟩,⟨⟨⟨(R Z401 u70 70),Z4163,(R Z401 u70 70),(R Z401 u70 70)⟩,Z1413,(R u127 Z2427 127),Z3764⟩,⟨Z607,Z1764,Z2733,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2058 u103 103),Z2994,Z4014⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2240,Z3412,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4101 u62 62),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u87 Z1211 87),Z2254,Z3446⟩,⟨(R u13 (R u1 Z411 1) 13),Z1426,(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨Z615,Z1792,(R (R Z2750 u119 119) u125 125),(R Z3942 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2067,Z3003,Z4036⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,Z2273,Z3560⟩,⟨Z491,Z1447,Z2538,Z3861⟩,⟨Z757,(R u98 Z1840 98),Z2805,(R Z3959 u14 14)⟩,⟨(R u87 Z948 87),Z2114,(R u127 Z3062 127),Z4052⟩⟩,⟨⟨⟨Z185,Z4134,Z185,Z185⟩,Z1285,Z2330,Z3620⟩,⟨Z539,Z1659,Z2629,(R Z3906 u103 103)⟩,⟨Z794,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),(R Z3122 u128 128),Z4068⟩⟩,⟨⟨⟨(R u87 Z334 87),(R Z4152 u62 62),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1370,Z2371,Z3733⟩,⟨Z560,(R u98 Z1732 98),Z2683,Z3925⟩,⟨Z816,Z2020,Z2958,Z3996⟩,⟨(R u82 Z1103 82),Z2219,Z3323,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4105 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z1215 87),Z2258,Z3467⟩,⟨(R u13 (R u1 Z424 1) 13),Z1430,Z2468,Z3830⟩,⟨(R u13 Z631 13),(R u34 Z1800 34),Z2782,(R Z3947 u14 14)⟩,⟨(R u82 Z902 82),Z2089,Z3013,Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1262,(R u13 Z2294 13),Z3578⟩,⟨(R Z509 u66 66),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R Z772 u77 77),Z1866,(R u63 (R u55 Z2817 55) 63),Z3965⟩,⟨Z952,(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),Z2357,Z3639⟩,⟨Z544,(R u34 (R u1 Z1669 1) 34),(R Z2641 u119 119),Z3911⟩,⟨Z804,(R Z1955 u70 70),(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨(R u82 Z1012 82),(R (R Z2195 u47 47) u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4072⟩⟩,⟨⟨⟨Z353,Z4156,Z353,Z353⟩,(R Z1390 u95 95),Z2377,Z3745⟩,⟨Z590,(R u98 Z1739 98),Z2693,Z3929⟩,⟨Z820,Z2051,(R Z2963 u125 125),Z4003⟩,⟨(R u87 Z1156 87),Z2223,Z3333,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,Z2265,Z3493⟩,⟨(R u65 Z446 65),Z1437,(R Z2484 u128 128),Z3841⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1826 98),Z2789,(R Z3951 u14 14)⟩,⟨(R u82 Z909 82),Z2096,(R u127 Z3045 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1268,Z2307,Z3602⟩,⟨Z516,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u98 (R u82 Z2587 82) 98),(R Z3896 u14 14)⟩,⟨(R (R Z776 u77 77) u95 95),(R Z1899 u103 103),Z2859,(R Z3969 u103 103)⟩,⟨(R u87 Z962 87),(R u98 Z2148 98),Z3100,Z4060⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,(R u82 Z1334 82),Z2362,Z3680⟩,⟨Z548,(R u98 (R u65 Z1695 65) 98),(R Z2646 u119 119),Z3915⟩,⟨Z808,(R u55 Z1968 55),(R (R Z2933 u59 59) u61 61),Z3988⟩,⟨Z1057,Z2200,(R u127 Z3258 127),Z4076⟩⟩,⟨⟨⟨Z386,Z4160,Z386,Z386⟩,Z1400,(R u127 Z2418 127),Z3760⟩,⟨Z597,Z1746,Z2700,Z3934⟩,⟨Z825,Z2055,(R (R Z2990 u26 26) u62 62),Z4010⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2230,Z3351,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4113 u62 62) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1226,Z2269,Z3500⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1441,Z2488,Z3849⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1836 98),Z2799,(R Z3955 u14 14)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,(R u127 Z3055 127),Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1277,(R (R Z2326 u77 77) u125 125),Z3616⟩,⟨Z524,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u55 Z2613 55),Z3902⟩,⟨Z784,(R u34 Z1916 34),Z2897,Z3974⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),Z3117,(R Z4064 u62 62)⟩⟩,⟨⟨⟨Z328,Z4148,Z328,Z328⟩,(R (R Z1364 u31 31) u59 59),Z2367,Z3719⟩,⟨Z555,(R u34 Z1719 34),Z2679,Z3919⟩,⟨Z812,Z2011,Z2942,Z3992⟩,⟨(R u87 Z1064 87),Z2211,Z3319,(R Z4080 u103 103)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z4164 u62 62),(R Z403 u70 70),(R Z403 u70 70)⟩,Z1421,(R Z2430 u103 103),Z3765⟩,⟨Z610,Z1769,Z2736,Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2059 u103 103),Z2995,(R Z4015 u62 62)⟩,⟨Z1182,Z2242,Z3432,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4102 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1212 87),Z2255,Z3460⟩,⟨(R u1 Z414 1),Z1427,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z616,(R Z1794 u103 103),(R Z2751 u125 125),(R Z3944 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2076,Z3004,Z4037⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1248,Z2274,Z3572⟩,⟨Z497,(R u30 (R u13 Z1453 13) 30),Z2539,Z3863⟩,⟨Z759,(R u98 Z1841 98),(R u63 (R u55 Z2808 55) 63),(R (R Z3960 u14 14) u62 62)⟩,⟨(R u87 Z949 87),Z2115,(R u127 Z3063 127),(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z187,Z4135,Z187,Z187⟩,Z1286,Z2331,Z3632⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z2630,Z3907⟩,⟨Z795,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R u82 Z1009 82),Z2170,(R Z3123 u128 128),Z4069⟩⟩,⟨⟨⟨(R u87 Z340 87),Z4153,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1381,Z2374,Z3735⟩,⟨Z562,(R u98 Z1735 98),Z2690,Z3926⟩,⟨Z817,Z2021,(R Z2959 u125 125),Z3997⟩,⟨(R u82 Z1109 82),Z2220,Z3325,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4106 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1216 87),Z2259,Z3488⟩,⟨(R u65 Z434 65),Z1432,Z2470,Z3833⟩,⟨(R u13 Z634 13),(R u34 Z1811 34),Z2783,(R Z3948 u14 14)⟩,⟨(R u82 Z903 82),Z2091,Z3015,Z4041⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1264,(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨(R Z510 u66 66),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R (R Z773 u77 77) u95 95),(R Z1875 u5 5),(R u63 (R u55 Z2820 55) 63),Z3966⟩,⟨Z953,(R u34 Z2135 34),(R (R Z3093 u59 59) u64 64),Z4057⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4139,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),Z2358,Z3641⟩,⟨Z545,(R u98 (R u65 Z1689 65) 98),(R Z2642 u119 119),Z3912⟩,⟨Z805,(R u55 Z1961 55),(R Z2911 u128 128),Z3985⟩,⟨(R u87 Z1051 87),(R (R Z2196 u47 47) u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4073⟩⟩,⟨⟨⟨Z363,(R Z4157 u62 62),Z363,Z363⟩,(R Z1392 u95 95),Z2380,Z3749⟩,⟨Z593,(R u98 Z1740 98),Z2696,Z3930⟩,⟨Z821,Z2052,(R Z2964 u125 125),Z4006⟩,⟨(R u87 Z1158 87),Z2224,Z3335,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4110 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1223,Z2266,Z3495⟩,⟨(R u65 Z447 65),Z1438,(R Z2485 u128 128),Z3842⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1827 98),Z2793,(R Z3952 u14 14)⟩,⟨(R u82 Z910 82),Z2097,(R u127 Z3049 127),Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1271,Z2313,Z3613⟩,⟨Z518,Z1606,Z2594,Z3897⟩,⟨Z777,(R Z1900 u103 103),(R u55 Z2865 55),Z3970⟩,⟨Z963,(R u98 Z2151 98),Z3111,Z4061⟩⟩,⟨⟨⟨Z309,Z4145,Z309,Z309⟩,(R Z1337 u94 94),Z2363,Z3706⟩,⟨Z550,(R u34 Z1714 34),Z2647,Z3916⟩,⟨Z809,(R u55 Z1970 55),(R (R Z2934 u59 59) u61 61),Z3989⟩,⟨Z1058,Z2201,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4077⟩⟩,⟨⟨⟨Z388,(R Z4161 u62 62),Z388,Z388⟩,Z1401,(R u127 Z2420 127),Z3762⟩,⟨Z598,Z1751,(R u55 Z2712 55),Z3935⟩,⟨Z828,Z2056,(R (R Z2991 u26 26) u62 62),Z4011⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2233,Z3385,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,Z2270,Z3505⟩,⟨Z486,Z1442,Z2511,Z3854⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1837 98),Z2801,(R Z3956 u14 14)⟩,⟨Z917,Z2109,(R u127 Z3056 127),(R Z4049 u62 62)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4130,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1280,(R (R Z2327 u77 77) u125 125),Z3617⟩,⟨Z529,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2618 u59 59),Z3903⟩,⟨Z785,(R u34 (R u6 Z1923 6) 34),Z2898,Z3975⟩,⟨(R u82 Z999 82),(R u98 Z2158 98),(R Z3118 u128 128),Z4065⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4149,(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R Z1366 u31 31) u59 59),Z2368,Z3721⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),Z2680,Z3921⟩,⟨Z813,Z2013,Z2946,(R Z3993 u103 103)⟩,⟨(R u87 Z1065 87),Z2214,Z3320,Z4081⟩⟩,⟨⟨⟨Z404,Z4165,Z404,Z404⟩,Z1423,Z2435,Z3773⟩,⟨Z612,Z1780,Z2745,(R Z3939 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2060 u103 103),Z2997,(R Z4016 u62 62)⟩,⟨Z1202,Z2250,Z3434,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4103 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1213 87),Z2256,Z3463⟩,⟨(R u13 (R u1 Z417 1) 13),Z1428,Z2463,Z3823⟩,⟨Z617,(R Z1795 u103 103),(R (R Z2752 u119 119) u125 125),(R Z3945 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2077,Z3007,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1251,Z2275,Z3574⟩,⟨Z498,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z768,Z1852,(R u63 (R u55 Z2811 55) 63),Z3962⟩,⟨(R u87 Z950 87),Z2117,Z3068,Z4054⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1287,(R (R Z2354 u14 14) u62 62),Z3635⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2635,Z3908⟩,⟨Z796,(R u98 Z1943 98),(R Z2908 u119 119),(R Z3980 u62 62)⟩,⟨(R u82 Z1010 82),(R (R Z2191 u47 47) u59 59),Z3220,Z4070⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4154,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1387,Z2375,Z3737⟩,⟨Z565,(R u98 Z1736 98),Z2691,Z3927⟩,⟨Z818,Z2026,(R Z2960 u125 125),Z3998⟩,⟨(R u82 Z1115 82),Z2221,Z3327,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4107 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z1217 87),Z2261,Z3489⟩,⟨(R u65 Z440 65),Z1433,Z2476,Z3835⟩,⟨(R u13 Z637 13),(R u34 Z1812 34),Z2787,(R (R Z3949 u14 14) u103 103)⟩,⟨(R u82 Z906 82),Z2093,Z3016,Z4042⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4123 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1265,Z2303,Z3598⟩,⟨Z512,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R (R Z774 u77 77) u95 95),Z1886,(R u63 (R u55 Z2823 55) 63),Z3967⟩,⟨(R u87 Z960 87),(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4140 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1328 82),Z2359,Z3651⟩,⟨Z546,(R u98 (R u65 Z1692 65) 98),(R Z2643 u119 119),Z3913⟩,⟨Z806,(R u55 Z1964 55),Z2912,Z3986⟩,⟨(R u87 Z1052 87),Z2197,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4074⟩⟩,⟨⟨⟨Z378,Z4158,Z378,Z378⟩,(R Z1393 u95 95),(R u127 Z2411 127),Z3756⟩,⟨Z594,(R u98 Z1742 98),Z2697,Z3931⟩,⟨Z822,Z2053,Z2965,Z4008⟩,⟨(R u87 Z1161 87),Z2228,Z3337,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4111 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1224,Z2267,Z3496⟩,⟨(R u65 Z452 65),Z1439,(R Z2486 u128 128),Z3847⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1828 98),Z2794,(R Z3953 u14 14)⟩,⟨(R u82 Z912 82),Z2102,(R u127 Z3050 127),Z4046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1273,(R Z2323 u125 125),Z3614⟩,⟨Z519,(R (R Z1631 u31 31) u64 64),(R u55 Z2600 55),Z3899⟩,⟨Z782,(R Z1901 u103 103),(R u55 Z2866 55),Z3971⟩,⟨Z967,(R u98 Z2152 98),Z3112,Z4062⟩⟩,⟨⟨⟨Z318,Z4146,Z318,Z318⟩,Z1341,Z2364,Z3716⟩,⟨Z551,(R u34 Z1715 34),(R Z2670 u20 20),(R Z3917 u62 62)⟩,⟨Z810,(R u55 Z1977 55),(R (R Z2935 u59 59) u61 61),Z3990⟩,⟨Z1059,Z2203,Z3317,(R Z4078 u62 62)⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4162,(R Z400 u70 70),(R Z400 u70 70)⟩,Z1404,(R u127 Z2424 127),Z3763⟩,⟨Z605,Z1763,Z2732,Z3936⟩,⟨Z830,Z2057,Z2992,Z4012⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2235,Z3395,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,Z2271,Z3545⟩,⟨Z488,Z1444,Z2525,Z3858⟩,⟨Z724,(R u98 Z1838 98),Z2802,(R Z3957 u14 14)⟩,⟨(R (R Z938 u20 20) u23 23),Z2111,(R u127 Z3057 127),Z4050⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,Z1282,(R (R Z2328 u77 77) u125 125),Z3618⟩,⟨Z530,(R (R Z1657 u95 95) u128 128),Z2623,Z3904⟩,⟨Z786,(R u98 Z1932 98),Z2901,Z3976⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),(R Z3119 u128 128),Z4066⟩⟩,⟨⟨⟨Z331,Z4150,Z331,Z331⟩,(R (R Z1367 u31 31) u59 59),Z2369,Z3722⟩,⟨Z557,(R u98 Z1730 98),Z2681,Z3923⟩,⟨Z814,Z2016,Z2947,(R Z3994 u103 103)⟩,⟨Z1069,Z2217,Z3321,Z4082⟩⟩,⟨⟨⟨(R Z405 u70 70),(R Z4166 u62 62),(R Z405 u70 70),(R Z405 u70 70)⟩,Z1424,(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨Z613,Z1781,(R (R Z2747 u119 119) u125 125),(R Z3940 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z2998,Z4034⟩,⟨(R (R (R Z1205 u20 20) u22 22) u23 23),Z2252,Z3437,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
