import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 129207314784459) (lf 134156727894194)) (node (lf 87420906365063) (lf 495421800352890894) (lf 51682885648406) (lf 8657838145)) (node (lf 252219172996694036) (lf 12148170901) (lf 1008927826794610844) (lf 136349106503696)) (node (lf 10671546511) (lf 103916399665309) (lf 1117024664621220008) (lf 15704342563))) (node (node (node (lf 13355786375) (lf 15435874405) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 14832738445) (lf 134706416484532)) (node (lf 97317584773263) (lf 26941189333009) (lf 16711868569) (lf 3309863)) (node (lf 32437673615371) (lf 66524279136309) (lf 15101296800) (lf 136349643374616)) (node (lf 35736342732817) (lf 576496490458316848) (lf 129758144315562) (lf 126455514972206))) (node (node (lf 900812294652502150) (lf 129205167055019) (lf 63228026216531) (lf 8255332443)) (node (lf 14161207443) (lf 132503030849681) (lf 4501428942933745877018) (lf 3293523)) (node (lf 120409073868939) (lf 136902151184537) (lf 61029942616135) (lf 133051376877596)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 7449960551) (lf 105565599039546))) (node (node (lf 1155085) (lf 12685025453) (lf 1089990970819895442) (lf 1056891)) (node (lf 47830836387863) (lf 133603213615283) (lf 6241869901) (lf 83572547584016)) (node (lf 121508719730829) (lf 846779546229620890) (lf 62129454243913) (lf 11678277678)) (node (lf 1466531) (lf 5436416071) (lf 132506990739632) (lf 128655746220096)))) (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 1035923583015338118) (lf 14698504331) (lf 2007157)) (node (lf 11745239183) (lf 11879702695) (lf 14430134423) (lf 3293443)) (node (lf 101715094462601) (lf 12685058197) (lf 6376087639) (lf 95667712540696)) (node (lf 18144022470673) (lf 864795044787683500) (lf 59930564976683) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 1654982) (lf 576527280542384184)) (node (lf 792713258540826760) (lf 35737416605713) (lf 16711950537) (lf 3244337)) (node (lf 120407194837147) (lf 31339772715033) (lf 106994141352965631956762658) (lf 95667980976156)) (node (lf 53328528744465) (lf 12953559225) (lf 7584194637) (lf 136351119769646))) (node (node (lf 5033517067) (lf 8633859947400709554314) (lf 133605092925651) (lf 8255135803)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 121510733439131) (lf 3342691)) (node (lf 8043618171440365453450) (lf 1531963) (lf 495452590436827174) (lf 10603642910)) (node (lf 123708011454621) (lf 14228750536) (lf 1974385) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 15906349229) (lf 6241820693) (lf 1007711)) (node (lf 47832447049751) (lf 1089973376486105250) (lf 6510321741) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 108807751456828358694338600) (lf 12885426211)) (node (lf 1417379) (lf 1646791) (lf 1990771) (lf 14362001475)))) (node (node (node (node (lf 89070240874630) (lf 133055537627226) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 7315497035) (lf 7852679221)) (node (lf 11745222791) (lf 96218744414351) (lf 15101255893) (lf 3178789)) (node (lf 12416393365) (lf 31339772698647) (lf 53332689952801) (lf 10201096216)) (node (lf 35736342749209) (lf 1581215) (lf 4501501008774590709802) (lf 11677384750))) (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 32438747488267) (lf 13557612686) (lf 136905641238713)) (node (lf 1204243) (lf 62126769446929) (lf 1117015867253227720) (lf 3178821)) (node (lf 120407060603019) (lf 66524816023593) (lf 133056343859362) (lf 10469531676)) (node (lf 88521357631633) (lf 12953526433) (lf 132507057873069) (lf 14362001462))) (node (node (lf 13624254603) (lf 3020251149) (lf 133604958691475) (lf 8657936445)) (node (lf 99516071190675) (lf 7084346957107568115856) (lf 990912328639266970) (lf 3342701)) (node (lf 3394471143134332141588) (lf 549472143847866394) (lf 127008828350631) (lf 117658348077086)) (node (lf 123708011454609) (lf 15503794375) (lf 62129722695761) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 26941189349415) (lf 1810645) (lf 1056881)) (node (lf 118208171548823) (lf 3825639475) (lf 123709890977997) (lf 9664225296)) (node (lf 88521357615247) (lf 4094124077) (lf 132506789404841) (lf 14362001443)) (node (lf 1482925) (lf 1646729) (lf 549502933931933778) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 128657893703776) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 14832738507) (lf 136905641320629)) (node (lf 2951695242168969052172) (lf 1450033) (lf 16711950551) (lf 3309861)) (node (lf 32437673631771) (lf 30239925518358) (lf 576514084926357536) (lf 126454038577176)) (node (lf 53330676293663) (lf 105565599940766) (lf 129207851638955) (lf 117659421818926))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 62127843385361) (lf 1007723)) (node (lf 12013707411) (lf 132503030849709) (lf 1794139) (lf 3162439)) (node (lf 102815008776331) (lf 136902151184565) (lf 893029) (lf 10469810204)) (node (lf 106113677910161) (lf 614467) (lf 131957301805228) (lf 15704342582))) (node (node (lf 11476885643) (lf 7315365933) (lf 133605361344659) (lf 576527830298230844)) (node (lf 954862087250813074) (lf 63225878470707) (lf 1810525) (lf 3342709)) (node (lf 103914386186381) (lf 12550824107) (lf 127558852591782) (lf 128653464518686)) (node (lf 417827) (lf 14430036103) (lf 4722875450107926020144) (lf 119859653066816))) (node (node (lf 25840603750411) (lf 216198623455920142) (lf 14832803989) (lf 8658034785)) (node (lf 711652314142883974) (lf 4094107701) (lf 123709890928797) (lf 126453501706256)) (node (lf 10805829775) (lf 4362575917) (lf 136905372803241) (lf 15033172003)) (node (lf 30239724199943) (lf 12175328511995280900106) (lf 134706483716275) (lf 123159664394326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338427527) (lf 120410282221707) (lf 134156727763122)) (node (lf 96216999387271) (lf 97318524510375) (lf 51682885550102) (lf 3162371)) (node (lf 252219172996694024) (lf 16443154611) (lf 6510338139) (lf 85772107743256)) (node (lf 720663361889681550) (lf 103916399599773) (lf 1925227) (lf 15704809578))) (node (node (node (lf 10134610055) (lf 15704342629) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 15906480269) (lf 136355885252788)) (node (lf 97316510998665) (lf 35737416622097) (lf 16711950549) (lf 3162411)) (node (lf 50031738740763) (lf 35737953558569) (lf 1859683) (lf 86871887822876)) (node (lf 53328528777233) (lf 576496490458316832) (lf 129207784521898) (lf 128654538260526))) (node (node (lf 2885787659) (lf 129204361715851) (lf 102157552558725185994768402) (lf 8255332411)) (node (lf 12013756563) (lf 106114751766673) (lf 4501428942933745811482) (lf 3318163)) (node (lf 6862900449933387776138) (lf 864792845361676440) (lf 61029808136231) (lf 136349911810076)) (node (lf 123705863938201) (lf 1679561) (lf 7449960495) (lf 12482797626))) (node (node (lf 42333143965709) (lf 11879686285) (lf 7852433491) (lf 1056879)) (node (lf 47832447000599) (lf 133602810945683) (lf 6241869853) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 1548349) (lf 66528037642313) (lf 442403)) (node (lf 1859747) (lf 7047028807) (lf 16175169712) (lf 131954281152576)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 15772246155) (lf 8121131123)) (node (lf 10671480971) (lf 97318524477583) (lf 14430036119) (lf 3326211)) (node (lf 10268893321) (lf 16443220149) (lf 6376087583) (lf 10200989720)) (node (lf 35736342749213) (lf 851282596235411612) (lf 61030076801067) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 13557612686) (lf 70376865300536)) (node (lf 792721505079378060) (lf 62126769446957) (lf 15101141145) (lf 3162419)) (node (lf 102814874558611) (lf 66524279136297) (lf 106994141370980030466244642) (lf 10469425180)) (node (lf 53330676293657) (lf 12953559217) (lf 7584194605) (lf 12482723894))) (node (node (lf 9597722763) (lf 8633913990596238000266) (lf 118211795902611) (lf 8255348829)) (node (lf 1220629) (lf 132504104607913) (lf 121510733373595) (lf 3211625)) (node (lf 8043618172539877081226) (lf 33539064487979) (lf 128108608643271) (lf 102265185058846)) (node (lf 106113677861009) (lf 1630279) (lf 62129856946257) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 15906218125) (lf 1745107) (lf 909407)) (node (lf 87421443301523) (lf 1089970077883973778) (lf 53332555702301) (lf 9664118800)) (node (lf 8117414155484147122316) (lf 4362575931) (lf 108807751488355205353373736) (lf 12886237248)) (node (lf 1482915) (lf 15638012103) (lf 67627817787443) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 6241787981) (lf 8121131093)) (node (lf 11745353871) (lf 11745452175) (lf 16711868629) (lf 3195173)) (node (lf 12416393353) (lf 30790016974886) (lf 53332555735073) (lf 117657945423896)) (node (lf 53328528793625) (lf 1532079) (lf 130307900334283) (lf 102266258800686))) (node (node (node (lf 40133852274697) (lf 131957099724906) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 62128917192781) (lf 16712016057)) (node (lf 1812111379) (lf 91882494649641645356941328) (lf 1008923978503880856) (lf 3195205)) (node (lf 120409073885339) (lf 66524816023577) (lf 133056612294818) (lf 117658213859356)) (node (lf 123705863954589) (lf 12953460897) (lf 130307900154029) (lf 14630469686))) (node (node (lf 10403045515) (lf 7315234859) (lf 133605361377491) (lf 7852630109)) (node (lf 99516339626131) (lf 1466419) (lf 120960977617050) (lf 3244399)) (node (lf 3394471143134332141580) (lf 549472143847800858) (lf 127558852821190) (lf 119857371365406)) (node (lf 7084274890716363292816) (lf 13490512007) (lf 62129454063665) (lf 136351925076026))) (node (node (lf 918828892453707914) (lf 61026184060971) (lf 2007253) (lf 1056865)) (node (lf 118207768879239) (lf 4094074931) (lf 123709890977949) (lf 117657408552976)) (node (lf 10805829787) (lf 4094124061) (lf 136904835915977) (lf 14362632278)) (node (lf 98967590600866) (lf 15638012041) (lf 549502933931933746) (lf 16107044931)))) (node (node (node (node (lf 2582715319200744800263) (lf 131956428636256) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15637749927) (lf 15906480331) (lf 134706483601589)) (node (lf 79724190736521) (lf 35737416622125) (lf 15101255833) (lf 3326245)) (node (lf 50029859676187) (lf 1515577) (lf 4722803383716721328160) (lf 128653061865496)) (node (lf 18143888220177) (lf 1581121) (lf 129758144512202) (lf 119858445107246))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 62128917192721) (lf 1007707)) (node (lf 14161191059) (lf 132503030849705) (lf 67626206978131) (lf 3162443)) (node (lf 120407194820747) (lf 136901614280857) (lf 958565) (lf 126454307012636)) (node (lf 123705863954577) (lf 680003) (lf 7584211051) (lf 16107044918))) (node (node (lf 13624369291) (lf 11879686315) (lf 1089990970954121427) (lf 576527830298099772)) (node (lf 954862087519248530) (lf 92487031301390908245950482) (lf 6510321755) (lf 3252619)) (node (lf 103914654638221) (lf 12550824091) (lf 127008761233574) (lf 131951999451166)) (node (lf 811043) (lf 15503777927) (lf 4722875450107657584688) (lf 123158187999296))) (node (node (lf 25840603750407) (lf 495422350444281894) (lf 1761367) (lf 8658034753)) (node (lf 963853893275631750) (lf 7852204085) (lf 123709890863261) (lf 128652524994576)) (node (lf 87421577519247) (lf 4362575901) (lf 132506789159081) (lf 15033720928)) (node (lf 56628540203047) (lf 14698520779) (lf 134706483585203) (lf 14362124374))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 783718705347707014) (lf 129206375243915) (lf 1099011914909499570)) (node (lf 9731956871) (lf 11879702699) (lf 423386199232135190) (lf 3187075)) (node (lf 84122774184073) (lf 12685090997) (lf 6510338135) (lf 86871619387416)) (node (lf 1318945) (lf 106115557138589) (lf 61030211084363) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 16107044965) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 1062970472097464460) (lf 2039929)) (node (lf 6493974569610265067656) (lf 62126769446959) (lf 15101239449) (lf 3244331)) (node (lf 87421711769747) (lf 35737953558553) (lf 63229100089443) (lf 10469269532)) (node (lf 53330676293661) (lf 576496490458251296) (lf 1941613) (lf 131953073193006))) (node (node (lf 2885804043) (lf 129205167022219) (lf 102158438020455122562727954) (lf 8255266907)) (node (lf 14161240211) (lf 132504104607917) (lf 4501428942383386017818) (lf 3162467)) (node (lf 8043618172539944263826) (lf 1116998273120764072) (lf 495453140528414790) (lf 10940039198)) (node (lf 106113677893777) (lf 1745097) (lf 7449927727) (lf 117660227125306))) (node (node (lf 86321394720907) (lf 15906250925) (lf 5704933397) (lf 1056863)) (node (lf 30238650327059) (lf 133603213598867) (lf 6510321749) (lf 86871082516496)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 66528037642281) (lf 1335350)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 16175136944) (lf 133053792796736)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 129207314768011) (lf 66528306159701)) (node (lf 11745222795) (lf 11879702671) (lf 118211661586583) (lf 3350935)) (node (lf 101715094446217) (lf 16443154581) (lf 6376054815) (lf 102264782405656)) (node (lf 53328528793629) (lf 1581243) (lf 4501501009324950700106) (lf 16643981347))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 1654926) (lf 70376865202232)) (node (lf 792721505079378056) (lf 35737416572945) (lf 16711950489) (lf 3277107)) (node (lf 120407060603027) (lf 66524279136281) (lf 133606435250403) (lf 102265050841116)) (node (lf 53330676293649) (lf 12953559201) (lf 110016382146554406048989228) (lf 12885426230))) (node (node (lf 10403029131) (lf 3288703019) (lf 133605361361107) (lf 8255348797)) (node (lf 10182981059645553156114) (lf 132503030800529) (lf 120410684874907) (lf 3342697)) (node (lf 1286173) (lf 67623924949035) (lf 128108608643239) (lf 105563719991326)) (node (lf 123705863905425) (lf 12027736542807803314182) (lf 62129856946225) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 8707709976289488486540) (lf 14832804051) (lf 70376932360286)) (node (lf 118207768879251) (lf 1089973376418857106) (lf 6510321693) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 4094124085) (lf 136905372803303) (lf 548899)) (node (lf 1417385) (lf 13490512009) (lf 64329148555315) (lf 15033172035)))) (node (node (node (node (lf 2617319431) (lf 15033213024) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 7315628109) (lf 112434528969722038816768052)) (node (lf 6420178585566483398790) (lf 11745419407) (lf 14430150809) (lf 3227941)) (node (lf 6789122479188201341064) (lf 30790016974870) (lf 576514084926357584) (lf 119856968712216)) (node (lf 35736342749201) (lf 1532063) (lf 130307900334251) (lf 105564793733166))) (node (node (node (lf 84122371432583) (lf 133056611369066) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 62127843418129) (lf 136905574121656)) (node (lf 5570453523) (lf 106114751783085) (lf 1117010369560772760) (lf 3293509)) (node (lf 102815008776339) (lf 66524279021593) (lf 827491) (lf 119857237147676)) (node (lf 88521357598865) (lf 869298094524989600) (lf 132507057627309) (lf 15033172022))) (node (node (lf 11476787339) (lf 4094042157) (lf 120410953375891) (lf 7852499005)) (node (lf 99516339658901) (lf 32439284441139) (lf 120960977551514) (lf 3285391)) (node (lf 86322065875085) (lf 549471593488007194) (lf 127558852821158) (lf 123155906297886)) (node (lf 319523) (lf 127008023060679) (lf 4722875450107926216784) (lf 12885450816))) (node (node (lf 1171471) (lf 61026184060967) (lf 1745045) (lf 1056833)) (node (lf 118208171532435) (lf 3557187605) (lf 121510733455517) (lf 119856431841296)) (node (lf 88521357582479) (lf 4362575925) (lf 136904835915945) (lf 14630469667)) (node (lf 1368103) (lf 1663051) (lf 549502933931802674) (lf 16643981379)))) (node (node (node (node (lf 9597689991) (lf 133055940280416) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 13758980237) (lf 136905641074869)) (node (lf 97316511015053) (lf 26941189365777) (lf 16711868617) (lf 3162407)) (node (lf 50031738724379) (lf 35737953558581) (lf 576514084926259232) (lf 131951596797976)) (node (lf 35736342732825) (lf 35738222010417) (lf 129758144512170) (lf 123156980039726))) (node (node (node (lf 110512261243017) (lf 136355683172466) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 1728595) (lf 1007675)) (node (lf 10403111059) (lf 106114751783057) (lf 51133398278171) (lf 3342667)) (node (lf 120409073901723) (lf 106115288604825) (lf 1892455) (lf 128653330300956)) (node (lf 123708011454623) (lf 811075) (lf 7584211047) (lf 16241279030))) (node (node (lf 13624500363) (lf 12684992683) (lf 981902380739747986) (lf 576527829761228860)) (node (lf 1237015) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3187075)) (node (lf 103914386137229) (lf 12550758555) (lf 1908841) (lf 133051511095326)) (node (lf 1368227) (lf 127008023044231) (lf 132507057856689) (lf 12885729344))) (node (node (lf 87420906365067) (lf 495422350444281870) (lf 52232641470487) (lf 8657969249)) (node (lf 963857191810515078) (lf 12416622771) (lf 1008927827197329612) (lf 131951059927056)) (node (lf 10671579287) (lf 106115557187757) (lf 1080992019110232232) (lf 15435874339)) (node (lf 88859811084653856798556166) (lf 15772262603) (lf 133605898215603) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 123159932829786) (lf 1204359) (lf 1204359)) (lf 1035920284480454790) (lf 15772377291) (lf 133605831098546)) (node (lf 10671497359) (lf 97318524510351) (lf 14430134471) (lf 3285391)) (node (lf 101715094462613) (lf 16443187381) (lf 6510338079) (lf 10939990040)) (node (lf 18144022470681) (lf 106115557073053) (lf 61030211084331) (lf 16107462768))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 13624729743) (lf 70376865300584)) (node (lf 720655664502898824) (lf 62125695688721) (lf 16711852185) (lf 3326251)) (node (lf 87421711769739) (lf 66524816023607) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 35736342700049) (lf 576496490189815840) (lf 7584194667) (lf 133052584837166))) (node (node (lf 2885902347) (lf 6862972516324592599178) (lf 120410953392339) (lf 8255266875)) (node (lf 14161436819) (lf 132503030833297) (lf 121510733439179) (lf 3309923)) (node (lf 8043618172539944263818) (lf 1116994424494424216) (lf 495453140528414758) (lf 95668115193886)) (node (lf 123705863938193) (lf 1745101) (lf 13503521126143666995246) (lf 119859250413626))) (node (node (lf 112709673787531) (lf 12684992653) (lf 7852499029) (lf 1007727)) (node (lf 30238650327047) (lf 837768498751226002) (lf 53332555767837) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 108807456308923179341512744) (lf 12483584058)) (node (lf 1384611) (lf 5436416009) (lf 132506990739632) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 1053962173263995018) (lf 66528306159669)) (node (lf 10671480967) (lf 11745452199) (lf 118211594469526) (lf 3178773)) (node (lf 10268876937) (lf 9002857885867424759956) (lf 1843297) (lf 105563317338136)) (node (lf 18144022437905) (lf 1581231) (lf 4501501009324950700074) (lf 16644333688))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 1622158) (lf 16712114409)) (node (lf 792721505079361672) (lf 62126769446953) (lf 16711753881) (lf 3350935)) (node (lf 102814874558603) (lf 66524816023605) (lf 128658297348258) (lf 105563585773596)) (node (lf 88521357631641) (lf 12953526449) (lf 132507057873101) (lf 548918))) (node (node (lf 11476770955) (lf 4094009387) (lf 120410819158163) (lf 8658001981)) (node (lf 86321931657363) (lf 132504104607889) (lf 120960977617098) (lf 3244397)) (node (lf 51131384569877) (lf 549472143847866410) (lf 128108608413863) (lf 10603749406)) (node (lf 123708011454617) (lf 14430052551) (lf 62129856716849) (lf 131953878499386))) (node (node (lf 112711552966797) (lf 1433647) (lf 16443416787) (lf 1056889)) (node (lf 87421443301511) (lf 1482805) (lf 123709890978005) (lf 105562780467216)) (node (lf 1302559) (lf 33539064438813) (lf 132506789404873) (lf 1335363)) (node (lf 1482921) (lf 1908937) (lf 64329148424243) (lf 15435874371)))) (node (node (node (node (lf 4764803079) (lf 126458870415456) (lf 4764803079) (lf 4764803079)) (lf 12416524455) (lf 7315496973) (lf 136905641320661)) (node (lf 1187857) (lf 792729753094504590) (lf 15101255881) (lf 3260709)) (node (lf 1269787) (lf 30790016876566) (lf 436900847076114464) (lf 123155503644696)) (node (lf 53328528793617) (lf 1433759) (lf 130307900137643) (lf 11677491246))) (node (node (node (lf 92919001325703) (lf 136355146301546) (lf 92919001325703) (lf 92919001325703)) (lf 90068884532266470469812234) (lf 62128917192777) (lf 1007731)) (node (lf 10403094675) (lf 97318524526737) (lf 1117015867118911640) (lf 3342661)) (node (lf 120407194820755) (lf 106115288703129) (lf 860261) (lf 123155772080156)) (node (lf 123705863954585) (lf 581699) (lf 130307833036972) (lf 15435874358))) (node (node (lf 13624270987) (lf 7315267629) (lf 133605092909203) (lf 576527830298230876)) (node (lf 117108525703317) (lf 32439284424723) (lf 120410617757850) (lf 3277173)) (node (lf 103914386186389) (lf 103916399648939) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 352291) (lf 15503909063) (lf 4722875450107926216752) (lf 117660629778496))) (node (node (lf 25840603766799) (lf 61026049810471) (lf 16443482325) (lf 8658034801)) (node (lf 118208171532423) (lf 7852171315) (lf 121510733389981) (lf 123154966773776)) (node (lf 10805829783) (lf 35738221912093) (lf 136905372803273) (lf 14631067738)) (node (lf 30239724216359) (lf 12175256454401242972170) (lf 549502383035138098) (lf 119861129461846)))) (node (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 15906611405) (lf 136355885498580)) (node (lf 97316511015049) (lf 35737416622121) (lf 14430052505) (lf 3211559)) (node (lf 32437673615379) (lf 31339772813337) (lf 15101304993) (lf 133051108442136)) (node (lf 53328528777241) (lf 35737953509409) (lf 1062978719843958954) (lf 11677769774))) (node (node (lf 900812294115631238) (lf 129204227498123) (lf 63227757764691) (lf 8255332459)) (node (lf 12013723795) (lf 132504104607919) (lf 4501428942933745877066) (lf 3162451)) (node (lf 120409073868947) (lf 136902151184553) (lf 61029942616163) (lf 131951865233436)) (node (lf 88521223381137) (lf 598083) (lf 7584210991) (lf 16643981366))) (node (node (lf 7453250302387237781643) (lf 15906218155) (lf 1089988771796639890) (lf 549502933462122556)) (node (lf 30238650343447) (lf 102816485367955) (lf 6241869909) (lf 3219847)) (node (lf 121508719730837) (lf 102816351084699) (lf 66528037642343) (lf 136350046027806)) (node (lf 1400995) (lf 1035945575462789254) (lf 16175169768) (lf 126456722931776))) (node (node (lf 9731956875) (lf 495422350444249102) (lf 51682885648454) (lf 8657969217)) (node (lf 1253401) (lf 12685058227) (lf 995415378645057692) (lf 133050571571216)) (node (lf 10671579279) (lf 106115557187741) (lf 1117020816129196200) (lf 15436374118)) (node (lf 127005338443943) (lf 13758980235) (lf 134156727894226) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe37b82a70f39 0x210615382b10f29 0x210437482a50ddd 0x20b42df87a09083) (w 0x16f42e287a49087 0x1dc13e48439086 0x211e15183a6908b 0x207a424c1fb0a91)) (q (w 0xe92425c8170abe 0x15404a484d86d2 0x2146044842c909f 0x18a2429c2b1074d) (w 0x48c3e44855864e 0x2166296855290af 0x189a42dc49f0791 0xccc1d3485d8abe))) (q (q (w 0x2186283851c90bf 0x48c3e548638332 0x192433648659016 0x21a62de866c90cf) (w 0x133a435c3270625 0x86c2c0486d880e 0x21c61ff83c890df 0x9ea439c3cb08fd)) (q (w 0xa941d3487583f6 0x203c26e873e90ef 0x21ee1b4873e90f3 0x9063a382410e95) (w 0x103a43ec55d0c4d 0x1f1a43fc01108b2 0x20b2440c6450c8e 0x1fda441c5bb0b82)))) (q (q (q (w 0x201a442c5030a0a 0x221644287f90a12 0x221e28185070ea5 0x221c403850b0ea9) (w 0x222e119827c9113 0x22360cc81950ded 0x223e0f082e50021 0xb6c34886dd0d55)) (q (w 0xdac1d042db83ca 0x224618386228d57 0x18b2449c2a504f5 0x225e33788958abe) (w 0xe8a44cc2fd05cd 0x19cc0cc889b86d6 0xe441c78746913b 0x22860e18754913f))) (q (q (w 0x1e42451c7730021 0x14243a948a58126 0x4b40988010914f 0x22ae31d87c69153) (w 0x423bbc7770021 0x1dec00848ad8ed6 0x1d9e3b38010915f 0x1a6c1e0868d0d6d)) (q (w 0x22ce1eb84289163 0x1e6a42dc49510b5 0x22c3bb48b58126 0x22e604588ae916f) (w 0x14143b9808b0021 0x24c3ce48bb9172 0x1f6c28287d6917b 0x14140498798917f))))) (q (q (q (q (w 0x14143ce48bd917a 0x2c0a248c18f32 0x14343eb4145828e 0x4ec00841478e9a) (w 0xb4c1a848c3826e 0x231e16c8318918b 0x42464c0bd01f9 0xc9c40247658eca)) (q (w 0x207a465c7d70f62 0x23363da87db064e 0x1ab2467c6370cb5 0xb7634b82dd0d0e) (w 0xf02343c77303e5 0x1a3434d46ad8d62 0x102426a468d83ca 0x143428287548d37))) (q (q (w 0x234624684308ee7 0x234e3e485050f89 0x4246ac08b1159 0x14b42ce48d780b2) (w 0x236e09b801091b3 0x237633a866f0fcd 0x1ff246fc4410981 0x207a470c8010ada)) (q (w 0x1c72471c6730cde 0x57c06d48e58ce2 0x1e6206dc30908f2 0x2520afc7470a1a) (w 0xc26217842900ae 0x148421484190791 0x1f34324880c91cf 0x120c3cc48819102)))) (q (q (q (w 0x229e453875091d3 0x229c286850b0fed 0x23ae20484ce914f 0x23b63ad85bb0eb1) (w 0x1ca2477c6370cd9 0xdec39e48f186f6 0x1d7c285881291e7 0x1d7c286880491eb)) (q (w 0x23e63b0801091ef 0x1dcc3fc85070ea1 0x205c28387568ee7 0x1d74292875891f7) (w 0x2074292881891fb 0x1d1247ec8fd0a0e 0x167a3bdc77b0a0e 0x23fe1fe82390b66))) (q (q (w 0x1792480c5b50bbd 0x20ca481c2150436 0x1792482c5c10b7a 0x170c3d2490787de) (w 0x16ec3d149099066 0x2062484c9090b7e 0x24363ce890b8b86 0x243e39b84e3100d)) (q (w 0x244612e82690b41 0x10ba489c60b0c55 0xdec1d1491587b6 0x24661198352922f) (w 0x7c41a3491b86e6 0x1994423434783da 0x7ec03b8280923b 0x248616c8350923f)))))) (q (q (q (q (q (w 0x1782491c5a70b1d 0x157c2ea49258b4a 0x7c41a249278b4e 0x874168492983da) (w 0xbe1ec802e9257 0x22d4043891d0de9 0x202a45ac5030fb2 0x2472496c7b303f6)) (q (w 0xb642f9492f835a 0x3dc07a80109263 0x19ac33289269267 0x24d61b98352924f) (w 0x1a0a49bc3730cb9 0xc34889398dba 0x1574314493b83ca 0x1d2c04386ec927b))) (q (q (w 0x2506305875e927f 0x19a42fa847d0629 0x250e04f811488fb 0x1f824a2c3f1007d) (w 0x9f24a3c837064e 0x233a4a4c66b0546 0x1a0c001494b86e6 0xcb431546838d0a)) (q (w 0x25362d3865c8d0b 0x19624a7c02b085d 0x182c2fa49518c12 0x255616c834e92a7) (w 0x22ba4abc32d062d 0xc9418b4959826e 0x2576114835292b7 0xe92280c46d0a01)))) (q (q (q (w 0xb4c18a495f8532 0x258e0fa831692c3 0x1c824b2c299074d 0x1ea24b3c325064e) (w 0x1e524b4c7d30466 0xc5a4b5c791064e 0x244123496d83f6 0x25be02a81331152)) (q (w 0x25c601180bd0021 0x19a44b9c2d906a9 0x22fc192871292eb 0x14c60f1853092ef) (w 0x25e602c805b0b45 0x10c24a5c94b0e6d 0x182c23e497b880e 0x25f6203888488fb))) (q (q (w 0x24ba4bfc327074d 0x101c4444981864e 0x26161b483a29307 0xb6418949878cca) (w 0x1c1428387169313 0x2636193874c9317 0x263e3da85070e91 0x135a4c8c2d90bed)) (q (w 0x424c9c13f08aa 0x7ec13f477b8ef6 0x265e06f8314932b 0xb6418a4999865a) (w 0x1e7428387469337 0x267e09f84d2933b 0x268640c85070eb1 0x20743e4823312e9))))) (q (q (q (q (w 0x268e16480a492eb 0x269607780eb0021 0x16424d3c1b50de5 0x22da4d4c66b0cd2) (w 0x22de04788b90a06 0x22e63e385030f91 0x202a4d5c5a50bbd 0x1afa4d6c8170a06)) (q (w 0x1b7435d46bf8dba 0xf041fb86b10d77 0x236e46d8812935f 0x26c6047809311f1) (w 0x18b24d9c40709ad 0xfc405749b58aba 0x51c0498794936f 0x1e9415186fc9373))) (q (q (w 0x26f613782a51377 0x22524ddc8411375 0x4ec45649bf8cca 0x270626784d5018a) (w 0xf4421680930411 0x270427784f10792 0x51c45f876b005a 0x1f5c28487d9080e)) (q (w 0x14243ec84070852 0x177c3f149c18fae 0x27161f483c89387 0x13544e3c4ef09e2) (w 0x1dac214802d1186 0x22fc3eb85090fb2 0xcb43f349c9828e 0x2736016842e9397)))) (q (q (q (w 0x14cc1e483d10aa5 0x441fd887f089e 0xf44217487f8812 0x21fc26984ef0792) (w 0xe5c10282090436 0x1dac4e688c307f6 0x27244e08147117e 0x21fe3eb85090fb2)) (q (w 0x8cc2a985231351 0x82410287c10436 0x23c4dc8427072a 0x51c3b5887f0126) (w 0x27241fa89c10fc2 0x270624883c890ff 0xf224e4c48f079e 0x125c4e489cd88d6))) (q (q (w 0x274622984d6939f 0x13524e9c5a70bb1 0x111c1e783c909e2 0x14c21649d58852) (w 0x115445689d513af 0x27661e783c893ab 0x133a4edc4f10791 0x13c426749dd89de)) (q (w 0x1cba4e4c9c913bf 0xb424749e186e6 0x11c41e440298052 0xa446184d693c7) (w 0x140c28387d90e9a 0x279643f876b0fb6 0xf224f3c0930859 0x142c3ec89dd13be))))))) (q (q (q (q (q (q (w 0x279c214874d079e 0x22cc4f2876b0412 0xb421549dd90fe 0x27764ee89e5804a) (w 0x23524f4c3cf0851 0x142c3a648d5811e 0x275410487d913ce 0x21fc3b588b313ca)) (q (w 0x125c1e449d593ba 0x27ae46a842c93cb 0x141c3ec874d08aa 0x27744ea87db0a06) (w 0xfec4e049d590fe 0x142c3ed87d91383 0x8241cb874d0a0e 0x21fc3b583d7079e))) (q (q (w 0x1f6a4eec02d13aa 0x3d43a685071382 0x275443f8455091e 0x14cc2a949c193ba) (w 0x115c22583c907fa 0x24cc102848f0436 0x1f64285874d0126 0x15c00889dd1382)) (q (w 0x112e43f876b13aa 0x21fc28184970fb5 0x1d3428387da9383 0x115424780f5092e) (w 0x21fc22589c10fb2 0x275402b801113ba 0xa54104444b8ed6 0x10ba104c76b0896)))) (q (q (q (w 0x826104844b93ba 0x21fe28184090fb1 0x82610480250895 0x18b44df855d1385) (w 0x178c110857e8897 0x19a449a49c18bbe 0x11cc1f883c8926b 0x1f6c0b985209387)) (q (w 0xfec3ec81450a06 0x277624889e493ab 0x1f5c4f2c9cf0fb5 0x101c3ec85090a06) (w 0x141c4f249ed87fa 0x27961cb874d028e 0x27524f7c9190f29 0x27944f749d58832))) (q (q (w 0x19a4397837313aa 0x1f044f687e1022e 0x27961ec848e93ab 0x133409488a9028e) (w 0x6cc29048a98ed6 0x10643ed874d13df 0x1f6420785030a16 0x22a64f6805b1152)) (q (w 0x4fc0a389e51159 0x27b602d84cd027a 0x1f6428583950e99 0x22a645489d513da) (w 0xf2445683f1005d 0xfec204844708aa 0xf2423884d2805f 0xbc24783e913ab))))) (q (q (q (q (w 0xbe1fd88a90412 0xf224abc0e312ad 0x11ac4e249ed8952 0x60c28f84d3085e) (w 0xfec01788bf028e 0x8cc49a402f9152 0x1cbc1fe811d0fc2 0x6cc4e787c10f2a)) (q (w 0x1d340c18395072e 0x140c28587d70fb6 0x22a401787d90a12 0x22a630585f0805f) (w 0xf0c1e3817911cd 0xbc285874d084e 0x1f6428487d7139e 0x273e0fd8956926b))) (q (q (w 0x1f9c2ac87ad0fbe 0xfbc25584a90e1e 0xf244ee87d71372 0xbc213820909de) (w 0x51a104c93507f6 0x82429089dd02f2 0x826017893507f6 0x1f643a6845511a9)) (q (w 0x123c49ac5030a0e 0x109c10488bf0fb6 0x1064269402f805e 0x26e62d286568413) (w 0xf224f8c02f0851 0x13c44ee49f388da 0x51c06289c893eb 0x9c02988c3115a)))) (q (q (q (w 0x27c4017876b085a 0x13bc4ed49c98fb2 0x1f644e389f093b7 0xbc3ec89c909aa) (w 0x14840bc842c938f 0x271c285874d005e 0x1f9c196844a9393 0x126c24c841f0e1e)) (q (w 0x1f7c33287ad13ba 0x271c28487d71166 0x135a225c9c9005e 0xf64461842d126a) (w 0xbc3b585070e9a 0x27c43ed85030fb2 0x2342017c44b117e 0x1dac499887f0116))) (q (q (w 0xbc3ed85070e9a 0x24cc43f813b09ae 0x1dac3ed85070e9a 0xb642fa444b805e) (w 0x23464fa844a90ff 0x277449ac3fb0855 0x25c405e88ad0056 0x112c01784d30ed6)) (q (w 0x2344269444b91a2 0x25c402d84ce92e3 0xba225c8d10896 0xd0a225c44b0912) (w 0xffc21548d185fa 0x140c3ed848b13ba 0x3d446a876b1266 0x112c3ec850b0e9a)))))) (q (q (q (q (q (w 0x19942ed444b805e 0x148c2c645db8cd6 0x112c0be814692e3 0x60421749c7805e) (w 0xf240a3802f07d2 0x134c45f83fb09de 0x1f5c28487d9138e 0x235421748bf8896)) (q (w 0x22fc06080fb0056 0x14243ec8409134a 0x112c0a3876b0fae 0x3044f540fb805e) (w 0x3ec2258147005e 0x5ec015842a917f 0x22fc26b417b9186 0x51c017876b02f6))) (q (q (w 0x112c3eb85090fb2 0x19ac445402f81f6 0x51e383801081f7 0xf0400189390d61) (w 0xb5416b893a82f7 0x1ac618586228897 0x12d20f3c1e70021 0x792383c3c3078e)) (q (w 0x182432d476b9162 0x22fe0fd83189163 0x1f1a49cc8b10c05 0xe9a4d2c7c50a12) (w 0x142440549c78cca 0x14243cd49c98ffa 0x142438a49eb8f32 0xc9438449f18e26)))) (q (q (q (w 0x142440749f78f22 0x10ec28e49f99002 0x60c02d843093f7 0x11dc2ff49fd8116) (w 0x280622684d313ff 0x123a501c4070851 0x1dc3754a0587d2 0xb740f24a078f22)) (q (w 0xbde17b85eb05bb 0x14622f5c6690901 0x114c2678a0989b2 0x82610484d69417) (w 0xd42506c5510a61 0x7442904a0f86d6 0x284e32488de9423 0xd4a50ac52d0bfd))) (q (q (w 0x19d448b4a178232 0x286633d83a2922f 0x19b250dc41f0b6d 0xb2c2f04a1d8cfe) (w 0x16ec2d3858c943f 0xfb40204a218c72 0x15b42f243ed8042 0x289609184c29447)) (q (w 0x289e25584a50791 0x28a614c855d0bc9 0x28ae19983a70c5a 0x286a4f6c4a313d9) (w 0x28b62f285df04ca 0x1c0a517c0e10905 0x102518c6e10312 0x7605780ab003a))))) (q (q (q (q (w 0x130a519c3d7091d 0xc2251ac63b09b6 0x275a51bc42f004a 0xccc3164a3980b6) (w 0x210c3364a3b8e12 0x28fe043842e947b 0x15862b084370ba9 0x290626d863b0cad)) (q (w 0x120a521c9610c05 0x137428c4a4581d2 0x291e31d866c89bb 0x1462524c5710aa9) (w 0x6343944a4b89b6 0x293e0c98708949b 0x138c1b1816b0e51 0x195a528c6570cb2))) (q (q (w 0x13b428c4a5389b6 0x1d1c52bc18d14ab 0x1adc1e04a598e52 0x296e31e866c8d6f) (w 0x155252ec0350229 0x21743d24a5f805a 0x29864218a4690bb 0x1512531c55f0a89)) (q (w 0x6ac1d14a658a46 0x227c3ca4a6786d6 0xe543c98a6714d3 0xcb416989970e8e) (w 0x180c3c884950e12 0x140c5304a6788e6 0x124c53387a894d7 0x299c4ee879c94cf)))) (q (q (q (w 0x65c28c4a67878e 0x1e541b5879294db 0x29c6196862c94df 0x299e53383df0851) (w 0x223a539c4a30f39 0x2c1234a75848a 0xe543a34a7785ce 0x294631d8a5094f3)) (q (w 0x164c53dc4730bfd 0x1e82533ca6714fb 0x4741a8485d90ba 0x140c5234a7f86e6) (w 0x2a0e1e584289503 0x283a542c9eb0cd9 0x9c2144a878246 0x8c2184a89885a))) (q (q (w 0x29ba545c9e507b2 0x29be3a3889f072a 0x1ea2533ca8914cd 0x29f45334a8d94c6) (w 0x29f623884ce94cf 0x2862547c0e911d1 0xd7c1234a9191e2 0x2a4e2968a7a86bf)) (q (w 0x27b43ce4a6794ce 0x29ca54ac7a50cfa 0x299c33787a90ce6 0x29ce338866c94cf) (w 0x1d1a54bc8430f4a 0x2a6e3748a99810e 0x2a762148a8907bd 0x16bc281863b152d)))))))) (q (q (q (q (q (q (q (w 0x91a54bca670792 0x2a3254fc05514ea 0x168c546c5230932 0x1e843d28761153e) (w 0x2a343034aa19086 0x2a2454e83cb1542 0x1e843d28429085a 0x16cc54b879d1086)) (q (w 0x299c1e4841b0b5e 0xd7e02c835e951b 0x106c54684cf0f35 0x2a3653383c9083e) (w 0x15540168a7514ed 0x7cc31185750aa6 0x17fc30385a30606 0x106c2d98a8d0a5a))) (q (q (w 0x299e3b08a670792 0x130253bc36b069d 0x16bc4e64a8d8246 0x1ba40cb8746952f) (w 0x2a8e2d789ec9543 0x10a2552ca710f21 0x106c54e8aa7890e 0xfd425f4aa994ce)) (q (w 0x299c55489cc9557 0x97c1fa85a29553 0x2ab61e385b9097e 0x18641e485b303e5) (w 0x91c2d14aaf88de 0x117420d85b30016 0x235c26a4ab18792 0x804520879b08b2)))) (q (q (q (w 0x106c20f85550b46 0x11bc55783c90aea 0x299c2d287610c12 0x22ca100caa90a5a) (w 0xf2422e88d78836 0x14b41008601018e 0x136c5568a671552 0x10f425c85030c76)) (q (w 0x2906554852d14ce 0x16cc2d1835f09a9 0x11341e4841b083e 0x18043cd835f8a5a) (w 0x2aa429682011482 0x2a3a100c76114ce 0x154c3c887470796 0x2abc5588575072a))) (q (q (w 0x2aa4296876108de 0x12643cc85090972 0x11ac22e4a4194ce 0x290430080c7151f) (w 0x1264554852d0972 0x80653382010f3a 0x135402c835d048d 0x106c20f85b30b46)) (q (w 0x8043cd844d0792 0x2aa42968a670ec2 0xb420580108403 0x16042d185530aaa) (w 0x156a1aec1ed04be 0x21bc2ad4a4187b6 0x1824528486f8aa6 0x31406380bb0c02))))) (q (q (q (q (w 0xf2422e841f0846 0x2aa42968a670b4a 0x48c1a94a518972 0x29442438a66955b) (w 0x804554852d10de 0x11441ae85b894a3 0x299c3b08a51078e 0xd761008aa90a5a)) (q (w 0x7bc008858114bd 0x168c26a862300b2 0xd7c20d841f0c02 0x1e6c22684590792) (w 0x1d84100886f06ba 0x806554852d14ce 0x156c1aec025085d 0x2a5c100435f87b6))) (q (q (w 0x2a8c3ce420194ce 0x1ea433886730f4a 0x146a100c2010cde 0x293c3a34a5189b6) (w 0x4449980ed149f 0x6b453449338ec2 0x6345054a5f832e 0x2a2c4618747133a)) (q (w 0x13dc394850f0ec2 0x1e6c1048401099e 0x1e72461c3c914d6 0xd52461c8c30932) (w 0x1ba2505c7930246 0xff454e4a6794be 0x230c54bc3c914d7 0x277a461c7a50ce2)))) (q (q (q (w 0x19dc54049df8802 0x188a540c79d0f52 0x30c123860303e2 0x82402c8011027e) (w 0x2a2c2d08a810f36 0xf24100876107fa 0x1ad635a83c09503 0x230c4218a810f49)) (q (w 0x181c18186229503 0x19dc5524aa98bfe 0x1e843d287a90abe 0x230c540849b0e12) (w 0x6741d148c3952e 0x19dc3134a818666 0x18643014aaf8abe 0x15e412d81f3153e))) (q (q (w 0x10b454485df0bc6 0x29a254fc3fd0b42 0x1464558c1930356 0x128455ac7091567) (w 0x8043b08a9e956f 0x2a6a54fc8c30792 0x270254dc199035a 0x230e54f88c30402)) (q (w 0x129c38484db1565 0x1ba254ac3c7152a 0x6640cb8795059e 0x6ac2538708953f) (w 0x2ae654f889f0f2a 0x292a55dc3a70f29 0x27ac54a85e31572 0x1e7433982010972)))))) (q (q (q (q (q (w 0x2ae60748314952b 0xf1c24989ed1529 0x50426b4a959186 0x29e653c8792957b) (w 0x2a543cd840714f9 0x19245124a7d9186 0x2a5623988c2944b 0xb4c11483591415)) (q (w 0x1e4c537834e9417 0xb4c11483591416 0x27045304a0b8c76 0x804238886d0f36) (w 0x29e255fc8c314fa 0xb9a53cc11b023a 0x164061824703e2 0x101c2d084d706b2))) (q (q (w 0x2b0e0ce89869583 0x27ac28184910f39 0x180c55f8ac10f36 0x230c1008761152a) (w 0x230e114834e8ec3 0x1e4254aca9b0859 0x19bc3b04abf81d2 0x14823b0ca7d0f52)) (q (w 0x13bc4364a7d88e2 0xd5c12e82469583 0x18f4507879486af 0x2a4e5498760958b) (w 0xf242008a0b0f35 0x14b4303859b1526 0x1d86100876111b2 0x1302505c56d0bbd)))) (q (q (q (w 0xc941d34a938236 0x14be0f1852e958f 0x14ca102c1dd0409 0x784175453383c6) (w 0x91e0ef824685d7 0x922125c1df0495 0x774103424983be 0xbb60f082ec840f)) (q (w 0xb9a174c1e105d1 0x78444c42e783c2 0x26ee1cd89ba9133 0x26c245bc8b71111) (w 0x11dc35849b18116 0xd5e0f083569593 0x159a11ac1d70469 0x1a0443145678a6e))) (q (q (w 0xfe61dc83f890c7 0x8da1fbc3b907ed 0x14dc2b4423783ae 0x15ae29b856a8ad3) (w 0x16b230ac53b0c29 0xeec22245ad8a72 0x110e1dd8442888b 0xf320fec1d503f9)) (q (w 0x76c29443cd876e 0x149e0ed85268a53 0x1dca295c1db0a55 0x22ec3b948bd917a) (w 0x2b2e33c86849177 0x236a51ac5031469 0x19f44fd48db8f1e 0xb6e0ec82da93f7))))) (q (q (q (q (w 0x246a4b7c1df12dd 0x14ec17b491b8c7a 0x221e45a888685ef 0x12fa45ac5050905) (w 0x1a0428c4acd8c76 0x283e31e8a0e959f 0x239a568c5031495 0x19d44774ad38786)) (q (w 0x23a60af88e895ab 0xa344c6890005 0x1a440f240038d16 0x1a4634981e48d17) (w 0x792349c69503c9 0x1a640f246958d2e 0xf0635983c083cb 0x1b122e3c6d30b8d))) (q (q (w 0x1b7435c46978dba 0x1a7636e869c8d33 0x1a42351c6dd0d45 0x1b7c1e046918dbe) (w 0x1a4e36d86928783 0x1b0234ac6d50d29 0x1b0c34446b38d86 0x1ad636186b48d13)) (q (w 0xa353c6af0d4d 0x77400840038d5e 0x7ae0f5801083bb 0x420f1c1e30021) (w 0x78400841df83be 0x7a60f4801083c3 0x42357c76f0021 0x1dfc00846b98e8a)))) (q (q (q (w 0x1b0e3c580108d83 0x42362c7870021 0x1e3c00846d38e4e 0x1b6e3c180108dab) (w 0x7ca008c6e70021 0x340f940098012 0x3e00781f2801b 0x149a0f9c3bd0a51)) (q (w 0xef42954527877a 0x7ce29a81f28a53 0x14a2293c5350a4d 0x19d435545298a6a) (w 0xbde0ec82f68a57 0x224a29ac50b1449 0x19cc56846ab8b7e 0x1b7e2868a448dbb))) (q (q (w 0x1d82373c5091425 0x1d165358727939a 0x2a942af89c10f49 0x126424d87a90e12) (w 0x28ea3b7c2010f42 0x19d43ca477f8936 0x12644e047838766 0x1d143b786710f4a)) (q (w 0x7c417347458402 0x1d841fe89cc8edf 0x1d14100852d0b36 0x7b42bf85e48e8b) (w 0x27043c3c5b704ca 0x1e3e29785fe8f17 0xf2423988938e8a 0x7824e6c3c908d6))))))) (q (q (q (q (q (q (w 0x19b2509c00d0012 0x10642164a258b82 0x2916322866c9477 0x2a963a389b1085d) (w 0x11742438a450a16 0x17042978601018e 0x27341e387450f46 0x224e44987a10f36)) (q (w 0x1802542c4991509 0x126456bc45d018e 0x224c2ff866f0f52 0x1d144e683c70a5e) (w 0x14bc1e38aa89127 0x2a1256cc745139a 0x1e6c32287a10b82 0x2a1656c87450f46))) (q (q (w 0x2a9256cc36b0749 0x27ac2858457090e 0x1e6c3d085c1148a 0x2a1654287450f46) (w 0x1ea2552c12306a1 0x162432f4adb8cde 0xdcc32283530986 0x13ec394811d0cbf)) (q (w 0x199430487a309b2 0x138c32f4add8f26 0x7243a387290246 0x1e4c56e8521037a) (w 0x1e8c33a8795071a 0x199430489cd0e8a 0x197e3cd8893150a 0x13c4449c3fb099d)))) (q (q (q (w 0x2b760748480950b 0x2a7256fca250f41 0x2a142298ae187f6 0x27fa32fc9cd0cbe) (w 0x11bc30349cd88da 0x2424336446f8c02 0x2a1602b840e93ff 0x152c571c42f0852)) (q (w 0x179413285b695cb 0x24245728ae78bbe 0xe8a572c4b9148e 0x1d145724ae98666) (w 0x28843d24ae58cbe 0x7245624aeb8f46 0x45c29081730286 0x23ac1ad80c30f26))) (q (q (w 0xb4c572879b09a6 0x11cc1e484710c06 0x11ac1e48a7b0792 0x5cc2694a7b8792) (w 0x113422489ea958b 0x1e4c4b58ac295cb 0x4a41ca87950e52 0x1c243d484d30722)) (q (w 0x12944f689eb02be 0x11c453d8ae50922 0x148c5104a7b8792 0x2b961bc868c9587) (w 0x23e2576c5850cb9 0xdac5744aef87b6 0x29e653c84c295d3 0x1482578c0c108b9))))) (q (q (q (q (w 0x1972579c4fb038e 0xdec1d24af586f6 0x2be636f879095ef 0xe9a53cc4e314f1) (w 0x2bee3ca89f793ee 0x29163d189091489 0x138c57a4afd8e8a 0x14d4576866c95eb)) (q (w 0x136427d872906e6 0xe340e787930a42 0x13ec3944aed8c8a 0x2bfe0c2818b0a42) (w 0x10a41e58abf11d1 0x2c063a3879907ea 0x1ca2581c9650bc5 0x107c53c85210386))) (q (q (w 0x29e44b58b0294f3 0x2bb43ca8aff1602 0x28b2322c6450e8e 0x6dc4b58521136a) (w 0x1ea425a86450722 0x29ec1e387450f46 0x6141d98afa8c8b 0x179451682990a42)) (q (w 0x1d14322856d095a 0xecc2f146458cbe 0x22cc1eb841b15a6 0x235c581496b878e) (w 0x1dfa53cc1910666 0x1ea4199852b1452 0x1e4c24d87090932 0x1e5453c8747072a)))) (q (q (q (w 0x126c3d4870912d6 0x2bf432f86450932 0x10f4301464594f6 0x25ae2b68a2c8eff) (w 0x257e2b6895f0bc9 0x19b2514cabf113d 0x114c4494a798c8e 0xf1c0e784b51127)) (q (w 0x25255fc4f10a42 0x2a2426a8aed80a6 0x6dc0e683fb085a 0x13c429083c7096a) (w 0x2bee53d86450f36 0x2aa42918b0315d5 0xfd420d8795030a 0x114c38484cf0666))) (q (q (w 0x2afc3ca8afb0936 0x13c41e387450a42 0x1ea453d86450f36 0x163c02483f6957f) (w 0x15b41d985e487ef 0x13c4290866d1212 0x27fa57dc7a30c72 0x2bfe3d18afd8c72)) (q (w 0x2c0608b843d09a5 0x15b42f2829913ed 0x14840c284ad15fe 0x2afc2788afb0f2a) (w 0x197c3a286450f36 0x115c247464594f6 0xf5c21789b101ea 0x1e6c4f5850b0e8e)))))) (q (q (q (q (q (w 0x133c22c89b093ef 0x224c0af83fb085a 0x29ec32289f709e2 0x25ac3d446458cbe) (w 0x1d1433887a50cde 0x19123a2c6450cbe 0x1e0c2f248938ce2 0x1ea444987a50ada)) (q (w 0x191432f85210cde 0x190433646458e8a 0x1d1632088de8cbf 0x1e0e0de8a930e8d) (w 0x1302449c5a50bc5 0x38424048df823a 0x138c1bd865a93ef 0x266a53dc60b0c82))) (q (q (w 0x97c2dc4a9381be 0x166c57dc5a3157f 0x2c1e305885c960b 0x2252584c3331225) (w 0x1a143c84b0b8666 0x129625287090c16 0x2c3634886cb0acd 0x23e2587c60b155d)) (q (w 0x2c462668a391512 0x1e9c3d484a50791 0x169c32c44a58c8a 0x16ac2d4876a9627) (w 0x1dae2c386588b53 0x1e0a58ac36b1431 0x2c5e0e4872909c6 0x129625284a30791)))) (q (q (q (w 0x1302582c4071609 0x12fa58cc11b09c6 0x9c2474b1b8c82 0x159e1098566963b) (w 0x12fa58fc5230bed 0x182c32b4b21887a 0x1b3e36785ac9647 0xf561ea856f0aa5)) (q (w 0x1792592c5270be5 0x14b45544b27859e 0x2cae296859a9653 0x18aa596c12909a5) (w 0xf0436586270ace 0x159e59687468783 0x1b2e2d784010b35 0x293a596c3850019))) (q (q (w 0x24ce49980f701e6 0x1b32527c2cf0769 0x6641d14b2f8d1a 0x2ca41e287609663) (w 0x50420684d49667 0x1a8635081fc966b 0x80412f83c30b71 0x8062968b2b0b46)) (q (w 0x155259bc30305cd 0x156259cc55b07d6 0x4f452c4b3b936a 0x3b447c4a598266) (w 0x33c0644b3d81e6 0x1354062845e967f 0x13c420089df1683 0xfbc5734b43878e))))) (q (q (q (q (w 0x180c08b88c4968b 0xfa442c4b4789a6 0x2ccc1fa8b209693 0x2b543ca4b4b8402) (w 0x23c45404b4d839e 0x15bc5734a818e52 0xfd426a4b4f8786 0x2d4e4dd83a696a3)) (q (w 0xf225aac4a70791 0x2afa5abc4f709ea 0x2afe2cd85a3083e 0x1a9634986a50469) (w 0x155401689030409 0x17da5acc56d0aa6 0x1e4416c83511602 0x1d1c53783950f26))) (q (q (w 0x17c4329858c9603 0x134c26a843d07ea 0x194e27687290252 0x17b40fa839f0625) (w 0x155432c87950f22 0x1d1c53783911602 0x154c0168204873f 0x16bc2ef45ed8aaa)) (q (w 0x2c062d7859a94df 0xf225adc5770791 0x154a5aec49d0926 0x12bc5aa4b5f8ae6) (w 0x2d065a084ce96ab 0xb425b0c12d09a5 0xf1c2524b6384b6 0x11643034b65878a)))) (q (q (q (w 0x2da61b5895e96cf 0x133a5b5c1231469 0x19725b6c41f0836 0x26ac32b4b6f89b2) (w 0x17fa5b8c4db0c76 0x23bc3d34ad795ae 0x14c4580884296e7 0x2d745bac3fd1166)) (q (w 0xe341234b7796e6 0x168c3ca85b300aa 0x10b42a58a9b0b36 0xf241fe8a9d0852) (w 0x14645588709094e 0x2d025bbcb7707de 0x2c165828abf078e 0x2de6436846b1681))) (q (q (w 0x1704484856d0f41 0x13dc5264b7b8f46 0x2ddc5bd866c96fb 0x2dde3d386370f3a) (w 0x177c5bdc5af0791 0x18d25bfc4af094e 0x1e5432b83410c12 0x10b43d28a9b0b96)) (q (w 0x129c1e483fd14de 0x14545588709095e 0x1e9c47786370a32 0xf245be8b408b97) (w 0x1c243ca84a7113e 0xfa428c8ab11536 0x154a5bec429085a 0x1244d74b8187ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e0e220847e935f 0x177c573841b16f9 0x1e9c1e58b830f36 0x14cc2a98b810f32) (w 0x24243d185c10f42 0x1e745bb85cb16e6 0x10a41f48a9c8b97 0x2dde235886c96e7)) (q (w 0xf225bec3fb1681 0x12bc2538b8587fa 0x2e2612f8246970f 0x23e25c5c5970bc5) (w 0x113c5c6c08500fe 0x2e3e2168b41099e 0x197a582c4071609 0x2d5c26a4b919086))) (q (q (w 0x2ad642d8ab49727 0x10a25cac8b307fa 0x2aac3cc8b9790e6 0x1e745ca87990882) (w 0x2e443cd87a70c82 0x2dc25c8c79b0f4e 0x10b25b8c60b10fa 0x2e662d18b9580aa)) (q (w 0x2dc45c84b9b8816 0x172c3d4879d0f36 0x11c45bb4b718f4e 0x2e461e8842896ef) (w 0x2e3c44f8b571499 0x297c54d86e90f2a 0x10a421683d10a32 0x2e7620388b2949b)))) (q (q (q (w 0x16945cfc6371645 0x1ea45ce85310b36 0x2dc420387a70b96 0x2e8e2038a4c9743) (w 0x14c42cd85a51645 0x101c5d086371746 0x172c3d4879d16e2 0xff45804b238f4e)) (q (w 0x2c460628b109603 0x2dc6203886d09aa 0x10bc5d0c0250409 0xf5c2ad8ba38436) (w 0x2c8c2998ba59702 0x2e5c2208aaa974f 0x1e6c22087a30c7e 0x1e8c31f89fe972f))) (q (q (w 0x1e645268b969753 0x2e8c2a94a4d8f4e 0x182c43e4ba38ab6 0x29341fd8ba915ce) (w 0x21f63d38799172e 0x21f2526c60b119d 0x172c3d4879d174e 0x10f424745cb9646)) (q (w 0xfd402b84bf1266 0x216a43ec429085e 0x2ac4384842907f6 0x1e8c31f8ade9267) (w 0x172e59185cb0f4e 0xaae15582af0d19 0x1d84591c4510791 0xf6c1e888f9172f))))) (q (q (q (q (w 0x15cc5cb8b8c974f 0xff45d38859085e 0x2e5e29682011736 0x1e9421d86e9147a) (w 0x2e9e2e5879d0a2a 0x274454e84af0e11 0x1e6c52c84071562 0x2e9c31e863b0f26)) (q (w 0x145421d86e9172e 0x1e942e5879d0a32 0x278a5cbc7a915fe 0x18ec5a54ba78832) (w 0x101c1004a45948a 0x7cc1fb8aea8403 0x184c35686970d76 0x145432b8433086e))) (q (q (w 0x1e8c48486390b4e 0x14f4522879b0402 0x1e942f487970f3e 0x1e742e58b970c4a) (w 0x1ba422c8b8c8403 0x296421d84d7085a 0x28f431e87930a2a 0x2bfc3cd87a5080e)) (q (w 0x172c3ce820114c2 0xfde06184d28403 0x102c21644338c06 0x184e30b85fe886f) (w 0x1aee22c813f09ad 0x177a51ec3fd0859 0x15b44598a458836 0x298628c879c94b3)))) (q (q (q (w 0x2d2e1fe8aa70ec1 0x2e5e25983c715cd 0x1c9a3b0c46b0ec1 0x14b442c8b0107a2) (w 0x1e5420d8a948e4f 0x129c59383c90bbe 0x298452f8b970dd2 0x172c55b8727169e)) (q (w 0x2a56100856d0f3a 0x10a25cbca250f45 0x2e1c5b94ba987fa 0x2ace5598709170f) (w 0x2b842ef862f15ad 0x12bc1e48b730836 0x14645588709094e 0x2a5455b8ab30a5e))) (q (q (w 0x2a5610085cb0f3a 0x2ace1e4857715cd 0x1ea2535c3c314d5 0x14bc56b4a95952a) (w 0x2eae29789cc956f 0xf5c4598a85085d 0x1e6c5908a32950b 0xfd41ff83fb167a)) (q (w 0x21f43cd4b219166 0x2aa428c848708a6 0x1e8c31c8b210a5e 0xf0c1e38b4b096e) (w 0x2a5431285cb0f3a 0x12c243ec79d156a 0x12c255ac3c3078e 0x2ccc393846b07de)))))) (q (q (q (q (q (w 0x2b8c1fb8b8c8e4f 0x180c2ff854b085e 0xfde239847108d6 0x1ba41fb8b4f0961) (w 0x1e743938ae714be 0x1d8425843f7956a 0x1e545938a668e4f 0xfa41f7842f1536)) (q (w 0x11cc235878e8ec3 0x1d8425887270f1f 0x172c3ce8a6107ee 0x21f454a86250402) (w 0xf0c1e78ae28403 0x1e8c31c8a2487ef 0x1c9e20d87868b97 0x2b9a3b0c2ff05cd))) (q (q (w 0x1c9c4e04787948a 0x21f62b88a1e8e4f 0x27ca50fc6090c05 0x15844d749f38832) (w 0x1e7c2928aeb0b1e 0x169c48486370f2e 0x2e022b0c7a30f4a 0x157457349af8ada)) (q (w 0x10b41e583fb0a8a 0x13645b84545885e 0x80426d879b144b 0xf6c2184a458f3a) (w 0x13645b889fe94c3 0x1e7410084db0f36 0x802533c7a70c6e 0x182c3134a25944a)))) (q (q (q (w 0x26bc2ae87a9152b 0x1e8c31b8adf1702 0x129c5be49af8f32 0x22d4070870916aa) (w 0x14cc2b685530796 0xf941e04a9b88f6 0x182c1e0c51d0c4e 0x13a42e4853d15d7)) (q (w 0x1e5c3ce820109ca 0x136454d87a90f3e 0x1e7410084db0f36 0x299c5228533135e) (w 0x1e8c31b8adf0f4e 0x27fa4d7c7a7148a 0x2bac3d44a458c6e 0x1e5c3cf853d16b2))) (q (q (w 0x101c52285c90a66 0x1e6c26c812909aa 0x1ca43d389af0e8e 0x136c27284e909da) (w 0x194a522c79d0402 0x1e8c31b85250b82 0x1ca409484d5080e 0x136c3cd84d909da)) (q (w 0x1e82329c79d0402 0x26bc3a38653148a 0x11645b049af8f4e 0x15bc1ae8558948b) (w 0x113447c83c907b6 0x1354269840907f6 0x182432a8b4686bb 0x15642b687a90782))))) (q (q (q (q (w 0x1e7c2178b11004a 0x1e8c31c853d0f2e 0xf6c09987930b92 0x2bfc1ae813111f2) (w 0x291427284e9144a 0x1e6c2768729135e 0x80426c879d09b6 0x1e8451285ca86bb)) (q (w 0x1e7426d879b06ba 0x11ac230435d8402 0x172e10a85588783 0x1e4e06280bd1465) (w 0x1e7e2a983ef10dd 0x8124d7c3d116bd 0xf4c2174a25842a 0x24ce1eb893294cf))) (q (q (w 0xe7c3cc83cb15f1 0x157431b89330aa6 0x24242d385d90baa 0x2dc43d185130f4a) (w 0x80426d879b09b2 0x2d821cfc79d06ba 0xfec47c83c9089e 0xf6c3748b8f0812)) (q (w 0x14cc4998ba314be 0x14cc1cf8b4f16e2 0x13b439484d916e2 0x80426d879b06ba) (w 0x2d421cfc7a70f3a 0x16945c6858d025a 0x1d1c54f85e30a8a 0x158432985250b82)))) (q (q (q (w 0x2dc41cf87a30f42 0x18dc27484e509b2 0x1ca452f86e90f4e 0x80426d879b09da) (w 0x2bba1cfc79d06ba 0x113e216842f0812 0x144e5c689b11541 0x1ca41cf8a45089e)) (q (w 0x136426d879b09da 0x113e3ce835d0402 0x129c18d88950f51 0xac1e480d7022a) (w 0xfec47c83d30042 0x614216842f0812 0x29142898ab10e12 0x1e6c2768729073e))) (q (q (w 0xd7410084d909b6 0x113c3d287a10f3a 0x113454f8566889f 0xf4c01083c9015a) (w 0x10bc20483fb11f2 0x1ba40c2844f085a 0xe7c522851314be 0x1e6c276872909b2)) (q (w 0x1e741ae820109b6 0x80622084808043 0x10bc1aec44110e5 0x113e0928182873f) (w 0x1e843c8854114e1 0x10f422087a71652 0x2d9433688e9097e 0x38431d87a90042))))))) (q (q (q (q (q (q (w 0xfd4289c7990e8e 0x2b8c2178429010e 0x13cc1f487090f36 0x27b451389dd09b2) (w 0x71c5798521094a 0x38410045418042 0x2c0c46b87a08a8b 0x2dd43d189090b82)) (q (w 0x27743d4833311de 0x17a42a287990932 0x28ac42145618042 0x1ea457188590cda) (w 0xf0c25483ef07d2 0x18ec2b087a70c8a 0x158638480210f36 0x10a407083cb11d1))) (q (q (w 0x27b424c83fb0f32 0x2c243d445678e8e 0x7243ca81b30ace 0x175629081c30e12) (w 0xfbc3d18ae715f9 0x1e9c3228b710786 0x1e543a385610baa 0x6140e481b30386)) (q (w 0x1a122eac0210a42 0x22543d246538c16 0xe140b147a38f52 0x2aec0b7889e90e7) (w 0x1e843d185e50532 0xcb432987a710b2 0x1e6c26c85130f22 0x289c38487a907de)))) (q (q (q (w 0x13cc57189ed13ba 0x12941f4842907ea 0x194e01085d509f6 0x194c0d3818f14d1) (w 0x15043748a270e12 0x150601085d509f6 0x21bc21483fd0a65 0x270458345d58786)) (q (w 0x8424c83d70f52 0x194c5c187988ca7 0xf0c569841f0796 0x845b2852109fe) (w 0x1752374c5410f36 0x17563d4885d07ae 0x28451b81751465 0x2aac2f1855b087a))) (q (q (w 0xff420d87270a66 0x194a0bac42f0852 0x182c2ea81751372 0x126424b89dd0f52) (w 0x138c31b85e90042 0x1ba42a087290f36 0xe7c2b08a9882eb 0x1ea42f184ad1376)) (q (w 0x197430582990b4a 0x1e5447888cf074a 0x5d43cc84410f06 0x1e6c27186370042) (w 0x1ba40c285410e52 0x14c43658b9682eb 0x182c45985d50f42 0x12644ee87a907f6))))) (q (q (q (q (w 0xe7e31b85e90042 0xfa4214840713fd 0x842788561894a 0x27fa2eac1750c6e) (w 0x17a401089ed1686 0x24245a646538c6e 0x2d941e18b43096a 0x194c2b085e90042)) (q (w 0x18dc01085d50a42 0x2b9a2b0c175073e 0x12941f783e91406 0x8540de82d0894b) (w 0x15542b385b50142 0x15b438485df0bca 0x10b42788521095a 0x13c45be40a187f6))) (q (q (w 0xe7c2b084a50acf 0x5d42f4802116ca 0x6f4540879482eb 0x2b8c21483f50a26) (w 0x12ac1f487a90e12 0x138c29084a9092e 0x1ca45b2879b09fe 0x1e9c32283c30a82)) (q (w 0x2bfa1cfc02102ea 0xfa42528429080e 0x5d43d386450786 0x2d02010c39f0042) (w 0xfa4571417589e2 0x129626c8516873f 0x2c6a289c4730c69 0x107c2ef45178882)))) (q (q (q (w 0x19cc01045418792 0x1e543308b168ac3 0x12643cc84410cea 0x1ea425486450f4e) (w 0x2dca2eac0210cde 0x1ba620f86539416 0x12642ea85210832 0x19bc3d4879b13da)) (q (w 0x1e7401086710f4a 0x14cc05045618ac2 0x12643228b4315c2 0x1e743d284a913da) (w 0x158401086730ce2 0x1882010c02115b6 0x158631a80a188e6 0x1c22eac5230a8d))) (q (q (w 0x14b44374621883a 0x188c0f885b88f07 0x1ecc20387b88f2b 0x2b3a3d0c63b0c72) (w 0x90c2d047a389b6 0x217609287648f4b 0x1eea437c22904f9 0x13b4567489593f6)) (q (w 0x23a62df88a491af 0x1154247842709ad 0x23c619987be91df 0x10c2499c52d0b45) (w 0x26e64f283d9099a 0x16a24ffc3d9085d 0x274a2b2c5630aca 0x49c42e45a98b76)))))) (q (q (q (q (q (w 0x274e31e87aa90bb 0xe924a6c6391299 0x4840014a5f854a 0xbec32d4003823e) (w 0x1a2a534c3750746 0xf22538c29b053e 0x214227cc4fb09f2 0x343b24a8187fa)) (q (w 0xdec3954a99801e 0x2b9c3dd4a9b89f6 0x10a420387b90b76 0xfbc1e184db0f66) (w 0x65c4fd4a9f87d2 0x1bac21d85149543 0x198c2df87910112 0xa2c5124aab8cd6))) (q (q (w 0x2aac3dd4a25804a 0x1edc2ac8a250bca 0xfa41f78a9f085e 0x1d2453686ea9557) (w 0x198c21788a50112 0x1e4454f83e90cd6 0x217a536caab0b8a 0x1d2437587ad032a)) (q (w 0x1e444528089057e 0x164c2ab87b70b8a 0x17942ef8299144a 0x1ef242fc4290cc6) (w 0x1edc3a488590a8a 0x217c3dd85bd11d2 0x10a433584070f66 0x1eec5a787b690bf)))) (q (q (q (w 0x217c3dc85bb0b82 0x1efc38587b1085e 0x1ed44f684ab092e 0xf0c1f783e914da) (w 0x11cc235843290bf 0x28ca219cae308e2 0x12dc25880ed08ae 0x10ce1e38432914b)) (q (w 0xa542ad48a5914a 0x1edc2e18791085e 0x23a629987b90b82 0x106c536c28d0bc5) (w 0x1d9447484330792 0x10a421780570122 0x1eec2e1879110be 0x2a62474c7b90b76))) (q (q (w 0xa143c84a9f8012 0x1edc29885c50b3a 0x2aae2ef85e30ada 0x6a43a480870dd5) (w 0x136c21785190326 0x27b45aa87b50e16 0x19ac3318aab0b5e 0x198c5294aab91d2)) (q (w 0x195a529c60b0cce 0x1d22558c6670cc6 0x138c39581b30a8a 0x148438587b11562) (w 0x294c3da8a2713ba 0x16bc1e484710c16 0x23a442f866b0b4a 0x198c54a4a538f7a))))) (q (q (q (q (w 0x294c2ef855d0f7a 0x2b62529caab0f7e 0xe4c3a487ab032a 0x280c3d94a95872e) (w 0x17fa529c8e914a6 0x178a555c47308d6 0x11ac2ff828d0b26 0x10bc1fe83c908e6)) (q (w 0x23a4529885f0852 0x2ac63db85c50f22 0x14b45558b010791 0x23a442f8a531562) (w 0x1eb41588a9491d3 0x2243758663071e 0x1eec21785bf0f22 0x289c3da48e991d2))) (q (q (w 0xa8c56c4a538e16 0x2ac61cb8790952b 0x1ef255dc52d1555 0x2342164adb9706) (w 0x2b6e5558ada95bf 0x2b6a575c54b15cd 0x2bac47483cb0cd6 0x1eec42f83c911d2)) (q (w 0x1ee42e087b70b76 0x17043db83d70f62 0xffc20587b30f72 0x2b6e4748adf0812) (w 0x2ddc56fcb830f65 0x14b42d787bd0792 0x217c3358b9b0b42 0x1ec43dc840b0796)))) (q (q (q (w 0x1eec47487b707ae 0x1e442e185c50b7e 0x1ee42058b9515b6 0x2b6e56d87910b86) (w 0xd76335835d11d1 0x1ec2575cb830f61 0xa142f1435d86ba 0x1e442d78aef8b42)) (q (w 0x1edc2de85c50f76 0x152c2ef4af987fa 0x10b257ecb010b5e 0x2c1e2d08aff8526) (w 0xff41e38b4115bd 0xf2c29687bd0f62 0x168a56fc41f07ae 0x19ac5838adf15fe))) (q (q (w 0x1eec2df879107fa 0x2b7e4748af915fa 0xf245bb835d0f65 0xd763de885f15be) (w 0xe4c3d68ae90f55 0x17140c98791071e 0x1edc3da870b0f7e 0xf5c4ee885b16ba)) (q (w 0x2b7c474866306ba 0x1edc2e28ab086bb 0x1d2457588e907ae 0xf2c33587bd06ba) (w 0xf245bb87b311d2 0x1c2a1aec85f15be 0x289c3d88ab1945e 0x23a41e5866b13ba)))))))) (q (q (q (q (q (q (q (w 0x1eac1698a8695d3 0xe4c30187490f5a 0x11cc3338397071e 0x1e4442f83c908d6) (w 0xd7455d87b70b8a 0x2b7c1e48b770f66 0x5d41e4435d90be 0x2b7e574874882eb)) (q (w 0x11c423584d3026e 0xf6c3b2885f0792 0x2b6c47485c10f6e 0x133a574c35d0f72) (w 0xfec278817508b2 0xf5c42f8ae9078e 0x17043db83db0eca 0x2b6c474835d0f72))) (q (q (w 0x1d2452b872a82eb 0x198c2698137025a 0x1edc1ed87650cd6 0x2b6c1ae87b90b82) (w 0x11ac47481750f6a 0x2ba642f83fb0792 0x2bae26a80c5099d 0x1edc1ed876515d2)) (q (w 0x23a41ae87b90b82 0x25ac2584ae995b6 0x217c0ba8ae908e2 0x1edc1eb85bb0f76) (w 0x23a41ae87b90b82 0x1eb454d83a482eb 0x1bac14c82bf0312 0x13ec42885e30e56)))) (q (q (q (w 0x279c3a48a0b0962 0x11c41e4841f0832 0x170c3c8885f0cc6 0x1edc1eb85bb0f76) (w 0x23a41ae87b90b82 0x181617186049537 0x2ba62f1829915ed 0x1cac57485a515e9)) (q (w 0x6140e781c30f5a 0xf1c55a84b50a42 0x1eec42f86670cc6 0x17043db83d70b76) (w 0x1ecc474835d0f72 0x2b7a574ca9b02ea 0x5d456d840f13ce 0xd743dc85c30f22))) (q (q (w 0x19ac3318a4a95bf 0x2b7c3da81750f66 0x6440cc8a5295bf 0x1d241c787ad15be) (w 0x2b6c574840f13ce 0xd743dc85c30f22 0x4ac0b5417582ea 0xdec06887ab0e56)) (q (w 0x257c2598b6906c6 0xf5c42f86630a1e 0x2a6454d8adb0eca 0xae447483db0576) (w 0x1d240ca8423078e 0x282c573841b13ce 0xafc3d682c10dd6 0x17043db856d0bca))))) (q (q (q (q (w 0x1eec2e1879102ea 0x3461ae87b90b76 0x3443da84ad1561 0x2b9c20d89e70e92) (w 0x1ec40ba856d1416 0x1e443dd87b707ae 0x1ee42e185bb0b82 0x23a41e5866b06ba)) (q (w 0x5d653789ec81a3 0x10ba1aec5af0bc5 0x11ac578485f8126 0x294e5798a2691d3) (w 0x19b254cc12b02cd 0x87c1f64a9b8d02 0x2a7a558c0a70156 0x2a6256dc387070a))) (q (q (w 0x2dc0b640d381a6 0xfcc00e40b782d2 0x81a54cc0af044e 0x1fc3b242078436) (w 0x14b457d4adf810a 0xfbc1e44ae99656 0x1d944478b6695e3 0xb8430c860095eb)) (q (w 0x292e3398a4a95f3 0x1c257dc6730a31 0x2bf60b2816704ce 0x1d9257fc11d1235) (w 0x2a7a583c0bd1472 0xf22584c337067a 0x107c2d04b1187a2 0x62c33283a2962f)))) (q (q (q (w 0x4b439b83690eaa 0x2c6e444813f0f92 0xc9446684a10e2d 0x1dcc0178b1b1643) (w 0x19a41a84b1b931e 0xb6449c881c9667 0x2bac26c83731666 0x45c334866507f6)) (q (w 0x1cdc3b984550186 0x222409f87c9025a 0x25d41c7899c9273 0x2ddc23989a10c06) (w 0x45c58d89390792 0x123c1e780c3027e 0x1dcc4448455017a 0x25045654939931e))) (q (q (w 0x216c4c58b5d0ebe 0x141c3b9888907f6 0x17fc3048aca92eb 0x14f429789750eba) (w 0x2d743af84cd1306 0x22241fd885b1316 0x2cea4bac5070ee6 0x1e4c1eb877b0052)) (q (w 0x262c19689750eae 0x13345ae885b0ebe 0x1dcc33283fb0812 0x1dca014c5071112) (w 0x68c39149759166 0xa6014898e9637 0x1d7c599c941155d 0x2cf626788889677)))))) (q (q (q (q (q (w 0x10aa5a3c07f0859 0x22225a5c3d9010a 0x25742d04b4d89ae 0x107c48d89a116a3) (w 0xdcc26784710792 0x4fc096874b0e46 0x2244ce8b4d022e 0x1154214842d079e)) (q (w 0x2d7e3b988890cd2 0x2d2c5af8b470ef5 0x2142174b478ee6 0x2d743934b4b87b2) (w 0xf3c4c183d716bf 0x2d1c3b983fb085e 0xfec4ea4b619112 0x180c0f7862296cb))) (q (q (w 0x154c2ac8533040a 0x260c5a28b6496cf 0x109c24783fb017a 0x2d2c3bd845516c2) (w 0x22245a384090ee6 0x2d96291859096c3 0x1d725b8cb4b0ef5 0x30c3038b5d1676)) (q (w 0x23f45104b7588aa 0x1dec1e48b751402 0xf641e788fb0a5e 0xfec1fa877307ae) (w 0x2d843ad88890812 0x2df65a389831342 0x1d7c58786070eb9 0x11542478b5d017e)))) (q (q (q (w 0x1dcc29e852f16e2 0x260c444840907f6 0x2df45b0875b168e 0x22941f78b6696e3) (w 0x2fc3cf85330866 0x22422a848f16ba 0x1dcc5a5842f0ef6 0x2dc447d44339112)) (q (w 0x10245b08b7d0866 0x22245a3898307f6 0x229621d89268867 0x2d74493cb450e4d) (w 0x22943ad84290ee6 0x268421986e50eaa 0x1dcc5ae875f0a7a 0x2d162048428914b))) (q (q (w 0x22945a3c3fb0851 0x29b43ad48a59112 0x4fc3a58373129a 0x1c8c26c89a10cca) (w 0x1dcc45283cf16ae 0x25420f84d71112 0x2cf4238842d0792 0x1dec1e784331112)) (q (w 0x10ce3b988a507b2 0x10ce2198a391699 0x10cc1e783fb13c5 0x29b63b988a51112) (w 0x134c5ba8b5f0eb5 0xfec29e852f14da 0x10cc204877b079e 0x1dcc45283d91112))))) (q (q (q (q (w 0x234048877a8867 0x10cc24388a494db 0x2e6c3bd44338ee6 0x14c4501877307b2) (w 0x22243b9845508a6 0xf245b68b50914b 0x4fc3a5847106e6 0x2d5c3918a390ef6)) (q (w 0x135c08b8a03079e 0x260c452886d1516 0x22243b986690866 0x250431344338a7a) (w 0x154c2ae8b5d0ebe 0xf5c332875d0a66 0x260c3b984330eae 0x156259ec88907f6))) (q (q (w 0xf2419683ef12c6 0x1d7c4c58471131e 0x2d7442d84d301ba 0x2cf42298a330052) (w 0xf5c3aa888907f6 0x25d43b984330eae 0x156a014c4330eae 0x290c299443392c6)) (q (w 0x262c40f832d0866 0x280c24a84730926 0x141c1eb898f01ba 0x1dcc51988890052) (w 0x2d74342881e92eb 0x274430183fb0c12 0x2fc3c9898f0cca 0x8c3bd80ed1316)))) (q (q (q (w 0x141c1eb8b45085e 0x1dcc51988890052 0x2cf61fd88b29487 0x14cc2a983ef0792) (w 0xf5c50189751486 0x1f224bac8890ee6 0x7ec16c899d0726 0x25d447d8317062a)) (q (w 0x2d7440f832d01ba 0x216c4c5848f131e 0x141c444842907f6 0x141c40e87730052) (w 0x8c0f04a438052 0x290c303842f017e 0x280c247852f168a 0x290e4ba88890ee6))) (q (q (w 0x1f2430183731161 0x1cdc3bd813f0186 0x133c26c8b571472 0x19a433283fb0412) (w 0xf3c1ec80290a0e 0x22c644487731486 0x22c41e48b771111 0x1e3c3b98a43079e)) (q (w 0xf3c4ba88b10792 0x16423c7c7731486 0x24e426945918466 0xa4283888908e2) (w 0x1dcc52183d90ef6 0x136427a894a9163 0x25d624987729297 0x141c44486651295))))))) (q (q (q (q (q (w 0x207c475860b0052 0x102455e87c912ea 0x1e3c40e88891162 0x1dea3c7c0290a0e) (w 0x135c1ec8a391272 0xf3c3c783c907f6 0x222401485071486 0x1334214478f8ee6)) (q (w 0x1e3c3b984871112 0x22244c184d49163 0x252e335827e9273 0x22243cf8b4716b9) (w 0x17243c78773090e 0x1154536842e92eb 0x1e3c3b984871112 0x22c434d88889487))) (q (q (w 0x268433285a894db 0x290c41f88b11272 0xba2d4c0290a0e 0x1a341c6833510ee) (w 0x2abc306860f0d6e 0x262c40f87c9031e 0x216c5ae8233045a 0x10a41fa83fb1352)) (q (w 0x1bdc2d484350872 0x1994536877b010a 0x11543bc88150fda 0x290c4ce8487103a) (w 0x25d447d88fd1342 0x114c01485070a66 0x24e43b988890f1e 0x1dcc243842f1162)))) (q (q (q (w 0x26ac2c6422d8f1e 0x23ec47e86690cd6 0x14cc1e483d507de 0xfd44c183fb1342) (w 0x111c116881b08a6 0x1dcc01485071112 0x1e3c24384290f1e 0xc9448e40298ee6)) (q (w 0x234424899c845b 0x10a4216877b0796 0x23ec22a866b1512 0x1e3c01484c71166) (w 0x252219ac7731112 0xcd44c743d58466 0x23ec22988a511fa 0x1e3c01484c71166))) (q (q (w 0xe8a014c7731112 0xda419ac665064a 0x10e61928314886b 0x17fa223c0bf03c1) (w 0xba2c6c607166e 0x114c30345a992b6 0x17fc18186068c1b 0xb9c303477388a6)) (q (w 0x27523b9c4530ee6 0xac456c47798412 0x1e3e3058aca8ef7 0x2b1a444c1f50631) (w 0xe5c01448a58cca 0x3dc07a87769163 0x156c10d820491f7 0xb6458f88fd8aa6))))) (q (q (q (q (w 0x22dc04784571022 0x19a4519843d085e 0x22141eb88b10052 0x164440649398f66) (w 0x10c429183f50816 0x3dc47d818111fa 0xf5c1ca87c71272 0x221401486690cd6)) (q (w 0x1c5247dc8b10f36 0x260419288130942 0x21c37a81ad123a 0x1ecc1c8802f085e) (w 0x21c4c086f49273 0x270420d842c92eb 0x21dc28885da9303 0x2604407855f054a))) (q (q (w 0x1284409832712ea 0x14461e7866510b6 0x1bd42bf82270159 0x271c14c82a30bca) (w 0x19944098b0b101e 0x107455845db864a 0xe9c15186f5085a 0xc9444385db16ba)) (q (w 0x199428887150356 0xf3c3d98391005e 0x49c0c145119272 0x221428880288bb7) (w 0x26b4458879b100e 0xe44014451191f6 0x21360d0884c910f 0x1bdc15180751295)))) (q (q (q (w 0x221c0178029010e 0x22c428885030f3a 0x115c4c8881c91f7 0x23f45198523087a) (w 0x23ec0fd881707ae 0x1ed4458879d0cd2 0x144428183950f92 0x221401480f5000e)) (q (w 0x24e659087b491f7 0x252e1b486650741 0x2ac20d826b00e5 0x206c37b85e3085a) (w 0x252c14c82a50546 0x60c09287371272 0x221400580f511f6 0x221c01788b10f3a))) (q (q (w 0x140c01483950f92 0xf6445740738a22 0x279247dc42f1472 0x23ec0c1493988d6) (w 0x140c03988b70052 0x271a47dc8850a22 0x26b24a5c2a3034e 0x22c43ce83d712da)) (w 0x3c438b832501ba 0x221c017888511f6 0x144428180290f6a 0x12eb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,60452784991338113027678348),(16,11677712430),(20,15033679967),(23,12885680192),(57,1008926174037041247),(80,16443654324),(91,8117414157133615882380),(104,909366),(105,66497856896848966259548307),(109,121508719665298),(125,3948031106177258872846),(162,981886983952629915),(163,684627416971264024),(175,963865988372881454),(186,1121528814138884321),(189,2028448957264014187361744988487686),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(249,194621209362531),(254,10847144907794660253702),(256,517965640301731862),(258,95668787273862),(259,128108541042822),(260,120410617782426),(278,28714386540300845317300241),(282,10994736874783114616842),(283,10994736881380184383498),(288,8670739917045080899614),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(341,123616834470152191827386402),(365,282280554095039643588122443794),(366,2312442300355490579888528234397714),(371,102266662445202),(372,133053390684339),(373,133052988022930),(374,133053390676114),(379,37178785752499914044407826),(388,891808394335355014),(410,3505174140969633972249),(419,136351858401432),(427,851278747542053002),(430,132506923409584),(431,15503999111),(463,128657491853513),(480,133055538421906),(486,1468229558448218118),(490,32342270848831749764554766),(502,109412682498185),(507,128657491943625),(508,1486246156249423882),(537,8523413684425008275478),(538,28714386558319641873326105),(539,15771746443),(540,292764215704494102),(545,12470404365078758055954),(546,12470512453668838203410),(547,98416425255046),(549,16616688732438838669006218255830958086),(551,5903674262249538740366),(567,133605831123122),(574,36574249222369282846285874),(594,995348850271715360),(622,4722803383716653826077),(636,123709890822301),(640,1008927826727501980),(648,1008926174036615258),(649,136904768659640),(651,4243174525901812195402),(659,194620672491619),(660,194621209395299),(661,35738087784496),(663,15705358563),(664,16242229475),(665,16242262243),(666,414381198463688735),(672,1085495068377907400),(674,4243174525351787487257),(688,1121529363692978356),(690,2454451369437833468400015279292450),(691,8929237562002467619021),(692,13282196222757367775272),(693,13282196226605859799080),(710,1094498968359354514),(712,36876296263881447094837295),(724,7083977596508188123158),(726,13429734148749316948012),(739,14610325770566240092206),(741,1044962120431968425),(746,1022377595532795942),(749,5903674262249538699403),(757,67625804251158),(758,1044962122310992040),(770,9003105606938620502163),(774,1094498968963571890),(777,1121529913046376658),(778,13724918087124272185396),(784,914325292021031050),(802,1094498417932353582),(809,1121528814205845706),(815,576523981604765787),(833,14351864145614343323654),(834,576527280541982745),(835,963869287847886934),(836,14942159955973048975366),(837,14315123789751604543522),(838,15089887040847405711394),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,3187043),(844,3187015),(845,120960977158283),(846,3186983),(848,14905428604010761609222),(849,3186987),(850,2150183021712667094620374800023562),(851,3350827),(853,508942495175229478),(854,14315123807345938333762),(855,80273610948675),(856,136355885252797),(857,3318099),(858,14942313105852063088706),(859,15052993570294320398402),(860,711649014735487006),(861,1094495119531794579),(863,3187027),(864,1035908187906162790),(865,1089951383434608754),(866,1080944184179867760),(869,1085496717980950733),(871,14610325769466728251436),(873,702641815480746012),(874,1116972981198831736),(877,1053922586415644778),(878,6510305312),(879,47833453879327),(883,4243165518152532975642),(884,9187564037727950840010),(899,136353804820632),(915,9150670556728431042760),(930,4243174525901812195354),(944,103916332540050),(946,80273610948662),(947,837749804301860922),(949,38690127755700705572651051),(951,102266595287186),(953,8966135553749580988562),(955,981864992377716826),(956,120410617741466),(957,4722875425365625667601),(959,134156727500883),(961,74962367014719950362837190),(963,132506856521931),(965,9150670556728431050952),(967,544998783340437529),(969,127008022683795),(970,9150688574425945243852),(975,1117024664487215302),(976,13624107062),(977,436900847008882720),(978,1062978718233125003),(1055,8264925050529462878257),(1056,864786795631353905),(1057,131956831797359),(1058,4058499894839557218321),(1059,4722659247634904252433),(1060,4058747620858488348719),(1061,9150621011627119288416),(1062,4722659249284238778385),(1063,6420237140058287759494),(1064,13557424273),(1065,4722875425365424341009),(1066,4722911482203211309111),(1067,8264979067335235330075),(1068,1094503917638443206),(1069,14430077081),(1070,716158662817660982),(1071,13288988831),(1072,576514083986341919),(1073,53331683188767),(1074,8486484160886587252763),(1075,576521231751929915),(1076,576527830096863326),(1077,544971292731129894),(1078,129207382008018),(1079,770176012641493006),(1080,116561857282187),(1081,58337349238422802915295372),(1082,4058747597217511890986),(1083,4722875425365424463904),(1084,8855419025868775497821),(1085,8855139778499468304443),(1086,1085497268072095913),(1087,4501528034769327579191),(1088,128657491705979),(1089,131956831281259),(1090,123159933796447),(1091,15033966687),(1092,91812912316438),(1093,4058765613815044628494),(1094,1008885485730537503),(1095,1094477525801844870),(1096,136355885252793),(1097,16174678125),(1098,8854874056225110360081),(1099,66528037625912),(1100,102266997989522),(1101,576496490391207968),(1102,436884901942722591),(1103,12952387614),(1104,5940563246797531381790),(1105,963850593868234838),(1106,3505174138220385140761),(1107,119861130018911),(1108,549505682711003218),(1109,119859250683962),(1110,864771402066083904),(1111,1008886590141939808),(1112,15033819231),(1113,15503909066),(1114,53332152991766),(1115,1008926173097484383),(1116,1008926175781445690),(1117,8265105195616082903135),(1118,1008923973872508974),(1119,463901001544753174),(1120,1008923975952883758),(1121,770182610516664370),(1122,806211407535628314),(1123,517946396431925270),(1124,963857192078991494),(1125,1117010368217661497),(1126,1117015865775882297),(1127,576524531696107580),(1128,864792845294567576),(1129,1008923976758190138),(1130,864778549428609088),(1131,436900845263781917),(1132,1094504467595583658),(1133,74959267578856266007511130),(1134,16644571265),(1135,36875705900513246224801821),(1136,9187528005075795230806),(1137,16644833409),(1138,131951596937240),(1139,1013426477814300832),(1140,119861130453143),(1141,120960977617035),(1142,1080992564033478686),(1143,8080642262877131137167),(1144,1116928445541433369),(1145,1053928081825734717),(1146,1117012564959494239),(1147,1117010365936238687),(1148,783706608773414958),(1149,1008926174037065823),(1150,1040455772025503878),(1151,1058470171004756141),(1152,132506722082989),(1153,16174620839),(1154,131957099716711),(1155,16174882992),(1156,131957100232815),(1157,1053965465556877359),(1158,1053965469784858720),(1159,1008926173768187997),(1160,129206173802669),(1161,70376865292344),(1162,15503310983),(1163,35737886261277),(1164,4501487472134567878682),(1165,481917598876016666),(1166,3505174138770073845777),(1167,33249260316405307319509009),(1168,4501523500931586908186),(1169,4501514521223344439338),(1170,132506721845357),(1171,9150670556728431050955),(1172,136352328261805),(1173,7084382987553988771984),(1174,1035947767102824487),(1175,3579096228002139594769),(1176,4501528034770401321015),(1177,1094503917571096746),(1178,120410282180750),(1179,4722915981403986812957),(1180,118211795402887),(1181,2028404384168011861222355525255174),(1182,1049409090042626104),(1183,837748149664858128),(1184,1116979576859156510),(1185,455615435328185125307208048783),(1186,92368641532038),(1187,9150639008432972570679),(1188,3505174133821935853582),(1189,3505174138770073788433),(1190,576522881891795004),(1191,10134601863),(1192,1103452285638115388),(1193,549505682710872114),(1194,4501523500931586908202),(1195,544983387358937113),(1196,67707926288481080732336224),(1197,292764214899187734),(1198,770182610516664346),(1199,75264524642056081158668320),(1200,98410049232918),(1201,91812979466262),(1202,797207507151290400),(1203,1116976274834137143),(1204,9150422825756194070571),(1205,1121528814071767261),(1206,463901551636111382),(1207,8080448617439472869519),(1208,8375371309099063795786),(1209,4501523500381562552346),(1210,1008926176654393439),(1211,554661822215434069496056717367),(1212,129207784136843),(1213,129207314727054),(1214,1058469072097337439),(1215,4722911454162376327200),(1218,4722659249284775673885),(1219,3505174140419945267229),(1220,517946396499173414),(1222,7084261359569871495198),(1224,4501523521823851372599),(1225,986406529451647123),(1226,4058747597217511890958),(1227,252231819058208793),(1228,544965794837291033),(1229,517946396499173398),(1231,990912328639144083),(1233,58336906516558436010918024),(1234,981902378993967162),(1235,7895931630509137510416),(1239,136904701657289),(1240,87420973473838),(1241,129207314825370),(1242,128101695561784),(1243,905320292863320204),(1244,8080642263426886910087),(1245,1080959577744744497),(1246,1080943079768596527),(1247,544997684231790648),(1248,1117025214578606280),(1249,16443342985),(1250,14228750535),(1252,1035947775424774239),(1253,9150449786876590481433),(1254,133605831188693),(1255,4464575984431777832985),(1256,1094495120404332698),(1257,12483256374),(1259,13557260427),(1260,118211728736455),(1261,123709890977992),(1262,15101255884),(1263,1058469622188753101),(1264,864776894657568827),(1265,14832730312),(1266,118211594076295),(1267,13557424287),(1268,14430060745),(1269,981902378188660782),(1270,16711950540),(1271,123709823377565),(1272,981902376712265752),(1273,121510196502728),(1274,123709890978007),(1275,423386199231815705),(1276,1080983771698561119),(1277,508960090515308561),(1278,891800697821118603),(1279,14429569159),(1280,1094498968963555482),(1281,15772377286),(1282,118211594494102),(1283,783705503623798799),(1284,995365892903387168),(1285,136905372827879),(1286,133056142303399),(1287,35738087735322),(1288,123709823656081),(1289,810746350761476242),(1290,1099011915513651410),(1291,4501275802401184669725),(1292,544971293066723360),(1293,130307833176236),(1294,549501284328915009),(1295,133604757094517),(1296,62129588420682),(1297,136905372786864),(1298,11879637135),(1299,15101165721),(1300,869290391432970263),(1301,8891907170805123121177),(1302,132506856521949),(1303,423386198426509337),(1304,5756068777307792465944),(1305,127008023134358),(1306,53332421459994),(1307,891808394939449488),(1308,1269899),(1309,14832738446),(1310,15772262542),(1311,13288857745),(1312,127008760971399),(1314,1094495670428213395),(1315,70376126922843),(1316,1085494518957285542),(1317,53332622925856),(1318,576527280475177020),(1319,8892199941622528737425),(1320,4722803383716654219296),(1321,123705595469969),(1322,576514084925866013),(1323,576514084925857821),(1324,1121528813870309581),(1325,70376126922811),(1326,55616491349509745386070151),(1327,4722875425365692899360),(1328,127007150162055),(1329,4464621033075656900678),(1330,1022377595532795974),(1331,13490045063),(1332,4722915972606081802272),(1333,129208053055693),(1335,132506923630797),(1336,117269494144196338226946082),(1337,67077793497182),(1338,8966176068551625236614),(1339,549474892626935850),(1340,576521232624369723),(1341,4722911481652583079965),(1342,15101239456),(1343,549489186278096925),(1344,129206375014545),(1345,1654855),(1346,1053969321029198028),(1347,4501415417289309044767),(1348,1654919),(1349,118211594502279),(1350,36875705900513246224801823),(1351,119861130453138),(1352,52594029082358659278028832),(1353,4243016880121228550169),(1354,4722659249284171694097),(1355,1058472370632294600),(1356,8596975459854200217740),(1357,549499634189058113),(1358,126458200146120),(1359,98967590600758),(1360,508960090515300369),(1361,1121528814273126625),(1362,4501415414540529975327),(1363,14430134474),(1364,1117026313418997970),(1365,16309305557),(1366,4501415414540529909791),(1367,66528239034471),(1369,1121528814071611596),(1370,136354475983053),(1371,73753441168080973772538068),(1372,391843957598208031),(1373,133606435250389),(1374,986403780672577675),(1375,1080993118353596618),(1376,1058469622188777682),(1377,124802153930826),(1378,990912328638931103),(1379,4722659247085215547417),(1380,136355885326525),(1381,544999333096251417),(1382,423388948615282762),(1383,436900847075991584),(1384,70375254482976),(1385,1013426478149845152),(1386,63229301342273),(1387,9003105606939157643476),(1388,576496490391142432),(1389,869298643206905910),(1390,423386199232012319),(1391,80274080784438),(1392,1035948325181432008),(1393,128657491853510),(1394,123616354697178089397747746),(1395,132506856521932),(1396,8966198612941531087050),(1397,120960977551507),(1398,6420178591613864501382),(1399,1085497268340605103),(1400,15638102220),(1401,123708816728209),(1402,73450582456301171074187318),(1403,576496489652813853),(1404,1121529913046163637),(1405,53332622934048),(1406,544755278406032920444406988938),(1407,481935191867514909),(1408,132506923581645),(1409,8892393563413170028576),(1410,8929305124793776562390),(1411,85222285688886),(1412,869296444452053046),(1414,2271889873848535090615370251567138),(1415,66528171925607),(1416,127007821758663),(1417,4722915985803443003452),(1418,544971292999614496),(1419,1058467422225907882),(1420,4501428942383385665565),(1421,5829873742162616893457),(1422,968389378673074311),(1423,1022384193340588082),(1425,1094490721619607699),(1426,106994436563929452900040754),(1427,132506721984657),(1428,9150679564477508780242),(1429,1094504467595583690),(1430,7121294487350735511691),(1431,13318999609771288756258),(1432,4722803367771655045151),(1433,74959230532233085464666142),(1434,1058466873409495179),(1436,127008761258150),(1437,9150296692530564882462),(1438,127008291610829),(1439,63475173277808086433841299),(1440,8929215044004330766538),(1441,8929282601297611768013),(1442,14698463371),(1444,1094503917638443209),(1445,14429593735),(1447,132506856513737),(1449,72541969292404120854396960),(1450,16711778457),(1451,121510733349021),(1452,1121528813870399662),(1453,1121528814004502732),(1454,16711868620),(1457,7084346957107501006992),(1458,8375371309098996416554),(1460,75264524642056081158660128),(1461,436899196600541215),(1462,130306826453197),(1463,995365894581223484),(1465,15436792010),(1467,15772377301),(1468,8929282598548832698570),(1469,1085497818096500936),(1471,1121528814138884249),(1472,127558852821207),(1473,517965640301731910),(1474,129206845006024),(1475,1121525515268309145),(1476,1067455377946534026),(1477,1085496716437094571),(1480,15503802569),(1481,986399382491603098),(1482,13557391499),(1484,129207784521867),(1485,15772434571),(1486,129208120205527),(1487,576527280475308124),(1488,95668787273871),(1490,127008761372846),(1491,14832722120),(1492,15772262598),(1493,1094503367748329685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec40b8b6511f9 0x102c40c8233062e 0xc944ba843107ea 0x3dc07888af0e2e) (w 0x1cc45b88fb01ba 0xbc1ca87b50f92 0x1444281879d110e 0xa4334866b110a)) (q (w 0x4ec4ac40739162 0x22de04789148a23 0x2a2420389191031 0x45c458879d0cd2) (w 0x1f24094873706d2 0xa40398511027a 0x23ee33283a4827b 0x3bc0758409115d))) (q (q (w 0x1cc0148183085a 0xfec27b84d49233 0x1bdc426873716aa 0xc9438b8919010e) (w 0xa4332852b119a 0x4f43da839b00e6 0x10bc48c83ec92b3 0x179404380ad044e)) (q (w 0xa94151881b0dee 0x1e7401489590532 0xe543e4813d1162 0x28143bc413d8052) (w 0x168c5c4859a8ef3 0x4f41c887da9233 0xfbc2ac413d8052 0x1c4c07a814692b3)))) (q (q (q (w 0x26061eb855a92eb 0x22c4d8891d0021 0x260e014808f010e 0x1b520c0c1810051) (w 0x260c193898b8942 0x21c008813d035a 0xa4045808f1176 0x263e1c8802e9177)) (q (w 0x23c04587651176 0x23c04581470052 0x232c1d348bb8052 0xa8c3328ad8933b) (w 0x1bcc46981ad005e 0xe5401788ef117a 0x1cc45d81370722 0xa4043813d0a0a))) (q (q (w 0x25dc49748bb8302 0x22f437987b1005e 0x1cc09b88ef0722 0xa4043813d0a0a) (w 0x60645d80ff0302 0x1d9401783251305 0xa4047808b0722 0x22ec0c080110352)) (q (w 0xa40458087011e 0x262c0a34181827a 0x261a45dc325064e 0x1d9c36988bb034a) (w 0xe5409e89b90eca 0x1cc0c1813b0252 0xa40c08391005e 0xf4c5708b549177))))) (q (q (q (q (w 0x232c4bb842f07b6 0x60c09d88a30722 0x4f428287b100e6 0x1ccc0d289870052) (w 0x4a401788bb11a6 0xa40c18391072a 0x60409e850500e6 0x22f60c0894e9177)) (q (w 0x228a477c4090859 0x141403988ef117a 0x22f645d8181027a 0x1d940fd83910b51) (w 0x7740f1855b0d82 0x2d5c36945a991de 0x1d9c26981ab086a 0xe441ca817d005e))) (q (q (w 0x3742d483cf091a 0x1d9428280f112ea 0x23bc47c80f711de 0xa445d88bd01ee) (w 0x60409e80731162 0x6ac1b5833482fb 0xbc46987b10e26 0xe441ca80f501d6)) (q (w 0x6040be81370306 0x4f428280730052 0x4f61eb88fc80e7 0x1f6a0bec1b9005d) (w 0xa441f82a50372 0x606458879d00e6 0x15220dcc3a5005d 0x5cc01443358a46)))) (q (q (q (w 0xa9c376443580e6 0xfd42d285a0891b 0x1cc0bb80288b53 0x20fe2ae85d682ef) (w 0x2b1a351c6a30d15 0x15742a348bb854a 0x1bdc28186f4917b 0x1c5c281871491f3)) (q (w 0x1e74281879a925f 0x1ed428187b28f37 0x1e6e458879a8f3b 0x10ba4c1c3d7085d) (w 0xdac0174987890e 0xa41ca88b90722 0x23e40da892e9173 0xe941d182a3064a))) (q (q (w 0x1e6c03981850cca 0x22e40148391005e 0x14942a3479b8f3a 0x22e61eb85588f3b) (w 0x1e6c0bb89870ef1 0x19a41a74177886a 0x9c2ad44358466 0x21bc2d0479b804a)) (q (w 0x23e6213891890df 0x1cc014817902ed 0x5dc45888c082ef 0x23061ca80289163) (w 0xa9c152817d0de5 0x5dc4be842c82fb 0x1cc0c288fa925f 0x22ec3d848fb805e)))))) (q (q (q (q (q (w 0xda439981af0e26 0x234c443802f11f6 0x1994282817d1182 0x5dc03981850052) (w 0x22ec3da417d9162 0x22c403981850cca 0x1cdc0d7871702fa 0x5f4039802906d2)) (q (w 0x11f2443c029131e 0xe440dc447d85b2 0x1cc0c280290cca 0x5f6443817d0302) (w 0x234a0c0c46d08bd 0x5dc014817d072a 0x2004282881a82fb 0x205a0bec17d02ee))) (q (q (w 0xdec50c41b983f6 0xa8c4d3897688bf 0x61433283a50746 0xe4401788b100e6) (w 0xdac0bb80290f62 0xe544698391005e 0x10ba443c1770052 0x2802460cae707d6)) (q (w 0x19ac46083c916ca 0x10b41fd83f50cd2 0x24bc40c823302fa 0x2214039817302f2) (w 0x234c45888870a0a 0x5f60bb8029072a 0x5e449784351031 0x207416c88b100e6)))) (q (q (q (w 0x5dc1ca88d302fa 0xa444385050f6a 0x1c5c0718438886b 0x10d41b48737035e) (w 0x1ed40be881d05b2 0xbc46988870a0a 0x1cc0148391072a 0x15b42aa402982ee)) (q (w 0x5de169834e80e7 0x15542f682170a25 0xb541b6834e82fb 0x1bd411689f0886b) (w 0x6f40dd81b7005e 0x229c014822d830a 0x69c45244398a12 0x221e27d8520910b))) (q (q (w 0x22c601488a5944e 0x22c439a81a115ed 0x142433288850e2a 0x28ec51348858872) (w 0x22c601480870a42 0x22c44f880e312b5 0x142445388850dea 0x89c1f648858872)) (q (w 0x22c42f280ad085e 0xa9437a89f9010e 0x229c44282990546 0x1f6221cc4390a12) (w 0x229c21c88858722 0xc9444244398a12 0xc9c44248b1914e 0x1c5401484ad1026))))) (q (q (q (q (w 0x1482442c8a71162 0x10bc1e888b1974e 0x2032469c029085a 0xe44595802f07aa) (w 0x2694409847d1022 0x1d44428395095a 0x239c21380870dea 0x10e40fd89c911a6)) (q (w 0x11c41e4841f114e 0xf5628480290a42 0x3ec11485a11019 0xe444d2802f1292) (w 0x1bd41538075072a 0x282c4fc88a7010e 0x109c20f83d5096a 0x272446988e70792))) (q (q (w 0x11c4284843903f6 0x25621eac0290a42 0x7d41ea888587a2 0x8b421c81fb1392) (w 0x8b628488a70052 0x1eca1eac2a30749 0x2dea116c509045a 0xa221cc5e3120e)) (q (w 0xfac1ef48d38a42 0x24be1f483de91f7 0x8b44f58397114d 0x25662bb85de9293) (w 0x25de44c8af10c69 0x7b410e85e50b71 0xf241f786350686 0x2be41c6859d16aa)))) (q (q (q (w 0x17fc063897706b2 0x168a1a1caab0c02 0x77a4bbc59d0836 0x106c5cd80c71512) (w 0x156c2be497d92ee 0x121c142828f0bc6 0x10042028ad7048e 0x7c431a897d0b36)) (q (w 0xd64173889903de 0x31c1a183c312ee 0xd0e55586010bfe 0x1ed2202c6dd0fb1) (w 0xdec52f41b98372 0x2ba4c3c67112fb 0x65c377498b80da 0x1cfa4d0c7db0e9a))) (q (q (w 0x26963e7875b0232 0x2b5a4d3c5b10b39 0x166c26a85b9078e 0x26a602e8059157e) (w 0x26ae00680090d85 0x3c00680090ecd 0x26c622085f4935b 0x3c004800d0d71)) (q (w 0xdec271894c9373 0x195e2718656938f 0x15524e4c52d0ab5 0x11b422e49d58a5a) (w 0x27e61f7857e93d7 0x290e26d84ed0e69 0x2942536c5230ab5 0x18243bf4a518876))))))) (q (q (q (q (q (q (w 0x22d607188b48eff 0x2ac61e183c509fd 0x1482487ca43121d 0x148c2c74a439562) (w 0x2bc62d387589563 0x1352585c239134d 0x21435c4b218262 0x276c3a94b3780fe)) (q (w 0x240c2aa4b478c76 0x1a041d3457b8af6 0x2d462b685e0969b 0x237a5afc05b0285) (w 0xe343a648df8c92 0x2d9622085f696c3 0x134a5b3c33f0c69 0xa43d14b718266))) (q (q (w 0x14b41a147a38a1e 0x2dee26d875296eb 0x24625a4c3ef1691 0x26e40ff82e70016) (w 0x17fc303861914ea 0x26a435c4a758a5a 0x1ae22fdc0c70bf6 0x8b423f49a99736)) (q (w 0x7fc3a389a908b2 0x17ec30086191372 0x14b44bb8a75087a 0xff459585b30ea2) (w 0x1802116cabb0792 0x155223fc5ff0bf6 0x2c0423f862f045a 0xf2c2968abb0792)))) (q (q (q (w 0x8b61e883db07ae 0x2cac35c83fd1645 0xf6c116825f047e 0x114435c422d87a2) (w 0x168c4bb840b0792 0xf441ed852d045a 0x8fe2ba8554845b 0x2cac2d98a751372)) (q (w 0x18641e4897707fa 0x14b411685ff0c2e 0x1c8a116c3d107b6 0x1d4c0b5863b0cae) (w 0x188c1858459018a 0x116405d8ad70c12 0x107c2118aa91352 0x1d6c59586770b4a))) (q (q (w 0x14b41e38b0107fa 0x2aec1e440bb8ebe 0xf4411680bb08ff 0x1ae205dc3d707b6) (w 0xb9a116c459081a 0x15bc1e4440d818e 0x2ba232bc5af0bf7 0x26a632b85810786)) (q (w 0x14b4002824311f9 0x80c35c4a758176 0x17fc3008247018e 0x91a591c61915f2) (w 0x31c17086b90406 0x26a25bec5ff0c02 0x26e45918b7d0c36 0x156c10d825f0b2e))))) (q (q (q (q (w 0x29d405d88590a5a 0xe3442a874c9353 0x182442c855d048e 0x2df43a4875f0cde) (w 0x156c53a81f11646 0x59a42ac52d0176 0x136426d87231142 0x18f426284bf023a)) (q (w 0x1d4c45386850e0a 0x1ae41168457018a 0x215413782030482 0x2aa421e866f0e92) (w 0x182430d830b061a 0x7c45918b7d0ebe 0x29d405d852d0ab6 0x8b64d48b2b07ea))) (q (q (w 0x188a120c00711f9 0x1034300846f0c5e 0x86c11689b9047a 0x2ec42c852d0ab6) (w 0x90612082e6861b 0x8f4120830d0c0d 0x86c11689b90472 0x2ec42c852d0ab6)) (q (w 0x7c41c982e6845b 0xc3615385d68483 0x23f43cd80a90dca 0x180412087470b7e) (w 0x16041e283f30c46 0x21642ad821b0aba 0x1d6c33885a50176 0x16e4135826503e2)))) (q (q (q (w 0x14b4116859d12ee 0xf2430b83428483 0x25dc05d88590ae6 0x906120852d045a) (w 0x904206cabb0cad 0x8b42ce80bb10b2 0xb8c23742418a5a 0x86c4d386571372)) (q (w 0x167405d88590ab6 0x195e120852d045a 0x1d1e1e286170f05 0x1d1c55485730791) (w 0x2ec42c80c70bfe 0x904296822d12ee 0x15cc3ca42418cae 0x904300846f0792))) (q (q (w 0x8b42ce89770cae 0x2ee29680bb10b2 0x1d2a116c4070859 0x19d43ed42418c7a) (w 0xe144dc45738ce6 0xf0c5134657870e 0xb2c16289b88e8f 0x1e5605d875c8f07)) (q (w 0x179242ac3c31181 0x1a9c35e48a18af2 0x1b940d687548d7b 0x1b442d488d911a) (w 0x2e9c46481669183 0x10bc21683e90056 0x28c46081150722 0x8c464402b813a)))))) (q (q (q (q (q (w 0x12c41f88115014e 0x2c1c4a1842c9193 0x26a642d8b4b0832 0x11c44d488a51191) (w 0xed4015816302da 0x2f44a148c98722 0x13dc20c814b085a 0x5b44648a3916aa)) (q (w 0xe441da802b02c6 0xb2454f80d5071a 0xeac1d783b30586 0x5b403080988057) (w 0x194a030c197094a 0x1ba204cc41d0846 0x2640b684a5974e 0x12bc030843b0f76))) (q (q (w 0x1ed40148b550942 0xb1454f4061895a 0x35444a80998596 0x281c375819700c2) (w 0xe3c1d982990056 0xa41c887490756 0x1372015c4ad0f6a 0x10742164061831a)) (q (w 0x12be03a8a07014e 0xac395867314ad 0x1d2425680290f6a 0x28d43da402b8722) (w 0x106420085210f66 0x1ee42d785a107ea 0x281c13e82290466 0x1e441d98299059e)))) (q (q (q (w 0x1eac08c80d1071e 0x13761c88749071a 0x12bc16483ed085d 0xe3c1d98075140e) (w 0x295a257c3910e92 0x2e9c58b46538cfa 0x1ee432987b50a42 0x1eec13e82290466)) (q (w 0x1e441d9829909ba 0x1eac1c88749071e 0x12bc1e180d1071a 0x136457d44dd8056) (w 0x4c454481e28ca7 0x25dc20084d515d6 0x1ba426d87b28dd3 0x8cc3dc86730a32))) (q (q (w 0x194c068827d0452 0x1cac44387b50326 0xecc14c84af09ba 0xe443a4838f0f22) (w 0xac385838d0f56 0x12be3398a5a8057 0x1eac4f687b501a2 0x1ec2015c02b071a)) (q (w 0x1376014850d0932 0xaa329c2290b41 0xae1c8874909ba 0x137616182c9153d) (w 0x289a374c4f30a41 0x27d4290489589f6 0x143428587b10f66 0x19bc52d48c98052))))) (q (q (q (q (w 0x1efc1c687ab1287 0xe443a488c90056 0x246a015c3b301a2 0x19bc33648c98232) (w 0x281e08c83509353 0x19b252bc63d06e6 0x18241874a758b86 0xd4432d80cb05a6)) (q (w 0x32e31e837302a2 0x222a0a8c3d11405 0x3bc3b2488b8b86 0x6ec2904afb81d6) (w 0xf0c1e384b2960f 0x252623d89488967 0x1882474c48911d1 0xe3c514462180a2))) (q (q (w 0x223644689a09453 0x2b624d0c087166d 0xe040694b178cea 0x284e0078a1281a7) (w 0x293221ac63d0869 0x19c44a64a4d8cde 0x2b762868adc929b 0x2c62591c5090401)) (q (w 0x18ec53f4b198a16 0x2b4e1e38ad294ff 0x244a3a2c5090e89 0x19fc3bd49138cde) (w 0x235e0d288d68ef7 0x29ea570c3c315c1 0x14344fb4a7b8cde 0x2cde33a865a93ef)))) (q (q (q (w 0x15925bec5090989 0x19d453445658a6e 0x1516285854494d3 0x271a517c50d145d) (w 0x19e428e49c78cfe 0x2e3633d8b029713 0x1462515c67b1455 0x18ec58c4b8f8a06)) (q (w 0x2e0e2848b829633 0x22ea54ac6751529 0x18dc4d448bb8cfe 0x2b663408ad89353) (w 0x145a5cbc67514b5 0x19fc43b45098a12 0x2da63408b688a2f 0x103a4afc68112bd))) (q (q (w 0x1802207c05b0996 0x2c72265c46f0c46 0x101c4284b1d8046 0x298e2de8a629747) (w 0x134a5d6c4e31499 0x153c1034baf89b2 0xdcc526402d805a 0x10b41fa8b7c9763)) (q (w 0x2ed60cf872e9767 0x2ede2aa8b390b01 0x2ee63aa81d10dc9 0x16742cd805d048d) (w 0x17412d82469777 0x15a25dec8d91656 0x23c5334569965e 0x2cbe2208b7c94cf)))))))) (q (q (q (q (q (q (q (w 0x16e25bec091129d 0x1b525dfc59d12ee 0x2f06004800d001e 0x17825e1c60b1005) (w 0x13ec4ee45958b2a 0x46c2718744978b 0x3400781e28e8b 0x3c0ee4bc78012)) (q (w 0x2f2e30588389793 0x2f363a184e31025 0x29825e7c60b0f7d 0x4cc26a4a618122) (w 0x25361bd894c97a3 0x2f4e24783e913c5 0x2eba5eac2a70dc9 0x1dfc32d4baf887a))) (q (q (w 0x224c32c44c18982 0x2f5e587875a8eff 0x1d5a5ecca4d0ebd 0x101c54e4bdb8b7a) (w 0x2f7e31d865a97bb 0x1d745f0c0bb0eb1 0x2f9631b863917c7 0x169c338860b0cb1)) (q (w 0x2fa631b85f297cf 0x18d45b38339178d 0x15b40be89c496cf 0x3ec437871a82fb) (w 0x1b841ca82a70e1a 0x270403a80870e3a 0x1c24459866b085a 0x107c285870513ce)))) (q (q (q (w 0x27c424b89dd174e 0x169c18640fb8e2a 0x1c2438e86e10abe 0x10bc42f8a2d010e) (w 0x1c14335866f0e32 0x1c4c501871b0a1a 0xdcc1ca870c861b 0x169c334866f0cba)) (q (w 0x1c4c4fa871497d7 0x2fb6014850d0a16 0x2fb438284d917d5 0x13ec54289f097d7) (w 0x1c6c5f5870309e6 0x10644ee4beb8052 0x2fbe01488b317db 0x1c745f584a90e41))) (q (q (w 0xf241e88a03169e 0x2fbc4f884ef09e2 0xc343904beb8052 0x2fac4f683e907de) (w 0xa427884ef0792 0xc3601484f113ba 0x27c45f5c4990051 0xc3401480fb061a)) (q (w 0x11ec07b897481f7 0x34007814681ef 0x45c1aa41478012 0x2436d430d89aa) (w 0x77a4bac00f001a 0x20aa4f8c00f0012 0x1cd25f7c5c50b86 0x15b42f64bf18232))))) (q (q (q (q (w 0x2fd603b827e97e7 0x2fc2490c6431241 0xebc2f04bf18246 0x2fe60718b2297ef) (w 0x2fee38989970f61 0x18fe321863f0f99 0x2ff607480df0e25 0x22ba5ffc6790cd9)) (q (w 0x3006006800f0012 0x5b40b3804d00e1 0x47409187229807 0x1d2c07087c4980b) (w 0x3843d84c078e1a 0x1bda604cbfd0e16 0x42605c18f0326 0x243604c0d801a))) (q (q (w 0x26aa607c00d001e 0x7ec41849ab801e 0xa43364c118f7e 0x305622987789827) (w 0x305e51685930bbd 0x134c4e883ef174d 0x3a418b4c1988a6 0xc940c883a29837)) (q (w 0x58c2108166983b 0x3086239861e983f 0x19b41a98277062d 0x58c03684fc9847) (w 0x2c042fd44fd82ce 0x110443f45fb8bda 0x27164e2842890ff 0x2fcc2ef85930b5e)))) (q (q (q (w 0x18760f7861d0ada 0x14b42fd4c25871e 0xe3c0f78c250c3e 0x198c2e686588bf7) (w 0x26f442087e2984b 0x126c44a87329083 0x309e00582e6937b 0x6443ab435786ae)) (q (w 0x5c0814c298e32 0x9ac13280aa802f 0x30b603b87509857 0x18a2617c4e50d69) (w 0xdd45724c318c9a 0x116022823686eb 0x8de27484e50d6d 0x9fa434c63910d1))) (q (q (w 0x30ba022c27b008a 0x80c5204ae589d2 0x30be46583a29483 0xc8619583210d19) (w 0x14d2619c12b1145 0x1940b14c3587ea 0x200c5e18930986f 0x2e8c3794c398c7a)) (q (w 0x11644cf4c3b8876 0x30fe0428914987b 0x132a620c40715d5 0x8542f64c4383e2) (w 0x24404688a2988b 0x31262038a88988f 0x7ec3fe852d1491 0x1fc4774a4983ea)))))) (q (q (q (q (q (w 0xdac31e8aac9897 0x1a0e0908682989b 0x178c627c299162d 0x314e2de8b9698a3) (w 0x14aa62ac56d0c69 0x18f41a74c578532 0x18aa62cc7d706d6 0x19d440288cb1786)) (q (w 0x25544014c5b8fae 0x14b40ff823e98bb 0x8fe33a83a283ff 0xa4c1164c5f86d6) (w 0x8a462687f718c3 0x1b3a626c7d70ffe 0x307438946cf8d26 0x11cc3114c638f62))) (q (q (w 0x3136626875098cb 0x319e40088e10bc9 0x16ec4914c698a7a 0x152c21749238c7a) (w 0xa141498c6b8bca 0x248c40085830a5e 0x313430085230452 0x224c40049238f8a)) (q (w 0x2c5c14c88690cb2 0xdac33a863d0ffa 0x1dfa434c1990a0e 0xdac33a863d050a) (w 0x1dfc58988008eff 0x1f5c1b586750c7a 0x248c30487c5189a 0x18f43d8822918ba)))) (q (q (q (w 0x1dfe3e287d706d6 0xfd42038b6b0fed 0x2a741e289c49247 0x11b427d83c89627) (w 0x62c29087470e66 0x30741d18713030a 0xdac3a88b310ff2 0x2492626c6030cea)) (q (w 0x18a432c89258aba 0x3134304852b0532 0x20141b586750c7a 0x310e6218bbe989b) (w 0x101c22c8c470859 0x314c3148a1f114e 0x310c29687fd0abe 0x20144658c4d1002))) (q (q (w 0x287e3eb86750f62 0x310e2d783fd0b41 0x3074623c4ad0e25 0xdac3a88b310ff2) (w 0x10043fb4c4d8cea 0x16bc0cc86dd0b42 0x1c4c2568b550ff2 0x314e3a88c4d064a)) (q (w 0x147436e8c3b0fed 0x12b401487f90332 0x313419287130cea 0x1ffc3a88c531002) (w 0x1ffc3eb87b1143e 0x101c55287f6943f 0xdac31e85310b46 0x1fe2552c80305b2))))) (q (q (q (q (w 0x1ffc2b6889d02ea 0x17345b785209877 0x1fe41d1852b030a 0x18f461d8801113a) (w 0x1ffc552836b0cea 0x16bc20085a0913b 0xe942e7886296df 0x19d40cc895f1002)) (q (w 0x12b43fc486386d6 0x2274192871310c6 0x1ffc3eb8aa518b6 0x101c45348638f62) (w 0x1c4c2568c5a913b 0x19d459887f9183a 0x1ec43a887d706d6 0x19d431e8c12954b))) (q (q (w 0xc9438984ad1827 0x2a965528c3b9196 0x1ec43a887d710c6 0x22c44284a1f943e) (w 0x6543fc86f3169e 0x1a1a626c1850332 0x282c2f285b50576 0x31b615886f298a7)) (q (w 0x31be3798a530e65 0x31c638981950316 0x2cc43fc8c1d0746 0x1d44639c36b0cea) (w 0x12b443487f898eb 0xc9438986010c12 0x1ec42978c751196 0x21a63a885830fae)))) (q (q (q (w 0x2cc633a8b310ff1 0x31c23bdc1950ef5 0xdac5988c5f0322 0x15b46294b318ea2) (w 0x314e62a861916aa 0x10bc0448c6d0749 0x66430086350a96 0x314c40085a712a2)) (q (w 0xdac33a863d0ff2 0x12b419287130636 0x2cc446583250e26 0x1d443eb87b110d2) (w 0x30ec6394869943e 0x1d443eb87fd0b82 0xa242f249518f62 0x317c46588e10aaa))) (q (q (w 0x1f5c2dd8801189a 0xa2629e85830a66 0x287c4348951154a 0x1f143eb87b10efe) (w 0x31bc3fc477f8ea2 0x1c4c0cc81950316 0x11bc22e48698322 0xc9c62f4a1f8c0e)) (q (w 0x19742c484c2954b 0x1dfe1cb877e8b13 0x13cc598c1c90a41 0xd4261dc1190e66) (w 0x314e0918c4d8c7a 0x159a636ca070e65 0x30ec3fb4567878e 0x19c45284c3b8246))))))) (q (q (q (q (q (q (w 0x1dfe1c7877e94a3 0xa263a8828912a1 0x19d414c88690749 0x1d443e287d706d6) (w 0x17944708c2e92a3 0x1f5c1b586750b92 0x1f5a617c7ff0b82 0x241c5ab4c6f90d2)) (q (w 0x8a42d185fd10da 0x1f1420382d318b2 0x314c3fb8c2f0efe 0xb4c63787d706d6) (w 0x168a617c7c50efe 0x1ff4203852d18c2 0x20042dd85bd0ffe 0xdac62987f7185e))) (q (q (w 0x1f143bf82d30fae 0x18f4636875112a2 0xb4c3a887d706d6 0x1fda4a8c7c50efe) (w 0x30be50781230dd2 0x254414488c310c5 0xdac3bf82d30c7a 0xa263a887c50fae)) (q (w 0x218e3e281c31825 0x230e1b5867518c5 0x18f4461886318d9 0x1f5c1b5877f05a6) (w 0x218e3e282890ea2 0x1f142838b970fad 0x1d42144c7510512 0xa243fc8c6d185e)))) (q (q (q (w 0xdac3bf82d30c7a 0x218c3e287510fae 0x58a144c38f072e 0x19ec4bf450784c6) (w 0x218e33f83a68eff 0x281a461c64306a1 0x15dc2f2495186d2 0x11d623a816c940f)) (q (w 0xe62609c2a5162d 0x317c3e24c2f8512 0x228c075844e98a7 0x30fc043842d0816) (w 0x6b439987130de6 0x314c0c281a50356 0x170c2e287ff0ffa 0x232c33687f90f32))) (q (q (w 0x1f5c33a863d0512 0x314e0148c2f0f8a 0x14b442c8b0102f9 0x6ac5bf871282fb) (w 0x1ffc3fe88e112be 0x16fc2e185c51002 0x15aa5bfc36b0f32 0xf8e2a3854907c6)) (q (w 0x1fe46298b7f172d 0x1f5c14487c50052 0x23f45558b108a93 0x10e22b5c52d1602) (w 0x200437981bb14fa 0x14ac14c82a50546 0x1f5c61785490f32 0x10e646587c50512))))) (q (q (q (q (w 0x241c5bfc41f0791 0x29f429089078bc6 0x1bcc62cc1bb18a7 0x200429582990546) (w 0x1ffc11981fb0d56 0x29f45bf852098c3 0x1bcc5a781bb0bc6 0xa6415282a31002)) (q (w 0x10e463087fd0a56 0x15243cc87b11196 0x1f1414487d7185e 0x14ac1928c468873) (w 0x108454c85e696ff 0x27b42568a99883e 0x200437981bb0a42 0x2dfc14c82a50546))) (q (q (w 0x1f5c61785490872 0x1f1414487990f62 0x152631e8a168873 0x11bc30085fb0995) (w 0xb6440185fb8a5a 0x17ea50bc31505a6 0x10e43e2863d02ee 0x170c3ff85bf1002)) (q (w 0xa243cc85c50ffa 0x1f1431e87b118ba 0x2dfe491893282ef 0x9dc5bf89891005) (w 0x1f143d881770452 0x1ff42e187ff0ff2 0x30be14487990b8a 0x15260e085490e65)))) (q (q (q (w 0x1b242938b7f1871 0x5dc114822b0642 0x1ec43b887fb185e 0x1ffc3fc87510f8a) (w 0x1e642e287fd0b86 0x285a0bbc8050512 0x7043898c09065a 0x1ffc2df88010f62)) (q (w 0x20142e287fd0b86 0x7d459c847e942f 0x1ff42968b0104f2 0x1ffc2df88010b8a) (w 0x13c12342798b86 0xb3c05585e31856 0x1d403b86f316fe 0x16fc40087f904f2))) (q (q (w 0x17143fe85c30ffe 0x5dc1b98733142e 0xa243cc84390ea2 0x149c61c404f8f8a) (w 0x1dc43fd868d0d92 0xdb41b885c50b86 0x9e40fb831284f3 0x1f14027880305b2)) (q (w 0x201414487990f62 0x17742f6404f82ee 0x30e413cc52d177a 0xed436482cb0a4e) (w 0x1fec027831b0642 0x16fc40087b10ee2 0x17143fe85c30ffe 0x285c1b88363100a)))))) (q (q (q (q (q (w 0x1d440bb83730e66 0x1f1414487990872 0x39c195893a809f 0x200c18c898901ca) (w 0x9dc118834b16fe 0xdc41b6804f0452 0x1dc43fd87e902ee 0x1fe43a887b10f8a)) (q (w 0x17143fe85c30ffe 0x13e40282890f32 0xc4a072c3730e65 0x10e43d885fb05a6) (w 0x170c3ff85bf1002 0xa243cc85c50ffa 0x285c072854882ef 0xbfc1ab8b7e81cb))) (q (q (w 0x1c4c07285fb076a 0x1f140bb831b065a 0x20043fc84390f62 0x1ff42e187ff0b7e) (w 0x201414487990b8a 0xc4e13a898882ef 0x95c19043579006 0x17cc29386590d92)) (q (w 0x1c4c07283b506c6 0xb641ab831b065a 0x9d40bb88031786 0x2014027829904e6) (w 0x18f43d887710ff6 0x19cc3a884390f8a 0x1e642e185c50ff2 0x1874050404f8512)))) (q (q (q (w 0x3960be834118aa 0x5f4401863d12a9 0x1ec42e187ff0ffa 0x16fc40085c511c2) (w 0x182459241778f32 0xc6c3468c550d92 0x3943898bfb0652 0xb6431e837106da)) (q (w 0x1ffc3fe817d1006 0x3963fd87710f62 0x148c5f4860916cd 0x8a42d085a30b62) (w 0xb6449180e502ee 0x13c470817d1006 0x171440087ff0ffa 0x1ec43e285bf0b86))) (q (q (w 0x1d4421c82890f32 0x12bc3fc404f8ff2 0x13e02787c50052 0xf22072c11f0d05) (w 0xd7c2b5411f9692 0x28dc2ab41778a5a 0xb3c2b783d1182e 0x13ec48384b5138a)) (q (w 0x72453e8521137a 0x20042e287fd0e66 0x24821abc7990b7e 0x12be1b9847f8232) (w 0xd5e401875106ae 0x5dc1ab88e102e9 0x171440087ff0ffa 0x1e643d885bf0b86))))) (q (q (q (q (w 0x30ec31e835282ef 0x1f1421c8751009e 0xa240bb8a5a86af 0x10e43e288050cde) (w 0x1ba44534549809e 0xdcc39981c90a92 0x13c21c87c506ae 0x24cc5708b1286af)) (q (w 0x250c2a4c8a7113a 0xd5c11482330ffe 0x13c0bb8799100a 0xd5e3e282890872) (w 0xa0414c81fb18cd 0x19b4338856b84fa 0x2bcc4f645fb8f62 0x17ec03b86f30c3b))) (q (q (w 0x18f41a983730e66 0x27b22fdc7511876 0x1a0e0e888d309e2 0x15ae13e82a70ad5) (w 0x248e0e484f311a5 0x1a0c37980770ad5 0x1d443d885fb114e 0x17ee29483e28ad7)) (q (w 0x8c40fc81f70895 0x2a8c2f146838456 0x2004341827f0532 0x1fec3f4866d0ce2) (w 0x1ffc31e87b10ee2 0x30ec62647718466 0x12b460447718ee2 0x319c52482788ff7)))) (q (q (q (w 0x19c40fd88010ffa 0xd2c3fd866d0632 0x1d4431e87b10ee2 0xd5c2b582330ffe) (w 0x1f1421c804f02ee 0x27b213cc2890f32 0x28f44f6434b92ee 0x152413c477180ea)) (q (w 0x8a411987ff0ee2 0x5dc3cc83570ad6 0x1f141448439009e 0x18f461d835484f3) (w 0x200c3d882d90ea2 0x168c2918be886af 0xb645e18943113a 0x148c1a545499006))) (q (q (w 0x30ec1a8864f0be6 0x200c16c863d14b6 0x1ec41148549100a 0x5dc1ab82330ffe) (w 0x24820bbc7990ea2 0x248c61d873306e6 0x9e44018177114e 0x1ec43e28751009e)) (q (w 0x27b2027c4390512 0x9e6290817789f6 0x13e21c8391009d 0x794293860f0be5) (w 0x1e434442898d8e 0x30243a8407980f6 0xd2e238890680f7 0x18f426d81230981))))))))) (q (q (q (q (q (q (q (q (w 0x101c5cc891886af 0x48c46283568873 0x9942d043578c7a 0x16d45ad454984b6) (w 0x1a1a2b5c5e30bca 0x2aa307c2cd058e 0x15bc2f2464f80d6 0x1b1e1f485588d13)) (q (w 0x14823b8c9b50bc9 0x42c05347fb839a 0x248e3058740918b 0x220e44189051055) (w 0x203249dc3270745 0x20424a1c6390c76 0x136c40949558c6e 0x26f636e88129313))) (q (q (w 0x1eca4e2c3271369 0xa8c4bf4a178dba 0x2a8e2b885e49493 0x2b72260c63b0981) (w 0xeec2424b13887a 0xab41d34b49876e 0x2ec5ed4b5b8646 0x17aa5bfc8ed0eb6)) (q (w 0x211225dc5190976 0x110456e45eb8546 0x2f6e26d8bde977b 0x25522d9c5b30b41) (w 0x18dc41a49558c76 0x236439e4bdf8c72 0x2fa62e285c30e76 0x2d46134826116a1)))) (q (q (q (w 0xfa5fdc5bb101d 0x18e440c43f387e6 0x30ae338881a982f 0x30be2bc82cd0bc9) (w 0x23c64b388f10e15 0x272e4b389cb0e1d 0x11ec60480e30e09 0x30ee11e89a69873)) (q (w 0x27c20bec56d02f9 0x2e142cd49f1801a 0x26562e28994988f 0x21da62ec3cb1705) (w 0xc9c3754877864e 0x136c37a4c618e02 0x319e1bd873e98c7 0x31b639f811b101d))) (q (q (w 0x1ada637c6371005 0x1d7a275c4eb09ce 0x293249dc7491276 0x9dc1aa4c7186f6) (w 0x31ce07482d90632 0x199c1a982730749 0x2d417b42738246 0x26c633389b085ef)) (q (w 0x9ca63acbe30ead 0x9ce324866d06d6 0x31de29d85370c4d 0x31e63fb80e90f65) (w 0x2d32327c2c70c9d 0x9d418b4b4d8332 0x30ce0978c3298f7 0x303263ec0390149))))) (q (q (q (q (w 0x284a606c009001e 0x1c0a54c7f8606 0x14b44844c81800a 0x18f43e74c839086) (w 0x321e0368164990b 0x452644c47702cd 0x25a441b4c8b81aa 0x21de33d887692d3)) (q (w 0x9ca646c2cd1545 0x19405342738cea 0x297e33f8a5e991f 0x1ac11e85b104d9) (w 0x324601c8114847b 0x324e0d281ad0dc5 0x203a64ac6391065 0xe043434c978c76))) (q (q (w 0x2400786d29933 0x3c3624c9b801a 0x2d9264ec00d0012 0x136c4064b6585b2) (w 0xe241338164993f 0x328e4bb83c89943 0x1f62652c6190c69 0x6343974ca79646)) (q (w 0x32ae32187c09953 0x27c2656c3f51469 0x6343964caf84b6 0x1f4432388349963) (w 0x3c50f463f8c7e 0xb145e34cb39426 0x1f4c3238836996b 0x1d64323874a996f)))) (q (q (q (w 0x6340cb86e29973 0x32f61028bb69977 0x287a5eacbd50eb5 0x23243af4cbf9426) (w 0x1f32464c7d30e86 0x65c3764cc18c7a 0x1f3c11988329987 0x331e31c8758998b)) (q (w 0x2c6e65d8b1b0dc9 0x1d72246c48d0f9d 0x18f44554cbb8c86 0x1d2c32487529157) (w 0x18f431b87d09993 0x333631d86f49997 0x1cda667c63b1015 0x65c5254cd18312))) (q (q (w 0x190432487d09497 0x6640c9870e99a7 0x1f1c321881099ab 0x6ac3824cd399a6) (w 0x19243864cd78332 0x19243d54cd98e2a 0x12ec3364cdb8f66 0x2f1c65f44bb81c2)) (q (w 0x243bb4cbf801e 0x1c0a66ec00f001a 0x1c8a66fc193031a 0x67e66f8705033e) (w 0x337e499825f1655 0x3272670c4ed0e85 0x1c12671c2c3059e 0x1b82672c1970352)))))) (q (q (q (q (q (w 0x339667286e50326 0x339e0e282c30769 0x3302674c3851355 0x101c48c4cc18c72) (w 0xe1c1c28cdc99d7 0x33be5558aa899db 0x17a678c49d0af9 0xe1c6734cf38832)) (q (w 0x22cc20d85e299cf 0x33de1678cf5950a 0x2cb267cc3c7096d 0x232441b4b2d870e) (w 0x153e2a785e49193 0xed267dc3d70f3d 0x168a67ec37f038a 0x245e44cff848a))) (q (q (w 0xfa425b4bc9801a 0x7140b344b7891e 0x340e1658aa29a03 0x34160e08b2d0769) (w 0x168a683ca570e7d 0x7041da4d0983be 0x4ec60a4d0b86fe 0x103e20c840e9a1b)) (q (w 0x3da420c26f1081 0xb2467140f781e2 0x29462818a5099c7 0x24da11ec2c70479) (w 0x14dc2b449378c7a 0x21fe320887e8ad3 0x1b3a53ac64714e9 0x140c52546cf8a72)))) (q (q (q (w 0x1a0e0ec86829497 0xf52030c50300c1 0x65442343d5832a 0x19063208b649a1f) (w 0x112a5b2c6790c55 0x19cc5ed444b83b2 0x3446282851897b7 0x1462100c5030401)) (q (w 0x190c1864d138cc6 0x162631c8588861b 0x8f21abc50306ad 0x19ec524423d8706) (w 0x2926163856a8a07 0x344a5f3c63917cd 0x19cc1ab45058a0a 0x27c612f89f086af))) (q (q (w 0xd3a124c25b0491 0x192437a425b84a6 0x29f425a4d138dda 0x2eb61b98bac9a2b) (w 0x1d4c37a818f0e29 0x34660c786e29a2f 0x1cfa518ca310e09 0x300268dc75b030e)) (q (w 0xe141da4d1d870a 0x28c40c38d189a3f 0x1c1c1cf8d149a33 0x34865a487e8873f) (w 0x2efa00ec9b70039 0x26f440f49b784d2 0x20d42e0882e937b 0x349657586c29a47))))) (q (q (q (q (w 0x2c6c37b8cd10ea9 0x1f342e087ca99a3 0x202c2e0880c9a4f 0x346e68d871c9a53) (w 0x1bb2695c1870e6d 0xa1c2164a5194a2 0x277c4ee42878b42 0x114c2674d2d88a6)) (q (w 0x1c7c0c387409a5f 0x34ce1b183529a63 0x28c4391819b0dc9 0x16f43e54a319a32) (w 0x16f440b4d198f9e 0x32ec3a54d359036 0x10f426c886c9977 0x34e632187ce9a6f))) (q (q (w 0x34ee3e486471031 0x34f66028bf10ea5 0x298a69fc2c90769 0x16f44184a638796) (w 0x77c5df4d419076 0x335466b874c9a87 0x6a60d486ee9a8b 0x2a6056815b0151)) (q (w 0x56e3e081ab0e19 0x2e4a325c64b159d 0x6fc61b4acf8262 0x351e03f8436986f) (w 0x4520d4c1a90e1d 0x1d326a4c0cf037e 0x6fc0b14ca99952 0x14742e783a69a97)))) (q (q (q (w 0x1f0432487d89a9b 0x35366a6866c9a9f 0x32a40d281990e45 0x1f7c0cc87569953) (w 0x25164a281149aa3 0x354e45681990d71 0x203a6aac1991a9d 0x29a6abc7cf0c92)) (q (w 0x18f43e94d598076 0x1f7c2e087e09ab7 0x2e5602e8b949abb 0x357e36085c10db5) (w 0x7860f581e10995 0x106c4e04d6183c6 0x358e57184290786 0x1cba448c4771121))) (q (q (w 0x93416d4d6589da 0x1d5c2e0875885b7 0x30c06286069acf 0x6b40d586e09ad3) (w 0x33266aa8cc89ad7 0x1bba369c1a50da5 0x68e649872f0346 0xd5a649c03b07bd)) (q (w 0x136461a4d5586d6 0x1d6428687fe9adb 0x35c61fd89ec9adf 0x25ec48c83db0a61) (w 0x2a226b9c005080e 0x27740144d7587f6 0x202c28587569aef 0x24e423089e49af3))))))) (q (q (q (q (q (q (w 0x142c3ad4461800e 0x15c2174939901e 0x12444748aa89af7 0x126455448e98932) (w 0x1c5428587049afb 0x1d5c5eb875c9aff 0x3606587880297af 0x360e451850d0d71)) (q (w 0x36163fe850d0ead 0x361e400850d0eb5 0x23dc2868b330eb9 0x203428587589667) (w 0x2044285875c9b13 0xf1c20d8b409b17 0x2dcc44e89269b1b 0x229c0148ae113da))) (q (q (w 0x270420f878a924f 0x74a3c5cd63079e 0xfbc3c34d8f82d6 0x36465b984070e4e) (w 0x364e2048a3909a9 0x1bca21bc08b086d 0x361c1538bd50a1a 0x1f14286874a97ab)) (q (w 0x36560e7802e8f8b 0x1c126cbc3fb13b9 0x11f419683271b2a 0x11f628687490052) (w 0x133a6cac3fb1aed 0x1ec2553cd95154e 0x249a6ccc7490a1a 0x249e6c1853306be)))) (q (q (q (w 0x57c2ab8bd5107d 0x30fc1ed8091004a 0x14cc3358665122a 0x57e6b78d870b4e) (w 0x57c6c28b331b01 0x23dc6c189271b0e 0xa4553856713da 0x11f43ae415f91d6)) (q (w 0x11f602787c50a1a 0x148423e899f02bd 0xa42b389ed11ee 0x2d3c3cf415f954e) (w 0x14346c0447d87d2 0x36146c88bd71b0e 0x57c23584b508fa 0x159c4f688f7144e))) (q (q (w 0x57e55385330052 0x2a9c0af889d16f1 0x106c51285e282bf 0x22cc4c08983150a) (w 0x1d2428587b288fb 0x126c3428d7e8a17 0x142c45380290cca 0x1f166c588f50c16)) (q (w 0xff44ee483f82be 0x249e2d789dc91d7 0x125c47588b31382 0x2a9e47588b2933f) (w 0x20fa599cd77114d 0x57c45380290932 0x14cc23e8cfa82bf 0x2e341d9802e907f))))) (q (q (q (q (w 0x133a5bcc1850bc6 0x2f560af84531b2a 0x73c382850d0e25 0xa41968327005e) (w 0x26d43c3450d9b32 0x360a4dac665099e 0x113422c83c91aea 0x14842868b4f136a)) (q (w 0x26d60af8d930052 0x360c0e88c3d0731 0x10bc14a8025146e 0xa425a83e9110a) (w 0x2aaa51bc15f1b26 0xfec5138a3712e2 0x19a433584cf07ea 0x289a4b8c15f0052))) (q (q (w 0x116451b8d831aea 0x361c2d38971089a 0x35bc0af8d93136a 0xa42908bd511ee) (w 0x364444b8d8692e3 0x148428689711b0a 0x14365ea88f70052 0x364c5758a891b05)) (q (w 0x258e4b18884912f 0x225a03dcc3900f5 0xa42868beb1ae2 0x2f5444e88968a1b) (w 0x26fc6bc450d8a1a 0x22cc20d8b78912f 0x358c2438d7c913b 0x124424c889d0a5e)))) (q (q (q (w 0x2276014852113ba 0xf5c3cf83f51585 0xa445384991166 0x24e444b850d1272) (w 0xcb46c4815f113a 0x126447a849b1afe 0x143428588a70052 0x22cc196889682bf)) (q (w 0x126c4758d7f0f3f 0x267c49c88f50a16 0xa4453849902be 0xa44fa815f8a1a) (w 0xcb451380fa8a1b 0x36640af802909e2 0x2d3c6c848978a1a 0x36124b8c3e91406))) (q (q (w 0x25c46c38963137e 0xf246cc8a2700f6 0xa40af84ef09e2 0x27b428688f7112e) (w 0x14360af802909e2 0x1e2c45984191509 0x1434453815f0f17 0x107c45989c0912f)) (q (w 0x1f1247bc9dd0832 0x199431447c58a1a 0x1e7c07d49638abe 0x23d4285849b174e) (w 0x57c44b8939114e 0x229c1fb850d0052 0x27cc55f43f78a1a 0x57a285c9cd1552)))))) (q (q (q (q (q (w 0x2b4a3cfc0290a3e 0x23d40148b3314c6 0x148c2968d790a1a 0x1e7c47b89390a16) (w 0x1f14453815f0052 0xa424b850d07ee 0x229c24c850d114e 0x1cea0afc0290a1a)) (q (w 0x117c37143f788be 0x6ec0d98185123a 0xa40af81bd005e 0x117c48e870088bf) (w 0x6f401781bb030a 0x286222fc02902be 0xbc0d9818518ce 0x26fc014815f037a))) (q (q (w 0x14360d086e08a17 0x1e7e01489271719 0x6143cf850b07ed 0x57c0de802f0366) (w 0xe440af479f8052 0x225e03a888a8f8b 0x10643c589e716a5 0x23c40dd81850cca)) (q (w 0x229e014815f036e 0x229c5428bab09fd 0x229e0af80290366 0x23d60ce81a70dc5) (w 0x27f4215808f03c1 0x23a45548457090e 0x57c01488b30a5e 0x23a6045818283c3)))) (q (q (q (w 0x229c53e8bed03c1 0x1f1401741e18052 0x23c448b41e183c2 0x57c0148185036e) (w 0xbc478889c8f8b 0x126c0af8521037a 0xba44ec02903c2 0x5e44c148a78f8a)) (q (w 0x217c5a9491d82be 0x24742978aa9090e 0x6142488665113a 0x6f401788f10376) (w 0x78424d815f0a42 0x1f143a1489d8052 0x6f401781b3113a 0xa40f0815f0a42))) (q (q (w 0x1f161cb815e83c3 0x2f2c41a89c71021 0x1cea44ec9230c16 0x2cdc1bd8c6712c6) (w 0x2a42334c669113a 0x61439389e708be 0x6f401788f10366 0x142c014815f036e)) (q (w 0xbc478883f07ee 0x6140d981b7037a 0xfde0f0815f0052 0x263c47884d90cd1) (w 0x126c41f878b09f2 0x57c01483f70a42 0x229c3a141e183c2 0x57c01481b3037a))))) (q (q (q (q (w 0xe543e943f783c2 0x279c3a187a915fe 0xfdc2908ba709f2 0xa40f08813106e) (w 0x143438141e182be 0x1c044a587a887ef 0x26ec437445f8e42 0x5e429088f7083e)) (q (w 0x27742168075010e 0x1f14322866b11d6 0x57c1c8802f0052 0x14c420f8c46805f) (w 0x1e7c290402f805e 0x22cc24889dd005e 0xa424d88f111d6 0x279c24d88f108be))) (q (q (w 0xa4475842d010e 0x7840af898f02be 0x7860f48d42805f 0x135424381710855) (w 0x276c290815f099e 0xbe01780291b2e 0x252422fc395009d 0x2b14285c15f005e)) (q (w 0x14840db84b508d6 0x276c017802902be 0x10b2017c0290a16 0x5c60af84d502e2) (w 0x142e0148497005d 0x14364a4815f08be 0xe9a0f0c1e303c1 0x10ba322c9bb11ea)))) (q (q (q (w 0x57c01783e902f2 0x19ae47883a68cd3 0x142c2868971005d 0x217c04386448a17) (w 0x57c33283e9085e 0xa4279850b005e 0x3ee47880fb0a1a 0x12ac07d866911a5)) (q (w 0x57c4c7802f0052 0x3ee28f8028805f 0x57c4a4849908bd 0x5c20afc02f0052) (w 0xa40af80fb1ae2 0x164c21440fb805e 0x142e4ed852082e3 0xa407d850d8952))) (q (q (w 0x1b12014c15f005e 0x1f3a017c1350272 0x38c4cd40fb872a 0x4e647a83f6826b) (w 0x1eb20afc0290cd9 0xcb438d43f79396 0x19bc338883a8c8b 0x6540c586e28ccb)) (q (w 0x19b60148a8c8cd3 0x1d52371cad90e99 0x1e2e67287171816 0x1e7e40c81990fc1) (w 0x1bea3d4c1990fb1 0xa428d47c5835a 0x1ea63d487528a37 0x1cd241fc79f0eb1)))))))) (q (q (q (q (q (q (q (w 0x1d3242fc7530316 0x21be397870f030e 0x29ca44ec1910e05 0x6ac38d48a78052) (w 0xa428c48d38fc2 0x23ae0148a088a33 0x2c6247ac029148d 0x1f1440c48f7887a)) (q (w 0x1c5c0d386f68f8b 0x1ea4403491d9ad6 0x248e20f89c08f53 0x1be2493c07d0db5) (w 0x19d43f149398562 0x2bc43ad49498ce2 0x258e0e482789297 0x206244ec18b1139))) (q (q (w 0x62c3aa48d391a6 0x25c665487db0e6e 0x219a344c2c10d11 0x192433648678052) (w 0x1cd24dac43d131f 0x1f6a4dfc7d9034a 0x1f8a0d4c91d0352 0x674391487b90f6)) (q (w 0x21be437889d0e0a 0x1d2a4a6c94d0eb5 0x126c43749c79632 0x282633a87d893e7) (w 0x271e3e389c70e59 0x28de37c81fb0dd5 0x12fa523c94302bd 0x8a41b044bf8052)))) (q (q (q (w 0x80c2ad4a6386c6 0x7ec3dd420387ba 0x19cc6154a73905a 0x2a460838162951b) (w 0x1dfa562c02917fd 0x684372477f8532 0x6643af4ad98e46 0x6643a44af1903e)) (q (w 0x19a456c4aff8f6a 0x1476014851c8cd3 0x1452261c0290985 0xa424145158052) (w 0x121601484848907 0x1312240c0290901 0xa456a44c58052 0x2b360148acc95ab))) (q (q (w 0x26a24fdc02913f5 0xa432f49a98052 0x8601480208cbf 0x235a56cc029172d) (w 0xa446f48d78052 0x2cce0148b8891bf 0x308a53cc02914f1 0xa42c44b378052)) (q (w 0x29d60148a748b13 0x296a260c0290981 0xa45a44a5b8052 0x2a6e0148a9a9693) (w 0x12ea139c02904e5 0xa450e44bb8052 0x29560148a54943b 0x192a5a9c0291a41))))) (q (q (q (q (w 0xa46a6464b8052 0xa60148aa096f3 0x130a050c0a118a9 0x46c3308a9d07ea) (w 0x126425289ec953b 0x28bc0de875c894b 0x10a433a83cb0fca 0x138c54e4a2f8836)) (q (w 0x6f40e4875d0e82 0x28bc5058ae11022 0x148440184ad0e3e 0x1296252849913da) (w 0x12a425286750fc9 0x28be1c8875c894b 0x7bc2bc833f0ac1 0x2d9c10e88d08ac3))) (q (q (w 0x14bc2b68c550bca 0x14ba468c5b50b5e 0x23445058a9d952e 0x126430185ff13da) (w 0x1d22468c4ad0952 0x1f5a03dcc0900f6 0x126454e4aa18cea 0x38c2404a9d8952)) (q (w 0x2a8433a870f0f5a 0x282c2b685b516ce 0x12b424c89ed153a 0x7722dac8d1087a) (w 0x15542a98d9307b6 0x35c45b945538ada 0x6ec1cc4a9d8932 0xecc50982d105c2)))) (q (q (q (w 0x5ac1ca81d28377 0x98416382e701b2 0xe5c6c740d983e2 0x6ec17f83010582) (w 0x15e41d980d91426 0x10743c384cd0bc6 0x148406384ad0836 0x1ec24040d993da)) (q (w 0xd6c0b9804f0377 0x27b436580d909aa 0x180421e84ad0a42 0x12642da8ad711a2) (w 0x5ce33a870e81b3 0x120a266c0e30905 0x10f424045b58796 0xf2c26687ac91a3))) (q (q (w 0xb2c2ac8aa10e1e 0x154c50f4b67842a 0x2d9c0078a13178e 0x186425684990cea) (w 0x240406c862f0bca 0x154e06c862f13da 0x154c24c878716e5 0x18bc0ba80d90c5e)) (q (w 0xb142b540d981b2 0x2b5c30c8cb28aa7 0x16c42a485e29203 0x129425180d896cf) (w 0x282c5d38b7281b3 0x3644f6841f0952 0x281c28540d98932 0x2e261d583ad094b)))))) (q (q (q (q (q (w 0x147c2f18d8d0791 0xecc285451f876a 0x128c24c84a90a3e 0x147e06c85e91712) (w 0x147c1d883af0949 0x1f2c445882a8763 0x147e2208484894b 0x1d2c22084e311bd)) (q (w 0x1eca5c4c7530e46 0x2fc439a83731242 0x6f40e480d91712 0x2c8c06c4b978762) (w 0xec45cb87c69757 0x38458c8702972f 0x2e245cb84411756 0x3640e781c9037a))) (q (q (w 0x126402740e18762 0x2e5e1c780209713 0x2e225d5c4e31869 0x30b437940e181c2) (w 0x3861c680e09713 0x825eac329062d 0xe5c3ae4bd7852e 0x2fb61ca87d097d7)) (q (w 0x5925ffc3970041 0xe4c0104c0980ca 0x308e1c787e49817 0x1d02615c3910fc9) (w 0x1fc2174c2d922e 0x2b361fa8acc987b 0x2ce23480b302f5 0x288a0bdc4551465)))) (q (q (q (w 0x15a2132ca0b04ca 0xdac3e844698426 0x32a604381828ad3 0x1d040d686ff024a) (w 0x6643ae8185034a 0x20403e86c29967 0xc6c62b80ac99cb 0x29a62bc7d1022a)) (q (w 0x57a62bcc5702aa 0xd462b4d218b7e 0x33940c181270d86 0x6b437f83951966) (w 0x6ac38f81a50e82 0x315e0c281990eba 0x2312659c105014d 0x3bc67286c300ca))) (q (q (w 0x1d0437f8c5701d6 0x6940d6875d0e3e 0x315e0c281990356 0xe140ac89a31355) (w 0x19f469049a3870e 0x30ae62b8c2a99cb 0x29467382c91355 0x41e082810701aa)) (q (w 0x1f941678ce51071 0xe40848d0499cb 0x308c3d38ce5014a 0x14c097813119a6) (w 0x1bfc38f87e500ca 0x308e19b89aa814b 0x339625c838d0295 0x4cc1768c21061d))))) (q (q (q (q (w 0xcdc5aa8ce51022 0x1ac4d182c91356 0x30863a0815500da 0xed4611c33d1845) (w 0x268c053806b1842 0x2943618023003e 0x1bfc38f87e5017a 0xe4056401f8e82)) (q (w 0x308c1da83851356 0xe3417640a580d6 0x11c430f830f017e 0x3541c28b551a02) (w 0x308c05282c91356 0x2963a0806b00da 0xe144d582c918f9 0x2940838163070e))) (q (q (w 0x2a0c24140a58e82 0x204426d853507ea 0x30407684d31006 0x2bc02581610d86) (w 0x1f441c289ab0072 0x8c06e8cfd076a 0x354439404b9846 0x12c04e82c91356)) (q (w 0xe1c5488ce68097 0x7c052804b00d6 0x63438f86ff0e82 0x30ac3ae8193032e) (w 0x7e62b87e5030a 0x58c025c10d015d 0xb0c035838719ce 0xb2401c80ae814b)))) (q (q (q (w 0x29406a89ab020f 0x58c01c8ce890e7 0x2946118873022a 0x57469f89aa90e7) (w 0x26aa4d1cc2301aa 0x45401c80a31a3e 0x29461188731346 0x65c0c686ff0e82)) (q (w 0x1f940c283910eba 0x452052c01f18ae 0x5640aa83b50146 0x268e69087a690e7) (w 0x1ac6738113015d 0x32444d54a918586 0x3086611838502ae 0xec04f8ba70859))) (q (q (w 0x26ac06a811502da 0x21cc61083b50592 0x1bfc3a08a911846 0x1f940c28197031a) (w 0x28bc052801f18ae 0x28ba00fcc570fca 0x1f9400f871f0326 0xb3c629401f98ae)) (q (w 0x25541c789a2814b 0x20e433b852109e6 0x2bcc4f6883d014a 0x21ce00f881d030a) (w 0x21cc37f818f145d 0x34c451748738e3e 0x1a0c13f487390e6 0x1bfc0c48a2e9523))))))) (q (q (q (q (q (q (w 0x13e43a0834b059e 0x20740c287470a42 0x229a439c873003e 0x1e9c2df838d1996) (w 0x21ce4398839071e 0x1f94517c67502bd 0x68444a87409843 0x21cc3f2801f103a)) (q (w 0x1fc6474c238dfe 0xe5c66589a29857 0x1d040c5875d072a 0x19d400f881d14a6) (w 0x268e61188730fca 0x107c2ef89c50f79 0x19d4256883d144e 0x7c40e89a31072))) (q (q (w 0x25524d1c8730fca 0x2ba4e2cbdf1686 0x2072087c165021e 0x6144d1801f0a42) (w 0x1c7c0c88bea9347 0x2fae43987e51346 0x1e9c1528c591071 0x6443ae829917d6)) (q (w 0x69c37f801f103a 0x21cc3f289a30e3e 0x1d742958bec97d7 0x1f944d1871f0322) (w 0x27b441e833310e6 0x1bfc00f881d15e6 0x1c7c0ce8741034e 0x2fac43987e51346)))) (q (q (q (w 0x21ce0f78580803f 0x57a4d1c3f10081 0x144c1e44beb9a46 0x15d42aa89af042e) (w 0x28762df8a1c8a27 0x12ea5f6c3e91405 0x1a3225dc67d0b7e 0x63c387425584aa)) (q (w 0x308e27184c08cfb 0x12fa62bc3cb0909 0xb6455c4c598882 0x98413380ae98fb) (w 0x5d62b6817484c3 0x5cc59180e30f59 0x12645508675095a 0x15cc46e894901b2))) (q (q (w 0x5cc2b38a0882e7 0x3642f4849913da 0x5ce2b988dd1292 0x147a2b9c3f518b1) (w 0x282c535451f81d2 0x1c3a46ec9590792 0x1f3a4a4c7ad17f2 0x94c1a9495985b2)) (q (w 0x23c41fb425384b2 0x13121fbc99b04b3 0x5cc0af44c58246 0x2a862e088189413) (w 0x306a5fcc191158d 0x1af411a4c8f864e 0x211c60543f987f2 0x2b235ec39b02e6))))) (q (q (q (q (w 0x1d42041c083006a 0x21a6434804f072a 0x1f5c648c38d009d 0x13ec643486990d2) (w 0x339627c8520990f 0x1fe2674cb551339 0x5cc4348ad1114a 0xe3402781330fee)) (q (w 0xe0c64c4d01809e 0x34160df8d009933 0x2d5440288cb0ee1 0x5cc01c81bf1316) (w 0x14723b8c04f071a 0x174e31683a70ba6 0x174a325c64b0c55 0x2d5440288cb10d2))) (q (q (w 0x5cc52987f900da 0x2004027838d0fae 0xe40df80af0ee2 0x347e06781648ee3) (w 0x146461584d903ce 0x21a40428771013a 0xe452987f9037e 0x3414027838d02e6)) (q (w 0x29c0368ce88ee3 0x5cc01c81bf10d2 0x1dc4027838d0fae 0xe40df80ad0532) (w 0xe4c02747718ee2 0x33a66ac83c89857 0x228c11d805f0832 0x58c0b480d7019e)))) (q (q (q (w 0x13c3b88c9900d6 0x2b2690c1bf1a02 0x2d5446583a70532 0x5cc0b3842110d2) (w 0x3540b1838d0fae 0x32640df8d010d0e 0x348e690804f0ee2 0x11b418781090191)) (q (w 0x348c01d83c908ee 0x108403288a305be 0x1a1c06a816702c6 0x13c3b88c991a42) (w 0x23aa690c1bf1a02 0x29a33cc8050cf2 0x6fc06a868700d6 0x10845aa867891d7))) (q (q (w 0xd4475816702c6 0x32643fc88691a42 0x294c680804f0ee2 0x5cc28c4679837e) (w 0x59c26c838d11d7 0x8c61980fd019e 0x294c3fc81bf10d2 0x13c3b88c9908be)) (q (w 0xcdc4754c338cf2 0x1ac04d8687022a 0x21a40b3816309b2 0x326452987f9037e) (w 0x30cc33c804f0ee2 0x21403f88a28ee3 0x19e46828771019e 0x1c4a3b8c7130cf3)))))) (q (q (q (w 0x10ec28d48a39176 0x30ce19c8ca48877 0x229a64cc63902bd 0x21a44ce48a78c72) (w 0x32961528bf8933b 0x1c4a451c8691145 0x18dc0af4713958e 0x1ccc19287709a03)) (q (w 0x341656a88028ee3 0x32443eb88a30f61 0x25f439948a38f32 0x5cc43488a30cf2) (w 0x228e3cc8c910fae 0x10b421783fb1621 0x5460a883c89a43 0x1c4e3d888690e25))) (q (w 0x1fdc2798af70e65 0x136421d87f90c76 0xa94451815f0de6 0x1e642df88690fae) (w 0x21dcc9102e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,2619689877639753023495),(14,6494010606654292369548),(15,16241279009),(16,1425454),(20,62128916783121),(21,12953460790),(22,15637995687),(23,8855279415932480438384),(34,737845512785097024938428432422),(37,55919313131750608111542412),(39,14362820694),(48,576514084724531229),(57,1121528813870399654),(60,122406174417886809864421391),(61,117658348617751),(65,6494042131851751071879),(76,1085473625149415478),(80,9187568552323835166900),(82,1085491218207735953),(84,6973661979718022447240),(89,16617236399593237087901235419493253126),(91,8117414157133615882380),(93,1094503917570736158),(101,3813548622129587178051689378979866),(104,909366),(105,8117409665079062012051),(108,1121528813466951794),(109,121508719665298),(112,9187564039925564448897),(114,117570471193471488694116358),(123,968361341193633816),(125,131952066560058),(131,7121204408760111603852),(135,544746815925295618040519598220),(143,1094503917571178700),(154,4243142982560129671193),(156,702645114417717281),(158,1040455773166354566),(162,981886983952629915),(163,810742502202212376),(168,1058472920723652812),(173,7084387477404552478753),(175,8590934126),(184,130307900334278),(185,1572993),(186,1121528814138876129),(187,136904298963101),(189,1040451924875460755),(190,9187573055923731357870),(192,1089992620221554834),(207,711654513232846881),(209,864776900026572833),(212,1008911879848984609),(220,1035951066040360999),(221,963857191877140562),(238,91819019944070),(239,94018043199622),(240,1080993112984207494),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(249,194621209362531),(254,10847144907794660253702),(255,9187573052624927580329),(256,517967289569173526),(257,1040455773166362759),(258,95668787273862),(259,128108541042822),(260,120410617782426),(278,15772377230),(282,10994736874783114616842),(283,15052993577442286829634),(286,8892389092256384262289),(287,35738154893344),(288,102265185591326),(291,837765199746654346),(292,1053939631262097546),(293,1053944578930204810),(297,549499081882705946),(298,123616354679158742884614178),(300,136352327991353),(301,4501496479333822644269),(304,851275448067432584),(306,136905372786861),(313,3357600187829664874527),(316,136904298463389),(323,1062978718233141423),(324,549916578125628597215060713394414268252194),(341,123616834470152191827386402),(365,2312442299146564760276648040136722),(366,2312442300355490579888528234397714),(371,102266662445202),(372,133053390684339),(373,133052988022930),(374,133053390676114),(379,37178785865093753489162280),(388,891808394335355014),(390,66499000662499239999717418),(393,34760712756848120325087279),(400,123617129618052973334986786),(410,1022377595465416742),(417,1121530463943221474),(419,136351858401432),(421,16175046832),(427,8965554519018503102495),(430,132506923409584),(431,15503999111),(442,15089887047995372142626),(463,74962034905763282190336152),(472,9187564039927309541505),(480,133055538421906),(486,1468229558448218118),(490,4722659249833927499793),(497,891353100192628361903986769958),(502,109412682498185),(505,1049431081818857606),(507,74960485050441682538389526),(508,32039338462682140754927626),(514,981890278393118752),(518,8966203117640938758375),(519,128657693171867),(537,8523413684425008275478),(538,32439284441130),(539,15771885707),(540,1058470171944370350),(541,995413177070919766),(545,12470404365078758055954),(546,12470512453668838203410),(547,98416425255046),(549,2028404386284037923462673126735878),(551,5903674262249538740366),(559,14362599510),(560,1089990971020722311),(564,297137347494716231541116469282),(567,133605831123122),(570,8117526762517664342156),(574,8892384612849569972439),(575,4243021385370123362333),(576,5839142934),(577,5839044630),(578,47834259308566),(582,8855274904080005603375),(594,70730646787455322119593998),(599,517946396431867933),(601,123159665287320),(603,74961665925842512922214550),(605,279803768687320857308079317017),(607,549489738181656650),(608,73448811158990298909474842),(609,549489738181591066),(610,4501415426636164587551),(613,1117026313418735794),(614,47833453879321),(622,869293696008462390),(629,123314123386407213708361757),(636,123709890822301),(638,4543799557155107736773363735101585),(640,1008927826727501980),(641,4464404830053214715921),(642,499952891126800416),(643,56826044448500371395133588),(644,517964540790104138),(645,123709756604576),(646,136904298946720),(648,8265127720761850642528),(649,1121523315976536233),(650,70375254491216),(651,508942495779250208),(652,70375254491168),(653,576514084792041504),(654,70375254392864),(655,4243161012352741466143),(659,194620672491619),(660,194621209395299),(661,35738087784496),(663,15705358563),(664,16242229475),(665,16242262243),(666,414381198463688735),(672,1085495068377907400),(674,517963990765395993),(676,129206173704365),(679,1085494517145403559),(681,1121528812595060909),(688,1121529364297031849),(690,299615645683329272013247643682),(691,1089994819580379341),(692,1089973372055986237),(693,1121528812594921645),(697,7489927596308710514775),(701,1085494518957547689),(708,38689574245281104958677018),(710,1094498968359354514),(712,36876296263881447094837295),(714,8892389116999019921579),(724,129204025663563),(726,13429734148749316948012),(729,1058458625931321514),(730,13355376662),(739,14610325770566240092206),(741,1044962120431968425),(745,38690090848694059871436832),(746,1022377595532795942),(749,5903674262249538699403),(757,4058576456033222516753),(758,1044962122310992040),(765,59822440080460974918917804697818824742),(770,9003105606938620502163),(774,1094498968963571890),(775,8892294512816187121750),(777,1121529913046376658),(778,13724918087124272185396),(782,136904298438801),(784,111611974123661),(799,133056611958907),(800,4243192539750297198647),(802,8633760840166997958711),(805,38690164671699151728607264),(807,8892109854235006476430),(809,129758144315435),(811,7121294485151041167390),(815,70376462598235),(818,16644964481),(820,711654512695713825),(821,9150269678076404564000),(822,4501419935184131153951),(828,963856642188910678),(830,7084234306634415071249),(833,247607957310063223079140941863),(834,576527280541982745),(835,963869287847886934),(836,1085494517279613073),(837,14315123789751604543522),(838,15089887040847405711394),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,3187043),(844,3187015),(845,120960977158283),(846,3186983),(848,14905428604010761609222),(849,11031603344631304355874),(850,2150183021712667094620374800023562),(851,3350827),(853,508942495175229478),(854,14315123807345938333762),(855,80273610948675),(856,136355885252797),(857,3318099),(858,14942313105852063088706),(859,15052993570294320398402),(860,711649014735487006),(861,1094495119531794579),(862,842208868204544017),(863,3187027),(864,1035908187906162790),(865,1089951383434608754),(866,1080944184179867760),(867,127558852616358),(869,1085496717980950733),(871,277331515939561726010775109666),(873,47153494035810483368894497),(874,1116972981198831736),(877,1053922586415644778),(878,6510305312),(879,47833453879327),(881,58034268949511095273652254),(883,4243165518152532975642),(884,123709756276893),(899,136353804820632),(905,7895891081065564479536),(915,9150670556728431042760),(930,517963990765395997),(931,15101141145),(944,103916332540050),(946,80273610948662),(947,837749804301860922),(949,38690127755700705572651051),(951,102266595287186),(952,64682881292509342524170268),(953,8966135553749580988562),(955,981864992377716826),(956,986406529988247702),(957,508942495980445713),(959,797203658860584992),(961,8892199937224012447774),(963,132506856521931),(965,1008893188151312417),(967,544998783340437529),(969,127008022683795),(970,1058472916629209118),(973,127008760782983),(974,4243246591743059877926),(975,8634085138372831223839),(976,13624107062),(977,53332421386272),(978,1062978718233125003),(980,8265123235304366096417),(994,8634085111984552419361),(1021,123709823328401),(1055,8634085138376321482785),(1056,1080969473349263407),(1057,131956831797359),(1058,4058499894839557218321),(1059,4722659247634904252433),(1060,4058747620858488348719),(1061,9150621011627119288416),(1062,4722659249284238778385),(1063,6420237140058287759494),(1064,13557424273),(1065,4722875425365424341009),(1066,132506856267918),(1067,8264979067335235330075),(1068,1094503917638443206),(1069,14430077081),(1070,716158662817660982),(1071,8043492070646436339745),(1072,576514083986341919),(1073,508942495779258400),(1074,8486484160886587252763),(1075,70376126898235),(1076,14362001441),(1077,544971292731129894),(1078,129207382008018),(1079,864778000343957537),(1080,116561857282187),(1081,1117024664621220021),(1082,4058747597217511890986),(1083,4464621008333423632416),(1084,8855419025868775497821),(1085,8855301932278463569979),(1086,1085497268072095913),(1087,4280162589091381600311),(1088,128657491705979),(1089,131957100691567),(1090,15503794342),(1091,123708816752797),(1092,91812912316438),(1093,481917598943272974),(1094,1008911880251637793),(1095,1094477525801844870),(1096,136355885326521),(1097,16174678125),(1098,123709890470041),(1099,644073574545883183),(1100,102266997989522),(1101,576496490391207968),(1102,702645109115854879),(1103,12952387614),(1104,136905372336297),(1105,963865987500613718),(1106,123705796829337),(1107,7584202859),(1108,549505682711003218),(1109,14631256187),(1110,864771402066083904),(1111,1008886590141939808),(1112,123708682862752),(1113,15503909066),(1114,436896997308817433),(1115,15503450247),(1116,127558852731046),(1117,4169256924873861890073),(1118,1049399193229869094),(1119,463901001544753174),(1120,968360241816281229),(1121,517946946456272922),(1122,5903647237352904048780),(1123,517946396431925270),(1124,74962034730089907481411631),(1125,1117010368217661497),(1126,1117015865775882297),(1127,576524531696107580),(1128,14160683030),(1129,8634085138375918829601),(1130,864778549428609088),(1131,6510092317),(1132,1094504467595583658),(1133,74959267578856266007511130),(1134,9187564045975697408212),(1135,414381199000559645),(1136,9187528005075795230806),(1137,16644833409),(1138,131951596937240),(1139,1013426477814300832),(1140,720663361889681547),(1141,105559626580000),(1142,1080992564033478686),(1143,14698004619),(1144,136349642924089),(1145,1053928081825734717),(1146,8590835803),(1147,116004583890973),(1148,71032730726999372837544074),(1149,1049465171377447046),(1150,1040455772025503878),(1151,1058470171004756141),(1152,616567590146571189319584022696),(1153,16174620839),(1154,131957099716711),(1155,132505983942832),(1156,131957100232815),(1157,1053965465556877359),(1158,1053965469784858720),(1159,123159933321309),(1160,129206173802669),(1161,8121114680),(1162,15503310983),(1163,35737886261277),(1164,8670987639222433071242),(1165,481917598876016666),(1166,1008889889078911009),(1167,33249260316405307319509009),(1168,517946946456313882),(1169,9150670554528803823816),(1170,132502963200105),(1171,70728027169676516144496746),(1172,136352328261805),(1173,7084382987553988771984),(1174,1035947767102824487),(1175,126458200121478),(1176,4501528034770401321015),(1177,1094503917571096746),(1178,120410282180750),(1179,576520132105822237),(1180,8486150854381987700785),(1181,74959230563730791508213790),(1182,1049409090042626104),(1183,837748149664858128),(1184,1116979576859156510),(1185,15705260155),(1186,455612715245090992391564951686),(1187,9150639008432972570679),(1188,7084234334675854352448),(1189,1080992564033462302),(1190,72541378829940784726523933),(1191,10134601863),(1192,4501298320399858393117),(1193,549505682710872114),(1194,16242131067),(1195,544983387358937113),(1196,8855274888140710928435),(1197,292764214899187734),(1198,770182610516664346),(1199,75264524642039038728437792),(1200,98410049232918),(1201,136904298733725),(1202,797207507151290400),(1203,1116976274834137143),(1204,9150639005139001606187),(1205,1121528814071767261),(1206,463901551636111382),(1207,8080448617439472869519),(1208,1008911880251736097),(1209,4501523500381562552346),(1210,1053941280395296874),(1211,129207784546474),(1212,129207784136843),(1213,129207314727054),(1214,4722875425364820361245),(1215,4722911454162376327200),(1216,127008761372838),(1217,15503909006),(1218,4722659249284775673885),(1219,508942495175147549),(1220,1117012562409168989),(1221,7563957791726800871560),(1222,7084261359569871495198),(1223,414381199000559647),(1224,4501523521823851372599),(1225,986406529451647123),(1226,463901001410535438),(1227,252231819058208793),(1228,544965794837291033),(1229,517946396499173398),(1230,74961296887332059491082288),(1231,1117025214511456471),(1232,80274080784414),(1233,92369178402950),(1234,8855274911783164182555),(1235,1085496717980573866),(1236,8121114734),(1237,1089970077414260850),(1238,837768498281513018),(1239,136904701657289),(1240,4280162600086766542898),(1241,129207314825370),(1242,950310105017442335),(1243,8855504637700055998634),(1244,810742502202261534),(1245,1080959577744744497),(1246,1117015867520909344),(1247,8043645193034236903457),(1248,1117025214578606280),(1249,16443342985),(1250,1089994819244761211),(1251,8043618172539943665722),(1252,1094503917571063974),(1253,1116998270905163831),(1254,133605831188693),(1255,4464575984431777832985),(1256,1094495120404332698),(1257,12483256374),(1258,1094503917638443174),(1259,13557260427),(1260,118211728736455),(1261,123709890977992),(1262,15101255884),(1263,1058469622188753101),(1264,864776894657568827),(1265,14832730312),(1266,118211594076295),(1267,13557424287),(1268,14430060745),(1269,995415378779332754),(1270,16711950540),(1271,123709823377565),(1272,130304208887976),(1273,8302003212652903628833),(1274,123709890978007),(1275,47834258989081),(1276,136355080093864),(1277,62128916791313),(1278,891800697821118603),(1279,14429569159),(1280,1094498968963555482),(1281,15772377286),(1282,118211594494102),(1283,136905372541104),(1284,12885901422),(1285,136905372827879),(1286,133056142303399),(1287,35738087735322),(1288,123709823656081),(1289,98968060395688),(1290,1099011915513651410),(1291,119853277429792),(1292,544971293066723360),(1293,130307833176236),(1294,67077793128495),(1295,8966135553199758000274),(1296,62129588420682),(1297,136905372786864),(1298,11879637135),(1299,15101165721),(1300,106108710928407),(1301,1085434035012108313),(1302,132506856521949),(1303,8188182593),(1304,711654513233231905),(1305,127008023134358),(1306,53332421459994),(1307,1035907082286850064),(1308,1269899),(1309,14832738446),(1310,15772262542),(1311,13288857745),(1312,127008761045127),(1313,1013429776415981724),(1314,1094495670428213395),(1315,128657491230830),(1316,1121528812594897041),(1317,53332421107729),(1318,66528171753532),(1319,8892199941622528737425),(1320,56220363783333575288897568),(1321,123705595469969),(1322,70375253999645),(1323,32438948716573),(1324,1121528813870309581),(1325,8590835771),(1326,55616491349509745386070151),(1327,508942496047685664),(1328,127007150432391),(1329,842270997188419627),(1330,1022377595532795974),(1331,13490184327),(1332,549489736436588576),(1333,129208053055693),(1334,127006881923171),(1335,132506923630797),(1336,117269494144196338226946082),(1337,1080990361922691111),(1338,70375925309487),(1339,549474892626935850),(1340,70376127029307),(1341,544998782937866269),(1342,15101239456),(1343,50031738896413),(1344,129206375014545),(1345,1654855),(1346,1053969321029198028),(1347,4501415417289309044767),(1348,1654919),(1349,118211594502279),(1350,16107962497),(1351,119861130453138),(1352,18278913346428877290350811951474761742),(1353,4243016880121228550169),(1354,292766414526480401),(1355,1058472370632294600),(1356,72845935015996678770720913),(1357,67077592064065),(1358,136904634540251),(1359,98967590600758),(1360,1053965465556934752),(1361,132506654736553),(1362,544971292999606304),(1363,129208120254679),(1364,1117026313418997970),(1365,16309305557),(1366,4501415414540529909791),(1367,66528239034471),(1368,8375371309099063795754),(1369,1121528814071611596),(1370,136354475983053),(1371,73753441168080973772538068),(1372,391843957598208031),(1373,133606435250389),(1374,986403780672577675),(1375,1080993118353596618),(1376,1058469622188777682),(1377,124802153930826),(1378,67078330368097),(1379,4722659247085215547417),(1380,136355885326525),(1381,544999333096251417),(1382,111606604980306),(1383,986399382491603083),(1384,70375254482976),(1385,123708817064096),(1386,7718420545),(1387,9003105606939157643476),(1388,7382507579),(1389,869298643206905910),(1390,47834259185695),(1391,80274080784438),(1392,126458535788749),(1393,128657491853510),(1394,14942313113000029519938),(1395,132506856521932),(1396,8966198612941531087050),(1397,120960977551507),(1398,6420178591613864501382),(1399,1085497268340605103),(1400,9150593953745940783137),(1401,123708816728209),(1402,73450582456301171074187318),(1404,1121529913046163637),(1405,716156463526002742),(1406,544755278406032920444406988938),(1407,1008893182312103969),(1408,132506923581645),(1409,8892393563413170028576),(1410,8929305124793776562390),(1411,123709823377553),(1412,869296444452053046),(1413,1085496717980590253),(1414,2271889873848535090615370251567138),(1415,66528171925607),(1416,127007821758663),(1417,116004315652127),(1418,544971292999614496),(1419,35738087718944),(1420,50033282244637),(1421,711654512695975969),(1422,118211594018951),(1423,1022384193340588082),(1424,990912328102027403),(1425,63228026216470),(1426,106994436563929452900040754),(1427,132506721984657),(1428,9150679564477508780242),(1429,1094504467595583690),(1430,869298643206905995),(1431,4501523517975896342554),(1432,123709823656093),(1433,66526963695648),(1434,1058466873409495179),(1435,2596450504773063709304277755445270),(1436,127008761258150),(1437,9150296692530564882462),(1438,127008291610829),(1439,63475173277808086433841299),(1440,8929215044004330766538),(1441,8929282601297611768013),(1442,14698463371),(1443,8302030238648714092574),(1444,5839020054),(1445,14429593735),(1446,436884901741330463),(1447,132506856513737),(1448,1121528813870096557),(1449,14361845782),(1450,16711778457),(1451,121510733349021),(1452,1121528813870399662),(1453,4722659247084745785361),(1454,16711868620),(1455,7490215850328657715346),(1456,102814940921886),(1457,7084346957107501006992),(1458,66528238903352),(1459,132506923385005),(1460,75264524642039038728429600),(1461,436899196600541215),(1462,130306826453197),(1463,1085496717511073962),(1464,990912328639144093),(1465,15436792010),(1466,1121530463943221479),(1467,15772377301),(1468,38690127742182207290540064),(1469,981871586695684126),(1470,11745288327),(1471,1094506661450473502),(1472,127558852821207),(1473,63228026216518),(1474,129206845006024),(1475,1121525515268309145),(1476,7895918111459421577231),(1477,1085496716437094571),(1478,8892393559564879331360),(1479,576514084792131616),(1480,15503802569),(1481,986399382491603098),(1482,1400971),(1483,1581102),(1484,129207784521867),(1485,15772434571),(1486,129208120205527),(1487,576527280475308124),(1488,95668787273871),(1489,129207314538641),(1490,127008761372846),(1491,14832722120),(1492,15772262598),(1493,914280756094951453),(1494,544998782937817117),(1495,120406858768467),(1496,544998783004925981),(1497,5239424806121670066202),(1498,7084252339176946802713),(1499,9150666051479267508390),(1500,7121168378859754864656),(1501,8707921672960638042284),(1502,517963990765592607),(1503,1080993118353195178),(1504,1116991675178483832),(1505,1089988765688963158),(1506,123709890945181),(1507,124806650757288),(1508,98967590600871),(1509,1090003059340124272),(1510,1117012564825276509),(1511,136347294523446),(1512,990912328102273181),(1513,995413729243398294),(1514,247720522044088342),(1515,792727004046802990),(1516,9150296692529155244062),(1517,63778184716348),(1518,1058472370967855304),(1519,16242262139),(1520,1094501713648107550),(1521,1040418382992457758),(1522,127004197216286),(1523,544998784414605372),(1524,73450951170489219281182748),(1525,8929278100440655806578),(1526,15772377289),(1527,128658296397871),(1528,981870484633411611),(1529,9187564043226314031272),(1530,4058499894839288782865),(1531,1085497268139204793),(1532,4722659247085215539225),(1533,1080983764786307162),(1534,963853886832238615),(1535,1302574),(1536,1008905284121591904),(1537,544755279439118145865691332752),(1538,711654509138894875),(1539,7896044219949998620695),(1540,66496823744058005491163275),(1541,1531950),(1542,810742502202146832),(1543,1035926881885814886),(1544,1117019159478525991),(1545,508942495980576800),(1546,1094495120403939478),(1547,128657893843040),(1548,1094502817254269082),(1549,391843957598109727),(1550,4722659249834464370713),(1551,7564011834922329391252),(1552,1089976671128141934),(1553,73448811158989747073032218),(1554,4501528033671762116657),(1555,102266662445195),(1556,8486213926217247629345),(1557,14362730582),(1558,8928926755893818097696),(1559,136905372278929),(1560,4722920492151245086776),(1561,1121529913448865973),(1562,914281307998478367),(1563,56825306493165181198278795),(1564,711652309847171095),(1565,1085496717980688557),(1566,13288743051),(1567,15503335559),(1568,129207382007955),(1569,132506923409578),(1570,8560329705971848167591),(1571,1062978719844040904),(1572,15772377223),(1573,14698029195),(1574,32989308665882),(1575,97311141617696),(1576,1085497256930926624),(1577,132506252083360),(1578,1121530463808970936),(1579,109407246106646),(1580,4501523518525920698442),(1581,1117025762857713750),(1582,109409125228631),(1583,35738087784480),(1584,1116971876787626000),(1585,981863890114289680),(1586,16645005492),(1587,1080949679992610877),(1588,9187518997880835539030),(1589,1085494519024451726),(1590,8855419025868774957083),(1591,133055269265494),(1592,544998783004975133),(1593,2474738731405440922702194254536730),(1594,711631420401696798),(1595,8590925925),(1596,981902372550991895),(1597,4095429416182511689750),(1598,4243142982560129671199),(1599,134702188298408),(1600,981886983952621703),(1601,1094506666081501295),(1602,131953878589552),(1603,68009641239055374371422353),(1604,74054565611136138632970388),(1605,55617266144289887205113992),(1606,132506654679185),(1607,4464503914743111925791),(1608,14362878038),(1609,69521130730605173451858054),(1610,131957099815024),(1611,131956026073200),(1612,8590835819),(1613,810742502202245148),(1614,1080962878159519856),(1615,1053962166686457949),(1616,4462605538907061055616509398958228),(1617,1058470171474722986),(1618,38689795484593007452479513),(1619,8043645170493577232406),(1620,720663361889681553),(1621,864793391291850816),(1622,111606940524570),(1623,98967926169768),(1624,6862891410292029530143),(1625,48362678168397189192204428),(1626,8892353066758370107560),(1627,1117021362931589240),(1628,1053944577990287390),(1629,1089973375009251358),(1630,74962256293718159831400582),(1631,8966099522201434030248),(1632,15704998011),(1633,6862837367096501084191),(1634,8855491099955487432747),(1635,128653464657950),(1636,65893541556477994853998625),(1637,16241868923),(1638,119856432111632),(1639,126458467934310),(1640,1008893188419747873),(1641,133055538217083),(1642,864774697848676383),(1643,711652310518341665),(1644,981886983549706264),(1645,119859250683958),(1646,981883686357368922),(1647,1094503917571096749),(1648,1116978477548707933),(1649,869293696008462448),(1650,123708481208477),(1651,869295894763380881),(1652,64080595431817482507239564),(1653,8670987648568281907338),(1654,8043649714780571410522),(1655,136355751149778),(1656,9187559540726467059880),(1657,66800715464475091397607563),(1658,8892384612849033076912),(1659,72846414748459278966202513),(1660,1117015866649149592),(1661,1117024664487215319),(1662,7121285486749087408273),(1663,1058470170803527819),(1664,8590876782),(1665,132506654875817),(1666,1089988764950511681),(1667,8855139778499065561119),(1668,8670987639219748421766),(1669,7121285486749087408281),(1670,8966104026349407748235),(1671,4722659247634904244241),(1672,576514084792098848),(1673,981886983012835344),(1674,9150598488137263218840),(1675,8043492068451037167649),(1676,1080990366889271354),(1677,8855148809893817745441),(1678,67706967192906584519057504),(1679,66496823744058005826723980),(1680,127008291586190),(1682,73148129640476875603099762),(1683,1053968769125048378),(1684,1053968771272532058),(1685,8264843959342521901081),(1686,1094503917168582871),(1687,1094495670428688586),(1689,851247403742085146),(1690,1080990369439408224),(1691,129207313866835),(1692,1080966173405634672),(1693,1053965470590263392),(1694,981871590654828571),(1696,1117024664419237999),(1698,864778000075071521),(1699,15771771019),(1700,55616380669045303061651592),(1701,56825306493165181198278796),(1703,981890284366291008),(1704,8486367051903113371681),(1705,58034269170230913495998497),(1706,8965554519018838646815),(1707,1080983769819603056),(1709,136351925100664),(1710,1053968769527701568),(1711,8634112134683976319087),(1712,1117026308049682566),(1714,864776896872423488),(1715,1053968767246000158),(1716,133605830647955),(1718,995407124186488863),(1721,73148683042790293212610695),(1725,13624721547),(1734,8929291605748087439565),(1739,123709756727499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14823fbc86912f9 0x1fde3fb87330386 0x1c4a4bec5031009 0x1e643eb82a50fee) (w 0x10ee21d8c9102e6 0x1bcc21d80290ff1 0x10ee22f87511146 0x57a22fc5bb02bd)) (q (w 0x16ec45347138b7a 0x13c1c9843a8fef 0x8461088b0c8877 0x1fe631288cb0c51) (w 0x21a43eb88cb122d 0x70c45248a38c4a 0x28661938a18914f 0x19e633c85030de5))) (q (q (w 0x16c4343877f1545 0x14c443483271606 0x32443eb81730a66 0x1dfe3d8843b1002) (w 0x288a35ec6bd0de5 0x28418d86bd0c1e 0x2004434877f100a 0x1f5c298804f0876)) (q (w 0x10ec63440a19922 0x7c40f782d10a62 0x25f46488c2b0142 0x1e643d888690de6) (w 0x28664887d71856 0x1dc235ecc9118b5 0x21a41d283a706f6 0x1f5c0b986f38f62)))) (q (q (q (w 0x1792050c0a11922 0x15b405087718532 0x10ec40085310d7a 0x1af65e187f88143) (w 0x1f5a3bfcc6f02bd 0x1fe6027838d1a0a 0x2fca4bec99d0fad 0x2c04648897d0a26)) (q (w 0x17142e187fd0ffe 0x20042f282990ff2 0x28461587990876 0x20142ae86bc8143) (w 0x10ec40080a10ada 0x170c0af40a19922 0x1ff42e2877e8a27 0x28661587990142))) (q (q (w 0x28435ec38d02e5 0x31422e40a1809e 0x130a264c46d0992 0x1cca3bfc65d0b0a) (w 0x1ec443488a30cf2 0x13c1c987990fae 0x30c463d815e8cf3 0x19e403d83a30cd6)) (q (w 0x21a41ca83930f32 0x157402786bd0f62 0x324446587d7100a 0x19e62e2815e8cd7) (w 0x1a1a3fcc5d50685 0x1fe430c86170ad6 0x20042bc855d0142 0x23843d881fb0b8a))))) (q (q (q (q (w 0x1ffa2b5c43b0cd6 0x17142b585799932 0x19ac470804f0d7a 0x15ae0278c0b0876) (w 0x1fe62e285d515f1 0x20160fd85c50ba9 0x32bc40289a70af1 0x17140fd87f90d0e)) (q (w 0x1ec447083930f32 0x157402786bd0142 0x10ec400856b0442 0x15e62e288748ad7) (w 0x32622b5c56b0cd5 0x1af461587990b86 0x17b2335c7ff009e 0x15ac05087fd0a5a))) (q (q (w 0xb42343c66b1856 0x1af40f781f10de6 0x1f5c6158299009e 0x2e2413f46f39922) (w 0xa642e281fb072a 0x1552307c8010c1e 0x1ff4343852d042a 0x286335856b0142)) (q (w 0x13c21d86f30c1d 0x30ac3cc87b10142 0x10ec2f288008143 0x1d7a21dc0a10ad6) (w 0x1064214456b8cde 0xd4c2d286528c1f 0x57a329c373126e 0x19cc52a466b8cde)))) (q (q (q (w 0xdac31e865c8d0f 0x10bc1f48ba68de7 0xe440b94799885a 0x1fe644588328f63) (w 0x133e2678b5f09a5 0x1f623fec18b1309 0x2243cc480590be 0x138c39e485f8a42)) (q (w 0x1f4c19387c090eb 0x228e25588b09117 0x1fec465c4ab13b5 0x20ec53d883891c3) (w 0x16fc3f1873f101e 0x311c2a58a0914de 0x29ac5958ba912aa 0x12ac52988e11146))) (q (q (w 0x107c256849b14fa 0x217c01087fb144e 0x1cf453d883492fb 0x144c40687e1106e) (w 0x28224c2c94302e6 0x23dc303499d9286 0x1b6c007854b05c6 0xb1c516880d0eb2)) (q (w 0x170c5f78429191a 0x26144ce8be91212 0x2384451897d0492 0x289c20f84ad14a6) (w 0x8403f80850ff6 0x228c216885f010e 0xb1e1c688aa8493 0x16fc06886df0eb5)))))) (q (q (q (q (q (w 0x10a41e582c702be 0x284010842d010e 0xb3c24d84ad0cca 0x217c45188e10492) (w 0x203c09187ce8143 0xb1e66a87da8493 0x26523b5c76b069d 0x19c4389485f80ea)) (q (w 0x334c116863e8e27 0x5cc1c9808902be 0x20ba31fc5bd071e 0x18fe044863f1306) (w 0x2e5412f85970495 0xf5c103824b852e 0x10b421785e50bc6 0x18fc41c82c11696))) (q (q (w 0x2372103c0890726 0x7c44d463f8b5e 0xc9c0b983950fa2 0x23761c887e50f7a) (w 0x1bcc32c84670c29 0x1a5436b889306d6 0xa6c14f889b063a 0x1e244138b170532)) (q (w 0x1ef41cb8021003e 0xe443f281730fa2 0x119e1ca8ccb11ba 0x7c2338c131071) (w 0xe5c01083950fa2 0x200a233c3910fca 0x15a41d246959306 0x15a61cd8173003e)))) (q (q (q (w 0x10ba36bc01f162d 0x200c07487898b6a 0x1bfc3de82070112 0x15a415282b10f4e) (w 0x92a103c4670eba 0x178c216842f005a 0xb616080890bca 0x92e1cd81730a25)) (q (w 0x119c3ae801f04e5 0x20e401680210fa2 0x313c2f24569840e 0x280c298854b104f) (w 0xb43e8801f19d6 0x92c41a48939896 0x842b488111126 0x15a61038839005a))) (q (q (w 0x20f2125c24b0041 0x224e193871f16aa 0x20f234ac0e90d29 0x20f246ec3271446) (w 0x15542ae856d0c5a 0x237418b81f511ef 0x5cc233875d0d2a 0x1b5c14c8beb0736)) (q (w 0x14cc41c839b02e6 0x14cc47b8bea8d2b 0x2faa47bc39b02e6 0x23dc1cd817311ba) (w 0x1a5414682950f7a 0x1f4441a824b0f7a 0x168a125c2071072 0xa5a34ac40b0486))))) (q (q (q (q (w 0x152c36b82990b2a 0x1ef214bc5310aa2 0x1d7421783cb0dbe 0xc9444d455188ce) (w 0xf3c1e484950e3e 0xa5c58085511006 0xe6c0b987bd085e 0x1f4412582071072)) (q (w 0x2a540104297803e 0x1bfc00f82970aa3 0x154214bc7d10ad2 0x224a2a8c7d1003e) (w 0x310c1b5889b183a 0xa5c2a882930f7a 0x7c2b486ff0496 0x5cc3e884670eba))) (q (q (w 0x81e10388390736 0x20f2125c0e90909 0x19c4337883901b2 0x1e645128884852f) (w 0x724290834b09f2 0xeac06589aa8aa3 0x13641d782cb058a 0x46400f85210696)) (q (w 0x2cda065c4670eba 0x1c7c41e80df065a 0x32c1d981cf1446 0x15443a083730232) (w 0x16fc2e28839105e 0x1ef4233875d02be 0x81c3f2838f0042 0x2e4a065c2970fa2)))) (q (q (q (w 0x20bc20382979722 0x57c2e185c5106a 0x48c08c88110e82 0xece233875d022e) (w 0x22cc1e586df1005 0x1ef4233875d0852 0x17144178cad0aa3 0x8433983b302be)) (q (w 0x101c2a843b3871e 0x20d441783b31022 0x19cc0af85c30b8a 0xe3c01080cb103a) (w 0x32e3e882070fca 0x32e065863d0fa1 0x256a103c01f074d 0x101c5cc43b381be))) (q (q (w 0x15a61c680ca8aa3 0x216a233c4670eb9 0xc944cb45958786 0x4541f889e28daf) (w 0x1d06095816287e3 0x135a3e8c1cb015d 0x284a280c4d50a02 0x64c38c48938572)) (q (w 0xb1a44dc757102e 0x351438b87550322 0x14645d7848091bb 0x256e4aa815e91ef) (w 0xf524becca70fad 0x1f7c39d86f906f6 0x319c1d2498582e6 0x2dec3aa499d8fc6))))))) (q (q (q (q (q (q (w 0x26ae2df881a934f 0x1f1a4f1c63d0f95 0x201a528c7cf14a2 0xf942344a7b8c92) (w 0x74453e88e687cb 0x2a563378bc088d3 0xd4433685ef17b5 0x10ba336c4db0246)) (q (w 0x5043614af78112 0xf5437d4141827e 0x25fe4bf88368d87 0x1f8257cc38d0fc1) (w 0xc22581c7c10c8e 0xcf41da4b0d987a 0x6243774b5f8592 0x2dee334872f0e9a))) (q (q (w 0x1b6a5c4c38d1981 0x18e43cf4b998c72 0x38607081728f3f 0x5ca0e5c1cb16bd) (w 0x71c64343b18762 0x2ebe20f8d8c96bf 0x2825e1c6490989 0x19cc32d40a1839a)) (q (w 0x248e1e18922839b 0x1a92429c67f10a5 0x14dc10846a583ae 0x19fe33f8ca48423) (w 0x1daa586c0051619 0x5cc4ce476b8cc6 0x19b6321866c933b 0x32ca340c68116f1)))) (q (q (q (w 0x19ec2e94b79837e 0x19ee33d815e8ba7 0xe925edc0870859 0x254a1d2c39b02e6) (w 0x65442949538c6e 0x2e7e3378b9e97d3 0x12ea379c6750de5 0x18e43b544bb8326)) (q (w 0x276c255886e8ed7 0x2fae0c285210dd2 0x33041ca8cc70f3e 0x1c6a5f9c9431712) (w 0x30ae3dc8c1d1196 0x1c6c61587fb0d85 0x2062361c7b9183a 0xe4c01086c314aa))) (q (q (w 0x1f84099873d06f6 0x250c6608bf30cc2 0x295654184848d87 0x18aa361c6390d85) (w 0xbde330848105ee 0x2a0e19e83370011 0x30ae660838d0d85 0x2e62618c6390f71)) (q (w 0x250c6908c3f00fe 0x2e641e983c8987b 0x30f45ca842f15c2 0x199c114827d00ea) (w 0x250c5ef844d08b2 0xd841b183a487a7 0x11ec6608bf307a6 0x1d469043d39856))))) (q (q (q (q (w 0xe94531827c9733 0x11dc5cc852e94c7 0xf4c301860709a6 0x33046158a6317be) (w 0xf4e4a1866717e6 0x20dc19382f71571 0x3a466083491446 0x325431c87e11862)) (q (w 0x14bc589860694c7 0xa646188bdf14c6 0xf4c152829b053e 0x33041c686390fc2) (w 0x199c2f58af8853f 0x18e414f86fb1982 0xe341ea87e087a7 0xf4c114836106c6))) (q (q (w 0x3304330829f0df6 0x330460586391856 0x272c5b28818853f 0x216c5ae89dd106e) (w 0x30c45c486c30412 0x250c22986030c12 0x18e45ef829f0876 0xf4e31c8836853f)) (q (w 0x330414f8395198d 0x1fc432387c2853f 0x1b0e4c687488bd7 0x260a4c6c43d0495) (w 0x19bc40949cb8f36 0x2be6337870094c7 0x254a5ccc66f0fa5 0x2fce3a9875f0882)))) (q (q (q (w 0x1f22615c6710e7d 0x1b743ed4c3d8c7a 0x1f22627c7d91897 0x34ac38b415b82b6) (w 0x18ec3d94c5b833e 0x1c5406f87b298d3 0x514026816c98df 0x32840b341458296)) (q (w 0x1c3419987d2990f 0x1b8e371874a9923 0x91a64cc63b0fb1 0xb943034c27984e) (w 0x19cc3aa4ca188ae 0x2bc657887e6994b 0x1eaa653c6c30ebd 0xc9c41d488b9116))) (q (q (w 0x57a657c7bb0fc6 0x29fc3914cd39a9e 0x34161b58c1c99ab 0x1d343ad82b10dc9) (w 0x3b46a446e38dc6 0x34ae47a87529a47 0x218e3a68ca710c5 0x218a669c17319a5)) (q (w 0x18ec4034863854a 0x5cc68287da9a63 0x34fe07680c89a0b 0x350e1b5837b0e59) (w 0x1d4a6a2c63b1259 0x5140b34d4d8c76 0x224e15d8892828b 0xb9622c82e50c05)))))) (q (q (q (q (q (w 0x60626a818109ad 0xa2e145854d0bc9 0x15362cd89f10b45 0x22c652188b117b5) (w 0x1f7a4f8c409159d 0x91a567c7e30b7a 0x135402c8143072e 0x22aa02cc59715d6)) (q (w 0x15026acccc117da 0x2e54123454188e2 0xf242a48b6f050a 0x3304238834b174e) (w 0x1bda142cd591156 0x68c39b87db0342 0x358e31e870c8347 0x78409b819f0a31))) (q (q (w 0x2a2425089d11472 0x2afc2968b5716e6 0x13646658661080e 0x356466088ab050a) (w 0xe441204285987a 0x22ac4ed82849ad7 0xaec45042859ab2 0x24cc4b780588577)) (q (w 0xf24570822d1656 0x101c5f68b7709aa 0x25be30c834280b3 0x1641e48cdf15c1) (w 0x11ec2038bed16ee 0x22ac66582851982 0x11ee31e86ec80b3 0x13c697840116b9)))) (q (q (q (w 0x22ac1428ccb00b2 0x18f439640599982 0x11c12686a4850b 0x1d7a023c351069e) (w 0x27a2199c7050666 0x23721a8c3cf1af6 0x13645ec4cdf871e 0x228c4284d598eba)) (q (w 0x35be255850a9147 0x57a3a0c0cf0e81 0x2bcc4ee4d7197be 0x35d616c8a7e95e7) (w 0x25326bbc0d90ad5 0x1d3427c872309b2 0x35e62b68540929b 0x178a638cc710e99))) (q (q (w 0x19741d085a50532 0x182462a43a182e6 0xe8418d8ca70cb6 0xe6c33a837b129a) (w 0x13e43918b4709b2 0x170c44f43a197c2 0x276c3a98d7711ea 0xe843a68be10bd2)) (q (w 0x24dc1c6874a929b 0x25343ad894b0ce2 0x136405d83a10e9a 0x8205dc4f90e46) (w 0xe341c9874d143a 0x110446f874a8743 0x1c8c24c87510742 0x1d2c1c68c708743))))) (q (q (q (q (w 0x13641d0875f175a 0x1c8c4ed8753168e 0x1d6c05d875d09f2 0x2ec6bc8d588743) (w 0x24f42f247518742 0x1d441bd8b6091bf 0x35e43af8bad0e96 0x1d4c05d875d0742)) (q (w 0x2ee27c872313b6 0xdcc1d0cc051241 0x276c3a9838d0e96 0x1d243ae84f90e46) (w 0x2b542e28c0a8ea3 0x1d3405d87570eba 0xe843a5493d8ea2 0x1d443a6837b127a))) (q (q (w 0x276c3a9875d0e92 0x2ada1d0c4f90e46 0xe844ed83c7152e 0x1d464f680bb0932) (w 0x24f61bd8b610e95 0x1d44304865b06e6 0x13e43918b4709b2 0x1d461d085e91aee)) (q (w 0x136449b893d0cb9 0x35dc27c8723168e 0x27042d283a10bd2 0x1d5a3a8c0bb0ea2) (w 0x2d1c05d893d8e26 0x24e205dc7510eb6 0xa3401049398b7a 0x252e12c8b8c851b)))) (q (q (q (w 0x1f324a6c3370769 0x1ee254bc7cf0b76 0x81a4bfc7e112fe 0x130a103c7e502e6) (w 0x30143964ab7823a 0x46e5f887c70236 0x2b5655c82d3053d 0x2d1e38a83250fb1)) (q (w 0x2d863ec81950de9 0x2f863ad818b0e7d 0x3341e686990d1d 0x40c23282f50066) (w 0x5c4fb80b50202 0x5e19680df132e 0x1caa019c0e11855 0x18fa05ac95305b2))) (q (q (w 0x281c1e440cd878e 0x11962968d6885eb 0x1c3a31fcd031969 0x1a3e3818717034a) (w 0xf22381c19d0e6d 0x2ca503cb7717da 0x1e3c38740b387ce 0x22b21f3c7ad0fce)) (q (w 0x21225f8c0ed01e6 0x13e44f74c058b8a 0x116409b89b293df 0x18f43e04c7191aa) (w 0x17140488020996b 0x5cc47a4d598fbe 0x35646bdc7d91aef 0x356601280271392)))))))) (q (q (q (q (q (q (q (w 0x9e6ac80271405 0x1eb258ec4531639 0x5cc52d4d598496 0x14c09688ac9afb) (w 0x360601389b31aff 0x356650183cb1ab1 0x31c43a68d81087a 0x31c46ac874c9b03)) (q (w 0x31c602b84d7087a 0x31c445684591365 0x35f43e04c71804e 0x32d40b986529ab3) (w 0x1f04203886d09b2 0x14c4568459027e 0x36043978c71022e 0x114c4d94653804e))) (q (q (w 0x732638c6530fae 0x277c26c87db06e6 0x180c3048a0710da 0x1cbc09f80c30f82) (w 0x31c40298d7f115a 0x194c3eb8453004e 0x22b409f8cb4839b 0x26cc0e6802700a6)) (q (w 0x9e32987d708a6 0x1b720e6c5c50669 0x19e43ef433591ba 0x89e11383f28ca7) (w 0x1f8c37e81950eb5 0x1bbc453867c87e7 0x65445386e08cf3 0x26c233cc6790322)))) (q (q (q (w 0x47a33ec60b05b2 0x3bc0c1411f9576 0x2c0c0af47d78102 0x5cc32949df82e6) (w 0x2d865b087528ca7 0x31c639081910ebd 0xe226bfc4191511 0xff448c426184c2)) (q (w 0x1f24609881a8713 0x2ace5708ab29b03 0x202a4a7c023129d 0x5a26c1c75704e6) (w 0x9b6037826d083e 0x1c5253dca7b0f91 0x102c3d24d858c76 0x102c5ca85a08f4b))) (q (q (w 0x179e20f85e69b0f 0x17a4f9c9f312e1 0x28e41ff8067172a 0x284056406780fe) (w 0x1c4a5cac085006a 0xf2c36f4d898c76 0x16fc5044d8b8852 0x228c39a80210c76)) (q (w 0x227433481851ade 0x19a6391839b12e2 0x92a44ec3cb1169 0x17445cf48b58796) (w 0xdc439645158a2a 0xbe4397868d071a 0x1ce42e8865906ea 0x9521bac2130e4a))))) (q (q (q (q (w 0x95632c85d905f2 0x16ac2b282f10511 0x2b941ba82550b4e 0x189c1098563046e) (w 0x1cc43928739155e 0x18dc33b84e50c16 0xe4c05a872c8427 0x1ca439e886d087a)) (q (w 0x136410985bf0b76 0x182c33b862a816b 0x1d0c48780b50e86 0x145431340b58e6e) (w 0x182c33b8737016a 0x2b040a840b58e86 0x2c1429185f1087a 0x54639a85e90ace))) (q (q (w 0x1cb2109c9a90e85 0x148c39583931262 0x17242df872919f6 0x54212ac5bd0e76) (w 0x1ccc30586370cfa 0x1cec2e4872d0e56 0x5462dd873d0b7a 0x542144c9b70b39)) (q (w 0x16fc39482550726 0x18dc30580b50426 0x19a41d140b58e86 0xe4c6a183970cee) (w 0x1cac1c7872f064e 0x5463a185bf0e52 0x84e33985cd0cb9 0x180a12ac67514f1)))) (q (q (q (w 0x60a1bac7611592 0x260a1d1c12700fa 0x2ce46514515810e 0x1f822b1c1f50452) (w 0x1ca2b2c6fb0562 0x15522d5cbc9178e 0x8a41aa45cd988a 0x4f45d089fe8ba3)) (q (w 0x12745ab46759302 0x178c14382468cef 0x310c1fe85af16ce 0x181622b8604850f) (w 0x10ea392c6dd102d 0x6c41d147298942 0xe141c3800e8747 0x152c05f848e8e63))) (q (q (w 0x17fe31785ff0c06 0x32a2abc5930aad 0x26cc4aa47338726 0x144c41a473997be) (w 0x2a44422490f97be 0x101c6248d249263 0x1f940d588ea936f 0x243a475c71f0ad2)) (q (w 0x243e3d3856902e6 0x243c0658b35136d 0x3082065c8eb09b2 0x5cc56848eb8ad2) (w 0x15a43f2871f0356 0x10a2065c0cb1022 0x1ef22abc3d10aae 0x211c3f28a91864a)))))) (q (q (q (q (q (w 0x1bfc0d387a702e6 0x2b062b487e50e3e 0x30b2103c569040d 0x314c40e4ac9838e) (w 0x81c14c8ac90196 0x1f94065881d003e 0x20e2065cac10ad2 0x7c3d380cb0a2e)) (q (w 0x1c7c54885690fca 0xd2a065c5690fca 0x167a103c7fb0142 0x16bc110854b16c6) (w 0xd2c5d388e70a82 0x81c3a38a7d144e 0x1ef41938d0e8b3f 0x5cc2cf81b70eba))) (q (q (w 0x5d441e85690fca 0x170c41a85c5105e 0x16fc41c82070dfe 0xb422cfc0cb0f4e) (w 0x178c212857104c6 0x289c2d78a6f07fa 0x20e441782070b3e 0x170c2df85c5106a)) (q (w 0x98e06585690f4e 0x23ac513849b1389 0x43a131c0cb04c6 0x26dc408410f837e) (w 0x5cc28c86dd09b2 0x98c40e8569003e 0x1e9c2e188351a8e 0x5cc193864a85a3)))) (q (q (q (w 0x1f94131801f103a 0xb4447587bd0ad2 0x31240a08738884b 0x20f402c895517be) (w 0x50616888eb084a 0x2b7441e84a11005 0x10f421280cb0f7a 0x2e4c28040cb8282)) (q (w 0x14c42a58a0d0aae 0x2dbc2d185a11472 0x3124501884f012a 0x27ec41c822d080e) (w 0x5bc131801f103a 0x32e48780cb0dfe 0x32c40886dd1039 0x1ccc2338263003e))) (q (q (w 0x16b435386d0803f 0x10c0318587046a 0x32e0a9865d04a2 0xfe20a0c54f085d) (w 0x130c128804300c6 0x1482021c15306a6 0x2442184063839e 0x172a11ac40707b2)) (q (w 0x5cc60e42218442 0x1cc68a42518736 0xb46587872084c7 0xb4400f8a651551) (w 0xf2c24387190abe 0x27741fe8ba91166 0xb4624c87210922 0x1c6c2e086390cd5))))) (q (q (q (q (w 0xfe624c87210e32 0xfe445983fb148d 0x19bc390442593ba 0x6144a5870e88cf) (w 0x1c7467a8521057e 0x10942e185bb0042 0xfec20c841b08ce 0x277438d83f91166)) (q (w 0xb4215fc4990e42 0x1c644cf871d0b7a 0x126415f83fd1166 0x19bc31342bf93ba) (w 0x138c55b42d18c16 0x10962dd8a7887f3 0x17d2248cd6302bd 0xb645268921097a))) (q (q (w 0x179225ec63d0c16 0x164c2aa454f8582 0x17742ce45578bbe 0x2b412385570a96) (w 0x32341f68205072a 0x30fc043842d0c9e 0x1c6c2abca3f1a8e 0x17142e1871d0e32)) (q (w 0x15a61cb87090b7e 0x28fa2b8c9c9003d 0x1c5a2cec3c9079e 0x15a41ca8d631536) (w 0x1c5c66b839b0d1e 0x12422b4c185123a 0x1c62248c673071a 0x1c2424885c5173a)))) (q (q (q (w 0x144c38d4491871e 0x1c246b184910ce6 0x7a248c38d071e 0x124438b459f8c1a) (w 0x7a248c5690e1e 0x19cc38b435786ae 0x1c040cb881e8b5b 0xce418745cb8ebe)) (q (w 0x1c7407187ba8c1b 0x192e59188128c4f 0x7dc60d820f04fd 0x229c52b873c8cd7) (w 0x19cc40c87b10eb2 0xc64071843a8d1f 0x1c6c41581fb0932 0xb64299868f16b2))) (q (q (w 0x1ee413780d90bd2 0x1a3e41986731032 0x1f34347866f12d1 0x19c40b9838d04de) (w 0x1a9e33987c88d1f 0x10ea368c68f0466 0x1cb424c8b190882 0x143406c87c704f2)) (q (w 0x1d2c5cc86710f9e 0x1a3c11986d10722 0x1bf237fc173071a 0x19c43dd47098ce2) (w 0x1cce3398c008e3f 0x1d6a3aec6711049 0x19c466247a78ce2 0x3845cc47bd8d7a))))))) (q (q (q (q (q (q (w 0x1bfc34782330da2 0x19cc40b42338f7a 0x5cc1c682328d1f 0x1b4633988188467) (w 0x15e4339c6730f69 0xce41818c550d1e 0xb2c14c88e30e66 0xc0e1198173058a)) (q (w 0x303a37fc075085d 0x2f1c54a8b590af2 0x8cc13782fd0132 0x5cc16282cb0532) (w 0x1ef633787be8133 0x1f962b5884515f1 0x5cc33181bd01c2 0x8cc33187e49007))) (q (q (w 0x1d444228a368fcb 0x12a403d85210632 0x1f9462a84ad0932 0x26440183910056) (w 0xb3c162830318fe 0x8cc0b986630596 0x1c2204cc29905a6 0x1e9c14c8663108a)) (q (w 0x1e62181c1730722 0xc0c508827d00ea 0x2a3414c81730cc6 0x12a606f82be8607) (w 0x26604c82330605 0xe34330811b06a9 0x2ac2181c1730722 0x265c33947518b4a)))) (q (q (q (w 0xb4c18d83410b5a 0x5cc1c88ca511c6 0x31542fc85328fcb 0x1ca42d645f996b2) (w 0x1a3c45f80df01d2 0xb4c13787e50bf2 0x329433988e3151a 0x1ca60b985f98722)) (q (w 0x5cc07086330769 0x2154393842c8c67 0x1d42f286330fcb 0x88c1a083ec8c67) (w 0x74405683b5085e 0x19943d380770e12 0x98a111c07502e6 0x5040e882070cea))) (q (q (w 0x15ac03b8af918d6 0x18cc5a78d031446 0x9bc0b980750446 0x7c455582e88283) (w 0x10b420d85b70792 0x252111cb4f18d6 0x7c40058a1b1422 0x12d2131c2e905da)) (q (w 0x2aac1e4841f00c6 0xe3433a879b04c6 0x1dba131c1730722 0x106c18485b7000e) (w 0x98c2a5842908d2 0x178c1c8838d0446 0x2d3c0b98d030bca 0x98e0e88c528447))))) (q (q (q (q (w 0xbb64ed84f90605 0xc0c0f78aeb05cd 0xfbc0e4857f0e4e 0xe442b582d30a42) (w 0xc0e0b9838d1732 0xba417380c71551 0x286c17681f1078a 0x1794111852f0606)) (q (w 0xe442b582d30bc6 0x88e0b9838d1732 0xed42f482fd05d1 0xe3411180e101b2) (w 0x295c246422382e6 0x744019827d84fa 0x19940b986630392 0x2ae421d40338f4e))) (q (q (w 0xcc1da831b0932 0x88c332871f0f4e 0xe341c887290282 0x8cc13781730132) (w 0x198c13e403385a6 0x76256801c8133 0x7438480770131 0x30ac1c581ed04ce)) (q (w 0xe3433287a704f2 0x8cc0b983ad0722 0x7601982ff05a6 0x720a0c6711059) (w 0x7601981730756 0x3642f4838d05d1 0x7401982ff02e6 0xdf41a78b988447)))) (q (q (q (w 0x8cc0b98661152a 0xcc17f836305a6 0x31c67742678446 0x5cc681852f0ec2) (w 0x5cc1338033071a 0x15aa00ec223003a 0x1af417442238722 0x17e401982ff003a)) (q (w 0x30cc299401d82e6 0x163a019c56d16b2 0x7c292879d124a 0x1b4411986630cc2) (w 0x1cca133c67303f6 0x11bc45086190aa6 0x238c00e81730c02 0x76133853d0a5e))) (q (q (w 0x8cc00e82990af1 0x1d442f0401d8ce6 0x15b45ac80330c7e 0x99e0b986630cc2) (w 0x238c133801d0d1d 0x7613782330da2 0x1ef457c891f0ad5 0x5cc33180e1037a)) (q (w 0x9f6337883084cf 0x724070866f1191 0x5cc1c8801d071a 0x1292176c01d18a6) (w 0xa641c8875700ee 0x17a42998b5905da 0x9bc0b9801d01b2 0x14cc5ac8a37071a)))))) (q (q (q (q (q (w 0x9bc00e80d90bd2 0xc0e0b982ed059e 0xbb418181fb0055 0xa64331827b02e6) (w 0x20da13dc23305da 0x181c00f43038cde 0x148444b87988757 0x9ec18186bd1732)) (q (w 0xbb414c82cf1006 0x761198173003a 0x1e9a13dc6711065 0x1d22176c70900ee) (w 0x246c3e743038722 0x9ec338816f134a 0x5cc1c887a7071a 0x2a34332861d1856))) (q (q (w 0x7cc2c743ad803a 0xd4c1aa865105b2 0x1a3434586c901ca 0x1fcc0fd81f9086a) (w 0xa7424682810f0a 0xbb442282a1054e 0xe443d383ad0e12 0x1c7c3ae827b071a)) (q (w 0x198c3308233003a 0x18c44ea401d82e6 0xb641da801f16ea 0x3941a9835506c6) (w 0x7d40fc8a730d16 0x198c3308281086a 0x1fcc3c2801d02e6 0x14b41f1814083e7)))) (q (q (q (w 0x1b2436682890a52 0xc6c00f868d076a 0xc6418b82d905aa 0x1e140f9822904e2) (w 0xa84153829d091a 0x742c186630532 0x1d7438f838d0c4a 0xe443d382ed0e12)) (q (w 0x9e461541f382e6 0x19c43f9868314ae 0x2114176827f0eba 0xe443d380df03e6) (w 0x1c2438f866302e6 0x8ce33887ce83e7 0x1aa403c82b304fd 0xc5c194869303ca))) (q (q (w 0xb5c16a86830456 0x295c3c287f306a6 0x198c330867106e6 0x46406f81730736) (w 0x7cc04b861d1856 0x1c7c3ae83910f4e 0x1e60b9838d0466 0x239204bc1f717a9)) (q (w 0x16bc5dd407980f2 0x128c1c6855309fe 0x17a45218d790a62 0x3641d8852104f2) (w 0x5cc00e826f00f2 0x1e407088e480f3 0x7ce26c898e81b3 0x7404c85630631))))) (q (q (q (q (w 0x8c4009844a8133 0xdcc1e5835311fa 0x181c14e843d090a 0x185c04c82d31262) (w 0x12bc00f852d0686 0x8cc21d8b530232 0x37c04b838d0932 0x1c241768c2b0f4e)) (q (w 0x9bc33186610eba 0x6f40e481d1003a 0x36403c80e102e6 0xb641c68232812f) (w 0x1b2436683e30a52 0xc6418b82f10d1a 0x9fc3c282a1053a 0x50406f81fb0ce2))) (q (q (w 0x1d7438482ed0f4e 0x742c181730cc6 0x6f40e88625012e 0x36403c80e102e6) (w 0x1e603c80e10e3e 0xa641678bf515f1 0x25e33281730cc6 0x5cc1c8856b18a6)) (q (w 0x272204cc0790cca 0x81400d827d0796 0x14a400980310a8e 0x8c416c844b003e) (w 0x17942ae86bd1732 0x1fd4414868d0d92 0x75c18c8317065a 0x25c150829d0502)))) (q (q (q (w 0x15ac5fa807701be 0x2640e881bd15f2 0x198c33287bd08ce 0x742c1826f02e6) (w 0x15aa00dc2ef00f2 0xe341c88b991526 0xc600f87bd02e6 0x1e423387bd065a)) (q (w 0xe342968bba812f 0x7ec13e80970133 0x740f880790f7a 0x2e6204bc17304de) (w 0x47c01840d9871a 0x1ef419681fb04fa 0x25c2d7807908ce 0x17746294031803a))) (q (q (w 0x3863638540812f 0x15aa018c0310035 0x384290414194ae 0x1ef40fd827d03ea) (w 0x362070c0790036 0x6f43a1856b095e 0x5cc07080d98392 0x38603c80310f7a)) (q (w 0x5cc07080d9012d 0x25e03c80310f7a 0x25c00f840d13a9 0x7ec13e81f5003a) (w 0x25e03c801b0f7a 0x1d0a06cc38d1775 0x5cc0e481bd0282 0x12bc672874281c3))))))))) (q (q (q (q (q (q (q (q (w 0x1ef40b9822300f2 0x2e6416c80e100f2 0x26400f856f071a 0x7c43de81fb04fa) (w 0x1e400e817304de 0xc404b801b0bbe 0x178a00dc0790cca 0x2a5416280318b62)) (q (w 0x740b9801b0cca 0x98c0b9401b80f2 0x3863378828812f 0x19920a0cc530cc9) (w 0x5cc03c801b1a06 0x1b3425785fa83a3 0x1a343a18b990d2e 0xc7c196838d0d16))) (q (q (w 0x2fd418b81d7053a 0x74413e81fb04ce 0x160c33181410392 0x37c07085c90416) (w 0x119c3d8856b0f7a 0x5cc165809715f2 0x1e400e86650036 0x6c03181728037)) (q (w 0x190424d843a80f3 0x36404c8523003e 0x1af45cc87bd04de 0x5cc0e78d6f14c6) (w 0xd2a04bc01d0036 0x5cc03c8097058a 0x16bc51340798cca 0x7400d8079012f)))) (q (q (q (w 0x248c51340798cca 0x19940b9801b00c6 0x6e00d84ad00f2 0x3345aa4079951a) (w 0x7425080790133 0x315445f868e81b3 0x158416c87330672 0x329406f86a7003e)) (q (w 0x3642d686730722 0xe3403c85b10036 0x2dca070c173003a 0x38408f83430b26) (w 0x1e400e85af16ba 0x614527878a81c3 0x74616785e28283 0x7ec29186631179))) (q (q (w 0x741a1852d0d1e 0x18d2105c01b0ce6 0x22fa111c17317ee 0x82c347801f05b2) (w 0x1a9c07082230ada 0xe4465280df071a 0x16b40b980790ce6 0x1a3a06cc01b01b2)) (q (w 0x9fc0fa81fb0ab2 0xf2414c83e90dfe 0x18bc2ef85af0bca 0x1e433980d908e6) (w 0x238c00d801d0cc6 0x12a45fe401b8036 0x5cc00d8b96803b 0x2dea03cc15f0037))))) (q (q (q (q (w 0x16fc01081851146 0x57c06cc97110de 0xb0462940e18fc6 0x36410387e282e7) (w 0x25c44378b7b1afa 0x82e00d8a5a81b3 0x88e4b884ad10dd 0x12ac5bd80bb0ff5)) (q (w 0x8c643789710457 0x62c5f0815102bd 0x18ec070801b0c76 0x6141188d6f100a) (w 0x6c111897110de 0x546115886e81c3 0x25c4070820710dd 0x6c47a40e196f6))) (q (q (w 0x88e00d877e82bf 0x1562115c6390e35 0x18e441542318b6a 0x98e15d80208467) (w 0x1c3a133c38f058d 0x6b400842718ad2 0x3643e0427b915a 0x1b940c886e081b3)) (q (w 0x69c0ca870484fb 0xdac490427d84fa 0x2ca430d8a14853b 0xb6418e80468543) (w 0xdac3364047841e 0xace00d8424854f 0x25ba15dc8d9003d 0x6c68042c78a5a)))) (q (q (q (w 0xbbe229801e85db 0x7a170c2e1003d 0x186400f42e385c6 0xc7e30d801e85e3) (w 0x7a194c601003d 0x14b400f43ad8c06 0xf8e2f4861e8763 0x14ca1f6c88f003d)) (q (w 0x17f400f440d8bd2 0xe9e00d83a6884b 0x1472175c5e905d5 0x6c28c44358036) (w 0x114e00d862a8897 0x18a2233c01b0c59 0x112400f44698036 0x1136226801e8893))) (q (q (w 0x116a228c451003d 0x116400f445b8bd2 0x115e22b801e88b3 0x1972239c01b0bb1) (w 0x6c2eb44858036 0x128e00d8658891b 0x196a252c01b0a35 0x17a417444a98036)) (q (w 0x13e630b801e85d3 0x7a28cc01b119d 0x17a4298451b93a2 0x1496500801e8a3b) (w 0x2182294caa9003d 0x2ca400f452d8036 0x14ce42c801e8a63 0x7a2a9c01b0d09)))))) (q (q (q (q (q (w 0x11bc00f4563939a 0x15ae00d865e88df 0x2d022bccb2b003d 0x2b5c00f457f8bd2) (w 0x16b635d801e8b1f 0x7a2dbc5e91685 0x2aec00f45d79556 0x17e6522801e8bb3)) (q (w 0x7a2fdc01b171d 0xd0c00f45fd8ee6 0x180600d8ac68687 0x2132301cae9003d) (w 0x2bd400f46078036 0x186600d88668c2f 0x29e2265c4cb003d 0x17a45e5461b8036))) (q (q (w 0x16362c6801e8c3f 0x7a314c01b166d 0x305400f462b9832 0x162600d85888c5b) (w 0x7a317c01b14e9 0x130400f4631943e 0x5f400f44c18036 0x159e2f4856682fb)) (q (w 0x7a319c933003d 0x2dfc00f41ff83fe 0x196600d893a8ca3 0x31da030c01b00c1) (w 0x6c423465b8036 0x197e00d8b5a8cbb 0x3442330cc83003d 0x6c1ea46638036)))) (q (q (q (w 0x199600d8d0e87ab 0x7a337c5e91995 0x6c49b46719a5a 0x19d6686801e8ce7) (w 0x7a342c5e9175d 0x17a4230468f9ac2 0x1a9e2f48cba88c3 0x7a354c5e91ae5)) (q (w 0x34bc00f46bb9ad2 0x15862f485608d7b 0x2fe2363ccbf003d 0x240400f46cd8036) (w 0x1b8600d87fc8da3 0x7a372c9d5003d 0x6c47b46ff9866 0x7c00d8c228e13))) (q (q (w 0xf062f483c08e3f 0x2f7a393c5e912a9 0x184c00f47298bd2 0x6062f481808c27) (w 0x144a399c01b11bd 0x17a41d045138036 0x1d4600d8d2a8743 0x7a3aecca1003d)) (q (w 0x355400f42e585ca 0x1dce00d897e8edf 0x7a3bfc01b12c9 0x119400f46058c0a) (w 0x47e08f801e88cb 0x7a013c027003d 0x6c22f437586ea 0x32e00d80ca88bf))))) (q (q (q (q (w 0x1ce23ceccef003d 0x17a44ad47398bd2 0x17fc00f47a78036 0x1ec658e801e8bff) (w 0x6e2f4801b1ae1 0x7a150c2a1003d 0x3184377401f858e 0x17a66c087da858f)) (q (w 0xd4a3dec6090951 0x47427183730b12 0xacc3dd411d8c7a 0xdac25142b38f56) (w 0x1ff62e180208b13 0x5a2401cbfb1019 0x1eea0a5c0b70296 0x1232408c7b90b76))) (q (q (w 0x1e21f2c47307ca 0x136422544739106 0x1cf40c68758903b 0x20d60688078905f) (w 0x1ed241cc90900f1 0x1694251483d8896 0x1efc06889a8908f 0x213e1e18cf8909b)) (q (w 0xc0a42ac4ed1761 0xe443d64859831a 0x11ac2bf48618e92 0x219e06882ec8aff) (w 0x1ba2447c02b0769 0xd0444748978366 0x64c0cc870b0f5a 0x22f601c87d09143)))) (q (q (q (w 0x22fe1c680591069 0x21860c981ab10c1 0x60c053806515f5 0x233e66d80789193) (w 0x216639588590f69 0x23663d9863b1069 0x1d240c3870b1ade 0x61442c872b0722)) (q (w 0xf1c23c83f090b3 0x1c2c47088b088f3 0x6140c58749033a 0x6943da81a10dd6) (w 0x216639588590f5a 0x2bec57f802b0f59 0x1eb2015c185022a 0x55426e88c915fe))) (q (q (w 0x194513802b01aa 0x61405380ad00da 0x1f5c57f402b90b2 0x33c1da87650f5a) (w 0x1940c2815d02aa 0xe1426e415590b2 0x1f404087649193 0x237e5af8a268103)) (q (w 0x61405788c91a95 0x21341ab48c990b2 0x134c3d988bf0e92 0x33f41b181610f56) (w 0x1eb4464809d076a 0x2f446f87b515fe 0x216457d87650182 0xac0c281150046))))))) (q (q (q (q (q (q (w 0x2bfa426c02b00fe 0x13743d688bf94a6 0x289c0aa48c990b2 0x21640c280af00da) (w 0x3544644155909a 0x33c040815510b2 0xae42c802b109a 0x61419b84dd015d)) (q (w 0x352c182826082ab 0x22fc0888395024a 0x1eb40158859030a 0x8741828a9e84c3) (w 0x13ec49480af02da 0x13ee42c81850c3a 0x13ec57f8081014d 0xac088818504c2))) (q (q (w 0x274c03c40818f5a 0x289c57f839504c3 0x1eb4068808109f7 0x20403684fa8103) (w 0x20606888590f5a 0x204584806b02a9 0x9b2015c02b10b2 0x33c1e4876500aa)) (q (w 0x21640c2816301ae 0x1eb40438afe8103 0x21640408adb02ab 0x352c1c281548103) (w 0x21640408a9f01aa 0x2b6c08983b48103 0x20442e8aff0f5a 0xd401d8859030a)))) (q (q (q (w 0xac04d809f0072 0xd12040c85914a6 0x294c42c409b860a 0x9b60368a2682ab) (w 0x2bfc42e810b0305 0x21640c28adb0f5a 0x2040158039006a 0x30dc57d410b82aa)) (q (w 0x61442e8183020a 0x204015803510b2 0x42444741058216 0x5540828aff0f5a) (w 0x426015810b030a 0x61458482c30155 0xc1423c84b0860b 0x28ec1e44305830a))) (q (q (w 0x22840408305092a 0x42c0c287b50e92 0x5540828aff0f5a 0x206084802b0076) (w 0x1b40358b0907e1 0x1eb442c81850102 0x4240aa810515fe 0x43426e83b48103)) (q (w 0x42642c818501aa 0x1ac0518b090769 0x1eb4084808102da 0x554085810515fe) (w 0xae42c81850056 0x1d240cb80630f69 0x20601586eb0722 0x1eb40d685210f69))))) (q (q (q (q (w 0xac37581850102 0x6b444a87b48103 0xac37588590f5a 0x65c18141058102) (w 0x20408288950f6a 0xae01586eb10b2 0x1e2040c1850a41 0x218438541058b7e)) (q (w 0x2362084c7b50056 0x21640c2810b8dd2 0x57c3d941098212 0x42e0e3810a82ab) (w 0x1ba40d989f70e91 0x13cc1308b71087a 0x1c2c21d815f0f66 0x13cc6cb8bd0860b))) (q (q (w 0x2cc21a2c30504c2 0x336c33d4479978a 0x19743c844b18f7e 0x12c437581090726) (w 0xd1423c87ad04b2 0x302a182c10b060a 0x34418243458cca 0x3441ca88ce860b)) (q (w 0x309458b44b1912e 0x1d2226ec66706d6 0x42c37584b10ef6 0x1eac4b187ad0f76) (w 0x1ee424c80cc8217 0x1eb406889ed04aa 0x42e3d5810b12c6 0x42e08588a70609)))) (q (q (q (w 0x31a212acc3100f1 0x2f443d9430589e6 0x20d4182863b0f42 0x10045e8410b8216) (w 0x1f244458b64860b 0x16403c44b18fa6 0x19ee08b892089f7 0x1e23bdc60908d1)) (q (w 0x1574233479197de 0x29ec0d68d128f43 0x171403c48359a9e 0x1cb40d287c8909b) (w 0xe5c3fe48598f82 0xcdc19e800c90bb 0x22bc0cb801090c3 0x225607988ae911f))) (q (q (w 0x1e2450c1051035 0x16fc44f48bf8ffa 0x1c0e0d587029193 0x9c43818bb50fb5) (w 0x233e0cf87548e07 0x236639a818d100d 0x8246fc6430209 0x69439d48e3820a)) (q (w 0x1d0a472c8170fbe 0x18b2475c7010342 0x17f42cf86bb017e 0x23d61fd86bc8bfb) (w 0x2dc439581090d0d 0x23d44ee87b505de 0x98606882608d0f 0x27d441e46878d0e)))))) (q (q (q (q (q (w 0x1a1e34384d90212 0x23de3948a070e4d 0x154a480c2ff05d1 0x182c43f490f8c16) (w 0x116e236845a90ff 0x22b2369c6d31159 0x247600888af035a 0x11a201bc0370229)) (q (w 0x350c4f0491f8aba 0x24c60918920924b 0x28c2499c3270d01 0x354c4574937944e) (w 0x252e446807f1277 0x10a2246c2a50919 0x10aa1a8c35110e2 0x102c360487180fe))) (q (q (w 0x205a205c5c517de 0x6fc60449559542 0x25960cc87e292b7 0x1e24b4c9bb0749) (w 0x331c03c496f9982 0x265e31c807892ff 0x24964928d430f81 0x10ec21e80dd0901)) (q (w 0x26a669d8078934b 0x11b61e3846d15f9 0x306a4dbcc9500f1 0x16f440549c583f6) (w 0x21344c249c9901e 0x1c96392880a930b 0x5924e6c8ab00f1 0x223c35c49d18382)))) (q (q (q (w 0x278656685a293ab 0xe4c4fbc84300f1 0x1d2c0c9870c9403 0x1d4c0c98714941b) (w 0xffc0288ce8942b 0x1d32028c07f10e2 0x2692431c75b10c6 0x131c4f544898912)) (q (w 0x21c61cb88fc898f 0x1f224d2cbef12dd 0x12541a849eb9986 0x1407c80fd0916) (w 0x1a4679816881f3 0x122e337807880d3 0x1e250bca170f69 0x16ec4d44a1b921a))) (q (q (w 0x1f2250fc81b1032 0x2cc081447f88fe 0x31d2059c4130202 0x28de01087fd0b8a) (w 0x28ee3f480e916a5 0x22a61dd83bd1151 0xee401087fd0b21 0x1f0c2c185eb077a)) (q (w 0x290e26287ea8b23 0x1d3c522c0e91691 0x178c20d885a948f 0xe3c2c84a4f9166) (w 0x17ac03c4a5b871a 0x29645ae45eb8726 0x18e452d8a0894b3 0x1642531c3930ffa))))) (q (q (q (q (w 0x291e5238a63072e 0x216c59e8bc30fd5 0x1fd2532c3bb0772 0xaa4511821108ce) (w 0x1b3437882d50532 0xefc3b680890dae 0xc942c8853d0b92 0x291c3f48a650e22)) (q (w 0x296c3ea8a630f86 0x291c3f483d7085e 0xefe1cb874e8423 0x84653185910422) (w 0x59a2c8ca3b0e9d 0x22a236bcb57025a 0x136c4c7476d8c6e 0x291e1c787d49153))) (q (q (w 0xec452dcb01023d 0x298c337899094c7 0x1fc41dd83bd0692 0xe4c3e14a658422) (w 0x2642539ca6514df 0x26461dd83bd0c86 0xeec1dc84391485 0x1fc41d8834914e6)) (q (w 0x1312521c63d0422 0x290a262c3bb0772 0x92c3f44a439322 0x1fc41dd83b7173a) (w 0xcd43f64a738422 0xe345d4885b13ba 0x1fc452287e907ae 0x290c3e1816f0422)))) (q (q (q (w 0x1f0a108ca730fd6 0x8443a78a65072a 0x21b44f48b568423 0x265a19ac2ef080e) (w 0x19242624a438b82 0xe4c31e87c2898b 0x1bc40ca8c5e948b 0x1f541cb874f005a)) (q (w 0x29961c987c3071e 0xa1c0a180bd17a5 0xcd44d9886d1472 0x13141df4a7385de) (w 0x29e64c887c294eb 0x17462d181170ba1 0x1e5a3bdc55d0ef5 0xedc5328a8d980a))) (q (q (w 0x299610887ef077a 0x1fbc1de83b71809 0x212642487969523 0x2d543fa8327148d) (w 0xc945234a9594ca 0x291e5328a950e22 0x291c2d783fd15dd 0x1fbc1de83b7151a)) (q (w 0x17042f54a478422 0x8443f78a470fe2 0x291c3f885c11092 0xef41db82110fde) (w 0xef41dc8a208423 0x1fd21dcc2110fe6 0x237445d43bd8eda 0x28ec25084990e22)))))))) (q (q (q (q (q (q (q (w 0x8443f987970e9e 0xef61de83950faa 0x92c47e83d70fd1 0xeec1db822d0f36) (w 0xee43f883b10e9e 0xe5431d87eb077a 0x1e5a1dbc7971522 0xee610887f3020a)) (q (w 0xee21dbc38d076e 0xede1db87c30c7a 0x2e921dcc3b10871 0xe4c1db43bb8762) (w 0x1fbc2de85ea877b 0x17ae1db82110fe6 0x1bc424c80290fd9 0xf245578a810fea))) (q (q (w 0x123c1d683cf0c12 0x1fbc1db80bd0186 0x115c2f582110fe6 0x1fac5bb84571366) (w 0x17ac1de87c3098a 0x1e9411a86ae8053 0x281c01482ef16da 0xef43e184c50fd6)) (q (w 0xedc1df83b70bd6 0x16441cb83b68053 0xef453c40298052 0x29141db40298052) (w 0x26cc53a87ea846b 0xef422b8a3a877b 0x1abc23283970e9e 0x26441d886951482)))) (q (q (q (w 0x16ec3f88029076e 0x8443f9823500f2 0xa63d783b714de 0x47a108c3b106bd) (w 0x15c4147823592ee 0x84610883b111fa 0x8d21afc4510c25 0xf445c242358762)) (q (w 0x175c2bc8211076f 0x7bc2f643bd8762 0x17b21dfc2e70762 0x180c2f282150506) (w 0xec41e18b3907d6 0x8d41de85970422 0x92c0688280842b 0x8429081790f2a))) (q (q (w 0x8a41e581f50522 0xf5c21d83c9083e 0x84410a842d00ea 0x176411a83bd0b2e) (w 0x7bc2ba862282f3 0xa0c3688bb68507 0xeaa141c58f0aaa 0x5e41c4843d07da)) (q (w 0x10b45cd82830522 0xf2458083db07ae 0x165c12f85d9042a 0xec41088235077a) (w 0x84622a877882f3 0x50e26a8aeb0285 0x12da10ac08f13fd 0x63c3a6423588e2))))) (q (q (q (q (w 0x97e13e870f0dde 0x10ea141c6dd0f69 0xa461e583d70dbe 0xca21dec3b10995) (w 0xec4194c6e50ef6 0xc5c16981f5053e 0xec44e543cf862a 0x115c2eb8530896f)) (q (w 0x21cc1df44c58762 0x7bc65e43bf85ce 0x25dc12183bf0996 0x7841d8811f0786) (w 0x106c67f84b7098a 0x47c1d885af03c2 0x1742bc84b7098a 0x25dc25b84c503be))) (q (q (w 0x163202ec3b1023e 0x90c12288fd090e 0x47c4bb84b70016 0x7b461342438762) (w 0x1b94171828f040a 0x115c3ae85ff0756 0x12dc02e824303be 0x1761d8811f12ee)) (q (w 0x216a121c26f13ed 0xa3e1eb82459752 0x37c074871d0876 0x31ec1d343bf8f76) (w 0x28bc48483bf090f 0xe6c65787bb04de 0x6c422743bf8486 0x3a42438a2e8363)))) (q (q (q (w 0x12de250871c889f 0x1e2262c38d0fc5 0xcb423344cb992e 0x126424d883b0e3a) (w 0xefc26244678f76 0x1b32262c6fd032e 0xe3438e87e31082 0x119c40d84c50942)) (q (w 0x842ac875b0aba 0x2d2c0488025011e 0x325c1ee87bb1306 0xf762508cfa804b) (w 0x1b3a233cc670909 0x119c0a98a69082e 0x245c1078c670f0a 0x95c1cd899d0e7e))) (q (q (w 0x54e1cd899d08ce 0x83e1c789510fc5 0x4b439f81370eb6 0x4fc3e782d91a72) (w 0x321403c44178f76 0x238437e4467827e 0x346c0c681891036 0xd4a262c73f0eb6)) (q (w 0x2e8c37e83730196 0x1cfc09f87cf022e 0x20b42e288430cce 0x220c062886d09b2) (w 0x4dc09684c508ce 0x128c2c383528197 0x20cc1d6860906e6 0x314061811708ca)))))) (q (q (q (q (q (w 0x4b439f813f0f9e 0x20022aac6670196 0x840bd87bb18e6 0x1d6c05e8117082e) (w 0x32c09f87cf026e 0x32e23385550cce 0x27d441d8acb1035 0x13cc40d413f893a)) (q (w 0x105e3ad84c50326 0x182423b813f0791 0x3b405f871d075a 0x32c26982090c5a) (w 0xe5c484413f88b2 0x189c38444679366 0x1eec09f88010196 0x15d656c87ce8aab))) (q (q (w 0x15522bcc20916a9 0x32c104881b16aa 0x1ef41d6455588b2 0x161e1b98a5705a6) (w 0x32c10489ed0aa9 0x32c233455588b2 0x15d43f1446788b2 0x1c72233c4670722)) (q (w 0x119c20b857596aa 0x32c26982090aaa 0x1ac057455588b2 0xcdc19e8ce3193a) (w 0x31941d6458f838a 0xaf43308ac48b23 0x16441c283b50a52 0xec2c783f1017e)))) (q (q (q (w 0xee0e2883b019e 0x1d6c07484170e11 0x1bf40cb8662838b 0x32140e2871d0076) (w 0x136410484f516ae 0x1d6c22c80cb09a6 0xee09f881b1002 0x206c01d84c50895)) (q (w 0x116406584d309b2 0x1cfc64285868077 0x1d6c3e784d909e6 0x1f8c0cc8aa4827f) (w 0x1d6c09f881b0076 0x1f3c22c80cb09a6 0x1eec2aa84671076 0x1f8c12885748077))) (q (q (w 0xd841c683630d62 0xe542cc84770eb6 0x1eec269820905ca 0xec00383ed0756) (w 0x2c065845909ae 0xe4c33089b6827f 0xfb422c83ab027e 0xee003800b0076)) (q (w 0x66409fc3950eb5 0x2c223877885cb 0x105e06380cb000e 0x119e419862f0f9d) (w 0x71438e81c107e1 0x71640084f31036 0x112a262cd070eb5 0x71440d87e30332))))) (q (q (q (q (w 0x8243e784c509e6 0x1eec3ad84d309b2 0x1f8c657823e838b 0x841cb81c48413) (w 0xb4c17482fd08ce 0x1c00584470172 0xec06380cb1366 0x2c7c67540b9882e)) (q (w 0x10f401d8d390016 0x105e2338020838b 0x32c20b81c51365 0x71601d87cf05b2) (w 0x1d6c22a8b131001 0x20e220bc7bb072e 0x22d45014467853e 0x31c21e8467098b))) (q (q (w 0x115440083950eb6 0x1eea063c7bb082e 0x31c20b81c5838a 0x105e3fc8020818f) (w 0x134a233c3970389 0x26cc44189af16ae 0x1ce44cd8caf00f2 0x3743e789b3081a)) (q (w 0x13d606580c70076 0x1c74294c3251525 0x1f8c27a80c9019e 0x119c3ad87cf0076) (w 0xe3c06580c70172 0x83c39f40b9838a 0xb64233875b0172 0xec06580c70e72)))) (q (q (q (w 0xe4c3dd81c50f9e 0x31c39c89b31072 0x327201dc03b0196 0x2d5205cc33d066e) (w 0x33c0648901183e 0x24240bc8842818f 0xec447c88fc8197 0x26ec20b8995105a)) (q (w 0x1eec0058007010e 0x71601080750f9e 0x31a0dac1b51951 0xd8c657816708b6) (w 0x206c0d683a50cba 0x181c39f80cf114a 0xe540c187cf038a 0x26ec37e80210076))) (q (q (w 0x3ac1c887e3036a 0x206c43c844a818f 0x31c0c281af036e 0x355c03c40c78076) (w 0x31e1cb80c6835f 0x206c65781ad0cb9 0x6d437e849b0942 0x1f8c06383970042)) (q (w 0x2002063c0eb0722 0xec0d741c58936 0x24246ba8464835f 0xec40781af1086) (w 0x1c01783970f9e 0x1eec06381250e7e 0x1eec44e88fc805f 0x5e402e881b1002))))))) (q (q (q (q (q (w 0xe5c42189090cc2 0xbc38e803b000e 0x6be591880e818f 0xbc313820f8076) (w 0x2c7a017c801018e 0x28cc09e8417887a 0xb641cb86671086 0x3d43dd83950f9e)) (q (w 0xbe00380c7005e 0xec407864900f2 0xec26540c781f6 0x28413680aa81f7) (w 0x116e1c780ca84db 0x5a233c7990a41 0x200426689570a86 0x5340bb8bc51076))) (q (q (w 0x229438e8521031e 0x32c23380890dfa 0x31c3ad803b01f6 0xdac12840178f76) (w 0xc941a240fb8f9e 0x1bf40e487e30e3a 0x5c0e187bb038e 0x1eec07d80c70eb6)) (q (w 0x70c0e4871d0fc6 0x5e063875b002e 0x1eec0638add0eb5 0xec40780170882) (w 0x7ca27ac49b1002 0x2f1429041f38882 0x15542a288008aab 0x1c7400b803b101e)))) (q (q (q (w 0x1516063875b09ea 0x1f3a2aac90500f1 0xd1437e45759336 0x1f8c1928575038e) (w 0x742a2871d0392 0x1d6c00b87bb09ea 0x10342ad4017818e 0xe3c43d8920838f)) (q (w 0x5c63683930f9e 0xd1601d80c70eb6 0xd144218aa71211 0x1c9c03c820f1002) (w 0x126c00e420f8076 0x1d6c10780e91002 0x160c0a9420f818e 0xd1610787ba82a7))) (q (q (w 0xbcc1bb865f05b9 0x3a43708315047e 0x20943c287bb195e 0x1bf403187e30312) (w 0x126c25688010ff6 0x1d6c00b873f0162 0x20ca16ec345018e 0x1f8c63386670446)) (q (w 0x1d6c636880f02a6 0x136433380e10fc6 0x31c16e803b0996 0xf2c5694153802e) (w 0x73c3dd8a270dbe 0x31c3ad81c502a6 0x7161c68d5682a7 0x7160e2845b00f1))))) (q (q (q (w 0x1f8c3dd8c6704a1 0x5c0a9871d038a 0xd1401d80c70eb6 0x54e36e880e802f) (w 0x54c40d41c58076 0xb8c178860c839f 0x22f216ec731193a 0x2d5403682dd0592)) (q (w 0x1cfc1a08ce7019e 0x6343f1871d0dfa 0x73c0cc8193032e 0x1d6c00b881b0076) (w 0x2fc2c842dd818e 0x7bc01c8d490182 0xd1652586fc85e7 0x2f46a48ab51385))) (q (w 0xb8c187831f09fa 0xd141798731193a 0x18439f81c1019e 0x203c00b881b05ba) (w 0xc7e063875b0076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,131956496031856),(13,15704416366),(14,1013393482733314071),(15,1121525515335147634),(16,1425454),(18,72544072554542733112434800),(19,8670956108524597166144),(20,67),(21,10268098593),(22,132503634829457),(23,1080951331609247855),(24,132506923172013),(25,75264524655623513480536238),(27,55616823422429918951276679),(29,131956093378672),(33,166075409194569127064610619286742699819025),(34,737845512785097024938428432422),(35,166076904860040403977992385416869901115438),(37,55919313131750608111542412),(39,14362820694),(40,7822311287950268309643),(44,16711630971),(46,129208120172658),(48,53332421107741),(49,123709823656089),(51,13758505099),(52,507612241893141447603477659787),(57,1121528813870399654),(60,999534),(61,117658348617751),(64,15101296673),(65,6494042131851751071879),(75,1085497818096607385),(76,1121528814138736793),(77,1116998273389240488),(80,123706937647249),(82,1085491218207735953),(84,6973661979718022447240),(89,1115163858426797981200869962527956486406094854),(90,1116978477213294620),(91,8117414157133615882380),(92,8855306451825036828784),(93,1013431425616298014),(99,131952066846832),(101,8855450585155188441199),(102,1121528814138736845),(104,909366),(105,8117409665079062012051),(108,7084387480707046834209),(109,121508719665298),(112,105563720744993),(114,117570471193471488694116358),(123,968361341193633816),(124,86871553228939),(125,72542411870112066520211481),(130,8188207151),(131,7121204408760111603852),(132,442401),(133,15100780598),(135,66497414039868364532359308),(141,8043618172539943247899),(142,58829979475997),(143,129208120082546),(154,4243142982560129671193),(156,702645114417717281),(158,1040455773166354566),(159,131953945608222),(160,596754805902741702082668199969),(161,66499000662538279307149450),(162,4462669911486872350414054800654482),(163,810742502202212376),(165,4462669911486872350414054800588938),(168,8301899611169641209886),(169,1080983764853334048),(170,14630633526),(173,8265006138415116664865),(175,901211),(184,130307900334278),(185,1085491216999776401),(186,1121528814138876129),(187,136904298963101),(188,1058472921126355058),(189,1040451924875460755),(190,9187564045425672831090),(192,8080637785666051260531),(207,711654513232846881),(209,1008911880117420065),(212,1008911879848984609),(215,8855419003328787046422),(216,5866771763054372855950),(218,716157013416132753),(220,1035951066040360999),(221,963857191877140562),(226,1080944732190548000),(227,1053969319686619251),(229,869298093518168209),(230,1022373744959938598),(231,1080987070501879840),(232,132506990420113),(238,91819019944070),(239,94018043199622),(240,1080993112984207494),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(249,8153978844570387439647),(254,10847144907794660253702),(255,9187537021625127215218),(256,517967289569173526),(257,1040455773166362759),(258,95668787273862),(259,132506251894929),(260,9150666030031139471392),(261,901179),(263,8855450546118566215735),(264,986406526230118547),(265,36876406962359739313782833),(266,14429708423),(272,127006882013353),(273,36876333157366297119916058),(275,128102769434758),(277,128653062004760),(278,15772377230),(280,1044962118283747350),(281,128658296496230),(282,74961665952865759953879190),(283,15052993577442286829634),(286,8892389092256384262289),(287,35738154893344),(288,102265185591326),(289,131956831371311),(290,129207046291609),(291,837765199746654346),(292,8855419042361449373723),(293,391858252256043039),(296,292766964819157017),(297,549499081882705946),(298,15704375350),(300,136352327991353),(301,4501496479333822644269),(303,864778000075456545),(304,1523766),(305,136905372278830),(306,136905372786861),(307,8264929558523847909407),(310,8301755495431609131150),(312,1008911879848075288),(313,3357600187829664874527),(316,136904298463389),(317,58033826439365945212018721),(318,711652313672458273),(321,123151409659936),(322,102265051373596),(323,1085496716571394186),(324,1080993118353334442),(325,8892371099848241635471),(326,11879440430),(327,129208120172697),(328,127006948122655),(331,1040451924003102874),(334,517949695235383322),(335,15704932475),(336,9150643533480057020530),(339,4243188036149193433119),(341,123616834470152191827386402),(345,131953878458422),(349,1062978720179241074),(351,123709487775768),(355,1116998270368292880),(360,8121114728),(365,2312442299146564760276648040136722),(366,1121528258476523632),(368,102816485367922),(369,99517816004722),(370,8855279390090064306209),(371,102266662445202),(372,102266662445171),(373,98968060182643),(374,942190),(375,120410953375858),(376,136905640812658),(377,614073876308957535469833429106),(378,1121528812595151024),(379,2495035989034939175332391986462742),(385,12952453150),(386,8670960626971792859293),(388,891808394335355014),(390,66499000662499239999717418),(393,34760712756848120325087279),(399,4868308201550675017433238341566576),(400,123617129618052973334986786),(404,581901642268941527355403157560),(409,9150296712868308394014),(410,1058466323385000050),(417,1121530463406276722),(419,136351858401432),(421,16175046832),(424,118211728687243),(427,4206294548001438785567),(430,132506923409584),(431,1121520566324584562),(442,74961555222847426533671026),(452,8670987640871700512906),(463,74962034905763282190336152),(464,8302030238648714027038),(465,716158662482206859),(466,35738154827808),(467,35737886392352),(469,124258908258418),(470,134154512908402),(472,129208120270962),(473,292764214899236889),(475,1058472920253817031),(476,8671010166566418759794),(477,1058472920454905970),(478,9150643533478043730034),(479,614090799536235486981126357023),(480,119860928594035),(486,1468229558448218118),(487,69820004526785198222139414),(489,136355146326136),(490,292766964282286097),(494,1080990919330291865),(497,136355885252723),(498,19940712121438404135620792215157440546),(499,9150449835258994761792),(502,842271545871089778),(504,66800678634040638034854036),(505,8855301933380123099169),(507,74960485050441682538389526),(508,549489187284803613),(514,981890278393118752),(517,8486416584904092278831),(518,15705333875),(519,128657693171867),(523,1022433122078056498),(530,124808731189362),(537,8523413684425008275478),(538,6510215200),(539,15771885707),(540,1058470171944370350),(541,1753174),(545,12470404365078758055954),(546,12470512453668838203410),(547,98416425255046),(548,118211795902578),(549,6510313504),(550,120410819158130),(551,302083666120538366661034770463),(552,117112149532786),(553,8121122872),(555,118211661160562),(556,120410684416114),(559,8188207211),(560,981902926334189683),(562,1058472916428152946),(563,15100805262),(564,66528238960696),(566,527426233476221922196874985610),(567,124259109585010),(569,131957100691578),(570,8117526762517664342156),(572,123709488111773),(573,102264246067216),(574,8892384612849569972439),(575,554653356893645958917896003613),(576,5839142934),(577,5839044630),(578,67077457805372),(579,33550089823267360696696854),(580,1728663),(581,12483190894),(582,4169459615997977174063),(584,8265127751547974066200),(593,67077994807356),(594,53332488618016),(596,67077994676284),(599,517946396431867933),(600,9150593972442068058170),(601,123159665287320),(603,1121528263039909912),(605,34155733482338971839356953),(606,4464630029826665177143),(607,549489738181656650),(608,6567554351181762887706),(609,549489738181591066),(610,8670956050796142583839),(611,995413179554685074),(612,121510397894811),(613,131956025983086),(614,47833453879321),(615,66499000698567076326113426),(622,4280153592885766742048),(629,123314123386407213708361757),(636,136905641074802),(637,16711630958),(640,8265127745504016564378),(641,4464404830053214715921),(642,499952891126800416),(643,56826044448500371395133588),(644,517964540790104138),(645,123709756604576),(646,136904298946720),(648,8265127720761850642528),(649,8188157999),(650,127008022716561),(651,508942495779250208),(652,63779392684092),(653,986406529451376754),(654,15436898419),(655,4243161012352741466143),(658,1017933926604423282),(659,194620672491619),(660,4243043903368260214809),(661,35738087784496),(662,53331682918431),(663,15705358563),(664,9150643533480191475826),(665,1058473471284658290),(666,414381198463688735),(672,132506722214088),(676,129206173704365),(678,1058470170803470504),(679,132506721837201),(680,129207784661131),(681,66528238559257),(682,131957099806823),(683,4888642616120402971246338002583697),(688,1121528811319795827),(689,124259646742642),(690,8633940996796946661425),(691,1013430327044579443),(692,1008889883777048600),(693,7718420571),(696,1058472919313989746),(697,7489927596308710514775),(698,72542411883648703992881174),(700,1121516717832618137),(701,1085494518957547689),(703,8117553798412502646899),(708,549502933461901371),(710,1017928976990093426),(714,14430052505),(718,968390481808711825),(719,1017933926738837618),(724,129204025663563),(725,9187564043223227007144),(726,986399381619105906),(729,1058458625931321514),(730,13355376662),(731,8670983144970533838963),(739,14610325770566240092206),(741,9150593953747551846433),(742,1044962122311016622),(744,71032730740493125799075890),(745,4464621025926280839200),(746,1022377595532795942),(747,15168348274),(749,5903674262249538699403),(755,1085495068377850032),(756,72543814183016161840848928),(758,1044962122310992040),(764,990912325082046578),(765,53332488708128),(766,1017933926738903154),(768,292764215570333721),(770,9003029039695694815346),(771,292766414593564689),(775,14832738502),(777,1121520566325100658),(778,13724918087124272185396),(779,68312389324379838768627766),(780,7382720571),(781,7382851643),(782,136904298438801),(783,1080930438875078768),(784,111611974123661),(788,302075505649895039029590835222),(789,1049459124130234482),(790,986406526230118514),(791,7181131823),(792,8338910223695174844530),(793,1058472919582457970),(799,8892371099849449701553),(800,4243192539750297198647),(802,8633760840166997958711),(805,9150566911257120268310),(807,8892109854235006476430),(808,1080950779638833182),(809,1035933475599286319),(811,7121294485151041167390),(812,9150296665039216836638),(813,991333),(816,1080988716816547951),(818,292764765259030545),(820,5829873750960857423900),(821,33248670020594948546748430),(822,4243188036148857888799),(823,12483256435),(824,1058469622188793970),(825,59379802398749),(826,8080642265625910141042),(827,1121517817948725405),(828,8301899610619080089631),(829,698121168188039223),(830,36574249294429077987876919),(831,4169256924873861881881),(832,4501514514073699942432),(833,247607957310063223079140941863),(834,1067473522573025395),(835,120410952581174),(836,1085494517279613073),(837,14315123789751604543522),(838,15089887040847405711394),(839,1116972981198831730),(840,14499591230488700059682),(841,14647165183078376472610),(842,129207784300683),(843,3187043),(844,3187015),(845,120960977158283),(846,3186983),(848,14905428604010761609222),(849,11031603344631304355874),(850,262473513392659557448776220682),(851,837756400364838942),(852,71032472414028946530689139),(853,508942495175229478),(854,14315123807345938333762),(857,3318099),(858,14942313105852063088706),(859,15052993570294320398402),(860,711649014735487006),(861,124255217016946),(862,990912328974811250),(863,3187027),(864,1035908187906162790),(865,864777997994369054),(866,1080944184179867760),(867,8043744285425212391538),(869,1085496717980950733),(870,292764215570325529),(871,277331515939561726010775109666),(872,616562451916671906465533198450),(873,58034195383254618657792033),(874,1116972981198831736),(875,66196068168295132548989075),(877,1053922586415644778),(878,6510305312),(879,47833453879327),(880,292766415130451997),(881,594269254159224477484390285342),(882,1058473471284396146),(883,4243165518152532975642),(884,123709756276893),(889,59379802447931),(895,1121523863517569138),(897,1008911880117485601),(899,136353804820632),(905,8188207207),(911,6567554350629926445082),(914,1035951074228092960),(915,14630740083),(916,15704481907),(920,869298643206906003),(921,1085464275340656696),(928,56826413324833400894414988),(930,517963990765395997),(931,15101141145),(936,119857371529246),(944,103916332540050),(946,80273610948662),(947,837749804301860922),(949,4280144583487153201202),(951,4206294548001774329887),(952,16175136817),(953,9150639008432972496928),(955,981864992377716826),(959,97311141593120),(961,8892199937224012447774),(963,132506856521931),(964,9530171414),(965,1008893188151312417),(967,544998783340437529),(968,128658296487983),(969,127008022683795),(970,1058472916629209118),(972,1810574),(973,127008760782983),(974,136354610167922),(975,8634085138373972074527),(976,15637356600),(977,53332421386272),(979,14630674542),(980,8265123235304366096417),(984,986406525491798130),(990,134698362437692),(994,8634085111984552419361),(1000,7121235930108675588232),(1003,5903674260600472608903),(1010,1117025214444388494),(1019,925803),(1022,11677851755),(1025,1080992568060010586),(1026,8043645194137707954209),(1032,131957099716662),(1038,14831853600),(1043,1085495057907671072),(1047,8633787881006215995425),(1050,67707889543628763849252897),(1052,131957100232826),(1054,123151476768800),(1055,8634085138376321482785),(1056,1080969473349263407),(1057,131956831797359),(1058,4058499894839557218321),(1059,130300316123196),(1061,9150621011627119288416),(1062,8188125231),(1063,136354475909272),(1064,13557424273),(1065,508942495779127313),(1066,544998783340470301),(1067,8264979067335235330075),(1068,8265006138415385100321),(1069,14430077081),(1070,10671218795),(1071,644071375254192175),(1072,869296444452053131),(1073,74962256118040382444666910),(1074,8486484160886587252763),(1075,942134),(1076,14362001441),(1077,544971292731129894),(1078,129207382008018),(1079,864778000343957537),(1080,1040455772025380998),(1082,1053928081825964123),(1083,4464621008333423632416),(1086,1085497268072095913),(1087,4464630029828477116471),(1088,128657491705979),(1090,15503794342),(1091,123708816752797),(1092,91812912316438),(1093,1116998273186873401),(1094,1008911880251637793),(1095,67705232996282978609143839),(1096,136355885326521),(1097,1085466478256726191),(1098,67707778687504694805348448),(1099,123709756268701),(1100,102266997989522),(1101,8486511167094544711713),(1103,12952387614),(1104,1080987064059297839),(1105,1013406134164463761),(1107,15100780697),(1108,436899197137412127),(1109,14631256187),(1110,864771402066083904),(1111,1008886590141939808),(1112,8302016705859666804881),(1113,15503909066),(1115,15503450247),(1116,127558852731046),(1117,4169256924873861890073),(1119,11677941867),(1120,968360241816281229),(1121,517946946456272922),(1122,5903647237352904048780),(1123,517946396431925270),(1124,106110456291358),(1125,123709890977945),(1126,1117015865775882297),(1127,8264852999535111446558),(1128,14160683030),(1129,8634085138375918829601),(1130,864778549428609088),(1131,6510092317),(1132,8265123215508592926751),(1133,74959267578856266007511130),(1134,1008911880251703329),(1135,63229502382127),(1136,123709756219537),(1137,11677941873),(1138,8486511185786510819361),(1139,1013426477814300832),(1140,720663361889681547),(1141,9150287701274698194977),(1142,1080992564033478686),(1143,14698004619),(1144,136349642924089),(1145,1053928081825734717),(1146,990912328974835826),(1147,13691215987),(1148,71032730726999372837544074),(1149,1049465171377447046),(1150,1040455772025503878),(1151,1058470171004756141),(1153,16174620839),(1155,132505983942832),(1156,131957100232815),(1157,1053965465556877359),(1158,1053965469784858720),(1159,66528171450393),(1160,129206173802669),(1161,8121114680),(1162,15503310983),(1163,35737886261277),(1164,8670987639222433071242),(1165,481917598876016666),(1166,67706930105748257946779681),(1167,128101225758776),(1168,517946946456313882),(1169,1117025214175879373),(1170,105565599793213),(1171,70728027169676516144496746),(1172,136352328261805),(1173,7084382987553988771984),(1174,1035947767102824487),(1175,126458200121478),(1176,4243160997508596293663),(1177,36876702119272116109369376),(1178,120410282180750),(1179,8301953654365170565153),(1180,8486150854382591680561),(1181,67706930159792552986853409),(1182,1035914783902015518),(1183,837748149664858128),(1184,1116979576859156510),(1185,15705260155),(1186,455612715245090992391564951686),(1187,9150639008432972570679),(1188,7084234334675854352448),(1189,67706930159792553322397729),(1190,7121289988699447361689),(1191,1237127),(1192,4501298320399858393117),(1193,66528171671602),(1194,1053968771675185248),(1195,544983387358937113),(1196,8855274888140710928435),(1197,66496713050082214595928203),(1198,770182610516664346),(1199,75264524642039038728437792),(1200,98410049232918),(1201,136904298733725),(1202,8855301908088200896543),(1203,1116976274834137143),(1204,8855220860884947009568),(1205,1121528814071767261),(1206,463901551636111382),(1207,15704997998),(1208,1008911880251736097),(1209,4501523500381562552346),(1210,1053941280395296874),(1211,129207784546474),(1212,129207784136843),(1213,129207314727054),(1214,8043744292018456100886),(1215,128653464551454),(1216,127008761372838),(1217,15503909006),(1218,69520318880206196908089375),(1219,508942495175147549),(1220,1117012562409168989),(1221,7563957791726800871560),(1222,950307354829053983),(1223,414381199000559647),(1225,986406529451647123),(1226,463901001410535438),(1227,901227),(1228,544965794837291033),(1229,517946396499173398),(1231,1117025214511456471),(1232,80274080784414),(1233,92369178402950),(1234,128658297012271),(1235,1008926173902381086),(1236,1053965470590156896),(1237,1080987063321100335),(1238,837768498281513018),(1239,136904701657289),(1240,4280162600086766542898),(1241,129207314825370),(1242,950310105017442335),(1244,810742502202261534),(1246,1117015867520909344),(1247,8043645193034236903457),(1248,1117025214578606280),(1250,3800421123141765816351),(1251,8043618172539943665722),(1252,1080990369036755034),(1254,14631256174),(1255,4464575984431777832985),(1256,66498041229166870657138828),(1257,12483256374),(1258,67705675727151245697269793),(1259,13557260427),(1260,118211728736455),(1261,123709890977992),(1262,15101255884),(1263,1053947878404112448),(1264,8670987621623938113618),(1265,126456320450662),(1266,118211594076295),(1267,13557424287),(1268,14430060745),(1269,8264979093721299820575),(1270,16711950540),(1271,123708481200285),(1272,120409946300555),(1273,968379483605401633),(1274,123709890978007),(1275,131956831797370),(1276,136355080093864),(1277,62128916791313),(1278,891800697821118603),(1280,131956831903866),(1281,15772377286),(1282,118211594494102),(1283,15772377292),(1284,12885901422),(1285,136905372827879),(1286,6862900447730471485473),(1287,35738087735322),(1288,123709823656081),(1289,98968060395688),(1290,8043492068447883051041),(1291,123159932485664),(1292,544971293066715168),(1293,1053965469784948832),(1294,67077793128495),(1295,1080992568463278176),(1297,136905372786864),(1298,11879637135),(1299,15101165721),(1300,106108710928407),(1301,1085434035012108313),(1302,132506856521949),(1303,8188182593),(1304,711654513233231905),(1305,127008023134358),(1306,53332421459994),(1307,783713204232380446),(1308,1269899),(1310,15772262542),(1311,13288857745),(1312,127008761045127),(1313,876647),(1316,1121528812594897041),(1317,53332421107729),(1318,66528171753532),(1319,1085494518219145369),(1320,72543592795042589885022240),(1321,123705595469969),(1322,111056513548310),(1323,32438948716573),(1324,136905372786903),(1325,1085496718316552306),(1326,55616491349509745386070151),(1327,508942496047685664),(1328,127007150432391),(1329,132506923622514),(1331,13490184327),(1333,129208053055693),(1334,127006881923171),(1336,117269494144196338226946082),(1337,72846451587902579642974322),(1339,549474892626935850),(1341,1008926175781675104),(1342,15101239456),(1343,50031738896413),(1344,129206375014545),(1345,869296444452053127),(1346,1053969321029198028),(1347,4501415417289309044767),(1348,1654919),(1349,118211594502279),(1351,119861130453138),(1355,1080992565912526906),(1356,72845935015996678770720913),(1358,136904634540251),(1361,132506654736553),(1362,544971292999606304),(1363,129208120254679),(1366,4501415414540529909791),(1369,75264524655622965469823188),(1370,136354475983053),(1372,391843957598208031),(1374,986403780672577675),(1375,1080993118353596618),(1377,124802153930826),(1378,67078330368097),(1381,544999333096251417),(1383,1080990367291924544),(1386,8633630217082751082527),(1391,80274080784438),(1392,126458535788749),(1393,128657491853510),(1395,132506856521932),(1397,120960977551507),(1398,6420178591613864501382),(1400,9150593972440189042721),(1401,123709487816849),(1403,13288988817),(1408,132506923581645),(1409,1053947878404218944),(1411,123709823377553),(1413,1085496717980590253),(1414,108863329386635),(1415,66528171925607),(1416,127007821758663),(1418,544971292999614496),(1419,35738087718944),(1420,50033282244637),(1421,711654512695975969),(1424,990912328102027403),(1425,63228026216470),(1426,106994436563929452900040754),(1427,132506721984657),(1430,869298643206905995),(1431,4501523517975896342554),(1433,66526963695648),(1437,9150296692530564882462),(1438,127008291610829),(1439,63475173277808086433841299),(1442,14698463371),(1443,8043645190834743615543),(1445,14429593735),(1446,436884901741330463),(1447,132506856513737),(1448,1121528813870096557),(1450,16711778457),(1451,121510733349021),(1452,1121528813870399662),(1454,16711868620),(1456,8043645194136902647841),(1458,66528238903352),(1459,132506923385005),(1460,75264524642039038728429600),(1461,436899196600541215),(1463,1085496717511073962),(1464,990912328639144093),(1465,15436792010),(1468,47455983803686217311174796),(1469,864778000343892001),(1470,11745288327),(1472,127558852821207),(1473,63228026216518),(1475,1121525515268309145),(1476,15705055355),(1477,1085496716437094571),(1478,8892393559564879331360),(1480,15503802569),(1481,986399382491603098),(1482,1013397887357427847),(1483,1581102),(1485,15772434571),(1486,129208120205527),(1488,95668787273871),(1489,129207314538641),(1490,127008761372846),(1491,14832722120),(1492,15772262598),(1493,914280756094951453),(1494,544998782937817117),(1497,5239424806121670066202),(1500,7121168378859754864656),(1501,8707921672960638042284),(1502,517963990765592607),(1503,1080993118353195178),(1504,1116991675178483832),(1505,409872651033993247),(1507,124806650757288),(1510,1117012564825276509),(1511,136347294523446),(1515,792727004046802990),(1516,9150296692529155244062),(1517,13557293201),(1518,1058472370967855304),(1520,8855148809891133005857),(1521,1040418382992457758),(1522,127004197216286),(1523,544998784414605372),(1524,508942495779119121),(1525,1013430325567799329),(1526,15772377289),(1527,128658296397871),(1528,7932964726946336424000),(1529,74961444308155115078303774),(1530,4058499894839288782865),(1535,1302574),(1536,1008905284121591904),(1537,544755279439118145865691332752),(1539,7896044219949998620695),(1541,1531950),(1542,810742502202146832),(1544,1117019159478525991),(1545,508942495980576800),(1547,128657893843040),(1549,391843957598109727),(1556,8486213926217247629345),(1559,136905372278929),(1560,15704481846),(1562,914281307998478367),(1564,711652309847171095),(1565,1085496717980688557),(1566,123157785567328),(1567,15503335559),(1568,129207382007955),(1569,132506923409578),(1571,1062978719844040904),(1572,15772377223),(1573,1008911875754688544),(1574,32989308665882),(1575,1008926176183844896),(1576,1085497256930926624),(1577,132506252083360),(1579,109407246106646),(1580,4501523518525920698442),(1581,8264852999535111446559),(1582,109409125228631),(1583,35738087784480),(1585,981863890114289680),(1586,16645005492),(1587,1080949679992610877),(1588,14630740022),(1591,981868287690530839),(1592,9150296712871999447073),(1596,981902372550991895),(1598,4243142982560129671199),(1600,981886983952621703),(1602,131953878589552),(1603,544751652587908354480348020884),(1604,74054565611136138632970388),(1605,55617266144289887205113992),(1606,132506654679185),(1607,4464503914743111925791),(1608,9150422813657874776121),(1609,69521130730605173451858054),(1610,131957099815024),(1611,131956026073200),(1612,119859653337152),(1613,810742502202245148),(1615,1053962166686457949),(1619,1116998271307816990),(1621,864793391291850816),(1622,111606940524570),(1623,1117024661869035577),(1624,6862891410292029530143),(1625,48362678168397189192204428),(1626,105565599522880),(1627,1117021362931589240),(1628,1053944577990287390),(1632,15704998011),(1635,128653464657950),(1636,65893541556477994853998625),(1638,119856432111632),(1639,126458467934310),(1640,1008893188419747873),(1641,981890284366184512),(1642,5829873738865827004446),(1644,981886983549706264),(1645,119859250683958),(1646,981883686357368922),(1647,1008902534402867233),(1648,1116978477548707933),(1649,869293696008462448),(1651,869295894763380881),(1654,8043649714780571410522),(1656,9187559540726467059880),(1658,8892384612849033076912),(1659,72846414748459278966202513),(1661,1117024664487215319),(1662,7121285486749087408273),(1665,132506654875817),(1666,67706929880521541763194905),(1667,8855139778499065561119),(1668,8670987639219748421766),(1669,7121285486749087408281),(1673,981886983012835344),(1674,9150598488137263218840),(1675,8043492068451037167649),(1676,1080990366889271354),(1677,8855148809893817745441),(1678,67706967192906584519057504),(1679,66496823744058005826723980),(1680,127008291586190),(1681,64986551913254707258335368),(1683,1053968769125048378),(1684,1053968771272532058),(1688,123159933050976),(1689,851247403742085146),(1690,1080990369439408224),(1691,129207313866835),(1692,1080966173405634672),(1693,1053965470590263392),(1694,981871590654828571),(1695,64987511238522682488291475),(1696,1117024664419237999),(1698,1035947769317416999),(1699,15771771019),(1701,56825306493165181198278796),(1702,119857371635742),(1703,981890284366291008),(1704,8486367051903113371681),(1708,105565599416384),(1709,136351925100664),(1710,1053968769527701568),(1711,8634112134683976319087),(1713,102264782938136),(1714,864776896872423488),(1715,1053968767246000158),(1717,106115355336734),(1718,995407124186488863),(1719,123709756276889),(1723,12885803099),(1725,119859653230656),(1726,12885803067),(1727,14832738439),(1729,569518310358074453935916441632),(1730,119856968982552),(1731,15839617163),(1732,7584145499),(1733,111056513327135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25141da80bd0a0d 0xc7c0f68ce7070e 0x1cfc0e080cf000e 0x203c00b881b00c2) (w 0xc7e063875b0076 0xd161d684770c45 0x5b40b180c3018a 0x1b740cb86fd00d6)) (q (w 0xcf419b80b90e62 0x1cfc06781c1063e 0x5c40d82dd00c2 0x31c3ad803b101e) (w 0x1f8c0cc86dc80c3 0xb760c986dc8383 0x203c0e080610e3a 0x206c063875b0076))) (q (q (w 0x71440d4061802e 0x21444fb41c1802e 0x325c05b8ba71466 0x1bf4036803b140a) (w 0x115c076885b032e 0x1cfc0c9871d00c2 0x206c063875b031a 0x7160e08185002e)) (q (w 0xe1c39880b905e5 0x1c7437e873f038a 0x64c0cb818d0fc6 0x31c3ad81c10332) (w 0x12da05cc0171036 0x203c03080b905ba 0x206c063875b0076 0x115c69f4061802e)))) (q (q (q (w 0x70601486b48173 0x1ada0e2c0290d59 0xa400142dd8052 0x8de01482368007) (w 0x1a0a072c02901c9 0xa427542f38052 0xa601480b2863f 0x134a059c39713ed)) (q (w 0x6641bbc2ef103a 0x4040a7844a88b7 0x66419280df04a2 0x4cc46b873e8203) (w 0x206c1c687e308b6 0x23d44ee413f827e 0x4fc22dc9f5029f 0x4fc64b8a00827f))) (q (q (w 0x206c17287e288ef 0x325c0128a0085cb 0x198403c4025827e 0x9409f8c97027a) (w 0x234362402588ee 0x961c98024827f 0x316a016c3930059 0x5bc08d439382de)) (q (w 0x3e600580f88237 0x14ba1c9c393119d 0xf0451944778c7e 0x12de1e88b0c8783) (w 0x2dea275c3d71689 0x21ba27ac88d0cf2 0x6144b88b7b1146 0x141e04688ee89fb))))) (q (q (q (q (w 0x231a2a2c8ed00f1 0x2a9441b455b81d2 0x161e3dc87e10f9a 0x1cf2215c92f0855) (w 0x1ee43e68759095e 0x1449744af8ffa 0x9040cb8c3c8b1f 0x163c5a2459188f6)) (q (w 0x165e46580628b1f 0x12de28384b713b5 0x23bc045840909aa 0x33445c889f08b33) (w 0x1fc204858f0b32 0x1e422c7c8ef0116 0x19bc275851d0872 0x2c002894b071a))) (q (q (w 0x23bc04585070042 0x163e204858f0a36 0x148427984f1126d 0x22c03f81850b1e) (w 0x12ac0dd458f91de 0x1a6c4ed843d0876 0x26920ddc8ef0116 0x10240dd8abd1366)) (q (w 0x1a6c25b85070042 0x276c4f488ef0116 0x6a0ddc4090d36 0x22cc28e855117de) (w 0x141c01084090a36 0xf2c125883c8957 0x10ec0dd858f0852 0x135426c843d0956)))) (q (q (q (w 0x25fa0ddc40909ae 0x22c28381bb146e 0x12ac005818111de 0x107c50341bb8812) (w 0x13540dd80550b42 0x1ee20ddc40911de 0x275c0dd42b38566 0x310468441bb8812)) (q (w 0x2bac0dd81e30376 0x12ae17784d28813 0xa1a25bc9790305 0xc52143c5af1b0e) (w 0xc9c26ac4530bde 0x6de0db8d6e8a0f 0x1c722a8ccab00f1 0x6640c8881b14a6))) (q (q (w 0x1f8c3ad8be107e6 0xc9406f85748b1f 0x2ae44c1804e8aeb 0x20b22ccc7cf05b2) (w 0x34e420683dd0aaa 0x2ae402785750e3a 0x12121eec7cf05b2 0x1022129c37104a6)) (q (w 0x15d66248555880e 0x337a2ecc5c30e36 0x17ae07f850f072e 0x25043af832d0e65) (w 0x226c16781091446 0x237451b878b0eb6 0x842e285bf01fe 0x64c2f583910bdf)))))) (q (q (q (q (q (w 0x155c3ef45ff8a1e 0x17fc38187e311a6 0x1ff40d580ff030a 0x17bc01085c50b7e) (w 0x155e28781930bd6 0x17bc2ab83910351 0x143c07f81930bd6 0x1bf40cb875a8aaf)) (q (w 0x2f464483e28bd7 0x111c44782a1061e 0xcdc4a280f90912 0x1e2c0c2838501aa) (w 0xcdc19e8c0c87c7 0x250448f85e0888f 0x26e42f0c75f0b62 0xc6c19b8341075e))) (q (q (w 0x28dc3fe87590f16 0x58a2f7c391071e 0x1ae462180bd00e2 0x3544a280f9048e) (w 0x17bc1da82c50f06 0x1d643c5838d030a 0xe4432b838f0ffa 0x300c4a783f08bdf)) (q (w 0x91c06a8c430bff 0x141da82c50f06 0x2a0c1d785e0800b 0x17bc002831b0682) (w 0x1d643c581850cae 0xe4451b838d0ffa 0xd8c2514005871e 0x15844a085a5076a)))) (q (q (q (w 0x14165887d067a 0x199c0c28a370eae 0x842e283910f16 0x340c37c4005871e) (w 0x17861c780210b8a 0x17be1c383851819 0x152c1848ba90bfd 0xf8a184c5dd1776)) (q (w 0x16bc2c98b551512 0x35418485ed0bbe 0x6141da82c5181a 0x111a184c5ef0f16) (w 0x178418483af0062 0x140cb86fb0df2 0x1e2c2df85c50bd6 0xe441c680210ffa))) (q (q (w 0x2c6a002c50f071e 0x2ffa002c0050722 0xebe3f183098b7e 0xebc0d683090df9) (w 0xc262878005111a 0x21c21d7c3971119 0x17921f1c39511f2 0x109c2a58b671256)) (q (w 0x59c495834a888f 0x15642b6809b1252 0x26e1028945088e 0x11b41e489031109) (w 0xba412380c91886 0xf8c04d81ef03da 0x494067818314c6 0x3261ca801101d6))))) (q (q (q (q (w 0x7b629186410761 0xebc3fe84370df5 0x8162878005111a 0x1be410288b70191) (w 0x843fe85c50df6 0x155c1388185075e 0x143c00281a3111a 0x19043ec40c98612)) (q (w 0x23c10a86a910d2 0x88455142058f82 0x49406781830136 0xec4291820503c6) (w 0x6144fe83970212 0x22341ca81a3111a 0x45410f8aa2840b 0x33c0c1809b088e))) (q (q (w 0x22340d18397024a 0x176a04dc3db030a 0xf6c04d88ad11aa 0x68c4468185040a) (w 0x22e04584b68137 0x22b409283e30305 0x6141cb83db0116 0x22c45b88708117)) (q (w 0x22e0d1888d0136 0x26e1cb85c50041 0x21743f042058fbe 0x3ac21b88ac8443) (w 0x814110808b01de 0x223418480c9035a 0x155c287800504e2 0x3261d8858c8117)))) (q (q (q (w 0x203c1fa8b2f023d 0x25ec218811710d2 0x1b141ed87d710b6 0x842df80c71a8e) (w 0x21c51e8667072e 0x143c2ab8271030a 0x199c59740c78116 0x3ac0da811708ca)) (q (w 0x9c46a389bf0da6 0x8b445b850f0aae 0x21a4043842d07ea 0x3be0458a3f07ae) (w 0x1a3a102c0eb0361 0x1ddc0f385ab1706 0x3bc327820503d6 0x8b41e583d710d2))) (q (q (w 0x31c6a388b7147e 0x9c40458185010e 0x1d6a063c50f0aae 0x6643a540ef92ca) (w 0x2f1c2a642218f82 0xc264ac87ba85d3 0x1c321a5c2d91331 0x1f021d7c7d31596)) (q (w 0x22321f1c7d90246 0x225215ac2b7056a 0x32c43a542b781da 0xdfc498870c886f) (w 0xe34120444786c6 0x64c2ab846d80f2 0x12de2ab80788327 0x2ba0c9c3910325))))))) (q (q (q (q (q (q (w 0x122a2a6cb4b1346 0xc438e458d8692 0x1c34289871b11be 0x99c1c682c30042) (w 0x5022edc7270736 0x15840a38339070a 0xb2419f83b48bbb 0xe3446f870c867f)) (q (w 0x177438e838f0042 0x176e382878b0bb6 0x7c2eec5130e35 0x1640a0849d0afa) (w 0xe3419c83850dfe 0x12440cf85db03de 0x1276010850f0326 0xe341b183570e19))) (q (q (w 0xe3c24e8147067e 0x1c143c58715030a 0x64c248819f0bb6 0x41438e41478a1e) (w 0x8402c84931492 0xe6c0a38267071a 0x64c382850f0f16 0x99e1a38ce6828f)) (q (w 0x171438d83bb0e31 0x336219fc0210ffa 0x143c0c98491071a 0xcfe19f8078868f) (w 0xc1e18382fd0759 0xe3c0c98347067d 0xd1e46f8b96867f 0x237c1cdc38d1419)))) (q (q (q (w 0x50415e871d0042 0x143c3c58185076a 0x4240cf8705088e 0x67e1a3833e8283) (w 0x1c74167860b0e65 0x50418d878b033e 0x1c540a38721067e 0xe6c0c9850f0922)) (q (w 0x51e00280788283 0x5020c9cd8500f1 0xafc38b41418722 0xb2c45989f8833f) (w 0x125c24c8541174e 0x1e219fc52118a6 0xbf617e890d053e 0x178c1eb81710279))) (q (q (w 0x171440d88171696 0x29ea0b8c0210b7e 0x163403c830705de 0xe141da82fd02e2) (w 0xe343e482671802 0xed46738d1c84cf 0x3004035854c85fb 0x61413382fd0672)) (q (w 0x26a2133c141071e 0x2062183c90d071a 0x50418343398a26 0x5c403c4307871e) (w 0xe3c0a08cfd187a 0x22e440b439b860e 0x6e418b44478b8a 0x111c2c686e50923))))) (q (q (q (q (w 0x124c1c687c88927 0xe6c18d8225042e 0x1d5406f8267060e 0xe440a0819f0212) (w 0x85e579838f0042 0x144a112c4910041 0x33c2133c8191a76 0xce446f86ff003e)) (q (w 0x424196881f00b2 0xe3c010881b033e 0x99a00fc1410f92 0x7c2c6822500ba) (w 0x37c2df838d0f92 0x2bcc3aa881b1802 0x85c16782c90586 0xe440a0819f0212))) (q (q (w 0x17b200fc38f0042 0x16fc10542178762 0x8941c6872c844b 0x7c0a0819f030e) (w 0x28420a0c38f0042 0xe4c0a084970176 0x1e20a0c391003e 0x2a644ee41879286)) (q (w 0x28440a08d1b059e 0xe440c2801f0726 0x28c423c878a803f 0x1cfa00fc391003e) (w 0x126c00f40b5816a 0x3cc07c81e68283 0x36c0ae810e844b 0x348c112811502ae)))) (q (q (q (w 0xb240e58039067a 0x2b206dc185003e 0x14c1da8145021a 0x1ac0b4814b016e) (w 0xed419b8cdd00a7 0xe1c029410d99da 0x136c17e83371802 0x61400f8141021a)) (q (w 0x5b2029c4d901b6 0x5b2086c06b0222 0x13641da88c10096 0x2f02025c01f030a) (w 0x10f425082d912a6 0x43c33d84d2821f 0xe1c5e389ad0bfa 0x14c0258363070a))) (q (q (w 0x36c00f810909b2 0x12845268bc08097 0xe141c38bc70bfa 0x12c06d801f06c6) (w 0x18bc21c86da80a7 0x8400489ad178e 0xcdc06d8861071e 0x7c0c28053076a)) (q (w 0x16545ab810c821f 0x14c1da801f021e 0x127c36b410d830a 0x7c029810d019e) (w 0x44c4c54053830a 0x61400f83b510b6 0x48c49884c0821b 0x263c4d6410f935a)))))) (q (q (q (q (q (w 0x33b43b0810e828b 0xe141c386570e62 0x12c029810d06c6 0x12e1c680db0212) (w 0x2da029c0f314b9 0x348c04f80a30f32 0x19451c81628147 0x35402980a303d6)) (q (w 0x237c2fe4053866e 0xeaa051cbc7135a 0x284c5e384db136a 0x30040518cdd11be) (w 0x14c4d68ce31372 0x61400f8141071a 0xaf401082c301b6 0x10f41d540538096))) (q (q (w 0x337426d88df028a 0x338c5e38c010146 0x195c3988761135a 0x84029837f070a) (w 0x36c02582bd0586 0x634600404b8282 0xeb2029cc9b1372 0x313416982d908ae)) (q (w 0x125408c83730c46 0xb0c1da83410212 0xe343e4801f030a 0x5c448640a3831a) (w 0x133c44883ac81b7 0x36c0af880705de 0x22641b98c4d05b2 0xe343e481190146)))) (q (q (q (w 0xd04084818d071e 0x72c02982c3076a 0x7c0c281410096 0xe34105872c8147) (w 0x20ba086c0a30096 0x16fc2e1873f0062 0x1cdc1c78021021a 0x72c02982c30146)) (q (w 0x28e0a0804b003e 0x16fc3ac80310eb5 0xb0c1c780210ffa 0x43612080788063) (w 0x14c051803108d9 0x12c0a0801f0396 0x14e2508bd88063 0x18b2051c38f146d))) (q (q (w 0xeb43b080c301da 0x1d4c25482ef0c12 0x28c087c36302be 0xdf412084ed00a6) (w 0x1d540188363003e 0x14e02587230282 0x14c051c38d0715 0xc2029c0310096)) (q (w 0x2062051c04b0146 0x11fc39b4145905e 0x9a416185e282af 0x1cfa0b4c0310146) (w 0x12c0c68437068e 0xc4051837d00a6 0x28c1be815702d2 0xd8c02581410212))))) (q (q (q (q (w 0xe2a051c0530062 0x5120abc0310096 0x212a0b4c7371236 0x201c2a3840116ba) (w 0x148c40b81b902be 0x5a448882890576 0x16fc0ab825d04d2 0x1f2408c838f0042)) (q (w 0x50402587371036 0x55e05180530062 0x151c2af84a10e85 0xd5c46c85fd0a46) (w 0x210c39d802103f6 0x7c08482bb071e 0x5120b4c18d0e7e 0x9a4142816908be))) (q (q (w 0x10dc1b1814104ba 0x55c1c5818d0e7e 0x28c02980310096 0x9a42f14053871a) (w 0xe2c02982cf0062 0xc60258031071a 0x12842f28a4f13f1 0xc400f82cf03de)) (q (w 0xbbc1ab88d880a7 0x63421b80b5075a 0x13b442a810e8147 0x1d54391874b0ebe) (w 0xeb41778806816b 0x1f2408c89210e3e 0x42405a80a30e6e 0x28e0a08363003e)))) (q (q (q (w 0x2d63ad818d0e7d 0x8405185bf01b6 0xc2c17f838f0942 0x12c0a08185076a) (w 0x14c00f8031066e 0x41405a881a8063 0xc415e802100a6 0x902018c04b0282)) (q (w 0xc41428c3d031a 0xc61c681410096 0x205c03c828f1219 0x1bdc03b8c3d132a) (w 0x8414c81090eaa 0xcdc1c283b5071a 0x5040188cd1030a 0x65c120404b803e))) (q (q (w 0x12c002807908f6 0x12e1c78031071a 0x3cc54180370011 0x3b407c89d4806f) (w 0x14e0a08031003e 0xed203bc38d1901 0x28e19e8115043e 0x3c037c06f10b5)) (q (w 0x1dc02989d50146 0x6140b3816d009a 0x5040188cd1003e 0x1884216404d8096) (w 0x24844f589a680ef 0x22c22340a3949a 0x30c05183ac816b 0x1dc0b28117018a)))))))) (q (q (q (q (q (q (q (w 0x2542508c650b96 0xd8c1c781090016 0x1341c3803706fe 0x12c0a0803119a2) (w 0x1e203bc185003e 0x2cb410c80a3816a 0x84113807713aa 0xdc1bf88ab071e)) (q (w 0xc4668804d070e 0x61400f804b0282 0x1dc1d4811480ef 0x1341c3803700a6) (w 0xc4668801f030a 0x2752026c04b0282 0x1de6688131025a 0x1dc4e886211725))) (q (q (w 0xea44a28115007a 0x6141c3803700a6 0x5040188cd1003e 0xda01ec04d0096) (w 0x59c0b6807700de 0x7c0c2804d007a 0x12c0a0803119a2 0xf624f8b56806f)) (q (w 0x5040188cd1003e 0x22ac051404d806e 0x87c1c78d0b0042 0x127c01f833d0432) (w 0xc4668801f044e 0x10b201fc04d0282 0x127c5d3838f15da 0xdc42d842102c6)))) (q (q (q (w 0xfc08a83a919a2 0x7c0a0803100a6 0x35fc42d403f830a 0xde00f8037007e) (w 0x300201fc1110769 0xb143c18c0d032e 0x344ea404d8596 0xf5c58640098012)) (q (w 0x14e01085c5102e 0x1745ce846113a9 0x17144868053102e 0x84004822500f2) (w 0x7c01b80cf071e 0x12c0a0803119a2 0x241c3803e8013 0x13401b8185028e))) (q (q (w 0x5040188cd10096 0xc41c68591003e 0x51c45040098282 0x504018838d0b22) (w 0x26004838f0042 0x2200fc5bf172d 0x322c17340098722 0x6b440b40319132)) (q (w 0x248201bc7df0df2 0x66c397403f924a 0x2372025c1390dde 0x205a026cb57093e) (w 0x8843e440539aa2 0xd404280a680df 0x25c442d806d030a 0x85424d8009111a))))) (q (q (q (q (w 0x28e579825e80ef 0x36e46e80b590de 0x1de10a800900ee 0x97c087c49b1119) (w 0x2bcc43741118012 0x220403c414191ba 0x51e6648a7a828b 0x55e22a812d09a1)) (q (w 0x1dc0ab8b211275 0x25c4026800912e2 0x100c42d404d8012 0x321a0abc00911ba) (w 0x34fc01e816705fe 0x55c49d80cf08aa 0x25c446e8077030a 0x4b449d403d8012))) (q (q (w 0x25c4026803d0262 0x126c01ec0770012 0x13601e80090146 0x28e43788e116f5) (w 0xf601e804d0012 0x13607a81370421 0x4e407ac9f5160d 0x3d437741378936)) (q (w 0x1cbc24d82bf0336 0x6143748009026e 0x9c407b81b481eb 0x22b40d681ab0022) (w 0x13403b8009115e 0x460dd803d01ea 0x3de09486d30a21 0x13407a80110276)))) (q (q (q (w 0x4603b8009007a 0xf600480870345 0x28f4297803f0d75 0x281424a83c90a2a) (w 0x68c42c803d0212 0x45c004870301e2 0x6d40088149018a 0x2438180f10346)) (q (w 0x60c02d842c807b 0x3c40d1803d00fa 0xf600481850e06 0x1e42e28515102d) (w 0x9c201fc3970042 0xfc00480f1096e 0x16e4268020807f 0x14540d883970d82))) (q (q (w 0x1dc043803f0746 0x87c020403f807a 0x347a020c0a70156 0x49c47440c5824a) (w 0x115c122840c826f 0xdc519813d07ae 0x240d48077132a 0x1d401581398042)) (q (w 0xa8c45781250306 0x8403b87db0dee 0x6a40788137072e 0x2102015c1850012) (w 0x1d409c8299120e 0x9ec0928183092a 0x8409b802b0212 0x3c403b8185072e)))))) (q (q (q (q (q (w 0x2102015c0090352 0x10b209cc2990bc6 0x22cc01b813910be 0x2474062841d0846) (w 0x4dc010810910b6 0x6a4078802b072e 0x240c2803d007e 0x221c025402b80ee)) (q (w 0x240c2849b057e 0xde01589dd0056 0x125c4ee841d0081 0x21c5ed8077030a) (w 0xae01b802b0936 0xde396818b0e95 0x1bea01ec20f0d89 0x206a01fcbe3032a))) (q (q (w 0x13e41d6404181de 0x224010404b8892 0x4de0168020818b 0x126c004805b00a5) (w 0x2c3c2c741398056 0x52c007830b0c0a 0x14bc01c82c1056a 0x2a0405380ab0f32)) (q (w 0x19c49d81390112 0x14c0088077030a 0x12541e4806d15e2 0x126c4b88111093e) (w 0x4440a0802b0012 0x1f9a008c02b0012 0x2406d40ab98e2 0x1d44ca80208223)))) (q (q (q (w 0x126425088dc8273 0x4600880090056 0x12541e484191165 0x1e4c0b2413b8022) (w 0x127c1e4813b00da 0x33c0088495030a 0x27cc0158009021e 0x82087c02b0012)) (q (w 0x43c4a5413b8582 0x24015849b00ee 0xac06d80111306 0x3d445540118012) (w 0x36e08880110057 0x2406d863d02b5 0x19d407b40db8022 0x1dc004804d0c5a))) (q (q (w 0x21c51e859c809b 0x12540268943106a 0x36c07880110012 0x4401580110cde) (w 0x13624d80da8057 0xac026863d00dd 0x2e2008c0090022 0x24ec1f6812b019e)) (q (w 0x25c446e801100ee 0x252c02f402b8012 0x44097800b00ee 0x22344b8802b00ca) (w 0xe040b1404d8012 0xe4053405f81aa 0x8ec02a800d0173 0x4bc446806500be))))) (q (q (q (q (w 0x2446e89710056 0x14206dc1850022 0x58c03480d713b2 0x15c05c800d0706) (w 0x19402f80db009a 0x440c2802b025e 0x24446897111ba 0x13617583608057)) (q (w 0x1d0449d812f0476 0x6140f8806b0706 0x25c446e801100ee 0x1460158009111a) (w 0x614008805f0099 0x15e166898a809b 0xb945f38d47107d 0x128442d8af100ae))) (q (q (w 0x3401c802b030a 0xd8c44688dd00a2 0x13400489710022 0x4bc02f800b0056) (w 0x4400488dd12e2 0x154053402b830a 0x17c00680390056 0x23740088185025e)) (q (w 0x144004888d12e2 0x348c10e80ae801b 0x4ac02f800f0072 0x1dc0c2800d1276) (w 0x22344b888dd0022 0x223446080510012 0x3600488dd12e2 0x2400680ff0169)))) (q (q (q (w 0x2424d82be8013 0x6546534009801a 0xe54004400d858e 0xe5466040098022) (w 0x3e2878b89107e 0xe5c0108c3f0f21 0x20fc00787e10f8a 0x14241ba40118a1e)) (q (w 0x352c1fa84d912d6 0x24245bc842d12b6 0x84004886917de 0x352a015c48900ca) (w 0x1363b082e70602 0x1461b184d90f79 0x352c028848b0759 0x12240158cb312b6))) (q (q (w 0xe8c03e8397101a 0x1b6c0938065009a 0x61400783950022 0x1f140d2873d107e) (w 0x6ec28788d30fc2 0x6d2008c0110db6 0x1cf400880eb024a 0x20fc46987c5034a)) (q (w 0x3f2008c50f0fc2 0x25d2011c023124e 0x441c38385020e 0x2c8c406402b830a) (w 0x2a2026c4d3075a 0x25d416480090046 0x1460088387070a 0x14405f80c10099))))))) (q (q (q (q (q (q (w 0x4545aa80dd18ca 0x5840ae815900da 0x25d419e80390056 0x21a40c28385070e) (w 0x20e2015c0110012 0xcdc1da82bd059e 0x3c0c2806b12ea 0xe6008802b0396)) (q (w 0x10ba011c0231189 0x27c3ac842b0522 0x8c08a8391006a 0x352c0b6840f0f72) (w 0x339c1da897501aa 0xac0e58009030a 0x1f42011c0390022 0x25d416180390226))) (q (q (w 0xac0e58023066e 0x1b9c1a240238022 0x132426c8341066e 0xbc2026cd4b022e) (w 0x25d455a830f1646 0x3a40268ce707e2 0x30c05e8759101a 0x352c3e68125025a)) (q (w 0x8c0678741016e 0x143c01581cb0072 0x1ee40048869030a 0x12dc38d40238022) (w 0x1e2011c00f0046 0x3e00780230116 0x3c41783910021 0x10341c78ba4801f)))) (q (q (q (w 0xae1c687cc8047 0x1ca401cc38f00b5 0x20aa026c0231056 0xe342fe40518072) (w 0x14bc02680511286 0x1ec407681e280a3 0xbbc4c18a3309d6 0xe3c48440558bfa)) (q (w 0x33dc52586fa80af 0x14440683910eb2 0x13403c805500ae 0x1361c68cc100a2) (w 0x1460078c9f0895 0x10d202ac00f0895 0x15e11b848307c2 0x1ffc07488d109a5))) (q (q (w 0xe443ac87b909b2 0xf3202dc051009a 0x1b7c1f081c50d32 0xe3c01085c50a5a) (w 0x4b403c86db0026 0xe34660805b0262 0x13b427484e50e7a 0x1343ff800f1046)) (q (w 0x1441c887590f72 0xe3402c401380aa 0xcc23b8a22809b 0x1e44848bef16b2) (w 0xce1c78021009a 0xd4c56586550895 0xc5c16982f3053e 0x13606f832d062a))))) (q (q (q (q (w 0x2ccc22580150051 0x4841968103062e 0x3c4118781009a 0xcc41b838f0042) (w 0x1c6c3dc875901be 0x4e1c8802b0026 0x1f6a00ac60b16c9 0x150c4ab402987ce)) (q (w 0x13628b87ba8057 0x1202028c3331225 0x113430940558a0e 0x19610087c680b7) (w 0x1f22034c4411151 0x11c423a406d80ca 0x1ae0358a4916a2 0x11a03bc857100d))) (q (q (w 0x1543254047873a 0x1f6074805592fa 0x1f1a04fc56d0a9d 0x1a9c03c40a78dba) (w 0x1d5c389875a8153 0x20c42e08836815f 0x2de2e087b8816b 0x2e63dd85bd0f6d)) (q (w 0x1f2205eca9700f1 0x117c40c40a7814e 0xdac32c40bf9036 0xf2c21940c18e9a) (w 0x35632d88288187 0x1e206bcaa50f69 0xa743df40db828e 0x229c38a40eb8fce)))) (q (q (q (w 0x1f640b788050322 0x1f4c445801481e3 0x222c48940f58f92 0x3aa07ec7d301ef) (w 0x249411f40eb8246 0x1c3c453872e81ff 0x3a402e804e8207 0x43e55287b2820f)) (q (w 0x3c60b780f10f51 0x2f0c1fa8c5d0851 0x1b743e441118882 0x2c8a08acaa70227) (w 0x1cb408988a7180e 0x45402784411632 0x229c036411582de 0x3a458c870d0e5a))) (q (q (w 0x11f402784410aa6 0x1eac08a860b081a 0x91438741158fa6 0xf5c068834b053a) (w 0x496088804e8243 0x10345c0855d05a1 0x48c07581250242 0x260208ac7a7022a)) (q (w 0x183c571412183ba 0x49e515870c824b 0x2774214841b1719 0x1f4c44586dd0f92) (w 0x2dac15b412f8f82 0xfd45e1843d1466 0x2a14459884f07fe 0x1dfa0a0ca630263)))))) (q (q (q (q (q (w 0x50424d8cf504b2 0x1e843c3414194c6 0x4c424d842904b2 0x298c09781410fce) (w 0x49a097c11507ae 0x222c08980ff114e 0x49e3e087d30227 0x4c62b88295085d)) (q (w 0xa8436388931545 0xf441e4845108de 0x1a3c5808b0b0262 0x4c61d88a410d2a) (w 0xa0a0a0c6dd103d 0x5066258141154a 0xfe430c85850909 0x1ee4085872b09c6))) (q (q (w 0x229c5e6414986d6 0x251c19388f10446 0xdac0a48c5f0c32 0x2b8a0a4c1231156) (w 0x12d426683c70796 0x47439788a70e1e 0x2d3c0a487ad0fc2 0x4c4093804f0282)) (q (w 0x5bc1cc8115025e 0xdac4238c50822b 0x1e845c0411d8c16 0x1f640878812824f) (w 0x2bc208ac1150f8e 0x21a40b7806f10fe 0x7cc386412f8012 0x64409782070a42)))) (q (q (q (w 0x3c40048869030a 0x454084816f09ea 0x2cbc1fa8a54825f 0x1c9c220812f07c6) (w 0x21a408480e901e2 0x321a097c1150012 0xedc2b1846f05c6 0x23f448c8465019e)) (q (w 0xec40988d470d1e 0xb450d4131987e 0x240c288dd0262 0xe7a0a0c0e11156) (w 0x5020a4c179040e 0x13d409781490332 0x4540b781850012 0x4401688be8283))) (q (q (w 0x51c0a087db0262 0x4bc070814911ba 0x4540c2800909ea 0x27ec380401182de) (w 0xab43494115903e 0x1bf430c83a70b8e 0xd9c1b280890b06 0x2484010859907ba)) (q (w 0x209412483bf195e 0x14f43dd87cf0f0a 0x1f22097c7270022 0x1864098c88b0d02) (w 0x4c20a0c12f0e4e 0x526393812f01d6 0x1bda0a5c32710cd 0x55e0a588530d02))))) (q (q (q (q (w 0x2ef40acc6810f69 0x2240a58983009e 0x16fc010814902ae 0x506393812f0282) (w 0x203c40389330f65 0x1c9c00881411026 0x52600e83148283 0x3ac3e9415784b2)) (q (w 0xf2c28f804e81d7 0x1bb4044842f1306 0x222c43b802117d2 0x4be09780eb0f56) (w 0x522075c14b01d5 0x526433849b05b2 0x5240278c7d10cd 0x3ae0a0812f01d6))) (q (q (w 0x266a097cbe9101d 0x1bd4044898318f2 0xc9c43b8021025e 0x1f1c409880f0f66) (w 0x31f2075c01101d6 0x5bc0378109119a 0x4be004819910d2 0x1fc01e414181d6)) (q (w 0x2f8438e826d172a 0x238a01ec18507e6 0x1c3403fc26d0112 0x344cd41498dda) (w 0x2245d9400d8212 0x48c0828021001a 0x3a401e86690292 0x440b784410212)))) (q (q (q (w 0x65443481850e4e 0x3ac00481910316 0x1fc38a400d8282 0x34407880516c2) (w 0x3ac0c281910282 0x36393801102de 0x1f845de828f009d 0xd2c38786190b76)) (q (w 0x1f8c3e087d90f5a 0x36008800d0fce 0x1f3c0988107079d 0x443e987ab1116) (w 0x206a03fc00d02f2 0x340bc80110dba 0x4c6540811e81d7 0x16fc0108179022a))) (q (q (w 0x34075807f0c32 0xc9c0688618822b 0xca20a0c11500fe 0xc5c55c81f505a6) (w 0x19241d88159020e 0x45467d8141009e 0x5e41d8807f01d6 0x2f203fc00d0022)) (q (w 0x3ae03f88810022 0x20dc083c5bb0c31 0xc9c4088618822b 0x4fe048813e8283) (w 0x3ac008836b0411 0x4540a08c5e8293 0x4403f80eb0292 0x5e42e9880680ff))))))))) (q (q (q (q (q (q (q (q (w 0x3ae4098327101e 0x3ac4408803145d 0x34008807f0f66 0x340bc8c4a80ff) (w 0x1f82075c07f0fb2 0x1f043f180eb020e 0x1fe008807f0fb2 0x82075c0670711)) (q (w 0x41e03c85bf0262 0x5e40a3888d1036 0x664006816f0022 0x117c41f411580fe) (w 0x22040cc816f1036 0x9b404480ca8263 0x6141f9871d00f2 0x5060c8816f01c2))) (q (q (w 0x5120a3c08904d9 0x51c38d4145822a 0x5142dd80cb007e 0x45444081310282) (w 0x3840c280110322 0xfe006816f00fe 0x5bc0bc81071119 0x443f18d4f001a)) (q (w 0x1f82006c07f007e 0x353c3f1800d08be 0x20ea006c011007e 0x4143e740119826) (w 0x1fe63e804e807f 0x15d2083c43d0989 0x22cc03f4115903a 0x4543e487b5119a)))) (q (q (q (w 0x26ca03fc00d080e 0x29040ef845908ca 0x1fc1d886330872 0x1fe00684070376) (w 0x1d0a098cd8b009d 0x28620a0c721114e 0x131c2984145924a 0x51e1d884ef157e)) (q (w 0x149422684650191 0xf3c51741498762 0x2e444ed414b864e 0x56e203857502b3) (w 0x4bc03fc00d00fe 0x5765ab8574825f 0x21b20b0c4071722 0x101c5c88b570afe))) (q (q (w 0x29845ab840882c7 0xec420384391722 0x340b78971025e 0x5bc5f5412f80fe) (w 0x3403f812f02cb 0x240b1800c825f 0x5bc03f812f01b2 0x58e013822c80ff)) (q (w 0x1fe097800d00fe 0x3b41fb412f8036 0x80c0ee817b01ba 0x5a63df81bb1302) (w 0x5b6154802d0e01 0x5b434680570895 0xc8c074878d1052 0x5b61d287bf063a))))) (q (q (q (q (w 0x13c074899b06d6 0x20dc3df87fd02d2 0x4bc20687d3103e 0x3dc0b4c00d00fe) (w 0x5c663e87b881ef 0x5a407b87290239 0x16ec41d40f780fe 0xec3624169906e)) (q (w 0x5a419381710b76 0x2a5c484804f1482 0x4bc07b881119f6 0x340dd807f081a) (w 0x122c01687fc81ef 0x1fc0b7883f111a 0x16ec00d417181ee 0x6640b8881b0307))) (q (q (w 0x1fc0b780f7107e 0x5c659e885a81ef 0x49c0bd8bf104b1 0xc7a093c7e70376) (w 0x2484225836f0642 0x31f436f852d07c2 0x9ac2f1417b8232 0x59c0df80710572)) (q (w 0xd8c22584d902d6 0x1cbc067812d0376 0x1c63b487dd02f6 0x33e30582d90ed5) (w 0x10a426883cb1319 0x9620b3c3fb09ee 0x1cbc096816700e2 0x1da43ee87e702f6)))) (q (q (q (w 0x13c0678ab90f5a 0x1ff452088ad024e 0x10343d682d9025e 0x1f9c3e0800d0376) (w 0x3dc3ed807f0fc2 0xb4317802080e3 0x1f040b78071111a 0x1c607b807f0fc2)) (q (w 0x1f8403881830fc5 0x1c82038c07f01ee 0x1ff2067c10102e2 0x20742fc86d516fa) (w 0x28cc067874300f2 0x1fc41b8cb705de 0x33e3df800d0376 0x79435984450901))) (q (q (w 0x112c191822f09ce 0x1b841a982d705aa 0x3a408c836912a2 0x7d40b68c1a81ef) (w 0x1efc1e8856f0ab2 0x24448a410186d6 0x2d5c2fc86d5025f 0x1d0c03c87fd0202)) (q (w 0x12e4067804f01ee 0x32dc3e9878d1052 0x6ec3df807f106e 0x5a403c40cf801a) (w 0x2bc465b881f019e 0x33e038807f02de 0x52a07bc81d0d79 0x1fc4b7410181d2)))))) (q (q (q (q (q (w 0x5bc30d806e8297 0x754355878482d7 0x5ee22f881a82db 0x1cac2fc812f0ec9) (w 0x1ff422584d909da 0x78a0c1c1bb0f72 0x2e9a0c6c793129e 0x63428d84ab169e)) (q (w 0x6ec2fe82ef1466 0x1d9c04887888337 0x6ec46b872d0bf2 0xc9c62f84d901d2) (w 0x68c22780208347 0xc9c0cd804f0896 0x1fc0a586670306 0x52e0068071019e))) (q (q (w 0x33c0a580d70f91 0x52e0c6837681af 0x6ec2fe82ef1466 0x35c03f82b28307) (w 0x1b1409f89148337 0x199c48489330076 0x60c027819b0202 0x1c406781bb00fe)) (q (w 0x35c50f80d7001a 0x24340b540cf80fe 0x5bc41f888d005a 0x664323817b0332) (w 0x1fc067806f107e 0xa2c3cc40cf82de 0x63431584ab1172 0x17f41eb82ef091e)))) (q (q (q (w 0x16ec3f187fd0376 0x340388b0300f2 0x35e067807f0fc2 0x112c45685f91ac9) (w 0x3a440e87890122 0x1e43fe80d7009e 0x1fc3f08b0300e2 0x6ec06787ad0fb6)) (q (w 0x1fc4ef4071801a 0xb407740d7819e 0x223406b87fd0b76 0x33c3f087db00e2) (w 0x289a038c07f02de 0x6ec0a181d307f6 0x35e0448d20819f 0x289c24d83fb0261))) (q (q (w 0x219c07e82d902ae 0x78a080c071001a 0x17e425a85d7025e 0x1484067814f0386) (w 0x2d3c1cc89db005a 0x404159802d8376 0x5bc006807f00e2 0x4be5528168819f)) (q (w 0xb406780bd145e 0x340b78cc10202 0x120a05ec07100fe 0x103445382590186) (w 0x13c52b872f01d2 0x8452088ad024e 0x1c420682d90c5e 0x1f843e0800d0376))))) (q (q (q (q (w 0x30e05e87ad00fe 0x30c01687f70fc5 0x340b780bd0fc2 0x1c40b2807100fe) (w 0x349c00d400d801a 0x1c605b87b6805b 0x48c07288090d15 0x2c5c02387be816f)) (q (w 0x20c43e985c518be 0x160c337800d1052 0x2f430584b0817b 0xa9c08740c38916) (w 0x33e061848b017a 0x16945528bcf0b11 0x30c06784070b36 0x19bc006851d017a))) (q (q (w 0x233462f40bd8916 0x2f605e87c90187 0x6a067cd4100f1 0x40600680bd016a) (w 0x1e4087caa500e1 0x2f4016866f0202 0x229c38c40bd801a 0x25c2f141018e76)) (q (w 0x13cc2aa41278532 0x1c8429487be8263 0x49c30341438fa6 0x229c10387430e02) (w 0x49e05e87d30286 0x32441d382990e65 0x222c11f41438c16 0x2f40a188a7124a)))) (q (q (q (w 0x18dc08e40bd824e 0x7640ed85f2823b 0x146420a82570d9e 0x172431b8b170946) (w 0x2f41b5860b0b06 0x2c540938331065e 0x20da05ec127017a 0x2f400688311486)) (q (w 0x49c08e802c824f 0x33a016c00d017a 0x222c23440bd8c6e 0x182c3e587cf0abe) (w 0x50e3c286ce824f 0x2c5405e83270171 0xb405e812705da 0x2f62a8802d801a))) (q (q (w 0x13a093cacf00f1 0x27a43d683cb0496 0x1cbc21e8b930852 0xf8c08c89b3080e) (w 0x2f46ae87c1022e 0x1a920a7c02d001a 0x28d423480490656 0xdc42f9853f06aa)) (q (w 0x1eb416c88c306da 0x182c65587c10fba 0x1263ef85c50b82 0x168c11489730f59) (w 0x53c02487d9080e 0x1f9c65587c10a3a 0x3401680bd1aba 0x3124098872e8093))))))) (q (q (q (q (q (q (w 0x4663e083e30232 0x17c4220899f009d 0x1f6c3f3860b1956 0x345678d5d0092) (w 0xb420a7c02d017a 0x1f7c3f3814f0a7e 0x53e01680bd001a 0x4c42d1892512b9)) (q (w 0x53c3ec8c49080e 0x357402487db0232 0xb43e08cab017a 0x205a016c00d0a3a) (w 0x14e425140498202 0x193422940bd8a76 0x222c3e98079047e 0x44c68c41198416))) (q (q (w 0x44e00681190fa6 0x1f2462481310289 0x1eac08987c7022a 0x46400687d31a4e) (w 0x207c3b788128227 0x360a098c113005a 0x1dbc3d9414f8b8a 0x4c40618c5f064e)) (q (w 0x1c2061c02d0226 0x289c12c40719432 0x4c6089828718be 0xb6c58b40c38186) (w 0x2c45438353017a 0x357c1988327065e 0x48c046809118be 0x30c05a8d290fca)))) (q (q (q (w 0x841b58667005a 0x3408c8113029e 0x2a9405c408d82de 0x234058cd410226) (w 0x1b52046c119001a 0x26cc11684590122 0x338422540918376 0x1a3402b40b9866a)) (q (w 0x2c5c2d2824d090a 0xc8c18e82290b42 0x13c074823f06a6 0x24408b87bf0172) (w 0x207c2e284070042 0x20a43c68831016a 0x2332048c36b0cce 0x44c0468c5f022a))) (q (q (w 0x4640068091021e 0x4c4016808d0226 0x23403880b4811b 0x44c1b58119001a) (w 0x1c608c800d0162 0xac387408d99a6 0x13c3d68a270dbe 0x1f6c143808d133e)) (q (w 0x343ef87e7080a 0x1c46a7812700e2 0x357430c402b801a 0x1c43e087d90056) (w 0xb40b1402b801a 0x277a015c02b00e2 0x34038802b1aba 0x20c6498af68057))))) (q (q (q (q (w 0x841608089015a 0x402016c5c51a6a 0x1c72038c1910316 0x20e0c2825f02e6) (w 0x2360b7820709e9 0x24626185a90909 0xb4015816f01b5 0x5bc02988dd111a)) (q (w 0x6640048185001a 0x294c66c402d8056 0x229c04140b19a26 0x1c42de85c50042) (w 0x38401680b100f2 0x6440ca800d02de 0x66461e402d8056 0x358a038c02b00f2))) (q (q (w 0x1c4070847b14a6 0x6540c8807902de 0x2e8c01040718056 0x22344aa85c50107) (w 0xb40388beb00a6 0xac006816f0332 0x13d2038cd59005b 0x1c456785c5026e)) (q (w 0x34015802d0fbe 0xcec31a400d82de 0xabc1d3402b85e2 0xc16e402d8646) (w 0x2d5c2bb88268007 0x2c61b880b680e3 0xc6205bc0131a75 0x48205cc281069a)))) (q (q (q (w 0xe3c1dc40c383c6 0x191c1dc80b681b7 0xee4660410180f2 0x43e245838f00f2) (w 0xbbc51981bb0295 0x43e08789cc8227 0x1ee408cc38f0ff9 0x1a82090c115021e)) (q (w 0xf8400c84130382 0x120c21a844b087e 0x4a06ac48101aa 0x34dc22541318232) (w 0x10f44d9414b8902 0x148c1aa85f7022e 0x199c010843904ee 0x156c098838f029f))) (q (q (w 0x48416c804f021e 0x4c61c7890c8243 0x71a0abc645106d 0x3a42ad81f50b6a) (w 0x596087804f01a2 0x248439b836f0d21 0x7f408b812d0d3e 0x120c21e801909ae)) (q (w 0x8340ea80e90902 0x205416c8ab90ab6 0x148c2e884d6822f 0x199c2fa85f3087a) (w 0x45c4574169880e 0xb6455c82fb0376 0x2984204816902b2 0x14f42ad814f04de)))))) (q (q (q (q (q (w 0x3440b2840705b2 0x45e027810f0242 0x289c2ac81570f41 0x10a421783fb1742) (w 0x20dc3dc84830796 0x4c40c89091a06 0x4643dc80e9071e 0x13c087811701b6)) (q (w 0x43c08c87cc822f 0x53e2db8a068243 0x48609081150f92 0x48408c80db0f99) (w 0x1f4a06dc10f022e 0x8c06d411785a2 0x8e06d83d71406 0x116c1d881130261))) (q (q (w 0x43c06d80230bfa 0x104c00183548047 0x112c13b81f907c2 0x10fc2ad84831666) (w 0xb6407486670902 0x156c10680d48007 0x35616c80e9062a 0xcb407484d50901)) (q (w 0x15bc2bd821681b7 0xec40a486cb0792 0xdc412d84a28243 0x2c92098c3150642) (w 0x4c616c81310d92 0x1ecc2df8a291645 0x2ef440741578f76 0x59603a878882b3)))) (q (q (q (w 0x55c0ac85bf01a9 0x91438e40d5809e 0x10341eb883b0696 0x3cc061415799f6) (w 0x182c40940c381da 0x7c0ab40ed8be6 0x43c29e80d501a2 0x7c3e740d58046)) (q (w 0x32200fc10f01aa 0x24242df8061151e 0x2ad408f40d58042 0x43c1c780d481e7) (w 0x4fa06ac01f0046 0x4c2dd842f00c2 0xf5c67d83b10cc2 0x7e00f810f01aa))) (q (q (w 0x13c3d581110f65 0x2024001881280c3 0xe3c0108bbd0eea 0x13c087802300c2) (w 0x13c03080e900ca 0x103423e40038046 0x10a42c981d080c3 0x1184005813d012a)) (q (w 0x2561eb89830782 0x2dac409878f0e29 0x3e445980c307ea 0x344030816f012a) (w 0xc00f810f0046 0x3e40614061871e 0x4c04a860b075e 0x34400f816f0ffa))))) (q (q (q (q (w 0x1843e9810f0006 0x4a001c38f0046 0x7c08787fd14c6 0xc62001c38f0006) (w 0x7cc031401f84ee 0xd2c553871d009e 0x1eec40787cf1076 0xc011881b1212)) (q (w 0x18608780210b7e 0x26642ee88a7095d 0x24343e6883705b2 0x5bc3fe80210cce) (w 0x204c305813081ab 0x3a45de87751012 0x3443fe86670a7a 0xada088c10f0046))) (q (q (w 0x207c1a5871701f2 0x4440278095154e 0x18406880d502de 0x18608780230006) (w 0x243c38688a7138d 0x2a9c02787c70882 0x35403087d30f92 0x8c087816f01a2)) (q (w 0x32c40d40618006 0x1ee204ac0210b7e 0xe7a068c7b502f2 0x1b3a06ac8a70392) (w 0xb5431484110656 0xdcc339853504a6 0x48c3c0887514ae 0x13c06a80e90e7a)))) (q (q (q (w 0x3e640688370f9a 0x11e445988751869 0x24343e6880d01f2 0x34401085bf0cce) (w 0xc08787fd00c2 0x18404a8a630046 0xe3c0018023021e 0xec62481e28007)) (q (w 0x8448485bf0872 0x43c1c780238376 0xf5c5d48b5c80c3 0x1f3c034804f01a3) (w 0x24242df881b101e 0x43c030838f0042 0x258c68340618006 0x842df87cf0612))) (q (q (w 0xe3c0308003021e 0x2e740668a0680c3 0x10341c78b5881f3 0x1ed403487b28223) (w 0xd54058834e8263 0x9dc0fc81f70c22 0xb642ad85f303aa 0x2c6333804f0262)) (q (w 0x2d543e4807b00c9 0x296402780cd0162 0x3e401085ed0a46 0x5bc088838f02ea) (w 0x1842b0856d021e 0x10e448440618006 0x73a032c38f0cc2 0x19401080cb0b7e)))))))) (q (q (q (q (q (q (w 0x2c61c7810f00c2 0x1841c7817d0065 0x6a001c0030162 0xa44501401b9212) (w 0x240a740338212 0x6c019800280c3 0x1e9c2df81ae8037 0x21a408480e90036)) (q (w 0x6e01080030012 0xce4078a7f0e7d 0x1cb2058cbed16ad 0x63c0c4870d114e) (w 0xe3c00d410f8dda 0x1ff4007890c8037 0x2c9c2a58a028263 0x2d5c00f830c827b))) (q (q (w 0x10e45c8813d19a2 0x21a4074816f080e 0x8408482d90012 0x6c001858d0262) (w 0x9dc69983b4803f 0x55e4cd855b0636 0x3374676894d1429 0x6140b7812300ee)) (q (w 0x3a40c2815680ef 0x424321800910d2 0x55c03b811a82af 0x323416785e30b62) (w 0x6c2c681310042 0x29b203bc01f0006 0x156c32083cb03ea 0x22c40384410496)))) (q (q (q (w 0x1634084800910d2 0xe3c03b801f0006 0x288c2ae8116803f 0x65c37682cf164e) (w 0x6c001801f0f92 0x1845a7850a803f 0x229c39a4077830a 0x2c8c68b8a57022f)) (q (w 0x6140b78c53059e 0xb64004886901d2 0x6c00180770212 0x2940874077803e) (w 0x6c00f8077030a 0x3c40c401b8006 0x7e32380b6801f 0x1de00d838f0201))) (q (q (w 0x2734032c01b00ca 0x14075811e814b 0xc3308909012a 0x194052838f0036) (w 0x1de03b89cc80cb 0xec40a486cb0791 0xc5318130812b 0xe3c03b80650036)) (q (w 0xc098896e80cb 0x29600d83b900ef 0x843e785bf1399 0x1dc5318065014a) (w 0x20e2032c38f0036 0x5e203bc38f1982 0x6c03b838f0772 0xa44473407780ca))))) (q (q (q (q (w 0x4240c28a7d169e 0xe03280770006 0xc1c7812102f1 0xe032801b00ee) (w 0x110a009c0131031 0x6e2fb85f308c6 0x196001838f13ed 0xe3c45f40778c7a)) (q (w 0x41c4d940a58026 0x3ae0b78a72816f 0x281c080c6dd1015 0xc03c85c5050e) (w 0xe3c01080a500ee 0x41e42687b6814b 0x294087c039102d 0x4c403c40a58006))) (q (q (w 0x486052811b871e 0x219450183eb17b9 0x1e400285c5164e 0x4841c780210012) (w 0x55e0018077014a 0x2b41f5803507bd 0x1be41678b27085e 0x2b600481851136)) (q (w 0x280c2148cad1015 0x2c9c056808511f6 0x55c03c80050b8a 0x65c090838f0042) (w 0x2403b800302de 0x16001810f014a 0x29602780e913a5 0x294056c0eb1155)))) (q (q (q (w 0x7ec05c40a58c86 0x24b40b280b881d7 0x2b4027811519b6 0xc1c78021014a) (w 0x7c32486430cce 0x12027c077000a 0x3ac4f14077987a 0x22ac333822d00ea)) (q (w 0x424074838f0042 0x1dc027800910d2 0x160018005003e 0x7e00180390f95) (w 0x17145cb4039800a 0x22ac2ea8438809f 0x840fd866700ef 0x1f3c2af80a58f96))) (q (q (w 0xe3c01c80590fa6 0xc00287cb0f56 0x1da056c0391982 0x1de1c7802103f6) (w 0x2c9c376877117e9 0x840fd80a50aba 0x1eac00187cb071e 0x2b400280390cce)) (q (w 0x1eaa002c0391982 0x1643e9855f00ee 0x34643e780790f96 0x19c400240398006) (w 0x2965708a0680ef 0xe4321800300ee 0xe603288ab00ca 0x1962ba84f1140d)))))) (q (q (q (q (w 0x4e43cc4077800a 0x314c290838f0532 0x35b45b940ad8392 0x72405685211016) (w 0x1cec5d58b728173 0xe3c01085c51016 0x7c03c89dd0172 0x1dc0028003050e)) (q (w 0x13c30c40398072 0x7c01c87b70f66 0x22aa00fc0770006 0x1600f800500ca) (w 0x28b200fccc108e5 0x14342908d1507de 0x25ba01cc597067e 0x11e406a404f800a))) (q (q (w 0x2dca03bc1c904f2 0x14840928799084e 0x2fbc02740b9867e 0x14001838f0042) (w 0x116428e89188007 0x26cc11689a10112 0x35aa002c1bb080e 0x1b743a9404f8006)) (q (w 0x23243ad40898eaa 0x46400940d58006 0x43e2e2889e81d7 0x45407541218eae) (w 0xc3aa804f00f2 0x17ec3a9404f8722 0x1d5402789a70006 0x3b2027c3910006)))) (w 0x3ae16c87270c82 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12953534495),(2,71032878391023953719205918),(4,1761313),(6,136352328269855),(7,128657893703713),(8,74962255793730082788728864),(9,128657894416490),(10,66528171794488),(11,131956496031856),(13,836884343037607851222110715922),(14,1013393482733314071),(15,131957100691642),(16,1425454),(17,1080984319575834735),(18,1080982120619196528),(19,8670956108524597166144),(20,9150593972439786348608),(21,1121523862712033394),(22,508942495712092192),(23,1080951331609247855),(24,460567799948254469769303048328),(25,8855419025868775186482),(27,6862900449927347257377),(28,8892384609550565122208),(29,131956093378672),(30,39881403891125029711675979202895814680),(31,1080966173338058799),(32,8855446067260836151329),(33,166075409194569127064610619286742699819025),(34,737845512785097024938428432422),(35,20273059675297900876215268911184486446),(36,1035883995830911000),(37,1121514519010885746),(38,8854729920146313699360),(39,123158255845408),(40,74959230671847972581941278),(41,8486511185786645037089),(42,614084153838788831543887847446),(43,123314123386407214714716182),(44,16711630971),(45,1121520566727778418),(46,129208120172658),(47,56523960509000859153277068),(48,1058469622187974689),(49,123709823656089),(50,15772426459),(51,13758505099),(52,4243188036150669828127),(53,75264524642080826546430097),(54,67707889516568129596506134),(55,8265006138415519318049),(56,616566985499198413521581203488),(57,1121528813870399654),(59,1053966022494134429),(60,999534),(61,117658348617751),(62,614084153838788831543887847455),(63,9150643533478849101855),(64,15101296673),(65,129207314292782),(68,1008926173901881374),(69,79172287078433),(70,8892344059007546433567),(72,71030664344834263443013658),(74,72846451641947975134429298),(75,1085497818096607385),(76,1121528814138736793),(77,10671218791),(79,1121528813869981841),(80,123706937647249),(81,8302021227051413110817),(82,129208053096662),(83,1008926175781142560),(84,837756399827927070),(85,9150449838560012861473),(86,8892344059557571256375),(87,1080990365010313246),(88,129207449116829),(89,131956831674490),(90,1117021365884354671),(91,8670956087630117658655),(92,72846414743959527830855840),(93,1013431425616298014),(94,8188108860),(95,1080992568462753888),(96,9150449838553771016222),(97,1040449721691463818),(98,9731956782),(99,71032915162900064906256417),(100,8671010161618616205426),(101,8855450585155188441199),(102,1121528814138736845),(103,1117024664419254392),(104,136904970133719),(105,8117409665079062012051),(106,1080970025924542575),(107,1040451924674338961),(108,7084387480707046834209),(109,4464630027627306147865),(112,105563720744993),(114,14351832620417824284678),(117,74961444114490985252610103),(119,8855301933377975492641),(120,981890277923102751),(121,9150643533480996814962),(122,9150593972442068049978),(123,8080642289262993874976),(124,1121528814138876123),(125,72542411870112066520211481),(126,1116998273187340346),(127,7084387479601428234272),(128,1035947767908540448),(129,1013415473569824792),(130,8188207151),(131,126452024918063),(132,442401),(133,15100780598),(134,102265185484830),(135,106110322008094),(136,9187564044875917172851),(137,69823841890960822521045024),(138,129207313899552),(139,1013429773194182684),(140,12952920171),(141,1053965471060017185),(142,8891875642309196865568),(143,129208120082546),(144,1035934027771404318),(147,1080990367292014656),(151,614090803668301655893244043296),(152,1053965469784858657),(154,4243142982560129671193),(155,16174424110),(157,132503030603822),(158,72846451641952374456066193),(159,1080960127635415152),(160,1117016410699300888),(161,594245072801799372982586802216),(162,58035302232925687024902176),(163,41210936229538910693161489344259833970),(164,8671010166568230797426),(165,8670956056294036078614),(167,1058469622188785779),(168,8301899611169641209886),(169,1080983764853334048),(170,14630633526),(173,129208120254683),(174,129207314743453),(175,901211),(176,129208120205469),(177,1058466321841143872),(179,66196252496120977962754079),(182,1080899647851282467),(184,127008291610777),(186,1121528814138876129),(187,136904298963101),(188,1058472921126355058),(192,8080637785666051260531),(195,15705260142),(201,119856968876056),(207,118207701319704),(212,1008911879848984609),(215,8855419003328787046422),(219,123709756268697),(220,1035951066040360999),(221,1794187),(230,1022373744959938598),(240,1080993112984207494),(241,124804368777350),(243,92918531571846),(244,95117554827398),(245,99515601338502),(246,71032915320488666857955383),(254,10847144907794660253702),(255,9187537021625127215218),(258,5866771764703640297614),(259,132506251894929),(265,36876406962359739313782833),(267,8671014676762310541426),(273,36876333157366297119916058),(277,128653062004760),(278,15772377230),(280,1044962118283747350),(281,128658296496230),(282,74961665952865759953879190),(286,8892389092256384262289),(287,35738154893344),(288,102265185591326),(289,131956831371311),(291,837765199746654346),(292,8855419042361449373723),(293,391858252256043039),(296,292766964819157017),(298,15704375350),(300,136352327991353),(303,864778000075456545),(304,1523766),(305,136905372278830),(306,136905372786861),(312,1008911879848075288),(313,3357600187829664874527),(316,136904298463389),(318,711652313672458273),(322,102265051373596),(323,132506923409594),(326,11879440430),(331,1040451924003102874),(335,15704932475),(341,123616834470152191827386402),(346,8264938578374802260001),(368,102816485367922),(371,102266662445202),(372,1058456975187476648),(374,942190),(375,120410953375858),(378,1121528812595151024),(379,2495035989034939175332391986462742),(385,12952453150),(386,8670960626971792859293),(393,34760712756848120325087279),(412,1053965466295074863),(415,1085491219684401312),(417,1121530463406276722),(424,118211728687243),(430,132506923409584),(431,1121520566324584562),(452,8670987640871700512906),(464,8302030238648714027038),(465,716158662482206859),(466,35738154827808),(467,35737886392352),(469,124258908258418),(472,129208120270962),(473,292764214899236889),(476,8671010166566418759794),(477,1058472920454905970),(478,9150643533478043730034),(479,614090799536235486981126357023),(487,69820004526785198222139414),(489,136355146326136),(490,292766964282286097),(498,19940712121438404135620792215157440546),(502,842271545871089778),(508,549489187284803613),(514,981890278393118752),(516,1058466873409618054),(517,8486416584904092278831),(518,15705333875),(523,1022433122078056498),(530,124808731189362),(540,1058470171944370350),(541,1753174),(549,6510313504),(553,8121122872),(555,118211661160562),(556,120410684416114),(557,123709756727410),(559,8188207211),(563,15100805262),(567,124259109585010),(573,102264246067216),(577,5839044630),(579,33550089823267360696696854),(581,12483190894),(582,4169459615997977174063),(593,67077994807356),(594,53332488618016),(597,990912328974418034),(601,123159665287320),(605,34155733482338971839356953),(606,4464630029826665177143),(607,549489738181656650),(613,131956025983086),(622,4280153592885766742048),(634,864777999537676319),(636,136905641074802),(637,16711630958),(638,864787346327044129),(640,8265127745504016564378),(641,4464404830053214715921),(642,499952891126800416),(649,8188157999),(651,508942495779250208),(654,15436898419),(659,194620672491619),(660,4243043903368260214809),(661,35738087784496),(663,15705358563),(664,9150643533480191475826),(665,1058473471284658290),(674,1080992564033568798),(676,129206173704365),(681,66528238559257),(683,61029405171737),(690,8633940996796946661425),(691,1013430327044579443),(692,1008889883777048600),(693,7718420571),(696,1058472919313989746),(697,7489927596308710514775),(698,15772385499),(700,1121516717832618137),(707,9150639008438341681184),(710,7718420539),(711,1080969474289303585),(715,123709756547225),(719,1017933926738837618),(725,9187564043223227007144),(726,986399381619105906),(729,1058458625931321514),(730,13355376662),(742,1044962122311016622),(746,1022377595532795942),(748,8117553764320930029592),(750,1053925883876073496),(755,1085495068377850032),(756,72543814183016161840848928),(758,1044962122310992040),(766,1017933926738903154),(768,292764215570333721),(778,13724918087124272185396),(779,68312389324379838768627766),(782,136904298438801),(783,1080930438875078768),(792,8338910223695174844530),(808,1080950779638833182),(809,1035933475599286319),(818,292764765259030545),(821,33248670020594948546748430),(822,4243188036148857888799),(823,12483256435),(824,1058469622188793970),(827,1121517817948725405),(830,36574249294429077987876919),(831,4169256924873861881881),(834,1067473522573025395),(835,120410952581174),(836,1085494517279613073),(837,14315123789751604543522),(838,15089887040847405711394),(839,1116972981198831730),(842,129207784300683),(843,3187043),(846,3186983),(849,11031603344631304355874),(851,837756400364838942),(852,71032472414028946530689139),(853,508942495175229478),(860,711649014735487006),(863,3187027),(865,864777997994369054),(866,1080944184179867760),(870,292764215570325529),(872,616562451916671906465533198450),(878,6510305312),(881,594269254159224477484390285342),(884,123709756276893),(889,59379802447931),(895,1121523863517569138),(899,136353804820632),(905,8188207207),(914,1035951074228092960),(915,14630740083),(916,15704481907),(930,517963990765395997),(931,15101141145),(936,119857371529246),(947,837749804301860922),(951,4206294548001774329887),(953,9150639008432972496928),(963,132506856521931),(964,9530171414),(968,128658296487983),(970,1058472916629209118),(973,127008760782983),(974,136354610167922),(975,8634085138373972074527),(977,53332421386272),(979,14630674542),(980,8265123235304366096417),(984,986406525491798130),(1003,5903674260600472608903),(1025,1080992568060010586),(1057,131956831797359),(1058,4058499894839557218321),(1062,8188125231),(1066,544998783340470301),(1069,14430077081),(1073,74962256118040382444666910),(1075,942134),(1076,14362001441),(1077,544971292731129894),(1078,129207382008018),(1079,864778000343957537),(1083,4464621008333423632416),(1092,91812912316438),(1094,1008911880251637793),(1099,123709756268701),(1107,15100780697),(1109,14631256187),(1112,8302016705859666804881),(1113,15503909066),(1117,4169256924873861890073),(1126,1117015865775882297),(1131,6510092317),(1133,74959267578856266007511130),(1134,1008911880251703329),(1135,63229502382127),(1138,8486511185786510819361),(1141,9150287701274698194977),(1142,1080992564033478686),(1145,1053928081825734717),(1147,13691215987),(1150,1040455772025503878),(1151,1058470171004756141),(1156,131957100232815),(1157,1053965465556877359),(1159,66528171450393),(1161,8121114680),(1162,15503310983),(1163,35737886261277),(1169,1117025214175879373),(1170,105565599793213),(1178,120410282180750),(1180,8486150854382591680561),(1181,67706930159792552986853409),(1182,1035914783902015518),(1183,837748149664858128),(1184,1116979576859156510),(1185,15705260155),(1187,9150639008432972570679),(1188,7084234334675854352448),(1189,67706930159792553322397729),(1191,1237127),(1194,1053968771675185248),(1199,75264524642039038728437792),(1200,98410049232918),(1203,1116976274834137143),(1204,8855220860884947009568),(1205,1121528814071767261),(1206,463901551636111382),(1207,15704997998),(1208,1008911880251736097),(1211,129207784546474),(1213,129207314727054),(1215,128653464551454),(1218,69520318880206196908089375),(1219,508942495175147549),(1220,1117012562409168989),(1225,986406529451647123),(1227,901227),(1235,1008926173902381086),(1237,1080987063321100335),(1239,136904701657289),(1240,4280162600086766542898),(1246,1117015867520909344),(1248,1117025214578606280),(1250,3800421123141765816351),(1252,1080990369036755034),(1255,4464575984431777832985),(1261,123709890977992),(1264,8670987621623938113618),(1265,126456320450662),(1266,118211594076295),(1267,13557424287),(1270,16711950540),(1271,123708481200285),(1277,62128916791313),(1281,15772377286),(1283,15772377292),(1284,12885901422),(1285,136905372827879),(1287,35738087735322),(1289,98968060395688),(1291,123159932485664),(1294,67077793128495),(1297,136905372786864),(1298,11879637135),(1299,15101165721),(1301,1085434035012108313),(1303,8188182593),(1305,127008023134358),(1307,783713204232380446),(1310,15772262542),(1312,127008761045127),(1313,876647),(1320,72543592795042589885022240),(1323,32438948716573),(1324,136905372786903),(1325,1085496718316552306),(1327,508942496047685664),(1328,127007150432391),(1329,132506923622514),(1331,13490184327),(1333,129208053055693),(1336,117269494144196338226946082),(1339,549474892626935850),(1342,15101239456),(1343,50031738896413),(1344,129206375014545),(1347,4501415417289309044767),(1349,118211594502279),(1358,136904634540251),(1362,544971292999606304),(1363,129208120254679),(1366,4501415414540529909791),(1369,75264524655622965469823188),(1372,391843957598208031),(1375,1080993118353596618),(1377,124802153930826),(1378,67078330368097),(1383,1080990367291924544),(1386,8633630217082751082527),(1391,80274080784438),(1395,132506856521932),(1400,9150593972440189042721),(1408,132506923581645),(1409,1053947878404218944),(1416,127007821758663),(1419,35738087718944),(1420,50033282244637),(1425,63228026216470),(1427,132506721984657),(1431,4501523517975896342554),(1437,9150296692530564882462),(1438,127008291610829),(1439,63475173277808086433841299),(1443,8043645190834743615543),(1445,14429593735),(1446,436884901741330463),(1447,132506856513737),(1450,16711778457),(1451,121510733349021),(1452,1121528813870399662),(1454,16711868620),(1459,132506923385005),(1460,75264524642039038728429600),(1463,1085496717511073962),(1464,990912328639144093),(1475,1121525515268309145),(1477,1085496716437094571),(1478,8892393559564879331360),(1480,15503802569),(1481,986399382491603098),(1483,1581102),(1485,15772434571),(1486,129208120205527),(1490,127008761372846),(1492,15772262598),(1494,544998782937817117),(1500,7121168378859754864656),(1501,8707921672960638042284),(1502,517963990765592607),(1503,1080993118353195178),(1507,124806650757288),(1515,792727004046802990),(1518,1058472370967855304),(1522,127004197216286),(1527,128658296397871),(1529,74961444308155115078303774),(1535,1302574),(1536,1008905284121591904),(1541,1531950),(1544,1117019159478525991),(1545,508942495980576800),(1547,128657893843040),(1549,391843957598109727),(1556,8486213926217247629345),(1559,136905372278929),(1560,15704481846),(1564,711652309847171095),(1565,1085496717980688557),(1566,123157785567328),(1567,15503335559),(1568,129207382007955),(1571,1062978719844040904),(1572,15772377223),(1575,1008926176183844896),(1577,132506252083360),(1579,109407246106646),(1580,4501523518525920698442),(1583,35738087784480),(1585,981863890114289680),(1587,1080949679992610877),(1588,14630740022),(1591,981868287690530839),(1596,981902372550991895),(1602,131953878589552),(1606,132506654679185),(1607,4464503914743111925791),(1610,131957099815024),(1611,131956026073200),(1612,119859653337152),(1615,1053962166686457949),(1619,1116998271307816990),(1626,105565599522880),(1628,1053944577990287390),(1632,15704998011),(1635,128653464657950),(1638,119856432111632),(1639,126458467934310),(1642,5829873738865827004446),(1665,132506654875817),(1666,67706929880521541763194905),(1674,9150598488137263218840),(1676,1080990366889271354),(1683,1053968769125048378),(1684,1053968771272532058),(1688,123159933050976),(1690,1080990369439408224),(1694,981871590654828571),(1698,1035947769317416999),(1699,15771771019),(1702,119857371635742),(1704,8486367051903113371681),(1708,105565599416384),(1709,136351925100664),(1710,1053968769527701568),(1713,102264782938136),(1714,864776896872423488),(1715,1053968767246000158),(1723,12885803099),(1725,119859653230656),(1726,12885803067),(1730,119856968982552),(1732,7584145499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a076c9e70041 0xc0574125872e 0x2cec3ab40af80b2 0x29209cc0030eb6) (w 0x1d6a052c1390ce2 0x1d5c05287531b12 0x7c02783910006 0x2941c880ae814b)) (q (w 0x29ac05684fe814b 0x2b619f8a7d0a42 0xdcc03c85c50085 0x2ee43918d3d09c6) (w 0x1943a980ad0392 0x160c052804f0a1e 0xc12087570e96 0xe405c40438722))) (q (q (w 0x1d5c52187588073 0x6f401c40af8006 0x13c0218039815e 0x43c3a84043814a) (w 0xc032c75700ca 0x53a01cc0390722 0x8e401040a5954e 0x2e61378246815f)) (q (w 0x82087c26f0731 0x9bc42141398526 0x24e0498020829f 0x820abc26f1211) (w 0x9bc2f6415991fe 0x5a6540802082cb 0x2eea0b5c26f11f9 0x7fc010416f84de)))) (q (q (q (w 0x5ee137843882e7 0x2d620bec26f0d51 0x1a24010418384de 0x62e34a80208313) (w 0xe220c6c26f1749 0x9bc2e6418f84de 0x66e1378968832f 0x28da0d1ca410041)) (q (w 0x9bc1dd41b184de 0x32e13780ca836b 0x820dec4fd0041 0xad4010409f813e) (w 0x70e13782168383 0x4c20e2c26f0771 0x4fc010413184de 0x8e1378022827f))) (q (q (w 0x820e3ca610041 0x24434402181ae 0x72e2ea817a81af 0x484086c0030219) (w 0x5ea090c3910006 0x105c436413d827a 0x4f45f941cf82f6 0x1e42df808b0eb6)) (q (w 0x1d545cb804f01ae 0x1e54353874b05b2 0x2d5a09ec0030242 0x73e0e784071722) (w 0xc09080a90f29 0x1d6c2b68b268153 0x4f405485bf0116 0x1d545cb8121009e))))) (q (q (q (q (w 0x32e408d40a98006 0xe4402780030152 0x2a4084804e8153 0x432054c15b009f) (w 0x1bfc2d5410d8722 0x43208dc56d04ca 0x2b206ac39101aa 0x10c3ab818500c2)) (q (w 0x10e06a804f0006 0x154c05d87470e09 0x18602780030a42 0x1c8c5d680a90ea5) (w 0x250402180610392 0xc3af874b009e 0xc08c87588087 0x1e540324061821a))) (q (q (w 0x13c00180610086 0x44408d40438722 0x10c01c81751a06 0xc181804f01aa) (w 0xe612087128007 0x10e1b584bd0ea5 0x4da027cca718bd 0x30444680790b8a)) (q (w 0x1d6c3a582410eae 0x1d5c01c8003001a 0x49a01cc003001a 0x2cc01c40618006) (w 0x2a65ff803880cb 0xc3e08acf1af9 0x2ce28b8c84815b 0x2b419380a90486)))) (q (q (q (w 0x2ee0018d58815b 0x1f6c567863d1589 0x1206ac0030f82 0x6b4142847b0252) (w 0x19461e88ab034a 0x35401c8003001a 0x356c0674005815a 0x26c05d4005800a)) (q (w 0x19600187df0072 0x2a9404dc84d0f95 0x22aa056c0650152 0x1f22056c0ad022a) (w 0x2b603280ad154a 0x270205dc84d17fd 0xf24018846f0b26 0x19f4533894f006a))) (q (q (w 0x10b4102880b0816 0x23940438a3d045a 0x26c03c808b0b8a 0x6ac2b480d7030a) (w 0x14056806517fe 0x2cfa002c0030072 0x18f41d1876708b2 0x21ac18b82d301ba)) (q (w 0x11ec0fd81290fae 0x19bc4f188ab050a 0x6ac2b48bff000a 0x19419381a5035a) (w 0x1605681850072 0x1440b8c3d0175 0x213405440058072 0x160028d5b1062)))))) (q (q (q (q (q (w 0x343a68aa50e95 0x4ec13e40318006 0x1d6c0de8c53114e 0x9040c2874d127a) (w 0xc00680050062 0xd6060874a8063 0x1d5c01882411099 0x2ffc018c003001a)) (q (w 0x19604984668073 0x29f44918a0709fd 0x2a943ef408b8a42 0x1e401c85c50f96) (w 0xc65a409b8006 0x2a444b81448153 0x14001809b1156 0x90c01c409b8062))) (q (q (w 0x157c0e588aa815b 0x2b44f18c8503f6 0x194a056c039029e 0xe205dc0390006) (w 0x69c37c4039909a 0x119c0a680870092 0x143c05d80390116 0x2b404d81850062)) (q (w 0x6741424039800a 0x2a40db88971ac6 0xc404d80391156 0xfe43a14031800a) (w 0x8b40d983f51026 0x14049806501da 0xc006875f0fa6 0xc4418884d0062)))) (q (q (q (w 0x182002c0311ab6 0x12018c00500b2 0x16f43ad403989f6 0xc9409a40498eae) (w 0x22e02c824280c3 0x1f2c00280590e25 0x2afc20440938f9e 0x2c5a04dc4071892)) (q (w 0x15ac3d440a98426 0x1402c8a86815b 0x1e402489c905b2 0x1428e80590136) (w 0x2ee5ff80930062 0xdc0ca861d0dd9 0x5dc04040378e96 0xde2c680368103))) (q (q (w 0x2ea060c1b304f1 0x2ee00280590486 0x37c21d84a10e31 0x101c07b40cf81d2) (w 0x84c155805681ab 0x15e11f831d162e 0x208406780d50876 0x33e1b585bd0efa)) (q (w 0xec06ac13f0459 0x19440028059019e 0x1dbc4e440cf8176 0xe469a8651019e) (w 0x90c05d80930062 0x352018c00500b2 0x20c58b8939002e 0xc5678d190062))))) (q (q (q (q (w 0x13740a140178072 0x1a3436c86150946 0x2c5c27084df049a 0x75c1148091017a) (w 0x317c5568323063a 0xdac00b89c90246 0xe468c8acf0ca2 0x16431285830006)) (q (w 0x1404580bb000a 0x1402c824317fe 0xc660984ca802f 0x2b3c0cc81250091) (w 0x5c00180391a6a 0x20e04080e08093 0x12401c814f17fe 0x5e0028003002e))) (q (q (w 0x1f62024c5930859 0x1a63a687db00d2 0x14a45438b550e29 0x38c036408b85b2) (w 0xbd2036c43b0e1a 0x8b45ee828d078a 0x94438a4091850e 0x1f643a9836b16aa)) (q (w 0x34145aa87168127 0x29c04986dd0eaa 0x2d740018bff0122 0x2460028017050e) (w 0x8b4038817f0a01 0x205c08084070aea 0x43c2e287cb0fbe 0xc01c82870122)))) (q (q (q (w 0x2232038c005002e 0x24e09b809197fe 0x155c3ef8b870ad1 0x1404980390b8a) (w 0x1c40048003002e 0xe442688168073 0x14038809300b2 0x27b201cc003002e)) (q (w 0x1400b8039050e 0x5e0238b16800b 0x1d2a01cc32518bd 0x2ffc3a6404797fe) (w 0x24e2e783a480e3 0x1d7a058c0b11881 0x1fc01a40438086 0x114a01ac003000a))) (q (q (w 0x2ee3af86c31282 0x61413e81891a29 0x1fc05d40bd8012 0x33e5ff8003000a) (w 0x1f4c3e088770f9d 0x1f8a06ac003019e 0x38e3218003020a 0x1e207bc0d5019e)) (q (w 0xc9c32183a70626 0x3dc06a8101819e 0x43450e883a821b 0x35432180cf01ee) (w 0x3de06389aa81ab 0x602086c03f019d 0x148c0bd410f880e 0x26c42f9880f0223))))))) (q (q (q (q (q (q (w 0xb642c685bf0c3e 0x35c067866f021a 0x237c41d40d581aa 0x35606780d50fa6) (w 0x1cbc2038129052d 0x1f6c36e88550fb2 0x1fc3a687e70f82 0x40a086c003000a)) (q (w 0x2943ec8bad0aa6 0x1f9c08681038c16 0x43600180050f82 0x204a07ac00301e9) (w 0x2e4a08ccb9d0f46 0x23c0be411b8252 0x179c2a480b8811f 0x280c280854b16de))) (q (q (w 0x46c047840911b6 0x6ec203817b1722 0x29c458b408f8972 0x149c075411b8d2e) (w 0x23c62f831d0236 0x20a440f81190876 0x3d401a81010f1a 0x354002853d0b06)) (q (w 0x1c3201ac0cf021a 0xd44878b8d012e 0x474086832701aa 0x502047c10d01aa) (w 0x10ec409806114fe 0x1f4c16c8aa7014a 0x140868035011e 0x1f24063848a806b)))) (q (q (q (w 0x1f6a047c00300de 0x10a04bc74d018e 0x201a021c97102c2 0x182c33e85f30222) (w 0xb6406b8043018e 0x23c2c680970c86 0x1403f8035019e 0x31c40f40438006)) (q (w 0x23c2c680430ebe 0xd4001800500fe 0x23e00180fc8087 0x40c04bc3271225) (w 0x229c12c852a819f 0x119c14c808711d6 0x33c3f3875f18a6 0xd40c28043011e))) (q (q (w 0xc002807f01aa 0x7bc2c081c2806b 0x18c422e82e7078a 0x16fc017817b0192) (w 0x1fc3ca805d0762 0x714202402f8006 0x1e2021c0030bd2 0xbc02183270166)) (q (w 0x1fc01a879517fe 0x1f9a017c003000a 0x2ffc01787d30022 0x1401a807f0f2a) (w 0xb9c1de40118006 0x15bc22c816503de 0xec40a480950a62 0xc03f879517fe))))) (q (q (q (q (w 0xbc0018c4e805f 0x2a9401780a68087 0x1401a80110086 0xd4008802f137a) (w 0x7140bc4011800a 0x1fc3ca8bff0022 0x4601a80050006 0xd4008800901e5)) (q (w 0x31c03c4043800a 0x11640a3852080ff 0x5e40a4802f0a62 0x440c280090086) (w 0x13ec008c005006a 0xd60f687a8805f 0x6ec20380b90b41 0x129449280928087))) (q (q (w 0x1d2c03780b7025a 0x23e3e480030f82 0x10b2049c0b112e1 0x281c20085a10272) (w 0x2ce59e8684812b 0x10c5038005012a 0x10e50380050166 0x1f243e384db18b1)) (q (w 0x1a204ac01100b2 0x4402c800314ee 0x2ffc21d809505b2 0x2ce0218bbf0452) (w 0x1d4c3ba8c7900ad 0xdac21d880f1012 0x2e621d81ed00af 0x2e43aa8a87100d)))) (q (q (q (w 0x2e616c843b00d2 0x16400180b317fe 0xfd404a80050022 0x12fa059c0430876) (w 0x11045978123134e 0x2540598bff0f52 0x4402c800307ea 0x1ba04ac43b0086)) (q (w 0xc053806f97fe 0x2ffc01a80b88167 0xbc04a859b0166 0x1640018b5d0876) (w 0x16e402180050022 0x25652887c8806b 0x2ce00186e30ea9 0x201a067c8b30009))) (q (q (w 0x1a402bca8700ae 0xbc05980cf0876 0xff400880590006 0xd40b4809505b2) (w 0x5a40488bff0086 0xba01ac0350006 0x1d6a04ac7cf0b7e 0x16fc3f1880f04e6)) (q (w 0x16401f402f805e 0x2ce2df8152807f 0x16400185e900f2 0x16fc02040d58022) (w 0x15aa056c003015a 0x3dc03c40eb8b7e 0x1400180d5015a 0xd4056c01100b2)))))) (q (q (q (q (q (w 0x2d5403640358086 0xd452c80cd0086 0x1d52036c0050022 0xc034808b16d2) (w 0x10ec066804300b2 0x1401a801114b2 0x27c0488bff00da 0x4401a80050006)) (q (w 0x2464a487d88117 0x27e38a86dd0e2d 0x10ec5aa809100c2 0xc52c80cd00da) (w 0x1400880350086 0x65c0248a0a8087 0x23740d485e5010e 0x242b680cd16aa))) (q (q (w 0xc01a808b0086 0x1cba01ac011000a 0xb6405b8a57025a 0x7a400187c100e2) (w 0x1401a8407038e 0x23c03c40438376 0x10c379801100b2 0x102421d803b09b2)) (q (w 0x16945ae8bff03d2 0x101c2d085b3038e 0x2bc00880050376 0xff40674043806a) (w 0x1a2024c01116ba 0x1f04024843b17fe 0x1b602180698006 0x15a043c043014d)))) (q (q (q (w 0x11044f0405785b2 0x2bc02b8753134e 0x1e405c843b006a 0x10c024808700da) (w 0xc002801100b2 0x8c2c6404397fe 0x99402180ad012a 0x8e01a80050022)) (q (w 0x71c4b880b11275 0xc3e080e317fe 0x3e420381bb0046 0x8b2021c0050022) (w 0x1f240d68199127e 0x2ffc04981e88093 0x15e20381bb038e 0x1fc00181cf12e1))) (q (q (w 0x10c02482d900b2 0xd4011801100ae 0x206a036c003000a 0x12402b806d11be) (w 0x1400180f90086 0x10e01180350022 0xc037404980d2 0x22340b48b5480af)) (q (w 0x1632034c1ab04e2 0x2f5a034c069018e 0x1d5406280e91112 0x35c001888d0382) (w 0xb640348bff015e 0x14001804900ae 0x8e01180350022 0x4401182650159))))) (q (q (q (q (w 0x8e0218035000a 0xd624c856713d9 0x1c344538b190e59 0x10e00187c1064a) (w 0x1bb438682b10d99 0x10c07f861d114e 0x1f1c22080030f82 0x8c24c843b006a)) (q (w 0x10e3e780470022 0xc3ec8bbd0e99 0x8c01a84990876 0x45c38a40498022) (w 0x335202bca8714ae 0x15c3a98705114e 0x10ec02c804900c2 0x4401180350932))) (q (q (w 0x10e5ff804305b2 0xba01fc011007e 0x4401180350006 0x1f62017c03f0086) (w 0xca024c7e301d6 0xbc0608049143a 0xc021803f05b2 0x44011803500b2)) (q (w 0xc04080d8805f 0xfe04081bc8067 0x163c01980370b7e 0x1245ff40338006) (w 0x1cfc0d086fc806f 0x1e406085bf1162 0x614019803717fe 0xd402c8003005e)))) (q (q (q (w 0x140ba80110046 0xf22011c0230022 0x1741af86d102b2 0x5cc0d1818b03c2) (w 0xbe1d889af0136 0xce3ec85bf02bd 0xec404d80358fc6 0xdc0598030806f)) (q (w 0x26c01785e9012a 0x1400883b10006 0x26c0bc40318046 0x8c00283b10062) (w 0xd7c0c783c88063 0x16e40b7400b8016 0xb9c22e81f1078e 0xbc00580c90c62))) (q (q (w 0x241d8809b135e 0xc400880050046 0x1401183b114b6 0x1f8c2dd87e0800b) (w 0x206c5ff80ee8017 0x32008c00f0b76 0xc00888ed007e 0x169c1bc83e48047)) (q (w 0x20cc1528772805f 0xde0ab80788063 0xfe001800d008d 0x143e68cc108bd) (w 0x142a240438f9e 0xdc5ff8003001a 0x2ffc3ad4047800a 0x3c0188bfe8093)))))))) (q (q (q (q (q (q (q (w 0x11c58186471972 0x10c0028003001a 0x4600880788063 0x11e001800d00e1) (w 0x1402bccc1006d 0x14005896e80b3 0x129c010400b8006 0x7e002801e8043)) (q (w 0x1c6a02ec00512dd 0x159458b40398072 0x1742dd80030042 0x10c018800b003e) (w 0x327c0544021800a 0x16ec1b580051982 0xc401080388063 0x10c005805d0b76))) (q (q (w 0x24543624021800a 0xc601d81bb027e 0x200c12484db0445 0xdac00f8cc10062) (w 0x20cc02e800b0086 0x1c7200fc0050042 0x7c024403181f6 0x1466080bf0042)) (q (w 0x4200fc00500ae 0x146608003006e 0x4bc02e4011803e 0x7e002800b0086) (w 0xdac2dd82510e35 0x151402e84ad0062 0x44005801f1982 0x1645ff80050086)))) (q (q (q (w 0x2c01180788017 0x1cf2005c0051982 0x2a008c6fb0342 0x2e002805717fe) (w 0xc6ae8aa50169 0x357200fc0051a4e 0x14693800318be 0x2fbc41180168043)) (q (w 0xb642c5834e802f 0x19b4241801a8047 0x1afc0fe80010032 0x2c5a000c68b0d3a) (w 0xc4400040198552 0x394507400185b2 0x1a2c000831901ce 0x208437c80230032))) (q (q (w 0x2fbc00b85c10efa 0xc8c18e82d906d6 0x5e5ff8d668003 0x2c09b80210002) (w 0x33040018d5d1a4e 0x1744aa800517de 0x2ffc6a84001800a 0x17409889550b82)) (q (w 0x140018001001e 0x34a454380168003 0x3574660801f153a 0x349c16c8bef0006) (w 0x3e000800500ba 0x61403284f51acd 0x1745f78137001e 0x2c00280030002))))) (q (q (q (q (w 0xc00680168003 0x3e002805d17de 0x2c2fe805b1565 0x3c00280010a5e) (w 0x5c3b78d28802f 0x40018d5d1a4e 0x1c6a000c00500ba 0x12b438c4017895a)) (q (w 0x255412880170b82 0x3574693836b0002 0x3c001800500ba 0x145f78bfe8003) (w 0x1740008d6700ba 0x4dc4464001800a 0x3e0988bff0262 0xfc001800d009d))) (q (q (w 0x161a00bcbff008e 0x17400280170b86 0x1400780178006 0x3e001805d0016) (w 0x1d3405e88a70379 0x34000800b17fe 0x6600b800f0006 0x27bc68a80a10021)) (q (w 0x170c3f0875918a6 0x5c0c280090032 0xc006800f169e 0x1740058001000a) (w 0x1e1c512842c801b 0x1cc007c56d1446 0x2c0068005081a 0xac25940118002)))) (q (q (q (w 0x9941318ae70b56 0x1452c80110ada 0x46000800b001a 0x4c43f08b690f99) (w 0xc00885c31216 0x2c006805d000a 0x30e424140118002 0x12b452c843b01da)) (q (w 0x15b43c384290796 0x34000800b0022 0xe43e64017800a 0x12b400b85c30fc2) (w 0xc4b58521030a 0x4006805d000a 0x1eca000c0110016 0xbe401740038f46))) (q (q (w 0x60008260800b 0x2e3ed8d650895 0x2006c3490001 0xb7c0004011871a) (w 0x661708000802f 0x200dc3810001 0x4cc000401f87da 0x8e09580008043)) (q (w 0x2017c3610001 0xe5400040319816 0xfe1ac80008073 0x2021c35b0001) (w 0x34c00040478b5a 0x13e30b80008093 0x11202bcb710001 0x8f40004045801a)))))) (q (q (q (q (q (w 0x3600682f680b3 0x202ecc3b0001 0x264c0004061860a 0x96012800080cb) (w 0x1e72000c05f0001 0x18ec409405f85de 0x1b6115807880d3 0x97a037c639128d)) (q (w 0x1eb2038c86f0c3a 0xc2039c43b00fa 0x1a8c022407d8486 0x25c3ef4045849e) (w 0x206426875680ff 0x1c62043c84d0061 0x8a4017408b96aa 0x1d5c366808a811f))) (q (q (w 0x1f428e8b010fbe 0xecc38c408b8022 0x147413a8b0116aa 0x1f404580790062) (w 0x1f600887df0eae 0x1f4418801100fd 0xc40838031109a 0x1f631b80310f22)) (q (w 0xb4355804514bd 0x5b43b4402d854a 0x2f9403c404583ae 0x10c4042819a80ff) (w 0x78c01083db18ce 0x6ec04d803b021e 0x10ec07481af080e 0x16fc3f183bf01a2)))) (q (q (q (w 0xdc31b803100f2 0x4403e86370062 0x67c00a8720806f 0xa44b3848701be) (w 0xf5c52c8ba910b6 0xdc1768031154e 0x2d545a3401580fa 0x3e459187d9090e)) (q (w 0xa60748031019a 0x2c243814b1199 0x101c0528b9102ba 0x10ec01480e90062) (w 0x3a4014805505da 0xdc17680150876 0x121a005c01100fa 0x1e42e187e1128e))) (q (q (w 0x52014c0e9002b 0x3a401b81830e52 0x2c206818d0876 0x4a00ac03100fa) (w 0x36c41b40138a26 0x276c03c85c30bb2 0x1ca40098b4f0b2e 0x10340c6843b0306)) (q (w 0x54018807d0016 0x1ca40094037806e 0x20343a2873c8027 0x1dc39480790b86) (w 0x10ec00a80370026 0xc4005840d031a 0x16fc03f400b80fa 0x4e03e80310eb6))))) (q (q (q (q (w 0x4543aa40158016 0x224005807d014a 0x329c48b40378016 0xe84031403b8e9a) (w 0x229c391803b0e8e 0x25043af85530e0a 0x1f400a803702ea 0x170c03f40158016)) (q (w 0x2c00a875900fa 0x2092005c8670062 0x5629b8539091a 0x15a01bc021052d) (w 0x25c45ab83c908d6 0x30fc206816a8077 0x101c1fd803b07a2 0x25c44468031006e))) (q (q (w 0x15603e803b8016 0x614374800b0146 0x15600880550016 0x2c01881050081) (w 0x15e00880550e4e 0x16fc3f181910079 0x15401881090f4e 0xf600880570016)) (q (w 0x19c20f804903d5 0x282c1328b550b56 0x2e2a024cc3f185e 0x400b802f013a) (w 0x1646468c010036 0x6214842f0046 0x614000819900e5 0x351c49d8c570012)))) (q (q (q (w 0x42407487a70262 0x23740248c3f0062 0x11040c284f512e2 0x35c01e803b01e2) (w 0x10a2000c07d0016 0x13cc1f480f10ae6 0x1c1c68a88f709b2 0x234041852110de)) (q (w 0x35c00481850002 0x6008803d0016 0x12405d40138026 0x4c446897111ba) (w 0x204000800b030a 0x4e31b80310002 0x9e445380510ebd 0x6143a6801302a2))) (q (q (w 0x600880010016 0x192005c1830061 0xe40004013880e 0x13cc030811e8003) (w 0x5e000817901c2 0x1e2200dc9970fc1 0x1f6c25d87d9004e 0xc43a6870f0fc6)) (q (w 0x8e000807b0876 0x1eb43ef89cf0fcd 0x7c14f40278e1e 0x44c37b8b4b00f2) (w 0x6ec018818d0cca 0x134018402f8002 0x1264366809e8077 0x126450b8b5d167a))))))) (q (q (q (q (q (q (w 0x1d2201ecb5d167a 0xa9401e87051176 0x2d740128b3d189e 0xf600080310932) (w 0x28ba024c3b10135 0x55c1928517192a 0x1360ab806d0062 0x14601880010092)) (q (w 0xfd461f8ac3009d 0x27ec39586eb006e 0x1eec3da87b911ae 0x402481bb00a2) (w 0x402481570036 0x287438e40378062 0x1360268030809f 0x1eec08589870e55))) (q (q (w 0xdc00d8031009a 0x4018804902ae 0x28bc45d8c96806f 0x361402740518062) (w 0x1ed2027c03100a2 0x1c2c3dd87b30976 0x156192848680a3 0x14402785bf0e3a)) (q (w 0xc43ca81790046 0xf401b807b0876 0x55c0c340238002 0x8e01880370046) (w 0xde3f085c30035 0x121c3dc403d8062 0x3c11840518b86 0x298c52c843b0ada)))) (q (q (q (w 0x8c52c807b0002 0x8e1778a8a801f 0x6ec0238c4903c1 0x24d202bc001080e) (w 0x7c5ae83d90f62 0x1660dd80010b3e 0x1343dd8c311439 0xc40a780570036)) (q (w 0x79c174401b801e 0x2d9c0238c4903d6 0x13600081bb080e 0x14bc02d80591565) (w 0x3c000801b009a 0x64a02ccd7b0037 0x1860aa80310cfe 0x1d22031cc970485))) (q (q (w 0xa9403087050c02 0x186018814f00c6 0x3c018814f00b2 0x171402c40638036) (w 0x16600780310fbe 0x7c1ae804b05e9 0x1b345a58d470532 0x199403c8001199a)) (q (w 0x61c0c98031064a 0x164031801b02aa 0x152025c01b0ea2 0x6c43db871901be) (w 0x4018804b0b8a 0x306a025c059001e 0xc940188a2f1a8a 0x1c62031c43b0326))))) (q (q (q (q (w 0xc403185c500aa 0x1540d8875080ab 0x156000807b0062 0x1edc3d985c502bd) (w 0x6c02c804b00aa 0x1eb2007c031001e 0x1f8a00dc001079e 0x170c2df87e114c6)) (q (w 0x964018801b00f2 0x1eb406f800f0fce 0x6e3a6870f0002 0x37c00d896d0fbd) (w 0xc43a6870f0f5a 0xba00dc00f04b2 0x96401881b508b6 0xbe00d8001001e))) (q (q (w 0x8b4023879b0d1d 0x6ec00083b1080e 0x28bc1e783d28097 0x30c450440558002) (w 0xbc03d804b00aa 0xbe00d800f04b2 0x401881b5030d 0x964027803a80ab)) (q (w 0x5ac2378b108077 0x7e0008031003e 0x15c400c821b1425 0x1c1ed86310a66) (w 0x1e02e8b01003e 0x41d88b9b0076 0x3c0178055030e 0x37c24340198036)))) (q (q (q (w 0x6d438d87b9003f 0xbe01885c30002 0xec40258b9b000d 0xefc017807b00a2) (w 0xc400c86670b7e 0x400d800f04b2 0x6c43ca897e800f 0x1e0008031000e)) (q (w 0x101c00980230d1d 0xc5a00cc0010376 0x1e401880239a8a 0x1c12c801902aa) (w 0x8d44364019801e 0x37434382ef003a 0x740af8c6e803b 0x66000800f0032))) (q (q (w 0x64297805f030d 0x66000800f000e 0x19ac608829b0019 0x3655c8c1b074e) (w 0x7621d85b512f5 0x28bc00e80750019 0x3621d82590062 0x343758adf0859)) (q (w 0x9643328407008e 0x28ba006c0310002 0x1efa00ec0310046 0x18400e870b1456) (w 0x6403d8007001a 0x3600d800f04b2 0x3412a8ad5145d 0x6c12c80190876)))))) (q (q (q (q (q (w 0x7c38c400d801e 0xc400685c50f6e 0x3c003801b04b2 0x4c4f286b8801b) (w 0x1e2009c1bb05de 0x400cc0310362 0x331c0098d4c8037 0xc5c06e807b0036)) (q (w 0x343a4875703f6 0xc40078259000e 0x5c01b40078002 0x9c00388dd0062) (w 0x237403880d70062 0x8ac2ee400d800e 0x64446e8031002e 0x30a2007c007001a))) (q (q (w 0x35c018800f138a 0x237403882590212 0x30a2007c00d000e 0x6c4382807f139e) (w 0x1c4055800d001e 0x1c06b88dd0212 0x4401c80010062 0x122006c4a1000f)) (q (w 0x15a007c00114c6 0x233460d4013809a 0x10f41258a16802f 0x10a401f83cb0756) (w 0x311c1e4841b12ee 0x13e4006843b135e 0x4c3ca83b10686 0x34c4082401d8002)))) (q (q (q (w 0x1f6431d8086803f 0x28f45aa40238fbe 0x325c152827f00ea 0xc40a780071a8a) (w 0x8c018814f145e 0xb200ec013003a 0x2d3400a831d008a 0x34c46a28c97054a)) (q (w 0x53c5048031029e 0xd401840278062 0x21dc034402f8026 0xc450e8031006b) (w 0x285c009801d005e 0x325c1df403b8026 0x4c018802f0076 0xbe0008795003a))) (q (q (w 0x53c0aa80270045 0x7401788630062 0x7600985830062 0x262013c00114c5) (w 0xbe00e8007001a 0x73201dc0270039 0x216c5808ba90796 0x351466780070062)) (q (w 0x16bc4e0403f8062 0x74003885b0786 0x31a200ec02f0076 0xc46a28069191e) (w 0x12404387248093 0xec00e843b0046 0x6a00ec02f0026 0x6e009801d1a9a))))) (q (q (q (q (w 0x6c00ec4ad000d 0xee24d8006805f 0x400981790045 0xd403c40238036) (w 0x401880cb004a 0x81c01f8984804b 0x1c0188025114e 0x4c011800102f2)) (q (w 0x289a011c01b005e 0x40bc800714d6 0x8e011801b0026 0x1ecc3db85c51aed) (w 0xc400981790046 0x1d4200dc01b0002 0xc400d81b10026 0x3c01940138002))) (q (q (w 0x9c00980310b1e 0x8e00081628037 0x4c0048b87000d 0x8c64c40258036) (w 0xc42e287db158a 0x6c029802515e2 0x3c00f401b8026 0x6c0cc80310b1e)) (q (w 0x252a007c0270026 0x101c1168047010a 0x7e009888d0002 0x66400f8d310e25) (w 0x4c00780530036 0x8c04c80408047 0x5c0098009000e 0x6c0cc800f0372)))) (q (q (q (w 0x4c06b81090062 0x6c400f87508013 0x229c00080310012 0x26003801301c2) (w 0x12aa007c031006e 0x4e01080010cee 0x325431c89870e79 0xc40ab80790062)) (q (w 0x10940218578802f 0x257a00dc001000e 0xc451785c311e6 0xce4005801b053e) (w 0x5c005801b053e 0x59c5aa40178062 0x4c21d8021000e 0x18e40164013802e))) (q (q (w 0x145c18e8015008a 0x2fbc1198c9503f6 0x4c01882430062 0x540068ab2802b) (w 0x3c009852f00b6 0xe9a007c0090002 0x1d8c31283a5000a 0xc4152853d0b86)) (q (w 0x257a002c7b90f76 0xb345e3401386f6 0x2c51181bf00d6 0x1c000856d0056) (w 0x21141b1808e802b 0x1bac01882a307aa 0x4c3958021002a 0x1eb4002800b0036))))))))) (q (q (q (q (w 0x1601887b90b86 0x1ee43dd8c3108bd 0x14bc02d8ab30012 0x3c3da8687000a) (w 0x1412002c0090002 0x61c2e1890b193e 0x24018800d0876 0x2fbc0c34005800a)) (q (w 0x62005c0090062 0x14006c001198e 0xa421d40058012 0x4089805e801f) (w 0x10ec0378ab88027 0xa7c60b82d30026 0x3c0b880068027 0x1400480310026))) (q (q (w 0x1ee461885128027 0x4e00480310026 0x112c4c4850318c5 0x1a3c5a58c4f0672) (w 0xd440618a3308ae 0x1c01883d7092a 0x4c4a18001000a 0x14018800f0012)) (q (w 0x3e00480131286 0x3c3d680030f69 0x1bc4b040038026 0xf451780e9053e) (w 0x1eda007c03117de 0x10ec00787b91486 0x24297800100be 0x2a000c0050006)))) (q (q (q (w 0x32000c0010006 0x600080038012 0x282400080090f3d 0x400480310262) (w 0x24018813112fe 0x18e43f040018002 0x229c31c88f2800b 0x1c00e806f047e)) (q (w 0x240028c310002 0x2e00e8000800b 0x1e42e180290f71 0x24018803b0876) (w 0xc00580050002 0x1c45380e08007 0x4401c80030002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h62 h91 h95 h97 h103 h104 h108 h114 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,Z953,Z1886,(R (R Z2960 u123 123) u125 125)⟩,⟨Z331,(R (R Z1155 u31 31) u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z3274 63)⟩,⟨(R (R Z588 u44 44) u140 140),(R u82 Z1322 82),(R Z2381 u126 126),Z3916⟩,⟨(R u95 Z767 95),Z1532,(R Z2699 u114 114),Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u98 Z1949 98),(R (R Z3016 u114 114) u126 126)⟩,⟨Z387,Z1188,(R u108 Z2259 108),Z3505⟩,⟨Z632,Z1398,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3938⟩,⟨Z791,(R (R Z1628 u31 31) u160 160),(R (R Z2750 u119 119) u125 125),Z4028⟩⟩,⟨⟨(R Z191 u66 66),Z1064,Z2076,(R u63 Z3136 63)⟩,⟨(R u65 Z447 65),Z1218,(R Z2299 u173 173),Z3704⟩,⟨Z664,Z1439,Z2600,Z3958⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),Z4050⟩⟩,⟨⟨Z247,(R u82 Z1113 82),(R Z2115 u97 97),(R u63 Z3232 63)⟩,⟨Z519,Z1268,(R u62 Z2337 62),Z3895⟩,⟨Z717,(R Z1498 u125 125),Z2653,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z969 u91 91),(R u103 Z1893 103),Z2965⟩,⟨(R u103 Z336 103),(R u95 Z1160 95),(R u108 Z2200 108),Z3325⟩,⟨Z599,(R u82 Z1331 82),(R u63 Z2394 63),Z3922⟩,⟨Z779,(R Z1548 u126 126),Z2710,Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3093 u59 59) u188 188)⟩,⟨(R Z402 u104 104),Z1196,(R u108 Z2266 108),Z3547⟩,⟨Z648,Z1402,Z2512,Z3943⟩,⟨Z795,(R u95 Z1633 95),(R u62 Z2767 62),Z4032⟩⟩,⟨⟨(R u1 Z213 1),Z1072,Z2093,(R u63 Z3140 63)⟩,⟨Z455,Z1225,Z2309,Z3774⟩,⟨Z669,Z1447,(R (R Z2620 u59 59) u179 179),(R Z3964 u91 91)⟩,⟨Z819,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z4056⟩⟩,⟨⟨Z282,(R u82 Z1120 82),(R u34 Z2135 34),(R u63 Z3239 63)⟩,⟨Z531,(R Z1283 u91 91),(R u62 Z2343 62),Z3900⟩,⟨Z721,Z1503,Z2671,Z3987⟩,⟨(R u82 Z902 82),(R u108 (R u98 Z1827 98) 108),Z2912,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4130,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),(R u34 Z1911 34),(R u62 Z2972 62)⟩,⟨(R u103 Z345 103),Z1167,(R u108 Z2250 108),Z3488⟩,⟨(R u108 Z607 108),Z1349,Z2444,Z3926⟩,⟨Z783,(R u127 (R u95 Z1589 95) 127),(R Z2726 u181 181),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z146,Z4156,Z146,Z146⟩,Z1037,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3112⟩,⟨Z406,Z1202,(R u108 Z2270 108),Z3632⟩,⟨Z653,Z1412,(R (R Z2538 u97 97) u114 114),Z3947⟩,⟨Z805,(R u95 Z1638 95),Z2783,(R Z4039 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1082 18),Z2100,(R u62 Z3192 62)⟩,⟨Z488,Z1229,(R Z2324 u111 111),Z3817⟩,⟨(R Z694 u142 142),(R (R Z1470 u31 31) u157 157),Z2636,Z3970⟩,⟨Z823,(R u103 Z1778 103),Z2871,Z4062⟩⟩,⟨⟨(R Z296 u66 66),Z1130,(R u108 (R u98 Z2154 98) 108),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z545,(R u18 Z1290 18),Z2357,Z3904⟩,⟨Z752,(R u62 Z1509 62),Z2680,Z3995⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z1840 98) 108),(R (R Z2933 u59 59) u185 185),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u98 Z1936 98),Z2995⟩,⟨(R Z377 u136 136),Z1182,(R u108 Z2255 108),Z3495⟩,⟨Z621,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2458 u44 44) u176 176),Z3934⟩,⟨Z787,(R u95 (R Z1600 u91 91) 95),Z2745,Z4023⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,Z1053,Z2030,(R u63 (R u62 Z3126 62) 63)⟩,⟨(R u65 Z440 65),Z1212,Z2276,Z3642⟩,⟨Z658,Z1433,(R u34 (R u18 Z2560 18) 34),Z3953⟩,⟨Z811,(R u34 (R u1 Z1666 1) 34),(R (R Z2805 u114 114) u126 126),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1094 18),Z2109,(R (R u62 Z3199 62) u190 190)⟩,⟨(R Z509 u66 66),Z1248,Z2329,Z3849⟩,⟨Z705,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1790 103),(R Z2883 u184 184),Z4069⟩⟩,⟨⟨Z314,(R (R Z1150 u31 31) u151 151),(R u98 Z2161 98),(R u63 Z3270 63)⟩,⟨(R Z559 u91 91),(R u18 Z1299 18),Z2368,Z3912⟩,⟨(R u95 Z758 95),(R u62 Z1515 62),Z2691,Z3999⟩,⟨Z934,(R Z1875 u39 39),Z2947,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z962,Z1887,(R (R Z2961 u123 123) u125 125)⟩,⟨Z332,Z1156,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R Z590 u44 44) u140 140),(R u82 Z1323 82),(R u63 Z2385 63),Z3918⟩,⟨(R Z772 u111 111),Z1534,Z2700,Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4143,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1950 98),(R (R Z3017 u114 114) u126 126)⟩,⟨Z391,Z1190,(R u108 Z2261 108),Z3517⟩,⟨Z634,Z1399,Z2488,Z3940⟩,⟨Z792,(R (R Z1629 u31 31) u160 160),(R (R Z2752 u119 119) u125 125),Z4029⟩⟩,⟨⟨(R u1 Z200 1),Z1065,Z2086,(R u63 Z3137 63)⟩,⟨(R u65 Z449 65),Z1222,(R Z2300 u173 173),Z3756⟩,⟨Z665,(R Z1441 u91 91),Z2613,Z3959⟩,⟨Z816,(R u98 Z1735 98),(R u63 Z2821 63),Z4051⟩⟩,⟨⟨Z262,(R u82 Z1114 82),(R u34 Z2125 34),(R u63 Z3234 63)⟩,⟨Z522,Z1271,(R u62 Z2339 62),Z3896⟩,⟨Z718,Z1500,Z2664,(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u103 Z1894 103),(R u62 Z2966 62)⟩,⟨(R u103 Z341 103),Z1161,(R u108 Z2205 108),Z3327⟩,⟨(R u108 Z600 108),(R u82 Z1332 82),(R u63 Z2398 63),(R Z3923 u91 91)⟩,⟨Z780,(R Z1551 u126 126),Z2713,Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R (R (R u103 Z2006 103) u104 104) u111 111),(R (R (R Z3094 u44 44) u59 59) u188 188)⟩,⟨(R Z403 u104 104),Z1197,(R u108 Z2267 108),Z3553⟩,⟨Z650,Z1403,Z2513,(R Z3944 u91 91)⟩,⟨Z796,(R u95 Z1634 95),(R u62 Z2768 62),(R Z4034 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),Z1074,Z2094,(R u62 Z3183 62)⟩,⟨Z459,Z1226,Z2311,Z3794⟩,⟨Z670,Z1452,Z2623,Z3965⟩,⟨Z820,Z1746,Z2862,Z4059⟩⟩,⟨⟨Z287,(R u82 Z1121 82),(R u108 (R u98 Z2145 98) 108),(R u63 Z3244 63)⟩,⟨Z539,(R Z1285 u91 91),Z2344,(R Z3901 u91 91)⟩,⟨Z722,(R u62 Z1504 62),Z2673,Z3988⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2919,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u18 Z985 18),(R u34 Z1916 34),(R u62 Z2977 62)⟩,⟨(R u103 Z346 103),(R u95 Z1169 95),(R u108 Z2252 108),Z3489⟩,⟨(R u108 Z611 108),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2450,Z3929⟩,⟨Z784,(R u127 (R u95 Z1594 95) 127),Z2732,Z4018⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,Z1038,Z2025,(R u108 Z3117 108)⟩,⟨(R u1 Z411 1),Z1208,(R u108 Z2271 108),Z3633⟩,⟨Z654,Z1413,(R (R Z2539 u97 97) u114 114),Z3950⟩,⟨Z807,(R u95 Z1640 95),Z2789,(R Z4040 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1083 18),Z2102,(R u62 Z3194 62)⟩,⟨Z491,Z1235,(R (R Z2325 u111 111) u125 125),Z3821⟩,⟨(R Z695 u142 142),(R (R Z1471 u31 31) u157 157),(R (R Z2641 u119 119) u123 123),Z3971⟩,⟨Z824,(R u103 Z1779 103),Z2878,Z4063⟩⟩,⟨⟨(R Z298 u66 66),Z1133,(R u108 (R u98 Z2157 98) 108),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z547,(R u18 Z1293 18),Z2359,Z3907⟩,⟨(R u95 Z753 95),(R u62 Z1510 62),Z2681,Z3996⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1841 98),(R (R Z2934 u59 59) u185 185),Z4095⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4137,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3001⟩,⟨Z380,Z1184,(R u108 Z2256 108),Z3496⟩,⟨Z622,Z1394,(R Z2459 u176 176),Z3935⟩,⟨Z788,Z1606,(R (R Z2747 u119 119) u125 125),Z4024⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1057,Z2031,(R u63 (R u62 Z3127 62) 63)⟩,⟨(R u65 Z441 65),Z1215,Z2282,Z3661⟩,⟨Z659,Z1436,(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z812,(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1103 82),(R Z2111 u97 97),(R (R u62 Z3200 62) u190 190)⟩,⟨(R Z510 u66 66),Z1259,(R u62 Z2332 62),Z3854⟩,⟨Z711,(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1791 103),(R Z2884 u184 184),Z4070⟩⟩,⟨⟨Z317,(R (R Z1151 u31 31) u151 151),Z2170,(R u63 Z3271 63)⟩,⟨(R Z562 u91 91),(R u18 Z1303 18),Z2370,Z3913⟩,⟨Z761,(R u62 Z1516 62),Z2692,Z4000⟩,⟨Z935,(R u103 Z1880 103),Z2948,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z964 u91 91),Z1888,(R Z2962 u123 123)⟩,⟨(R u103 Z333 103),(R u95 Z1157 95),(R (R Z2196 u59 59) u171 171),Z3318⟩,⟨Z593,(R u82 Z1325 82),(R u63 Z2388 63),Z3919⟩,⟨Z777,Z1538,Z2703,Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4145,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R Z1955 u104 104),Z3071⟩,⟨Z400,Z1191,(R u108 Z2262 108),Z3521⟩,⟨Z645,Z1400,Z2499,Z3941⟩,⟨Z793,(R (R Z1630 u31 31) u160 160),Z2753,Z4030⟩⟩,⟨⟨(R u1 Z206 1),Z1069,Z2089,(R u63 Z3138 63)⟩,⟨(R u65 Z450 65),Z1223,(R Z2302 u173 173),Z3765⟩,⟨Z667,(R Z1442 u91 91),(R (R Z2615 u59 59) u179 179),Z3962⟩,⟨Z817,(R u98 Z1736 98),(R u63 Z2824 63),Z4054⟩⟩,⟨⟨Z275,(R u82 Z1115 82),(R u34 Z2126 34),(R u63 Z3235 63)⟩,⟨Z524,Z1280,(R u62 Z2341 62),Z3897⟩,⟨Z719,Z1501,Z2665,(R Z3984 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z1898,Z2968⟩,⟨(R u103 Z342 103),(R u95 Z1163 95),Z2211,Z3328⟩,⟨Z605,(R u82 Z1334 82),(R u63 Z2401 63),Z3924⟩,⟨Z781,(R u127 (R u95 Z1583 95) 127),(R Z2721 u181 181),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R (R Z3096 u44 44) u59 59) u188 188)⟩,⟨(R Z404 u104 104),Z1199,(R u108 Z2268 108),Z3559⟩,⟨Z651,Z1404,Z2525,Z3945⟩,⟨Z797,(R u95 Z1635 95),Z2776,(R Z4035 u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1077 18),Z2096,(R u62 Z3184 62)⟩,⟨(R Z484 u2 2),Z1227,Z2320,Z3800⟩,⟨Z671,Z1465,Z2624,Z3966⟩,⟨Z821,(R Z1769 u39 39),Z2863,Z4060⟩⟩,⟨⟨Z288,Z1126,(R u98 Z2148 98),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z542,(R Z1287 u91 91),(R u62 Z2345 62),Z3902⟩,⟨Z723,(R u62 Z1507 62),Z2678,Z3989⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2921,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2989⟩,⟨Z347,(R u95 Z1172 95),(R u108 Z2253 108),Z3491⟩,⟨Z612,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2456 u44 44) u176 176),Z3930⟩,⟨Z785,(R u127 (R u95 Z1595 95) 127),Z2733,Z4019⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,Z1046,Z2027,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1210,(R u108 Z2273 108),Z3639⟩,⟨Z656,Z1414,(R u34 (R u18 Z2551 18) 34),Z3951⟩,⟨Z808,(R Z1658 u128 128),Z2795,(R Z4041 u91 91)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1087 18),Z2103,(R u62 Z3196 62)⟩,⟨Z497,Z1236,(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z702,(R (R Z1473 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),Z3972⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R Z2880 u184 184),Z4065⟩⟩,⟨⟨Z300,Z1136,(R u108 (R u98 Z2158 98) 108),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z551,(R u18 Z1296 18),Z2362,Z3908⟩,⟨Z755,(R u62 Z1513 62),Z2682,Z3997⟩,⟨Z917,Z1852,(R (R Z2935 u59 59) u185 185),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z3007⟩,⟨Z382,Z1185,(R u108 Z2257 108),Z3498⟩,⟨Z628,Z1395,(R (R Z2460 u44 44) u176 176),Z3936⟩,⟨Z789,Z1617,(R (R Z2748 u119 119) u125 125),Z4025⟩⟩,⟨⟨⟨Z187,Z4165,Z187,Z187⟩,Z1058,Z2064,(R u63 (R u62 Z3128 62) 63)⟩,⟨(R u65 Z443 65),Z1216,Z2283,Z3670⟩,⟨Z660,Z1437,Z2594,Z3956⟩,⟨Z813,(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1107 82),(R Z2112 u97 97),(R (R u62 Z3201 62) u190 190)⟩,⟨Z512,Z1260,Z2333,Z3866⟩,⟨Z714,(R u95 Z1487 95),Z2647,Z3978⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2898,Z4071⟩⟩,⟨⟨Z328,(R (R Z1153 u31 31) u151 151),Z2183,(R u63 Z3272 63)⟩,⟨(R Z564 u91 91),(R u82 Z1316 82),(R Z2376 u126 126),Z3914⟩,⟨(R u95 Z762 95),Z1528,(R Z2696 u114 114),Z4005⟩,⟨Z940,(R u103 Z1881 103),Z2958,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z967 u91 91),(R u103 Z1892 103),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u103 Z335 103),Z1158,(R u108 Z2198 108),Z3324⟩,⟨Z594,(R u82 Z1329 82),(R u63 Z2392 63),Z3921⟩,⟨Z778,Z1540,Z2704,Z4010⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u103 Z1997 103),(R (R (R Z3092 u44 44) u59 59) u188 188)⟩,⟨(R Z401 u104 104),Z1192,(R u108 Z2265 108),Z3525⟩,⟨Z646,Z1401,Z2511,Z3942⟩,⟨Z794,(R (R Z1631 u31 31) u160 160),(R u62 Z2755 62),Z4031⟩⟩,⟨⟨(R u1 Z211 1),Z1070,Z2091,(R u63 Z3139 63)⟩,⟨(R u65 Z452 65),Z1224,Z2307,Z3773⟩,⟨Z668,(R Z1444 u91 91),(R (R Z2616 u59 59) u179 179),Z3963⟩,⟨Z818,(R u98 Z1739 98),(R Z2829 u39 39),Z4055⟩⟩,⟨⟨Z277,(R u82 Z1119 82),(R u34 Z2134 34),(R u63 Z3238 63)⟩,⟨Z529,(R Z1282 u91 91),Z2342,Z3899⟩,⟨Z720,Z1502,Z2670,Z3986⟩,⟨(R u82 Z901 82),(R u34 Z1812 34),(R (R Z2911 u104 104) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R Z1903 u97 97),Z2969⟩,⟨(R u103 Z344 103),(R u95 Z1166 95),(R (R Z2222 u111 111) u123 123),Z3412⟩,⟨(R u108 Z606 108),Z1337,Z2435,Z3925⟩,⟨Z782,(R u127 (R u95 Z1588 95) 127),(R Z2722 u181 181),Z4014⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1032,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R u108 Z3111 108)⟩,⟨(R Z405 u104 104),Z1200,(R u108 Z2269 108),Z3613⟩,⟨Z652,Z1407,(R (R Z2537 u97 97) u114 114),Z3946⟩,⟨Z804,(R u95 Z1637 95),Z2782,(R Z4036 u91 91)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1081 18),Z2097,(R u62 Z3190 62)⟩,⟨Z486,Z1228,(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨Z690,(R (R Z1469 u31 31) u157 157),Z2630,Z3967⟩,⟨Z822,(R u103 Z1777 103),Z2869,Z4061⟩⟩,⟨⟨Z293,Z1129,(R u98 Z2151 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z543,Z1288,Z2356,Z3903⟩,⟨Z724,Z1508,Z2679,Z3991⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1839 98) 108),Z2922,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2994⟩,⟨Z353,(R Z1178 u119 119),(R u108 Z2254 108),Z3493⟩,⟨Z618,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2457 u44 44) u176 176),Z3931⟩,⟨Z786,(R u127 (R u95 Z1599 95) 127),Z2736,Z4020⟩⟩,⟨⟨⟨Z175,Z4160,Z175,Z175⟩,Z1048,Z2028,(R u63 (R u62 Z3125 62) 63)⟩,⟨(R u65 Z437 65),Z1211,(R u108 Z2275 108),Z3641⟩,⟨Z657,Z1432,(R u34 (R u18 Z2557 18) 34),Z3952⟩,⟨Z810,(R u34 (R u1 Z1663 1) 34),(R (R Z2804 u114 114) u126 126),(R Z4044 u91 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1089 18),Z2106,(R (R u62 Z3198 62) u190 190)⟩,⟨Z498,Z1247,(R (R Z2328 u111 111) u125 125),Z3847⟩,⟨Z703,Z1478,(R Z2643 u119 119),Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1789 103),(R Z2881 u184 184),Z4068⟩⟩,⟨⟨Z308,Z1142,(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨Z556,(R u18 Z1297 18),Z2364,Z3909⟩,⟨(R u95 Z756 95),Z1514,Z2690,Z3998⟩,⟨Z922,(R Z1874 u39 39),(R (R Z2938 u59 59) u185 185),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z3012 u114 114) u126 126)⟩,⟨Z385,Z1187,(R u108 Z2258 108),Z3500⟩,⟨Z630,Z1397,(R u108 Z2474 108),Z3937⟩,⟨Z790,Z1623,(R Z2749 u119 119),Z4026⟩⟩,⟨⟨(R Z190 u66 66),Z1059,Z2067,(R u63 Z3135 63)⟩,⟨(R u65 Z446 65),Z1217,(R Z2297 u173 173),Z3697⟩,⟨Z663,Z1438,Z2595,Z3957⟩,⟨Z814,(R u34 Z1714 34),(R u63 Z2815 63),(R Z4048 u91 91)⟩⟩,⟨⟨Z244,(R u82 Z1109 82),(R Z2114 u97 97),(R (R u62 Z3202 62) u190 190)⟩,⟨Z518,Z1267,(R u62 Z2335 62),Z3868⟩,⟨Z716,Z1490,Z2652,Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4073⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1154 u31 31) u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3273 63)⟩,⟨Z565,(R u82 Z1319 82),(R Z2380 u126 126),Z3915⟩,⟨(R u95 Z764 95),Z1529,(R Z2697 u114 114),Z4006⟩,⟨Z950,(R u103 Z1882 103),(R (R Z2959 u123 123) u125 125),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
