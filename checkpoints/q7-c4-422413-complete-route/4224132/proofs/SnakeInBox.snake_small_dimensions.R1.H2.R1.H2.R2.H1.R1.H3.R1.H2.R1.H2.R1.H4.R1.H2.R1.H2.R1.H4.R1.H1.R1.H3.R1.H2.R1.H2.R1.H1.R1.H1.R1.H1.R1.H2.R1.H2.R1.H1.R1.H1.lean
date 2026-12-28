import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2241822 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 126454307012636) (lf 548871) (lf 548871)) (lf 127005875298439) (lf 102158438020455122562727954) (lf 16712114419)) (node (node (lf 1812111379) (lf 13087752250) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 122060556427474) (lf 3260681)) (node (node (lf 10330428900450345598996) (lf 133056611369066) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399648939) (lf 61029942616135) (lf 3162439)) (node (lf 8117414157133615890572) (lf 1745097) (lf 138554573168844) (lf 3252619))) (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 10994520700901422022666) (lf 7852499029) (lf 136905574121656)) (node (node (lf 14161240211) (lf 128655746220096) (lf 14161240211) (lf 14161240211)) (lf 2007189) (lf 6241755165) (lf 3408159)) (node (lf 32437673631771) (lf 68723839311901) (lf 62129454243913) (lf 3440987)) (node (lf 122056462254230) (lf 14564270217) (lf 1974385) (lf 3408255))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 1540282755446259734) (lf 139104597278908)) (node (node (lf 47830836387863) (lf 16241279043) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 778331) (lf 3309867)) (node (lf 102814874558603) (lf 35738222010401) (lf 61030211084387) (lf 3309923)) (node (lf 4362346525) (lf 15906611405) (lf 132507057856721) (lf 126453501706256))) (node (node (node (lf 17043571204103) (lf 16912859260) (lf 17043571204103) (lf 17043571204103)) (lf 11216124826914660876304) (lf 977398781112287384) (lf 1056881)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184567) (lf 12987084340327048937504) (lf 3506491)) (node (lf 85837127537679366701088780) (lf 1597507) (lf 129758144512170) (lf 3244399)) (node (lf 864779649745617040) (lf 16174948553) (lf 1666395090623021106) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 133604958691475) (lf 139104933028053)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 120960977617050) (lf 3277077)) (node (node (lf 84122774184073) (lf 136355548954736) (lf 84122774184073) (lf 84122774184073)) (lf 103366643826842) (lf 13208364209916567371846) (lf 3162443)) (node (lf 10551960966121102983190) (lf 56630687883271) (lf 7449960551) (lf 3449251))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 14832804051) (lf 2072701)) (node (node (lf 1243039678253408274) (lf 138551351017536) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 31339772796951) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 50029859659795) (lf 106115557187741) (lf 66528037642313) (lf 3277149)) (node (lf 35736342749213) (lf 58829979607051) (lf 62129856913489) (lf 3539327))) (node (node (node (lf 5033385995) (lf 12483674170) (lf 5033385995) (lf 5033385995)) (lf 131403519221927) (lf 122610110881943) (lf 1056863)) (node (node (lf 47830836371475) (lf 16912449603) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 6376087583) (lf 3277107)) (node (lf 120407194820755) (lf 11806492703664571351088) (lf 61030076801099) (lf 3178857)) (node (lf 88521357631641) (lf 1949904) (lf 1085498367919587536) (lf 136349106503696))) (node (node (node (lf 44533509398541) (lf 13087719478) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607889) (lf 1794139) (lf 3187075)) (node (node (lf 100615985488019) (lf 138553095848026) (lf 100615985488019) (lf 100615985488019)) (lf 16711622809) (lf 63229100089443) (lf 3375425)) (node (lf 121506840682651) (lf 811075) (lf 62129722712109) (lf 3408241)) (node (lf 417827) (lf 132505178546321) (lf 134156727763122) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 100066161770526) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 8929206034056162730178) (lf 2039929)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 1515699) (lf 6241869901) (lf 3424537)) (node (node (lf 119307280490633) (lf 138555109113976) (lf 119307280490633) (lf 119307280490633)) (lf 35738222026797) (lf 128108608643239) (lf 3342675)) (node (lf 88521357615255) (lf 7047028807) (lf 1974511) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 12482723875) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 128655344099466) (lf 16443449557) (lf 68726792364093)) (node (node (lf 10537312403) (lf 14631329882) (lf 10537312403) (lf 10537312403)) (lf 1396146124410372118) (lf 121510733389981) (lf 3309861)) (node (lf 50031738707987) (lf 139100906021021) (lf 136905372803303) (lf 3408225)) (node (lf 2214846489) (lf 5436448843) (lf 62129722499121) (lf 11678122000))) (node (node (node (lf 11476885643) (lf 14362722390) (lf 11476885643) (lf 11476885643)) (lf 130853696299174) (lf 136903762043093) (lf 1949918)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023593) (lf 14967070879) (lf 3408183)) (node (lf 120409073868947) (lf 106115557171377) (lf 13355938164705535475754) (lf 3359083)) (node (lf 106113677910169) (lf 1712209) (lf 1085497268139327664) (lf 10200834072))) (node (node (node (lf 114910844690577) (lf 126456051843126) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 12765570287955625001034) (lf 3293443)) (node (node (lf 118208171532423) (lf 16643981413) (lf 118208171532423) (lf 118208171532423)) (lf 33539064487963) (lf 133056343859394) (lf 3506497)) (node (lf 121506572230797) (lf 630851) (lf 110016382146554406048989228) (lf 3359091)) (node (lf 1368103) (lf 63227757764691) (lf 66528306159701) (lf 86871887822876)))) (node (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (lf 89464347826477860678582280) (lf 8929206034056095482002) (lf 1693423836756607032)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 1548473) (lf 68725718605853) (lf 3391773)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 130857454854310) (lf 3490135)) (node (lf 999887088878043286) (lf 14564335817) (lf 16040943791) (lf 3506557))) (node (node (node (lf 109961364447366) (lf 14630469667) (lf 109961364447366) (lf 109961364447366)) (lf 3020251149) (lf 1761367) (lf 14020102025498287898684)) (node (node (lf 17044108140563) (lf 15704342595) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135846) (lf 1135028616763703500) (lf 3309863)) (node (lf 87421711769739) (lf 16980091037) (lf 131957033582792) (lf 3514795)) (node (lf 35736342732825) (lf 7315529805) (lf 111225898279995991998988336) (lf 9664225296))) (node (node (node (lf 112710479126669) (lf 15704899690) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 136903762043033) (lf 8658067521)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 12953526455) (lf 6241787937) (lf 3211577)) (node (lf 8043618172539944263818) (lf 106115490054320) (lf 130857723322594) (lf 3309933)) (node (lf 106113677893777) (lf 5436416017) (lf 63228563054643) (lf 105563317338136))) (node (node (node (lf 936845490254913676) (lf 136351656640566) (lf 936845490254913676) (lf 936845490254913676)) (lf 11289668611578869858322) (lf 122610379350227) (lf 3482023)) (node (node (lf 7896026205551489900690) (lf 133056342933606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1414163272303001642) (lf 893029) (lf 3227973)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 139104127639757) (lf 3539315)) (node (lf 10847144904496058220550) (lf 63227757748243) (lf 13724936101522781798484) (lf 105563585773596))))) (node (node (node (node (node (lf 548875) (lf 128653330300956) (lf 548875) (lf 548875)) (lf 100067236438150) (lf 120410953392339) (lf 139104664576213)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 16308953267) (lf 999920078253867162) (lf 3211535)) (node (node (lf 10330428900450345598984) (lf 136355146301546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 102816351084699) (lf 61029942616103) (lf 3211591)) (node (lf 1302559) (lf 1745101) (lf 1957999) (lf 3375481))) (node (node (node (lf 4764917767) (lf 128653464518686) (lf 4764917767) (lf 4764917767)) (lf 10994736873683535806474) (lf 6241820693) (lf 136905573990584)) (node (node (lf 14161436819) (lf 131954281152576) (lf 14161436819) (lf 14161436819)) (lf 1098981675520901268) (lf 8389369885) (lf 3440927)) (node (lf 50029859676187) (lf 68723570745373) (lf 62129454243881) (lf 3490139)) (node (lf 1318945) (lf 15638012041) (lf 62129856946281) (lf 3441023))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 47830433718279) (lf 16241942642) (lf 47830433718279) (lf 47830433718279)) (lf 35737953558569) (lf 778327) (lf 3326251)) (node (lf 120407060603019) (lf 35738221944865) (lf 61030211084363) (lf 3342691)) (node (lf 2214797329) (lf 15906480269) (lf 132507057856689) (lf 128652524994576))) (node (node (node (lf 1215980696489771014) (lf 102266795671606) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 106114751783057) (lf 1117012018962530456) (lf 8657969217)) (node (node (lf 100615582834823) (lf 131956025983066) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 1585337443887480864) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 581699) (lf 130857656139946) (lf 3285391)) (node (lf 864779649611399312) (lf 14027399313) (lf 134706483716307) (lf 10201374744)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 133605361377491) (lf 16980582645)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 122060489244826) (lf 3162391)) (node (node (lf 101715631349911) (lf 138554572243056) (lf 101715631349911) (lf 101715631349911)) (lf 103366643761306) (lf 13208364209916567371814) (lf 3342667)) (node (lf 10551960966121102983182) (lf 12027736542807803314182) (lf 1648379043718709350) (lf 3506553))) (node (node (node (lf 91269532549255) (lf 138549069316126) (lf 91269532549255) (lf 91269532549255)) (lf 129205167022219) (lf 16443416787) (lf 68727329366109)) (node (node (lf 1243039678521843730) (lf 14362001475) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1396146674501828646) (lf 139103053766869) (lf 3195173)) (node (lf 32437673615371) (lf 139101174472891) (lf 66528037642281) (lf 3342685)) (node (lf 2214846493) (lf 12175256454401242972170) (lf 62129856913457) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 12886327360) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 122609976631447) (lf 909407)) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136297) (lf 6376054815) (lf 3309875)) (node (lf 102815008776331) (lf 11806492703664571351072) (lf 61030076801067) (lf 3211625)) (node (lf 88521357631633) (lf 15973728464) (lf 1085498367919587504) (lf 138548129792016))) (node (node (node (lf 97316510998665) (lf 117659958689846) (lf 97316510998665) (lf 97316510998665)) (lf 105564995960976) (lf 51133398278219) (lf 3195139)) (node (node (lf 118208171532435) (lf 15704342629) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184537) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 86322065875085) (lf 1728707) (lf 68726792478765) (lf 3457393)) (node (lf 811043) (lf 1080978823225868432) (lf 133605831098546) (lf 133051108442136)))) (node (node (node (node (lf 106662426919046) (lf 102265185058846) (lf 106662426919046) (lf 106662426919046)) (lf 7046832169) (lf 8043744303020015894674) (lf 66528306077753)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 1548467) (lf 8389369947) (lf 3490073)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 130857454854370) (lf 3359063)) (node (lf 122606352326807) (lf 7047094345) (lf 16175194287) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 12885426211) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064422538) (lf 14564368533) (lf 14020102025498824900700)) (node (node (lf 10537345173) (lf 827459) (lf 10537345173) (lf 10537345173)) (lf 101717107957911) (lf 139103053766813) (lf 3326245)) (node (lf 50031738707979) (lf 12953559197) (lf 132506789404873) (lf 3440993)) (node (lf 35736342749201) (lf 6241755211) (lf 62129454063665) (lf 100065222246416))) (node (node (node (lf 93468824273035) (lf 14631157850) (lf 93468824273035) (lf 93468824273035)) (lf 130853629149350) (lf 119311441764505) (lf 8658067577)) (node (node (lf 84022336846697872777953286) (lf 128657222615126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023577) (lf 1827031) (lf 3424567)) (node (lf 120409073868939) (lf 106115557105825) (lf 13355938164705535279146) (lf 3391851)) (node (lf 106113677910161) (lf 7583965261) (lf 1990771) (lf 11678187544))) (node (node (node (lf 792721505079361672) (lf 128655075131446) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 12765570287955625000986) (lf 3326211)) (node (node (lf 118209782210711) (lf 16912449637) (lf 118209782210711) (lf 118209782210711)) (lf 33539064422427) (lf 133056612294850) (lf 3522881)) (node (lf 121506840682645) (lf 630857) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 56628540153895) (lf 63228026200147) (lf 68727329415253) (lf 11678220316)))) (node (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (lf 1400875) (lf 1744981) (lf 1693423836756508728)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 1515669) (lf 8389369941) (lf 3490077)) (node (lf 1269787) (lf 68723570860061) (lf 130857387704486) (lf 3539287)) (node (lf 999887088878043286) (lf 15638077641) (lf 1958119) (lf 3539325))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 47834326425623) (lf 139104664527069)) (node (node (lf 47830433718291) (lf 15705071722) (lf 47830433718291) (lf 47830433718291)) (lf 101167352135830) (lf 995415378645057692) (lf 3457321)) (node (lf 102815008792731) (lf 1135012671898730652) (lf 136355080093896) (lf 3539297)) (node (lf 2214830105) (lf 7315628109) (lf 111225898279995991730552880) (lf 13087408144))) (node (node (node (lf 112159850864778) (lf 16107552880) (lf 112159850864778) (lf 112159850864778)) (lf 35737416572945) (lf 136903762026649) (lf 8658034801)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 12416639129) (lf 1585337443887579216) (lf 3359035)) (node (lf 8043618172539877081226) (lf 106115490054304) (lf 1071986469458690218) (lf 3342701)) (node (lf 106113677861009) (lf 7583965201) (lf 1666395641519816786) (lf 10201096216))) (node (node (node (lf 936845490254913672) (lf 138550679928886) (lf 936845490254913672) (lf 936845490254913672)) (lf 11289920813158002606098) (lf 122610379350171) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 136354877866086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1414163272303001626) (lf 958565) (lf 3260741)) (node (lf 8117288054694580748428) (lf 1646787) (lf 139104396091597) (lf 3277173)) (node (lf 100617059360903) (lf 63228026183699) (lf 13724936103172250566740) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 126456052433063) (lf 133605092925651) (lf 16980549875)) (node (node (lf 5570207763) (lf 119859250413626) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 999920078253867162) (lf 3244303)) (node (node (lf 10330428900450345582600) (lf 138554169589866) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846779546229620890) (lf 61029808365639) (lf 3293511)) (node (lf 18144022454295) (lf 116561924391106) (lf 7584211051) (lf 3408249))) (node (node (node (lf 4765048839) (lf 131951999451166) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 7852433429) (lf 136904768684216)) (node (node (lf 7748434236364146507923) (lf 133053792796736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 68725718556701) (lf 3490079)) (node (lf 50031738724379) (lf 11658900734477227884572) (lf 66527500755017) (lf 3539291)) (node (lf 18144022470681) (lf 1044953874766045320) (lf 62129856946257) (lf 3473791))) (node (node (node (lf 5033287691) (lf 16912449571) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 122610110882003) (lf 1139544861982818492)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 778271) (lf 3244337)) (node (lf 120409073885339) (lf 35737953509409) (lf 61030211084331) (lf 3424615)) (node (lf 4362346521) (lf 15973728464) (lf 132507057660081) (lf 131951059927056))) (node (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 1117012018962432152) (lf 1056833)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 12953526425) (lf 1585337443753263136) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 614467) (lf 1941613) (lf 3309935)) (node (lf 319523) (lf 16174948497) (lf 134156727894226) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 133605092909203) (lf 16712114389)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 1810525) (lf 3293463)) (node (node (lf 119307817394327) (lf 136355683172466) (lf 119307817394327) (lf 119307817394327)) (lf 102816283967642) (lf 13208364209366475784230) (lf 3162451)) (node (lf 10551960966121102950414) (lf 1646665) (lf 16175194347) (lf 3539321))) (node (node (node (lf 1122313) (lf 1425443) (lf 1122313) (lf 1122313)) (lf 102266259726474) (lf 14295916693) (lf 68727329366077)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828630) (lf 121510733455517) (lf 3227941)) (node (lf 50029859659787) (lf 12685107357) (lf 108807456308923179341512744) (lf 3318163)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 62129856716849) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 1425475) (lf 10403029131) (lf 10403029131)) (lf 1071953480082866342) (lf 122060287959190) (lf 210015311741022)) (node (node (lf 47830836371463) (lf 119861129461846) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136281) (lf 14967070935) (lf 3326259)) (node (lf 120407194820747) (lf 11806492703664571285536) (lf 61030076604459) (lf 3309929)) (node (lf 106113677910173) (lf 15973728464) (lf 1085498367919390896) (lf 85772107743256))) (node (node (node (lf 114910844559501) (lf 119858981978166) (lf 114910844559501) (lf 114910844559501)) (lf 131953275027600) (lf 51133398278171) (lf 3227907)) (node (node (lf 118209782145171) (lf 16107044965) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 133606435250403) (lf 3440961)) (node (lf 121506572230805) (lf 1859779) (lf 68727060930637) (lf 3482023)) (node (lf 368681) (lf 1728595) (lf 2007157) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 8929188018558074372242) (lf 1693423836756607080)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 1466517) (lf 6241869853) (lf 3522841)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 1071984270166999206) (lf 3408215)) (node (lf 122606218076311) (lf 5436416009) (lf 16040943847) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 548899) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 16443482325) (lf 14020102025498824900668)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 139103053717661) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 16980123837) (lf 136904835915977) (lf 3473761)) (node (lf 2214846481) (lf 7315497035) (lf 111225898279995991999184976) (lf 102264245534736))) (node (node (node (lf 42333143965709) (lf 1425509) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 136903762043081) (lf 8658067569)) (node (node (lf 84023517546404981246148614) (lf 131955757547606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279021593) (lf 14967038111) (lf 3506487)) (node (lf 8043492070650799079562) (lf 106115288670369) (lf 13355938164155175485482) (lf 3457387)) (node (lf 88521223381137) (lf 5436448785) (lf 64329148555315) (lf 100065759117336))) (node (node (node (lf 936836693155217544) (lf 131953610063926) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225610002451) (lf 12765570287955624935450) (lf 3350935)) (node (node (lf 118209782145159) (lf 128658296356966) (lf 118209782145159) (lf 118209782145159)) (lf 32439015923739) (lf 827491) (lf 3547567)) (node (lf 103914654638221) (lf 696393) (lf 139104396091627) (lf 3424627)) (node (lf 56628540137479) (lf 63228026216531) (lf 68727597867093) (lf 100066027552796)))) (node (node (node (node (lf 2617368583) (lf 119857371365406) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 6241820755) (lf 136905641238745)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 2007225) (lf 6241820701) (lf 3522845)) (node (lf 17044376608787) (lf 35738221912093) (lf 1908841) (lf 3359067)) (node (lf 122056529404058) (lf 14027399305) (lf 16040911023) (lf 3359103))) (node (node (node (lf 1006739467) (lf 15704342563) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 1540282755446358086) (lf 139104597410012)) (node (node (lf 17044108140551) (lf 16107044931) (lf 17044108140551) (lf 17044108140551)) (lf 101167352037526) (lf 1135028616360984732) (lf 3162411)) (node (lf 120407194837147) (lf 1581121) (lf 136355549880520) (lf 3162467)) (node (lf 35736342732817) (lf 14832771277) (lf 111225898279994892218925104) (lf 117657408552976))) (node (node (node (lf 112160656171146) (lf 16241770610) (lf 112160656171146) (lf 112160656171146)) (lf 62126769446953) (lf 136903761928345) (lf 1056889)) (node (node (lf 87421443301511) (lf 14630559834) (lf 87421443301511) (lf 87421443301511)) (lf 16711622839) (lf 1585318752055590944) (lf 3391803)) (node (lf 1286173) (lf 106115489988768) (lf 1071986469458690218) (lf 3162479)) (node (lf 725166411895472272) (lf 16174948557) (lf 1666395641519816754) (lf 13087473688))) (node (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289920815357025861650) (lf 121510733439131) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414163272302936090) (lf 1892455) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1679555) (lf 131957302051020) (lf 3309941)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 139104933028083) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 126456052375686) (lf 133605361361107) (lf 16443662549)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 16308986035) (lf 122060556427418) (lf 3178773)) (node (node (lf 88520954929301) (lf 133057014022256) (lf 88520954929301) (lf 88520954929301)) (lf 103366643826858) (lf 61029808136231) (lf 3342663)) (node (lf 52229017165847) (lf 56630687899719) (lf 7584211047) (lf 3424633))) (node (node (node (lf 11208302727) (lf 133051511095326) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (lf 31339772796967) (lf 68725718491165) (lf 3522847)) (node (lf 32437673615379) (lf 12953559227) (lf 66527500754985) (lf 3244381)) (node (lf 18144022470673) (lf 58829979623499) (lf 62129856946225) (lf 3506559))) (node (node (node (lf 2885902347) (lf 12215238710) (lf 2885902347) (lf 2885902347)) (lf 131403519221931) (lf 119311441748119) (lf 1056879)) (node (node (lf 30238650327059) (lf 16644595832) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023607) (lf 6376087639) (lf 3162419)) (node (lf 102815008776339) (lf 11806208974138999439392) (lf 59930565173323) (lf 3457383)) (node (lf 4362346513) (lf 1818832) (lf 132506789224625) (lf 133050571571216))) (node (node (node (lf 44531361898509) (lf 12214362166) (lf 44531361898509) (lf 44531361898509)) (lf 132503030849681) (lf 1117012018828214424) (lf 3162371)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 16711688377) (lf 1859683) (lf 3350935)) (node (lf 103914654638235) (lf 680003) (lf 68727060930667) (lf 3375473)) (node (lf 352291) (lf 132505178579089) (lf 134156727894194) (lf 128653061865496)))) (node (node (node (node (lf 1597579) (lf 11678236702) (lf 1597579) (lf 1597579)) (lf 3825606697) (lf 133605361344659) (lf 16980549845)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 6241869909) (lf 3375385)) (node (node (lf 119309428007063) (lf 138554706460786) (lf 119309428007063) (lf 119309428007063)) (lf 1548349) (lf 131407277777123) (lf 3277139)) (node (lf 10551960965571011592206) (lf 5436416071) (lf 16175194343) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 12214255651) (lf 40134926016521) (lf 40134926016521)) (lf 128654538793098) (lf 14832836821) (lf 68727329235005)) (node (node (lf 117108257235091) (lf 14630469699) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 139103053766861) (lf 3260709)) (node (lf 50031738740763) (lf 16980091067) (lf 108807751488355205353373736) (lf 3375457)) (node (lf 35736342749209) (lf 1679437) (lf 62129722695761) (lf 86871082516496))) (node (node (node (lf 11476770955) (lf 1597614) (lf 11476770955) (lf 11476770955)) (lf 130853696299178) (lf 122060220809366) (lf 1958111)) (node (node (lf 47832447049751) (lf 14362124374) (lf 47832447049751) (lf 47832447049751)) (lf 35737953443865) (lf 1827035) (lf 3359031)) (node (lf 120409073901723) (lf 11806492703664302850080) (lf 13355938164705535475786) (lf 3342697)) (node (lf 88521357598865) (lf 1949918) (lf 1085498367650955440) (lf 86871619387416))) (node (node (node (lf 114910844559497) (lf 12214640694) (lf 114910844559497) (lf 114910844559497)) (lf 131954281685136) (lf 51133398212635) (lf 3260675)) (node (node (lf 100615985488007) (lf 16241279077) (lf 100615985488007) (lf 100615985488007)) (lf 33539064487979) (lf 128658297348290) (lf 3473729)) (node (lf 103914386186381) (lf 598083) (lf 68727060930605) (lf 3506545)) (node (lf 1315106069726691362) (lf 50033618231379) (lf 68727597867123) (lf 138548666662936)))) (node (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (lf 7046766601) (lf 8929206032956583854226) (lf 13872528070710125199416)) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (lf 2007219) (lf 68725718605909) (lf 3244315)) (node (lf 7969822190145161576596) (lf 33539064438813) (lf 1071984270166999206) (lf 3424599)) (node (lf 87971601793174) (lf 7047028745) (lf 1958123) (lf 3416479))) (node (node (node (lf 109960827576454) (lf 14362001443) (lf 109960827576454) (lf 109960827576454)) (lf 4094009387) (lf 16443416725) (lf 14020102025498824769596)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 139103053652125) (lf 3211559)) (node (lf 87421711769747) (lf 139101174472861) (lf 136905372803273) (lf 3490145)) (node (lf 4362346527) (lf 6241787981) (lf 111225898279995991999184944) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 15436464230) (lf 86321394720907) (lf 86321394720907)) (lf 35737416605713) (lf 119311441666201) (lf 1056893)) (node (node (lf 87421443301523) (lf 133055269191766) (lf 87421443301523) (lf 87421443301523)) (lf 11511056563710617518104) (lf 1826975) (lf 3522871)) (node (lf 8043618172539944263826) (lf 869298094524989600) (lf 130307900334251) (lf 3244397)) (node (lf 106113677893785) (lf 7583965257) (lf 64329148424243) (lf 102264782405656))) (node (node (node (lf 936845489248239752) (lf 133053121708086) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878437907) (lf 12765570287405265141786) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 131956831289446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584825526706189451290) (lf 860261) (lf 3178821)) (node (lf 103914386137229) (lf 696397) (lf 132507057873101) (lf 3506547)) (node (lf 10846928731713944436742) (lf 50033618214931) (lf 13724918087124272316500) (lf 102265050841116)))) (node (node (node (node (lf 4764852231) (lf 10604027934) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 7852433491) (lf 136905574121688)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 2007229) (lf 8389369933) (lf 3359007)) (node (lf 17044376608779) (lf 68723839311917) (lf 66528037642343) (lf 3391835)) (node (lf 122056529404054) (lf 15638143177) (lf 1958063) (lf 3383707))) (node (node (node (lf 2885787659) (lf 16107044899) (lf 2885787659) (lf 2885787659)) (lf 7315267629) (lf 1540282755446358038) (lf 139104597409980)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 1826911) (lf 3244331)) (node (lf 102814874558611) (lf 35738222010417) (lf 1925227) (lf 3195235)) (node (lf 2214830097) (lf 15906513101) (lf 132507192074417) (lf 119856431841296))) (node (node (node (lf 17043571204107) (lf 16644423800) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446929) (lf 1117012018962530504) (lf 8658034753)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 1585337443887579168) (lf 3440955)) (node (lf 51131384569883) (lf 106115221553312) (lf 130857723322538) (lf 3211631)) (node (lf 864779649745649808) (lf 14027432081) (lf 1666395641519685682) (lf 117657945423896))) (node (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 122610245066907) (lf 3383707)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 1414162721943142426) (lf 57731273482311) (lf 3342661)) (node (lf 8117414155484147122316) (lf 1679561) (lf 138554371817676) (lf 3342709)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 136905641320661) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe12489c25f1095 0xf441e549158732 0x215c2c3885a922f 0x246e3cf869e9233) (w 0x247e0c4891d8dd2 0x622490c79f0dd1 0x13040db8923825e 0x249647388291122)) (q (w 0x1bca493c3df0795 0x24a61a786f38cfa 0x1e1a495c11b0611 0x24be376892d8f12) (w 0x24ce1a789318c2e 0xd3a49ac5e30ab1 0x13b4289493784be 0x24ee22b83849273))) (q (q (w 0x1e1c49ec7890e65 0x250630c84e3127f 0x250e0db84c509c5 0x1cba4a2c51f0c29) (w 0x1e7432649479236 0x1e7c3c149498cfe 0x19dc3c386189297 0x25363cf872e8f0f)) (q (w 0x1cbc4a7c79f0f39 0x254e27189518c9a 0x1cbc36dc79f0db5 0x23dc1ed87c092ab) (w 0x20941ed87ae8f83 0x256633c874692af 0x253c3c1495b8a1a 0x185a4aec64d129f)))) (q (q (q (w 0x252c367495f8f06 0x25861b685589297 0x1d9a4b1c2c10575 0xe124b2c79d0f3e) (w 0x1a9a4b3c3df07c6 0x1e043ab49698cfa 0x94a2b9c5730d5a 0xa2c15d496b844e)) (q (w 0x38c0fd82bc92db 0x238c24a880492df 0x25ce276855892e3 0x1ea24bac7a70c99) (w 0x25de353864d0cfa 0x25e61a583130ffd 0x25ee40782271025 0xafa4bec0b70575))) (q (q (w 0x67a4bfc50d03e2 0x70c271498181ba 0x162447b498387b6 0x4bc0c549858b0a) (w 0x262639784e2930f 0x1b1a4c5c28f0025 0x9ec35486c78f1e 0x3cc0d0498d83de)) (q (w 0x263e16382aa81e7 0x24aa4c8c3990899 0x2fc0c6492b861e 0x1b6c37449938362) (w 0xc541a582f9132b 0x17224cbc657036e 0x7f428a49998aea 0x26762ba85589337))))) (q (q (q (q (w 0x267e3ca87970e61 0x67a4d0c3310611 0x22b400949a381c2 0x269e39c8736934b) (w 0x26ae27089a98de2 0x138233bc6770da5 0x1e5c37546d3928e 0x131c40e49ad8f2a)) (q (w 0x4fc0a08012935f 0x1c763cf871c9363 0x19ec37049b38e5e 0x1b763cb86dc936b) (w 0x26d439149b78d42 0x26e64588012936b 0xd324ddc71d0f25 0x232c00949bd9356))) (q (q (w 0x270644b8012937f 0x19324e1c8810025 0x114c49d47a38f46 0x564006815688a7) (w 0x5662cf884a82af 0x186249dc79f0d9d 0x24ec37449c5925e 0xbea4e4c2af138f)) (q (w 0x19ec36a49cb84e2 0x273e35282af139b 0x1a8c4e8c7890e2d 0x1c4a4eac44113a7) (w 0x27663c189d78f3e 0x4a4edc6770d45 0x1db43d249dd90d2 0x21ac16388d893bf)))) (q (q (q (w 0x7f415f49e19132 0x2796257838493c7 0x1e524f3c9d70e5d 0x19ec35249e98f2e) (w 0x19ec39b84e093d7 0x27b637b83788cf7 0x19d60f786750d65 0x94a359c3790dfe)) (q (w 0x1c4c22049ef844a 0x27ce06b819a93e3 0x17f431149f5828e 0x27e6300862293ef) (w 0xc244fdc051060d 0x27fe4d4834c93fb 0x157a500c36b089d 0x135c0d04a03844e))) (q (q (w 0x281e2cf8650940b 0x7ba504c26506b1 0x1b7436845738ae6 0x28364cf84e49417) (w 0x1c7a507c5fd0bcd 0x284e38a8a118f2e 0x285643082651215 0x234250bc5fd0c3d)) (q (w 0x229a50cc8d50a62 0x21e250dc6650cba 0xa7c3114a1d8cba 0x288614982b8943f) (w 0x288e45b8587117d 0x206a510c1fd1441 0x132446649af935e 0x208a4d7c9af0996)))))) (q (q (q (q (q (w 0x1462512c8250b0a 0x94a513c1fd0b3a 0x167c1e64a2983fa 0x28b61fa88de9457) (w 0xc4c4054a2f91f2 0x24843ce4a31862a 0x223a490c64d069a 0x4a519c8070626)) (q (w 0x167c40c881313de 0x1fcc1908860946b 0x28e61b6851a946f 0x4a51dc64f13dd) (w 0x13a44114a3d909e 0x8941274a3f904e 0x172c1cd853a9483 0x161c47f4a438b9a))) (q (q (w 0x1ce43d34a458b12 0x29264bb818c948f 0x292e330865d1211 0xaea526c27f060d) (w 0x173a527c0d90512 0x1daa528c399073e 0x161442c46798cf2 0x14cc1d2476b90b6)) (q (w 0xefc2c043a587c2 0xe041c183ea94a7 0x1d463cf875094ab 0x1ca3bac7890ee9) (w 0x1e7c3b84a57809e 0x296e4d6834a94b3 0x29763b987970da1 0x12f252fc271060d)))) (q (q (q (w 0x1e0c30d44bd877a 0x172c1ee857e94c3 0xa641844a638b9e 0x27a43c24a658522) (w 0x29a64ca82fa94cf 0x1e3c3334a6b8696 0x7bc00286a914db 0x29c62f8861894df)) (q (w 0xc22539c5ef1051 0x1e5c3b94a75861e 0x19fc3b885dc8ee7 0x1dc637482710cff) (w 0x12539ca731055 0x177a333c6690cce 0x282c15846698bde 0x29de1398a0b85f2))) (q (q (w 0x29e6157894b0c35 0x1fb253dc48d090d 0xbf253ec2c5058e 0xb1c4254995932a) (w 0xf841c24a7f908e 0x19f633e86e29503 0xf2a371c2cd0c31 0x1b6c3c94a8387c2)) (q (w 0x12341f68480950b 0x2a2649f861a950f 0x147c30d44e589ca 0x2a362ba855a9517) (w 0x94a547c5ed0c79 0x29aa548c1f10436 0x93a535c6490626 0xc3c3204a93844e))))) (q (q (q (q (w 0xf6c2dd4a958bda 0x2a662ba863c952f 0x231a54dc2c71029 0x178254ec897058e) (w 0x1440ce4a9f84e6 0x279625589e49543 0x271c1564aa38902 0x203a553c34b154b)) (q (w 0x1db43aa4aa9898a 0x190c14f863c8eab 0x2ab613982fa9557 0x1f7a3a9c7970ea5) (w 0xa944f082cd03a2 0x2ac633e82f8955f 0x1722559c5330b91 0xdac2454ab58aca))) (q (q (w 0x1c363c7870c956f 0x13961ed851f09c9 0x1c2255cc5ed0c31 0xeac37b87098f1e) (w 0x9541284abb86f2 0x2afe28e8516957b 0x190249bc649126d 0x19245454ac18656)) (q (w 0x2b160f882ae9587 0xf3a563c5670c71 0x5641e74ac98b2e 0xb344534acb897e) (w 0x2b3e01481a0959b 0x16e2205c40b0915 0x1e243a24ad18ace 0x2b4e2cd83ce8e8b)))) (q (q (q (w 0x1fe256ac59b0789 0x2a841274ad78636 0x2b6621783849543 0xe1256dc53b0b91) (w 0xa743124add8852 0xc2443e4adf8c3e 0x2b8e29c861e95c3 0x4a572c22904a5)) (q (w 0xa641ae4ae78fba 0x9b61368ae986be 0xde40028a6d0ded 0x29b6149835a8def) (w 0x16642774aeb8522 0xa2c15f4aed8b3a 0x2bc62be863c95df 0x18f2579c59f10a1))) (q (q (w 0x109c2404af58862 0x233409287fc95ef 0x2144263885295f3 0x195c33288a895f7) (w 0x27fe4ff84de95fb 0x1dba57fc3db09c5 0xa6415d476f8e72 0x2c0e14583091603)) (q (w 0xf12582c4350bc9 0x271c1a74b078b2e 0x190443049c7855a 0x2c2e4a384de9613) (w 0x3040c44b0d8312 0xa2c2f54b0f8996 0x2c4e14082ba9623 0x146a58ac7970d41))))))) (q (q (q (q (q (q (w 0x253c30c4b1783fa 0x2c662f7894f8c9a 0x1e8258dc95109bd 0x13b42f24b1d9422) (w 0x2c864db82fc963f 0x632591c121161e 0x188a592c2ad13b6 0xc841a54b278532)) (q (w 0x27141a54b298cb2 0x53c18449c58cbe 0x155417a85e09657 0x16142b3854e85eb) (w 0x2cbe29885ce965b 0x279c2714b318c9e 0x75c1ad4b338882 0x1c7e58a871e966b))) (q (q (w 0x2c561fb83ef0ded 0x186c12a851d0b9d 0xc1a59bc2d3069e 0x138a59cc297053e) (w 0x4840c44b3b928e 0x2c3c06089d4967b 0x2d06269844e967f 0x137a5a1c49308e9)) (q (w 0x1c2a5a2c4731366 0x141d686730dce 0x2d261458848968f 0x1cda5a5c1cf033d) (w 0xa2c2f3476f8ede 0x14841eb85b4969b 0x2d3e09e819c8a43 0x2d4627686070bc9)))) (q (q (q (w 0xd7c13483350b01 0x273438c4b5386b6 0x21225aac2ad139b 0x276c1564b578612) (w 0x21825adc18916b3 0xa443114b5d8aea 0x2d865ae885a96bf 0x137a5b1c65b0ca6)) (q (w 0xf2238bc717127a 0x141c326493d87a2 0x1ce43d386d50562 0x2d825b2c0cf0e6e) (w 0x6225b0c6610cae 0x2d7c2f44b3b9676 0x6225b3c5ff08a2 0x2da606789d593aa))) (q (q (w 0xd6a5b5c05700a5 0x291c38c4b6d866e 0x2462523c4410c9a 0x137c326849316ba) (w 0x1e7c39c872f0f4e 0x1a7e491869f0d4a 0x1ec442582e516a5 0x6c40da81b70fa6)) (q (w 0x203c067869f0346 0x12fc26784d710a6 0x1e8432646a590a2 0x2d4e2518b1a8f4f) (w 0x21225aec4cf10a5 0x1fca34fc80f0d3e 0x12544308b6f8662 0x1e7c4f84b718926))))) (q (q (q (q (w 0x2c224f8c72f16ca 0x137c584c49316e2 0x1a7c145884713e2 0x214c40780c10362) (w 0x9c425f84cf09ae 0x116c21787d310ae 0x2d9c2f4885116be 0x2dc08b469f8bfe)) (q (w 0x68c0d884410fa6 0x193426f82c10a02 0x1cc438a86150c32 0x1e543cb87850f42) (w 0x10dc43084930c66 0x10de2f684310c06 0x17a23c2c4931635 0x159421b8b658506))) (q (q (w 0x203c4298857097e 0x2c262468b0896cf 0x27c606789f109bd 0x2dce17283291669) (w 0x6ac3e9884b0fe6 0x2c244f881b1036e 0x212421b85e904e2 0x203c5b388470d4a)) (q (w 0x133c26b885110a6 0x12fc1c1856509a6 0x1e8221bc85f10ae 0x1934352c7950f2e) (w 0xde23d0c6330f2b 0xcdc59a46ff8dfe 0x2d9e3c986349613 0x2d445b0869f086d)))) (q (q (q (w 0x19344ef8746886f 0x216c48c851f0a12 0x1b3e4a686ce8d3f 0x6c43a3c2ad09be) (w 0x26b431c494d817e 0x29fc0db874693bf 0x13823a3c8471096 0x10dc5644a7f87a2)) (q (w 0x2d462e0861e886f 0x1c625b0c1b513e1 0x1a9431c47198e72 0x33c52346a58c9a) (w 0x2dd633e87a8948f 0xd7a5bbc64d05fe 0x1bcc5944b7985ca 0x1bd436b4b7b8e76))) (q (q (w 0x193415687a90daf 0x2dfe0e28b1a96fb 0xbea5c0c583079d 0x74c0cf4b838636) (w 0xe141df8b06970b 0xf225c3c84f086e 0x2e2e1df8b898c9e 0x2e1c4278437070a)) (q (w 0x2e1e4ae8944886f 0x19425c6c4cf0901 0x33c0c44b8f8b1a 0x25964b2864c9723) (w 0x211a5c9c4d31591 0x5ec3f94b959606 0x25c58d81a30356 0x104c40784930142)))))) (q (q (q (q (q (w 0x213c26784d710a6 0x246456484bf086e 0xe0c5c9885b0cc2 0x15e443083c30782) (w 0x2e5e3148580812f 0x17e437e872d0ef9 0x18541e98b9986f2 0x1d9c3c185210b6a)) (q (w 0x2e5c4a4851f0cc2 0x109c2158ae310be 0x198404b83850836 0x174c4278855109a) (w 0x12fc42b84370aca 0x25e48c885b1592 0x2de2571c51f0a11 0x212c3d887d304d2))) (q (q (w 0x68c0db81b50362 0x2e525cdcb1b172f 0x1c4c21f80b7019e 0x4bc39788490f3e) (w 0x124c5a284df0236 0xfb426b880f172e 0x101c4298ac9097e 0x1014428857510c2)) (q (w 0x213c04b8577070a 0xb9c3114b95886e 0x196442f884b173b 0x109c2158b9516c6) (w 0x15d42bb8861070a 0x25e21b884f012e 0x2e561c283bf15a9 0x16025cfc09d0575)))) (q (q (q (w 0x2e8e2098ba18706 0x2e9630082830bcd 0x109c2148b270c81 0x2e9e2bc85fd070a) (w 0x2e8404b884f1729 0x2e564278437174e 0x2e8a37cc6f906f1 0x18042f380a309a6)) (q (w 0x11a45ca809709da 0x2d744278437174e 0x14f42894b95972a 0x16542768b951743) (w 0x14c430f4b95812e 0x2ea62ca86509747 0x10f421f80230009 0x1e7c3c087130cda))) (q (q (w 0x1cbc09681290ec2 0x2e6c26f8b450b16 0x135c4078493172e 0x214c4288afb1752) (w 0x21841c28407080a 0x2e542d085750aee 0x14fc427882d109a 0x25c27e843707da)) (q (w 0x2e9c32b8860812f 0x213c04b8b6310be 0x17f431e4097886e 0x212409782fe880b) (w 0x1e7c39784da886f 0x1c4e249864d0f3a 0x1c4a3b0c60116c9 0x216c3308919127a))))) (q (q (q (q (w 0x11d2389c64f097e 0x1c4c5644afb825e 0x2e22389cac916ba 0x1c4c4308405077a) (w 0x213c1c280971592 0x1bf637e8378880b 0x1792389c4c90c99 0x17aa5b1c5ed09ce)) (q (w 0x2a3a5b2c5e5052e 0x1e0c26d8945091a 0x1852547c65b0e5e 0xf7c1e44b95927e) (w 0x196c58d81b50f62 0x217c26b880f0926 0x2a3a5cdc64f097e 0x2a3e3ce879f127a))) (q (q (w 0x2e9e2f483010c7d 0x12fc32d8a8f0c99 0x215c5cd88610c9e 0x2b2442f891910b6) (w 0x25c4278385080a 0xf2a202cac916ba 0x213c1c2858d07ba 0xa4c31f4a8f880a)) (q (w 0x2eae2fe85e91737 0x27c25d6c3dd15b5 0x1d842f4884704e2 0x21444078b970c02) (w 0x12fc42b84d309ae 0x21842498657151e 0x2eae04b84051756 0x21225d7c2e312d9)))) (q (q (q (w 0x2dbe097812316de 0xe1404b8bab1759 0x1016202858d109e 0x101442984cf151d) (w 0x2a3e1a6884a880b 0x122a391c7390e45 0x2dd43264bab82a6 0x1a9c491884896eb)) (q (w 0x1cec42386f50516 0x3040d884df13e2 0x2d7c138845b0fa6 0x215c24984d7101e) (w 0x12fc20285ff0bd2 0x1a9e5c988511592 0x1a9c5c9cb9b10c1 0x10142ff85e9012e))) (q (q (w 0x17a432b8b928d4f 0x33c1564b938bfe 0x2e4c3538b5c9737 0x1a9e20280971592) (w 0x2d7642d8919170d 0x215a34fc69f10ad 0x6dc4f84b5d96ba 0x2e4e4aa82fa970f)) (q (w 0x6dc0978bad89be 0x211c1458849062a 0x2e1e2498271170e 0x67a5bdcb7b09bd) (w 0x2dd417d4bb181be 0x186c1608a6c96eb 0x68c425879f0f06 0x1c4c3c28b870f3a)))))))) (q (q (q (q (q (q (q (w 0x1fcc0d58b1a8e27 0x218431e848d096a 0x216c48c851f0e26 0x10da389c65d10ae) (w 0x124c5b088470516 0xbdc424443784e2 0x18fc5d3830f16de 0x1ce4370843710c2)) (q (w 0x86c0da84e30e6e 0xf441f2855f0f62 0x214c407871315b6 0x17a413884cf09ae) (w 0x2b2432784bf10ae 0x1014353885f0cba 0x10143038851012e 0x1016187835885ef))) (q (q (w 0xbde56484d305ed 0x10de3268b1d08e5 0x4ec353c3290611 0x1cde28e86148e27) (w 0x15623cec5310b91 0xbdc3cfc4ed0b2a 0xa415c42f7812e 0x135c3284a6d8576)) (q (w 0xb861708622963b 0x104a278c36d09e1 0xdac20b441386d6 0x10461b58410882f) (w 0x106220ac36b0829 0x1334205441986d6 0x2d8626b8a2a8817 0x281a5c3c4d315a9)))) (q (q (q (w 0x79c1114ba789ae 0x251632d89448447 0x17e2296c4f70a59 0x19944a145f989f6) (w 0xeb61b283ac9287 0x14ba1d5c3650755 0x13ec2fd452f89ee 0x17de27d85f68bf7)) (q (w 0x9ea13ec1e904f9 0x7a413c427b83d2 0x7de0f281f684f3 0x10022b8c4f90ae1) (w 0xd9c1fe440186ce 0xffe1b383fe87fb 0x7e2110c1e70441 0xd8c1c541e583ca))) (q (q (w 0xe2e0f584ea83f3 0x2902275c4c51325 0x135c56749938b3e 0x1b8e32e86e29483) (w 0x249a491c4c91245 0x135c0cf4acf8b3e 0x2d0e2608b429767 0x23624c1c6611305)) (q (w 0x198457f4aaf955e 0x26360f4898c95ff 0x2d1a1a8c3511441 0x130c5994a2186ca) (w 0x27fe33289fe9667 0x2cfa3c2c4c10f09 0xd9c58a4b3f898a 0x2cee2628b3a962b))))) (q (q (q (q (w 0x25325a2c4c11689 0x197c4c4494d898a 0x27c626289f09313 0x248a3a3c4c50e8d) (w 0x19842724b47835a 0x19c6338800489cb 0x12339c6730009 0x19b4002466b8cd6)) (q (w 0x1633780048cdb 0x7ba337c6a903dd 0x1ab40f746a98d56 0x1ab635781ee8d57) (w 0x8620f7c6b103dd 0x1bec1bc42198d76 0x1abe3af858a86f3 0x162a358c7650b15))) (q (q (w 0x1ea4326458b8eba 0x19363d2864c8d77 0x1a4234cc7970d31 0x1db410c46918f12) (w 0x1a4e39c86928433 0x1a5234dc7390d35 0x1bd434e46958dea 0x1bd63c7873c8d3b)) (q (w 0x1a2a37dc78f0e01 0x1e3c35a468b8f1e 0x1af63c786bc8d6b 0x1cfa2c5c78f0b15) (w 0x1e4433547018f22 0x1aa63c886a88cd7 0x1aaa336c7810cd9 0x1e0437c46ab8f02)))) (q (q (q (w 0x1a063b186808df3 0x1ab2002c7630009 0x1d8c1bc46ad8ec6 0x1a36396868c86f3) (w 0x19c2382c72d0e09 0x1cb437e46718e5a 0x1b0e37386c28dfb 0x19ca366c6e70d99)) (q (w 0xda41c546738dce 0xdb4277438b89ea 0x1cb61b680128dcf 0x2b9239cc3610025) (w 0x2064009473d8b32 0x1d7645b80128e7f 0x4a3afc8c30025 0x231c0094763917e))) (q (q (w 0x1db645d80128ecb 0x2e423c0c7bb0025 0x69459147898996 0x1e4632b87848f1f) (w 0x291a3cbc1b1167d 0x19743a347a58996 0x1ea636e82fa8e8f 0x2c3a3ddc1251705)) (q (w 0xc4c1a54a47825e 0x2cfe2c886509647 0x1aca5c1c5910795 0x8ba292c5250a4e) (w 0x2524374452780a2 0x18dc49584729723 0x25243d387931422 0x2ede379834c976b)))))) (q (q (q (q (q (w 0x1b2a5dcc9650b71 0x276421f4bbb8ce2 0x1ea43504bbd8c32 0x2efe09187888f53) (w 0x2b6a5e0c7f3101e 0x10a45824bc38af6 0x179c21585ea960b 0x2f1e2c78650978b)) (q (w 0x19325e4c57f0b91 0x216c3b58b2d0eaa 0x4ec1844b2d90b2 0x2f3618f86749797) (w 0xd325e7c1390339 0x2742094bd193be 0x2f56051841297a7 0xd3a5ebc2130ce9))) (q (q (w 0x24bc30d4bd99722 0x95428e892f869e 0xd6a5edc5cd0b92 0xfb42f44bdd85ca) (w 0x2f860918b0e97bf 0x216c3b585670d49 0x3a415d46a590b2 0x9c44b14be3851a)) (q (w 0x159412a8bd097cb 0x2f4629885c90b9e 0x10125f3c32b0c85 0x159c5dc44058582) (w 0x2fa602583aa9773 0x6225f5c977161d 0xd2a5f6c97513d6 0x284c21f4bef8de6)))) (q (q (q (w 0x2fc61fa80c108e6 0x2ef25f9c19d101d 0x2e441a54bbd818a 0x176c2a3863297eb) (w 0x11ca2a3c9e908e2 0x2fde31b87bb0bae 0x2ed43b982710bbd 0x9cc5ad4bb58f4e)) (q (w 0x2fe6198864096b7 0x10fa5fdc5810ab1 0x9c44be4bfd818a 0x2ef61668bbc92fb) (w 0x1e0c1a58a950c31 0x2ffe38d89d70de6 0x1d662b886fd0eb1 0x10f4600c5050bb5))) (q (q (w 0x30160d68b0e9807 0x246c49686e9166d 0x2b4c42b4c078d46 0x15bc2b686b29813) (w 0x25964b285b49817 0x2bc2606c2990c81 0x17b43114c0f8c12 0x12640928bf69823)) (q (w 0x48c24c847297ef 0x305614f86429827 0x27fa60bc51d0b91 0xcd44258c198382) (w 0xc3c2e687f304aa 0x18f431f83bd096e 0x2a6260dc57b0b1e 0x13b42f18adb077a))))) (q (q (q (q (w 0x2dc432145e38b1a 0x8542964adb891a 0x12d425b838496e3 0x2bd62178af4983b) (w 0xd2a17ac2f508ed 0x159c3194c1f838a 0x1d5e3ab85709843 0x2ad2611c5330a25)) (q (w 0x309630a86330a3a 0x11ca613c2970611 0x9a41ae4c2987da 0x212a616c3371857) (w 0xe6c2e54c2f866e 0xd3c4254c318b9a 0x24e62ca89389867 0x185261ac4ed16c9))) (q (q (w 0x18142f345f98bf2 0x1f4c060880e986f 0x30e61ad8b35039a 0x213c1c2840705ed) (w 0x18545b886189877 0x212c19a835a96e3 0x12a261ec1a30382 0x156237cc6f90e4e)) (q (w 0xb943e947278aee 0x7040dd8c3d1096 0x26662c68998987b 0xeee1dd83b30a9d) (w 0x18dc61fc99f09bd 0x310e4d484de9883 0x13c42ac4c458696 0x31262f78c20988f)))) (q (q (q (w 0x1602625c153090d 0x16544b9809706fe 0x30661898c18989b 0x16342ba89351531) (w 0xc34149830a926b 0x1b4e3698188989f 0x31461cc839f1331 0xa2c42382cd0559)) (q (w 0x1ba41a74c5384e2 0x315e0a0830a98ab 0x28420a4c598456 0xbc431b4c5b890e) (w 0x28444f485df08e6 0x31763d187a70eea 0x248262fc51310ad 0xc3c31b4c61862a))) (q (q (w 0x17bc1fa8bb498c7 0x15b62b685b4976b 0xdfc2c785331791 0x27a44968c2498cb) (w 0x319e1c585da984b 0x25b2634c28b0571 0x2a541a5496d8582 0x128c2704c6b929e)) (q (w 0x31be09e87f298db 0x12b625884ad0709 0x1564638c3c10b01 0x31d62f6862098e7) (w 0x27a41a586370582 0x138439d87310de6 0x88a5e8cbd107a2 0x31e63558c778d7e))))))) (q (q (q (q (q (q (w 0x2fca5e8c53117a1 0x19ec4ba4bf38346 0x31ee0e5819c8cf7 0xc6c270899f0c71) (w 0x15ec31e4c7d8946 0xafc14882bc98ff 0x320e29885129903 0xe12642c5370709)) (q (w 0x144a228c45508a2 0x116c1c244558a6a 0xccc59a4c8788ba 0xbac1af4c8985d6) (w 0x10bc1de89149917 0x316e62d8480922b 0xd2a646c60b0c3d 0xc541a64c8f862a))) (q (q (w 0x182c16e86209923 0x325619786409927 0x1adc0f24c978c16 0x6c40608b329933) (w 0x32761cd8ade9937 0x88264fc5b10c71 0x176a110c66f0d7a 0xafa35ec7a30eea)) (q (w 0xb743114ca18512 0xc22652c60d1947 0x2e8a653c32d04fe 0xfec3394ca98c16) (w 0x1bfc42482f5043e 0x2154248848f15b6 0x15942aa882d109a 0xc544ff42f58a9e)))) (q (q (q (w 0x2b6e3008ca287f7 0x2f4252dca5b0c6d 0xe646324ca3862a 0x190419c87f29957) (w 0x1382656c48d092a 0x2fc0c44caf8ede 0x32ce14583089963 0x32d630082870bd1)) (q (w 0x136c31983d11569 0x2ad6249872f0f26 0x179a65bcb4f101d 0x2fda5eac5e517aa) (w 0xe0c62d4bf78636 0x1dac29888569973 0x2fca65dc8590b12 0x6c40dd880f18de))) (q (q (w 0x31be2bb838497e7 0x2aea65ec59b0a25 0x162462f4abb8096 0x32fe2138b8c98bf) (w 0x2522660cb811635 0x32ec62f4cc38b06 0x1c1c1b981f898bf 0x21e04386731442)) (q (w 0x11c423980230092 0x188a1b9c43f087a 0x17ec2ed47078c1a 0x331e3048384998b) (w 0x30ce16082eb1865 0x1d04664c38b1989 0x332e1bc86fd0ef6 0x10f421f8023010d))))) (q (q (q (q (w 0xba431140878092 0xf12667c5ed199b 0x303c1c24a7f94fe 0x33461e883c6981f) (w 0x334e4a4872f09b6 0x335614b829f0611 0x2f7459a81d11781 0x335e25684869783)) (q (w 0x10fc21e802303f1 0x18542d1863283f3 0x15e455545a38bde 0xdce1fa837299b3) (w 0x1cca39bc7371569 0x1cda55ac731184a 0x296460147378f06 0xfd42f7873713ae))) (q (q (w 0x29643808c669807 0x17bc60187370d5e 0x311a357c3f50b42 0x10bc65f470189fa) (w 0x27a449685a29807 0x1cbc39887331292 0x16ac1a745a389b6 0x165c3934c258c36)) (q (w 0x319e2f78636988f 0x154249fc93f09bd 0x7bc2b485b7046a 0x186c28586fd0416) (w 0x147c1eb83d30be2 0x213442a885b16ba 0x1e0c3b384e9105a 0x1d4c3d187451292)))) (q (q (q (w 0x82e42b85890f4e 0x19d22b4c3810975 0x185265fc25904ba 0x16942d4863314ce) (w 0x6322d1c5ef0b46 0x1c041b94cdb819e 0x1c0638e89d70a7e 0x1e7a66ecc2f0fe5)) (q (w 0x313448c4097812e 0x147412a85b6989b 0xf445c34cdf86b2 0x338e0ec835a99c3) (w 0x334a672c3d115a9 0xf2a669cac90ed6 0x2d242f44ce787c6 0x147449c4ce99246))) (q (q (w 0x1462675c5ed0c2a 0xcac5ee4ced8a3a 0x2d745b1869e99df 0x2d764b489228d3f) (w 0x30ea5b1c59719cd 0x165c5b183cb07be 0xb04562851896c7 0x118406285ff0c42)) (q (w 0x318a61dc8510fa6 0xf941e54c638bda 0x2a061ee8a8099cf 0x14dc5e44cf1878a) (w 0x33ce2c8838507c2 0x2e8a67ac6010c3d 0x2bd41c24cf78c02 0x1cea67cc57518a2)))))) (q (q (q (q (q (w 0x2cfc6694cfb9252 0xdfc1c1845e99a7 0x33fe067892299fb 0x1534364827b05fd) (w 0x33402f8475000a 0x2d12680c987025e 0x4bc4918d010116 0x7341ae4d0199fe)) (q (w 0x341612d898c9a07 0x308a5a4cb49108d 0xdca683c59109da 0x137c39789d70e3a) (w 0x342658d858706e7 0x133c429882d109a 0x334c269885110ba 0x2122685c53f10b6))) (q (q (w 0x17bc2d18bb518ba 0x2ed642883f510be 0x342c62ec76b1635 0x212c64487f29a17) (w 0x6c40db81ab0fa6 0x134c42d8bb51a16 0x133c42984d7101e 0x2ed642e886119a6)) (q (w 0x1784364c6c904f1 0x8c28280cf000a 0x275c52c843d087e 0x4a4096812f0e5e) (w 0x2d1426f879106e6 0x2b7a685c53f07ea 0xec45104d0d8a62 0x21344168d0a9a1f)))) (q (q (q (w 0x218442e84d310a2 0x135c40784cf10a6 0x317c3c84d0b99a6 0x213c68584f310b2) (w 0x133c42988610c9e 0x15242ed4c5f99a6 0x1abc38e8a5908e2 0x217c2f787910e6e)) (q (w 0xfd4430864f18be 0x2144267885310ba 0x2e5c5da8cd309a6 0x334c26b880f176a) (w 0x2c6c626876a8d5f 0x25e68380968e6f 0x248c2f482871091 0x1f4c31980c10bda))) (q (q (w 0x33d42e4845d0aca 0x25a417b83e10a6e 0x2ed639889e90e76 0x21244238baf0fa5) (w 0x4bc05b80cf0182 0x2ed41f68b45087e 0x218426f872f13ae 0x17fc6748846975f)) (q (w 0x1f4c2308c3b0182 0x31d43194bb590a2 0x172412a85651866 0x116c67983dd1662) (w 0x2cc6430864f109e 0x2cc423084271769 0x1b5c4b486f31956 0x137c39889e90e76))))) (q (q (q (q (w 0x2c6c2c488571976 0x1abc39b8baf10b2 0x135c40784cf10a6 0x334c32784d310a2) (w 0x2c6c2c4885719ee 0x1abc39b8baf10b2 0x135c40784cf10a6 0x334c32784d310a2)) (q (w 0x8dc3368c769663 0xbfc17d80cd008a 0x261c097892308ea 0x27c4423828b1092) (w 0x2ad42f685e904e2 0xfb41fb82f707c2 0x19f44b4882d109a 0x25c42b853f0e76))) (q (q (w 0x27c626f872f0e3a 0x2124423896d0c35 0x4bc05b80cf0a02 0x27c45a2843f087a) (w 0x275c58d809710ae 0x137c399892d0e5e 0xb041948bc0812f 0x211c06782ad0e8e)) (q (w 0x48c42487f30516 0x17a23a3c271025e 0x314a4b6c30918c6 0x25b43a387d30182) (w 0x25b608d812f1092 0x18c1458d011091 0x19b42f686850bd2 0x150c42380cd0c66)))) (q (q (q (w 0x1e240c581890752 0xfb41fb896d08ea 0x2c6c2e9882d109a 0x1cec33e86d712d2) (w 0x1cc44f4872f0e3a 0xa2c53a496d89be 0x150c42488470c72 0x11c408d812f019e)) (q (w 0x21644b68b45087e 0x275c38e89e9012e 0x2c6c26f872f0e62 0x193c39b8b3110be) (w 0x135c40784d310a2 0x334c267885310c2 0x31344a440978d5e 0x11d4022818e8e6f))) (q (q (w 0x19cc4f58723025a 0x246421d838912ea 0x30d434f86ff10ae 0x21541f683f707de) (w 0x63e42f882d109a 0x1a7e4e88c4d0f45 0xc3c4b6c5a50c71 0xb7c5088c390f4e)) (q (w 0x33c0c2884708e6 0xf5c0c7869f087e 0x1cbc3c984db07a6 0x6c43e988610e6e) (w 0x6ac3f981b71096 0x68c5ee418f90b6 0x6dc42581b10fa6 0x2e5c0c786a48d3f))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc644869f061e 0x6dc0d587d31096 0x218435780970362 0x135c40784d310a2) (w 0x25e66984cf10a6 0x216c62e853f1a11 0x63e428882d109a 0x15d426f87010e5d)) (q (w 0x214442e882d109a 0x152413885e08d4b 0x296442484710612 0x46c5b7812f0e3a) (w 0x137c58d8b450e5e 0x1c0637e877c8d5f 0x63c35286af10b1 0x2144327885d07ea))) (q (q (w 0x214c26b880f09a6 0x21c238418f899e 0x13b42f283ed168a 0x14fc58d89190b0e) (w 0x137c397871d13ae 0x20b442685fd010f 0x33ac48c46a590b6 0x20b44268b1b010e)) (q (w 0x137c399892d10b6 0x1abe16d82ba810f 0x2144352808710bd 0x134c267818f10a6) (w 0x21e62e8cd3012e 0x2bd4146841305ed 0xb8c31182bb18a2 0x62442387d3016e)))) (q (q (q (w 0x18fc5b78789161e 0x15d442988510bfa 0x18fc19c84ba851b 0x147430a85ed1532) (w 0xdfc1c083e11332 0x178c56e46a58aea 0x1a9417b8559126a 0x25a4496828d10be)) (q (w 0x213c26f873b0e66 0x15d426b880f0c9e 0x133c04b818f010e 0x2d22146ccd309a6) (w 0x9c4060894d1246 0xbdc5ef843e85ef 0xb0464387d30182 0x215c30f86211836))) (q (q (w 0x162465d896913ae 0x137c58d873b0e5e 0xbde2fe8859109e 0x30462989231091) (w 0xa2c17f88488bc7 0x1e2423a88470a9a 0x9c42f187d30e8e 0x2dbc0978b568bc7)) (q (w 0xb0455c46a58236 0x2dc1f682bb0bd2 0x1e240c48473108e 0x1c7449685e30d4a) (w 0x1ccc4b486d70cfa 0x137c58d873b0e5e 0xa3442c82f710be 0x134c428818f010e))))) (q (q (q (q (w 0x133c42984d7101e 0x1a7a043c09719a6 0x21c0db81ab19ba 0x334c26b880f012e) (w 0x15442908aba810f 0x193459687530cf2 0x213442a84e90f4e 0x216442d85670ed6)) (q (w 0x63e26783ce812f 0xf32146c51d1791 0x133c56442f7899e 0x1a962c882f68bc7) (w 0x146239bc1c90339 0x133c56947478402 0x21842498853126b 0x133c1e3494d810e))) (q (q (w 0x252439784e307a2 0x214c2f188590b12 0x215c43080870926 0x109c20b494d929a) (w 0x27c62698ad2882f 0x214253ac4d3079d 0x2645a04ab593e2 0x134c5834ab98142)) (q (w 0x142c01285089577 0x11ac2a782f50b5e 0x18a4274820b198a 0x1d4c4ba872310ae) (w 0x1e8c3a287a70ee6 0xf5c37e877d1232 0x123c426885510b6 0x2162235c0870922)))) (q (q (q (w 0x138c1e8846b1576 0x253448c89490e5e 0x16444ce446b90a2 0x138c1e88b829577) (w 0x21642c489490e5e 0x215c278846b1576 0x2144269885d156a 0x138a235c94d10a6)) (q (w 0x2ad61eb8529172a 0x2b4e4f686fb03f1 0x2a3e1878337151d 0x2b4c56ec7190eed) (w 0x17b42ef4b2d9996 0xb8c15d8271195a 0x30406787d3108e 0x275c52c843f016e))) (q (q (w 0x2cb41eb84e30e5e 0x18a442688550c22 0x14fc1fa848f0922 0x17b46564b2d89fa) (w 0x1cbc4eb8ad3156a 0x123c248884d10aa 0x2a3c3204ab589fa 0x1e8c2ed85ad0bda)) (q (w 0x27441c586f30ee6 0x2b4c37a871b0e2a 0x2ad427183d713da 0x135c4078b2d10be) (w 0x213442a885b1592 0x1fcc2478491091a 0x11ac1fa8087092a 0x253429f885310ba)))))) (q (q (q (q (q (w 0xce43214a8f89fa 0x1fcc2468a8f0aea 0x25344298087092a 0x1cbc49e84e2951f) (w 0x13c455d89191292 0x24664a68597151e 0x1c6427183d715a5 0x1dac4a489750e5e)) (q (w 0x24f6426885510b6 0xe12547c57b1555 0x14cc6568ab58c1e 0x24f45478513109e) (w 0x253424684fd0b36 0xfd4043848f0922 0x13cc429885d08d6 0x19ca49ec84f1232))) (q (q (w 0x22437f82f50752 0x10f42f08023070e 0x1c8c3a98773087e 0x13a44ba87a70e32) (w 0x216449e88570b12 0x20b442688551232 0x21c2478491129a 0x214c42e846b07ea)) (q (w 0x1152235c93505eb 0x1c0466244558b36 0xf5c54385db0842 0x1dcc27183bb0416) (w 0x25243d3872f0ea6 0x164442c885b09d2 0x213442a85830b2e 0x133c4a68629010e)))) (q (q (q (w 0x2174235885705ea 0x82c0c782f48417 0x82c3028cac8417 0x82e4298087129a) (w 0x138c30d85b3069d 0x25244d3892d0dd2 0x82a17ac9750f46 0xf444a943bb926a)) (q (w 0x21642c482f708d7 0xeec42b820b0bc6 0x2bfc3b785ba8777 0x3344271491987b6) (w 0x133c1dd858312a2 0x6d465b420b8416 0x124c0c788528777 0x215a49ec861010e))) (q (q (w 0x165c2cd8591012e 0x126c249885d127a 0x25e0438861093e 0x217a1ddc1a30775) (w 0x16e428f82551916 0x212c4a487670b6a 0x216c4078567036e 0x166c2c88b4f10ae)) (q (w 0x2d8c42c893d0b06 0x1f4c04b83bb0f62 0x214c3f984cf17e6 0x68c43084930946) (w 0x25e043820b09b2 0x1a7a1ddc3f5087d 0x135c40781b7185e 0x214c24a87f3079e))))) (q (q (q (q (w 0x1a7e1058097010e 0x215e0f884e70a35 0x1a7a49ec3f50879 0xa74320469f831e) (w 0x254619b835b129b 0x4dc09c89811479 0x6dc3e9880f18f6 0x68c4a8884b038a)) (q (w 0x212a4a8cc3d0fe6 0x25443d881c704da 0x25c34f864f0b22 0x21c246820b0346) (w 0x25e2f789c4810f 0x66a105c98b0611 0x284c221426d81d2 0x26d417e469f88e2))) (q (q (w 0x262e305862292a3 0x18fa543c60b0c81 0x18741c283350782 0x2b4e217884f073e) (w 0x190c320857b198d 0x213e4278537066a 0x2cb6173860b0c4d 0xcd4598c60b0c7d)) (q (w 0x2d5e17383589693 0x2cb419a8b490b86 0xb9c3058620965b 0x2d8e48a861e9693) (w 0x19025b7c0bf1649 0x181431f4b958c0a 0x2ebe33e82fc972f 0x2ed61c283c10b91)))) (q (q (q (w 0x18f25e0c2e70c41 0x2f262bd85c90c3a 0x213a5f9c65d10bd 0x216c4308b4915a6) (w 0x198432b884b10be 0x213e04386650cba 0x21a569c661010d 0x212a5a4c8610cae)) (q (w 0x216c5a48b2d0cca 0x2fcc043884f15a6 0xc9c1ac4087810e 0x2b4e3008620909f) (w 0x3102596c29f0c41 0x1aca5a4c4a3037e 0x86c2a84bf38646 0x302e2fa8c0a9837))) (q (q (w 0x2d3a5fdc4ed17f5 0x4942394b4f89a2 0x30466088636985f 0x4a4d1c4d51345) (w 0x1fd2619c029013a 0x124c24a887b0662 0xfee24983fa9873 0xc2a61dc2290abd)) (q (w 0x4dc4ee4c3d844a 0x2dee2518b7a989b 0x314619084a313fd 0xc32629c2d310f1) (w 0x26ac6484c5d844e 0x13b42b149ab8926 0x318e18d863898bf 0xbf463ac21b049d))))))) (q (q (q (q (q (q (w 0x2b462c28ad098ef 0x3242626c1391899 0xb4c62249df93be 0x49c09586729913) (w 0xc544ca8c90995b 0x4a40968670996f 0x219419b87f49977 0x3062663c1b70356)) (q (w 0x160c1e44ccb892a 0x2d12668c3990793 0x109c2f24cd3892a 0x8a40294cdd8862) (w 0x33a6113830a80a7 0x158a675c5831639 0x17141274cf589e2 0xbfa680c2271406))) (q (q (w 0x17a418c82710446 0xed443b86c10c72 0x32451083f50ce2 0x2bec239805f00c2) (w 0x218c09789871246 0x19f438e89e91a02 0x1cec397873112d2 0x21ec0da849309c6)) (q (w 0x211c1f28a990f66 0x20bc433858710ea 0xf4432585830c8e 0x13b466e43b58a7e) (w 0xce43c787f49a0f 0x116c32087d5061e 0x170410d853d0b02 0x160c28985590ac6)))) (q (q (q (w 0x21a41e4891519a2 0x10c41c18ceb1022 0x1cec5db88648f1f 0x93c271825504c6) (w 0x19042ab830f198e 0x192c2c1864715ea 0x10c4434891507a2 0x136c4d98472976f)) (q (w 0xfaa663c64b0c8e 0x124c43d8cf9176e 0x3344097878f198e 0x21dc1fa838307a2) (w 0x109c1da88711a0e 0x245467588110862 0x134c43583c910d2 0x2edc2c043b59702))) (q (q (w 0x280c680856307d6 0x160c1da8863044e 0xe0c675881119a2 0x11da1dac8470792) (w 0x21dc06483f51442 0xf3c269897310d6 0x248c097805f00c2 0x25a438e8863130e)) (q (w 0x211c39d872f1406 0x161c0da8aff10e2 0xefc1ef88750f66 0x21a41c283af07ba) (w 0x33443258583105e 0x33ac408853f0792 0x160c0c743b5876a 0x16041da886c8b03))))) (q (q (q (q (w 0x1e3e14985e8876b 0x1704434851309e6 0x24542c18af50c82 0x109c218858910e2) (w 0x21a466883dd070a 0x21cc2c288750792 0x17bc30a4af5876a 0x144c28e853110f2)) (q (w 0x191c434887709e6 0x21c42c288750b06 0xbfa5dbc8730b12 0x192c0978afb0a9a) (w 0x331c1438862998f 0x10c45db85e904e2 0x33441ee8385084e 0x21ec249867d10d2))) (q (q (w 0x1c74399892d15ea 0x192c271873b0e5e 0x1ecc0da83d10c8e 0xf242c2887507ca) (w 0x204257ac3b510e6 0x2bd64238af5174e 0x109c57a8b8d10d9 0x21d466883dd070a)) (q (w 0x24541da88730b0a 0x104a1dac8690792 0x81c12943c9884e 0x2e36149864095eb) (w 0x192c323849309b5 0x331e4f38942976f 0x94a668c0451441 0x2842404ceb8462)))) (q (q (q (w 0x124c3194d07890e 0x2f4e2138bd29a13 0x342e26f89b308e1 0x344623b8a130879) (w 0x1192689c287060d 0x17e2231c4630702 0xccc5ee44658e02 0x1c0614783088bf3)) (q (w 0xcc468ac13f02f9 0x3466199835a9a2f 0x345268dc66512e9 0xe7c1c24d158162) (w 0x347e30085e69a3b 0x74c1af4d21850e 0xc2c04f83069a47 0x349e2ce83ce9a4b))) (q (q (w 0x1fc2694c1f104a5 0x167c5544d2b837e 0x2b1a554c4bf079e 0x1772696c3db141a) (w 0x12fc2404d2f84e6 0x14740f88a789a63 0xd32699c5130a36 0xb145534d35932a)) (q (w 0x2e9c5544aa78c92 0x271e16289c69a6f 0x4a69cc9c9069d 0x15ac31a4d3b8136) (w 0xb144e4834a8ad7 0x313a4e4c6490626 0x19244e34d3d844a 0x34fe2c9824e938f)))))) (q (q (q (q (q (w 0xaf26a0c1fb19d5 0xb1469c4d4383fa 0x351e101851a9a8b 0x214a6a4c1c50fc1) (w 0x6e44e448539a6e 0xc4c0de834c9393 0x2d04213844c9a97 0x214e26088529a9b)) (q (w 0x1ef26a7c3270615 0x3ac5734d5187b6 0x12cc3fe4d538fbe 0x2aa425f819e9aab) (w 0x130c69b88509aaf 0x356e0a6819c9ab3 0x356407884bf147a 0x214c69b8aa91aae))) (q (q (w 0x66407588509aaf 0x2aa425f8d570292 0x355e26188531a6e 0x12ea6aec3ed0bc1) (w 0x357e320863f0782 0xefe1c283bf1555 0xe1469683df0f61 0x212442c831b0946)) (q (w 0x19241df87f310c2 0x353450081a31a6e 0x165c23e813d029e 0x214c1e38991079e) (w 0x355c55481911682 0x9cc2ef4191897e 0x16440c8885a877f 0x64625f8d37079e)))) (q (q (q (w 0x21221efc2cd09c9 0x18e410d831b1a9e 0x1da43a889e90aa2 0xc6c69644e58ece) (w 0x111c56f47518c92 0x14743a888491756 0x217427484e50b6a 0x28f442c85670816)) (q (w 0x12fc0ae81e31592 0x68c69b864b0c92 0x3c407080eb1aae 0x78e1ed80651552) (w 0x19e40f7856f0b71 0x7d40f986ef0ce2 0x351449b885d04ea 0x244c20589c7058a))) (q (q (w 0x28f40e6803b1596 0x215442687f3105a 0x78c0d1864b0c92 0x2dc6ab8d3707b6) (w 0xee55480f101d6 0x2b1c186822b10b1 0x9cc375884913d2 0x2a9c42e8b2904e2)) (q (w 0x1fcc51b840b058a 0x28f40e981cb1596 0x34dc324803b0f62 0x3ac05b8d570346) (w 0x34dc3e98aa901e2 0x68453d8aa901c2 0x214c5548191097e 0x100c25e83c68077))))) (q (q (q (q (w 0x34dc43041e38916 0xec69b885e83eb 0x78c24344bd83ea 0x64425f8d57039a) (w 0x2b0a0f1c8531552 0x217442c8c4914ce 0x2b242058487091a 0x12f40f18acb14fa)) (q (w 0x38442981f50076 0x2aa432484bf0342 0x211a01dc1911a6e 0x3cc01d81e39a6e) (w 0xee55484bf0322 0x2aa40c880f303c5 0x1dcc2ef40f3897e 0xf7c646885e83c7))) (q (q (w 0x27941cd83e30f62 0x3840d18d370fa6 0xf1c2468aa91aae 0x644243848b088e) (w 0x3c079803b097e 0x3ac0788a3d10a6 0xaaa01dcaa91a6e 0xec0d040f384e6)) (q (w 0xee0c88aa9097e 0xec25f8d371811 0xda427a8a6e8077 0x19442c8885a8323) (w 0xee25f8d370076 0x17820fac3db120d 0xec6ac43df8ee6 0xf8e25984868077)))) (q (q (q (w 0xaf415c80ef1a75 0x111e21484148817 0x177225eca5118dd 0x14dc2e444e589d2) (w 0x3474310456f8b22 0xa4431047518522 0x1ec60ff851a8ed3 0x10fa416c39f0a71)) (q (w 0x6d43db4849819e 0x20b43b44853902a 0x128c26f47698bce 0x11142678bd490ab) (w 0x1da466e85e51752 0x16343938750888b 0x17941b58cdd088a 0x33c59244458bce))) (q (q (w 0x179c2228b5e8e4f 0xc5455886ba888b 0x1f1c13188a48ea3 0x15942468be68ed3) (w 0x5260a489f290b3 0x260242fc59f049d 0x7ec129486189ae 0x24de07182be9227)) (q (w 0xa742f3499183f6 0x27ce2cc8a02938f 0x942500c5930499 0x24fc30c4a038b26) (w 0x51c0a589c0927f 0x299e26b83ca946f 0x146a53dc3a30a31 0xa641834aa989da)))))))) (q (q (q (q (q (q (q (w 0x2b0e21484129563 0x202a558c2911561 0x94a564c493092a 0x167c1284acb8b3e) (w 0x1fcc0dd87d2964b 0x2bb657685e68fe7 0x1fd25a0c4950fed 0x7ec15f4b5f892a)) (q (w 0x3126249887a9813 0x2b243ff84a311d1 0x1c5e38b83ba9593 0xd6a637c4e910e1) (w 0xf042be4d1d864e 0x190431f82271a5b 0x353614e8ab11a8b 0x158a4b5c59912d5))) (q (q (w 0x17b45ef4d4f844e 0x1c0405085e897bf 0x355e2b388228e03 0x34b631f8d2d0c81) (w 0x35341ad4d59853a 0x11f45614d4d864e 0x358e0ff82509ac3 0x9426b2c32706b9)) (q (w 0x35a63278d678052 0x35ae15e82b91a76 0xef46b6c9e50975 0x20826b7c435183a) (w 0x192c2c4808703fa 0x20b641686229ae3 0x50c2434d738c42 0x35d612282b88287)))) (q (q (q (w 0x4526bbc51f0b6d 0xcac1ac4d79806a 0x15d460a8a989af7 0x2ace2c78ab2982b) (w 0x35be31f8d6f0c85 0x35f6298858f0b95 0x17342e8858f0a75 0x182c197863e8ba3)) (q (w 0x36063328b1a9aff 0x188c17388150382 0x208441185890076 0x11a425d842f1746) (w 0x299225dc15d091a 0x164c3108ab10a4e 0x12ec3f845278b9e 0x14dc4f28c1d103a))) (q (q (w 0xf0430588190a4e 0x12ee6bf8575192e 0x149e40c85c116c5 0x2d8e01d866516fd) (w 0x19940e28cfb09bd 0xb0417387cf102a 0xec30f8621190e 0x2dfe246860b1032)) (q (w 0x149c25d82550b86 0x182c64b8d7f0782 0x149e2c885ce8977 0x137a67dca810b9d) (w 0xc4c6224d83934e 0x19042468c1d0fe2 0x1f3c01d8665038a 0xa6417382e9102a))))) (q (q (q (q (w 0x14dc30588190582 0x36162ba863e988b 0x182c6468c450c45 0x1aca622c4bb1026) (w 0x142410e82cf070e 0x1ba44ac85510696 0x193458d83b70ea6 0x19944a987a71292)) (q (w 0x28fc3f888150372 0x33741878339066a 0x206c3e7841b0c82 0x15ec2288c87070a) (w 0x205c406863d0aca 0x14dc01d851d103e 0x208c2c4881909de 0x14c4410861d1532))) (q (q (w 0x1734661872e89df 0x332c0e0825509be 0x18fc19a88150cca 0x20743f883850af6) (w 0x279460e8915085e 0x187401d84ef091a 0x12ec40988190a6e 0xa6431044bb988a)) (q (w 0x2dfa30ec60b09df 0x2d8c2c185cf04aa 0x206448a848d0af6 0xba43e782e7102a) (w 0x187431f860b0c42 0x187625d8c450c16 0x19025bfc3e503b9 0x12ec30e860b09de)))) (q (q (q (w 0x14438081548977 0xe12277c3070612 0x7f4128461d87d2 0x32360a28484988b) (w 0x259632a856712c9 0x19021fdc03b07f5 0x11441e44cc38672 0x361e249881c9997)) (q (w 0x36262bb85330709 0x362429e837f17f5 0x2f143008bfb8c0a 0x1e7c6a382830bce) (w 0x165440c80070452 0x1cfa3cfc93909da 0x179c11680a303fe 0x36263008d210bca))) (q (q (w 0xa1c39f81ff0459 0x362e2f285e70146 0x36246c5860717f5 0x13b42ca851b1032) (w 0x16544b9879f1272 0x25ce24686428f3f 0x1654276879f0ac5 0x27415d82068f3f)) (q (w 0x2e241e34bfb8012 0x195c32e8910878f 0x19941628bd89b13 0x256c3264d8b838a) (w 0xfd434f495b89d2 0xe6e1cd853c9b1b 0xaea6c7c2970571 0x12342414d91852e)))))) (q (q (q (q (q (w 0x364e2688a068907 0x19426cac59f14e9 0x134c2264d978b32 0x1fc41ed8c6c889b) (w 0x68c0ed81d70f5e 0x3666114824e98db 0x209a6cdc3c300b5 0x10c425e4d9d8f3e)) (q (w 0x12f63128a630c42 0x17821e2c5930789 0x2b761fa83bb15ba 0xd62658c1a51961) (w 0x89469d4d9f85b2 0x1c2a6d0c3090616 0xca41ad470b8d86 0x71c3d74da385d6))) (q (q (w 0x161c4ae4da5836e 0x147c4384945928a 0x369e059811892bb 0x29c13885ed0545) (w 0x27a40b182fb0c6e 0x29e18d86990dba 0x58e18981c11379 0x26f606b80dd13b9)) (q (w 0x36a61bf838308c1 0x30ca279c36d09e5 0x163c3ce4c3386d6 0x214e6d288528f3b) (w 0x368a2fcc1d70bf1 0x37c4de4da383ae 0x324632c8c90937b 0x31ea57dc4c915f5)))) (q (q (q (w 0x19545684c7b89ae 0x2a0e2698a8295a3 0x15ba68ac32d1a29 0x194c633456f87c2) (w 0x2b1e32a8ac698cf 0xeea424c4cb1091 0x3745a543bb898e 0x52626881489b57)) (q (w 0x30226d6c59b0a35 0x161c2904c0981ea 0x304e2648c128a43 0x2f824c3c4c9130d) (w 0x132c66d4be1834a 0x346e2628d1a99b7 0x332a0c8c1eb0321 0x16646cc41eb86d6))) (q (q (w 0x307e3328c1e9997 0x2c1a5f8c4c717e1 0x16346804b07899e 0x2bd62cf8af49a03) (w 0x2512628c1c118a1 0x194c58c49458cb6 0x296e32c8a5a9633 0x32224d5c4c11355)) (q (w 0x131c6884c898cba 0x1a7e263869e9a23 0x302a5a4c6571691 0x13dc2924c0b89f2) (w 0x25962c289648a4b 0x31b24adc58912b5 0x132c5f54c6d8cc2 0x168e32585a297d7))))) (q (q (q (q (w 0x2ffa5edc65f17b5 0x197c6034bff8cbe 0x2cde32f8b36980f 0xdca5e8c58f17a1) (w 0x2407d43738982 0x164454140f981f2 0x1486330852081f7 0x24f2261c4c317f9)) (q (w 0xa3c380493d898e 0x1c0632c8cb6851f 0x26aa541c65718f9 0x71464449ab8cca) (w 0x318632c8c6097fb 0x36323a8c6590ea1 0x7446364c7d898e 0x168e32385a298db))) (q (q (w 0x2f42644c6651945 0xc4c4904bd18cca 0x19b434280629947 0x32de0fd8c808d0b) (w 0x296a514c59d1451 0x9043594d8d8642 0x3666274850a8483 0x2d826d7c59f031d)) (q (w 0x940fb4db187a2 0x15fe1bf857e83ef 0x2c4a6d9c5930ca1 0x7c41284db581d2) (w 0x36e614982ba9b6f 0x36ee2c981fd1485 0x9b229dc57f0a75 0x7f46b9426d826e)))) (q (q (q (w 0xaf26dec29f0aff 0x6ec3fc4dbf8afe 0x370e2ce82509b83 0xb5e35486d905ad) (w 0x194236cc5990ab9 0x2c145ea4dc589a2 0x37261e88b069b8f 0x2db25a7c1cd169d)) (q (w 0xb641ad4b6d839a 0x73468c4dcb866a 0x373e1e883c69b9b 0x102e20581fb0025) (w 0x374607480ef0025 0x18826e9cdb50815 0x9242ae4d919b22 0x15fc15c4249848a))) (q (q (w 0x24322aec2830c02 0x157a6eac8f90a3e 0x13cc28d4dd78aca 0x376e2f788da9bb3) (w 0xa0c6ec4ddd91ae 0x378660a88a89bbf 0x28226f1c5931525 0x26ec31b4de5864e)) (q (w 0x379e1d180389377 0x1726f4c5c1078d 0x2641844deb8786 0x37be07382ba9bdb) (w 0x176a6f8c28b138d 0x13c42b04df387ea 0x165c2ad45618b2a 0x242c2f789069beb))))))) (q (q (q (q (q (q (w 0x201c24c88e49bef 0x37ee12283589bf3 0x79c02582370441 0x1b9635686e48443) (w 0xeea6fec5ef10f1 0x16641274dff8182 0x7fc2784e01844e 0x381652983c69c07)) (q (w 0x19ca245c4cf0915 0x121a08ec11f023a 0x99c127411f828a 0x166467a4e078b26) (w 0xcb413f83049c13 0x15862b0855e9c17 0xd72706c28b060d 0xa415d4e0f83b2))) (q (q (w 0xaea708c28b18d2 0x32fc37f4e1384fe 0x9fc16e82b89c2b 0x38666b3873e9c2f) (w 0x250270dc1fb04a1 0x10bc3114e1d87b6 0x158c2be4e1f8c12 0x388e13f82b89c43)) (q (w 0x382a712cb390c41 0x2641864e0b8282 0x38a614482bb1c4f 0xa2418280990575) (w 0x36b61008dac860b 0xae229dc53b14c5 0xfb42414e2b83fa 0x38b64eb83ba8907)))) (q (q (q (w 0x319a717c44901ed 0x18da718c6530f2a 0x1e4c5efc47317be 0x38ce4ba89490e46) (w 0x208a71ac5871041 0x29e271bc8270f3e 0xab253cc2cd018a 0xcbc1844e3984e6)) (q (w 0x38f62cf87d29c77 0x319a324c6491a71 0x354a69cc34d135a 0x2b9a6a9c43901e2) (w 0xae271fc0e901de 0x4843ff4e418502 0x39162e186209c87 0xcd430583590c7e))) (q (q (w 0x39262fe86209c8f 0x391a721c12f1c85 0x16345464e4785ce 0x3936195863e9c97) (w 0x932727c20704a1 0x1f7a728c1f10436 0x19ea729c0cf017e 0x197458d4e558cba)) (q (w 0x6ec3d54e578076 0x13402d4e59837e 0x254a72dc18102fa 0x8c41274e5d8cba) (w 0x4bc3f84e5f800e 0x48c3fb4e61824a 0x81472f82069cc7 0x204c0608882840b))))) (q (q (q (q (w 0x3044354e658fae 0x1932729ce530faa 0x33c1574e678caa 0x39ae0908cb09cd3) (w 0xd2a227c0b7089d 0x88a736c2c5035e 0x39be17c82fb008e 0x39606d80e50025)) (q (w 0x39c657e860b1435 0x5f40bc80590971 0xefe1fa83be9ce7 0x9ec2fb86cd0efd) (w 0x1ff425986408d9b 0x2f6273ac8db119a 0x98c1ae4e77858e 0xdb41b58b649cf3))) (q (q (w 0x39ee14585e896cb 0x29ba4a8c95108e9 0x110430d82130036 0x275c496834f0206) (w 0x1cbc39986f30d2a 0x2ff426f83110e76 0x1a443994e7d8cbe 0x2ac1db810109c6)) (q (w 0x199c39586870952 0x4ac093812f195a 0x246c347472b8242 0x6c00f8103031a) (w 0x10fc220841d0e56 0x123432f88e917fe 0x22bc41c80c11cfa 0x49c095812f11ba)))) (q (q (q (w 0x1c42395c4bf035e 0x110400f8401195a 0x246c4eb818d087e 0xc5404b834b0dd2) (w 0x12fc73e872b0936 0x4ac09381af0cbe 0x4bc41c88af11ba 0x1cae09788cd0182)) (q (w 0x1a1c1ca80ab0209 0x10c33986670dfe 0x269c0c582fd09c6 0x123c48d86db0d22) (w 0x1bb437884950922 0x197c1a58bfd0dd2 0x41605e80b9035e 0x137c73ec48d1299))) (q (q (w 0x197c25f86f1134e 0x1a0c12d80629cff 0x114333866b0cde 0x62c57d80b9017a) (w 0x1cbc4b4871d0312 0x39f40d784df0e76 0xc4446d8e7f069e 0xb0425f830f062a)) (q (w 0x233c45581af0cbe 0x41448f4e7d906e 0x20dc4668e7d0696 0x6bc25f88ab119e) (w 0x41632f82c10e56 0xde401883d51675 0xc4c05586890d02 0xe5c00d808506ce)))))) (q (q (q (q (q (w 0xd3c27b8213084a 0x40421f84410696 0x1ba430d86190206 0x246c496869113a2) (w 0x4140608b0f0d46 0x197c16084bf0e56 0x394c5ad4031835e 0x126c37e410590d6)) (q (w 0x1cae1698c1e8d03 0x6745adc1391349 0x16dc1e98240983f 0x98c42842418b76) (w 0x15b61e9856c9cfb 0x25243c98c9f0cf5 0x39fe26c8ac6993f 0x1e4c37483151922))) (q (q (w 0x1bfa740c76715a2 0x2c6c741c49f0936 0x25243b38521197e 0x2332742c5670b0e) (w 0x127c3404e878926 0x3a2607182bc8d03 0x7c428d4e8b8402 0x3a3e29486fe9d1b)) (q (w 0xc22748c3930c29 0x7b40f24e93850a 0x9cc07980211cde 0x7b636d893b1c72) (w 0x90612085f10c29 0x233274ac2290ac5 0x4fc4d24e978902 0x3a6e02b81789d33)))) (q (q (q (w 0x3a7630b862d0b6d 0x34ba74fc1fd12d5 0x2342697c8d71bba 0x18c42704ea189da) (w 0x37244664ea38b72 0x2b8c0fb850a9d4b 0x36dc28541f78a3e 0x79635a81e495c7)) (q (w 0x2b8a35ac0210cde 0x3a9e3268ae392b2 0x1542754cc750aa1 0x124c2704eab8eaa) (w 0x2ee62c28bb89d5b 0x2b1c757c4a30ff9 0x33c2758c30f0652 0x36c42704cf1880e))) (q (q (w 0x360c3704eb3934e 0x1964249812f05fa 0x360e0db84c5062a 0x360c75ac18f1199) (w 0x4ac3334eb78436 0x3aee26788cc9d73 0x1b6c17e8ebd825e 0x3b0629886209d7f)) (q (w 0x1b6c17e812f1d69 0x6dc4f0834b0dd2 0x166475b4ec39132 0x271275bc89911a6) (w 0x6dc18a88d913c2 0x17b430089c59132 0x1d5e35587569d8b 0x3b0a75bceb71035))))) (q (q (q (q (w 0x226410d83150cb2 0x235450c8a629d87 0x3aac7334ec789fa 0x1182764c5850ace) (w 0x2e8c655842705d2 0x3b0c76488d51d82 0x14fc10d8629098a 0x2ebe5d786ba9747)) (q (w 0x1b9c2738ba31035 0x91428c4ba38a7e 0x17a45768ba29957 0x220c75b88ad0bce) (w 0x220c762881a9747 0x6dc5fa4ba39746 0x150435d4bf5898a 0x38e41a58635030e))) (q (q (w 0x23644f08d2f1bba 0x226418a86590c52 0x1d420c3c86b11ae 0x150610d85891a6e) (w 0x286476382450a29 0x1d4269bc8d10b3a 0x220c10d85850076 0x18a42a08d369d87)) (q (w 0x1e4c0c38ec30a7e 0x19f433b87750dd2 0x9cc17c86df0db6 0x14fc5d188d709e6) (w 0xc54435821b1d6e 0x61e40d88831132 0x150646684cf19e1 0x18e42f684930bd2)))) (q (q (q (w 0x27a42af85650c6a 0x22b40db834b0dd6 0x16645d1c3150cb2 0x161c5fa4cf19036) (w 0x23542b184ed11a2 0xc5432c89e119e2 0x33c62cc881b1132 0x23442c38ba311a9)) (q (w 0x34de2bb855e9747 0x188c31285ff1909 0xb143ef8d37190e 0x161c46a8ba30582) (w 0x2fd25d1c8d1115a 0x321a642c3150cb2 0x321440d4eb79a6e 0x254c3c88ea49d87))) (q (q (w 0x2e8c32c803b036e 0x317c46985991036 0x166444c886b19e2 0x32b43a14ba391a6) (w 0xbec69780210716 0x1b6c52c898f1c72 0x18a441b88ab1276 0x317e46b8273062a)) (q (w 0x377462f87830c31 0x196431488d913c2 0x7b262fc86b1132 0x11c33886b90d82) (w 0x38e417d8021018e 0x1ba449d86db0556 0x19640db89970696 0x20dc4558273062a)))))))))) (q (q (q (q (w 0x234c67a84fd11ae 0x14c475b86248043 0x357424541ed915a 0x4bc2b188cd09ce) (w 0x1b6c52c82fb0236 0xd342d689428d73 0x235435c86e90e5e 0xc5432c81b703da)) (q (w 0x8416082c50fbe 0x226467a84fd18be 0x21ac46b827311a6 0x206c64288988043) (w 0x1aac35f8e6e83db 0x6dc33e8c61046a 0x233c01d86bb0ea2 0x1ae618a8659106e))) (q (q (w 0x226401081ed0586 0x21ac46b82731036 0x8646985991746 0x15143158ebf14fd) (w 0x192c2c183150cb2 0x124c2a046bf836e 0x17b42f486bf0c72 0x160c18a8659115a)) (q (w 0x27142a0c58511aa 0x1bac37889e9134e 0xc5432c81b70696 0x101c24246bf9132) (w 0x1e7417e8a810236 0x101e26785650a8a 0x233420385410c69 0x22b45e8848d0926)))) (q (q (q (w 0x6dc32583150cb2 0x161446a858911a2 0x1afc4f489a70db6 0xd2c37486eb0de2) (w 0x22640db83150cb2 0x27843008ec0880f 0x235446884070582 0x2782203c5850b12)) (q (w 0x22643738ec31a3e 0x121640d84070a7e 0x124c17bc2f71199 0x1afe1e889428a83) (w 0x15060db8bd10a82 0x18d424d877f0bed 0x23542b38c9f197e 0x31844d387930a82))) (q (q (w 0x20dc4678d1b1292 0x16742e983150cb2 0x12222a0c1b70076 0x144412944898236) (w 0x278416385408bef 0x21ac20384851d86 0x101e010881b1132 0x1ab42f9870f07f9)) (q (w 0x49c09785dd0bc2 0x1d445ba8773043a 0x121618a86590f4e 0x13a464282c30076) (w 0x20dc46788d10b12 0x235c139881b1132 0x6c190d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(16,291313611248061470120965180629859496017979),(24,4523517148155808120001319435231257),(29,95),(41,1058442130035409035),(67,1425502),(75,37783396492972694723559456),(83,69289822828894851084498636427669774362),(114,968380582781444234),(121,11437499272096421175334),(124,963870386419859607),(125,16174997705),(130,291311949104438445937776634143054097539098),(142,123615100178952994481725446),(143,999920078253678749),(161,999920078253432971),(164,986376289995923603),(171,981886983952629915),(172,16040591424),(177,316941063208379527430616252445),(195,35560743570459108027681278818908086358),(199,1949915),(200,3652653506969536118790),(241,1878064824006098994),(242,1751956332824813574),(245,9187460452737296728210),(246,529896371083218397581762060344),(247,1819509227992186914),(250,1090003058870067217),(251,7261830583424573318330537975660584),(252,103375185313605697942470728),(258,71939720379227113057026215),(261,73449401725068866288173190),(268,128452205509049651562856456),(272,3689686618252960423976),(273,1342130966025822218),(288,2305148675448158632655591003039780941544084723242499375138),(292,8707921672960034070695),(310,8191178615430451536019),(316,1378133375436873746),(317,1378164161762451474),(318,1378164162030886930),(326,76171219038350534145310825),(327,1099011912359174291),(363,247607352773361932021327478808),(368,1121530462130938039),(378,316949224232560301205489123360),(379,1071974373017731158),(386,6936818046012461760659),(424,8523265060698026549423),(441,21269980672137193240071243182786232352),(444,14794739153262386675778),(453,194620672491619),(461,136355549880529),(466,1085494518286459016),(469,1486237360156401674),(470,1486246156249423882),(474,119309226336310),(477,1540294300586926102),(479,111829918476942290041921591),(482,132506051018927),(483,208),(484,981904030141407378),(495,1878064273109434418),(497,1139532766213546138),(509,4612095881731566338080),(510,12470404365078758055954),(511,12470512451469814947858),(512,12470512453668838203410),(514,106114683740217),(515,330790021390712740865076994056079807266875),(517,58639691477383589835980938),(520,1089990970954121427),(521,981902380739747986),(522,1089988771796639890),(523,1089990971155439762),(524,1089990970954113170),(539,38689684934753298307235866),(546,1121530463943221474),(547,1089992620221554834),(550,14497276054),(551,122060220809239),(552,1121515618656944322),(553,977399330331181209),(554,136904701657289),(561,136354006220952),(562,511805950012342414503419297276739015213122),(565,941322698247356448),(577,999919524135018579),(578,93546610558882746019324708936732054984634882542813215),(580,120960977616923),(581,14698561690),(598,995415927595483293),(605,1139547611096924190),(606,5111783787106347415652768666812592),(609,1540278906819895321),(626,13651113095330943262770),(629,1288059732078305294),(631,604188189458434358556730048668),(632,16242229475),(633,16242262243),(656,1657386792527913033),(658,299613227610234533880162254882),(659,132506722107568),(662,13282160193960348811304),(663,13282196226605859799080),(669,623996742093050396105141698736),(672,22747329085960265568822130459372618702163343269919),(675,4650209049288385189583074884517069763633700946),(686,9187573055370552598703),(688,133056746578090),(692,995415378108162204),(693,114852675792886373519163437),(694,111225898334040836929290317),(695,136905372827849),(696,13429734148749316948012),(697,307042076882518952193550516258),(703,75264635363083714307678375),(704,1794159),(709,1751961835148230758),(721,4612231017211802542172),(744,9150670557826466250928),(753,1925339),(763,8781699644807752048810),(764,12953297049),(765,1675407239156768852),(782,8892285521561663324305),(804,235228254575074050580727201814),(806,233105055924318),(819,14351864145614343323654),(820,13651153631026661179442),(821,14499438098204019736582),(822,14647012050793696149510),(823,1747451633954258978),(824,14942159955973048975366),(825,15089733908562725388294),(826,1842027226129039394),(827,3449143),(828,3481969),(829,4722861930511877144608),(830,3547451),(831,1860050425496748082),(832,14942425704639981224002),(834,19948530483311984024567814),(837,3186967),(838,3318039),(840,3449113),(841,3514649),(842,3547417),(844,3416349),(845,3514653),(846,3547421),(847,27808651550416138681237526),(850,16175030480),(851,869297544366366874),(852,1769969632091111458),(853,1787984030600593442),(854,1805998429110075426),(855,100617260572822),(856,1819515829558788198),(857,247613398103517356856353030178),(858,30831297947168162319712279),(860,35559384460825804409116027512617762847),(861,237503102435422),(862,38689906390267671071146066),(863,193528072773663),(864,40213812356598917008348411596546687035),(865,3350827),(867,3186995),(868,1801471740409700370),(870,36272091640008663909163026),(871,2892087),(873,316941063208379509286795165718),(875,3547447),(876,1062978719843737770),(877,3383611),(878,3416379),(881,1693419988129865753),(882,1427696060410953762),(883,15705358563),(889,3547457),(890,3187043),(891,2028448957264014187361744988487686),(892,2515266406971510306941989988876316),(893,3187015),(894,14942313105852063088706),(895,15052993570294320398402),(896,37781330205425513064038426),(898,3318087),(899,136903694917816),(900,3187019),(901,2711851),(902,3187027),(905,869297544366383261),(907,316947410142773538019680190486),(908,3514711),(910,3383643),(911,2842911),(913,3514715),(915,232759023588511171590498803726),(917,1441218405574606873),(918,124804368777350),(923,999886538988011673),(924,80273610948675),(926,129204361674891),(927,711649014735487006),(930,3449191),(931,1071984270166646919),(936,37782990570027480871485482),(937,3416427),(938,3481963),(939,277331515939669825595971534882),(940,2271899778577775247328590166507564),(942,1035908187906162790),(943,1089951383434608754),(944,136905506832567),(945,1080944184179867760),(946,1116972981198831736),(948,8929021365024385925136),(949,131957100232815),(950,1053922586415644778),(951,3023201),(952,1445753894462185570),(953,3416435),(954,3449203),(960,657604719695413264),(962,576529479162880032),(963,1896085819988279352),(964,10551929453568162258970),(967,134156727763133),(968,68726859456544),(970,209465555927134),(971,391851652568793113),(974,1121528814205984976),(975,1094503917570736158),(976,38690238436164598141534300),(977,230906032668766),(978,4722861926662109847583),(979,228707009413214),(980,1292566082363998234),(984,1071983720075223175),(989,11585118278274758623261),(992,1080990364070625361),(1017,95667981844513),(1046,9187577558973468688568),(1060,1540278906819895327),(1063,106115422945456),(1065,105563720646689),(1066,12987084357369612992541),(1067,130857386663975),(1068,1139516821147066461),(1071,11812593834),(1072,87971601784967),(1161,1071957328373563527),(1162,121510599205058),(1163,15973728337),(1164,316946806270213585905977131025),(1165,3383583),(1166,2629919),(1167,11843233051280771596310),(1168,38689684934738452819607584),(1169,10551947470165694996502),(1170,708176663915671796788658446358),(1171,130856783552657),(1172,15975456864322661515296),(1173,102816283074587),(1174,3449209),(1175,38690090808144070435012640),(1176,11843386222602074521656),(1177,316949224343213728106459562016),(1178,1892571),(1179,824256599484997767),(1180,133606435258599),(1181,3383607),(1182,1540294300586926150),(1183,38690090862203211298045984),(1184,38690090862203210492739616),(1185,193519415730207),(1186,544999334170386526),(1187,2892063),(1188,227057741971550),(1189,3088695),(1190,139102986404025),(1191,4722911482203614199864),(1192,232760536037143348928926007322),(1193,576521231751839776),(1194,2892091),(1195,1080950781651853342),(1196,3481959),(1197,38689869460746878073749542),(1198,8486321995566612815926),(1199,15200693644017212915768),(1200,130857723322563),(1201,100617260548153),(1202,4612194984016132948048),(1203,116562259886225),(1204,3547423),(1205,129205167055014),(1206,940873120095311663271275798588),(1207,828762948495417479),(1208,1080983767806247005),(1209,139104060145757),(1210,235304079179870),(1211,157788509421662),(1212,6490910862178492698276088439570464),(1213,1058439931279917086),(1214,101167351095319),(1215,886420383052296136777274245190),(1216,999887088878035079),(1217,1585329197549821969),(1218,131956831281259),(1219,10551947470165694996494),(1220,15200662103973998108704),(1221,139104932790456),(1222,34458075451054093767082002),(1223,11437526296992653131814),(1224,824256600088977543),(1225,102816149790859),(1226,1445688469694529562),(1228,1139543212648366288),(1229,8781695141208057634991),(1230,1139543212849717474),(1231,3121505),(1232,1139513522008596634),(1233,118208238706841),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,37782289530702285125320736),(1238,3121473),(1239,119861130018911),(1240,873801142584434822),(1241,2892123),(1242,2842939),(1243,2580767),(1244,981864992377716826),(1245,12802616916633994362940),(1246,716156463526002742),(1247,1134987379708313724),(1248,864771402066083904),(1249,837749804301860922),(1251,133605830893746),(1252,235228254685754509524822335510),(1253,1414228693312036890),(1254,2810167),(1255,1292563883072208918),(1256,3449175),(1257,2810143),(1258,28412966809682179250143254),(1259,3383639),(1260,3088727),(1261,2547999),(1262,819735405792378934),(1263,2596457946921626782605488307961888),(1264,9150548936445525671993),(1265,1040432131183337622),(1266,1139532216458084546),(1267,2892119),(1268,3416445),(1269,3514655),(1270,14315123807345938333762),(1271,1071959527396786315),(1272,1892567),(1273,129758144192687),(1274,8191196629828960985235),(1275,1139547611231617208),(1276,136905506881720),(1277,846779546229497995),(1278,103366643826827),(1279,3468402252761268617248),(1280,1085464278964977830),(1281,132502963740838),(1282,10671571094),(1283,1818799),(1284,1085473625686343855),(1285,18136064257745605462638614),(1286,1715941832947007520),(1287,1139547611231699122),(1288,3416411),(1289,2842967),(1290,1135013220848730224),(1291,1139547611231748312),(1292,9187528005075795230806),(1293,16644571265),(1294,136351656714294),(1295,136903694721208),(1296,32039338462675541940060166),(1297,131956831969391),(1298,1080992564033478686),(1299,127558852468911),(1300,127005875364010),(1301,14899871919),(1302,8486484121853924925523),(1303,8929260079443331440723),(1304,1134992872366907451),(1305,8929061886975671803965),(1306,52896629638821512430960670),(1307,7084391984856363483200),(1308,130857387450534),(1309,1004405532986228875),(1310,95667310641286),(1311,8929278060856559296542),(1312,91819892490375),(1313,9150670558927857172656),(1314,131957099716711),(1315,86441553801713006451875865),(1316,38689684934720308931379214),(1317,16644964481),(1318,103366643867818),(1319,842274297670213779),(1320,1085498366644265136),(1321,138554573168849),(1322,131955691233424),(1323,6494024117452704669832),(1324,3383667),(1325,37783211921949166198521888),(1326,3039543),(1327,103366643761203),(1328,1855553423341846584),(1329,9298244511517399384240),(1330,12550873242),(1331,15973613727),(1332,1445688469694595098),(1333,235228254685759019721720832026),(1334,101167352135815),(1335,247607956756593337525648572422),(1336,13872528070710057934904),(1337,9298275992726473170974),(1338,1949911),(1339,34758831188952051322503190),(1340,38690090808156164995727385),(1341,1071983718397427849),(1342,1116976274834137143),(1344,132505379938498),(1345,37782916783059432370339869),(1346,3121467),(1347,139104932823228),(1348,1589841045326987320),(1349,13872528070709923864632),(1350,9335137999664885547178),(1351,139104395952333),(1352,130853628108839),(1353,1071985916481241263),(1354,139102985822269),(1355,111225898279995991730290705),(1356,1139544862318485724),(1357,7084261359569871495198),(1358,1116999922856960055),(1359,13651108582383788974135),(1360,71939277414168915359293579),(1361,9335052420824927109314),(1362,1445686270402904086),(1363,235228254722648004269512531990),(1364,1094505567107211430),(1365,16980476124),(1366,11585073225236054728730),(1367,74961296747737513472761911),(1368,12550873258),(1369,1085497268072218825),(1370,1139545409590984898),(1371,122060489121946),(1372,14429675667),(1373,139104396075234),(1374,130853629116465),(1375,1071983720075149417),(1376,1139544860908855483),(1377,995415378779332754),(1378,1396207697464320022),(1379,14020088508102268911676),(1380,138553096110173),(1381,11745444006),(1382,9150449786876590481433),(1383,122059549434001),(1384,13577366650333239574576),(1385,136905507012792),(1386,15503966416),(1387,7084252354570109820987),(1388,995414828352340162),(1389,136905506881719),(1390,34760233299147434435690518),(1391,16712007896),(1392,7084396498901283635258),(1393,1052320970972882408460822306914),(1394,1071985915675852939),(1395,684627416971264024),(1396,12953452704),(1397,12953477280),(1398,9003105614084372316335),(1399,1094477526070509718),(1400,9335151511563212128460),(1401,16040771670),(1402,1035927981598785670),(1403,999920078253924565),(1404,8043744272225300602907),(1405,12765561280205473407007),(1406,16913006721),(1407,1585329197549879313),(1408,103916131205270),(1409,1094477526070411414),(1410,133605831188693),(1411,15772377296),(1412,1139516820946133145),(1413,1292603468108496928),(1414,38689094629902750971019286),(1415,10551929440923711389721),(1416,1094498968359362743),(1417,101167351906451),(1418,2028466291749516060052333485178886),(1419,1071983720075288751),(1420,4612231017211601076280),(1421,576521231751938080),(1422,1949855),(1423,1099011915513651410),(1424,1292566082363932698),(1425,96718788228419618752167965),(1426,11812593830),(1427,136905573990589),(1428,11806479192865420607517),(1429,986391685037965471),(1430,136904768463032),(1431,9187564047074940551344),(1432,139104932954300),(1433,4722758340022389440534),(1434,869298094524833945),(1435,7626978365444732941555842754543641),(1436,16443203754),(1437,4722726788434101485590),(1438,86441664356061815668711446),(1439,1974494),(1440,837755298839748666),(1441,1558314196654440474),(1442,4722780864068645552154),(1443,86441553675596823252877329),(1444,4612208487665236156433),(1445,999886538719543441),(1446,1099011914909311159),(1447,120409476554909),(1448,9187577559523492823249),(1449,4722929493302514548765),(1450,1544765462205054998),(1451,136902151209136),(1452,1292563883072307222),(1453,64683398121148463931506774),(1454,15975290227836303171606),(1455,819740900330266678),(1456,13960077471),(1457,60479314075673),(1458,1990851),(1459,15200693646216236204092),(1460,28412966809694823701012506),(1461,765698258651717771),(1462,1139516820946149533),(1463,232749654376493142173167067150),(1464,931039717589282765553613455432),(1465,106115422724249),(1466,38689684934735703973445658),(1467,38689684934735153613586458),(1468,106114684551321),(1469,38690238337060663837589533),(1470,38689684934733504681754646),(1471,8892271984371414827160),(1472,1818735),(1473,16175055056),(1474,999905230819868817),(1475,15503909072),(1476,1827024),(1477,15906627789),(1478,139104597278899),(1479,16175161566),(1480,176480207093854),(1481,1589803657770450970),(1482,139104530170044),(1483,139104530301116),(1484,307044495029306091031447011394),(1485,11437373169657520209951),(1486,136905573990593),(1487,950360688727310483),(1488,9150666055327894225096),(1490,136905506963639),(1491,1433759),(1492,15772475614),(1493,999919527893885067),(1494,316941063208289452138929848346),(1495,38689684934735703973380122),(1496,999899733328912537),(1497,10738720918),(1498,596759038582105025218346549442),(1499,1585335795760980048),(1500,38690238422652149052342320),(1501,11326598117525976858630),(1502,316949224343168704206558650393),(1503,86441553801710807428620317),(1504,136905574121665),(1505,626472622171621152804904214728),(1506,133605831123122),(1507,16175128798),(1508,626472924403076050965243756749),(1509,846779546229530781),(1510,123617277192009961460531234),(1511,999887088878067851),(1512,5050916748228279681007576045551648),(1513,981904030141407383),(1514,9003105606939157643476),(1515,15089909585234157207586),(1516,38689684934738452551172128),(1517,596759038729620380975490334752),(1518,106115489857689),(1519,517286691759710441107412338424200550645786),(1520,10551947485558790660121),(1521,1094475876803010707),(1522,100615380738099),(1523,1139540462862344379),(1524,1486237360156401707),(1525,38689684903195111539818521),(1526,38689684934720308931411990),(1527,15975456864322930016288),(1528,34760011924705548257411097),(1529,20771215883096574528309361906752438301),(1530,4722861914566810861599),(1531,63145348290971402350547985950191345693),(1532,1139544860908806301),(1533,8486452634594785419411),(1534,4464535454784581763097),(1535,103674724075314191601696800),(1536,111829918476953286232129607),(1537,14698619093),(1538,10551929440373620023313),(1539,710650429112027053532928802841),(1540,968374537145409671),(1541,2535600817311215543840439949131810),(1542,139104597278905),(1543,626472924366164548418442690754),(1544,940909693458982192140555878460),(1545,12765709898993713274909),(1546,139104396075228),(1547,1085498367919390825),(1548,3468402252761201508381),(1549,13356212885382383886434),(1550,1139532215182966941),(1551,549710060877732486965328134230),(1552,114852675792886373922201692),(1553,1085498367583994057),(1554,7626978331288261571481858375876640),(1555,134702792401050),(1556,12766097210211606159386),(1557,1085473625686147217),(1558,9335137974920840192145),(1559,104575551798932480008347677),(1560,1085498367919333552),(1561,116009685147786),(1562,133606435250386),(1563,139104530219186),(1564,6973711533054328791094),(1565,1071986469458272395),(1566,846779546028163211),(1567,1715941833081323552),(1568,38690238436155800974491680),(1569,1445725855439093792),(1570,1071983717189550255),(1571,132506923581645),(1572,1135007167897362486),(1573,999920078253678731),(1574,6715331001493094449206),(1575,12550750362),(1576,563001634830286877),(1577,9150404751430072582169),(1578,15200693613226860347424),(1579,846779545692643467),(1580,1058449279075721355),(1581,8929224051753676882132),(1582,1058448728716075162),(1584,37782990570027480871469088),(1585,114852675792881974466011165),(1586,9298244509318174605513),(1587,14020088512500852293692),(1588,1094477526137757862),(1589,53174251825758666165172043633125687328),(1590,871568124268244830591187140638),(1591,8486321992267675230262),(1592,138554573168861),(1593,9298240007917839073501),(1594,130853696299051),(1595,94909458282657221672656922),(1596,32040223766784440828968970),(1597,87421711761553),(1598,34760011924705551143452694),(1599,1139544862318362829),(1600,12282282134),(1601,1121528814340202722),(1603,1121515617918664857),(1604,41377110018849265374736329099866234912),(1605,1121502421899804825),(1606,8191345281055680061597),(1607,96718788498638895130804256),(1608,11806479192865622065184),(1609,139104932921527),(1610,139104597278907),(1611,139104932823227),(1612,1765467131706925062),(1613,4722758340022389432345),(1614,136903694885065),(1616,842273746773524627),(1617,316945898985377404948469514269),(1618,136903694917815),(1619,102816619405466),(1620,1139547611097522392),(1621,8781695141204769235115),(1622,123615100291544634567647238),(1623,13614273638833173692448),(1624,86441664338046867269173273),(1625,1094478076094898330),(1626,136905506832571),(1627,100617059221639),(1628,8929224051753676882125),(1629,122407096840658888262115334),(1630,15571149026),(1631,15089945614032249954338),(1632,999869492329414688),(1633,139104597278877),(1634,921139219441970303187357958226),(1635,188571613405215),(1636,61816607172050968150277726847409750098),(1637,129204428857483),(1638,136905573990553),(1639,136903694426229),(1640,32039338462675541940101126),(1641,4722776355517860388890),(1642,16443203738),(1643,8191340767009618239642),(1644,139103993299149),(1645,10551929453568162258958),(1646,133605831155925),(1647,7464503672539729304130971700674668),(1648,15503908945),(1649,869298094524833937),(1650,15503966289),(1651,132507124875409),(1652,1058449279075868826),(1653,8781704123664878059658),(1654,130857387212905),(1655,1139516821147484313),(1657,76171514199766512648683714),(1658,1090001967479832746),(1659,1121529914053157080),(1660,9335137998014409965762),(1661,8892402627796895547568),(1662,136354006221005),(1663,86441553801713007995387935),(1664,1085496716839837871),(1665,869298093987979421),(1666,2312442302471184551193173175713809),(1667,122060556427411),(1668,14020102025498824900699),(1669,38689094629935189986983968),(1670,136905372786904),(1671,32039522930116279035576326),(1672,3357699279667662995482),(1673,133603280773290),(1674,990894733097410707),(1675,76472675500278829288685715),(1676,106115221422237),(1677,235302870851615),(1678,106115422945440),(1680,136905506963643),(1681,869295894964723857),(1682,103366643761299),(1683,15503966383),(1684,130853629149223),(1685,711654505246343185),(1686,1139544862251368636),(1688,120960977616991),(1689,589329282504428604280055193622),(1690,316932297315501115712523730970),(1691,1085498367852257450),(1692,2596457950851484368180362550312992),(1693,873796744135131270),(1694,102816082509963),(1695,132502963740842),(1696,71939720181067079715209351),(1697,1040432681274695830),(1698,76473561182700542774075563),(1699,8781690634856698331270),(1700,981868287690809377),(1701,96718788228419618215272465),(1702,9335133471323024908448),(1703,1071985919098577071),(1704,963849492678492241),(1705,7932816107608877383704),(1706,9335047917225567240220),(1707,8633787863964255625246),(1708,1139542662825083065),(1709,999919524538212491),(1711,9335151499467107565724),(1712,995413179554291858),(1713,1071983716719779975),(1714,106115422879904),(1715,1071953480082710663),(1716,1004399485672153223),(1717,552179897212756986745675104394),(1718,76472712506381159533920412),(1719,9335115465721481019580),(1720,6752260518984335319070),(1721,1121530463741853880),(1722,6789226075725338370219),(1723,911162559004888583535338512432),(1724,65289410570967669760229521),(1725,1139516821147680944),(1726,1121528814205984944),(1727,139104932954299),(1728,495447642231808032),(1729,4612095881731566288927),(1730,1139544862318485692),(1731,981871588574732318),(1732,16913465473),(1733,4058707070318893465625),(1734,37783211921949165929889821),(1735,134702523932838),(1736,1121523862913605782),(1737,14698274975),(1738,1761455),(1739,15772401839),(1740,108203104102101054196080678),(1741,130301792723082),(1742,1058472916629209118),(1743,106115490046128),(1744,58639839069350577686372486),(1745,1121502422637977753),(1746,86871082803233),(1747,7969822190145430036616),(1748,119311374590104),(1749,999886538719502471),(1750,127008761110663),(1751,1794223),(1752,11745353809),(1753,16175055023),(1754,101167351980179),(1755,130853696299047),(1756,103916198355094),(1757,74962293209700666021634215),(1758,75264487559447543635370151),(1759,75264635363083714307678358),(1760,864776894657339417),(1761,127005405601958),(1762,15973703839),(1763,9003105606939359002838),(1764,15772377169),(1765,139101174423712),(1766,106115221414045),(1767,81),(1768,873798943695364234),(1769,7158165463547801493642),(1770,9150675058121249792105),(1771,130857655681133),(1772,1090001967412732070),(1773,9298122849998177460310),(1774,9298249001915302977622),(1775,8781704148404426662054),(1776,8892389110399600918592),(1777,1085496715363352751),(1778,1085473625619234991),(1779,128103306305670),(1780,16175177961),(1781,130302598029450),(1782,846779546229465235),(1783,968375087236792473),(1784,1094498966815842487),(1785,13651113095330339184727),(1786,129758144512170),(1787,9298249016208954138736),(1788,8929206002164486258781),(1789,7121289990348647784615),(1790,9150404784419448447030),(1791,12618090910408098701337),(1792,129205167063215),(1793,1089995916138832007),(1794,16913400045),(1795,132502896590993),(1796,1090000317876396202),(1797,842273747042017419),(1798,1094478076094898346),(1799,869298093987963025),(1800,1094477526137757831),(1801,102816686727318),(1802,2292159898610742275262897157709858),(1803,136901748514982),(1804,589312657892976132098064728094),(1805,1071957328440713351),(1806,316949224343254276446024368145),(1807,1139547609755197624),(1808,8855509142399195119786),(1809,102816686727334),(1810,1121523863114940586),(1811,842270998262898835),(1812,842274297670353043),(1813,1040432681274720431),(1814,1860049874130231318),(1815,67405621042095880578154630),(1816,37783396492997436017180732),(1817,40378910957826702684415994767346204698),(1818,1035914783298019358),(1819,1040418382992457758),(1820,11437499272096421175318),(1821,139100771729562),(1822,16040263704),(1823,6752224486891466080280),(1824,101167352037523),(1825,981870484633411611),(1826,9187577559523492561073),(1827,139104932995265),(1828,1139547611231748280),(1829,1139543212648317098),(1830,1139544861982597307),(1831,8781686107067412504710),(1832,1071953480081825831),(1833,963870386016215063),(1834,4464607513479943421984),(1835,66527836209184),(1836,83572547657757),(1837,66498447197151379519078544),(1838,544996034360246304),(1839,8781704123664945242247),(1840,711654509138894875),(1841,6862891406993494630427),(1842,7896044219949998620695),(1843,1909594969066029150),(1844,11437373169657520111647),(1845,86441664356074460052430873),(1846,96718788228420168440864793),(1848,16443244673),(1849,5111707026057354508643886771110033),(1850,73752371049700833052246044),(1851,316949224121807763225604128800),(1852,869298093920878737),(1853,1099011913835569335),(1854,963876435008823382),(1855,114852565058373786186252321),(1856,124523971615290818510151728),(1857,15053106169082238533698),(1858,1427417852666936263625419796818709631641862176),(1859,981902374900310102),(1860,828762947891437703),(1861,1040432681274515591),(1862,130857387704359),(1863,1010195646232350740450671951938),(1864,13872528070710125011017),(1865,103366643630227),(1866,1071985919098478731),(1867,8191345278306900197462),(1868,64684431138816591129526358),(1869,56825417187140972093513867),(1870,511845826933355506030479646992453834571824),(1871,1058472918575931567),(1872,8966176090544206037078),(1873,500954132735893902949943460176027906867232),(1874,1058463566216740945),(1875,4827649293458153484832246864822366),(1876,896340526022924493823801122914),(1877,15680227917992938979370),(1878,106390195055571873594736672),(1879,963856090553622614),(1880,7707845546062093411765189583134806),(1881,129663751230237493135376416),(1882,130856245739606),(1884,963137300016918435382201303046),(1885,122609908531286),(1886,8228211674477676978203),(1888,1121530463808970936),(1892,4612194984015730294826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2241822,get4 s2241822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2241822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178438885f307f9 0x152c0978cad0bba 0xbe417d80c70196 0x24ec36d8a591c72) (w 0xc5432c834b0dd2 0x124c75a43fd84e6 0x6dc1fe89e117a2 0x22ac325858511aa)) (q (w 0x235c44c8315106e 0xd2a1fec59d10d6 0x2dd45be86e9030a 0x7452445f39292) (w 0x49c0c880cb0562 0x6dc36b821f043a 0x1aec3a88b75090a 0x196441b88cf0076))) (q (q (w 0xb0c242c273062a 0x235c36083fd03da 0x21ac0c38021080e 0x8640d88831132) (w 0x11dc388849707fd 0x10c2a6867308ea 0x261c17e80c70196 0x246c36d871d1246)) (q (w 0x4bc5ba4187825e 0xff640d88cd135e 0x101e08d873715f1 0x101c17d8eb30dc1) (w 0x101e26b88cd0926 0x65a010cba70041 0x104a24bc0d7026e 0x349a360c5eb178a)))) (q (q (q (w 0x954127471189ae 0x32c0228d0e8e6f 0x248c4c384e1018e 0x254437089eb134e) (w 0x124c127821b05fa 0x16242c388d504ca 0x160c323883711a2 0x11ca4cbc12f0c96)) (q (w 0x179c1f685ed1376 0x26ee32586470bd6 0x9441e885110b9d 0x2354397826509c2) (w 0x13b44698585030e 0x20dc45584931376 0x192c2c186470ba6 0x206c4668997025e))) (q (q (w 0x21ac4418b81099e 0x2c2c5a341878042 0x265e32586470926 0x75c3de87df1ca6) (w 0x2354132835d03b2 0x2cd24ddc8d10b0e 0x25a44918e53138e 0x17ac1f684730e4a)) (q (w 0x144453149c5825e 0x23541328251138f 0x271427688d30b0a 0x192c2c186290926) (w 0x133c40d88cd1376 0xc3c18d87fd1702 0x61e0108883030e 0x38ca4ddc5f91ca5))))) (q (q (q (q (w 0x271609786570926 0x29fe4f48a1117bd 0x25dc4ddc9bb1245 0x271418d87fd0cae) (w 0x25de40d88cd135e 0x7ba4e2c1f10499 0x148e2918af98d02 0x220c0c38daf12ed)) (q (w 0x19f463b41878042 0xec42a18a2092ef 0x18e406380cb008a 0x248c4c38b4309c2) (w 0x27ac39189a70f26 0x191c17d86e10db6 0x2cd6249812f0c96 0xc6c3fe8b0b1375))) (q (q (w 0x9cc41b8493166a 0x220c325864710d6 0x16062c088cc9377 0x234a4ddc8d71376) (w 0x23545d1c5850bc6 0xf6c4a94bd184ca 0x1ef432a8bdf8076 0x26ec132826311aa)) (q (w 0x7c41254c5f9036 0x17e410d8e530562 0x1b5c33e87fd05f2 0x195c5ba86bb0242) (w 0x21ac46b82730076 0x220c40d89bb18be 0x19e44d38ea298bf 0xec733897507b6)))) (q (q (q (w 0x98c46a87bd0caa 0x2df2642c25504ca 0xd64160803b0cae 0x1ff42fc8e53190a) (w 0x26ec62f830f0636 0x21ac46b82731036 0x7c450549bb9106 0x282e12782510436)) (q (w 0x26ea62fc33306b9 0x1f7a0c3c021030e 0x6c44ddc7fd0bf2 0x68c5744c858356) (w 0x33c62fc87fc993f 0x1ef40d681a71375 0x206c57481a784c6 0x860c381a30042))) (q (q (w 0x61e2c3871111a1 0x3ab24ddc6011739 0x19ea5cec65507b6 0x195401d83db0946) (w 0x865d380209a1f 0x195c2518db10cf5 0x347e0e6803b0ffa 0x21ac41b8b350b01)) (q (w 0x226418a802104e2 0x2a9473645819106 0x21ac3ef8e53058a 0x16040db88989a5f) (w 0x32c33345819036 0x32c0308a489abb 0x96c12b866f0cce 0xbe212bc65918c2)))))) (q (q (q (q (q (w 0x3a141304e339ca2 0x95c2a086c511a2 0x49c09586b90d56 0x8d44f082c70586) (w 0x31843a88bf516ea 0x21ac41b88cf1156 0x131444c83150cb2 0x1604441802104e2)) (q (w 0x206c44c81b71036 0xb0c24286b884af 0x160412b88d703da 0x84138886b1036) (w 0x7b65d388831132 0xc6c09084a31759 0x282a12bc657098a 0x21ac59a88cd17a2))) (q (q (w 0x95c3fe85f91ca6 0x9862c18837190a 0x1f7c64289971199 0x121640d85f91ca6) (w 0x1ef42a0c2631c1d 0xc3c5c084cf090a 0x321412b87fd04c2 0x133c1fe42619036)) (q (w 0x7b432b8261140e 0xff6441802104e2 0x121613181d918bd 0x104030812714dd) (w 0x2df45248bed0592 0x4bc24986d28b03 0x1602355c657098a 0x12143de83fd0632)))) (q (q (q (w 0x195c262886b04c2 0x1ff42fc8e530fbe 0x841388c8504ae 0x22ac46788371106) (w 0xd6a130c81b03da 0xa4450443fd8522 0x61c46a84858526 0x61e13081ed0042)) (q (w 0x61c1308d1f03d9 0x61e0f6802115d6 0x7b40c381a315d5 0x1b6c63b40218042) (w 0xe9410241878b06 0x8446d857504a2 0xce446d41ed8b06 0xba473b88d8840b))) (q (q (w 0x95430280b30546 0x16061e08c8684c3 0x236c435820504c1 0x98644c86650042) (w 0x236a35cc0210409 0x17a2362c021172a 0x4bc374871d1852 0x12cc16088cd069e)) (q (w 0x2cc32082a3091a 0x95432586470c0a 0x13b461b47518672 0xe742e7499791a2) (w 0x160c52881ed0746 0x15f42c3899683db 0x307425b81ed11aa 0xce430286410c7e))))) (q (q (q (q (w 0x236c44188ad0ea2 0x26bc13041ed8042 0xce430286410966 0x2fd2130c02111b6) (w 0xe7644c866313c2 0x164c456853319f5 0x15d41288e5f040e 0x1b1425a8c1d1862)) (q (w 0x8446d88ad0b26 0x1d461e98e148747 0x12cc4d786631635 0xe8c46a86c5091a) (w 0x236c0f682610d72 0x7b640d88990042 0x18a130c26703bd 0x19c0b1406380ca))) (q (q (w 0xd34375869902ca 0x125475a40678626 0x1a0c03187bd00ce 0x31c06580430cd6) (w 0x1b6c59e818b05fa 0x192c1a686e91236 0x20dc45586470b06 0x18e12a81210626)) (q (w 0x95401d86651945 0x1ff444c886b00c6 0x18e441881b03da 0x16b42468bc911a9) (w 0x321c4a184df07a2 0xb044f085fd0c46 0x1ba4397834b069a 0x191c2c1864b030e)))) (q (q (q (w 0x1aea033c899115a 0x48418983a392ee 0xec2c988830ffa 0x1cea341c8990cca) (w 0x1a0c40d46c592ee 0x1ff4189812100ce 0x8446d881b1132 0x144412846839106)) (q (w 0x188c1cf8539132f 0xe7450782e91c92 0x8446d88ad15da 0x226444187fd0626) (w 0x181446d439d91aa 0x484033839d0042 0x206c44c87fd0626 0x1a0c441802111b6))) (q (q (w 0x17a2031c1ed00c6 0x1b8c46c406788f2 0x81432085ed0bfa 0x24b449188cd0966) (w 0xd3c37486ed1236 0x95416288db0cca 0xe7619c8b9483db 0x2a420f6c1ed10d5)) (q (w 0x32c432482fd0b3e 0xd1c374891b0db6 0x7b43fe83130242 0x21ac162881b04aa) (w 0x2334585892283db 0x1814320848d0966 0xec33286b91106 0x2264729802111b6))))))) (q (q (q (q (q (q (w 0x1a0e0f88b248c93 0x1ae65f682f116f9 0x192603186491035 0x235410d81f11401) (w 0x39b433182fd055e 0x246c36e86770dd2 0x26be16286a10d46 0x26bc65886831391)) (q (w 0x19243fe83130242 0x18c3ef8e5303da 0x2264010886b1106 0xd403d40639036) (w 0x1ae45c88e6c83db 0x21ac3ef82c51ca6 0x1a0e24a8c2e8c93 0x16142c38ea111a5))) (q (q (w 0x234c2a585dc8d73 0xce43208c150bda 0x4bc4668ba311aa 0x29644a482fb05f2) (w 0x19941a686e90db6 0x235c13988990076 0x152e40d825510d6 0x236a4d7c41f0bf5)) (q (w 0x1ad24e4c30f0c82 0x263c71c8503041a 0x233c46c89e10c2e 0x21ac46b8273106e) (w 0x17b430588990622 0x24ec49689c9041b 0x199446d86e90dda 0x2a1c4f046b59132)))) (q (q (q (w 0x95446d86b5069e 0x1ad644c8665061e 0x31c06580430ccd 0x4bc491898716ee) (w 0x28063058e749393 0xd3c161866f1392 0x39dc4f586f311b2 0x199435a8d1b0d76)) (q (w 0x20dc46788ab0076 0x21ac46b827311b6 0xc44187825502ba 0x236c2a5881b1132) (w 0xce450089e08a97 0x86c12681f101e6 0x1b6c0c382f9025e 0x235c13988db1276))) (q (q (w 0x61e2c1815d10d6 0x330a35ac58911a1 0xd2c4f089c98c16 0x236c44181870dd2) (w 0x61e32388990042 0x3cc16080b30545 0x160c441825103e2 0x1bb449d892d041a)) (q (w 0x235c01088db0dd2 0xc3c323888310d6 0x14cc1f085ce841b 0x16241c288d11403) (w 0x15ec2ba88d30c1e 0x19fa507c583115a 0x185c3a187830716 0x27841a785ab197e))))) (q (q (q (q (w 0x226441b88cf11b2 0x182c2c385850c8e 0x8446d8a0f11aa 0x220c43588d704e6) (w 0x83432086430bda 0x61c187802111b6 0x17cc30589e0841b 0x235c139881b1132)) (q (w 0x182c46c45ab90d6 0x330c2d585f38cbe 0x8446d88990076 0x31d45bb45ab9106) (w 0x1674468467f825e 0x3a5a3a1c4e90ca2 0x1d0c46985990cfe 0x283e64386248e87))) (q (q (w 0x1d0c327867f1d75 0x1dcc2ee85df07da 0x9cc32085ed0f4e 0x17cc187886b11ae) (w 0x226401088db0c82 0x8342d5830f1106 0x84441803b0a96 0x2352106c0631036)) (q (w 0x321c4a1857b0b5a 0x17ce456863d0c46 0x236c305802111b6 0xd3416089e10042) (w 0x1ba44d386470696 0x9cc17d86e10db6 0xc4c090886b11ae 0x19fe44188990ffa)))) (q (q (q (w 0x1b743a1c03b0f4d 0x206c0908aeb85f6 0xc4c43588d704e6 0x19fc3328aed9132) (w 0x206c44c820d0ffa 0x152a106c88300c6 0xbec09087fd073a 0x9541a686e90db6)) (q (w 0x191c40d889911b6 0x1b6c719898e8a97 0x27841a586e91276 0x2264435888311b2) (w 0x2c962c1864704e2 0x61c59285fd1985 0x17ca0c3c02111b6 0xd3416089e10bfa))) (q (q (w 0x1b6c4d386e90696 0x19fc09082fb0dc2 0x191c2a581870ffa 0x226401088db1106) (w 0x61e10682711036 0x81646d82051729 0x8122a5c12105f5 0x8160c385ab0042)) (q (w 0x22644f08a6b16e9 0x17f45c645ab8242 0x8143fe8aed0b56 0x61c138881b11b6) (w 0x19944418021041a 0xa5c32041879132 0x8340c3830f040b 0x235a0c3c02111b6)))))) (q (q (q (q (q (w 0x220c138827300c6 0x191c697420d90d6 0x95455283468b57 0x1f7c162881b1ca6) (w 0x2a9c324434790d6 0x16ac3ef886b1ca6 0x23542c98a0a8b57 0x394c1a385ab0cc6)) (q (w 0x18a1a3c86b1036 0xd1c18788db040a 0x8410681871132 0x122408240639106) (w 0x27ac49188cd0c96 0x17b42ef83ed0daa 0x394c71c86d10ee6 0x2332082c88310d6))) (q (q (w 0x81640d89231a62 0x414102866516f9 0x19042f685df07da 0x1b5436889eb0ee6) (w 0xc3c03188d71c72 0x1f7c72982c5068e 0x236c4358883030e 0x83440d88990042)) (q (w 0x4bc3328bac80c7 0x206c01d84b3119a 0x4845344105891a 0x816332834c830f) (w 0x31c065803d0ccd 0x19bc0908b3d0316 0x1a6c4f58165047a 0xd2c16182fb0dc2)))) (q (q (q (w 0x20dc46788ab069a 0x484246889910d6 0x4143fe81870cca 0xf601d881b1132) (w 0x11417f89b515f5 0x31c06586670086 0x41609781890316 0x22ac161866f1616)) (q (w 0x19944358837119e 0xfa40f641879132 0x9743de88d503aa 0x22ac082866f04b6) (w 0x2c2c12a8837119e 0x19946218187069e 0x1ff42598c1d119a 0x22b401e83110626))) (q (q (w 0x123440d889910d6 0x1994585403d8076 0x123425988cd1246 0x4843d48e6a820b) (w 0x394c08287fd0626 0x18c01d803d0fbe 0x236c4358883041a 0x6dc40d88990042)) (q (w 0x307a01ec8991036 0x135c031c4971302 0x72403141058392 0x61e2f68a9880c7) (w 0x190201ecba70079 0x16244a441ed8bfa 0x8f61e883c4841b 0xb3457f86cf1c71))))) (q (q (q (q (w 0xe743ef8e5311ae 0x235446c886b0bf2 0x69c13187bd04ca 0x2d1c46643478076) (w 0x17e425987df1ca6 0x396c1e1818087d3 0x73414e829b0c8a 0x387214dc33516da)) (q (w 0x17b414e835b155e 0xa6c3fe81bf0c82 0xec19a88d90cb6 0x25341ac429b8f7a) (w 0xf401088db066a 0x39ac6aa88cc8913 0x137c39d89691246 0x123443587df1ca6))) (q (q (w 0x16ae46c865d0076 0x17ce6188d6f0b99 0xc5c0c8c52b0321 0x2ab42ee85bd00be) (w 0x19f452c86790316 0x1cd406380cb12d2 0x1384369873b0e5e 0x48426788cd092a)) (q (w 0xf6c40d83470ffa 0x1ef412a84bf0536 0x99446a865b04c6 0x190c2b285ed11b2) (w 0x9cc14e835b0346 0xcd4320860511ae 0xcd446d429b90d6 0x281c14d8488862f)))) (q (q (q (w 0x220c01088db007a 0xd1e26b881a8537 0xddc02a80a902c1 0x2bec72a85851442) (w 0x133c33388cd0d0e 0x62c06380cb00be 0x1a7438e8121167a 0x1cec39787fd12d2)) (q (w 0x16ac27080ff0bf2 0x21ac41b88ab034e 0x236432d848d097e 0x1ef413288d507b6) (w 0xd62054c34704c6 0x16ac19a816185ca 0x281c14d80a9190a 0x220c01088db007a))) (q (q (w 0x2a1a054ca07068e 0x8418b41a7866a 0x69c054429b807a 0x69e01e802111b6) (w 0x161c4698ba911a1 0xc5e72388d50b0a 0x77431f85810c45 0xd6c39d896907d2)) (q (w 0xcd430582e709c2 0x22b413187bd07b6 0x2354330803b091a 0xdde40d8c851c8e) (w 0x220c1bb829b16ad 0x236c0d3803d0152 0x1474310429b8042 0x135c18b43778b76)))))))) (q (q (q (q (q (q (q (w 0xddc0d18cae862f 0xf6c30582e706b6 0x198412a82630f7a 0xcd45ab8e4711aa) (w 0xd6a18bc3170076 0xc5c14d437785ce 0xf405481a7091a 0x3a1a010c02111b6)) (q (w 0xf443ce403d8bc6 0x17b431a89430aca 0x234432c88d51d82 0x163c35f85ce8153) (w 0x69e46888d51432 0x28646be858f0979 0xa6e46888ad11aa 0x31ec6d5813716b5))) (q (q (w 0x71c3fe87df0f7a 0xc5e26b81c1038a 0x142c28683910a5d 0x29441e0838487d3) (w 0x49c75c44898b9a 0x14be0638d5c8a57 0x1782010c02110a1 0x1dfc1c585dd135e)) (q (w 0x160633786750dea 0x17322d5c6030c81 0x19262ba86038b1a 0x1222325ce531035) (w 0x4bc53f4489885e 0x220c75d86638926 0x9c475e82fa8cff 0x1ba436d86eb0cfe)))) (q (q (q (w 0xd2c37986bb1702 0xec3328315036e 0x86c514467f9106 0x1ff40e08cc08d3b) (w 0x124c5fe87df00c6 0xc54332803b119a 0x2ec235fcd931106 0x2362367c7df0346)) (q (w 0x135c33f881b0d7e 0x236c428867f1036 0x1afe0db80968cff 0xec5fe86cf14b5) (w 0x1b3e0108883062a 0x23643ef81c5012d 0x1b3c0318eae8eff 0x235c35f881b09ae))) (q (q (w 0x37743bf8883062a 0x236c18a867f11ae 0x198a33fc8d91106 0x9541a686eb0506) (w 0xec6c1821b049e 0x6dc44183150cca 0x193c40d88cd0042 0x236c4288a07099e)) (q (w 0x5340d184068d7f 0x102c26b81a1033e 0xc54332803b115a 0x37c15d82711106) (w 0x1afc5f188510042 0x1f7c16088db0042 0x53646c867f05a6 0x34e43cd825512ed))))) (q (q (q (q (w 0x1994249812f18ce 0x254a0d0c1b7062a 0x8fc33a8e831d22 0x31843c187930c6a) (w 0xc543328e311292 0x2e040d08eba880f 0x160c46c88d71106 0x22ac0db840710a2)) (q (w 0x220c01d8837119e 0x1ef20d0c8d711b2 0x67c3fe81cf1692 0xc5401d810509ae) (w 0x206c01080df1106 0x1f7c0a68ddd0342 0x236433f82d305a2 0x272c331410591b6))) (q (q (w 0xf9c30e414d825e 0xf9e26b8b8e8343 0xbf417c808d1319 0x167c58e86be880f) (w 0x224510461d90a2 0xbec1dc804b00c2 0x261c4918afb0c72 0x124c09789ab1b06)) (q (w 0x1c744f485e3119a 0x1ba4375891b0db6 0x954133834d0f7a 0x236c18a8665106e) (w 0x23321dcc53f1106 0x375c31c46358bc6 0x360c4bb821b0f36 0x178c4668493025e)))) (q (q (q (w 0x236c1dc83150cca 0x2a21dcc8511106 0x1bc44f489a7041a 0xd3416e86e90dd6) (w 0xc54332803b04aa 0x84082888311b6 0x8340d340a98b42 0xec37486f1134e)) (q (w 0x1a043a641a78cca 0x256c28583e90722 0x36046db84e90b12 0xa6c2c487a30e8a) (w 0xd2c64882c1041e 0xee446980a9034e 0x199401d88cf1156 0x184444188db062a))) (q (q (w 0x214430e88d7020a 0x2e9c40d40a98b42 0x2a642880a9034f 0x83601082dd0209) (w 0xa6e46680b71245 0x161c46885e31a86 0x25241dcc0211106 0xd34374850b9236)) (q (w 0x236c18a86650076 0xf431c46639106 0x4bc31a403d8b4e 0xc54332803b0746) (w 0x1e4c01e825510a2 0xec10686630a16 0x220c46d83150cca 0xf605488d510a2)))))) (q (q (q (q (q (w 0x26aa285c2dd0041 0x371446688831b62 0x161c3ca466391b6 0x7f42f688d10c6e) (w 0x198c12a82510afe 0x37144668493041a 0x199401d803d1036 0x41444188db062a)) (q (w 0x2a446a88510042 0xec4a48e80807b 0x234c2c288830cca 0x2a446a88db007a) (w 0x23442748ec8820b 0x94412781fd0436 0xf4469810504aa 0x8442880a911aa))) (q (q (w 0x187446b88db0076 0x206a01ecaf31132 0xf4054c1b7062e 0xb6c3ef403d9132) (w 0x220c2f180318062 0x41632888d90042 0x220c32884cf0061 0xc640d88d90042)) (q (w 0x1b6c491897d05f5 0x4bc1a686e91236 0x15d41878b96841b 0x36ec6658d6a862f) (w 0x181403388cc8c3b 0x220c18b820d0506 0x19e60a8021171e 0x84441820d0c69)))) (q (q (q (w 0x914546420d8cca 0xa5c71582b909e2 0x19c106830f0c7e 0x2e3c2ba861d04aa) (w 0x19e0108665115a 0x23440fe8ddf0571 0xc403388d30b12 0x18fa018c81b0042)) (q (w 0x2cda033c29d0532 0x1ba446c87df08d6 0xec33289490f06 0xc401082db041b) (w 0x11ae2468b1a862f 0x1876332803b182a 0xa0c61b8e2b0dcd 0x12cc14d82ba8c6b))) (q (q (w 0x220c31f8643052e 0x18406a429b8042 0x17845f6818b0116 0x13a42a882ef05e6) (w 0x15942e1899b11a2 0x1aec4b48021054a 0x220c3d387730ea6 0x1782045c2670f7a)) (q (w 0x22c14d40d589d2 0xc4416881ef0d1a 0x24841a787fd061e 0x20dc46782551946) (w 0x1aec4b489490dd2 0x1594754408b9106 0x13a43d387531486 0x3fc0458c4511a2))))) (q (q (q (q (w 0x18d446b84f3041a 0xec18b861d11a6 0x206c46c80210cca 0x22645d388d50062) (w 0x30643fe4031807a 0x305429b848d183a 0x220c45682551926 0x2dc59d408b8042)) (q (w 0x1ff414081210576 0x35bc0fd8339134a 0x332c61883d11ad6 0x2e3c2ba808b0c92) (w 0x843328883115a 0xc3c490420d8a16 0x170c2c4860b0c7e 0x199412a8c931432))) (q (q (w 0xa6e469802111aa 0x147446b84e91d4d 0x16243738c93174a 0x234c0108c4511a2) (w 0x1994106829b8536 0x332c6e9420d91aa 0x8401d88ad0116 0x142c106881b0536)) (q (w 0x199401d88d50062 0x2982018c03d1132 0x4141a3408b8cca 0x9545ec41058ca2) (w 0x83616086650076 0x8214dc0d91349 0x252404542ef988a 0x236433288d10a3e)))) (q (q (q (w 0x834177408b8b0a 0x41446985850116 0xc401d88990582 0x1a7417f410590a2) (w 0xee409786a10dba 0x38ac40d88cd04e2 0x161c46884d70bc6 0x15ca106c0211106)) (q (w 0xd3c6bb83d305a2 0x1ba43b389890622 0x233c33289491242 0xbbe29f8883106e) (w 0xbce4a487831515 0x3a944a943178cca 0xc5c19f83a3025e 0x23641a3866504aa))) (q (q (w 0x220c46882ef11a2 0x206a177c8d910a2 0x372446684d71246 0x252435d898912d2) (w 0x350c05b86650076 0x220c328820d05de 0x236401088510076 0x11ac1ce420d8c52)) (q (w 0x1ff41eb824111ae 0x95465189211312 0x1d9c41b88cf1156 0x19942c289490f06) (w 0x18fc2f689448483 0x24846bb830f0aca 0xbbe33289490ece 0x7dc2748c75080d))))))) (q (q (q (q (q (q (w 0x96419f86a90d6e 0x21441528837119e 0x1aec33e82d10042 0xec2c287a30e8a) (w 0x90417786651106 0x2344045851f05a2 0x161444188d90076 0x2c5c31a84f28117)) (q (w 0x834469808b0042 0xc401e8899020a 0x182c6b9408b90a2 0x35b2082c50b0b42) (w 0x19042bc8e1f183a 0x182c14985350c7e 0x142c0828e2b1926 0x20b2082c021115a))) (q (q (w 0x16840fbcc930c16 0x16842ae420d8042 0x142c10681fd1bb2 0x2144018808b020a) (w 0x1552018c03d0042 0xf627487a70ea6 0x2bcc44c80a90061 0xa4c14c82b88063)) (q (w 0x2a616d8da68117 0x23d2082c4bd0b95 0x226a106c985148a 0x1fd2120c8a90f22) (w 0x2eec13e42ef858e 0x244424988e6862f 0xd2c3178618868f 0x366c0bf43a38f06)))) (q (q (q (w 0xee61fa85de82ff 0x4d2203c22518ad 0x110a09ac66d0d2e 0x21a235c36306ce) (w 0x12f612a81f104a2 0x7a60f4808d062d 0xd3a18bc4cf0f7d 0x1e7c71a425b84b6)) (q (w 0x1e22285ca25104a 0xc922aec0cf16b2 0x124c31b43258dca 0x172e05083c88ae7) (w 0x23a230ec9d71091 0x16144714635899e 0x198e0918b0c8c6f 0x10bc336c39f08c1))) (q (q (w 0x1f5233fc6230c42 0x1f62346ca7d18a6 0x1f3a34bca7d159a 0x1a7621c8e53018a) (w 0x2c2a35bc60b1999 0x240a35fcbbf092a 0x157a367c9090aea 0x198a115c64f0456)) (q (w 0x11b421f4663892a 0x25d458d8bed0e32 0x1f2c24987be8dcb 0x1e566c3882a8eff) (w 0x1bfa3cdc32d184d 0x1aba3cfc4a1093a 0x4bc5f647a984fe 0x13ec27b8614905b))))) (q (q (q (q (w 0x25de298862492b7 0x261646680cf10d9 0x11d24c4c36d0a25 0x1e9c33d8a110762) (w 0x80401547a78922 0x3a62100c03301c6 0x240aa49ab8282 0x240ad49af800e)) (q (w 0x1e4443d49cb800e 0x286609788629417 0x5f2510c0b30225 0x305252dc0b30672) (w 0xa0c6f74a69891a 0x2cc08b4a6b85b6 0x133c26b881c94fb 0x2a3606e89a49517))) (q (q (w 0x2a9640884d110d9 0x18fc32085571b8d 0x2abe06c873e954f 0x23f24fcc2e913f1) (w 0xb1c30d4acd8926 0xc22579c66515db 0x443ae4afb850e 0xbbc4044b0d801e)) (q (w 0x116c05a811685df 0x2cd62bb879c964b 0x2d1e13983f50bc1 0x2d2633281c11945) (w 0x237441c88af0d65 0x23b445e86b296af 0x124c47046b3907e 0x4cc3384b59920a)))) (q (q (q (w 0x6ac3fc46718262 0x2dd624a87f896b7 0xfd41dd818508e5 0x4b41d48476830b) (w 0x2e460a089c09703 0x241447f8e471205 0x6ac0da87ac9747 0x2eb619a8d2c974b)) (q (w 0x2ec6149829f0bcd 0x2eee33086571215 0x2f725e8c32717b9 0x34ac3d74bd9866a) (w 0x3640094ba5974a 0x2b1a5f1c2bb14da 0x6ac35f4c198f26 0x307e3028d2c8d7f))) (q (q (w 0x309e18489fd02a9 0x1f62614c67f0c81 0x1f3a61bc1b70362 0x1b92621c1b7038a) (w 0x6ac3e646e58182 0x6ec3f84c538362 0x262a62bcc530f9e 0x70c3de4c5f85ba)) (q (w 0x70c3d64c758fbe 0x220a63bce590f9a 0x3abc46d4c8589a6 0x1f3a651cac9099a) (w 0x1eaa657c1b50386 0x1eae65787af0362 0x1182657c4d31131 0xcdc6714cc18c1a)))))) (q (q (q (q (q (w 0x333621084649987 0x338e1dd89d31245 0x33ee449812f11d1 0x2e1a233c38308cd) (w 0x298268fccbd0736 0xf5c6664a619292 0x2c6c4a2878307a6 0x333628f89491cba)) (q (w 0x35da589c0d91625 0x1f2c3e187c50ace 0x23fc6fb84e48f97 0xf6c5684d2b920e) (w 0x2cf449187fe9a5f 0x34e62b387a09a63 0x111e62584471755 0x11825d5c7c115a1))) (q (q (w 0x12fc0434c4b8a6a 0x3860708d529aab 0x1a726a9c0df1c7d 0x16744cd469d854a) (w 0x249e2cb89269337 0x1a0a69bc5971a6d 0x72424b46838982 0x35763278e1a892f)) (q (w 0x2f3a264c4c91701 0x13446ad4b818396 0x356e16e8d9089a3 0x15b26b5c09b1bd9) (w 0x1674622456d8caa 0x35b632d8d76988b 0x1d625cec4c11739 0x132c393475989f2)))) (q (q (q (w 0x13e627c87568e4f 0x1afa265c4cb16d1 0x2adc66b46bf8982 0x250632e89408eaf) (w 0x1b4a0b1c66502c5 0x198448c44c5898a 0x24663328bf48da7 0x198a12bc1ab04ad)) (q (w 0x195c5bd46638982 0x1c5e2608716956f 0x1f2a0c2c4c70309 0x162401e47cb948a) (w 0x2c2e32b8b0a807b 0x532232c95b08c9 0x7444d1414d8982 0x268e2c38d6c8983))) (q (q (w 0x32722b9c6570ae5 0x28c5fd4b698732 0x131e2638adc96f7 0x2ee256ec65f1ced) (w 0x6ac3314bb98caa 0x2ade0e08ab68cc7 0x28aa5fac58f1911 0x12fc5854bfb899e)) (q (w 0x53632b814c897f 0x2c2e4848d2b11ed 0xd8c460893d1155 0x24246fb86189913) (w 0x1efc24a87ac993b 0x334e0928cd28f5b 0x2ad260bca81182d 0x279455ac641151e))))) (q (q (q (q (w 0x1ed40e187d699af 0x28443b985469a57 0x35b60608b3c8a8f 0x2eca6bbc36b0bc9) (w 0x6944024d8181de 0x11ac4554d83904a 0x364614480129b0f 0x35d613f8d75060d)) (q (w 0x7f46c9c59d0a35 0x1b2600286c89b37 0x353a6d8c09b01ed 0x35c44114d4f8b32) (w 0x24042c488f89ae3 0x24142c488fc9b77 0x1ad635a88d29b8b 0x376229dc53b1485))) (q (q (w 0x34626e3c1fd0b3a 0x9945744dc985b2 0xbca6ebc0871ba7 0x164c29d42f38b0e) (w 0x222c2c488889bbf 0x20042c488029bdb 0x237c2c488e09003 0x360e6c187e89bdf)) (q (w 0xf2a3bfc3db0efd 0xc6c2a54e0f8b32 0x385619a8d9e8a97 0x386e44685871111) (w 0xf8a70eca07010d 0x390c40e43e38236 0x6d457f4e1f9cc2 0x4404c8da09c67)))) (q (q (q (w 0x1f2a71acd6701ee 0x23d23e5c51f152e 0x1f2e3e588fd1756 0x205247ac73d0025) (w 0x1eda54bcc371886 0x5d403b4bab8386 0x161c3ae4e3f80f6 0x73c4fa4e498ec6)) (q (w 0x124c61f8572839f 0x30fe24a871693eb 0x2e42728c1d51d35 0x20540d587f9027e) (w 0x36441844a37946e 0x39e073829a9723 0x205214dc0df155d 0x158c1064aaf96b6))) (q (q (w 0x166474a4b5b8b06 0x39660ea81789cab 0x1ccc379892d1849 0x16a44974c258e76) (w 0x24be61284e30b5a 0xbd25bacb751135 0x6dc3f842f5925e 0x2082497caaf0382)) (q (w 0x1cfa557c89f036e 0x28dc09f8c25836e 0x30944e04a37925e 0x399e12a86c4984b) (w 0x2282737c3110ce9 0x35273ac89f0b12 0x16243b640d587ea 0xb4412d4e778eba))))))))) (q (q (q (q (q (q (q (q (w 0x3a060f0817c84b7 0x31aa742c2d30c31 0x2e42635c9490dd2 0x17bc6204c3d987a) (w 0x28e0518b9e9d0f 0xbf25c6c2971719 0x1624411495592aa 0x78472d4b9f9042)) (q (w 0x27c05085ea9d23 0x24bc0a08a369d2b 0x339e2c98ce6946f 0x1b841a58be505f5) (w 0x26546a54be58de2 0x352e6f88e10932b 0x37c60fd859f19d5 0x111a74bc2250619))) (q (q (w 0x1a743254447801a 0x149a34ec2af0c97 0xc845634e998a3a 0x1ff446988d511b6) (w 0x51c0a587629d43 0x2bd61128af48297 0x242a34bc69710c9 0x2422751c65b0ca6)) (q (w 0x11ca752c6530caa 0x1c7c753c03b025e 0x6dc4504ea99246 0x3abe0db889a9d5b) (w 0x2072759c1c70f85 0x3ab44114eaf9d5e 0xdde19983769d6b 0x3ade40e81a90ffd)))) (q (q (q (w 0x1fe43ec81a51029 0x3af60d787cc9d73 0xec092831b12a1 0x35266a4889a92a3) (w 0x3afe45081c50fcd 0x247a761c2cd1a65 0x247e01d8e6d017e 0x12e61bf83810971)) (q (w 0x304258dc03b1635 0x1b740a64c118582 0x355e6ab8824829b 0x3af2751cea31221) (w 0x2df44324ebd8352 0x942762c03b0d2e 0x273c0c44ec784ce 0x163461849cf8076))) (q (q (w 0xdfc2b44c318aea 0x198433288a28ad3 0x3b2e32e88e69d93 0x3b360d18e790f55) (w 0x1fc2767c68d069d 0x3ae475e87cf0372 0x3a8e7528ea28373 0x82a2f3c3010bcd)) (q (w 0x4fc009420b880e 0x383465980511d4b 0x3af609f872c9d73 0x82a768c59d0f61) (w 0x3af2105c4071d4a 0x8940094ea58282 0x1cde39b834e9d7b 0x2042769c1b71051))))) (q (q (q (q (w 0xec21b4ed5836e 0x3b5e1728a08886f 0x1447064ed98656 0x2a146334cb39966) (w 0x9544e24a8585f6 0x1bcc36b834f055e 0x24fe01d893e938b 0xafc60480ed0025)) (q (w 0x62601d818898cf 0x10f20c6c03b0319 0xec271443d8076 0x137e01d84de89c7) (w 0x260a0c5c03b0315 0xec23a49838076 0x11ce01d847288eb 0x1382238c03b08e1))) (q (q (w 0xec26e44e18076 0x136e01d84da89bb 0x110a220c03b0881 0xec21f44438076) (w 0x11de01d8476887f 0x27fa524c03b1491 0xec57f49ff8076 0x2c6601d8b1895ff)) (q (w 0x2df259ec03b1679 0xec4a44b7d8076 0x253e01d894e9293 0x1e8a35dc03b0d75) (w 0xec4ba47a38076 0x193601d864c92eb 0x2dda5dec03b1779 0xec5f64b778076)))) (q (q (q (w 0x2fde01d8bf697db 0x2a0a5fac03b17e9 0xec5fe4a838076 0x21e01d808697fb) (w 0x31820fcc03b03f1 0xec4a94c618076 0x314601d8c5092a7 0x2592617c03b185d)) (q (w 0xec35e49658076 0x250601d89408d7b 0x58a6c5c03b1b15 0xec33d41638076) (w 0x251601d89448cf7 0x31b2658c03b1961 0xec3d04c6d8076 0x38c601d8e308f43))) (q (q (w 0x39aa369c03b0da5 0xec56e4e6b8076 0x397601d8e5c95bb 0x24825dcc03b1771) (w 0xec53f49218076 0xf601d803c94ff 0x12f255bc03b156d 0xec3d344bd8076)) (q (w 0x2ebe01d8bae8f4f 0x2d22235c03b08d5 0xec3724b498076 0x2dbe01d8b6e8dcb) (w 0xbca666c03b1999 0xec69c42f38076 0x34c601d8d309a73 0x21526b6c03b1ad9)))))) (q (q (q (q (q (w 0xec6eb48558076 0x298601d8a609baf 0x361a5a9c03b16a5 0xec2a34d878076) (w 0x387601d8e1c8a8f 0x27d2743c03b1d0d 0xec62049f58076 0xbd601d82f49883)) (q (w 0x20b24eac03b13a9 0xec719482d8076 0x31ae01d8c6a9c67 0xaea01dc03b1a15) (w 0x93a685c27f1562 0x391c4874edb8c9e 0x198432b89071dbb 0x3b8615d88769dbf))) (q (q (w 0x11026bbc36d1aed 0x192c4084ee38e32 0x2d5421f464b9ca6 0x254624c89509dcb) (w 0x11ca773c9d30885 0x398a774c6a11422 0x19d2731c1891246 0x18341c242cf859e)) (q (w 0x3bae60e81808c1b 0x363e16e8d8f1d81 0x3bb6003800d01ed 0x4341e183c10301) (w 0x138a1e0c461070a 0x1bda777c91b0e5e 0x1bda778c41d011e 0x2cba211c4230102)))) (q (q (q (w 0x72c0cd46f78b1e 0x133c4724b2f8276 0x40404081889de7 0x4dc3af40818172) (w 0x245403a419b8336 0x3bd60b8816d022a 0x3bde496851d15e5 0x19744ba89a709b5)) (q (w 0x37406b875e9df3 0x3bf60b880749df7 0x1aea77fc06d0301 0x27a43a14f0192d2) (w 0x15c09c817a9e07 0x3c1e2bc85609e0b 0x3c261c28399160d 0x209a785c3a10071))) (q (q (w 0x24541e34f0d89ae 0x241c76e890c9e1f 0x198432e8657114a 0x246c3978b3b1286) (w 0x3b7c4864edd8312 0x275c21f4edf8cba 0x3c4e1dd889a9e23 0x389a15fc27f057d)) (q (w 0x3d44e042898512 0xaec0fd8d909c4f 0x276430c4d91857a 0x110278ac3bb0bde) (w 0x17bc30c4f1793ce 0x3c6e1fa84369e33 0x3c767648ec11435 0x193c33b8e8d0561))))) (q (q (q (q (w 0x286c5988afc9d1b 0x2aac48a86229663 0x2bf450d829f0532 0x19945c48b31112e) (w 0x9cc090855c9663 0xea41ca8b149713 0x11cc08184dd074e 0x2844348872f08ea)) (q (w 0x1a84351891b004a 0x2fc58789cf0f2e 0x46c0978ae0874f 0x2284419889d074e) (w 0x2bf45988ec90aea 0x2e2445243a78cca 0x1fe418485e910fa 0x226c259847b08f2))) (q (q (w 0x19042468665074e 0xb0461b8caf15fa 0x219417487d90522 0xa643328a1b05ba) (w 0x135c40a43a79ce2 0x20521d3c665074e 0x1c9426b89691ada 0x11ee0dd83f50d06)) (q (w 0x11ec341c4cf1135 0xce443e88a50ff2 0xe143208c9719ba 0x1b9c44c87d90cfe) (w 0x3c742288c870a6e 0x39c41d386230c42 0x15d444b857b1436 0x199457e8b311d92)))) (q (q (q (w 0x11ee38c893c874f 0x188a50dc3f508ed 0x20a2570c60b00ce 0x1c7c23b4afd8976) (w 0x16441d383ce8e3f 0x46c50243a79d92 0x2e2613380869663 0x30de298858f1311)) (q (w 0x3b9234bc68d0d2d 0x25ac0434caf84e6 0x22ec2c689609ce3 0x3b9629b85ce9d93) (w 0x11ca62ac94918a9 0xfd435e4f1d87ea 0x2d4445688b10bda 0x13a41e784d3099e))) (q (q (w 0x22ec73b8a171186 0x22dc57085750b82 0xe9c005800f0022 0x2d440334a178b22) (w 0x182654086090c46 0x1822570ce631109 0x34c45704609942e 0xf1c6548608942f)) (q (w 0x15d44b08d6e8c13 0x2b863ba87a292c3 0x182c5a8cab10c45 0x247e0d7891e9953) (w 0x7e2284c3870a11 0x30421f4e6387de 0xeb438582229e3f 0x8dc02583b3075b))))))) (q (q (q (q (q (q (w 0xbfc17d8ea708ee 0x1de43bb867d0e46 0x2c3a025c12f0bc2 0x139c28a4237835e) (w 0x24ac11b43b383e2 0x6bc37989690696 0x110e38c84428e17 0x1e3a0f1c1e30e85)) (q (w 0x35d41ac4779853e 0xca42a0478f864e 0x25ac1438e029257 0x2fbe5f786ba9aeb) (w 0x236c46c809711ad 0x128c6c64e03861e 0x3c8e25188da9e43 0x14940f9802f0431))) (q (q (w 0x15412184f90eb2 0x17d4791863902ca 0x380c27688d11e42 0x1bbc0de869913d2) (w 0xd243fe88db0dd6 0x46c187832d065e 0x14fc1138c5d060e 0x168432388ab106e)) (q (w 0x1ef4132889904aa 0x1382017c8d904ce 0x191c29381bd87a2 0x866019807a83e7) (w 0x90e4d289ab1d25 0x1bbe13384070432 0x36ac5c081cf1349 0x39f457441cf9aaa)))) (q (q (q (w 0x70444c47598346 0xcb46d04b818eb2 0x73c09d819701ba 0x7140db87df1036) (w 0xc444c8b810ffa 0x1d660d188ad0eb2 0x71c44c81bf19e1 0x1d663ac8c750f7a)) (q (w 0x137a5c0c5f90061 0xe9c3ac8c758926 0x27843c34cf18e5e 0x62422e86a311b2) (w 0x2cc08980b70782 0x22b42f68431053a 0xf061d3811b0eb2 0x1cec12a89e11251))) (q (q (w 0x12dc26f807d190e 0x1904246891502e2 0xcc3ac88ad0782 0xf0644c83a71356) (w 0xffc10485d70555 0xb04387866f069e 0x14297841f063e 0x18cc31c80b30226)) (q (w 0x27a405b80c7008a 0x62c0c484750de6 0x24ec38e873b0e62 0x33c463a8b451236) (w 0x233c1e088db0926 0x206c3ac88ab106e 0x540a288cd0236 0xcc4358063065a))))) (q (q (q (q (w 0x22641d38b811356 0x2cc08a40058aca 0x46c3ac8189016e 0x2cc14e8118818f) (w 0xf44270848d0c82 0xcc3ac82550432 0xb046d34209874e 0x31d446d8209069e)) (q (w 0x31c48d86e90e5e 0x233440d8759000a 0xcc031832d028a 0x22641d38b811356) (w 0x31e48e8188800b 0x1bc446d89a718e9 0xb0414e834f0c7e 0x82644c83a70eb2))) (q (q (w 0x1d446d81710c85 0x2cec48d83d119e2 0x206c3ac80b70312 0xcb40a288cd0236) (w 0x2e044d5803300c6 0x28841e0c005074e 0xcb40a288cd0412 0x145c089ab0066)) (q (w 0x84c30d88d88413 0xc7c02c866f190e 0x1141a580730a5e 0x6245a186f3125a) (w 0x1c7439d87330316 0x236c6788c751236 0x44c160829d0c7e 0x22ac41b88cf0782)))) (q (q (q (w 0x233408d881b0eb2 0x26ac019886b028a 0x2cc12a83a7115a 0xcb444c80050412) (w 0x236a1e0cb8100c6 0x13140b884930c86 0x86405b83d100e6 0x95405983c1022a)) (q (w 0x1d641d380050412 0x514466811b1036 0x26ac0198063065a 0x65a002c5f91702) (w 0x73c2038497151a 0x2c6a031c1d50276 0xcb43ac817d091a 0x2fb20b8c0b30042))) (q (q (w 0x23542c281710236 0xa44b5826711a6 0x18c40d87591ad2 0xcb40ea8e79074e) (w 0x3682031c0b70042 0xcb445680631356 0x377449f40638042 0xf2446d85e90926)) (q (w 0x3bd432088d9119a 0xa7414882e9028a 0x45408982c114ca 0x18c12180090066) (w 0x1d6445684070166 0xcb40ea8e79074e 0x1bbc46a40638042 0x5c40be8585122a)))))) (q (q (q (q (q (w 0x234c5328da70166 0x39e41d388ad19d2 0xcc010832d03aa 0x160ea8063000a) (w 0x14031c4070485 0x164288021065a 0x236a0b8c2991659 0x65e2b285671afe)) (q (w 0x19320e7c2e715a5 0x19542a882098eaa 0xc1c696821b11b6 0x139c14386010b42) (w 0x13b446981970d72 0x9321e0c0211a42 0x21c3aa82551836 0x143c288864d1242))) (q (q (w 0xc9c0b883a71132 0x234c0cb83c1061e 0x348427386b909da 0x2d9a0cbc7590042) (w 0xf062b386551292 0x1d6449a8c751199 0x161432d89490e5e 0x236c0cb88d911a6)) (q (w 0x841958c1e87ff 0x307a24bc5a107fe 0x234c2c28919061e 0x278444c85a107fe) (w 0x65e40d8197092e 0x65e0cb871110a1 0x2f14050847f0825 0xa1c5d883090bd6)))) (q (q (q (w 0x65c2768ba907ff 0xffc01041978042 0xe9c490889888ff 0xa1c183830f064e) (w 0x95401082270eb2 0x11fc37388d10b0e 0x1b9c113824f032e 0x193c0cb802108fe)) (q (w 0x11fe1ed84e0832f 0x125e11385990e6d 0x214446b8197140d 0x21441138ca88a1f) (w 0x16144a446b98042 0x1ae2387c8d30ddf 0x27844568f07190e 0x226443582c50fbe))) (q (q (w 0xe9c2e9870f044e 0x9ba35cc8510042 0xc8412787fd000a 0x27cc4f485650c72) (w 0x16843ac8c750e62 0x21ac16287df074e 0x166401082271132 0x24d4466849310a2)) (q (w 0x236c4a4858711a2 0x1ae61d3870f0d72 0x143fe849505ed 0x138c2cf87bd07a2) (w 0x21443ac84df15fe 0x1c462678cb885ef 0x1f7c35c872f05ed 0x22641d3886b058a))))) (q (q (q (q (w 0x89c52f42f78a1e 0x1ae649d870f0556 0xd3c11d825d0649 0xcc435c86e90696) (w 0x1d6441b88cf02ba 0x1bf23c3c62905da 0x138423983d707e6 0x1d0c50884950f4e)) (q (w 0x167c6b188d087e7 0x62c2978045007a 0x5440a789a51036 0x46c3ac88ab106e) (w 0x14bc1f988cc8a5f 0xc1c08d80510436 0xaac15782710612 0x1e8c4ba867713d6))) (q (q (w 0x234c0f7866f0b0a 0xc3c11d825504ba 0x1cbc1a5834f092e 0x22ac41b88cf0dd2) (w 0xbdc3c387fd0eb2 0x21441d388990a1e 0x1ae21f9c02110d6 0x214443583f3065e)) (q (w 0xfce17b83a70042 0x11ca297c1ff1595 0x1ff424c8d8d0bae 0x178c466852f1356) (w 0x9c44688c5d0236 0x1c744a482ab0b0e 0x89c24b86e91276 0x135c59746b98eb2)))) (q (q (q (w 0xabc00280b70c96 0x97c36b87fd0f7a 0x1ba462a86bb1652 0x1ae4469870f0b0a) (w 0x143c17b83f311b6 0x21ac3ac83a71132 0x192a17bc02110a2 0xfce01085f90e26)) (q (w 0x236c466832b1655 0x1ef2287c4a3092a 0x1d64287847f170a 0x76c73c450f89ae) (w 0x1d646878eb10f7a 0x21642dc46b98b0a 0x1ef43c3c3db08fe 0xb946bd825504c6))) (q (q (w 0x143c32586b911b6 0x9c405b83f30ffa 0x1d6401082ab055e 0x19dc17b885110d6) (w 0x269c32686790f46 0x1e4c469858512ea 0x2bfc3de450f8e1e 0xb043ac8d7b04c6)) (q (w 0x98c6a88ad090b3 0x236c758835904aa 0x143c16088d310b2 0x1c3c33c89a70f26) (w 0x84428864d12ea 0x1984469858505ee 0x143c0cb8d968a1f 0x3814115419790a2)))))))) (q (q (q (q (q (q (w 0x34946cb852f134a 0x158c27882270b42 0x65c19382270b32 0xbdc01088510a1e) (w 0x216652a83c68457 0x26940a989199abe 0x93c131896b03fe 0x349418383fd02d2)) (q (w 0x1684113859919d2 0xa5c1158b8d19ea 0x16640cb8327060e 0x214417b850f044e) (w 0x25ac42841538042 0x65e0a981f10042 0x8ae0cb85a1183d 0x192c3c986b90ff9))) (q (q (w 0x19545f6894907e6 0x21443ac822b11b6 0x65c46985850042 0x46c01082871036) (w 0x2334388857c8457 0x11fc246849517ce 0x236c6a681db0f7a 0x192c2fc87fd0d72)) (q (w 0x1c3c5f6872f0f26 0x1d6440d822b0cc2 0x161401088510b42 0x2e9c08d819711a6) (w 0x182c696422b90a2 0x841158afa85ef 0x143e14b8d2c87e7 0x167428a8a6519bd)))) (q (q (q (w 0x159c2a884e911a2 0x1d9c3aa850f11b6 0x13cc330870f0c9a 0xc2c10d83f311ae) (w 0x21442d0822b0612 0x16140a981f10042 0x84193819711a6 0x236c2518ea0832f)) (q (w 0x14197822b8ffa 0xb1412f87df0f7a 0x84187834b069a 0x22642d0886b0eb2) (w 0xe9c3c986e90a7e 0x14fc17b43f3832e 0x278417a450f8b42 0x22641d3875911b2))) (q (q (w 0xf5c27146b9832e 0xfcc28786b89253 0x97e12f8d2e87e7 0x9645b1892915f1) (w 0x143ef8d8b04ba 0x236c115825f0f7a 0x22ac41b88cf07e6 0xe9c2d0886b0eb2)) (q (w 0x161429f81971132 0x1c3c3c987670e5e 0x160cb83a70a7e 0x7c4002896b11a5) (w 0x16010885102a6 0x54e12885c30a29 0x12540f941978b26 0x65c1228de90eb2))))) (q (q (q (q (w 0x90c0a887fd119a 0x341428e3b1a4a 0xc1a0cbc32f0012 0x263c4d28271044a) (w 0x65c0a981f103fe 0x164c3ac8add065e 0x183c60b861682a7 0x22b4197863f0bda)) (q (w 0x54c376892d0b26 0x1ba449d86f1134e 0x54e3ac82c7069e 0x65e1978b390c7d) (w 0x84002815311a9 0x1ad456e415390d6 0x392a115c75903e7 0x54c1154243844e))) (q (q (w 0x1446a824310d6 0x32c40d341538042 0x1ff426f873b12d2 0x46c560848d02d2) (w 0xd643ef8a65053a 0x69e76c832b06ba 0x1d640a9889904ca 0x8400288d510d6)) (q (w 0x21ac3ac81a682a7 0x954010800511aa 0x35ba0d3c65d02a6 0x14cc1e385c1065e) (w 0x23542c988ad0a26 0x17ca12cc021000a 0xc3c10d85510aca 0x1ba43aa834b0e6e)))) (q (q (q (w 0x1ad427489490c9a 0x22644f0825911a2 0x19740a98255034e 0x235c3ac88ad0c22) (w 0x235412188d30b26 0x35fa0a9c021000a 0x69e10d85510aca 0x9663ef8c870c4d)) (q (w 0x842c981a7049d 0x391c1d3864d0eaa 0x9620d3c00511aa 0xb04162857b0b86) (w 0x9541a7860b1afe 0x13a44a486e9034e 0x22b401088d10d6a 0xe9c469886b0eb2))) (q (q (w 0x1446a8e471132 0x90c0a988d91906 0x23542c9802111ae 0x164c2894153800a) (w 0x1446a88d90a62 0x23542c98562834f 0x9660108227000a 0x1ff2031c32d00c5)) (q (w 0x278429780631e42 0x23543ac82651132 0x93c3088021000a 0x236c00288d50b26) (w 0x1469f88d484bb 0x24b455f861684bf 0x22644f0834f0dda 0x1d6412a8265048a)))))) (q (q (q (q (q (w 0x184400288d50b26 0x24c459443f38ca6 0x18443ac889913c2 0x192c4e7450f8ca6) (w 0xc9c50482c105ca 0x233440d81230a1e 0x9440f88935174e 0x21ac3ac80630ffa)) (q (w 0x164c6b1851d11b6 0x298c010800511aa 0x18e00288d50b26 0x18444f0894912bd) (w 0x9741f980628a1f 0x236c0d38ddd04b2 0x89c29d406382a6 0x69e13286110b26))) (q (q (w 0x69c12cc2651a7d 0x69e00288d50042 0x1ad4531851d0a1d 0x23542c98021044e) (w 0x93c46d8653000a 0x97600288d50b26 0x178c4f48d091199 0x89c2ad86eb0aca)) (q (w 0x97412a822b069e 0x194c0d3889913c2 0x8443587590c22 0x236c00288d50b26) (w 0x39120d3c06302a6 0x164c2ad8ab11672 0x1d3c15383e88457 0x1dd41618bcd0bba)))) (q (q (q (w 0x1e8c62a892112b2 0x234c35a84e90c9a 0x23443ac8837119e 0x974113822a84bb) (w 0x97646c88d504aa 0x13a4326851d15c5 0x89c46986b514c6 0xe9c44c825d04be)) (q (w 0x164c01088d710d6 0x54c46d800511aa 0x9760d3806311a2 0x994153c2e7109d) (w 0x69c46c825d07d3 0x69e00288d50042 0x1446a83e90041 0x17341e8867a84bb))) (q (q (w 0x1d542a885650c56 0x234c35a84e90c9a 0x8412f821b044e 0x1446a85930eb2) (w 0x236412e83a711a2 0x154212fc8db0bde 0x193449087550c5a 0x89c46986b509d2)) (q (w 0xfce46887590436 0x18b42a782210aa1 0x315449087550586 0x234c35a84e90c9a) (w 0x97c12a83f30456 0x236412e83a71132 0x18c46881a70bde 0x1d64467815311b6))))) (q (q (q (q (w 0x235401082ed10d6 0xba031c8d7000a 0x278456e834f0ee2 0x1d6412a82651132) (w 0x139c00288d510d6 0x194c12788d90042 0x236446b88db1bba 0x13c45588b391d82)) (q (w 0x89c00288d50b26 0xbe010806309e6 0x89c0178575032d 0x2354010806309e6) (w 0x1474499402f800a 0x18e2e685c904aa 0x3582017c02f10a1 0x38ec56085e9051e))) (q (q (w 0x2bec6b085e882a7 0x19040cbc28f050e 0x69e010802f0c0a 0x62c0c680cb0239) (w 0x8419781a68197 0x11f40508412834f 0xc9c01042218852 0x18e42a184748457)) (q (w 0x2334564881b0246 0x1ad4693893509ae 0x1bac38e894913d2 0x1ff446d853f0dd2) (w 0x93c37385e684bb 0xb044f082551d82 0xcb412e834b069a 0x195c01787590a7e)))) (q (q (q (w 0x1446a81a711b6 0x22640108087061e 0x1d6442a422b8456 0x97e0d388db0cae) (w 0x235412785c313e5 0x8ac4698227000a 0x23542c88021010e 0xffa115c29f000a)) (q (w 0x89c29d8d27132e 0xbc0438593049e 0x8400288d5034e 0x2a4c3738d2087e7) (w 0xfcc29880870b26 0x84017800511aa 0xc1c11386e687e7 0x143e1438d2108fb))) (w 0x84017853110a2 0x145600288d50456 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,117659958911062),(16,117660227911766),(23,133055269748822),(24,117660630597718),(29,4722780864068645896224),(30,4722884455657577725994),(37,284758249185828961997027688479),(41,1058442130035409035),(49,40047821170876827177019019806816796704),(51,16980476089),(64,86448526531346436739768339),(67,174),(69,12685074598),(75,37783396492972694723559456),(81,116010826260627),(83,69289822828894851084498636427669774362),(84,7969817686545802666120),(99,1445673074652561430),(101,8296213649545309759541139105619982),(106,111829881547431942942285874),(112,968361341193633816),(114,968380582781444234),(115,6752197464743073595478),(121,11437499272096421175334),(124,963870386419859607),(125,16174997705),(130,623997044324505297010971574448),(142,123615100178952994481725446),(143,999920078253678749),(154,1825580289944514897476308764278790),(161,999920078253432971),(164,986376289995923603),(165,8855279415932480438384),(166,126039482375444899532595231),(169,626471413319480407737203384498),(171,981886983952629915),(172,16040591424),(176,106115489988761),(177,3394561233270834855965),(184,16712007869),(191,586850076478031976435410927754),(194,856757874586225719177164103711),(195,1139543212648267893),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,1949915),(200,299615645535728275832352882694),(203,9003105604190109925563),(205,4908892817824046507785510779404402),(208,1085484072456175761),(211,139102583701590),(220,864778000343957537),(222,1585381976390205472),(231,136905507012801),(241,4722888963655721435186),(242,1751956332824813574),(244,34456821090471478885957638),(245,9187460452737296728210),(246,1139547611231649980),(247,1819509227992186914),(249,4746653364354558002923914729488416),(250,1090003058870067217),(251,9335174029561080250551),(252,12619041175976788246600),(256,1040432129505370247),(258,1441187618913386528),(260,24361566318),(261,73449401725068867697614982),(262,131957100691567),(268,7674638256168789745799),(272,121510397894811),(273,1342130966025822218),(277,1049456373606563926),(283,10551929459065653248025),(286,132506050748497),(288,9298140903428879548448),(289,9335137998015013806255),(292,8707921672960034070695),(299,562982392370028573),(300,132504104591530),(301,96718788480624495413166097),(302,6511277469235974450185993806594108),(303,1585384728793104413),(304,72844864978739064361697436),(310,8191178615430451536019),(316,1378133375436873746),(317,1378164161762451474),(318,1378164162030886930),(324,842273747041968275),(326,76171219038350534145310825),(327,1099011912359174291),(333,6752197464743073595422),(339,136902151200944),(351,102816619479190),(359,123616354697175889837572121),(363,247607352773361932021327478808),(368,1121530462130938039),(375,9150404801458388541468),(377,576527280341049400),(378,4722911480551326548000),(379,1139547611030438076),(386,6936818046012461760659),(395,122605210910736),(402,307039355139028683867243692060),(419,1135043460169924701),(424,8523265060698026549423),(441,21269980672137193240071243182786232352),(443,136902150979741),(444,14794739153262386675778),(453,194620672491619),(461,136355549880529),(462,139104530170013),(465,8357145077019869316715450512900128),(466,1085494518286459016),(467,1572993),(469,1486237360156401674),(470,3911052058432744284170),(473,1071984270165958695),(474,119309226336310),(476,13651113095329869389874),(477,1540294300586926102),(479,111829918476942290041921591),(480,4612208498113952702524),(482,132506051018927),(483,208),(484,981904030141407378),(495,1878064273109434418),(497,1139532766213546011),(499,16175161503),(500,1121528811319943343),(505,1049456373136752726),(509,4612095881731566338080),(510,106115490013344),(511,1094498969231999163),(512,12470512453668838203410),(514,106114683740217),(515,846779546028187787),(517,58639691477383589835980938),(520,1089990970954121427),(521,981902380739747986),(522,1089988771796639890),(523,1089990971155439762),(524,1089990970954113170),(529,16617236399593237087901235419493253126),(539,4722861929412298424346),(542,188022327492678),(543,188022327492630),(544,188022327394326),(545,1932092074401251350),(546,1121530463943221474),(547,8929224051203585302667),(550,14497276054),(551,122060220809239),(552,1121515618656944322),(553,977399330331181209),(554,136904701657289),(561,136354006220952),(562,62476312257366017395436917140472004674),(563,1117012018358452376),(565,188022327369750),(568,1558296054712647754),(569,1558296054712647706),(570,1558296054712582170),(571,1558295504352788506),(573,1932107468168159302),(574,8486524694388450672815),(575,12987084350772409008145),(577,999919524135018579),(578,132504104624303),(580,72846562277375322143342768),(581,14698561690),(587,792352656434416219274722344992),(598,995415927595483293),(604,138553297944777),(605,1139547611096924190),(606,15972311079),(607,1292655696991191072),(608,118210453299353),(609,1540278906819895321),(610,38689020788883260604366870),(611,4243192539750297124886),(612,12765628834200420605963),(613,3210048751038095417370),(616,120407261962379),(621,193522637176912),(622,193520221159456),(623,193522637176864),(624,1585337443753263136),(625,193522637078560),(626,13651113095330943262770),(629,1288059732078305294),(631,604188189458434358556730048668),(632,16242229475),(633,16242262243),(636,33853944816841030470271010),(644,108202919607636519910301769),(645,1094506661450473502),(647,9187573049873262928047),(650,1121524414682677334),(656,1657386792527913033),(657,20771479606423064932432514880444399650),(658,299613227610234533880162254882),(659,132506722107568),(661,117570471193471488694116358),(662,13282160193960348811304),(663,127005338452103),(669,76171477306280565729444016),(672,869298093920854161),(675,8458081755156015649691427482067026),(677,11585118260681968443421),(686,26296202859679909463449626),(688,133056746578090),(692,121510666248348),(693,114852675792886373519163437),(694,13577366650333441097805),(695,136905372827849),(696,13429734148749316948012),(697,1711436585662898236),(703,75264635363083714307678375),(704,503638508511097502809358322311511610294306),(709,1751961835148230758),(721,4612231017211802542172),(725,1139544311153205436),(741,981904030141407387),(744,9150670557826466250928),(753,1925339),(761,76473450493255290010960048),(763,8781699644807752048810),(764,12953297049),(765,1675407239156768852),(769,1085497268340654256),(772,1139547611097399488),(774,1121531011081502914),(782,1860034480363200543),(794,138553431392346),(795,1080983764786307162),(804,1139543212648169648),(805,963870386419859479),(806,28455207022),(817,576510782163099670),(819,14351864145614343323654),(820,13651153631026661179442),(821,14499438098204019736582),(822,1049458024551973016),(823,1747451633954258978),(824,122407096840672632358789126),(825,15089733908562725388294),(826,1842027226129039394),(827,3449143),(828,3481969),(829,576521231617622048),(830,3547451),(831,9187577548526832779416),(832,14942425704639981224002),(833,122608432136256),(834,19948530483311984024567814),(837,3186967),(838,1116992773347090489),(840,3449113),(841,3514649),(842,3547417),(843,1116998272919207993),(844,3416349),(845,3514653),(846,767587508603611648236347383846),(847,27808651550416138681237526),(850,16175030480),(851,869297544366366874),(852,1769969632091111458),(853,37782289530698984778358806),(854,1805998429110075426),(855,100617260572822),(856,1819515829558788198),(857,72539681625894416395108392),(858,1053968771004096598),(859,139104932790425),(861,28992077934),(862,4722888963655721566290),(863,4722776358268182978589),(864,8966135553199758000274),(865,3350827),(866,106696485023899856126042138),(867,3186995),(868,163425616602532670644250820614),(870,36272091640008663909163026),(871,9335169524304802873450),(873,4169459613795195551761),(875,3547447),(876,1062978719843737770),(877,3383611),(878,3416379),(881,1693419988129865753),(882,38689684921239746686214169),(883,15705358563),(887,227057741996139),(889,3547457),(890,3187043),(891,1121528813870252208),(892,2515266406971510306941989988876316),(893,3187015),(894,14942313105852063088706),(895,15052993570294320398402),(896,37781330205425513064038426),(898,3318087),(899,136903694917816),(900,3187019),(901,8782746401757787756974745466429465),(902,3187027),(904,1089992070801309901),(905,869297544366383261),(907,38689869393186286123352086),(908,3514711),(910,3383643),(911,1292583126337929242),(913,3514715),(915,26296202859679909463449614),(917,1441218405574606873),(918,124804368777350),(924,80273610948675),(926,129204361674891),(927,711649014735487006),(929,27918336110),(930,3449191),(931,1071984270166646919),(936,2292159898610926742703634253226018),(937,3416427),(938,3481963),(939,999919527222550682),(940,14362001441),(942,1035908187906162790),(943,1089951383434608754),(944,136905506832567),(945,1080944184179867760),(946,1116972981198831736),(948,8929021365024385925136),(949,131957100232815),(950,1053922586415644778),(951,3023201),(953,3416435),(954,3449203),(956,16309174461),(959,9298140877040802046033),(960,657604719695413264),(962,576529479162880032),(963,500954135271363485617536906128998596345873),(964,10551929453568162258970),(967,869297544769233071),(968,68726859456544),(970,1135026963468754974),(971,391851652568793113),(973,134702725046426),(974,1121528814205984976),(975,15052993575241854238749),(976,4722929496602123796572),(977,28186771566),(978,4722861926662109847583),(979,4722861928861602676762),(980,102816619372694),(981,86871620321313),(982,981870490338172944),(984,1071983720075223175),(989,11585118278274758623261),(992,1080990364070625361),(997,500937519657846373401418218439640974475312),(1017,95667981844513),(1024,1053968767111782428),(1046,38689684921224353523425302),(1060,1540278906819895327),(1065,105563720646689),(1066,1585337445967462429),(1067,130857386663975),(1068,16107872400),(1071,11812593834),(1072,87971601784967),(1146,8670843509189607833734),(1161,1071957328373563527),(1162,121510599205058),(1163,15973728337),(1164,76473561182717035515445392),(1165,3383583),(1166,2629919),(1167,38688024574643932124889113),(1168,4722861914566810796064),(1169,10551947470165694996502),(1170,708176663915671796788658446358),(1171,129207516110993),(1173,869297544165040273),(1174,3449209),(1175,105563720744993),(1178,1892571),(1179,824256599484997767),(1180,133606435258599),(1181,3383607),(1182,1540294300586926150),(1183,4722911482202405928992),(1184,544999331955408928),(1185,193519415730207),(1186,66528239034471),(1187,2892063),(1188,27717009518),(1189,3088695),(1190,139102986404025),(1191,576527280542433336),(1192,4612095886679368613917),(1193,70376126808096),(1194,1589803657770385434),(1195,1080950781651853342),(1197,206716776947813),(1198,8486321995566612815926),(1200,76473450493254741261877436),(1201,100617260548153),(1202,563012083009781840),(1203,116562259886225),(1204,3547423),(1205,129205167055014),(1206,940873120095311663271275798588),(1207,828762948495417479),(1208,1080983767806247005),(1209,139104060145757),(1210,28723642478),(1211,1121528813870317752),(1212,6490910862178492698276088439570464),(1213,1058439931279917086),(1214,101167351095319),(1215,886420383052296136777274245190),(1216,999887088878035079),(1217,193521629995025),(1218,8043744286519219970071),(1219,10551947470165694996494),(1220,130857454854339),(1221,139104932790456),(1222,34458075451054093767082002),(1223,11437526296992653131814),(1224,824256600088977543),(1225,102816149790859),(1226,2596309379608585139916994202779665),(1227,8781699644807752057007),(1228,1139543212648366288),(1229,1044962122311065775),(1230,1139543212849717474),(1231,3121505),(1232,1139513522008596634),(1233,13577348635934797389872),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,7896048723000072126550),(1238,3121473),(1239,981871590655615111),(1240,873801142584434822),(1241,2892123),(1242,2842939),(1243,2580767),(1244,981864992377716826),(1245,136905506881729),(1246,716156463526002742),(1247,1134987379708313724),(1248,864771402066083904),(1249,837749804301860922),(1250,71949292918674638538355422173539336214),(1251,623994626362167588364314083495),(1252,139104932823197),(1253,981886983952621703),(1254,2810167),(1255,16926990787607296603275286),(1256,3449175),(1257,2810143),(1258,3210048738393644548118),(1259,3383639),(1260,3088727),(1261,2547999),(1262,819735405792378934),(1263,2596457946921626782605488307961888),(1264,9150548936445525671993),(1265,1040432131183337622),(1266,1139532216458084546),(1267,2892119),(1268,3416445),(1269,3514655),(1270,14315123807345938333762),(1271,1071959527396786315),(1272,1892567),(1274,4722929496600848334880),(1275,1139547611231617208),(1276,136905506881689),(1277,846779546229497995),(1278,103366643826827),(1279,414366903872913440),(1280,1085498367583789232),(1281,132502963740838),(1282,10671571094),(1283,1818799),(1284,1085473625686343855),(1285,9297978728761042321440),(1286,1715941832947007520),(1287,9187523495984113320089),(1288,3416411),(1289,2842967),(1290,1135013220848730224),(1291,86446239720617418101612566),(1292,6863008500583537827867),(1293,12765664862997775466522),(1294,136351656714294),(1295,136903694721208),(1296,6789122481387425939592),(1297,131956831969391),(1298,1080992564033478686),(1299,127558852468911),(1300,127005875364010),(1301,14899871919),(1302,8486484121853924925523),(1303,8929260079443331440723),(1304,1134992872366907451),(1305,8929061886975671803965),(1306,52896629638821512430960670),(1307,7084391984306607669281),(1308,130857387450534),(1309,1004405532986228875),(1310,95667310641286),(1311,8929278060856559296542),(1312,91819892490375),(1313,9150670558927857172656),(1314,131957099716711),(1315,86441553801713006451875865),(1316,4722861896422922567694),(1317,16644964481),(1318,103366643867818),(1319,842274297670213779),(1320,1085498366644265136),(1321,138554573168849),(1323,6494024117452704669832),(1324,3383667),(1325,9335043381186522202265),(1326,3039543),(1328,576527280139731000),(1329,9298244511517399384240),(1330,12550873242),(1331,15973613727),(1332,139104396075101),(1333,133605092679833),(1334,101167352135815),(1335,247607956756593337525648572422),(1336,13872528070710057934904),(1337,9298275992726473170974),(1338,1949911),(1339,34758831188952051322503190),(1340,38690090808156164995727385),(1341,1071983718397427849),(1342,7969822190145430036630),(1343,8458366497383761163934009743867930),(1344,132505379938498),(1345,4612172451171568713757),(1346,309521584070553912365539541018),(1347,139104932823228),(1348,1589841045326987320),(1349,14966013982),(1351,139104395952333),(1352,130853628108839),(1354,139102985822269),(1355,105563720712225),(1356,1139544862318485724),(1357,7084261359569871495198),(1358,1116999922856960055),(1359,13651108582383788974135),(1360,71939277414168915359293579),(1361,9335052420824927109314),(1362,1004402778501988382),(1363,626471413319574997075018350763),(1364,1094505567107211430),(1365,16980476124),(1366,11585073225236054728730),(1367,1035933478015516705),(1368,12550873258),(1369,1085497268072218825),(1370,9335137989766931824828),(1371,68723839270941),(1372,14429675667),(1373,139104396075234),(1374,130853629116465),(1376,1139544860908855483),(1377,995415378779332754),(1378,1396207697464320022),(1379,14020088508102268911676),(1380,138553096110173),(1381,11745444006),(1382,1135033556780425307),(1383,122059549434001),(1384,13577366650333239574576),(1386,15503966416),(1387,7084252354570109820987),(1388,995414828352340162),(1389,136905506881719),(1391,16712007896),(1392,24898437230),(1394,1071985915675852939),(1395,684627416971264024),(1396,12953452704),(1397,4722861911817964634138),(1398,13872528070709319573559),(1399,1094477526070509718),(1400,9335151511563212128460),(1401,1693419987324641335),(1402,8486344547104015343750),(1403,999920078253924565),(1405,133603280773274),(1406,1139543207480066078),(1407,193521630052369),(1408,103916131205270),(1409,1094477526070411414),(1410,133605831188693),(1411,15772377296),(1412,1139516820946133145),(1413,7505115550093248009750285254524978),(1414,126456924520550),(1415,10551929440923711389721),(1416,1094498968359362743),(1417,101167351931027),(1418,2028466291749516060052333485178886),(1419,1071983720075288751),(1420,563016481593212984),(1421,70376126906400),(1422,1949855),(1423,1099011915513651410),(1424,1292566082363932698),(1425,96718788228419618752167965),(1426,75263491412736369298186390),(1427,136905573990589),(1432,10671538203),(1433,4722758340022389440534),(1434,9187564045425673109709),(1435,7626978365444732941555842754543641),(1436,16443203754),(1437,4722726788434101485590),(1438,10551803340134145040406),(1439,1974494),(1440,837755298839748666),(1441,1558314196654440474),(1442,4722780864068645552154),(1443,111829881506892948957519927),(1444,495431697098473501),(1445,999886538719543441),(1446,1099011914909311159),(1447,120409476554909),(1448,1121530462130888874),(1449,576529479162396701),(1450,1544765462205054998),(1451,65889777961274712713953320),(1452,1135035763588415581),(1453,1080990369574109295),(1454,15975290227836303171606),(1455,819740900330266678),(1456,13960077471),(1457,60479314075673),(1458,1990851),(1460,16711819465),(1461,765698258651717771),(1462,1139516820946149533),(1463,16926990841650492131713038),(1464,931039717589282765553613455432),(1465,106115422724249),(1466,981890282352779328),(1467,4722861911267604774938),(1468,106114684551321),(1469,1035943925121343635),(1470,4722861909618672943126),(1471,8892271984371414827160),(1473,16175055056),(1474,999905230819868817),(1475,15503909072),(1476,16174686353),(1477,15906627789),(1478,16980345011),(1479,16175161566),(1480,58639839069354975732777094),(1481,1589803657770450970),(1482,139104530170044),(1483,139104530301116),(1484,307044495029306091031447011394),(1485,11437373169657520209951),(1486,12987070839973459787793),(1487,1053968767246000158),(1488,9150666055327894225096),(1489,8633945489401927565418),(1490,86871888756769),(1491,1433759),(1492,15772475614),(1493,864770297587572761),(1494,1139544862251368641),(1495,4722861911817964568602),(1496,16309305533),(1497,10738720918),(1498,596759038582105025218346549442),(1499,1585335795760980048),(1500,563012083009585200),(1501,16913399937),(1502,38690090862199362336251929),(1503,86441553801710807428620317),(1504,136905574121665),(1505,626472622171621152804904214728),(1507,16175128798),(1508,626472924403076050965243756749),(1509,846779546229530781),(1511,999887088878067851),(1512,106115422748825),(1513,981904030141407383),(1514,9003105606939157643476),(1515,15089909585234157207586),(1516,139101174235289),(1517,596759038729620380975490334752),(1518,106115489857689),(1519,576522882092630033),(1520,10551947485558790660121),(1521,7158165463548002771082),(1522,8681324441756734285428465414176794),(1523,1139540462862344379),(1524,1486237360156401707),(1525,38689684903195111539818521),(1526,4722861896422922600470),(1527,4722861914566810861600),(1528,34760011924705548257411097),(1529,20771215883096574528309361906752438301),(1530,616566985867709920896671506464),(1531,7708172398800220013494626989596701),(1532,1139544860908806301),(1533,14698545327),(1534,544986136809275417),(1535,103674724075314191601696800),(1536,111829918476953286232129607),(1537,14698619093),(1538,10551929440373620023313),(1539,710650429112027053532928802841),(1540,968374537145409671),(1541,2535600817311215543840439949131810),(1542,139104597278905),(1543,626472924366164548418442690754),(1544,940909693458729988909940834361),(1545,12765709898993713274909),(1546,139104396075228),(1548,15200680128819680215100),(1550,1139532215182966941),(1551,1139544312495554748),(1552,114852675792886373922201692),(1553,1085498367583994057),(1554,7084261373319203307553),(1555,65893393987040002270527634),(1556,76473745668169972097417368),(1557,1085473625686147217),(1558,9335137974920840192145),(1559,12765561280206010277917),(1560,1139543212648112304),(1561,116009685147786),(1562,133606435250386),(1563,136905372786883),(1564,6973711533054328791094),(1565,1071986469458272395),(1566,58639839069354977142194310),(1567,38689869388680483781713942),(1568,4722929496600915443744),(1569,86871619674145),(1570,127005875372207),(1571,132506923581645),(1572,1135007167897362486),(1573,75264229494199840073744536),(1574,6715331001493094449206),(1575,12550750362),(1576,68723839205405),(1577,85772107784223),(1578,4722861914566542360608),(1579,86871888822305),(1580,1058449279075721355),(1581,8929224051753676882132),(1582,1058448728716075162),(1583,139104932790455),(1584,4612181450124486377504),(1585,114852675792881974466011165),(1586,9298244509318174605513),(1587,64986920965243517535568010),(1588,1094477526137757862),(1589,626464155521392702605624803360),(1590,106392593294463480296775710),(1591,8486321992267675230262),(1592,138554573168861),(1593,9298240007917839073501),(1594,1585337445967945760),(1595,85772108693537),(1596,32040223766784440828968970),(1597,87421711761553),(1598,34760011924705551143452694),(1599,1139544862318362829),(1600,12282282134),(1601,1121528814340202722),(1602,122608029450298),(1603,1121515617918664857),(1604,1540364127829712963),(1605,1121502421899804825),(1606,8191345281055680061597),(1607,96718788498638895130804256),(1608,11806479192865622065184),(1609,139104932921527),(1610,139104597278907),(1611,139104932823227),(1612,1765467131706925062),(1613,4722758340022389432345),(1614,931007081019916751981895352376),(1615,12953452577),(1616,842273746773524627),(1617,1135029712113606742),(1618,136903694917815),(1619,102816619405466),(1621,8781695141204769235115),(1622,123615100291544634567647238),(1623,34759827416717023030730774),(1624,10551785325185745502233),(1625,1094478076094898315),(1626,136905506832571),(1627,100617059221639),(1629,122407096840658888262115334),(1630,15571149026),(1631,15089945614032249954338),(1632,9187582049927437025432),(1633,1139516820946133137),(1634,921139219441970303187357958226),(1635,188571613405215),(1636,61816607172050968150277726847409750098),(1637,129204428857483),(1638,21270163250965454835974139129641844768),(1639,136903694426229),(1640,32039338462675541940101126),(1641,4722776355519672352797),(1642,16443203738),(1643,9335137989217176010940),(1644,139103993299149),(1645,10551929453568162258958),(1646,133605831155925),(1648,15503908945),(1649,34759975013187609233186838),(1650,15503966289),(1651,132506050748561),(1652,1058449279075868826),(1653,8781704123664878059658),(1654,130857387212905),(1655,1139516821147484313),(1657,76171514199766512648683714),(1659,1121529914053157080),(1660,9335137998014409965762),(1661,9298140900131283918875),(1662,136354006221005),(1663,86441553801713007995387935),(1664,1085496716839837871),(1665,869298093987979421),(1666,2312442302471184551193173175713809),(1667,122060556427411),(1669,102816619511958),(1670,136905372786904),(1672,3357699279667662995482),(1673,133603280773290),(1674,990894733097410707),(1675,76472675500278829288685715),(1676,106115221422237),(1677,235302870851615),(1678,106115422945440),(1679,1117024664487215319),(1680,136905506963643),(1681,869295894964723857),(1682,103366643761299),(1683,15503966383),(1684,130853629149223),(1685,837753103238774817),(1686,1139544862251368636),(1688,86446239585456102966550550),(1689,589329282504428604280055193622),(1690,316932297315501115712523730970),(1691,132506923409578),(1692,38690238436166247543300188),(1693,873796744135131270),(1694,102816082509963),(1695,132502963740842),(1696,71939720181067079715209351),(1697,1040432681274695830),(1698,76473561182700542774075563),(1699,8781690634856698331270),(1700,981890282084319265),(1701,1094498966815826055),(1702,9335133471323024908448),(1703,129207784399023),(1705,824246153117777944),(1706,1826990),(1707,8855491084563197567006),(1708,1139542662825083065),(1709,136904768413846),(1710,1004403334030155911),(1713,1071983716719779975),(1714,106115422879904),(1715,1071953480082710663),(1716,1004399485672153223),(1717,103366643605651),(1718,86441406101644783734988825),(1719,9335115465721481019580),(1720,8633900477047703986206),(1721,1121530463741853880),(1722,8670992134575253479559),(1723,16376553667),(1724,65289410570967669760229521),(1725,1139516821147680944),(1726,1121528814205984944),(1727,139104932954299),(1728,100616052662407),(1729,8855148809893817745441),(1730,1139544862318485692),(1731,188030850195478),(1732,16913465473),(1733,495431696830038041),(1734,37783211921949165929889821),(1735,1121528813870047398),(1736,58639802162356030840946826),(1737,127008761045158),(1738,1761455),(1740,108203104102101054196080678),(1741,127008761110703),(1742,1058472916629209118),(1743,106115490046128),(1745,1121502422637977753),(1746,86871082803233),(1748,119311374590104),(1749,999886538719502471),(1750,127008761110663),(1751,1794223),(1752,7896012694752607789190),(1753,16175055023),(1754,101167351980179),(1755,130853696299047),(1756,103916198355094),(1757,1089999768120082543),(1758,75264487559447543635370151),(1759,75264635363083714307678358),(1760,864776894657339417),(1761,127005405601958),(1762,1135035764393869423),(1763,1089999768187756719),(1764,106115154313373),(1765,139101174423712),(1766,106115221414045),(1767,81),(1768,873798943695364234),(1769,132504104591520),(1770,9150675058121249792105),(1771,16174817440),(1772,1090001967412732070),(1773,9298122849998177460310),(1775,76171477306278366437310639),(1776,8892389110399600918592),(1777,1085496715363352751),(1778,1085473625619234991),(1779,128103306305670),(1780,16175177961),(1781,130302598029450),(1782,1053968769125048378),(1783,1053968771272532058),(1784,8633913996643820191879),(1785,13651113095330339184727),(1786,129758144512170),(1787,9298249016208954138736),(1788,8929206002164486258781),(1789,7121289990348647784615),(1790,9150404784419448447030),(1791,12618090910408098701337),(1792,129205167063215),(1794,16913400045),(1795,132502896590993),(1796,1090000317876396202),(1797,842273747042017419),(1798,1094478076094898346),(1799,129207516135599),(1800,1094477526137757831),(1801,102816686727318),(1802,139101174423728),(1803,136901748514982),(1804,589312657892976132098064728094),(1805,1080990366889271354),(1806,222),(1807,981871590654828571),(1808,8855509142399195119786),(1809,102816686727334),(1810,1121523863114940586),(1811,64986847178252377344000064),(1812,842274297670353043),(1813,1040432681274720431),(1814,1860049874130231318),(1815,67405621042095880578154630),(1816,4612231017211601059900),(1817,193521630044177),(1818,4827743380832325100557993503817879),(1819,1040418382992457758),(1820,11437499272096421175318),(1821,139100771729562),(1822,16040263704),(1823,7674696811760307019912),(1824,101167352037523),(1825,981870484633411611),(1827,139104932995265),(1828,8855473063568490938479),(1829,1139543212648317098),(1830,1139544861982597307),(1831,8781686107067412504710),(1832,56825306493165181198278795),(1833,963870386016215063),(1834,129207784300683),(1835,66527836209184),(1836,56825306493165181198278796),(1837,66498447197151379519078544),(1838,66527836110880),(1839,8781704123664945242247),(1840,711654509138894875),(1841,103375185313604048675053640),(1842,7896044219949998620695),(1843,106696485019333034512883738),(1844,11437373169657520111647),(1845,10551803352778528759833),(1846,96718788228420168440864793),(1847,123616354697178089867509794),(1848,15772115110),(1849,5111707026057354508643886771110033),(1850,1053968769527701568),(1851,8634112134683976319087),(1852,869298093920878737),(1853,1099011913835569335),(1855,114852565058373786186252321),(1856,4462605538603796479458634070392976),(1857,15053106169082238533698),(1858,13872528070710124879897),(1859,38690238458685343983435808),(1860,828762947891437703),(1861,1040432681274515591),(1862,127247965928137889474297878),(1863,1010195646232350740450671951938),(1864,4462635250374771957349532291989648),(1865,103366643630227),(1866,133605830647955),(1867,842270998598467723),(1868,132505111232617),(1869,56825417187140972093513867),(1870,511845826933355506030479646992453834571824),(1871,1058472918575931567),(1873,138555110064257),(1874,1022419930287661190),(1875,12765561280206010277919),(1876,27808651527885493341773846),(1877,15680227917992938979370),(1878,1053947873034772511),(1879,981890282486972449),(1881,1053921484755968033),(1882,1053947876525031457),(1883,8043492070646436339745),(1884,73449401725068868234485894),(1885,122609908531286),(1886,7158178969948368552070),(1887,1053947876122378273),(1888,1121530463808970936),(1889,589329282504428604279987838998),(1890,5030513005692433030349744473784342),(1891,1085498363825406097),(1892,132506990436458),(1893,136354072633434),(1894,7121289985399704453153),(1895,792356585258758943291015036960),(1896,127008761045127),(1897,1116979577060073505),(1898,819741997962543137),(1899,1085473625686270105),(1901,122607359090858),(1902,73144218304639435303763990),(1903,133053860028530),(1904,8929052891873461289014),(1905,235851083202582),(1906,9187564047073396990128),(1907,1292580927314640918),(1908,1292583676697788442),(1909,626458113327566615858411372684),(1910,963857191877664907),(1911,157788509175840),(1912,16617236416925606785221221818539524102),(1913,133055873171546),(1915,1896143544348319799),(1916,66527836209232),(1917,8928940288138948984946),(1918,66800826099905187521110152),(1919,544756790596415182150296567953),(1920,19261292654),(1921,25569525870),(1922,66496823753066854013345931),(1923,1139543762403958954),(1924,8670956122273123762370),(1925,119307213283462),(1926,133055873171486),(1927,14832836802),(1928,227054990278678),(1929,103371201222221288014610454),(1930,316950433453550337364362461206),(1931,194069641347094),(1932,13872528072909484089400),(1933,38689869474251629440720922),(1934,12765664863547799822362),(1935,1540278906819698713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2241822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c466849308e5 0xfb44a486b51a4e 0x1ba42f6871d0bd2 0xc1c1a78063044e) (w 0xa1c08d889913c2 0x23640438afb04ca 0x170c2e385bf0a2a 0x1d6411583f304aa)) (q (w 0x69c46d8657005e 0x8ae010800511aa 0x164c1158cab060d 0xbc00288d5050e) (w 0x9741a643f38042 0x234c1f9830f065a 0x1d6469383ff09da 0x69c46d8657005e))) (q (q (w 0x99444c802104aa 0x97a12ec00511aa 0xc3c1a686f1134e 0x236c32b889904aa) (w 0xcb43fe8759034e 0x1446a82650042 0x89c0f988d884bf 0x97412f83070a1e)) (q (w 0x1d6413282871132 0xbc00288d510d6 0xbe42882550042 0x378c0f9c59314c5) (w 0x1446a81a70456 0x160108851005e 0xfd439089d11091 0xbe78186388043)))) (q (q (q (w 0x69e1d389791135 0x157a115c3b10755 0x318c17e85650436 0x1e0c59b425d8636) (w 0xeec436425f8dd2 0x138c4f383ba87e7 0x195c251867a8a1f 0x157e18989948a2b)) (q (w 0x25d22dfcc1510f5 0x1ac77545e79dc6 0x8ec537406b806a 0xd3c0408211002e) (w 0xba30bc18d0206 0x17bc3d0402f862a 0x18b658a843c8c4f 0xf561ea83d913d9))) (q (q (w 0x2014451892b1aa9 0x6d40d581b70f8a 0x1c3e0d48b228d73 0x9e40fc84ff0bc1) (w 0x32ec33586cb0e06 0x334424812f025a 0xe441fa843f0192 0x13a435e4391927a)) (q (w 0x2424169894e89ff 0xbdc2f683a71146 0x1fa41068d2d1c2a 0x29343d48227048a) (w 0x2c02390c32f03fa 0x22fc61e473784fe 0x1d8a3a7c73703f6 0x36320a0c13f0282))))) (q (q (q (q (w 0x228c14789091bee 0xb6414e82dd1b06 0x201448582c105b6 0x54447184991b22) (w 0x22fc13f89fb0ec6 0x52c39b87211216 0x7ec3a78141100a 0xc166fd83048933)) (q (w 0xd2a24cc499057d 0x27ac37486178c2e 0x25245f680410d26 0x20940d78a4912ea) (w 0xe9c476883f117a 0x52c74b47219146 0x126407480ef0ec6 0x52e2c18e3481d3))) (q (q (w 0x25ac30d8ced0419 0x9541a786ed125a 0x6bc2c189090296 0x374463387e9104a) (w 0xacc15a82c1117e 0xad42c189ef0932 0xe9c14c82db0932 0x2ac20a5c2d91146)) (q (w 0x374439042b5844a 0x22fc16c814b056a 0x1fa424c82c1016e 0xae40a5c2dd05b6) (w 0x6a4063834c856b 0xcbc1938ea31146 0x2094187824f04aa 0x6a45f640c78236)))) (q (q (q (w 0xc9c41283a71146 0x50440280c70b06 0xc3408d82b503f6 0x31e24c80b701d2) (w 0x126406382b71595 0x1e0c64e40c7949a 0x8341698949065e 0x52c5f18e2b0fd2)) (q (w 0xe9c18082271212 0x22fc06382251146 0x30cc3738b1081d3 0x8941138c6903fa) (w 0xad419380e8856b 0x3a606384990296 0xc0645182d30e41 0x1fa2390c14b1c45))) (q (q (w 0x1d8c06c83050602 0x1c840fe81fb041a 0x374448480b701d2 0x12640a588bf044a) (w 0x1d8a063c0c7044e 0x126470882b50512 0xa471140e98296 0xc060a58499056b)) (q (w 0x1af41fa818f11c5 0x15fc47b85ed09d2 0xc0469d82b903fa 0x31c0a58499117e) (w 0x23fc2cf80e9120e 0x3b407a87628603 0x160c58b820c8e6f 0x235407484f30602)))))) (q (q (q (q (q (w 0x1d8a074c4990e6e 0x166411382891226 0xe9c07442898932 0xa7c18240e98512) (w 0x34ec3b182b90afe 0x52c0638499117e 0x3a40a58499056a 0xa261d3874281d3)) (q (w 0x1c84063814b1b79 0xadc0748225060e 0x226a063c7210932 0x16144ba40e99d6e) (w 0x82610485548297 0x24f422089851039 0x2244163887c856b 0x221407481a68603))) (q (q (w 0x238c097888c81d3 0xc160228666834f 0x77224cc27316ed 0x26dc2a545558966) (w 0x25d22a5c2731cd6 0x1e3a2bfc6550b0e 0x273471c458385b2 0x33e430447218882)) (q (w 0x1d8e4f888d68e9f 0x1fac4868c8712ed 0x230c16082c5058e 0x1e3e06787628ee3) (w 0x1dc448683dd0ded 0x281c42e47a1858e 0x1f1609088068f7b 0x241a377c6ef1201)))) (q (q (q (w 0x13c46dd85871c96 0x7546bc483791f2 0x213e5b0885c907f 0x39a428cb390c81) (w 0x89c59c40e781c6 0x45c1d08ad890d7 0xcc45e549298226 0x24ce4eb84c29263)) (q (w 0x3bfa4acc1691df9 0x76c03e495f80e2 0x122648a848880fb 0x39dc2c485751d91) (w 0x15ca3aec75d1446 0x10fa2b9c34d135a 0x1e8c4e88b1b0906 0x25e61e8850e8907))) (q (q (w 0x22944cacf131131 0x239427288e0935b 0x1b62272c5df07ea 0x35ac51e45df844e) (w 0x9fc53682bb13fa 0x160e16c8583064e 0x13c42ad820d1635 0xae47158a09048a)) (q (w 0x19c70a82970346 0x197432786051b96 0x156e321848d0c7e 0x2f5236cc64f14e9) (w 0x11e658285e508f2 0x237a2adc3350ab5 0x208441d88d10722 0x161c2de82ff11f2))))) (q (q (q (q (w 0x252433c8d871c36 0xf4433e89d714b2 0xf1c39d872f0e6a 0x86c2ab84df0a36) (w 0x38c07a89130aaa 0x68c2b2865d0c9e 0x2dc70a826304aa 0x9c46e582bd0326)) (q (w 0x282414b8bad0506 0x12342c1855b066a 0x23d416c82b9171a 0x282414b8bad1c82) (w 0xe4616c82b9066a 0x23542aa871711c5 0x1cf4009873701c6 0x68c32e8391120e))) (q (q (w 0x2dc7208e1504c6 0xa0c6e582bd0326 0xcd45048297175a 0xb6415c8b8d091a) (w 0x15564a487668723 0x2c3445f875d1346 0xe44005800f1472 0x159432e864f1c82)) (q (w 0x156c19a82d91412 0x38821c8ce1504aa 0xdf6327836d06fa 0x24c151863b02fd) (w 0x2c4c15d81dd0132 0x5fe00982811b6a 0x38222decb8b0ab5 0x77239bc6410c0a)))) (q (q (q (w 0x18ec1518173020e 0x41e15d81930e6e 0x41c14184f11ca9 0x5fc0fe85bd0afa) (w 0x7ec504824506fa 0xb6470a82630722 0x41e2ad83351b96 0x133c4148a4711cd)) (q (w 0x137c39d896909ae 0x5fe0c4882882e7 0xdf60d180b70326 0x350c47d85871291) (w 0x1cec397896906fa 0x292c48487c908fe 0x38540d18a0904c6 0xe460838dcb05b2))) (q (q (w 0x23ec4b485870d75 0x2e3415d8e2b06fa 0x292c6e58391091a 0xcd416c8a091212) (w 0x2db4404437d820e 0xdf409781251052 0x41c2c182d91122 0xe4626788e686fb)) (q (w 0x2362083c10706fa 0x75c3f684d302e6 0xe442498dc90346 0x24446c485831122) (w 0x2dc3314173820e 0x135c414437d8576 0x107c2eb86cc8ab7 0x124c6698c410122))))))) (q (q (q (q (q (q (w 0x36e41ad40918636 0x2445c9441f81be 0xc6c6c482a510aa 0x224440481251222) (w 0x98c69140918b06 0x1fb43e4882905be 0x2440dd81bf0356 0x41c1c881731012)) (q (w 0x1abc06f8ba48123 0xd6c1af82630526 0x348a0b9c1a305be 0x315c1318e790532) (w 0x37240d1817318ee 0xdf20b9c0870346 0x206c3fe825704e2 0xa4c357425785b2))) (q (q (w 0xb640e8841e85bf 0xa0c3dd880686fb 0xc6c53f439184e2 0x2dc0c487f1104e) (w 0x25a433e83910576 0x2d1439d873107ea 0x398416c825709be 0xe4614186ae84af)) (q (w 0x198c1fa80b7121e 0x20ac40588db168a 0x134c1be8e6104ae 0x95e0838d890bf2) (w 0xdf66b684d71055 0x202c6e68a471055 0x1cec4b482d906fa 0x134c46d437d89be)))) (q (q (q (w 0x2c6a1bec7ef06fa 0xbfc278821b16b6 0x350c13884850506 0x4bc49180b70576) (w 0x1cec33e896905b2 0x1de4413441f89be 0x2d140538bf707da 0x1cec33e8e610fe2)) (q (w 0x1cc44f4872f0e3a 0x168c413457d89be 0xccc504850b104a 0x107c58d84d70afa) (w 0x5cc16c825706fa 0x21c0838d890122 0x134c06088da84af 0x2854097877f1676))) (q (q (w 0x7641ac87ef1056 0x372419985f91b9a 0x11a412b84931592 0x41c6c4817305b2) (w 0x15fc4444257810e 0xfd444782831c56 0x1f5c4468c851e3e 0xb6419985f91412)) (q (w 0x137c39789d7134e 0x362412b88930926 0x160c043810702e6 0xaec05b8a1686fb) (w 0x107e16c85830506 0x107c44783f51909 0x11a41be87f71826 0x1cbc38e873b12d2))))) (q (q (q (q (w 0x95c449849309be 0x21c08381731b12 0x135c40941738b06 0x5ce2c1825702e6) (w 0x63212bc1d106bd 0x2a2c46687e10182 0x22121bec4cf09a6 0x3c044c3441f899e)) (q (w 0x4340c98b7e8afb 0xb846eb82650b9a 0x371a2bfc64f1ae6 0x7f4715873d0506) (w 0x1f2c58545a385b2 0x19343d186790eea 0x98c1228563041a 0x41c0488a4b04aa))) (q (q (w 0xa0c6df8d9f09e2 0x9c424282970526 0x193c15e82bb1a86 0xf6c18b410785b2) (w 0x238a15ec51f0b76 0x19e415e8317899e 0x161c18b42bd8c9a 0x133c46f42bd857a)) (q (w 0x5cc52582bd062f 0x98c13282550122 0x220c1ed850e857b 0x223444788850f6a) (w 0x16f65dd89528b77 0x161c2de877f1635 0x124c75445bd9776 0x241c46a86cd87ea)))) (q (q (q (w 0x16f450a88e3104a 0x2b6a2ddcbbb0b76 0x160c2dd876117a6 0x98c1328193016e) (w 0x133c26981a3020e 0x43461445bb857a 0x16f662f860b0892 0x1f0441086ab062d)) (q (w 0x16f42dd888911fa 0xd4c1328263057a 0x64c05b82d90b06 0x34c218bc1a3020e) (w 0x133c3ff45bb899e 0x16ec48d872f10aa 0x68c20f86351516 0xccc2c181731b12))) (q (q (w 0x2dc18b8e1506b2 0x1da20fc2d9020e 0x1746b9857f0b82 0x11840ee8eed0706) (w 0xb8429b810d1e16 0x64c20f81711ae6 0xa7c1998d5d020e 0x43616c831706b2)) (q (w 0x36244748e8711c9 0x1de4170809102e6 0x133422584491946 0xccc14f810d0872) (w 0xc5c70a8359061e 0x2460d1810705b2 0x25bc086c5a30025 0x7f43278a391c82)))))) (q (q (q (q (q (w 0xf1a0b9c2d90122 0x216423041938736 0x289c0c982e10a6a 0x5cc715829704ca) (w 0xb640488c4504c6 0x5cc07a810c82e7 0x2440fe8a391c82 0x24616c864f020e)) (q (w 0xa7c1a88d730579 0x2446eb835f06b6 0x20aa048c08705b2 0x259c03a40f58cae) (w 0x1b0414e80a2820f 0x4361458b4d1622 0x22fa0b9c1fd010d 0x31422042bd986e))) (q (q (w 0xb8672382f685b3 0x2a8218bc2291451 0x167c26b81d304c6 0x2460488e1c86a3) (w 0x21e428d895d0da5 0x307c17b87b309e6 0xe6e128825504c6 0x5ea20fc5fd1a59)) (q (w 0x25f457544498236 0x354c5d9444b97da 0x1c3db88530386 0x7ec043457f8346) (w 0x2c422d1ce710b07 0x35ac009872d06d6 0x16f62cf80868b77 0x226445280d51135)))) (q (q (q (w 0xf1a2e0c8a1113e 0x32cc2dd463592ce 0x1aae78886e88b77 0x2db230ec3ed0c39) (w 0xe9a369c337129a 0x38c14d47379dbe 0x11e636c84788537 0x21520d2c1a51ad9)) (q (w 0xb6c58946d98cae 0x1dfe2578a8e8e7b 0x358a3dac659191d 0xb9c1d347bb8b3a) (w 0x72e0e58f048f83 0x31d223fc66108fd 0x2c3ae47cb8cae 0x20ee32b89f48ebb))) (q (q (w 0x3c62223c4cf088d 0x197c12d48558ca6 0x220e32b8c4084b7 0x3c52468c65d127d) (w 0x79c63c48f58ca6 0x1d3e723874e83cf 0x1b92489c5931639 0x195469c46e58362)) (q (w 0x24fe32b8b528cab 0xad24aec3671de1 0x19942b942b58872 0xbd633282f48873) (w 0x3a722b9c3a71d89 0x199458d497d8cb6 0x18e32f80628ccb 0x21d232fc65f18d5))))) (q (q (q (q (w 0x3c3ae439b8736 0xbce32d82f28ebb 0xba313c6530c4d 0x16141e0402f8cb2) (w 0x7de16e81f68783 0x21a329c5850ca9 0x10466d46559b5e 0x14c40824659826a)) (q (w 0x261e5d380868cb7 0x54a4d1cbff087d 0x20420a9c6050656 0x26a426f49b79536) (w 0x124e6c8150696 0x365404349e193e2 0x15ae18c856a93df 0x196a4f9c3351729))) (q (q (w 0x28ba32dcc370b1e 0x13960f1877309ca 0x6e24faca890f95 0x20aa4fdc1a302fa) (w 0x21ea50ac81d0f22 0x28be48887ef0dc6 0x56c0ab804d0301 0x55e166894e809b)) (q (w 0x156251ec3310415 0x273a1e1c64f0786 0x1e5433d4a47817e 0x297e0f482b094ab) (w 0x229a35cc6b91049 0x26dc4144a6f9da6 0xc06180886294ff 0x21d445182c71211)))) (q (q (q (w 0x2a3624a8b1a9513 0x62a549c2c70f69 0x155c69f4a9b9dde 0xa642774aa18c06) (w 0x224a277c287053a 0x28c651887f70642 0x2afe3f7825f1215 0x1eac569c5f91749)) (q (w 0x277e18a89de95bb 0x1d260fc86fb0e91 0x38ac0fe8ae51a75 0x2f3c4e04ae39a86) (w 0x1382136c4d704da 0x2a64454495592aa 0x9b2575c48d0926 0x1fe442981a30afe))) (q (q (w 0x227a136c7b7037e 0x4a2bfc8a30b0e 0x2be616d873d12de 0x243a2afc6470abd) (w 0x33c4104b019bf2 0x15e42284b0590e2 0x109c0288c5b0ac2 0x1582585c481090e)) (q (w 0x12bc5858579045a 0x12be12a8526845b 0x10be21789151769 0xc601880910009) (w 0x1112585c5fd164d 0x8fc33744458c02 0xd341a5820f0c72 0x11c11a81e6961b)))))))) (q (q (q (q (q (q (q (w 0x20a2023c2fb05f2 0x1faa0f3c7cf05a6 0x15ec32142358506 0x3ae217ccc1d070a) (w 0x1ea588c3311c22 0x35ac68b8115122a 0x2c4e40c8331015a 0x127c65f8e8f14c1)) (q (w 0x27a43748ac70692 0xf0414489490bea 0x203440b8823144a 0x209440a83a7103e) (w 0x68c1ae8a968513 0xc9c19681b88693 0x98c54b41b98692 0x98c6b241b98372))) (q (q (w 0x2c560d1892f0693 0xc1c39f8d750ac5 0x25ec2cc8c591a4a 0x39fc5dc4b1785da) (w 0x2dc15683450682 0xcc4f486770226 0x204439f87430f46 0x9c413f82850522)) (q (w 0x2cc40a83a70346 0x28fc3d88820868b 0x1d0c3a985510b3e 0x6423d8c82309e6) (w 0xc7c4be881b07ee 0xa246ca84370686 0x20a46a58795136e 0x154c27383a91a42)))) (q (q (q (w 0x1d4c33c87830aa2 0xe9c3a1864d1292 0x208c0d18349102a 0x20ac6ab8a25104a) (w 0x207458a832d162e 0x4fc39f87b1002a 0xc2410d811b028a 0x28946ab8345060e)) (q (w 0x68c1a483a7104a 0x101c58b88231056 0x6460dc8b15065a 0x20644d883e50431) (w 0x3864494428984ce 0x29940be8059050a 0x99c14481790612 0x68c05981910b26))) (q (q (w 0xcb420381b91032 0x29fc4a74191962a 0xa8c08985ed01c6 0x3564144c829074e) (w 0x2df21a1c2f7144a 0x204453f8113016e 0x9c413f8291068b 0xe9c09f873f0686)) (q (w 0xbdc51280b3080e 0x9fc1a24343865a 0xd0c71d8a6504e2 0xcb41d38a2505ee) (w 0xa44b543438166 0x2ac439f8113068b 0xd0c176897b1a4a 0xd2440c826700d6))))) (q (q (q (q (w 0x1ae059832d080e 0x38ec4d880330511 0x28940598297053a 0xd2440c8e0105ee) (w 0x3f2144ce011a5a 0x2a410c8b1301ca 0x12240d08035107e 0x2cc40c84b5183a)) (q (w 0x68410c40a98b26 0x2fe468b860f0e7e 0x2cc03582890152 0x64419684071032) (w 0x1ae0d181b9162a 0x222a054c3f51779 0x18a072c88d0b0a 0x2a9c1834063858e))) (q (q (w 0x6461978287183e 0x1fda144cd6b184d 0x22141a1c1231cc2 0x274c78f43499c86) (w 0x1ec67748188886f 0x1b7471c84051559 0x101635186770d42 0x1b745568a95077d)) (q (w 0xb1444d497d8ee6 0x286443649d38fc2 0x239c74287e09433 0x21e251fc3a71136) (w 0x35447b4a95819e 0x235448388e311fe 0x1fd404887f891ef 0x3a2a589c2cd05a6)))) (q (q (q (w 0xa746064b1585c6 0xeec5098c2e962f 0x2a047724b2387ea 0x2c2c0f64b27870a) (w 0x2ca62768e949617 0x21ca2d5c4b50b55 0x93c6aa4b2b98de 0x300c7844b2d8c9e)) (q (w 0x2cde1ca8422965f 0x344a554c5951551 0xb8c7444b4d864e 0xfd40108ea696a7) (w 0x2d9e2f1889a96b7 0x1d1a5c0c0dd0331 0x25e41e347478b36 0x15fc4508aa9114a))) (q (q (w 0x2a5c06086e50b0a 0x99c4518af90fb2 0x226c04381fb04a2 0x193c26b84cf102a) (w 0xf3c0488897074e 0x24444c80911382 0xae433f8b8c92f3 0x68c6c08a969717)) (q (w 0x5644bc4b938122 0x4bc23b49798122 0x5646a08086972b 0x56604889c10122) (w 0x4bc40a80ef1409 0x24da077c0910236 0x301417f87d904e2 0x86c04889690cfa)))))) (q (q (q (q (q (w 0x12342498de0926f 0xe9c137826d09be 0x1edc49b873b0122 0x2b2c2cb825110fa) (w 0x56404889c103f6 0x24444d8ba7102a 0x2d9a136c1590bc6 0x2704136809101de)) (q (w 0x21c0ac809110fa 0x3bc2d189c081df 0x566048889912f2 0x1234315863d1151) (w 0x154404685651e36 0x19341d487550d92 0x36b444f8e75007a 0xa9445284f30baa))) (q (q (w 0x22644198895074e 0x226c45082ed002a 0x3a4200ac5ed0122 0x10b4277808b0706) (w 0x264426b84130852 0x3874708803d9cf6 0x86c0488271002a 0x562f681fb1596)) (q (w 0x3874708828b0079 0x170201ec1fb0122 0x13cc6d68e7515c2 0xe9c2f68015007a) (w 0x39d427f40158122 0x22942798dad113e 0x23604888a1074e 0xf6708829d0079)))) (q (q (q (w 0x22941fa80150119 0x24444c889b007a 0x3bc0ac80871b5e 0x24444c89c112f2) (w 0x235c11b87ea802b 0x37cc467408d904e 0x13ec27a88dd11de 0x68c6c0885281df)) (q (w 0x13943a1426d8122 0x207406a882289cb 0x160c15f44f59042 0x13ec0148e1689f7) (w 0x13fe13f8a6c89f7 0x37bc35a8e2d0dd1 0x31541a786c11b76 0x2dc27f82c10566))) (q (q (w 0x9540048091074e 0x7ec12882bf0dce 0xf427942b38c9e 0x5404382b31b5a) (w 0x9b432a80070012 0x3b74413403d9c3a 0xf62d1803c84db 0x239c3f68dff1051)) (q (w 0x20a2159c8d9121a 0x388a27fc7ed035e 0x545c98c550582 0x94412a80070012) (w 0x1d1c04883a7041a 0x25ac2cf8ec70326 0x154601e808703f6 0x154407180330055))))) (q (q (q (q (w 0x13ec01e808703f6 0x2b2451889fe807b 0x1c4036817889f7 0x944048826f078e) (w 0xae414a808b0b3e 0x3a022a8c1fb05ba 0x2442a88ec70cfe 0xae414a82970116)) (q (w 0x167c67585e31396 0x2c16e840b03f6 0x13ec01e80070012 0x2e4c1288255002a) (w 0xf467585e30012 0x2e2c00381fb0b3e 0x7ec16e82b9052e 0x10fa205c1fb16a6))) (q (q (w 0x33ec58744fb8e32 0x102a2a8c7ef1056 0x102e043859f14ea 0x21c2c1c0071be1) (w 0x17062cb8c3a8b47 0x393a2eac00715e9 0x18f61278231000e 0xba364c59304ca)) (q (w 0xbe630867b0b62 0x13822d8c7890fe1 0x7922d2c6390b4a 0x1bcc1d141e58a06) (w 0x32da1d1c71b13ae 0x16bc313450381c6 0x16be4a4872f09b6 0x169c2d68a0d0c71)))) (q (q (q (w 0xfd465745a78cae 0x1d1e4d487b48c4f 0x3c407081c30f01 0x2fc49140e181d6) (w 0x3c614186c081d7 0x16642b18b4d09e1 0xc9c76b47b7844e 0x6244f8864a919f)) (q (w 0x2fc15749378236 0x7c40ff8ae713ba 0x24dc351867704a2 0x1eec39f4937827e) (w 0x25e4160893692f3 0x101c2c9853b027e 0x24446784850d4e 0x24de31483291412))) (q (q (w 0x7724bcc5ef11a1 0x2e9c0d188cf126e 0x2fc33143e987d2 0x1fb443c88091052) (w 0x2441738d8913ea 0x74c49581a30a3a 0x2ba416083e903b6 0x74e6f2862903e6)) (q (w 0xc3c73086c509c1 0x11a43148ac91b12 0x131406789e087d3 0xfa443188130686) (w 0x11a43148ac91b12 0x1e644d387ca8687 0xf442e685650c72 0xd7c0d1830f0686))))))) (q (q (q (q (q (q (w 0x377c1998ac91b12 0x282404881d30b26 0xd0e5d384690c52 0x298c1a185310c79) (w 0x74c2c980910c52 0x184295434385ce 0x21721f4c18d0312 0x89c29744c59a9e)) (q (w 0x1e663c788768d8b 0x2432495cba710b9 0x33c46b4937859a 0x1a9e0a286a69323) (w 0x2f720cdcefb0335 0x178c47249e183a2 0x229428f8aec940b 0x28361d389490f06))) (q (q (w 0xab2570c33f0c35 0x1b5c05f8bed05e2 0x2f3c0cd4ae78d76 0x22920cdc1c91302) (w 0x9940e94981869a 0x2bb64c9885c83a7 0x3e257ac2cd055d 0x2d4e42e8d951256)) (q (w 0x38925b3c2e9141d 0x2fb25c5c2271562 0x1e3c59e4b938f1e 0xbf443b86e113d6) (w 0x93c128821b03fa 0xc6c0d1885d0b3a 0x29d446b4bad8242 0x1b844f58bb58f12)))) (q (q (q (w 0x2174127821b05fa 0x223c487831b0242 0x2ef641388070346 0x1d7c1a5828112c5) (w 0x21dc04881fb114a 0x1ba459e80b7177a 0x1b8436d822913d6 0x86c5d782fd1b76)) (q (w 0x68c42e824f04a2 0x209c5d681210636 0x223c4878737100e 0x29a0fdc85d0b3e) (w 0xd541a980a78946 0x9543a18c61114a 0x9824b1c1a30242 0x23e42c3890704ca))) (q (q (w 0x201c413896310ba 0x2cf2130c90f0e6e 0x86c48d8a290f32 0x21741a687010dd2) (w 0x1e6612a81210636 0x1e3c59e80a70d41 0x2441aa835310ee 0x7ec1308799114a)) (q (w 0x48439b890f0346 0x29e4478807104e 0x88c2b886c30eb5 0x8e401f80550a8a) (w 0x243a0fdc1650c72 0x7ea111c8070946 0xd34375869913d2 0x7ee10d824f04aa))))) (q (q (q (q (w 0x269c0b2806909c1 0xbf42af86e10d36 0x21742cf831b03f6 0x135c673885c80d3) (w 0x24341638ab683f7 0x21dc40381a317ea 0x23942f18dbb03fa 0x7ec3e38069024a)) (q (w 0x201c39b81a30446 0x2174053890f111e 0x128c0b14069920e 0x94412a83cb07a2) (w 0x201c487888f00d2 0x29c26b885d0b3e 0x35f449b82ae80d3 0x2a0c39d85650dae))) (q (q (w 0x58e39b890f09c2 0xf440b180c50ec5 0x7c40488877079a 0x21742cf826504a2) (w 0x81c08d8a4082c7 0x138439d867d05fa 0x88c0b189170636 0x93c12887eb0436)) (q (w 0x2294048826503a2 0x243c0d1888f00d2 0x21742cf88070e6e 0x1a648380a709ae) (w 0x26020b1c3d10a29 0x213a0fdc25504ca 0x201c0d1806902c6 0x11fa034c0a7121e)))) (q (q (q (w 0x318439787690946 0x9540d1885d1292 0x88e0928a0482c7 0x8e401f80550759) (w 0x28440b282fd08ea 0x138201fc6990dba 0x281202ac1a30e62 0x88c0d18055007e)) (q (w 0x178c580403f9202 0xf4403887c7007e 0x58c2c28901109e 0x243c403831b0e6e) (w 0x1e4c4b68054807f 0x2ebc17e86db0dba 0x24043778c1880ab 0x86c25180550446))) (q (q (w 0x167c034803f049e 0x201c18d873710ba 0xfe053890f111e 0xa8a02ac5e31395) (w 0x18bc26f406985d2 0xb9448687eb0dc6 0x244504887705ce 0xbf41878315114a)) (q (w 0x246c36e892d0e5e 0x1cdc42e86a10d46 0x58e5a9819e814f 0x59662287a110ed) (w 0x19ec3b386310b71 0x152111cbaf1292 0x341c243875f027a 0x124c47284cf0286)))))) (q (q (q (q (q (w 0x1e3c0c44055891a 0x7340cd8162827b 0x25a409e882709ae 0x1cdc02a84e10e76) (w 0x25520a1c09110ee 0x50c403831b0946 0x2404111858711f2 0x1da448383db1772)) (q (w 0xbb442e825504ca 0x16920a1c33d0e6e 0x1b8436d89a70f26 0x1f1a0b1c2fd175e) (w 0x88e42e83db0a82 0x25a409e8d03104d 0x201c11184e10e76 0x1cdc0b1830f0636))) (q (q (w 0x58e0a1809110ee 0x240441385851725 0x24443b85e3169e 0x128c249880711ca) (w 0x209a0b1c73702c6 0x29c09e8ae9039a 0x241c0a1809110ee 0xfc57440a782c6)) (q (w 0x18a417680a7007f 0x291c3f540a78286 0x340c2fc82c1104e 0x24443b885d1412) (w 0xfc12881f10666 0x21742cf862905da 0x148c2da403f8286 0x88c33d86310a42)))) (q (q (q (w 0xc6418d8767100e 0x161c5d78949061e 0x29c47c803f120e 0x1cdc47788c11082) (w 0x240402a8806807f 0x241c2d385850946 0x21dc1ee877080ab 0x21746dd81fd17f6)) (q (w 0x150c27c40a78bc6 0x138431c83b1047e 0xd2c1078b430926 0x50c05388e48287) (w 0xd2c12880550b42 0x1c8c4d386e90f26 0xbf45d786e10db6 0x2294380831504aa))) (q (q (w 0x210439b859f007e 0x138201fc2ed10ba 0x15632483d114d2 0xd2c02a81651b75) (w 0xf44271405590ba 0x209c26b83cd014f 0x21742c98dbb027a 0x24443b89a713d6)) (q (w 0x30c419a8d6e8287 0x22940a185750c92 0x1564d388c300aa 0x1540b1c1fb10b9) (w 0xbf437086db0dd2 0x209a02ac03f121e 0x21dc0b2cb61027a 0x19245018dbb03fa))))) (q (q (q (q (w 0x30c44b041fb90ba 0x269c05381fa8447 0x31446b423993d6 0x135c0cd89f10fd6) (w 0x4f43b88827055e 0x9440f881fd10ee 0x7ec1118dbb07ba 0x190211fc85d0b26)) (q (w 0x14cc1c28c1d0c1e 0x17342e78dbb0af6 0x246c39780a70c92 0x28cc11c86d5047e) (w 0xc3c42e85931186 0x2e1c33b869c814f 0x7c435182e516c2 0x192450181fb1b76))) (q (q (w 0x2824160809110ee 0x147465e41fb90ba 0x13cc50482c10c36 0x24340a1878b1b76) (w 0x21742c982231c8e 0xc3c05388a503f6 0x30743078644814f 0x17140a1c3e11502)) (q (w 0x18c43b41fb9186 0xa5c715890d00c7 0x36ec2f6829d0c16 0x21742c98c150c8a) (w 0xa5c15c80628473 0x9146c280670bda 0x15bc41b8dbb121a 0x230c11c8c1d1566)))) (q (q (q (w 0x217413288a50b26 0x1ba448d816480c7 0x266c43b8771069e 0x15d42bd84f31b76) (w 0x28cc0fd80630b86 0x29c12a8265114a 0xbb442e8055061e 0x21da02ac03f121e)) (q (w 0x72472d40639c56 0x62415188270c76 0x26343f580890166 0x324c486825b05a6) (w 0x1f1c13888ef10ee 0x2cc03440a78582 0xb1448687eb0c16 0x15ec0534069858e))) (q (q (w 0x229403482670b86 0x29e138885d04ca 0x17b430586151219 0x59628e80b30546) (w 0x182c29b8c1d0c89 0x5943f582d3121a 0x17220b2c2c11186 0x315405381650286)) (q (w 0x99445283111466 0x164c17688c304aa 0x1bcc4ba89eb10ba 0x1e8c496830f0d76) (w 0xaa477040a784e2 0x50e1608271016e 0x21742c988c30be5 0x7266d9885c82cb))))))))) (q (q (q (q (q (q (q (q (w 0x3341d48d050d09 0x2fb42be87890192 0x133c41388d711ca 0x21040e484d709a6) (w 0x25d44f588ef1182 0x15942ba89010aa6 0xc3c053831102ca 0xfc4878b77175e)) (q (w 0x29e02a864d0eaa 0x7240a181891e19 0x25d44f580a718aa 0x395a053c05516ee) (w 0x243414e8641091a 0x29c4528e471412 0x217402a8baf061e 0x29e39b803f121e))) (q (q (w 0x2ddc62a814317d9 0x2b8a0a1c8a5074e 0x1fac43b820105b6 0x166446180c1019e) (w 0x1a4031416590ba 0xbfc1a782710582 0x1a8448d86dd0dd2 0x161c47c81650312)) (q (w 0x134c41388d70286 0xc3c51987bd09ae 0x243c176885d1a6a 0xe9c0538907007e) (w 0x33344864063914a 0x21dc71581f711f2 0x315413882c100d2 0x16141878a3316ee)))) (q (q (q (w 0x9bc03189011a6a 0xbb442e88ef1182 0x29c483803f121e 0x1a645283a704aa) (w 0x24042c2873717bd 0xcf43b480a7120e 0x16e20a1c85d00d2 0xf6c39b82550aaa)) (q (w 0xcf43b480a7120e 0x21740348aab0aca 0x209a0b2c03f121e 0x25a43f5813d13c2) (w 0x2bfc4a0873b059a 0x24340b2858711f2 0x21dc32085ed0c16 0xfc48783350122))) (q (q (w 0x1da4053890707b6 0xfe42e8069067a 0x21dc09e8b1d104d 0x25a40a185990122) (w 0xfc246847f0e76 0xcf43b480a7120e 0x161c47c885d00d2 0x123423f89a712ea)) (q (w 0x29c4838737007e 0x2174034833d0ed2 0x2ebc1878160807f 0x241c47c8587007e) (w 0x24ac4134069814e 0xc3c1ac82c115ce 0x21dc03487eb175e 0x23e42c3803f0122))))) (q (q (q (q (w 0x232034c0a7120e 0x3fc3de84d709a6 0x161c4ba89eb114a 0xaea046c90711f2) (w 0x2ed443b413d85c6 0x167c0c480b7027a 0x135c0cd414390ba 0x26341688c5482c3)) (q (w 0x24346ea8a0d15c2 0x209c0c480890286 0x27ac04687eb02c2 0xc44519892d04e2) (w 0x2ebc3d18b7712ea 0x23e42c382ed11de 0x1a445280a7120e 0x134c46b40698e6e))) (q (q (w 0x134c4c888768113 0x9440fe8068811b 0xfc42e878910ee 0x1a65c686ae807f) (w 0x12343f5890f10ee 0x1b943c280b7019e 0x133c4728bed1636 0x50e39b84d311ae)) (q (w 0x1fac452876916f1 0x68c0d881b7036a 0x93c42e416190ba 0x4bc77941658c9e) (w 0x5840a1819b911e 0x7ee19683088393 0x46c15882710392 0x193c42e825103e2)))) (q (q (q (w 0x5840a187a30cee 0x12b447241c98e6e 0x295c097817b006a 0x329c57c888f00ae) (w 0x230c0e488770166 0x5840a1811b10ba 0x2be20b2c16503aa 0xb7c15d82951d36)) (q (w 0x7260ea885d1186 0x232044c0cf0111 0x46c0b280b70392 0x1992046c1610286) (w 0xa64059817d091a 0x2de4452808d0236 0x1f1c0b0814303aa 0x201c0918ef2811b))) (q (q (w 0x2360b08143011a 0x18412881f114bd 0x21744608a490082 0x193c04487a30cee) (w 0x18639b81610286 0x293c6ae8aed0025 0xbb4030887705b6 0x66c046885d1186)) (q (w 0x254a030c1610286 0x7d2044c73702c2 0x2174452876904ca 0x243c3cd8bf8811b) (w 0x23940978493111e 0x24840af8807099e 0x22458d848d011a 0x46c39b806104aa)))))) (q (q (q (q (q (w 0x188a030c1610286 0xa8415d8a6d1c5e 0x5f448680b1052a 0x78416082d310ee) (w 0x1cdc19e8c551b16 0x2344a940898fd6 0x2c6a046c73702c2 0x201a058c73702c2)) (q (w 0x2c4246815f0112 0x1940468921061e 0x50c08d87370306 0x19612a806102c2) (w 0xc844478ca7100d 0x123454340899922 0x2434044890f09be 0x362c18782d310ee))) (q (q (w 0x1943b4892118aa 0x9544a486e90e5e 0x50c08d873710ba 0x19603087eb02c2) (w 0x317c543848903ed 0xb4c43b890d188a 0x21744618c551b16 0x2432044c7370c9e)) (q (w 0x137a046ca870cbe 0x22419f808d091a 0x19403087eb02c2 0x1cdc4a4872f061e) (w 0xd642468b168113 0x19404488a50162 0x124c7794089861e 0x224046c90f0162)))) (q (q (q (w 0xce43e2888e8113 0x1cac452415f865e 0x2a1c58b890d06b2 0x59424680b082cb) (w 0x2340af89490dd2 0x5840a187370112 0x18603280610fd6 0x36ec3dd82850ebd)) (q (w 0x21744c98e010612 0x201c08d8061065a 0x3bcc097888f0246 0x21dc16d8d4280cb) (w 0x2dc06080cf0fd6 0x9146ec408990ba 0x223c196830b19d2 0x2174091812f100e))) (q (q (w 0x3bcc032811b0c9e 0x2361968ce880cb 0x48c0978807111e 0x1946dd84cf11ca) (w 0x196030885d0236 0x13c403084c51b75 0x243c24989de8163 0x86c6fa88370aca)) (q (w 0x2294058888f014e 0x191c42e825504ca 0x241c6dd84f100ca 0x58426788e50b0e) (w 0x223a058c06111f2 0x3b6c10d822700aa 0x161c48381610162 0x191c42e88f91b76))))) (q (q (q (q (w 0x18a02ac06500c2 0xb042d687c706b2 0x21dc4e78b3b15fe 0x22432381f103fa) (w 0x1cbc053890700aa 0x1b7417e830f1236 0x134c46b803f0d42 0x89c447864f02c2)) (q (w 0x86c030806510ba 0x93c327885d04a2 0x119201fc64f10ba 0x1f2c2478491071e) (w 0x147426f89d51676 0x230437b8527121a 0xf44136406382c2 0x246c496872f00c6))) (q (q (w 0x21dc06787890d46 0x9442c281fd120e 0x235c0b0803f1202 0x217426784d311ca) (w 0x18432381830c9e 0x398a01fc05500ca 0x1a8c1c783d513a2 0x2240c489d51676)) (q (w 0x134c38288e511ae 0x14fc358858b099e 0x18432388ef1182 0x168402a84fd00ca) (w 0x1f1c13288a50366 0x18e01f885d04ce 0x170c1878973121d 0x144c0b187cb09be)))) (q (q (q (w 0x62448d86e90e5e 0x134c47288d70112 0x6cc03184f3099e 0x99c13287c7114a) (w 0x184323864f10ba 0x18e01f805500ca 0x62448d872f15fd 0x134c46b80550112)) (q (w 0x194031890702c2 0x1234543890c814f 0xf4c1f7890f08ca 0x1f2c26f838f0b52) (w 0xc3c4ea8b3b087e 0x1cbc0538769069a 0x246c49689d10dd2 0x230404481890d46))) (q (q (w 0x154032864710ba 0x133c472803f04aa 0x241c0b084d311ae 0x95a01fc06300c2) (w 0xfc786405584ca 0x298a01fc85d140e 0x88c32440618a62 0x1962e28a5280c7)) (q (w 0x9440fe89f101f9 0xafa044c7bb001a 0x170c69f40a783fa 0x50e169865e8163) (w 0x2fba0afc37f1785 0x58619e83a70c26 0x25a424689fb1245 0x26b4097871b17e2))))))) (q (q (q (q (q (q (w 0x22643ec88151136 0x22c58f85e3007e 0x26406c8093053a 0x319c4e08dd1013a) (w 0x7f444b8a290452 0x2dc0488e9f10fa 0x5620b1ce2b13c6 0x58c00380091812)) (q (w 0x5620b2c28102c7 0x16740fe816515ca 0x32020acc0911096 0x28a411482811c4e) (w 0x5640b181fd0122 0x212a0acc0911096 0x58e04881591b8e 0x3da0b2c2831c55))) (q (q (w 0x3400389f1174e 0x299404c80148337 0x7266758c6915de 0x1c07b82db02c9) (w 0x16740b181c9001a 0x2440ac884b03fa 0x78406f819a83c3 0x7f42ce81630392)) (q (w 0x37e04881591096 0x212c0b1828313c5 0x319a06fc0df0122 0xa0c53589e30336) (w 0x212c0fe889701be 0x62206fc1630122 0xc6c71841598cb2 0x66e2f783c082c7)))) (q (q (q (w 0x7262c9826514c5 0x1ed20f0c77d1989 0x35aa0fac3151822 0x2aa401f4201865a) (w 0x123c24889ec8447 0x8fe26b8c428473 0x8fe11f8e3d079d 0x19843f68e470fd1)) (q (w 0x95e32b87ef0cba 0xfa12dce790fa5 0x1cbc3c3414d829a 0xe403b42618ece) (w 0x299418181528073 0xcac1ac824f14ea 0x18146a240778b3e 0xcac03b8265169a))) (q (q (w 0x54e1b68d4e80ef 0x111c1e3856907d5 0x54c113852f0026 0x5a46928d4f09e2) (w 0x34b42bc8ce9044e 0x1dc1958e4d1582 0x54e1328d4d04c6 0x1e243d782611049)) (q (w 0x25d44a4839b13d6 0x135c28d8a4b041a 0x91c122811b140e 0x2ce4305830909e6) (w 0x68c0a9829710d6 0x95413282631a9a 0x24400280770656 0x26bc5bf803880ef))))) (q (q (q (q (w 0x5a42b48deb03ba 0x135c2678a65162e 0xcac1ac82e506ba 0x35641128067167e) (w 0x1dc1ac8ab1044e 0x2e1201cc0870656 0x1974271407789ae 0x2bfc3d684de82a7)) (q (w 0x91e49d868e82d3 0xe9a130c327074d 0x195c43d425784ae 0x2242136c3a70122) (w 0x195c44942bf8cba 0xc0e32b880a85bf 0xc0c0908b211cd5 0xe9c193833305be))) (q (q (w 0xfa18dc30f04da 0x10140c4432b8bd6 0xd5632e88c686a7 0xd761d38a750071) (w 0xbda1cdc41f007d 0x262445b43a9866a 0xec633088be875b 0x25f21e0c3ed09f5)) (q (w 0x15e456c43cb891a 0x188431f8641073e 0xe9c17383350c16 0xfae0e880f487a7) (w 0x9942c983550be5 0x10161d380871496 0x31415f8627007d 0x287400280390bd2)))) (q (q (q (w 0x29d412b83a70122 0xe144f284291d96 0x15ec160859306aa 0x3b5c504829d090a) (w 0x10145258087074e 0xe9c2c982651402 0xa743208a4b010e 0x292c04383a71412)) (q (w 0x21c048863c857f 0x18c15f835d074e 0x21c2c983a704ca 0xe9c17082bf9496) (w 0xe9c17382be85c3 0xd76228898a86ab 0xb8415f83d31315 0xafc72383550762))) (q (q (w 0xafe1d38335074e 0xfac64542e19b12 0xd561d382e1057e 0xd541d8c2651775) (w 0xd5615f83a7010e 0x9661d38259010d 0x9641e9c2bf1775 0xb84173835e84b3)) (q (w 0xfae04383a704ca 0xb843e08a1f06b1 0xe9c04383d304ca 0x107e6db8a76880b) (w 0xe9c13282590436 0x9b406780870b26 0x1de41ac4447857e 0x294423084270f82)))))) (q (q (q (q (q (w 0x11d61708405074e 0xafc0c183551776 0x4845908b3c88ff 0xc0c187826105be) (w 0x1f040eb80cf06b2 0x11d40d1826d01ea 0xafc23f83d307d6 0x1412c821b05c2)) (q (w 0x21a090c3a70122 0xc0e15f83a70762 0x21c181859f0241 0x134c6d98bba8243) (w 0x48615f80870242 0x95c18d891301e9 0x96410d840508b2 0xe9c04387c106b2))) (q (q (w 0x107a07ac2e1057e 0x111c1aa8257018a 0x98416f80f5000a 0x1f041368359061e) (w 0xe9c04380910b26 0x96410d82e1057e 0xec41e98121007e 0x3d61d38087057e)) (q (w 0x4861388327060d 0x81a12bc1ab1011 0x2427e8acb1a16 0x278c35f887884b3) (w 0x27c04c825911f6 0x134c46c81471052 0x544473813f1012 0x229a04fca0701ea)))) (q (q (q (w 0xc1c1878327069a 0x19dc37482b104e2 0x96607a86a31236 0xf344d38ac90379) (w 0x53c1a686f1065e 0x20a412a813b09ae 0x167c08d8189049e 0x3d419388a7061e)) (q (w 0xa4c374891b061a 0x167c1278255069a 0x3d419388a7061e 0xc2a0a7ca4d0277) (w 0x9640bf413b8276 0x21e40f88a0709ae 0x93c12a811b029e 0x167c129859f0276))) (q (q (w 0x27e04f8c4e8277 0x134c6858a9511b1 0x95c09d8a07016e 0x134c46c414f865a) (w 0x4ee09d8a07019e 0x6b445382630f91 0x9c08987ed09fe 0x95c20387650052)) (q (w 0xa5443c813b0346 0x60c127827f0522 0x167c0a7830704a6 0x2e9c4144027813e) (w 0x3d45464027804e 0x1fe44978683013f 0x226c35f88648277 0x4ec73a84cf01be))))) (q (q (q (q (w 0x134c44c87f9102a 0x1afc341413b81ea 0x226443280f50ff2 0xe443ec414f89a6) (w 0x226c33180b70182 0x22643fc814f0bc6 0x4ec40a80f509a6 0x53e11f87d88277)) (q (w 0x2a5a0bfc1b90f55 0xddc62b41ad89ae 0x6f626b81a30373 0x322a129cadd10a5) (w 0x9cc023425784c6 0x13b42224047841e 0x9661738d1c841f 0x35fc01c857906b9))) (q (q (w 0xfa130c2e70752 0xa1c01f426d8506 0xa1e300803e8507 0xfa149c607007d) (w 0x179401f42bf8c0a 0xb862f4803e85bf 0x13ca181c4ed007d 0x3d41a7430d8ba6)) (q (w 0xd3607a84e28637 0xfa1a7c0f509bd 0x3d430c43558bfa 0xdde07a861a86bb) (w 0xfa1d3c0f50c29 0x174c20843a98812 0xf362e984148763 0xfa1e9c5d30831)))) (q (q (q (w 0x103401f43eb881e 0x102607a85b8880b 0x18ca206c0f50b69 0x3d431c440f81ea) (w 0x105607a85b68823 0xfa20cc0f509b5 0x17fc01f428b8516 0xd2e07a834a883f)) (q (w 0x13c2222c0f51491 0x3d453844478ba6 0x11fe07a8b3288eb 0x2df2242c0f51635) (w 0x3d459d448781ea 0x12b63b0803e8913 0x1e92262c0f51689 0x24e401f44db81ea))) (q (q (w 0x138607a894889bf 0x2dc2271c0f5129d 0x3d435d44ed81ea 0x13ce07a87a289e3) (w 0x25d227cc0f50e85 0x3d432644ff81ea 0x148607a8b768a2b 0x2faa291c0f517d9)) (q (w 0x174c62d454381ea 0x154e07a8c9a8a8b 0xfa2aacbd5007d 0x337401f455f95b6) (w 0xdce07a83728ad3 0xfa2b7c0f512a5 0x3d423245719a42 0x162e07a8d3288cb)))))))) (q (q (q (q (q (q (w 0xfa2c9c0f50d79 0x3d433d428f851e 0x16d6708803e8b4b 0xfa2dbce0d007d) (w 0x3d453c45b996ca 0x172673d803e8b8b 0x39b22e6ccb5007d 0x174c2b045e581ea)) (q (w 0x17a607a89208ac3 0xfa0f6c1ed007d 0x1b0401f45eb93ee 0x142e285803e8be7) (w 0x256a2fec0f50d7d 0x3d433145ff81ea 0x181607a87a68c03 0x1c5a303c0f5175d))) (q (q (w 0x3d4372461581ea 0x186e5d8803e8c33 0xfa318caa7007d 0x3d46664633983e) (w 0x18ee07a8cd28c73 0x298231ec5d31911 0x3d42a3464581ea 0x191e07a8be48a8f)) (q (w 0x30fa326c0f51059 0x3d401d465781ea 0x196607a891e8077 0x3b3a105c20b007d) (w 0x3ae401f465d81ea 0x198e07a89c48cc3 0xfa332cafb007d 0x3d4761467b99ee)))) (q (q (q (w 0x1a6607a8f1a8d07 0x315234dc5d31e0d 0x35dc01f469d81ea 0x1aee4dd803e8d63) (w 0xfa35ec0f50e1d 0x3d424c43ff87fe 0x185e07a86168933 0x1c2a287c0f50a1d)) (q (w 0x73c01f46bf81ea 0x97607a825c839f 0xfa104c0f50411 0x1de401f4197832e) (w 0x125e07a84968d83 0x120a361c5d30e21 0x3d42f3448381ea 0x11e623c803e8bcf))) (q (q (w 0x112a36dc0f51399 0x2c0c01f444b81ea 0x16ee2dd803e8dcb 0x78a20bc5d3082d) (w 0x3d42b541e381ea 0x1bae2e988f68ad7 0xfa377c0f51535 0x28f401f41918322)) (q (w 0x1c064f9803e8def 0xfa1cec39d007d 0x3d45f744ef89de 0x1c3e07a8c208e17) (w 0x15f20abc0f502ad 0x3d4054457d81ea 0x1c4607a8a548153 0xfa116c5d30459))))) (q (q (q (q (w 0x3d458647179622 0x16ae2d5803e8e6f 0xfa3a1cb4d007d 0x2ca401f40f181e2) (w 0x16be07a85ae8eb7 0x1392017c0f5005d 0x3ba272c5d301ea 0x3d44fa40ef8ba6)) (q (w 0xace2e982b28ebf 0xe8a2e9cb0b007d 0x43401f43a381ea 0x52e07a814a821b) (w 0x7d20b2c165007d 0x3d40b441f581ea 0x5a65cb803e81eb 0xfa3b0c9f9007d))) (q (q (w 0x4ec01f43918722 0x1d8e61a803e8277 0x18a01fc20f007d 0x7145d540638b1a) (w 0x391c132865a841f 0x1d96162870a8cb7 0x1da64ff8e67069d 0x1dc61188b8d0611)) (q (w 0x13a628a84e91d55 0x21d231bc63711c1 0x36623bcc8730b0a 0xf5c3a847858a3e) (w 0x1e1e0e2823e8ea3 0x1e3e40181ab1045 0x10de58783f5086d 0x1a623ccc8691e1d)))) (q (q (q (w 0x6ec2424125824a 0xed424684590faa 0x1234242479b8fea 0x21923d1c3b50f43) (w 0x6ec0e087d519de 0x24fa3d2c7a30346 0x85416b87a78376 0xc841918783074e)) (q (w 0x37f458c8e3109c2 0x1e6c43c87a510f6 0xed4246882f10de 0x364c43843218fea) (w 0xc346bd84e9048a 0x21ac14e821b10e6 0x2b045f385651672 0x12945f94323876a))) (q (q (w 0x1c3c0cd8529094e 0x72443a419b842a 0x20bc43788730336 0x66e28e887b10ce) (w 0x353c27381210bb9 0x1dd41d3819b044e 0x138427987830f26 0xc8c43d8dfd1632)) (q (w 0x21e419087f5076a 0x12546d7886c8243 0x6a40cdc3b5090a 0x21943fa8ba71022) (w 0x66c3fa41218242 0x4845d3845918ae 0x66e2698db28243 0xb9c0ee826306b1)))))) (q (q (q (q (q (w 0x484043432184b2 0x1d443bf88748243 0x15bc24a849d10da 0x20bc4378b49090a) (w 0x70443183b510ce 0xc8e43d81210fea 0x114c34b81c10e15 0xcf41da886908a2)) (q (w 0x48443187f50626 0xed40e0893e894b 0xc8e25283230fea 0x8aa233c37f08cd) (w 0x2cac274854f043e 0x1c2428a875510e2 0x14fc433886f13da 0x14fc1868cbd0457))) (q (q (w 0xe7c1c683b50ade 0x12945838872894b 0x21b41da856f07a2 0xe142018aa2894b) (w 0x2aac2b28467094a 0x128424e886d099a 0x121443d848d092a 0x218c1da88690f4e)) (q (w 0x1fd40dd80ff0242 0x2cac1f68cc48807 0x1dec5c38481045a 0xf5c3d98379159e) (w 0x21b443a84cd15fe 0x125424e83d11c8e 0x1cbc3ba887b091a 0x13cc3d384850ade)))) (q (q (q (w 0xed4433886f09c2 0x6ec19188650242 0x11441d786110fea 0x58a116c8690806) (w 0x130440841638946 0x348a201c34f0356 0x20443d9840904aa 0x10260d581bf09b2)) (q (w 0x15bc67283d70455 0x15e443982e50812 0x1dfc43a8aab0aca 0x125424e886d099a) (w 0x58c43d87990806 0x21e4270872f0ece 0x1f542298459075e 0x218c1918865045a))) (q (q (w 0x1fd41da88690242 0x48457b85448243 0x1254436848d099e 0x16345e441638fea) (w 0x13444ee422b99f2 0x5263d98dab0292 0x6fc4088aa50faa 0x12140d181ab0376)) (q (w 0x11a40b187f5076a 0x70401c8864845b 0x21b4092848510c6 0x1fd41da8163045a) (w 0x522092c121000a 0x6ac0df8811154a 0x1e9c49f87d50346 0x1c643fa83bb10da))))) (q (q (q (q (w 0x14092887b09fe 0x1eca090c3b50242 0x6fc408886500ee 0xed449f81ab0382) (w 0x48405b887b0fea 0x27442794121824a 0x1a5c58c41258776 0x4820a4c3b510f2)) (q (w 0x1f540d887a1023e 0x115c3ab411f876a 0x58e08f8121028a 0x44c43d82c11631) (w 0x117c05683a11a2e 0x2dc6468427079a 0xed42428483091a 0x21e40028121028a))) (q (q (w 0x16bc2468c8c845b 0x19a443a83a707da 0x21ec1388c2b1bfa 0x1ecc01c86a70652) (w 0x8b40db81b510ca 0x1e0c08f812110f2 0x58c279877509c2 0x11743ab4163876a)) (q (w 0x4840a2811f02c6 0x13242bc8872823f 0x8e461c86670c86 0x12141c7887b091a) (w 0x21940db89430f22 0x20bc4378c871b46 0x1cbc090886910ce 0xed427f872309c2)))) (w 0x2c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14362787926),(10,963870935370252352),(16,12802558351145194414111),(19,1116995523670524024),(23,37783101322564360976424992),(24,14362820694),(28,139102583791803),(29,414381199000682528),(30,117660295028871),(31,136904970133618),(35,6368961373795883989433495803322417),(37,284758249185828961997027688479),(38,4462669911486872350414054666436754),(41,1058442130035409035),(42,8892199939422901493913),(48,76171514199768713148555440),(49,1139543212648005808),(50,138554371612849),(51,16980476089),(52,1139531664285966486),(53,6899870500373311791134),(59,106113543618705),(62,62871263855890825760309384),(64,86448526531346436739768339),(67,174),(68,71939609455562241996939403),(69,12685074598),(70,1058448728514601114),(72,1581239),(75,37783396492972694723559456),(79,60479246696477),(81,116010826260627),(83,1040434330542137494),(84,36574286205931623916429337),(88,1085497817961980074),(99,1080966727188471920),(101,8296213649545309759541139105619982),(106,111829881547431942942285874),(111,15503646784),(112,7932816107058651807777),(114,1080992565912526906),(115,824242854582894678),(116,792347518684199853932508037176),(117,86441553675610017862246425),(119,1666451723256750181),(120,8338910223695510388850),(121,11437499272096421175334),(122,12987489698381862674464),(124,963870386419859607),(125,16174997705),(130,623997044324505297010971574448),(131,7822293273551221915784),(134,8338910223695779127410),(142,123615100178952994481725446),(143,4503237215339003446796996531634207),(144,977381185167450166),(146,517974436394754070),(154,1825580289944514897476308764278790),(157,8228112634874803667008),(158,1121496924475826326),(160,8855279414832968810608),(161,76472675203013759916572697),(164,614083850795632172990615937078),(165,28723519595),(166,126035128894303908177338399),(167,105563317084184),(169,193522167316512),(171,544999333968666649),(172,26125345419253054536899987026500122338348176130054),(175,76473708761184222754504909),(176,36574323076909468303720480),(177,22747039116377670734415202415121699183523623223302),(178,1040432681274695794),(180,139104060145778),(184,16712007869),(185,15503646887),(191,842269348190158881),(194,856757874586225719177164103711),(195,1139543212648267893),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,1949915),(200,76473561182717037260529778),(201,16644964585),(203,9003006521148272238706),(205,16174997679),(208,1085484072456175761),(210,10551929455767118389273),(211,8855419042361449373723),(214,122608432644129),(220,9187347831406973878305),(222,1121518915715006497),(228,9298244509318241591471),(229,8117283551094550700171),(231,136904768495730),(233,72846414577305448010981467),(240,1000367381956234640780901908562),(241,522480786076221490),(242,14352066846631714414598),(243,9150296712868308394014),(244,34456821090471478885957638),(245,9187460452737296728210),(246,1139547609687883890),(247,1819509227992186914),(249,9298244509318241452207),(250,7708108006276379231926934898696224),(251,1139547611030405303),(252,12619041175976788246600),(253,102816283861146),(256,102814874525843),(258,1441187618913386528),(260,495454789460115498),(261,58639839069350577887559794),(262,131957100691567),(263,105562780213273),(268,7674638256168789745799),(272,121510397894811),(273,129208119771250),(277,626472924403062540166361645250),(278,2765594611751641260296909787228755527373078560),(282,824257148300967960),(283,10551929459065653248025),(284,14315123812294747291714),(286,132506050748497),(287,83567246057496),(288,9298140903428879548448),(289,9335137998015013806255),(291,2547993),(292,8707921672960034070695),(297,10604380193),(299,9187347839653445312657),(300,136902151200928),(301,7121289977152964534296),(302,7708093147672062779698206438826010),(303,1020135438933372122257709858841),(304,9335174029558664405179),(310,12282388594),(316,1378133375436873746),(317,1378164161762451474),(318,1378164162030886930),(321,12550824050),(323,16712114290),(324,65893393987040002270527639),(325,102816619585650),(326,76171219038350534145310825),(327,1098981675721973874),(329,16443416690),(333,824242854582894622),(339,136902151200944),(345,846825948315760488369074667635),(346,103371201177208933120139334),(350,136904701403248),(351,16980549746),(359,123616354697175889837572121),(363,247607352773361932021327478808),(364,1540278906014588953),(367,134155586912370),(368,134154512908402),(375,9150404801458388541468),(377,66528037625912),(378,544997681681334304),(379,1139547611030438076),(380,76473450376141908490027165),(384,9150449853955188408377),(385,129208120270962),(386,117570803266390011985125382),(390,15705333875),(395,1058472918307430539),(397,1441187618644951072),(400,616552477171733823820425035928),(402,307039355139028683867243692060),(405,124258908258418),(417,616566985978696676300460892251),(418,1058448728514551943),(419,1135043460169924701),(420,8043618172539943247899),(421,1441187618913452064),(422,23622975520),(423,23623073824),(424,869290946021433483),(425,3914940843157395123115444261830678),(426,139104933027954),(430,206716307144760),(441,2332739578539273610330218300719136),(443,206716307046456),(444,14794739153262386675778),(446,10552541996447690915854),(453,194620672491619),(456,100615582826610),(461,9335174029561348718706),(462,139102986150002),(465,103670001262959565684015136),(466,1085494518286459016),(467,206716307144808),(468,117112149532786),(469,1486237360156401674),(470,130857454559334),(472,981902380739747955),(473,1071984270165958695),(474,119309226336310),(476,13651113095329869389874),(477,1540294300586926102),(479,111829918476942290041921591),(480,235859404840982),(481,1058470172212961421),(482,132506051018927),(483,208),(484,981904030141407378),(485,8458391237142673787398800298926106),(489,981902380672106611),(490,14315123807346273828881),(495,1878064273109434418),(497,1139532766213546011),(499,16175161503),(500,7890565457472423925014783756255249),(501,120410684416114),(505,103371201177185291740823574),(509,4612095881731566338080),(510,106115490013344),(511,1017936125695058034),(512,12470512453668838203410),(514,118211661160562),(515,846779546028187787),(517,16711606407),(518,13577312605488510992464),(519,1711436585663037532),(520,1711436585126035516),(521,981902380739747986),(522,13577312605488510992432),(523,981904029939548275),(524,23623073872),(527,136905641074802),(529,16617236399593237087901235419493253126),(535,72846562326917117671702722),(539,34759975013172765759062041),(540,37783211917445566571085856),(542,188022327492678),(543,188022327492630),(544,188022327394326),(545,1932092074401251350),(546,495413553277353998),(547,15436898419),(548,8117288054694178029595),(549,455617246871821255079104864282),(550,14497276054),(551,122060220809239),(552,1121515618656944322),(553,977399330331181209),(554,136904701657289),(561,136354006220952),(562,7626493056676983223124225614741570),(563,136354006147224),(565,188022327369750),(568,1558296054712647754),(569,1558296054712647706),(570,1693419988063002680),(571,1558295504352788506),(572,1099002568859426930),(573,1932107468168159302),(574,8486524694388450672815),(575,391857152744226838),(578,7382728736),(579,495426749027729430),(580,360305564456271894),(581,14698561690),(587,96722736381154319414001696),(588,4243246565351491977242),(598,136903292018802),(599,132506722107441),(604,138553297944777),(605,1139547611096924190),(606,15972311079),(607,1292655696991191072),(609,1540278906819895321),(610,414381199000338458),(611,4243192539750297124886),(612,12765628834200420605963),(613,3210048751038095417370),(621,495443792464633887),(622,193520221159456),(623,129208187412594),(624,3383406),(625,66528239009848),(626,579425459663488706753776508978),(628,4243246592293017018410),(629,1288059732078305294),(630,113652309244507547402813512),(631,8043622690983112835186),(632,3539054),(633,3440750),(634,7505070978810781734718419558088734),(636,3407982),(637,235851083300886),(639,3506286),(641,100617059246215),(644,108202919607636519910301769),(645,1080950779638833182),(647,4243161012353412366358),(656,495428397959561242),(657,495413553277386774),(658,299613227610234533880162254882),(659,132506722107568),(661,117570471193471488694116358),(662,13282160193960348811304),(663,127005338452103),(669,76171477306280565729444016),(672,869298093920854161),(673,4058675526977949220889),(675,1032479775976032704315389599826),(677,37783174879836731571675161),(680,5801393134317497642352485331558432),(681,391857152744218649),(682,9003029041347177382002),(685,136354408103966),(686,26296202859679909463449626),(687,136903694671986),(688,129758144053363),(692,124259378307186),(693,14020088509751536082989),(694,13577366650333441097805),(695,7382630432),(696,136904365793394),(697,614076294640189569001423519766),(702,4058693556219932827662),(703,1080990367291924544),(704,503638508511097502809358322311511610294306),(705,1053944579668435079),(709,71939609680712529705623574),(713,522480786076352594),(721,128655344197767),(722,60479314198560),(723,37783101327067960268169248),(725,1139527816330846322),(728,708149460796888289498378764314),(730,842274297670066290),(731,846779546565165170),(732,1597554),(733,6936818045460558168178),(734,239),(735,8892389110398929829942),(736,129758144094347),(738,4464580488031405129753),(740,1098993770350174322),(741,981904030141407387),(742,136903292051570),(744,9150670557826466250928),(745,1139547609688113266),(746,1035930730847658123),(751,1062978719843836079),(753,1925339),(754,11806208974138932191257),(755,60478978572310),(756,495431697165582368),(757,1139547609419415666),(761,8338910223695174844530),(763,8781699644807752048810),(764,12953297049),(765,1675407239156768852),(766,409875398537764893),(767,25233924197),(768,50029859676182),(769,1085497268340654256),(770,495445991957463066),(771,495428948319354906),(772,1139547611097399488),(774,1121531011081502914),(778,4243165518152532754454),(779,29233222134314315883381309761762851770956257607690),(780,495445992628543513),(781,15168151666),(782,1860102650419666975),(787,34759975013187610843996182),(790,56826525286096902824425371630515077126),(792,626471413024350528501232001138),(793,1139542662825082994),(794,14228668561),(795,1080992568060010586),(796,2515318406800869513226165156331552),(797,409872650027139101),(798,1540348728023146563),(802,66527836307512),(803,1059731987518848873676346228762),(804,1139543212648169648),(805,963870386419859479),(806,4058693556219932827670),(809,563013732679901276),(810,219),(811,4243161012350191116310),(812,2398346975798534291481),(813,9187564043224099520687),(814,96723215973969593341706272),(815,76472675203013759916769312),(816,58639839069354975934070898),(817,8782872670736649928469865226829846),(818,103366643630194),(819,14351864145614343323654),(821,14499438098204019736582),(822,1049458024551973016),(823,1747451633954258978),(824,122407096840672632358789126),(825,15089733908562725388294),(826,1842027226129039394),(827,3449143),(828,3481969),(829,1121528813870317682),(830,3547451),(831,9187577548526832779416),(832,14942425704639981224002),(833,71939609680712529638268950),(834,19948530483311984024567814),(837,3186967),(838,1116992773347090489),(840,3449113),(841,3514649),(842,3547417),(843,1116998272919207993),(844,4243246583495850123290),(845,1139539912099709043),(846,495431696897146912),(847,27808651550416138681237526),(850,16175030480),(852,1769969632091111458),(853,176477455400982),(854,1805998429110075426),(855,100617260572822),(856,16376160370),(857,72539681625894416395108392),(858,1053968771004096598),(859,139104932790425),(860,8855441560912429711393),(861,136903694753906),(862,11806208973589243486237),(863,1072112597870639041122626953241),(864,14094409842),(865,990912328907726963),(866,1058472918575865991),(867,3186995),(868,72846414743941933497237679),(870,309519769796358256334014242838),(871,9335169524304802873450),(873,1139531664957104285),(875,3547447),(876,193522435358749),(877,58034268926993647429484574),(878,3416379),(881,1693419988129865753),(882,842273745968218226),(883,15705358563),(885,7505085835300621971024521898885170),(887,360305564456271886),(889,3547457),(890,3187043),(891,76471716269595242729095282),(892,2515266406971510306941989988876316),(893,3187015),(894,14942313105852063088706),(895,15052993570294320398402),(896,139102986444914),(898,3318087),(899,136903694917816),(900,3187019),(901,495431697165647904),(902,3187027),(904,76170370127766995004031006),(905,869297544366383261),(907,76471716269600192276439154),(908,3514711),(910,3383643),(911,1292583126337929242),(912,34759827362673827502284822),(913,3514715),(915,26296202859679909463449614),(917,1441218405574606873),(918,124804368777350),(923,64475265903537215234865257122017591328),(924,80273610948675),(926,12282175635),(927,711649014735487006),(929,106115422830706),(930,3449191),(931,13023964301730452537376),(932,13320089508371789135944),(935,9335174030111171772610),(936,279804675123404140097837604898),(937,3416427),(940,14362001441),(941,1058472916428152946),(942,1139537162649354351),(943,4612231011163011743776),(944,136903694426226),(945,129208120131698),(946,4058576463180920520729),(948,589312352598942827406021623834),(949,131957100232815),(950,1053922586415644778),(951,3023201),(952,76473192157747074961719434),(953,3416435),(954,3449203),(956,1080992565644091446),(960,657604719695413264),(962,886401642377635723551718563878),(963,10201079841),(964,10551929453568162258970),(967,1053929184693141537),(968,68726859456544),(970,1135026963468754974),(971,391851652568793113),(974,1121528814205984976),(975,15052993575241854238749),(977,995414826874748960),(980,102816619372694),(981,86871620321313),(984,27808651527870649867649046),(986,11806479192865622130720),(987,1058472369222803631),(989,127005405601927),(997,193522435842080),(1017,95667981844513),(1024,1053968767111782428),(1053,563013731203121184),(1055,65289410557456870878118033),(1060,1540278906819895327),(1064,1139531664621789354),(1065,105563720646689),(1066,1693422187489157176),(1067,130857386663975),(1068,16107872400),(1071,11812593834),(1072,87971601784967),(1077,134705946517679),(1089,563013731270230048),(1127,1085473625619161241),(1128,544999332760715296),(1146,37783396492986990186659862),(1162,121510599205058),(1164,76473561182717035515445392),(1165,3383583),(1166,2629919),(1169,10551947470165694996502),(1170,708176663915671796788658446358),(1171,129207516110993),(1172,547231159739103878495264227476),(1174,3449209),(1175,105563720744993),(1176,1139513522008613021),(1177,1860034480363200537),(1178,1892571),(1181,3383607),(1182,1540294300586926150),(1184,544999331955408928),(1185,193519415730207),(1186,66528239034471),(1187,2892063),(1189,3088695),(1190,139102986404025),(1192,4612095886679368613917),(1195,1080950781651853342),(1196,8154397715624180719752),(1198,2028471242300489109506482273075206),(1199,66498631664601462463430801),(1200,76473450493254741261877436),(1202,563012083009781840),(1203,116562259886225),(1204,3547423),(1205,129205167055014),(1207,828762948495417479),(1208,1080983767806247005),(1211,1121528813870317752),(1212,4612231017210392805408),(1213,1058439931279917086),(1214,8458391268877788209022059355234330),(1215,886420383052296136777274245190),(1217,193521629995025),(1218,8043744286519219970071),(1219,159),(1220,130857454854339),(1221,139104932790456),(1222,34458075451054093767082002),(1223,11437526296992653131814),(1226,103371201321342812893478934),(1227,8781699644807752057007),(1228,1139543212648366288),(1230,1139543212849717474),(1231,3121505),(1232,1139513522008596634),(1233,5131994359914374330721875517505558),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,7896048723000072126550),(1240,873801142584434822),(1241,2892123),(1242,2842939),(1243,7084369466306188484638),(1244,981864992377716826),(1246,716156463526002742),(1247,1134987379708313724),(1249,837749804301860922),(1251,623994626362167588364314083495),(1252,139104932823197),(1255,16926990787607296603275286),(1256,3449175),(1257,8043645190834743615543),(1258,3210048738393644548118),(1259,3383639),(1260,3088727),(1261,2547999),(1262,819735405792378934),(1265,1040432131183337622),(1267,2892119),(1268,3416445),(1269,3514655),(1270,14315123807345938333762),(1271,215),(1272,1892567),(1278,103366643826827),(1279,414366903872913440),(1283,1818799),(1284,1085473625686343855),(1285,9297978728761042321440),(1287,9187523495984113320089),(1288,3416411),(1289,2842967),(1290,9298140884737181614110),(1291,86446239720617418101612566),(1292,8043618185727237677083),(1293,12765664862997775466522),(1296,6789122481387425939592),(1297,131956831969391),(1298,1080992564033478686),(1299,127558852468911),(1300,127005875364010),(1301,14899871919),(1302,8486484121853924925523),(1303,113648325319781065383968884),(1304,1135009371148263485),(1306,52896629638821512430960670),(1307,7084391984306607669281),(1308,130857387450534),(1309,1004405532986228875),(1311,113648177610725984444514394),(1313,9150670558927857172656),(1314,131957099716711),(1319,842274297670213779),(1321,138554573168849),(1324,3383667),(1325,9335043381186522202265),(1326,3039543),(1329,9298244511517399384240),(1330,12550873242),(1331,15973613727),(1332,139104396075101),(1335,1116998271308333089),(1337,9298275992726473170974),(1338,1949911),(1341,1071983718397427849),(1342,7969822190145430036630),(1343,9150449851754554531870),(1344,132505379938498),(1345,4612172451171568713757),(1346,309521584070553912365539541018),(1347,139104932823228),(1348,9150666030035837517881),(1349,14966013982),(1351,139104395952333),(1352,130853628108839),(1353,96718677800160054364004384),(1355,105563720712225),(1356,1139544862318485724),(1358,1116999922856960055),(1359,13651108582383788974135),(1360,8892389114248965783727),(1365,16980476124),(1366,11585073225236054728730),(1367,1035933478015516705),(1368,12550873258),(1370,9335137989766931824828),(1371,68723839270941),(1372,14429675667),(1373,139104396075234),(1374,130853629116465),(1375,68460353539465616126322581170297511968),(1377,995415378779332754),(1378,1396207697464320022),(1379,14020088508102268911676),(1380,138553096110173),(1381,11745444006),(1382,1135033556780425307),(1384,13577366650333239574576),(1385,869281599769935905),(1386,15503966416),(1387,7084252354570109820987),(1391,16712007896),(1393,589330491615012931864871952518),(1396,12953452704),(1397,73753367385587379451158592),(1400,9335151511563212128460),(1401,1693419987324641335),(1402,11437526291493953937430),(1404,873798944769122442),(1406,1139543207480066078),(1407,193521630052369),(1410,8486322015906839584791),(1411,15772377296),(1412,1139516820946133145),(1415,10551929440923711389721),(1417,702628066148712473),(1418,1121523313090437255),(1419,16980345017),(1420,563016481593212984),(1424,1292566082363932698),(1425,34760011924705550136483862),(1426,75263491412736369298186390),(1427,75264524673627467367858352),(1429,8634112154473641828406),(1430,14966718634),(1431,1058466323519602882),(1432,10671538203),(1434,9187564045425673109709),(1435,136128400686889749762659555718424179056646),(1438,10551803340134145040406),(1439,1974494),(1440,837755298839748666),(1443,111829881506892948957519927),(1445,999886538719543441),(1447,120409476554909),(1448,1121530462130888874),(1450,1544765462205054998),(1451,65889777961274712713953320),(1452,1135035763588415581),(1453,34760011924705550136696863),(1454,15975290227836303171606),(1455,819740900330266678),(1456,13960077471),(1457,60479314075673),(1459,1121523864255873177),(1460,16711819465),(1461,765698258651717771),(1462,1139516820946149533),(1463,16926990841650492131713038),(1465,106115422724249),(1466,981890282352779328),(1469,1035943925121343635),(1472,8191075032088930623623),(1473,16175055056),(1475,15503909072),(1476,16174686353),(1477,1121525515402305711),(1478,16980345011),(1479,16175161566),(1480,58639839069354975732777094),(1482,12765556771658043711519),(1484,307044495029306091031447011394),(1485,11437373169657520209951),(1486,12987070839973459787793),(1487,1053968767246000158),(1488,9150666055327894225096),(1489,8633945489401927565418),(1490,86871888756769),(1491,1433759),(1492,15772475614),(1497,10738720918),(1499,1585335795760980048),(1500,563012083009585200),(1503,86441553801710807428620317),(1504,136905574121665),(1507,16175128798),(1511,999887088878067851),(1512,106115422748825),(1515,15089909585234157207586),(1516,139101174235289),(1517,596759038729620380975490334752),(1518,106115489857689),(1520,10551947485558790660121),(1524,1486237360156401707),(1532,1139544860908806301),(1533,14698545327),(1534,544986136809275417),(1535,103674724075314191601696800),(1536,111829918476953286232129607),(1539,710650429112027053532928802841),(1540,968374537145409671),(1541,2535600817311215543840439949131810),(1543,626472924366164548418442690754),(1545,12765709898993713274909),(1546,139104396075228),(1550,1139532215182966941),(1553,1085498367583994057),(1554,7084261373319203307553),(1555,65893393987040002270527634),(1556,76473745668169972097417368),(1558,9335137974920840192145),(1561,116009685147786),(1563,136905372786883),(1564,6973711533054328791094),(1570,127005875372207),(1571,132506923581645),(1572,1135007167897362486),(1573,75264229494199840073744536),(1574,6715331001493094449206),(1575,12550750362),(1576,68723839205405),(1577,85772107784223),(1579,86871888822305),(1580,1058449279075721355),(1582,1058448728716075162),(1583,139104932790455),(1586,9298244509318174605513),(1590,106392593294463480296775710),(1592,138554573168861),(1593,9298240007917839073501),(1595,85772108693537),(1597,87421711761553),(1598,34760011924705551143452694),(1599,1139544862318362829),(1600,12282282134),(1601,1121528814340202722),(1603,1121515617918664857),(1606,8191345281055680061597),(1608,11806479192865622065184),(1609,139104932921527),(1610,139104597278907),(1611,139104932823227),(1612,1765467131706925062),(1615,12953452577),(1616,842273746773524627),(1618,136903694917815),(1619,102816619405466),(1622,123615100291544634567647238),(1624,10551785325185745502233),(1630,15571149026),(1632,9187582049927437025432),(1633,1139516820946133137),(1635,188571613405215),(1636,61816607172050968150277726847409750098),(1637,129204428857483),(1639,136903694426229),(1640,32039338462675541940101126),(1642,16443203738),(1643,9335137989217176010940),(1644,139103993299149),(1645,10551929453568162258958),(1648,15503908945),(1649,34759975013187609233186838),(1652,1058449279075868826),(1653,8781704123664878059658),(1654,130857387212905),(1657,76171514199766512648683714),(1660,9335137998014409965762),(1661,9298140900131283918875),(1662,136354006221005),(1663,86441553801713007995387935),(1664,1085496716839837871),(1665,869298093987979421),(1670,136905372786904),(1672,3357699279667662995482),(1674,990894733097410707),(1676,106115221422237),(1677,235302870851615),(1679,1117024664487215319),(1681,869295894964723857),(1683,15503966383),(1684,130853629149223),(1685,837753103238774817),(1691,132506923409578),(1693,873796744135131270),(1694,102816082509963),(1695,132502963740842),(1697,1040432681274695830),(1699,8781690634856698331270),(1700,981890282084319265),(1703,129207784399023),(1706,1826990),(1709,136904768413846),(1715,1071953480082710663),(1716,1004399485672153223),(1720,8633900477047703986206),(1725,1139516821147680944),(1730,1139544862318485692),(1731,188030850195478),(1735,1121528813870047398),(1737,127008761045158),(1738,1761455),(1740,108203104102101054196080678),(1741,127008761110703),(1742,1058472916629209118),(1746,86871082803233),(1748,119311374590104),(1749,999886538719502471),(1751,1794223),(1752,7896012694752607789190),(1754,101167351980179),(1759,75264635363083714307678358),(1760,864776894657339417),(1761,127005405601958),(1762,1135035764393869423),(1767,81),(1769,132504104591520),(1773,9298122849998177460310),(1779,128103306305670),(1780,16175177961),(1782,1053968769125048378),(1783,1053968771272532058),(1789,7121289990348647784615),(1790,9150404784419448447030),(1792,129205167063215),(1794,16913400045),(1795,132502896590993),(1797,842273747042017419),(1799,129207516135599),(1801,102816686727318),(1805,1080990366889271354),(1806,222),(1807,981871590654828571),(1809,102816686727334),(1812,842274297670353043),(1813,1040432681274720431),(1816,4612231017211601059900),(1817,193521630044177),(1819,1040418382992457758),(1820,11437499272096421175318),(1821,139100771729562),(1823,7674696811760307019912),(1824,101167352037523),(1827,139104932995265),(1828,8855473063568490938479),(1832,56825306493165181198278795),(1833,963870386016215063),(1834,129207784300683),(1836,56825306493165181198278796),(1837,66498447197151379519078544),(1838,66527836110880),(1839,8781704123664945242247),(1842,7896044219949998620695),(1844,11437373169657520111647),(1847,123616354697178089867509794),(1849,5111707026057354508643886771110033),(1850,1053968769527701568),(1851,8634112134683976319087),(1852,869298093920878737),(1857,15053106169082238533698),(1862,127247965928137889474297878),(1864,4462635250374771957349532291989648),(1865,103366643630227),(1868,132505111232617),(1874,1022419930287661190),(1875,12765561280206010277919),(1876,27808651527885493341773846),(1878,1053947873034772511),(1879,981890282486972449),(1881,1053921484755968033),(1882,1053947876525031457),(1885,122609908531286),(1886,7158178969948368552070),(1887,1053947876122378273),(1888,1121530463808970936),(1891,1085498363825406097),(1894,7121289985399704453153),(1896,127008761045127),(1898,819741997962543137),(1899,1085473625686270105),(1901,122607359090858),(1907,1292580927314640918),(1910,963857191877664907),(1915,1896143544348319799),(1916,66527836209232),(1931,194069641347094),(1934,12765664863547799822362),(1935,1540278906819698713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2241822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b40c580451435 0x12141c782390cce 0x49406480cd1cba 0xc8e27f872313d6) (w 0x124c1e6c03910f5 0xc8c0db818510ca 0x1c8c15a816310f2 0x13fc06680c90e32)) (q (w 0x21bc00283f5024a 0x20441da8867105e 0x2dcc432416390da 0x1d2201c121036e) (w 0x1ecc02c81810222 0x30e454788751c66 0x121443d83d1091a 0x269c20187911cba))) (q (q (w 0x114c22c887909fe 0x4841da886902c6 0x119a02cc86d1022 0xe6403a4111992e) (w 0x60421983850742 0x484088833110d2 0x5ac14a83088733 0x113c29143a18662)) (q (w 0x105c1d0817d0236 0x118c1cc83311a2a 0xed43ea81b1023e 0x11420bec48d0242) (w 0x21a4246817d0222 0x21b43ea8619000a 0x6c424283b5023e 0x325a088c3b50faa)))) (q (q (q (w 0x396a0bec451096e 0x119c3d186410542 0x21a4198811102fa 0x186400281b10242) (w 0xed408f886d0faa 0x1643ea81b11416 0x20441da811f10da 0x2194175835a80b3)) (q (w 0x4460d881b70faa 0x6dc088833310c9 0x44640881210f46 0xe9c10a831905ad) (w 0x21bc6fe8b191c62 0x47e43c83b5105e 0x21b422b81850009 0x47c43d84b3183a))) (q (q (w 0x1c8c0d881b70faa 0x13fc24287830e32 0x21a4246811109c2 0x218c4088121076a) (w 0x17b4320411180b2 0xcdc1ad82c109c6 0x2c641608d18823f 0x484432811f10f6)) (q (w 0xc20bec3b510f2 0x164c0fc84e71a3e 0x19d438186ff083a 0x21c410283110d52) (w 0x21bc43a89450b66 0x1ba44318867105e 0xedc27f871909c2 0xb441c983b5090a))))) (q (q (q (q (w 0x8120c2c8790c26 0xf5c3a886ff1cde 0x4bc1f1886c842b 0xa8610e83110c0e) (w 0xc44f8815f08a5 0xe3c23482b50b22 0x19d439486ff0952 0x2a6443982a10d5a)) (q (w 0x17bc43d821510ea 0x1a5c16885ed0be2 0x20bc4378377074e 0x4840ae886910ce) (w 0x1e0c374887910c6 0xf4419e84ff0e32 0x1cbc4a18485076e 0x20440db83b509c2))) (q (q (w 0xc445eb869c82bf 0x17c40b086130dfe 0x164c4cc8b2a82c3 0x13b420e887b09fa) (w 0x19d43a586ff1d06 0x219c417886f0d52 0x16841da84e10f06 0xc4425782048543)) (q (w 0x138c16881850542 0x57c28e839302c2 0x250c24283d1076e 0x1ba4397817d036e) (w 0x20bc437887909c2 0x218c40883b510ce 0x1fd2088c11100b2 0x1504423415f8376)))) (q (q (q (w 0x1ecc3fa817d866e 0x7140e181bb10ca 0x68c5ec42a18faa 0xb5e0e088650542) (w 0x71c18cc5f910c9 0xe6616b87f50542 0x20fa0cecc4d0339 0x6745c080dd02da)) (q (w 0x2e0206ec869183a 0x15c4de416d92b2 0x6721d0c19900ea 0xd406e891502da) (w 0x37626b8869183a 0x3b54432833717b9 0x1fd41cc87b301ba 0x3760d182a105ae))) (q (q (w 0x5b676a817d10c9 0x21a40bec0b512cd 0xa8419c81808543 0x15c4de819e8303) (w 0x253408941818302 0x15c0b5816f137a 0x5be0c080750742 0x6060198c4d14b5)) (q (w 0x296c0ca8b171441 0x68c0b6818102de 0x2f64432416d81ba 0x68c0b687f50382) (w 0x5b40af87d482db 0x1b4c0e2886482bf 0x57c0b687d501ba 0x3740d8881081bb)))))) (q (q (q (q (q (w 0x219206ec16d0faa 0xe643d9415f838e 0x98c57440dd81ba 0x211a0b7cd5502db) (w 0xb94691818184c6 0x6fc3d981ab1022 0x6563fa81bb0faa 0x1fd40ca81c110c9)) (q (w 0x3b540c08864832b 0x2cc0d18113137a 0x68c03a807b00ae 0x2e0476a4075832a) (w 0x2b41ab89dd10ca 0x15c0d1817702d6 0xd7c4324177832a 0x5dc08989bd1daa))) (q (q (w 0x1b40ca80570346 0x3b540e589bc82ef 0x24544af833310ca 0x68c43481190226) (w 0x5dc039817d032a 0x6540d1886900ea 0x43c5a58ed480e7 0x1cc172886500e6)) (q (w 0x5ac5c089dc80eb 0x68c4de8115015a 0x3b540ca805700ea 0x43e03982e510ca) (w 0x219476a8bcf1379 0x1cc0ca81a305ca 0x43c434810680e7 0x68c0398115016a)))) (q (q (q (w 0x3b52039c19500ea 0x68c1998865033a 0x1d60398033032a 0x6640848e511379) (w 0xcc0ca81a3189a 0xc62019c07500e6 0x65401980739daa 0x1d617289288067)) (q (w 0xb940ca81a31a31 0xce01987b302be 0xcc0ca84d700e5 0x1ce13882e08067) (w 0x340a05ac30308f1 0x219440881078666 0x1f540ca81c50362 0x6043d941098066))) (q (q (w 0x1f540e288650386 0x1932084c1090066 0x43e08488110c96 0x192a089cce9108d) (w 0x21c208ac0b7089a 0x161c4238d4f0606 0x353a0afc8750ef2 0xca4332416b8606)) (q (w 0x5f61f283c682ef 0x1fdc44285fd1025 0xdda0c0c2a5000a 0x3c61241958a3a) (w 0x3b1c6aa41998016 0xf1a0e1c3cf033b 0x214c00884b50342 0x1d60088074838f))))) (q (q (q (q (w 0x16c05681790132 0x71c19b8c2d0f56 0x26600681a3096e 0x6841c2803500f9) (w 0x2d6c170407d84d2 0x2743fe80390fee 0x440048d3b01b6 0x2bc03a40ad801a)) (q (w 0x10d425587ff015a 0x44246805d00fa 0xef42e840ad801a 0x9a4723837f0af6) (w 0x315c0d580ac838f 0x3740d18ba5038e 0x2b604c892f0122 0xe40c08b2305c1))) (q (q (w 0x2dc69d80db0eb2 0x10d42558075103a 0x315c03e80af0852 0x71c02e80ad0fe2) (w 0x24bc5d2809101ba 0x24008800d0132 0xd5a004c48d0346 0x9a462b82e5066a)) (q (w 0x17649781a3174a 0x1e0203ace79010d 0x2cc0bc407d836a 0x68c0ad807500b6) (w 0xcdc25b84b30012 0x3f202dc05d16e6 0xe14059892901f6 0x16c003800f05ca)))) (q (q (q (w 0x12dc25a80090346 0x21a007c09100ba 0x17402dc3371d9a 0x68c03d400f801e) (w 0x2e244298a97006a 0xe1442981a110a6 0x12d425b80090332 0x94a004c00f00ba)) (q (w 0xcdc0d1880f1cf2 0x314c02d8a96801f 0x261c3e740358306 0x340c132808680b7) (w 0x2d5202ec3370012 0x2db413983bb0582 0xe4412888d11c6 0xeec4c187be80f7))) (q (q (w 0x1b5404cc719134e 0xd6c1608d2b1c72 0x68c03d80871cf2 0x3740628039066e) (w 0x16c02e87590122 0x265202ec0350966 0x46c63d407b838a 0x83c6a483f508e6)) (q (w 0x16c03d87151422 0x123425980350eb2 0x2eca02dc05d152e 0x2a5c0d1805b016e) (w 0x18d4107405b80ba 0x17625a814f112e 0x67a03ac33700e9 0x1d426a81a301c2))))))) (q (q (q (q (q (q (w 0x13545e781a300b6 0xd4007805b0346 0x53c0e2805c801f 0x7146e0400f801e) (w 0x1fca01ac00f029e 0x3c0d183351cf2 0x3e0078c77006a 0x12e201ac5ed00e5)) (q (w 0x163448a842f1332 0x37f414683a680b7 0x18a4434845110f2 0x1761da84f3125a) (w 0x15ba039c74d09d9 0x1d61da810907a2 0xeaa03dc4cf15aa 0x2cac274854f043e))) (q (q (w 0x3234431807b10e2 0x11a40908385084e 0x2cbc4398567099e 0x13e43a9848d10d2) (w 0x126c1eb89ed0e12 0x4242b78485076e 0x1ee433886f076a 0x2cac2748be90a9d)) (q (w 0x1c242b3887310e2 0x115467989ed10ea 0x219c4378381071a 0xc34439862910d2) (w 0x1ec3528874815b 0xedc03a8b2f015a 0x21a427c87530ade 0x1e4443684850936)))) (q (q (q (w 0x144a03dc109076a 0x21a467c8531061a 0x2b603d859b10f6 0x2be1868455181d) (w 0x36e30c8a671021 0x2bc06ecb2f10da 0x123403a859b015a 0x321c3ea8451000a)) (q (w 0x121403d887b10d2 0x372056c3b50212 0x114400280750b2e 0xed44348c870faa) (w 0x141da80da815f 0x21a464387d508a2 0xfc4210859281b7 0x1bf41fa81e081bb))) (q (q (w 0x2bc59580dd0df2 0x574433886f07ae 0x15bc24283b70242 0xed427987750212) (w 0x21a422880050c22 0x1422057c0ad00f6 0x37437c80e18726 0x164467c80db1656)) (q (w 0x2b443880af10ea 0x1144002807b10f6 0x574434886710de 0x12141db80750242) (w 0x13cc3a281090ade 0x15ac13c407b876a 0x17741d383f90a4a 0x1bf46fe86cb0b26))))) (q (q (q (q (w 0x2cac06e80e10df2 0x219c417886f10e2 0x12141db812102ba 0x1d1449681090ade) (w 0x13e44f484f30eea 0x2b64398879076a 0x14057c3f503f1 0x1ca06dc4fd170e)) (q (w 0x219c43786811bfa 0x1d24276407390f2 0x36a06ec421083a 0x37437c89ed0df6) (w 0x27441db8b87000a 0x13cc2b78075125a 0x21bc27e8629090a 0x5741da810910ce))) (q (q (w 0x1ca06dc5a10242 0x21ec24284f3125a 0x42427e85a101b6 0x32f2039c879076a) (w 0xe9c597851d061a 0x21a43c88dfd10da 0xed4279892d0212 0xe9a06dc07b10f2)) (q (w 0x133c1168421030a 0x219c437886d0df2 0xedc279892d02ba 0x47c43282f507ae) (w 0xf6c3d9846303aa 0x123443d81210ade 0x21d443c83b5090a 0x1bec05740dd8212)))) (q (q (q (w 0x21bc00280dd0472 0x13cc4e8848510ce 0xed4084856f07ae 0x1ec06d8ce110ea) (w 0xed408484fd0ade 0xce466b886c81bb 0xe3c5c38005127a 0x274443d8073071a)) (q (w 0x1d403d80db01ba 0x21a408484f30ade 0x24c2039c121076a 0x36e2468121171a) (w 0x87413b813105fd 0x1bf434581ef01a6 0x8c1c788730472 0x21d4092893d19f2))) (q (q (w 0xb442298215000a 0x20bc437869705a6 0x123c2b7886910ce 0x1b7427989d10922) (w 0x21e427086e909f2 0x21ec06d88630306 0x424242807b0f22 0x34e432886d076a)) (q (w 0x1914271839302c1 0x20bc437886501a6 0x21e4248856f10ce 0x1e4443d80db10c6) (w 0xed4084848500f6 0x73408f40d390da 0x1214246812101a6 0x1e4443d807b10f2)))))) (q (q (q (q (q (w 0x34e08483b510da 0xf6c43a84d31705 0x75c0ec84630f66 0x1d42b78121023e) (w 0x1ec43c8485091a 0xed4436879110f6 0xc8c15a40db8212 0xe4c0b0832481bb)) (q (w 0x191427182130476 0x1f5434b865d0e56 0x219406e800508a6 0x21e4069881101b6) (w 0x1e4424889d10dd2 0x13cc270856f00f6 0x20bc437886d090a 0xed4434810910ce))) (q (q (w 0x1be2069c12102ba 0x1a5c23a86450726 0x574433886f0292 0xedc279892d0242) (w 0xed408484850ade 0x10742c940db90f2 0x2cac02e86f90842 0x21d40398591165e)) (q (w 0x7643d983db07b2 0x1334229811101b6 0x574434886710de 0x1d406984690242) (w 0x12142b783b700f6 0x2b202ec3b50212 0x14039c073165e 0x34c234886900ba)))) (q (q (q (w 0x21a4039405d80f6 0x1403d80d308d2 0x36a039c86908a6 0x1ec02e8073169e) (w 0x17606984690242 0xe0c1bf8d9508c1 0x21d2039c84700ba 0x33f42b783db0336)) (q (w 0x211c02e83b50212 0x58c25886c280eb 0x7543d9807508b2 0x1ce02e812100e6) (w 0xdfc23084cf02c5 0x1cc02c805d0706 0x166039805909a6 0x15bc1e88bfb108d))) (q (q (w 0x286a039c3b50212 0x8c06489ed060a 0x15f4247812f071e 0x1cc43682b5024a) (w 0x13e42b789d11422 0x21bc002848509e6 0xed40848867105e 0x218c408805d075e)) (q (w 0x824439402380b2 0x11dc26989270bb2 0x10c02287b305fe 0x284436e812f00be) (w 0x10e084857d09f2 0x10c33383d50d09 0x193424780bd0172 0x21bc242856f0afa))))) (q (q (q (q (w 0x1f540848867105e 0x164431802308b2 0x10e1da805d1022 0x10c4368daf108d) (w 0xf44515884680b3 0x134c08483b50ade 0x2e9c02e805919fa 0x15c0094059908e)) (q (w 0x176133821900f2 0xd0410d8d290555 0x13cc33b8aad0932 0x1ce13984f90dba) (w 0x2c6203ac4270761 0x49447488e7059a 0x29745a3407b818a 0x14f41d640ad81e6))) (q (q (w 0x178205cc64f06f6 0x1bcc52c834b05e2 0xec39d872f0a92 0x12141a784c506e6) (w 0x89c18640bd87ea 0x144c5c5830c81a7 0xc442c040db8c9e 0x3864f3815281bb)) (q (w 0x17207dc9b309b9 0x25f43fa411187a2 0x12345a084951592 0xd3a08fc4f90d32) (w 0xfd42614121934e 0xb1c1a5414993a6 0x14bc0698ed082c3 0x58e29a8ade81a7)))) (q (q (q (w 0x5e65188ad71151 0x616379879303e9 0x161456389e909f1 0x5844d4834e8337) (w 0x686160844a833f 0x2ff20dac2c705e9 0x7164158795062a 0x20a40f388131346)) (q (w 0x1f3c3c3840b007a 0x20541f680b701ee 0x133c561881b0122 0x44449741c7813a) (w 0x1f2c5db81a310a6 0x35c416d82b88223 0x4444158a99171a 0x1c6439784ff0a16))) (q (q (w 0x206c048843f13ae 0xf4c21581c71aaa 0x133c5458ac30826 0x2741f6836b016e) (w 0x27641bb41119c3a 0x79c17a41c7887e 0x27bc08841cb9052 0x248c097871e8223)) (q (w 0xf42f185a283c3 0x7d64f7809d01ee 0xdac0fa80e30025 0x1aac18d41f5813a) (w 0x95413682b90582 0xf4018808704a2 0x30cc1f680b701ee 0x16f404e83d3002a)))))))) (q (q (q (q (q (q (q (w 0x17ca107c9ef03ea 0x83c071872d1a76 0x2741b581f507a6 0x27400a81b713de) (w 0x462071c9ef0222 0x1be037811185b6 0x332c04486e701e1 0x3bb46aa864f00de)) (q (w 0x1bc01b811080df 0x10b41c083c9000e 0x3bb404e83d30826 0x14a01bc0e313de) (w 0xa8c373817502ce 0x77c0b2826d01e2 0x1b9c2f940538122 0x9446658c45056e))) (q (q (w 0xdc085805300e2 0x104c215842d078e 0x3554327809d07a6 0x387407189ef1dda) (w 0x110c27f40378caa 0x1be0db88a280a7 0x2260bc8a3110f9 0x237a071c0e1087d)) (q (w 0x104a085c8e30b0e 0x44604e865510b2 0x46635189d1087d 0x38c0b3c925114d) (w 0x171c30f80e38232 0x99442983c707a2 0xd142c880b71ace 0xf2400283ed010e)))) (q (q (q (w 0x1954209842b0222 0x46601b809d01fa 0x14640bac6e707fd 0x35546b48ceb0b8e) (w 0xa40038b3f078e 0x3f408881190b22 0x27432a83d3006e 0xa42c881c28223)) (q (w 0x5e6663843e8233 0x5d6003817519d5 0x1c4071817b125d 0x98c1e383d100da) (w 0xd140ad8d550ec2 0x1d8429e851902ea 0x16f41e78d551ad2 0xe0421681110232))) (q (q (w 0xf24561841307a6 0x3e400380290caa 0xfb405b80fd000a 0x1e4f78037013a) (w 0xa643681e110c5 0x1e0438ba7000d 0xf6c568876f1739 0x20f45ac8372806f)) (q (w 0x2bd2036c8e11172 0x1841034071818a 0xb82030c0911c8e 0x9c40fd409d8bda) (w 0x1eec10540e39736 0xc6c187825501fb 0x38c49d86e90696 0x1af448e8b3c81c7))))) (q (q (q (q (w 0x40a088c1a9019e 0x4661db8101166e 0x26dc0f3850315c5 0xb043088819102a) (w 0x289401683a482b7 0x1cbc34a84e10206 0x1474513864b0e76 0x1ccc49687cf06ee)) (q (w 0xb639784e1173e 0x14cc51382cd1021 0x13845128b9f005a 0x962016c7cf0e5e) (w 0x17dc5e0417583ba 0x353c4358743088e 0x19e4568882312f6 0x9844158c6d0e6a))) (q (q (w 0x76c12a882512ae 0xc9c12c83591412 0x204c40c859f05d6 0xc9c2a0832082f7) (w 0x208c0a28ce88353 0x20842c38bb90e22 0x34c75241459056 0x208c71b8d4f19d2)) (q (w 0x255c41581451772 0x28241308255104a 0x20640ba82e706b2 0x5ec0d4832702fe) (w 0x1ac6d241459026 0x123464b879480d7 0x22ac0678d8682eb 0xb0406281c682f7)))) (q (q (q (w 0x7cc50487db0a3a 0x21341328327119e 0x2f1c26980391156 0x21320bfc53f06ce) (w 0x231472385310392 0x34420bfc53f02fe 0x205c45788ab025e 0xd8c26b893509a6)) (q (w 0x5fc43f836706ca 0x6fc070843c82ff 0xf441f288c50f72 0x1fec12883c500c2) (w 0x9941b38363020e 0x33c11e847e81c3 0x9941b18ae90346 0x22aa070c0e1102e))) (q (q (w 0x1eec2c780e113e2 0x14fc043817f04ca 0x41e4c3881681c3 0x179411b82f11735) (w 0x176c332417f858a 0x2fe43c485ed0236 0x1fec4b487730662 0x1c6c38a887f1192)) (q (w 0x7842468493092a 0x33c34f81b708d6 0x134c40b88af1156 0x225470e84d7099e) (w 0xda41b2836301c2 0x23404340e186ce 0x1e2443f87fb0236 0x38445c8cff177e)))))) (q (q (q (q (q (w 0x1c6c4b484cf115e 0x134c45580cf08d6 0x1fec2fc87da811b 0x6dc0d581b1112a) (w 0xc3c031408d811a 0xb1c18d816104aa 0x2360468bc681c3 0x2a7a0d4c6630e35)) (q (w 0x2e520e1c36706d2 0x21320eec36706ca 0x23408341e7974e 0x7740c788ae811b) (w 0x205c2c6896b10fe 0x1b5c5088e6903e2 0x33c6c3871b0e2a 0x29d445583e7102e))) (q (q (w 0x2cc440b41078b1a 0xd9c1b281dd08ee 0x41e083884c83bb 0x89c69b8361141d) (w 0x111c20f862283e7 0x2c429b85df070a 0x1f6c64381f3044e 0x225416382c5118a)) (q (w 0x89c69b8e0104ca 0xb040468361109a 0x1c1c1c240b1820e 0xb0431281f38a6e) (w 0x7d61b08c87020e 0x1fec4a88b07115d 0x34fc46481d70436 0x2254132864906be)))) (q (q (q (w 0xd940fa88c5058e 0x2c443f81070582 0x159454188c883f7 0x1fec1328a43066a) (w 0x28241af81a303ae 0x2314163889504ca 0x41c160858d011a 0x7d41e880b110fe)) (q (w 0x178c45741d783f6 0x86c19987fb12a2 0x21fc2c68365049e 0x1d3c13288c91412) (w 0xb3416288c5112a 0xb041b081d70fb6 0x782083c0b1020e 0x6cc45788ab019e))) (q (q (w 0x133c26988950f72 0x383c1328267102e 0xf742bb860316c2 0x21fc1b38365020e) (w 0x2b2a058c84d0162 0x1d1410d850d03e2 0xd941b184f30412 0x2c445c858906d2)) (q (w 0x236426808d116a 0x14a058cd951099 0x22ac0f38817019e 0x161c1b383630162) (w 0x14e04688bd116a 0x2ea2058c17b102d 0x284c0bd410789ae 0x2ea445c41b383ba))))) (q (q (q (q (w 0x14c04688bd0b0a 0x1c5450881dc83af 0x10141f5817b115e 0x134c0d941f5800e) (w 0x122c0eb809b115e 0x41c40b81f50656 0x3b4472a87390eb6 0x22e4029884d0606)) (q (w 0x70c04688bd0b0a 0x286a04dc4ff0eee 0x22bc455817b1426 0x51c0a88ab9102e) (w 0x9c462e811b06ca 0x1ddc029816b0bc2 0x161445c836706d2 0x21fc04688bd09fe))) (q (q (w 0x3812083c84d0136 0x41c39c85c1065e 0x14bc2f08271060e 0x26c43f822702d6) (w 0x1ddc27f85851172 0x23445e836706d2 0x2c2046c84d00a6 0x213402989f1174e)) (q (w 0x1fea029c08d0e32 0x124c24a88c9073a 0x23632a88af091a 0xd9438a8a1108e1) (w 0xd8c046862d06ce 0x441a88b306e2 0x1954457836f0006 0xe2b485548003)))) (q (q (q (w 0x21346ca80011155 0xda41ef84f88003 0x22aa046c00106ce 0x26e1b38363087a) (w 0x22e42c38b8f1179 0x22ba058c8b50b12 0x2c426784d30c7a 0x125c43f41078002)) (q (w 0xaec45782c103ba 0x79c40b81b7099e 0x14c4338091112a 0x1dcc2f082710162) (w 0x1c6c38a86f31422 0x41b38369020e 0x22d442685891172 0x21fc12188c8820f))) (q (q (w 0x22ac0f08c7d0926 0x2c426784d3115e 0x22e44268107016e 0xd8c2c38589117a) (w 0x205c0db836706ca 0x219c048889503ce 0x422388b500a6 0x9c43a2897e8163)) (q (w 0x21fa083c08d09e6 0x1a7417882c11c46 0x225440b81b70bd2 0x1d1428681f1011a) (w 0x219c04881e709e6 0xd8c1b480b100a6 0x82445c408d916a 0x94412585990436))))))) (q (q (q (q (q (q (w 0x7c40468255109a 0x13cc29187450a1a 0x6dc1b4836506c6 0x24444a81e7102e) (w 0x2c445a805310ce 0x22d40588107016e 0x14c433836906c6 0x2c662c8b90811b)) (q (w 0x14fc083c30d1b35 0x213402988670002 0x365404d4147811a 0x9c42f087770e32) (w 0x2134000836706d2 0x1bcc55e831a8003 0x3b418b873882a3 0x54438d809b1812))) (q (q (w 0x44f18e2b0582 0x22540f38817036e 0x14c43381fd0122 0x22e4046884d0b3a) (w 0x7f46404001828e 0x2362ca8d4680a7 0x13e028804f1cb1 0x22a42328355114d)) (q (w 0x14041f7849115d6 0x10fc1a787cb071e 0x22644ea89950912 0x134c49689d10e5e) (w 0x39d42bf86a31236 0x226c097864d1246 0x3a4a028c001113e 0x24741a5409b865a)))) (q (q (q (w 0xcb42db40ed8312 0x31e063888c828f 0x313a0bdc32f00c5 0x1b8c40841b3844e) (w 0x1e0c007809114e6 0x2d8c2708485102a 0x3e24688290f9e 0x1b041e48b7b04a1)) (q (w 0x193c17383590d76 0x387c5908a168387 0x2c840c441d785da 0x7861d4838483bb) (w 0x1b0431185370792 0x79e143829902e2 0x6620fac95d087d 0x134c00141fb8022))) (q (q (w 0x81e3e5887a8007 0x124c3e5899f081d 0x83e0f88abc8413 0x4248848f1731) (w 0xddc10ac3930427 0x23cc517834f069a 0x3af210cc61101fe 0x216a10ec30b0136)) (q (w 0xcb433040c7818e 0x5941608150845b 0x1cec327808703fa 0x17b400385c8846f) (w 0x37c3c38236847b 0x124c06f8787069e 0x6860d0870a846f 0x6ca125c1db04ad))))) (q (q (q (q (w 0x62212bc7890236 0x21a12cc2ad13b6 0xfa41ea4261892e 0x251c1a742698002) (w 0x9e64a5835c84ef 0x84a146cd9b010d 0x1cbc1ae834f0f96 0x1a8c48d838f125a)) (q (w 0x33c3c484cb0912 0x228c54481b70427 0xa86484887511da 0xddc1a787cb0429) (w 0x246c496872f06ba 0x8560c484890d46 0xc3c19b86591145 0x1f2c246890b03da))) (q (q (w 0x246c402872f069e 0x6c405f81890c02 0xb5e0008672856f 0xde2182c0010df1) (w 0x437e43078002 0xc6600089ec862f 0x199a190c0010dfd 0x433543258002)) (q (w 0xd0600083728657 0x32b21a2c0011815 0x423243558002 0x476000811c86bf) (w 0x14aa1b0c0011d05 0x43cf43638002 0x4d6000813486cb 0x19c20f4c00103d1)))) (q (q (q (w 0x431c43678002 0xdbe000842286d3 0x185a065c0010195 0x434243718002) (w 0xde6000875086e7 0x8e20acc00102b1 0x419142398002 0x2f600080bc8647)) (q (w 0x622000c0010231 0x9c415641198236 0x138c01a848686ff 0xe061768030806b) (w 0xffa1c1c9ab0061 0x60c1a4439989a6 0xe862c689608693 0x6421d2c5850f09))) (q (q (w 0x2a843734191857e 0xeb626986308757 0x2b8a04fc1ab013d 0x193c0ce41ab8b2e) (w 0xebe04886c8833b 0xec60678ee70f11 0x1de21deca7f0db5 0x200a1e2ca25019e)) (q (w 0xb3400043d38b0a 0x9d4192831887ab 0x21a13ac2ad08ea 0x28c1e443d984c6) (w 0x133c2af84ad05ba 0xf7e2cc865109a6 0x154435189d10775 0x111c05b81af1a9e)))))) (q (q (q (q (q (w 0x38ac15d87ef1056 0x22a4140873d1b6a 0x6be46d88e90122 0x8a472a8a29088d) (w 0xf9e0fe8d8e87c7 0x4a1f4c3e307bd 0x133c0d783e90816 0xb7426988cb07be)) (q (w 0x16d42dd82ba87bf 0x175c27d43e98516 0x3140ab848709fe 0xedc4ae4157859a) (w 0x1214020801f071e 0x6c42758789069a 0x10fc4f584e10e5e 0xfae27f8719018a))) (q (q (w 0xb1c1ae85d70559 0x188c0b1860c87f3 0x9ba0b1cc8705d2 0xff21ffc22916d6) (w 0x5621fec7130652 0x40c04084410036 0x1b5434989eb0e32 0x4d200dc0bf1736)) (q (w 0x1040818081002e 0x5c248836e8103 0x4041a7834d072a 0x1b5434989a70206) (w 0x2dbc15682590082 0x209ac0bf0362 0xd3c1a68017025a 0x269c081818909d6)))) (q (q (q (w 0x2fc0d8869313d6 0x12442eb84c4802f 0xc94183827d025a 0x2ac34386890d8e) (w 0xe5c00c8083084a 0x20e0d881030202 0x12441c9827503d1 0xd3c1a6812d003a)) (q (w 0x246c39d818909d6 0xabc041868f0d2a 0x1e2c36a86e306ee 0x6c405f8135002e) (w 0x246c49180c68107 0x31a05fc1b10d1e 0x1aca063c825025e 0x8ec1088491091e))) (q (q (w 0x1ba4397831b069e 0x62407683951236 0x2fc08180c70912 0x24445188250362) (w 0x2a5c0b687aa817f 0x21c07f81a3174e 0x261c2fc87aa818f 0x3fc4c38ba481ff)) (q (w 0x3fc4c3885281ff 0x1be037882481ff 0x56643e81b71025 0x6c641581b71151) (w 0x4a0f4c2270119 0x124c30a42118b72 0x4bc24588b084eb 0x1b4436e82ff0236))))) (q (q (q (q (w 0x135c39f80cf0562 0x86c6c981f11a4e 0x9cc009836b0e5a 0xa944e189dd0422) (w 0x236046823284fb 0x23413e89f10061 0x3c72046c72d054a 0x21a2119c2fd136a)) (q (w 0x4c396808d051a 0x9f6396828c811b 0xcbc61b81e905ed 0x80c29e851685ef) (w 0x80e1138595133a 0x234217ec72d1741 0x242f68d7b153a 0x2aac31f8067091a))) (q (q (w 0x262428d82451bd2 0x231c19789dd05fa 0xbdc101822f0b3a 0x1cb4009837b04fa) (w 0x80c1178ba7011a 0xdec046827d05ee 0x2e2004c72d0026 0x25e2033c1d3054e)) (q (w 0x2592101c8c7153a 0x66410182bd1b9e 0x13f4396839900ce 0x9141e7876d0926) (w 0x351c4c4851b0a3a 0x234009872d03d2 0x26e40c1827d13ba 0x2600489bf031e)))) (q (q (q (w 0x2062033c295022d 0x166c0098009130e 0x124c07d8f1c8013 0x26e44d280ff025e) (w 0x178c26983d107ca 0x89c4e18a07078e 0x1d7473b8e49137e 0x4c5d3873f0012)) (q (w 0x662004c211010e 0x15bc0d1807d02da 0x2e9c39f83c707a2 0x2600480870026) (w 0xaaa03ec3d1180d 0xd6412682c103e2 0x2ab417f830f0436 0x3ee13986d50dc2))) (q (q (w 0x12342498c151125 0xce460e8ab4831f 0x7a6246865e8333 0x80e0ff832d0439) (w 0x355464f826315a5 0x8be1a880868423 0xb82126c3d906ad 0x2a1213ec29d0522)) (q (w 0x1fbc09782730926 0xc3c19483370fae 0xa5601e85828523 0x7bc26c823b0821) (w 0xd1418b840d082a 0x10320f7c5f50ada 0x7bc1eb8ef90c56 0x1d9c3c182cb074e))))))))) (q (q (q (q (q (q (q (q (w 0x13e4270864513d2 0x4e409b876c83df 0x704401886118f6 0x228475a8ebf1d66) (w 0x4e619981378346 0x4e40d182e50499 0x31c3f34139826e 0x1f0a09cc0ff0272)) (q (w 0x4dc3c781bf045e 0x1da0e0c1391006 0x36ac0e0876d01ae 0x6fc3e181bb0fce) (w 0x4e4401878f026e 0x200c0df87c302de 0x1de0d181370272 0x2d6206bc1d117b1))) (q (q (w 0x1dc24280d70caa 0x21c172805481af 0x35c5d3876a80ab 0x7445e8405580aa) (w 0x4e608d817681af 0x1f2c39d89690f12 0x200c03b8039120a 0x234c06788e10c02)) (q (w 0x208c048887313de 0x16a4276416f80aa 0x190448185ed06be 0xc5c19b874d03da) (w 0x10742468b590922 0xe3c21f834f0f96 0x132c49689d10e5e 0x4bc351891b0912)))) (q (q (q (w 0x5bc4458cff0c9a 0x1dc47586011006 0x21cc4f788d3019e 0x238402a88230122) (w 0xebc04341bb89fa 0x5bc445864d041a 0x234c06780770376 0x208c048887313de)) (q (w 0x18520b7c8e100aa 0x33c03b803916b2 0x154411809110e6 0x27bc46988e102de) (w 0xb0458488028377 0x3aa42ae8b59092a 0x6ec4458273025e 0x1dc470816f07ea))) (q (q (w 0x21cc4f788d3019e 0x195402a88230122 0xe3c00f895c80ab 0x33c3908849069a) (w 0x1c642ae87270082 0x9cc5cd86d5134e 0x11041c7834c82df 0x7415841bb86c2)) (q (w 0x33c48d893b19b6 0x1b5c1bf82e0803b 0xd3c468873b0bda 0x7061f584da837f) (w 0x2e8a0e8c5410f85 0x23842d082650686 0x200a0f6c9030caa 0x2f843c4888b0272))))) (q (q (q (q (w 0x25a45d3882301d6 0x18a43e5806d0e76 0x1f9c048887300ee 0x291432a88e100aa) (w 0x742036c8d303da 0x200c244833707b6 0x238403b85fd025e 0x1543f380c50caa)) (q (w 0x208a075c09110e6 0x222c0758139974e 0x23fc03689050072 0x8e2036c8d303da) (w 0xe5400c821703ca 0x40c038834f06ee 0x1a5436b872f0f06 0xb6423f871b13ae))) (q (q (w 0x84a038c2cd018a 0x20c36a8e39025e 0x2e9c41185fd002e 0x23ac41e806d059a) (w 0x31432a88e100ee 0x21cc02a87e711a6 0x186409c406d8122 0x1543f388d300da)) (q (w 0x1b66ca865511c2 0x1bcc320830f02c1 0xd344a0873b0bda 0x4e613982b081d7) (w 0x1ffc44d8c5111d1 0x2dc029811482c3 0x74626b87ce822b 0x134c53282210b99)))) (q (q (q (w 0x1c8c05b864683cb 0x4bc75383151d52 0x6f60de814e83db 0x7962e981e50bd5) (w 0x188a10bc0910359 0x2d42110ca6519aa 0xc12117c22710d6 0x17bc0d2823b876e)) (q (w 0x22141f8838f16c6 0x15bc51f8a8b11ce 0xeec21f8441132a 0x1e0c27f871913d6) (w 0x13e43b980ef09c2 0x50a0d2c4d30062 0xacc40a8a15001e 0x135c26984ff0e32))) (q (q (w 0x2440d2800f8182 0xfca0a1c4d30062 0x1c64159864b02ae 0x50c0d2c4d709fe) (w 0x239a0a1c4d30062 0x3140ab824d8776 0x50c0d680910212 0x134c27f87190062)) (q (w 0xb4c0f488da8287 0x233444c8791090a 0xdc20abc4d311b2 0xdf41698b0f0082) (w 0x265441c8a8b11ce 0x3bc00784d30776 0x138437484f90ee6 0x13fc34989eb0e32)))))) (q (q (q (q (q (w 0x3e269809102ae 0x134c00781a50009 0xe403d8108801f 0x3c3ac81ad0122) (w 0x1212007c4d30286 0x133c007407b83d2 0xc41c18ca6801f 0x124c468414389a6)) (q (w 0x1ff20d2c8db1bb6 0x206c01e86010286 0x7a626988cd0062 0x361435a80a7010d) (w 0x2ff4468830f0bda 0x2dc0a187fd092a 0x23340d281e9007a 0xb4c17a88d50062))) (q (q (w 0x135c26980911132 0x29e26988d9099e 0x2fe413885ed0771 0x12341a388091342) (w 0x185432b81670236 0x3044b48b0f0ee6 0xacc414871b0e2a 0x24426988e709ae)) (q (w 0x268a0a1c00f014e 0x6961fa8615091a 0x1bcc4b4869506e1 0xd34244873b0256) (w 0xa36186828c83d3 0x7a41e88bdb0aea 0x237440e888511c6 0xb4c17a81a51072)))) (q (q (q (w 0x21f214ec64f01be 0xa9e40a805180a2 0x7a42ba83d117b5 0x207444288e31bde) (w 0xbd40d2883911ba 0x193c14e82a705a6 0xf4455f429d8122 0xeec28788f513ae)) (q (w 0x25a155c2d30c9e 0x22144748097862a 0xaf616982f50556 0xaf440a80df00a1) (w 0x14626b8091053a 0x29a41868d710a35 0x203432784fd017a 0x2f640e8091102a))) (q (q (w 0x2f4223899d173d 0x25c41540bd8c9e 0x72c1698825017a 0x3040488e65102a) (w 0x29c269814300a2 0x9aa028c4d7001e 0x15d45ed83e51a02 0xa3404bc64f02f6)) (q (w 0x2aec6f740bd8122 0x69447180bd088e 0x15fa05ec2d305ea 0x39d404384470486) (w 0x29c04880bd01be 0x2f60288143001e 0x1a541be8081161d 0x215455b878d12d2))))) (q (q (q (q (w 0xaac41c881d11d2 0x22a20bdc2d305ea 0x2f40bd889b04ea 0x50c00780a70122) (w 0x28d205ec05105da 0xbb46b880871942 0x2342121c4d3007a 0x90c04b8a730f2a)) (q (w 0x20540e5882505a6 0x24405e80b70182 0x1440a1800f014e 0x4d2028c4cf09ae) (w 0x268401c82710d2e 0x1e24491811b1122 0x18544b48809068e 0x20a4062871b0bfa))) (q (q (w 0x210c43c84d70566 0x14400288e711e2 0xf4412f40a789a6 0x38e40f4893b017b) (w 0x162c6f741358c9e 0x4d44428097061a 0x237440e886d11c6 0x1432781a51072)) (q (w 0x4d617a833d09a6 0x4d415e82ed02f5 0x134c32580050d1a 0x124c1e68862826b) (w 0x21b421b8615025e 0x1416686971022 0x20c404141438c96 0x11bc09784f70052)))) (q (q (q (w 0x185432b8437038e 0xedc0b7402987ea 0x1b544d38121069a 0x237443688851c72) (w 0x204a014c0291072 0xa4408881d0c4e 0x227432b80828053 0x205444d883310ca)) (q (w 0x2114479808282df 0x195c47a887b02f7 0x1e240408cda838f 0x23444b486950946) (w 0x23a442a85ef0f1a 0x2060e3883910da 0x204440e8a730151 0xbb40b780390102))) (q (q (w 0x192c09a81430052 0x134c0288005001e 0x18a007c4d7014e 0x133c0074029866a) (w 0xcc4330400f818e 0x18e048815680a3 0x1ea040c2d306e1 0x20a440a8a1505a6)) (q (w 0x239c040889a814f 0x1ba4020883911ba 0x148c30c869313d6 0x30427f84e1088a) (w 0x18e0318091014e 0x18a040c7470f95 0xb3c080406389ae 0x1a2417d80ab0622))))))) (q (q (q (q (q (q (w 0x1b1c183832104f6 0x8e41f783f7076e 0x1cbc1c7843f069e 0x122436e869113a2) (w 0x1a84351891b0f2e 0xa944488167025e 0x244453884311e2 0x20a447380c10c02)) (q (w 0xc3c11e8882814f 0x198448883470dca 0x43401e80511d4a 0x3043008809014e) (w 0x231c26988d91052 0xa9a053c4d711ce 0x24406f88150182 0x9f2054c4d30062))) (q (q (w 0x2ae0b28053000e 0x30405f4135810e 0x1bcc39540bf904a 0xe841a6830f0e76) (w 0x15d45ed83d107c2 0x12220a1c2d30c9e 0x4bc603815787a2 0x37b406081659246)) (q (w 0x193c05f8143173e 0xb4c17a84d30062 0x238c0a18dee82cf 0xb4c17a813502ce) (w 0x1d7c28e84de82cf 0x140478b416f85a6 0x224c3af87cb038f 0x193c0b241cb9112)))) (q (q (q (w 0xc40e581c502cb 0x39920e5c2d309a6 0x71601880c1038a 0xc405f81350395) (w 0x59c0e282d305ea 0x3c03180a70152 0x7c00040bf89a6 0x1a44095837d0882)) (q (w 0x2ff40768c0713ae 0xc541e886e90dda 0x23a447181e90f6a 0x20e446e881d110a) (w 0xbd40b381c5017e 0x193c01880a905a6 0x3c03180a709a6 0x17b41f685c88003))) (q (q (w 0x48c46884c5017f 0x124c5fe4135892a 0x14433088db061e 0x206c16981350ffa) (w 0xdb40488899119a 0x2fc1ae4135821a 0x1afc38d878d1e3e 0x16ea05fc2d30516)) (q (w 0x12541218bfd061e 0xf402887f10286 0x59e05f850b09a6 0x2adc18786610fe1) (w 0x59c3ca882b17fa 0xdb416980bf103a 0x134c01e8135021a 0x51c1138e74817f))))) (q (q (q (q (w 0x2fc09d80df010e 0x18c05380910002 0x95418d4001801e 0x135c00040638de6) (w 0x15bc27080bc8003 0x18bc38540a78c9e 0x2f6169848509c6 0x137a000c4cf0001)) (q (w 0x248c351892d032a 0x24b41bb40bf8182 0x85c00041358a02 0x29c17a890a8003) (w 0x156a053c0bd00f6 0x400288e70c32 0x2db458940bd89a6 0x1e4424a810f10f6))) (q (q (w 0xb3434b886d10c6 0x43c43141478582 0xfb404280350802 0x14325843f0202) (w 0x13fc38c869309a6 0x108418c870d09ae 0x51c32284e30726 0x13841db87830bfe)) (q (w 0x400784850ade 0x1a0a042c0bd09a6 0x2f6062864f0606 0x23ea080c3030b15) (w 0x273c0f885070446 0x1972087c12f0996 0x4bc37889cf041e 0x135c0438829002e)))) (q (q (q (w 0x210c43c8891018a 0x1432788e711e2 0x51e000868d09a6 0x204c041c15d0105) (w 0x218c41888870302 0x20940d382a082cf 0x50c0b2882a8303 0x140b380810302)) (q (w 0xf520cac33d09a6 0xabc16c8691004a 0x275c3768bfd0256 0x1ed418a87891276) (w 0xf444748c0704be 0x221447181e90286 0x20e446e881d10da 0x3c327864b032a))) (q (q (w 0x134c002814705ea 0x65626b80010d1a 0xe74016848d069d 0x2ff2016c4d30332) (w 0xb43f884950626 0x2040b280871056 0x16e423181670302 0x140a382f5067a)) (q (w 0x192c00781950d1a 0x2ff2016c00109a6 0x94178869107aa 0xabc15682d90dda) (w 0x24ec4eb812b02fe 0xf44603825f0f12 0x21b4442863703d2 0xb441c88dd103a)))))) (q (q (q (q (q (w 0x134c002864f0c96 0x51c000868d010a 0xfb4499402d832a 0x51e1a781bf0e5e) (w 0x1b3a016c4d70059 0xcdc3e486431c66 0xd3c24683471986 0x246c40482c10e5e)) (q (w 0x14fc4918601021e 0x2244062855b11ce 0x134c0028879114e 0x16a4280852c821f) (w 0x124418b835f0e9a 0x10fc1a787cb07de 0x24b44e8872f071e 0x1a8c48d87970912))) (q (q (w 0x218c4088923025e 0xb3416a886f10da 0x1e5c09a887082cb 0x248c09780bf0d46) (w 0x59443688631022 0x85449685fe817f 0x4d6491812f0d46 0x65632785751485)) (q (w 0x71628085070b89 0x207c6ce882100e2 0x2fc0b28167026a 0x641ea4071800a) (w 0x1cbc08182af069e 0x275c09586950dae 0xb6426585530e36 0x40632781008033)))) (q (q (q (w 0x6408081c511bd 0x20e446e881d110a 0x192c0b280bf00e2 0x43c26b84d3000a) (w 0xb40428001001e 0x12341ce83468033 0x246c404872f069e 0x224441489230c02)) (q (w 0x3a641bb407191ce 0x1224132892d07a2 0x248c09780870d46 0x218c43288110ef2) (w 0x1c043ca40bf90da 0x5940b38135102a 0x40e24684d3000a 0x162c38089970391))) (q (q (w 0x18dc6f7808704ca 0x51c24681031136 0x192c0388165017e 0x4002800f0c9e) (w 0x64016808509a6 0x1864414401989ae 0x95c043402d91ce 0x14053802c80e3)) (q (w 0x135c000868d09a6 0x5c3788260805b 0x23c442188791052 0x21c2042c68d11ce) (w 0x5bc3af87cb038e 0x21b443a814310f6 0x29e17a84d3000a 0x24b44d387cb0431))))) (q (q (q (q (w 0x142a05fc6ed0de2 0x2fc48d814304ae 0x1404384970dd2 0xfb404e410389a6) (w 0x1c6c3c684c30dc6 0x2adc00d82710d7e 0x2074471814311d2 0xbd405381031072)) (q (w 0x14007864b010a 0x1a3400c82ed09a6 0x6e26b802d0002 0x1b5432e820f055d) (w 0x20a404380170de2 0x239c478884310f2 0x134c325868d0c9e 0xac53d82f8810b))) (q (q (w 0xcc437b85ab03fe 0x954531402b8c9e 0x2fc3af865d0a3a 0x1fd4438802b10f6) (w 0x1de43008589010e 0x21a4436881110e6 0x192c007868d0c9e 0xb404284d301f2)) (q (w 0x27600080190036 0x193c603802b0b61 0x2fe150850a814f 0x11b405f80a7010d) (w 0xcf407589a307a2 0xdb424a848d05ea 0x193c26980050b16 0x2fe0bd882a814f)))) (q (q (q (w 0x2e7c1068c070f11 0x268c05383d108da 0x124c24a80bf01d6 0x51c24682ed0c9e) (w 0x472053c4d3000a 0x32c41b280cb003e 0xb643ff8c07071e 0x3ac5ff802b07a2)) (q (w 0x237441c848d0c9e 0x1f43c440cb9162 0x2b24071811b0912 0x18dc6f780870196) (w 0x51c05388b1103a 0x192c07c8085013a 0x134c002800f0c9e 0x6c000868d0032))) (q (q (w 0x285200dc4d7005a 0x21a016c8150072 0xe4488407d8f6e 0x21647388a70f22) (w 0x24c204ec3cd10c9 0xe42b98b7504e2 0x2b240e683fc814f 0x51c05382410197)) (q (w 0xb404e80c5059a 0x21400786190f22 0x400280190036 0x32c50a402d89a6) (w 0xb340a380390382 0x2374436889b018a 0x3c042802d1072 0x642698001000a)))))))) (q (q (q (q (q (w 0x25a4038402d8036 0x244441487cb0e76 0x21e4453803909ae 0x44a038c4d3000a) (w 0x1fd458783290236 0x204439d860112d2 0x27426b87cb0c96 0x134c000800510ca)) (q (w 0x2052042c01b0032 0x20cc44e813b0106 0x21c3db8083859a 0xb3408084d705da) (w 0x3c0388085018a 0x642698001000a 0x74c04340718036 0x2164328779013a))) (q (q (w 0x21c48881d31211 0x229c48180390b0a 0x20e26b8082814f 0x20c01c84d7017d) (w 0xb340a38493092a 0x1c404280c5014e 0x134c0008005001e 0xb400d801905da)) (q (w 0x3c05e807c80e3 0x443688e7000a 0xc9c07e407d89a6 0x51c0438ac904ca) (w 0xe403e86371bde 0x21b444d82cd018a 0xb403888b111ce 0x1400780190036)))) (q (q (q (w 0xd2000c4d30002 0x2007c4ff0782 0x2c2000c0c7099e 0x46c3eb8331007a) (w 0x1c6c4b481891246 0x1f740d283bb0d1a 0x1f3426987df0fda 0x1fa200cc0010c02)) (q (w 0xd7c28e85a91332 0x10fc1a783ef0922 0x2744397838f07a2 0x246c4ea8489125a) (w 0x1934491812f0d46 0xf4028401b8c52 0xab42f68278805b 0x26841858271075a))) (q (q (w 0x1f5434b82150236 0x6c3eb8331005a 0x1fb43ee87e30032 0x1f343ec84d30fbe) (w 0x6600087e10c02 0xc3c16083e90d19 0x1f5c192873704c2 0x11040968129003e)) (q (w 0x27a40c4818d1246 0x1cc4379896913ae 0x1f2c30a873b0e5e 0x1f8c00c87ef0926) (w 0x1f6426987df0fa2 0x2e3200cc0010fc2 0x1f5c09784c5091a 0x134c00087df07ea))))) (q (q (w 0x2dc16082bb1c26 0x134c32580010f9e 0x250425a8186805b 0x18ec1e88a810f9a) (w 0x25c2ba87d717b6 0xfd401682f50fd2 0x1f7c3f687dd0c9e 0xb626980010fb2)) (w 0x2dc16082350575 0xd626980010c96 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354408366105),(1,9003029044096224927858),(2,14362787926),(3,1728663),(4,94018043199622),(7,36574212396435129837740054),(10,963870935370252352),(11,1062182780209906294825939099673),(12,5030619480929736482574528248274966),(13,2821364158296815883313202600376769643825790998),(14,124824800856404757194203143),(16,12802558351145194414111),(17,8006850798376364957750),(19,1116995523670524024),(20,1139543212648046768),(21,42041723999408147455623242096240148594),(22,344406966158777493566928147209891172581399),(23,37783101322564360976424992),(24,14362820694),(25,100065826226209),(26,74961628775616194950930455),(27,37783101309053011197427729),(28,139102583791803),(29,414381199000682528),(30,117660295028871),(31,136904970133618),(33,75263638977680657389150262),(35,6368961373795883989433495803322417),(37,284758249185828961997027688479),(38,4462669911486872350414054666436754),(39,56825823015510043947835531),(41,127005875363990),(42,128655813714026),(44,119309226369078),(45,72846451646452675481641154),(46,4888575756175754622763221222834321),(48,616566986126455285820775784582),(49,1950155949793017888),(50,138554371612849),(51,7969822200590991827094),(52,1139531664285966486),(53,6899870500367943082014),(54,128655813894250),(55,1080969474289303585),(57,4827646799443523334378880437067802),(58,981904030141407347),(59,15704342561),(61,9334597497329447010336),(64,4612095881731566403616),(67,174),(68,1135012671697158205),(69,12685074598),(70,8523233525602546958470),(72,1581239),(76,1062218445477205542467214188566),(77,102814874550419),(78,7896048736741886525494),(79,60479246688285),(81,116010826260627),(84,552187150841461640912506716185),(85,127005875363954),(86,284755831075917288663650066470),(87,103375185372156891413274696),(90,9003069580891253350514),(92,1117024663950090342),(105,1040434330004938867),(106,111829881547431942942285874),(107,106115422740633),(109,75264192600714989377282163),(110,33798608172834084806772845579824877183512967708706),(111,15503646784),(112,792358098593123057195991621664),(114,1080992565912526906),(115,824242854582894678),(116,792347518684199853932508037176),(118,19647258430245742634549270),(119,1666451723256750181),(120,8338910223695510388850),(121,11437499272096421175334),(122,12987489698381862674464),(124,963870386419859607),(125,8681460628158779620973239643594778),(127,1179681),(130,623997044324505297010971574448),(131,1053969318680060019),(132,12214255649),(133,1080990369036755034),(134,8338910223695779127410),(136,26296534919090934823247901),(138,8523368635791196749847),(140,1288114707726852118),(143,4422025862302559008473824478552090),(144,28790456352),(146,517974436394754070),(154,299615947250494208038693756950),(155,128655746220065),(156,11437499272096353927190),(157,8228112634874803667008),(158,1121496924475826326),(160,8855279414832968810608),(162,9187347839653310316574),(164,6937123884340047380452213776637977),(165,28723519595),(166,126035128894303908177338399),(167,105563317084184),(168,130875001411683892525989920),(169,193522167316512),(171,941269916387065878),(172,864793393640194081),(173,4827795387310112110314592030629918),(175,8855279428574112505910),(176,9298140903431966769200),(177,1121523314500059289),(180,139104060145778),(181,1058472918575865970),(182,106114617442449),(184,16712007869),(185,15503646887),(186,9187460436241064632350),(187,869297542957056114),(188,3210102807979733803030),(190,1974417),(191,6491138682434297600114784385359897),(192,337599989247485222024770401784692225040471),(194,8783303496237146274366720655712288),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,8892389091701259198522),(200,9335133485068732293234),(201,16644964585),(202,76473708761182573487186096),(203,9003006521148272238706),(204,1139543210299244701),(205,563012083009683516),(206,132506117783697),(207,4464526432741584461856),(208,453119302236835560913008582682),(210,5131749245973354692476089542115350),(211,8855419042361449373723),(212,6957455806407999590314612611088406),(213,71032915171921012888821894),(214,122608432644129),(215,41875448773288249588020806593805254771),(216,1135012669817847841),(217,129205167055002),(218,544997681681326112),(220,9187347831406973878305),(221,8276094731445308154164325199904790),(222,1121518912962568216),(223,519971390712175068751679717398),(225,5050889511132995398297467963695218),(231,136904768495730),(232,122605747290136),(233,72846414577305448010981467),(235,4421956529798799172582221770121238),(238,18136064199188913963876374),(240,7785444843393597464690),(241,522480786076221490),(242,9335174020214291914866),(243,616566985388495456928368402546),(245,9187460452737296728210),(246,3711990470286728560539865455001631),(247,2535600816102179021258762804805665),(249,75264524651111668254261432),(250,465522895184270647144995823111639943692294),(251,1139547611030405303),(252,12619041175976788246600),(253,107215269904417),(256,102814874525843),(257,69822624261714782939488410),(258,1441187618913386528),(259,12987642835059287179296),(260,563013732344225824),(261,58639839069350577887559794),(262,131957100691567),(264,1004408830380154913),(265,20106885878557182997556400210248458266),(266,2454453842597312238006612311359510),(270,58639839069350577887723654),(272,136903694704794),(277,626472924403062540166361645250),(278,7158178974345475440754),(279,1121525514328563887),(281,284754017687187867269845041178),(283,69823694154844012381356123),(284,1747451637243011144),(285,307039356319764441765715181596),(287,83567246057496),(288,9298140903428879548448),(289,579423342899908013399946944542),(291,2547993),(292,8707921672960034070695),(293,1121502421832638609),(294,103372308143962051557646358),(297,10604380193),(299,708172733763010338040922243103),(300,16926990841650492131721238),(301,7121289977152964534296),(302,7708093147672062779698206438826010),(308,47521929298269517148013520233315876881),(310,12282388594),(314,4612203982418153308182),(315,19260997664),(318,14094377074),(321,12550824050),(323,16712114290),(324,65893393987040002270527639),(325,102816619585650),(327,1098981675721973874),(328,32071459162485301580899263413049614360),(329,16443416690),(330,1053959972831223943),(333,824242854582894622),(336,41210936123061253877660359395373211674),(339,4665506395990947033588463699230742),(346,103371201177208933120139334),(347,5050914236986641257642064309600281),(351,16980549746),(363,1841990940500246534),(367,134155586912370),(368,134154512908402),(375,9150404801458388541468),(377,66528037625912),(378,544997681681334304),(384,9150449853955188408377),(385,129208120270962),(387,1805998431794724936),(390,15705333875),(397,1441187618644951072),(401,20106906185728307665742135545477464095),(402,1751918947952836614),(405,1769933346462318598),(416,284758249333407423136012714016),(419,1135043460169924701),(420,981886983817388059),(421,1441187618913452064),(422,23622975520),(423,23623073824),(425,3914940843157395123115444261830678),(426,15089702383366206349318),(432,1837537374155546696),(433,14351832620417824284678),(435,14942272559708702466054),(436,307045703955184266751240863776),(440,3568508561317665510629469065947051408496967690),(441,1254459670602641915910),(443,206716307046456),(444,34155844131274919378296866),(448,14362001467),(453,194620672491619),(456,100615582826610),(460,124259780747378),(461,9335174029561348718706),(462,139102986150002),(464,9335137998013873062076),(465,103670001262959565684015136),(466,108203325485551235583762470),(468,117112149532786),(469,8892366596250828931247),(472,26297162157928485549760538),(473,1071984270165958695),(474,119309226336310),(477,1540294300586926102),(478,614076294640216580703314509854),(479,111829918476942290041921591),(481,1058470172212961421),(482,72544183072846247602348055),(483,208),(484,981904030141407378),(485,8458391237142673787398800298926106),(489,1053928082295873564),(495,76171514172738865624113276),(497,1058446529491198067),(499,1121528813870047407),(508,931024605758256125914135322646),(509,4612095881731566338080),(511,594282250333231849071910797451),(515,846779546028187787),(517,16711606407),(524,23623073872),(540,37783211917445566571085856),(543,188022327492630),(544,188022327394326),(546,495413553277353998),(547,15436898419),(548,8117288054694178029595),(554,136904701657289),(561,136354006220952),(571,1558295504352788506),(572,1099002568859426930),(573,1932107468168159302),(574,8486524694388450672815),(578,7382728736),(580,360305564456271894),(587,96722736381154319414001696),(598,136903292018802),(605,1139547611096924190),(606,15972311079),(607,1292655696991191072),(609,1540278906819895321),(610,414381199000338458),(611,4243192539750297124886),(612,12765628834200420605963),(624,3383406),(626,579425459663488706753776508978),(631,8043622690983112835186),(632,3539054),(633,3440750),(634,7505070978810781734718419558088734),(636,3407982),(639,3506286),(641,100617059246215),(645,1080950779638833182),(656,495428397959561242),(657,495413553277386774),(659,132506722107568),(669,76171477306280565729444016),(673,4058675526977949220889),(675,1032479775976032704315389599826),(677,37783174879836731571675161),(681,391857152744218649),(687,136903694671986),(688,129758144053363),(695,7382630432),(696,136904365793394),(703,1080990367291924544),(709,71939609680712529705623574),(722,60479314198560),(723,37783101327067960268169248),(725,1139527816330846322),(732,1597554),(735,8892389110398929829942),(736,129758144094347),(741,981904030141407387),(742,136903292051570),(746,1035930730847658123),(755,60478978572310),(764,12953297049),(765,1675407239156768852),(766,409875398537764893),(768,50029859676182),(770,495445991957463066),(772,1139547611097399488),(778,4243165518152532754454),(780,495445992628543513),(781,15168151666),(782,1860102650419666975),(793,1139542662825082994),(794,14228668561),(795,1080992568060010586),(797,409872650027139101),(805,963870386419859479),(806,4058693556219932827670),(809,563013732679901276),(811,4243161012350191116310),(813,9187564043224099520687),(814,96723215973969593341706272),(815,76472675203013759916769312),(817,8782872670736649928469865226829846),(818,103366643630194),(822,1049458024551973016),(823,1747451633954258978),(827,3449143),(829,1121528813870317682),(830,3547451),(831,9187577548526832779416),(838,1116992773347090489),(841,3514649),(842,3547417),(843,1116998272919207993),(845,1139539912099709043),(846,495431696897146912),(855,100617260572822),(856,16376160370),(858,1053968771004096598),(859,139104932790425),(860,8855441560912429711393),(861,136903694753906),(864,14094409842),(866,1058472918575865991),(870,309519769796358256334014242838),(875,3547447),(876,193522435358749),(878,3416379),(882,842273745968218226),(883,15705358563),(885,7505085835300621971024521898885170),(887,360305564456271886),(889,3547457),(890,3187043),(893,3187015),(896,139102986444914),(898,3318087),(907,76471716269600192276439154),(908,3514711),(910,3383643),(913,3514715),(918,124804368777350),(923,64475265903537215234865257122017591328),(926,12282175635),(927,711649014735487006),(930,3449191),(935,9335174030111171772610),(940,14362001441),(941,1058472916428152946),(944,136903694426226),(945,129208120131698),(946,4058576463180920520729),(948,589312352598942827406021623834),(949,131957100232815),(952,76473192157747074961719434),(953,3416435),(956,1080992565644091446),(964,10551929453568162258970),(968,68726859456544),(970,1135026963468754974),(974,1121528814205984976),(980,102816619372694),(981,86871620321313),(984,27808651527870649867649046),(989,127005405601927),(997,193522435842080),(1024,1053968767111782428),(1053,563013731203121184),(1060,1540278906819895327),(1064,1139531664621789354),(1065,105563720646689),(1067,130857386663975),(1071,11812593834),(1077,134705946517679),(1127,1085473625619161241),(1164,76473561182717035515445392),(1165,3383583),(1169,10551947470165694996502),(1174,3449209),(1175,105563720744993),(1178,1892571),(1181,3383607),(1182,1540294300586926150),(1189,3088695),(1195,1080950781651853342),(1198,2028471242300489109506482273075206),(1203,116562259886225),(1204,3547423),(1207,828762948495417479),(1208,1080983767806247005),(1211,1121528813870317752),(1213,1058439931279917086),(1218,8043744286519219970071),(1221,139104932790456),(1222,34458075451054093767082002),(1223,11437526296992653131814),(1226,103371201321342812893478934),(1230,1139543212849717474),(1232,1139513522008596634),(1234,963850593868234838),(1235,3514721),(1240,873801142584434822),(1243,7084369466306188484638),(1244,981864992377716826),(1247,1134987379708313724),(1251,623994626362167588364314083495),(1252,139104932823197),(1256,3449175),(1257,8043645190834743615543),(1259,3383639),(1262,819735405792378934),(1265,1040432131183337622),(1268,3416445),(1269,3514655),(1278,103366643826827),(1279,414366903872913440),(1283,1818799),(1284,1085473625686343855),(1288,3416411),(1291,86446239720617418101612566),(1292,8043618185727237677083),(1293,12765664862997775466522),(1297,131956831969391),(1298,1080992564033478686),(1300,127005875364010),(1302,8486484121853924925523),(1306,52896629638821512430960670),(1307,7084391984306607669281),(1308,130857387450534),(1309,1004405532986228875),(1313,9150670558927857172656),(1314,131957099716711),(1319,842274297670213779),(1321,138554573168849),(1324,3383667),(1330,12550873242),(1335,1116998271308333089),(1337,9298275992726473170974),(1342,7969822190145430036630),(1343,9150449851754554531870),(1344,132505379938498),(1347,139104932823228),(1349,14966013982),(1352,130853628108839),(1353,96718677800160054364004384),(1367,1035933478015516705),(1368,12550873258),(1371,68723839270941),(1374,130853629116465),(1378,1396207697464320022),(1380,138553096110173),(1381,11745444006),(1382,1135033556780425307),(1391,16712007896),(1396,12953452704),(1400,9335151511563212128460),(1401,1693419987324641335),(1404,873798944769122442),(1406,1139543207480066078),(1407,193521630052369),(1410,8486322015906839584791),(1415,10551929440923711389721),(1418,1121523313090437255),(1426,75263491412736369298186390),(1427,75264524673627467367858352),(1430,14966718634),(1434,9187564045425673109709),(1440,837755298839748666),(1443,111829881506892948957519927),(1451,65889777961274712713953320),(1452,1135035763588415581),(1453,34760011924705550136696863),(1454,15975290227836303171606),(1455,819740900330266678),(1459,1121523864255873177),(1460,16711819465),(1477,1121525515402305711),(1478,16980345011),(1487,1053968767246000158),(1490,86871888756769),(1512,106115422748825),(1516,139101174235289),(1517,596759038729620380975490334752),(1536,111829918476953286232129607),(1545,12765709898993713274909),(1546,139104396075228),(1550,1139532215182966941),(1553,1085498367583994057),(1555,65893393987040002270527634),(1556,76473745668169972097417368),(1563,136905372786883),(1564,6973711533054328791094),(1571,132506923581645),(1572,1135007167897362486),(1573,75264229494199840073744536),(1575,12550750362),(1579,86871888822305),(1582,1058448728716075162),(1583,139104932790455),(1586,9298244509318174605513),(1592,138554573168861),(1593,9298240007917839073501),(1599,1139544862318362829),(1600,12282282134),(1601,1121528814340202722),(1603,1121515617918664857),(1608,11806479192865622065184),(1609,139104932921527),(1610,139104597278907),(1611,139104932823227),(1612,1765467131706925062),(1618,136903694917815),(1632,9187582049927437025432),(1636,61816607172050968150277726847409750098),(1637,129204428857483),(1639,136903694426229),(1640,32039338462675541940101126),(1644,139103993299149),(1645,10551929453568162258958),(1649,34759975013187609233186838),(1654,130857387212905),(1661,9298140900131283918875),(1663,86441553801713007995387935),(1670,136905372786904),(1677,235302870851615),(1694,102816082509963),(1697,1040432681274695830),(1703,129207784399023),(1706,1826990),(1709,136904768413846),(1720,8633900477047703986206),(1730,1139544862318485692),(1737,127008761045158),(1740,108203104102101054196080678),(1748,119311374590104),(1752,7896012694752607789190),(1759,75264635363083714307678358),(1761,127005405601958),(1762,1135035764393869423),(1767,81),(1769,132504104591520),(1779,128103306305670),(1782,1053968769125048378),(1783,1053968771272532058),(1789,7121289990348647784615),(1790,9150404784419448447030),(1792,129205167063215),(1795,132502896590993),(1797,842273747042017419),(1805,1080990366889271354),(1807,981871590654828571),(1809,102816686727334),(1812,842274297670353043),(1813,1040432681274720431),(1817,193521630044177),(1819,1040418382992457758),(1820,11437499272096421175318),(1821,139100771729562),(1823,7674696811760307019912),(1824,101167352037523),(1833,963870386016215063),(1834,129207784300683),(1839,8781704123664945242247),(1844,11437373169657520111647),(1849,5111707026057354508643886771110033),(1850,1053968769527701568),(1851,8634112134683976319087),(1862,127247965928137889474297878),(1864,4462635250374771957349532291989648),(1874,1022419930287661190),(1875,12765561280206010277919),(1878,1053947873034772511),(1879,981890282486972449),(1882,1053947876525031457),(1885,122609908531286),(1886,7158178969948368552070),(1888,1121530463808970936),(1896,127008761045127),(1899,1085473625686270105),(1901,122607359090858),(1915,1896143544348319799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2241822 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec18786f30695 0xf441f081530742 0xbd43f4857517b6 0x1fb4327802d006a) (w 0x24f2016c0010fb2 0xfd42f783411802 0x29644eb84930f22 0x3a92028c7cb0e5e)) (q (w 0x1f34372810d007a 0xd40408ab70fae 0x192c01687ef00a2 0x1f4411f8019016e) (w 0x14fc3f684d30fbe 0x43f087cf0fb2 0x27441fc843e8033 0x1a8c016c92d0cee))) (q (q (w 0x135c2678018806b 0x2d6c1e586a08033 0x192c67f812f0036 0x133c26b87e10f9e) (w 0x2443ea87ed0fbe 0x134c00c80390fae 0xcdc12d401b8002 0x68c26b8c570f56)) (q (w 0x6e00080190036 0x46c3eb81b3010d 0x1cec4b481891246 0xccc12d40718f96) (w 0x1f3403881a30f56 0x1f843e7864b0bfa 0x6c3f784cf09ae 0x1f7c00c80910faa)))) (q (q (q (w 0x38aa00cc4d30002 0x162404387e5171a 0x494160868d091a 0x1f7c3f681a50c2a) (w 0x8fc00c87e709a6 0x6e00084cf0fc2 0x1f668d832308f5 0x162404381150fc9)) (q (w 0x133c3f0801b00fa 0x1f443f18463047e 0x1f9c3f684d30fbe 0x135c3e780190fb2) (w 0x151c398401b8002 0xfd403ec4930f96 0x134c3ef84cf0fc2 0x1fb42f780190fce))) (q (q (w 0x6c3f7823f0002 0xc9200dc0010fb2 0x26343378521043e 0x68406480cd0622) (w 0x1c5c3eb812f1246 0xb444f584950f9a 0x121416082c70d1a 0x1f443f1807b1a36)) (q (w 0x134c3ef87ed0fba 0x1f6411f801b0fce 0x1f3c00c84cf0fc2 0x1f5a041c00109ae) (w 0x1a5c07c81350056 0x1f7430087cd0156 0x8fc00d84d30fda 0x1f3c26787e10fb2))))) (q (q (q (q (w 0x16143f4808709ae 0x1f9c04185890fca 0x278a015c0010032 0xac05b864b04da) (w 0x20c2c480870fca 0x643f384d309ae 0x39a2015c01b0002 0x1f5434b865d097a)) (q (w 0x1bcc36b87e5046e 0x1f2c3c8873b0b12 0x133c26b87e10f9e 0x1f9c26987df0c9e) (w 0x1fbc00d87d90032 0x40a780010056 0xae26787e08037 0x135c32587df024a))) (q (q (w 0x6c04884d30002 0xb041488a088107 0x1f842fe858b0f9a 0x21c3f487e5126a) (w 0x1f7c32785850b12 0xc343ea87e70fda 0x135c32587cf0032 0x6c04884d30002)) (q (w 0x5dc3e640838106 0x148c3eb811b0246 0x394c04180010c9a 0xac269801b0122) (w 0xae00081d10002 0x1f5c1ac82c10269 0x20c3f68039066e 0x16143f4808704ca)))) (q (q (q (w 0x1f3c2fe87cd0c96 0x1f8426987df09ae 0xac2c487e5126a 0x2443ea80190fce) (w 0x1f5a042c0010036 0x1f2c0e9873b16ba 0x1f3c32580850fde 0x1f9449a84d70fc2)) (q (w 0x16142c480870fd2 0x643f384d30056 0xae00d80910002 0x21241ad83ed0d81) (w 0x13fc00787190582 0x20c3ea87df0fda 0x394c01581a30002 0x20e269801b0122))) (q (q (w 0x16140438dd30fd1 0x400c87e70106 0x74401581a30036 0x123464b40018002) (w 0x134c0188001090a 0x134c3e588da8033 0x6475d84ff134e 0xedc0fa401989a6)) (q (w 0x1c641c7801f0082 0x179c2918445090a 0x20e446e856f09fe 0x304267801b824a) (w 0x8b43fe40198032 0x446686010816 0x134c4568031000a 0xb7415d402b899e)))))) (q (q (q (q (q (w 0xc4145802b016e 0x6426980050002 0x36a405181ea8057 0x134c2af84ad05ba) (w 0xb5c0dd40838002 0x33ec236883911ba 0x23c02089a7090a 0x110400f8523087e)) (q (w 0x21622284ff0e32 0x214246839d0691 0x1882042c4850a46 0x88453284270cda) (w 0x2142e685430236 0x414380c109a6 0x133c0158019011f 0x22c0b985388033))) (q (q (w 0x19fc614839f182a 0x134c4c5860b1926 0x9d4449402b8002 0x36c47154097910a) (w 0x29e04380a380a6 0xb74205818309a6 0x170c12440ab8002 0x6ec1c483548163)) (q (w 0x12fc4e8872f0882 0x1efa05ec6a31236 0x20e41e882691c7e 0xd8439b40bf91ba) (w 0x1bcc4f482d706c6 0x1cec39883870712 0x2f405f834d0aa6 0x3b6c10d81dd0256)))) (q (q (q (w 0x10cc151833b0162 0xe1420d8ca50862 0xc406085371bce 0x311c16e840b09a6) (w 0x20e400083df062a 0x582058c8b111ba 0x954133805b1d22 0x4140498adf02e2)) (q (w 0x390414082bb0162 0x22c446f89b900fe 0x193c1ef8c470d9a 0x416e80a90816) (w 0x111c01880c1012e 0x16e0c184d307c6 0x4c0d786cd0215 0x2ac1f1805b1446))) (q (q (w 0x102c16e802b012e 0x134c01880c10002 0x37ba015c0870032 0x14c402dc8010cae) (w 0x30a46d48af10672 0x182c62f8c930cfe 0x1fe00082dd09a6 0x29c6f786cd1b89)) (q (w 0xb74015807f012e 0x102c01880c10032 0x20c000818309a6 0x2c3c09683708057) (w 0x1bcc4b48695058a 0x218c43e8831110e 0x3041dd8ce30e36 0x27ac374837080ff))))) (q (q (q (q (w 0x1b5449d812b0d26 0xb141398e3904b2 0x237444d886d110a 0x1fe060807f1072) (w 0x109c18d8255164d 0x5c6d4827d0de2 0x394162867b1d82 0x218c43e8831110e)) (q (w 0x16e400c84d30c9e 0x24e000803f050e 0x144417f821b1595 0xb7c170862104e2) (w 0x274421f83ed04fa 0x248c35086a30dba 0xc40608093025e 0x24e000828709a6))) (q (q (w 0x10fc00682310351 0x3b0413e83ed0792 0x21b431b82c50cf6 0x30432780931136) (w 0xac03f803f050e 0x400c84d30062 0x2b140a84093810e 0x5c39d86d50153)) (q (w 0x221c0c782c5069e 0x37b443e8e1b1062 0xc4060864f10c6 0xb14156401789a6) (w 0xb843118271076a 0x274421f83ed04fa 0x2c600082870cee 0xc40608923002d)))) (q (q (q (w 0x91c1b8401789a6 0x21b444289d302fe 0x2c3c020883911ba 0x21a020c0c1031a) (w 0x1bb43518041002e 0x60c04982a70162 0xc4015807f0182 0x29a00bc01909a6)) (q (w 0x420584d305ba 0x395471489a48057 0x1ad416e8087044e 0x16a020c40b09a6) (w 0xaec07b82011a9e 0x134c20582dd04fe 0x111c02084470002 0x2b3430a405b8002))) (q (q (w 0x30402d808680ff 0x111c0c180010082 0x10600b80190156 0x1ba44ca8149092d) (w 0x95c351891b13a2 0x5c000822f00b2 0x134c0208e53000a 0x3b04660897680b7)) (q (w 0x10cc14280a48127 0x34f4004807508c2 0x42698c4f0442 0x14c41dd863680eb) (w 0x2c3c35180db13a2 0xc3422a80750236 0x1400c800100b6 0x34c02080f91ca6))))))) (q (q (q (q (q (q (w 0x21c0c184d3002e 0x124c64b8dc480eb 0x16c6f78615091a 0x1400b80190002) (w 0x1d426980411ca6 0x312c3104019810e 0x46c1108a65084e 0x10fc38d8969161e)) (q (w 0x414385cd07da 0x1062698e53000a 0x16e00c80170106 0x1b9c62e85cb045d) (w 0x134c14185cd0ae2 0x16c0008019002e 0x7c1b94017810e 0x5e26780168033))) (q (q (w 0xe3c05786fb0471 0x12142b78719127a 0xb74051401f89fe 0x38e4409405b8816) (w 0x185438d86d702ea 0x204432582c50986 0x206c1fa808700b6 0x135c40a84cf1516)) (q (w 0x16e00b800109a6 0x192c41584bb03ed 0x206c00081250f22 0xc5439b407589a6) (w 0x27a46a783251026 0x2ec06180490de6 0xec262873b0e62 0x20ac3ca87cb0c2a)))) (q (q (q (w 0x161c04388250976 0x20841fa8075173e 0x206c40f880d102a 0x111c26784d71516) (w 0x5c00084d300b6 0xc3c3b287f48077 0x123424a8a87073a 0x79a024c001090a)) (q (w 0xa1c35884d318fe 0xa6433f405b950e 0xa1c269805b1b0a 0x124415405b8002) (w 0x1cca024c0830f22 0x20ac32587cb0162 0x206c00084bb0106 0x2a2a03ac50b09a6))) (q (q (w 0x205401d84cf0092 0x205403a801709ae 0xec26784d71516 0x2a2a00bc1ad002e) (w 0x20aa00dc1250036 0x6a01dc7910c32 0x134c3258005099e 0x123438040498122)) (q (w 0x207203ac049090a 0x134c002803b011e 0x5c03a80490122 0x218a01dc4d7099e) (w 0x30a2024c81119c6 0x134c173860b066a 0x88443140758002 0x215c15840438086))))) (q (q (q (q (w 0xc9c1848271098e 0x1b5c000864f0086 0x1432583bb0e36 0x46c04b84d30122) (w 0x25a403a8ce3161e 0x1432583bb0e36 0x10e26980170122 0x1402187950c29)) (q (w 0x1d404884d30c96 0x2da41e34043802e 0x417384d30126 0xcac1648c98811f) (w 0x38e4158812b024e 0x1cbc36a8489003a 0x1efc719809907b6 0x1ffc199835b03b2))) (q (q (w 0x134c00282730a96 0x76048886d1072 0x2e2c6a785111595 0x740438885044e) (w 0xb9c047863711c6 0x134c048864b09fa 0x10c474881d0002 0x7600b803b00ea)) (q (w 0x1042c281a7056d 0x14c43b5850b00da 0x1aec0e7803f076a 0xec00b80910002) (w 0x14c431b4041803a 0x104021c1cf007e 0xec00b8001003a 0x237a00ec4cf09ae)))) (q (q (q (w 0x48407d404180fe 0x25c3118e1f076a 0xccc193829f1592 0x143278a0904ca) (w 0x192c03a800105ce 0x2232036c09109a6 0x209448588e30d9a 0x1b42c38a451a9e)) (q (w 0x143258041010e 0x1d422384d30122 0x7401d801709ae 0x2824043403b899e) (w 0x1ac41cf853903ce 0xa1c0e782e71b52 0x5c00084d30d76 0x76267803b003a))) (q (q (w 0x68c00b81b90001 0x1fba00bc4d7003a 0x18542468493150e 0x40b8802b0c96) (w 0x1f8426987df09ae 0x27243e6401d802e 0x123424984950fde 0x14c43f485850682)) (q (w 0x7c3e88001003a 0x134c3ef84fd0fc6 0x5c0a780170fc2 0x353c3eb401d899e) (w 0xc92015c4c5025e 0x1f9c01dc2390992 0x182449e822b070e 0x28444e8848d07a2)))))) (q (q (q (q (q (w 0x15bc06480cd0fde 0x1e4427c84f3090a 0x1f443f180010036 0x135c3e7814f0fba) (w 0x134c3ef87e107ea 0x10600b801d0fca 0x311c249874f0fdd 0x162404387e70056)) (q (w 0x1f3c3ee80010082 0x1f7c3f083f509ae 0x743f2844709a6 0x62a015c017029e) (w 0xc940968477008a 0x28444b483d70472 0x12142b780c9019a 0x161c00d84f909e2))) (q (q (w 0x1f841fa802b0fd2 0x1f7c0a787d10fc6 0x1f9426b87cf09a6 0x762678017003a) (w 0x109c015ca81078d 0xa1c33d8ec104fa 0x400e80170fba 0x1e440c887ee8083)) (q (w 0x1f9c3258585010a 0x1f7c000803f0106 0x1f8400e814f09a6 0x5c3e780410fd2) (w 0x172c4d0404189ae 0x1fbc0f285cd0506 0x40a78791010a 0x20c3ea85fd0f9a)))) (q (q (q (w 0x134c3ef87e1003a 0x16c3f44045802e 0x1f9c03887ef0b0e 0x20c32580450b12) (w 0x1f943f0801d029e 0x5c3e784d30082 0x1f5a00ec4cf09ae 0x21c67f87e903a6)) (q (w 0x269c3f389690296 0x1fbc3e580710e76 0x1f543e7864b00ea 0x134c3ef801d0122) (w 0x6f426b80170fc2 0x626780170002 0xb0451d8a4f0025 0x7f4000864f02a2))) (q (q (w 0xc44568899007a 0x5e27884d3000a 0x21b200ec0531aa9 0x1dcc07780cf003e) (w 0x207201ec4d309f2 0x2dc00e803d003e 0x5c26780ef0036 0x13f46aa84f90ee6)) (q (w 0x95a00bc4d309ae 0x33440c5401d806a 0x1c8c4f586051436 0xcfc023403589fe) (w 0x8bc409403d9c72 0x1161748a7c8083 0x6dc42480df10c9 0x2be2023c4d30eb2))))) (q (q (q (q (w 0x146c186805387c6 0x16e000864f03fa 0xfd427f8719008d 0x1d6426b84cf1d5e) (w 0xeca023c4d3002e 0x2bcc5a380f30a3a 0x29bc02d803314fe 0x7ec26987590c9e)) (q (w 0x1ac0ac84cf1d5e 0x135c0008d55102a 0xa6c059804e80db 0x7f45148d430116) (w 0x17ea027c00105c6 0xdd41c784190926 0x1df4381893d015e 0x49406883670656))) (q (q (w 0x1cc1df81310266 0x1b4308804f0066 0x203440a806b02b2 0x1b5c2678eaf008e) (w 0x1cbc3c187190ee6 0x138427f84f909e2 0x13f40008d550c9e 0x1d6426b8853125e)) (q (w 0x1ea200bc4d3002e 0x4269803101ce 0x7f451c8052808f 0x41c32780011aaa) (w 0x694449404f9aaa 0xc044318051019e 0x2214448887d1062 0x16fa029c4d3000a)))) (q (q (q (w 0x20bc1a08051091a 0x72036c53f10da 0x27444ca401d819e 0x33c12b801d0d46) (w 0x30e4428887a803b 0x20bc1a08051091a 0x89c013801d10da 0x13f46aa853f00a6)) (q (w 0x134c0278005099e 0x33c0d28096803b 0x224443e830110c6 0x9e2698005110a) (w 0xbbc4b481190439 0xeec0d286010e36 0x1312029c4d3000a 0x38ec08d813f16be))) (q (q (w 0x77c0334071850a 0x381c4fe84071562 0x2dc03889dd1d7a 0x9c26b832f00a6) (w 0x355400e830d1da2 0x16443288790002 0x133c43683f510d2 0x14e269804f000a)) (q (w 0x21ea033cdfd00f9 0x21cc1fa806700a6 0x133c269800510da 0x932029c04f003a) (w 0x313a016c9d1005a 0x46c2468d3d0ee2 0x1a8c3998189069e 0xb44ca4071865e)))))))) (q (q (q (q (q (q (q (w 0x26c004402d93a2 0xd3c0388ac9189e 0x62408d8d3d0e66 0xb4039cd550d46) (w 0x1402980cf00eb 0x741868ed109a6 0x133c02780271aaa 0x1de41e2807480a7)) (q (w 0xc34768802700a6 0x134c0278005003a 0x133c00b84d71aaa 0x14e0368878803b) (w 0x1bb454980e111d1 0x338c01688e71136 0x14c036c381019e 0x134c1c084cf09fa))) (q (q (w 0x1a8a029c01d009e 0x1d61398cff1d1a 0x21ea03ec64f1845 0x18ec03387f50332) (w 0x21b4434887307ea 0x3a40cc88e880cf 0x22c437682c71526 0x338c01688e71136)) (q (w 0xe041768067019e 0x14c186807d09a6 0x7402784cf09ae 0x1bbc02f8324805b) (w 0x1ecc1c683db0472 0x45c30781d5070a 0xce40598cd90c82 0x21a4417886f0002)))) (q (q (q (w 0x1fd443d82c1091a 0xbd405b80c9019a 0x12431d834100a2 0x20bc50c887507ea) (w 0x21b443c886500b2 0xe0417684d709fa 0x238a024c53f09a6 0x338c473889b036a)) (q (w 0xe042678049019e 0xb400e804f09a6 0xf1467186368093 0xe04027802d0092) (w 0x5c26b84d3003a 0x338c072401d899e 0x2dc01883e70c6e 0x350c7118a390356))) (q (q (w 0x193c17181fd162a 0xb6267800109a6 0x116c6438a811669 0x1260008c371a1a) (w 0xc1c37a877b1991 0x1c541eb87730472 0x1244247849302f2 0xfd41a080cf1092)) (q (w 0x221c4188863111a 0x8ba027c87d110a 0xc7c254405380b2 0x2d5c1028729063a) (w 0xb0c1db85ad060e 0xd341f8838f11c6 0xeec4ca8497069e 0x1cbc0778849056a))))) (q (q (q (q (w 0x246c3b989d10dd2 0x33c12b86a10d46 0x135c27e804f00a6 0xb40028611099e) (w 0x74024853f09a6 0x10e2027cd55002e 0x124c029c3150b4e 0x1adc311887b0bda)) (q (w 0x219443a800105d2 0x12401684cf10da 0x1a8c2738e8c80bf 0x33c1fa8cff0096) (w 0x16402f406784e6 0x30744e4405f805a 0x49c095801880ff 0x62466d82b515fe))) (q (q (w 0x33c4f58719134e 0x324406e82048033 0x1ddc71c803d0586 0x6437886d50dc2) (w 0x226c41c88dd11c6 0x17c067827300ce 0x184426784d709fa 0x14fc269802d000a)) (q (w 0x5c00e804f0092 0x34343bc40199aaa 0x2d643d8403d80b2 0x411086b70236) (w 0x13e269800507ea 0x46c0a089710f61 0x39402785850442 0xc3476884cf1a1a)))) (q (q (q (w 0xfd400c803d019e 0x5c00e802d000a 0x224a027c4d31aaa 0x1e74643857b00e6) (w 0x39202cc001186e 0xd341e8805900e6 0x275c4e884930e5e 0x133c02783bb0c2a)) (q (w 0xf4067830d1da2 0x7401680050032 0xf62698d55002e 0x193c01e8c830c6d) (w 0x7400c830d099e 0x1d431b403d802e 0x1426b8779078a 0x320c027c30d09a6))) (q (q (w 0xb400c830d007a 0x5c6aa864f003a 0x30544124019899e 0x12343ca815b05ea) (w 0x3554327853f0682 0x205440684cf09fa 0x64269881b1516 0x36451a401d89ae)) (q (w 0x204c00081fd0486 0x144c77b8732805b 0xf63278495069e 0x4c02cc13f0135) (w 0xf43f8832d080e 0x2064409802d1022 0xc3426b8ed11516 0xfec0cc882a805b)))))) (q (q (q (q (q (w 0x3ca01ec81904aa 0x204428e83771296 0x7c46b8851314fe 0x18ec3f8803d1b86) (w 0xc34512807d005a 0x35543278829003a 0x2a2c1fa8815002e 0x135c26980191036)) (q (w 0xb626b8040803b 0x321c1a0869b0f29 0x46aa897b005a 0x203440c84cf09fa) (w 0x2a2c26b84d31036 0x2c540d5402d8a7e 0x14a01ec00105c6 0x188c3ca882b0bda))) (q (q (w 0x5c00082e90d6e 0x20945458815099e 0x7401684d70092 0x33643ca402d8032) (w 0xb46438341091a 0x133c27e80010a7e 0x206c545880d1032 0x7426b84d30032)) (q (w 0xc346418a24805b 0x193c00c801d005a 0x6ca00cc01709ae 0x646aa86c5146e) (w 0x1b7c17f401d89ae 0x158c746821b005b 0x33c139804b09ce 0x3abc01983f5025e)))) (q (q (q (w 0x740ac84cf00b6 0x46aa864f0a7e 0x135c0fd84d30eb2 0x26c4101401d8032) (w 0x1066aa86b9033a 0x286c746854d0059 0x564097802104e6 0x3abc01980cf0082)) (q (w 0x1614267805b1da2 0x355400e8eb5061a 0x134c3ac80170002 0x640fd8853125e) (w 0x33b4579401d89ae 0x2b452c81f10f06 0x2bca010c64f168e 0x1c643c181f90a52))) (q (q (w 0x1c144c786d51276 0xe2c6c9874103e2 0x5f4412802109ce 0x16c4db803304e6) (w 0x5640fd84fd14de 0x355429f881500d6 0xfd426b88530002 0x643ac801d1516)) (q (w 0x2c9431a402189a6 0x68c26380b705d2 0xcc13984d30eb2 0x8ca016c001007a) (w 0xf0c10d8c730892 0x1e540b18563062a 0x115403f80b30362 0x84024802d09ce))))) (q (q (q (q (w 0x68c32784cf1516 0x214c49784d30eb2 0x2054035815903f6 0x640008d55003a) (w 0x15c118402189ae 0x99c1f2824f00f2 0x20540358021144a 0x68c4978853003a)) (q (w 0x193c26b80170032 0x11c00240179aaa 0x2be4000401989a6 0x860678138803b) (w 0x321c17481f316cd 0xce327899c805b 0xf6000888115f1 0x106000873d137d))) (q (q (w 0x14441d83151065 0x140c02040478bde 0x22c457c40418002 0x7b400a40498002) (w 0x134c249873d0e7e 0xf4000850309ae 0x64267804907ea 0x111c72a80330082)) (q (w 0xca00acd55002e 0x204a019c017088e 0x9e26b84cf004e 0x4bc0368c490989) (w 0x20a4028882a807b 0x14fc1fa803d101a 0x2074036886c807b 0x133c2698027007a)))) (q (q (q (w 0x111c72a801909ae 0xcc00a8d55002e 0x12c2828124802b 0x21ec13980cf0762) (w 0xce09783f511fa 0x1c9438e818510c9 0x124c3668ea7019e 0xfd429f80170066)) (q (w 0x4400485628067 0x52004c64f0016 0x311c72a8009005a 0x46aa8017088e) (w 0x5c2238d551a9e 0x3954004801c8017 0x29fc17a88248023 0xd200ac8151052))) (q (q (w 0x33441788750b0e 0x338c58280cf0192 0x21b200ec015025e 0x226c47388e3036a) (w 0x135c29f8027003a 0x4472a8019099e 0x355400b84470016 0x218c067801a803b)) (q (w 0xca013c8131c36 0x395400c80110d6e 0x46aa8017088e 0x161c66781e2805b) (w 0x2084408882504e6 0xfd400884d7005a 0x111c72a800b0032 0xb60008d55002e))))))) (q (q (q (q (q (q (w 0xba019c0cf19c5 0x20943ca882b0b0e 0x15e401988151042 0xb40118c870ab2) (w 0x135c269864f004e 0x395400c8009099e 0x5c223800b0022 0x2600e80011aaa)) (q (w 0x238c4c285870035 0x134c004881d11be 0x395400c84cf09ae 0x5c223800b0022) (w 0x111c6aa8d4f1aaa 0x2e3447e4009802e 0x2dc24684930d5e 0x4bc0008ce3098a))) (q (q (w 0x208446f8a2d1112 0x1a72005c4d30062 0x13946cc82550c26 0x14ec1a3824116b2) (w 0x32045c6827103e2 0x13cc3a2864f0d5e 0x1234018801b016e 0x135c000800b090a)) (q (w 0x242698017099e 0x14746cc8b58803b 0x32046ad8b8d03e2 0x121405b848d0d5e) (w 0x13cc3a2801d0036 0x135c00584d30062 0x5c0048001099e 0x123405b8068803b)))) (q (q (q (w 0x11c2628ce31b8a 0x8e09783f50002 0x37bc6e28b5903d9 0x66431d8802804f) (w 0x240c0138c930a6e 0x37bc45d83f50046 0x162473a8b9f1bda 0x2400b800b003a)) (q (w 0x135c26784d30062 0x2dc08c8c4e8017 0x400c87a9044a 0x27ac26b84d31036) (w 0x134c35a801989fe 0x8947058800803b 0x6c6f78e770cae 0x133c3d480b701b2))) (q (q (w 0x3554269801d052a 0x2400b800b0002 0x766e7856e8017 0x2c14067858910e5) (w 0x2e7c6718023973e 0x37b426784d71bde 0x5c00e84d3000a 0x49200ec00b0012)) (q (w 0x21ca013c8df160a 0x2614064882f0076 0x1c8c38c80051092 0xaa432f8afc805b) (w 0x205440884f50f2a 0xe1c1c4843b005a 0x6c24282b5091a 0x133c26b80ef004e))))) (q (q (q (q (w 0x13fc38c800b000a 0x134c00b84f90ee6 0x1c46e2402f8012 0x18541dd849313a2) (w 0x135c6f78b9f0046 0x1400e802f099e 0x134c00b8d550016 0x7c46f400b8012)) (q (w 0xd1c1d28b58803b 0x2e340f886eb1b7e 0x1abc6408271052e 0x6c24280b7091a) (w 0x3554279874505b6 0x3bc018801d0002 0x83426784f90ee6 0x5c26980090016))) (q (q (w 0x1ea405b801a803b 0x7400c8001099e 0x5c005820d1aaa 0xde418d40198012) (w 0x209427a848f0552 0x2a2c40688151022 0xe1c1c4843b005a 0x6c242856f056a)) (q (w 0x133c26b80ef004e 0x13fc38c84e10dd2 0x2c10684f90ee6 0x640028009002e) (w 0x446aa400989a6 0x8c2005c017088e 0x381c1f2805d001a 0x1ea4037800d8002)))) (q (q (q (w 0xaec53782c105e6 0x9c409280b7027a 0x24bc42981fb01aa 0x133c26b8eaf155e) (w 0x13e43b9800b026e 0x68c00b80011aaa 0x2e26980090eb2 0x2abc2c4801100ed)) (q (w 0x5c2238d5509ae 0x29fa005c00b0012 0x42453782f31092 0x6602280008023) (w 0x6200ec45b0c69 0x4400e8125016e 0x3abc1fa817d00de 0x24bc42981fb099e))) (q (q (w 0x1d640d18001155e 0x13fc38c80090016 0x2e26b84d3002e 0x2abc2c3817d00dd) (w 0x5c00584d701fe 0x33fc44940098012 0x1312005c8e910f6 0x141fa80291592)) (q (w 0x4626980090122 0x4200bcb410f61 0xd4c44240118692 0xd24008886d130a) (w 0x17e41328e01099e 0x24048800109a6 0x1dcc077801e8033 0x18ea00ec00509f2)))))) (q (q (q (q (q (w 0x134c002801f87ea 0x1fd2011c0090122 0x443180230bf2 0x5a011c0090122) (w 0x33c03385f90692 0x141fa80010046 0x5e26980090122 0x89c1e38a530ac1)) (q (w 0x8e00484d30072 0x246c131872f01e9 0x26141a48a1706a6 0x244436888509a6) (w 0x5c47185f90012 0x14fc00480010046 0x94a00bc4cf0032 0x2400b81a302da))) (q (q (w 0xfd426240178306 0x9dc3c44019800a 0x2b2400c886d0047 0x2440028ed7066a) (w 0x42fc834909a6 0x2400088cf0012 0x24402780e48033 0x261400d40278012)) (q (w 0x2440028027003a 0x134c004801709fa 0xdc3d9401b8032 0x24419e8875013a) (w 0x740678614803b 0x1542698091000a 0xd6412a8bd103b6 0x2400082e5064e)))) (q (q (q (w 0x1efc1ed85a4803b 0x76c00e863711c6 0xe4564800117a2 0x42fc84d30012) (w 0x5c00c801b0012 0x240008211099e 0x221200bc0870306 0x44187898503ae)) (q (w 0x86c04885f91dae 0x9940c184d31db6 0x460008d550012 0x397c12880610a75) (w 0x9943278ed7066a 0x4400cc0011aaa 0x2ba2008c009002e 0x46aa826503b6))) (q (q (w 0x2e9426780108037 0x60c00485f90036 0x47c4c240118002 0x2404880050a46) (w 0x21c200dc34909a6 0x8200ec8750b0e 0x1b7433b82ff1522 0x1e2413986a10d46)) (q (w 0xd2400d8e1b003a 0x2404880050c9e 0x134c0088d55002e 0x133c00080090bf2) (w 0x6e10880008023 0x46aa88cf0011 0x353c10684848043 0x440108d55088e))))) (q (q (q (q (w 0x2400b81830036 0x5c2fc8ac8802f 0x6c00884d30072 0x133c00080090306) (w 0x204c00f87f08023 0x134c0488005103a 0x400485f90022 0x2200bc4cf09ae)) (q (w 0x135c00fc0010422 0x151c0284017802e 0x20a453986d90e62 0x514415879507ea) (w 0x203440e85f90fe2 0x35540088091000a 0x5c01c82ed0002 0x135c00f84d30012))) (q (q (w 0x9b415c4009899e 0x2400081fd05b6 0x261404f87f48023 0xd240188523019e) (w 0x218c2fe87f6802f 0x7e2698031110a 0x1fd418984950ed1 0x861a48d550c9e)) (q (w 0x33c17781351011 0xc400480210bfa 0xa1c760402189a6 0x9e004800105d2) (w 0x1ffc47382c70221 0x134c018802110da 0xc3c1cd80888043 0x9443748255040a)))) (q (q (q (w 0x18843c485111236 0xfc01383b50006 0x841748761050e 0x193c0088017003e) (w 0x134c01880011aaa 0xa600483490276 0x812016c3d31009 0x22442f86e904aa)) (q (w 0x62415f82291236 0x1c17086e70e5a 0x9b4078896f016e 0x134c16d873d0722) (w 0x35541a480090002 0x18840158538805f 0x1d84143845d08b6 0x7c010802b85d2))) (q (q (w 0xa401785b90002 0x355200fc0090276 0x1941e340218022 0x8a442f82e1057e) (w 0x1cb400386e70b82 0xe4413680f112de 0x355400482db0e7a 0xda2014c4d30002)) (q (w 0x84014402f8f22 0x1f40f080128053 0x1d8c72a8c471da2 0x198a009c0090606) (w 0x1464293873b048a 0x12341f08533069e 0x24327839d0332 0x18743974033819e))))))))) (q (q (q (q (q (q (w 0x224c24987cb037e 0x33c44880090066 0x2a201ac4d30062 0xd40c040378dae) (w 0x21f44488301036a 0xc42dc8d5510c6 0x2400f802909a6 0x6641f083c6806b)) (q (w 0xee18a814c8073 0x24441a383150ed1 0xf60978d550c9e 0x1cc44b4803b0015) (w 0x134c01880090e76 0x33c16382148017 0x2c3e5887b11e6 0x16e401c803b807a))) (q (q (w 0x4bc26980310012 0x1cbc3e588a88083 0x219467f891b0072 0x16e426980310082) (w 0x2d431940398012 0x241ce8339057e 0x2c0da82068083 0x134c01882a1007a)) (q (w 0x33fa005c12f0012 0x22a4432849304ee 0xe4020800b007b 0xea005c4d30062) (w 0x4bc26980310012 0xe62698031007a 0x7c014800b0069 0xe3c012895c8017)))) (q (q (q (w 0x110442482af02a6 0x127c095893b134e 0x3b437486f10746 0xb1c18a8a93033e) (w 0x9401988e8804b 0x239c0da82c711c6 0x23744368985110a 0x3554005889b1072)) (q (w 0xc400485b9003e 0xda005c02909a6 0x11b41a740338c9e 0xcc38d873b1092) (w 0x224418080cf0426 0x24431887d110e 0xd626980311aaa 0x741e380cf02ad))) (q (q (w 0x5a424286e70aea 0xce415f848d08f2 0xe40978009073a 0x2c2698031003e) (w 0x8ea005c029006a 0x54c1a7838f083a 0x1c6c39d84411092 0x239c16380250066)) (q (w 0x23744368985110a 0x3554005889b1072 0x7c0ae84d30062 0x18d4137400b8052) (w 0xc310851104a2 0x1d8414382e908b6 0x355400480270c9e 0x2c2dc801f8002))))) (q (q (q (q (w 0xac00040258012 0x2c01280090b72 0x13415f8c708017 0x332c1ff86c105c2) (w 0x1b9c2e082291c0e 0x3c40598af9000e 0x134c39e839104da 0x355401080090002)) (q (w 0x214c0fd892f0346 0x36009800c8043 0x2343ad83a91ce5 0x3b4430d85631caa) (w 0x2432783030ec6 0x10400080b31aaa 0x7bc309800e804b 0x20cc44e85850ca6))) (q (q (w 0x240db806f0926 0x6c40128ead019e 0x68c6aa800d0082 0x3abc42981fb125e) (w 0x2c010810914de 0x18d2006c4d30062 0x3e00483390b56 0x22742bf851f03dd)) (q (w 0x29bc0db806f1066 0x6c2012caaf0212 0x340be8025001e 0x214c0fd892f0042) (w 0xc540cd400d8016 0x2c0fd801e801f 0x99c1d54025801a 0xc31089670a72)))) (q (q (q (w 0xa1c174845d08b6 0xa600480010ec2 0x214c0fd800d004a 0xef2005cd550016) (w 0x3640a8313092a 0xd3c2e780630e75 0x664246853307c2 0x20ac00687f1073a)) (q (w 0x4453f80150102 0x20546aa80090c9e 0x2c409881d1032 0xafc104882a802b) (w 0x170417085650bda 0x3c457c80070dce 0x134c39e839104da 0x207440c80090002))) (q (q (w 0x2094285802e804b 0x36145cf402b903e 0x20ac15f807b0672 0x29fc00680810fe2) (w 0x54410802b004a 0x207440a80091aaa 0x3600588291026 0x20540d88795001d)) (q (w 0xbcc5578e370082 0x8453f817d104a 0x20a4006892f10a6 0x3600588130012) (w 0x2c0068819003d 0xeac12a83fa801f 0x14e457e8a811056 0x117422d80030c42)))))) (q (q (q (q (q (w 0x43b0828705d2 0x24308881d1032 0x204c40a8d55001e 0xa2001c00d0016) (w 0x340018853001e 0xe6aa800b1032 0x94430d8335138d 0x193c1328ed70026)) (q (w 0x2e00485b90002 0x186c2b18dfb0a35 0xb94004864f0606 0x17f431b400d8002) (w 0x340168779001f 0x35542fc800b002e 0x24426980310002 0x17f4405400d8006))) (q (q (w 0x3c016401590f6 0x290c2ab861a801f 0x99476b8019165a 0x46aa80090c9e) (w 0xafc0ed89188033 0x17e40048bd9066a 0x8c00e401f8002 0x6400f8ac9002e)) (q (w 0xc400085f90692 0x6c006809109a6 0x974415400d8006 0x9940058b9f032a) (w 0x1cc4285867d13d2 0x12541a784850e76 0x204c2fc87f11c3e 0x3554327800d103a)))) (q (q (q (w 0xc00d80090002 0xed42fe802c8017 0x243b0803f0086 0xc400b80910002) (w 0x9c00d809109a6 0x2006c0030016 0x9940e140178bf2 0x35540048017001a)) (q (w 0x66269800b0006 0x1d840e7845d0a71 0x2c00b800d0032 0x3600080030012) (w 0x6628589570b49 0x79c30d83dd0755 0x64132865b1412 0x343f8881d092a))) (q (q (w 0x2c175824b002e 0x134c00185b90036 0x135c0008d550012 0xafc0cb8c948007) (w 0x2e00484d3065e 0xfb400a8c1305dd 0xc3c36083bd0696 0x4ec49784d3000a)) (q (w 0x5f40ef400d8012 0x2a04632845f022e 0xa2404a828f0526 0xa0c2698665184e) (w 0x2c2dc801309de 0x46aa80090006 0xfb4424886c8027 0xc3c360800d077a))))) (q (q (q (q (w 0x1bcc4eb871d0026 0x141a7873b0e5e 0x2b2449784d30022 0x355400180090016) (w 0x142c007815e801b 0x140058ac9090a 0xc008816b09a6 0x34002cd550012)) (q (w 0x171c1e3400b925e 0x82c3dd81ff0a32 0x193c1cc832d06da 0x3554004800b0006) (w 0x7fc0c98518801b 0x193c19680b90416 0x2c006800909fa 0x2e26b80031aaa))) (q (q (w 0x14441878abd13fd 0xf243108ac9051e 0x1d8414382e90322 0x134c32785cd0732) (w 0x9c09d892f0006 0x46aa800b0012 0xf243b0400d89ae 0x426985cd00b2)) (q (w 0xc005800d0012 0x5543d485d48017 0x317417080a1000e 0xe6414186e710d6) (w 0xc6aa80090002 0x3626b800b000f 0xe64141832d08f9 0x3554005800d0012)))) (q (q (w 0x3b5c00240098006 0xc0008d55064e 0x2400b80090036 0x35c0048017000e) (w 0x133c00080030012 0x87140e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h31 h44 h48 h59 h61 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2241822 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3955,(R u1 Z11 1),(R u1 Z11 1)⟩,Z963,Z2089,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z411 1),Z4052,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u90 Z1264 90),(R (R Z2323 u101 101) u125 125),Z3355⟩,⟨⟨(R Z588 u44 44),Z4159,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1478,Z2600,Z3642⟩,⟨Z723,(R u98 Z1736 98),(R (R Z2805 u86 86) u114 114),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u23 23),(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u90 (R u82 Z1334 82) 90),(R u48 Z2344 48),Z3462⟩,⟨Z621,Z1516,Z2653,Z3737⟩,⟨(R (R Z776 u71 71) u95 95),(R u98 Z1840 98),Z2859,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R (R Z2195 u44 44) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,Z1394,(R u63 (R u48 Z2385 48) 63),Z3524⟩,⟨Z652,Z1618,Z2701,Z3773⟩,⟨(R u48 Z793 48),(R u98 Z1948 98),Z2897,Z3912⟩⟩,⟨⟨⟨Z305,(R Z4033 u23 23),Z305,Z305⟩,(R Z1205 u23 23),(R Z2271 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,Z1427,(R u48 Z2459 48),Z3595⟩,⟨Z693,Z1659,(R (R Z2751 u101 101) u125 125),Z3821⟩,⟨(R Z828 u112 112),(R u103 Z2043 103),(R (R Z2938 u59 59) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z2100,Z3003⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R (R Z2327 u101 101) u125 125),Z3417⟩,⟨⟨Z593,Z4163,Z593,Z593⟩,(R (R Z1496 u95 95) u125 125),(R Z2615 u59 59),Z3661⟩,⟨(R Z747 u31 31),Z1766,(R u63 Z2817 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,(R u98 Z2148 98),Z3177⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z4078,(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,Z1344,Z2354,Z3488⟩,⟨Z631,Z1529,Z2664,Z3746⟩,⟨Z780,Z1872,Z2865,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4018 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1162,Z2203,(R u63 Z3235 63)⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1402,(R u63 Z2398 63),Z3559⟩,⟨Z657,(R Z1628 u31 31),Z2712,Z3793⟩,⟨Z804,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),(R Z2906 u128 128),Z3916⟩⟩,⟨⟨⟨Z369,Z4037,Z369,Z369⟩,Z1228,Z2276,Z3318⟩,⟨⟨Z550,Z4132,Z550,Z550⟩,(R u90 Z1436 90),Z2499,Z3614⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z2757,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,(R (R Z2961 u123 123) u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z982 18),Z2111,Z3071⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u90 (R u82 Z1316 82) 90),(R u48 Z2331 48),Z3434⟩,⟨⟨Z606,Z4167,Z606,Z606⟩,Z1502,Z2624,Z3706⟩,⟨Z751,(R u34 Z1802 34),(R u127 (R u103 Z2840 103) 127),Z3868⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3985,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1074 u81 81) u86 86),(R u98 Z2157 98),Z3197⟩,⟨⟨(R u90 Z491 90),Z4084,(R u90 Z491 90),(R u90 Z491 90)⟩,(R (R Z1367 u31 31) u59 59),Z2364,Z3495⟩,⟨Z637,Z1536,Z2678,Z3759⟩,⟨(R u48 Z784 48),(R u34 Z1906 34),Z2875,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4023 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1180 u71 71) u95 95),Z2252,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1412,(R u127 Z2424 127),Z3574⟩,⟨Z663,Z1643,(R Z2722 u61 61),Z3801⟩,⟨Z809,Z2011,(R Z2911 u128 128),Z3920⟩⟩,⟨⟨⟨Z399,Z4044,Z399,Z399⟩,Z1235,(R Z2297 u61 61),Z3325⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,Z1453,(R (R Z2538 u81 81) u114 114),Z3618⟩,⟨Z706,(R u34 Z1715 34),Z2776,Z3833⟩,⟨Z917,Z2067,Z2968,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3968,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,Z2116,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u90 (R u82 Z1325 82) 90),Z2339,Z3452⟩,⟨Z617,Z1509,(R (R Z2645 u99 99) u123 123),Z3722⟩,⟨(R Z772 u71 71),(R u98 Z1836 98),(R u127 Z2847 127),Z3878⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3997,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u18 Z1082 18),Z2170,(R Z3201 u61 61)⟩,⟨⟨Z513,Z4093,Z513,Z513⟩,(R (R Z1389 u95 95) u123 123),(R Z2376 u112 112),Z3505⟩,⟨Z646,(R u90 Z1545 90),(R (R Z2696 u84 84) u114 114),Z3763⟩,⟨Z789,(R u34 Z1917 34),Z2883,Z3904⟩⟩,⟨⟨⟨Z288,(R Z4029 u23 23),Z288,Z288⟩,Z1197,Z2259,(R u63 Z3268 63)⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R u90 Z1421 90),(R u48 Z2450 48),Z3582⟩,⟨Z668,(R (R Z1654 u95 95) u128 128),(R (R Z2747 u101 101) u125 125),Z3816⟩,⟨Z817,(R u48 Z2029 48),Z2932,Z3925⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4048,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1256 u26 26),Z2303,Z3335⟩,⟨⟨Z561,Z4155,Z561,Z561⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3635⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2787,Z3841⟩,⟨(R Z940 u23 23),Z2080,(R Z2990 u26 26),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3956,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z964 u81 81) u84 84),Z2091,Z2997⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u90 Z1265 90),(R Z2324 u101 101),Z3384⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1490,Z2601,Z3644⟩,⟨Z724,(R u98 Z1739 98),Z2806,Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u23 23),(R u34 Z2135 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4075,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u90 Z1337 90),(R u48 Z2345 48),Z3463⟩,⟨Z622,Z1520,Z2654,Z3739⟩,⟨Z777,(R u98 Z1841 98),Z2860,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R Z2196 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z521,Z4098,Z521,Z521⟩,Z1399,(R u63 (R u48 Z2388 48) 63),Z3525⟩,⟨Z653,Z1620,Z2703,Z3774⟩,⟨(R u48 Z795 48),(R u98 Z1950 98),Z2898,Z3913⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4034,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1216,(R Z2272 u112 112),(R u63 Z3273 63)⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1430,(R u48 (R Z2460 u44 44) 48),Z3596⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u101 101) u125 125),Z3823⟩,⟨(R Z829 u112 112),(R u103 Z2044 103),Z2946,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),Z2102,(R u90 Z3004 90)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R (R Z2328 u101 101) u125 125),Z3422⟩,⟨⟨Z597,Z4164,Z597,Z597⟩,(R (R Z1497 u95 95) u125 125),(R Z2616 u59 59),Z3670⟩,⟨(R Z748 u31 31),(R Z1769 u39 39),(R (R Z2829 u23 23) u39 39),Z3863⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3980,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1069,(R u98 Z2151 98),Z3194⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z4081,(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,(R (R Z1363 u31 31) u59 59),Z2361,Z3489⟩,⟨Z632,Z1530,Z2665,Z3749⟩,⟨(R u48 Z781 48),(R Z1874 u39 39),Z2866,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4019 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1176 u71 71) u95 95),Z2209,(R u63 Z3244 63)⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,Z1403,(R u63 Z2401 63),Z3560⟩,⟨Z658,(R Z1629 u31 31),Z2713,Z3794⟩,⟨Z805,(R u103 (R (R Z2008 u71 71) u101 101) 103),(R Z2907 u128 128),Z3917⟩⟩,⟨⟨⟨Z391,Z4039,Z391,Z391⟩,(R (R Z1229 u84 84) u86 86),Z2281,Z3319⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,Z1439,Z2511,Z3615⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),Z2762,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2063 u112 112),(R (R Z2964 u123 123) u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3965,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 Z983 18),Z2112,Z3086⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u90 (R u82 Z1319 82) 90),(R u48 Z2332 48),Z3437⟩,⟨Z612,Z1503,(R (R Z2641 u99 99) u123 123),Z3716⟩,⟨Z757,(R u34 Z1811 34),(R u127 Z2841 127),Z3873⟩⟩,⟨⟨⟨Z172,Z3987,Z172,Z172⟩,(R Z1075 u81 81),(R u98 Z2158 98),(R Z3198 u61 61)⟩,⟨⟨(R u90 Z497 90),Z4087,(R u90 Z497 90),(R u90 Z497 90)⟩,Z1370,Z2365,Z3496⟩,⟨Z638,(R u90 Z1538 90),Z2679,Z3760⟩,⟨Z785,(R u34 Z1910 34),Z2878,Z3901⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u101 101),(R Z4024 u23 23),(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,(R (R Z1181 u71 71) u95 95),Z2253,(R u63 Z3265 63)⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,Z1413,(R u127 (R u103 Z2425 103) 127),Z3575⟩,⟨Z664,Z1646,(R Z2724 u61 61),Z3803⟩,⟨Z811,(R u48 Z2025 48),Z2912,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4045,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1248,(R Z2299 u61 61),Z3327⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,Z1455,(R (R Z2539 u81 81) u114 114),Z3619⟩,⟨Z710,(R u34 Z1719 34),Z2778,Z3835⟩,⟨Z926,Z2070,Z2971,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3970,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z2117,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u90 (R u82 Z1328 82) 90),(R u48 Z2341 48),Z3456⟩,⟨Z618,Z1510,(R (R Z2646 u99 99) u123 123),Z3724⟩,⟨(R Z773 u95 95),(R u98 Z1837 98),(R u127 (R u103 Z2849 103) 127),Z3879⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,(R u18 Z1087 18),Z2185,Z3220⟩,⟨⟨Z516,Z4094,Z516,Z516⟩,(R (R Z1390 u95 95) u123 123),(R Z2377 u112 112),Z3512⟩,⟨Z647,(R Z1550 u86 86),(R (R Z2697 u84 84) u114 114),Z3764⟩,⟨(R u48 Z790 48),(R u34 Z1922 34),Z2884,Z3905⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4030 u23 23),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1199,Z2265,(R u63 Z3269 63)⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,(R u90 Z1423 90),(R u48 (R Z2456 u44 44) 48),Z3589⟩,⟨Z670,(R (R Z1655 u95 95) u128 128),(R Z2748 u125 125),Z3817⟩,⟨Z820,(R u48 Z2031 48),(R (R Z2933 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4049,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1259 u26 26),Z2306,Z3337⟩,⟨⟨Z563,Z4156,Z563,Z563⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3637⟩,⟨Z719,(R u98 Z1730 98),Z2793,Z3847⟩,⟨Z960,Z2083,(R Z2991 u26 26),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z965 u81 81) u84 84),Z2093,(R u90 Z2998 90)⟩,⟨⟨(R u1 Z415 1),Z4055,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u90 Z1267 90),(R Z2325 u125 125),Z3385⟩,⟨⟨(R Z591 u44 44),Z4161,(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z1494 u95 95),Z2606,Z3649⟩,⟨Z725,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2808 63),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3977,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,(R u34 Z2137 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,Z1341,Z2348,Z3465⟩,⟨Z628,(R Z1525 u26 26),Z2655,Z3741⟩,⟨Z778,(R Z1850 u99 99),Z2862,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4015,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2197,(R Z3229 u128 128)⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1400,(R u63 (R u48 Z2392 48) 63),Z3547⟩,⟨Z654,Z1623,Z2704,Z3787⟩,⟨(R u48 Z796 48),(R u103 (R (R Z2005 u99 99) u101 101) 103),Z2901,Z3914⟩⟩,⟨⟨⟨Z353,Z4035,Z353,Z353⟩,Z1217,(R Z2274 u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,(R u90 Z1432 90),(R u48 (R Z2461 u44 44) 48),Z3602⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),Z2753,Z3824⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2047 103),(R (R Z2959 u123 123) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z2106,(R u90 Z3007 90)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2329,Z3428⟩,⟨⟨Z598,Z4165,Z598,Z598⟩,(R (R Z1499 u95 95) u125 125),(R Z2620 u59 59),Z3697⟩,⟨(R Z749 u31 31),Z1799,(R u127 Z2834 127),Z3864⟩⟩,⟨⟨⟨Z141,(R Z3981 u23 23),Z141,Z141⟩,(R (R Z1070 u81 81) u86 86),(R u98 Z2152 98),Z3195⟩,⟨⟨Z486,Z4082,Z486,Z486⟩,(R (R Z1364 u31 31) u59 59),Z2362,Z3491⟩,⟨Z633,(R u90 Z1532 90),Z2670,Z3756⟩,⟨Z782,(R Z1875 u39 39),Z2869,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4020 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1177 u95 95),(R (R Z2221 u99 99) u123 123),(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z530,Z4114,Z530,Z530⟩,Z1404,(R u127 Z2420 127),Z3561⟩,⟨Z659,(R Z1630 u31 31),Z2716,Z3799⟩,⟨Z806,(R u103 (R (R Z2009 u71 71) u99 99) 103),(R Z2909 u128 128),Z3918⟩⟩,⟨⟨⟨Z395,Z4040,Z395,Z395⟩,(R (R Z1231 u84 84) u86 86),Z2283,Z3321⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,Z1447,Z2525,Z3616⟩,⟨Z704,(R u98 (R u65 Z1695 65) 98),Z2767,Z3830⟩,⟨(R u18 Z890 18),Z2064,Z2965,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u18 Z985 18),Z2114,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u90 (R u82 Z1322 82) 90),(R u48 Z2333 48),Z3439⟩,⟨Z613,Z1504,(R Z2642 u123 123),Z3718⟩,⟨Z763,(R u34 Z1812 34),(R u127 Z2843 127),Z3874⟩⟩,⟨⟨⟨Z185,Z3989,Z185,Z185⟩,(R u18 Z1077 18),(R u98 Z2160 98),(R Z3199 u61 61)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,Z1375,Z2374,Z3498⟩,⟨Z643,(R u90 Z1539 90),Z2681,Z3761⟩,⟨(R u48 Z786 48),(R u34 Z1911 34),Z2880,Z3902⟩⟩,⟨⟨⟨Z262,(R Z4026 u23 23),Z262,Z262⟩,Z1182,Z2257,(R u63 Z3266 63)⟩,⟨⟨Z536,Z4120,Z536,Z536⟩,Z1414,(R u127 Z2427 127),Z3578⟩,⟨Z666,Z1649,(R Z2726 u61 61),Z3806⟩,⟨Z814,(R u48 Z2026 48),Z2921,Z3923⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4046,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1251,(R Z2300 u61 61),Z3328⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,Z1464,(R u34 (R u18 Z2551 18) 34),Z3620⟩,⟨Z711,(R u34 Z1720 34),Z2781,Z3837⟩,⟨Z937,Z2076,Z2977,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3971,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R u34 Z2122 34),Z3111⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 (R u82 Z1329 82) 90),(R u48 Z2342 48),Z3458⟩,⟨Z619,Z1514,Z2647,Z3733⟩,⟨(R (R Z774 u71 71) u95 95),(R u98 Z1838 98),(R u127 Z2850 127),Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),(R (R Z2191 u44 44) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z517,Z4095,Z517,Z517⟩,(R (R Z1392 u95 95) u123 123),(R Z2381 u112 112),Z3517⟩,⟨Z648,Z1606,(R (R Z2699 u84 84) u114 114),Z3765⟩,⟨Z791,(R u98 Z1942 98),Z2885,Z3907⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4031 u23 23),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1200,Z2269,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,(R u90 Z1424 90),(R u48 (R Z2457 u44 44) 48),Z3591⟩,⟨Z671,(R (R Z1656 u95 95) u128 128),(R Z2749 u101 101),Z3818⟩,⟨(R Z825 u112 112),(R u103 Z2040 103),(R (R Z2934 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨Z405,Z4050,Z405,Z405⟩,(R Z1260 u26 26),Z2309,Z3339⟩,⟨⟨Z564,Z4157,Z564,Z564⟩,(R (R Z1471 u31 31) u61 61),Z2594,Z3639⟩,⟨Z720,(R u98 Z1731 98),(R (R Z2802 u86 86) u114 114),Z3848⟩,⟨Z961,Z2086,Z2992,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z967 u81 81) u84 84),Z2096,(R u90 Z3001 90)⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u90 Z1268 90),(R (R Z2326 u101 101) u125 125),Z3412⟩,⟨⟨Z592,Z4162,Z592,Z592⟩,(R (R Z1495 u95 95) u125 125),Z2613,Z3651⟩,⟨Z731,Z1754,(R u63 Z2811 63),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,Z1343,Z2349,Z3467⟩,⟨Z630,(R u90 Z1527 90),Z2656,Z3745⟩,⟨Z779,Z1860,Z2863,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4017 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1159,Z2200,(R u63 Z3234 63)⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,Z1401,(R u63 Z2394 63),Z3553⟩,⟨Z656,(R Z1627 u31 31),Z2706,Z3789⟩,⟨(R u48 Z797 48),(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),Z2904,Z3915⟩⟩,⟨⟨⟨Z357,Z4036,Z357,Z357⟩,Z1218,(R Z2275 u112 112),Z3317⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u90 Z1433 90),Z2488,Z3613⟩,⟨Z700,(R u34 (R u1 Z1668 1) 34),Z2755,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,(R (R Z2960 u123 123) u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3963 u23 23),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z981 18),Z2109,(R u90 Z3010 90)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u48 Z2330 48),Z3432⟩,⟨⟨Z601,Z4166,Z601,Z601⟩,Z1500,Z2621,Z3703⟩,⟨(R Z750 u31 31),(R u34 Z1800 34),(R u127 Z2837 127),Z3866⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,(R (R Z1072 u81 81) u86 86),(R u98 Z2154 98),Z3196⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R (R Z1366 u31 31) u59 59),Z2363,Z3493⟩,⟨Z634,(R u90 Z1533 90),Z2673,Z3758⟩,⟨Z783,Z1905,Z2871,Z3897⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4021 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u71 71) u95 95),(R (R Z2222 u99 99) u123 123),(R u127 Z3260 127)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1411,(R u127 (R u103 Z2422 103) 127),Z3572⟩,⟨Z660,(R Z1631 u31 31),(R Z2721 u61 61),Z3800⟩,⟨Z808,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),(R Z2910 u128 128),Z3919⟩⟩,⟨⟨⟨Z398,Z4042,Z398,Z398⟩,(R (R Z1234 u84 84) u86 86),Z2285,Z3323⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,Z1452,(R (R Z2537 u81 81) u114 114),Z3617⟩,⟨Z705,(R u34 Z1714 34),Z2768,Z3831⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2065,Z2966,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3967,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z986 18),Z2115,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4066,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u90 (R u82 Z1323 82) 90),Z2335,Z3445⟩,⟨Z614,Z1508,(R Z2643 u99 99),Z3719⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1815 34),(R u127 (R u103 Z2846 103) 127),Z3875⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3995,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z1081 18),(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1381,Z2375,Z3500⟩,⟨Z645,Z1542,Z2690,Z3762⟩,⟨(R u48 Z787 48),(R u34 Z1916 34),Z2881,Z3903⟩⟩,⟨⟨⟨Z275,(R Z4028 u23 23),Z275,Z275⟩,Z1196,Z2258,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z539,Z4121,Z539,Z539⟩,(R Z1415 u26 26),(R u127 (R u103 Z2428 103) 127),Z3579⟩,⟨Z667,(R Z1653 u95 95),Z2733,Z3813⟩,⟨Z815,(R u48 Z2028 48),Z2922,Z3924⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4047,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1254,(R Z2302 u61 61),Z3333⟩,⟨⟨Z560,Z4154,Z560,Z560⟩,(R Z1468 u31 31),(R u34 (R u18 Z2557 18) 34),Z3632⟩,⟨Z714,(R u34 Z1723 34),Z2782,Z3840⟩,⟨(R Z938 u23 23),Z2077,(R Z2989 u26 26),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3973,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4073,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u90 (R u82 Z1332 82) 90),(R u48 Z2343 48),Z3460⟩,⟨Z620,Z1515,Z2652,Z3735⟩,⟨(R (R Z775 u71 71) u95 95),(R u98 Z1839 98),(R u127 (R u103 Z2852 103) 127),Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4009,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1089 18),(R (R Z2193 u44 44) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z518,Z4096,Z518,Z518⟩,(R (R Z1393 u95 95) u123 123),Z2382,Z3521⟩,⟨Z650,Z1617,Z2700,Z3767⟩,⟨(R u48 Z792 48),(R u98 Z1943 98),Z2892,Z3908⟩⟩,⟨⟨⟨Z302,(R Z4032 u23 23),Z302,Z302⟩,Z1202,(R Z2270 u112 112),(R u63 Z3271 63)⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,Z1426,(R u48 (R Z2458 u44 44) 48),Z3593⟩,⟨Z681,(R (R Z1657 u95 95) u128 128),(R (R Z2750 u101 101) u125 125),Z3820⟩,⟨(R Z827 u112 112),(R u103 Z2041 103),(R (R Z2935 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨Z406,Z4051,Z406,Z406⟩,(R u90 Z1262 90),Z2315,Z3341⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R (R Z1473 u31 31) u61 61),Z2597,Z3641⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2804 u86 86) u114 114),Z3849⟩,⟨Z962,Z2088,Z2994,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
