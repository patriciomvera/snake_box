import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2360721 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146124410372118) (lf 203416228479026) (lf 141838208024582)) (node (lf 1543675923) (lf 127008023060679) (lf 3424599) (lf 1543675923)) (node (lf 6509830175) (lf 14363025554) (lf 117659958689846) (lf 6509830175)) (node (lf 7315234859) (lf 1859683) (lf 7315234859) (lf 7315234859))) (node (node (lf 13355901063) (lf 8120705081) (lf 136904768684216) (lf 13355901063)) (node (lf 47832447049751) (lf 15638143177) (lf 3359091) (lf 47832447049751)) (node (lf 106113677910161) (lf 1540279456911376406) (lf 126458870415456) (lf 106113677910161)) (node (lf 97318524510375) (lf 66528037642343) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 112709673787531) (lf 1548349) (lf 3359007) (lf 112709673787531)) (node (lf 2080612379) (lf 14832738445) (lf 3506557) (lf 2080612379)) (node (lf 30239724216359) (lf 123709622509781) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030849709) (lf 1941675) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96217938911371) (lf 106115557105825) (lf 3391803) (lf 96217938911371)) (node (lf 8117414157133615890572) (lf 16174948553) (lf 123155772080156) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 12839366271999003951132) (lf 11879653543) (lf 11879653543)) (node (lf 1466419) (lf 843823) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 828762948696850582) (lf 136905641074869) (lf 9799024774)) (node (lf 12013723795) (lf 1035945575462789254) (lf 3318163) (lf 12013723795)) (node (lf 4362346525) (lf 14564368595) (lf 123158187999296) (lf 4362346525)) (node (lf 11611234445) (lf 7047274595) (lf 11611234445) (lf 11611234445))) (node (node (lf 1006739467) (lf 106115288719529) (lf 3162371) (lf 1006739467)) (node (lf 100615985488007) (lf 1663115) (lf 3539315) (lf 100615985488007)) (node (lf 123708011454621) (lf 118761685926086) (lf 136354877866086) (lf 123708011454621)) (node (lf 96768768688270) (lf 132506789404841) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1171471) (lf 499741) (lf 3522847) (lf 1171471)) (node (lf 87421711769739) (lf 14027382927) (lf 86871082516496) (lf 87421711769739)) (node (lf 127005338443943) (lf 136903762043081) (lf 127005338443943) (lf 127005338443943)) (node (lf 132504104607919) (lf 15235375275) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 10671480967) (lf 106115490054304) (lf 3350935) (lf 10671480967)) (node (lf 1288047087694561294) (lf 132506252353741) (lf 100066161770526) (lf 1288047087694561294)) (node (lf 12416589993) (lf 123160135106716) (lf 12416589993) (lf 12416589993)) (node (lf 1482805) (lf 7584161873) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 1693419988130267224) (lf 4765048839)) (node (lf 14161436819) (lf 7047159881) (lf 3490145) (lf 14161436819)) (node (lf 53330676293661) (lf 14832836821) (lf 1753174) (lf 53330676293661)) (node (lf 15906250925) (lf 128108608413863) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403029131) (lf 136902151184553) (lf 3326211) (lf 10403029131)) (node (lf 819742003734659206) (lf 14027432139) (lf 3449251) (lf 819742003734659206)) (node (lf 1008911880453079184) (lf 1777753) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35737416622097) (lf 136905372803241) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 103915929829532) (lf 3309863) (lf 96216999387275)) (node (lf 85837127663781805736280084) (lf 13960265870) (lf 123154966773776) (lf 85837127663781805736280084)) (node (lf 127005338427527) (lf 1117015867454570708) (lf 127005338427527) (lf 127005338427527)) (node (lf 132503030833297) (lf 7584194605) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 97317584773263) (lf 1679561) (lf 3506497) (lf 97317584773263)) (node (lf 87971601760398) (lf 132505178546321) (lf 123155906297886) (lf 87971601760398)) (node (lf 15637881001) (lf 1585320401323098144) (lf 15637881001) (lf 15637881001)) (node (lf 16443154611) (lf 132506789224625) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 4362543159) (lf 136904835801273) (lf 10134610055)) (node (lf 1237015) (lf 13490512009) (lf 3342691) (lf 1237015)) (node (lf 53330676293649) (lf 9003002018649834406036) (lf 1835104) (lf 53330676293649)) (node (lf 8707709976289488486540) (lf 1044962122311188646) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 172627352502314) (lf 3547567) (lf 11476885643)) (node (lf 963870386419851398) (lf 14832771277) (lf 3375485) (lf 963870386419851398)) (node (lf 1482921) (lf 6510288983) (lf 1482921) (lf 1482921)) (node (lf 62126769446953) (lf 1117024664621220008) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9731956871) (lf 1441187618913386528) (lf 3424567) (lf 9731956871)) (node (lf 6936696433977169445004) (lf 15101206733) (lf 86871887822876) (lf 6936696433977169445004)) (node (lf 1035927981128999046) (lf 1810525) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132504104607889) (lf 132507057627309) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 3227973) (lf 7674566190327676371080)) (node (lf 18144022470673) (lf 5839167571) (lf 1425454) (lf 18144022470673)) (node (lf 11745468587) (lf 123709823844560) (lf 11745468587) (lf 11745468587)) (node (lf 16443220149) (lf 132506722107568) (lf 16443220149) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 2007157) (lf 1138823)) (node (lf 5570256915) (lf 15503909063) (lf 3490135) (lf 5570256915)) (node (lf 35736342749201) (lf 6241820755) (lf 1490998) (lf 35736342749201)) (node (lf 7315365933) (lf 23757373539) (lf 7315365933) (lf 7315365933))) (node (node (lf 13356032135) (lf 8120639529) (lf 208914994790460) (lf 13356032135)) (node (lf 100615985488019) (lf 14564270217) (lf 3391859) (lf 100615985488019)) (node (lf 123708011454623) (lf 119311441748119) (lf 131956428636256) (lf 123708011454623)) (node (lf 97318524510351) (lf 13282160193960348811304) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 112710479126669) (lf 4362575925) (lf 3408159) (lf 112710479126669)) (node (lf 2080595987) (lf 8707854109071898132620) (lf 3539325) (lf 2080595987)) (node (lf 30239724199943) (lf 136903762043093) (lf 30239724199943) (lf 30239724199943)) (node (lf 106114751783081) (lf 15906463915) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 10671480971) (lf 106115288670369) (lf 3440955) (lf 10671480971)) (node (lf 1302559) (lf 16175079633) (lf 126454307012636) (lf 1302559)) (node (lf 12416524455) (lf 123709890928797) (lf 12416524455) (lf 12416524455)) (node (lf 450611) (lf 1974385) (lf 450611) (lf 450611)))) (node (node (node (lf 1543626759) (lf 101167352135846) (lf 16645005492) (lf 1543626759)) (node (lf 14161207443) (lf 5436416071) (lf 3375457) (lf 14161207443)) (node (lf 6509830173) (lf 14832804051) (lf 126456722931776) (lf 6509830173)) (node (lf 15906218155) (lf 57731273482279) (lf 15906218155) (lf 15906218155))) (node (node (lf 1812062219) (lf 136902151184567) (lf 3187075) (lf 1812062219)) (node (lf 118208171532423) (lf 6241787981) (lf 3252619) (lf 118208171532423)) (node (lf 123708011454609) (lf 118761685926038) (lf 136355548954736) (lf 123708011454609)) (node (lf 96768768655502) (lf 136904835915977) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 25840603766799) (lf 4362575901) (lf 3178789) (lf 25840603766799)) (node (lf 85772310036618) (lf 13960298694) (lf 105562780467216) (lf 85772310036618)) (node (lf 127005875314855) (lf 136904298930389) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030849681) (lf 1663147) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 11745222791) (lf 106115489988768) (lf 3375425) (lf 11745222791)) (node (lf 88521357582479) (lf 123709085556881) (lf 105563719991326) (lf 88521357582479)) (node (lf 11879653513) (lf 123160135041180) (lf 11879653513) (lf 11879653513)) (node (lf 12416622771) (lf 7584161841) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 1693419988130267192) (lf 9597689991)) (node (lf 1220629) (lf 14027399367) (lf 3514795) (lf 1220629)) (node (lf 4362346513) (lf 16443449557) (lf 123159664394326) (lf 4362346513)) (node (lf 12684992653) (lf 127008828350631) (lf 12684992653) (lf 12684992653))) (node (node (lf 10403045515) (lf 864792845495992488) (lf 3350935) (lf 10403045515)) (node (lf 963857191810515078) (lf 14832738507) (lf 3539321) (lf 963857191810515078)) (node (lf 1008911880453062800) (lf 53332287348821) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35737416605713) (lf 1117024664621465768) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 9731956875) (lf 35738222010417) (lf 3244331) (lf 9731956875)) (node (lf 85837127663781805736280076) (lf 13557612686) (lf 126453501706256) (lf 85837127663781805736280076)) (node (lf 127005875298439) (lf 1117012018962530504) (lf 127005875298439) (lf 127005875298439)) (node (lf 106114751733905) (lf 1639371844329504812) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114910844559501) (lf 1745097) (lf 3522881) (lf 114910844559501)) (node (lf 87421510402190) (lf 132506252353681) (lf 126454441230366) (lf 87421510402190)) (node (lf 15637749897) (lf 1585320401323032608) (lf 15637749897) (lf 15637749897)) (node (lf 12685090997) (lf 132506990739664) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 66524816023607) (lf 136905574121688) (lf 11208351879)) (node (lf 3691241495) (lf 14564335817) (lf 3211625) (lf 3691241495)) (node (lf 88521357631633) (lf 1761367) (lf 1884262) (lf 88521357631633)) (node (lf 1433647) (lf 127558852591782) (lf 1433647) (lf 1433647))) (node (node (lf 13624369291) (lf 172627352502298) (lf 3244303) (lf 13624369291)) (node (lf 10330573028833030750228) (lf 15906513101) (lf 3391869) (lf 10330573028833030750228)) (node (lf 1482925) (lf 8120901719) (lf 1482925) (lf 1482925)) (node (lf 62126769446929) (lf 1941731) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96217938927759) (lf 1441187618644951072) (lf 3506487) (lf 96217938927759)) (node (lf 8117288054694580748428) (lf 16174948557) (lf 105563585773596) (lf 8117288054694580748428)) (node (lf 1384489) (lf 6510321749) (lf 1384489) (lf 1384489)) (node (lf 7084346957107568115856) (lf 131957301805228) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 7674638256168252850316) (lf 14430052551) (lf 3293509) (lf 7674638256168252850316)) (node (lf 35736342749213) (lf 5839151123) (lf 126455514972206) (lf 35736342749213)) (node (lf 11611234443) (lf 123709823844512) (lf 11611234443) (lf 11611234443)) (node (lf 1499191) (lf 1085497268139327664) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 101717107859607) (lf 991349) (lf 1204359)) (node (lf 12013707411) (lf 14430036103) (lf 3539287) (lf 12013707411)) (node (lf 53328528793617) (lf 6241853525) (lf 136351656640566) (lf 53328528793617)) (node (lf 11879686315) (lf 1884387) (lf 11879686315) (lf 11879686315))) (node (node (lf 2751602697) (lf 106115288719541) (lf 208914994659388) (lf 2751602697)) (node (lf 118208171532435) (lf 15638012041) (lf 3424627) (lf 118208171532435)) (node (lf 106113677893777) (lf 119311441649815) (lf 136354475212896) (lf 106113677893777)) (node (lf 97318524477583) (lf 136905372803303) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 918828891648401546) (lf 532541) (lf 3440927) (lf 918828891648401546)) (node (lf 2080595979) (lf 14027415751) (lf 3383707) (lf 2080595979)) (node (lf 10847144907794660253702) (lf 123709622509769) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 132503030849705) (lf 1859787) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11745222795) (lf 869298094524989600) (lf 3506491) (lf 11745222795)) (node (lf 1288047087694594070) (lf 15101206673) (lf 131951865233436) (lf 1288047087694594070)) (node (lf 11342766217) (lf 123709890863261) (lf 11342766217) (lf 11342766217)) (node (lf 100617462112403) (lf 7584194665) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 2617368583) (lf 101167352135830) (lf 16443408564) (lf 2617368583)) (node (lf 12013756563) (lf 5973352521) (lf 3408225) (lf 12013756563)) (node (lf 35736342732817) (lf 16443416787) (lf 131954281152576) (lf 35736342732817)) (node (lf 12685025453) (lf 6912794663) (lf 12685025453) (lf 12685025453))) (node (node (lf 2885902347) (lf 136901614297257) (lf 3227907) (lf 2885902347)) (node (lf 118209782210711) (lf 5436448781) (lf 3375481) (lf 118209782210711)) (node (lf 864779649745649808) (lf 118761685827734) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96218677297294) (lf 136904835915945) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 9961448974183116652550) (lf 106115557138589) (lf 3227941) (lf 9961448974183116652550)) (node (lf 86871821664394) (lf 114362766901390) (lf 117657408552976) (lf 86871821664394)) (node (lf 100617059360903) (lf 136904298930377) (lf 100617059360903) (lf 100617059360903)) (node (lf 106114751766673) (lf 129757540335786) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11745353871) (lf 106115221553312) (lf 3408193) (lf 11745353871)) (node (lf 87971601793174) (lf 132505178579089) (lf 117658348077086) (lf 87971601793174)) (node (lf 15637815465) (lf 121510263619740) (lf 15637815465) (lf 15637815465)) (node (lf 12685058227) (lf 7583965233) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 35737953558581) (lf 1693419988130136120) (lf 11208302727)) (node (lf 99516339626131) (lf 14564270279) (lf 3539297) (lf 99516339626131)) (node (lf 6509830161) (lf 14564368533) (lf 131955757547606) (lf 6509830161)) (node (lf 15906349229) (lf 127558852821190) (lf 15906349229) (lf 15906349229))) (node (node (lf 11476787339) (lf 1116994424628740264) (lf 3449251) (lf 11476787339)) (node (lf 963870386419851410) (lf 15906480331) (lf 3187075) (lf 963870386419851410)) (node (lf 160532187676712) (lf 53332287348809) (lf 160532187676712) (lf 160532187676712)) (node (lf 62126769446957) (lf 1080992019110232232) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 87420906365063) (lf 1441187618913452080) (lf 3359031) (lf 87420906365063)) (node (lf 121506840682651) (lf 1712209) (lf 131951059927056) (lf 121506840682651)) (node (lf 819750800968704134) (lf 1117015867454570696) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132504104607913) (lf 16175177933) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 114910844690577) (lf 1745101) (lf 3547567) (lf 114910844690577)) (node (lf 1318945) (lf 8855446076609772716176) (lf 131951999451166) (lf 1318945)) (node (lf 1400875) (lf 1585320401054597152) (lf 1400875) (lf 1400875)) (node (lf 12416622741) (lf 132506990739632) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 8120639543) (lf 136905574121656) (lf 13355835527)) (node (lf 5838725143) (lf 15638077641) (lf 3309929) (lf 5838725143)) (node (lf 106113677910173) (lf 48934106587159) (lf 1966192) (lf 106113677910173)) (node (lf 26941189349415) (lf 127008761233574) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 13624500363) (lf 172627352436762) (lf 3424537) (lf 13624500363)) (node (lf 10330573028833030750216) (lf 14027432077) (lf 3416479) (lf 10330573028833030750216)) (node (lf 12081004712) (lf 8120967257) (lf 12081004712) (lf 12081004712)) (node (lf 106114751783085) (lf 15906660555) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10671497359) (lf 106115557171377) (lf 3522871) (lf 10671497359)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 117658213859356) (lf 8117414157133615939732)) (node (lf 3825541159) (lf 6510321741) (lf 3825541159) (lf 3825541159)) (node (lf 8855234388183685070992) (lf 925799) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850312) (lf 15503794375) (lf 3342661) (lf 7674638256168252850312)) (node (lf 2214846481) (lf 118211795902611) (lf 131953073193006) (lf 2214846481)) (node (lf 11745452171) (lf 123709823778976) (lf 11745452171) (lf 11745452171)) (node (lf 1396146674501828646) (lf 203417436569650) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 1204363) (lf 100617327796375) (lf 958517) (lf 1204363)) (node (lf 10403111059) (lf 15503777927) (lf 3244381) (lf 10403111059)) (node (lf 2214830097) (lf 7852433429) (lf 1572928) (lf 2214830097)) (node (lf 12684992683) (lf 1892455) (lf 12684992683) (lf 12684992683))) (node (node (lf 109962438189190) (lf 136901614297269) (lf 208914457788476) (lf 109962438189190)) (node (lf 118209782145171) (lf 1679563) (lf 3506547) (lf 118209782145171)) (node (lf 123705863938193) (lf 118211661586583) (lf 131956831289446) (lf 123705863938193)) (node (lf 96768768688294) (lf 132506789404873) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 918828892453707914) (lf 499757) (lf 3490079) (lf 918828892453707914)) (node (lf 87421711769747) (lf 14027415695) (lf 85771570872336) (lf 87421711769747)) (node (lf 100617059377319) (lf 136904298930391) (lf 100617059377319) (lf 100617059377319)) (node (lf 106114751783057) (lf 1859755) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96217938911367) (lf 106115490054320) (lf 3522875) (lf 96217938911367)) (node (lf 1288047087694594062) (lf 16174948497) (lf 136349911810076) (lf 1288047087694594062)) (node (lf 15637749927) (lf 123160135106764) (lf 15637749927) (lf 15637749927)) (node (lf 12081062034) (lf 7584194609) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 4764852231) (lf 101167352037526) (lf 2039929) (lf 4764852231)) (node (lf 14161240211) (lf 7047094345) (lf 3440993) (lf 14161240211)) (node (lf 53328528777233) (lf 14295916693) (lf 136352327729216) (lf 53328528777233)) (node (lf 11879686285) (lf 128108608643239) (lf 11879686285) (lf 11879686285))) (node (node (lf 9597722763) (lf 136902151184565) (lf 3293443) (lf 9597722763)) (node (lf 118209782145159) (lf 7315628109) (lf 3424633) (lf 118209782145159)) (node (lf 1008894837821505680) (lf 118211594469526) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1450033) (lf 136905372803273) (lf 1450033) (lf 1450033))) (node (node (lf 87420906365067) (lf 106115557073053) (lf 3326245) (lf 87420906365067)) (node (lf 1286173) (lf 13960298638) (lf 1179664) (lf 1286173)) (node (lf 127005875364007) (lf 1008925627905638600) (lf 127005875364007) (lf 127005875364007)) (node (lf 132504104607917) (lf 1941613) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 6420178585566483398790) (lf 178126521466952) (lf 3440961) (lf 6420178585566483398790)) (node (lf 87971601793166) (lf 132506252353737) (lf 1294366) (lf 87971601793166)) (node (lf 12416524425) (lf 1843297) (lf 12416524425) (lf 12416524425)) (node (lf 12148170901) (lf 132507057660081) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 35737953558569) (lf 1693419987324829752) (lf 13355786375)) (node (lf 116560313360530) (lf 15638012103) (lf 3195235) (lf 116560313360530)) (node (lf 6510092321) (lf 16443482325) (lf 136353804124246) (lf 6510092321)) (node (lf 15906218125) (lf 127558852821158) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624270987) (lf 1116998273120764072) (lf 3514795) (lf 13624270987)) (node (lf 963870385950048390) (lf 13758980237) (lf 3219847) (lf 963870385950048390)) (node (lf 1417385) (lf 66526963769431) (lf 1417385) (lf 1417385)) (node (lf 35737416572945) (lf 1117020816129196200) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 96216999387271) (lf 1441187618913452064) (lf 3408183) (lf 96216999387271)) (node (lf 103914386186381) (lf 62128917192721) (lf 136349106503696) (lf 103914386186381)) (node (lf 1035923583082487942) (lf 1117015867454554312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 16175177901) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 14228750536) (lf 3178821) (lf 6493974569610265067656)) (node (lf 2214846493) (lf 1728595) (lf 136350046027806) (lf 2214846493)) (node (lf 1342097980676988938) (lf 123709622460577) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16443187381) (lf 132506990543024) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 4362543157) (lf 136905573990584) (lf 11208417415)) (node (lf 5838921751) (lf 14027399305) (lf 3309933) (lf 5838921751)) (node (lf 123705863954589) (lf 1540279456911474710) (lf 2031736) (lf 123705863954589)) (node (lf 3154468903) (lf 1908841) (lf 3154468903) (lf 3154468903))) (node (node (lf 95117487743115) (lf 172626681348122) (lf 3490077) (lf 95117487743115)) (node (lf 1269787) (lf 15906611405) (lf 3441021) (lf 1269787)) (node (lf 1368103) (lf 8120901705) (lf 1368103) (lf 1368103)) (node (lf 97318524526737) (lf 1941707) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 11745239183) (lf 106115557171361) (lf 3359035) (lf 11745239183)) (node (lf 8117414155484147122316) (lf 15101206729) (lf 1277980) (lf 8117414155484147122316)) (node (lf 3825606697) (lf 6510321693) (lf 3825606697) (lf 3825606697)) (node (lf 8855301943827363070096) (lf 925743) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 7674638256168252833928) (lf 13490512007) (lf 3359063) (lf 7674638256168252833928)) (node (lf 4362346527) (lf 14228807826) (lf 105565330604086) (lf 4362346527)) (node (lf 3288703019) (lf 123709555343520) (lf 3288703019) (lf 3288703019)) (node (lf 1396146674501828630) (lf 203417436438578) (lf 1396146674501828630) (lf 1396146674501828630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea296c29b04ed 0x13f227dc52707be 0x13ee27d83dd07c2 0x11ac220c4c50881) (w 0x14be16e82ce89fb 0x10e4239453180be 0x14a419e852088e7 0x96c21b84708a67)) (q (w 0x12c42574535888e 0xd5a29cc46f0a6f 0x12c4247453b8536 0xe8420844af895e) (w 0x14f6220848a8743 0x117a29fc4c50959 0x1506245845f898a 0x149e29382d709a5))) (q (q (w 0xee229fc53f08a9 0x64168454382ce 0x151e158852c8a8b 0x10e4224454985a2) (w 0x152e06380ee8893 0x134a2a4c54905a5 0xb42266c4cd0506 0x2b4079454d85ca)) (q (w 0xa5c1c883b68a9f 0x95612282548aa3 0x154e14982db04ed 0x3a22aac12301e1) (w 0xc242a34557888a 0x121c25584788a8f 0x3a22acc36104de 0x123227ec25909fa)))) (q (q (q (w 0xdfa2adc4bb097a 0x1b4077455d85c6 0x158624984908abf 0x754136456388e2) (w 0x10d621a84588acb 0x11b22b3c53d06e5 0x11822b4c4bb097a 0x15ae2218461897a)) (q (w 0x9622b6c2830595 0x18c00445638ac6 0x15c616c82768adf 0x105222ac4c508a9) (w 0x115423545738a72 0x15de21b845a8aeb 0x1114240c4b10901 0x11fe262847e8af3))) (q (q (w 0x8422bdc4350889 0x11fc245457d829e 0x12ee25e84ba8aff 0x3ba21bc437088d) (w 0x6f409e444780c6 0x160e03681a88b03 0x10ce09a8433089d 0x3ca227c1c30b01)) (q (w 0x724133458180da 0x8ec23084568b0b 0x12c42ab45878402 0xacc1be445988b2) (w 0x155e03682d9059e 0x1ba2c4c1cf04d5 0x162e16882cb006e 0xdf416582b304ed))))) (q (q (q (q (w 0x163e0f6820a8b1b 0x113a2c6c2d90b19 0x6b22c7c14f0b1e 0x14d40744591829e) (w 0x154c1ec83f28a6b 0xbf419543d984ee 0xfd414e83b68aa7 0x7c40f3459387ee)) (q (w 0xa6c15083f88b2b 0xa6c15882f48b2f 0xf6a2ccc2d105a6 0x9d417a42bb8576) (w 0xa1c168459b84e6 0x4dc09d82348b3b 0x129625884a48b3f 0x95a250c4c50941))) (q (q (w 0x168621284c58ad2 0xb422d1c1f304a1 0x12d421445a585aa 0x169e19e8414896b) (w 0x128a2d4c40509ed 0x10a400044a3897a 0xa4c14444298856 0x12f601082d08857)) (q (w 0xb3a1ffc40507fd 0x99a215c2d30856 0x4e42d5c1d504a2 0xb8413b45ad826e) (w 0x10e621c84668b5f 0x169a233c4050849 0x1a407845a7843a 0x12be25784168b63)))) (q (q (q (w 0x7fa2d9c21b09d5 0x6a22dac2570aea 0x6a22dbc187031a 0x78c11d45b982c2) (w 0x16f611482668b77 0xde22dfc3a707e5 0x87428745c185c6 0x9ec1a082768b87)) (q (w 0xcb22e2c32f0656 0xcb22e3c34504f6 0xc241858379058a 0xb162e385c504ee) (w 0x136a2e2c28305a5 0x8c19745c78492 0xc4413b45c9803e 0x173603682ce8b97))) (q (q (w 0xcb22e7c27b0595 0x5b41db45478a8e 0x9da2e8c3f307ee 0xcba2e9c341068a) (w 0xd3413b45d5850a 0x175e09b8236869b 0x10322ecc5d30659 0x176e20d842103ee)) (q (w 0x1776202833b0829 0x106c20f81710769 0x17860be81ac8bbf 0xb4a2b8c2df0ae1) (w 0xb8c16545e380da 0x8340b181568bcb 0x7cc13545e78422 0x12d423b45e984da)))))) (q (q (q (q (q (w 0x9da23bc26f0002 0x13c07742ef85de 0x3bc0438554896b 0xdf414d837a8aab) (w 0x17b604580b68bd7 0xdaa2b1c56306e1 0xdd21b4c36904ea 0xe4c1c2436b85ae)) (q (w 0x17c60f2820c8bdf 0x17ce09582eb06f9 0x9601282230179 0x2f614e82930735) (w 0x7fa111c3470655 0x92c12b445988b2 0x15ce2b982568beb 0x17de19383250631))) (q (q (w 0x9a2fcc1d507e9 0x5bc00bc0170532 0x17ee1d283f88533 0x15fe190857f06e9) (w 0x17f60d7839f07f1 0xbba1a6c34b0699 0x14f41ba42e985d2 0x14f606080e485df)) (q (w 0x1fc03d8013004d 0x17fe141832e8027 0x162a2dcc5b90359 0xb3a300c2d10036) (w 0xb42301c03b0066 0x15dc241460580ba 0x15ee2bd81fe8aef 0xe34100460781ca)))) (q (q (q (w 0xc7c2bc80e8871b 0x182617780e48af3 0x182e0a583a9072d 0x109a23ec47d04dd) (w 0x124c24145698ad2 0x15062a083728907 0xb2a22ec47508b9 0xb4a00ec2cf003a)) (q (w 0x130421344758042 0xa22248c4910926 0x83a00ec2cb003a 0x55a306c0230042) (w 0x183e105820d003e 0x83a308c0a101c9 0x22c106461382d2 0x185e0a583968c2b))) (q (q (w 0xe7223cc47904dd 0x150c1ce4619850e 0xa9c00e4543872a 0x186e0b383b4803b) (w 0x9ba30ec3570655 0x2840ff426f88f6 0x187e120826688f7 0x18861be831106fd)) (q (w 0xfca311c2830651 0x8842b94625874a 0x18a6115841e8c4f 0x163a315c0610bc1) (w 0x9c42c6425d84ba 0x10be21780008b1b 0x2218c4310001 0x112c09a4001885a))))) (q (q (q (q (w 0x4d62268134885b 0x10fa21ec4b10879 0x12dc24b443f8926 0x625580008897) (w 0x11e209ac4ab0269 0x1224217444d8956 0x9be244826e885f 0x1542218c4690861)) (q (w 0x93c135446982ce 0x12262b4825888f3 0xd94175812706f9 0x96c29c841685d7) (w 0x125e22480e88927 0x1222255c0050195 0xfcc1fc83cf035e 0x84c30f4489874a))) (q (q (w 0x12de0b0820a8963 0x127a2a8c01b0011 0x3c21e9c3d304de 0xcec313405580aa) (w 0x9a40c681dc893f 0x9d41ab456984da 0xca404582fe8b1f 0x764135461f865a)) (q (w 0x4940ec826c8c5b 0x10942ad83708c5f 0x18ce22881448c63 0x18d61ce8297072d) (w 0x3922c7c2710b1d 0x23410645678ace 0x18e6174837c8c6f 0x18e631c834106f5)))) (q (q (q (w 0xa4e13982930c3d 0xa0613982810c3d 0x109410984030839 0x123423984bb04ae) (w 0x122416a8373092a 0x4d422981768807 0x5de1d28402826b 0xdca201c22b04cd)) (q (w 0x8c0aa44538922 0x79a244c397072a 0x1246108820f03d6 0x9da31dc0a902a6) (w 0x176a31ec3490686 0xae4296463f862e 0xebc2ed452d8622 0xf541f9464184e6))) (q (q (w 0x191612282568c87 0x76a323c24504b1 0x4e420641db830a 0xe3c1074649876a) (w 0xba432144198832 0x5de12281768c87 0x2c2325c56106e9 0x46c077464d8006)) (q (w 0xf5413b464f80ba 0x194e05285528ca3 0xcb232ac409083d 0xb4a2a2c2850a8a) (w 0x14c004465780a6 0x9ec30f465980b2 0xd4167465b84e6 0x105c1f5825a8cbb))))))) (q (q (q (q (q (q (w 0x6d40dc843287d7 0x6e605080e8836b 0x172a32fc22b04d1 0xaa416742b38566) (w 0x14be153852e8cc3 0xe942b682b507e5 0xa9c16542b585b6 0x16be16d85ae8cc7)) (q (w 0x722e7c2e10b9d 0xec077401d84e2 0x9aa333c2d30ccb 0x73c1fb8669832a) (w 0x169613c85a48cd7 0x16d2336c28705a5 0x18622dac24503c6 0xa1c1cd466f82a6))) (q (q (w 0xc2417f467182a6 0xcb404586228ce7 0x21c2ff46758506 0xa842a14677811e) (w 0x9fc1684679872a 0x15ce202857284ff 0x116233dc0a301d9 0xafc1f9467d8136)) (q (w 0xe941ca467f84ee 0x1a0e16c834c8d03 0x1032342c2310841 0x1a2620e86878626) (w 0x18c61af810f0c61 0xd5a345c05d01e1 0x22c00443578612 0xa14196468d803e)))) (q (q (q (w 0x92c1af85628d1f 0x141611085048497 0x10c2213c249084d 0x9da218c0c3018a) (w 0xde4348c36506c6 0x90c10f82568d27 0x90e1538530843f 0x6aa298c2490c61)) (q (w 0xf2c0d4405780ae 0x1a561f781a88c63 0xb4a34bc1c10351 0x5640d6469980ca) (w 0x1a760be869b8b72 0xd3234fc0230359 0x6aa321c34b0c86 0xf041fb46a18396))) (q (q (w 0x1a9603682d08d47 0xd461a8827306a9 0x11e21aac2e506f9 0x9341344479839a) (w 0x1ec0b580168d4f 0x17c0d5401780f2 0x1aae126813c8d53 0xa9400946ad849e)) (q (w 0x56203fc07f02e6 0x484136417382ce 0x1abe0a481a6854b 0x36c06e81930089) (w 0x6f40e6806e8d63 0xb42359c007000a 0x106a35ac28500b2 0x19242ef463f8c7e))))) (q (q (q (q (w 0xb8416545db8bb6 0xca4346832c8bbf 0x4dc0e085928653 0x1ade339832c8c93) (w 0x4ca35cc0890011 0x151c16846bb8392 0xa142ea85e30a8f 0x1afe14185988d7b)) (q (w 0x1af2360c14f041d 0x199a35ec06d0156 0x59c0aa466780c6 0x3b21cac395073a) (w 0xcb2361c0a50cee 0xa1614285d50612 0xe72362c0a501d9 0xa0c1ca46c78506))) (q (q (w 0x58c0f3820c872b 0x1b2624881570272 0x7f2365c1f10839 0x151c2ff46cd83c6) (w 0xe6a2a3c2830b8a 0x6c24846cf8506 0x6c432346d18d92 0x2a405180088da7)) (q (w 0x82c05486b88dab 0xb8414446d7841e 0x1b6e034859c8db3 0x194236ec2b306f9) (w 0xa5c14446df8b2e 0x1b8e14a82888dc3 0xfca372c0c901dd 0x28418f46e7875e)))) (q (q (q (w 0x1ba60508458863f 0xde41bf80d506d9 0x69c019855081ab 0x23410845518352) (w 0x1bb60bc81ac8dd7 0x147a273c33d09cd 0x31c36246ef867a 0xb0e1b482c28d8b)) (q (w 0x9c413a82ff0c39 0x1bc61af84de8c3b 0x36406e82c10089 0x9c4139836c8de7) (w 0x1bd6378851884e3 0x9b22f5c2710bd5 0x7c0d546f78462 0x1bee35c86f98032))) (q (q (w 0x186a37ec3850799 0x1bfe20e841f0542 0xc4c139861b0841 0xfd2380c6ff081a) (w 0xba41bc4703874a 0x1c16173812e85d3 0x83c032806b0d71 0x1c12383c1ab0416)) (q (w 0x1c261fb870585c6 0x1362385c2a10771 0xeb41cb470d8216 0x1c4615480088e1f) (w 0x1c4e172805f059d 0x82a38ac0f504d9 0x8c19447178456 0xa741dc43298006)))))) (q (q (q (q (q (w 0x1c6e11584208e33 0x1c7619d83390a49 0x19ea289c33d0a25 0x6a2375c0a30dd6) (w 0x1c7e14e83b507e2 0x145e38e85130a2d 0x69a390c1f10415 0x2240f34035806a)) (q (w 0x1c96107820b0e47 0x4f201ac0350355 0xc4c36f4727839e 0xb4236fc421083a) (w 0x15c2370c6e10e3e 0xdfa394c37d0682 0x274280472b8ba6 0x144e19d85128a03))) (q (q (w 0x1a5a170c2e10dcd 0xa6c149469782f2 0x163613a858c8527 0x92a31dc0050c75) (w 0x1405c424b8222 0xd2432d40b5816a 0x196e2dc86e08173 0x6000843b0099)) (q (w 0x3c2026c14d0921 0x31c379443b803e 0x1b86003824d012a 0x5ca255c0030955) (w 0x99a373c0230722 0x89409e46f3844a 0x1cbe1a686288e5b 0x17c2174c27105d1)))) (q (q (q (w 0x1b642f145f18146 0x140ab46d98b9a 0x7b4398c72503ce 0x1cd60f6820c8e67) (w 0x164a164c2c90739 0x83a39bc14f028e 0x31c33d47398032 0x1cf60a786fe8e77)) (q (w 0x154239fc10b09b5 0x18d41dc45518072 0x17c409e4635872e 0x1b9603086e48e83) (w 0x223a1c11d0d4d 0x107236bc6d7029a 0x194004474583f2 0x12f23a4c06b0e8f))) (q (q (w 0x7c4106474b80d6 0x2a4104474d883a 0x28c31b474f829a 0xc154842a8c6f) (w 0x1b5431b85808ea3 0x166c1a746378dae 0x1d5602f812e8ea7 0x2ca2dec1d50b79)) (q (w 0x1ac33647578042 0x1d6601182d08cdb 0x2ca3adc3470165 0xa542e5475d864a) (w 0x1ce22e5c32b065e 0xa6c21047398036 0x29c106429d853a 0x1d860a7820a8ebf))))) (q (q (q (q (w 0x156e1b8855b08cd 0x1c6a3b1c2e307f1 0x70c35747658d12 0x1d9e1ee84f28d5f) (w 0x1a1e20e86870841 0x10723b4c231075a 0x78c0ff476b8462 0x1db6117813c83ff)) (q (w 0x82a3b5c41d0ed6 0x30426f476f83ca 0x1dce1d284888ee3 0x38406e80310089) (w 0x140604d85008eeb 0x1dde07e810109a1 0x175a3bcc2e707f1 0x1a413f45d78276))) (q (q (w 0x48c077427f8ae2 0x1df61ad826e8ef7 0xd6e1ae835b08f9 0x18623bec35d0ef9) (w 0x1404276461982a2 0x16602c859c89db 0x6a22cec05b01dd 0x1940d4477f82fa)) (q (w 0x1e0e0b084888f03 0x1e16035814d0355 0x10a23c3c0c90969 0xe9420e4429818a) (w 0x1c3e0a4870e8f13 0xdfa3c5c5af07ed 0x14040ff478d85ca 0x1e46127813c8f1f)))) (q (q (q (w 0x1e423c9c1630279 0x1e4613585e90dee 0x11da3cac22f0e85 0xc1c040800b051a) (w 0xdcc21282ad0052 0x34407380e506e2 0x10dc2b084b901a6 0x8ec232845f087e)) (q (w 0x2e12480c106be 0xa60f681eb0b09 0xe0a040c01b02e5 0xc5407040d18932) (w 0x11ac22f85ba81a7 0x165c15f827681cf 0x1fc1fd428d87ee 0xc1e0ec8778855b))) (q (q (w 0x7fa18ac0c30851 0x10a610e85a70a7e 0x1ab409e822f04d1 0x8be3c881d5039e) (w 0x168a21fc3df0a29 0xd341bf44998b3e 0xd8c1b285710973 0xdfc1b2834c8a2b)) (q (w 0x2f42df453f86fa 0xd560958354817b 0x4f2146c3110519 0x12722b8c227045a) (w 0xd437d449d8efa 0x167e0a786c10416 0x169e37f81f10e01 0x185a37dc737034d)))))))) (q (q (q (q (q (q (q (w 0xbc41fc461782e2 0x7cc10542f1874e 0x18fc2e046ff83da 0x1c9239bc3a50c86) (w 0x1b7c1fa477d828e 0x9b40e986ac8dbf 0x724307479184d2 0x6b23cbc22b074a)) (q (w 0xea43bc479980d6 0x1e760d584f88f37 0x15ee050857b0c21 0x13f22dcc0650b71) (w 0x634381479f8096 0x6c43cf47a1832a 0xc44150834e8f3f 0x6a23d1c41f083a))) (q (q (w 0x86428247a5837e 0x170e10c85c28a0b 0x8fa3d3c59109f1 0x1c923d4c201033e) (w 0xe9421047ab8296 0xc00280cc8f5b 0x1e6e0eb879a8f5f 0x1ec60888119098d)) (q (w 0x4f23d9c19507e9 0x4043864185830a 0x42c08a84c68e1b 0x1ede0e6813c8f6b) (w 0x74e0e981250ded 0x1bde08a81010991 0x13922b2c2290ac9 0x1bfc39247b98216)))) (q (q (q (w 0x1ef6204834e8f77 0x73609281cd04c9 0x16bc1a7827d0c01 0x1c6c0f884090416) (w 0x1e241d2862f0eca 0x12741d142658456 0x10440128375051e 0x110429b843d0916)) (q (w 0x40402580e9088a 0xa3e092862c804b 0x147c2028025099e 0xf8c1f0851b04ca) (w 0x1bd404e831b0336 0xf7c28e402586de 0x1bd4356802504cb 0xb9c267402586de))) (q (q (w 0x124025827905a2 0x112423f80e90642 0xdc2224c4950916 0x2740808449004a) (w 0xe12012c2650672 0x146a224c1390f56 0x994305849d87c2 0x9601282290892)) (q (w 0x2c133824f09b9 0xed2224c13d039e 0x8ac314841d0692 0x99c0c780de8c17) (w 0x93c0e6418f849e 0x73c3d98266839b 0x49435582688f7f 0x49423c47c1839a))))) (q (q (q (q (w 0xa64151832c88f3 0x12c2674299804e 0x2bc004404b81d2 0x93437942a3814e) (w 0x15a40ee812f0f87 0x18f438d41dd8276 0x63a3e2c3a5056a 0x4bc09e80970572)) (q (w 0x15a40ee82f50b36 0x15b42e280530066 0x2e43e280090552 0x941b785110ebe) (w 0x25e115819b0c1e 0x25a3e2c0530b89 0xb0a04bc717003e 0x7740208075024a))) (q (q (w 0x2431e83c50776 0x18a4115839d0f12 0x7641f8858a8083 0x2bc19280410c16) (w 0x10741b7819b0a22 0x100c32f86290456 0x81c0f381ed03e2 0x10601280970112)) (q (w 0xb5407486ef05dd 0x25e2e2856d0092 0x66c30780090552 0x10428880af014e) (w 0xb0e08080250132 0x25e36383c5012d 0x17dc1db83d90279 0xb541ac858b04f6)))) (q (q (q (w 0x2ec1ba83710126 0x1114220843d0916 0x4040cd804b0132 0xefc2e740938132) (w 0x7641838593076e 0x40404b86ef0126 0x13ea049c40b0132 0x8941028093012e)) (q (w 0x144405782c30426 0x26401281010336 0x19442e840938082 0xb542c5827b0bee) (w 0x2ee1b8837506b2 0x2ec13dc3e10a65 0x12c04b84410916 0x4041b7819b03b2))) (q (q (w 0x1c4416740978132 0x25c0ee807500e2 0xdbc0cd8511015e 0x7bc0f88041004a) (w 0x81c37f82690de6 0x24c101808903ce 0x1ccc1d287648083 0x1802038c22b03da)) (q (w 0x1e2436483f10046 0x4f40f881e50e9a 0x1c420181cf03b2 0x8ac106820f0336) (w 0x1e8c18b840c80e3 0x214048818f065e 0x4f40f38391011a 0x15a40ee812f0eca)))))) (q (q (q (q (q (w 0x8ac107820d0b4e 0xd0c17f832e8127 0x1d3431483910a22 0x83410781f103ca) (w 0x2c26e40978456 0xe440e68091065e 0x25c3b2813d03ce 0x66c03885a70126)) (q (w 0x8340f0820f06de 0x1d343b2400b8456 0xa0c35b40718456 0x79428880938bfe) (w 0x2442ff4097841a 0x78404b81e70892 0xa142d74097841a 0x55c01186010a22))) (q (q (w 0x404012819b012e 0xcba04bc041041e 0x11243df809108d2 0x99c0f6813d03ce) (w 0x94005809703b2 0x8340f0820f0202 0x17fc2c940978082 0x24409e81cf07ae)) (q (w 0x89428884910422 0x404020800b012e 0xc242d740bb804a 0x17fc1418601065a) (w 0x172414282fe831f 0x66c0c78157000a 0x1dc01b83cc831f 0x6641fa825f071e)))) (q (q (q (w 0x4f401f817b07ae 0xbf4197403783b2 0xfd4176846904ee 0x2409e83d707ee) (w 0x54c1788299006e 0x4f201bc1d9044a 0x5ee2c9803f87ae 0x2ec0c781d9006e)) (q (w 0x94020800b0a22 0xde04b82250202 0xc241e2853b0ad9 0x17fc141832d0cf2) (w 0x104005836f087e 0x13ec01b8101004a 0x195a005c0370336 0xa042a140258552))) (q (q (w 0x1b2201bc2830cf2 0x10624886d10eb2 0x108a04bc1390f55 0x147c24684bb080a) (w 0x17e416a83cf06ea 0x1c940b3876507f2 0x99c12081390202 0x13ec005822903aa)) (q (w 0x2c114819b012e 0x59c38d827a8177 0x8a404b81390e4a 0xdbc00580bb0662) (w 0x2ee0cd84fa8017 0x149c26a84050741 0x8a404b416789ae 0x666141832c831f))))) (q (q (q (q (w 0x13ba0e6c3df0a55 0xe9438d400b8016 0x80e380872483bb 0x137a13dc7310c1d) (w 0x4dc2d542818a7a 0x47435682688533 0x16fc1dd86808587 0x2b41a7829d052a)) (q (w 0xe943c480710626 0x15bc169407183ba 0x28c388832104f2 0x16bc167429d8132) (w 0x7bc18c800900c6 0xc0438881e70b2a 0x73c1eb878a83cf 0x24420587410632))) (q (q (w 0x8340f385f1010a 0x122c23f8511053a 0x18ec28b835106e2 0x1c41b486f5031e) (w 0xbfa038c36f0016 0x17fc19683090122 0x1c4056820d0506 0x2c0c782c30f6a)) (q (w 0x3242234071893a 0x79e19c8510810b 0x1352038c07104c9 0xf7c27284050a62) (w 0x13c33241cd839a 0xb0e0548054853b 0x48413681d904c9 0x212038c00b00e2)))) (q (q (q (w 0x18c2a342ed823a 0x73c3d9826a85df 0xcc33b800885fb 0x140ab86ea8633) (w 0x1ec14f802682af 0x12bc28f429f80ee 0x1bbc1b786f506e6 0xfdc1fa82d5073e)) (q (w 0x894109813d07ae 0x98c07a82290456 0xcb6005811d00e2 0xd3e1b785170399) (w 0x2b40e683310331 0x2c08e832d069e 0x5ea196c0710456 0x98c114817b844a))) (q (q (w 0x13ec038822b065a 0x1622196c19b065a 0x89409e834f849e 0xbf409e43518452) (w 0x14dc28f8417073e 0x145c37a8371091e 0xcb4114822506de 0x1c4109822b0f6a)) (q (w 0x3b418c80f086d3 0xd441b44319815a 0xcb431d831900e2 0x214004438f8016) (w 0xe3c0e683a18e76 0xdbc31d83190a2e 0xcb4038822b0016 0x1c41968350839b))))))) (q (q (q (q (q (q (w 0x1b44078435186d2 0x13ea0abc0ad02ae 0xcb40e6815706a2 0x1c4114800b0336) (w 0x484051868a82af 0xa7a0e6c00b02ae 0x13c07780310f6e 0x48416181cd0012)) (q (w 0x2c112822902ae 0x46c3c3400b80e2 0x55e113874c80e3 0x1da20e6c13b0dc1) (w 0xec43cb42c38272 0xd460f98734865b 0x1d921b4c1030f3d 0x9cc13f438f8456))) (q (q (w 0xf66091855484ff 0xfea0e6c11d0399 0x59a15fc2bf0572 0xf7c291416785ae) (w 0xfee0c0823887eb 0x1462205c3e10a41 0x1462206c00b0246 0xb8c30044178016)) (q (w 0xc841cf82790736 0x111429b84810822 0x146c04e819b0096 0x994277840507c2) (w 0x18041e2839c887b 0x10f21cec2e30bca 0x4ac28f85110676 0x10f620680f5082e)))) (q (q (q (w 0x14741d2864303b9 0x105c21e83df093a 0x10fe00583f4887b 0x22223c0970ad1) (w 0x18841a9407180e2 0x2a42d8435386fe 0x9ac11287268893 0x10f4132856504d2)) (q (w 0x17ac171835288d3 0xd8c069837a891b 0xd8e07e84ce81a7 0x3f426344af89de) (w 0x13d407b84e489af 0x135e07b84d689bb 0x1464246834f0d55 0x10f42b2800b08d2))) (q (q (w 0x5b41c7446984ca 0x1f04128416d8272 0xe442c6872e891b 0x7e437f860f083a) (w 0x10fc2b4848d03da 0x5b432f818d0336 0x11a421e822b04da 0x7e4196841c887f)) (q (w 0x9ea196c22b03da 0x10fc196838f074a 0x8ac32f826d02da 0x5b621e819b08d2) (w 0x2ca13dc1c309f1 0x5b413d432d81d6 0xdd40b3851c84f7 0x110429b848b0a32))))) (q (q (q (q (w 0x3a42774167888a 0xe2428d416782ce 0x1294202841107fa 0x78411c84630a6e) (w 0x9040b380990412 0xf7429441678a2e 0x4740b382098a56 0x1240ba8251024a)) (q (w 0x13e40a381ab034e 0x99c09b813901ea 0x4a412841258452 0x4dc09c816d024a) (w 0x25c114827b04ce 0x53c31a41258452 0x14741ee851a82cf 0x1ce43b7832c84f7))) (q (q (w 0x6f4131813d0d82 0x18d41e38591034e 0x5b427c827b029e 0x53c3dd4125824a) (w 0x16140e4817a865b 0x5b409285bd09f2 0xf1c16483f682f7 0x69c0d5813d0316)) (q (w 0x16140a781c9044a 0x5b42de817b09f2 0xf0c36c417b824a 0x13e42c1816d09f2) (w 0x5b427c874f02da 0x6a41e1842a8317 0x1aa40a6812f00be 0x944014818b025e)))) (q (q (q (w 0x13e41308593032a 0x5ec12f85ad02da 0x1df409e418b824a 0xcb40c5824d049e) (w 0x5ec12f816d09f2 0x9cc2cb82e88317 0x1c141fc8261876e 0x97c19685ad0593)) (q (w 0x48c27c81c902f6 0x5b4092818b0252 0x9741128268824b 0x5ee0de81c3027a) (w 0x4940b684f904f6 0x97603287508317 0x59c0a783c7034d 0x62c136822904f6))) (q (q (w 0x62e092816d09f2 0x72412fc5e90279 0x1bea174c56509f2 0x9ac27c8195030e) (w 0x4940c582e9039e 0x3dc270412582da 0x1bf40d182ce82db 0x68e09c877c8317)) (q (w 0xcb612781bd04cd 0x1ae21c7c3df09f1 0x1b04105873900ca 0xf1c2c881a704c6) (w 0x63c1c7814f02ce 0x8ea1e1c51d04f6 0xa8a21ec2490182 0xd443af87110f8a)))))) (q (q (q (q (q (w 0x1eec128815303da 0x9a4136818d088e 0x6361e1827b024a 0x1762128c63b0631) (w 0xa0c1cd858d040a 0xc642f583b88633 0x13e400583df0a46 0x9ec092818d0452)) (q (w 0x61c2d1418d8786 0x5ec136826b034e 0x9ec1e1818d029e 0x63409483f4831b) (w 0x221dcc4f90016 0x2b439d80ed0192 0x81430e43c38c76 0xc641cd86b305ea))) (q (q (w 0x93c38c829304d6 0xf1409e85c50596 0x111c1128283006e 0x6341dc83c3031e) (w 0x1e42102c12504f6 0x63c10284790e5a 0x6361dc818d04f6 0x70e11481c30b3d)) (q (w 0x98c36080650545 0xf1c2c881a702f6 0x4940a781c302ce 0x13e20bdc18d04f6) (w 0x894353418d893a 0x81620684f88387 0xe72127c41709f1 0x93c09582938506)))) (q (q (q (w 0x5ec0c68125040a 0xfdc0cb85a28257 0xbc4179826d0026 0x93c149862d03b2) (w 0x6340958251031e 0x4f2009c17b024a 0x63c009834f0386 0x4e0bd818d0256)) (q (w 0x4ae09c82290531 0x72403683c10351 0xf043aa81a8831f 0x7240958593031e) (w 0x63c164817b0026 0x4c0e4812b0b26 0x8a40d1418f82f6 0xf5c3e1813c832f))) (q (q (w 0x7240cb8593031e 0xba20c7c17b0026 0x65c2c9818f0cd2 0x5ec00981c90336) (w 0x69c1e386c6831f 0x4c0e4818f029e 0x183a009c12502f6 0x41c2644125896e)) (q (w 0x13ba0bdc4d709b2 0x4141b5418f8ee2 0x65e028877e820b 0x6260d48189053d) (w 0x70e080811709d5 0x1432102c1150995 0x19ea114c50b07ba 0x64415d424f8236))))) (q (q (q (q (w 0x1940d486fd059e 0x1242128c17d0552 0x1982149c2110122 0x12d4102405380a6) (w 0x32439f429981ea 0xcdc19585108593 0x14dc1f542e98662 0xc6624a848f08e6)) (q (w 0xdd41f683e90925 0x45c16443198632 0xcae1f084f88593 0x3721b5c03d0cb9) (w 0x1a541e640dd8262 0x5f41548065059e 0x19221c2c3850012 0x51c383439b87ae))) (q (q (w 0x51e0f2813d038a 0x9141cec2210ae5 0x4c28883370a0e 0xe161c2827a8773) (w 0x15cc10981470419 0x1bbc2838245014e 0xee40c683850736 0x142a0a3c27b0026)) (q (w 0x24430a438587c2 0xe6e2d782ca8123 0xa621dcc2490ab5 0x3d433d8009022e) (w 0xa660a380130386 0x131a1e0c2c90011 0xe14088811900ba 0xf0404380c701e2)))) (q (q (q (w 0x13e4009814701ea 0x51c00981c30532 0x14e17380528223 0x1ec426d810f0995) (w 0x21c06380f100b6 0x70c07a82c90012 0x4440a380130532 0x3c2088c51f021f)) (q (w 0xbfc2ea4119823e 0x4b20a3c005050a 0x18c33042858d26 0xa6633a800880c7) (w 0x108a04bc617012d 0x2fc2dd42c9898a 0xf0615385d2870b 0xa621e1c09f09d9))) (q (q (w 0xfa62a2856d0552 0x131a02ac0ab00a9 0x9aa1f5c1090226 0x3ca206c26d0932) (w 0x17a411a441780d2 0x111e2e184fe887f 0x3ee08180fb098d 0x40e37b877709e1)) (q (w 0x13aa231c10109dd 0x134207bc4db01ee 0xfa234c1170226 0xfe1fc83f70762) (w 0x7460eb81d10279 0x1fa0ebc1d90bd1 0x14fa03fc2b90582 0x3fc27842b98252))))))))) (q (q (q (q (q (q (q (q (w 0xbc20e1c1c30a12 0x81428442c18396 0x42426c420588d2 0x15a07bc0f701fe) (w 0x434264405782a2 0xec41f942f189b2 0x3ee07d82f0891b 0x8c434483b10d09)) (q (w 0x13a2178c1390762 0x161a1d8c5010786 0x3f426543c38492 0x124e399860e891f) (w 0x1db200dc01b02b1 0x2040d444998462 0x7dc1194081834e 0x89c390841e83ef))) (q (q (w 0x129605385528467 0x68a25ac0af0d1d 0x1c843c444b782d2 0x20c23b44c5844e) (w 0x6442fd40838606 0xf5c38143038c4a 0xa36146837c88ef 0x4a263c6a509f1)) (q (w 0x1c2a844d78e36 0x13b6052800889b3 0x15dc19045278156 0x14c634b813c8a53) (w 0x16bc13b86250039 0x6b427c453b85c2 0x60c0c0823c8a87 0x60e28284468303)))) (q (q (q (w 0x124211ec1e30401 0x1e92223c0050152 0xb9c1fb449182f2 0xea61d483f88a0b) (w 0x10822a8c1f30e89 0x6aa0fbc41b03ee 0x6c0d3441b8292 0xcd423e401b8352)) (q (w 0x5a40c243338666 0xcd619c837482d3 0xb3c16882950565 0x6b402881de852b) (w 0x15ac21e4035806a 0xc842bb81fe80a3 0x11f619d809f087b 0x1b430180390e3d))) (q (q (w 0xe42a7825c8073 0x4e403682270c6e 0x154e1e582d28073 0xed214dc29b05e9) (w 0x107409c82f58542 0xf5429d43b58406 0x13cc08085208a77 0xb441bb85988aab)) (q (w 0x107c18682fe86ef 0x1d6c20f42ff8ce6 0x159619282888ab7 0x40a2b4c14f0bc1) (w 0x9b20ebc0f503ae 0x27c190456b838e 0x21c07845778672 0x972043c06d0abe))))) (q (q (q (q (w 0x1b405686d50ad2 0x1b8c189854884bb 0x1b401c84d7083a 0x4c11586370006) (w 0x71c26c855e8ad3 0x1d741bb44d98242 0x176c05c865a8b0f 0x6940e3858709ae)) (q (w 0x1626009801f029e 0x83c10686c10b4d 0x80a2c6c0130456 0x99c3dd873d03f2) (w 0x164e009822b0b3e 0x15222b4c0ad0ad1 0x135e32d84d70dc6 0x15a426b875f0b11))) (q (q (w 0x80c0fc84090cbe 0x53c39e81a1034a 0x4c115801f040e 0xdac0918752834b) (w 0x8414180090b0e 0x1d1a101c1ad06ee 0xed415082030032 0x197c11981f1083a)) (q (w 0x1c5c3dd87250112 0x71c009822b034a 0xb420d2c58d0b26 0x13e2101c2d30562) (w 0xa543c642b184ca 0x14f21aac2e506aa 0x842a4405180a2 0x18a42ad834b0e72)))) (q (q (q (w 0x224009822b0b2a 0xdae090868a8697 0xb420d2c1a50561 0xdde22380eb0aca) (w 0x89611286ff04d1 0x896112872704d9 0xfc41bb834b0815 0x89439186ff0806)) (q (w 0x1e24314841d075e 0x1c5c10780890b2a 0x694009800b0456 0x1e241f880408017) (w 0x81c0f281f102ae 0xc942c540418456 0x16bc00480630166 0x1bc1df82ce8113))) (q (q (w 0x189404480070146 0x7743c484090b5e 0x1041068125003e 0x183a020c22b03b2) (w 0x100c0f681f90f12 0x124a020c22b0082 0x8ac201813d0f42 0x2c00980410e4e)) (q (w 0x4a005c1a509f2 0x694005804185e2 0x22611580128017 0x1c14097805f05a1) (w 0xebc01c86290aca 0x7e4126814d041a 0x161437f80290aa2 0x724044859f04da)))))) (q (q (q (q (q (w 0x160c38440138026 0x4f41968187032a 0x22413685850026 0x982009c0410392) (w 0xfdc3b183d50e5e 0x4ac09e81f905c6 0xb8c09483f7032a 0x1614136859f0026)) (q (w 0x69400581c90112 0x4e1c8861a8017 0x136c27580f90995 0x31c127402981f6) (w 0x10610e847c8073 0xb3a044c1370311 0x43a059c2e500ba 0x6fc04440f9881e))) (q (q (w 0x3ee1d286de8113 0x13a2087c58309f1 0x4a41bd41258b66 0x6f42db826a8257) (w 0x64c0ca82ac825f 0x4e14b8012830f 0x140a0b6c70d02d9 0x5e400d41898136)) (q (w 0x5860b086128037 0x19120c9c12509ed 0x112c24d41958436 0x2cc36e878c834b) (w 0x6b20dfc5eb05ca 0x199c004801f0796 0x1b407880870bc6 0x4fc0f183c283bb)))) (q (q (q (w 0x24064862b09b6 0x97427f81dd0042 0x26407780bf010e 0x19fa0eec06d01e2) (w 0x12320f2c3110a5a 0x5f401a41ed87aa 0xb40bf8134806b 0x13da0bfc23b0472)) (q (w 0xabc2ac41f98442 0xbac172872a840f 0x62e0c584f8841b 0xea2107c3470ab9) (w 0x12c42dd422583aa 0x10d4221846103fe 0x864283422b888a 0x98613a853a849f))) (q (q (w 0x19f2134c10909c1 0x3fc247426b8092 0xab61548698852f 0x141a14cc2990506) (w 0x11240e142eb8016 0x1572188c00b01ea 0xa861d983b70542 0xdea192c78509f1)) (q (w 0x14fc1a5c5150d06 0x534376813c86ef 0x158c28c439180d6 0xe421d4c6f5048a) (w 0x1ac0a681ab096e 0x89c365820a8723 0x3621d7c14d0722 0xbd2039c07500e6))))) (q (q (q (q (w 0xb341e482330cde 0x1e6400581df00e6 0x1bfc09c806b0356 0x89c10581ef0c1a) (w 0x1e8c06e4073829a 0x1bb400580730d42 0x82c0f781f10dfe 0x1b5c035814d0f5e)) (q (w 0xc0028391044e 0xea419c851880e7 0x144417583af00e6 0x53418881ab035e) (w 0xe94338407380d6 0xc151814681b3 0x5e4119813c81bb 0x19c41d681530f32))) (q (q (w 0x4e606c86830562 0x37409c80730561 0x1cc1c7413981b2 0x1ce06c851d01ba) (w 0x9dc1a682850c41 0x4e4039866300b2 0xa1c33883ab088e 0x13202cc00b02a6)) (q (w 0xf2c23a404d800a 0x1ac0a68799009a 0xf8402c851a80e7 0x3da02cc07309f2) (w 0x12f2039c0f506ee 0x144c31340d98032 0x59407c815881bb 0xfb42294015802a)))) (q (q (q (w 0x1742a3413987ce 0xa0c101827682a7 0x5840f5818482cb 0x5860d086d70422) (w 0x3c4079811d0955 0x3ac19741a18156 0x49e093820c81d7 0x6820f7c3bd0731)) (q (w 0xa342ae41a180d2 0x82e14e80b283e3 0x8360d586a10d75 0x6a108c29506fd) (w 0x7ac2be401b826e 0x6ac37382d0826f 0x6441f782ba83d7 0x178c2e685ef079a))) (q (q (w 0x7ae0f583f88323 0xdd2119c27d0bbd 0x120424583210b4a 0x198a143c4450882) (w 0xb8c1f4428d85b2 0xa6614c84f8853b 0x6b2151c1cb0ef1 0x7dc38e42bb8aa6)) (q (w 0x31c00441f78662 0x10c00b42cd8192 0x8e200bc2dd0406 0x10e0f186cd033a) (w 0x7c20cec3310ab9 0x2c20642d985c6 0xbd617182ce85bb 0xe5a115c22b01c9))))))) (q (q (q (q (q (q (w 0x32c3bd432f8f06 0x764282439187b2 0x38415e8774872f 0x1322070c1f503e6) (w 0x5fa0f9c11301fe 0x57e0af81e3042a 0x151a0bfc33d09ed 0x72407d41f580da)) (q (w 0xaf6052858081f7 0x18600180610d39 0x1714004803d0b05 0x11540ff403d80da) (w 0x25406f433d88d6 0x1c602a8070812b 0x101423382070845 0x4a4394812a81bf))) (q (q (w 0xd9416f872a8257 0x4ae094812b0d22 0x4a6094834b0571 0x13c20e0c1c109f1) (w 0x13e20b6c16d0e1a 0x1b1403842078582 0x9a608b826880e3 0x9a6134873f0a11)) (q (w 0x1de03b816f0549 0x7fa0b7c52706d5 0x5440d642a5813e 0xdc428c406780ce) (w 0x9142e342b98ac2 0x86c19b83188583 0xbfe10982fe85bf 0xd2e045865905a5)))) (q (q (q (w 0x13f21b2c3230c3d 0x1bd41b98509048a 0x122c005813101b6 0xdce16a80e90882) (w 0x84c110855b0a55 0xdcc2f2850d0a6a 0x2c04c83df0596 0xc8c25a808b09f2)) (q (w 0xc3c02484ef0696 0x1a641b2830b061a 0xa2165c02f0066 0x133a014c0f501b6) (w 0xa416585070362 0x1a64019802f09f2 0xc2c187834b0016 0x12d4045800906ca))) (q (q (w 0x12d438882d30646 0xc02014c08b0646 0xa6014802f8116 0x22c01483270ead) (w 0x18c2019c0b50053 0x1dc42b340b58392 0x8642da40db8a32 0x1bd406d84eb09d2)) (q (w 0x33405a81310d62 0x6400181030132 0x7fa05ac08b0162 0xdd428186ef05fe) (w 0x111422084350916 0xb5404c804b0a32 0x40c27783230a8a 0xcc04580290162))))) (q (q (q (q (w 0xb542cd80b509f2 0x2c400c854505a6 0xc3c13a808b0052 0xc8c193861f0616) (w 0x1b1c27d40b58066 0xb4c1e283cb0f32 0x2c435a82e70032 0x1a34014808b016a)) (q (w 0x2d40128033064e 0x2c2012c033064e 0x2c604580190052 0xaec27d83c50d8d) (w 0x2c416882d305c6 0x9401983270d1a 0x9604580290c9a 0xc02014c3cb0bc5))) (q (q (w 0xcd428c4033815a 0x9404580328163 0x2d612e84f88067 0x22c01780ab0e21) (w 0xc9c2f6402f804a 0x15ba019c0330042 0xcc04582d30032 0x188c0cc8025005e)) (q (w 0x7d4052803c8033 0xbe31e8018804b 0x11dc24c4033856a 0x6201ec1c901f6) (w 0xa342e9408b868e 0x3360e281aa814b 0xa0c00c83410a91 0x3ee1e0856c81b7)))) (q (q (q (w 0x1a1a066c1490199 0x9da098c3ad045a 0xc2c2e541998812 0x84c13541b186ce) (w 0x7160bc832d0352 0x126413382c30d59 0x63c1ee851b038a 0x7160f1822b0a3a)) (q (w 0x7cc26580fd09d5 0x9762f985d281fb 0x1c92135c35f0771 0x66c2f342758ede) (w 0x26c07f85b4851b 0xcf42fa42b58432 0x4ec07042bb8432 0x2c25b81de81c3))) (q (q (w 0xb2e0a784c48277 0x1772108c21106f9 0x177428f42ff8966 0x11bc29b80590a22) (w 0x2bc0d581af04b6 0x2be0a6806b009a 0x2bc02c82210a3d 0x153407e40af85d6)) (q (w 0x84054800b015e 0x8ea026c06b009a 0x962016c239005a 0x5c411a40a981ce) (w 0x72413685e907f2 0x21421d8008815f 0x3d43da806d010e 0xdac00f800881cf)))))) (q (q (q (q (q (w 0x136c04384d90477 0x42e08b810b01ea 0x77404380850475 0x45c07a80e70216) (w 0x6ac0e381dc81cf 0xa2085c0f500b6 0x21400480f10042 0x3d403681ad010e)) (q (w 0x45c073810b0f6a 0x39e0e386a88053 0x5440a4808904bd 0x2ba044c1c700be) (w 0x13d417385e9007e 0x39c044855507ba 0x70c081800b038e 0x4041b780f50052))) (q (q (w 0xf5c0eb813c8053 0x15540ec85050f36 0xf7c0e1810309ea 0x8d201fc4f907c2) (w 0x4f2044c00b0f36 0x18bc2f480890462 0xf7c28e81d9069e 0x35c03d408989f2)) (q (w 0xa3c02e864f05ce 0x22604484fb03b2 0x14bc03d8187008d 0xb9c0ec862d00a6) (w 0x3d404487b900ba 0xa401f84f907be 0x22023c36f0202 0xb9c02986db0a96)))) (q (q (q (w 0x9a4286850b00ba 0xf7c08b80f5008e 0xa401f84f907c2 0x133a014c36f0202) (w 0x13e2014c029022a 0x14341ef803f83ba 0x14e04c8200808f 0x1b02044c38b07f9)) (q (w 0x4fc0fe40af826e 0x5d413381a70426 0x11942dd823f0482 0x13e206bc1e308b6) (w 0x16c400440e78ad6 0x3d436282ed0a4e 0x42e0e381968203 0xa7a08ac1d907e9))) (q (q (w 0x42c27c811500ee 0x15402780ef0062 0x404270810709a2 0x13440b780f50052) (w 0xa408084e1020e 0x49c02e83908063 0xc407a820b0062 0x156331872a809f)) (q (w 0x139427182e30506 0x1334171805480ef 0x4ac03b810709aa 0x3d418d83df07c2) (w 0x7542b682a080ab 0xd141a381e50566 0xb8c2ae863903e2 0x13c02a803080ef))))) (q (q (q (q (w 0x21c1288008809f 0x3d403b80190342 0x15602784f90062 0x3d402a85570ba5) (w 0xc602784f90062 0x71c16e83470f19 0x5ea027c0f5024e 0x13e018804f0256)) (q (w 0xf74290805f0835 0xa440d283a280ab 0x105402a83890706 0x128c25683fd0826) (w 0x78c0ff845708aa 0x74c292821d080a 0x18ba02ac1c702b6 0x406005822f087e))) (q (q (w 0x171401b83c90351 0x148402f8017005e 0x154080852307ba 0x5b427881c70136) (w 0x140c07a804f0206 0x5e01880290016 0x13e07a847904bd 0x58c1f086cf0a41)) (q (w 0xa4027871502e2 0x13e093801709f2 0x13c0ec812707e9 0x13e00b84f90052) (w 0xe3a02ac25d06f5 0x1fc15f4017802e 0x13740ec82f30e56 0x13c0b68055002e)))) (q (q (q (w 0x40a00bc03101ea 0xc400b817b0256 0x2ac07a85b0802f 0x132c08384da8063) (w 0x49c07e404f87d6 0xc400b805581ee 0xc601880170386 0x15600b80550385)) (q (w 0x1fe0d581690359 0x62055c01704d1 0x3d403840f78662 0x5ac01340718156) (w 0x812013c07900f6 0x13a038c01700e2 0xc40044017802e 0x3d404280f50d8a))) (q (q (w 0xadc0134017802e 0xc407a83450ba6 0x3d402e80b306fe 0x15400b807105ca) (w 0x9e02f84f8802f 0x13e2018c1cb09f1 0x3c041404f810e 0x10f418f83750516)) (q (w 0x15ec374802b0142 0x11ec22d85610906 0xa2c1ba402b83c6 0xd741ad83330642) (w 0x6e4006820080ab 0x1c6050844108aa 0xca40b9868502b1 0x92c28c40798016)))))))) (q (q (q (q (q (q (q (w 0x15ca03dc4df0a0e 0xaac0154083848a 0x116c2b082b9066a 0x140a015c50303fe) (w 0xb5432540ab8016 0x1ef43d640b388e2 0x6f400d40fd8f12 0x10bc228401b8016)) (q (w 0x94c0af4101828a 0x1c4218410783fe 0x6d432380a908d6 0x59a085c24503c6) (w 0x41c3234097812e 0x41e239845d0872 0x8f208ac3a50545 0xc6427a41278142))) (q (q (w 0x4de27584f70326 0x53c057807f0d81 0x2be07f850680ff 0x51604c829305d1) (w 0x52628f86ef0739 0x3ee17180fb0539 0x146207bc0f70a21 0x3ee07d815b8292)) (q (w 0xe7c32385390821 0x10141fb83f3035e 0x191c2fe841082bf 0x130c25f84730a6e) (w 0x9140af83cf0846 0x9140ad415f880a 0xb8c19d815e82b7 0x147c07d851102b6)))) (q (q (q (w 0x2be0578507048a 0x25c02f83c90b21 0x6428840fb8e26 0x57e18c8331066e) (w 0x84c29a81450631 0x1ac032800904ea 0x5e409d406b8092 0x6ec03585910356)) (q (w 0x1ae0a7851d099e 0x1ac02f83c70b21 0x14641ef84f9012e 0x1ae057851f0a3a) (w 0xf943b082130825 0x14dc1fe842303c2 0x11b423784a10976 0x914202864708d6))) (q (q (w 0x3ec1c084cf0376 0x14741ef84f9012e 0x1ae057806b0a3e 0xb7c10d80f70631) (w 0x147c28e85190a06 0x29204bc06b015e 0x1e3a052c0190506 0x96c23580a508aa)) (q (w 0x3de281851d0376 0x153428882790081 0x3dc267805f01b6 0x140c10d83df09f2) (w 0x1ac04b851f0a3a 0x10628380ff015e 0x1ae0a782750011 0x1c42178633024d))))) (q (q (q (q (w 0x2a423580c508aa 0x10b204bc1e304b2 0x9140a440af862a 0x3de04d81fe81b7) (w 0xa4409680cf01bd 0x14dc1bc841305e6 0xd64182837b0976 0x1684198846d08de)) (q (w 0x38c11080830c8a 0x147c122840506de 0x88410440cf82b6 0x121c060836081bf) (w 0xa441e9844d0302 0x117c29b841307ca 0xc14235846f055e 0x20c32285a10592))) (q (q (w 0x824202824501be 0x1040ad836f019e 0x10cc02a40c18a0e 0x37e07f80c0819f) (w 0x7c403e80150a11 0x13e402f81cb0d42 0x8a41f0829705ce 0x3d406f850f0a16)) (q (w 0x190200ac0410182 0x8b40d1407d8692 0x37e0ae81008183 0x802057c247015d) (w 0x78c0ff80c301be 0x641a1816481bf 0xaac137863281ff 0xdc417c828b0022)))) (q (q (q (w 0x5742bc832106ea 0x10d4240848b024e 0x6e422c84450882 0x412008c1e30142) (w 0x422d81018ac2 0x606180c501be 0x3400785290401 0xa1c0008610801b)) (q (w 0x2840088049001a 0x14741ef871d03c6 0x61b785110156 0x10042678101094d) (w 0x151c2ff805f05ee 0xf7c27c80190662 0x15b402f829a801b 0x147a007c0190b8a))) (q (q (w 0x115c25183fd080a 0x1c2c367813f0402 0x163c00783c90d5e 0xf7c27c800d0132) (w 0x140c1c081e30a3a 0x2c0008019006e 0xaa000c36f070e 0x2c28f8337043a)) (q (w 0x144405580a106de 0xe6c1de8396801b 0xc24003839500de 0x151c2ff8093028e) (w 0x1e14180190016 0x3e28f84050851 0x38c00380118132 0x34000800b0a06)))))) (q (q (q (q (q (w 0x165c1ab85fe800f 0x1c0e480110032 0x34281800106de 0x29428c40018016) (w 0x117417f40078a22 0x36050821d03fe 0x405580070a3e 0x1c406280de8003)) (q (w 0x1254245860908ba 0x133c16b83350672 0x146405081e30a3a 0x144405081c5038e) (w 0x125a003c19b01c6 0xae1ba84950312 0x198c02482d50a32 0xbc05c80ff0662))) (q (q (w 0x2ac00380190506 0x400582b1070e 0x4a402884de800f 0x144405581e30142) (w 0x1e00080070116 0x101c11f80af0471 0xff40cf81430282 0x10d428181e3024e)) (q (w 0x110c22284610946 0x2c28883b10096 0xe04019830701c6 0x2c01e84f90912) (w 0x400382f1074a 0x1e23185188003 0xd52025c00101c6 0x3d4158836300be)))) (q (q (q (w 0x1dc2028c0010096 0x764257406f8252 0x1c607a80e305b2 0x602580510002) (w 0x1a6a025c1d905b1 0x9ea028c2d30d3e 0x17c0f540af8002 0x2c0c440c385ce)) (q (w 0x12643568584818b 0x6c3b8800f05e2 0x3e0578001018a 0x2bc0e4809b0455) (w 0x40c680ab001e 0x30c081400f8a32 0x26e00580e30392 0x26c27c83e10aa9))) (q (q (w 0x3c057800101c6 0x409587708003 0x1d8c3518080801f 0xcac171800b0392) (w 0x147c00685108103 0x2c281806f001e 0x161427c400d8002 0x8041208213033e)) (q (w 0x78c2dd80f7047e 0x111423084350a06 0x2c06280e50886 0x2006c0af001a) (w 0x6057800d00e2 0x124407385e90f25 0x66c02f81c70356 0x21c0308008801b))))) (q (q (q (q (w 0x17e00084ee801f 0x113c1b380e10e85 0x8437c859b0406 0x3c07880cb0e96) (w 0x1b4043800d00c2 0x1be00584fb0abe 0xde01b83c50b89 0x2dc03383c70c31)) (q (w 0x3c4043800b006e 0x5f40c8403780da 0x1e54065862b0552 0xdc161813d0bd2) (w 0x157c0368087025e 0x19e03780378562 0x3c0e486f901e1 0x19c0c6800b00da))) (q (q (w 0x4bc066825e80df 0x22038c06d0392 0x21e14186670d86 0x24063801101d9) (w 0x9ac26f4011810a 0x44042c51f0e3a 0x66409e40118a22 0xbf43b583bb017a)) (q (w 0xe943b9826102aa 0x4204dc00b0586 0x26c28c805f010e 0x19c0378071010e) (w 0x10e43d4401180be 0x1254058408788ba 0xb5405f81e3010e 0x364288809901de)))) (q (q (q (w 0x440d085b100d2 0x19c037807109f2 0x2642bf401180be 0x2c008850280cf) (w 0x147c10e82a48023 0xcc400c853280df 0x9ec35f8018810f 0xae422d806e8137)) (q (w 0x26c037c5110a2e 0x1bc41ef84f900da 0x2e407f409b8a3a 0x101c0ae8134815f) (w 0x10941e881ff0402 0x109c04f8239005a 0x130426f81e30492 0xce415c845b08ca))) (q (q (w 0x1b413d80af0a22 0x147437883df09f2 0x17c08e81210136 0x1502016c5190022) (w 0x5d40f5823905aa 0x13e40e4858300da 0x78c1f0835f0492 0xb4005853309ce)) (q (w 0xaf204dc011023a 0x18406b8009017e 0x146c1f084f90392 0x2c60d0800b0ac2) (w 0x2c605886f106e1 0x26c05880850a21 0x4402f811d005a 0x634036820c810b))))))) (q (q (q (q (q (q (w 0x79c08e80790137 0x4402f802d0662 0x56404d4079810a 0xb400582f10342) (w 0x214008805f023a 0x27c1c68576810b 0x122c22d847f0a36 0x78c37883710572)) (q (w 0x47403c80850a22 0x9203cc01100be 0xbdc07540258392 0xe041e284010b8a) (w 0x122c2508025072a 0x21c0d086f106e2 0xe1c08e800b0506 0x1e437881e300de))) (q (q (w 0xb402f8011023a 0x73c07e813c804b 0xeec119870304c6 0xb0c0198489078a) (w 0x2c01283a5007a 0x4601680790022 0x101436680890825 0x4428c402583c6)) (q (w 0x3c255855e8023 0x9dc12680d2805b 0x16c437c844f008a 0x1842ab802d04fe) (w 0x2c006800f0036 0x22006c4fb0246 0xdb4034813d039a 0xdf400e829503aa)))) (q (q (q (w 0xb6433580630c42 0x12c17180770aba 0x204279401b8246 0x98425c40018002) (w 0x48c107801d85c6 0x48c01b40018002 0xf60cd8154806f 0x13e2025c17d09f1)) (q (w 0x53427c406182f2 0x1be0a884f880d3 0x13e203bc1a709f1 0x16c27c4079829e) (w 0x19603284f880b7 0x13e2036c06d09f1 0x90c27c40818c56 0x21e0cd86c8810b))) (q (q (w 0x13e2044c6bd09f1 0x160427c409b8e92 0x2de32d84f88163 0x13e205cc5b909f1) (w 0x1c3c27c40bd8f32 0x15e02b84f8818b 0x13e2063c19b03b5 0x167427c40cd8a62)) (q (w 0x35e2af84f881a7 0x13e206fc78109f1 0x58427c4035806a 0x38e37284f881c3) (w 0x13e2072c19b065d 0x7d427c40e78322 0x3be30c84f881d7 0x13e207bc2ad09f1))))) (q (q (q (q (w 0x45427c40ff8596 0x40e2ab84f88203 0x13e2026c04d09f1 0x30c27c407180e2) (w 0x30606084f88187 0x13e203fc07f09f1 0x3c27c406b80d6 0x41633684f8801f)) (q (w 0x13e2028c05109f1 0xb427c40fb81f6 0x842a98542805b 0xa428c401f803e) (w 0x4605580110043 0xdc008400d801a 0x42006c05f001a 0x6e02f800d0036))) (q (q (w 0x8cc2df827d03dd 0x89401e8353074e 0x29417180710db6 0x6c00881230016) (w 0x2005c05f001a 0x44006800b0e6e 0x400a84ee8003 0x3600085068017)) (q (w 0x128429b80250a35 0x654235846f08aa 0xfa008c00d0436 0x428583e101ea) (w 0x45c00dc0110016 0x8c30240378022 0x34c3ce82cd05ce 0x11a4134803100b6)))) (q (q (q (w 0x14841f0850901ea 0x2c0008011006e 0x92011c51f04f6 0x11bc22a84a10a6e) (w 0x13ac279819508d6 0x7ec00080150326 0xb6401881f2804b 0x13ac3b384f5006f)) (q (w 0x54011802501ea 0x5427983e10002 0x7c00740258002 0x1b40fd811f0232) (w 0x1b4108400f8176 0x3c016401f85c6 0x4407a802303f6 0x3d400f400f804a))) (q (q (w 0x94008800f003f 0xb605d800f8046 0x134a007c3e1001d 0xb8c108805d0226) (w 0x3d4012801b001e 0x147c011802d0022 0x117c1c280b0801f 0x19142da846b0132)) (q (w 0x47c1bb4011848a 0x8e0df83ea8037 0x142012c3bd059d 0xb615480650096) (w 0xb6c153818b07ed 0x117c1fd403d87aa 0xad4006403f87a6 0x93c008405189de)))))) (q (q (q (q (q (w 0x194c13b405f8a0e 0x22403e863d0012 0x2ae000805e80e3 0x2ee24e805180a2) (w 0x30e10280310185 0x30c20580290175 0x40fd827b0176 0x28421b82808177)) (q (w 0x63c2dd84ef08ca 0x144404c82228143 0x84c0f180a10c0e 0x1dc418b830b083e) (w 0x13bc34982770582 0x3d41a685c10c82 0x2ec171803d0972 0x266000800f04f6))) (q (q (w 0x28606c84ab082d 0x9c405080710511 0xb404c801b098e 0xd342e082e303f6) (w 0x9ec05d800f007a 0x5c00e400f893a 0x27c2da401d81ea 0x15d423d402d8432)) (q (w 0xcdc09b407184ae 0x13c204cc4f709e2 0x13b407540a1826e 0xcc407b80a10112) (w 0x42044c0190506 0x144404c85070306 0x40fd800f0082 0x3c02081fb0112)))) (q (q (q (w 0x29400740118002 0x10427740898022 0x2f204cc001001e 0x24082806f0796) (w 0x47c071806f809e 0x137c04f82ba8143 0x3c04c85070142 0x22428880110002)) (q (w 0x20407380de8023 0x35c037803b0096 0x4407a800f0132 0x4940bf80828023) (w 0x13c427581fb09ee 0xfa014c4f10052 0x11ac182833f055e 0x91404182c90b42))) (q (q (w 0x13dc1f185a9032a 0x81c1a9403b83c6 0x5c07a81f305e6 0x13ac014803b002f) (w 0x1040fd84f7024a 0xa60088001001e 0x15c166403b8156 0x3d4102803101a6)) (q (w 0x3c000803b04d2 0x141a018c0290022 0xfe288802d805a 0xa4018801f0075) (w 0x7e13280118022 0x117421c804304a9 0x20a014c24508e6 0xc610d80190662))))) (q (q (q (q (w 0xa418e84a907fd 0xc428880830b6a 0x440f1800f0436 0x84018c00d0a3e) (w 0x12cc0ce84148077 0x141c10d84050052 0xc401d851f01ea 0x460088001003e)) (q (w 0x25a00fc04f0011 0x100402a82fb0272 0x121424a84a90216 0x1c40838215042e) (w 0x144428e84ef0a02 0xa612281e303f6 0x141c28c8381070e 0xd41c983cc8063))) (q (q (w 0x12c05c82a901ee 0xb6000802c806b 0xb4400981f700f5 0x6bc0ef80750236) (w 0x242a1810f009e 0x70c016401380da 0xf2c06280ef0026 0x440178511078a)) (q (w 0x3c1ed803503f6 0xbc01f40138002 0xee00780010022 0xec07a801f0385) (w 0x401a8013020a 0xaa009c3db001e 0x1464198804905aa 0x7ec00c80af0ada)))) (q (q (w 0x34200fc011001e 0x147428c80290216 0x4f40f480298a22 0x7c0188507018a) (w 0x3c1c3800109de 0x17c00982a70022 0x404282050002 0x142009c2650026)) (q (w 0x3c0008101040a 0xfa015c0110026 0x4c018c0010066 0x189201ac00f0022) (w 0xb9c02e80e5004a 0xe940e182050ef2 0x4009802b006a 0x4e008800f03f6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(3,15033679905),(5,2031774),(6,64),(7,1884215),(8,2031671),(9,15033794615),(10,16644571167),(11,614091105789589556593493917729),(12,15503917271),(13,136904298455197),(14,136905372737569),(15,8265109729996129435679),(16,1835041),(17,8301755496531321430049),(19,9731956782),(20,326708294968809777633159305252961322795039),(22,5838921760),(23,136904701567180),(24,1121528813868998688),(25,136905372786903),(27,72846082387277383234600993),(28,824246153520504977),(30,132506587865134),(35,1080969474423906368),(37,11476754478),(38,123707340152878),(39,87971601735726),(41,1396198901304148006),(44,16711606407),(45,87420906364974),(48,11611234350),(49,13959946379),(50,9597706286),(51,45640528755167152331866144),(52,100616522227758),(53,8523224524999825080366),(54,10671480878),(56,215421214094086426220741001247),(57,1121520015159574561),(59,96768433111086),(60,127005875298350),(62,136905372655817),(63,1040432129304018990),(64,91270136553518),(67,8486326515111373619247),(69,136904701649111),(72,116010826260627),(73,127008022642834),(74,66497856869814173953056908),(77,9799065646),(82,15503990999),(84,2398346975799675191322),(87,136904701567118),(88,87421510402094),(89,1445770385861312544),(90,100615985487918),(91,70428415458689844096581678),(94,93469629538350),(96,136901479964718),(99,7084346955458032042031),(102,1085466477518241838),(103,58492968638809225635689994269042671638),(106,8302007727251003113627),(107,87971601793070),(109,136345951936544),(110,67707741649882112420446240),(112,453139555655469755976649883694),(123,13288693806),(124,1035928528602734689),(125,74962256293717610679377966),(126,616566985868155844339051200693),(127,9187564043223428407342),(129,1013422626838929454),(135,96768433053742),(136,1117019163707097185),(152,1121523313090658473),(169,1040449722094108817),(171,1121523862846480534),(175,69819930703770761120120864),(187,75264524642039040540418080),(194,98967926169768),(216,1008927826995937430),(223,1013397887760171153),(224,132503030833198),(225,123158188507169),(232,132503232192657),(246,1121528812326723753),(249,86871082803233),(252,1116979573369020446),(258,123158188392481),(271,175926222954528),(306,1966127),(308,123158188490785),(317,1966310),(322,557138307347426673832609693840),(326,8486326530504804843567),(329,116010759012502),(332,1040450275607887918),(354,1013428127350218902),(368,136905372827849),(373,1499200),(375,1040449722094108811),(378,132506252296334),(385,1121528813870252205),(392,123157584338977),(402,100617126207534),(422,136904298930380),(424,103916131229846),(436,2398346971400487747601),(464,824246703410618502),(524,75264229494205337832972438),(533,1035945575596540038),(544,3383583),(548,100616052662407),(554,3383607),(571,1121528813869990061),(576,3449175),(590,1884207),(591,4464634531227604844576),(594,972895731307700371),(604,1121520016233693344),(611,114362498146350),(638,19647258394216945615552526),(666,19647110820264355939139598),(673,93469629595694),(679,968374535870169230),(695,87420973473926),(696,136901614297260),(727,16174973137),(747,136352328261805),(767,127008023134358),(798,136903762043084),(799,136904768725208),(800,136905372664009),(802,175926222979104),(803,175926222913568),(810,1121515068766748853),(817,13960323270),(867,127008761372838),(871,127558852731046),(873,1441187618040840209),(881,1035947225669755014),(883,128106460790951),(890,15033663581),(894,129757808771242),(923,136905372786913),(956,132506721845393),(974,96768164479022),(979,1040432130646196270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2360721,get4 s2360721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2360721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1b4163801f09dd 0xa0c057802f0cc6 0xa200fc011001e 0x14440f18071042a) (w 0x341c384ef048a 0x2c200fc00f003e 0x11ac05f845500a6 0x6bc09f86470152)) (q (w 0x1b40878543048a 0x18400681e3003e 0x1442009c2650026 0xc4009401f805a) (w 0x4e010800f0022 0x44009808b003d 0x4039401f801e 0x204373863e8043))) (q (q (w 0xd34065837b01ee 0x40c02780d70036 0x139408684d4804b 0x9400d83df037e) (w 0x7c07a8021008e 0x7ec00880130002 0x4c008800f0e6e 0x4602d8204801f)) (q (w 0x1a419280e10179 0x57a001c003000a 0x13dc27584f103f2 0x9ec000801509ea) (w 0x4e0078502800b 0x4c00fc0b500fd 0x1613d800500da 0x12c0c2822700d5)))) (q (q (q (w 0x1e406087a70f3a 0x1b3c0538418804b 0x16414c86c70012 0x27429a402980f2) (w 0x4f40308077035e 0x13bc02482eb00f2 0x84c11380290a22 0x164012806500d6)) (q (w 0x1413d80130182 0x4c02c80248053 0x1413d802900da 0xa605a80f0800b) (w 0x4008c1c30022 0x3c002850301ea 0xae07a8010800b 0x3a2014c06d0051))) (q (q (w 0x1104277802d813a 0x1ac109864508d6 0x2c012804900ca 0x294288804d05d6) (w 0x9613d8013000a 0x9400fc06d003d 0x7ca012c01304f6 0x4014807301f6)) (q (w 0x140c17580f5000a 0x1613d800f004a 0x1f431e865504ed 0x18f42528276804b) (w 0xc4c13b402f80fa 0x2dc170841d0842 0x9421583cb077e 0xf402c80cd044e))))) (q (q (q (q (w 0x14017809a804b 0x6cc06740318026 0x13f410f8371036e 0xce4240846b0916) (w 0xb42228441013a 0x13bc28384cf048a 0xf400080310a22 0x30401280270092)) (q (w 0x146400280130016 0x12e43208284805b 0x9c01682e3069a 0x2c01e80c1004a) (w 0x9e00980050002 0xc00981110a31 0xe0098027016a 0x1b8c144827301a9))) (q (q (w 0xbd426382a7058a 0x2c400182e3009a 0x1b40098005016a 0x3040124003804e) (w 0x14013806d0006 0x7c00540038026 0x11da00fc0030026 0x3fc060813d0382)) (q (w 0x4c0018005003e 0xc4407c84f08007 0xa427b84eb006e 0xc281800501ea) (w 0x560008015001e 0x3d40158029002d 0x14000801505d6 0x5600780030a06)))) (q (q (q (w 0x407a801d0021 0xc2818015000a 0x2340434003801e 0x16056854f051a) (w 0xa008c49d0005 0xd4404a401584ca 0x4cc2eb8237008a 0x52c07686630362)) (q (w 0xa4c048808f0b5e 0xc2417781530126 0xa0c00c80ad0bfe 0x5e00580110002) (w 0x37200cc0db0019 0x642848245080a 0x4c00a80170002 0x91424f40178a3e))) (q (q (w 0x29428882eb080a 0x147c0098011002e 0x6622483a0802f 0x3d422483a104d1) (w 0x137c08482ea803b 0x140c00580f50032 0xb42005c00f002e 0x13f407e804904fa)) (q (w 0xc0c0d781d10ae2 0xda426782e70ef2 0xe942838245013a 0xc00880330a22) (w 0x40058013002a 0x1cdc008401789de 0x5e00a80170016 0x2c00b8021000e)))))) (q (q (q (w 0xfdc06386fc800f 0xa9c1ea82db03da 0x14043805d005e 0xc0008033015a) (w 0x16005800700b2 0xb54079827900cd 0xaa403180c905a6 0xc0a004c56f0012)) (q (w 0x4c409e86d30166 0x28c01c8157099e 0x5dc37a83390012 0xc0068011074a) (w 0x1c002851100b2 0x146400580150026 0x5400580110e6e 0x3d400d80228007))) (w 0x3c281801d05d6 0x400580070006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h45 h55 h59 h61 h62 h76 h95 h97 h103 h117 h125 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u12 := (R (R (R Z3930 u45 45) u76 76) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u29 := (R (R (R Z4055 u45 45) u93 93) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u57 := (R (R (R Z4130 u45 45) u109 109) u121 121)
  have good : Claims4 f s2360721 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1367 u31 31) u59 59),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z408 1),Z1780,Z3719,(R u1 Z408 1)⟩,⟨(R u12 Z784 12),(R (R (R Z2116 u97 97) u109 109) u121 121),Z4039,(R u12 Z784 12)⟩,⟨(R u18 Z1083 18),Z2488,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u12 Z1413 12),(R (R Z3122 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z531,(R u98 Z1839 98),Z3833,Z531⟩,⟨Z811,(R (R Z2195 u47 47) u59 59),Z4135,Z811⟩,⟨Z1156,Z2652,Z1156,Z1156⟩⟩,⟨⟨Z277,Z1500,Z3460,Z277⟩,⟨(R u29 Z621 29),(R u98 Z1949 98),Z3878,(R u29 Z621 29)⟩,⟨Z922,Z2250,Z922,Z922⟩,⟨Z1212,(R u125 (R u117 Z2735 117) 125),Z1212,Z1212⟩⟩,⟨⟨Z340,Z1646,Z3591,Z340⟩,⟨Z723,(R u103 Z2043 103),Z3952,Z723⟩,⟨(R u82 Z997 82),(R Z2351 u45 45),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1235,(R u63 (R u55 Z2824 55) 63),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1388 u95 95),Z3007,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R Z1796 u97 97),Z3756,(R u65 Z446 65)⟩,⟨(R u12 Z789 12),(R u98 Z2145 98),Z4070,(R u12 Z789 12)⟩,⟨(R u82 Z1108 82),(R u55 Z2595 55),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1425,Z3317,(R u1 Z195 1)⟩,⟨Z555,(R u117 (R u103 Z1894 103) 117),Z3841,Z555⟩,⟨Z819,(R (R Z2217 u111 111) u123 123),Z4156,Z819⟩,⟨(R (R Z1179 u95 95) u119 119),Z2680,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u62 (R u29 Z1510 29) 62),Z3467,Z300⟩,⟨Z646,(R u103 Z1991 103),Z3897,Z646⟩,⟨Z950,Z2257,Z950,Z950⟩,⟨Z1217,(R u117 Z2745 117),Z1217,Z1217⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z1655 u95 95) u128 128),Z3613,(R u103 Z344 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z2051,Z3964,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R (R Z2378 u109 109) u126 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1288,(R u55 Z2865 55),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),(R (R Z3092 u59 59) u64 64),(R u1 Z104 1)⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),Z3762,(R u65 Z452 65)⟩,⟨Z793,(R u98 Z2154 98),(R (R Z4114 u45 45) u109 109),Z793⟩,⟨(R u82 Z1115 82),Z2630,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1438,Z3327,(R u65 Z225 65)⟩,⟨(R Z559 u76 76),(R u98 Z1932 98),Z3861,(R Z559 u76 76)⟩,⟨(R Z828 u76 76),Z2223,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1190,Z2691,Z1190,Z1190⟩⟩,⟨⟨Z329,(R (R Z1551 u93 93) u126 126),Z3505,Z329⟩,⟨Z694,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3909,Z694⟩,⟨Z962,(R Z2272 u76 76),Z962,Z962⟩,⟨Z1224,(R u62 Z2768 62),Z1224,Z1224⟩⟩,⟨⟨Z387,(R u98 Z1735 98),Z3618,Z387⟩,⟨(R (R Z775 u95 95) u111 111),Z2056,Z3972,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),(R (R Z2458 u47 47) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2904,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u12 Z1400 12),Z3117,(R u65 Z125 65)⟩,⟨Z512,(R u98 Z1829 98),Z3774,Z512⟩,⟨Z797,Z2166,(R (R Z4124 u45 45) u109 109),Z797⟩,⟨Z1126,(R Z2643 u119 119),Z1126,Z1126⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z3339,(R u65 Z237 65)⟩,⟨(R Z563 u76 76),(R u98 Z1942 98),Z3873,(R Z563 u76 76)⟩,⟨(R u82 Z907 82),(R u12 Z2230 12),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1200,(R Z2699 u114 114),Z1200,Z1200⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1630 u31 31) u64 64),Z3575,(R u103 Z333 103)⟩,⟨Z718,(R u103 Z2039 103),Z3940,Z718⟩,⟨(R Z967 u81 81),Z2329,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1228,Z2795,Z1228,Z1228⟩⟩,⟨⟨Z401,Z1746,Z3635,Z401⟩,⟨Z779,(R u57 Z2067 57),(R (R Z4024 u45 45) u109 109),Z779⟩,⟨(R u117 Z1053 117),(R (R Z2482 u111 111) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u82 Z1332 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,Z2965,(R u65 Z24 65)⟩,⟨(R u1 Z424 1),(R u103 Z1789 103),Z3722,(R u1 Z424 1)⟩,⟨Z785,(R u34 Z2122 34),(R (R Z4040 u45 45) u109 109),Z785⟩,⟨(R u18 Z1094 18),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u12 Z1414 12),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u65 Z130 65)⟩,⟨Z550,(R u98 Z1840 98),Z3835,Z550⟩,⟨Z813,Z2200,Z4137,Z813⟩,⟨Z1158,(R Z2670 u50 50),Z1158,Z1158⟩⟩,⟨⟨Z288,(R u29 Z1501 29),Z3462,Z288⟩,⟨(R u29 Z630 29),Z1955,Z3879,(R u29 Z630 29)⟩,⟨Z934,Z2252,Z934,Z934⟩,⟨Z1213,(R u117 Z2736 117),Z1213,Z1213⟩⟩,⟨⟨(R u103 Z341 103),Z1649,Z3593,(R u103 Z341 103)⟩,⟨Z724,(R u103 Z2045 103),Z3955,Z724⟩,⟨(R u82 Z998 82),Z2368,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2859,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1389 u95 95) u123 123),(R (R (R Z3013 u114 114) u121 121) u126 126),(R u1 Z99 1)⟩,⟨(R u65 Z447 65),(R u34 Z1800 34),Z3758,(R u65 Z447 65)⟩,⟨(R u12 Z790 12),(R u98 Z2148 98),Z4073,(R u12 Z790 12)⟩,⟨(R u82 Z1109 82),Z2598,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1427,Z3318,(R u1 Z205 1)⟩,⟨Z556,(R u34 Z1916 34),Z3854,Z556⟩,⟨Z823,(R (R Z2219 u111 111) u123 123),Z4163,Z823⟩,⟨(R (R Z1180 u95 95) u119 119),Z2681,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u62 Z1516 62),Z3488,Z308⟩,⟨(R (R Z669 u93 93) u109 109),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3903,(R (R Z669 u93 93) u109 109)⟩,⟨Z952,Z2261,Z952,Z952⟩,⟨Z1218,(R u125 (R u117 Z2746 117) 125),Z1218,Z1218⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1656 u95 95) u128 128),Z3614,(R u103 Z345 103)⟩,⟨Z755,Z2052,Z3966,Z755⟩,⟨(R u82 Z1008 82),(R (R Z2379 u109 109) u126 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),(R u55 Z2866 55),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R (R Z3093 u59 59) u64 64),(R u65 Z115 65)⟩,⟨Z459,(R u98 Z1826 98),Z3763,Z459⟩,⟨(R u12 Z794 12),(R u98 Z2157 98),Z4115,(R u12 Z794 12)⟩,⟨(R u82 Z1119 82),Z2636,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1441 u76 76),Z3328,(R u65 Z231 65)⟩,⟨(R Z560 u76 76),(R u98 Z1936 98),Z3864,(R Z560 u76 76)⟩,⟨(R Z829 u76 76),Z2224,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1196,(R Z2695 u114 114),Z1196,Z1196⟩⟩,⟨⟨(R u103 Z330 103),Z1617,Z3521,(R u103 Z330 103)⟩,⟨Z695,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3912,Z695⟩,⟨Z963,(R Z2273 u76 76),Z963,Z963⟩,⟨Z1225,(R (R Z2776 u50 50) u53 53),Z1225,Z1225⟩⟩,⟨⟨Z395,(R u98 Z1736 98),Z3619,Z395⟩,⟨(R (R Z776 u95 95) u111 111),Z2057,Z3975,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R (R Z2459 u47 47) u64 64),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1401,(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨(R u12 Z518 12),(R u98 Z1836 98),Z3794,(R u12 Z518 12)⟩,⟨Z805,Z2170,(R (R Z4127 u45 45) u109 109),Z805⟩,⟨Z1129,(R (R Z2645 u119 119) u123 123),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z3385,(R u65 Z238 65)⟩,⟨(R u12 Z588 12),(R u98 Z1943 98),Z3874,(R u12 Z588 12)⟩,⟨(R u82 Z910 82),(R u12 Z2233 12),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1202,(R u125 (R u117 Z2731 117) 125),Z1202,Z1202⟩⟩,⟨⟨Z334,(R (R Z1631 u31 31) u64 64),Z3578,Z334⟩,⟨Z719,(R u103 Z2040 103),Z3946,Z719⟩,⟨Z970,(R u62 Z2341 62),Z970,Z970⟩,⟨Z1229,(R (R Z2805 u114 114) u126 126),Z1229,Z1229⟩⟩,⟨⟨Z403,(R u103 Z1777 103),Z3639,Z403⟩,⟨Z780,(R u57 Z2080 57),Z4028,Z780⟩,⟨(R u117 Z1059 117),(R (R Z2484 u111 111) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1341,(R Z2911 u128 128),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1375,(R u62 (R u57 Z2966 57) 62),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u103 Z1790 103),Z3724,(R u65 Z440 65)⟩,⟨Z786,(R u34 Z2128 34),Z4048,Z786⟩,⟨(R u82 Z1103 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u12 Z158 12),Z1421,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u12 Z158 12)⟩,⟨Z551,(R u98 Z1841 98),Z3837,Z551⟩,⟨Z817,Z2205,Z4139,Z817⟩,⟨Z1161,Z2678,Z1161,Z1161⟩⟩,⟨⟨(R Z296 u66 66),(R u62 (R u29 Z1504 29) 62),Z3463,(R Z296 u66 66)⟩,⟨(R u29 Z632 29),(R u103 Z1985 103),Z3881,(R u29 Z632 29)⟩,⟨(R Z940 u17 17),Z2254,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1215,(R u125 (R u117 Z2743 117) 125),Z1215,Z1215⟩⟩,⟨⟨(R u103 Z342 103),(R Z1653 u95 95),Z3595,(R u103 Z342 103)⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z2046 103),Z3957,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z999 82),Z2370,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1264,(R u55 Z2860 55),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1390 u95 95) u123 123),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u1 Z100 1)⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),Z3759,(R u65 Z449 65)⟩,⟨Z791,(R u98 Z2151 98),Z4075,Z791⟩,⟨(R u82 Z1113 82),(R u55 Z2613 55),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1429,Z3321,(R u1 Z211 1)⟩,⟨Z557,(R u34 Z1918 34),Z3858,Z557⟩,⟨(R Z824 u76 76),(R (R Z2221 u111 111) u123 123),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2682,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z323 u39 39),Z1538,Z3491,(R Z323 u39 39)⟩,⟨(R (R Z670 u93 93) u109 109),(R (R u103 Z2007 103) u119 119),Z3907,(R (R Z670 u93 93) u109 109)⟩,⟨Z960,Z2266,Z960,Z960⟩,⟨Z1222,(R (R u117 Z2749 117) u119 119),Z1222,Z1222⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1657 u95 95) u128 128),Z3615,(R u103 Z346 103)⟩,⟨(R (R Z773 u95 95) u111 111),Z2053,Z3970,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R (R Z2380 u109 109) u126 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R u55 Z2869 55),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1395,(R (R Z3094 u59 59) u64 64),(R u65 Z117 65)⟩,⟨Z491,(R u98 Z1827 98),Z3764,Z491⟩,⟨(R u12 Z795 12),(R u98 Z2158 98),Z4120,(R u12 Z795 12)⟩,⟨(R u82 Z1120 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1444 u76 76),Z3333,(R u65 Z232 65)⟩,⟨(R Z561 u76 76),(R u98 Z1937 98),Z3866,(R Z561 u76 76)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2228,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1197,(R Z2696 u114 114),Z1197,Z1197⟩⟩,⟨⟨Z331,(R (R Z1628 u31 31) u64 64),Z3572,Z331⟩,⟨Z701,Z2011,Z3914,Z701⟩,⟨(R Z964 u81 81),(R Z2274 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1226,(R u117 Z2782 117),Z1226,Z1226⟩⟩,⟨⟨Z399,(R u98 Z1739 98),Z3620,Z399⟩,⟨Z777,Z2063,Z3977,Z777⟩,⟨Z1023,(R (R Z2460 u47 47) u64 64),Z1023,Z1023⟩,⟨(R u82 Z1328 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u12 Z1404 12),(R (R Z3119 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u12 Z519 12),(R u98 Z1837 98),Z3799,(R u12 Z519 12)⟩,⟨Z806,Z2174,(R (R Z4129 u45 45) u109 109),Z806⟩,⟨Z1130,(R (R Z2646 u119 119) u123 123),Z1130,Z1130⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z3434,(R u65 Z239 65)⟩,⟨(R u12 Z590 12),(R u98 Z1944 98),Z3875,(R u12 Z590 12)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u12 Z2242 12),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1210,(R u117 Z2732 117),Z1210,Z1210⟩⟩,⟨⟨(R u103 Z335 103),Z1643,Z3579,(R u103 Z335 103)⟩,⟨Z720,(R u103 Z2041 103),Z3950,Z720⟩,⟨(R u18 Z972 18),(R u62 Z2343 62),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1231,(R u63 (R u55 Z2811 55) 63),Z1231,Z1231⟩⟩,⟨⟨Z404,(R u103 Z1778 103),Z3641,Z404⟩,⟨(R u12 Z782 12),Z2094,Z4030,(R u12 Z782 12)⟩,⟨(R u117 Z1065 117),(R (R Z2485 u111 111) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1381,(R u62 (R u57 Z2972 57) 62),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R u103 Z1791 103),Z3745,(R u65 Z443 65)⟩,⟨(R u12 Z788 12),(R u34 Z2137 34),(R (R Z4069 u45 45) u109 109),(R u12 Z788 12)⟩,⟨(R u82 Z1107 82),Z2594,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1424,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z191 u66 66) u76 76)⟩,⟨Z554,(R u117 (R u103 Z1881 103) 117),Z3840,Z554⟩,⟨Z818,Z2211,Z4154,Z818⟩,⟨(R (R Z1177 u95 95) u119 119),Z2679,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),(R u62 (R u29 Z1509 29) 62),Z3465,(R Z298 u66 66)⟩,⟨Z645,(R u103 Z1988 103),Z3896,Z645⟩,⟨Z948,Z2255,Z948,Z948⟩,⟨Z1216,(R u125 (R u117 Z2744 117) 125),Z1216,Z1216⟩⟩,⟨⟨Z343,(R (R Z1654 u95 95) u128 128),Z3596,Z343⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z2047 103),Z3959,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R (R Z2376 u109 109) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u55 Z2863 55),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1392 u95 95) u123 123),Z3071,(R u1 Z101 1)⟩,⟨(R u65 Z450 65),(R u34 Z1811 34),Z3760,(R u65 Z450 65)⟩,⟨Z792,(R u98 Z2152 98),Z4077,Z792⟩,⟨(R u82 Z1114 82),Z2624,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1433,Z3325,(R u65 Z221 65)⟩,⟨Z558,(R u34 Z1922 34),Z3860,Z558⟩,⟨(R Z825 u76 76),(R (R Z2222 u111 111) u123 123),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1182,Z2690,Z1182,Z1182⟩⟩,⟨⟨Z328,Z1540,Z3496,Z328⟩,⟨Z671,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z3908 u45 45) u109 109),Z671⟩,⟨Z961,(R Z2271 u76 76),Z961,Z961⟩,⟨Z1223,Z2753,Z1223,Z1223⟩⟩,⟨⟨Z347,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3616,Z347⟩,⟨(R (R Z774 u95 95) u111 111),Z2054,(R (R Z3971 u45 45) u109 109),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),Z2435,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1322 82),Z2901,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1399,(R (R Z3096 u59 59) u64 64),(R u65 Z118 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1828 98),Z3767,(R (R Z509 u66 66) u76 76)⟩,⟨(R u12 Z796 12),(R u98 Z2160 98),Z4122,(R u12 Z796 12)⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1446 u76 76),Z3337,(R u65 Z233 65)⟩,⟨(R Z562 u76 76),(R u98 Z1938 98),Z3868,(R Z562 u76 76)⟩,⟨(R u82 Z906 82),Z2229,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1199,(R Z2697 u114 114),Z1199,Z1199⟩⟩,⟨⟨Z332,(R (R Z1629 u31 31) u64 64),Z3574,Z332⟩,⟨Z705,Z2031,Z3916,Z705⟩,⟨(R Z966 u81 81),(R Z2275 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1227,(R u117 Z2783 117),Z1227,Z1227⟩⟩,⟨⟨Z400,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3632,Z400⟩,⟨(R u12 Z778 12),Z2064,Z3979,(R u12 Z778 12)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2479,(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨(R u82 Z1329 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u12 Z1406 12),(R (R Z3120 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u12 Z522 12),(R u98 Z1838 98),Z3816,(R u12 Z522 12)⟩,⟨Z807,(R (R Z2193 u47 47) u59 59),(R (R Z4131 u45 45) u109 109),Z807⟩,⟨(R u55 Z1142 55),Z2647,(R u55 Z1142 55),(R u55 Z1142 55)⟩⟩,⟨⟨Z276,(R (R (R u29 Z1473 29) u31 31) u61 61),Z3456,Z276⟩,⟨Z618,(R u98 Z1948 98),Z3876,Z618⟩,⟨Z917,(R u12 Z2243 12),Z917,Z917⟩,⟨Z1211,(R u125 (R u117 Z2734 117) 125),Z1211,Z1211⟩⟩,⟨⟨(R u103 Z336 103),Z1644,Z3589,(R u103 Z336 103)⟩,⟨Z722,(R u103 Z2042 103),(R (R Z3951 u45 45) u109 109),Z722⟩,⟨(R u18 Z981 18),(R u62 Z2345 62),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1234,(R u63 (R u55 Z2815 55) 63),Z1234,Z1234⟩⟩,⟨⟨Z405,(R u103 Z1779 103),Z3716,Z405⟩,⟨(R u12 Z783 12),(R (R (R Z2115 u97 97) u109 109) u121 121),Z4035,(R u12 Z783 12)⟩,⟨(R u18 Z1077 18),(R (R Z2486 u111 111) u128 128),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
