import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 155655) (lf 1941677) (lf 893029) (lf 13087752250)) (node (lf 88520417992841) (lf 136901614297269) (lf 9298276040562678857908) (lf 138554572243056)) (node (lf 87421711769739) (lf 15503794375) (lf 3293509) (lf 87421711769739)) (node (lf 106113677910173) (lf 66526963769429) (lf 10201415704) (lf 106113677910173))) (node (node (lf 10134610055) (lf 16174817449) (lf 136905372803303) (lf 131954281152576)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 1990843) (lf 86321931657363)) (node (lf 8043618172539944263818) (lf 14698520779) (lf 3539297) (lf 8043618172539944263818)) (node (lf 8265006124671624741008) (lf 123709622493337) (lf 131951865233436) (lf 8265006124671624741008))) (node (node (lf 10403029131) (lf 12685058227) (lf 7181262891) (lf 16912449603)) (node (lf 100615985504407) (lf 106115557138589) (lf 3449251) (lf 100615985504407)) (node (lf 1288047087694594070) (lf 1654926) (lf 3219847) (lf 1288047087694594070)) (node (lf 1482925) (lf 53332555817037) (lf 138549069316126) (lf 1482925))) (node (node (lf 17043571204103) (lf 100617327796375) (lf 1666395641519816786) (lf 1876074)) (node (lf 101715631349897) (lf 680003) (lf 3162419) (lf 101715631349897)) (node (lf 53328528793625) (lf 7852433491) (lf 126453501706256) (lf 53328528793625)) (node (lf 1384585) (lf 123709890863261) (lf 16912769148) (lf 1384585)))) (node (node (node (lf 1335431) (lf 11409866894) (lf 1941733) (lf 12483117114)) (node (lf 10134659219) (lf 136901614297241) (lf 1693419988130136120) (lf 10134659219)) (node (lf 120407060603027) (lf 1630343) (lf 3162451) (lf 120407060603027)) (node (lf 123705863954585) (lf 66526963769369) (lf 138548666662936) (lf 123705863954585))) (node (node (lf 13356032135) (lf 63225878454323) (lf 136904835915945) (lf 14631329882)) (node (lf 117108525703317) (lf 12550758555) (lf 1711436585663037532) (lf 117108525703317)) (node (lf 121506840682651) (lf 1679437) (lf 3359091) (lf 121506840682651)) (node (lf 417827) (lf 136904298930329) (lf 100066161770526) (lf 417827))) (node (node (lf 13624270987) (lf 12416622741) (lf 139104396091565) (lf 131956025983066)) (node (lf 100615985488019) (lf 139100905971869) (lf 3490077) (lf 100615985488019)) (node (lf 720663361889681550) (lf 6510157841) (lf 3539325) (lf 720663361889681550)) (node (lf 12282306727) (lf 68725987057749) (lf 1597603) (lf 12282306727))) (node (node (lf 87420906365063) (lf 100617260679318) (lf 16309313715) (lf 16644874360)) (node (lf 7969822190145161576596) (lf 1728707) (lf 3359035) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 14832836821) (lf 85772107743256) (lf 18143888220177)) (node (lf 1400875) (lf 9298167940976811344028) (lf 13087719478) (lf 1400875)))) (node (node (node (lf 1597579) (lf 1581225) (lf 128108608413863) (lf 138550948364346)) (node (lf 10403111059) (lf 106115288604825) (lf 136905574121688) (lf 10403111059)) (node (lf 120407194820755) (lf 14564270279) (lf 3440987) (lf 120407194820755)) (node (lf 106113677893785) (lf 14564368537) (lf 102265050841116) (lf 106113677893785))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 9150634525732254580904) (lf 15435874371)) (node (lf 1237015) (lf 35738222026797) (lf 16980484317) (lf 1237015)) (node (lf 121506572181645) (lf 14832738507) (lf 3342709) (lf 121506572181645)) (node (lf 1466531) (lf 1558296054712647754) (lf 13087522846) (lf 1466531))) (node (node (lf 42333143965709) (lf 31339772796951) (lf 876647) (lf 126458870415456)) (node (lf 10671546503) (lf 1441187618913452064) (lf 3490079) (lf 10671546503)) (node (lf 87421510402190) (lf 12470404363979179180050) (lf 86871082516496) (lf 87421510402190)) (node (lf 15503646887) (lf 123709890977997) (lf 15435874339) (lf 15503646887))) (node (node (lf 1187983) (lf 35737953558553) (lf 68727329415253) (lf 136354877866086)) (node (lf 1269787) (lf 1745091) (lf 3375425) (lf 1269787)) (node (lf 53328528777233) (lf 14564352151) (lf 102264782405656) (lf 53328528777233)) (node (lf 12550758539) (lf 15101296856) (lf 15369420854) (lf 12550758539)))) (node (node (node (lf 1543626759) (lf 1974417) (lf 127008761233574) (lf 123158187999296)) (node (lf 14161240211) (lf 9150449853405299277976) (lf 2072819) (lf 14161240211)) (node (lf 120409073868947) (lf 14564270217) (lf 3408225) (lf 120409073868947)) (node (lf 123705863905425) (lf 16711885001) (lf 119857237147676) (lf 123705863905425))) (node (node (lf 2885787659) (lf 133602945163411) (lf 7315742763) (lf 16107044931)) (node (lf 87421443301523) (lf 33539064438813) (lf 3162371) (lf 87421443301523)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 3424633) (lf 8117414157133615939724)) (node (lf 1417379) (lf 121510733439131) (lf 126454441230366) (lf 1417379))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 16175177961) (lf 138553498501216)) (node (lf 1253401) (lf 12953526433) (lf 3326245) (lf 1253401)) (node (lf 35736342749213) (lf 16309248211) (lf 105562780467216) (lf 35736342749213)) (node (lf 1384615) (lf 121510733389981) (lf 16107044899) (lf 1384615))) (node (node (lf 10671480967) (lf 66524816023593) (lf 139104933028053) (lf 16643981418)) (node (lf 32437673615379) (lf 1745101) (lf 3522881) (lf 32437673615379)) (node (lf 53330676293657) (lf 14497235094) (lf 119856968712216) (lf 53330676293657)) (node (lf 7315365933) (lf 106993846205060452603936802) (lf 136351656640566) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440800262) (lf 1400999) (lf 958565) (lf 119859250413626)) (node (lf 9731956873) (lf 106115288719513) (lf 2039929) (lf 138555109113976)) (node (lf 102815008792731) (lf 15503794375) (lf 3342661) (lf 102815008792731)) (node (lf 123705863954589) (lf 53332287332377) (lf 131951596797976) (lf 123705863954589))) (node (node (lf 13355835527) (lf 16174817425) (lf 132506789404873) (lf 136352327729216)) (node (lf 99516071190675) (lf 12685107379) (lf 1794235) (lf 99516071190675)) (node (lf 8043618171440365453450) (lf 13758980235) (lf 3162467) (lf 8043618171440365453450)) (node (lf 8265006124671490523280) (lf 136903762026649) (lf 136349911810076) (lf 8265006124671490523280))) (node (node (lf 13624254603) (lf 12148170901) (lf 1941613) (lf 16913031292)) (node (lf 10671562903) (lf 139101174472885) (lf 3514795) (lf 10671562903)) (node (lf 1288047087694594062) (lf 1622158) (lf 3375485) (lf 1288047087694594062)) (node (lf 1026919682631073954) (lf 68725987057755) (lf 12215148598) (lf 1026919682631073954))) (node (node (lf 87420906365067) (lf 101167352135846) (lf 1666395641519816754) (lf 16107044965)) (node (lf 119309428072601) (lf 811075) (lf 3359031) (lf 119309428072601)) (node (lf 35736342749201) (lf 14564368595) (lf 9664544784) (lf 35736342749201)) (node (lf 1908905) (lf 139103322218653) (lf 102266795671606) (lf 1908905)))) (node (node (node (lf 1597575) (lf 1581229) (lf 2007269) (lf 131953878499386)) (node (lf 10403094675) (lf 106115288703129) (lf 1693419987324829752) (lf 10403094675)) (node (lf 102814874558603) (lf 15503777927) (lf 3211609) (lf 102814874558603)) (node (lf 123705863954577) (lf 12691900403601361141784) (lf 86871887822876) (lf 123705863954577))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 136905372803273) (lf 15033172035)) (node (lf 117110136348821) (lf 846779546229620890) (lf 1711436585663037500) (lf 117110136348821)) (node (lf 86322065875085) (lf 630859) (lf 3391859) (lf 86322065875085)) (node (lf 811043) (lf 136903761928345) (lf 102265185058846) (lf 811043))) (node (node (lf 11476885643) (lf 16443187381) (lf 1135037413527748780) (lf 136354072559706)) (node (lf 10671546515) (lf 9298010295745849426076) (lf 3359007) (lf 10671546515)) (node (lf 87971601793174) (lf 7584096273) (lf 3383707) (lf 87971601793174)) (node (lf 15503532199) (lf 68725987057741) (lf 14631067738) (lf 15503532199))) (node (node (lf 9731956871) (lf 1515577) (lf 1099011914909499570) (lf 15435907174)) (node (lf 7969822186296669536392) (lf 1859779) (lf 3391803) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 16443449557) (lf 86871619387416) (lf 35736342732825)) (node (lf 58827831877675) (lf 9298167940976811278492) (lf 119858981978166) (lf 58827831877675)))) (node (node (node (lf 1335443) (lf 1974441) (lf 127558852821190) (lf 12885450816)) (node (lf 12013723795) (lf 136902151184537) (lf 136905574121656) (lf 12013723795)) (node (lf 102815008776331) (lf 15638012103) (lf 3539291) (lf 102815008776331)) (node (lf 123705863938201) (lf 15101272265) (lf 105563585773596) (lf 123705863938201))) (node (node (lf 756688309946753158) (lf 133602945179827) (lf 9150666052578913616040) (lf 15436636262)) (node (lf 30238650343447) (lf 35738222026781) (lf 16980484285) (lf 30238650343447)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3252619) (lf 6936696433977169445004)) (node (lf 1859747) (lf 1558296054712647706) (lf 119857371365406) (lf 1859747))) (node (node (lf 86321394720907) (lf 31339772698647) (lf 1974385) (lf 15033253984)) (node (lf 12282224791) (lf 175926223011872) (lf 3522847) (lf 12282224791)) (node (lf 1318945) (lf 12470512450370236071954) (lf 10939924496) (lf 1318945)) (node (lf 15503515783) (lf 139103322218715) (lf 15436374118) (lf 15503515783))) (node (node (lf 10671480971) (lf 66524816023607) (lf 112434676557187076642734132) (lf 138553901154406)) (node (lf 32437673631771) (lf 1679561) (lf 3408193) (lf 32437673631771)) (node (lf 53330676293661) (lf 14564253847) (lf 105563317338136) (lf 53330676293661)) (node (lf 837764100167843978) (lf 15101296800) (lf 126456051843126) (lf 837764100167843978)))) (node (node (node (lf 2617368583) (lf 12953428113) (lf 1908841) (lf 15369502784)) (node (lf 14161436819) (lf 1414163272303001642) (lf 2072795) (lf 14161436819)) (node (lf 120409073868939) (lf 1044953874296258696) (lf 3440993) (lf 120409073868939)) (node (lf 123708011454617) (lf 14564270233) (lf 123155772080156) (lf 123708011454617))) (node (node (lf 5033287691) (lf 8929061900174174208146) (lf 59930565173323) (lf 16107724912)) (node (lf 100615582834835) (lf 68723570860061) (lf 3187075) (lf 100615582834835)) (node (lf 8117414155484147122316) (lf 1062970472097464460) (lf 3449251) (lf 8117414155484147122316)) (node (lf 1482915) (lf 990912328639266970) (lf 10604068894) (lf 1482915))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 16175169768) (lf 15435874405)) (node (lf 84122774184073) (lf 106115490054304) (lf 3162407) (lf 84122774184073)) (node (lf 53328528793629) (lf 14698569875) (lf 13087408144) (lf 53328528793629)) (node (lf 12416524455) (lf 139103322218709) (lf 16107462768) (lf 12416524455))) (node (node (lf 10671480967) (lf 66524816023577) (lf 139104933028021) (lf 16912449642)) (node (lf 32437673615371) (lf 1876173) (lf 3178821) (lf 32437673615371)) (node (lf 53330676293649) (lf 14497136790) (lf 123155503644696) (lf 53330676293649)) (node (lf 1417387) (lf 1035953273856082082) (lf 138550679928886) (lf 1417387))))) (node (node (node (node (lf 1138823) (lf 1400975) (lf 1876195) (lf 123157785346106)) (node (lf 720655664502898824) (lf 136902151184567) (lf 1693419988130267224) (lf 720655664502898824)) (node (lf 120407194837147) (lf 13490512007) (lf 3342667) (lf 120407194837147)) (node (lf 88521357598865) (lf 66526963769417) (lf 133051108442136) (lf 88521357598865))) (node (node (lf 11208417415) (lf 1080969475229286544) (lf 132506789404841) (lf 138551351017536)) (node (lf 99516339626131) (lf 12685107355) (lf 138554707230906) (lf 99516339626131)) (node (lf 85837127663781805736280084) (lf 14698504331) (lf 3309933) (lf 85837127663781805736280084)) (node (lf 319523) (lf 136904298930377) (lf 138548935098396) (lf 319523))) (node (node (lf 10403045515) (lf 16443154611) (lf 110016382146554406048989228) (lf 126458467762266)) (node (lf 10268893319) (lf 106115557073053) (lf 3547567) (lf 10268893319)) (node (lf 1288047087694561294) (lf 13557612686) (lf 3391869) (lf 1288047087694561294)) (node (lf 1368103) (lf 53332555816989) (lf 12483584058) (lf 1368103))) (node (node (lf 9731956875) (lf 101167352135830) (lf 1666395641519685682) (lf 16108003440)) (node (lf 6789122479188201341064) (lf 1630403) (lf 3408183) (lf 6789122479188201341064)) (node (lf 53328528793617) (lf 14832804051) (lf 131951059927056) (lf 53328528793617)) (node (lf 12416524425) (lf 139103053717661) (lf 105565330604086) (lf 12416524425)))) (node (node (node (lf 1204363) (lf 1417361) (lf 1892455) (lf 133053390143546)) (node (lf 12013707411) (lf 136902151184565) (lf 136905641107641) (lf 12013707411)) (node (lf 120407060603019) (lf 729161) (lf 3359067) (lf 120407060603019)) (node (lf 123708011454623) (lf 15101272277) (lf 10940022812) (lf 123708011454623))) (node (node (lf 110511187370119) (lf 92487031301390908245950482) (lf 136905372803241) (lf 15033983072)) (node (lf 954862087250813074) (lf 1548349) (lf 1711436585662906428) (lf 954862087250813074)) (node (lf 103914386186389) (lf 7315497035) (lf 3424627) (lf 103914386186389)) (node (lf 1368227) (lf 9150593986187708924056) (lf 105563719991326) (lf 1368227))) (node (node (lf 13624369291) (lf 12685058197) (lf 925803) (lf 138553095848026)) (node (lf 12282159251) (lf 1581121) (lf 3408159) (lf 12282159251)) (node (lf 87971601793166) (lf 1513271052548505616) (lf 83572547584016) (lf 87971601793166)) (node (lf 127005875314855) (lf 68725987057693) (lf 15033720928) (lf 127005875314855))) (node (node (lf 10671497359) (lf 35737953558581) (lf 2007157) (lf 131956831289446)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 3506491) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 14564368533) (lf 10939990040) (lf 53328528777241)) (node (lf 10994736873683535806474) (lf 1843297) (lf 123157516910646) (lf 10994736873683535806474)))) (node (node (node (lf 1597587) (lf 1581201) (lf 127558852821158) (lf 13087801408)) (node (lf 14161207443) (lf 7084382990303170461848) (lf 136905573990584) (lf 14161207443)) (node (lf 120407194820747) (lf 13490512009) (lf 3318163) (lf 120407194820747)) (node (lf 123705863938193) (lf 16711950553) (lf 10469531676) (lf 123705863938193))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 7315742819) (lf 868419)) (node (lf 30238650327059) (lf 68723839311931) (lf 139104664527069) (lf 30238650327059)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 3375481) (lf 8117288054694580748428)) (node (lf 10773348927599370633250) (lf 1558296054712582170) (lf 123155906297886) (lf 10773348927599370633250))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 925805) (lf 131956428636256)) (node (lf 12282159239) (lf 175926222979104) (lf 3178789) (lf 12282159239)) (node (lf 18144022470681) (lf 16309199059) (lf 100065222246416) (lf 18144022470681)) (node (lf 127005875298439) (lf 123709890977949) (lf 868387) (lf 127005875298439))) (node (node (lf 10671480971) (lf 66524279136297) (lf 139104933028083) (lf 16107044970)) (node (lf 50029859676187) (lf 1745097) (lf 3440961) (lf 50029859676187)) (node (lf 35736342700049) (lf 14161600663) (lf 10201096216) (lf 35736342700049)) (node (lf 3020251149) (lf 15101264032) (lf 12214681654) (lf 3020251149)))) (node (node (node (lf 9597689991) (lf 16174817453) (lf 66527500755017) (lf 126456722931776)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 2072763) (lf 7748434236364146507923)) (node (lf 8043492070650799079562) (lf 1663051) (lf 3490145) (lf 8043492070650799079562)) (node (lf 7084274890716363292816) (lf 16711884953) (lf 126454307012636) (lf 7084274890716363292816))) (node (node (lf 5033517067) (lf 1482805) (lf 59930564976683) (lf 16643981379)) (node (lf 10268893331) (lf 68723839311901) (lf 3326211) (lf 10268893331)) (node (lf 8117414157133615890572) (lf 13624729743) (lf 3539321) (lf 8117414157133615890572)) (node (lf 1417385) (lf 1810525) (lf 131951999451166) (lf 1417385))) (node (node (lf 1171471) (lf 101717107957911) (lf 1990771) (lf 15436914790)) (node (lf 101715094462613) (lf 1597507) (lf 3244331) (lf 101715094462613)) (node (lf 18144022437905) (lf 16309182611) (lf 123154966773776) (lf 18144022437905)) (node (lf 15637749927) (lf 123709890928797) (lf 16643981347) (lf 15637749927))) (node (node (lf 1171591) (lf 106115288719541) (lf 136905641074869) (lf 133057014022256)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 3195205) (lf 50031738740763)) (node (lf 88521357631641) (lf 14094483606) (lf 15369175064) (lf 88521357631641)) (node (lf 1548461) (lf 1089996469384528034) (lf 105565599039546) (lf 1548461))))) (node (node (node (node (lf 1204359) (lf 1368207) (lf 1908965) (lf 126456320278586)) (node (lf 1204243) (lf 136901614297257) (lf 1693419988130267192) (lf 1204243)) (node (lf 102814874558611) (lf 1892551) (lf 3244369) (lf 102814874558611)) (node (lf 106113677910169) (lf 53332287234073) (lf 136349643374616) (lf 106113677910169))) (node (node (lf 13355901063) (lf 1466419) (lf 136904835915977) (lf 14630469699)) (node (lf 99516339658901) (lf 12550824107) (lf 2072701) (lf 99516339658901)) (node (lf 85837127663781805736280076) (lf 981896882577490058) (lf 3342701) (lf 85837127663781805736280076)) (node (lf 352291) (lf 123709622395033) (lf 10940039198) (lf 352291))) (node (node (lf 11476787339) (lf 12685090997) (lf 139104396091597) (lf 14630600794)) (node (lf 12282175639) (lf 139101174472861) (lf 3391773) (lf 12282175639)) (node (lf 87421577519247) (lf 6510190609) (lf 3416479) (lf 87421577519247)) (node (lf 10847144904496058220550) (lf 68725718605853) (lf 12886237248) (lf 10847144904496058220550))) (node (node (lf 9731956875) (lf 101167352037526) (lf 1666395090623021106) (lf 16643981413)) (node (lf 7969714099905612644488) (lf 1663171) (lf 3424567) (lf 7969714099905612644488)) (node (lf 53330676293663) (lf 14295916693) (lf 136349106503696) (lf 53330676293663)) (node (lf 15637881001) (lf 139103053652125) (lf 12214362166) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 1974445) (lf 7047274595) (lf 136351925076026)) (node (lf 14161191059) (lf 136901614280857) (lf 136904835801273) (lf 14161191059)) (node (lf 102815008776339) (lf 7047159881) (lf 3391835) (lf 102815008776339)) (node (lf 88521223381137) (lf 16711885013) (lf 100066027552796) (lf 88521223381137))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 8855486620552901755048) (lf 1876163)) (node (lf 954862087519248530) (lf 35738222026805) (lf 1711436585126035516) (lf 954862087519248530)) (node (lf 121506572230797) (lf 893005) (lf 3539315) (lf 121506572230797)) (node (lf 1400995) (lf 1794139) (lf 10603749406) (lf 1400995))) (node (node (lf 13624500363) (lf 1499191) (lf 925799) (lf 15369764960)) (node (lf 100615985488007) (lf 175926223011896) (lf 3440927) (lf 100615985488007)) (node (lf 87971601760398) (lf 1728595) (lf 85771570872336) (lf 87971601760398)) (node (lf 12282290311) (lf 123709890978005) (lf 1876131) (lf 12282290311))) (node (node (lf 10671497359) (lf 35737953558569) (lf 68727597867123) (lf 133056342933606)) (node (lf 7969822190145161560200) (lf 1646787) (lf 3350935) (lf 7969822190145161560200)) (node (lf 35736342732817) (lf 14564352199) (lf 100065759117336) (lf 35736342732817)) (node (lf 12550774955) (lf 1585320401323098144) (lf 12214640694) (lf 12550774955)))) (node (node (node (lf 873787397950750854) (lf 1974465) (lf 127558852591782) (lf 119859653066816)) (node (lf 12013756563) (lf 9150449853405433594024) (lf 136904768684216) (lf 12013756563)) (node (lf 120409073901723) (lf 15638143177) (lf 3375457) (lf 120409073901723)) (node (lf 123708011454621) (lf 15101272217) (lf 13087506460) (lf 123708011454621))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 7315742795) (lf 1597546)) (node (lf 30238650327047) (lf 33539064504349) (lf 1139544861982818492) (lf 30238650327047)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 3408249) (lf 8117414157133615939732)) (node (lf 1384611) (lf 1558295504352788506) (lf 15369224222) (lf 1384611))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 925801) (lf 136354475212896)) (node (lf 6715326495144419672198) (lf 12953559225) (lf 3227941) (lf 6715326495144419672198)) (node (lf 18144022470673) (lf 14295916691) (lf 102264245534736) (lf 18144022470673)) (node (lf 8486322021408760414342) (lf 121510733455517) (lf 1335402) (lf 8486322021408760414342))) (node (node (lf 1171595) (lf 66524279136281) (lf 136905641320629) (lf 16241279082)) (node (lf 50031738724379) (lf 1876169) (lf 3506497) (lf 50031738724379)) (node (lf 53328528744465) (lf 14497235142) (lf 13087473688) (lf 53328528744465)) (node (lf 7315234859) (lf 123709823844512) (lf 131953610063926) (lf 7315234859)))) (node (node (node (lf 11208302727) (lf 12953395345) (lf 66527500754985) (lf 12885770304)) (node (lf 1220629) (lf 1414163272302936090) (lf 1990875) (lf 1220629)) (node (lf 8043618172539944263826) (lf 12175328511995280900106) (lf 3514795) (lf 8043618172539944263826)) (node (lf 8265006124671624773776) (lf 136904298930389) (lf 10469851164) (lf 8265006124671624773776))) (node (node (lf 9597722763) (lf 12416622771) (lf 7181459499) (lf 16644595832)) (node (lf 87421443301511) (lf 103916399665309) (lf 3350935) (lf 87421443301511)) (node (lf 1302559) (lf 1654982) (lf 3187075) (lf 1302559)) (node (lf 1482921) (lf 53332555817045) (lf 136350046027806) (lf 1482921))) (node (node (lf 17043571204107) (lf 101717107859607) (lf 64329148424243) (lf 868453)) (node (lf 119309428007061) (lf 614467) (lf 3326251) (lf 119309428007061)) (node (lf 35736342749209) (lf 8929206032956583854226) (lf 15369109520) (lf 35736342749209)) (node (lf 1515689) (lf 139103322218701) (lf 16644333688) (lf 1515689))) (node (node (lf 1302671) (lf 101717107974297) (lf 9298262528114529304756) (lf 136355548954736)) (node (lf 87421711769747) (lf 1646791) (lf 3227973) (lf 87421711769747)) (node (lf 88521357631633) (lf 1777753) (lf 126454038577176) (lf 88521357631633)) (node (lf 1417357) (lf 827491) (lf 12482797626) (lf 1417357))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13c4265c54b0995 0xd02343c1410d0b 0xe242bf4047808e 0x19541c485828d13) (w 0x3f40a0468b8cfe 0x1a3e03883408d1b 0xb5427cc4c509f1 0x19c434486508d23)) (q (w 0xb5426184f68d13 0x14ec29c469389a2 0x121c34bc4f50d2b 0x841a1469985aa) (w 0x1a761cd82fc8d37 0x14e629c853b0a35 0x1a7e32280fd0c0d 0xd02350c54b0a69))) (q (q (w 0x152c27446a380ba 0x1a8635084e289d3 0x10ca352c307067d 0x1241a146a783ba) (w 0x1aae19182fc8d53 0x134a356c0450681 0xacc2d044c5898a 0x1abe037834289a7)) (q (w 0x19b2358c0b104c9 0x50a336c44d08a2 0x1ad60b386b381fa 0x1ade0b381630ab9) (w 0x8b426a853f09c1 0x34c0a8422d836a 0x1ae6139825489c3 0x51235dc24b0901)))) (q (q (q (w 0x13c235ec1610166 0x1b0614d86bf89d2 0x1b0e0b382b505a2 0x1052362c4cf0289) (w 0xe9c1fa46c783a2 0x15142a385188d93 0x1b2e061814e8a33 0x1472366c07f0299)) (q (w 0x1b3e27b851d8a3e 0x13ca260c4c109cd 0xb4c368c5450a8e 0x14362a5850c8da7) (w 0x1334275c54709d5 0x18a42e580168dab 0x178432180168b97 0x18542e380168bc3))) (q (q (w 0x173431680168b8f 0x18042e280168b9b 0x18a607f81010b8b 0x18b616d81fd0595) (w 0xf6e1ef83db05f9 0xfca34ec3910d39 0x1d42e646d787a6 0x484006811e8db3)) (q (w 0xbf42e78016823f 0x138e2a584e28243 0x13c22e7c6970911 0x130426746db89c6) (w 0x17a42e180168dbb 0x1b7e0e882688b87 0x13422a2c5470a89 0xe7424a44c38986))))) (q (q (q (q (w 0x1864139865689a3 0x1d40a646e18bda 0x1b9610581c28dc7 0x1362373c4fb05d9) (w 0x82225fc1b5097e 0x52a26cc1f100ee 0x84437246e98172 0x1bae36782d28dcb)) (q (w 0x171a376c35b06f1 0x6c413446ef80ea 0x1cc0a846f1835a 0xb94174837c8de7) (w 0x1bde03f81508deb 0x143a37cc1110295 0xc1c1a146fb8a8e 0x1bfe23a84908dfb))) (q (q (w 0x139e273853b0d89 0x1fc1a0833107e5 0x6b40d882628d8b 0x1b9412082628e03) (w 0xd02120c70103a2 0x11342dd46e58646 0x74420b47018b7a 0x1c160e882088e07)) (q (w 0x1c1e15a82b30b49 0x1c2630382b30b39 0x1c2e17282eb0831 0x5a386c6930289) (w 0x2ba378c6f50de2 0xd5c1bc40af8486 0x113c33a42438722 0x102c249439188a2)))) (q (q (q (w 0xc2c1a1470f880e 0x14b629d852c8e23 0xd0a294c54b0a51 0x5f40a5453b8612) (w 0xa5a389c0c30a97 0xcfa38ac1bd0382 0xb4238bc2e505ce 0xc6a38cc4ad0da2)) (q (w 0x14d4245471b83ce 0x1c76204844a8a6b 0x14da38fc0270685 0x1afc14e45378a8a) (w 0x14fc25c472185a2 0x1c8e0da800309aa 0x392295c5470a55 0xc6401a47258106))) (q (q (w 0x12ec25c80028633 0x12ee19283408973 0x1192393c0290685 0x4442e6446588de) (w 0x1a86350848a8e53 0x1cae10481fb03e5 0x1cac0d681af0411 0x9c413985868e57)) (q (w 0x1cbe35f829e8e5b 0xd02398c46f0959 0x13a42a1473380fe 0x1cde03d814e8e6b) (w 0x1ce60e281e90411 0x16b239dc34b0b79 0x9cc31f473d84e6 0xbfc19f473f8c2a)))))) (q (q (q (q (q (w 0xb4436d82568e83 0x1cac02582088db7 0x1d16115829c8e87 0x13ec284c53f0a11) (w 0x9660e2825889f7 0x188a3a3c22704c9 0xe3417e474984ee 0x1d2e1be837905fe)) (q (w 0x1d361c982ff06f5 0xd8e1b1836507e1 0xbf23a7c3070689 0xda417e43d187a2) (w 0x1bbe03d86ee8ea3 0x1d4e22d81e30861 0x1d561c6839305f9 0xbf23abc18307e5))) (q (q (w 0xd9417e4759874a 0x125c125847e8eb7 0xf3c1e8475d8922 0x12540f3842e879f) (w 0x1fc1a243d18922 0x15dc2b680168ebf 0x6de0db80168adb 0xb6a3b0c0630299)) (q (w 0x10141fd476383fa 0x1bae37583ee87f7 0xfa61f482f907d5 0xfae1be831106f1) (w 0x13323b2c23104c9 0x1b540a147678a8e 0x1da615a8163053a 0x95a3b5c39506f1)))) (q (q (q (w 0x173c16844e789ce 0x112e19b844a8b9f 0x143a3b6c19105b5 0xed4346850f8ece) (w 0xe8417e476781fa 0x9ec16a43a1874e 0xe7e1cf87588edf 0x112e22d82010895)) (q (w 0x15a23acc0f30281 0xdf23b8c54d02ae 0xf0c1da4773860e 0x7660ec82088eeb) (w 0x95a356c04d0d59 0xb6a3bbc1410dba 0x140c1764779858e 0x1b4636884ae8a07))) (q (q (w 0xb6a3bdc19907e9 0x54c1f9477d8336 0x1e061bf83f08eff 0xfc23c1c37f07dd) (w 0x77c1334785872a 0x1e2604a82648f0f 0x10a420a81db092d 0x1e2e0e684148853)) (q (w 0x106227fc4ff05d9 0x1a9c20c430b8616 0x108424846a78826 0x1e3e0ee842e8f1b) (w 0xeb23c8c0fd0769 0x1e4e1bb837d018e 0xbb2280c50105d9 0x1a5c16844fb89f6))))) (q (q (q (q (w 0x1e5e18383768f2b 0x2ba3ccc42108b5 0x6cc1fd408d811a 0x8ee0d8823a815f) (w 0xff21fdc40b08fd 0xba41af43fd8366 0x7ce0d781f286bf 0x1aea0ebc1ad03ad)) (q (w 0x102c240447f8816 0xc9e17383268903 0x10ca217c407085d 0x101c2184433880e) (w 0x7b60d381ec8863 0x11ca18fc2df063d 0x100422244738806 0xd461708350888b))) (q (q (w 0x71a1a9c2e106a5 0x6ac1fc41a5834a 0x71e05e82428357 0x9020d4c1a90459) (w 0x1bd43a5422d85ae 0xe25e80028483 0x6d2121c4d50369 0x13f417641b589ae)) (q (w 0xbb62a384c685af 0x148a1fcc51f0991 0x14fc26d44bd8a7e 0xb5e2a082d6898f) (w 0x13fa0dac5330369 0x145428044c98a66 0x135e27784de89ab 0x5a001c4ef0005)))) (q (q (q (w 0x6ec00b41ad835a 0x6ce0d980168377 0x5a0d7c1af002d 0x6e400b41b18362) (w 0x136e2d380168373 0x5a26fc5d3002d 0x163400b44ef8bb6 0x13fe2ef801689fb)) (q (w 0x5a280c5d7002d 0x240e140178aa6 0x3e00781c28013 0x70a009c0130385) (w 0xb8c0d541c38b92 0xbac05741ab87fe 0xff620283fc815f 0x70a0d9c2eb0365))) (q (q (w 0x16c426d41c38c5e 0x136e31984de87ff 0x13f226fc63b09dd 0x18fc27f44ef8b2e) (w 0x13fe31b850089fb 0x1c7200bc55b002d 0x14563a985018402 0x147e00780090361)) (q (w 0x122a291c4f905a5 0x1d4a299c4cf0d2a 0x124193453f888e 0x151e1a1833f0a83) (w 0x4d22a9c50108b5 0xfe080814d007e 0x4e4044824d0159 0xfca044c14b026a))))))) (q (q (q (q (q (q (w 0x122a056c3e1032a 0x106c2c6c2d50d2e 0x7ac0d4459788b6 0x169e00381228353) (w 0x148e1da85230a25 0x12a22e4c50f0765 0x15141d884610876 0x174e11587768877)) (q (w 0xf1c15e86d30959 0x89c35845d788de 0x177e034814e8bb7 0x18be26584f10edd) (w 0x1ac6135846d0929 0x1baa288c52d0a21 0x13ec1a9452d82e6 0x13ee061837886a7))) (q (q (w 0xf9e1f283e705f9 0xdec1bb809506bd 0x12b40fc84448d77 0x14641f741f98952) (w 0xfba38ec4ad0da7 0x7e23a5c2d10d9e 0x10520fcc4d50a4a 0x14b226ac4190626)) (q (w 0x25c13245258566 0x1dbe0cb83f28a5b 0x1e6e17a83030d75 0x108e17984230aa5) (w 0xf5e1ec83d705f9 0x6d60da84dd03d9 0x9a4133823f0475 0xe641c782fc847f)))) (q (q (q (w 0xf662138412871f 0xe8e1d583a305f9 0xeae17a842b0eb9 0xb4a26ec2b505a1) (w 0xa04249479d856a 0x8d4134479f88f6 0x1e8e14084948f43 0x1e9621781bf07f5)) (q (w 0x1e8a3d3c2b50dd5 0x2cc0a047a388ee 0x1bc0bf814c8f53 0x1eb618384128f57) (w 0x1a923d7c06f0299 0x11f424a47b18642 0xc2434d837a8f67 0x12a419781f88f6b))) (q (q (w 0xbd417f86ba83f3 0x1d1e3a384628f6f 0x121229cc53907dd 0x115422b84a90a6e) (w 0xcc43a8445588de 0x1d46189833e8a6f 0x1ee61ae80cd06f1 0x1a943ddc33308b5)) (q (w 0xd741bc47bd8842 0x1f0634885208f7f 0xc1c35285410685 0xbcc17f85468a83) (w 0x140619985008f87 0x1d4a3ddc7bb0aa5 0xcc43ad45018a02 0x1f1621087ac8eb7))))) (q (q (q (q (w 0xdf43e3c33d0775 0x1f2e04180348f93 0x1b6e15a822b0db5 0x1e5a0eac1d50615) (w 0x1f36183837b012a 0x1f3e04c80910ee5 0x1f4620983170d4d 0x151a1ecc30107b1)) (q (w 0x11bc2e747d38622 0x1f4e17987d28b9f 0x139a3eac0c90295 0xcdc22d44e78166) (w 0xf4c1f8433785fa 0x1f661b583fa8faf 0x16a38ec3cd0e39 0x2540d647db866a))) (q (q (w 0xf0c3d347dd804a 0x1f7e07f85c28f4f 0x17da3f0c39706f5 0xf3437547e38696) (w 0x9ec2fc47e5857a 0x1f7e08087de8fcf 0xd02368c6d10f39 0x9ec3a547e980ee)) (q (w 0x1cbc3ce474b8712 0xf7417e472f856a 0x1fae1f883dd87c2 0x170a292c3c50a49) (w 0x1fb62f88013001e 0x17d2230c46f08c1 0xd0a3f7c5f7089a 0xc5c3f8c417040e)))) (q (q (q (w 0x17d23f9c5f30622 0x105a3f9c7f308a2 0x17d422885f3040e 0x81c20c47f58686) (w 0x11442f987f78686 0x1fe62f483fd0bea 0x1fee17c849f0a8d 0x165c13c81a90e5d)) (q (w 0x178c07e876902c6 0x8f424c84a10bf6 0x83c10b87ed0bca 0xbf419083330bd6) (w 0x17e43fc845d0ff6 0x21c3fa8421084a 0x1c42d485c30aaa 0x12402e807f00fa))) (q (q (w 0x17c42f4833f0686 0x17dc3f9837f0bde 0x17d422885f3089a 0x8f600487ec8353) (w 0x9e60ec81d70411 0x12aa212c3f30bd9 0xc1c2f944398872 0x6a60d485f508a2)) (q (w 0xd0a0e5c1cb0829 0x17c411e45ef80fe 0x17ee14582da847b 0x6a41fa472f8582) (w 0x1fce05683a08fdb 0x8f23fac107026d 0x1fd23fcc2c50582 0x22c09e47f5814a)))))) (q (q (q (q (q (w 0x7740eb41398272 0xa2c148823c8ff7 0x1ffe0b8858a8ffb 0xf463ae87a507a1) (w 0x1cee2a8873b0b69 0x1d761bb87dd06f5 0x7ca3d2c0930361 0x1cac13c81d7037a)) (q (w 0x1be2025c2790096 0x74413346f98196 0x6bc0d682089003 0xb94173875e9007) (w 0x201603f853a8ebf 0xd04183804f04f1 0x107c39148078686 0x1c8e37282fc883f))) (q (q (w 0x52a394c1150e51 0x32c2b648098196 0x203618384189017 0x19a2407c1150299) (w 0x8ac12a46698e1e 0x101c3d6865c84ab 0xdbc1a14811880a 0x1c8e17f872286df)) (q (w 0x1992409c3730685 0x1ac4256481588b6 0x1b661a586d88d63 0x99c13180cf0f49) (w 0x154c1898342902f 0x206621084148aa7 0x156240dc1010299 0x207630c85ad02ca)))) (q (q (q (w 0x182c2de80f30b41 0x2086059870c903f 0x208e108820b0011 0x1ba2412c0bf0e6d) (w 0xd941af48278222 0x3c1ff43b98772 0x16dc00985b70012 0x3c00985c69053)) (q (w 0xfca415c61b0012 0x14e4244482d8312 0x6160c285de8a73 0x1692016c02d01cd) (w 0x15a22d2c3c3078a 0x20222d1c5a30712 0x43c404482f81fe 0x1b403980169013))) (q (q (w 0x1e40a8483180f2 0x20d61a586749067 0x9a229cc46f0a71 0xd5c17e4837839e) (w 0x16641e6864c9073 0xaa410445a58b4a 0x20ee0f080e48553 0x20a219cc33900b5)) (q (w 0x1e3a41ec213041e 0x20fe2498495062e 0xdac17a878f092d 0xfd23c7c83f07f6) (w 0xc4073484182a6 0x211622885b89087 0x16b40bc87c107dd 0xe8c135828d0ad6))))) (q (q (q (q (w 0x16c4248849306fe 0xa361de847b0b6e 0x77c24984b508b5 0x11442dd43a3885a) (w 0x105442244b58b72 0x125c2dd83fd03b6 0x11d623a842d0b62 0x11d4422c78d0969)) (q (w 0x20a423d884488eb 0x108425a447588ea 0xe7c14685b4908b 0x116c2d885b7088e) (w 0xa341d18828851b 0x124a146c84508ea 0xe8e23d84b7048e 0x20f41d18447071d))) (q (q (w 0x16c423a8845051a 0x66c1f9428d8b6e 0x16de142826288eb 0x98a41ec285092d) (w 0x24c11d4845848a 0x1fa211dc26704c6 0x1dc4034847863a 0x21261d083f4900f)) (q (w 0xd022a9c2f30aa5 0x1ea2425c2f3064e 0x20d42b147a982aa 0x213e3af81ac909b) (w 0xd2428c4d70a09 0x5ec2da4853862a 0x8f235bc6b70aa2 0xfca42ac21b043e)))) (q (q (q (w 0xf8442443d587aa 0x2e405f85c290af 0xff617583fc90b3 0xee23eec2e90fb9) (w 0x10c3ed43b98132 0xa0e14187fc8fb7 0x1cba35bc6b71039 0xb9c29b472f8322)) (q (w 0x1d6e174875a8a6f 0x1fd23fec0c110b1 0x4c28f47f5857e 0x61605f81848a3f) (w 0xeaa40ec0d5106d 0xb841a942f785ee 0xeae002880686a7 0x1f92403c70f107d))) (q (q (w 0x70c28f47e582e6 0x20de1cc87b68a3f 0x53a3a5c1790e95 0x142d3483f804a) (w 0xa420887fa8b4f 0x21660e888068823 0x164a42dc04f0681 0x1354219485d82da)) (q (w 0x3040a54433882a 0x1de60c0877889ab 0x205e40b81cf0359 0x33e06480cf1005) (w 0x200a38fc07d0e3d 0x208c007885f8026 0x218610582110386 0x33c37b80c90a59)))))))) (q (q (q (q (q (q (q (w 0x14b63af807f102e 0x145617a82f90a29 0x99208ec0910239 0xf843aa4817818e) (w 0x3c00981b290c7 0x10ca432c4050012 0x8bc28f486783a2 0x21ae00981ac90d3)) (q (w 0x19f6340846f0cf9 0xaaa3a8c751085d 0x99a436c2bf045e 0x8bc1fd486f804e) (w 0x73c10443fb846e 0x21b6085886c90e3 0x8d4155809104c9 0x21d6066826490e7))) (q (q (w 0x21a243bc1d104c5 0x21e61328267039a 0x14661f785190e61 0x20a641482210e01) (w 0x1f6624987d9092d 0x95a43dc04f0e65 0x34440542578456 0x3c009856c90fb)) (q (w 0x21fe2be80090afa 0x4c007800909fd 0x240d748818cc2 0x8c413148838026) (w 0x16660798598910b 0x181a443c1430d66 0x2202444c60908a2 0x102422d488b88a2)))) (q (q (q (w 0x223e007888d880e 0x136a2ccc0fd0b31 0x4400a863708a2 0x242e648918016) (w 0x5a449c00f0026 0x153244ac4ef02e2 0x16a44bc17102da 0x10609e81370082)) (q (w 0x16e07b80fd0b15 0x4de0ae81610ab9 0x224a44cc00f002d 0x2426d464f8c9e) (w 0x224e32e800f0026 0x11fa44dc0f30f51 0x57c168489d86d6 0x113432a489f84e2))) (q (q (w 0x1b22451c6531143 0x13c416a41898312 0xf2c1e485028d93 0x229622e823a8797) (w 0x4ca185c1d30615 0x3fc37448a780a6 0x22a603e872a8dd3 0x1f72455c1010ec1)) (q (w 0x3ec25c48ad864a 0x22c62108492915f 0x1bda3f9c7f307e9 0xa74459c0b101e2) (w 0x8ac27184e904ae 0x12bc21e83b4916b 0xb4445a84f0887b 0x2dc25c48b5856a))))) (q (q (q (q (w 0xf8c0c983f28973 0x11ce1b08472916f 0x22e627884e90e89 0x71420d86a104a9) (w 0x22ee27587448d43 0x12e2457c0f9115d 0xf0c25640b5816a 0xf841cf83f4895b)) (q (w 0x119a25cc3f3073f 0x14c40d5846308e6 0x6ae12184bf097a 0xe2a21ec43d053d) (w 0x1e3a16bc2d70a16 0xa721c5c807048a 0x132c274868d0bb6 0x11ce07e82d309e2))) (q (q (w 0x8ea0f3c1e70f15 0x6641f944bd8392 0x19b41c8866a897f 0x142e13982d08723) (w 0x13fa298c41b0a65 0x176e26d853388a2 0x19ae2cf844d0b41 0x19c633884510cf1)) (q (w 0x19ea0ecc07703b1 0x1134324478b889a 0x1cb43f3856e900f 0x1cb43a485728fcf) (w 0x1d260e487868e5b 0x1e1e0e1800f1105 0x220e23d828f0929 0x22f62b382730aa9)))) (q (q (q (w 0x192245fc1ad04c5 0x8ea460c5a101ea 0xf0c3c148c3839a 0xbac17284128f07) (w 0x231e1e185e0918b 0x226600480131131 0x125245fc1b1117d 0x5ec2a743fb87f6)) (q (w 0x2ec1ff48c982e6 0xa3c23b84949197 0x4400a84da851f 0x2400984de919b) (w 0xf0c32348cf801e 0x11dc45848d18cf6 0x234e0ad85929163 0x153a46ac1fb0f0d))) (q (q (w 0x17ea46bc15b02ca 0x1ffc2a845fb8586 0x55c2cd47ff91ae 0x160c0bc862091af) (w 0x59c0b0857291b3 0x59c0bc856a91b7 0x233e33288ce91bb 0x153a44cc55f1131)) (q (w 0x225e44b856902ee 0x16262c483890d05 0x237e10d8223119d 0x23860b281770ad5) (w 0x23842a881610a99 0x19a6334851e91c3 0xeb2471c7d106f5 0x113433c43ad85f2)))))) (q (q (q (q (q (w 0xc1c40888e28cf3 0x1e6c45686a491c7 0x20443e886a70f2e 0x10ce219840d060e) (w 0x230a3cdc40d11c5 0x101c2094811837e 0x230e183837a915b 0x3c0e1800910d5)) (q (w 0x2ee05d876490d7 0xde407483670119 0x8ea046c0c7102e 0x10523b2c70f0f1e) (w 0x22fa0e6c1cd03c6 0x1b8a20ac2e7064a 0x18c407478f8202 0x6060c0878e901f))) (q (q (w 0x21f2471c1010295 0x87c46f487d8186 0x5fe0bf88aa843f 0xe2a3f9c18f0fe5) (w 0xd2c00b438b8e1e 0x237e22786509157 0x10ee37d852b0875 0x153a472c17f0b99)) (q (w 0x1dc42b548e782ba 0x16f40aa85a08ee3 0x1dc40aa88e691d3 0x23ae11a81b091cf) (w 0xe4246fc8df0ca9 0x85c10883fd10ce 0x19ec228867291db 0x19dc228866e8ce7)))) (q (q (q (w 0x8b413e82da8cdf 0x844433840510ca 0x235c2da422d8416 0xe42202c7ff0aba) (w 0x11a4131422d845a 0x8441c8886703a2 0xfba16cc8ed05b2 0xb6411644698786)) (q (w 0x1674228859e845b 0x1914228864685b3 0x8b610b822c8cef 0x1e4a46bc8e90b05) (w 0x166a178c2e505e2 0x6fc25e45a38b46 0x1e6c0ee8432897b 0xa720eec7ad101a))) (q (q (w 0x10ce15d80f381e6 0x1dc42c581690aa1 0xf8c1f9477191ce 0x16c2cc85b28f27) (w 0x166610b839080b7 0x1e1a3cdc23510e9 0xba417848e783de 0x8e443a42f185de)) (q (w 0x1bb606686ec91d3 0x23b646d88dd0b59 0x1882477c1770ab1 0x20c2478c61d089e) (w 0x15b2377c6ef02f6 0x5e42b8483182f2 0x1bbc0a745718bfa 0x1bc2479c1530182))))) (q (q (q (q (w 0x1b4c25648f5818e 0x26c11f46d38786 0x1d7c40148f784d2 0x229e0c788a691f3) (w 0x1baa465c0c11195 0x23bc2b947098e12 0x54c26a876111df 0xffc465814a89ab)) (q (w 0x5b42b948cb8ada 0x4040a785930182 0x16b247dc04502a6 0xdfc1bc48d391a6) (w 0x244063856c91fb 0x404060856891ff 0x1e8606687a09203 0x4ca47ac8f50ad9))) (q (q (w 0x115c2c64903831e 0x6ec06c829888af 0xbc447a88bf036e 0x5cc0b3858a8377) (w 0x59c2dc48d391a6 0x5e446549058c3a 0x3a418c80e49197 0x34c03f814e8633)) (q (w 0x171c0b383fe81a7 0x171c4798830920f 0x32606486f69063 0x122c00c803b083d) (w 0x1a5435a868d076a 0xac415784c50a1a 0x1d2c29085170a36 0x107e13d80fd07de)))) (q (q (q (w 0xd3229ec6910a79 0x140c283800300be 0x642c6841d0992 0xf0413d86b50d1a) (w 0x1eda00cc41f077e 0x5434e82fd0f72 0xd54391434d838e 0x13821dfc37906f6)) (q (w 0x37c14c43c180e6 0x9a404e81c90492 0x8e41ae88e90f72 0x126444e40df819a) (w 0x83c447441d88d6 0x13261e084b4883f 0x140e30e84510c3d 0x145c28688470769))) (q (q (w 0xf1607a83c507de 0x114424e85d70cf5 0xd9c0cf80e68a0f 0x1edc1af8219006a) (w 0x1a24063837903b2 0xf141bf85030a0e 0x8b40f8866f05b2 0x4fc006839107da)) (q (w 0x13c02343c58992 0x764107800e808f 0x13260f884510cc2 0x764283c20f1125) (w 0xe440f8886d0992 0x76633b84a1078a 0x19cc33783c30a71 0x197c31a81f8878b))))))) (q (q (q (q (q (q (w 0x19bc1e1846f0876 0xb5427985450ce6 0xe141bc834f0a06 0x114c1e2837f0702) (w 0x12743cd826b019a 0xe441f6822d0376 0x76633b84a103b2 0x16040fcc62f0d19)) (q (w 0x7e42bf43818b76 0x31c1c084510b72 0x4ea0fcc5030162 0x19cc16480ab07ca) (w 0x14943d3800f05b2 0x10c191820f05fa 0x2ae03b80110682 0xb263e184510cc2))) (q (q (w 0x724164865d0155 0x340fc823f0f86 0x76444483910782 0x3a055c22d0a06) (w 0xd410780eb04fe 0xd7c1b381c90432 0x31c3e188fd047e 0x1144330858103f3)) (q (w 0x8fe1c4837f001a 0x8fc32e81f90d11 0x341f680ab06fe 0xbf2055c39103b2) (w 0x1e9c28141f98a7e 0x11442c0423f8ce6 0xefa1b3c6890593 0x114432e838180ee)))) (q (q (q (w 0x19841c043858022 0xfb41b380c7070a 0x8fc1c4837f0022 0x76424c822d1112) (w 0xad436940ab8156 0x1d4a11fc67308de 0xcfc17982fb0666 0x9ac3a342fb8a8e)) (q (w 0x1a542428489081e 0xfbc28b851b0a52 0x183430883c308de 0x8fc28143818c0e) (w 0x19bc066822d0702 0xe0617c81f8847f 0xd342c0862f0031 0x3243e185bb0702))) (q (q (w 0x175432f86610c6a 0xfb4178845308a2 0x661168503010e 0x8c444981df0979) (w 0xd5c1bc836d013a 0x19743e1838105fa 0x8fc10788890032 0x334178839103b2)) (q (w 0x8b41f680ab0376 0x9fc44588928033 0x21d40e4820f06ce 0xe2447e809b11ee) (w 0x8b40dd80cd0032 0xe4405581d907da 0x6406f81ba8033 0x19dc1f6822d0156))))) (q (q (q (q (w 0x2ae11685028033 0x37e33785190ce5 0x1e220ecc4a30031 0x1fa445f423f8136) (w 0x8fe1dd82e9047e 0x2ec13fc20f1101 0xbc62288581082a 0x105405d820f0025)) (q (w 0x8fc178865d0afe 0xef4135827b097a 0x19bc15a80df0b9e 0x640ec85031112) (w 0x2ee339822d0722 0x6ec0ecc3250fd1 0x8b405d837f0dda 0x14d205dc01907da))) (q (q (w 0x126c05d423f8a52 0x6600c849f0032 0x19cc28182bd05b1 0x8b408585a501be) (w 0xf1433b40bb8032 0x2ec0dd879b04d6 0x15ca05dc3ed045a 0x16242c285a30bae)) (q (w 0x42c1bc80c70af2 0xdfc00c83ed045a 0xde2063c0bb0712 0xdfc00c80c711fe) (w 0xb62063c0bb0712 0x19dc33786730bae 0x26447a810b0a06 0x8b405d8389018e)))) (q (q (q (w 0x176a05dc4a50032 0xb62063c1190236 0x43433985030fca 0x11bc383871c81bf) (w 0x19cc444850305b2 0x37c2ed81090cde 0x9ac04640df818e 0xf3410c8719033e)) (q (w 0xb641b3846f056a 0x19bc33988890a06 0xe241f68115021a 0x1bb42ed837f045a) (w 0x2ec06380df06fe 0x23600c8391045a 0x1ab40dd40bb893a 0x31e00c822d07da))) (q (q (w 0xde407182190345 0x24404b887501a6 0xe441f680ff0132 0x34e1168019018e) (w 0x8641a681a10081 0x102422384b10966 0x83c43a826b0b2e 0x23f4069811f0a06)) (q (w 0x25c048808b0132 0xe441f6822d018e 0x10605d808d0032 0x106020849b0119) (w 0x11fa046c6ad0bb5 0x11ac132840b0a2a 0x23404b80910132 0x10400c83910932)))))) (q (q (q (q (q (w 0x107443a4019815e 0x5ec0bc854c8083 0x13540608761011b 0x232c2e340bb82a6) (w 0x4fc3ea814b0176 0x5e448040bb82a6 0x11447d814f02e6 0xc841dd40c182a6)) (q (w 0x2ac0b384b4818f 0x2ae11680190176 0x23242c981710ab1 0x3fc0a7806d0177) (w 0x54c06088310122 0x34e10c86b68183 0xfb411680ab0182 0x19c400cc3910032))) (q (q (w 0x3060cb87928157 0x239a06fc1cf1151 0x23e2071c20903be 0x20e4120410980fe) (w 0xdda086c74d002a 0x12ea08cc2e905ca 0xe4c0fc411b80ea 0x101c3dd411f871a)) (q (w 0xe5408f419f8a02 0x68e45687d0823f 0x1f343ae81b31019 0x79c40841bb860e) (w 0x1a941988540839f 0x7e63aa83f483cf 0x177a120c16f0a99 0x5d42a7427b81a2)))) (q (q (q (w 0x32c3df42f182d6 0x90612085688643 0x9e21a6c175002d 0x201c323435783e2) (w 0x906178824086cf 0xdea178c72d0bc9 0x153a011c0230042 0xeca1b6c16302b2)) (q (w 0x4dc2da438181fa 0x187a09bc8e10af6 0x158a1c2c65302ce 0xe142dd438982f6) (w 0xeee27c879c870b 0x164c2b981550b59 0xf160af8568877f 0xf9630f81790b01))) (q (q (w 0x1a1a207c15f0c29 0x194a21dc89f0166 0x5d42ae43898712 0x205a046c08d0af6) (w 0x65c25c42898512 0xf160ac83c488ff 0x16d21f2c3e50ca5 0x234c30c859b02b2)) (q (w 0x28405e80e68967 0x23447786188977 0x135610a81368993 0x182a269c4d30c41) (w 0x162a280c609089a 0xefc1e2856b02d6 0xf161cb83f4877f 0x1c4a28ac0f50f51))))) (q (q (q (q (w 0x218c1fa41038206 0x62e0c583f48a33 0x146e2c5816f0aa1 0x14962d081730ca9) (w 0x14a62f681670b51 0x146a132c37104c9 0x1cd4398436d86da 0x3340d7451b853a)) (q (w 0x1c8229ac269103a 0x2004134826b044e 0x84438453983a2 0x153e11986688a7f) (w 0x21ba132c26508d5 0xf3c1f840298052 0x92e12582948af3 0xa56359868509b9))) (q (q (w 0x12522c2c39507e9 0x21d22c4c281108a 0xd6c3b9458b8462 0x11e623c878c8b1b) (w 0x2122d1c2010f31 0x20f4116412f825e 0x175e42b83f28b4b 0xec20c3c1870295)) (q (w 0x1dc0d843b18786 0x18260ae85728bbf 0x54220cc1d10831 0x32c2e3460d8552) (w 0x1144328462f81a2 0x143e28783b68c8f 0x19a6007800910bd 0xe3a33dc04703e5)))) (q (q (q (w 0x108446246898e2e 0xbc63f382f08d23 0x10b437f83fd0851 0x3f428786b28853) (w 0x111c1ec81208a1f 0x2194009800f0012 0x102c23d85a30f32 0x11e421088c50852)) (q (w 0x242ed41218f1a 0x11ec1ecc013001e 0x125c248844903be 0xf62205c88d08b6) (w 0x83c205842d111a 0x10a622c840a87b3 0x221c1d5805d0e55 0x140c16a84f10996))) (q (q (w 0x112614683bf1112 0x11241d5807f0e55 0x75c21484b707ce 0x220c0e0842d0f6a) (w 0x91c24d828104d6 0x10ac1ec847b092a 0x48424e888d0816 0x10ea090c1211122)) (q (w 0x21440f643d982be 0x1ac042440b863e 0x10a6349814280d7 0x92e248824b092d) (w 0xf6c1d3c3a70ef5 0x64c2eb443b897e 0x116c20d86988893 0x12bc21b83b488f3))))))))) (q (q (q (q (q (q (q (q (w 0x1256198833e8923 0x17ca2d1c75507e1 0x52a2ebc5f508a2 0xd24373414b8fbe) (w 0xc4429b4347868e 0xca1a4c3410686 0x76c040801d01c2 0x125c18d84170686)) (q (w 0xe94213830107ea 0x20610a86208067 0x137a070c1d10721 0x233a085c1070216) (w 0x76e12381df03fa 0xe4218dc0e109b1 0x1f407143a59002 0x8d426f822f0cca))) (q (q (w 0xc6e07083a50636 0xc6c20bc6df0721 0x125e0ef88ce8637 0x7c410480650449) (w 0x18ec29a820880cb 0x136618d825d04be 0x136401087a109bd 0x6fc18d825f00ca)) (q (w 0xb42032c49704fa 0x11408e427d8d0e 0x14fc15581470216 0x199425180e303b6) (w 0x70418d825d04be 0xe42032c06503de 0x21cc26f80770e0a 0x38e18d853f00ca)))) (q (q (q (w 0xa8c085c0e104c5 0xe42071c06501c6 0x19941318869039a 0x19425083fd03de) (w 0x137a032c0e101c6 0xfd206ac0cd01aa 0xfcc03880e18692 0x183c13985fc81c7)) (q (w 0x192407e860a828f 0x97e46d861883b7 0xa6a151c6470ca5 0xb4627585450872) (w 0x226c18dc6d50865 0x1ab427043498456 0x1fc140852d0867 0x7cc065860c8873))) (q (q (w 0x1fc3af87fb035e 0x18340f9449790f6 0x1fc2f7871f0822 0x17ba24bc87b092e) (w 0x10e424b82090822 0x10e60e0807f0842 0x124c0df8317085d 0x63c42144938eca)) (q (w 0x125e1388820831f 0x1366138815f09cd 0xfea094c129025d 0x1f6421782f5062e) (w 0x147a097c22f046e 0x8bc17ac213041e 0x14cc38588cc87f7 0x6c611a81b104c2))))) (q (q (q (q (w 0x23540e682130721 0x8bc11b853f07fa 0x6c612e870f0362 0x15ec2da815f04bd) (w 0x1c3c1fd41cd91da 0x78c097423584ba 0x8dc3ec80770e0a 0x7c411a825d045e)) (q (w 0x1dc1a1412f8362 0x4be24e812e8363 0x7c6143842d0fb1 0x7c413388790715) (w 0x8bc11b851f050e 0xa0445841f1825e 0x11dc13287a2845f 0x18ea11ac2810466))) (q (q (w 0x2440a742378d22 0xf4212ec07f0d9a 0x7441038813106e 0xa141d2425f845a) (w 0x10543a84265845a 0x21d440985a504be 0x2164103876508fa 0x1c3c012826103a2)) (q (w 0x96108822d050a 0x9c0d7c047035d 0x177a12fc2090686 0x124c385825f0042) (w 0x8ec0498589048a 0x8b414280250b6e 0xc5c406842e804b 0xa1411d85890f3e)))) (q (q (q (w 0x218211dc3fd045a 0x8ec42c820708f6 0x8b4142870f004a 0x11dc43040258422) (w 0x153c2db8859040e 0x994108820b004a 0x8b4142870f0906 0xb941738344804b)) (q (w 0x91618d87588477 0x1b5c1f987d307b5 0x12b212fc88d07ea 0x151414e838108be) (w 0x3f426684eb0df6 0x92130c3c30d66 0x99624e8025842e 0x1c3c10581f10215))) (q (q (w 0x94132822d050a 0x42e0978266804b 0xdf2012c2170049 0x4be183835d019a) (w 0x482085c10b04c5 0x55c2ac41f1871e 0x8b61b685930b5a 0x1ba2132c2170241)) (q (w 0x664071426782fa 0x6660af849681c7 0x1d4a142c88d0895 0x70c334431b911a) (w 0x69e0d381b48387 0xd020dac09b06f1 0x120c00c434580de 0x6d604981b48033)))))) (q (q (q (q (q (w 0x1b5a082c1050a95 0x1cf42d4436d831a 0xe2e2b886048703 0x178a1c0c3810b7d) (w 0x9cc33f4147828e 0x12021d2c5f70c42 0x9cc26e436b86d6 0xfee15a83d887a3)) (q (w 0x14ea04ec0bd0139 0x1cbc202441580fa 0x10be15a86d0885b 0x157219bc369066d) (w 0x2ec2cd861902de 0x2fc00e814e8177 0x1aa43a0401d82a6 0x2b40fc436985fe))) (q (q (w 0xa26144819c815b 0x15e221ec2bb0879 0x12c4142444b872a 0x1234235445f88b6) (w 0x1043dc823911d2 0x8e41ae812f015e 0xb242bf40418f72 0x223417f83da8593)) (q (w 0x151a17fc39105ca 0xbfe17f83d307be 0x926076824901cd 0x15521e9c5c90281) (w 0x168223bc5e502c6 0x6ea23ec5bd02b2 0x1ed435283430092 0x195c0bd85668093)))) (q (q (q (w 0xbde22e82f68903 0x15a42bd81730ae5 0x5ae0b5859a891b 0x124e104872704f1) (w 0x3142e3449780fe 0xf743ab44e1817a 0x147e35686f289cf 0x16f21d3c3a7079d)) (q (w 0x14b6310856502c6 0x182223bc4770b51 0x186c30a85590892 0x156c2af84488a67) (w 0x14cc0af81630a9a 0x522299c22d0d6e 0x187a29dc069017e 0x86429fc621089a))) (q (q (w 0x3f41db454b804a 0x67e0cf83408a9f 0x157626e86850d19 0x191206fc00501bd) (w 0x1dc1ab447388e6 0xe5c4204357800a 0x15a625983bf0abf 0x61a2b8c6cf09b9)) (q (w 0x5dc00b41878186 0x15e606580d110fa 0x162643588651031 0x1a322cdc3070fed) (w 0x32c3b945a58166 0x1ec03a81b306ba 0x1fc37e40758dfa 0xb0416280128b6f))))) (q (q (q (q (w 0x54605881508b93 0x5140a08061115d 0x2b60ca80ac80c3 0x1c420cac13101dd) (w 0x135c29345df80fa 0x1caa0f6c1ed088a 0x1442054445808e 0xa7c1da81f50072)) (q (w 0xbb427586fb024e 0x1bac1e483468073 0x166c3374051856a 0xff42cd412787fa) (w 0xf419681ec83eb 0x143421783b503ee 0x21220f6c79d09e2 0x111c18d419b8336))) (q (q (w 0x2032176c2f303ef 0x171a18dc3fd03a2 0x9403e80770082 0x8cc17a432d8636) (w 0x11c3d242f590ee 0x77c38188770052 0x1854112874903c6 0x94196870503f6)) (q (w 0x1c14027874e8053 0x20ac1198535065a 0x1c140fd80290426 0xc6c0e88615065a) (w 0x7d2014c54b004a 0x78e164804788ba 0x128409780df0ad9 0x15cc178859683eb)))) (q (q (q (w 0x160c1f9821702a6 0x78c09381f5089a 0x1a9419183310666 0x1d541bf85810592) (w 0x15f42bb83950b0e 0xf1c07b852283c7 0xc1c02441f5856a 0x7ee2bb81e30592)) (q (w 0x1602112c22710ed 0x1372113c583089a 0x1aba119c2b50d62 0x53c048856d004e) (w 0xb263c787af00da 0x15ec46e82cd091a 0x15ca046c153011a 0x49a196c08d042a))) (q (q (w 0x2cc0fd43478942 0x10c418982fa8793 0x102e24c81268627 0x8a615b82290539) (w 0x29409983390fe9 0x4ce0e08107057e 0x70637d85450921 0x15b215bc08d0ae5)) (q (w 0x57c2a6433982ee 0x58c2b5442f8aa2 0xa52217c42f02ea 0xad414e429580ba) (w 0xd64093429d81fa 0x10c624f812686b3 0xff2235c46b024d 0x11741af43fd88ba))))))) (q (q (q (q (q (q (w 0xd561aa812686bf 0x12921aec35d024d 0x8e4093448d88ba 0x124622e86ba8473) (w 0xee224cc45d106d 0x117433e43b988ba 0x77622e81dc893f 0x49a250c45d0979)) (q (w 0x11740e7441d883a 0xc861908126839f 0x49a117c22f024d 0x4bc0934235846a) (w 0x1060208126825f 0xc6a03ac075024d 0xbd4093431b88ba 0x49e147812685eb))) (q (q (w 0x12fa147c8bd0ab1 0x134c30543a7874e 0xd8e1b1835e88bb 0x43c40281130211) (w 0x44e4028108821f 0x44c065c0cb0ded 0xf041d54113821e 0x10f2087c113021e)) (q (w 0x4ea07bc0f7078e 0x2bc11a40a5814a 0x126c1b34113845e 0x2360bc808c845f) (w 0xe4211ac27b11c9 0x9ee20583fd101a 0x5c41e0c2150aa9 0xa0a252c58f087b)))) (q (q (q (w 0x5dc1e044bd8416 0xb6c25e856f0783 0x12962528153058e 0x5fc0c287fd0295) (w 0x5cc29485550b1e 0x12942f2817b011a 0xeb20a5c3ed02a6 0x203c2e142f385e6)) (q (w 0x15bc2aa8185104e 0x10ec2aa41858b52 0x163c0b685ec875b 0x17a42f883e707b6) (w 0x17cc18086ae894b 0x155411185f7089e 0x5e40bb85a90bca 0x62a111c4a502c2))) (q (q (w 0x15542d4818b8352 0xf8c2c7816902aa 0x5562b782230bda 0xa0c16d82c310a9) (w 0xf7c0cd421b8436 0x86c2aa81710bda 0x5540a985e90be2 0x5bc1d685ec8437)) (q (w 0x5be2f485f102e6 0x5540b7821b0bc9 0xa0c10e87e282df 0x5ec2d485e50ef2) (w 0xf8c2f6815502ca 0x1ff210dc16f0b1e 0x88e0a4808500a6 0xf9c018806d0252))))) (q (q (q (q (w 0x2152018c5f10bd2 0xb1c16d81298516 0x155401885290bca 0x5bc2c783e30436) (w 0x17b2018c15302aa 0xc40a983f30296 0x17940bd84248063 0x54c0d483f68297)) (q (w 0x55421e85ec82ab 0x56c0c241558b1e 0x17b41f4816d02e2 0x163c0aa803102a6) (w 0xc60d4815307ea 0x17b40aac1530fd9 0x163c01885e502e6 0xe840ca83f68063))) (q (q (w 0x1794397885482db 0x3943fe816f8a52 0x17920c2c03102a6 0x4ac42a82230a52) (w 0x14c0b68185014e 0x17a42f8808500b2 0x170a0b6c03102a6 0x3ba031c06300d2)) (q (w 0x14a2034c1530352 0x21542f280ef8fe6 0x29c01885e90be2 0x1a405080630062) (w 0x8f2034c03102da 0x170a053c1df048e 0x39c050812b0a76 0x14c0d481530ffa)))) (q (q (q (w 0xa0c2f280ef0062 0xc42f485f100ae 0x1c54053405380d2 0x14a404884b91206) (w 0x17a42f887fd0b86 0x179406e803102a6 0x19c03480530252 0x14c0a980850042)) (q (w 0x54c02980848043 0x12e40ef829680a7 0xb3402980630a52 0x92403485e90be2) (w 0x54c01080e70142 0x1792029c0310352 0x84124805310aa 0x20c010c1530352))) (q (q (w 0xc42f487f280a7 0x1f7c0a640638be2 0x54c3fc85e50a52 0x84017802b0062) (w 0x1ff2017c06300a6 0x1f7c0a480db114e 0x84015803102a6 0x18c0b7802f00a6)) (q (w 0x1ff407240218062 0x1092017c03f03c2 0x1fe401785a902ca 0x1554018815305b6) (w 0x7fc09e402f8042 0x54c0178283058a 0x15540a9814b0062 0x6241ee402f8042)))))) (q (q (q (q (q (w 0x179423b817b0bda 0x155401885e90be2 0x66a01fc02f0042 0x1b8c2e1405387c2) (w 0x54c031c8250fbe 0x17b40b285a904ce 0x17c42f4802f00a6 0xfc01880210aaa)) (q (w 0x17c442b877e805f 0xfe01881530bd2 0x17b40b280630b51 0x155401780a1007e) (w 0x8601881530042 0x17b2017c3a9024d 0x5e42d485550316 0x842b7815f02ea))) (q (q (w 0x5541e085ec8063 0x842b780310bca 0x65c28c876e8043 0xfe24086228063) (w 0x17f42c881730c09 0x9cc3ca848680a7 0x9743c784da80c7 0x19440b989050b3a)) (q (w 0x1874319815304be 0x5e4412857e80d3 0x1a412f8651120a 0x1a6166863302a6) (w 0x201403f804b02a1 0x20e12780b30b72 0x181c04182570815 0x126c15684728107)))) (q (q (q (w 0x10e425b85b9014f 0x17cc3cf828108b2 0xef424e86070106 0x13dc271851d07de) (w 0x9941bf82d509e2 0x84c449847b00d2 0x20e10b861d041e 0x1942053c0a7096d)) (q (w 0xef417f83e70e12 0x12742dc8607014e 0x1e7c22c842b0872 0x197413582710be6) (w 0x1a4132837f0c66 0x83c109889308f6 0x1a61c882170c3a 0x1a404183950ca1))) (q (q (w 0x15fa034c39104ca 0xe441328069073a 0x20e023840a80d3 0x29e2e68165002d) (w 0x5aa06dc0c50b99 0x217430c40dd82f2 0x173206ec2b701ba 0x1ce03980790dde)) (q (w 0x5c2e6817b0b8d 0x44408a85c480f3 0x2054226866081df 0x13ea08ac409080e) (w 0x37c00c4127872e 0x19c48385cc8033 0x1aac19f40678d6e 0x1ada094c11506d2))))) (q (q (q (q (w 0xfd40e6412b87ea 0x5260b38620827b 0xcfa053c0a707fd 0x1c7c2ed414b86ea) (w 0xc943ee880d012a 0x52e1ac83fd0296 0xba41ba83710091 0x124417c85468093)) (q (w 0x52e0a5837106ea 0xba41ba83550251 0x1a6c2ed41298296 0x254094804906ea) (w 0x2560be878e8093 0x204c3cb885b04f1 0x124002802500ee 0x2be057846a800b))) (q (q (w 0x1d8a094c1150fd5 0x454056414b8322 0x54608a82fc815b 0x1a720aac11507b5) (w 0x4543aa416b822a 0x5be08a86a682db 0x3a009c1150025 0x454004400f822a)) (q (w 0x61608a838e8013 0xf9a0c4c11507ad 0x454411418b822a 0x65608a85368323) (w 0x21a20cdc1150eb5 0x4541cf421b822a 0x8f608a87f28447 0x47a12fc1150f0d)))) (q (q (q (w 0x454086411f822a 0xa0e08a83ce821b 0x7e214bc11510c5 0x4541ee41f9822a) (w 0x70e08a81c28587 0x1122163c1150d11 0x45407142cd822a 0xbe608a843a81c7)) (q (w 0x7c217ec11510d5 0x45422541f1822a 0xc9608a83368603 0x1622070c11501c1) (w 0x4542e44337822a 0xd6608a84e686ab 0xbd21b8c115074d 0x45401842f5822a))) (q (q (w 0xdd608a847e8063 0x228a08ac1150b45 0x138c364438f842e 0x82c3978828873f) (w 0x16c15d80388743 0x118201cc3c701ee 0x230a02dc2e105c6 0x614024c7970092)) (q (w 0x16a1d3c7bd05c7 0x106c31e8273047e 0x1243d687c506fe 0x85c309849d0c82) (w 0x189a02dc34707fa 0x59c3d8805d0a1e 0xe5c0b5862b0686 0xc1c17082dd05be)))))))) (q (q (q (q (q (q (q (w 0x1740cc423f8092 0x16c2ff823f0aea 0xc1c1a182170c26 0x16c2db85ae80b7) (w 0xb8416f854e80b7 0xb8416f83b08333 0x18c42288634847f 0x12202dc05b05bf)) (q (w 0x113431a42e1872a 0x16e02d83a98c72 0x18ac2ca83590b5d 0x151411f80f70332) (w 0x13c427984e90a1a 0xad417a826b059e 0xb741a384230bfe 0x16c2f380250c26))) (q (q (w 0x18d421886270c82 0x8ca0ccc2df0816 0x6641d4423f8f06 0x3ce15980f28333) (w 0x7440cc83fd1019 0x16e02d85e705be 0x7e20ccc3fd068d 0x5742d641f982a6)) (q (w 0xb3e21785730ab2 0xb762d8840f0aed 0x1eb216fc78b0d01 0x163217ac049062e) (w 0x102c3404317819a 0xea644288a486b3 0x7720d1c3070345 0x3a21d6c049073a)))) (q (q (q (w 0xe5c0c984bb03ca 0x11741ec41e58142 0x126c34043b18c42 0x182c2d085bd0692) (w 0xf06048858c8693 0x55c32a83710ac9 0x16842de88d702b6 0xdc61e0839082af)) (q (w 0x109c39581890f8d 0x1b1c0e8841910ce 0xff40068015039e 0xdc406543c18722) (w 0x62406381848197 0xe4417a81bb03ba 0xff40068015000e 0x31e218837106b6))) (q (q (w 0x160c1fe83ad0721 0x32c063834905eb 0x9ac13e40c78862 0x744058809304c6) (w 0x55c40f83910a72 0xdc406485bd002a 0xebc1178681056a 0x31c2fb80250c42)) (q (w 0x31c2fb83c10c16 0x128c218837106b6 0xa4414588ce8127 0x1fc37e8390818f) (w 0x32e0a9882e8193 0x102c34080f70ce9 0xd741cb837882af 0x3841f9422f817a))))) (q (q (q (q (w 0xfd414b83f281c3 0xfea13ec01504c7 0xd1c1a4c60b03b6 0x1042fb840b0d02) (w 0x160c06485bd0126 0x9f40cb86210326 0x129c049848d06e3 0x1dac14c43af80ca)) (q (w 0x1b7c04d823103be 0x200400680d5004a 0x22dc1c8800d01aa 0xf1204dc3af0d02) (w 0x1241c841938326 0x182c0ed85d283bf 0xe540ee839083b7 0x9c40ed81df0332))) (q (q (w 0x54c2c181970c42 0x17dc0c983c904fa 0x3242de83710136 0xf40d3409b8126) (w 0x9d415082b90882 0x76c11582290e8a 0x13ac2d086630c16 0x12744608141099a)) (q (w 0xedc1de87850cfe 0x133437d864907a6 0x24c04d88c10282 0x160a01ec0c90b7a) (w 0x9dc1d282ad0efa 0x182c0ed874504d6 0x13ac1278483093a 0x26c4608141099a)))) (q (q (q (w 0x64e06485bd0126 0xddc17f830302a9 0x64c33f83950f0a 0xf600a803d069e) (w 0x5400383950375 0x10dc33a4155801a 0x19fc0aa83908327 0xed40c984a9093e)) (q (w 0x192401e8681078e 0x13342a286fb0b42 0x24c04d88c10282 0x235a01ec0c90b7a) (w 0x26c01e8153078a 0x6ec1c8403d8192 0x5400683c9072e 0x1c06485bd007a))) (q (q (w 0x194049848c800f 0xe4201ec0070bee 0x1961ca83fd0346 0x3406a83df0219) (w 0xfc401e80070bee 0x196117803d80ca 0x13ac0ab83470c15 0x145426685450df6)) (q (w 0x160c32480250bee 0x17dc1a383b081ab 0x3541c8812f1182 0x26c2d080650b06) (w 0xf404980c90b7a 0x8e40668416807b 0x26e0df821e80cb 0xf432a83c306b1)))))) (q (q (q (q (q (w 0xc7a066c0930c92 0x5ac33685050652 0xde43b985830006 0x2c405980b70076) (w 0x14340a08143076a 0xfbc2908517098a 0x19242ec8087002a 0xf432a80c90b7a)) (q (w 0x17dc066805b0126 0x1a3a01dc06506ba 0x1641f58139032a 0xde40b581650aca) (w 0x160c00a835d017a 0x16f40ad85a102c2 0x54c01e86550192 0x26c1aa40cd8076))) (q (q (w 0x18842b285a1019a 0xec0b3816502b6 0xf432a80c90b7a 0x26e05e83788077) (w 0xf401d837f0d16 0xcac1da403b86ba 0xf4c26683530df6 0xe0c1c383c30282)) (q (w 0x102c2c1868102c2 0xdfc1bc80b1017a 0x16f43248663010e 0xd7401e86550192) (w 0x11a41ac40878126 0x2cc0a084cb0a2e 0xe7404d40cd82c2 0xec04380cd0b06)))) (q (q (q (w 0x192403285f706ba 0x195406485bd0126 0x16c001403b807a 0xf602d83ca8007) (w 0x22ba032c05b0169 0x16c16b408780b6 0x18602d80608137 0x137a028c05b00a1)) (q (w 0xfb4046405b80ee 0x2d60128120811b 0x7c2006c00d0265 0x6f40eb40c9842e) (w 0x356360879c819b 0x57c32a823d0b05 0x18ec23e852d02ce 0xb4a086c6210b7a))) (q (q (w 0x2cc0ed41339172 0xff41d6413984e2 0x4e609c82f48283 0x15fa0a1c05f00c9) (w 0x5a0aac56102ee 0x20fc08440178672 0x20610c808082af 0x854040844d07c9)) (q (w 0x113c2ef81548103 0x1e3c10b81090aca 0x13240bb815304ba 0xfb40bc8081112e) (w 0x13540e6408181b2 0x20606c83ed0102 0x160c22785df0afd 0x53c08480bf042e))))) (q (q (q (q (w 0x54c3c7807f04ba 0x84444c40d98102 0x4dc0b2872f0416 0x4dc1d080d907da) (w 0x225206cc3ed01b2 0x209412e86cd0d5a 0x3643ff889702a6 0x209412e810881b3)) (q (w 0x1adc05d81098f1e 0xfb40a980d9056e 0x5242de41378102 0x17f40b385aa8293) (w 0x17040b3862482ab 0x7cc066872a82b7 0x9dc0598776819b 0x1ae439c82a082c3))) (q (q (w 0x5e602e842882cb 0x142a0b0c22b02c1 0x1ada0c9c7450d7e 0x36a0cac20d0416) (w 0xac12440db817a 0x206c2bc4197818a 0x13520ccc153029e 0xcb444b41a387da)) (q (w 0x1ec00b41a787da 0x20bc16481990302 0x54c04081a3034e 0x1ee0fd857a802f) (w 0xe3a040c82f0469 0xa5c0444181802e 0x21040c04089871a 0x664362816c8333)))) (q (q (q (w 0x6060a981810ebe 0x5762d8815d0ab5 0x1ec0ae815304c5 0x60410a8771002e) (w 0xf1400bc017071e 0x854216415d82a6 0x29a0c0c01702ba 0x85400b80bd000a)) (q (w 0xa4441d400582ba 0xe6c062802c8333 0xe6c18a837a805b 0x68c0f080348347) (w 0x68e0028215002e 0x39414881950c9d 0x5c0a980050346 0x85406c815d0302))) (q (q (w 0x140c08190800b 0x2400780a6800b 0x14050814b001f 0x57410a84050302) (w 0x3a053c211002e 0x6040508291032a 0x29c0ae8215080a 0x4a002c017000a)) (q (w 0x1b62007c08b0332 0x1de410b80c70182 0x17ec10582111132 0x22541b68728814f) (w 0x209400780a70246 0x114061810f0416 0x142fd81870d96 0x1b2c0378153002e))))))) (q (q (q (q (q (q (w 0x29e00b800502a6 0xc62060c06f0d95 0x1732063c76d025a 0x1b2c022800f01b2) (w 0x30c06083c5030e 0x54c00b8005104a 0x107403a80ae801f 0xc84316839d06d6)) (q (w 0x2024133835d012e 0x114412800f0372 0x29c0c381530d96 0x5c00280c30dea) (w 0xe6c00e87ca801f 0xb6c12680e901ca 0x1406181530d96 0x7600b828b037e))) (q (q (w 0x22c0cc400f801e 0x1b2c02280c3036e 0xa941654075830e 0x4b4392408b830e) (w 0x1bd403a808b018e 0x30c16d81fd0d96 0xcf419d4075830e 0x5441f4820103fe)) (q (w 0x71c09383eb06fa 0x1be413380130132 0x1d414881870d96 0x1bd40a980a7003a) (w 0x22e00b80050186 0x173204bc10f0245 0x146c1de83cd105a 0x45c077822b0576)))) (q (q (q (w 0x25e07884ef012e 0x30c0828363024d 0xecc28884648133 0x115410f80d8815f) (w 0x2bc1a7837906fe 0x8ac04c85cd0786 0x41408185cb0b8a 0x13f42f080f1012e)) (q (w 0x3c00e80750526 0x22c0128021014e 0x61c0a986cb008a 0x209400b80050186) (w 0x160a98017000a 0x3e06881530e6d 0x9042ac81690b25 0x24182871a802f))) (q (q (w 0x2c02c805702a2 0xac01180848013 0x140a9812b02a6 0x140a9813d001e) (w 0x54c09e401d801e 0xb2010c00f000a 0x2c1fb82c30262 0x39c05480088047)) (q (w 0x1adc015819701da 0x7401080c50046 0x26007800502a6 0x54c00483f50965) (w 0x1942004c00f000a 0x554302401d920a 0x54c015806a8043 0x12cc005816b00b2))))) (q (q (q (q (w 0x241cb80050d6e 0x2b41674009801e 0x240e68023877e 0x26007800b000a) (w 0x1962007c44d0709 0x1bc05d402b82b6 0x30c0a9814f000a 0x122016c00501ba)) (q (w 0x54c040404586fe 0x2343174057805a 0xb40bf80050186 0x54c037814f00ae) (w 0x2140f0803680af 0x240658078806f 0x30c0a988e3000a 0xb402b80050992))) (q (q (w 0x49c0ba880a805b 0x4430a855b0dea 0x46004800505d2 0xe5c08080550111) (w 0x1541a685c680ab 0x20bc1fb839703c6 0x24002815307c2 0xe5c00b81e280ab)) (q (w 0x5e0a983f5000a 0x4400b805503f1 0xcd401b4011805a 0x240a9839302da) (w 0x1bc1a283f505ce 0x44016855f02a6 0x1e00384de8023 0x5e2dd81630ac5)))) (q (q (q (w 0x54c16783c50d6d 0x864086402d800a 0x210400e802d089e 0x43200ec0050022) (w 0xb41c28219089a 0x44002801d072e 0xb7405683be803b 0x14016801d039a)) (q (w 0xb74011401d8022 0xcc43524023839a 0x740e3801502a2 0xde1cd818e805b) (w 0xb402c87cf0269 0x540a9803702a2 0x28400e81c7017a 0x1f8442984ba805b))) (q (q (w 0xb435b839703ca 0x44004800502a6 0x440028569017a 0xde024801c805b) (w 0xe5c004802d00cd 0x1bf40028011006e 0x140088023003a 0x40407f84fe800b)) (q (w 0x5cc2cf88250f56 0x187c1c283e50712 0x854004c15307da 0x5dc3b685808023) (w 0x7600480110ac6 0xb1444082211069 0x158c004801d0582 0x87441a401d8022)))))) (q (q (q (q (q (w 0x74148828b1102 0x442b181770b02 0x8542b140118012 0x24008859f02e2) (w 0x85c10a884c8013 0x761ce80488023 0x13fa011c1d31151 0xde41bd835b0612)) (q (w 0xad42e7402d83b2 0x1562b88468806f 0x194a02bc2870941 0x73c43340598022) (w 0x24c26f406787fa 0x1be3e0846880d7 0xb0a03ac34b051d 0xad43a240798856))) (q (q (w 0x20631185f90d06 0x892042c0b10a71 0x13ac2ae829d04d6 0x64a044c68d099a) (w 0x214044408b856a 0x1c12042c0fd056a 0x1bf2044c1d1088a 0x130c359808d80ba)) (q (w 0x20607e808109da 0x6ca04bc4950a8d 0x4bc06f84190362 0x2860238099860e) (w 0x165a037c37f00dd 0x181408a833f0666 0x183c308814700de 0x1e42037c37f0bfa)))) (q (q (q (w 0x1bec05e80db118e 0x1acc1a784cd0ee6 0xc7402e807d0a1e 0x1a941a182f30646) (w 0x29e18380490a82 0xe5c02e82f10851 0x3f402480a70dfa 0x1eec29885a4815b)) (q (w 0xe5c19f807b05e2 0x179431180a707da 0x79c1bf806f015a 0x2840418049060e) (w 0xccc1bf859680df 0x25c19f854707e2 0x190c39f829480f7 0x1854300823b0bd2))) (q (q (w 0x1be04180a100de 0x1212041c31b0815 0x116c20d879d0d2e 0xeec2a4409788de) (w 0x25c22184ab014f 0x26204bc46f056a 0x1a82041c083091a 0x12440687ad06fe)) (q (w 0x192c13983fd0133 0x180c04185eb0c2e 0x1fc2056c40b00de 0xc1c1bf848b0836) (w 0xf4427a86950092 0x17ac13980ad0c9a 0x180c30b864b0106 0x864299406f80de))))) (q (q (q (q (w 0x1be037813f0107 0x11422b40ad8a02 0x19e0378066815f 0x19c03781390bed) (w 0x183c0a384568183 0x50c34640c3808a 0x6ac29784c50d66 0x10a2062c22b0486)) (q (w 0xabc062826f011a 0x3f420681330562 0x31603886fc811b 0x204253808d0ace) (w 0x113433385dd0bf2 0x30e03380c10186 0x31405780750dc1 0x1d603380c10186))) (q (q (w 0x19242f58273015d 0x19c03780750c96 0x199c226808c80eb 0x2362fc860f0bba) (w 0xbc4061c3c90eed 0x129c046856705f2 0x17e404080fd0456 0x1fba040c63f0c1e)) (q (w 0x206040808d84e6 0x6a41cb822b0185 0x2b407e80810092 0x1d4033806f0182) (w 0x432033c06f06ce 0x4fc0074075827e 0x19a007c1670caa 0x19e037853f000a)))) (q (q (q (w 0x1404042840b05bd 0x1bc1b3806700de 0x16e03e805a8103 0x19c037803b0dfa) (w 0x5e2033c0ad01fa 0x19e407e86fd011a 0x20403780ad00ce 0x1bc29f806f06ce)) (q (w 0x5c071858080cf 0x57c0078075089a 0x14fc09f806700de 0x194030400f80de) (w 0x1754001803c802f 0xc5c0d640038cbe 0xf60ea81d9101a 0x1240d482730131))) (q (q (w 0xff438b803c80cf 0x1be1d488be807b 0x126c17886db0d05 0x6b42c680b1017a) (w 0x18fc0ec880d0616 0xf41fe860f0bf2 0x14f42444075801e 0x51c24d861108de)) (q (w 0x1d4007803d008a 0xf41fe807500ce 0x11340354075801e 0x1d409f80d280d7) (w 0x1d41c281671142 0x1384178407d827e 0x188c0ec80990b1a 0x20601185c70bca)))))))))) (q (q (q (q (q (w 0x3c0ec83fd0636 0x3a03ec07d0bfa 0x15a203ec07d0862 0x1f4007813f07aa) (w 0xf4007407d82a6 0x19e201ec00f0862 0x10c2042c3a504e6 0x20203ac00f00ea)) (q (w 0x17f400781d907fa 0x3c218803d00ea 0xf6444800f80fa 0x6403ac00f0ce1) (w 0x3c15185d7001e 0x3f4139817880fb 0xcf417d40818682 0x134054813a811b))) (q (q (w 0x62c19381510086 0xda4425404383ee 0x20404680438086 0xab40b086370b02) (w 0x1a8a026c0fd0326 0x18cc214805d0086 0x58402684510afe 0xacc16c82ad04e6)) (q (w 0x1d433b80fd0326 0x126c01e807d001e 0x138c27481648087 0x3c0218390809b) (w 0xa021c00f0ce6 0x3e418780b705a2 0x1b6c38c84f301f6 0xf440458063006e)))) (q (q (q (w 0x642eb822b04e6 0x10c15a807508de 0x3c151800f1112 0x1674166857e8007) (w 0x1c5c08f40198c66 0xc00782ff07e2 0x3c1c8800f0ce6 0x10e3c08096806f)) (q (w 0x10c1de80a70e61 0x3c03a8889056a 0x3c1c880370006 0xc00785028007) (w 0xde18e868e8007 0x12aa021c553033d 0x102a031c4030802 0x1d600786730006))) (q (q (w 0x132c03ec4f10f39 0x19dc021805d0d66 0x3c01e8075094e 0x10c201ec00f0722) (w 0x3c281803d0006 0x1adc10c88de8007 0xc0b3800f027e 0x57c0ac8018807b)) (q (w 0xb3c10c85828033 0x4fc071853280eb 0xf400c844f00ea 0xc0af800f027e) (w 0x6404188f08033 0xe09f800f0006 0xbda007c2810b15 0xe7406b40198732))))) (q (q (w 0x2c00a86f50232 0x5623684d08017 0x77201ec0470861 0xec02d407587fa) (w 0x4407e844d0686 0x1d401e830706ce 0x122008c2170a02 0x85c03a40818352)) (w 0x1d9c01b856280eb 0x19ac01c83c701ee 0x1bec2758367027e 0x378a8a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136352328269855),(2,33),(3,72543850833281343355224119),(4,7114334241),(5,136902285377694),(6,6899897523071393882256),(7,136901480063123),(8,9150625498189215309855),(9,98967590600851),(10,136901546942581),(11,7890565455356656166736593024065546),(12,1135044011469906035),(14,16711999641),(16,8265006138415519318049),(17,127006076387463),(18,1581239),(20,15503646784),(21,9298167925029865488417),(22,120411019985002),(23,1121520014421336178),(24,123708078825629),(25,136904701649097),(27,8458359081833816665448633929555990),(29,1080944732324888602),(30,1892571),(31,9150593972439249518625),(32,12282126450),(33,1135043461714329742),(34,1892441),(35,1892467),(36,1892568),(37,8486340043503045820550),(38,1022581393780725258655153668122),(40,7869884441453394024628792596889617),(41,8265006138415385100321),(42,309514329630174497402702463008),(43,1121498574078943347),(44,15033966698),(45,131951194398832),(48,963203790936997240536834424849),(49,208915598712892),(50,14351814606019314769930),(51,69823804830787811909574715),(52,139104932905062),(53,1080984316354281579),(55,480376957082565696043135058035),(57,8265006123571307733025),(58,136354945572979),(60,75264524651116617197437085),(61,596755109056578810780854976544),(62,1855551770315939872),(64,15503638582),(66,74962256118053577792364599),(67,14351832620417824284678),(68,127006076756110),(73,131956093378672),(74,87421711753355),(77,36271464338120168576712728),(78,7748434236364347834515),(80,15503671479),(82,66497856869814173953056908),(85,1117019163707097185),(87,8522940759735494180896),(90,1139547611097399479),(93,1008911880117420065),(100,1139547611097301186),(102,69520097636385747455000710),(103,7158160946752423837834),(105,1085490668384796705),(106,37781330209935160542314528),(111,12483747975),(112,15100805262),(121,11584848044704326213661),(132,87971601817753),(133,1121499123901980838),(135,1532063),(137,1121528810648805490),(141,14698143883),(142,8043492070650799120522),(144,1139547611097399488),(148,1013428676837523613),(153,34759015660898587941011482),(155,9664471073),(160,131956898734195),(164,8855301933377975492641),(168,116561924391106),(171,6161933183980342984842),(183,9150666051479267770566),(194,136903761952962),(196,995415927595483293),(205,121510196502728),(210,1324114368224616454),(212,14564114486),(215,106664104706182),(218,14496981139),(224,126035128862779262621941786),(225,98967590600846),(229,127558852821161),(236,1794187),(241,123709621993496),(246,20771459326486016481161409988053434394),(250,37782289503680687360966685),(269,842273747646120104),(273,9187491980132570366109),(275,16107372568),(278,864778000343892001),(281,7708108006276379231926934898696224),(283,136904701403248),(284,100617327632498),(285,1597582),(287,517287690242628605853346771535619414253600),(289,14315123789751604543522),(290,37781108803955435071840278),(293,75264192533143952200892568),(298,11437499272096421175334),(299,11437499272096421175318),(300,1396207697464320022),(302,10738720915),(303,98967590625448),(304,2535585955985303143781221217329166),(306,139104932995288),(316,1035927981263011974),(317,16980508838),(319,132503232118890),(321,1013431426891710658),(322,138554640236765),(324,616552174755770939332808114320),(326,9335174030106943537182),(334,94905288935630121780789279),(337,15436873824),(340,102815478538382),(355,16711885004),(358,123708078530713),(359,864778000075456545),(364,15436316700),(367,16913399932),(368,16711999713),(369,136904701477058),(374,1139547061341700301),(376,1116998272919207993),(379,9298280541962477576307),(381,1117025214175854790),(382,98967590600871),(383,139103657795805),(384,1121520016971858114),(393,9150670556178675351720),(397,15503646835),(402,8892375600152152965314),(403,119860459298954),(411,9187564043223227007144),(419,1532018),(420,4868318102953192130084776423186457),(424,1522266157712302098),(427,126456388042891),(431,981901281160478835),(435,16107913306),(439,14564352142),(442,1121520015294079133),(448,9150449851754554531870),(453,8265006138415116664865),(455,15033966688),(456,1966310),(463,170978420654112),(465,9335174027362191507637),(467,136905372786882),(469,1491083),(470,1080990919329783923),(476,121510196109427),(484,1013393482733314071),(492,2398346975798534291481),(508,3514653),(510,1859699),(517,2072690),(520,128106460790951),(522,135),(527,132503232118923),(535,711652313672458273),(536,1794162),(537,100615985414283),(546,102266058358926),(559,16175136989),(564,12987070831177367224352),(570,123709823656089),(572,72846488039983529633185824),(582,138553096355955),(585,126456052400270),(587,126456052400287),(588,136903829037171),(598,14020088509750865256508),(602,15436333086),(608,3449143),(611,3186983),(612,1008911879848984609),(613,3383583),(620,2398324455051618361358),(621,1035908187906162790),(622,11806479192865622130720),(623,1080944184179867760),(625,3383607),(628,3383611),(636,3547457),(640,16107651130),(641,15436611648),(643,1085493966114455654),(644,3187027),(646,3383643),(654,3514721),(655,10671538315),(658,8855446047466539458593),(661,3416435),(665,864777999537676319),(671,16107700288),(674,3416445),(686,309512515282083774287235506198),(692,105563720744993),(694,684627416971264024),(706,16711950496),(716,1884353),(722,86441553675610017862246425),(723,981886983818403975),(731,1892511),(742,1008886590141939808),(747,15436529718),(749,126453636219014),(759,1622175),(788,6862904954082770862138),(821,16107405340),(822,16108011627),(824,16644882552),(825,16913318012),(827,15436824666),(828,16643981425),(829,12483657899),(838,10551947470165694996502),(840,136905372786883),(847,8486484160886587252763),(854,1269899),(859,1008911880251637793),(862,10551974489564368805902),(865,309514328670813196232205615135),(868,226503757856800),(870,10738720922),(877,309519768837001462063827255318),(878,2547999),(879,127005875388566),(882,13758480523),(884,720663362091032723),(885,3579082729848245288992),(888,824241204979908742),(891,10671571094),(894,1892494),(896,16107421726),(902,2398328948755641057294),(907,195),(911,1237127),(917,102265722617994),(921,1654943),(924,9529810983),(925,1080987066475610142),(929,102265722724494),(930,11585073225236054728730),(943,1597599),(948,309504657042854804172140847118),(949,136904298872982),(954,12765709902292852490266),(959,15101296673),(962,16711950556),(966,1121530463808970968),(967,87971601817739),(974,1441220604597854240),(981,87421711761553),(984,15503941837),(985,1121515068766748853),(986,1769607),(989,138554640236747),(996,8117553796209653760143),(1003,139103322202328),(1005,111611974123661),(1010,563003285641371677),(1015,16107618358),(1025,873778601589293190),(1037,720663362090942603),(1042,87971601784967),(1049,87421510402183),(1063,752188558744305798),(1083,127005942538418),(1087,810742502202212376),(1092,15436562490),(1096,1884355),(1101,10551803352778528759833),(1109,5387097863744826253409),(1113,10670530583),(1114,393702715667657787947958591520),(1117,15385102504420222361626),(1128,1135026959979126877),(1132,8855301930079440609313),(1141,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xbac17782e502dd 0x226c01b84cc8073 0xe5c33583c903c6 0x1241c782df0062) (w 0xf400887ef0816 0x140403a8039004a 0x8c0354011842e 0x912018c1d900b2)) (q (w 0xa0c33584750792 0x1c226863706ea 0x1fbc16f80230456 0xc4019849b0a02) (w 0x1e008802503b2 0x130412d81c504f5 0x160c05985a5099e 0x1234226822b0282))) (q (q (w 0xd9c02c85010fde 0x441708025000e 0xc634883a6800f 0x137a003c217000d) (w 0x105403b844d0076 0x3f417086fd00b2 0x4421883670a02 0x1e0028217000e)) (q (w 0xd42004c0090ca5 0x46233846306c2 0x1e10b80070721 0x1fc12e81570e85) (w 0x1b3435680338d9a 0x1e0038700806f 0x19b2011c02309bd 0x85c00380590b6e)))) (q (q (q (w 0xfc421582848073 0xda01dc3950602 0x85c0038039031a 0xe60be8108800f) (w 0xf612b88b30099 0x382024c6e90175 0x18a43d5404d80fe 0x14c0bd88250aae)) (q (w 0x1c30285fd0716 0xb34167405382a6 0x54c111877e80b3 0x150c11f406b8ad2) (w 0x13b4274851d09e2 0x1c7c2d3883280eb 0x67403c824a8107 0x209437484da80f3))) (q (q (w 0x864217408b82fa 0x25e08886f6811b 0x8600380530041 0x332029c35b0bb5) (w 0x3c437b80270756 0x266003853e804f 0x1fc38084d9044d 0xff41d686fd00ba)) (q (w 0xe4404c85010456 0x1cc02484c8814f 0x8a024c06d02a6 0x522011c1d90126) (w 0x195429288d90072 0x1b629f8009089a 0x1ce05882590e85 0x19e2049c0a70815))))) (q (q (q (q (w 0x1541b340a9815e 0x1a0432a80450862 0x93c04c80850152 0x1c0498501014e) (w 0x1cc0a640858722 0x54c0038049029e 0x214003806c80e7 0x24e04982de810b)) (q (w 0x9c4059855d06cd 0x16dc2c087b10b76 0x113431b801d05c6 0xe4404c80850a02) (w 0x7404240a78126 0x8c1a4401d8722 0xe4404c801d0b06 0x16f200ec0a70126))) (q (q (w 0xe44053801d0b6e 0xca00ec00700da 0x1c02011c1830f1e 0x1c00183910b6e) (w 0x7417083908067 0x1d0c37b401d8066 0x16dc281403380fe 0x1b600380030b5a)) (q (w 0xc2d585b71111 0x19c25a4085800e 0x1c001824f0b7e 0x19e04283fd00da) (w 0x9cc11584e30079 0x19c413986c900fe 0xf6033808500da 0x2ea033c0670b6e)))) (q (q (q (w 0x14033406d8432 0x25404540858816 0x24e1ce85808117 0x140c1cf82570166) (w 0x102c1328889000e 0x74042806908a2 0x7140588032812b 0xa341cf825504ae)) (q (w 0x1c281820f012a 0x74042840b1112 0xcc13880928067 0x140c034845104ca) (w 0xce042801d000e 0xc941d184470309 0xcdc23d878d0622 0x83c1fe84130396))) (q (q (w 0x2142108453046e 0xcc2058093803a 0x2422880688067 0xfca004c033010a) (w 0xcc0a9800905fe 0x822004c40b0126 0x76402981890f92 0x6420a81c501e2)) (q (w 0xb6433b81e90016 0xa7436182550e8a 0x12d427184e901e6 0x1b6c45a84f10162) (w 0xad400e824f09ba 0x1c28180090ce6 0x2e01e88890456 0x144058837f0059)))))) (q (q (q (q (q (w 0x138c00b867704b6 0x13c407d80fd0996 0x8ac15a879d0266 0x1ce200bc5d50cbe) (w 0x13a40a2829b00ba 0x5c27882530996 0x8ac15a85630f3a 0x150c00a84aa802f)) (q (w 0x10d421f829b09d2 0x98400840158456 0x1334000801b0a56 0x131c2848061034a) (w 0x7ac06a40018486 0x94c0004011856a 0x17c3b440018456 0x6e05b8065010e))) (q (q (w 0x6c12d86dd00c1 0x5400882430002 0x174432d857f0ac2 0x8ac15a801708a2) (w 0x9bc138826d04d6 0x1cac08d86768003 0xc743dd841103ea 0xe416c87330bde)) (q (w 0x12d403f82710b02 0x93c10c800b0002 0x140c444803d003a 0x460048673000e) (w 0x74104820f0cf5 0x27c092401580fe 0xdfc27680eb07f2 0x12c3758745003e)))) (q (q (q (w 0x1fc12786f701e2 0x13c26d4015802a 0x2fc05c873304f2 0x22c16c83cd002a) (w 0x1fc00884510afe 0x9ac1388001096a 0xad401e82190016 0x19cc15185031112)) (q (w 0x2400e824f000e 0x2e10c81368003 0x600e80010546 0xe543c283bd0465) (w 0xa7427484f10a86 0x20c02780cc8023 0x8c03f8733092e 0xec33b8011096a))) (q (q (w 0x24339824f007a 0x8ac00385030e2e 0x4600e80011112 0x54c02685330969) (w 0x1c00082190022 0x86401f4001803a 0x10a008c07304e6 0xc25a801d00fe)) (q (w 0x10c200ac009000e 0x7b414f40178002 0x19dc468807501fa 0x19cc15a8453002e) (w 0x1c28188890012 0x1a3200dc01d002a 0x133414e84dd04a2 0xf0c0e0807509e6))))) (q (q (q (q (w 0x114400b86770d3e 0x2433982b50036 0x5400385031112 0x1604017827e802f) (w 0xbc283401b8426 0xf6400d84510afe 0xec109867701fa 0xad400b82a30e2e)) (q (w 0x140c44480090ce6 0x400a801d000e 0xad4013829e8003 0x140c44480090ce6) (w 0x125c1a181e9000e 0x1f200bc07f049e 0x425a801709d2 0x140c44480090ce6))) (q (q (w 0x1340354001800e 0x54c09b82a30e2e 0x1c00a82190002 0x1c0084001803a) (w 0x16dc2d64011803a 0x5600380030002 0xc00085b70b55 0x16dc2e04017800e)) (q (w 0x2e00586188037 0x2400380370055 0x3c445d401f82a6 0x44024814d09ca) (w 0x2c00f82b501a6 0x7403381530042 0x16dc000400b800e 0x4004801a8023)))) (q (q (q (w 0x16ca004c0070006 0x16d402280550862 0xc000824f0702 0x5c004800b000e) (w 0x2600085b7002a 0x74c427881b00d9 0x5340a787430122 0x240a980d30092)) (q (w 0x26003801d0002 0x16b4218830700f5 0x412783810b7e 0x240038003003a) (w 0x15a2005c01100ce 0x1c5c2d6808d059a 0x1c001801d0022 0x74018800b0012))) (q (q (w 0x263f780018002 0x25c401400b8112 0x1d7c03f81d9019e 0x16c45585cc8023) (w 0x2200ac07700e2 0xe4200bc3910636 0x137416f400b8016 0x2c40a284cb09e2)) (q (w 0x8e443b86df04d6 0x174038873b002a 0xa420a85010016 0xe4400480170816) (w 0x1fc22282088017 0x240e8800b002b 0x1c02002c0050722 0x1417080070006))))))) (q (q (q (q (q (q (w 0x240e880150722 0x42eb40058722 0x2400080808013 0x6143d981508003) (w 0xc25a40098032 0x3c3784003800e 0xd041b981c30646 0x140648343041e)) (q (w 0xb1c090400b81be 0x560018005000e 0x116c103848f00dd 0x2c03b8015088e) (w 0x484000805701be 0x22440018005000e 0x76406f85da800f 0x1e0008007091a))) (q (q (w 0x1c107800f0025 0x4002800300ae 0x5603f8432800f 0x37c00bc0ab0545) (w 0x116c25883f08033 0x84c28f831306e6 0xd042f782ed064e 0x1406f80110032)) (q (w 0x10c003807f0002 0x66003807f000a 0x44246800b04c9 0x1d7c00c841500ae) (w 0x4002800700fe 0x14109841e800f 0x8ec02088028017 0x83c10980128023)))) (q (q (q (w 0x44c00585db0226 0x140038003082a 0x5400840038002 0x1c001807f01be) (w 0x28400040038002 0x2d417b40018006 0x2001c3950602 0xafc0004005893a)) (q (w 0x2e0838000800f 0x2008c2ab0001 0xd1c00040158946 0x6e0f780008033) (w 0x200ec2a70001 0x86c000401f8552 0x8e08580008043 0x2013c3570001))) (q (q (w 0x43c000400d801a 0x647580008053 0x8e14381c90045 0x176a00bc415002d) (w 0x110c23c402b8612 0xb5427985450952 0x11bc1e1850304e6 0x19c433b8673042e)) (q (w 0x175c00a80050722 0x2c008402d8032 0x1c052802a8017 0xcc407880f505b2) (w 0xc7419387db0eea 0x97c10283430682 0x17413c40078cee 0x120c04d86bd0f6a))))) (q (q (q (q (w 0x11c4197837f0bae 0x6425684af00c6 0x2a015c30d0786 0x2e3da85db036a) (w 0xbe15682bd05b2 0xb640058213000d 0x143416982ad057a 0x9c290851709f2)) (q (w 0x176a005c20f0432 0xb64184801f014a 0xcc416982ad057a 0x144c19387db09f2) (w 0x80c00383430682 0x1e013825f040a 0x13cc26585450055 0x1c01782d309e2))) (q (q (w 0x864013837f0426 0x19cc10782170a06 0x342b640078cee 0xe7420a81a110fe) (w 0x1f9413882d90016 0x148427c821305aa 0x19cc281800708d2 0x85c25a85d70cee)) (q (w 0x83c10c8027005a 0xa8c00a80050722 0x1c10b86b6800f 0x5c003c3910432) (w 0x8c007827e8017 0xa043728008801b 0x8c104820f05fa 0x6bc004c077000a)))) (q (q (q (w 0x105400680178bb6 0x36003800b0722 0x141a00bc415002d 0x8c2288017001e) (w 0x1c005800d0722 0xd02003c0290032 0x2e1b783f10336 0x12d428183c90e19)) (q (w 0xfc40d4839705e2 0x10c189828500ba 0xe4410b80050426 0x382006c015000e) (w 0x1c0068153040a 0x1c402c822c802f 0x342cc80170926 0xe543eb400d800e))) (q (q (w 0x1c00683910076 0x28c005809c802f 0x81412f81af003a 0x4412380ea8017) (w 0xd7c0da8013011e 0x176a008c37906ca 0x1c0058011017a 0x4743b5400b804e)) (q (w 0x4a401a800b0772 0x1e142c2841500f2 0x5c2cc83950932 0x84c10c8027041e) (w 0x641c8800d000e 0xdcc134400b8052 0x117c02183f1040e 0xc4c1078021000a)))))) (q (q (w 0x2c00a82fb0426 0x3c12f4005800e 0x8c20a801b035e 0x4144400d8016) (w 0x126400485850252 0x86420a8025072a 0x640038003001a 0xa41c880050016)) (q (w 0xb94000c019008e 0xcfc17380008007 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u88 (R u82 Z1115 82) 88),(R u34 (R u18 Z2560 18) 34),Z4052⟩,⟨Z384,Z1424,Z3017,Z4164⟩,⟨Z646,(R u103 Z1778 103),Z3639,Z646⟩,⟨Z806,Z2235,(R Z3935 u117 117),Z806⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1226 88),Z2678,Z4075⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),(R u127 (R u125 Z3163 125) 127),Z486⟩,⟨Z668,(R u103 Z1880 103),Z3764,Z668⟩,⟨Z828,Z2262,Z3957,Z828⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),(R u55 Z2716 55),Z4101⟩,⟨Z544,Z1538,Z3333,Z544⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3868,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z910 82),Z2331,Z3980,(R u82 Z910 82)⟩⟩,⟨⟨Z305,Z1381,(R (R Z2933 u59 59) u61 61),(R Z4144 u117 117)⟩,⟨Z608,(R u34 (R u1 Z1668 1) 34),Z3553,Z608⟩,⟨Z784,(R u34 Z2125 34),Z3912,Z784⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2370,Z4016,(R u88 (R u82 Z1008 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z4060 u117 117)⟩,⟨(R u65 Z434 65),Z1430,(R (R Z3094 u59 59) u64 64),(R u65 Z434 65)⟩,⟨Z651,(R u107 (R u103 Z1790 103) 107),Z3697,Z651⟩,⟨Z810,Z2242,Z3939,Z810⟩⟩,⟨⟨(R u65 Z130 65),Z1242,Z2682,Z4084⟩,⟨Z498,(R u125 Z1493 125),(R (R Z3198 u61 61) u64 64),Z498⟩,⟨Z701,Z1905,Z3833,Z701⟩,⟨(R u18 (R u1 Z838 1) 18),Z2268,Z3964,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2794,Z4129⟩,⟨Z550,Z1545,Z3456,Z550⟩,⟨(R Z772 u111 111),(R u40 Z2029 40),Z3879,(R Z772 u111 111)⟩,⟨(R u87 Z948 87),Z2341,Z3992,(R u87 Z948 87)⟩⟩,⟨⟨Z331,(R (R Z1393 u95 95) u123 123),(R u125 Z2956 125),Z4150⟩,⟨Z614,(R u98 (R u65 Z1694 65) 98),Z3589,Z614⟩,⟨Z788,(R u98 Z2154 98),Z3918,Z788⟩,⟨Z1023,Z2378,Z4037,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u88 (R u87 Z1213 87) 88),Z2630,Z4064⟩,⟨(R u65 Z443 65),Z1437,(R (R Z3118 u123 123) u128 128),(R u65 Z443 65)⟩,⟨Z657,(R u98 Z1827 98),Z3737,Z657⟩,⟨Z815,(R u107 Z2253 107),Z3945,Z815⟩⟩,⟨⟨Z185,Z1264,Z2697,Z4091⟩,⟨Z512,Z1502,(R u125 Z3211 125),Z512⟩,⟨Z715,(R u98 Z1936 98),Z3849,Z715⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2297 u47 47) u61 61),Z3968,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z262,Z1344,(R u63 (R u55 Z2817 55) 63),Z4135⟩,⟨(R u107 Z556 107),(R (R Z1629 u31 31) u64 64),Z3465,(R u107 Z556 107)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2086 u43 43),Z3897,(R (R Z776 u95 95) u111 111)⟩,⟨(R u87 Z961 87),Z2357,Z4005,(R u87 Z961 87)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1400,Z2971,Z4156⟩,⟨Z618,(R u98 Z1732 98),Z3614,Z618⟩,⟨Z792,(R u107 Z2200 107),Z3924,Z792⟩,⟨(R u87 Z1063 87),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4043,(R u87 Z1063 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u87 Z1218 87) 88),(R (R Z2646 u119 119) u123 123),Z4070⟩,⟨(R u65 Z450 65),Z1446,(R u127 (R u125 Z3151 125) 127),(R u65 Z450 65)⟩,⟨Z663,(R u98 Z1840 98),Z3759,Z663⟩,⟨Z821,(R u107 Z2257 107),Z3951,Z821⟩⟩,⟨⟨(R u1 Z200 1),Z1277,(R u55 Z2704 55),Z4095⟩,⟨Z539,Z1508,Z3317,Z539⟩,⟨Z721,(R u98 Z1949 98),Z3860,Z721⟩,⟨(R u82 Z902 82),Z2309,Z3975,(R u82 Z902 82)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),(R u88 Z2898 88),Z4140⟩,⟨Z565,(R u88 Z1649 88),Z3496,Z565⟩,⟨Z780,(R u107 Z2102 107),Z3903,Z780⟩,⟨(R u88 (R u82 Z997 82) 88),Z2364,Z4009,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u87 Z343 87),Z1412,Z3003,(R Z4160 u117 117)⟩,⟨Z630,(R u98 Z1739 98),Z3619,Z630⟩,⟨Z796,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3930,Z796⟩,⟨(R u18 Z1094 18),Z2511,Z4048,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u88 (R u87 Z1156 87) 88),(R u34 (R u18 Z2561 18) 34),Z4055⟩,⟨(R u88 Z385 88),Z1426,Z3071,Z4167⟩,⟨Z647,(R u107 Z1780 107),Z3641,Z647⟩,⟨Z807,Z2236,Z3936,Z807⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1228 88),Z2679,Z4077⟩,⟨Z488,(R u125 Z1480 125),(R u127 (R u125 Z3166 125) 127),Z488⟩,⟨Z669,(R u103 Z1882 103),Z3765,Z669⟩,⟨Z829,Z2265,Z3959,Z829⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2753,Z4102⟩,⟨(R u107 Z545 107),Z1539,Z3337,(R u107 Z545 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3873,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2332,Z3984,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z328,(R (R Z1389 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4145⟩,⟨Z610,(R u34 (R u1 Z1669 1) 34),Z3572,Z610⟩,⟨Z785,(R u98 Z2145 98),(R Z3913 u117 117),Z785⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2371,Z4034,(R u88 (R u82 Z1009 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u88 (R u87 Z1210 87) 88),(R u98 (R u82 Z2587 82) 98),Z4061⟩,⟨(R u65 Z437 65),Z1432,(R (R Z3096 u59 59) u64 64),(R u65 Z437 65)⟩,⟨Z652,(R u103 Z1791 103),Z3726,Z652⟩,⟨Z812,(R Z2247 u43 43),Z3940,Z812⟩⟩,⟨⟨Z172,Z1248,Z2690,Z4085⟩,⟨Z504,(R Z1494 u95 95),(R (R Z3199 u61 61) u64 64),Z504⟩,⟨Z702,(R u40 (R u34 Z1906 34) 40),Z3835,Z702⟩,⟨(R u18 (R u1 Z840 1) 18),Z2269,Z3965,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2804 u117 117),Z4131⟩,⟨(R u107 Z551 107),Z1551,Z3460,(R u107 Z551 107)⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 Z2031 40),Z3881,(R (R Z773 u95 95) u111 111)⟩,⟨(R u87 Z950 87),Z2343,Z3998,(R u87 Z950 87)⟩⟩,⟨⟨(R u87 Z332 87),Z1394,(R Z2962 u123 123),(R Z4153 u117 117)⟩,⟨Z615,(R u98 (R u65 Z1695 65) 98),Z3591,Z615⟩,⟨Z789,(R u98 Z2157 98),Z3919,Z789⟩,⟨Z1032,Z2379,Z4040,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 (R u87 Z1215 87) 88),(R (R Z2641 u119 119) u123 123),Z4065⟩,⟨(R u65 Z446 65),Z1439,(R (R Z3119 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z658,(R u98 Z1828 98),Z3741,Z658⟩,⟨Z816,(R u107 Z2254 107),Z3946,Z816⟩⟩,⟨⟨(R Z188 u66 66),Z1265,Z2699,Z4092⟩,⟨Z518,Z1503,(R u125 Z3212 125),Z518⟩,⟨Z718,(R u98 Z1937 98),Z3854,Z718⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2299 u47 47) u61 61),Z3971,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z275,Z1349,Z2859,(R Z4136 u117 117)⟩,⟨(R u107 Z557 107),(R (R (R Z1630 u24 24) u31 31) u64 64),Z3467,(R u107 Z557 107)⟩,⟨Z777,(R Z2088 u43 43),Z3899,Z777⟩,⟨(R u87 Z962 87),Z2358,Z4006,(R u87 Z962 87)⟩⟩,⟨⟨(R u87 Z340 87),Z1401,Z2991,Z4157⟩,⟨Z621,(R u98 Z1735 98),Z3615,Z621⟩,⟨Z793,(R u107 Z2205 107),Z3925,Z793⟩,⟨(R Z1074 u117 117),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4044,(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 Z1222 88),Z2647,Z4072⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),(R u127 (R u125 Z3153 125) 127),(R u65 Z452 65)⟩,⟨Z664,(R Z1850 u104 104),Z3760,Z664⟩,⟨Z822,(R u107 Z2258 107),Z3952,Z822⟩⟩,⟨⟨(R u1 Z207 1),Z1286,Z2706,Z4096⟩,⟨Z541,Z1510,Z3318,Z541⟩,⟨Z722,(R Z1955 u104 104),Z3861,Z722⟩,⟨(R u82 Z903 82),(R Z2324 u111 111),(R Z3976 u117 117),(R u82 Z903 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4141⟩,⟨Z593,(R (R Z1655 u95 95) u128 128),Z3498,Z593⟩,⟨Z781,(R u107 Z2103 107),Z3905,Z781⟩,⟨(R u82 Z998 82),Z2367,Z4010,(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z344 103),Z1413,Z3004,(R Z4161 u117 117)⟩,⟨Z632,(R u98 Z1740 98),Z3632,Z632⟩,⟨Z797,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3931,Z797⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z2537 u117 117),Z4049,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u88 (R u87 Z1158 87) 88),(R u98 (R u82 Z2577 82) 98),Z4056⟩,⟨(R Z401 u104 104),Z1427,(R (R Z3092 u59 59) u64 64),(R Z401 u104 104)⟩,⟨Z648,(R u107 Z1781 107),Z3670,Z648⟩,⟨Z808,Z2240,Z3937,Z808⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1234 88),Z2680,Z4078⟩,⟨Z491,(R u125 Z1483 125),(R u125 (R Z3175 u117 117) 125),Z491⟩,⟨Z694,(R u103 Z1893 103),Z3816,Z694⟩,⟨(R u18 (R u1 Z833 1) 18),Z2266,Z3960,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2776,Z4127⟩,⟨(R u107 Z547 107),Z1540,Z3339,(R u107 Z547 107)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3874,(R (R Z749 u31 31) u47 47)⟩,⟨Z917,Z2333,Z3986,Z917⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1390 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),Z4146⟩,⟨Z612,(R u98 (R u65 Z1689 65) 98),Z3574,Z612⟩,⟨Z786,(R u98 Z2148 98),Z3914,Z786⟩,⟨(R u82 Z1010 82),Z2374,Z4035,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 (R u87 Z1211 87) 88),Z2594,Z4062⟩,⟨(R u65 Z440 65),Z1433,Z3113,(R u65 Z440 65)⟩,⟨Z653,(R u40 (R u34 Z1810 34) 40),Z3733,Z653⟩,⟨Z813,(R u107 Z2250 107),Z3942,Z813⟩⟩,⟨⟨Z176,Z1259,Z2691,Z4086⟩,⟨(R Z509 u66 66),Z1500,(R (R Z3200 u61 61) u64 64),(R Z509 u66 66)⟩,⟨Z703,(R u34 Z1911 34),Z3837,Z703⟩,⟨(R u82 (R u65 Z859 65) 82),Z2275,Z3966,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R u63 (R u55 Z2808 55) 63),Z4132⟩,⟨(R u107 Z554 107),Z1606,Z3462,(R u107 Z554 107)⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R Z2034 u39 39) 40),Z3895,(R (R Z774 u95 95) u111 111)⟩,⟨Z952,Z2345,Z4000,Z952⟩⟩,⟨⟨(R u87 Z334 87),Z1395,Z2965,Z4154⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z3595,Z616⟩,⟨Z790,(R u98 Z2158 98),Z3921,Z790⟩,⟨(R Z1046 u23 23),Z2435,Z4041,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u88 (R u87 Z1216 87) 88),(R (R Z2642 u119 119) u123 123),Z4066⟩,⟨(R u65 Z447 65),Z1441,(R (R Z3120 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z659,(R u98 Z1829 98),Z3756,Z659⟩,⟨Z818,(R u107 Z2255 107),Z3947,Z818⟩⟩,⟨⟨(R Z190 u66 66),Z1273,(R u55 Z2701 55),(R Z4093 u117 117)⟩,⟨Z524,Z1504,Z3220,Z524⟩,⟨Z719,(R u98 Z1938 98),Z3858,Z719⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2300 u47 47) u61 61),Z3972,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),(R u55 (R u40 Z2862 40) 55),Z4137⟩,⟨(R u107 Z558 107),(R (R (R Z1631 u24 24) u31 31) u64 64),Z3488,(R u107 Z558 107)⟩,⟨Z778,(R u107 Z2093 107),Z3901,Z778⟩,⟨Z963,Z2359,(R Z4007 u117 117),Z963⟩⟩,⟨⟨(R u103 Z341 103),Z1403,Z2992,(R Z4158 u117 117)⟩,⟨Z622,(R u98 Z1736 98),Z3616,Z622⟩,⟨Z794,(R u107 Z2211 107),Z3926,Z794⟩,⟨(R u18 Z1082 18),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4045 u117 117),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 Z1223 88),Z2655,Z4073⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),(R u127 (R u125 Z3154 125) 127),Z455⟩,⟨Z666,Z1852,Z3762,Z666⟩,⟨Z824,(R u107 Z2259 107),Z3955,Z824⟩⟩,⟨⟨(R u1 Z213 1),Z1288,Z2710,Z4099⟩,⟨(R u107 Z542 107),Z1516,Z3327,(R u107 Z542 107)⟩,⟨Z723,(R u103 Z1997 103),Z3864,Z723⟩,⟨(R u82 Z906 82),Z2329,Z3977,(R u82 Z906 82)⟩⟩,⟨⟨Z300,Z1370,Z2912,Z4142⟩,⟨Z594,Z1659,Z3521,Z594⟩,⟨Z782,(R u107 Z2106 107),Z3909,Z782⟩,⟨(R u82 Z1000 82),Z2368,Z4013,(R u82 Z1000 82)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1421,Z3007,Z4162⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),Z3633,Z634⟩,⟨Z804,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3933,Z804⟩,⟨(R u88 (R u82 Z1113 82) 88),(R Z2539 u117 117),Z4050,(R u88 (R u82 Z1113 82) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 (R u87 Z1161 87) 88),(R u98 (R u82 Z2583 82) 98),Z4059⟩,⟨Z406,Z1429,(R (R Z3093 u59 59) u64 64),Z406⟩,⟨Z650,(R u107 (R u103 Z1789 103) 107),Z3691,Z650⟩,⟨Z809,Z2241,Z3938,Z809⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2681,Z4083⟩,⟨Z497,(R u125 Z1491 125),Z3177,Z497⟩,⟨Z695,(R Z1903 u117 117),Z3817,Z695⟩,⟨(R u18 (R u1 Z836 1) 18),Z2267,Z3962,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2793,(R Z4128 u117 117)⟩,⟨(R u107 Z548 107),Z1542,Z3452,(R u107 Z548 107)⟩,⟨Z761,(R u40 Z2026 40),Z3875,Z761⟩,⟨(R Z940 u23 23),Z2339,Z3988,(R Z940 u23 23)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1392 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),Z4149⟩,⟨Z613,(R u98 (R u65 Z1692 65) 98),Z3575,Z613⟩,⟨Z787,(R u98 Z2152 98),Z3916,Z787⟩,⟨(R u82 Z1011 82),Z2375,Z4036,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u88 (R u87 Z1212 87) 88),(R u55 Z2595 55),Z4063⟩,⟨(R u65 Z441 65),Z1436,Z3117,(R u65 Z441 65)⟩,⟨Z656,(R u34 Z1813 34),Z3735,Z656⟩,⟨Z814,(R u107 Z2252 107),Z3944,Z814⟩⟩,⟨⟨Z184,Z1262,Z2696,Z4090⟩,⟨(R Z510 u66 66),Z1501,(R (R Z3201 u61 61) u64 64),(R Z510 u66 66)⟩,⟨Z706,(R u40 (R u34 Z1917 34) 40),Z3841,Z706⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,Z3967,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R u63 (R u55 Z2811 55) 63),Z4134⟩,⟨Z555,(R (R (R Z1628 u24 24) u31 31) u64 64),Z3463,Z555⟩,⟨(R (R Z775 u95 95) u111 111),Z2064,Z3896,(R (R Z775 u95 95) u111 111)⟩,⟨(R u87 Z960 87),Z2356,Z4004,(R u87 Z960 87)⟩⟩,⟨⟨(R u103 Z335 103),Z1399,Z2966,Z4155⟩,⟨Z617,(R u98 Z1730 98),Z3613,Z617⟩,⟨Z791,(R u107 Z2198 107),Z3923,Z791⟩,⟨(R u87 Z1051 87),(R (R Z2458 u47 47) u64 64),Z4042,(R u87 Z1051 87)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u88 (R u87 Z1217 87) 88),(R (R Z2645 u119 119) u123 123),Z4069⟩,⟨(R u65 Z449 65),Z1442,(R (R Z3122 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z660,(R u98 Z1839 98),Z3758,Z660⟩,⟨Z819,(R u107 Z2256 107),Z3948,Z819⟩⟩,⟨⟨(R Z191 u66 66),Z1274,(R u55 Z2703 55),(R Z4094 u117 117)⟩,⟨Z529,Z1506,(R Z3229 u128 128),Z529⟩,⟨Z720,(R u98 Z1948 98),Z3859,Z720⟩,⟨(R u82 Z901 82),(R (R Z2302 u47 47) u61 61),Z3974,(R u82 Z901 82)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),(R u55 (R u40 Z2865 40) 55),Z4139⟩,⟨Z559,(R u88 Z1643 88),Z3491,Z559⟩,⟨Z779,(R u107 Z2094 107),Z3902,Z779⟩,⟨Z967,Z2362,(R Z4008 u117 117),Z967⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1404,Z2995,(R Z4159 u117 117)⟩,⟨Z628,(R u98 Z1737 98),Z3618,Z628⟩,⟨Z795,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3927,Z795⟩,⟨(R u18 Z1083 18),(R (R Z2487 u104 104) u128 128),Z4046,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 Z1225 88),Z2656,(R Z4074 u117 117)⟩,⟨Z459,(R (R Z1471 u31 31) u61 61),(R u127 (R u125 Z3162 125) 127),Z459⟩,⟨Z667,(R Z1875 u39 39),Z3763,Z667⟩,⟨Z827,Z2261,(R Z3956 u117 117),Z827⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R u55 Z2713 55),Z4100⟩,⟨Z543,Z1532,Z3328,Z543⟩,⟨Z724,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3866,Z724⟩,⟨(R u82 Z907 82),Z2330,Z3979,(R u82 Z907 82)⟩⟩,⟨⟨Z302,Z1375,Z2922,(R Z4143 u117 117)⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),Z3525,Z607⟩,⟨Z783,Z2115,Z3911,Z783⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2369,Z4014,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z1423,Z3016,Z4163⟩,⟨Z645,(R u107 (R u103 Z1777 103) 107),Z3635,Z645⟩,⟨Z805,Z2223,Z3934,Z805⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u34 (R u18 Z2551 18) 34),Z4051,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
