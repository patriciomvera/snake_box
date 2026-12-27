import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (lf 10994736873683535806474) (lf 129206509461643) (lf 129758144315562)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (lf 92487031301390908245950482) (lf 132506252353681) (lf 1117027414004367540)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 33539064487979) (lf 66526963769417) (lf 3227941)) (node (node (lf 15100797081) (lf 16107044965) (lf 15100797081) (lf 15100797081)) (lf 1679561) (lf 1585337444088873040) (lf 3359067))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1941709) (lf 16175177901)) (node (node (lf 14026940559) (lf 12885426211) (lf 14026940559) (lf 14026940559)) (lf 4094074901) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 17044376608787) (lf 119859653066816) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 136904298930377) (lf 3473719)) (node (lf 352291) (lf 127007486189767) (lf 57731273482311) (lf 3408231))) (node (node (node (lf 1812062219) (lf 119856968712216) (lf 1812062219) (lf 1812062219)) (lf 11745452175) (lf 936862535504150670) (lf 132506789224625)) (node (node (lf 12013756563) (lf 16107044899) (lf 12013756563) (lf 12013756563)) (lf 1396146674501730326) (lf 16443416787) (lf 3195139)) (node (node (lf 120407194837147) (lf 16643981379) (lf 120407194837147) (lf 120407194837147)) (lf 12684992669) (lf 15101288661) (lf 3547567)) (node (lf 1368103) (lf 7047094345) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030833297) (lf 62128917192721) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 15704899690) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542169) (lf 119311441649815) (lf 3211543)) (node (node (lf 1548445) (lf 136353804124246) (lf 1548445) (lf 1548445)) (lf 1441222253865304120) (lf 1008926177527169180) (lf 3457359)) (node (lf 3825606697) (lf 58829174317131) (lf 1080992019110232232) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 1053962173263995018) (lf 62129722712141)) (node (node (lf 113811198697611) (lf 10604027934) (lf 113811198697611) (lf 113811198697611)) (lf 133602810945683) (lf 50033618231379) (lf 70926621024345)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11584825526706189451290) (lf 123709622509781) (lf 3162407)) (node (node (lf 15100780697) (lf 131956831289446) (lf 15100780697) (lf 15100780697)) (lf 1630279) (lf 63229100089443) (lf 3490139))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 44535523139599) (lf 62129722695761)) (node (node (lf 5570207763) (lf 13825064995) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 120410953375891) (lf 1941693)) (node (node (lf 50029725442067) (lf 128655746220096) (lf 50029725442067) (lf 50029725442067)) (lf 33539064504349) (lf 9150593986187843240136) (lf 3359035)) (node (lf 1400995) (lf 127007083520135) (lf 1612345298024710182) (lf 3211625))) (node (node (node (lf 5033385995) (lf 128653061865496) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 1712209) (lf 132506722107568)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (lf 12416639143) (lf 2007253) (lf 3293443)) (node (node (lf 120407194820747) (lf 13825253454) (lf 120407194820747) (lf 120407194820747)) (lf 1581231) (lf 1794261) (lf 3260741)) (node (lf 10847144904496058220550) (lf 14564270279) (lf 108807751488355205353373736) (lf 3457393))) (node (node (node (lf 17043571204103) (lf 126454307012636) (lf 17043571204103) (lf 17043571204103)) (lf 7084346957107568115856) (lf 132505178595533) (lf 2007157)) (node (node (lf 47830836371475) (lf 102266795671606) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023577) (lf 118761685926038) (lf 3375389)) (node (node (lf 1288081172555055126) (lf 128657491050586) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 12953526449) (lf 6510338079) (lf 3244369)) (node (lf 11879653543) (lf 58829174300683) (lf 59930565173323) (lf 3375481)))) (node (node (node (node (lf 89070240874630) (lf 102264245534736) (lf 89070240874630) (lf 89070240874630)) (lf 8633859947400709554314) (lf 5167996941) (lf 13429720636300764741676)) (node (node (lf 113811198828687) (lf 133051511095326) (lf 113811198828687) (lf 113811198828687)) (lf 6863008549520194945170) (lf 50033618214931) (lf 13872528070710125068344)) (node (node (lf 31337759285257) (lf 126456320278586) (lf 31337759285257) (lf 31337759285257)) (lf 1414162721943142426) (lf 136904298930391) (lf 3244331)) (node (node (lf 15101075609) (lf 133056611369066) (lf 15101075609) (lf 15101075609)) (lf 56630687948871) (lf 128658297348258) (lf 3440993))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 12322848423588720623630) (lf 62129454063665)) (node (node (lf 3422773267) (lf 14630469667) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 32437673615379) (lf 13825065027) (lf 32437673615379) (lf 32437673615379)) (lf 11658630518499183001628) (lf 50033349713947) (lf 3178813)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 127558852821190) (lf 3342697))) (node (node (node (lf 11476787339) (lf 86871887822876) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 62127843434569) (lf 64329148424243)) (node (node (lf 10182981059645284720658) (lf 12886327360) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12282290327) (lf 48934106587159) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 133054732320846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1532063) (lf 1794205) (lf 3342663)) (node (lf 127005338427527) (lf 15638077641) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 9961593089371192508422) (lf 136349911810076) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 114912858284177) (lf 13724918087123332661300)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297241) (lf 1777753) (lf 3359007)) (node (node (lf 1302683) (lf 15033213024) (lf 1302683) (lf 1302683)) (lf 12953559217) (lf 6376054863) (lf 3359063)) (node (lf 15637815465) (lf 120410416455883) (lf 1630362445917470762) (lf 3187075)))) (node (node (node (node (lf 2617368583) (lf 117657408552976) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 1679563) (lf 132507057873069)) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (lf 12550824107) (lf 136903762043033) (lf 3277107)) (node (node (lf 1008911880251736208) (lf 136355683172466) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 98530627489893313900199942) (lf 860261) (lf 3539297))) (node (node (node (lf 756688309946753158) (lf 105563317338136) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879702695) (lf 114912858300559) (lf 13577380161131920359472)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 7852466261) (lf 8657969217)) (node (node (lf 50031738740763) (lf 15435874371) (lf 50031738740763) (lf 50031738740763)) (lf 12685107357) (lf 12765570287405265141786) (lf 3408193)) (node (lf 1417385) (lf 1646665) (lf 127008761233574) (lf 3506539))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 106114751783057) (lf 62128917192781) (lf 1666395641519685682)) (node (node (lf 17044108140563) (lf 14631157850) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558553) (lf 12617996333166656897046) (lf 3211535)) (node (node (lf 1286173) (lf 14362124374) (lf 1286173) (lf 1286173)) (lf 864793395251757214) (lf 15101173917) (lf 3342667)) (node (lf 1384489) (lf 15638012041) (lf 136905372803241) (lf 3506547))) (node (node (node (lf 87420906365063) (lf 100066161770526) (lf 87420906365063) (lf 87420906365063)) (lf 32439284424723) (lf 132506252353741) (lf 16443662549)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184537) (lf 53332287348761) (lf 3490079)) (node (node (lf 10671546511) (lf 133055940280416) (lf 10671546511) (lf 10671546511)) (lf 811075) (lf 12987084341976450662480) (lf 3490135)) (node (lf 1400875) (lf 120410282221707) (lf 130307900137643) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539327) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 129207314768011) (lf 1062978719843958954)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 92487031319405306755432466) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487963) (lf 53332287234073) (lf 3260709)) (node (node (lf 15100797073) (lf 16241279077) (lf 15100797073) (lf 15100797073)) (lf 1745097) (lf 1843417) (lf 3391835))) (node (node (node (lf 9597689991) (lf 128652524994576) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 1679501) (lf 1080994218401956012)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 133605361361107) (lf 2007277)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 123709622395033) (lf 3506487)) (node (lf 417827) (lf 113812943986823) (lf 1612345848116297798) (lf 3424615))) (node (node (node (lf 2885804043) (lf 123155503644696) (lf 2885804043) (lf 2885804043)) (lf 11745419407) (lf 114363102478478) (lf 132506990739664)) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (lf 1396146124410372118) (lf 14295916693) (lf 3227907)) (node (node (lf 120407060603027) (lf 117661569302606) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 15101288653) (lf 3178821)) (node (lf 56628540153895) (lf 7047159881) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 918828892453732493) (lf 119857237147676) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 134156727894194)) (node (node (lf 47830836387863) (lf 16107552880) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023605) (lf 118211661586583) (lf 3490073)) (node (node (lf 1302559) (lf 123159932829786) (lf 1302559) (lf 1302559)) (lf 1441222253865304112) (lf 6510338139) (lf 3490127)) (node (lf 3288670217) (lf 58829979623499) (lf 1117020816129196200) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 9663963152) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 1679437) (lf 62129722712109)) (node (node (lf 96217938911367) (lf 126454441230366) (lf 96217938911367) (lf 96217938911367)) (lf 133603213631667) (lf 63227757764691) (lf 66527500640313)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 136903762043093) (lf 3211559)) (node (node (lf 15100780689) (lf 133056342933606) (lf 15100780689) (lf 15100780689)) (lf 47834058006599) (lf 106993846205060452603936802) (lf 3539291))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 44535523106831) (lf 62129722695729)) (node (node (lf 1812127763) (lf 13825761358) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 133605092909203) (lf 16376496316)) (node (node (lf 32437539397643) (lf 131954281152576) (lf 32437539397643) (lf 32437539397643)) (lf 35738221977629) (lf 8265118743802991411352) (lf 3391803)) (node (lf 1466531) (lf 127008023109831) (lf 128108608643271) (lf 3228009))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 53331750412365) (lf 1085497268139327664)) (node (node (lf 15944596496403) (lf 16644333688) (lf 15944596496403) (lf 15944596496403)) (lf 12416639127) (lf 16443416725) (lf 3326211)) (node (node (lf 120409073901723) (lf 126457662455886) (lf 120409073901723) (lf 120409073901723)) (lf 1581215) (lf 14698586269) (lf 3293509)) (node (lf 127005338443943) (lf 15638012103) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 43432789811215) (lf 128653330300956) (lf 43432789811215) (lf 43432789811215)) (lf 8855301943827497320592) (lf 114912858316945) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 105565330604086) (lf 30238650327047) (lf 30238650327047)) (lf 94298575369917379513745432) (lf 972895731106496662) (lf 3391773)) (node (node (lf 1288081172555055118) (lf 131956025983066) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 1581241) (lf 6376087639) (lf 3162451)) (node (lf 12416524455) (lf 58829979607051) (lf 59930565173291) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 7315529805) (lf 13429734148748914294828)) (node (node (lf 6420178585566483398790) (lf 136350046027806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1482805) (lf 63227757748243) (lf 13872528070709319761976)) (node (node (lf 48932092846101) (lf 128655343566906) (lf 48932092846101) (lf 48932092846101)) (lf 12685107379) (lf 123709622509721) (lf 3309867)) (node (node (lf 15101075601) (lf 136355146301546) (lf 15101075601) (lf 15101075601)) (lf 47834057990151) (lf 133056343859362) (lf 3473761))) (node (node (node (lf 13356032135) (lf 11678187544) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 12322848423588720590862) (lf 13577380161132188991568)) (node (node (lf 5570256915) (lf 14631067738) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 1744981) (lf 8658034785)) (node (node (lf 50029859659795) (lf 14362001475) (lf 50029859659795) (lf 50029859659795)) (lf 12953559227) (lf 1558297154224275530) (lf 3277117)) (node (lf 1384611) (lf 963883583378350214) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 13624270987) (lf 10469269532) (lf 13624270987) (lf 13624270987)) (lf 11216124826914660876304) (lf 62128917192783) (lf 63228563054643)) (node (node (lf 99516339658901) (lf 1425475) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 48934106488855) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 136353267253326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1499311) (lf 1843413) (lf 3375433)) (node (lf 6715398561535624495238) (lf 14027399305) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 87420906365067) (lf 10603487262) (lf 87420906365067) (lf 87420906365067)) (lf 32439284441139) (lf 132506252353743) (lf 16712114419)) (node (node (lf 84023517546404981246148614) (lf 119858981978166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136902151184565) (lf 53332287348821) (lf 3408159)) (node (node (lf 1302679) (lf 126458870415456) (lf 1302679) (lf 1302679)) (lf 581699) (lf 6376054815) (lf 3408215)) (node (lf 12416524425) (lf 129206509478091) (lf 1630362445917274154) (lf 3219847)))) (node (node (node (node (lf 4764852231) (lf 119856431841296) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 15906480331) (lf 15906726093)) (node (node (lf 44533509398543) (lf 12215148598) (lf 44533509398543) (lf 44533509398543)) (lf 4094107701) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 12416393353) (lf 12885450816) (lf 12416393353) (lf 12416393353)) (lf 12550758555) (lf 136904298930389) (lf 3359031)) (node (lf 1008911880251703440) (lf 98531217785703672605851654) (lf 893029) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 10201096216) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 114912858267791) (lf 132507057856721)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 5973385237) (lf 8657838145)) (node (node (lf 50031738707987) (lf 15704342595) (lf 50031738707987) (lf 50031738707987)) (lf 12953559221) (lf 14698569931) (lf 3440961)) (node (lf 1482921) (lf 5973286983) (lf 1908841) (lf 3178861))) (node (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607919) (lf 53331750395921) (lf 1666395090623021106)) (node (node (lf 30238247673875) (lf 15033811040) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 12617996333166656798742) (lf 3244303)) (node (node (lf 10478020865789331144716) (lf 128657222615126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1581121) (lf 1843357) (lf 3359055)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 132506789159081) (lf 3539315))) (node (node (node (lf 96216999387271) (lf 102265185058846) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 132505178579089) (lf 16443662517)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 66526426882073) (lf 3522847)) (node (node (lf 10671595673) (lf 136354475212896) (lf 10671595673) (lf 10671595673)) (lf 598083) (lf 1585337444088922200) (lf 3539287)) (node (lf 58827831877675) (lf 129206375243915) (lf 129207851638955) (lf 3408255))))) (node (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 1053962173398221003) (lf 129207784521898)) (node (node (lf 96217938911371) (lf 119857371365406) (lf 96217938911371) (lf 96217938911371)) (lf 133602945179827) (lf 8855446076609772716176) (lf 66528306077785)) (node (node (lf 118209782145159) (lf 12482797626) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 66526963769369) (lf 3309861)) (node (node (lf 15101075615) (lf 16643981413) (lf 15101075615) (lf 15101075615)) (lf 1745101) (lf 1843409) (lf 3440987))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 15906480269) (lf 1974385)) (node (node (lf 1204243) (lf 548899) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 133604958691475) (lf 16443613373)) (node (node (lf 50029859676187) (lf 12885729344) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026797) (lf 136904298930329) (lf 3522871)) (node (lf 811043) (lf 127008023060679) (lf 1612345848116297766) (lf 3457383))) (node (node (node (lf 5033287691) (lf 10201374744) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 114363102445710) (lf 132506990739632)) (node (node (lf 14161436819) (lf 16241279011) (lf 14161436819) (lf 14161436819)) (lf 12416639155) (lf 1777877) (lf 3260675)) (node (node (lf 120407060603019) (lf 119860592590926) (lf 120407060603019) (lf 120407060603019)) (lf 1581243) (lf 1843419) (lf 3195205)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 108807456308923179341512744) (lf 3375473))) (node (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 101553901350691461164236816) (lf 134156727763122)) (node (node (lf 47832447000599) (lf 16241770610) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 118761685926086) (lf 3522841)) (node (node (lf 17044242358287) (lf 14630559834) (lf 17044242358287) (lf 17044242358287)) (lf 1441222253865271344) (lf 6510338135) (lf 3539279)) (node (lf 7046832169) (lf 58829979639883) (lf 1117024664621220008) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 11678122000) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 5436448843) (lf 59930564993069)) (node (node (lf 113810124955783) (lf 128653464518686) (lf 113810124955783) (lf 113810124955783)) (lf 133602945163411) (lf 63228026200147) (lf 13872528070710125199448)) (node (node (lf 31337759301653) (lf 123157785346106) (lf 31337759301653) (lf 31337759301653)) (lf 1414163272303001626) (lf 119311441764505) (lf 3309863)) (node (node (lf 15101075613) (lf 136354877866086) (lf 15101075613) (lf 15101075613)) (lf 56630151028807) (lf 106994141370980030466244642) (lf 3318163))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 43435743043599) (lf 62129722499121)) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 133605361344659) (lf 1056863)) (node (node (lf 50029725442059) (lf 133053792796736) (lf 50029725442059) (lf 50029725442059)) (lf 35738221912093) (lf 9150593986187708924056) (lf 3506491)) (node (lf 1859747) (lf 118211393151111) (lf 128108608643239) (lf 3260777))) (node (node (node (lf 13624254603) (lf 133051108442136) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 62127843434573) (lf 1990771)) (node (node (lf 29139004497941) (lf 12215238710) (lf 29139004497941) (lf 29139004497941)) (lf 12282388647) (lf 1761367) (lf 3350935)) (node (node (lf 120409073868947) (lf 128656685744206) (lf 120409073868947) (lf 120409073868947)) (lf 1532087) (lf 1794253) (lf 3342661)) (node (lf 127005875314855) (lf 13490512009) (lf 132506789404873) (lf 3506545))) (node (node (node (lf 43432789794827) (lf 131951865233436) (lf 43432789794827) (lf 43432789794827)) (lf 8855301943827497287824) (lf 123709085573321) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 12214362166) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297269) (lf 118761685827734) (lf 3490077)) (node (node (lf 1288081172555022350) (lf 133055537627226) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1581233) (lf 6376087631) (lf 3277139)) (node (lf 15637749927) (lf 99740291179273090748661770) (lf 59930564976683) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 5436448781) (lf 16175177963)) (node (node (lf 7600770206283894702214) (lf 1425443) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3825639475) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 10330573028832560988180) (lf 131953878499386) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12685107371) (lf 136903762043081) (lf 3211569)) (node (node (lf 864778000343957648) (lf 133057014022256) (lf 864778000343957648) (lf 864778000343957648)) (lf 56630151012359) (lf 133056612294818) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 100065759117336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702699) (lf 12322848423038629232654) (lf 13577380161132188991536)) (node (node (lf 5570453523) (lf 15033172003) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 5973385299) (lf 8658034753)) (node (node (lf 32437673615371) (lf 14630469699) (lf 32437673615371) (lf 32437673615371)) (lf 12685107381) (lf 1558297154224275482) (lf 3350935)) (node (lf 1417379) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3441003))) (node (node (node (lf 11476885643) (lf 11678220316) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 53331750412305) (lf 1666395641519816786)) (node (node (lf 954862087519248530) (lf 13825851470) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 47834326425623) (lf 3547567)) (node (node (lf 8043618172539944263826) (lf 119861129461846) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1499295) (lf 15101239453) (lf 3162443)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 128108608430249) (lf 3424627))) (node (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (lf 63225610018867) (lf 123709085573265) (lf 136905641320661)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 53332287348809) (lf 3440927)) (node (node (lf 1302671) (lf 128657893703776) (lf 1302671) (lf 1302671)) (lf 614467) (lf 6375989279) (lf 3424599)) (node (lf 15637881001) (lf 113813212455051) (lf 1630361895557480490) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 1712333) (lf 15906726061)) (node (node (lf 9731956873) (lf 12482723875) (lf 9731956873) (lf 9731956873)) (lf 3825639445) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 7969822186296669536392) (lf 113262583201856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 123709622493337) (lf 3408183)) (node (lf 1008911880117485712) (lf 98531217821732469624815622) (lf 958565) (lf 3309923))) (node (node (node (lf 1138699) (lf 113259898847256) (lf 1138699) (lf 1138699)) (lf 11879702671) (lf 113813078204559) (lf 132507057856689)) (node (node (lf 12013723795) (lf 15704342563) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828646) (lf 14564368595) (lf 3162371)) (node (node (lf 50031738707979) (lf 16107044931) (lf 50031738707979) (lf 50031738707979)) (lf 12953559213) (lf 14698504347) (lf 3506497)) (node (lf 1482925) (lf 7047028807) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 15944059559947) (lf 10469531676) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849681) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 47830433718291) (lf 1425509) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 12617996332616565440534) (lf 3326223)) (node (node (lf 1279055281468424212) (lf 131955757547606) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 35738222010417) (lf 1745053) (lf 3408207)) (node (lf 3825541159) (lf 1663051) (lf 136904835670185) (lf 3178869))) (node (node (node (lf 113809185431687) (lf 105563719991326) (lf 113809185431687) (lf 113809185431687)) (lf 63225610002451) (lf 132506252353737) (lf 16712114389)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 7084382990303170461848) (lf 66526963769429) (lf 3178789)) (node (node (lf 15100797085) (lf 15435874405) (lf 15100797085) (lf 15100797085)) (lf 630857) (lf 1585337444088922192) (lf 3211609)) (node (lf 58827831861259) (lf 129207314800843) (lf 129758144512202) (lf 3441023))))) (node (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 981897982156300426) (lf 1941613)) (node (node (lf 113810124955787) (lf 123155906297886) (lf 113810124955787) (lf 113810124955787)) (lf 133603213615283) (lf 1728595) (lf 66528305946681)) (node (node (lf 6715326495144419672198) (lf 113262180548666) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 32439015923739) (lf 103972048106303450790821912) (lf 3326245)) (node (node (lf 10537345169) (lf 128658296356966) (lf 10537345169) (lf 10537345169)) (lf 14228750536) (lf 1859683) (lf 3473755))) (node (node (node (lf 13355786375) (lf 133050571571216) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 1695823) (lf 70926084186217)) (node (node (lf 1812111379) (lf 1335363) (lf 1812111379) (lf 1812111379)) (lf 12685058227) (lf 133605361377491) (lf 2007229)) (node (node (lf 32437539397651) (lf 126456722931776) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026781) (lf 136903761928345) (lf 3211577)) (node (lf 1368227) (lf 118210990497927) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 2885902347) (lf 126454038577176) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 113813011087502) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 16241680498) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957911) (lf 16443449557) (lf 3285391)) (node (node (lf 120407194820755) (lf 123159127523406) (lf 120407194820755) (lf 120407194820755)) (lf 1581239) (lf 15101288605) (lf 3227973)) (node (lf 10846928731713944436742) (lf 14027399367) (lf 108807751456828358694338600) (lf 3441009))) (node (node (node (lf 17043571204107) (lf 10469810204) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607889) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 30238650327059) (lf 16644423800) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023593) (lf 972895731106496662) (lf 3293467)) (node (node (lf 10551960965571011592206) (lf 126458467762266) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12953559217) (lf 6510338127) (lf 3211601)) (node (lf 7046897705) (lf 50033081278475) (lf 1925227) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 8633913991695816810658) (lf 7315497035) (lf 62129722466349)) (node (node (lf 113811198697607) (lf 131951999451166) (lf 113811198697607) (lf 113811198697607)) (lf 133603213598867) (lf 63228026216531) (lf 13872528070710125199416)) (node (node (lf 48932092846103) (lf 12483076154) (lf 48932092846103) (lf 48932092846103)) (lf 1414163272302936090) (lf 123709622509769) (lf 3162411)) (node (node (lf 15100747921) (lf 131957099724906) (lf 15100747921) (lf 15100747921)) (lf 56630687899719) (lf 133606435250403) (lf 3375457))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 12322848423588720623686) (lf 70926084153425)) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 981902380739747986) (lf 25636634718)) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (lf 11658617006051033448476) (lf 1794139) (lf 3522875)) (node (lf 368681) (lf 127007486173319) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 53331750412361) (lf 64329148555315)) (node (node (lf 46731190542357) (lf 12483674170) (lf 46731190542357) (lf 46731190542357)) (lf 12282388631) (lf 48934106587207) (lf 3449251)) (node (node (lf 120409073868939) (lf 131955220676686) (lf 120409073868939) (lf 120409073868939)) (lf 1532079) (lf 14698520733) (lf 3162439)) (node (lf 127005875364007) (lf 14564335817) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 43432789794823) (lf 133051376877596) (lf 43432789794823) (lf 43432789794823)) (lf 8855301943827363070096) (lf 132505178595529) (lf 13724904574675183108148)) (node (node (lf 47832447049751) (lf 113261912113206) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 118211594469526) (lf 3522845)) (node (node (lf 10551960965571011592206) (lf 136354072559706) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12953559225) (lf 6376087583) (lf 3342675)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 3539321)))) (node (node (node (node (lf 1543626759) (lf 113259361976336) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 14027432139) (lf 132507057873101)) (node (node (lf 7600842263877932630150) (lf 1425571) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094074931) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 10330573028832560988168) (lf 133053390143546) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 103916399648939) (lf 119311441666201) (lf 3162419)) (node (node (lf 1008911880251736216) (lf 136355548954736) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 56630687883271) (lf 827491) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510351) (lf 114912858300615) (lf 13577380161132188794928)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (lf 31339772698647) (lf 7852433491) (lf 8657969249)) (node (node (lf 50029859659787) (lf 15033172035) (lf 50029859659787) (lf 50029859659787)) (lf 12685107373) (lf 1558297154224209946) (lf 3375425)) (node (lf 1482915) (lf 1035945575462789254) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 62127843434513) (lf 1666395641519816754)) (node (node (lf 1237015) (lf 14362722390) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 12617996333166656897094) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 123159664394326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1433759) (lf 1843405) (lf 3195211)) (node (lf 8486322024707295297670) (lf 14564270217) (lf 136905372803273) (lf 3473779))) (node (node (node (lf 113809185431691) (lf 11678236702) (lf 113809185431691) (lf 113809185431691)) (lf 63225878454323) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184553) (lf 66526963769431) (lf 3473695)) (node (node (lf 10671579279) (lf 131956428636256) (lf 10671579279) (lf 10671579279)) (lf 680003) (lf 1843297) (lf 3473751)) (node (lf 15637749897) (lf 129207314784459) (lf 130307900334283) (lf 3359103)))) (node (node (node (node (lf 4764917767) (lf 9664503824) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 15906513101) (lf 16175177933)) (node (node (lf 11879456911) (lf 12483584058) (lf 11879456911) (lf 11879456911)) (lf 7852204085) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 136903762026649) (lf 3424567)) (node (lf 319523) (lf 118211393167559) (lf 1892455) (lf 3359079))) (node (node (node (lf 1006739467) (lf 117657945423896) (lf 1006739467) (lf 1006739467)) (lf 11745452199) (lf 114363102478534) (lf 132507057660081)) (node (node (lf 14161207443) (lf 15704809578) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828630) (lf 1745107) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 16241279043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685058205) (lf 120410617757850) (lf 3522881)) (node (lf 98967590600866) (lf 5973352521) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 113260167282716) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 53331750363153) (lf 134706483716275)) (node (node (lf 17044108140551) (lf 15436464230) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136281) (lf 119311441748119) (lf 3277077)) (node (node (lf 1279055281468424204) (lf 133055269191766) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 1441187618913452080) (lf 1679517) (lf 3440975)) (node (lf 7046766631) (lf 50033081294923) (lf 1117024664621465768) (lf 3228021))) (node (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 63225878437907) (lf 132505178546321) (lf 16712114357)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 53332287332377) (lf 3195173)) (node (node (lf 10671562897) (lf 15704342629) (lf 10671562897) (lf 10671562897)) (lf 11953940565911115726914) (lf 12987084341976450662480) (lf 3293529)) (node (lf 10994520700901422022666) (lf 120410416439435) (lf 129758144512170) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18424cdc4a709c9 0x944468499d8b36 0x10ba4d0c80d133f 0x168a4d1c4530ace) (w 0x16924d2c37306f2 0xe1a4d3c19f034a 0xf1c22149a9879e 0x1fe43cf49ab888e)) (q (w 0x26be3fc86f0935b 0x26ce0b489b18e6e 0x26d64b985bd12f5 0x265c4bb85051095) (w 0x26e609c8168936f 0x25bc44989190ac6 0x26f602880929377 0x20c4dfc46b0885))) (q (q (w 0x270e36a873e9383 0x1b4c39e49c586ca 0x1faa4e3c6f906ca 0x272e39d89c98fda) (w 0x27363f587ed0f8d 0x16c24e7c1391219 0x145c1c349d18b1e 0x1fac3f6879093a7)) (q (w 0x15fa4ebc57f13ab 0x16f434649d98ad2 0x259c09c891093b7 0x277e4d7878e93bb) (w 0x200435749e182da 0x1be44f2c6d313c7 0x1aba4f4c16d13cf 0x1fa44f5c6d70fee)))) (q (q (q (w 0x27be3fc87e893db 0x27624f8c2e90d21 0x1fe43fb49f393be 0x15fc4fac6af0f1e) (w 0x27e64d687e893ef 0x27ee2de89db0b46 0x20224fec7f90e51 0x1c124ffc88f08c2)) (q (w 0xdfc0d8874b0f1a 0x280e4f686909403 0x16a4502c6d10f49 0x27ce4f98168940f) (w 0x1c6a504c9ed13b5 0x7b42f249ef93de 0x283601484449417 0x1114507c4171351))) (q (q (w 0xe1c1fa80109423 0x1f121fac39f075a 0x11c41c34a138ff2 0x1e3c2bf4a1588d6) (w 0x1b5437d4a178dae 0x200c09c816b0df7 0x1f9c3de4a198d5e 0x286e0d886110e02)) (q (w 0x218a50ec32710d9 0x15fa50fc361064e 0x3e42764a2188c2 0x289609c816a9447) (w 0x2212508ca11088d 0x221a513c5630ad2 0x289e51389630ade 0x243448c84f713ed))))) (q (q (q (q (w 0x1a2c31c4a299212 0x1f141b2857f0d17 0x42515c7370f1e 0x1112516c1ab051e) (w 0x1fc438b4a2f88ea 0xa060d882810dfa 0x13b238bc2db0579 0x1e7a518c3c7079e)) (q (w 0xe1a519c6331426 0x28d61e383b508d2 0xa4251bc0e102d9 0x8a43554a39854a) (w 0x27f439b4a3b844e 0x28fe2a28922947b 0x18543214a419242 0x291625e8a0e9487))) (q (q (w 0x1992523c5190d3d 0x18542fe4a498ce6 0xd8c4d8816c9497 0x293e2eb8698949b) (w 0x29461a5834910ed 0x1cf4529c7970f29 0x1d8252bc57d14ab 0x14943504a598f96)) (q (w 0x221c35d887c94b7 0x1d8e3cb876294bb 0x297e42d86bb10c9 0x15f2367c6cf0e3d) (w 0x15ac442471f93be 0x1e063fc878093bf 0x1b4c3964a618f1e 0x29963fa872a94c7)))) (q (q (q (w 0x298c3c44a678de6 0x240c35d890c94c7 0x258c35d892094d3 0x22ce459801094d7) (w 0x42536c8a30021 0x227c0084a6f916e 0x1b7c3e18702913f 0xe1a068c0d10362)) (q (w 0xeac21f46df88da 0x29ce2a186de94e3 0xe1a53ac7fd0d5d 0x29e62ab8a778aa6) (w 0x274a53dc3ff1239 0x29541b149d38a1a 0x248c2b2891e94fb 0x235c2b288da94ff))) (q (q (w 0x55c00581549503 0x55e233838682ab 0x15cc4a14a83923a 0x15cc48f4a859102) (w 0x15c44414a8790fa 0x42542ca850aea 0x1c6a544c1470292 0x272c348471b8ff2)) (q (w 0xb0436987229517 0x1fb43ba4a8d8df2 0x136c548c6f5151f 0x2a563fc87709527) (w 0x284c3784a978fd2 0x284e36786f48de3 0x1cfc31c86d50f9d 0x1f3e4f587368e7f)))))) (q (q (q (q (q (w 0x226c0084a9986c6 0x2a6e547875e9137 0x247c47882db12c1 0x2a7e2a68386953b) (w 0x23d447884f71201 0x136c54a878e9543 0x1b4c37c4aa38afa 0x2a9e28c869c954b)) (q (w 0x1cdc36b87290619 0x248c16d897a8daf 0x1e542be472991ea 0x15041c346d38da6) (w 0xa0c36387189553 0x22bc0df42838e06 0x1c663a1837e8d8f 0x1b360d886cd0e0d))) (q (q (w 0x221a383c6730d39 0x15f2457c5730aca 0x15944844aab93ea 0x21c5364aad921a) (w 0x2ac630f8642955f 0x198a557caaf1239 0x163c2ff4ab38ce6 0x2ade3fc875a956b)) (q (w 0x11f453c4ab98f1e 0x2af63fa87829577 0x2aec44747738ee6 0x21f435a8892957f) (w 0x2b0e2eb8a789583 0xe7c2224ac58d3e 0x2b2635a8960958f 0x24ba565c6730d31)))) (q (q (q (w 0x1bda566c6b10d72 0x2b462198acf94b2 0x2b4e35886b712f5 0x24ba56ac61f0c8d) (w 0x25ea56bc9230d66 0x2b5e56b86bb0d6a 0x111421f80530125 0x2b6e549816c95b3)) (q (w 0x2b7646a857510ed 0x25524efc9df1105 0x277e4ef85730ade 0x21a256fc48f12cd) (w 0x245a570c911064e 0x169a571c86f064e 0x271c0b64ae58b7a 0x2b9e44b8010938f))) (q (q (w 0x220a455c8ab0021 0x22be45789570ad2 0x2ba64b985691115 0x2244575c5891119) (w 0x2bbe2c4897495db 0x2bc6576856912f2 0x22de45b856910e9 0x2bce432812512c5)) (q (w 0x13a251aca350c91 0x192257ac50d0942 0x178a57bc1e903da 0x2be6323864507a2) (w 0x1be4400c7971001 0x25dc35989968df3 0xf543244ad395a6 0x105c2424afb879e))))) (q (q (q (q (w 0x2bf62228447079e 0x239a57fc6d10f91 0x1802580c8d709ee 0x1a4a581c227045e) (w 0x1112582c633139a 0x1fb43ea4b07875e 0x1f463fc87d08fab 0xd2584c1ef04d1)) (q (w 0x1fd438e4035875a 0x3f4008471d8fa6 0x11242224b0b8202 0x2c3e39b8360961b) (w 0x1af2588c6d706c1 0xc37e8b138fe2 0x1fd43e94b158362 0x1f4c3fa87a0962f))) (q (q (w 0x264c16d89288fa7 0x1afc35e80029633 0x110c1e383b68d7b 0xb6c42746bf888e) (w 0xb6c4684b1b85b2 0xb7c4164b1d919a 0x2c862378386963f 0x164a36ac6d50e5d)) (q (w 0x1b443904593835a 0x1cbe1fe84468da3 0x191432383d10905 0x14402986049647) (w 0x2c9e16d8364964b 0x16062c089d50d25 0x17fa594c5bd0d25 0x15a44404b2b8c2a)))) (q (q (q (w 0x15d44434b2d8ace 0xff4596cb2d128e 0xc9c5884b2f944e 0x15a44214b118d5a) (w 0xb6c43e4b31905a 0x23d42b488789667 0x2cde13d865a966b 0x14fa59cc549153d)) (q (w 0x22dc0084b3b9512 0x274c07a84e6916f 0x236c2b48876967b 0x2d061cf8b38967f) (w 0x2d0e4ba85691119 0x1e925a2c7cb0f6d 0x9ec18646d18da2 0x1ece3fa87b2968f))) (q (q (w 0x190a5a4c63f0c45 0x91c3244b4b8b9a 0x1d0c3f8876a969b 0x11842de85808ed7) (w 0x1d563f887548b03 0x2b9a539c54114e5 0x14fa5a7c08d0122 0x2444684b5187fa)) (q (w 0x26844714b53950e 0x2d5e3568b2896ab 0x247453f8a73087d 0x247c2b589210ae2) (w 0x2d6e0ba8a8696b3 0x150c1c3846d0886 0x15ac4908a7f0a82 0x2d7648f8571123a))))))) (q (q (q (q (q (q (w 0x2aa25afc2df125d 0x29fc019844508da 0x15ac4908b5d07e2 0x2d8648f8571123a) (w 0x11b45b1c3a10889 0xd5c0eb8541070e 0x228c5b083f106aa 0x24745ae8a8714fe)) (q (w 0x247c2b589210ae2 0x247c2b8891d16a6 0xe7c284838696a7 0x12a45aec4ef09d2) (w 0x24841ff83f10022 0x24825b0c87d0ade 0x21f4536856f07fe 0x2d825b2c10301fe))) (q (q (w 0x2d4c4518b6506aa 0x2d961aa887c96c3 0x2da648e8b678aea 0x15a45b24b6196c2) (w 0x2dae1cf84ec96cb 0x12fc1c34b6d8a1e 0x2dc65b68b5d16df 0x2d865b28b611245)) (q (w 0x283c5b384451239 0xcc27684ef097a 0x2d4c5b0802b005e 0xcc015844716c3) (w 0x129c29f4b6596d2 0x2dce2c184e896d3 0x111a5bac7ed0f45 0x11b45414b778756)))) (q (q (q (w 0x150c1c34a83923a 0x10fc24e839f16f3 0x2df6027844296f7 0x247424e8a8316f5) (w 0x2dfe1cf838696f7 0x14fc02785430882 0x3fc2a18b5c9703 0x2e062a08b810022)) (q (w 0x2e045c1c5411505 0x15bc491892116f6 0x24741aa887d0ad2 0x228c5b08b6516ce) (w 0xd5c0eb4b6196a6 0x13945b3c3ab16cb 0x109c54185091146 0x15bc43e8b5316c2))) (q (q (w 0x109c54185411242 0xbc01984e69703 0x2d4c54185091702 0xcc2774b81884e) (w 0x13141c34b85805e 0x107451884e9170f 0x21f45c28b3a9713 0x248c2b185691242)) (q (w 0x2d4c4518b811717 0x2d4c4518b8a9703 0x2e3604884429717 0x24845c7c54116f1) (w 0x10fc43e839f0ade 0x2d8445181d7171a 0x2d4c5c08a711716 0xac01984409717))))) (q (q (q (q (w 0x2e065c08b8b1723 0xcc5c5c58309cd 0x248c4908b3b005e 0x15d42b3856d10fa) (w 0x2d4c4518b81123a 0x2e061cf843e9677 0x2aba5c9c91d1506 0x111a046c91d011a)) (q (w 0xcc2764aaf96ce 0x21f40468aaf005e 0x24842b6856f123a 0x228c24e84a10a12) (w 0x2abe59d8b6116a6 0x24845c6856f10f9 0x29c45c88b7b03ae 0x2d4c451891d1506))) (q (q (w 0x2abe5578b3b16c2 0x15b45b3c5451241 0x10745bf4aaf955e 0x12740468443088e) (w 0x248448e887d0952 0x248c2b185670ad2 0x2abe5a98b3b155e 0x248c49083f11551)) (q (w 0xd5c43e85690ade 0x228c1d5839f03ae 0xcc5578b6116a6 0x29b41fc83869677) (w 0xe945b984a9093a 0x228c019835703ae 0x2d941d28aa896f7 0x24845bd8b0b07f2)))) (q (q (q (w 0x159c2b6887d1246 0x228c59d891d0aea 0xcc5578b6116a6 0x2cee1e484e89553) (w 0x247428483f1070d 0x21f42b485751246 0x12a427784e501fa 0x2dee5548aaf16a6)) (q (w 0xe1c1f985950b61 0x13bc0f684ab0942 0x21f40488b0b03a6 0x24842b6856f123a) (w 0x445548b6116f6 0x2d4c4518aaf00a6 0x21f45858b6c971b 0x158c2b784071246))) (q (q (w 0x2abc5a988a30a5e 0x15a44914b918702 0x139407e850f10fa 0x24842548b9589de) (w 0x2aa45a98b8d1722 0x228c55780530022 0x2aa45ca8b52971b 0x228c55780530022)) (q (w 0x15bc048887c9723 0x2e442548921080e 0x14c0088b530702 0x228c5c681d7155e) (w 0x2dec4904b9196c2 0x12a45c54b958ade 0x159c2b689231242 0x21f45858091123a)))))) (q (q (q (q (q (w 0x2e340eb8b91172a 0x2d4c45180530022 0x75e5548aaf16c2 0x2a0c250850909cd) (w 0x158c48e8923088a 0x2c2c5bd89210ada 0x440eb8aa916a6 0x2e0c2224b7b9146)) (q (w 0x15d44918921123a 0x2dec43e85690ade 0x11125bdc1d71552 0x15d4491891d1506) (w 0x2e0e0eb8aa90ad2 0x139a5c5ca310889 0x159c25489230a1e 0x2c2c5c5891d080e))) (q (q (w 0xe041c18b8310fa 0x2d4c451801116f6 0x2dee0eb8aa9155e 0x143c554853b09c9) (w 0x24845a985671246 0x248a5c1caaf0ada 0xffc23689210ac6 0x2abc5c1891d088a)) (q (w 0x2e0e5bd81d71552 0x158c2b38a7b1241 0x7b41ab81d294f7 0x139424f85950b62) (w 0x14242b7887d16ca 0x10041ff8a831242 0x2d4c4518427088a 0x248c0eb8aa916c2)))) (q (q (q (w 0x75e5578b7b14f6 0xe1c24e850909c9 0x2d4c2b6892107f2 0x29ec4918b831552) (w 0x24721fccaaf16f6 0x13b20ebc3f903ae 0x2d4c5c283f9948a 0x75c0178aa9155e)) (q (w 0x75c0158aa9088a 0x21f41ab88d083af 0x75c48e8575148b 0x191c0f885e283af) (w 0x143c1c345e38c86 0xeb42774aa98a12 0x247c29d8b72955f 0x15b42b889231242))) (q (q (w 0xf5c01a4b538ace 0xfd41c38a6d09da 0xffc451849d0952 0xf245c3403587e2) (w 0xd41ebc4ef09d2 0x2d4c48e83f103ae 0x75e2b28a3e806b 0xe1a1fac521070d)) (q (w 0x75c48f4a3f8792 0x10645b84035806a 0x15ac2b1891f1246 0x2d4c48e80351242) (w 0x75e0ba887c806b 0x2d8649080350ade 0x14ec5ad8aa909cd 0xd421e8b6107e2))))) (q (q (q (q (w 0x21f4254808c96b7 0x2d862b185691242 0x2d6c53f892309de 0xd601a8427087a) (w 0xd601a8b531239 0x2dba5a9caa909d9 0x10fc20e84ef1462 0x2d4a5adc035123a)) (q (w 0x15b449189210a86 0xd45ac8b5b0ace 0x2d660ba844296a7 0x21f42b6891d006a) (w 0x9aa5adcb670ade 0x2d6a135c26d0372 0x2dbc5c4426d8b0a 0x14fa5adc39f083a))) (q (q (w 0x2a245ad844316c2 0x228c2b4887d075a 0x24742b18921006a 0x29fc5a989230ace) (w 0x138c223403584da 0x228c5858a7b010e 0x159c48e856910fa 0x52429f80351246)) (q (w 0x15a443e8b0b14f6 0x9b601a88a31246 0xe7c272853b1725 0x2aa42a08387084e) (w 0x24a2136c26d0a86 0x21f2451c9270b12 0x24742ba8a7b82e6 0xd2136c03504da)))) (q (q (q (w 0x7bc17e4a7f82e6 0xd42b78a7a9513 0x1a7a01ac26d1242 0xbf2136c2d30b76) (w 0x7d42f04a7b854a 0x2a1a585c6990d3a 0x55a01ac03514fe 0x11cc21f4a7f88da)) (q (w 0x20c64188010950f 0x1d0a3e3c7c70c71 0x1d0e1bf80031626 0x9e613982791629) (w 0xe1a0d9c1b30021 0x15c446b4b1388fa 0x15ac46c4b5391aa 0x159c46d4b6191ae))) (q (q (w 0x29f42bd4b6591aa 0x1e5c3e64a7d8d76 0x2d9e25384e88f9b 0x1982511c9d31445) (w 0x2dee2518b738992 0x15ea5c1c3fd087d 0x145434c4b8b89f2 0x7d434e4b8d8bba)) (q (w 0x2cec2774b918d32 0xa0e14181b09677 0x14fa18ac3150d55 0x38c0b44b938832) (w 0x1fd43794b958ae6 0x25dc2888996972f 0x15ea5ccc6bb0d6a 0x2af43fd4b9b93ea)))))))) (q (q (q (q (q (q (q (w 0x2e7e3578533173b 0x2e861ef83e70e85 0x2e8e1e883c70b6d 0x13a25d2c58f0cc1) (w 0x284c0b64ba78a22 0x2a2c1b04ba9857e 0xc1c32d4a8b8d6a 0x98c3224bab8bea)) (q (w 0x9c1e6803a975b 0x19225d7c1f30077 0x2e5c3c14bb18b96 0x4e429b89b90f07) (w 0x12442448742972f 0x2ed63ff86ae9767 0x2ee63d28bb78f96 0x1476291851d070d))) (q (q (w 0x91c5ddc5bb0c91 0x2ef617483650d26 0x2c4a1fac51b07e9 0x49429b4b1388f2) (w 0x27943c44bbf87ca 0x1edc3e5878693cb 0xf943dbc5f50a66 0x2f0e09181689783)) (q (w 0x16f428289d70d25 0xe1c24e840693af 0x2f1e1d584ee978b 0x2f26222802b15b1) (w 0x15ea5bec05716f9 0x5aa530c53514c2 0x1f6237cc6af0df2 0x2f2e3c486550f2e)))) (q (q (q (w 0x1d625e6c9a106c9 0xc1f686cb0e6a 0x2f4630d85fc979f 0x1f343ca4bd387e6) (w 0x2f5625388d88f9b 0x10ba5ebc2710cc9 0x2f5a55cc57f1572 0x279c0b44bd78cd2)) (q (w 0x2f6e03589e897b3 0x1e7a509ca13057d 0x6fa3cfc5a3142e 0x2c2c1528a178c32) (w 0x20ca5eec69d1722 0x18544714bdf81ca 0x18ca5f1c6b117c3 0x2a4c0b44be588a6))) (q (q (w 0x16ca5f3c0ef1527 0x15fa5f4c1cd0b9e 0x114c4714beb889e 0x1fe43c786150afe) (w 0x168a3fbc6af0fee 0x2f625f6c79d0b1a 0x20043bc4bef8272 0x1aba400c4db0d5e)) (q (w 0x2fbc46747fb8ff6 0xce442a4bf190ee 0x1d363a6837e97e7 0x13a25fac58f16e5) (w 0x19d42858665059e 0x21dc2b78bf097ef 0x35c081834d17e3 0x29825fcc4c709d2))))) (q (q (q (q (w 0x1b2c39a876f0932 0x2fc406f80d90006 0x234c274850d1066 0x158c26684b3112a) (w 0x298646788770272 0xd5453080d717e1 0x2ee42d14a61807a 0x2d725dcc8e30b7a)) (q (w 0x3ec4194bfb859e 0x2984278850509d2 0xa2c0088bfb11b6 0x239c5fc8665051a) (w 0xe14326889717ee 0x2e4450b8b0a94c3 0x2fde51c869c942f 0x2f45fb8287142d))) (q (q (w 0x19d4285866509d2 0x168c4fc869297f3 0x185446f88e30b7a 0x27e616f84ef0712) (w 0x440838087088d 0x20cc4fc80bd09c2 0x233444b84f10a1a 0x19e433085870cca)) (q (w 0x2ee65dc88de93f3 0xe242b18bfb8c2a 0x11242be4bfd89ca 0x161c4fc8bfc97ff) (w 0x2fe447386790cc2 0x27e646c8a61112e 0x1c8415f81911639 0x16f42d187a50f96)))) (q (q (q (w 0x1e9646f88cd11c6 0x6440328b1d1751 0x15bc3d284730886 0x35c4668877020e) (w 0x28ce51985a28f4b 0x11cc4718bfd8b7a 0x1e9404384430892 0x139405e83890022)) (q (w 0x27e446d8aa916ba 0x1984332858704e2 0x29845fc88e70cf2 0x237c1c28607112e) (w 0x13c45cd47a591b2 0x298631d869893f3 0x2d7633a89f91616 0x2fe628d8a871615))) (q (q (w 0x19d45fc8b5d11b5 0x12125aec3b7087e 0xe142bb86150142 0x2861db843f088e) (w 0x20ca5fcc0ef02d9 0x2edc3e44c018302 0x2a1c47185bd0c66 0x2d7447380a111b6)) (q (w 0x2d841db843f0892 0x28646f86070f4a 0x1e962de84531609 0x236c3fbc56d0fed) (w 0xe1427284f11552 0x2d762788b0a960b 0x15f2551c0e51545 0x2d743fb4bb78f1e)))))) (q (q (q (q (q (w 0x147c5ef84da8fef 0x168c2dd869909e2 0x1ff43f687750f46 0xe442b688cd0d5e) (w 0x1a6a3bac67511be 0x18640df82c50bb2 0x225c3ba82850fee 0x146c5ee47758cea)) (q (w 0x19942c3877511b6 0x1dd644b86750cc2 0x1fde2de84531465 0x20023bcc7970ef1) (w 0x1fdc5f0480181de 0x161c5aec6070722 0x2fea5eec6790cc2 0x15b433c86610b0e))) (q (q (w 0x235c3ba88e70722 0x28446a83b5160a 0x200a050c8df11b2 0x1dd635783110daa) (w 0x42050c5490141 0x13a41da80bd0802 0x1fd43fd4b0589ca 0x2f862fb8b7297bf)) (q (w 0x273431940a18142 0x237c47185bd13b6 0x1c963a08724939b 0x2fee35782bf1006) (w 0x13a2601c18f0125 0x10fa602c4e50062 0x10fa603c3890892 0x27da604c443005a)))) (q (q (q (w 0xa42234c0b8892 0x13ba606caaf075a 0xb7c1c488cd020a 0x20cc47387a50fee) (w 0x143428588d511b6 0x301460684f11552 0x2a8c41947a5870a 0x1fde30a8b0b0a3e)) (q (w 0xe243fb8bfd11cd 0x1124242807d088e 0x237c1c286071812 0x2a8e46d861511c6) (w 0x2d7422987f711cd 0x233455188d50722 0x236c30a88e311be 0x21dc0718bf08fef))) (q (q (w 0x285c28f83551066 0xe245194a17912e 0x1124242807d088e 0x2352519c5bd1812) (w 0x285c4738a3317ba 0x236c3fb82850516 0x1e9446b8665070a 0x238c33c86610b0e)) (q (w 0x181c46f80a10c2a 0x13c45858b008fef 0x1e9453c88db0fee 0x238c33c86610b0e) (w 0x237c30380a10c2a 0x19842c387a516c2 0x181c30a867911c6 0x2f8446c80a111be))))) (q (q (q (q (w 0x114c4e640a18a92 0x1c9416147a591c6 0x2865fa80a08fef 0x2c2c35b83f511b5) (w 0x19842c7861511c6 0x2845f188e70cea 0xed427240a1870a 0x114c2be49cd980a)) (q (w 0x10fc60483b6942f 0x2a8e278857a9467 0xe1a5aec5111615 0x2860508bdd8c36) (w 0x1f243e587930afd 0x3bc0b447c98c66 0x2fc6210838697c3 0x286050861b16dd))) (q (q (w 0x13625fac5bd0b45 0x303e3c88bfd951e 0x174c2d981eb0d3d 0x304e16286629823) (w 0x30562e981cd0b65 0x15ea3a3c74706fd 0x114c4fb4c178f1e 0x16cc01983b29833)) (q (w 0xebc2dc4c1b8b62 0x16c450585b8983b 0x1cae5ef872a9417 0x29e446d4bdf861e) (w 0x30862e58698983f 0x1804028841d0885 0x28ec1064c2387e6 0x225c6118673062a)))) (q (q (q (w 0xc5605083f30c02 0x158c18a89f91399 0x2ce446c4315870e 0x15bc4f44315862a) (w 0x5d42a1887711b2 0x29fc1f9844300ca 0x144427489cd01ae 0xc561c3831511b6)) (q (w 0x307a611c38909d5 0xfcc5194c258d6e 0x30a61a888ce984f 0x1b242df878d17d9) (w 0x124400b80031766 0x10cc26b84db07ce 0x1e9c3ad87711346 0x1e543c787970ff2))) (q (q (w 0x114c1c885650af2 0x28cc46c88db11aa 0x107459c855709e2 0x234c3398b0b0832) (w 0x179c32688dd112a 0x235c1c3840b11be 0xc564718c25062a 0x14da3adc5870b45)) (q (w 0x11ac4de47718272 0xe242728a11087e 0x1ff43f687a30b46 0x14b23cacc0d0d5e) (w 0xe2427284ef01ee 0x1ff43f687a30b46 0x161c30087950d5e 0x2841c383f30bfa))))))) (q (q (q (q (q (q (w 0x13bc07d852c8f2b 0x158c3ca47a389ca 0x1d2e3a5837e8f2b 0x236a3fcc9ed0d25) (w 0x8843e347958f2a 0x1eec3f586110fda 0x19a43f8868d0f4a 0x161c2c686610f36)) (q (w 0x193446e889511a6 0x237c2de86b10bce 0x1e7a308c8e308a6 0x158c46f85bd0d62) (w 0x27623cfc8e308a6 0x21dc4f586b10f1e 0x1e7c1c484ef01ee 0x114c278852d0c22))) (q (q (w 0x158c3ca88d5139a 0x1ac41c3840b11b6 0x238c18a88e70b7a 0x28ca3caca7911be) (w 0x1e7a3d2c3f3083a 0x1e9446a83910c22 0x239c20588df1602 0x307c59c88d711b2)) (q (w 0xe1c59c88d90f2a 0x77c2e44315862a 0x20ca308c5a30b52 0x13c428284e901ea) (w 0x190c2ec81be8f2b 0x106420e82a71606 0x1e7e33986650d56 0x225c3cf841d0bc5)))) (q (q (q (w 0xc5618a83870142 0x4e40928bf3119d 0x1dae3b5837e8f3f 0x180410582cf17ed) (w 0x301405e8b050022 0x82e44b850b09d2 0x1a723d2c36311a1 0x1e5c3c447c78a3e)) (q (w 0xc3453185368f13 0x233c581812f07ba 0xc4c5c88855037e 0x13142ae8321054e) (w 0x9c433a88970d56 0x82c2978b610142 0xc5433a86650142 0x1fae0a7853e8417))) (q (q (w 0x1fb6467835110ed 0x233a3fec36b0d39 0x7e408f831d0eea 0xc7613886010a7e) (w 0xc54105854911b1 0x276607782be8417 0x27b62f184491571 0xc5255cc6790629)) (q (w 0x4bc3f64b05898a 0x1cac18647ed824a 0x215446787ed0e57 0x1aac2ae83210626) (w 0x199413883150142 0x27b45dc43139572 0x239c1c8831d07ba 0x236c58088d711be))))) (q (q (q (q (w 0x6f4148431d8a82 0x3040a8820d06aa 0x180429f831900aa 0xc724f6c3fd0a96) (w 0x23644f688d5139a 0x28444b8b050626 0x161c332820b062a 0x2732189cab90cc2)) (q (w 0xc765b28b530a12 0x155442a87ed1621 0xd5446888cf163a 0x236c43b8a5106a2) (w 0x27b446c85630ade 0x19941388313063a 0xc5405088971572 0x236a189c20b11ce))) (q (q (w 0x164203431d9736 0x236a44bc5ff0bfa 0x239c18986b30aa6 0x14d2105c3150416) (w 0x4bc189c6af173a 0x27b62dd8644862b 0xe1a55cc391085d 0x17f45b98b058832)) (q (w 0x82e050820b0b1e 0x190a588c3ab09c9 0x1ac0b54b538b96 0x1d841c48432973b) (w 0x1ffc06b87cb09da 0x1d8603586af13d2 0x1f2e0358ad102d5 0x1ffe29a87ed10a9)))) (q (q (q (w 0x74a2c8c1ad0b21 0x6b42ca41d3834e 0x8360d4820c8b2b 0x84a107c1a9041d) (w 0x6a410842138352 0x7560d381d48423 0x28e2148c1ab0521 0xd6c5aa4a398356)) (q (w 0x21e0438b4e95a3 0x8025a7c6b91731 0x1ac44ed42018342 0x17162cc85c493b7) (w 0xe72337c59d0cdd 0xdd41f7439d86e6 0xfb61ba83ec87df 0x17222e3c5990b8d))) (q (q (w 0x167433845c98b32 0x71e0cf81c68ce3 0x126a309c59b0c25 0xddc24b449b86ee) (w 0x12661bb8498892f 0x7220ffc1a103fd 0xdcc1cd41c9833e 0xe661b983988737)) (q (w 0x16322c5c1a50b15 0x15a451b458d834a 0x2bd607a8af4946f 0x28824dcc56f1371) (w 0x1ac44fd4a218d6e 0x2d562b48a2493f7 0x2f3a140c1a30501 0xdd45d04b9986ea)))))) (q (q (q (q (q (w 0x2ece1bb8bb29743 0x1f2a4f9c56913e5 0x1acc4eb47cb8aea 0x28ae35a8a2a93af) (w 0xa2c0c6b70b01 0x1b2c00146c98d92 0x1b0636080028d97 0xa361c6c30005)) (q (w 0x1bf40d840038d8a 0x1bf637f81b08d8b 0x6c237fc7010361 0x1c140d847018e06) (w 0x1c0e3a2837e8363 0xf121bfc74906fd 0x200c35743c58ea6 0x1bae3fa86ea8d5f))) (q (q (w 0x1bb2371c7970dc5 0x1d0437246ed8f2e 0x1bbe3a086ee8dcb 0x1d3a382c7f10f35) (w 0x1fc438447418fe2 0x1c3e3f8870e8e13 0x1b023a2c7f30ead 0x1fcc37e46c18fe6)) (q (w 0x1c0e3f987028dfb 0x1f7a3a4c7e70f55 0x1f9c361474f8fce 0x1bfe3f386fe8d87) (w 0x1eb23a3c7e70e8d 0x1f0c00147538f86 0x1c063e187008007 0x1b9a1bfc7c306fd)))) (q (q (q (w 0x1e343bf46e78f1a 0x1b263c686c88eaf 0x1b723a5c78d0e95 0x1cd436546dd8e6a) (w 0x69e0d380108d97 0x420dbc1b70021 0x6a400841ad835a 0x6ae0d580108353)) (q (w 0x420dac1b50021 0x21d40084735914e 0x1e3645d80108eff 0x423cbc8c70021) (w 0x232c008479b9186 0x4645f80108f57 0x6fa004c009037d 0x3c0df400d801a))) (q (q (w 0x6fe1bc858a801f 0x6fa2c5c3790b19 0x165c2c541bf8b2e 0x163620f8b488b17) (w 0x2e5a3d6c57317c1 0x15cc40047c38ade 0x1f9e5568a288fbf 0xc4a3f8c4190bf9)) (q (w 0x14457347f38fda 0xe2421f47f58886 0x200e20c8b6e9003 0x1d7243ac3e51571) (w 0x2994186475d957a 0x22ee1638a38914f 0x22fe00680090355 0xba4461c32706c1))))) (q (q (q (q (w 0x232e1f28b9e918f 0x28a625780c50cc5 0x2802556c61f0bc5 0x233255cc5c10b86) (w 0x39443b8b4986aa 0x278c3bc84d901c6 0x1a4454b84d8972f 0xc9c091830c952f)) (q (w 0x2f861f88a32979f 0x1bca5f6c6730cc1 0x4943d648a7914e 0x2dce25f8b7297e7) (w 0x2fde33184c10ccd 0x10d4606cacf02d5 0x1e243f68536983f 0x21da612c3e513c6))) (q (q (w 0x14c2044c2b82d6 0x30be222843f185b 0x5b407680e90d95 0x30ce33a8c209863) (w 0xd9261ac487178d 0x1441084c378f9e 0xf9453888d49873 0x272c3494c3b87ba)) (q (w 0x190c12385bb06ca 0x1b2c3b74c3d8c8e 0x3c0048ae6987f 0x121c3324c41801a) (w 0xb9c1404c4384e2 0x115c60684308503 0x4945ca4c0d80d6 0x6344198855188b)))) (q (q (q (w 0x13ec5fe4c478322 0x279c5ca4bfd8dea 0x312628d8c3293cf 0x2e82625c5cb1561) (w 0x14d429b8c4d892a 0xe242174c4f8ada 0x314e4e1836098a3 0x38c29a877309b1)) (q (w 0x2a5a62ac48f09f6 0x4944f34a9781ca 0x6140c888771066 0x14cc3c487a693cf) (w 0x315e1f283910b46 0x316617982f71881 0x14d23e7c7cf06c1 0x20cc0928b950f06))) (q (q (w 0x316e0c2819110ee 0x14c00283b70889 0x317e519840918bb 0x3152630c9b106c1) (w 0x63c43b8833024a 0x5a443b4c558306 0x614623887698c7 0x319e06b84ec98cb)) (q (w 0x123c62380e317f9 0x644419818510ee 0x311e07284d897fb 0x195254bc2df152d) (w 0x1d2c3d74c698cd2 0x31b636587b098d7 0x215403581250df1 0x1ac37c4c6f90ee))))))))) (q (q (q (q (q (q (q (q (w 0x6340c28c6e8df3 0x1bf43d485c498df 0x17bc5a287768b8b 0xf941c8858909ae) (w 0x14c57347a9891e 0x31ce19387ce98e3 0x2cf659e80f915cd 0xe6a63ac2ab1881)) (q (w 0x13a263bc6cb0ea2 0x1cfc1b24c79890e 0x31ee1c885a28e7f 0x1e1263ec1250625) (w 0x2f2c2994c7f8faa 0x320601684ee9797 0x2e7a641c5bb0c85 0x86c3094b9f87ba))) (q (q (w 0x29f44684c858bde 0x8ac620833b190f 0x190c32385cf048e 0x187c355841d0642) (w 0x1dae3b584989913 0xe72645c67b1881 0x114c21889a30036 0x16ec0e085b2873b)) (q (w 0x233c13d86930e2e 0xd444668b1d11a2 0x2c7643b835514a2 0xd54467827b1199) (w 0x6c3658750991b 0x10c41ce84950082 0x114c29985371346 0x323e07b84e8873b)))) (q (q (q (w 0x32462ae855f070d 0x14ca649c12510aa 0x163c24385fd07ba 0x1b343e04c958416) (w 0x325664a85e2992f 0x139264cc2611881 0x14cc1c48c9b890e 0x114c5554c9d9346)) (q (w 0x139405f84b0993f 0x5c6274ca189da 0x21dc0928bd902d6 0x20340c3817f10aa) (w 0x225446e857d08aa 0x328e2e685b0989f 0x313c4194ca5874a 0x2a9428084fd0a0a))) (q (q (w 0x239c4f18a530f12 0x161c32b4c4f9736 0x32a607d81d2994f 0x238a655c3a50b61) (w 0x1db424c4cad993e 0x14dc1bf88770266 0x121c55e844b191e 0xf9446587fb1556)) (q (w 0x329224cc8d311ba 0x18544704caf8b1e 0x13f428288330932 0x32c6278850109ee) (w 0x32ce1e583c70c85 0xe041c181870ac1 0x112422a8c95101a 0x278c55e8a530afa))))) (q (q (q (q (w 0x239429785770ff6 0x1414419849911c2 0x13c428084f709fa 0x313c5808cad1962) (w 0xf44322449991ce 0xd944684c4f8c8e 0xd9264ac24704ce 0x12645cd4cb1848e)) (q (w 0x32d62c785fc8933 0x32de349829f0cdd 0x32e633c849f0cc1 0x16da346ccb70d19) (w 0x19ec3314cb7874a 0x11400b86ca9977 0x6c265ec433085e 0xd94149832d05ce))) (q (q (w 0x9944688c4106c6 0x225446e824704ce 0xe1c251820a84cf 0x203413082668947) (w 0x195405a849684cf 0xfdc2fe4cbf8cae 0x1141f74cc18c2e 0x15fa661c433085e)) (q (w 0x12a45734cc588a6 0x35c07b8c62998f 0x1d263a487bc98c7 0x1392664c6cd0f61) (w 0x29542bd4ccb874a 0xb442db4ccd86c2 0x333e1d285cd1676 0x13b42db81e91951)))) (q (q (q (w 0xe942e68c4f1446 0x334630a8b390a9a 0x2ce46598b3d09cd 0x17f41fb84030a76) (w 0x2cf630a8cd10b26 0x30fa668cca51671 0x195432b8cbf016a 0x16a401e8685038a)) (q (w 0xe2457388cd0b46 0x13a42728c0501f6 0x13c444a88d30f2a 0x141441984fd09ee) (w 0xf8430685ee816b 0x1b2c35e874d0d8a 0x2b9c13e81c3007a 0x13b407d80f9119a))) (q (q (w 0x168c2d28389072a 0x195432d86850cda 0x237405a84870952 0x1404278889511a6) (w 0x141441988d909fa 0x1ecc66888df0b12 0x29d43fd8b750faa 0x239459e88e10b2a)) (q (w 0x14144198b0109e2 0x126446c88e71736 0x192c364826687c3 0x484035806f1386) (w 0x2f644f486af0d46 0x290c01e85910cc2 0x2b9c43b83a510aa 0x154406b83c70796)))))) (q (q (q (q (q (w 0x13946028c8f1672 0xf84253879509d2 0x2c04278889511a6 0x1414419849911b2) (w 0x2da2090c8e71736 0x4846564145828a 0x16e41e585b28243 0xf86607857a84cf)) (q (w 0x29f224ccc830b45 0x1a8c330460d864e 0x303e20c8896967b 0x13b2641c58f196a) (w 0x32cc2724cbf8762 0x335638f816899a7 0x335e1e783d51485 0xafa669c61519a6))) (q (q (w 0x1aaa66cc8cd05be 0x1cdc1b2465d8cba 0x3e407a8ae699b7 0x197632e889699bb) (w 0x12ba2f5c5eb0615 0x2e8266fc4070016 0xe4426b4ce181da 0xe0c1e38ca099c7)) (q (w 0xe0c1d28ca099cb 0x33a606b8c7899cf 0x164a675c4870cb1 0x185452188970b9a) (w 0x156c612885499db 0x48446d854511b2 0x21dc1748c00984b 0x23444d08c7d06ca)))) (q (q (q (w 0x236c62a8bfd091e 0x239c35789c30242 0x125406f8ba09343 0x14d429b8169091a) (w 0x63c43b8833024a 0x2e8644a88dd0306 0x115c637899f0c71 0x237c2de8ba1101a)) (q (w 0x2bfc4d088d719ce 0x278c5da8aa50f12 0x30944708ced11c6 0x160c1dc885511b2) (w 0x155c2ad85450b0a 0x48446d842714f2 0x1aaa4cfc8e711ca 0x122433749a19916))) (q (q (w 0x1c0447087e11196 0x2b4412482a31486 0xd941b085bb03ca 0x13ec1748a030d26) (w 0x6040c18833101a 0x2724326889511ba 0x234435789c314ea 0x239c4f18aa518ca)) (q (w 0x151446c899f0b0a 0x14da4cfc12111b6 0x12242488bd919c2 0x267c43b8c7d024a) (w 0x225446e87fb157a 0x23642ad88550772 0x48446d8a790a8a 0xd841938c28933f))))) (q (q (q (q (w 0x61441988d105d2 0x156c42a88e70302 0x48446d86af1386 0x3006674853497fb) (w 0x2ff443b812517b2 0x21542c187fb157a 0x236c2a288d90ab6 0x4864cf88d70242)) (q (w 0xe1a4cfc2d306c1 0x8022a7c54f0a96 0x32fa5fec6ff0e22 0x31ac2e34c258202) (w 0x315601981d29853 0x16c2635c3511919 0x280262ac5b318aa 0x14542764c6f8786))) (q (q (w 0x13c434e4c7d874a 0x192a646c2d31917 0x1a7c35182d3192a 0x238c40685d70d32) (w 0x1124229845509e2 0x294c090857d1736 0x2ce435789c313c6 0x338607e8ae6992b)) (q (w 0x304434f82c918a9 0x32642414cef8b66 0x3266322864303de 0x33c624980e909b9) (w 0xe1a679c6170bf9 0x16c267ac5150a16 0x17446554cf78ba2 0x16c41e48c1a9957)))) (q (q (q (w 0x149c28f838699f3 0x131420e89a88a3f 0x33ee0f78c409353 0x234267ec2f90d3d) (w 0x7bc1b28c4104be 0x33fe1698c4f048e 0x30a2663ccc709c9 0x18dc1e18c2983ca)) (q (w 0x172c6774d018c66 0x19fc176869a9a07 0x236c64a88d89a0b 0x2f461fb8bd0992b) (w 0x1b14387c70f03fd 0x29d43ea86549a0f 0x23642a28c949a13 0x342e2438c8e992b))) (q (q (w 0x5a2686ca1711c5 0x30446204c019802 0x15f452a8cfe9a1f 0x19fc224841d1932) (w 0x172c61086430d3e 0x48446d84270c2a 0x1a7a64cc8db195a 0x7bc34f4cad85de)) (q (w 0x33fe30a85d90c8a 0x17f2688c67f1881 0x3434607c615181e 0x32642c989eb0f1e) (w 0x3254297842711b6 0x343611282689933 0x29de1c1838514ed 0x1e24247855b0ffd))))))) (q (q (q (q (q (q (w 0x32644728c9513c6 0x344e1e58a788fff 0x29dc64a852f1942 0x34563ff88d71932) (w 0x234268bcb131485 0x1d8443b8185179a 0x21545d0880d08ae 0x1e2453c83b90ab6)) (q (w 0x27ac4f18737154a 0x1a7c16988e5192a 0x238c09087ff11ae 0x326453b8d151a2e) (w 0x1b4e22486d28ec3 0x306424783bb0739 0x172c47189a31196 0x48444a88d30b3e))) (q (q (w 0x1e243b188db07ca 0x32543b088e113c6 0x326c465439d91ca 0x168c1c4839111ae) (w 0x2dd41ce88df0b12 0x1d8447088e514ea 0x21da1cec5bb192a 0x188468747ff9926)) (q (w 0x18cc1de8c289743 0x238c22989a30c6e 0x234c46e86071742 0x31425d0c59f0d06) (w 0x238c32185b10892 0xe1c2058ba1193a 0x123c24688d719ce 0x232c3e287630f12)))) (q (q (q (w 0x239429789eb13c6 0x1d8447083e50b2a 0x19fc33e88db192a 0x2e86090839d0d32) (w 0x1b9c3cf87ed027d 0x233c0ff8713063e 0x19a432b8271060e 0x7e410d80470d32)) (q (w 0x14dc2f785f5023e 0x1e243ea87b3092a 0x278c53a87fb1196 0xe745d088df0b12) (w 0x23841f288e50242 0x235a09fcc950ec2 0xe761c483911942 0x4842e88a79027d))) (q (q (w 0x4843b0859519de 0x18443a486128dcf 0xf0420986290436 0x10bc2d185ef0bea) (w 0x1fec3b18b750f66 0x16241ce89e314ea 0x4fc53b86e711be 0x23743b088e107ca)) (q (w 0x325429781210d06 0x1234626413f91ca 0x1e3c55188da8c53 0x1d2609f86e793d6) (w 0x2e5a3b0c48f19c5 0x123c292883309e2 0x4843a4851111ae 0x4fe64a88e5027e))))) (q (q (q (q (w 0x191a3a4c7d514e9 0xf2c272479f8892 0x9844064aa38416 0x2e5e22484550c8e) (w 0x5a25d0c4ad0ccd 0x10741c34bcd81c2 0x19dc14386649853 0x198424388ca989b)) (q (w 0x153467a4c518b22 0x314662888e0992b 0x27ac3c78a1711b5 0x192430c8cfa9933) (w 0x18843554c9b8c86 0x238c2e58c50993b 0x1b9c33986991932 0x31d2671c121027e))) (q (q (w 0x2e5e30a86ab172e 0x2e5c59c8ce311b1 0x238c2eb89f50afa 0x1a645c888db1932) (w 0x4fc37386730d3a 0x28a43304b978242 0x31d62c78caa9453 0x215455184870fe5)) (q (w 0x1a642a288d90ab6 0x4fc53c85210ce6 0x1b123f9cb970242 0xcac0ed858b0e0a) (w 0xd942d385a3065a 0x234439b8b7506c2 0xe444f389eb14ea 0x225446e87f311ae)))) (q (q (q (w 0x1a7416985bb0c9a 0x156c42a85d111be 0x19cc34c854511b2 0x48409f8a790a42) (w 0x236462885e7172e 0x19cc34c85d10a8a 0x4fc5cb8a790a42 0xf7440041218242)) (q (w 0x294451288ce827f 0x4fc29947f3868a 0x305c54a878109ae 0x47c0bb8c2a9003) (w 0x2a5426b84870a7e 0x15ec3cc878f0df6 0x10fc221838900ca 0x16c24f3c12111aa))) (q (q (w 0x21c6154b978756 0xfcc1c34c1780ca 0x1d441be839a98a3 0x12405586cb1732) (w 0x135c2998535003e 0x1e3c54a878109b2 0x8a4106437d8af2 0x237c2c485a28737)) (q (w 0x10fc53887518712 0x2c443a884e49733 0x338443b4751890e 0x33860ed8a009933) (w 0x94e12986fd0e29 0x1c561d68a0d09d9 0xe1c506c67d1615 0x17f430d861519c7)))))) (q (q (q (q (q (w 0x10fc538839f0b26 0xe7c2ae838699f7 0x121c3f684e510aa 0xf741f985330a6e) (w 0x1d442994cfb99f6 0x31ba3a8cb9907ba 0xd841b28b9b043a 0x9d4467834511a2)) (q (w 0x13a416588cd04f6 0x77c243848d0816 0x16a432a8657070e 0x32842c48389073e) (w 0x19a433e82d311be 0x16ec34c869f172e 0x33ec47085950ea2 0x235444a88d311ba))) (q (q (w 0x27ac39b852f0242 0x1f545ba89e30f12 0x28320efc8e514ea 0x12fc6504a0d8706) (w 0x2aaa637cb110756 0x1b9c0ef8cfb8892 0x1dc57341df91b6 0x1d541f64d0f80fa)) (q (w 0x10342be4d158e32 0x234c46e85e71a2a 0x3c45a44d198092 0x30c405588770d7a) (w 0x110c1c4806509ba 0x235444a88d3087e 0xe5c2d140ab8242 0x2c434c86bd0b76)))) (q (q (q (w 0x162432a865b0cd2 0x196c14c86709693 0x19f41c34c318caa 0x11a4610846f1a37) (w 0x30c42f48d0111c6 0x2ac2248b4911be 0x1c643a6837f0fc2 0x237468c88e107c6)) (q (w 0x48446a889511a6 0x1e3c27984f50d06 0x1de455289eb0f8a 0x2e6c53a87d516ea) (w 0x14cc29a804907ba 0x239424789e30f12 0xdfe30e86aa8157 0x236c0ef80ab11ad))) (q (q (w 0x27842be40ab8dce 0x1124032817910ee 0x23541fe843f088e 0x2ce20efc0d70242) (w 0x17a61fe843f0742 0x74a4f0c4f9188d 0x1a7c01581eb0592 0xe845d185d1088e)) (q (w 0x23541fe85e91672 0x1b9c05588d90242 0x2d262e88b388bd3 0x1b9c2f4859519de) (w 0x14fa2f4c0ab11b2 0x2b9c10684a90636 0xc6e38a844300a2 0x2ce435183d10d31))))) (q (q (q (q (w 0x1814114831b1863 0x331a18dc3fd0bfa 0x2e642d183ff0712 0x13925ccc7150b12) (w 0x19a432a84871682 0x16245cc85bb0d32 0x15f422488e511c2 0x29d43c78b750faa)) (q (w 0x235446b831b13d6 0x1a6218dc8d90242 0x10fc1e58c478d46 0x164c1fe85fd1466) (w 0x164c1fe85fd1862 0x18b419087a49863 0x1a745db86ab05f2 0x5ba3d2c6070e6e))) (q (q (w 0x1d343658877008e 0x122c24984d518d6 0x1e9433486550cae 0x2ce42eb88e30c12) (w 0xf7403285ef0bea 0xe5c1c7843f088a 0x23742dd85a30712 0x48446a889511a6)) (q (w 0x2dd44f18aa50b12 0x1fec3d98a750faa 0x27ac3c78b8b1066 0x70c0208b1482df) (w 0x2f6416089e9038a 0x85413a887701de 0x3104466849318d6 0xbc417d86550cae)))) (q (q (q (w 0x1a7c334867f05a6 0x2e2c419816f0d32 0x162444a88d311ba 0x1f5436789eb0f1e) (w 0x5be47288e114ea 0x1e9441984f91735 0x30c40b7438f93d6 0x237c2c9831b099a)) (q (w 0x2ffc09088d511b2 0x2ac2f489eb0f1e 0x1112055c6e711b6 0xeac538871518e2) (w 0xc6e0b6887682df 0x35c014816d1931 0x1e04299848709de 0x15ec3cc878f0df6))) (q (q (w 0x11141ee840100ca 0x48446a83ab14e2 0x123c400439789e2 0x13c41cb88d70bd3) (w 0x239409088d511b6 0x5bc05f84ec872f 0x17a20b7cb110756 0xe5c0b788d71602)) (q (w 0x48446a80ab11b6 0x5e418d439791ca 0x27da0bcc06501ae 0xdf218dc44909e2) (w 0x31bc46b8b01091e 0x167c1cb84490636 0x48446a889511a6 0x23642f380ab11b6)))))))) (q (q (q (q (q (q (q (w 0x12845ee431b91ca 0x1440bc8ae709d2 0x110c2fe8605073e 0x48446a8715087e) (w 0x121c3ca8b9a86fb 0xf74200853315ce 0x48446a871506fa 0x2ffc4f18789154a)) (q (w 0x2e6a1bec9e314a6 0x27e41be83979602 0x239c46d831b0b26 0x328218dc8d90156) (w 0x110a1bec383073e 0x2d0421f405180a2 0x28c22f4c3fd0943 0x17a459c839f03be))) (q (q (w 0x235a0efc12111aa 0xff45808c0b13ce 0x236c055812111aa 0x77e18d88db03be) (w 0x14142768cdd1065 0xfcc679431b89e2 0x1e8c2438b9e8bd3 0xac20481d3070a)) (q (w 0x29c422283d500a6 0x16e40f680ab02de 0x77c2ca8b970756 0x1b9e46c812111aa) (w 0x2c742628c931801 0x1bec39287811392 0x15e43cc878f0f22 0x236447288e711b6)))) (q (q (q (w 0x282c23483870892 0x1b9c1e880ab0756 0x23540ef8595172e 0x1465446e78242) (w 0x141418d84ed1066 0x3fc5e3479589e2 0xe1c57381d3093a 0xf541f883ff0056)) (q (w 0xeac0b78a71088a 0x131458847a383da 0x282c2348387093a 0x1e5437387a307a2) (w 0xeac5cb85b903da 0x165405588e711b6 0xe5c09088d503be 0x15ea373c0ab11b6))) (q (q (w 0x12fc272479593aa 0x16245dc83891942 0x1e8e27888e511be 0x121c2988c6309d1) (w 0x1a1430386550bde 0x20cc3d187510bc6 0x2e6c278850506fa 0x162409088d511b2)) (q (w 0x2dd44f18789154a 0x1fec3d98a750faa 0x1d4647288e711be 0x121c32a86851731) (w 0x14bc5cd84f1016a 0x162409088d50ea2 0x237c53a87d516ea 0x1e3c5ff88e511ce))))) (q (q (q (q (w 0x1b9c470839713d6 0x2ae05588db03be 0x2d619e833b1881 0x1b320efc3830ac1) (w 0x1692373c24b049e 0x110a3a8c5c30386 0xe7c10547a387ba 0x200601581d28f4b)) (q (w 0x2841c383f31969 0x27562c78c751972 0x30ec0bc8c350a65 0x1e043cc86fb088a) (w 0x28424f3c3ab0f1e 0x2c445e3850b02f2 0x28c43ff4b1d8756 0xf742238179010e))) (q (q (w 0x1bec4f385330a6a 0xeac3c787810f32 0x2c7424384ab17aa 0x2e1a4f3c7990df6) (w 0xf4421f4b1d8832 0x2f4425183a113a2 0x5ba251c58f07fa 0x31e429a4b9997fe)) (q (w 0x2ee61e5843e973f 0x13925eac6750cc1 0x12fc51447a58f4a 0x163c4ea84a3174a) (w 0xa341ac44a38ce6 0x1f40408665145a 0x14cc40684871a1e 0x2a943c484610fe6)))) (q (q (q (w 0x23544f589e3176e 0x100446c80650242 0x10fc22283dd07fa 0x128c58583cb07a2) (w 0x238c46d812111aa 0x13c405586730d32 0x2e62251c8e7063a 0x236c09088d513ce)) (q (w 0x2ac473831d09e2 0x7223f9c4a311c2 0xa5c15f82bd01e2 0x1d2c3a686cd0e1a) (w 0x18d422c824f06c2 0x1cdc3e28bb70d9e 0x23744f58a75071e 0x16ec169889511a6))) (q (q (w 0x234427984f50d32 0x85417888cd05f2 0x13e441982f51882 0x235c2788b910d3a) (w 0x238c46d859f0fe6 0x239c0558673063a 0x14ec29988d881e3 0x2034687844107ba)) (q (w 0x278c5db878908c2 0x238c09088d513d6 0x198433180c5090e 0x2c2c2c883cb07a2) (w 0x19cc34c84a301e2 0x13c405588db11ce 0x33ec0b740f1863a 0x235427886831602)))))) (q (q (q (q (q (w 0xfcc4df416f8242 0x5b40e2807085f3 0x21dc466803d0b4e 0x35c07d8cdd0712) (w 0xe3e27484e5191e 0x12ac2998d0f0f45 0x1d3436e838f090e 0x11242308459101a)) (q (w 0x16f446988dd1556 0x238c28084fd11be 0x2dd44f18789154a 0x2c04282883314ea) (w 0x48446a84f10d06 0x2d044cd416f82de 0xe3c0b788d8871f 0x13c407886831602))) (q (q (w 0x236c09088d5063a 0x106c32140f18156 0x5be23485cb14e2 0x2c8218ec3f3087d) (w 0x1c543fa438f88d2 0x2841c3860108d2 0x11063d284ab093e 0x13a2251c46f1701)) (q (w 0xe0461345a78956 0x1a7c33b8c9a8dbb 0x100422047a38d32 0x1c543d18ae70bae) (w 0x127c1c787a50956 0xd9c64344418f4a 0x191c35582470642 0x13c467a84690c3e)))) (q (q (q (w 0x2f842c88a2886cf 0xe041c28c890dba 0x1e9666b8b868f47 0x23443f9c9c50f31) (w 0x20cc16983691716 0x2bec293869b048e 0x7bc32443698bae 0x13c43d18b868feb)) (q (w 0xda44d4867306ce 0x2354339836711ae 0x12fc10543678242 0xda42c88b7286d3) (w 0x175c6108469070e 0x1aaa1b4c6730d32 0x31043d1c6470456 0x198c1c382a50c3e))) (q (q (w 0x1a7422085911972 0x1a642eb8c211722 0x1e8a220c3690ce6 0x20cc17a8c410c42) (w 0x2e6c22088d709f2 0xd9c34e8b9106d2 0x2ac46d88e70ce6 0xd9e09088d501e2)) (q (w 0xeac5388c2d0889 0xe1c24f820a86d3 0xe041c285288417 0x14a607789b88883) (w 0xe5a44ac39f185d 0xa9c14848dd8d06 0x21c3ff8c16937f 0x13bc25384ab11b2))))) (q (q (q (q (w 0x15ec3cc86fb02f2 0x111421f80530636 0xe1a043c12111aa 0x28430f85911972) (w 0x235404383ab0bc6 0x20ca043c6830242 0x274c06b82cf19b2 0x16441388b11178e)) (q (w 0x127c65c87250cca 0xe1c10587990cf2 0x21c22484690afa 0x1a0c1cb812111aa) (w 0x1e942538c2e810f 0x1bec0bc84ed1676 0x14c18d857b0f32 0xe041cf8445087e))) (q (q (w 0x48446a808708de 0x236c078836711ba 0x1e5434940878156 0x2ae2e886988143) (w 0x168a078c74b0fc5 0xebc22341798782 0xc6e0fe85f48417 0xeac27680bf1621)) (q (w 0x16c41ea8a0a86cf 0x174c17d869e872f 0x23761d08cf68fff 0xd620f4c1e903a5) (w 0x18c41b249c585e2 0x272439b857f0d26 0x278c53a89eb14a6 0x279e3e6863893ab)))) (q (q (q (w 0x1112580c4611442 0x123c26c43a38746 0x2e0624784d69643 0x1392573c3ff15cd) (w 0x13725c5c39f0956 0x2b625ccc5330ee6 0xc3a5dbc39f0e2a 0xe7c2724be194c6)) (q (w 0x148453c4bff894e 0xf2466b8c2e9803 0x311c3214c0b8702 0x309e53c8c178bae) (w 0x110c03281751855 0x21543f6853707ba 0x235453b8a7f0ab6 0x1bec3c480870242))) (q (q (w 0x151446c86af13c6 0x19fc34e4087810e 0x2d421086aa8243 0xf542ec8695070e) (w 0x316434d47ed898a 0x1fb432186a30c42 0x1acc47386bb11a2 0x1a8253bc6b711c6)) (q (w 0x31646208c2b8cfe 0x190c324862104c6 0x1aac12f8d10985b 0x1a72618c0b50c8e) (w 0x30c4351862118b2 0x29dc616cc2d0bb2 0x1acc47386bb11a2 0x1f0a53bc6b711c6))))))) (q (q (q (q (q (w 0x26a453b4c3181c2 0x1aac2648386986b 0x176405a8c3b883a 0x1aaa631c3d10c76) (w 0x97c05a8c410cfe 0x1a7a05ac645175a 0x318c05a862118b2 0x1aec4688a77186a)) (q (w 0x1adc47186b311ce 0x19fc34d4a7791b6 0x97c1318c591882 0x30d64d48698975b) (w 0x303262dc48f18b5 0x21dc42a880d024a 0x23440c2818d0326 0x235a606c0870d72))) (q (q (w 0x237c1c8839d1546 0x29e429a85d1090e 0x235446c85830aa6 0xdac34f439d94ee) (w 0x1bcc55e839d0b06 0x115c4708b9d0f96 0x215440683e5024a 0x6340c98c0d10ee)) (q (w 0x29dc46a88d9030a 0x1ae446886b111ce 0x3845d4439d810e 0x2334472827b11bf) (w 0x233c16988330ce6 0x33f434c834700d6 0x233e52883450d3e 0x309a1cec39d11c5)))) (q (q (q (w 0x2a8e53b8a518b06 0x176c11283711341 0x345c3008ced0c8e 0x2efc1ee88e117c6) (w 0x2e743798abd0a6e 0x21dc42a880d024a 0x64c2a98a790aae 0x1ad44688185031a)) (q (w 0x235446c8aa311ce 0x2aec1ce808714ee 0xdc60438a77073a 0x1fb41cecab1070d) (w 0x1aec46884c51816 0x1adc47186b311ce 0x11a42378b8691c3 0x238635b88e311c2))) (q (q (w 0x3162368c6d10b45 0x318c05a86a10c42 0x11a423783870cfa 0x239c47188e1185a) (w 0x1aec35986b711a2 0x215205ac371010e 0x236a0c6c18d18b6 0x29e2470c0b51802)) (q (w 0x1ac447184731816 0xdc404388e111ce 0x235a470c0b511b6 0x2364472837d031a) (w 0x236c53c837111c2 0x19cc3fe418d816a 0x238a0c6c8e1031a 0x63446886b9182e))))) (q (q (q (q (w 0x236c04388e114f2 0x4fc26d418d816a 0x1bd455e8a8f0a6e 0x13ec63280e30de6) (w 0x21dc0928bb711ae 0x6440c281931066 0x63447386b511a2 0x21c53c855b10aa)) (q (w 0x236c1b888e111b2 0x11b453c413f816a 0x236c1b8813f031b 0x2eb457d40b5816a) (w 0x1acc47386bb11a2 0x2ce43f686b711c6 0x1acc47386bb11a2 0x2d404386b711c6))) (q (q (w 0x64e2a288da827f 0x64a09fc0b5027e 0x238a1b8c8e70d66 0x1adc46888e7185a) (w 0x64c3f6c6bb0d66 0x1ff609f80b5010e 0x2352419c2f70d3d 0x11fc4068c63119e)) (q (w 0x4fc35d88d11672 0x1adc47187fd016a 0x2d23fec8db010e 0x21c1b887fd0a8a) (w 0x11bc59c4371816a 0x1adc3f688e30ffb 0x2d409f83710326 0x8b43554087810e)))) (q (q (q (w 0x4fe2c585a2816b 0x1a3a0c9c12f0a69 0x2fc0d343718e52 0x82430047ed805e) (w 0xa7405480d0901b 0x78410f81130976 0xd8c0af815d0a6a 0x270c377878106c2)) (q (w 0x2a619387990f1e 0x2a62068cd0b0a69 0xba44804113864e 0x233e193836290ab) (w 0x1022470c58f0c09 0x2842471c44708d6 0xeb44d0c4ed097a 0xba46664a77955e))) (q (w 0x4d43654aa38a0a 0x4dc3644aaf8262 0x15541c34ab18266 0x104c30945558ab2) (w 0xc8c17083608ab3 0x2ea623d8ad485c3 0x1a7a4e0c3f31381 0xee01d8baf03ee))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(26,12885680192),(29,1121515067826962569),(40,936862535503929483),(67,1425502),(70,7084265876919165763648),(80,38690090808161665171521592),(84,480499971768771389663150309937375042838554),(85,1121530463137759433),(90,134153036505261),(104,856719797112558448360435703834),(120,13761721485134651785282),(137,4722789856972705759261),(144,136903694680245),(159,108211921663782136115421254),(162,8966104026352293486731),(170,981886983952629915),(171,1013426478418354376),(183,9187564043225576104141),(188,13208332681419164295238),(198,15101206735),(201,12765570287405265018909),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(223,194620672491619),(227,1324087979945549830),(228,1324114368224616454),(233,819750800968704134),(234,1035927981128999046),(235,105562713358366),(239,1008926176990273692),(244,819752450638798982),(255,1342104577746755594),(256,1342130966025822218),(261,1040445326933213319),(262,837765199746654346),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(297,277328793864097631546246447120),(307,127008761258150),(309,1080969475564880016),(310,136903694032953),(316,16616688732438838669006218255830958086),(320,20106885878549323872915251850792763410),(321,2312442300355490579888528234397714),(328,837769598330101906),(368,11806492703664504217625),(380,1058459725644046478),(393,576512435457507354),(394,4722789871267900514333),(397,13355924648406880313355),(398,1058460275534569670),(435,1040450275608486035),(436,70730683825120790760251596),(440,62478746394127924395127306217507848288),(446,8929206035155875651785),(447,134156190711981),(455,132505379938511),(459,9150666051479267909830),(460,12027664488512367419398),(461,1067455377946534026),(462,1085495067773894856),(465,936862535436583047),(482,124523196739434889154707464),(491,118211594518678),(496,38689205319405182567202838),(502,12175328513094859710474),(503,12175328519691929477130),(506,136904298930380),(508,7933050326129072193686),(544,1117015867454570701),(587,12470404365078758055954),(588,108207753249116707321823302),(589,12470512453668838203410),(592,986406529854464202),(593,1085485721589465289),(654,123709622419609),(655,136903761952921),(660,10551947485560669921311),(679,14698479773),(682,15101132957),(684,1639371844329545772),(704,36574175471427284732674065),(709,194621209395299),(710,1067481768574460076),(712,15705358563),(713,16242229475),(714,16242262243),(723,1094493471136465043),(738,2271889873848535090615370251567138),(739,13282196222757367775272),(740,13282196226605859799080),(753,9150670557827942711496),(756,1085496717980852429),(757,94904698711896048877920306),(774,29319919509893120178651165),(776,7302553858654636807934968194465862),(777,1639371844329504812),(788,2332724719933924086383570313297926),(814,601710194387003692096840892604),(823,1675403390463148084),(824,1675405039931916340),(837,911162559004888571988586995760),(838,931043344366741608341088960596),(855,28992077918),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,963869287847886934),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,1400676665629884486),(873,1932159147697774686),(874,3547451),(875,1445688469694595098),(878,8671005660219488985293),(879,1013426478418354380),(881,3514649),(882,3547417),(883,123616834470152191827386402),(885,3416349),(886,3514653),(887,3547421),(888,3023135),(892,4722789864667407925265),(893,3547423),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(897,14499591248083033849922),(898,3187043),(899,136905506881720),(900,3186983),(903,1751932143837470730),(906,972895730972352647),(907,11437526296992653131814),(908,14315123807345938333762),(909,3383607),(910,3039543),(911,1292603468309839952),(914,3547447),(916,9150593972441799458873),(917,4722789854223926706202),(919,1058466322848465038),(922,80273610948675),(927,38689795660247138023440432),(928,3187015),(929,2028448957264014187361744988487686),(930,3219787),(931,14647165200672710262850),(932,24898437214),(933,14942313105852063088706),(934,15052993570294320398402),(935,3252597),(936,13208413748962376736809),(937,3285353),(938,3187019),(939,3318105),(941,1612413468148555846),(942,2842959),(944,846785747288966696202599587919),(945,3514703),(949,2312442308819152052944432278290450),(952,12765570287404728147999),(953,2842967),(954,4722789853673566847002),(956,3514711),(959,711649014735487006),(960,3383643),(961,2842911),(964,3514715),(966,1035908187906162790),(970,1697927434773184600),(971,1089951383434608754),(973,1080944184179867760),(975,132506990280785),(977,1099010816068944045),(978,132506923507916),(980,2332744531810993868252225357930575),(981,1116972981198831736),(982,1288077325875011610),(985,3416427),(987,32342381659918175750930474),(993,409868251980619798),(995,1121530461929537689),(996,316946806196426611263493832784),(997,2951834874649078087697),(998,3023201),(999,576512433712496696),(1000,3383667),(1001,3039591),(1002,3449203),(1007,4722762847470307696671),(1011,74961665921324614140166202),(1013,986403780672577675),(1014,116009685147786),(1016,129758144512205),(1017,1589841041568497712),(1018,1085495067505270953),(1019,1950088878576943126),(1020,4722911475605470642232),(1021,27918336094),(1022,132505849700559),(1023,1121523315305160857),(1024,819750800968704143),(1025,14161633480),(1030,1062978718233125003),(1048,684627416971264024),(1049,1121523865061171369),(1066,9150404751430072582169),(1082,826976288808761382545797021775),(1098,70730204196260227071967433),(1099,8707921672962785788108),(1101,819735405792378934),(1103,837749804301860922),(1105,8634112159971199967296),(1107,1292566082363998234),(1109,927821796849270862),(1111,123159664902239),(1113,981864992377716826),(1115,8264852994036614611039),(1117,837771247530205330),(1119,810746350761476242),(1121,11806492703664504242205),(1123,96718788480624496621101081),(1125,4722848419712927940687),(1127,11806492703664504176669),(1134,1121523315976560841),(1135,28411823044005510452027406),(1136,1094503917571096746),(1137,579421832554398342737652990090),(1229,1094495120471548102),(1230,1639370194860736556),(1231,1441253594174595132),(1232,7933050325029224628366),(1233,12322934001327489499206),(1234,196819561537603),(1235,196819561537571),(1236,1777873),(1237,113813011112078),(1238,3383655),(1239,3383583),(1240,2629919),(1241,1445707159513022486),(1242,9150621011627119288416),(1243,9150666047626010296409),(1244,1288079525166702614),(1245,708176663915671796788658708502),(1246,6420237140058287759494),(1247,851282596369686674),(1248,1058459725644292241),(1249,3547457),(1250,75262716658506217787998361),(1251,316941062212147251711515475982),(1252,3449209),(1253,3088705),(1254,8486475169637500305608),(1255,8264979067335235330075),(1256,1094503917638443206),(1257,119311441690777),(1258,316949224232501754411876884536),(1259,299615645461932319830211756057),(1260,11437373169657520209951),(1261,13872496542763753201752),(1262,8486484160886587252763),(1263,119861130018911),(1264,103366736668787293322403865),(1265,28723642462),(1266,23287824478),(1267,13023977838920633810992),(1268,576512431430483982),(1269,27717009502),(1270,132506990280809),(1271,3088695),(1272,113643749955257344559947801),(1273,38689205292379182997913622),(1274,23690477662),(1275,576514084926324816),(1276,119305602343006),(1277,36574286196931022469922886),(1278,3383611),(1279,8855148803293056737310),(1280,2028448957264014187371642338213922),(1281,4722911482202540408888),(1282,3481959),(1283,1914086473058533414),(1284,38690090862213657397018712),(1285,9150666051479267770566),(1286,1121528264047395029),(1287,119311240405195),(1288,977397681265098894),(1289,1292563883072307222),(1290,116562259992721),(1291,12987084350772745060431),(1292,4722789871266356781070),(1293,269902968788123804504984715298),(1294,8855139778499468304443),(1295,792347517355773034457530327096),(1296,12987016787982040104977),(1297,968386083359498375),(1298,10551960998558575091726),(1299,123159933337695),(1300,9003105606939157643476),(1301,1020099166546597750554042572848),(1302,1094477525801844870),(1303,1013423728900579470),(1304,118211527385238),(1305,8486466158589753508040),(1306,72846340956976084891861126),(1307,10551974489564368805902),(1308,837771247731761298),(1309,16375980203),(1310,2629947),(1311,119311240364231),(1312,105559559454784),(1313,132506923630800),(1314,12885426206),(1315,1121523864993988761),(1316,136905506832562),(1317,132506923581642),(1318,316941062212165266110024957966),(1319,1121530463808848073),(1320,136905372737744),(1321,3514721),(1322,2892097),(1323,1445725855640436816),(1324,3481935),(1325,9187577554574884929689),(1326,1008911880251514910),(1327,1008911880117297180),(1328,9187577559523492823249),(1329,2842939),(1330,3416379),(1331,2580767),(1332,1008911882130563130),(1333,1008926176184377434),(1334,864771402066083904),(1335,1008886590141939808),(1336,1040449725382910154),(1337,123709756678351),(1338,28186771550),(1339,968387729405624455),(1340,1843400),(1341,7084382990303103352984),(1342,3579091737047500030000),(1343,123709286916303),(1344,123159665033311),(1345,8301989711202151415872),(1346,117661569892447),(1347,1085491219147604166),(1348,7084382990303170535576),(1349,4464634531777360658488),(1350,1292563883072208918),(1351,3449175),(1352,2810143),(1353,28413003779752411055472662),(1354,3383639),(1355,2596448045819238029366478682644505),(1356,576512433712496688),(1357,2810191),(1358,9150548936445525671993),(1359,14698578120),(1360,9150593984536427307062),(1361,38690090776634816566099993),(1362,3514655),(1363,1121530462063755417),(1364,123709622509772),(1365,70375254507600),(1366,9150670554527931408584),(1367,123615100291544634567647238),(1368,122407096840658888262115334),(1369,136905506963634),(1370,1094504467595583658),(1371,3383631),(1372,20106703344301110340738612848971055138),(1373,16175079633),(1374,3416411),(1375,1013424825727582238),(1376,1116998271308406814),(1377,136905372803297),(1378,1121528813467664568),(1379,968388282987126926),(1380,1117010363989803073),(1381,136905507012824),(1382,136352327802993),(1383,2744607),(1384,1080959577744744497),(1385,136355549806721),(1386,132505111470256),(1387,136354475802753),(1388,62871780463815627174445190),(1389,28413003779752411055439886),(1390,113261375897695),(1391,8486484121853924925523),(1392,8486340029205837258813),(1393,8929061886975671803965),(1394,13208413754460270542886),(1395,8080606261019757658246),(1396,1035951070201561183),(1397,8633787858466026315806),(1398,8929278060856559296542),(1399,8634085096041432768608),(1400,73148646171804746002489439),(1401,8265123215508995563547),(1402,118211795427475),(1403,132505111175335),(1404,9150670557827942449320),(1405,132505715417264),(1406,72543814295617704243101838),(1407,3481969),(1408,316946806048821131826755403793),(1409,129206173802669),(1410,14228742344),(1411,1040445877024571527),(1412,7084382987553988771984),(1413,9187577558973267247304),(1414,113812742193233),(1415,1855553419583389752),(1416,1040450275608510671),(1417,132506252378321),(1418,2028404384168011861222355525255174),(1419,3416435),(1420,9150639008432972570679),(1421,1116976274834137143),(1422,14564286664),(1423,5829855740959857762334),(1424,103367400751576146292432918),(1425,72846488503903778604712080),(1426,129207784038539),(1427,11806492734451232464944),(1428,113643749955255696299327544),(1429,132506923581610),(1430,123159128031327),(1431,1058469071358771295),(1432,1008893188150911000),(1433,7084261359569871495198),(1434,1008906382693097526),(1435,13651108582383788974135),(1436,1794248),(1437,118211594494102),(1438,133606569427154),(1439,123156980547679),(1440,120410953343175),(1441,1053965468711075935),(1442,3481963),(1443,11585073225236054728730),(1444,136904835915995),(1445,1085497268072218825),(1446,132506722107441),(1447,1080983222009995329),(1448,1058466323049865370),(1449,1121528814205984976),(1450,10551974509357457203214),(1451,113643491664804369251631160),(1452,114363102478495),(1453,968388832742924438),(1454,75264635363109005894017224),(1455,9150449786876590481433),(1456,119861130149983),(1457,1040445877025054862),(1458,123159128162399),(1459,1094495120471548054),(1460,1094495120404332698),(1461,972895730905194646),(1462,1013428127551529110),(1463,14161641672),(1464,1013428127551553686),(1465,16309305557),(1466,3449191),(1467,1040449725315760270),(1468,123709756702920),(1469,133605831172309),(1470,114363102093451),(1471,968390482010407111),(1472,103367400751576146292432966),(1473,1058466322915647686),(1474,118211594215559),(1475,14564294856),(1476,118211594559638),(1477,8966090515553747280019),(1478,1121530462063894697),(1479,15101288648),(1480,136905573990569),(1481,120410617782426),(1482,1288077324264357913),(1483,1044962122311327951),(1484,28413114460223453268590614),(1485,70375254507608),(1486,10551960991959626235921),(1487,104580053358461655704100890),(1488,1094498968963268755),(1489,127007620407462),(1490,1099011915513651410),(1491,1121520016703504534),(1492,132504909906065),(1493,7505387856700126030729720984199195),(1496,1121528813870252208),(1497,2028466291749516060052333485178886),(1498,28455207006),(1500,1049453076279804105),(1501,132505111232617),(1502,7626978365443625776623451535581209),(1503,104576031423285595509874717),(1504,32342381659918175750971434),(1505,10551960980964509982742),(1506,64987548258139110620332170),(1507,1040449725517127830),(1508,62871780463815627778539664),(1509,35063091961365645899743306),(1510,10551960978765486702617),(1511,11584848044704326213661),(1512,129207784661197),(1513,129207784562893),(1514,1121529913046376658),(1515,133604756594739),(1516,576512431430516758),(1517,4722789864667407892497),(1518,130307900211400),(1519,4722789854223926640666),(1520,1562782060006162458),(1522,111225898279994892219064399),(1523,28413003779752412666126362),(1524,1085494518957400233),(1525,106390194929471083827028041),(1526,136905506963666),(1527,4722789871266356781078),(1528,15906537672),(1529,10551947485560401289245),(1530,13208413754460270772294),(1531,133605831123122),(1532,10551960996359283400718),(1533,4722789852024635015190),(1534,262473513392650549699564290058),(1535,8966104026902922125513),(1536,16711950553),(1537,68008497531913405362946182),(1538,118761685926023),(1539,113813010128967),(1540,114363102478471),(1541,8892312547557742600393),(1543,1085496717980942542),(1544,1121523315976634537),(1545,1099011914909294775),(1546,1121523315976364201),(1547,1121528812863619273),(1548,4722875442960160981071),(1549,8560329705974331457736),(1550,1040455772629418119),(1551,28412671679812289127727118),(1552,1121530463808970968),(1553,972895731106103367),(1554,1040450275608092807),(1556,14228791496),(1557,1121523865061097653),(1559,8634058125577939419334),(1560,3357640720226848071705),(1561,9187573055923462799573),(1562,136905574121681),(1563,576512433712463920),(1564,1053937981860438159),(1565,129756399468732),(1566,596758433233332617564522029112),(1567,12507189738243388162054),(1568,98967724851368),(1569,134156726722611),(1570,10551947485558790660121),(1571,136905104359640),(1572,9187573055923462873301),(1573,1121528813870252237),(1574,1121529911972421813),(1575,132506990485680),(1576,1058462474557808840),(1577,1950129011758170168),(1578,8560329705972183711912),(1579,2170475350252355934763081817276495),(1582,69521130771167260804972683),(1583,579425459663930110651060027592),(1584,1292603466162077752),(1587,118761685827607),(1588,1666466560019808338),(1590,13318846477486608433158),(1593,4722789856972705824797),(1594,9187573052624927908041),(1595,2068998919981883390543564107759622),(1596,118761685434451),(1597,13208337187768711700559),(1598,1121523315238314134),(1599,3039579),(1600,968389378673074311),(1601,8966180598543021719758),(1602,901329760518984575619112189995),(1605,136905573728345),(1606,136905572950073),(1607,972895731106177177),(1608,1638557),(1610,136903896277207),(1611,13466573562360965169186),(1614,134156593365165),(1615,576522881220722767),(1616,8929206035155875692742),(1617,1085494518957547718),(1618,1085494518957662409),(1619,1666456664482406450),(1621,1121523315976626377),(1622,1121523865061089449),(1623,8966203116541158547657),(1624,1441249196128084024),(1625,132506990485703),(1626,1094504467595583690),(1627,1044962121573015718),(1628,133605831139541),(1629,133605830860978),(1630,67963555842068352477073370509482319890),(1631,1040450275608019079),(1632,1085496717980950733),(1633,6775141880085588885621298107613254),(1634,106390195001530327535124559),(1636,13318999609771288756258),(1637,1040450275608510665),(1639,8892371093253520957623),(1640,1085494518957695191),(1641,1085496717242679497),(1642,38689205319400780762136598),(1643,132506923507913),(1645,1855553419583356976),(1647,65894353330339971014951115),(1648,16617053857906804222948496783695994914),(1649,9187559539076260004040),(1650,8929206035155875668169),(1651,8929264583050610270409),(1652,118761684885527),(1653,1666447868389384242),(1654,599235825465707448184243585225),(1656,103367400751573946060759059),(1658,136903762043084),(1660,8560329705974532849870),(1661,114907555831902),(1663,1121528814138753193),(1665,9187564043226314375342),(1666,136904768413877),(1667,247605539200120032794440384522),(1668,4722888963654916227154),(1670,7084346957107501006992),(1673,15638208711),(1674,2150183031385254387290908018622474),(1675,1085496718383653076),(1677,136905641001160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb6007800d1135 0x7a6015823b03d1 0x16da11dc0091759 0x12f43304bad8472) (w 0x2ebe2c784c7898e 0x12ba5dbc089088d 0x107c30044bd897a 0x2de2606c38717c7)) (q (w 0x38c56d4b79898a 0x1e7e303879e95b7 0x135a613c4170811 0x1a323b9c5390ee6) (w 0x1aec4f140f181e2 0x30b60f681d48d1b 0x2e8262cc3d5070d 0x198a62dc89b145a))) (q (q (w 0x191a631c2870cee 0x2df444d4c658456 0x15bc0b54c6b8176 0xe841c34c6f824a) (w 0x210a643c54d18e3 0x322616c87290a32 0xeb427689a91811 0x289a649cb2d115e)) (q (w 0x26a42724c999672 0x2cb42388c989937 0x126650284989933 0x32a61d6807d0889) (w 0x32642228083167d 0x41445b4c99965a 0x3262663c8af01fe 0x2ce44578b2d073e)))) (q (q (q (w 0x26a421f4c99944e 0x195266cc3ff199b 0xa464947d38fa6 0x326e64d8b829927) (w 0x324c45b8089167d 0x12a459688b7888e 0xb02649c8af144e 0x19a416986550e3a)) (q (w 0x324a38ec6990d3e 0x289c4578b2d1682 0x223a649ca270a76 0x2c6c11e858115f6) (w 0x145428b8a111126 0x15241cf84e509e2 0xd2459a80351672 0x22bc6498b3f06a6))) (q (q (w 0x20244438a27165a 0x90c5e445819932 0x26a41ea8a110b6e 0x32645888b390a92) (w 0x16044458bc98756 0x324e51388af165a 0x33d41c38ca5072d 0xeac59783f10b2a)) (q (w 0x129c59685811116 0x326651388af093a 0x326466ec9a914e1 0x16044458b2d115e) (w 0xeac45b4c999926 0x12a459685811116 0x33be51388af1926 0x16541c387ed04cd))))) (q (q (q (q (w 0x33bc59783f107fe 0x129c24e8c9909da 0x222c1d58a271926 0x16064578b2d0b02) (w 0x2cbe27287ed09d9 0x289c5968bc9115d 0x22bc66684e49793 0xd3c4864c93965a)) (q (w 0x2cfe15f827b167e 0x16ec34987ef0e4a 0x15a44bd84f10d5a 0x131427246ad8b02) (w 0x190c4bb47ef915e 0x1fa42f78b570c0e 0x2cfc390871b168a 0x2bc435687ef141e))) (q (q (w 0x2d0c5e48ae912f2 0xf7406b84f11936 0x2cd467a897b05be 0x2cc42778cd9198e) (w 0x2cb464983f113a6 0x15a445784e5144e 0xa40d545818b02 0x131c3338a11017a)) (q (w 0x13bc2c88cd90b02 0x2cb44578c9b09ca 0x2cb45a08bc9144e 0x2be22c0ca27115e) (w 0x2cb2356c1b904aa 0x289c2c0853b0942 0xe7c45b44a1915e 0x14ec250841d070e)))) (q (q (q (w 0x289c2c084a9093a 0x2e1a250c8af165a 0x12fc61445819726 0x1fbe1e387218a7e) (w 0x199c33082a90521 0x22de6138444915f 0xed21fcc3f90889 0x13bc2748a0f8792)) (q (w 0x2ba62538666944f 0x129c33082a90ccd 0xaa414886668553 0xd5c2504af1894e) (w 0x16e40f681d295f3 0x26842774b2d8b62 0x2cc664488f49343 0x17f259ac3a51659))) (q (q (w 0x16da1cdc6050736 0x2cec2c04b3f87aa 0xeac2dc4b4189d2 0x111c3f784429687) (w 0x2d5e1d283868fdf 0x15825e4c3ab1659 0x1962613c6ab0842 0x5c42504c2984f6)) (q (w 0x32260b984a082e3 0x2d6e2218b5b088d 0x1962242c41d0909 0x9ec15e4659962e) (w 0x2d6c2548ae69927 0x158c53b88d91682 0x5c457c8c8911b6 0x2ddc1fc8bc682e3)))))) (q (q (q (q (q (w 0x165c58a43f98756 0x2dac1c348db86f2 0xf541e584ec95cf 0x5c457c8b6496b7) (w 0xaac1b782fc82e3 0x283a1b7c69d1722 0x283e27784e9005a 0x5c6250817502e1)) (q (w 0x1286015802d0b71 0x13bc27483a50b01 0x2d961d284ec8b03 0x22561c08a311129) (w 0x5c60b88af91501 0x21924f8c4fb13e1 0x172c2d94a818aa2 0x2dae2248bba95f3))) (q (q (w 0x29e25ddc5d114f1 0x163c5b94c898742 0x16244b44c99870e 0x331e1e583b69937) (w 0x2d82666c67d0d39 0x2c525b0c9df06ae 0x57202ec05d00be 0x195a02fc1290196)) (q (w 0x175c32140cb8b12 0x17fc30e88be8253 0x2e4451c82a50632 0x33d45144cd98d3a) (w 0x198c18c86050a76 0x1a6a18cc6730cc2 0x336418c8a3918b2 0x19cc3318661018a)))) (q (q (q (w 0x180c18b82908633 0x186c3558419054e 0x187419b86aa862f 0x2e4451c82a5117e) (w 0x131c18c46038d3a 0x198406283170c06 0x181218bc6730cc6 0x1f2a18cc5ff0836)) (q (w 0x2b74043460388ae 0x2b761c884328f97 0x1f2262cc4570c71 0x13623e4c6b708a6) (w 0x1adc6624cd981de 0x2204091885e998b 0x48c4364cef920e 0x17fa679c915111e))) (q (q (w 0x1adc5f24cf78c32 0x7fc364871297cb 0x34004879699fb 0x34004889e9a03) (w 0x343bf4d0b801e 0x1a02687c00f0012 0x344635586818992 0x24006800f14d9)) (q (w 0x2140458a6c9a33 0x1e563ca86909a3b 0x16e268fc2670765 0xe4448f4d218b1e) (w 0x163c2d94d23924e 0x349e25f84ae9a4b 0x17fa694c6210d59 0x253a695c2030c3a))))) (q (q (q (q (w 0x2102696c45508c2 0x1922697c96f0a0a 0x18543224d319626 0x34d61f2842e9a67) (w 0xbf2513c4ab144d 0x19cc3554d379722 0x34ee2c488f89a73 0x2eca69ec05316d1)) (q (w 0x188a1f3c3e707be 0x41a311c6ab0842 0x221a69fc4e9180a 0x18026a0c6bb1576) (w 0x80c67b4d438c32 0x35160f7864499ef 0x164a6a3c5bd0c69 0x1d04362465f8cbe))) (q (q (w 0x352e2e586449a93 0x1884627825510ed 0xd040cc8a791a9b 0x18846a68c3b067a) (w 0x15f40548b9a9a9f 0x1aec4448873025e 0x2a42a488848153 0x11ec0b88887070e)) (q (w 0x214443e8d4f0902 0xcdc1a0833d10f6 0x18842248d4d1876 0x19fc19a86aa8153) (w 0x8742068ce0866b 0xd842be85a50bde 0x1e3c5028b4506ca 0x27ac5da85031386)))) (q (q (q (w 0x20b435d8b9b0d5e 0xb4c17982f510fa 0x21cc631869d15da 0x5c4149888910fe) (w 0x196a631c88d0aee 0x16ec6314d4d8faa 0x308444585910d32 0x14bc2b084b3098a)) (q (w 0x221a631c1590aee 0x22144288c6314f2 0x19242eb8b391922 0x185430384210cfe) (w 0x18ec61a4c63866a 0x354635d8b9a9a9f 0x15ea6a9c57702e2 0xbcc43e86bb0fe6))) (q (q (w 0x1a6434d84f105a6 0x1fce33f857702e2 0x221c53c85210d31 0x318c123863d0fe6) (w 0x1fce33f83351a9e 0x192435181ef0d41 0x1484631c5d90c86 0x2afe3128a79157e)) (q (w 0x21f43258d4119f5 0x1a7c35182f703de 0x221c0b885d91722 0x17643fa4cfb957e) (w 0x190a6a7c9a91a83 0x26a46a7869b0d46 0x195a67dc5d919f6 0x343a3a4caed0e92))))))) (q (q (q (q (q (q (w 0x1fce3f98aed99f6 0x21e4445827b0e91 0x16540f582ef0b66 0x19a42ec8cff0d3e) (w 0x1fcc43d86731122 0x1aec419887c8e93 0x15dc0b885d90e92 0x19f45c847499722)) (q (w 0x1d2455f88869067 0x2afe33f86988e93 0x33c1df84f90ed5 0x15f42bd827b082a) (w 0x64c02f815f02ba 0x1e043758a53061a 0x1cdc39c873d13fa 0x2144193812f06c2))) (q (q (w 0x1aec59c8c91110a 0x21e453c8171110e 0xbd4176887d105a 0x222443f82d305e6) (w 0x18543554cfb8bae 0x2afc67d869c9a9f 0x21ec3a48d0f0cfe 0x354443e47498fe6)) (q (w 0xe1c30f86ab0676 0x29e40b88887098a 0x17642eb86951a1e 0x190a3f9c74909e2) (w 0x354c4434abf8d52 0x21f4278861f07ea 0x1aac33f869b05e6 0x2bb44d4867f157e)))) (q (q (q (w 0x31ca3a4c7f30e92 0xf9444247f385d2 0x2bb61f28536957f 0x168a639c47f070d) (w 0x1c1da47d38fa6 0xc5a1dac4b11942 0x2742258c58f1826 0x221a609c3d50792)) (q (w 0xb7c4d1882d0a26 0x21e45da8a0314b2 0xfec2b6877f051a 0x2f4465a888507ba) (w 0x13c444986b10c36 0x163c33386610cd2 0xfcc30d8cb487f7 0x35462e985b299f7))) (q (q (w 0x32661d08cfb1931 0x1fa408e8b1f0d1d 0x15b420389eb07f6 0x326444083890a5e) (w 0x1ac42c786610cd2 0x160444243fb9126 0x7dc1d9888f07f6 0x99c2dd85cf03ea)) (q (w 0x343c10681cb0b66 0xfee02c8c990b1e 0xf2c1d985811905 0xfec0dc820318aa) (w 0x30405b80bd10f2 0x1c0628289051a 0x2de2fc8c990b1e 0xfee64c85f91905))))) (q (q (q (q (w 0xfdc2c0cb7b070d 0x1dfc1d483fb163f 0x2de02c858f016e 0xea4641858f163d) (w 0x17e464c80b7145a 0x1c25740b780b2 0x12ac3bf43fb8766 0xfdc1fd4a2d8762)) (q (w 0x12b43bf43fb870e 0xfec1c083a9112e 0x2dc3338bf7145a 0x32642c785f900b2) (w 0x12b4201877e816f 0xea459e8cdf07f7 0x17fc64c8383074a 0x28b62c780b70632))) (q (q (w 0x163c05b83190b02 0x1465c83b28b03 0x28b41c38581080e 0x32642c780b70632) (w 0x2f742c78cb8816f 0x3c22c0c0b7196a 0x1fa43198451089a 0x135c3bb8a9515fe)) (q (w 0x130c08e882d09f6 0x198435881f5090e 0x185433c888f0bca 0xc45ee84b3175e) (w 0x306c1d985bb004e 0x22142b685811106 0x163c326888910fe 0x224c64c88810712)))) (q (q (q (w 0x9e05b8cb50c0e 0x2dc65a8b7b17b9 0x32ea013c0270b1e 0x82443b40f1850a) (w 0xece2c780b70c0a 0x2a5a261c4ad1679 0x2e408e882d09f6 0xa3c33384870fda)) (q (w 0x7340e588790736 0x223c68786b103d6 0x32d411486150cf6 0x28a4334858f0c0a) (w 0x2a141d9877f0986 0xea41e682671106 0x9c1c183c9074a 0x163c44980b7196a))) (q (q (w 0xa1418b40279932 0x28ec55a40b78cc6 0xa1460a8d0f0c3a 0x163c33983170cc6) (w 0x343a013c027039b 0x8241038b2d01e2 0x163c2dc81ed000a 0x832103c02713a2)) (q (w 0x314143877f03a2 0x6f433d86610cc6 0x81c013858f0b72 0x2a60548646840f) (w 0x81c687820310ed 0x27442c785b903da 0x1f943374207804e 0x115c0518808850b)))))) (q (q (q (q (q (w 0x1f1431a8633048e 0x2214440856d13d6 0xfec5928401009a 0x198443b81d10efe) (w 0x1ac41e883d90cf6 0x224c44785e51a1e 0x16ec0e686150c3a 0x9c4e885b903da)) (q (w 0x81c2ff86070c0a 0x187468741cd8b1e 0x16e40f682890753 0x81c2ff802713a2) (w 0xea20e6c1cd0b1e 0x17fc0e686630cf6 0x27442dc81ed040e 0x13b2013c58f004e))) (q (q (w 0xff422141cd85a2 0x11d40418442840f 0x1aec16c8c3685a3 0x16245038bb48753) (w 0xfee2478b988767 0x1792261c48f0325 0x13ec421458187a2 0x13e44bd487789ee)) (q (w 0x20fa43bc877109e 0x20b2503c9570a0a 0x281c4b04a2d8a0a 0xf2c4e6487790ee) (w 0x1e240c94a0789ca 0x3ec4414a85890e 0x2a5e0138890952b 0x2c7e1c084091355)))) (q (q (q (w 0x2cf647e845311dd 0x2d825bcc50f16f1 0x8b42c64b61899a 0x1dc62b787708b1b) (w 0x4a245fc00f117d 0x15cc66c4b9988de 0x2c862b58b2097bb 0x2efa60ac2031a85)) (q (w 0x15b443a4bbf8ada 0x2e762ba8b9c90eb 0x289264cc3cf19c9 0x15b43b04a258ade) (w 0x33662b98cf08ec3 0x2fe2605c3cf1815 0xd6c5984bf98ae6 0x1a362b4868c9663))) (q (q (w 0x236a3e4c5670f91 0x1adc50b48db834a 0x337e35d8360942f 0x34523b5c3770ed5) (w 0x68467e4ce586ea 0x28263588a0899e3 0x30625e0c56d1781 0x1acc5514c198d6e)) (q (w 0x1dce2b587729547 0x2b6a55cc5991571 0x2b4c3f34adb8ae6 0x315e2b88c568fcf) (w 0x331261ec6b51879 0x1ad45de4cc58ace 0x15962b289e0977b 0xdf24f0c56b1701))))) (q (q (q (q (w 0x159c50b4b818a2a 0x30662b38c18942f 0x33b2465c56d1195 0x15ac1fd4ced8702) (w 0x1ea62b887a887f7 0x1b0e36186db00e1 0x15e02b853d0811 0x54236dc0291901)) (q (w 0x34c20a8c005000e 0x16242d24c8184ba 0x33f61fe87ee99f7 0xce01985af1859) (w 0x1afa2d7c417080d 0xf743b94d1580b2 0x17923b9c4430712 0xbaa6a1c5b304ce))) (q (q (w 0x8ca175c6fd0e4e 0x16410642338406 0x71a393c5ff0bfa 0x33242e34d538e16) (w 0x207422b89468b8f 0x23c044877e9993 0x130e2618a409aab 0x1fba2dccd1f0b71)) (q (w 0x2c844ab4d1f87fe 0x17d26abc97912c6 0x18840544d5987ca 0x356e05d81528153) (w 0x20b2030c42500c1 0x123c32a4425952a 0x35763408c9c952b 0x24006800f0359)))) (q (q (q (w 0x358600781a69abf 0x2ee2399c7010e65 0x1a3a5dcc5e107a2 0x23c1054d638b7a) (w 0x359625386608417 0x1faa6b3c4a71809 0x1b9c3a647eb8806 0x19f4262869c9ad3)) (q (w 0xf441e7869e9ad7 0x35be37e8d529adb 0x223262bc48f18ad 0x9ec15f4d718196) (w 0x35d60ba84449ae7 0x5c26bbc54502e1 0x240084d798b0a 0x28626bdc00f001a))) (q (q (w 0x240d44a1980d6 0x244554d7d801e 0x1912455c00f001a 0x1922352c69b0d4a) (w 0x191a6bfc69f1352 0x360e30f8d819876 0xe1a6c2c67d070e 0x3614355861f1ad6)) (q (w 0x218a6bfcd7f0bae 0x5ac5128d858246 0x315e2c48c569b0f 0x35fa62ac5cb18a9) (w 0xd246204d7f86da 0x36266bf833b067a 0x98c6bf85d90d49 0x19cc34d42639b12)))))))) (q (q (q (q (q (q (q (w 0x251c1f289628d4b 0x362623d83869aff 0x1aaa6c2c1391b09 0xdac1314d8b8d2e) (w 0xdae1f287c284c7 0x20fa199c3330d55 0x2aaa6c6c0ef01c2 0x245374d8f8d66)) (q (w 0x21426c8c00d001e 0x22026c9c12f0272 0x21626cac56d0ade 0x38c4784d97824a) (w 0x1e326cccd8d106a 0x366e006800f0012 0x1922680c00f1a01 0x129c5a04d9d88ee))) (q (q (w 0xf2c1ea899a9b3f 0xf1c1e7899a9b43 0x6ac1ff8a069b47 0x266c33285ab017a) (w 0x2c742648b731ace 0x367c5b48da1070e 0x307a6d0c4a71726 0x3bc1604c1f8aea)) (q (w 0x369e0918bcc9b4b 0x8026d4c2d906c1 0x36ae185830d008e 0x16740ee829f0361) (w 0xbd417681069b5b 0x2b5a6d7c00b000a 0x123c6144db18cfe 0x322e3348c8a9853)))) (q (q (q (w 0x10c41c883e5130d 0x1ad44cb4db38866 0xb6c61b4db58d72 0xbd417d88aa986f) (w 0xa2e14586649b6f 0x337a6dccbe10a6d 0x1b9c3f24dbb9386 0x36fe20186049b7b)) (q (w 0x30725f5c50117d5 0x61c40c4c1d83a2 0x370e00e81c89b83 0x11126e2c083040d) (w 0x1f45834dc780ca 0x1b1438481c880fb 0x37265a285f0960f 0x1af26e5c3ff0fd9))) (q (q (w 0x172c34d4dcd826a 0x15a454e87ce9b9f 0x374e292869c9ba3 0x191a6a8c1cb1aa1) (w 0x15a43e74dd58902 0x37661f986009baf 0xfdc3004ddb8c2e 0x94462c4ddd8c2e)) (q (w 0x199c5fb84ae98b3 0x378607586bc9bbf 0x1b1a6f1c1f90489 0x34ca6f2c33f0682) (w 0x30dc4b04de78b9e 0x7c40f786a51bd3 0x7c612386bb1bca 0x34c15782f51bd1))))) (q (q (q (q (w 0x95412b86c70cf6 0x108428f40d3848e 0x2a74339869d1a72 0x118452b836505a6) (w 0x91c0f880d312ba 0x34e48f86bb11e2 0xc8c0f8c4591ad1 0x30dc6eb8d8f09fa)) (q (w 0x258454e86691406 0x25644998d390d56 0x247c35c88f1115a 0x19ee3c18bbe855f) (w 0x2fea52bc6731ba1 0x26c466f4dd18606 0xb640b889571b4e 0x34c40c4de5864e))) (q (q (w 0x6240c3817112ae 0x20660328de281a7 0x14d42438a570cc9 0x255409c89df13ca) (w 0x295e48f86bb1106 0x37a633284870625 0x1a8c62782af12b9 0x255c09c86bb1bd2)) (q (w 0x156c4aa89df0772 0x34c0b085511922 0x34e441891f1212 0x15ec2438a4910ed) (w 0x26bc55e878f0a6a 0x4e44dc86bb0de6 0x156c4aa89df12ae 0x24240698d990aa2)))) (q (q (q (w 0x1d0a069c883123e 0x3ac01f84bb082a 0x5742be857b01ce 0x294c5e1816b02be) (w 0x1ce439e89af0dd6 0x1a720b0c1230e6e 0xd841698a9d0a4e 0x295c59c83b902c2)) (q (w 0x24cc0b889570d76 0x220c47888ad12b2 0x2572157c91f064e 0x1ad435c8961149e) (w 0x25544ef819313ca 0xabc53c85450a46 0xabe48f8665090e 0x24cc0b8816112ad))) (q (q (w 0x27aa0b0c8ad12b2 0xf0c0b0854513be 0x1cdc39d89c90d1e 0x2a7435a8a8b06c2) (w 0xabc334867312c2 0x2184193888311e2 0x58648f890901a6 0x64c20880cf0ed5)) (q (w 0x2af40af815d00be 0x26e43e186f30dd6 0x15141dc895513be 0x20fc6cc8de514f2) (w 0x2184193812302c2 0x24244ac864d01a6 0x34e441891f11e2 0x1b120b0c4b70ce1)))))) (q (q (q (q (q (w 0x6240b842af8e12 0x9ec069895e8823 0x34e478890904e2 0x105609188a71b4d) (w 0x1d0a25dc66919d5 0x11439cc4b5081a 0x15ec2be80e701d6 0x26e451287710a6a)) (q (w 0x1cb4552878914a6 0x255c09c86bb061a 0x32442ad89550772 0x256449984110aa2) (w 0x1b5a208c883115a 0x30ac36346d78246 0x149412a82570bae 0x2a744ab895d14f2))) (q (q (w 0xd7c35d86b905a6 0x1b1e48f824706c6 0x39c075803f0d79 0xfe0918bc302d6) (w 0x21de0b8854513bd 0x57c10f803f0d89 0xc3439686ed154a 0xd8c1b082d705aa)) (q (w 0x23c445689591266 0x34c201fc123123e 0x29e40afc5530bae 0x255c4b0895d043f) (w 0xfc35d86b50d72 0x104443086d70d8e 0x21dc441891f11e2 0x3ac0218738807f)))) (q (q (q (w 0x14d42bd857d01ce 0x5a40b583110ee2 0x26bc4fe878114a6 0x104609c87370e7a) (w 0x1141888a630ee1 0x39c07586bd0086 0x1b1e09c816902d6 0x14d42bd848d0a0d)) (q (w 0x1bcc4d78abd0f1e 0x1d5c383895f0d8e 0xb5c29386c50362 0x24cc1698a9d05b6) (w 0x42c47888ad12b2 0x247c35d81390772 0x1b141268dc08217 0x22b44ac89330d8e))) (q (q (w 0x9341f284628d8f 0x6c437387670402 0x1d2c3a687030e26 0x15f402584b5081a) (w 0xc443b885350af6 0x26bc5328abd0f1e 0x42c1b286c70de6 0x255c09c86bb0822)) (q (w 0x32442ad89550772 0xc9c19188610aa2 0x2564499803f064a 0x220c48f88f1115a) (w 0x12d4670403f90ee 0x14d415d857b064a 0x36a41708365081a 0x335455e86cf0f1e))))) (q (q (q (q (w 0x1bcc37a89af0822 0x4e44dc87c30d76 0x156c4aa83b912ae 0x256449985511922) (w 0x1052085c2d9115a 0x36640858861064e 0x34c43b803f107e 0x220c48f88f11212)) (q (w 0x34e13d872a807f 0x2d1a01fc357007d 0x363a085c73713fa 0x311c62742bb88a6) (w 0x110a208c5d715f6 0xfa20ac9ab090a 0xef42e4403f8692 0x1a7a1dec5a50b52))) (q (q (w 0x2bec5f844638ba2 0x4c46e644858c8e 0x3782363c6c50b93 0x187c1c346d781ce) (w 0x195c0b0865a8ddb 0x1c143f281bf02c3 0xc5a0dfc6c50d9a 0xfc46b47398b1e)) (q (w 0x1d5e5d18b4a807f 0x15246c447679922 0x20fe30a8647189e 0x191a430c0c50521) (w 0x366444148a78c2a 0x22b655d88a69107 0xa1636684b90509 0x1922242c4c50909)))) (q (q (q (w 0x1aec6eb48f188e6 0x2c9402a87ee92c3 0x1df42834a578c0a 0x8b430045078e06) (w 0x11ec639477d844a 0xfc1a988d688f7 0xab415586aa94c7 0x2a762c4865a9517)) (q (w 0x1c1c35283d51921 0x2fc62c780f09747 0x19ba615c47f1695 0x19be34786930972) (w 0x184a639cc970c25 0x11fc3244c97881e 0x19fc3114ce18b9a 0x36266158c9099d7))) (q (q (w 0xbc42e885270d3d 0x37361aa89de9b83 0xd825d0c28d1741 0xb6c42b4dd785b6) (w 0x37960358bf89bc3 0x37a611d85d911f9 0x37ae1b9837709b9 0xb5c6f6c24d06c9)) (q (w 0x3bc50987ac9bdf 0xcbe399832e9be3 0xb543624733852e 0x37d62ee869e9be7) (w 0x8ac6a54df7870e 0x172c47e422f845e 0x114c4124df991f2 0x16da696cd2d102e))))))) (q (q (q (q (q (q (w 0x91c54c4dfb8ba6 0x37fe0c3881c9bfb 0x1a6c26283d50a55 0x994324452b8d3a) (w 0x20d2700c4770bb2 0x20e242acb1b10aa 0x20b25afcb1b16be 0x380e2668d9901ca)) (q (w 0x1a726bec00d1af9 0x28a2702c67f05ea 0x186c6ec4e078ce6 0x1e2426885349bb3) (w 0x98413288be9c13 0x38361c489e09c17 0x2e6c4f18e0917b1 0x20a416d880e9c13))) (q (q (w 0x384616d87ce9c1f 0x1f3650b87cd17c9 0x279e22989e7142d 0x384e436812512d5) (w 0x31ba70ac6bd0f75 0xcac366467b8cf6 0x38661b0874d1c2f 0x384643c8e111125)) (q (w 0x255e4ab86bb123d 0x1caa704c1391c11 0x4bc42f4e1b84e2 0x172c34f4e1d928a) (w 0x255407788f29c3f 0x388e5528c6e9c43 0x2aac55e840d0a6d 0x1c0a94e258ff6)))) (q (q (q (w 0xc846fe4153800a 0x389e09c88e89bfb 0x34e2079c6e101e5 0x307a370c61d0682) (w 0x32c2714c37306ea 0x1da42324cb18e6e 0x14dc314853488cb 0xbd433b869c8ed3)) (q (w 0xb6c27b86929c57 0xe442d44e2d8d76 0x38c602186c89c5f 0x254a6f0cde110e1) (w 0x1a6a719c8ef05b6 0x342a71ac2fb0ba6 0x1e6a71bc341067e 0x38e60068009001e))) (q (q (w 0x38ee13d848f0cb5 0x28e2089c6bb0225 0x38f63308663018a 0x38fe09d813d0d91) (w 0x34626fbca0d1bed 0x122c3a14e4185f6 0x390e2788e0c8917 0x391609b83eb0a71)) (q (w 0x2162723c2251af9 0x2462724c913177e 0x358e48889151ac6 0x392e19e833b1abd) (w 0x34626efc8bf1bbd 0x357c6ef4e4d867e 0x244594ddf801e 0x254a727c00f001a))))) (q (q (q (q (w 0x2462728c83d0a0a 0x2f0a729c8370a0a 0x114c4db4e5581c6 0x15dc2bd857d1ca2) (w 0x2bb24fac9f51ca3 0xe6a72bc16b0f06 0x22fc5594e5987fa 0x397630a87269cb7)) (q (w 0x397e5908a911371 0x14b2730c39709d9 0x4140d64e63870a 0xeac7304e6581fe) (w 0x339c6e58a709cc3 0xe5c50585811622 0x282e6a183ab172e 0x35826a1c3ab09d9))) (q (q (w 0x188a6b0c00d0012 0xcf41bf40b5816a 0x372e2de87f886ff 0x30ba733c3db070d) (w 0xeac53886470836 0x2164092890a9cd3 0x2f0c4dc88629cd7 0x212c27c895c9cdb)) (q (w 0x201c230886c9cdf 0x15e20c80569ce3 0x3552030c23100c1 0x67c6d642318122) (w 0x36b61588e029aab 0x2b7219cc3391c6d 0x15b469a45718ae2 0x316635c8c5895bb)))) (q (q (q (w 0x2f0a2b1c5630325 0x15bc7224d358ad2 0x159e2b38bea9c07 0x171a5f5c6b11a8d) (w 0x6f46ae45c78b32 0x341e0d08d069a8f 0x31ca2b9c57317cd 0x15a466a4be78b36)) (q (w 0x2c0635b8b008ad3 0x9e22b5c56b1b65 0xd426142798346 0x130e2ba86f8806b) (w 0x2bb22b3c6b30acd 0x1adc4f346f98ada 0x2bb635a8c3693cf 0x28623b4c56d0ed1))) (q (q (w 0x11542b84a198ada 0x31ce1148d7c986f 0x24ca66aca590ae1 0x4bc4b34d5d9bd6) (w 0x13dc4864db390d2 0x28448649099212 0xe2463340a19232 0x391611b84429c6f)) (q (w 0x310c0c94e738c02 0x39d64fe8781061a 0x129c2a18aa91399 0x39840f68a0a8a87) (w 0xe1a505cb971686 0x13c463c4ccb9996 0x357c45f86629cc3 0x1bc45ce4e7786fe)))))) (q (q (q (q (q (w 0x257427b89768de3 0x242448c4e79932e 0x364c6c288849213 0x39f609786f89cf7) (w 0x2a7a73fc4c90cc9 0x2fbc4a24a9f873e 0x121c1f04e81920e 0x61c42343e18a7e)) (q (w 0x13dc2748a629d07 0xd4c0434e8589e2 0x394c4dc8d2e9d0f 0x3a2606b80fb105a) (w 0x36fa6decdbd0cdd 0x2f642124dbf8412 0x127c332442581ae 0x3a360c388249d17))) (q (q (w 0x38c24cfc321133d 0x5ac718c1b1002e 0x2a9417182e7042e 0x2f64089896117be) (w 0x35a2747c32713c6 0x1cac22e84b5052a 0x158c1b08b9b1c4a 0xc9c089812f1556)) (q (w 0x278c3c489eb0e6e 0x3a462a888709ad3 0x14d2749c1871051 0x278c3c48b9b1cc2) (w 0x2ce2730cbd901ae 0x3a5627484ef0792 0x68e0d181a50cb5 0x2132028c05900a1)))) (q (q (q (w 0x123c54e4e97830e 0x240c5f7887c953b 0x3a260818e889d33 0xe1a6f6c2e71bd9) (w 0x89c6a34e9b955a 0x2caa72ece5d1656 0x178a74ec1ad0352 0x30bc21f83810836)) (q (w 0xe142348e9a8837 0x1ab630c86ac9d3f 0x2472750c1871035 0xe3c21f4ea39a46) (w 0x3a147448a629d4b 0xd0a742c4f70a0a 0x30c3334e898556 0x18543004ea78182))) (q (q (w 0x3a6c5ad8a429d53 0x3ab62c48d589d57 0x124c2454eaf923a 0x3ac607f8d9e8917) (w 0x2e0a759c35510ed 0x2512390c3fd0e42 0x15d66ca88850aea 0x1df41064d9586aa)) (q (w 0x29e275ac6470c02 0x15d475bc17116da 0xd5475981051aee 0x3ace1c08a78820b) (w 0x15be3bf856f1165 0x3a2a75cca7f087d 0x14c22246798cf2 0x29e41cf843f1d17))))) (q (q (q (q (w 0x5c4167867914fe 0x41407f856f0aea 0x3fe6bb8dcd0206 0x5c424f84e31d71) (w 0x127c53f84e31d16 0x19d45ae410582e2 0x3ae653c8170859f 0x35dc6e680ff1d6d)) (q (w 0xdf207fcd771b2a 0x373653c8d958a1e 0x21dc6bb8eb78aea 0x3fe1aa817101fe) (w 0x41627281050add 0x2d0a2b7c4011d39 0xeac1b38b2f035a 0x23542b688d886cf))) (q (q (w 0x21de24e8a7e8adb 0x2aa246cc49f1621 0x62c4284ebb87e2 0x220e6d688829d7b) (w 0x2bdc11c802503a5 0x173432485b707b6 0x29c420c8368804b 0x5c475b89de9d7f)) (q (w 0xe7c53c4eb79aee 0x2db438a81049d83 0x3ae4287839f1716 0x15d44ef8eb702e2) (w 0x4160b885851aee 0x1af20b8c1190e0d 0x169a2bac1270256 0xd4401f45a781fa)))) (q (q (q (w 0x15b207fc10501fe 0x35d22b6c10506ae 0x3ae4082856d073e 0x3fe6bb8b6101fe) (w 0x198a082cb571335 0x15b634e8b9114f6 0x20444838c591229 0x203c62c88fc93bf)) (q (w 0x172c67c4a7b91de 0x3fe6bc80fe96c3 0x12fc2648b1116b9 0xf1c2724cf98a22) (w 0x35e630a88969aef 0x10125afcb5f11d5 0x3fc70844058832 0xb401484ec9d6f))) (q (q (w 0x27a4035881a9d73 0x2232761c0ff17de 0x3b1644288811196 0x3a0607f8ec31d01) (w 0x3b0e07f81390a69 0x121c763c9b90f06 0x30c44434ec981ae 0x23d44ba88431afe)) (q (w 0x3b2e07f89e29863 0x327c4b54ecd94a6 0x3b3e07f8b9a993f 0x3b4651287830ee1) (w 0x3fc6d480e11365 0x36a633b8c209367 0x1f2a769c4871195 0x1c7c5ce47cb84ba))))))))) (q (q (q (q (q (q (q (q (w 0x2b5238fc0ff08aa 0x3fc7304ad5883a 0x10745564ed58272 0x10643be8ad4955b) (w 0x32b62ec8cac9daf 0x21a762cec31d89 0x2f445d4ed98692 0x2d6c7648a069db7)) (q (w 0x3b7606b8ec69d93 0x198276fc1871079 0x2aaa770c6990b56 0x3b842724ee381fe) (w 0x2514229896a9dc3 0x3b9e2788ece9dcb 0x3fc465819310d5 0x3ba607f87fb157a))) (q (q (w 0x3fc775c357010d 0x16dc0e680249ddb 0x2e7a777c5cd074a 0x3a043fd80d7157a) (w 0xbfc4a28e1d1102 0x1fcc41e4b9f81fe 0x3fc48e895310be 0x13a406b8e6c8fe7)) (q (w 0x3ba437c8487111a 0x2a943fd8abd1b26 0x218a774c0ff13c6 0x25bc4208921118e) (w 0x3fc35789c31dd2 0x36145ce48c78fe6 0x3ba455288851036 0x63c5cf80ff13c6)))) (q (q (q (w 0x231e2ad8eed118e 0x2e7e48e86b512a5 0x2482778c0ff010d 0x24aa779c96f0d6a) (w 0x288a566cacd1b6a 0x12ac0d58a23874e 0x8f4330866300b6 0x18c0ca86a3046a)) (q (w 0x34a464086431a62 0x2b042c88ec91de2 0x2c4c7768eef02aa 0x29e44638ef3159a) (w 0xbfc2ab85530ab6 0x3fc4f5405b880a 0x6ae1938dd680c7 0x3fc4b18d2f1735))) (q (q (w 0x217c6b4894e880b 0x39f443248c7923a 0x258c15d896a9b6b 0x285c4b542bb92de) (w 0x39f60bd8e509baf 0x2b5c4a38e611101 0x2b5c77480ff1b26 0x158470d86789cc3)) (q (w 0x1c7c40d87cb1752 0x258c44283271b0a 0x39844a2892110c6 0x3bb402d80ff15ae) (w 0x24c445488c68e3f 0x3fc56b89471292 0x1f2c56b8ee88f97 0x251464f89628f97))))) (q (q (q (q (w 0x16c56b871f0f96 0x221a38fc0ff1dda 0x1f2e4ba8d7f0ee2 0x199a463ceef1921) (w 0x2ea627488af017a 0x2ea406b8e851375 0x1644762848709d2 0x2aac5cd8449118e)) (q (w 0x278c55e8aa50f96 0x16c56b82ff0ff6 0x231e07f871f1dda 0x2aac69784551d41) (w 0x258c64fc0ff1736 0x16c56b88c7128a 0x16445d448c78e3e 0x121c2748ccb01f6))) (q (q (w 0x294c3e58e511d8a 0xbfc3fd89e3157a 0x2b5c2ae855f01fe 0x231c38f8eed00b6) (w 0x3ec15d894481f7 0x16e07f805b118e 0x22043b580af1785 0x3ee07f894910be)) (q (w 0x1be42148d871119 0x38941df84b501f6 0x3b1429b857d0af6 0x2af45528a530f96) (w 0x3fc6c987fb13c6 0x3fc546816881f7 0x3fc4f287ca8577 0x1f2e12e8ce08e3f)))) (q (q (q (w 0x3a3c5ec80ad0e55 0x231e6c280ff064e 0xd5c1c383551669 0x163c61284211972) (w 0x3443f949e59906 0xa02068c0ff1c3a 0x3b74276428185b6 0x9c66583a5090e)) (q (w 0xd841748424804f 0x214444983271c22 0x13a406b8e9917de 0x2af44e18535090e) (w 0xbfc26687fb0d5e 0x3bb4212c0ff1b26 0x29e42e68ec88fe7 0x2b3456085531a2e))) (q (q (w 0x16c77687f315ae 0x32e401383868fe7 0x9e641858f0842 0x19ba546c615189d) (w 0x26d46de466f8fca 0xc8c1238a8d12ee 0x22d44b8836106ca 0x5ec4214b3592f6)) (q (w 0x270c3f48b3505d2 0x19344f286af13d6 0x248c4bd8ad700b6 0x157c2ad855d070e) (w 0x31e47614b3581fe 0x1fec5ec8abd01ae 0x2b5c59a88870272 0x1fce07f87f30ab6)))))) (q (q (q (q (q (w 0x163c2108cb90ac1 0xa741404b359906 0x2b410b815d06c2 0x2f7c54c86eb1386) (w 0x1fec3578bd90e56 0x22146c280ff064e 0x3bcc2ad88631dda 0x25944b7892112c6)) (q (w 0x21b2140c64d0fe6 0x3440c98a171d36 0x1fec4f18abd14a6 0x121c25f8561083a) (w 0x3fc2bb8ad7139a 0x77e1c081de81a3 0x3dc5298eab1bad 0x2a8c1b088410e7a))) (q (q (w 0x218c479832705b6 0x3444a2896f1242 0x158420e8ad706aa 0x2cd40ef89cd097e) (w 0x3fc140857700b6 0x218c463888481a3 0x2594458896f1242 0x2b5c0688425126a)) (q (w 0x1972068c2810aee 0x18546698a8d1bfa 0x294c73e829d81fe 0x157c2bb8ad713c6) (w 0x3dc755442581fe 0x114c282892b1072 0x1094224891d125e 0x15dc56b8b9b1556)))) (q (q (q (w 0x324407f89e50aba 0x1096068828100b6 0x1e6406b87f711e5 0x9c427681c1039a) (w 0x198c1d28267142e 0x1a8c4a28c9112d6 0x320c2c780270c2a 0x290c764887c804f)) (q (w 0x114c447429d853a 0xa7476a86eb9102 0xa7607f8aab0892 0x25123f9c2e30d89) (w 0x2b5c648829d193e 0x1094013855f0aee 0x9e02d828101a2 0x16e07f831510c9))) (q (q (w 0x5c433182c70ad9 0x29e42e88b5b0b22 0x34633986990e0e 0x13b415580f705f9) (w 0x2acc33c85ab184e 0x1a6438383551472 0x3de2d386731722 0x16441aa8a390cc5)) (q (w 0x1c1c33985a701ee 0x16ac08c84ec81ef 0x65c1788a391566 0x1a643838ee10956) (w 0x9c06880f70ce6 0xbc40cb428185fe 0x273433184ab1472 0x19cc38382810b22))))) (q (q (q (q (w 0x9c06881df01ee 0x12ac45d40f785fe 0x2d6c2c88a070cc6 0xbfc07b8c910ba2) (w 0x9c33986990e0e 0x65e33984b081ef 0x1e2c19386b918a5 0x14d4428887d111e)) (q (w 0xa0607f8d931d8e 0xc9c35c8c611785 0x2484431896b110a 0x2d6c06b81730502) (w 0x19cc34c8a790bae 0xa0607f870705a6 0x200c1558b030685 0xbfc14081df184e))) (q (q (w 0x12fc24387070ce6 0x1adc35d892a8503 0x258c7638886858f 0xa76163829c862b) (w 0xd4c1b08dd111e5 0x21c2b487991386 0x25ac4428453142e 0xb1c14e89451242)) (q (w 0x3fc06b82d3062a 0x32442eb8b5b02e6 0x121c140855b0abe 0x1c1c07b8197140e) (w 0x3b6401386730d32 0x3fc76c402781fe 0x2ea4665859081ef 0x197466983868503)))) (q (q (q (w 0x30ec2f1429d8c2a 0x10966c9830c862b 0x3ea258c50f14f1 0xb6c61e40fb95ae) (w 0x3ec4b7892111e6 0xd5c1a98e9b1906 0x77c4d484f10c9a 0x3ee26285610842)) (q (w 0x21a287cad713f1 0x9c25884cd01f6 0x2cd455640fb81fe 0x3bac38f45a783be) (w 0x3ec2ad8ad701fe 0x3fc2ad850e8cbb 0x143e07d80270cba 0x143c202c9d30809))) (q (q (w 0x156c2af8ad70f4a 0x251a07dc02701f6 0x12c455e89751b6a 0x143e01380ff0ff6) (w 0x143a32eca1d1255 0x3ec56684f11d9e 0x2f5c395450f804e 0x4bc19384871412)) (q (w 0x21944bb805b12e6 0x3fc566897b1246 0x13c42878b351d9e 0x9c25880fb159a) (w 0xb6c1a988f280b7 0x1e6404389c306c2 0x258c43183270af6 0x12c402d896f1242))))))) (q (q (q (q (q (q (w 0x3ec566802709e2 0x2fec47a405b81fe 0x199406b810304e2 0x280c243866907ae) (w 0x25d44a3871f1196 0x25ec42182e901fe 0x304c6e589728207 0x274c42182e90206)) (q (w 0x25ec49189771922 0x3ec566802709e2 0x3fc02d855f0ab6 0x2b3477380268207) (w 0x157c202810301f6 0x3ec566805b0ab6 0x21541b2405b804e 0x3fc76c805a81f7))) (q (q (w 0xd4c1ab8c3080b7 0x3fc28c8511010e 0xd0c11584848207 0x2d4c2c88ab3054e) (w 0x10743398c2705fe 0x144426285610842 0x15ea202c02700b6 0x14d2287c0ff058e)) (q (w 0x1b546c984251886 0x3fc3c787810f32 0x19e6287808706ae 0xc8408184f1080a) (w 0x144433984c5184e 0x40e07f802700b6 0x15ea202c12f1ce9 0x3b64081471f81fe)))) (q (q (q (w 0x1074242410381fe 0x13c453e82470ac2 0x1314613832112c6 0x9c02d85110ce6) (w 0x23ca45dc0ff1242 0x270c66f82d91d0e 0x29ac2bd88c78f32 0x309c19084f11242)) (q (w 0x14644208673098a 0x16c288810312c6 0x25aa4f2c0ff004e 0x258c4f282631832) (w 0x14442788103128a 0x1454648805b004e 0x1cb2081c02700b6 0xa9c1878665150a))) (q (q (w 0x18045818d9103f2 0xc843398a430bb2 0xf12396c0ff025e 0x1d34228838d0b7e) (w 0xd8c1b086e70222 0x33c3968977169e 0x1cdc374815d019a 0x25cc491812f1cea)) (q (w 0x22d44a3884310ca 0x14442788971126e 0x3fc19085190ce6 0x4bc5f08192819f) (w 0x19942438a7d10b6 0x91c6af81f9054e 0x17642fe86011606 0x19cc2788a43114e))))) (q (q (q (q (w 0x1012088c0ff0642 0x44433c43c581fe 0xc8433984f1019e 0x44607b80cf81fe) (w 0x248445d88c70a1d 0x1464420832109e2 0x108420c811112c6 0x309c2b0840b083a)) (q (w 0x40c59a8673098a 0x3fc013805b0a22 0xe542ba815c880b 0x1d5437f8cc3019a) (w 0x8844ce87bb0f7a 0x2bfc2dd8be513ce 0x1e4c35286ef156e 0x76417b87990f1e))) (q (q (w 0x25ac7278453142e 0x1014131837f0676 0x258c420886312ce 0x24d44b288b1128a) (w 0x108420c83210222 0x1584613840b083a 0x19cc28884c5166a 0x179c013805b0a32)) (q (w 0x145464880ff0206 0x2a62013c02700b6 0x3fc3e7405b81fe 0x44625f8e7e8207) (w 0x308a19dc0ff1cad 0x13f43b5437f890e 0x72e0e58dfa880b 0x2732287c5bb0f99)))) (q (q (q (w 0x23d22bac4bf098a 0x232a2dfc8fd142e 0x240c06889190d6a 0xa0424389131216) (w 0x3dc25885570aa6 0x70406b82ba81a3 0x163c1d2826709da 0x293403588108503)) (q (w 0xc84123825d01ae 0x2c4c14e8a8d1d56 0x21ec48c86b5120e 0x19ba33cc0ff06ae) (w 0xcac4e481c30d9a 0x26cc37a82bb065a 0xb6c35a8bcd01c2 0x1bc44ef466f81fe))) (q (q (w 0x19bc41b818f1022 0x244433c89150b7a 0xd5c43d81250502 0x241c485889d0c9a) (w 0x21c48c82db121e 0x3fc481885911d2 0x28c4d78cb08503 0x3ae40928bcd00c2)) (q (w 0x65443d8d391b5e 0x5cc1b782fd020e 0x12ac35c8171106e 0xf641e88a07122a) (w 0x1a6416985d716b6 0x19cc63a8707171a 0x23a448589030502 0x12c453c85530aae)))))) (q (q (q (q (q (w 0x241c068855b10b2 0x3fc76c80ff004e 0x15ec225840481a3 0x159c37c80b30afa) (w 0x27ac4f1878f0f12 0x243c26689191196 0x29a44838913121a 0x308448a417181fe)) (q (w 0x1e3c2bd8a1709e2 0xd5c43d8bbf0f02 0x3b4c330428181fe 0x36ea1b7c9130b22) (w 0x20dc3cc832105b2 0x131428c857b184e 0x101607f890d09e2 0x242c42c8281010d))) (q (q (w 0x3fc3398a69121a 0x324467a80aa8503 0x19cc1b782810abe 0x242c3268a6902e2) (w 0x9c48980d1120e 0x270c70c40ab81ee 0x92c12784fd0a02 0x285c4f380a10f32)) (q (w 0x102c2d389150b7a 0x24144878907113a 0x243442c89190d66 0x3fc0138b351222) (w 0x2842ba85608143 0x2ac06881df166a 0x2464474890305b6 0x143c48a40a1804e)))) (q (q (q (w 0xe94657860713a2 0x9c64889071906 0xd6412b833882e3 0xcba140c29d151a) (w 0x27241b08d630546 0x1e44125824f1386 0x16f450b89e70f32 0x241c44e8281122a)) (q (w 0x240c16d86b3121e 0x24440ac891911d2 0x157c648855d1dda 0x243405580a102e2) (w 0x28607b802701a2 0x229a0b8c0ff1b1d 0xd84115873d0da6 0x34e454583210686))) (q (q (w 0x1c1c58582d30c2a 0x19cc48681df080a 0xa0607f8a691206 0x175c30387cd1229) (w 0x1c1c34c8a8b0b76 0x1b8467a8b8d1abe 0x23a4140855f1922 0x1ce418b8673121a)) (q (w 0x4b4066815c8503 0x1eec3de86bd0dfe 0x1694110899d038a 0x1a942dd89e70f92) (w 0x26b402f81d905ee 0x1e3c1908e4b0dde 0x309c41b840b0f32 0x131428c8cf50af2))))) (q (q (q (q (w 0x77c42c8b0b09e2 0x2414487890b113a 0x1adc48885870ce6 0x2434131891508a6) (w 0xbcc73b405f81fe 0x17c6488b8d1746 0x19cc18b87390502 0x34405585e70142)) (q (w 0x17e013890711d2 0x21e07f834f010d 0x3fc53a405f80be 0x216c33d89288143) (w 0x3360c1880e8157 0x2332068c0ff15d9 0xd3c46a412d869e 0xa0607f89f483b3))) (q (q (w 0x223214ec0ff0625 0x185418a42f3957e 0xc4e6af8e5a85ef 0x17c18ac0ff1d0d) (w 0x27342ba83b480bf 0x704122436f80be 0xb041238065076b 0x1bec392836502da)) (q (w 0x1e52202c0ff1386 0x3fc0b4450f81fe 0x5b607f816c82d3 0x15fa26bc0ff09ad) (w 0x3fc0b5457981fe 0x59e07f816682d7 0x14da2bdc0ff1441 0x3fc29a453781fe)))) (q (q (q (w 0x14ce07f85328a6b 0x136a2bec0ff0af9 0x3fc26e44db81fe 0x136607f84d889bb) (w 0x28aa29cc0ff0a71 0x3fc218457f81fe 0x10ce07f84328863 0x10d2217c0ff085d)) (q (w 0x3fc4f4443581fe 0x19be07f89c68b4f 0x275a33cc0ff1785 0x3fc5fd467b81fe) (w 0x1bc607f8a028da7 0x1fea357c0ff0d5d 0x3fc5da46ff81fe 0x1d5607f8bca8e5b))) (q (q (w 0x1dd23c9c0ff1979 0x3fc5ec477581fe 0x1ede07f87b68f2b 0x64a3e6c0ff13ed) (w 0x3fc1d9419381fe 0x1f3e07f8d088767 0x18321d4c0ff0751 0x3fc504460d81fe)) (q (w 0x22ee07f8bcc8ff7 0x2c02463c0ff1b0d 0x3fc39549c781fe 0x275e07f8db88e57) (w 0x38224efc0ff1b4d 0x3fc71249e381fe 0x279e07f8bde93cb 0x2f6a4f4c0ff1bd5)))))))) (q (q (q (q (q (q (q (w 0x3fc08949eb81fe 0x237e07f88de8227 0x372a069c0ff01a5 0x3fc73649f581fe) (w 0x27e607f8e5493ef 0x35723fcc0ff0ff1 0x3fc4ea4a0381fe 0x282607f8a9293ab)) (q (w 0xf8250ec0ff17dd 0x3fc6b443e181fe 0x28867118eca81ff 0x2822515c7891d95) (w 0x2e3c1b74a0981c6 0x294655d8a50949b 0x21e253ac77909b5 0x652441cd991106))) (q (q (w 0xb1451c4a7d86a2 0x19dc0f78dde9473 0x175c11686990d3e 0x191a542c15f0252) (w 0x192a30cc6190efa 0x4bc4eb4a899512 0x2dcc5ba875a93af 0x1d6e1ee842f0ebe)) (q (w 0xf6a3afca9109b9 0x2a12548c02d0046 0x15145898a7907ea 0x1a62542c5530aae) (w 0x19cc54285111586 0x2a4e0058d3e950b 0x2a6623c863b112d 0x2a8e3798abd0a69)))) (q (q (q (w 0x15ae1f2856b12b5 0x110c1db8a930811 0x26e46cb4a93888a 0xf742994aab82d2) (w 0x2aee035816c955b 0x2d0a55fc3f114e1 0xff467a8595165e 0x2b0e1ff83ab07e2)) (q (w 0x14e2576ce370865 0x140c3a64b0199d2 0xab417e44ff89fe 0x2cd61c484328a07) (w 0x19e223cc4791895 0x5aa5a7c737135e 0x233e09188cf1362 0x1e5a5c6c0770889))) (q (q (w 0x1e3c2be4b9b87fe 0x112c2be4bb588b2 0x271e2dd89c69787 0x17825e5cacf0865) (w 0x48c0b545e196b6 0x2f5e06c86ca979b 0x2f664d7878f0af1 0x31925edc4a9178d)) (q (w 0x19f46104bdf8c42 0x2d4c1168bb097c3 0x171e0f385c697df 0x5a25fdcaa502d1) (w 0x29e06c8115014e 0x308e35984f70f99 0x59c612c6fb0d5d 0x310e09c896c9863))))) (q (q (q (q (w 0x3fa629c9c30d5d 0xf245c140ff8d6e 0x31865c383cf879e 0x2c844904c658a9a) (w 0x31e654d843498eb 0x14e264fc8b7088d 0x1d8263fc65b18fe 0x29b254dc5711536)) (q (w 0xa72080c10101fa 0x1d7c0b34caf891e 0x1d6e3ad85929963 0x9ec65ec1231be1) (w 0x332e13d8df09987 0x14e266fc18b1025 0x2a2c34e4d09891e 0x35763a488929a7f))) (q (q (w 0x14e26b4c2571de1 0x63c4124d878f06 0x31145ce884b1b1f 0x366670a86129b2f) (w 0x101a66fccdf10b5 0x1bec0b54da78832 0x2f2c55d4db58eca 0x1340304bcb80d6)) (q (w 0x652030c4430146 0x6626dcc2f106aa 0x36ee2af841916b2 0x36f668c86bb1b21) (w 0xe3c2eb8dbb070d 0x30ba6ddcac50d3e 0x2e2c251839f0ade 0x15142ab8a791b2a)))) (q (q (q (w 0x15be56b84730e2a 0x36562a28a851b99 0x188434c8db11b79 0x37365cc85d71b97) (w 0xe1c30f8a8b1b79 0x36ec6ca81ef1b9a 0x190c34b87a30ade 0x7bc6e683870c3e)) (q (w 0x15bc6dd838f1b2a 0x36ee1158dbc8f47 0x192432385d70dd9 0x1bb62b7838f0f46) (w 0x14c3cd86b914d9 0x2fc38a8445087e 0x248a3d1c4e509da 0x374616389770d72))) (q (q (w 0x1e8e6e88a7f0f45 0x1bb63768dd11d82 0xe0c5668cf91ba1 0x2f7c21b8b0299f3) (w 0x12fc3558dbd09ca 0x2e446ca86151516 0x33e42b7867d0d3a 0x9146478358886f)) (q (w 0xb2c21d803305fa 0x1a6425f84e909ca 0x89c115833717be 0x2e4434e82ab1b7a) (w 0x33e42b78d950cfa 0x1b446b9443b8dda 0x24b447586d18b12 0x23d26ebc9271252)))))) (q (q (q (q (q (w 0x25cc4ba89790da2 0x2a4a368cdd70d76 0x36f46d78e050126 0xd3c31d83511672) (w 0x1b4453486ab193a 0xb4c34c85bb1722 0xe2416580d70d3a 0x12fc27484e5180a)) (q (w 0x10dc2c88cb90876 0x365433e8be10d3a 0xe0c1c28cf90ade 0x157c0ce42cb8dda) (w 0xb2c288851919ea 0x1aac19b8dbc833b 0x12c456b4437866a 0x240a0cec2cb033a))) (q (q (w 0x3b44165c9190d6a 0x2f7c355865f063e 0x343413481531656 0x5d411e8ac10126) (w 0x176c1ee806500a6 0x190c54384450836 0x156c6598b4b189e 0x1514779847314f2)) (q (w 0x26620a9cad7159a 0x213a21dc92d0d6a 0x32408680d7023a 0xd7c0ae84dd05a6) (w 0x1e144e186ef151e 0xc9c09781930f16 0x24b2064c6b510e2 0x168c2c4815d9452)))) (q (q (q (w 0x281454784d70d12 0x216c0c987870f0a 0x324494892f124e 0xe2477985530ab6) (w 0x91c1d08591079a 0x151461783cb11e2 0x2b5c2398a790aae 0x32617f8a63159a)) (q (w 0xbfc531848f02b9 0x26620aecef30b22 0x123c0ae86b51452 0x154c17f8a630192) (w 0x30bc1d085911de6 0x11cc53c85570a8a 0xb2a064cacd15ae 0x1a8c0ce80c9010e))) (q (q (w 0x54e56681530c2a 0x1442048e450421 0x154c2ab86df044a 0x7bc5458d7c82bb) (w 0x18fc1c7867d0d42 0x8421afc2250c82 0x8940288213069e 0xd7c11a826a8423)) (q (w 0x3742108c1530422 0x19f451d4225831a 0x140448d1484d7 0x10da107c20f0426) (w 0x29841afc6450bb2 0x19f40ce826b041e 0x844239838f17c2 0x249a107c153044a))))) (q (q (q (q (w 0x28ca112c9730d76 0x14430f85d70812 0x9ae5d886470c92 0x15be4ca86b91259) (w 0x54a2edc2fb0329 0x123c520465f8d32 0x123c4b54689923e 0xb1c34486b912ba)) (q (w 0x137400e8c6c8da3 0x28143bc85a90c22 0x1edc3eb87d907d6 0x263c4c485890caa) (w 0x230449e898112d6 0x189c6e446df92ba 0x162432a87d30fae 0x1b7c35c8929124e))) (q (q (w 0x15bc32f86690da2 0x6a41dc80a51596 0xe246048a33198e 0x1a0c0288c2f0812) (w 0x9ac6e8855703f2 0x6740a98211041e 0x1a741558d7c8c4f 0x1b7e6448c2e8cbf)) (q (w 0x9ac6e885570c4e 0x54c0ce8211041e 0x47434b8a3a841f 0x381406a85dd1afa) (w 0x1c54880290046 0x9040ba8ad9032a 0x65206ac153088a 0xd5417e4211938a)))) (q (q (q (w 0x6e410282110302 0x83417d8a7c840b 0x35f2102c2051afa 0x81410183570bb6) (w 0xf2c34c869f0cfe 0x1440a98a7901aa 0x35f206ac5530ab6 0x83a102c2fb05ea)) (q (w 0x197a06acdd101aa 0x63406a42119722 0x84435540d59ba2 0x1b722edca3b04d7) (w 0x2e641c7838716a6 0x177433e85da8bbb 0x35430a819d02a6 0x36ec61d40d5841e))) (q (q (w 0x190435081ef1516 0x1aec494420f8b1a 0x332c475458d92ea 0x332c47a45db925a) (w 0x176e2ed86bb12f2 0x364c2ed80a91ab9 0xb4c778835706a6 0x1a0c6488d6b16e6)) (q (w 0x1644535819d12ae 0x2f8433e835f14d2 0x11a41c3867d041e 0x2984239815308de) (w 0x11bc23483870cfa 0x18ec61d40a982a6 0x914778420f8d42 0xb1451c800703aa))))))) (q (q (q (q (q (w 0x199421c84370c82 0x12fc6b58cff0d32 0x2cac30a85930c02 0xe1c33e8be10152) (w 0x54c239846f08d2 0x175c62f40a981aa 0x191c5d886490c3e 0xaac6de41d5914e)) (q (w 0x18f46c542c597be 0x372c321435f83aa 0x35040ce82c506be 0x311a162c1530152) (w 0x29e421bcb990bae 0x1a7a162c153058a 0x106420445dd8c7a 0x28cc2c98c5d1656))) (q (q (w 0x1c1c2ee8b9916a6 0x67405481d5058a 0x30ba054c0d502a6 0x155c0a9869f1a26) (w 0x164a162c0a91ba2 0x18742ff8a7908c6 0x2a46e880d5058a 0x346206ac1530e0e)) (q (w 0x29e2162ce390d72 0x54c06a82c51bea 0x54c09080a91ba2 0x1a641e58d7481ab) (w 0x54c33f82f5032a 0x154c2ab838701aa 0x118e0548dd10ab6 0x15bc1fd83dd16b1)))) (q (q (q (w 0xf6c56580e50712 0x23f442581950bbb 0xbbc17d81f303ea 0x25ac1c384631c72) (w 0x54c0ce86b912ba 0x37442ad85570aa6 0x20e2231c0d50152 0x7cc0fa81950bba)) (q (w 0x3542ad815305f6 0x29e4490819d123e 0x6520f9c0a91ba2 0x7cc16282f51dda) (w 0x3542ad815311d6 0x7ce0548dd108c6 0x7cc17682ef1a31 0x7ce06a815308c6))) (q (q (w 0x156c06a8db902a5 0x15ba0fac0a91ba2 0x14d424386891492 0x1bcc6f88abd04e2) (w 0x60443e8bf3024a 0x216c0fa88eb05fa 0x54c0ce891f1242 0x2a46e8855b058e)) (q (w 0x6e40de80d505a6 0xf745dc41f583e6 0x2fcc3798abd0a6e 0xbf40c0888f1c26) (w 0x21b44b58dd111fa 0x54c34c85d11b72 0x6e40de80d50ab6 0xe1c0ce895d03e6))))) (q (q (q (q (w 0x154c2ab81f50d72 0x2fca162c0a91ba2 0x6044478e131546 0x21b44b588fd05fa) (w 0x19cc2b786d11b72 0x7d435c895d058a 0x3540f981bd0372 0x37440a9819d0ab6)) (q (w 0x9ec48a40d58152 0x7d61ee8d0883e7 0x2a46e8818d01a9 0x3560c0887c8153) (w 0x37420c6c4371671 0x24b2162c18d0a8a 0x2a2177c9790d76 0x3742054c153058a))) (q (q (w 0x24a20a9cacd0a42 0x66a162c9930d6a 0x284456b852702ea 0x2a42a283c90706) (w 0x10de05481531816 0x118e42786b51071 0x149e56b843714f1 0x2e1a0ebcadb03ad)) (q (w 0x149c5198b530c3e 0x26a40ce80a9086e 0x55c6e845278152 0xe2403281d682af) (w 0x247c41c843f0886 0x1494278819d0d72 0x2b34054851b02ae 0x75e2938dd1086e)))) (q (q (q (w 0x19456d8175111d 0x212c21f84430712 0x14940ab81d712ba 0x149c5668dd10a36) (w 0x10dc05484f1033a 0x2a621b80a9163a 0x55e43886b510b5 0x5d648a86b91205)) (q (w 0x67643686b910b5 0x75e49086b912d5 0x10de44786b910f9 0x149e42586b91071) (w 0x177648f86b912b9 0x2a423b84751ba1 0x37440c68ad68c4f 0x36c431e86988c77))) (q (q (w 0x18ec0ea82611b7a 0x37440548e010c4e 0x834595465f95ae 0x317420c85930812) (w 0x2a2c19a8a330e0e 0x36c4610865f1732 0x754130825d1b7a 0x374470086270c76)) (w 0x204cad70152 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(18,72846304000435343800713398),(19,1094494570648551483),(25,128106460790951),(26,856712539868008182781055557661),(29,1121515067826962569),(31,117660227911766),(40,114363102224523),(43,15705137307),(45,70373106745392),(46,16616688715103144019930474951534026758),(47,133605294268622),(48,586846450401634976841080094856),(49,3383424),(62,1040445877024596103),(67,187),(70,7084265876919165763648),(80,3440768),(83,86448526675474818955157523),(84,113812339556481),(85,579413972580693492851651371022),(90,1099010266178748593),(91,9187577560622870315189),(100,5030641767174915935492850934882363),(101,13651113095330943262770),(102,1013409982387240976),(103,12505476419173623937678274546069497801578265817726511867330619),(104,66524816007216),(105,4722884429816101527578),(106,1013415479542808606),(120,133605830877365),(121,118477903405421912725274630),(123,193),(125,96723215973969597569703984),(127,2292159902540304564310505339240477),(128,7932964730244871307328),(129,70373106745400),(130,73450766923757856256327884),(133,11843327642267988451354),(136,16309199026),(137,436884901942657053),(144,136903694680245),(148,1121528814205796553),(150,12550848566),(159,108211921663782136115421254),(162,8966104026352293486731),(168,837756402579759239),(169,1080983221070987393),(170,981886983952629915),(171,1116998271174189084),(174,8634089656272888930475),(175,1121528813467541680),(176,112443752355270242096021554),(179,1288046537603203086),(180,157232243359766),(181,157232243359758),(182,157232243326990),(183,9187564043225576104141),(184,8120967248),(186,1080969476168491066),(188,13208332681419164295238),(198,1121528813065011407),(201,1558295504352665629),(203,1121529913650503865),(206,1080969474155225116),(209,203417369329699),(211,91819019944070),(212,94018043199622),(213,96718788480624496621314077),(214,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(223,503637843795665278203456558679590902759458),(227,1324087979945549830),(228,1324114368224616454),(229,1121523314097250473),(230,972895730301067431),(233,819750800968704134),(234,75264524583556574600618160),(235,1080983770222305370),(236,13825957966),(239,123159933690012),(244,100067437764751),(248,153824247165813226898073070772647151149090),(249,8855274888140710928435),(250,12766061192959392145434),(255,1342104577746755594),(256,1342130966025822218),(258,1121498023584948377),(259,1058466322915647630),(261,1040445326933483655),(262,837765199746654346),(263,616567892931419405239325262008),(264,9187577545776375890091),(265,1053944578930204810),(271,136905372737712),(274,1035951072483483750),(279,1121528813870096557),(280,932341339932188702),(281,71335294173751263511289996),(285,819754099772031030),(297,277328793864097631546246447120),(305,16712081601),(307,127008761258150),(309,9187577556773304107179),(310,136903694032953),(316,2028404386284037923462673126735878),(320,9150666037730405777505),(321,2312442300355490579888528234397714),(322,289712427268387664956875931682),(325,1099011913835569335),(328,837769598330101906),(334,70374851756058),(340,1094498968963571893),(343,10884029392041627942946),(349,2066283055127776673814),(354,1117021363334291562),(355,131954281291873),(357,1116998273187455034),(359,616567590663134072626495529160),(360,1013423729169260689),(368,11806492703664504217625),(373,2028399433919380983149711151349784),(375,1089994268011929714),(377,8634058098081557733406),(379,9150670557278186832060),(380,1058459725644046478),(393,1121529909959033000),(394,183),(395,1121529913650462902),(396,129207784546474),(397,13355924648406880313355),(398,1058460275534569670),(407,247606446115881701997610811420),(409,134156257861819),(410,136905036882101),(412,103915124400186),(413,3948013102772724645902),(431,5050916748836174225708337098883257),(435,8523368657784717525126),(436,70730683825120790760251596),(437,3948013102774603735062),(439,8486484177386846404808),(440,62478746394127924395127306217507848288),(446,8929206035155875651785),(447,972895727079022663),(455,132505379938511),(459,9150666051479267909830),(460,12027664488512367419398),(461,8670987639222433071242),(462,1085495067773894856),(465,936862535436583047),(468,436884901674221593),(473,4722884455657577693222),(474,792729753094307879),(478,891425031574052344718489354278),(482,124830593980743173806710813),(487,1058466323519627465),(491,118211594518678),(496,542278793643060787966204633110),(499,2028466291749516073564784185065478),(502,12175328513094859710474),(503,12175328519691929477130),(506,136904298930380),(508,1040449725315334286),(509,4243161012353010024470),(514,8782716688778993169534749866450966),(516,8265114240203028430977),(520,136905372541104),(522,8855446075510126411918),(525,614091105900292572028834799814),(530,94906506713487256108621874),(535,1504246261309063238),(536,1504246261309063182),(537,1504246261309030414),(538,1504245711217672206),(539,1080969474289442846),(541,1117025761380802674),(544,1117015867454570701),(561,1116998270905753624),(562,119687788644910898784829456),(572,1121528813870391501),(573,132505379938449),(578,132505715474608),(581,19109680895795185690677187267669344262),(587,12470404365078758055954),(588,128457260727661745998151750),(589,12470512453668838203410),(592,127008760782983),(593,1085485721589465289),(600,15101272279),(605,1666466566462398514),(606,981904030141407378),(609,576504185093308433),(611,133605831155925),(619,1540279456911474758),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(639,123314123386405014953541657),(641,9039769388963176186008),(643,2434136767347830231678982132613144),(647,4722911482202741735480),(654,123709622419609),(655,136903761952921),(659,1080969473886789656),(660,10551947485560669921311),(661,9187577550176100221080),(665,190221619183690),(666,190221619183642),(667,190221619118106),(668,1558295504352788506),(673,73450730057292955868840136),(679,14698479773),(682,15101132957),(684,1639371844329545772),(689,12765583798204147130397),(690,12618009843415447429145),(691,1585333595798102089),(692,4722803376016045850646),(693,6774904233079173723743311811403790),(694,616567893005251421378190950552),(695,1090003064104951922),(696,12322888959833724805134),(697,3247018808627060531226),(698,1035946126091075784),(700,1585337444088873040),(701,1585329197751664657),(702,193522637217872),(703,124523824041332732282282032),(704,1117024664621293736),(709,194621209395299),(710,1053965470992965738),(712,15705358563),(713,16242229475),(714,16242262243),(723,70370824732686),(727,981899631557959818),(732,8523413693231168536710),(735,12987588814959610028086),(738,2271889873848535090615370251567138),(739,297137347494716231541116469282),(740,117570471193471488694116358),(749,40213690607668909099545435570478243866),(750,1080981571199049814),(752,8855486620552029077654),(753,9150670557827942711496),(756,1085496717980852429),(757,94904698711896048877920306),(769,4169319983513908494353),(774,3579064702804949336093),(776,7302553858654636807934968194465862),(777,1639371844329504812),(780,1085496716772851885),(785,1099010266178748588),(787,114912858210433),(788,2332724719933924086383570313297926),(812,1878064824006098994),(814,8855301932278463569979),(823,38688024556625685324677134),(824,1675405039931916340),(828,1288061931101593622),(829,36574175471427284195803161),(832,136355885498548),(837,911162559004888571988586995760),(838,235301998436383),(850,136905507012792),(854,9150670557278186627245),(855,3539072),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,193138594659002634868287946758),(866,14315123789751604543522),(867,16616688732437931716369072554770653190),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,72543592921169769878413395),(873,576491542320398358),(874,3547451),(875,117570471175457090184601610),(877,118211594018951),(878,8671005660219488985293),(879,70730683856647637419286732),(880,1121529913650028701),(881,3514649),(882,3547417),(883,123616834470152191827386402),(885,8855364983771751915550),(888,576527280542253112),(892,1558304301049831450),(893,3547423),(894,14499591230488700059682),(895,3408000),(896,14794739135668052885538),(897,14499591248083033849922),(898,3187043),(899,136905506881720),(900,3186983),(903,1751932143837470730),(906,972895730972352647),(907,11437526296992653131814),(908,14315123807345938333762),(909,3383607),(910,5050894460773731803735194545209366),(911,193522637217880),(912,8670956116774760267930),(914,3547447),(915,8707921672960638042284),(916,9150593972441799458873),(917,576493741612089370),(918,3473536),(919,1058466322848465038),(921,247606446115877198397983440924),(922,80273610948675),(924,1121529913650503862),(927,38689795660247138023440432),(928,3187015),(929,2028448957264014187361744988487686),(930,3219787),(931,14647165200672710262850),(932,1121528809910419486),(933,14942313105852063088706),(934,15052993570294320398402),(935,3252597),(936,13208413748962376736809),(937,3285353),(938,4280162592939940921418),(939,1085497268072161446),(941,4665516298000509501156593093959750),(942,2842959),(943,1292580927314640918),(944,103367400792108542938767439),(945,3514703),(947,1085497268071874717),(948,7017998479299016757760075512365062),(949,282280555275775397087943393298),(952,1558295503815794719),(953,4219253764885110406635521900691482),(954,576493191252230170),(956,3514711),(958,129206173704365),(959,711649014735487006),(960,3383643),(961,2842911),(964,3514715),(966,1035908187906162790),(969,8296332496021207130562548075782162),(970,70370824765462),(971,1089951383434608754),(973,1080944184179867760),(975,132502963200081),(977,594276508784296550555866103937),(978,132506923507916),(980,284758853980834210783664201807),(981,1116972981198831736),(982,1288077325875011610),(985,3416427),(993,409868251980619798),(995,1121530461929537689),(996,4169450606599229603919),(997,1085494517279613073),(998,70375254458448),(999,576524531696156754),(1000,3383667),(1002,3449203),(1007,4722762847470307696671),(1011,74962256262186366174625850),(1013,1058466323049701515),(1014,116009685147786),(1015,986402131404865678),(1016,129758144512205),(1017,960678044181140015910979174434),(1018,1085495067505270953),(1019,1950088878576943126),(1020,576527279736946744),(1021,544999334170386520),(1022,132505849700559),(1023,1121523315305160857),(1024,819750800968704143),(1025,14161633480),(1030,1062978718233125003),(1036,792729752825061391),(1048,684627416971264024),(1049,136903694917801),(1055,1085496717510836369),(1066,1116992773347090489),(1072,950361788171845811),(1082,100949254004974105169363023),(1083,8302021239699354034383),(1089,963870386419859479),(1098,8634058129426230091926),(1099,8707921672962785788108),(1101,819735405792378934),(1103,837749804301860922),(1105,8634112159971199967296),(1107,132506923434160),(1109,927840490828922958),(1110,132506923573424),(1111,8966135548799832473746),(1113,981864992377716826),(1115,70730204160228680669446282),(1117,1288059732078313497),(1119,98968060395688),(1121,11806492703664504242205),(1123,10552519480646496935950),(1125,576519582283087951),(1127,38688024570136484206845966),(1132,8966158070098450620623),(1133,29922832695026112912244742),(1134,1121523315976560841),(1135,2066283061724846432270),(1136,1094503917571096746),(1137,579421832554398342737652990090),(1144,1085495068646301872),(1156,9150593984536695742522),(1195,1008923977161121878),(1200,436884902009831455),(1229,1094495120471548102),(1230,1639370194860736556),(1231,1441255797023572033),(1232,968387732626915470),(1233,12322934001327489499206),(1234,196819561537603),(1235,196819561537571),(1236,1777873),(1237,113813011112078),(1238,3383655),(1239,3383583),(1240,2629919),(1241,38688024574643932124889113),(1242,9150621011627119288416),(1243,9150666047626010296409),(1244,1288079525166702614),(1245,708176663915671796788658708502),(1246,6420237140058287759494),(1247,851282596369686674),(1248,1058459725644292241),(1249,3547457),(1251,8596691698438763839505),(1252,3449209),(1253,3088705),(1254,8486475169637500305608),(1255,8264979067335235330075),(1256,1094503917638443206),(1257,119311441690777),(1258,38690090848694061415014456),(1259,3357640720776872411165),(1260,11437373169657520209951),(1261,13872496542763753201752),(1262,8486484160886587252763),(1263,10551803352778528759833),(1264,12618090910408166268998),(1265,4722803382067118170143),(1266,576514084724908058),(1267,576493741612023834),(1268,188022327369750),(1269,576504185093275665),(1270,132506990280809),(1271,3088695),(1272,113643749955257344492838937),(1273,38689205292379182997913622),(1274,4722911480553876947000),(1275,10552519480646496935958),(1276,10551929455767118389273),(1277,36574286196931022469922886),(1278,3383611),(1279,8855148803293056737310),(1280,2028448957264014187371642338213922),(1281,188030850195478),(1282,3481959),(1283,8597218685024632193230),(1284,3247018808625449877529),(1285,74962330121229603585056975),(1286,1121528264047395029),(1287,8486470663288824971407),(1288,977397681265098894),(1289,1292563883072307222),(1290,116562259992721),(1291,193521630584911),(1292,4722776353870404902929),(1293,269902968788123804504984715298),(1294,576510784042164246),(1295,792347517355773034457530327096),(1296,576510782163099662),(1297,968386083560824967),(1298,1288079525166702606),(1299,73450730012249808406995078),(1300,9003105606939157643476),(1301,2842752),(1302,5829855740962542395422),(1303,1013423728900579470),(1304,118211527385238),(1306,72846340956976084891861126),(1307,10551974489564368805902),(1308,102266997989522),(1310,2629947),(1311,119311240364231),(1312,105559559454784),(1313,132506923630800),(1314,12885426206),(1315,1121523864993988761),(1316,136905506832562),(1317,132506923581642),(1318,8486515702584237998280),(1319,1121530463808848073),(1320,16712081633),(1321,3514721),(1322,2892097),(1323,8670987648569691422859),(1324,3481935),(1325,9187577554574884929689),(1326,1008911880251514910),(1327,1008911880117297180),(1328,9187577559523492823249),(1329,14362820694),(1330,3416379),(1331,2580767),(1332,1008911882130563130),(1333,1008926176184377434),(1334,864771402066083904),(1335,1008886590141939808),(1336,1040449725382910154),(1337,123709756678351),(1338,1932092624492609558),(1339,968387729405624455),(1340,1843400),(1341,911196412064095052748571549750),(1343,123709286916303),(1344,123159999938588),(1345,8301989711202151415872),(1346,136905507086561),(1347,1085491219147604166),(1348,4888645092303967519637040748986520),(1349,15839207605),(1350,132506923376816),(1351,3449175),(1353,175120599682452714054908006787808451605105716422099078),(1354,13651113095330339184727),(1355,1058472916629209118),(1356,596758131924656327539518218446),(1357,284757342233196325944519417870),(1358,111829881547431942942285874),(1359,986406530122899655),(1360,9150593984536427307062),(1361,157786026164250),(1362,3514655),(1363,1121530462063755417),(1364,123709622509772),(1365,10552375365460568563734),(1366,190229135450194),(1367,123615100291544634567647238),(1368,122407096840658888262115334),(1369,136905506963634),(1370,1094504467595583658),(1371,3383631),(1372,2454431560583041301546289728946210),(1373,1288072926217814033),(1374,3416411),(1375,8523382168583667310797),(1376,1116998271308406814),(1377,75264561535594266424369355),(1378,1121528813467664568),(1379,968388282987126926),(1380,1117010363989803073),(1381,136905507012824),(1382,136355549544577),(1383,2744607),(1384,1080959577744744497),(1385,136355549806721),(1386,16174915760),(1387,136354475802753),(1388,62871780463815627174445190),(1390,12322906976431257542726),(1391,8486484121853924925523),(1392,8486340029205837258813),(1393,8929061886975671803965),(1394,13208413754460270542886),(1395,7969961830324536705174),(1396,1094498968963571890),(1397,8633787858466026315806),(1398,100953275899579284265820174),(1399,8634085096041432768608),(1400,73450582456316567458594962),(1401,8265123215508995563547),(1402,118211795427475),(1403,132505111175335),(1404,1121528813870399654),(1405,132505715417264),(1406,72543814295617704243101838),(1407,3481969),(1408,104580053358429218768371735),(1409,129206173802669),(1410,14228742344),(1411,252569993078367505851036745734),(1412,7084382987553988771984),(1413,9187577558973267247304),(1414,113812742193233),(1415,1855553419583389752),(1416,1040450275608510671),(1417,132506252378321),(1418,2028404384168011861222355525255174),(1419,3416435),(1420,9150639008432972570679),(1421,1116976274834137143),(1422,14564286664),(1423,8634058125027780444298),(1424,12618090910408166268950),(1425,72846488503903778604712080),(1426,129207784038539),(1427,11806492734451232464944),(1428,113643749955255696299327544),(1429,132506923581610),(1430,8523413684433464967302),(1431,972895730300936330),(1432,67707852753721205614714937),(1433,7084261359569871495198),(1434,1504311682318065678),(1435,13651108582383788974135),(1436,1794248),(1437,118211594494102),(1438,8855364996965891448886),(1439,1040450824424702118),(1440,986406529988247702),(1441,1040455773166624934),(1442,3481963),(1443,11585073225236054728730),(1444,136904835915995),(1445,1085497268072218825),(1446,132506722107441),(1447,1445687918059560982),(1448,1058466323049865370),(1449,1121528814205984976),(1450,10551974509357457203214),(1451,1040449725651321031),(1453,128107534688406),(1454,75264635363109005894017224),(1455,9150449851754151936057),(1456,75264524642109967430238414),(1457,1040445877025054862),(1458,1040450275608436886),(1459,1094495120471548054),(1460,1094495120404332698),(1461,132502963167313),(1462,1013428127551529110),(1463,14161641672),(1464,1013428127551553686),(1465,16309305557),(1466,3449191),(1467,1040449725315760270),(1468,123709756743895),(1469,133605831172309),(1470,114363102093451),(1471,968390482010407111),(1472,9187568539678377894089),(1473,1058466322915647686),(1474,118211594215559),(1476,118211594559638),(1477,8966090515553747280019),(1478,936862535235281035),(1479,15101288648),(1480,136905573990569),(1481,120410617782426),(1482,1288077324264357913),(1483,1044962122311327951),(1484,1121528814205788361),(1485,73148092692946082948235378),(1486,1288072926217846801),(1487,1117005970171502670),(1488,1094498968963309715),(1489,136905506619549),(1490,1099011915513651410),(1491,1121520016703504534),(1492,73450582442805770187129014),(1493,7505387856700126030729720984199195),(1494,1044962120431968431),(1495,1094503917571219669),(1496,1121528813870252208),(1497,2028466291749516060052333485178886),(1498,1855553422804918349),(1499,932356186829086859),(1500,8855486620551492485288),(1501,136904835916001),(1502,931027632500442595834974445593),(1503,12765628834200219279389),(1504,3948044634570608992298),(1505,1585337444088799309),(1506,64987548258139110620332170),(1507,1040449725517127830),(1508,69823804979453883109982342),(1509,2951834874649078054929),(1510,1288061931101593614),(1511,11584848044704326213661),(1512,129207784661197),(1513,129207784562893),(1514,1121529913046376658),(1515,1012654900665982928595003195398),(1516,1292603468309790800),(1517,8523382168583599734931),(1518,12617969311018801094687),(1519,132505111339181),(1520,1121528813870317781),(1521,1058460825156141226),(1522,13577312604388730871887),(1523,33853944681719847509622818),(1524,1085494518957400233),(1525,13577348635934797389872),(1526,136905506963666),(1527,1121528813870252205),(1528,1094503917570941109),(1529,10551947485560401289245),(1530,13208413754460270772294),(1531,133605831123122),(1532,1288077325875011598),(1533,235847324745750),(1534,262473513392650549699564290058),(1535,8966104026902922125513),(1536,16711950553),(1537,68008497531913405362946182),(1538,118761685926023),(1539,113813010128967),(1541,1085487371528036553),(1542,8670924592677014536362),(1543,1085496717980942542),(1544,1121523315976634537),(1545,1094503917571219657),(1546,1085496716369977517),(1547,1121528812863619273),(1548,62128917250127),(1549,8560329705974331457736),(1550,1040455772629491847),(1551,2914918868503522131982),(1552,1121530463808970968),(1553,66526963753040),(1554,2351232),(1555,9003020034147788226716),(1556,111829918476942290041921591),(1557,1085497268072161425),(1558,1049465169229701254),(1559,8634058125577939419334),(1560,576477796478664718),(1561,9187573055923462799573),(1562,136905574121681),(1563,100949106403997718168084494),(1564,1053937981860438159),(1565,129756399468732),(1566,72846488431799447537066040),(1567,12507189738243388162054),(1568,98967724851368),(1569,8929205979070312210459),(1570,10551947485558790660121),(1572,9187573055923462873301),(1573,1121528813870252237),(1574,1121529911972421813),(1575,132506990485680),(1576,1058462474557808840),(1577,2629760),(1578,75264524642109965081100456),(1579,34760565385583354819829839),(1580,13577312602188029632529),(1581,601707171482019217629267410998),(1584,1058466323519627468),(1585,1121528812863619241),(1586,129207314882767),(1587,118761685827607),(1588,1666466560019808338),(1589,62871780391747587306209334),(1591,1288079523287638030),(1592,1040448076048335047),(1593,130304208887976),(1594,846816880412436791966988501014),(1595,2068998919981883390543564107759622),(1596,1544778107864006670),(1597,13208337187768711700559),(1598,1121523315238314134),(1599,34760233285631686878838810),(1600,8892375602350840471697),(1601,8966180598543021719758),(1602,901329760518984575619112189995),(1603,1040451924674601159),(1604,127008694198471),(1605,136901546647641),(1606,136905572950073),(1607,972895731106177177),(1608,1638557),(1609,11437499272096421175334),(1610,136903896277207),(1611,1639371844329496620),(1612,1089990971021205705),(1613,8634058074443668545626),(1614,134156593365165),(1615,8634058125027579117706),(1616,8929206035155875692742),(1617,1085494518957547718),(1618,1085494518957662409),(1619,1666456664482406450),(1620,968388282986668167),(1621,1121523315976626377),(1622,1121528812863414441),(1623,576523980329639962),(1624,26297162157915291007500302),(1625,132506990485703),(1626,1094504467595583690),(1627,1044962121573015718),(1628,133605831139541),(1629,133605830860978),(1630,26296313544650701335158813),(1631,1040450275608019079),(1632,1085496717980950733),(1633,34759827313132582266462237),(1634,1585329197751664719),(1635,1049465171377447046),(1636,8265069165717538734161),(1638,136903694917816),(1639,8892371093253520957623),(1640,1085494518957695191),(1641,1085496717242679497),(1642,15680196381248863199246),(1643,132506923507913),(1644,12618090908207934595091),(1645,1855553419583356976),(1646,1040450825364299978),(1647,1013415473569824784),(1648,1085494517279621265),(1649,9187559539076260004040),(1650,262473514573395310948597170186),(1651,8929264583050610270409),(1652,118761684885527),(1653,9187559541273404022956),(1654,73148904475794366233428169),(1655,7600896314770914394139),(1656,19949416044135956002979846),(1657,8855274911783164182555),(1658,136903762043084),(1659,1085496717980590253),(1661,13208386729564038815782),(1662,1058466322848104590),(1663,1121528814138753193),(1664,1089970077414260850),(1665,9187564043226314375342),(1666,136904768413877),(1667,30225285546889652440727562),(1668,12765664862997775466522),(1669,837768498281513018),(1671,810742502202261534),(1672,1117025764334076084),(1675,1085496718383653076),(1676,864790096045736000),(1677,136905641001160),(1678,7084337941660231131200),(1679,986402128183541899),(1680,1094503917571063974),(1681,8486466149785069477952),(1682,1094503917638443174),(1683,119861130453138),(1684,1117025214175502509),(1685,129207784300717),(1686,1080977169931051089),(1687,9150566928848098377817),(1688,1085495068646342832),(1689,132506923630768),(1690,10551974491763392094230),(1691,616567892008974101967443230872),(1692,136905507045564),(1693,8486321992267675230262),(1694,8966104026349072146571),(1695,1121530463473303733),(1696,1121528812326559913),(1697,1040450275608486038),(1698,1085497268139139241),(1699,1117025764669620397),(1700,12064621012759039246370),(1701,1121528814205984944),(1702,1896078671618916402),(1703,134156593750204),(1704,1121523315976298665),(1705,1765440743427858438),(1706,1819518574713471015),(1707,846824135148410040490903928854),(1708,13355924648408021327914),(1709,8043492070650799120522),(1710,1085462078800461854),(1711,124806650757288),(1712,98967590600871),(1713,7626800101776549144912080545464376),(1714,1099011914909573335),(1715,1094495120471548039),(1716,16174686377),(1718,136903225057464),(1719,247604330274300416515931127814),(1720,916146357061322467309896744990),(1721,11437499272096421175318),(1723,972895731106586825),(1724,8892389113699881304268),(1725,1053941280395296874),(1726,98967590625448),(1727,8265123242997524987979),(1728,1085497265991680176),(1729,1085480223561449648),(1730,981870484633411611),(1731,1292583126337929242),(1732,1085497268071800977),(1734,963853886832238615),(1735,1080987615895617552),(1736,1008905284121591904),(1737,711654509138894875),(1739,47524769184722489816282461082338172954),(1740,2271899769509577041454780643360774),(1741,1035926881885814886),(1742,1085495067438088337),(1743,1094495120403939478),(1744,1094502817254269082),(1745,1094495120404390089),(1746,11437373169657520111647),(1747,119860593516682),(1748,9187573055923462799541),(1749,94911671576630870917136428),(1750,711652309847171095),(1751,9187311814154826997899),(1752,1103505066894467201),(1753,8486484144393913065499),(1754,184170278240270),(1755,9187406391946964574286),(1758,8265006135117924860033),(1759,1058470171944280203),(1760,1121523314298642585),(1761,1324114368224616471),(1762,8670956117324985655441),(1763,114363102445583),(1764,1914089222441812010),(1766,5050916746116017313070079928500353),(1767,1121530463808970936),(1768,131956429291649),(1769,1121530462734844057),(1770,1085497267669303441),(1772,129206509478058),(1773,1085496716705767594),(1774,1085496717511073962),(1775,8966099522201434030248),(1776,9150404801458388541468),(1777,792729752825872427),(1778,10551929466763845296145),(1779,1085496718316142761),(1780,75264229273503114548084790),(1782,11806492734451232350225),(1783,11806492703664235683857),(1784,3209985700644520189978),(1785,960671696029278924051612762146),(1787,75264487744112721952964777),(1788,9187527987483609186358),(1791,1008892638462214160),(1792,1121528812259319953),(1793,12765628834200420605963),(1794,136903694655641),(1795,9187573047676253159636),(1797,1085466478256726161),(1798,12618469225971206258775),(1799,9150404794861318774800),(1801,8855419025868774957083),(1803,1012665177679282903948303024157),(1807,1121528813870317752),(1808,8043744286519219970071),(1811,6863008500583537827867),(1812,355821206282387470),(1813,1121529912375025817),(1814,113643491624268673533354039),(1815,13208332681419566997542),(1816,16616688715104353277841031299877453839),(1817,9150512902143969075257),(1818,1121530463137374361),(1821,111829881506892948957519927),(1822,9003105606937009922230),(1823,122407096840672632358789126),(1824,75262716653999869247299648),(1825,12618550336945597931607),(1827,98967926169768),(1828,856725236208822013031818412063),(1830,7084400999203316408384),(1833,9150422813660022513722),(1836,71032730817082911062605962),(1838,74962330125735402235445422),(1839,34759975017706603835285526),(1841,9150593986187239162008),(1842,1022435325195247754),(1843,70125667485965818562920584),(1844,596757829619378413292138127536),(1845,8043618171433854951451),(1847,8855401009271242760281),(1848,8855139796093801996316),(1849,71335294263840300300902575),(1852,9150666047630171045977),(1853,981871590654828571),(1856,539804123670973337397513936918),(1857,1035914235689615384),(1860,7084401006901038776476),(1861,936862535571259531),(1862,1080950232500273168),(1864,136354139668508),(1865,1116979029519302672),(1866,120410953367702),(1867,1089957431218159640),(1869,9150670554528199868616),(1870,1085496712611577990),(1871,9150670554527864299720),(1872,981871040697942032),(1873,8486466157489234174016),(1874,1085484072322023622),(1875,133605830647955),(1876,132506923385002),(1878,109412029908202684592807978),(1879,7342742365850772844723108072390698),(1880,8966104026351018393747),(1881,1843405),(1882,596758434229817130051825942666),(1883,74960116142588953339854878),(1884,118761685377159),(1885,8302021240799134081227),(1886,1013396787307986972),(1887,8634116677871190278351),(1889,1558295504352665631),(1891,409872650027130902),(1893,3506304),(1894,2891904),(1895,8590729304),(1898,7932676465779831955487),(1899,132506923409581),(1901,102266997989527),(1903,927827844632526872),(1905,8590729296),(1906,8855419053355559501905),(1910,159),(1912,174),(1913,1117012567241269338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9846de8db11a7d 0x374470086270c8e 0xd6231dcad70152 0x20461c8d5b063e) (w 0x184274808300ee 0x12fc31e82ed054a 0x1a6434e8e050076 0x1a8c6de8c2f070e)) (q (w 0x188430f86150d52 0x37340c68c910c76 0x374470086270812 0x3bc201dcad70152) (w 0xec242806184ba 0xee6e880a90c4e 0x191c659809f0889 0x1a8c06482ca80ef))) (q (q (w 0x18542ab8c2f073e 0x2a453c8c0b00ee 0x2944313803b0a8a 0x2b2448f40818076) (w 0x3bcc21d83fb0193 0xd3414388830d32 0x15c0068081063e 0x27c2218b1f07ba)) (q (w 0xf2c478815d04ca 0x1a8c6178389073e 0x1dc31086150d52 0x29e4605818f0306) (w 0xec2ab85450152 0xa2c69b40578c4e 0x15bc3398707189a 0x2af429a84870da2)))) (q (q (q (w 0x2b342ee8b950de6 0x1e8a03bc52703ae 0x155c1c38153073e 0x20602b803b0aa6) (w 0x2b2c5c885d11771 0x1b441ee856f0ce6 0x38c0ba8ec70f86 0x49404085dd00ee)) (q (w 0x63c0c18527086e 0xe1c0ce81d702a6 0x155c2ad8057159a 0x2a401d85450aa6) (w 0x247435d89468077 0x12643bb40578076 0xe443d487610c0e 0xc1c37c40818b12))) (q (q (w 0x1d3c6de829302c2 0x184c77887bd04aa 0x1ecc58b8d5903f6 0x168c3d387a10f12) (w 0x37443128ad70d06 0x14e204fc58900ae 0x1efc35e8e3f092a 0x7f40fd86130f76)) (q (w 0x1e243d98d590342 0x2a61f287a70f42 0x54e24a827f18fd 0x5760fe81fb1b31) (w 0x35643dc87890df1 0xa1e1f2815302ba 0x57438c848d1781 0xa1c09e813b0d7a))))) (q (q (q (q (w 0xe341ca80a9134e 0x18942cd809f06e6 0x27e2c480571ba2 0x2a64b886bb1249) (w 0x54a09ec13d0df1 0x1234299413b8276 0x4f409d86cb0e9a 0x16942d18021071a)) (q (w 0x2dd43c489a5134e 0x27c2f787b50f72 0x191c32185bb0bb2 0x255c67a840b0c3e) (w 0x374427885890102 0x15c1f280a915ae 0x131c0138a288103 0x29ac04082ef0ce6))) (q (q (w 0x1a6a013cad70076 0x2ce40628a3907aa 0x2063398ab30cc2 0x297a04fc6bb10b5) (w 0xd5c52e85db0246 0x34144ab85511de2 0xb4c0f78dbd19ea 0x192434d86210c3e)) (q (w 0x163401380810c86 0x374417f8591044a 0xf5409486a315ae 0x16342c880271672) (w 0x9e1128dd115ae 0x199400580cf0979 0xa9c11a820d0b26 0xd0c30085fd14d6)))) (q (q (q (w 0x106459c8ed70d56 0x229c20586950abe 0x335c3d286151486 0x2b5c01d82ff004e) (w 0x21c53440279ba2 0x8e47784027804e 0x13141c383c90b6e 0x172c5d88b530c3e)) (q (w 0x26a46e88ad7004e 0x20e407288ea804f 0x88c10d830e8103 0x33e42a8b5e8153) (w 0x4ee4c686b5124d 0x2622013c583004d 0x253a09ec9270d72 0x54e01d891d0d72))) (q (q (w 0x3114143c18f1071 0xa2e590877b0df6 0x17442938ea31411 0x1334566803b031e) (w 0x15bc5658a791ba2 0x62c0ce81250516 0xa2e6e88acd004e 0x296426c83e70861)) (q (w 0x1bdc1c9838b151e 0x1ac0b68bcb0dea 0x2494145881308ae 0x29e2145c92b1142) (w 0x1ac54d813d1b82 0x15bc4958dd108ae 0x38c41c82f10e0e 0xa2c07788eb004e)))))) (q (q (q (q (q (w 0x63c4094293959a 0x38c41c8293060f 0x4f2145cdd10516 0x18bc0cb85870b46) (w 0x1bc21987071c0e 0xf9c26789290ade 0x1dc4761836b006a 0x5d455e8b7514b2)) (q (w 0x1dc37986f50dee 0x63c29380e3188a 0xb1c53c85530772 0x24ac4508925159a) (w 0x49414584cd0a5e 0x9c6e8818b033a 0x31bc2678aa2806b 0x156c0ce81250c06))) (q (q (w 0xa2c01a881300d6 0x23aa01ac92b1ba2 0x1bec45d8077862a 0x5d609285350f16) (w 0x2af437c88971251 0x13a406b81690de6 0x63c2938175090e 0x180c34c88130d46)) (q (w 0x164c1c483cb024a 0x17c6738ca1033a 0x29e42a985570ab6 0x24ac6e880270076) (w 0x2b3401a85dd0a5e 0xd41638a40806b 0x5d613d82c2806b 0xd601a8eed086d)))) (q (q (q (w 0x123c217875d0a65 0xd5c04b41978722 0x4f42c38610812f 0x19cc5d286610f5e) (w 0xf7c2b7874b0726 0x121c368848907ce 0x2efc29a8537131e 0x1bcc37a8abd16ea)) (q (w 0x3bb421b8e131b2e 0x230456686830bba 0x29e41dc8981127a 0x15140eb80350d72) (w 0x6766e8855b033a 0x1bc3a384650865 0x296429b876907be 0x1bcc37b8099157a))) (q (q (w 0x35c08c8169032a 0xb1c243848d07ae 0x155c4c0893d1182 0xe242b781d70772) (w 0x154c65083cb0d3e 0x29e401d805f004e 0x10dc7098acd033a 0x156c01a86b90a8a)) (q (w 0x225c4c740999ba2 0x1e143ea86550b12 0x10dc70980990a6a 0x15bc2ad81d70aae) (w 0x19a46738593027a 0x32841e586990d46 0x154c2a2803b00be 0xd435c8dd114f2))))) (q (q (q (q (w 0x3bb40138acd033a 0x2663518a88806b 0x308409eca070d31 0x2c4c34b8098833b) (w 0x19f433f8027158a 0x75e00584068133 0x9c6d88a8b0d41 0xa4e12a8ef08517)) (q (w 0x313a163c0270d31 0x32cc61d431f8526 0x175c5b743438c86 0x35e21c5cad7006a) (w 0xe4e01d85fd0832 0x29e21eacb130c85 0x161467643df9696 0x17a1f3c54514f2))) (q (q (w 0x33b405543fb8a8a 0x29e42c28a4100be 0x3bb4560803b0a8a 0x102601a8ad70aee) (w 0x10de2188acf1739 0x2b04409806b0811 0x2b5c0c781891dda 0x49419d82c48813)) (q (w 0x1614779805f19da 0x21c4035854514f2 0x63c20486b51052 0x3bb4560803b0312) (w 0x3bc2204c03515ae 0x32841e5843b9902 0x156c53c805f032a 0x3bb401d85450aa6)))) (q (q (q (w 0x1024013803515ae 0x20a435a88128813 0x12266da843088cb 0x38c231818902ad) (w 0x55e56b816d18de 0x16ec2c38c7b0275 0xf9c68b8d791906 0x155c2a9803b0c2a)) (q (w 0x3bcc0ab86f516ea 0x2b5c20480c90a8a 0x4ee7768ac1006a 0x2ac5df86b510e1) (w 0x1bcc55e813b058a 0x15142ad8ef302ae 0x32456b8eed1582 0xd3c16540ab8812))) (q (q (w 0x38c1628ef306d6 0x97423188a70a8a 0x3bc42328481031e 0x102406480ab00d6) (w 0x3bb401a8ad71582 0x32601a8a510157 0x204a09dc6210251 0x9aa0abc81d0d76)) (q (w 0x9ae30a8601182a 0x9ac6bc85bb0eb5 0x9ae5f0867d1a66 0xf94330819705dd) (w 0xe44135858d0b22 0x19f45f084bf044a 0xec224841d08f6 0x97453580ab004e))))))) (q (q (q (q (q (q (w 0x315c1774197806a 0x16441c384bf0cc2 0x16ec2eb86a30b1a 0x2b5432388a7044a) (w 0x2ac0cb8bb10c92 0x55c01a825d14d6 0x32452e806b1de2 0x187c1c540c99dda)) (q (w 0x2ec43248647140e 0x2ac01a80270076 0x11ec5f08574832f 0x55c12e819708fe) (w 0x29744ab806b1de2 0x3bb401a80270076 0xf52064c0c90156 0x29e42eb86990d46))) (q (q (w 0x9c06481978aa6 0x2982064c0ab006a 0x175c324426b8cfa 0x1524162cb3908f6) (w 0x3bc40ab82cb84ba 0x3242a28a5d00d6 0x3260558eed006a 0x15342a48c17070d)) (q (w 0x55e0558027006a 0x95c12a828b1b79 0xa2e05580350c7e 0x2ac01a85d70c89) (w 0xdac1458ef086d7 0x175c0ab86990d46 0x15142a68549070e 0x55e0558035004e)))) (q (q (q (w 0x2b2c6088cff0b29 0x32643fa428b8bb2 0x1764565836f0d3e 0x264535436b8516) (w 0x1bdc52c84310ad6 0x192c441844902da 0x1a7c35181ef05f6 0x17640648cff1722)) (q (w 0x3bb40dc8749195a 0x2ac0ab836b0516 0x26601d8027006a 0x29ac092809f15e5) (w 0x123c6508956813f 0xb1e16380aa83df 0xf743008b030421 0x2af430a85370d56))) (q (q (w 0x5ac19d86f30b1a 0xb1c2eb8c91013e 0x3240558035004e 0x55c5358eed14ba) (w 0x3b5c19d858c8423 0xd46488387013e 0x29ac7768a5d0192 0x19fc6de867d02ae)) (q (w 0x27e04c80ab0422 0x161c1ee81ef0ea9 0x34cc1c98cb30efa 0x19a40ab8a6b004e) (w 0x19fc6de86a30cfa 0x84433982ef0132 0xd4055809f0bae 0x255c1a18ca08133))))) (q (q (q (q (w 0x8942c48755091e 0x19a4013834f1a06 0xbbc35386a30cfa 0x165401a809f0bae) (w 0xf9405582110ce6 0x163419d813914d2 0x3bb452e80c90132 0x289204cc15714d6)) (q (w 0x26204fc1391b0e 0xd601a80ab14a2 0x2e7c02b8027032d 0x9e01a81530076) (w 0x18846a5825511a9 0x308433f828b1156 0x187c46e8386806b 0xe3c5f78b531abe))) (q (q (w 0x2f84145867f006a 0x18c66d40359842 0xb4c12380270077 0x18846a0867f1a32) (w 0x1924321869f0d32 0x5ac18285f080af 0x1cdc37d87b306c2 0x18c35786ff1a16)) (q (w 0x9141a780650462 0x16241698c41001e 0x2acc33e8d010d3a 0x34646cd8387034e) (w 0x3400488bf1af6 0x18f46398d5f001e 0x181c310861f0c2a 0x15c2ec85d7004e)))) (q (q (q (w 0x195c15983648133 0x1cdc5ba87d50b4a 0xd4c6f480630142 0x16ec013869d0cd2) (w 0x2acc68085891a32 0x240088c41117e 0x3c6be8d5f1656 0x2631285d9001a)) (q (w 0x366c00482d30075 0x15c2ec80271a32 0x2604c8647048e 0x26400482930c8d) (w 0x3624785348013 0x1d2454980650b4d 0xf5c06b8eed004e 0x6f40c684bf03aa))) (q (q (w 0x18f433f869d05da 0x18542eb861f070e 0x2a2c02b80091c0a 0xaac59c835f0e2a) (w 0x175c004867f0d3a 0x9c2d3400980ae 0x15e24784dc801f 0x22007c065001d)) (q (w 0x3b8c4914009806a 0x9c0818099804e 0x2423984490642 0x3267718d908157) (w 0xe3a0a9c4491dc5 0x2405582d3199a 0x243446188648157 0x30ea0abc0271246)))))) (q (q (q (q (q (w 0xe3a0c6c46f0c42 0x3220cbcc3b04d6 0x11cc2248027031a 0x7562378c90831b) (w 0x2ae00480ab0319 0x240558833071d 0x63657987948157 0x6620f7caab1215)) (q (w 0x66623b8473067e 0xcd20f7c9f703dd 0x1bec33f81ef14c2 0x846224857d0f32) (w 0x89606b8b891105 0xbb411282110319 0x2ce410784bf05ea 0x1d241c7819903aa))) (q (q (w 0x9c05581bd0cfe 0x2ae004847308de 0x6362ec8d450d41 0x1a72064c0270191) (w 0x112423980c90556 0x32635486a7031a 0x2c3a0c6c0d312f1 0x63438382d3078a)) (q (w 0x243459c8963025e 0x9c49188f510ca 0x3241a083371dc6 0x11bc01383210d4e) (w 0x326224847306aa 0x326064846f032d 0x2aa0c6c6151875 0x225a004c0090192)))) (q (q (q (w 0x2352064c5fd082e 0x1f54050419786a6 0x240cb41998cae 0x13542758942832f) (w 0x168c369838901ae 0x1a6434e85bb05a6 0x19a424380a116ea 0x252c13d86570cb6)) (q (w 0x65c47780a10faa 0x7560138009006a 0xb4c2248b4d0075 0x175c4a386a11dc6) (w 0x24740138b390a8a 0x764483420f8012 0x756004895103aa 0x15140948153128d))) (q (q (w 0x327419b82908253 0x198c7028db7018a 0x1c1c339856d0cc2 0x752062c009032e) (w 0x164406289510b12 0xd4004894b0bce 0x1641078da6818b 0x253459586150bfa)) (q (w 0xe1a0cbc009018a 0x9c20c8da70252 0x17f402c81970cfa 0x3144a686151656) (w 0x267c69c41298012 0x185409485930e0e 0x18c39b80c5129a 0x9c01a8009123a))))) (q (q (q (q (w 0x306c1e385b08013 0x316719891c806b 0x1a2a094c7791d95 0x65e396803b15fe) (w 0x1c8a0eac1891079 0x1e2476141d997f6 0x1372107c65b0fb2 0x196437f42118ef2)) (q (w 0x6840d285f4844b 0x59c21684dc84d7 0x49445d41678a72 0xb1e013805a8557) (w 0x191a176ca590e59 0x173c32442ef88ee 0xcd62d5869885f7 0xcee34c85030d3d))) (q (q (w 0x1cb21a1cb450e59 0x4943ca435f940a 0xdbe28f870686d7 0xff41c5c9ab1671) (w 0x1adc230857c8727 0x11141f88c7087ab 0xa0a1f3ca150886 0xaf41608297015a)) (q (w 0x92c4e1872506c2 0x102601d86af049e 0x18a218c2970505 0xd3c46b4463804e) (w 0x16ec62c403f807e 0x11be329853888cb 0x34c223fc1bd19d5 0x126653c85530b9a)))) (q (q (q (w 0xef225ec1e50b89 0x7a422244c78566 0x12164d4848483d3 0x220a26ac3511105) (w 0x23aa275c191030a 0xf9429c450394f6 0x23bc47d848f0a4f 0x106421f456b91e6)) (q (w 0x15be0b688788adb 0x160e0138a1f1241 0x2bc25a80450e85 0x1e244f281930ee2) (w 0x3b2c552816b002e 0x3b3c1df81230f2a 0x2fd449341939dc6 0x5c0fd8b148b1b))) (q (q (w 0x1e540b5830f0086 0x1bfc5328ecb154a 0x13cc27a874c8b8b 0x10de03584368bb7) (w 0x24043588b2911f1 0x1cdc3f48bbc8bbb 0x1144226874c8c07 0x11463c7857a889b)) (q (w 0xb1a308c4a30a9d 0x3b2a163c35b064e 0x189e1c8861394ea 0x5410e82a11629) (w 0xd94053811503c6 0x1fca00ac16d022e 0xd8c1b08249049a 0x4565d984d6814f)))))))) (q (q (q (q (q (q (q (w 0x45e22d845f0e31 0x110c22283c91639 0x9362888a4c83c7 0x274011811b0071) (w 0xf6c2db844503d6 0x14842e883a10d3e 0x34b41f284368073 0x276412898f129e)) (q (w 0x1bfa00ac01506c1 0xd0c2fa411b804e 0x136c71088848543 0xb6c481434393c2) (w 0xec43e445f9232 0x1dc442c4521804e 0x242a317c85110c6 0x49429b45838b06))) (q (q (w 0x270c55e85830c5e 0x2452317c6af0dfe 0x1aba31dc96b0272 0x9ec3ba463d8fee) (w 0x190e3d280088c7f 0xdd41bc85ef1275 0x71418a88fe8c97 0xc8c37346539316)) (q (w 0xb6c06889610cb3 0xd241a7892d122e 0x209c3a6817f1122 0x260c49f846108b2) (w 0x13f428088ff118a 0x197e4cc8505109a 0xe7c3cb8af51609 0x1986221844500a2)))) (q (q (q (w 0x9e43f78c430ee9 0x1e5c01e805900aa 0x7e43308a1515ea 0x91c125884d048a) (w 0x260c49f873f0cf6 0x22441a789170106 0x16f449682db06ae 0x167c32981c11332)) (q (w 0x23fc0e18349004e 0x197c4ea405586a6 0x15447f899905b6 0xd24496802706a6) (w 0x3e433d884c80ab 0x194e6548a770892 0xaec4b6811f1a3d 0xc8c4b0465f943a))) (q (q (w 0xf432f86d70d8a 0x24fc50a8af50f2e 0x9c04188c51306 0xd4c47f8349125a) (w 0xd5c448834f122e 0xe241af8ae48cbf 0x213432f835f888a 0x92c04180550cf6)) (q (w 0x23fc16d873f049e 0x26642de802706a6 0x2b8a32fc349125a 0x1abc4e183610aaa) (w 0x20c23a8445073e 0x23fc16d8027069e 0x19861a4892d06a6 0x15432f844906bd))))) (q (q (q (q (w 0x25e41a480270106 0x25e432989990cc2 0x266416d80830cc2 0xd24496835311fe) (w 0x13c42438b1080ab 0x25e409c89d50a72 0x101423a896d0f16 0x17ec06b844507fa)) (q (w 0xfe41d5859507ba 0x1544c58a0b16ee 0x9c041899905b6 0xd4c47f8349125a) (w 0xd5c448834f122e 0x121c29c40558c4a 0x33d43798b11157a 0x25b423589b90272))) (q (q (w 0xf7456180d7088a 0x20c5bb83f90756 0xd5c448834f122e 0x285467a8a0c86bf) (w 0x4e4580446b88d6 0xfc467145fb9372 0xf7431285fb12da 0x194e222839f0886)) (q (w 0xfc40708a1d12d9 0x194c28c8cf5109a 0x1bfc3578abd0df6 0x1541af846b0886) (w 0xd2401380830c4a 0xd3c48b835311fe 0x84a02ac3571122 0x91402882290bf2)))) (q (q (q (w 0x191c1d58c2d0453 0x32a422184450c92 0x1544ca847704ba 0x1560418353069e) (w 0x48c4b6855110dd 0x23fc44887ad0a52 0x2ce21afc35306ae 0x278c4af446b951a)) (q (w 0x25b477688911daa 0x2b8c2ad855112f2 0x16c1ad8027122e 0x257a2fcc35b004e) (w 0x3a5a02ac05506be 0x1b5c369435f85b2 0xd8419183030d8a 0x48c09a886f06be))) (q (q (w 0x22444628983127e 0x9c03187371dda 0xc8c0d8435f86b6 0x9e4364830d0ca7) (w 0x5ac07380eb00da 0x1abc36a86fb0f2a 0x25441af835b004e 0x24fc35786fb00aa)) (q (w 0x3bb444888c51306 0xd4c47f835b004e 0x94412588e5104e 0x15648b85f9049e) (w 0x110c22280330451 0x9740418d9d05de 0x2892019c47706a6 0xcc7784229984a)))))) (q (q (q (q (q (w 0x5aa019c055132a 0xb5c19282ef8d8e 0x16c37d80eb05aa 0x9c35785a70076) (w 0x147c70f435f86b6 0xb6416d884d1332 0x12a45cd45f985a6 0x47c5a08a770fde)) (q (w 0x28940b5895f12da 0x169c37d80d701de 0x9c77688910d5e 0xc8c362465f86b6) (w 0x5960b286d7061a 0x1e5436985c91be5 0x1abc36a827902ca 0x16a0b2c35b004e))) (q (q (w 0x37bc0b28249064a 0xd6c01380630e6e 0x24fc32f806700d2 0x3bb444888c51306) (w 0x3ac2e4816a84f3 0x1b1435785a70df6 0xd941b082490646 0x22444628983127e)) (q (w 0xd6c0138def1dda 0x3ac12482ee8cbf 0x1abc2d3835f0df6 0x23144c1893f05aa) (w 0xd6c0138eed1122 0xd6c0138def0cbe 0x194629835311fe 0x3bc41a988ff04f2)))) (q (q (q (w 0x209c1ad8027122e 0x82430240338066 0x152420342798802 0x180420b8053070e) (w 0x90430a8a8d114e 0x17ec4af423d847a 0x2ce44b682ef8a52 0x23fc7768891098a)) (q (w 0x185430083dd06a6 0x2c1439b8781135e 0x2eb22fdc6150c02 0x18546598a8d0b9a) (w 0x105c2fc83648cbf 0x9c6998a43048e 0x91c59345f986b6 0x16b42e582451332))) (q (q (w 0x164c32f85fb0bf2 0xd6c0138b2b0c02 0x17e630a835311fe 0x352c2c98b390191) (w 0x17ee4538a8d0c2a 0xc3c09c8b3912d9 0xb6c1b0873713fa 0x63419085fb1332)) (q (w 0x7e411a8a8d114e 0x9c77688910bf2 0x8f41a988ff06b6 0x59211ecef1132a) (w 0xc9416b806d00de 0x1cdc1b1836506be 0xc3e1ad802700c6 0x48c4b6854b10dd))))) (q (q (q (q (w 0x13a44af435f8272 0xd7c0b487ad01ae 0x9c35786fb097e 0x3bb444888ff06b6) (w 0xc3c1238ad486bf 0x260c4628eed1122 0x13141af454b927e 0x22441f282ee86bf)) (q (w 0xc041b042ef9dda 0x9c0ed81e1057a 0x6ac43745f986b6 0x25b420885511332) (w 0xd7c1c38afb05de 0x23fc18782470a96 0x1bec3c488e506a6 0x18c3578ecb0e6e))) (q (q (w 0xcc4a8823d1322 0xd6c0138055132a 0x22444628983127e 0x24b2019c9171dda) (w 0x295a019c03301ee 0x2cd4276405587fa 0x8f60708a1c8357 0x26aa05cc0b90239)) (q (w 0x384337411d87fa 0xb6446f42ef85b2 0x19f451f869e86bf 0x28545b144118d36) (w 0x17ee0c7881a8a97 0x197e077875f17f1 0x250a0ccc5890331 0x25444a6894b153a)))) (q (q (q (w 0x2bbc4b94661928a 0x15e1c880568cdf 0x2f8a33dcc75123d 0x32c4b44689882e) (w 0x32e065886a8d17 0x333234bc0271d95 0x33244bb451b8a36 0x91c01d46a19a5a)) (q (w 0x1b4606b85a68d53 0x2f32287c6b30a1d 0x105c22246ed984a 0x20c2224417888e) (w 0x24b454e89208ddf 0x1bce4948927123e 0x24a449381991259 0xfc42234199804e))) (q (q (w 0x2ce21f8c08f075a 0x13dc38f47438706 0x1d6e12e86488e9f 0xe2004c2630011) (w 0xe04511403988da 0x1ade35b8bb48ebb 0xb3a35ac6b51bd9 0xe0c2ba42cf8706)) (q (w 0x1d860d08bfc8aeb 0x190a25ec5990979 0xe0c2a5426384c6 0x190e35c873e8a97) (w 0x122a1a1c4cd0685 0x1aec4ea448b86ee 0x5760d0815c8d73 0xd8a317c0270c5d))))))) (q (q (q (q (q (q (w 0x27d235dc35b004e 0x11cc54c46b18d62 0x18be0b1862e8e7f 0x20423c5c7ad007d) (w 0x108469c417f82fe 0x1e8659988788f2f 0x1e8e02f89ab1921 0x10da3d3ca151951)) (q (w 0x109c4b18d7f0272 0x1ea666a872c886f 0x199221bc4371039 0x2a9434b47af9db6) (w 0x14d43c1816a8d2f 0x210407088f28a6b 0x20dc17489188f07 0x251409c89068f6b))) (q (q (w 0x4e429347b79102 0x210c11e890c8a4f 0x1ee6443896311ea 0x1ef64638e6b02d5) (w 0x251c4ba84371219 0x8f441e4437910e 0x1f4e22a8ee28f87 0xdc20cbc251032d)) (q (w 0x2b4c4bb897b136a 0x1f5e3d0889286e3 0x265a22fc45f11d1 0x1fce47e892b05b6) (w 0x187c23d83c70905 0x241a1e3c6450c92 0x22044a288ef0f86 0x223c12888088f87)))) (q (q (q (w 0x5aa3fbc87d0feb 0x2864481482797b2 0x9c490891d1026 0x3b32426c87d1067) (w 0x19451b486f804e 0x135e1c884d69123 0x2e244bca731705 0xff420084af0fda)) (q (w 0x12ac1468a488173 0x17f463986049157 0x23162398050917f 0x231e0a4814714d9) (w 0x235647c80ef1115 0xe7626289a90739 0x235e49584531239 0x34e20a2c4030289))) (q (q (w 0x245246fc61d1606 0x91c30648f188a6 0x22fc33b80b68c1b 0x23fe0778678816f) (w 0xc2c02382170ec1 0xc9c2124917861a 0x3a2c251442590a2 0x29c2496c39f071e)) (q (w 0x2c4425f8a7f1d16 0xbc46e9493f8756 0x278408784dc85e3 0x2c9c4c9410f891e) (w 0x1be226ec92911f6 0x296421a49439456 0x16245fa49518e5a 0x364c42c49578722))))) (q (q (q (q (w 0x257e6c2890b024a 0x24724b6c6731721 0x203a4bcc85f064e 0x3bc55288ef173a) (w 0x180a4c5c7951d96 0x62c40d460389f6 0x24ac35889269323 0x210416c8920932b)) (q (w 0x267e0c588109333 0xc4a4d2ce2711e5 0x95c6f349c592da 0x25bc4f8884093ab) (w 0x27c601389551242 0xf943968b450bdd 0x27d601389211252 0xe2475185d513a1))) (q (q (w 0x25544ab89668bab 0xd9a4aac96f12d2 0x1c54538844500a6 0x215c1a3885a92af) (w 0x289a4fbc2df05d2 0x27dc4154007800e 0x103420985ee93ef 0x79c0ee85a49413)) (q (w 0x352c20f8bb083cf 0x287e2c78ea69433 0x288e24f850d09d1 0x153420c8a7100bd) (w 0xda61b4805e944f 0x129c5c28ccf03a5 0x16dc57b823906d2 0x1e941d285cd15f6)))) (q (q (q (w 0xda64d48a27070e 0x2442513ce3d0d39 0x23ea515c9130b12 0x37c44434a339a76) (w 0x335437b4a3991ea 0x28ee55d845500d6 0x21bc28280270e3d 0x3a92282c92f1072)) (q (w 0xeac4e9850d07e6 0x11a418e486f9a86 0x145c28c8e9e947f 0x21be48e886f13a6) (w 0x293607a80f914d9 0x110c528c2411de1 0x2d4252bcea908e6 0x247404684ad028e))) (q (q (w 0x4060808d9e811b 0x29760138d2312a1 0x20041c385d512a1 0x163c2dc8b7b1742) (w 0x14fc1ee810114ba 0x29b446384ad1726 0x9c03c807300fe 0x25a039c42700ca)) (q (w 0x1940398a5d0942 0x1e61ee808d084e 0x14fc2568d1d1de1 0x1e62c78b2500f2) (w 0x1d8c21984551481 0x5dc03c8d231d96 0x204c297802700ca 0x402039c08d00e6)))))) (q (q (q (q (q (w 0x129c36d88c71a7a 0x22c778407380e6 0x23c1a7883280f3 0x3bc403c887d00f6) (w 0x248c0a98b8280f7 0x5aa03fc027112e 0xb403f408b8d2e 0x129c36d408d80f6)) (q (w 0x21f4032808a812f 0x31e426b408b80f2 0x4063ac85db07de 0x4d4080844b0f51) (w 0x23ac1a68903155e 0x246c49280270cbe 0x134438f41019142 0x2adc37d878f02da))) (q (q (w 0x14fc1ee84350eca 0x22c08f8101090e 0x4c01385e700ca 0x247c297807910fa) (w 0x25c751891d124e 0xac0168d2100f6 0xf7452e4013811a 0x25c032853f0117)) (q (w 0x9c09484d68203 0xd342a381508253 0x40408f857311d6 0x21f44938129090e) (w 0x4a64918097123e 0x1c642dd8705027d 0x10341df8b8f07b6 0x2dd452c85710892)))) (q (q (q (w 0x47c37a86f7183e 0x134425a810102da 0x179c3268065090e 0x21f4011891b124a) (w 0x13c44918927123e 0x25c75180130252 0x1e403d808d123a 0x8e015802d1a42)) (q (w 0x240c2a386ed10b5 0x8c32f88eb069a 0x23475180131246 0x1e443e802700ca) (w 0x348403d8097123e 0x197a009c02b005a 0x1bb4481402380ca 0xe2432f88eb069a))) (q (q (w 0x21f4013806500fe 0x121c2a8885b00e6 0x15c2015c0530a7e 0x1bdc1f78a59081a) (w 0x1d640918bcd183e 0x32c407480ed0d96 0x14bc450891b0246 0x23aa016c85b10fa)) (q (w 0xb4481834d0cbe 0x121c015891d1d46 0x19401e80530a7e 0x1334039887d0bce) (w 0x2472015c5510b3e 0x12b45a8853f0116 0x4c032802b14da 0x1bb2015c59f099a))))) (q (q (q (q (w 0x21f40328903004e 0x13c536814d10b6 0x1cc00985510056 0x3bc0e0863c8057) (w 0x199c47585b904e2 0x12b450f8ba116a2 0x249c2c78b2514da 0x4c01384cd0056)) (q (w 0x367a015c07310fa 0x2ba453680bd143e 0x247c009858f164a 0x1b446cf402d8056) (w 0x1cc43e802700ca 0x283a039c02b123e 0x29b405d8b6718ca 0x129c0098073009e))) (q (q (w 0xae016802b123e 0x29b407e800f10f9 0x1552016c0d70026 0x9046ed8aa91716) (w 0x295c38f892280e7 0x14b203cc4f1004e 0x1fec495407b9156 0x2e9c52b892f00ff)) (q (w 0x1994265866900f6 0x384475828d018e 0x13c44938839001e 0x13bc21e839f09d2) (w 0x29b4255802d141e 0x2814572400f8026 0x2654618872d056e 0xc5443788eb1256)))) (q (q (q (w 0x4e40078519125e 0x249c490802700ca 0x13bc1c484e909e2 0x12ac0168a0f084e) (w 0xac481801314da 0x21f40488ef0801f 0x12ac0168a0f001e 0x3e043801314da)) (q (w 0x21403a834f1099 0x24aa016c02b0112 0x26bc230878f00f2 0x9c491816b104e) (w 0x1d6409887d09e2 0xac0aa807300fd 0x24406086650cd2 0x2e9c49784e909e2))) (q (q (w 0x1d41a780bb0186 0x13bc0488083087a 0x2ec08f800709d2 0xb4536800f0186) (w 0x3bc4493801300ca 0x1c1c1fa852a800f 0x2eda007c67306de 0xd9c1d580138802)) (q (w 0x2ebc6098386805b 0x1d60c68a4280e7 0x54203cc2871245 0x1ee1c18cfd0a9e) (w 0x123c03fc1390a71 0x260c54a8958810b 0x22e2ce859712ca 0x211c046c18910d1))))))))) (q (q (q (q (q (q (q (q (w 0x221454e888c8123 0x94416340c39116 0x4061c7841a818f 0x248c409857b1255) (w 0x4fe200880c8253 0x14620080510c01 0x54605f80bb16a1 0x1792011c3890045)) (q (w 0x1ae20a9c3d903ee 0x63c403415589ee 0x26fc353866482ef 0x208c128892883ef) (w 0x286467a8aca8483 0x357c57c42878b96 0x19040f443d99ac2 0x7a61d58b971686))) (q (q (w 0x2f24400802f14ed 0x105c1c3402f9686 0x3afc6098b1c87df 0x17c1d5843f12ae) (w 0xe3c4d488d88837 0x323a20dc05f0836 0x1ebc34e443d8a32 0x128624f867509d2)) (q (w 0x18643238e730419 0x11a46ed83f30c2e 0x142c24f89cc841b 0x35dc4e643838706) (w 0x1e3c55b842e8997 0x135e07089b889a3 0x13921f7c3ab07dd 0x356445e4335866a)))) (q (q (q (w 0x251a295c1a1034a 0x224a296c9751286 0x17222aac8e706ae 0x1a60b6816900d2) (w 0xca2b8c2e10d8d 0xb7c5094033869e 0x39622dcc0e11176 0x2bc29c405580aa)) (q (w 0x3b2c3c481330f2a 0xce01988e48bab 0x632209c4131435 0x313c6c0418d951a) (w 0x124407481668c33 0x10ce269843282cf 0xd2248cc1908a6 0x13fa31ecbef0b96))) (q (q (w 0xf0425e464197ae 0x13f41518a008d2f 0x1fe4347821d077e 0x1cdc05089c906c2) (w 0x63445346a780c6 0xeb40478446831b 0x119c18e46c787fa 0x40c18186d288cf)) (q (w 0x1b461ad80270f2a 0x1b6e1a3835311a1 0x3221a2c345019d 0x24b441840c988e6) (w 0xeac4ab46ed9716 0xbb61768adc8e0b 0x1bb23acc5450835 0x154c2c2805f0e2a))))) (q (q (q (q (w 0x16162588a790a8a 0xdb4416802706d5 0x210406b8a3502e6 0xf2c1d3855b1056) (w 0x15142c28a791942 0x19ac55c436b8962 0x213c504821b0532 0x2b742d185ef0cb6)) (q (w 0x28145a287d50d32 0x1e1c3c2866914b2 0x121c29987551782 0x16241f2836b09d2) (w 0xf2c41e8ced1092 0x20bc650837d0712 0x2c4c42380331076 0x12c42a2884114f2))) (q (q (w 0x29e214cc5530b0a 0x151414c84b119ce 0x31c41542998b0a 0x212c0c1817d100a) (w 0xd4441b88390532 0xdae5dd8aca818f 0x24fc02f85410209 0xf2e2ad882a86db)) (q (w 0x14ce41c80271186 0x15060c581231055 0x33a1e5c3270795 0x20e2299c533062a) (w 0x150406943cb8796 0xc541288835100a 0xa6442583cb06c6 0x1cdc063882d1072)))) (q (q (q (w 0x20dc019802700c6 0x210406b8a1c86c7 0x17a1e5cd67197e 0x155c2a2836d06ce) (w 0x20b441b83630796 0xd9e2588027018e 0xdb639b8533106d 0xd4c2f08b8b020d)) (q (w 0x1c54565896d14f2 0x12c41b682cf14fe 0xd9c1b180c70532 0xd8c23183fb1de2) (w 0x5c3c487688533 0x20f45108ecb0f2a 0x2114417803306fa 0x29e41dc84b1004e))) (q (q (w 0x20b42a28841024a 0xb3e2ad882b018e 0xd340838eb90745 0x17c2368b8b16da) (w 0x12c453c8545059e 0x2aea063c299018e 0x31a14cc06b15da 0x9746ce40c781ee)) (q (w 0xd8e6908032859f 0xe1a1b3c7970065 0xca1b6ccf50942 0x2ba40194317862e) (w 0x203c03588ee8797 0x20a4035895287f7 0x14ce359857888c7 0x355a2a0c5450dbd)))))) (q (q (q (q (q (w 0x31a2c2c84301ca 0xe046c140c781c2 0x1b7e23984428d67 0x3442333c6670065) (w 0x9dc18646ed8c9a 0x320c019430d8652 0x1d56077803e8653 0x37da3b2ca490065)) (q (w 0x31c6c6478599ea 0x1e1e67a8120818f 0xca013c0f7004d 0x9c3574797944e) (w 0x1ea60c588708d5f 0xe543a3817905d9 0xa840ff8cf10e22 0x9c0508b7507ca))) (q (q (w 0x7fe01384c282f3 0x31a1cac17b10e1 0x9c2d344c38312 0x21f43fa85208b4f) (w 0x1502388c7d70a43 0x197402d45418aae 0x1d1e01389151256 0x1ebe5f78da907b1)) (q (w 0x24aa0b3c13302cd 0x2fd4488458d8b1a 0xb5448b47f5922a 0xca3fdc1e104f6) (w 0x28b44494801956a 0x129e2538032901b 0xca144c2890065 0x198c01946778cee)))) (q (q (q (w 0x199633280328cc7 0x16522c7c58f0065 0x9c1b245958c9a 0x15e6013857886cb) (w 0xca38fc0270e3d 0x9c34846738ce6 0x1a4e01386928d23 0xca347c0270d1d)) (q (w 0x1294019449f893e 0x12b62568032894b 0x18da255c4ab0065 0x9c3194637804e) (w 0x18d601386348c67 0xca2bec0270af9 0xa3c01946758cea 0xa361468032851f))) (q (q (w 0x18e21b0c02706c1 0x2da40194639804e 0x164e32685929063 0xca419c0271d9d) (w 0x9c369486f96f6 0x225e01389f28da7 0x32823efc0270fbd 0x30cc01948ab8c9a)) (q (w 0x23466248032918f 0xca46cccb90065 0x9c03148e593a2 0x1bc601386f080c7) (w 0x1bfa050c0270141 0x9c76546ff804e 0x1cb6013872c922f 0x1dd2465c0271195))))) (q (q (q (q (w 0x2dcc0194775804e 0x24fe5fb8032925b 0xca3cac0270f29 0x19346734943996a) (w 0x255e4cd803292a3 0xdf24acca290065 0x2e2c019437d8c9a 0x26565ff80329307)) (q (w 0xb824cdc64d1701 0x2bc401942e1804e 0xaa61548032937f 0xca3e6c0270f99) (w 0x193434049cd98b6 0xece01383b28d03 0xca3e7c0270f9d 0x359c01949d19566))) (q (q (w 0x28066b2803293e7 0x15a2507c0271dc5 0x19346a34569804e 0x286e69c80329427) (w 0xca513ccbb0065 0x22bc01946a58d4a 0x1cae013872a915f 0xca514cda10065)) (q (w 0x367c0194a2d9b46 0x16e013805a9493 0xca383c7070065 0x2fc40194a579746) (w 0x3c6078803294bb 0xca39cc7390065 0x9c75b48e191c2 0x278e01389e294bf)))) (q (q (q (w 0x279a4f2c02713c9 0x9c6f749e7804e 0x27ae01389ea94c3 0x34a534c0271ac5) (w 0x193450540d3804e 0x150e2a180329417 0x39723fcc0270ff1 0x9c50e4a6b8c9a)) (q (w 0xf8601383e0943b 0xca539ceb10065 0x9c4d94a759d4e 0x17e02f80329367) (w 0xca07dc02701f5 0xf140194a7b9752 0x10160138404878b 0xca370c6e10065))) (q (q (w 0x9c14e4105820a 0x29f60138e80853b 0x32ba544c0271785 0x377c0194a8b804e) (w 0xee013803a9523 0xca549cbed0065 0x2a140194a959596 0x230e01388c2950b)) (q (w 0x233a1b7c36f0065 0x9c31f48cf804e 0x171601385c48c7f 0x8f2204c0270811) (w 0x9c177423d804e 0x56013801485df 0x29a54ccd250065 0x9c31340a7804e))))))) (q (q (q (q (q (q (w 0x28860138a208c4f 0x64a150c0270541 0x9c3a74193804e 0x2a6e0138c308e9f) (w 0x1bca309c0270c25 0x193433046f38c9a 0x66632681988cc3 0xca112c0270449)) (q (w 0x2f5401947a38f46 0x209e01388269547 0xa024c5c0271315 0x237c0194281804e) (w 0xc4e189803291bf 0x40a4e2c9c50065 0x9c0cb4103804e 0x8a60138228832f))) (q (q (w 0x1f0a4b6c96d0065 0x51401947c3804e 0x1ee601387b8828b 0xca26ec02709b9) (w 0x106c01940b7816e 0xda61b480328837 0xca354c0270d51 0x287c019400f801e)) (q (w 0x1ce0398032943f 0xca015c02b0065 0x9c29641f783ee 0x1f4e01387d28a5b) (w 0xca045c64d0115 0x2d9c01944a18942 0x288e51180329567 0xca2b8c0270ae1)))) (q (q (q (w 0xe0c0194287850e 0x1e00380328707 0x175204bc0970065 0x9c35345d5804e) (w 0x44608880328d4f 0xca013c02705d9 0xdac01942ed8eb2 0xdb61b6803286d7)) (q (w 0xca2c2c64d0b09 0x38ac019464d8f5e 0x1d6670788128067 0xc9418482170d75) (w 0xb5c16a82b50d8a 0x2452184c6d51386 0x94401d47af8cba 0x2ae61938102956b))) (q (q (w 0x2b064938eaf1241 0x40a561cabd0dfd 0x1c6c6b94ac985b2 0x9ec3694acb8e6e) (w 0x1cb42c48dc8959b 0x258c27b896e959f 0x149e243852695a7 0x2b5e48983b31221)) (q (w 0x223c44389ff0c6d 0x2b8e03187c495b7 0x2c32574c5bd19f5 0x11740f84aed80ca) (w 0x23ac13d819883e3 0x2bbe419890c88bb 0x24544868c19120d 0x11062ab844095e3))))) (q (q (q (q (w 0x23d4579c4f11065 0x398a258c4b115eb 0x306447e4afb8702 0x23d42918a7895ff) (w 0x2c8426a852395e6 0x13c447989170ef2 0x56a26ac4b1007e 0xb84172810d00ba)) (q (w 0x23a4193812f1186 0x23b444c88f709aa 0x7c03186e90e6e 0x20d406e885713c2) (w 0x245c3bc8b210a46 0x12c401f84f111e6 0x2c842918883019a 0xfc27889170ef2))) (q (q (w 0x12c457988f511e6 0x7c27588ea803f 0x23cc48b87791642 0x23d4258803f09e2) (w 0x2bcc47a854515e6 0x6040c280ce803f 0x7e2ad801e80bb 0x2c8406eca8f0141)) (q (w 0x56e0228d08821b 0x19920c2c0c10cc9 0x220c50e42e184e2 0xd5c43c42e590f2) (w 0xb4c01d44b1919a 0x26bc55b829889ab 0x16ec2e5850289d7 0x1aec5308e168a07)))) (q (q (q (w 0x21c449788290bb6 0x13dc4a089851192 0x148e03188330e6e 0x1cda374ca0f12f5) (w 0x13dc41949e180c6 0x2c06502872c956f 0xc7e59c8621063d 0xd82581c2930c31)) (q (w 0x19a43474b0585b6 0x6f419b86ec961b 0x352c12a8c548ddb 0x4ec6484b0f8372) (w 0xe24455803e8277 0x25d44b9802710ea 0x1cb45078a5912c6 0x188450d8593181e))) (q (q (w 0x24213855d0682 0x74c00285ae90eb 0x9542ca87570efa 0x21d46a58b0f1922) (w 0x24213813b0892 0x286c18f81b90562 0x4ee2ad83410c42 0x2844198a8f0b09)) (q (w 0x13c467a851f007e 0x286c2ad855f0276 0xd0418f86210562 0x6e66598ca28277) (w 0x4ec0e9cd291de1 0x2d2c22486e88b0b 0x16be310855b1922 0x112412380d10131)))))) (q (q (q (q (q (w 0x16bc6488b4b189e 0x18842ad813b0b0a 0x26412f86188133 0x186204cc6210682) (w 0x4ee19e825f0c42 0x97e01d85231245 0xcf66d28c9310f5 0x247442f8ab9120d)) (q (w 0x230c193810a8683 0x21ac4948913025e 0x131c0b0410b92d2 0x1c0436687e10f62) (w 0x1862263c2d505ae 0x131c35481030642 0x854312890f113a 0x2843ea8b750c42))) (q (q (w 0x109c1314585810e 0xe722d7ced71af2 0x2c0a34ac6951732 0x161451583370c42) (w 0xc7c2c985af0d06 0x161404389028b0b 0x40c48145858276 0x1bb422f83210dd3)) (q (w 0x18623abc6211426 0x1ec619b86210d52 0x2b7c445843d007d 0x259c4658bbf090e) (w 0x2434a894a887b 0x1ec416c8847087a 0x21a449383370d56 0x16bc2c28911130e)))) (q (q (q (w 0xac437f8abd0eae 0xc7c09d80990c42 0xc9c069443d8b26 0x16166d98869124e) (w 0x25945958c9b098d 0xb6c09781a103f2 0xc9c4618b470616 0x9ec2c982150c4a)) (q (w 0x2dd435786d51386 0x10f42c280a10faa 0x1a5618f80990276 0x2cac355866908b9) (w 0x18fc06981f90642 0xac434a8921025e 0x164c18f813b0c42 0x16244354695887a))) (q (q (w 0x19a42d780ca8eaf 0x32e31086ab1426 0x2cac16d8757098d 0x32c19082270206) (w 0x1a54429885b10ce 0x2845ba87d50b0a 0x18942c9843d04f6 0xc7c09d8099042a)) (q (w 0x19a46538b0e8197 0x89e31086ab1426 0x55a21ec72902ad 0x161635789c314f2) (w 0x283c2c28a790e51 0x313c2c2c4490562 0x89c117822b17be 0x188415882ff04f6))))) (q (q (q (q (w 0x2843ea80cb0132 0x11f40ef42278276 0x2d4c117859500ea 0x8be3108b0f0b96) (w 0x294c24c857d1219 0x117c48183610e7a 0x1a3c4e583608933 0x112411384988b5f)) (q (w 0x1bb4190822b17be 0xac4065822f1426 0x4ec04c831f0c42 0x89e16d85ae8197) (w 0x191c117c449141d 0x89c49144998c42 0x19142dd849912f6 0x286a2d7c13b0c42))) (q (q (w 0xa4234ac62117be 0x164408888df03ae 0x243cb8561084e 0x19cc34a89a9083a) (w 0x6f415885af1a96 0x32c04c831f0c42 0x16a088c29305fe 0x1aa44f641d7848e)) (q (w 0xac448c845f044e 0x15840eb8ad4844f 0x89c19b86ab0992 0x4ec04c831f0c42) (w 0x148c01f41d78222 0x102c148c41b044f 0x98461d85610bc6 0x18640ef84c9048e)))) (q (q (q (w 0x240c49183370d56 0x188410a82b103ae 0x32c09d8099063e 0x126448641d78222) (w 0x286c149c3370456 0x32c310811103ae 0xcdc2c286468223 0x26418f81df0456)) (q (w 0x4443348c9d0c42 0xb4c38341d78276 0x1a5439b89a902ae 0xa4c4b18865078a) (w 0x15f20abcc9d066e 0x12640ab42938f1e 0x19a464e822b03ae 0x4ec04c831f0222))) (q (q (w 0x2d2c0e941118196 0x154c0abca791626 0x32c0888a850c42 0x32c50d81568223) (w 0x44419086ab0992 0x17c11341578c42 0x91c20582151d3e 0x4ec13082b10e52)) (q (w 0x13242b0841d0c8e 0xc7c0ab81df0d56 0x4441908a1b0132 0x1ca414880cb0c42) (w 0x102c09d82150562 0x10743238261048e 0x55c35584c90ac2 0xc8450d8099063e)))))))) (q (q (q (q (q (q (q (w 0x74e06586210222 0x106c0ebc25f007d 0x17c0eb42278562 0x9840e982271d3e) (w 0x102c20e8647048e 0x13240ab81df0ac2 0x44419086ab1436 0xc7c04c813b0196)) (q (w 0x26615882150c42 0x32e15f8dc30579 0x29bc44f8b550461 0x21e2088c0651166) (w 0x4ee47488f30452 0x55e0028b571659 0x28020e9c3c9167d 0x2fd44ed85870cd2))) (q (q (w 0x255c082838911f2 0x1aac05e81f683af 0x19a430386650666 0x33c2de89db0f92) (w 0x274c47c85dd11de 0x23f40eb807318c2 0x153425383d719a6 0x1e3c4d68b390a92)) (q (w 0x240438f87911392 0x29d405e8a4883af 0x143a0efc9bf0796 0x2aa448088f5068a) (w 0x19a427889d319ea 0x2e4c2c881df1402 0x382c05141f7894e 0x114c22a88fd101e)))) (q (q (q (w 0x28c268857c8147 0x89e2a288f48147 0x23bc029804d0146 0x265444d8389079a) (w 0x28b40fb89f312ae 0x20c45c9838707ba 0xa3c15484a710de 0x1362c881df0796)) (q (w 0x27cc082889b0fd6 0xa3c2538b9319ea 0x5a2051c1df0796 0x1e641eb86fb01ae) (w 0x2de447a871f0a9a 0x273443c89f309e2 0x77c253814f0296 0x16d40eb804c820b))) (q (q (w 0x27cc5c2803109e2 0x151447a8a491452 0x28e253892d0146 0xd3c3f581570099) (w 0x129c5c980a31136 0x24b40ef83cb051e 0x13408f8104809b 0x28e33482e0809b)) (q (w 0x14545bc828111e9 0x23aa082cb390a2e 0xd2c42b84850c1a 0x2de447a84f10282) (w 0x5a406b8e948283 0x129c08f814110f2 0x23d438f87990df6 0x50647484f116f2))))) (q (q (q (q (w 0x19e40a5c55110ad 0x23ac12380fa829f 0x53c43c834b090a 0x2e4c06b8cf513a6) (w 0x129c47481411492 0x1c7c3cc86fb1386 0x4142788b7911ea 0x3f42b740fb825a)) (q (w 0xffc52481ad01ae 0x1e6437d804d0a7a 0x13c45bc88f50e3e 0x41604b806501f6) (w 0x5ac0d6814710f1 0x414418811f16fa 0x1340f18065012e 0x1c7c3cc86fb1352))) (q (q (w 0x3ec2788b7911ea 0x11242b48878812f 0x47c44d8c6b0292 0x164447a8b5102a2) (w 0x129c4ca8b11171e 0x2acc06b89f3009a 0x290c2df40fb812e 0x19e44d7878f0a8a)) (q (w 0x514474887910ae 0x2ec44d87eb0292 0x23bc55980d713e6 0x1342c784cb140e) (w 0x416253809701f6 0x1bc03686cb09fd 0x10bc21a871f0896 0x1bdc4d78a590f1e)))) (q (q (q (w 0xd3c0a788e8825b 0x226447b812d119a 0x23bc06b838911da 0x2941ee80fb12ae) (w 0x3f443c80f5106a 0x20c4201804d035a 0x25c4f98ab3020a 0xe9459c40fb844e)) (q (w 0x255c0268591020b 0x203a026c0fb012e 0x114c5074097831e 0x15240dc838681f7) (w 0x4b62c78cc10c2a 0x13401f874f1201 0x293a0a0c91714a6 0x51659c867319ae))) (q (q (w 0x89c07d88fd0282 0x7e00f8af48283 0x5264778aff11e9 0xf620a7c7d50141) (w 0x95470f8c21055a 0xa2c19d415184ae 0x6e6108891682af 0xd920ebc48f0449)) (q (w 0xb6c0aa41f794aa 0x7c60f88a0e82ab 0x84623082510c6d 0x89e4dc81391b0d) (w 0x24ba12ac963121a 0x111a12fc9231846 0x42401480310a76 0x2fc6938315017e)))))) (q (q (q (q (q (w 0x2cac18985de8063 0x6dc1c3803707b6 0x6a40d981ad036a 0x1c145c6831d020e) (w 0xc5405f8a150f4e 0xc424f84e309be 0x177c21c8e66806f 0x6b474e86050632)) (q (w 0x3bc2084c1a90366 0x127c08482618112 0xb42c78b2c8213 0x10041e98c0c805b) (w 0xa060498ad9137a 0x22cc1a78a1d113d 0x2fc06b82310112 0xa3c1408108851f))) (q (q (w 0xb401b849f017e 0xc426f84e301f2 0xf4454a402d862a 0x1004300841f070e) (w 0x127c0498ad9137a 0x6cc0da83128213 0x2fc01681090112 0x3e401b84e309be)) (q (w 0x9840db402d8062 0xc407c80bf005a 0x2874043889e805b 0x111c200877f1166) (w 0x2fc06b80f9005a 0x1c52016c03109c6 0xc426f87b9045e 0xb40838ef1069e)))) (q (q (q (w 0x8c2016c0bf062a 0x22aa01bc0650b4e 0x137c271802d097e 0x4c778402d8062) (w 0x6a40d686048027 0x1cbc1fe80290026 0xc427180bf005a 0xa40b6877e8027)) (q (w 0x111c05f80d700ca 0xc42718917154a 0xb45db8ef0805b 0x2412016c03109c6) (w 0x14ec0164109869e 0x1dfc0148c9e805b 0xc401684e3017e 0x2ab422341b38026))) (q (q (w 0x245c3c48885090e 0x6d6018802d09c6 0x6d20dbc3dd088d 0x23a20d9c1b304c2) (w 0x1b420dac8f3044e 0x25bc490823185b6 0x10143574281844e 0x6d4140845f1206)) (q (w 0x28413d8d4c836b 0x443c6889f0b12 0x11242be82548023 0x3bc45db844507ba) (w 0x18c2d3878f00ca 0xb406b8087090e 0x95601884e30366 0x35c2d38065193d))))) (q (q (q (q (w 0x6cc009802d09c6 0xda009c03104aa 0x1112016c0bf01ae 0x6ce64f803790ee) (w 0x4c01884e3005a 0xa46018106805b 0xc5405f802d0366 0xb6009803109c6)) (q (w 0x27c049834f113d 0x10fc45983dd031e 0xc427184871706 0x1dfc18a810700ca) (w 0x2fc009802d0052 0x24c21c86048127 0x2fc01481a9035a 0x11b44014029805a))) (q (q (w 0x138c0148445088e 0x6d2014c0130062 0x4645538711069e 0x29fc23984c10322) (w 0x11141ee805908ea 0x3bc40448bb7006e 0x4c0148005020e 0x35c18a803109c6)) (q (w 0x4e0b980bf090e 0xa6270850d1421 0x126a016c5d9148d 0x6e425a80b3187e) (w 0x10403783910c4e 0x230a018c5a70f2a 0x1d9201bc0ef169e 0x1de413884d9090e)))) (q (q (q (w 0x24e07289170da6 0x2ce49980ef1405 0x350a05fc34911a5 0x192a08ccb110026) (w 0x1d8c3d9842f0f3e 0xdd41b989170dfe 0x2d4c4a041738bce 0x192c224860701a2)) (q (w 0x1bfc3b187b3085e 0x179c1ba8373122e 0x5cc12380bf1236 0x33d408c41739262) (w 0x21fa0b7c16f035b 0x27a407781b386ae 0x9ec32d87d90ef2 0xd820dac37706f2))) (q (q (w 0x246c4ec87ad0606 0x25042e586a484ab 0x1c9412a82d305b6 0x27a43bd89c30df6) (w 0x6d4776887f01de 0x3bc448280bf1236 0x27c49a4281810e 0x11a420b8abf00ca)) (q (w 0xeac1bb837513a6 0x1a4c4a0428f8232 0x1bd414384bd1392 0x9cc13d82470492) (w 0xd7c1778a37102a 0xdec45280650106 0x13c4778859f0c4a 0xa3c41d82d90232))))))) (q (w 0x21c48282811266 0x9ce05f891b02e6 0x9cc22284770335 0xa3c0b183ab126e) (w 0x21c48282811266 0x5fc0bf02e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(3,71032878373012853006155840),(4,136905372663886),(6,1558308699096408090),(7,1121513968651141234),(8,4746653355892999837050313785360439),(9,14161666199),(10,29233222134314316329596799643072931737703702249482),(15,119309226369078),(17,7342448203917374709791),(18,72846304000435343800713398),(19,481935193277063238),(20,8006855315719552426126),(21,8670956108524597166144),(22,9187564034427402395801),(23,69823804979453883109982376),(24,2312449737668424247285254487007254),(25,1121515066619011186),(26,8560329705974331482318),(27,26296534919090934823247901),(28,1121523315909451977),(29,4362534960),(31,14362787926),(38,986406528108871734),(40,1062978718636040331),(42,8670987648569691291822),(43,103367400792108542871592982),(45,4362567728),(46,1117016414861123641),(47,119861197521010),(48,16174686353),(49,413),(52,963203791195364248658964037649),(57,1058472920589369458),(58,1085496718383448252),(59,12885426230),(60,864770849491124248),(61,581898015011997952938223976583),(62,1040445877024596103),(63,12765556771658043711519),(64,7084369463005371957271),(66,104576326557677776622018591),(67,187),(69,1666451723256750181),(70,1035951619621830684),(72,1035951616198672408),(73,75259838525024071626186777),(75,1013409981984587792),(76,16174653495),(78,4868357723079779336619114633617434),(79,3357676757270472679438),(80,420),(81,115456573587507),(83,960738189015586725194300145681),(84,1414190210337841178),(85,75264524574545525981036622),(89,1540348724801626143),(90,1099010266178748593),(91,9187537018878160076914),(92,319901318402528953920729856787854046470280),(95,72846304036408606488715295),(97,7505070978810781734718419558088734),(98,9150512907648506642489),(99,1013393482733314071),(100,72846488553454371031695569),(101,93702598165047054264844328),(102,1013409982387240976),(103,1116998272919207993),(104,66524816007216),(105,517946946456313882),(106,1013415479542808606),(110,343),(120,124257096343666),(121,118477903405421912725274630),(123,193),(125,7584096335),(127,2292159902540304564310505339240477),(128,614091105900292572029103235270),(129,4362567736),(130,127008291610823),(132,11744600122),(133,4746623647146921537925904060579895),(134,517963990832963606),(135,103367400738063147178860569),(136,47524444648866386333053929133809156230),(137,436884901942657053),(138,465522895143708307142464802077541291606022),(139,117269494288329120636485649),(140,127008090284239),(141,3408064),(142,1058466322848489614),(144,136903694680245),(148,106394327572154627270574144),(150,1085496718316494962),(157,8043618185734217187342),(158,75264635318065312367788238),(159,1062978718568669323),(160,8670956103025092583478),(162,1121528814138777714),(164,8855446074959027961910),(165,120408737497116),(167,371),(168,9187564043225642967215),(169,136355549880457),(170,4464621025927757307959),(171,616566985905080858782836637848),(173,104576326557677773400432651),(174,2271899778879121177442568313651206),(175,1121528813467541680),(176,112443752355270242096021554),(178,1115127105272572548936901141727481802067623942),(179,856757880895007686586643243027),(180,157232243359766),(181,157232243359758),(182,157232243326990),(183,1121528813870309583),(184,8120967248),(185,8892371088298805321783),(186,11437499272096353927190),(187,1013395688333213712),(188,9774940824157369249809953751065190916739494461450),(191,837756952133451792),(194,1098993768202395762),(198,132506923270320),(201,247617327665806401165731291165),(203,4464621021529241034769),(204,70730646814484620961644594),(206,75264635367604908268863694),(209,203417369329699),(211,91819019944070),(212,94018043199622),(213,100953275899617767240359950),(214,1121523315238363340),(216,14905419600110310195234),(217,11744600094),(218,6456878387588743258167),(219,113812742193227),(220,47834259308566),(223,503637843795665278203456558679590902759458),(227,1324087979945549830),(228,1324114368224616454),(229,1121523314097250473),(230,972895730301067431),(233,127008157278374),(234,1013423176392753176),(235,522480784801194034),(236,170976138706966),(239,8338914727845095194738),(241,119310971953294),(243,1612345298024603689),(244,72846304045475188767637681),(247,10552519497145680912406),(248,2292159902540046309893472935878690),(249,8855274888140710928435),(250,12766061192959392145434),(251,194068164837424),(255,43432789884945),(256,1342130966025822218),(258,1121498023584948377),(259,1058466322915647630),(261,1040445326933483655),(262,8892389103253648261258),(263,34760233285631685872205855),(264,13577312604388260847633),(265,1053944578930204810),(271,136905372737712),(274,63779392602162),(275,3357676757270472679446),(276,50031738740750),(279,1712225),(280,4464404832252774834198),(281,71335294173751263511289996),(285,819754099772031030),(286,409860005374976025),(288,8633940996796946661425),(294,9187514500331140137160),(297,277328793864097631546246447120),(298,53175408086533501054597967941644771359),(303,9150593972435423985728),(304,13892706443),(305,1121528814138654798),(307,127008761258150),(309,199018785882147),(310,136903694032953),(316,1058470171138973835),(320,1085494509628317751),(321,2312442300355490579888528234397714),(322,289712427268387664956875931682),(323,9187564043225575850098),(324,99517816004722),(325,1121528813870317737),(326,100617327632498),(327,596756922334668318271326347295),(329,27649646672),(332,827030392408698227366784393233),(334,6107578394),(336,58830449360938),(341,10551947467966604615705),(343,10884029392041627942946),(349,2066283055127776673814),(354,9187564036628304756881),(355,35738087718941),(357,1121528813064675473),(359,1085495067438080145),(360,1013423729169260689),(370,64684246675877801239207990),(373,2028399433919380983149711151349784),(374,1085494518890553458),(376,1121530462734835865),(377,8634058098081557733406),(379,9150670557278186832060),(380,1058459725644046478),(381,1085494517749383337),(387,1013415479542808592),(388,71952335094392443547660377490425331735),(390,11585073224685896048666),(391,2028436574841048498591740620718111),(394,183),(395,1121525514999611506),(396,129207784546474),(397,13355924648406880313355),(399,16175030445),(404,8707921675711564857458),(407,247606446115881701997610811420),(410,75264635322574959376261330),(412,103915124400186),(413,75264192533143952200892568),(414,767579045237236939775961128998),(416,7600923351761841406008),(417,846816880043695580120248672326),(432,175926223011896),(433,1058472919313989746),(434,175926222979120),(435,136902956515442),(436,8892371094353368219762),(437,1121523315909525618),(438,9187446934790850691186),(439,1121508469750571122),(440,7626800101776549316084055187292256),(446,8043753311868269699187),(447,972895727079022663),(449,9187514494833447780466),(453,120410416431246),(455,132505379938511),(457,129207314800782),(458,1116980129030930460),(459,9150666051479267909830),(460,12027664488512367419398),(461,8670987639222433071242),(462,132506722181320),(465,936862535436583047),(468,436884901674221593),(473,517972787932479526),(474,792729753094307879),(478,891425031574052344718489354278),(483,72846340929954487597588656),(487,1058466323519627465),(490,193521630584849),(491,118211594518678),(492,9187564043223227007144),(495,1085497268072358096),(496,66196141802114400809312278),(499,8523382166934332252302),(502,12175328513094859710474),(503,8523364152535823220878),(504,8080642292017880490119),(506,136904298930380),(508,1040449725315334286),(509,7600878292668978028559),(514,1072108970797933207916078424086),(516,2312474499490712752606993862410274),(520,1121523864255914168),(521,269902968788146322503121567778),(522,8855446075510126411918),(523,113813212414094),(525,1085494518420791410),(530,777474102996887604790609461278),(535,1504246261309063238),(536,2312442301262406305528384630046738),(537,100948589850123809736286222),(538,1504245711217672206),(539,4746638510286148794878871739301968),(541,1085495068646342801),(542,792356586808465621361402019936),(544,136354006221005),(550,123314603015258981840576578),(552,1855545175393894417),(558,579425458704555253046377447483),(559,9150449853955188408377),(561,9150512881256066441231),(562,13577853039091116417041),(563,1058469621383405766),(565,132506923524272),(567,104576326593708772664172570),(572,1121528813870391501),(573,132505379938449),(575,1121528264315601077),(580,2951834876848101343246),(581,2332724718724998253256490438705158),(584,100949475338879192359165966),(587,12470404365078758055954),(591,118211795902578),(592,9187451444438664429682),(593,1085485721589465289),(594,117112149532786),(595,120410953375858),(597,118211661160562),(598,120410684416114),(600,12214255646),(605,1666466566462398514),(606,277330306866150144393750085666),(609,1013396231512383511),(611,33801217360022313011377338762068873468206637219874),(618,12415672368),(619,10551947470167238500377),(620,1540279456911474710),(621,1540279456911376406),(622,96723216208178772049739824),(629,124829560836968210466332689),(641,7464543298711831151550780046180406),(642,1116998270905491520),(643,2434136767347830231678982132613144),(647,544999333096521784),(653,136904298897592),(654,123709622419609),(655,136903761952921),(656,8855301933380122640414),(659,104579868404599722252656671),(660,10551947485560669921311),(661,1630431714076123171),(662,8634085146068742004762),(665,1585333595798175824),(666,409872648148041742),(667,190221619118106),(668,1558295504352788506),(672,1053969321498902735),(673,69521536649080876564021362),(677,1040445326866129038),(679,14698479773),(682,16643981342),(684,1639371844329545772),(689,12765583798204147130397),(690,12618009843415447429145),(691,1585333595798102089),(692,436893146400636950),(693,7018293144695921571928420030791706),(694,114363102503110),(696,3568255355679117545971117879083974054243409926),(697,3247018808627060531226),(698,126458267345102),(700,193520556769360),(701,1585329197751664657),(702,23623114832),(703,124523824041332732282282032),(704,1117024664621293736),(705,96722109214379864847237176),(709,194621209395299),(710,886437612163876186140134916160),(711,129208120270962),(712,15705358563),(713,15436898419),(714,15705333875),(723,2080555022),(732,4464359791307088150553),(738,145657469730896578290034604044681771958290),(739,297137347494716231541116469282),(740,117570471193471488694116358),(746,50032745373715),(749,123314123386405015691821122),(752,8855486620552029077654),(756,1085496717980852429),(757,94904698711896048877920306),(764,792375319292005981896594251817),(765,1013429773194182672),(769,124528251687765581784162329),(776,8892317050057791193245),(777,48384350666774),(780,132506990379184),(785,1099010266178748588),(787,463919145969901590),(788,2332724719933924086383570313297926),(791,65893541556476892053700639),(793,1657386792527921232),(794,1657386792527921200),(796,1657386792259289136),(797,8855419042361449373723),(798,75264524642109967228846253),(799,517946396431958042),(800,136129065463146919049809389030130734678022),(801,4169432579004432842800),(805,199027308986435),(806,75264524642104469267742834),(809,1000285777286429109445917474850),(812,1012669107979486760398422941730),(814,8855301932278463569979),(815,3210102802481504575502),(816,7505070978810781986970028349177906),(817,134155586650226),(818,134154512908402),(819,124258908258418),(823,8634112177563386011744),(824,1675405039931916340),(825,16712114290),(826,136905641074802),(827,136905640812658),(828,1288061931101593622),(829,846816881224440323224990384150),(832,136355884990579),(836,129206643695786),(837,916146359274931756155043266610),(838,235301998436383),(839,1693419988130267192),(840,1693419988130136120),(841,1693419987324829752),(843,277330306866190676790396420130),(848,1080987069696835665),(850,136904768422002),(851,1349336658593059352075972732727893606598508578),(854,9150670557278186627245),(855,432),(856,544997684231733304),(857,132504910004400),(858,1441218405574451217),(859,226506979418189),(860,4464621025927824416824),(861,175926223011888),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,193138594659002634868287946758),(866,14315123789751604543522),(867,8670956121173276352647),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,2398342472750273388566),(873,30790016974870),(874,3547451),(875,117570471175457090184601610),(877,1499200),(878,8671005660219488985293),(879,1085491219147604110),(880,1121525511442636914),(881,3514649),(882,3547417),(883,123616834470152191827386402),(884,864793387063525432),(885,8855364983771751915550),(887,936862535235526801),(888,66528238829624),(889,7505070978810781986962331767668786),(892,1558304301049831450),(893,3547423),(894,14499591230488700059682),(895,416),(896,14794739135668052885538),(897,14499591248083033849922),(899,136903694680178),(900,3186983),(903,1751932143837470730),(904,74962256118053584034201630),(907,11437526296992653131814),(908,14315123807345938333762),(909,3383607),(910,5050894460773731803735194545209366),(911,23623114840),(912,8670956116774760267930),(914,3547447),(915,8707921672960638042284),(916,9150593972441799458873),(917,32989308665882),(918,424),(919,1058466322848465038),(921,247606446115877198397983440924),(922,80273610948675),(924,1121525515335155826),(927,72846451650959024357851345),(928,3187015),(929,1794261),(930,3219787),(931,8855301948774091194416),(932,1121528809910419486),(933,14942313105852063088706),(934,15052993570294320398402),(935,193522167455831),(936,13208413748962376736809),(937,3285353),(938,963870379506655255),(940,9150449851753615007760),(941,1085495067505189009),(942,118210990121095),(943,1292580927314640918),(944,32040223802813787805122570),(945,3514703),(946,136903291977842),(947,1085497268071874717),(948,7017998479299016757760075512365062),(949,282280555275775397087943393298),(952,1558295503815794719),(953,4219253764885110406635521900691482),(954,32438948806682),(956,3514711),(958,129206173704365),(960,3383643),(961,8043600154838469697559),(962,75264487744112172197150889),(963,1121514518406955189),(964,3514715),(965,10552501480541370179610),(969,8296332496021207130562548075782162),(970,2080587798),(973,1080944184179867760),(976,7084369466306188484638),(977,8043748801118460821618),(978,132506923507916),(980,1117016412377776156),(981,1116972981198831736),(982,1288077325875011610),(983,8855301948774091194429),(985,3416427),(986,9150422813657874776121),(987,8043708259925788049435),(988,67707889516604968001536096),(990,10552519497145680912398),(993,65894058065325255210238030),(995,1121530461929537689),(997,1085494517279613073),(998,6510280784),(999,63779392733266),(1000,3383667),(1001,6510206993),(1002,3449203),(1003,9150449851754554531870),(1007,396364600662482975),(1011,74962256262186366174625850),(1014,116009685147786),(1015,986402131404865678),(1016,129758144512205),(1017,9150666030035837517881),(1018,886437612163849164542370693178),(1019,8855301933380122583070),(1020,66527433523256),(1021,52174531574135881825911143057186021425),(1022,132505849700559),(1023,1121523315305160857),(1024,1062978720179241074),(1025,14161633480),(1030,9150296712870456139806),(1036,792729752825061391),(1043,3579064711049407315982),(1049,794712),(1055,1085496717510836369),(1062,65894058092349051997651008),(1066,1116992773347090489),(1072,950361788171845811),(1089,963870386419859479),(1096,10552181678238582693913),(1098,8634058129426230091926),(1099,3579064711049407315990),(1101,819735405792378934),(1105,8634112159971199967296),(1107,132506923434160),(1109,8043753311868605218931),(1110,132506923573424),(1111,8338874179505261527154),(1113,981864992377716826),(1115,70730204160228680669446282),(1117,1288059732078313497),(1119,1058470170803470504),(1121,1441187618846343197),(1122,1085491219147350155),(1123,9187564043225643262066),(1127,2398342468350616248334),(1128,9187564043226247241842),(1130,8486322015906839584791),(1131,8855365002463449587776),(1132,124259244089458),(1133,29922832695026112912244742),(1134,1121523315976560841),(1135,1121525513388925042),(1136,1058472919582457970),(1137,579421832554398342737652990090),(1138,1058473471284658290),(1144,8855274878243026100282),(1151,10551929455768729018397),(1156,9150593984536695742522),(1163,428),(1174,15168348274),(1183,124259109585010),(1185,1062978720179503218),(1192,8523377665534265466995),(1194,59487983428382150590640564383324520527),(1195,986407080079966322),(1196,9003029041347177382002),(1199,8043618172539943247899),(1200,436884902009831455),(1206,136903694557298),(1212,7600923335263932358715),(1217,7969961827575354515570),(1221,7600878292671192621082),(1224,1013429773462618128),(1226,8080646800015688802418),(1228,8043645190834743615543),(1229,9187460451637516640371),(1230,1639370194860736556),(1231,1013412181276311568),(1232,968387732626915470),(1233,12322934001327489499206),(1234,8043618185727237677083),(1235,196819561537571),(1236,1777873),(1237,113813011112078),(1239,3383583),(1240,2629919),(1241,2398346975798534291481),(1242,9150621011627119288416),(1243,9150666047626010296409),(1244,1288079525166702614),(1245,708176663915671796788658708502),(1248,1058459725644292241),(1249,3547457),(1250,1121515066552057970),(1251,8596691698438763839505),(1252,3449209),(1255,8264979067335235330075),(1256,136904365719666),(1257,119311441690777),(1258,1085496718316134569),(1259,3357640720776872411165),(1260,11437373169657520209951),(1262,8486484160886587252763),(1263,10551803352778528759833),(1264,321),(1265,436899197472956447),(1266,53332421484570),(1267,32989308600346),(1268,188022327369750),(1269,43432789852177),(1271,3088695),(1272,931005870987166365753912754266),(1274,70730204092622452745166912),(1275,702645112874147868),(1276,10551929455767118389273),(1277,36574286196931022469922886),(1278,3383611),(1279,8855148803293056737310),(1281,188030850195478),(1282,3481959),(1283,8597218685024632193230),(1284,1630361895557537869),(1285,74962256293718162583183475),(1286,1121528264047395029),(1287,794704),(1288,977397681265098894),(1289,1117025211356913779),(1290,116562259992721),(1291,193521630584911),(1292,1121528813870227632),(1293,136905036890226),(1294,50031738740758),(1295,1058472916428152946),(1296,50029859676174),(1297,968391028141899890),(1298,1288079525166702606),(1299,124256962101362),(1301,8634112156672665083962),(1303,1013423728900579470),(1304,118211527385238),(1305,8634112154473641828406),(1306,72846340956976084891861126),(1308,554652149554246349471216975898),(1309,31133418915283601272782865),(1310,2629947),(1311,1085496716705767622),(1312,105559559454784),(1313,132506923630800),(1314,12885426206),(1315,1121523864993988761),(1316,986406526230118514),(1317,132506923581642),(1318,7932964726946336424000),(1320,1400975),(1321,3514721),(1322,2892097),(1323,136901546975346),(1324,3481935),(1325,9187577554574884929689),(1326,1058472918307479666),(1327,9150404802557900193822),(1328,1441187618577784849),(1329,14362820694),(1330,3416379),(1331,2580767),(1332,931005871798895159290219675704),(1333,74962293205220706565341299),(1334,864771402066083904),(1336,1040449725382910154),(1337,8080642278820318175346),(1339,968387729405624455),(1340,1843400),(1341,68312278770055771986509938),(1342,65894058065304357844541462),(1343,123709286916303),(1344,123159999938588),(1345,8301989711202151415872),(1346,136905372737650),(1347,1085491219147604166),(1348,193520556695629),(1349,63228026216474),(1350,132506923376816),(1351,3449175),(1352,8043744285425212391538),(1353,136904365981810),(1354,136904768684146),(1355,1058472916629209118),(1356,1058473471284396146),(1357,17044175241230),(1358,111829881547431942942285874),(1359,986406530122899655),(1360,9150593984536427307062),(1361,1121520566325100658),(1362,3514655),(1363,1121530462063755417),(1364,123709622509772),(1365,10552375365460568563734),(1366,190229135450194),(1367,123615100291544634567647238),(1368,122407096840658888262115334),(1369,986407080079573106),(1370,62126769504273),(1371,8120967255),(1372,35738087784477),(1373,1288072926217814033),(1374,3416411),(1375,8523382168583667310797),(1376,7342801794834034060705374474338346),(1377,347),(1378,1121528813467664568),(1379,968388282987126926),(1380,35738154885145),(1381,11843327641718031310870),(1382,517946396499173398),(1383,517973337956999210),(1384,1080959577744744497),(1385,9150593986729276547159),(1387,70730646787462470421659686),(1389,911196412728069753011326812190),(1390,12322906976431257542726),(1392,8486340029205837258813),(1393,369),(1394,13208413754460270542886),(1395,7969961830324536705174),(1396,108203325485551235583762470),(1397,8633787858466026315806),(1398,113812741693455),(1399,123157785280570),(1400,8855446074959296397370),(1401,1777761),(1403,132505111175335),(1404,1121528813870399654),(1405,1117015867454496920),(1406,72543814295617704243101838),(1408,359),(1410,1441218405574606903),(1411,252569993078367505851036745734),(1412,7084382987553988771984),(1413,9187577558973267247304),(1414,1693488158186733624),(1417,132506252378321),(1419,3416435),(1420,9150639008432972570679),(1421,1116976274834137143),(1424,12618090910408166268950),(1425,72846488503903778604712080),(1429,132506923581610),(1430,8523413684433464967302),(1431,972895730300936330),(1432,67707852753721205614714937),(1435,13651108582383788974135),(1436,1794248),(1437,118211594494102),(1438,8855364996965891448886),(1441,1040455773166624934),(1442,3481963),(1443,11585073225236054728730),(1444,136904835915995),(1448,1058466323049865370),(1449,1121528814205984976),(1450,10551974509357457203214),(1453,128107534688406),(1454,75264635363109005894017224),(1456,75264524642109967430238414),(1458,1040450275608436886),(1461,132502963167313),(1462,1013428127551529110),(1463,14161641672),(1464,1013428127551553686),(1466,3449191),(1467,1040449725315760270),(1471,968390482010407111),(1473,1058466322915647686),(1482,1288077324264357913),(1483,1044962122311327951),(1486,1288072926217846801),(1491,1121520016703504534),(1493,7505387856700126030729720984199195),(1496,1121528813870252208),(1501,136904835916001),(1506,64987548258139110620332170),(1507,1040449725517127830),(1510,1288061931101593614),(1511,11584848044704326213661),(1512,129207784661197),(1513,129207784562893),(1517,8523382168583599734931),(1518,12617969311018801094687),(1520,1121528813870317781),(1522,13577312604388730871887),(1523,33853944681719847509622818),(1524,1085494518957400233),(1525,13577348635934797389872),(1527,1121528813870252205),(1529,10551947485560401289245),(1530,13208413754460270772294),(1532,1288077325875011598),(1536,16711950553),(1538,118761685926023),(1539,113813010128967),(1541,1085487371528036553),(1543,1085496717980942542),(1548,62128917250127),(1550,1040455772629491847),(1553,66526963753040),(1555,9003020034147788226716),(1556,111829918476942290041921591),(1557,1085497268072161425),(1559,8634058125577939419334),(1562,136905574121681),(1563,100949106403997718168084494),(1566,72846488431799447537066040),(1573,1121528813870252237),(1575,132506990485680),(1576,1058462474557808840),(1578,75264524642109965081100456),(1584,1058466323519627468),(1585,1121528812863619241),(1587,118761685827607),(1588,1666466560019808338),(1595,2068998919981883390543564107759622),(1598,1121523315238314134),(1602,901329760518984575619112189995),(1603,1040451924674601159),(1604,127008694198471),(1605,136901546647641),(1606,136905572950073),(1608,1638557),(1609,11437499272096421175334),(1610,136903896277207),(1611,1639371844329496620),(1615,8634058125027579117706),(1618,1085494518957662409),(1621,1121523315976626377),(1625,132506990485703),(1627,1044962121573015718),(1630,26296313544650701335158813),(1631,1040450275608019079),(1633,34759827313132582266462237),(1634,1585329197751664719),(1635,1049465171377447046),(1640,1085494518957695191),(1644,12618090908207934595091),(1646,1040450825364299978),(1647,1013415473569824784),(1648,1085494517279621265),(1649,9187559539076260004040),(1650,262473514573395310948597170186),(1652,118761684885527),(1655,7600896314770914394139),(1657,8855274911783164182555),(1658,136903762043084),(1659,1085496717980590253),(1661,13208386729564038815782),(1662,1058466322848104590),(1666,136904768413877),(1667,30225285546889652440727562),(1669,837768498281513018),(1671,810742502202261534),(1676,864790096045736000),(1677,136905641001160),(1679,986402128183541899),(1684,1117025214175502509),(1685,129207784300717),(1687,9150566928848098377817),(1689,132506923630768),(1690,10551974491763392094230),(1700,12064621012759039246370),(1701,1121528814205984944),(1703,134156593750204),(1704,1121523315976298665),(1705,1765440743427858438),(1706,1819518574713471015),(1708,13355924648408021327914),(1710,1085462078800461854),(1711,124806650757288),(1712,98967590600871),(1716,16174686377),(1718,136903225057464),(1719,247604330274300416515931127814),(1720,916146357061322467309896744990),(1721,11437499272096421175318),(1732,1085497268071800977),(1735,1080987615895617552),(1736,1008905284121591904),(1747,119860593516682),(1749,94911671576630870917136428),(1750,711652309847171095),(1751,9187311814154826997899),(1759,1058470171944280203),(1762,8670956117324985655441),(1763,114363102445583),(1767,1121530463808970936),(1770,1085497267669303441),(1772,129206509478058),(1774,1085496717511073962),(1776,9150404801458388541468),(1777,792729752825872427),(1778,10551929466763845296145),(1784,3209985700644520189978),(1788,9187527987483609186358),(1791,1008892638462214160),(1793,12765628834200420605963),(1794,136903694655641),(1798,12618469225971206258775),(1799,9150404794861318774800),(1801,8855419025868774957083),(1807,1121528813870317752),(1808,8043744286519219970071),(1812,355821206282387470),(1814,113643491624268673533354039),(1815,13208332681419566997542),(1816,16616688715104353277841031299877453839),(1818,1121530463137374361),(1821,111829881506892948957519927),(1824,75262716653999869247299648),(1825,12618550336945597931607),(1827,98967926169768),(1828,856725236208822013031818412063),(1830,7084400999203316408384),(1833,9150422813660022513722),(1839,34759975017706603835285526),(1842,1022435325195247754),(1844,596757829619378413292138127536),(1847,8855401009271242760281),(1848,8855139796093801996316),(1849,71335294263840300300902575),(1852,9150666047630171045977),(1853,981871590654828571),(1857,1035914235689615384),(1860,7084401006901038776476),(1862,1080950232500273168),(1864,136354139668508),(1865,1116979029519302672),(1866,120410953367702),(1869,9150670554528199868616),(1870,1085496712611577990),(1872,981871040697942032),(1873,8486466157489234174016),(1874,1085484072322023622),(1878,109412029908202684592807978),(1881,1843405),(1882,596758434229817130051825942666),(1885,8302021240799134081227),(1886,1013396787307986972),(1889,1558295504352665631),(1903,927827844632526872),(1906,8855419053355559501905),(1910,159),(1912,174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d405f8ebb150d 0xa3c41d80e1044e 0x21c482837706ea 0xa0449981190756) (w 0x2fe77881b302e6 0x4220b9c0ef0371 0x27a43bd86fb0cf2 0x151c49a419b81de)) (q (w 0x1ac1a78905013e 0xddc1ba818b102a 0x24140918e28844f 0x229a139c06b069e) (w 0x9cc40a848104ba 0x2fc49d822710ba 0x2fc453893a844f 0x13a406b85688503))) (q (q (w 0x112423d850d093a 0xc9c4d9883b0502 0x48c12e83491236 0xa0642e834f120a) (w 0x48c140829d1269 0x24dc1bb834f120a 0x21741398815044e 0x66e42e819b1266)) (q (w 0x54434481d30905 0x2d4c12e82350472 0x632139c6151a96 0xd9458282470642) (w 0x2a34648428185b6 0x8d459b8800851f 0xa0439b87d1051e 0xd2448d82731282)))) (q (q (q (w 0xde41a789050c2a 0x109c05f893b06ee 0x2cda0cdc19b044e 0x2502113c37706f2) (w 0x95416982db1c3e 0x1dec4e186fb0e4a 0x46449980ef13d2 0x17a403942559236)) (q (w 0x131475242738b1e 0x24cc49a83ab07fa 0x9cc13d81b5041e 0x24ec1bb837904aa) (w 0x4240cd8931017e 0xdd403f41098692 0x53c113407f86ee 0x46451f87a48337))) (q (q (w 0x42446941b58756 0x4241a8887e8213 0x163c04c8726844f 0x2fc49d8357044e) (w 0x24ec30a810910fe 0x241205fc19b017e 0x42443f80bf06a2 0x4261fe8610817f)) (q (w 0x33f448285291269 0x5a4032811f069e 0x3bc1bb83730cbe 0x3bc501877b0df6) (w 0x89e499835710fe 0x16ec12ac75b1029 0x10bc2d1806b0892 0x1ddc52c8a05086a))))) (q (q (q (q (w 0xdd41b980ef1406 0x2fc49c893306f2 0x89e11389310366 0x10bc035844904a9) (w 0x21740848931086a 0x270c03f88c3126a 0x296448b86af0f12 0x21fc1ba83730e5a)) (q (w 0x24141a4891b06ae 0x4262dd8227069e 0xdcc0848b010b45 0x42605f893906f2) (w 0x2c32113c19b1209 0x42446942558b76 0x9ce1a4891a8213 0xadc2dd8a471405))) (q (q (w 0x2845ba85a90b46 0xb6c16c89411076 0x2fc49c837906e6 0x374139829185a6) (w 0xd92084c8d30212 0x1abc4e18a8f0522 0x168c2dd8645048e 0x181c1b980a116ea)) (q (w 0xde43968b450bde 0x2fc49c81091276 0x96c48d427386ea 0x16ec303864504e6) (w 0x2dd45a285a30bde 0xdd41b980a10e5a 0x24e4084893b06f2 0x46205fc8d3017e)))) (q (q (q (w 0x60441d41098a22 0xf3c4ca425b81ca 0x265459c42739672 0xaa6561807e8523) (w 0x241414882b7926a 0x234a148c8d3069e 0x1e2403f42bd869e 0x24140ef82b685c3)) (q (w 0x234c1588591069e 0x18c2288936856f 0x27044a088150a22 0xe7c334838713f6) (w 0x2ec06084ef0cca 0x24e4469837906e6 0xadc27880bf127a 0x12ac5a884ab0522))) (q (q (w 0x24141548935098a 0x2ee14882b7057a 0x108409f86c70e69 0xaa449a8c610176) (w 0xa4415b82bd120a 0x2ee46981b311a6 0x21fa060c35711a5 0x2ec49980c102e6)) (q (w 0x89a05dc37706e6 0x2ee05d80c1857a 0x4fe059818310fd 0x205409f85111529) (w 0x25042dd893708ae 0x2fd42d189a3085e 0x1cb45478b7514b2 0xde41ba83730142)))))) (q (q (q (q (q (w 0x24e40cd80bb1262 0xaf448280bf127a 0x230c2a8885c8177 0x234c1a4891b05b6) (w 0x24dc3168a0e827f 0x286c190854500b6 0x181c48d813f1282 0x270c5a2864b0692)) (q (w 0xaf448286af0e5a 0x4fe05f893d11a6 0x245c48282e110fd 0x6ca0b9c34f06ae) (w 0x245c3bc88d30166 0x241426b887e8337 0xd3c07e883b126a 0x234c1fc80290e5e))) (q (q (w 0xeac08c8917154a 0x2aa20d9c0bb0336 0x20542bd893708ce 0x2fc49e81b30106) (w 0xeac48b8a5311a6 0x2ec0cd811909e2 0x4bc0be885c8337 0xdd403f853910fe)) (q (w 0x96c43f407f86ee 0x77c49980b31406 0x1e243bc807f126a 0xd3c482858f122e) (w 0xac446980bb0182 0x9e460e873480ff 0x3042c788d30336 0x1fc49b40b38176)))) (q (q (q (w 0xdcc05989311346 0x1d8c05f893d06ea 0x5cc49a407f922e 0x234c060807f027e) (w 0x163c1a781de80ff 0x23b41a988d28167 0x391c453407f80fe 0x163c5f48a5d1656)) (q (w 0x2fe66e81188177 0xeac08c85091421 0x4be2c7892c8183 0x4fe1b181d11de1) (w 0xd8c12180c100bd 0x5ce09f858f165a 0x1cfc2c084a51545 0x69c203844514fe))) (q (q (w 0x4bc257419b83da 0xc640cd800b115e 0xd3c11f824311c2 0x163c59688e506c6) (w 0x199a097c173027e 0x5ce1b1858f059a 0xd8c2c782cd127d 0x73425741b3825e)) (q (w 0xc6403981730366 0x2c09783630b1e 0x16407888be82e7 0x23940f6858f02e6) (w 0x27c202cc12f06c6 0x257c37a85351392 0x156c54b80b90f7a 0x19424383550592))))) (q (q (q (q (w 0xa34203819b0cce 0x25640d3839b0cd2 0x54c5978381069a 0x7b42c783970bca) (w 0x73c1a3813f11ca 0x2e602c8363025e 0x2dc16688030ccd 0x2de0f6858f0ba2)) (q (w 0x2dc05c873f0175 0x4bc47283630b1e 0x24fc14681a6816f 0x4fc0978059016e) (w 0x256202cc58f06c6 0x322449686a300be 0x314205bc0590b1e 0x154c4a183290742))) (q (q (w 0x5aa02cc059016e 0x323205bc06d026e 0x894369810d0cd2 0x179c45182a08173) (w 0x221c07087948177 0x26c41b040f19086 0xdfc32d412f82d2 0x19b425e413f8b46)) (q (w 0x16da0a9c6930d22 0x32fc3f68bc50b9a 0xe1a0b9cc050762 0x23641c3419b893a) (w 0x66e0cd83d6834f 0x7c20d9c1f707a9 0x1f7c01f41cd80fe 0x198a0e7c3890756)))) (q (q (q (w 0x1cc5b241d184aa 0x10644a14073870e 0x163c46c80730c36 0x7b624f84e880e7) (w 0x75a0f8c0d707f1 0x31da0ebc2970546 0x13d402081330036 0x4342d387950372)) (q (w 0x20420fbc07f091e 0x38bc45c41838306 0x14ca113c19f034a 0x13e42bc423f89ee) (w 0xb4c52b87f284ab 0x7660ec82be84b7 0x2dda148cb5b196d 0xeac1cb42a9916e))) (q (q (w 0x46428c8a0a856f 0x96612c892a857b 0xb2649587af0205 0xb3649587af1365) (w 0x85c0f08e311799 0xb243a38aa504ee 0x245c3ca872b13ce 0x245444789811182)) (q (w 0xb8603f87af10da 0x2574177c0ef0f29 0xb2415a872a8627 0xc663d789150f2a) (w 0x3dc778835311fa 0x50c447814d023e 0x26dc2874147828e 0xb320a6c99712ee))))))) (q (q (q (q (q (q (w 0x5342a3834919e6 0x265c16f888f1de2 0x199433487651096 0x292407e80f5017a) (w 0x20ca07ec4ad028e 0x53647e80fd1cde 0x3a3403f8069022d 0x1e5455284f319e6)) (q (w 0x230448b8a0f1066 0x3bc44789151302 0x25dc0a68eed111e 0x151447e80fd12ba) (w 0x265c55b895c81fb 0x29cc3b2854512ee 0x12b407e828d028e 0x10ac3e640fd810e))) (q (q (w 0x71436441178c26 0x3bc4ec82c31aaa 0x33cc170414780fe 0x33f40118b82829b) (w 0xa362a88cf28047 0x3bb42a883490299 0xd3c77880fd014a 0x16244c740fd9de2)) (q (w 0xb7e2258a0e859b 0x1bc08b86cb0bb6 0x1fc3ca85a7026a 0x34d45338bce863b) (w 0xcce56588c28653 0x13a219bc2d91185 0x257407a84ab0a26 0xd2606b8794868b)))) (q (q (q (w 0x245431d827b03b1 0x156c70987948697 0xd4607e8eed111e 0xb821aac18f018d) (w 0x2947788191069e 0x31c07e855b1c26 0xb86776888f06a2 0x3bb405283470299)) (q (w 0x156c17088fd069a 0x1cdc530828285c3 0x4bc4d78297065a 0x3bc5f9803703b2) (w 0x260446088fd0fe6 0x1472141c3151256 0xd1e26685250882 0x2940c782831049))) (q (q (w 0x223c709886d12d6 0x3bb4170834501fa 0x3bc09740a58ab6 0xbc434e88fd05a6) (w 0x3bc41a787ae825f 0x384c0528673025e 0xb841a2892b068e 0x3f4776888f0ab6)) (q (w 0x31c3ca40a58322 0x32146ac412f91fa 0xc54097419187ca 0x3f44478e13014a) (w 0x1c7a052ceed0ab6 0x23f2097c9af0f1e 0x3bb444783150626 0x23f409787ac8507))))) (q (q (q (q (w 0x4be097816885c3 0x5a6052883312ed 0x26dc07ac0f509d1 0x12ac052816909e2) (w 0x2f43b241698506 0xa0c25584f109d2 0x38409740bd82d2 0x212c28c80f485e3)) (q (w 0x12ac0b480bd05e2 0x223c18a88fd0506 0x29605289771dda 0x1b22001c07f0005) (w 0x1fc36540bd80fe 0x5a603f874a81eb 0x1d32141c07f0e31 0x1fc38142f180fe))) (q (q (w 0xd1603f86bc8627 0x1e4a1a3c07f0d81 0x1fc558434d80fe 0xd4603f8aae869f) (w 0x17221abc07f0dad 0x1fc07f435f80fe 0x57603f815c81ff 0x5921b1c07f0b89)) (q (w 0x1fc00a416580fe 0xc3e03f830e802b 0x176a1b9c07f0a0d 0x1fc226437580fe) (w 0x64e03f819286ef 0x15c21bcc07f0d85 0x1fc034437b80fe 0xdfe03f86a680d3)))) (q (q (q (w 0x19020bcc07f02f1 0x1fc018439780fe 0x12ac130879a8063 0x1e6a03fc3f9178e) (w 0x28c36940898112 0xbfc53140a38de2 0xec60b1895e8737 0x347a17fc2ff14f9)) (q (w 0x48c4f3426184c2 0x984027838a878b 0x34c475404f87fe 0x94470742619206) (w 0x1abc4e1805b06c2 0x3bc3af87ac86c3 0x23d41ea880e8717 0x26bc14943c991fa))) (q (q (w 0x8e0118bf90892 0x113c151821d0979 0x1bc43fc89610076 0xd1414142939846) (w 0xf360478a768797 0x8321e7cb0119f5 0x146234861700a2 0xb6c3488651057d)) (q (w 0xf4655d8cde841b 0x212a18dc3e90635 0xd1444780db02f6 0x1ebc19186c506ae) (w 0xd6c4608981122a 0x1cac15a879481b7 0x28143ea84c682f7 0x28401d8589064a)))))) (q (q (q (q (q (w 0x263c068805b0e5a 0xd2a15ac8c11302 0x298a1adc2d901c2 0x37c406b83d387f2) (w 0x18ec48a827b0696 0xfa6021876087b7 0x1cac31f8229064a 0xffe16a82d704f6)) (q (w 0x1c940fe85f902c9 0x1abc31f82290e6e 0x262415a840780c6 0x107e4c788c11302) (w 0xaf44a78407061d 0x263c4608981083e 0xc9408144078b2a 0xd6c425896b080e))) (q (q (w 0x37c4531834b01d6 0x101e48a827b0c76 0x1782217ca530e3d 0x1b1221aca9512da) (w 0x97412c4439868a 0x11061d0802484b3 0x32fa225cd5f117d 0x1d7407c85e50a32)) (q (w 0x46457d8c6081f3 0x7ce0f988fc889b 0x331414d83c30b8d 0x1cdc3c786bb06ca) (w 0x119e07081d888a3 0x16e2236c04306f1 0x28f4582448184f6 0x14041e54483968e)))) (q (q (q (w 0x15f42068045091a 0x5ac3b885630e3e 0x1036552878914a6 0x125417883eb01e9) (w 0xa744f28537002e 0x1e240928a210f2a 0x1141bc4125922e 0x99613282fa890b)) (q (w 0xbee0b5806f0ed1 0x240a24cc0d90179 0x3ca24dc9210272 0x13f441940f3868e) (w 0x2a9405b83570506 0x113c17d449d922e 0xbee48b8789154a 0xc8c19281db04a5))) (q (q (w 0x113e58280d10e2e 0x199224fc50b0941 0x255a156c2ad054a 0x146470244a1820a) (w 0xfe40148118894b 0x2acc21089d28053 0x61625581848843 0x462257ca150885)) (q (w 0x93c36244b589e2 0x130600984e4897b 0x3bc2265cb6d073e 0x1b3417844d18106) (w 0x20f460c884a89bf 0x1a7c52384f11662 0xebc47144e185a6 0xa72002c00500fa))))) (q (q (q (q (w 0x80203ec79519d2 0x1272100c0bd0e26 0x18c3c78a1d1512 0x138e0778a1c875f) (w 0xd42277c0f506e9 0x2dac3fc44f980de 0x4e409744ff8f9a 0x18c4324898e825f)) (q (w 0x1124123868f0b76 0x32945b783d68a0f 0x169435589870c3e 0x1c5c160864f01ae) (w 0x2dd435787250b2a 0x256c07b89290142 0xb06342866909ee 0x76c1bf845b04a5))) (q (q (w 0x19b40e6898f0582 0x87450785070d0a 0x24a426e81030642 0x25fc45e80f709fa) (w 0x18c3f487370562 0x6c1d942c18d06 0x124150437f8032 0x1b444864047808e)) (q (w 0x126491888711ea 0xd3607484d30699 0x3bc222dcb491529 0xc44b341cb8396) (w 0x2c844b740319162 0x142602080148a0f 0x248a08bc1170b4d 0x1b9400a45058a0a)))) (q (q (q (w 0x1e6409a89c30df6 0x30f212ac255112e 0xc9435d450d8892 0x2a3c10684d88a1f) (w 0x258a106c9c90d9e 0x1422086c10d1066 0x26643718aa50e6e 0x245c03187950b4e)) (q (w 0x22c44b2892111e6 0x189c419894689b3 0x252c08b89728a13 0x4dc00a45098a12) (w 0x1bec37282d9172a 0x240c44e890f1386 0x2c8472f877b11d2 0x1cdc00a413781c6))) (q (q (w 0x1c6c09a86e3154a 0x9ec6b981d90e46 0x2484479890b05b2 0x38c09b88b112ca) (w 0x24e16c8092802b 0x4de49582591761 0x72412cc0bd0e19 0x9ec247890a8a2b)) (q (w 0x258a28ec6570caa 0xd743fd4523939e 0x202229acd730a67 0x1bac22a8bb104ba) (w 0x2a6a29cc8810892 0x1c2c1a3806d026a 0x35cc16182dd0392 0x726357872504f6)))))))) (q (q (q (q (q (q (q (w 0x141a16ec11f104d 0x2a3c33d8a8f041a 0x248439d8280841b 0x3bc72f820d12de) (w 0x27bc649420d8736 0xb3a1a3c5bb0d26 0x3bc0ba42cf8b96 0x23e46f2882082eb)) (q (w 0x203c1fd8c368737 0x28ec40f831c8a0f 0x89c1cd850701de 0x4c4552876316ea) (w 0xe6e4c589170142 0x23d40778535061d 0x22d44b88947121a 0x1c9437f8a651246))) (q (q (w 0x1ae444745078d5e 0x14ee43e88930fae 0x397a29ec3d506f1 0x3b407a455381de) (w 0x7dc4f2837501d2 0x278c44945619066 0x298c27b890915a6 0x15a61698ab48ac7)) (q (w 0x5b22b7c1871021 0x56c11445718df6 0x23d447489a50ac2 0x2c5c0d189170f12) (w 0x148a0adc48f0dfe 0x56c07787ad03ee 0x2a9458b808b0346 0xfc24789170dfe)))) (q (q (q (w 0x526550814882b7 0x215a2b0c7ad0ad5 0x226447a88e90326 0x1e540778e2111ee) (w 0xda2b5c3b114c6 0x23cc431896f05b6 0x16064ff8a0e806f 0x506077814111dd)) (q (w 0x32a2c2c4f7022d 0x64c47942af855e 0x23dc44c88e910ae 0x283c21485368327) (w 0x16a617488c28853 0x10f20c9c19311e9 0x2a944e1816b0852 0x46c48b86af157a))) (q (q (w 0xc9c58245af8762 0x24844b788631386 0x64c2d786af1216 0x6ec13445af862a) (w 0x6346a78d890d02 0xf2a0ddc6151426 0x13fc2d384fd00de 0xec2b38247093a)) (q (w 0x243c44e845f1232 0x4e409989a51512 0x2dc52985230936 0x12721e5c917154a) (w 0x243c48c88e90ace 0x127648b8a531512 0x7c47d852709d1 0x2a94214816a8a4f))))) (q (q (q (q (w 0x13c414c45b5922e 0x127624e890c8b73 0x16d440e87cb1921 0x16bc1a983cb173a) (w 0x46c48b8aa5157a 0xe9464845bf9de2 0x35c71084f109da 0xb6c12386d109fe)) (q (w 0x242c18a88f301a2 0x16fc4b1892112de 0x27ac4cf45af8b5e 0x20422dfc189018e) (w 0x2e7406385c5831e 0x23a42df83b11556 0x3bc448b8aa506a6 0xd5423145bf8b5e))) (q (q (w 0x9746ea44639202 0x171e140861507f6 0x2f3c227818910cd 0x298c293827b018e) (w 0x18942e3852b0ac2 0xd4c0358139084e 0x21322e3cef101ae 0x118c2e388eb06aa)) (q (w 0x2a943928ef106a6 0x1cdc5328abd0f66 0x8a408d89170d5e 0x109c0b18063143a) (w 0x230a2e3c5bf0b5e 0xfec42b818f10aa 0x14a41768a628b93 0x156c2e488ea85db)))) (q (q (q (w 0x8a4778835305da 0x1abc55289c30b7e 0x16bc2e38427122e 0x160c0c4878285db) (w 0x171e0c488408b7f 0x23cc16d85bf0da1 0x1abc4e18ef106a6 0xbb4485892112de)) (q (w 0x62442d42ed8b5e 0x3bc0398a628b5f 0x1940f845bf81ae 0x17365458a6283e3) (w 0x20da1efc47307bd 0x11cc2a045d98b8a 0x254c14088ee8bb7 0xf7c0ad45dd923a))) (q (q (w 0x167c30a85dd036a 0xc5435789c305da 0x76c0fe816487bf 0x18fc64980eb064a) (w 0x2874114848301a2 0x254c4a688ef018a 0x252445489070f6e 0x1abc3928163123a)) (q (w 0x148c4e980f08bbb 0x39a422484690f9a 0x4640f484f1003e 0x16542cf816302b6) (w 0xc541ef85dd0bb6 0x12d453141e985da 0x28740f8822887bf 0x2a3c706843e83e3)))))) (q (q (q (q (q (w 0x209c37a83dd0892 0x123c09c8a25013e 0x6ec11c8766813f 0x28e20ddc615051e) (w 0x2a8427b827b05b6 0x12d63b98444887f 0x29c35a83250ca5 0x270c053c345017a)) (q (w 0x8fc407879900ce 0x19425a844908ee 0x226407480ed013e 0x154c72f88f511ee) (w 0x123c09c8163087e 0x28c41d28024813f 0x15746488a6306d2 0xd0436880d701de))) (q (q (w 0x7a418a88ef018a 0x961768907123a 0x32441c78c0b0881 0x15b461743418aba) (w 0x3a741448a26868b 0x33dc13c8c1d1522 0x9e620d858f13aa 0x106c1a085410ad5)) (q (w 0xc540b1835904f2 0x15aa13cc1e9004a 0x106c13c84730682 0x960f48025062a) (w 0x2b4c27d85c7006d 0x25140da820d14c6 0x25bc490890b05da 0x6d6012831511e6)))) (q (q (q (w 0x2e5c27881c1068d 0x54a0f4c1191686 0x2b4c716823f0782 0x25bc16d88b112c6) (w 0x624301884082a7 0xd94192815308e6 0x294c39b87e9160a 0xdc4ec87230e36)) (q (w 0x6d42ca81e914c6 0xbb44a286250b3e 0x9ec490896f05b6 0x94485831511e6) (w 0x298c1a0803682a7 0x242c17689450836 0x54c01283151242 0x1b4c13a81cc804b))) (q (q (w 0x245427e80d1093a 0x2464474845f121a 0x243c44e8af1120e 0x6d61ab86c482a7) (w 0xc941918043049e 0x1dd41878229143a 0x24044cb827b0e56 0x83609c89851192)) (q (w 0x9e61d785011065 0x83447e88c11302 0x6ca144c0fb004a 0x61c40b81b384a2) (w 0x1204241883d12f2 0x253c4a988ef018a 0xc540a981390512 0x93c0b24289804a))))) (q (q (q (q (w 0x8a4068806d05db 0x120c0ec832501d6 0x25c44bd897704f6 0x251c47a8729116a) (w 0x940a981390512 0x3a842c14153862a 0xb6c4e182511a5e 0x23cc35780d11832)) (q (w 0x25144b7896b12c6 0x54e012831502a6 0x63c063818b1555 0x2ad455288110513) (w 0x23a422f8915122e 0x212c0c4865c8683 0x4e447e835b0906 0x940a983150682))) (q (q (w 0x34419282ec868f 0xfec1b0880b103e 0xd6e2ad85c885db 0x1bc176818f018e) (w 0x8a450e89c300da 0x8341a381ff0d5e 0x54c18a83410272 0x7544bc4347804a)) (q (w 0x254c47784830902 0xc541a08139068e 0x1e0a0eac153004a 0xb6c6b98ab50bf6) (w 0x1abc392831511e6 0x754485896f12d6 0x15fa0a9c02502a6 0x24220eac25108c2)))) (q (q (q (w 0x209a1a0c4f10232 0x1004732434780ca 0xda650583f916ee 0x8a21d7c7a91051) (w 0x1fcc1ed83c180ca 0x54c01288fd122a 0x1ae448643db862a 0x7c41fdc91908be)) (q (w 0x167c0ad811909e2 0xf6c18a8153084e 0x10061a083fa83e3 0x55416d83df0d71) (w 0x25bc4b5896311e6 0xc540a9802503e2 0xe2c0c583b083e3 0x3041c48a63091e))) (q (q (w 0x204423a8083088a 0x23a422f8ef1156a 0x54c18a81f107b6 0x14a42ad88568717) (w 0x19419380c114c6 0x1abc11483610df6 0x110c0fa8a6286c3 0x8a43c480650182)) (q (w 0xd8423a8139122e 0xc540a983db0716 0x2ad44b541f583e2 0x298c0c5803686c3) (w 0xd8440d80830182 0x25bc47982db1de2 0xc540f881f51216 0x1e201bc02502a6))))))) (q (q (q (q (q (q (w 0x1bec47584d704f2 0x24743578315109a 0x248449288a102c6 0x19401440799206) (w 0x167c0ad81538452 0x13c41a341f1884e 0x20e20fac1190052 0xc54475848103e2)) (q (w 0x1e4481849b1242 0x3bc0608a6283e3 0xd1e1148a1d00ca 0x1e40f886db11d6) (w 0xdc49789031242 0x1e613c88fc806f 0x24544a78977062a 0x265c4b589811182))) (q (q (w 0x363c06341f1804a 0x8a450e88fd00d6 0x24544b581f1062a 0x18e20f8c025129e) (w 0xbc21b0c45308a2 0xa5c0e6438b8cb2 0x34408186d309fa 0x22744878c19093a)) (q (w 0x117c48688e91232 0xc9419184bc87b7 0x23d4081803b06ae 0x3ec45a89710e52) (w 0xf6c1148a1d00da 0xde21edc1f1062a 0x1dac3c4894d1c06 0x2ad400b85bf01ce)))) (q (q (q (w 0x8a450e89e5122e 0x13f448388a91292 0x3140aa86b90a02 0x1edc4a9894711de) (w 0x7c418a816307b6 0x3b9450743db806e 0x941ed896307bf 0x32c075825887b7)) (q (w 0x93c2ea84310da6 0x34458283e50496 0x2464474845f1226 0x2dc39289c3121e) (w 0x1ecc29586af0df6 0xd5447d42598236 0x118c17683558df2 0x8a450e81ff00de))) (q (q (w 0x1bec05b82590272 0x7fe48b87890d5e 0xb6c55a89910b05 0x1abc4e1896f11e6) (w 0x9661ed81f1062a 0x1f0c55a818f102d 0xc5412c81ff018a 0x58c0f883db00b2)) (q (w 0x4620f8c0370b3e 0xd4c47341ff856e 0xaa4005810684b3 0x20c00283f90052) (w 0x2e2008914800b 0x16418a81f1004a 0x1cc73c4029806e 0x22bc2df8013025e))))) (q (q (q (q (w 0x94052897711fa 0x163c02c831503e2 0x1ce0148139006e 0xc5448085bf1439) (w 0x1d62083c029006e 0x18c0c981d5030e 0x164394885505b6 0xdc0838073062a)) (q (w 0x23d455086b88553 0x2a644e481d0856f 0x37c40e086f504e2 0xadc2df82bb0a52) (w 0xaa453181390b1e 0xa4039810703fe 0xdc01280590b1e 0x2762014c31503e2))) (q (q (w 0x3042ea8a630862 0x2044168808307ba 0x3bc4392824b049e 0x1abc0688103156a) (w 0x23a422f89150802 0x94487889d1232 0x16618a81f1006e 0x2bf406b808f00fd)) (q (w 0xeac2788005025e 0x3bc44bb81630232 0x298c73c82e080e7 0xdc012897700e6) (w 0x4e4014831503e2 0x3bc1e9407380b2 0x8a450e806501ae 0x2152083c90100ff)))) (q (q (q (w 0x2ad440e412f82a6 0x4bc35c8ef1000a 0x58c08c83ab09e2 0x4be4f18728800b) (w 0x298c09784e3056d 0x7c40398107000a 0x1602c8029062a 0x302039c08f0111)) (q (w 0x3a41b140898782 0x23ec42b8a1d064e 0xb9c47b88990ab6 0x30609c82db05c6) (w 0xd1c2ad8ab910ad 0x41c0448a630182 0x7c40148059000a 0x5545314005862a))) (q (q (w 0x206c04183f88053 0x2ad477880d71c42 0x25ac47982db0da2 0xc54002890b12de) (w 0xd52002c02503e2 0x287449187890b7e 0x23ac13c884d122e 0xdc0b1891d062a)) (q (w 0x126c49089251142 0x96002892f1206 0x23aa01bc0050db5 0x240c012803700fe) (w 0x2ce2002c0051242 0x1d62012c6151856 0xec06287290fa6 0x2c8c1238315006f)))))) (q (q (q (q (q (w 0x166002854d0c2a 0x1f3437d87630b71 0x1203fc6af122e 0x2462012c059004a) (w 0x241c486845302e2 0x2260128059922a 0xa32060c7c506c1 0xc8c081410782c6)) (q (w 0x1b5458b8533037e 0x1abc08d824b049e 0x24044cb827b061e 0x1972097c9851192) (w 0x23f408384830aa2 0x167c2f3812f000a 0x224012831501f6 0x4be2a8885e820f))) (q (q (w 0x54e13d89fd179e 0x1cdc582855112f1 0x3bc41a988ef02a6 0x224002810712a6) (w 0xc8c12782ae820f 0x2c141878153864a 0xc5447a872904f6 0x18c35787370e4a)) (q (w 0x22d44b8897b128e 0x94044810712ee 0x4b400240898b3e 0x2cc48487cc820f) (w 0x24542298ef106a6 0x224002890d004a 0x1b403781648167 0xc3c2d3824b049e)))) (q (q (q (w 0x1cdc28780c0825b 0x240409689968183 0x5042c289851192 0x9418a81df14c6) (w 0x2cc044858f000a 0x23d42df812c837f 0x25c40128977062a 0x22405981bf116a)) (q (w 0x23bc0ef8028804b 0x251c083894f062a 0x2242c7802512a6 0x1ff475a4025800a) (w 0x13c1fe861506a6 0x19422482dc8053 0x29c427885170e42 0x113408c83ab06d2))) (q (q (w 0x121c011408987fa 0x47429f802380ca 0xca4438854f0286 0x1eac05f8a6301de) (w 0x25ec13d8ef10416 0x13c1fe89191202 0x41e55b8a628167 0x2a020a1c3fd017e)) (q (w 0x9ec05f8a63197a 0x50c48688f50e52 0x941fe83150166 0x287c5a840b3800a) (w 0x15460e81a9095a 0x13c059858f11c2 0x96002802507fa 0x2ce43008235189d))))) (q (q (q (q (w 0x2ce77880050c2a 0x5cc27484a914d9 0x141408389d3149a 0x1405983f70806) (w 0x2ce0128923125e 0x248c46b8171125d 0x41a059c0250166 0x248c49780290112)) (q (w 0xa601280050166 0x1c84224811f03e9 0x4641d58a710a2e 0x301c2b9408987fa) (w 0x3bc1f0811f112e 0x14140448a6309ee 0x248c497802911d6 0x1405983fd004a))) (q (q (w 0x82c50f8a6c8053 0x163c01580550fde 0x2cc1fe804f0052 0x12012c005004a) (w 0x9601280298a8a 0x20e2044c0ef0461 0x1bc0e440b3860e 0x329448440bf8262)) (q (w 0x165448688331672 0x5ce22981708287 0x1d3c55088ff10e1 0x1e3c552843d1066) (w 0x298c03189170e6e 0x16540a18cd10353 0x50e18a8005004a 0x21c442f80bf10ad)))) (q (q (q (w 0x34d43ca85a70346 0x13b427280d7090e 0x2843ea8917154a 0x10f438f84f1020a) (w 0x18c0d487370f1e 0x167c18a814300b2 0x2fe0028551000a 0x2404438827b179d)) (q (w 0x115403f41059232 0x50e173825280ff 0x6a62cc859b17c9 0x2b320a9c1531609) (w 0x24aa0dfc72901de 0x2f6c3d541c9942e 0xbc1618c1d01ae 0x2e5c5a185cf0382))) (q (q (w 0xc2a017c901009e 0x59419281d183f6 0x276409a801905ae 0x298c0ba87ad17f2) (w 0x2a9436786d5005e 0x245c05086af04f6 0x24644c983151202 0x165400289851192)) (q (w 0x19b434b402f804a 0x2c1437887f9043a 0x23a422f87cd01a2 0x167c44e890d0682) (w 0x7c16d81e883e3 0x165408381f58232 0x7fc0df88f483ff 0xc540f881f514c6))))))))) (q (q (q (q (q (q (q (q (w 0x189401786af1386 0xbe05f80250b2a 0x1b540dfc5510209 0x9ec4ec41f18d5e) (w 0x7c455b88f50e52 0x28436783150016 0x140178a0b14c6 0x2e05f80250b2a)) (q (w 0x1f344e98449157d 0x4640f484f1019e 0x11240e78dc6805f 0x298c12f84f717f2) (w 0x1435786fb005e 0x240c05f80250b2a 0x2c4758923125e 0x3a42005c00b0db6))) (q (q (w 0x5ec461402f8246 0x18c39b8123064e 0x2ce2067ce91017f 0x33c002417b8f96) (w 0x33e18a89011232 0x24020f4caf30231 0x2a020face91017e 0x338459c41ff8246)) (q (w 0x34403f82471022 0xa4a105c8e9120e 0x117c1058a631212 0x33c2cf889d120e) (w 0x82e3128005062a 0x154430c84211055 0x91c06b80e10642 0x3443688961017e)))) (q (q (q (w 0x5b2118c04d05b6 0x8c4083425f81d6 0x2c06783150416 0x2fc540420b800a) (w 0x14105890d11ea 0x13c4250420b862a 0x245422987e707f6 0xc540058005120e)) (q (w 0x154418c42318416 0x2924278811f0d72 0xb6c36880d71566 0x2240a44271809a) (w 0x14118827114c6 0x82c18a80cf0016 0x2f42c3831a8293 0x1ecc19181b103be))) (q (q (w 0x93c07580e714c6 0x22408d81030496 0x1ca44bb830f025a 0x22d44b8894711ea) (w 0x82c0a48975121a 0x33c0058025000a 0x7a40834149862a 0x82e0a480cf03d3)) (q (w 0xb6c5e380d70145 0x46402684a709e2 0x28c0448a628147 0x524105890d11ea) (w 0x1400580cf062a 0xd62044c6db0017 0x13e43ca40a382f6 0x39c07a40cf8b4e))))) (q (q (q (q (w 0x7220a4c0cf01d6 0x58c03f88130146 0x28e031878f123a 0x298c27b80ef022d) (w 0x1448e88eb0146 0x2c0448923125e 0x248c0f4892e800b 0x1601480050016)) (q (w 0x2044035843313d5 0x2e48b8763120e 0xa614a80ad06c5 0x48c4ef8b9d0165) (w 0xf9a051c5af0113 0x2c41bc40b38106 0x392448340b18082 0x14b44b141179216))) (q (q (w 0x72618a88e882f7 0x23d447789a50b69 0x245c3c4831511e6 0x164c1a98a6a83d3) (w 0x8c619383c48417 0x8c410b8b9d0285 0x44c09188c3061a 0x2a94031873710ae)) (q (w 0x23d435786d5122e 0x226448088f711de 0x7a40e483150aa2 0x278414041138c4a) (w 0x91c12e80368287 0x29ac08982b108d6 0xde0028593181e 0x684431886704f1)))) (q (q (q (w 0x2d1c31f80bf12f2 0xec408b843d020a 0x1e2403187370562 0x45e35786d5122e) (w 0x1d4436982170e65 0x12740688b051d5a 0x244c22f89111456 0x243c44e89071232)) (q (w 0x18c39b82b11216 0x46c3d980a116ea 0x45e08b8159000a 0x245c3c481390b69) (w 0x25bc3e9844e83d3 0x1cdc0f488b112ca 0x9ec05086cf00c6 0x9e62ee894484e3))) (q (q (w 0x25c44bd8b9d089d 0x9e41388523116a 0x1cdc158811704f6 0x1b3c48b8aa500c6) (w 0x2a240b441178142 0x195a138c32b0362 0xa36197866d052e 0x1d4410e84fd04e2)) (q (w 0x34458285671066 0x246448689111456 0x1cdc487889d120e 0x1f545ba80630f1e) (w 0x39c21c42718142 0xc940e181c50636 0x1c5c2c486d10646 0x214c4338de1160a)))))) (q (q (q (q (q (w 0xac4082886910d6 0x28436780630e6e 0x2fc13d86af0daa 0x9c405f855110be) (w 0xdc08d87b3022e 0xde31280050226 0x44e48583b10a6d 0x44c138c235051d)) (q (w 0x23a414087370f02 0x29ac59589190416 0x164c52583fd07ba 0x275a089c037000a) (w 0xdf4648428f864e 0x17a43d28a4b07fa 0x27c53142938b26 0x23cc14788570526))) (q (q (w 0xf7459581f91202 0x82c2c98a4b07fa 0x25bc1478870813f 0xc444fe87370502) (w 0x27c13d82710762 0x7e41ee83fd0226 0x164c5358b2b1496 0x216204fc037000a)) (q (w 0x243444e890f024a 0x56414641139216 0x13fc27e85010226 0x1d445828247043a) (w 0xc54474845f01a2 0x244c486889d121e 0x1abc4e18a2b1222 0x2843ea8b751232)))) (q (q (q (w 0x2ce2089c005013e 0x17bc1ee81258946 0xc8448486190c0e 0x3445828833048e) (w 0x1ecc089831511d2 0x28ac357811b1386 0x1448c890d1226 0x572089c09f006e)) (q (w 0x5c15085ef0baa 0xdca0aeca1d0452 0x158c1cb83c3099a 0xe243e684b30b46) (w 0x110c2238449071e 0x1ecc0ae83dd07d6 0x2794032801716ea 0x28742c480a10236))) (q (q (w 0x26344c981390452 0x58c4c288c912de 0xa0a105c625000a 0x1ad42e081c70e12) (w 0x207425983b30b46 0x111c23b838f0712 0x1dc41ee83e30886 0x270c032801716ea)) (q (w 0x8a450e80a10f12 0x25ec4b989170d5e 0x19bc4b1897512e2 0x5c6224817084e3) (w 0x1ecc0ae83dd0886 0x4ec032811b13ca 0x23cc4d288fb1466 0x58c138820b062a))))) (q (q (q (q (w 0x27c01b8625000a 0x378c778415d8226 0xa3631f806504e3 0x4fa147c1390452) (w 0x259c34585890d0a 0x70427882c1051e 0x3bc38b84ff14c6 0x2dd43ea824701ae)) (q (w 0x28406886d10d9e 0x1410582db04f6 0x44c0ae809f006e 0x59435a83788417) (w 0x39c0fd81fd0e6e 0x287431f806306fe 0x25c44bd89730452 0x258c2918975116a))) (q (q (w 0x109c002815d0416 0x576089809f006e 0x1abc36a8259037d 0x82e18a88fa837f) (w 0x28cc27384871755 0x5b406b8315003e 0xe3c54f844500ca 0x1f5448b8aa50e86)) (q (w 0x9fc079416d8142 0x7f40a58bcf0b52 0x5c18a8a330542 0x13340b6879502d6) (w 0x245c55280630e6e 0x3ce13586af0daa 0x3cc0b6c74f14c5 0x3ce10580630f1e)))) (q (q (q (w 0x3cc1ee812502d9 0x236a079c0630f1e 0xf742f785f303fa 0x39c5318607024a) (w 0x740ed86190582 0xc9441986d113b2 0x1c5c12383210646 0x9ec0688b0505b6)) (q (w 0x1cdc36787b301e6 0x1403180a10236 0x27c089815d037e 0xed477840f3806e) (w 0x3446498213048e 0xc5447a87290132 0x1b3c0ff816b00ca 0x3cc48b80a1154a))) (q (q (w 0x44c0ae804f037e 0x73201bc037013e 0x34453484fd0cda 0x27e474845f07f6) (w 0x245403187e9062a 0x243c44e8919121a 0x2402079c037000a 0x285c47e4113862a)) (q (w 0x3bc41a9812591de 0x576031878f006e 0x6fe4b7820d12a5 0x18ec1af81a90d89) (w 0x18fa105c1630f6e 0x76c105816b1032 0xc940e0819f003a 0x1c5c12386d10646))))))) (q (q (q (q (q (q (w 0x6fc06882db160a 0x574158827b1de2 0x18c3e28737006e 0x2843678917154a) (w 0x85c2fc876082bb 0xdc431f80d10cda 0x2dc778835311ea 0x148c4b8897b128e)) (q (w 0x1cdc01b815d12c6 0x245c55280630fd2 0x57600280a10d9e 0x39c02183250401) (w 0xc54480863f01a6 0x26ec09c8229002e 0x2a940b188c912de 0x1143b841bf922e))) (q (q (w 0xfb2105c9170f12 0x1c42ea86d90e8a 0x75400b820b06f2 0x23f41148a1d13ca) (w 0x18c44c88f3134a 0xd7c4b286c48417 0xa340b5420d8272 0x67c00e81db041a)) (q (w 0x1b4419183250382 0xb6c5828717048e 0xc54105827b01a2 0x2a940318737037e) (w 0x109c05086cf122e 0x92c12783e8837f 0xdc4068863f0cda 0x25dc114831511ea)))) (q (q (q (w 0x258c291897112f6 0x18c3f4815d037e 0x3cc2f38037000a 0xd7c036816a81e7) (w 0x40c19186c506ae 0x14cc125824f01d6 0xd4c480830f025a 0x23244c289531de2)) (q (w 0x245c55289971232 0x24020aec6af0daa 0xbc0fc863f06a6 0x57402a83fd0c0a) (w 0x5762f385931232 0x37120dfc03700b1 0x75431988110892 0x17f430380630f8a))) (q (q (w 0x16f40df805507fa 0x5742c989151222 0x6fe002803701e6 0x70c5ce813501b5) (w 0x324c227832501d6 0x1fcc0f98b050da2 0x26044c4831511fa 0x18c39b894f1182)) (q (w 0x2843678917154a 0xc8c583420b800a 0x1c5c125824f01d6 0x9ec068812d160a) (w 0x252c4be88b911f2 0x28436780630e6e 0xc8c27e81cc84b3 0x3140688b050d72))))) (q (q (q (q (w 0x269c50b894911de 0x3bc41a982590b7a 0xdc079815d0416 0x2dd4031878f0e6e) (w 0x82e00281bf0142 0x1ce07e80730725 0xa362c9835300a9 0x18fc041811f19f9)) (q (w 0x39c2147c8f91042 0x112410380830aa2 0xa3414785bd0c66 0x7e4118807303aa) (w 0xff42fe86050c0e 0x18c3e2820b00aa 0x3cc0ae8593037e 0x10f2039c005006e))) (q (q (w 0x3cc77883530aa2 0x1ce03980630e6e 0x1cc01b811711f9 0x1e3c18a8279142e) (w 0x2452079c07300c6 0x243c44e8919013e 0x59204fc0630fd2 0x7ec0fe837914c2)) (q (w 0x8a407580e70c7e 0x264c4dd89010272 0x58c4c288c912de 0x245c55280630e6e) (w 0x1fcc20388fc822f 0xf742ea837882bb 0x109c64f8447007a 0xdfc1c481bf80ca)))) (q (q (q (w 0x23cc519813b17ea 0x58c47d88f91132 0x5740ea80a116ea 0x109c18a809f022e) (w 0x14039806301e6 0x7f41bc413b806e 0xb04106863f02d6 0xc8c0cf80eb01ce)) (q (w 0xafc125824f0d72 0x34416d8b050e2e 0x5740ea813b04f6 0x109c18a809f022e) (w 0x2a94031873701e6 0x1cc05086cf122e 0x2ad204fc005006e 0x3bc40df83530e52))) (q (q (w 0x2ba41c4802102f6 0x25cc4bb8bf50452 0x25d448688b512f6 0x27c33789630a46) (w 0xdc03980a116ea 0x285c4a9409f800a 0x3ce031878f132e 0xc6c075832501b5)) (q (w 0x162436881030ea2 0x26244c787f311fa 0x1ecc0508b75129e 0x23ba08bc0050236) (w 0x4ee031878f142e 0x13c41608589027d 0x57635c8a6301ae 0x9ec16d8155057e)))))) (q (q (q (q (q (w 0x45c12c85bd0276 0x1b3c18a805901e6 0x1cc05087d516ea 0xe6202cc005006e) (w 0x8412582a31a92 0x2c140aa8a690a02 0x1fd4574875101a2 0x28ac474845f07f6)) (q (w 0x246448989151222 0x1fa439b890f113a 0x3ce0508b7500c6 0x9ec06882db02a5) (w 0x26244be88b911f2 0x28436780630e6e 0x35c53b8a62822f 0x3bc436889d9011e))) (q (q (w 0x1fcc0f988fd0f36 0x13c05086cf01fa 0x5c43778ef08277 0x203c5198bf50712) (w 0x2dd408b806303aa 0x1b420a9c0050142 0x9ec16d815502ba 0x45c09d85bd02a6)) (q (w 0x109c18a80f303e2 0x2843ea8b7500b2 0x27c002803700e6 0x17d41238de280b3) (w 0x10ac2168ef10c72 0x19403187c5128e 0x23d43d68a6281e7 0x3cc77883531342)))) (q (q (q (w 0xe240e080d700ca 0x2ba44da879502d6 0x25cc4bb81ff17ea 0x19bc4ba890d12f6) (w 0x2dd43d9809f00b2 0x245c050811b154a 0xde002803700e6 0x21c202cc35f0d89)) (q (w 0x7e411880738ab6 0xa8204fc5931656 0x58418085f1192e 0xc9436687c10fca) (w 0x3ce05087d50646 0xd8c09c854512dd 0x261432b827f04ee 0x4ee05087d51192))) (q (q (w 0x54e0fd82210be1 0x7940aac1db079d 0x1624081803b01e6 0x4140c4885482bb) (w 0x1b543d9815d062a 0x27c4c986af0236 0x23244c280370c4a 0x27e48c8005131a)) (q (w 0x1ce48c832700e5 0x1cc02d85330225 0x1abc36a8919130a 0x230c1d740738bce) (w 0x1cdc48c8073156a 0x11405e407380c6 0x1e540b582a1002e 0x58413f83030602))))) (q (q (q (q (w 0xc9436681b10fca 0x1f5448b8aa50646 0xbc4b741058142 0x9fc32883631d86) (w 0xa7c37387e502c2 0x79c082805b0276 0x245c3c488c9130a 0x162405087d516ea)) (q (w 0xec12781048227 0x264c2c481130206 0x246404f899700e6 0x144c288c9131a) (w 0x11146d34073806e 0x8dc2a2847d1966 0x82430a88ad05ee 0x229c23580c8813f))) (q (q (w 0xc8430a805b048e 0x29ac5958a4b013e 0x32601b80050b26 0xdec05e806702d5) (w 0x94c03480df01b2 0x35ca034c1b10d8a 0x15143de4113818e 0x298a09dc18900d6)) (q (w 0x242c1d8800d073e 0x11cc2a28a79068a 0x63c408813b120e 0x245c3c48aa50312) (w 0x33bc4628212801b 0x22ec12989eb080a 0xd4c4748751018e 0x18940b188590656)))) (q (q (q (w 0x2dd448b8aa50d5e 0x20dc44e890f0142 0x5ee3da803b043a 0x31c19782970da5) (w 0x5641a988e90ea2 0x2845ba8d2902f6 0x28ac488889d121e 0x343da803b043a)) (q (w 0xc5422f400d9de2 0xdc039800d0206 0x20d2006c0050192 0xe7c2e6415986a6) (w 0x29e41a288630762 0x4ec42f84730a8a 0x4ee0c4818f100e 0x3bc448b8aa502b2))) (q (q (w 0xc9c01b82db05d2 0x1a42e1815482b3 0x21a442988671056 0x1cdc312855b10d6) (w 0xec48b8aa500c6 0x56448b8aa50276 0xdc1938323064a 0x3400280c900e6)) (q (w 0x3261a98de080d3 0x2f41a988f70361 0x85c021801704fe 0x19e45e68bcf0342) (w 0x245c55280c90462 0x16c77886af0daa 0xb8c0318737160a 0xda064c10305ce)))))))) (q (q (q (q (q (w 0x3403480c90ab6 0x88c209400d80e6 0xb9c1ae8beb0c72 0x1212034c5bd05c6) (w 0x37c06c862f06ee 0x7bc3de88370c66 0x15140c7818b0c0e 0x19ac40886cd0d56)) (q (w 0x92c12786690cda 0x1a401d8a69156a 0x18c3f487c50642 0x243c01b8917154a) (w 0x3448a85bd113a 0x179c002891100e6 0x1ed412885c48193 0x35ba06cc10300b6))) (q (q (w 0xb9c1ae8beb0c16 0x18c3e282db05c6 0x4ee06c889d121e 0x1c2c4858289038d) (w 0x19b440886fd0a8a 0x29a455a824b049e 0x1fd4010813b0076 0x3244898a2b15d2)) (q (w 0x2274488891501b2 0x340398037121e 0x245c55280630fd2 0x32600280a116ea) (w 0x21144178069108d 0x1a206cc2e91096 0x6243d7885310ce 0x1a62f380d9011a)))) (q (q (q (w 0x44c2ad831510ad 0x23619380a10d9e 0x6243d78ab502ed 0xc9c034808d01b3) (w 0x2f32034c0630f8a 0x245c552823107d2 0x2340c589f6811b 0x2114128824b100a)) (q (w 0xb9c17482e31096 0x21b412881768277 0x5c13f820082ab 0x2f3c0d082170086) (w 0x2a941188679179a 0x56635786d5122e 0x4ec0ac818902a9 0x179c034810300b6))) (q (q (w 0xdc002800d00e6 0x156c4fb40698192 0x860108d528277 0x2ba40bbc6fd17ea) (w 0x21ac42988670b12 0x2845ba87af15c2 0x4ec0c482e705b6 0x4ee1928323064e)) (q (w 0x162437e80210b45 0x219c2de824f15d2 0x1ebc570886b10a6 0x2dd436781130ab6) (w 0xc9419183270142 0x4ec06c813b0076 0x54c0bb4021864e 0x20bc423858915d2))))) (q (q (q (q (w 0x366424884b108a 0xd8c0e08ae912f9 0x9fc7788245029a 0x5640d081f900ca) (w 0x48c1188bcd179e 0x245c552816302aa 0x1abc36a80a116ea 0x91c08182e705c6)) (q (w 0xb9c06c818900b6 0x16c58282e305d2 0x32403480210206 0x1cdc0068073006e) (w 0x1ecc0508b7500c6 0x298a006c0050236 0x8d40c640218a26 0x95c72640379656))) (q (q (w 0x126c091846b10b6 0x7e401b832113ce 0x164c5358b2b0d5a 0xde002800d1206) (w 0x8643ca81b505d5 0x17bc567804b060a 0xa6c0508b7503ce 0x1a1c1a9845c80d3)) (q (w 0xdc77889031066 0x1ce002800d125e 0x279c064c5450935 0x292c0fc809f0642) (w 0x142c98a6b1656 0x37c24c409f9206 0xc1410c87950362 0x17bc56780690096)))) (w 0xa6c0508b7503ce 0xd3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,1117019714067316767),(3,71032878373012853006155840),(4,136905372663886),(5,510087516549251914944374849567),(6,9150449853950692171807),(7,1121513968651141234),(8,4746653355892999837050313785360439),(9,14161666199),(10,4422040718792915483331490442633241),(15,119309226369078),(16,1013429225653477462),(17,39050514746358367654208952692396974111),(18,9150643533478849101855),(19,481935193277063238),(20,145657469609199644183546207444986459537431),(21,8670956108524597166144),(22,9187564034427402395801),(23,9150571414852989083675),(24,569518308734706944349917405206),(25,1121515066619011186),(26,8560329705974331482318),(27,74962293205202014867185695),(28,1121523315909451977),(29,4362534960),(31,14362787926),(35,58830448975883),(36,554655172902200402775189684246),(38,986406528108871734),(39,14698537099),(40,1085496716705767610),(42,8670987648569691291822),(43,103367400792108542871592982),(44,2028387053007461865898507810070534),(45,4362567728),(46,1117016414861123641),(47,119861197521010),(48,16174686353),(49,413),(52,33067756984480357058813853915007667703870182932511),(57,614091104350567854821329018911),(58,1085496718383448252),(59,12885426230),(60,326701314635453922598324799811343450652703),(61,581898015011997952938223976583),(62,972895723119173658),(63,968327251500458001),(64,7084369463005371957271),(66,104576326557677776622018591),(67,187),(68,5801326277693410377701280404725789),(69,1666451723256750181),(70,2150183025642155659743182840913949),(72,1035951616198672408),(73,75259838525024072230166553),(75,1013409981984587792),(76,16174653495),(78,4868357723079779336619114633617434),(79,5030634339837243620417443763585055),(80,420),(81,5801326277696140563380932876623903),(82,1080944732324888602),(83,53171574250566331846787305714336481286),(84,1414190210337841178),(85,75264524574545525981036622),(88,23575935203518019092471814),(89,8523382166934332498065),(90,1099010266178748593),(91,1288079526508879883),(92,616528899539132577154924429334),(93,69520318695538267999698986),(94,1823976541990764550),(95,292766415063343133),(96,68457675951880885720917222854052151330),(97,7505070978810781734718419558088734),(98,9150512907648506642489),(99,1013393482733314071),(100,8301899626556629966875),(101,93702598165047054264844328),(102,1013409982387240976),(103,15089792469102850465814),(104,66524816007216),(105,517946946456313882),(106,1013415479542808606),(109,326701979066793750471126912718056376582150),(110,343),(120,8264852997332330274842),(121,4036598235580089173313597255656979784693776418),(122,1841990940500246534),(123,193),(124,72544146400065821831536775),(125,7584096335),(126,131956093378672),(127,279804675603064521460401061917),(128,614091105900292572029103235270),(129,4362567736),(130,163354645944955315847759547251088553164831),(131,117660227412065),(132,1121523315909517519),(133,4746623647146921537925904060579895),(134,8265123192968470781974),(135,103367400738063147178860569),(136,47524444648866386333053929133809156230),(137,767590832042617238132737105951),(138,465522895143708307142464802077541291606022),(139,594280738806770214743078084667),(140,127008090284239),(141,3408064),(142,1058466322848489614),(144,136903694680245),(146,12987588805064005525558),(148,106394327572154627270574144),(150,2292159897099179113822144528900118),(151,120410348306460),(155,616563962704912443743230885952),(158,75264635318065312367788238),(159,61484056442545548688442607980019204146),(160,581898014753630906328421752855),(161,1085496710933258295),(162,1121528814138777714),(163,421969577030705656456758333513648002187274),(164,123615579906902096089440266),(165,120408737497116),(167,371),(168,9187564043225642967215),(169,13355924648405873598509),(171,616566985905080858782836637848),(173,37222805977165799085346668970703962143),(174,492748808054210104164368166968831292932130),(175,1121528813467541680),(176,112443752355270242096021554),(178,136123747942639491146247041674447245361158),(179,856757880895007686586643243027),(180,1824012830304206920),(181,157232243359758),(182,1585384729061826657),(183,1121528813870309583),(184,14026743905),(185,66528037576783),(186,93695994163116321102151711),(188,1193230081073897613502191620003070664092303370),(191,837756952133451792),(193,1013412181410529296),(194,1098996516981465202),(200,901329760518984575620118863948),(201,67707889516604967866515487),(203,4464621021529241034769),(204,70730646814484620961644594),(205,986406529585971350),(206,75264635367604908268863694),(209,203417369329699),(211,1017931726977564786),(212,1657386792058101839),(213,100953275899617767240359950),(214,1121523315238363340),(216,14905419600110310195234),(217,508960088569348113),(219,113812742193227),(220,47834259308566),(221,614091105937190549480887525491),(228,12482723894),(229,136904701427881),(230,279804675603032996262539829282),(231,69823103931107737904537631),(232,11585037196439035723821),(233,127008157278374),(234,15200662114420499423249),(235,517963990765641781),(236,2066283061724846440470),(239,8338914727845095194738),(241,119310971953294),(243,1612345298024603689),(244,436899196936085535),(246,972895731307430002),(247,10552519497145680912406),(250,74961481309732400857047071),(251,2332729673507765141262236760924182),(256,32038157726939636452900870),(258,1121498023584948377),(259,1058466322915647630),(262,4421711386238358975924283461820422),(263,34760233285631685872205855),(264,13577312604388260847633),(271,136905372737712),(274,63779392602162),(275,1612415116274950179),(276,50031738740750),(279,1712225),(280,292766414190927901),(281,71335294173751263511289996),(285,819754099772031030),(286,409860005374976025),(287,1585333595798167632),(288,8633940996796946661425),(294,9187514500331140137160),(297,277328793864097631546246447120),(298,1115169304108169202560255507446465353897680918),(301,72542633546343506445729849),(303,1288059732078215175),(304,58035302350015978734583834),(305,1121528814138654798),(306,1085494517749325969),(307,127008761258150),(309,199018785882147),(310,136903694032953),(312,96768164479019),(313,1058466323385409650),(320,11807001703885046292535),(321,1747451636638908488),(322,289712427268387664956875931682),(323,9187564043225575850098),(325,1121528813870317737),(328,1040449724912812182),(332,827030392408698227366784393233),(334,6107578394),(336,58830449360938),(341,10551947467966604615705),(342,115461137539186),(343,51509653890049997393332488773183012898),(346,4868357695575536308215592518082608),(350,72544072590571531473723507),(354,9187564036628304756881),(355,35738087718941),(356,8855301948774091194424),(357,1121528813064675473),(358,8855491060922825105507),(359,9187564043225038971025),(360,1013423729169260689),(367,6510207053),(370,64684246675877801239207990),(375,47832447049754),(376,1837523629186318408),(377,8634058098081557733406),(380,1058459725644046478),(381,2332724721747607972720089156018202),(383,8043708236829399703574),(388,71952335094392443547660377490425331735),(391,247611886540355916106073128991),(393,1769969634775760968),(394,183),(395,1121525514999611506),(397,13355924648407215857675),(398,2028481147029839834080958010802194),(399,16175030445),(409,34759015656393339046174742),(410,75264635322574959376261330),(411,11806208973589176360985),(412,103915124400186),(413,75264192533143952200892568),(414,767579045237236939775961128998),(417,846816880043695580120248672326),(420,10133692442),(421,4868318102952823195198354429829142),(422,8296332498741585417643786171047959),(423,14942272545964605792262),(424,15089702383366206349318),(427,14351814606019314769930),(429,53174150426113624603456307681909006351),(431,14351832620417824284678),(433,17780452833154253255857309269266481170),(434,175926222979120),(435,136902956515442),(437,1121523315909525618),(438,9187446934790850691186),(439,1121508469750571122),(442,15052993577442018517068),(444,23575307942155871548686342),(447,517972787932028935),(449,9187514494833447780466),(453,18777373889419200718949147717979742242),(455,132505379938511),(458,1116980129030930460),(460,12027664488512367419398),(461,4665464295147507665836979947790367),(462,132506722181320),(465,936862535436583047),(468,436884901674221593),(472,981886983817388059),(473,517972787932479526),(478,891425031574052344718489354278),(483,72846340929954487597588656),(484,12987588814959610560566),(485,337600155522743527456743788526830918819867),(486,968387731083411591),(488,708169711632496383994859061270),(490,193521630584849),(491,118211594518678),(492,9187564043223227007144),(495,1080983771161567322),(503,8523364152535823220878),(504,8080642292017880490119),(506,136904298930380),(508,1040449725315334286),(509,5030592236878516465516953960194106),(511,19109802622441666067871925993744883738),(514,1072108970797933207916078424086),(516,2312474499490712752606993862410274),(518,39187862002565851698234421603996778570503388545030),(520,1121523864255914168),(522,8855446075510126411918),(523,113813212414094),(527,21925134060230659347520827065118335169569914830854),(530,777474102996887604790609461278),(532,12765583798203945533455),(535,28790497368),(536,2312442301262406305528384630046738),(538,75264487744112722690883698),(539,4746638510286148794878871739301968),(540,247603725516224686323537100806),(541,1085495068646342801),(549,1058456975187476648),(557,1121523315506872434),(558,579425458704555253046377447483),(559,9150449853955188408377),(562,13577853039091116417041),(563,2066283061724846440473),(566,23575640055607891937320966),(567,104576326593708772664172570),(572,1121528813870391501),(573,132505379938449),(575,1121528264315601077),(577,36574249087246450819522586),(580,2951834876848101343246),(581,2332724718724998253256490438705158),(584,100949475338879192359165966),(587,12470404365078758055954),(589,8043645209524696244251),(591,1121514519010951282),(594,136903627546777),(595,120410953375858),(597,118211661160562),(599,954876934013198478),(600,12214255646),(605,1666466566462398514),(608,972895730905170071),(609,1013396231512383511),(611,33801217360022313011377338762068873468206637219874),(613,1013428677844263113),(616,13892722831),(618,12415672368),(620,4422040717582882746482444252422166),(621,1540279456911376406),(622,96723216208178772049739824),(623,247613398103517349159771635746),(624,41377089721582268952375402156777742360),(629,124829560836968210466332689),(631,2028481147634597968354644743766022),(641,7464543298711831151550780046180406),(643,37222562533781193536744851707485937695),(644,69521499696976107013398550),(646,72846488039968137544212536),(650,30829084315358019092299782),(653,136904298897592),(654,916141522391061676920597569591),(655,136903761952921),(656,8855301933380122640414),(657,8265123232001669980187),(659,470989680098624262520963309167350720675871),(660,10551947485560669921311),(661,1630431714076123171),(665,6368961373795884011951493940174897),(666,52178486666293329288804682820804288534),(667,190221619118106),(668,616563962631048896905657065502),(669,614090802119094960405026111518),(670,7139687984253595456034099773390854),(672,1053969321498902735),(673,69521536649080876564021362),(677,1040445326866129038),(682,16643981342),(684,1639371844329545772),(688,57494912166266088324436146942078345242),(690,12618009843415447429145),(691,1585333595798102089),(692,101712409403409),(693,67707889642707958201810975),(695,837755852621824016),(696,238046347968526),(698,126458267345102),(700,193520556769360),(701,1585329197751664657),(702,23623114832),(704,1080950781651984414),(705,96722109214379864847237176),(709,194621209395299),(710,886437612163876186140134916160),(711,129208120270962),(712,15705358563),(713,15436898419),(714,15705333875),(723,2080555022),(730,12765583798203945574426),(746,50032745373715),(748,1013412174632255504),(757,94904698711896048877920306),(780,132506990379184),(785,1099010266178748588),(788,2332724719933924086383570313297926),(793,1657386792527921232),(794,1657386792527921200),(796,1657386792259289136),(797,8855419042361449373723),(798,75264524642109967228846253),(799,517946396431958042),(801,4169432579004432842800),(806,75264524642104469267742834),(816,7505070978810781986970028349177906),(824,1675405039931916340),(825,16712114290),(826,136905641074802),(827,136905640812658),(837,916146359274931756155043266610),(838,235301998436383),(839,1693419988130267192),(848,1080987069696835665),(850,136904768422002),(855,432),(856,544997684231733304),(857,132504910004400),(859,226506979418189),(863,8486466158039661658246),(866,14315123789751604543522),(870,15089887040847405711394),(871,3449143),(872,2398342472750273388566),(873,30790016974870),(874,3547451),(878,8671005660219488985293),(879,1085491219147604110),(880,1121525511442636914),(884,864793387063525432),(889,7505070978810781986962331767668786),(892,1558304301049831450),(893,3547423),(895,416),(896,14794739135668052885538),(899,136903694680178),(903,1751932143837470730),(904,74962256118053584034201630),(907,11437526296992653131814),(909,3383607),(910,5050894460773731803735194545209366),(911,23623114840),(914,3547447),(916,9150593972441799458873),(917,32989308665882),(919,1058466322848465038),(924,1121525515335155826),(928,3187015),(929,1794261),(932,1121528809910419486),(935,193522167455831),(936,13208413748962376736809),(937,3285353),(938,963870379506655255),(942,118210990121095),(945,3514703),(952,1558295503815794719),(954,32438948806682),(956,3514711),(958,129206173704365),(961,8043600154838469697559),(962,75264487744112172197150889),(963,1121514518406955189),(964,3514715),(965,10552501480541370179610),(970,2080587798),(973,1080944184179867760),(976,7084369466306188484638),(977,8043748801118460821618),(978,132506923507916),(982,1288077325875011610),(985,3416427),(987,8043708259925788049435),(988,67707889516604968001536096),(995,1121530461929537689),(998,6510280784),(999,63779392733266),(1002,3449203),(1003,9150449851754554531870),(1007,396364600662482975),(1015,986402131404865678),(1016,129758144512205),(1019,8855301933380122583070),(1022,132505849700559),(1023,1121523315305160857),(1030,9150296712870456139806),(1043,3579064711049407315982),(1049,794712),(1055,1085496717510836369),(1062,65894058092349051997651008),(1072,950361788171845811),(1089,963870386419859479),(1096,10552181678238582693913),(1098,8634058129426230091926),(1101,819735405792378934),(1105,8634112159971199967296),(1109,8043753311868605218931),(1113,981864992377716826),(1121,1441187618846343197),(1123,9187564043225643262066),(1127,2398342468350616248334),(1128,9187564043226247241842),(1130,8486322015906839584791),(1131,8855365002463449587776),(1132,124259244089458),(1134,1121523315976560841),(1135,1121525513388925042),(1144,8855274878243026100282),(1156,9150593984536695742522),(1163,428),(1192,8523377665534265466995),(1194,59487983428382150590640564383324520527),(1195,986407080079966322),(1200,436884902009831455),(1206,136903694557298),(1217,7969961827575354515570),(1221,7600878292671192621082),(1226,8080646800015688802418),(1228,8043645190834743615543),(1229,9187460451637516640371),(1230,1639370194860736556),(1232,968387732626915470),(1234,8043618185727237677083),(1235,196819561537571),(1236,1777873),(1237,113813011112078),(1244,1288079525166702614),(1250,1121515066552057970),(1251,8596691698438763839505),(1256,136904365719666),(1257,119311441690777),(1258,1085496718316134569),(1260,11437373169657520209951),(1262,8486484160886587252763),(1265,436899197472956447),(1266,53332421484570),(1274,70730204092622452745166912),(1276,10551929455767118389273),(1278,3383611),(1283,8597218685024632193230),(1284,1630361895557537869),(1286,1121528264047395029),(1287,794704),(1288,977397681265098894),(1290,116562259992721),(1291,193521630584911),(1292,1121528813870227632),(1293,136905036890226),(1294,50031738740758),(1297,968391028141899890),(1298,1288079525166702606),(1301,8634112156672665083962),(1303,1013423728900579470),(1305,8634112154473641828406),(1306,72846340956976084891861126),(1312,105559559454784),(1313,132506923630800),(1314,12885426206),(1315,1121523864993988761),(1320,1400975),(1321,3514721),(1322,2892097),(1323,136901546975346),(1325,9187577554574884929689),(1327,9150404802557900193822),(1329,14362820694),(1330,3416379),(1332,931005871798895159290219675704),(1334,864771402066083904),(1339,968387729405624455),(1340,1843400),(1341,68312278770055771986509938),(1343,123709286916303),(1344,123159999938588),(1345,8301989711202151415872),(1346,136905372737650),(1348,193520556695629),(1349,63228026216474),(1350,132506923376816),(1353,136904365981810),(1354,136904768684146),(1355,1058472916629209118),(1358,111829881547431942942285874),(1359,986406530122899655),(1360,9150593984536427307062),(1362,3514655),(1363,1121530462063755417),(1366,190229135450194),(1369,986407080079573106),(1370,62126769504273),(1371,8120967255),(1373,1288072926217814033),(1376,7342801794834034060705374474338346),(1378,1121528813467664568),(1379,968388282987126926),(1380,35738154885145),(1383,517973337956999210),(1384,1080959577744744497),(1387,70730646787462470421659686),(1389,911196412728069753011326812190),(1390,12322906976431257542726),(1393,369),(1394,13208413754460270542886),(1395,7969961830324536705174),(1396,108203325485551235583762470),(1397,8633787858466026315806),(1398,113812741693455),(1399,123157785280570),(1400,8855446074959296397370),(1401,1777761),(1403,132505111175335),(1404,1121528813870399654),(1410,1441218405574606903),(1412,7084382987553988771984),(1413,9187577558973267247304),(1417,132506252378321),(1419,3416435),(1420,9150639008432972570679),(1421,1116976274834137143),(1425,72846488503903778604712080),(1429,132506923581610),(1432,67707852753721205614714937),(1436,1794248),(1437,118211594494102),(1438,8855364996965891448886),(1443,11585073225236054728730),(1444,136904835915995),(1448,1058466323049865370),(1450,10551974509357457203214),(1453,128107534688406),(1454,75264635363109005894017224),(1456,75264524642109967430238414),(1464,1013428127551553686),(1466,3449191),(1471,968390482010407111),(1473,1058466322915647686),(1486,1288072926217846801),(1491,1121520016703504534),(1496,1121528813870252208),(1501,136904835916001),(1512,129207784661197),(1513,129207784562893),(1518,12617969311018801094687),(1520,1121528813870317781),(1522,13577312604388730871887),(1523,33853944681719847509622818),(1525,13577348635934797389872),(1527,1121528813870252205),(1530,13208413754460270772294),(1532,1288077325875011598),(1536,16711950553),(1543,1085496717980942542),(1548,62128917250127),(1555,9003020034147788226716),(1556,111829918476942290041921591),(1562,136905574121681),(1573,1121528813870252237),(1578,75264524642109965081100456),(1584,1058466323519627468),(1585,1121528812863619241),(1587,118761685827607),(1588,1666466560019808338),(1598,1121523315238314134),(1603,1040451924674601159),(1605,136901546647641),(1608,1638557),(1609,11437499272096421175334),(1610,136903896277207),(1618,1085494518957662409),(1621,1121523315976626377),(1633,34759827313132582266462237),(1635,1049465171377447046),(1644,12618090908207934595091),(1649,9187559539076260004040),(1650,262473514573395310948597170186),(1655,7600896314770914394139),(1658,136903762043084),(1662,1058466322848104590),(1666,136904768413877),(1667,30225285546889652440727562),(1669,837768498281513018),(1671,810742502202261534),(1676,864790096045736000),(1677,136905641001160),(1685,129207784300717),(1689,132506923630768),(1701,1121528814205984944),(1703,134156593750204),(1704,1121523315976298665),(1710,1085462078800461854),(1711,124806650757288),(1712,98967590600871),(1716,16174686377),(1718,136903225057464),(1720,916146357061322467309896744990),(1721,11437499272096421175318),(1736,1008905284121591904),(1749,94911671576630870917136428),(1750,711652309847171095),(1751,9187311814154826997899),(1759,1058470171944280203),(1767,1121530463808970936),(1772,129206509478058),(1774,1085496717511073962),(1784,3209985700644520189978),(1788,9187527987483609186358),(1791,1008892638462214160),(1793,12765628834200420605963),(1794,136903694655641),(1807,1121528813870317752),(1808,8043744286519219970071),(1818,1121530463137374361),(1821,111829881506892948957519927),(1824,75262716653999869247299648),(1825,12618550336945597931607),(1827,98967926169768),(1833,9150422813660022513722),(1849,71335294263840300300902575),(1853,981871590654828571),(1857,1035914235689615384),(1860,7084401006901038776476),(1865,1116979029519302672),(1866,120410953367702),(1869,9150670554528199868616),(1873,8486466157489234174016),(1878,109412029908202684592807978),(1881,1843405),(1886,1013396787307986972),(1903,927827844632526872),(1906,8855419053355559501905),(1910,159),(1912,174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9c20787711481 0x228414d80690446 0x1ecc48b8789124a 0x2845ba81e70236) (w 0x2b413b836280d3 0x324056c7950e56 0x228c49481e700d2 0x22840398923013e)) (q (w 0x18944938903124a 0x1400680a116ea 0x1ce2a8885a80d3 0x36624d809f8246) (w 0x5a43df40df9206 0x28241df855909fa 0x35ca09dca0f1066 0xa0c1a988eb06ae))) (q (q (w 0x20cc50483bf09fa 0x1b3c49288a1141e 0x12c4818ef10142 0x2b3c08d87b30bde) (w 0x12e49488a3124e 0x4ec48180d90151 0x189449789250096 0x46c3d986af0daa)) (q (w 0x24a400288a300d2 0x2472025c00d006e 0x19436f854513ea 0x2b3c1ee830502d6) (w 0x245c55289270bde 0x24a4451811b0f66 0x17b436f8ac080d3 0x2904297877107ba)))) (q (q (q (w 0x1a406f816b00ca 0x245c3c48aa51206 0x24a4002811b0f66 0x340258923006e) (w 0x1a618a8260806f 0x12c49180370192 0x8a44904037801a 0x5c42228b8300ca)) (q (w 0x2dd4497858d0712 0x12e48e89230142 0x126c67e808300a9 0x1dc44904055823e) (w 0x194221820707ba 0x1184409805502d6 0x16f448186330892 0x126c237877480ab))) (q (q (w 0xf741fe81f91242 0x1e2448185fd0bfe 0x181c02a4083922e 0x285c48e804b0106) (w 0x24ac48185931246 0x1f143c78927125e 0x245c3c48aa500c6 0x12e0068005006e)) (q (w 0x63c1a980c711d5 0x5ac04d8ef11026 0x32448b8aa50f2a 0x24ac2de8beb0c66) (w 0x18c3e28927125e 0x340258005006e 0x103c3148ce480ab 0x1dc41dc848d008a))))) (q (q (q (q (w 0x22845208a79053a 0x15dc48b8789124a 0x3243ca816b002e 0x240c2f3804b00aa) (w 0x1160068917154a 0x2472025c35311d5 0x19a405a4055942e 0xc047788199048a)) (q (w 0x20e190890303f2 0x26e03281b70175 0x15404d808300d1 0x16341c480630f1e) (w 0x24ac2de85a50382 0x1940508b75124e 0x228c49480df02d6 0x9c2034c917154a))) (q (q (w 0x20e5f58acf048e 0x245c3c486f91239 0x2a6490892901be 0x21420b8b7114c5) (w 0x2484054809b0bda 0x1e5406b83890f12 0x37c0b580650106 0x16940e08917154a)) (q (w 0x228c0508b750b7a 0x240c49380630f8a 0x1a449185451252 0x2dd402288a30b1a) (w 0x24bc01b892b0142 0x722006c005001a 0xde03187370502 0x20cc0ea856f1ca5)))) (q (q (q (w 0x24641d880370c76 0x156c486403780c6 0xde1d88037008b 0x242c48383150795) (w 0x4c44a40698aee 0x1acc2ae8a7b070e 0x91c19084f11212 0x23a40688b051066)) (q (w 0x341d88069062a 0x164403187371232 0x732034c577000a 0x3445828a690546) (w 0x13f418a88e908be 0x243c034863b1066 0x1fa439b8919113a 0x114002803700c6))) (q (q (w 0x70c38b40378762 0xc8c18180eb041a 0xb6c58286d1043a 0x1cdc09c88b101a2) (w 0x11605086cf00c6 0x259c02283151349 0x1401b813912de 0x16440ef8908806f)) (q (w 0xc5447482811066 0x1cdc48c800d0aee 0x2432022c00500c6 0x11602280698a8a) (w 0x1d0c54f8a17120d 0x20cc278890912ae 0x11448a80690aee 0x11600680630f1e)))))) (q (q (q (q (q (w 0x1642034c38f0889 0x20e02681df0502 0x1e3c39b831502da 0x1514540408580c6) (w 0x2a607786d08137 0x26a05ac72911ea 0x48c0068005010a 0x21601b8045005e)) (q (w 0x285c278899510bd 0x154459c886d1066 0x48c0b680630f1e 0x11401780630f1e) (w 0x26c042800d006e 0xbe01b80450246 0x1d745ad8a3509d9 0x288c359838713a6))) (q (q (w 0x91c5318321106e 0x3443d68b0501c2 0x1cdc778835311d2 0x35c48b8aa500c6) (w 0xa8c14240378f2a 0x1ac4534824f0496 0x23a422f80d10dd2 0x1fa401b8915062a)) (q (w 0x243c017800d00c6 0x144888919113a 0x11841288642806f 0x28545638386808b) (w 0x2ee1cf8e9a810b 0x164446c838f0202 0x3662658a788193 0x245c3c485b512a5)))) (q (q (q (w 0x21c4261897b12de 0xc543ca8901017e 0x1a41c780ba8203 0x157411480650202) (w 0x298c4b780bf10e2 0xc54480879501de 0x93c125816480d3 0xc2205dc30f00da)) (q (w 0x1abc55a806706ae 0x265c74981018f2a 0x8f4438884f00d2 0xc544808229017e) (w 0x144c288c912de 0x2082034c037005e 0x4ee4b98847031e 0x13b41c38b5b078d))) (q (q (w 0x20cc19084f10d66 0x1cdc0688b05048e 0x4520a6c57700c6 0x23d455089e50ace) (w 0x23bc0c7839100da 0x262c46a88f71132 0x298c71088830f5a 0x18c3c7816300be)) (q (w 0x2a940b580170ef2 0x3418a8795122e 0x7b41c34115800a 0x2684028839f0f4a) (w 0x19c05340c98192 0x63c3a788f480cf 0x23dc44c8067101e 0x298c44187ad01d2))))) (q (q (q (q (w 0x19400b81150192 0x1e3c55280d702d6 0x18c48b87950e6e 0x340028163062a) (w 0x260403c896a814f 0x18c3c78a171182 0x13f4280838a80f3 0x20cc4f281030076)) (q (w 0x251406289491152 0x23d203cc079129e 0x17c53187ad06b6 0x2a940b580630e6e) (w 0x3418a8079122e 0xbc01b8069014e 0xf4033837880f3 0x23f4052879b01ce))) (q (q (w 0x5c21388c11302 0x211c5118084814b 0x23e441080e105f2 0x2f4c0d3408581ae) (w 0x214062cbf50b0e 0xe241cf80a503aa 0x18c39b89a114ee 0x5ac03280a116ea)) (q (w 0x1e5406b8917154a 0x4561e68ef08193 0x21a2052c0d7014a 0x208405f80e11d06) (w 0x380c459415591f2 0x1b642c58071007a 0xc4c24384ab0f3a 0x13f428084e902d2)))) (q (q (q (w 0x2fd42cb883309e2 0xe1c1c4840b02aa 0x109c1e688951342 0x2845ba89170f12) (w 0x75406b801700ca 0x23640528ef100c6 0x29c00680c90b22 0x1e5403c803700d2)) (q (w 0x2a940b580630e6e 0xbc0028315122e 0x21201ec069020e 0x25f445c88f90202) (w 0x2a940b580650f2a 0xe241cf80c5122e 0x1940508b751342 0x35c48b8aa502d6))) (q (q (w 0x40409d40718f2a 0x25f445c88f901c2 0x245c552816b0f2a 0x31653c88f4810b) (w 0xae41bc80430ee9 0x165c06280e70202 0x26841c48ae517ea 0x19406b8427112a)) (q (w 0x2942de89a7002e 0x1cdc48b8aa502d6 0x2845ba879500c6 0x1cdc0528071010a) (w 0x2a940b5879500c6 0x19c04b4071922e 0x3a405a88f71132 0x1c453188830f5a))))))) (q (q (q (q (q (q (w 0x2a940b58017007a 0x18c48b87950e6e 0x58c0538079062a 0xdc017800d000a) (w 0x129c74a403780d2 0x245427886b0807b 0x3bc53180831566 0x246448888e908be)) (q (w 0x1a606b800d000a 0x2adc033809711e9 0x1eb407488f71132 0x7d401e8a631106) (w 0x3401b816300d2 0x5c06b80630e6e 0x1e5448b8aa502d6 0x81a017c02f062a))) (q (q (w 0xf453181410ffa 0xbbc531403781ae 0x19e4e98ae6807b 0x31a034c06519f9) (w 0x2a941a988eb0146 0x247450e89171de2 0x1f2038c9211206 0x2adc4198a6309e2)) (q (w 0x248c24d8921125e 0x144c06c4079805e 0x23ac07780c714c6 0x248450e8071062a) (w 0x1c601780791206 0xda03cc09f1205 0x1e43ca8ef106a6 0x1c4006802f0056)))) (q (q (q (w 0xdc07d892a806f 0xde0178923123a 0x132435f818514d9 0x33f41fe804f00f6) (w 0x285420a407d8056 0xff4103807d071e 0xdc041c02b02c6 0x1c4002802f001a)) (q (w 0x21618a8140806f 0x25e091854710b5 0x2cec2a1409f9206 0x21453140a3894e) (w 0x27c3ca80d70146 0xdc0388005001a 0x1f45414085805e 0x2140158427040e))) (q (q (w 0x340028163006e 0x77a015c071005e 0x1eb4025403786a6 0x1e4778803714c6) (w 0x2a942c8800d00e2 0x14017802b122e 0xc846b68074801b 0x91c01d805b05a6)) (q (w 0x172c015ca431a66 0x2f841c3402f801a 0x1074625403799ea 0x12e0068cab006e) (w 0x2ec470f81511611 0x172c01a863d16c2 0x2bdc11c826880e3 0x1c203acbef1762))))) (q (q (q (q (w 0x3401785950096 0x9746828c548097 0x2fbc5d8826507b2 0x142c5f040798b96) (w 0x172c03c847b006a 0xbc2ca804b006b 0x74c1ce402f801a 0x12e2e58a9500ea)) (q (w 0x1d62e58673186a 0x1d203ccc630c99 0x1a6a03ac00d005e 0x91c1ec867709aa) (w 0x172c5f78bb104ca 0x1f603a800d005e 0x1f423d84c5118d 0xbe006802f00ea))) (q (q (w 0x1df435584191a35 0x174c137822b045a 0x135434f40758ba2 0x1d6006824700ea) (w 0x186c25f834907ad 0xec474486ab184e 0x14c04a407d9922 0x16b4122860101f2)) (q (w 0x34ac101861d05fa 0x58c1a9807d037a 0x342e985d1005e 0xbc03a869d1de2) (w 0x16ac3f84053801a 0x19f41c388ab0c36 0x14e00685d100a6 0x1a841a9857d0a0d)))) (q (q (q (w 0x3bc4031878f005e 0x14e2f3805314c6 0x23f440781b311e9 0x1f450780f080fb) (w 0x157c30083b1040a 0x186c16981630832 0x40c19084230466 0x186c16986a106a6)) (q (w 0x1d44a883871de2 0x1a6433e869f005e 0x18ea03ac00d00a6 0x141c4c587b7142e) (w 0xec3c78ad106a6 0xb4c03a8a6300c6 0x58c2f380530d3e 0x1f12029c00d005e))) (q (q (w 0x140c40788ef09d6 0x18ec04e896a80eb 0x206c013881680fb 0x1f1431c82510482) (w 0x22ac1c4802780c6 0x134c17f40858b76 0x9e3e680270016 0x3434e867d0109)) (q (w 0xd4c0b28074810b 0x4e4244806d00de 0x205c40f880b07ca 0x92c12088111036) (w 0x190c0228ad1049e 0x9c531808505a6 0x11603e800d0b76 0x90440d8add102d)))))) (q (q (q (q (q (w 0x245c01d8ab50ec6 0x1d616988ab0712 0x2a244dc834d05e1 0x2c40d88171016) (w 0x2a943b184f309ea 0x1f3455a85990f1e 0x298c0138063122e 0x1a64169867d00ea)) (q (w 0x10dc03e80450d3e 0xbc350816300a6 0x2e7440e400b801a 0x1f3455289470a46) (w 0x1a8400584f1122e 0x260417d400b805e 0x3b9431d894f1182 0x8f476f885e804f))) (q (q (w 0x9c2298907017e 0x5c05d40279dca 0x11647a812d0452 0x25da013c0271679) (w 0x25c44a38963008a 0x9c022c90d116a 0x2e005802f062a 0x112013cae30351)) (q (w 0xbc0058315141e 0x11612783648017 0x298a029c8f1120d 0xf203ac05f13c6) (w 0x1f609c803d80be 0x21659e8ee500a6 0xf6291803d11e9 0xc5401e8085141d)))) (q (q (q (w 0x11616b8044807b 0xf2042c06f04bd 0x1eea017c02f0016 0x17bc0c8821b0e1e) (w 0xa843d98a89016e 0xf9408d878f154a 0x28ac4898063122e 0x3cc056403d920e)) (q (w 0x2dd43d9815d03ce 0x2534050811b0b12 0x1a0c4a589491152 0x175c1b64095801a) (w 0x27632386490c2e 0x41204fc053141d 0x11ec04e40a38b12 0x2962c98c0e813b))) (q (q (w 0xc8c19280430871 0x1145a3863f01ce 0x25244a788a911de 0x8a409c801703d2) (w 0x1b540318737143a 0x27c1ef80a50d5e 0x29618a802f014a 0x1fc408825d0139)) (q (w 0x142204ec9070706 0x298c077816709de 0x2a2405b8085013a 0x1e3c55287790f12) (w 0x241c4748063122e 0x276487889d1216 0x278c018ce210061 0x23ba053c05f14c6))))) (q (q (q (q (w 0x274053894500fa 0xc54017816306b2 0x27a03ec0a5001a 0x2ec0d5409d80ea) (w 0x13c43b180d71c42 0x1f3448b812d01d6 0x3b944a288f312d6 0x27c04e88b112ca)) (q (w 0x1f618a80a500fa 0xf6312803d1215 0x4e411484290129 0xf431289170f12) (w 0x39c26c8840812b 0x67424b84f10a32 0x27624388f3099a 0x2745318493028d))) (q (q (w 0x52433484b70ede 0xc6c0a9868b0cb6 0x25a4187827b0b12 0x22c44b2894511e6) (w 0x1b3c01e809512ce 0x46c3d980a10faa 0x9c05d403d801a 0x14ac5a38325083e)) (q (w 0x1b5448b87890a4e 0x5c06b81390d5e 0x2d1a013c229143a 0x23bc4a680450146) (w 0x252c4a4894f1152 0x4e42b08a63004e 0x2a9403187370d06 0x1abc36a89170f12)))) (q (q (q (w 0x1ecc01e809f07be 0xc54017800d0236 0xdd426d402780fa 0x17c531839101de) (w 0x2a2405b808501ea 0x1e3c55287790baa 0x244c031891707ca 0x2274488890711d2)) (q (w 0x298a01ec075121e 0xf44a2805f0062 0xc54017807d004e 0x1ac6ff8864804f) (w 0x23d43dc8229017e 0x9c486894712c6 0x2ce2013c163062a 0xd403840319956))) (q (q (w 0xd62e5802b0b2a 0x116a01ecc950011 0x15d4162406b992a 0x1d61ba883280e3) (w 0x245c3b184910b4d 0xd444c0807480fb 0x169c0b5807d01da 0x1f648b8aa505be)) (q (w 0x3ec4c082df00e9 0x1f4037806d01ea 0x245c3bc839119b2 0x58c2a88cee80df) (w 0x19cc64a813c80eb 0x188411d407d894e 0x54419d82f51a96 0x172c00f828b1c3e)))))))) (q (q (q (q (q (q (q (w 0x8e450c8036812b 0xac2ca8af9194a 0x340b185cb06b2 0x342a015c00d006a) (w 0x20dc16984a5005a 0x1c2016c3a90076 0xc7c408802d048e 0xb648388e900fe)) (q (w 0xd630a8bd11645 0x16240ae8153098d 0x91c01a8823006f 0x208440f880b061e) (w 0x164c312807f101e 0xf405087d516ea 0xb477886830596 0x1b4544848a805b))) (q (q (w 0x2fe404284f50372 0x23a4419839101de 0x243c44e8911120e 0x245c55280630f1e) (w 0x57413685a2806b 0x7c47d8a330722 0x89c34188f911ee 0x58201ec0a116ea)) (q (w 0xb543f2831d0b2e 0x1eb44ec80cf0262 0x245c552827b01de 0x1b605087d50d9e) (w 0xe6c12e883f007a 0x2dd43128683044e 0x2bcc004403d8142 0x1c401e8ef080e3)))) (q (q (q (w 0x1ecc0168a63006a 0x9c18a802b0236 0x121c38e402b801a 0x16dc27280d70382) (w 0xb62e883a518fa 0x49201ec02b013d 0xcd2038c0630f1e 0x196c3348487192a)) (q (w 0xc403fc5870cae 0x1c405087d504f6 0x9c0158315007a 0x6428a409d801a) (w 0x1b44098819f03ba 0x1eb4020809f02ea 0x1b3c03880ef17f2 0x298c48b80a1154a))) (q (q (w 0xac18a859f013a 0x2c2c2438c68813b 0x14d41d38c66813f 0x260407e830f0f36) (w 0x1abc36a80a10d9e 0x28e031878f142e 0x169416c85bb09c1 0x67c0d288b91926)) (q (w 0x2960508b750d9e 0x2f4467a80a31671 0x28e2f3800d1b7e 0x263c01bc0370569) (w 0x28c07d89891302 0x1f545ba86831de2 0x164c08d87b30142 0x2fc052812f001a))))) (q (q (q (q (w 0x9c0158071007a 0xf6006809d062a 0x23e4477889900dd 0x67c036807480df) (w 0xd403787ad02ea 0x2a94367803d14c6 0x1a0c04e89170142 0xac18a8027001a)) (q (w 0xf6254889a806b 0x3c42b82d31185 0x116a036c5510a9a 0xd4013883309e2) (w 0x1b4474406f801a 0x1360318737009a 0xb0c0ee819f0a29 0x1b613d8d730262))) (q (q (w 0x1f32038c0410032 0x73c03ac5a715da 0x1e0c5128836813b 0x4641fc851900ca) (w 0x35c07780e114c6 0x46428583ee8147 0x29e33a87c6814b 0x245c2d38aa50145)) (q (w 0x1e643c18570816b 0x2de41385790272 0x125a05dc2d313b1 0x103432d8657096e) (w 0x1f743b681610662 0xc2ce82a30e62 0x6840fe865706ae 0x9ec31f85890432)))) (q (q (q (w 0x1eb405087d501a6 0x3ac0738917154a 0x116450740038f2a 0x10c10c8200818b) (w 0x34c31f80e70342 0x1ec1db4017802e 0x10e08e872f070e 0x5aa03dc3891341)) (q (w 0x1ec56b40c9802e 0x274c260806680f7 0x241a033c387073e 0x374488890b00ae) (w 0x31c0778020819f 0x3667298af08043 0x3764408a17111d 0x292074c91714a6))) (q (q (w 0x19a46b840ed9336 0x266c08c8b0b1116 0x221a078c0a10faa 0x218454940e981d2) (w 0x35c09f40f593a2 0x1c94575827b1ae6 0x2843ea8b750d5e 0x3ee1018ef081f3)) (q (w 0x3bc2047c08f1de1 0xb4477840fd8486 0x4967398ef0820f 0x3bc2097c4051de1) (w 0x34ac778413b9aa2 0x5061f88ef0827f 0x3bc2088c1111de1 0x14e47784147859e)))))) (q (q (q (q (q (w 0x4de09b8ef08293 0x3bc20a8c9d51de1 0x2cc7784095812a 0x2e624780b88167) (w 0x5562e88d1b0d39 0x5662c38e3b0b1d 0x5a412582a30361 0x1143478b05018a)) (q (w 0x1fa427e850106ca 0x21cc03186b10e6e 0x16f407b887d1112 0x222c15887d7111e) (w 0x3dc00688871126 0x21f40a18892818b 0x3bb406280f7001a 0x7540bf8e52818b))) (q (q (w 0x13dc286823e82cb 0x5a61938ebc82cf 0x21f4081816d8a42 0x1f5c43e814302e3) (w 0x3443d80c50562 0x9440c1414381ee 0x50e776814282ef 0x1cdc461817d10e1)) (q (w 0x314158805d00c6 0x34449892f1232 0x19a02ec14301ee 0x247c41c8cf5141a) (w 0x35cc5e989d901c2 0x10d2062c59304f6 0x35c48f88390a32 0x24844dc8529047a)))) (q (q (q (w 0x1bec48180c50106 0x17407b86af0e4a 0x31646b8a0e8107 0x20e07b89230106) (w 0x2fe408f80690935 0x3462034c0f70f5a 0x4fc5e987870f0a 0x1c4d481e28287)) (q (w 0x247c0a185930e0e 0x1abc37d887d00d2 0x281a003c05d01ee 0x50e34f869d0976) (w 0x20c16980070189 0x1e07b892310fa 0xce37080331389 0xff408e8a510c09))) (q (q (w 0x33d450683871336 0x2c2041c59317a6 0x1eb45fc89d9038a 0x21ec4888915156a) (w 0x67c35787250df6 0x36b40c387f68163 0x230c6b989d910a2 0xec19e80b104f6)) (q (w 0x1c94031873701ee 0x14f20bdc4270d5e 0x4cc24781b90036 0x1040328cfd1216) (w 0x1eb45fc80ef023e 0x227443d890d122a 0x1abc37d80630f1e 0x6e158803f084e))))) (q (q (q (q (w 0x18ec1ba860f0421 0x148c045810d041a 0x6467e835106f2 0x1040988065033e) (w 0x2fe40778175023e 0xac401f84270f5a 0x168410383428117 0x2b6c31a844909a2)) (q (w 0xdd40b0899d0af2 0x1c0436687e10f82 0x14cc35b805b064a 0x2224443888b111e) (w 0x6c13d808b10e6 0xfc0bd82d705aa 0x1a0c2f382b10106 0x46c58b8a65000e))) (q (q (w 0x18c3e2878f01ee 0x1de435787250df6 0x44200dc05d122e 0x10d44c18daf011e) (w 0xdb452b89c50f46 0x309c30e85f719ea 0x9cc3398a1b06ce 0x1c7c5984111893e)) (q (w 0x40c169870709e2 0x18c3c781110642 0x44618b86af0df6 0x243c48a80b10811) (w 0x13cc0e640b1913a 0x221c44788330237 0xc8c05488731112 0x2c6081803b0162)))) (q (q (q (w 0xe2467e80750a45 0x3bc3ef811f00ca 0x1abc37d87ad17f2 0x147c22486dc80eb) (w 0x1d4443882d0af2 0xb4c16c870709e2 0x6c088803f0162 0x1e3c00382b1084e)) (q (w 0x243200dc05d00c6 0x3dc03ac87b006a 0x2fc01a809a8263 0x4ce07b80270137) (w 0x1e3c09980dd110d 0x1c00d813100c6 0x3dc01a850681bb 0x1f603e805e8267))) (q (q (w 0x12450784530591 0x1c1c16985510162 0x9c077850909e2 0xfc07482b101ee) (w 0xac400d80dd00fa 0x1b72003c00700ba 0x3bb4003401b883a 0x3dc034887c800f)) (q (w 0x266c67a8ce28093 0x16742cb865680d3 0xce28f803280fb 0x1abc37d8eed0091) (w 0x2c6776817a8093 0x151443d80ef03dd 0xb6441b81810312 0x12435786fb0162))))))) (q (q (q (q (q (q (w 0xac402e8083007e 0x14a421240dd800e 0x151441588630302 0x14cc02d83270ab6) (w 0x9ec03e80b105b2 0x1f5435786d50df6 0xfc02480dd0142 0x1742f382b10106)) (q (w 0x12947204049800e 0x50c43e82d30226 0x164c09f85111dda 0x35404040b184f6) (w 0x9ec1588d7313b2 0x1eb404b849a8103 0x3dc48186af0df6 0x20e40878a40812f))) (q (q (w 0x20404b887d0302 0x240c058803f1d46 0x1c2bb82b101ee 0x245c3bc86af0e4a) (w 0x12402e80a10faa 0x62c2a281ee8103 0x25e2ec881101c2 0x25c058c4570531)) (q (w 0x144448a890710f6 0x2d745ad8698812f 0x2e9c24382250cd2 0x50c1698d7301ae) (w 0x1444776809704f6 0x1abc39286fb000e 0x2843ea89170ec6 0x33a04bc04900ba)))) (q (q (q (w 0x20da067c0ef0a8a 0x21ea06ac2d90302 0x1c06780dd9dda 0xac404b803f0092) (w 0x14840c78dac8093 0x1abc39280a91ae6 0x640cf8058819f 0x1665fc81750f5a)) (q (w 0x16442881891059 0x14cc02d8325064e 0x1bec06782d905aa 0x1f435786d50e4a) (w 0xb5c05087d504f6 0xfc0248eed019e 0xac407b8081012e 0x1762024c0070bce))) (q (q (w 0x21ec42c8ab50556 0x1abc37d80f71206 0xab446f844a8103 0xa7429b848707ba) (w 0x1e242c180811cf6 0xb2403189170e6e 0x25b4169855b0a8a 0x3bb475983f50e0e)) (q (w 0x1c02e80f70092 0x1262888142800f 0x3ac362835f0191 0xec368821d0646) (w 0x1f435786fb12c2 0x20613d80a10faa 0x14440c580b11025 0x20dc16c8ab4812f))))) (q (q (q (q (w 0x2c60c581891022 0x47c67e802316a1 0x14413140238f5a 0x146213800700ba) (w 0x11a41f981250c8d 0xb6423340c98c2e 0x109c0648262819f 0x240c015887a8193)) (q (w 0x353a015c0f7121a 0x35a472383210cfe 0x2ce40fc8a8d0616 0x164c35786d51656) (w 0x14402e802b04f6 0x1c2c98c0f000e 0x514015ceed00a2 0x1eb2087c05d000e))) (q (q (w 0x1d2401f80270936 0xac407b805f0132 0x14435786fb021e 0x174003802b1dda) (w 0x164c2a28c0e8057 0x1460158051000e 0x2a1202fc181108d 0xac003805d00a2)) (q (w 0x221c27b853a800f 0xfc776802b9126 0x17629d888680a3 0x43e08c84f11dda) (w 0xac4003802500a1 0x94158810f01ee 0x5fa028c0f7000e 0x24641fd80d9032e)))) (q (q (q (w 0x14c48a80f71206 0x3dc012887b121a 0x20340c3885080a7 0x297c02e8521064e) (w 0x224c3d0888710fa 0x3dc00380250562 0x14415880531dda 0x5b452f4051800e)) (q (w 0x224c3d0887b10fa 0x1c07b80250562 0x3460bb80d080a7 0x1460288eed00a5) (w 0xc8c0ed819f055d 0x40c01d8c93064a 0x1f5403e86af0e4a 0x59a029c27b0142))) (q (q (w 0xcfc68740d994aa 0x43e04c81510376 0x36630a80d90501 0x7e41488ddd0335) (w 0x27f438b830b0382 0x1cdc06b8e7b0e36 0xc9c46183330906 0x36401f810f10a2)) (q (w 0x21f415888930f42 0x36aa06cc88704f6 0x1c3438980cb035e 0x27f438b801d017a) (w 0x1cdc09581270e36 0xc9c46183330906 0x167c2f3855b10a2 0x36413d88731126)))))) (q (q (q (q (q (w 0x224c3d0887b10fa 0x3dc00380250562 0x2a5a00eceed00a2 0x1c07b80251dda) (w 0x330c039401d803a 0xac40188025807e 0x7407b8903000e 0x384252883880a3)) (q (w 0x126c6f881d9007e 0x9ec00e82b100a2 0x20e2028c0f71206 0x147c630803f002a) (w 0x306448e8bd3035a 0x144169812109e2 0x3dc09d813f1a32 0x56003801d0562))) (q (q (w 0xac40a7807f0049 0x240c13d8007003a 0x5c114402581ee 0x94490849b03b2) (w 0x3dc481827b0bce 0x318460c891c802f 0x19a42a6869d09e2 0x9ec00e814f0cae)) (q (w 0x962c380f71206 0x291c33e85ab1155 0x20e2028c519154e 0x1464908051047a) (w 0x14401f80ef0171 0x5c16980251242 0x21f4495827b002a 0x3dc00e80071206)))) (q (q (q (w 0x2a9401140158562 0x179c158868d0266 0x8e28f8e04802f 0x52012cb490675) (w 0xc4028c03f002e 0x1ce158801d000e 0x1cc03fc05310f5 0x1ce00380150b3e)) (q (w 0x3dc01a8bd30359 0x46a05cc007003a 0x2274487890b03ae 0x14c4b0803b021a) (w 0xfc07780070b3e 0xfc077834b0562 0x1fc15880b9017b 0x1c00a859f00e6))) (q (q (w 0x343c011882c80e7 0xc45e8803f002e 0x74003813f0276 0x22c48540178562) (w 0x1f1439287d502b6 0x1abc0508aa5084e 0x3dc346800b00c6 0x1fe003859f0562)) (q (w 0x22e16a82d70172 0x13c45e98c191101 0x343c41681210046 0xb6400b808b111e) (w 0x4ec09f807305a6 0x5e00a801d000e 0x7467a802d1671 0xb62c3854d000e))))) (q (q (q (q (w 0x5c01682b100a1 0x1ce2cf805280a3 0x20b428f8b490d3d 0x21ec03982d305b2) (w 0x74003854d00a2 0x1940764051802a 0xac407b800b016a 0xcd2039c01d000e)) (q (w 0x25441c3867d097e 0x11431d408b99ea 0x18c03f87950e6e 0x1fe158803f01de) (w 0x2d628f81550d3d 0x2e615880730179 0x1cc05c82d500fd 0x14a03fc051002a))) (q (q (w 0x167c252882d05b2 0x14c16c84e08173 0xac42e981cb0756 0x106430040bd8b3e) (w 0x357c30e80fb0116 0x1aaa05cc0b9017a 0x19fc19f80230c36 0x72c72187fe817b)) (q (w 0x3ec55686008197 0x2f40658d5f0c3a 0x1e242128565105a 0x1f6c3ec86d50ef2) (w 0x2e401f8159091e 0x1fc43d888504f6 0x1c00a801700a2 0x251a00ac2b1003a)))) (q (q (q (w 0x3bc012812d18c2 0x2f446c8803f0046 0xac409d813f0062 0x248c4868007003a) (w 0x5e4b888b501ee 0xe8408e80fd0b6d 0x4b44a38b390ba2 0x5c016803f01de)) (q (w 0x2434158801d000e 0x25c445a80f71246 0x5e00a8977110e 0x364425280bd0ad5) (w 0x74158813b027e 0x148c0678843000e 0x243413d80f71246 0x3dc03989228047))) (q (q (w 0xfc247820e804b 0x258c0118587004a 0x2434443827b002e 0x30d200ac2b1002a) (w 0x54452183d90cfe 0x7400a85cb0132 0x7ac2084015800e 0x5e2e985b30b62)) (q (w 0x147200aceed0029 0x29e2011c0a10faa 0x1a62012cd6104ce 0x5c012867f1776) (w 0x5e09f855707ea 0x8a012c5450029 0x29e42e886990cd2 0x161c1fa808b007e))))))))) (q (q (q (q (q (q (q (q (w 0x1c00e8015002e 0x542ab80250562 0x3dc03a8902802b 0x1ffc17a83d8802f) (w 0x240a012c51f1c3e 0xea016c0f701aa 0x2432016c02d02ee 0xc607b890300de)) (q (w 0xac400387390039 0x16f407c4007802a 0x174447803f09e2 0x222c43d87d70056) (w 0xac407b800d1126 0x18c42d14015800e 0x20cc42884cf058e 0x223c5ba8551141e))) (q (q (w 0x2843ea8aeb0cb6 0x21f406f87ac803b 0xae35786fb01ee 0x5040098cf509c9) (w 0x1392009c115075a 0x14667a854916fe 0x14602883811671 0x1c24384a90021)) (q (w 0x13c00a801300a2 0x4bc16a8d068023 0xa842f781f90c16 0x47c02087ef07ba) (w 0x3bc5fc87ad00ca 0x240c48a887b008a 0x3dc4878a2b1226 0x1abc37d80630e6e)))) (q (q (q (w 0xfc00386ff0f66 0x1482039c2b10022 0x11c46b682d313b2 0xe8a03ac6af0e4a) (w 0x331c208407f811e 0x276403282d3088a 0x22e158803f17f2 0x22c445801d110d)) (q (w 0x15241c3807500fe 0x1bec07b854d0056 0x5400386af0e4a 0x9ec1588011007e) (w 0x16240b0401180e6 0x4d403682d50fba 0x3bc3d689d906be 0x9ec35787250df6))) (q (q (w 0xa00ec0a10faa 0x249c491892901be 0x26c001c00701ee 0x4400b80f701d2) (w 0x1b6278842e8023 0x1234039c1cd0075 0x195c3e782b304ea 0x2c2c1c486690766)) (q (w 0x266c1c2806d1156 0x2843ea891700d2 0x28ac488890f113a 0x3dc48180071226) (w 0x19c2034c90b122a 0x12e41bf834f0fc6 0x2fe43d6827517ba 0xfc54e848f0046))))) (q (q (q (q (w 0x1abc37d82b100d2 0x2843ea89170ef2 0x28ac488889d0d06 0x21ec48580071226) (w 0x8e0088015121a 0x2044b4813907fd 0x1f5413d807d117a 0x14644cc40698142)) (q (w 0x2b40818b0b0272 0x162432b81050cd2 0x1f5413d807d0d06 0x18c39b80450142) (w 0x39c075846c80db 0x26e45aa863f0202 0x3dc036896713ba 0x9ec03e86af0df6))) (q (q (w 0x11403480a10faa 0x1d600380630e6e 0x9ac45885310c7d 0x1a403a81a10346) (w 0x1f540318737008a 0x1c37f87b30142 0x5741ae80d280d3 0x26244c782b50c76)) (q (w 0x1f437f87b31182 0x1c05087d504f6 0x25cc036897480eb 0x3dc4cd8069116a) (w 0x1c0018075084e 0x744b440698d06 0x5d42948019033e 0xc034803f17f2)))) (q (q (q (w 0x1abc39286fb0562 0x3c200cc683000e 0x221c061803f15e6 0x4400a82b10032) (w 0x2843ea802304f6 0x9c0014015800e 0x5400b80f701d2 0x2632008ceed0022)) (q (w 0xc8c21c4015822e 0x67c0e280af0496 0x324c6b9803b0206 0x9ec03e86af0e4a) (w 0x1cdc02280a10faa 0xdc4c4401980c6 0x1bfc3d98b751182 0x2843ea827b00fa))) (q (q (w 0xae4032807a8047 0x1e540b5803f01ae 0x1abc37d82b10f5a 0x15140084037800e) (w 0x9040c380c680d3 0x2fc187812d10d6 0x262203ac88d129a 0x2fc048407b859a)) (q (w 0x22e029888b05b2 0x1d52047c059007d 0x54169812d0092 0x1624029888b1296) (w 0x1f415881a500f6 0x12605087d504f6 0x1bec5fc837f0039 0x266c5ae401d8d5e)))))) (q (q (q (q (q (w 0x195c54e8669007e 0xdc05883b08123 0x1f54158800d0122 0x244c51589110142) (w 0x245407b8903000e 0xb443d40379216 0x3dc4818069006e 0x1be2016c011122a)) (q (w 0x12540bc8037808e 0x1e2432d8657096e 0x182c05087d5122e 0x1ecc1f285ef0c12) (w 0xdc68340478dfe 0x17bc305804704ea 0xb44838ead07ca 0x1bfc3d989170f12))) (q (q (w 0x244c5158911121e 0x245402280691216 0x240c00380630e6e 0x244006402d81ee) (w 0x21f449089291146 0x1f5415880f7124e 0x21aa01bc0070142 0x1c44680bf0ab6)) (q (w 0xb413d8eed006e 0x1092023c01100d2 0x3438888850316 0x1b204dc2b101ee) (w 0xac400e803f1336 0x22c444280230d06 0x162404d86830122 0x3bb401b808b008e)))) (q (q (q (w 0x1abc36a82b101ee 0x4400380a10faa 0x76016827b00d2 0x137a01bc5110279) (w 0x2fd43a8866d071a 0x121c25b8037125e 0x196c334860b0c12 0x228c22e89f50de6)) (q (w 0x249c495891d1252 0x1f45ba82b11142 0x11e05087d504f6 0x1b645e8075131d) (w 0x3dc00687d702e1 0x89c09640758562 0xfc33080c301de 0x9ec03e8b750562))) (q (q (w 0xdc01180a10faa 0x121c33480750d06 0x1b4024865b0cae 0x2843ea827b00fa) (w 0x1a4016801d008e 0x12607b80070022 0x1374085818b0481 0x1cdc15880f71632)) (q (w 0x42a036c00700c6 0x14440a1817d05a6 0x212203ac00701ee 0xfc02b80e50302) (w 0x261c4b4806d00ea 0x245c3bc82b1129a 0x1c05087d504f6 0xeec18d839880af))))) (q (q (q (q (w 0x2fd43588019038a 0x1f840b082db15d2 0x2dd436287010e82 0x11403e86ff0f66) (w 0x162432d80630e6e 0xc8c13d80a10faa 0x3ab4454406d864a 0x155203ac1a11162)) (q (w 0x22e0318737160a 0x133454e89550cc1 0x5403a808b00da 0x2843ea8b750562) (w 0x9ec00386ff0f66 0x26642dd8a5a802b 0xe4400c85a305a6 0xfc3308a9d0636))) (q (q (w 0x195c2438669006e 0x2dd415885890cb6 0x1bfc3d980a10faa 0xb6402f401984f6) (w 0x15c00a801900a6 0x1a4016801d008e 0x58c07b80070022 0x71406d40158092)) (q (w 0x2c1438b831b1ae6 0x1ec0a9875105b6 0x263c15a894f0046 0x3dc02380151312) (w 0x1abc39280630e6e 0x1bfc3d980a116ea 0x9ec0348011000e 0x2912008c01d005a)))) (q (q (q (w 0x5607b8011000a 0x29427884d10251 0x1c43d640198232 0x760ba80ef17f2) (w 0x64011c03f148a 0x1e3c2cf82b111ba 0x1abc39286fb00c6 0x18c3c7892300aa)) (q (w 0x424011402d9256 0x1c9437d859f0562 0x22442d40378d5e 0x1abc37d8a45012e) (w 0xdc48e89170ec6 0x54011892b005a 0x442cf85950562 0x1abc39286fb1206))) (q (q (w 0x37200ac00701ee 0x8e00880f7000a 0xaf40528891106d 0x442ca887b002e) (w 0x243400386af0df6 0x1c2ca8cab1dda 0x242a016c0230022 0x109c46e81f71672)) (q (w 0x165443d801701de 0x2274008859f000e 0x3bb4158803f121a 0x29e200bc023005a) (w 0x1c016c5951956 0xde00b80230022 0x11e2ca88dd14f1 0x9f413a824b0871))))))) (q (q (q (q (q (q (w 0x176416c89d90076 0x11c48380851576 0x3bc5fc87ad0082 0x1abc39286fb0022) (w 0x2454022890f113a 0xfc00380630e6e 0x5c01b80dd0562 0xe5200bc0150046)) (q (w 0x22c58d87d7064e 0xb6c15880f7000a 0x2012002c59f00a6 0x2cc442584d10af6) (w 0x46415e80a509e2 0x2ce400540239956 0xd742f5400b81ee 0x223c3e28be50182))) (q (q (w 0x20b455386690cae 0x21cc440888d110e 0x8c27085bb0016 0x18c3c782b11956) (w 0x2843ea86af0daa 0xb6416d82d304f6 0x1c2ca859f00a6 0x4400a8017000a)) (q (w 0x30a464588328017 0x2843ea854d110a 0x20b405a82b1007e 0x2c01f801d110e) (w 0x1abc39286fb0562 0x167c02982d905a6 0x4400a8017000a 0x29fc2a0400b9dda)))) (q (q (q (w 0x1a7c23288088047 0x20b44408525031e 0xb401f801d111e 0x18c3e282b10046) (w 0x1c35787250df6 0x14005851b05b2 0x5400b805305a6 0x1677680110b3e)) (q (w 0x24641fd816510f5 0x243407b8903001a 0xa9c23f400b80c6 0x1c15889d101ea) (w 0xce42b54011800a 0x2a9c71a83670a9a 0x2b241698837016a 0x3dc48182b10206))) (q (q (w 0x2ec01f40158ce6 0xac41b381ad001e 0x17c40008d06802f 0x181c10a82970862) (w 0xc8450d8623002e 0x243c44e8031002a 0x1ecc35787251226 0x18c39b80450dfe)) (q (w 0x161c33980f71206 0x245400580110b22 0x37400282b1000e 0x2464068887a8003) (w 0x2e07b8903001a 0x149401f8093106d 0x16441b584f10a22 0x14158800b0022))))) (q (q (q (q (w 0x245407b8903000e 0x105c0d640018002 0x3bb4447400b8756 0xc8c0394015801a) (w 0x224c439888909fa 0x221c02e8a5f0fae 0x3dc006800110fa 0x5200bceed0562)) (q (w 0x324200ac01701ee 0x204a00bc4d10a96 0x1e2a011c92307aa 0x216c2a581230032) (w 0x8c062801709a2 0x18c357878f0df6 0x407b89230562 0x5400380110b22))) (q (q (w 0xfc03580a28033 0x1415880a90da2 0x1c00885910002 0x295a011c6af0df6) (w 0xb6002802305a6 0x272018c0f700dd 0x13c428c80378eaa 0xb4c16c87071056)) (q (w 0x1415880bf0046 0x1c00885910002 0x1644018802d0083 0x6400a80070022) (w 0x2fc0168864808b 0x11400c80150002 0x1ac3aa812c805b 0x25c4016802f128e)))) (q (q (q (w 0xac407b8045116a 0x1c00885910002 0x6600c8015000a 0xb4c41680a70165) (w 0x3fc4618337110a 0x2224439801710a2 0x5e77680630e6e 0x160400b8149141d)) (q (w 0x644438eed10fa 0x1644776800101ee 0x5400280070022 0x8c12d8040802f) (w 0x3dc49580050562 0x24ac4bb8031111e 0x5c776888f01ee 0x5400380110b22))) (q (q (w 0x3dc0068a44802b 0x1644600836a802f 0x1c00b80118022 0x297a00cc015000a) (w 0x34776871102d2 0xac400c800101ee 0x140038011002a 0x156c4284001802a)) (q (w 0xc043694005864e 0x53417980d70be6 0x157403388810aa2 0x1acc428803f0c0e) (w 0x13dc40682470c32 0xec3d98321064e 0xac437f8a5f1066 0x221c3eb888d1126)))))) (q (q (q (q (q (w 0x3400382b110f6 0x3bb4000801701ee 0x21ec0028a5e8023 0x4400b80f7001a) (w 0xda002ceed0562 0x109c055816f09e2 0x4158887b00de 0x243407b8903000a)) (q (w 0x13c457740119dda 0x240c09884270156 0x56002800101ee 0xa9c1b38787001d) (w 0x3e4e880f5054a 0x16440078eed0029 0x4400280070562 0x5677687488023))) (q (q (w 0x4400280990006 0x2044ba40038002 0x14c0cf81c302ba 0x1ecc35787251926) (w 0x1f5413d807d0dfe 0x146404740178142 0xc3c02d80ab064a 0x25d42998849006a)) (q (w 0x1bec15880f7117a 0x1f435786d50e4a 0xb5405087d504f6 0x357400b82d705b2) (w 0x1434180110132 0x6600380010c4a 0x414011c1d1098d 0x2dd435786d50b12)))) (q (q (q (w 0x2843ea827b00fa 0x109c055402d85ae 0x7401f80350a32 0xac407b8973108e) (w 0xb6435787250df6 0x4404c8d5d002e 0x431280050d06 0xef2017c003000e)) (q (w 0x5840cf87e10ea6 0x640178589005a 0x357400b82d505ae 0x1a0c04c8625000e) (w 0x405087d516ea 0xc008827b000a 0x162407980228007 0x1ecc5ba86af0daa))) (q (q (w 0x1f5413d807d0dfe 0xa00bc2d70142 0xac42c8800f1dda 0x373a001c005000e) (w 0x70433f8c9305a6 0x165409d85b307b2 0x12a00cc5cb0132 0x248c3e68449026e)) (q (w 0x172c54a84f10c4a 0xfc12382868047 0x357401180a90076 0x643528eed05a6) (w 0xac407b80030b96 0x1c943418099000e 0x1400080110d5e 0xec123821e8007))))) (q (q (q (q (w 0x1400180f71206 0xcb442c40118002 0x20dc124818900b6 0x4416c84c70bb2) (w 0x243c4818a2b1222 0x189400380f7113a 0x2dd400186830002 0x4600280a10faa)) (q (w 0xfc243802109d1 0x3bb4015865b1aba 0x1c15880f71146 0xc34180010132) (w 0x35c13d80a10faa 0x1435787251ae6 0x57c64840198022 0x230c0ae824710d6))) (q (q (w 0x1c00c80530076 0xc34180010c4a 0x1bfc3d980630e6e 0x2843ea827b00fa) (w 0x1abc3928c93033e 0xc2a00cc011000a 0x1c040fd8acf0446 0xa7c0b081e70fc2)) (q (w 0x24a40cc89271146 0x2dd435786d51142 0x8605087d500fa 0x16a011c5111589) (w 0x67c00b83250a6a 0x5d4077801d00b2 0x1abc36a87250df6 0x2843ea827b00fa)))) (q (q (q (w 0xfc00a82d705aa 0x26431282b10046 0x8416980030002 0x1a0c008827b0032) (w 0x2a1407b8007000a 0x1e00180050002 0x11e41fa802502ad 0x3dc00180070b96)) (q (w 0x1400080990562 0xe1c0839c8003 0x16000831510f1 0x3bb4003c0f7001a) (w 0x13443a184ae8023 0x17f43038211101e 0xfa00ac8fd07fa 0x269447980831516))) (q (q (w 0x21e403187c5002a 0x407b88eb11ea 0x3bb418a85930022 0x5e26883c8802b) (w 0x13c009803d00a1 0x104431584d48027 0x2dd41c48cc70b46 0x15a440740198142)) (q (w 0x111200ec4711ada 0x26ac1ee85ef0032 0x1fc00b86ff0f66 0x4c2a68387003a) (w 0x23f407b88eb141a 0x294c51988fb003e 0x5400088f9122e 0x27c27440138022)))))))) (q (q (q (w 0x35c4f1803f1336 0x23a400988f3143a 0x1f54519801f11ea 0x21e400a80110142) (w 0x4e18a8eed0002 0x23cc0c9803305c9 0x23ac088801b0086 0x164443c88e901ee)) (q (w 0x440008013001e 0x13c463080b6802b 0x6cc169870706de 0x29444078dd908c2) (w 0x164400a806509a2 0x23ac0088013001e 0x23d447e88e901ee 0x3bb418a800110f2))) (q (q (w 0x5611782068027 0x203c12888cf0295 0x23f400a806509a2 0x237459c401591ea) (w 0x23ca00ac0150b2a 0x21e408c801502b6 0x3dc47588e9003e 0x167c00884270002)) (w 0x5677683150026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523767),(1,132506722181325),(2,12483543070),(3,16644522142),(4,136905372663886),(5,1121523315238363278),(6,136352328269855),(7,1121520564512931954),(8,2031802),(9,1080990369440194746),(10,1080987069764288627),(15,119309226369078),(19,67707889606682459985420319),(20,145657469609199644183546207444986459537431),(26,554659404363947973620892442655),(28,1121523315909451977),(37,75264524642100070147293298),(38,75263712782684544809050166),(45,4362567728),(48,16174686353),(59,12885426230),(60,9187564043225643221106),(67,187),(70,2150183025642155659743182840913949),(74,75264524642091273382944822),(80,420),(85,75264524574545525981036622),(100,136905372819663),(102,1013409982387240976),(123,193),(129,4362567736),(131,123708951314577),(163,1121528813870243985),(175,1121528813467541680),(183,1121528813870309583),(185,66528037576783),(217,508960088569348113),(280,292766414190927901),(294,9187514500331140137160),(297,277328793864097631546246447120),(298,1115169304108169202560255507446465353897680918),(355,35738087718941),(394,183),(488,708169711632496383994859061270),(541,1085495068646342801),(557,1121523315506872434),(600,12214255646),(616,13892722831),(655,136903761952921),(712,15705358563),(850,136904768422002),(855,432),(893,3547423),(895,416),(899,136903694680178),(917,32989308665882),(970,2080587798),(985,3416427),(1062,65894058092349051997651008),(1089,963870386419859479),(1128,9187564043226247241842),(1251,8596691698438763839505),(1265,436899197472956447),(1276,10551929455767118389273),(1288,977397681265098894),(1303,1013423728900579470),(1329,14362820694),(1340,1843400),(1417,132506252378321),(1466,3449191),(1486,1288072926217846801),(1603,1040451924674601159),(1788,9187527987483609186358),(1910,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x116c2a48c871421 0x5c4f188f2802f 0x23d4474800b14c6 0x13c44e3400b8002) (w 0x6cc16987070d4a 0x2c268880f04a2 0x23d447e80f711d6 0x40088013002a)) (q (w 0x2e18a80010962 0x85c12782950119 0x8c402d872b0206 0x179c008c123064e) (w 0x23dc47480f711d6 0x2c2ad885711fa 0xc5400084b10002 0x17bc31585a28027))) (q (q (w 0x134451783dd0712 0x1ecc128880f020e 0x28437f82c716ea 0x156c42b88f90b12) (w 0x1644007800c802b 0x23a447e88fb002a 0x2c00980f711d6 0xc5400084b10002)) (q (w 0x3401c8a788027 0x3dc005801310f2 0x2e18a8eed0002 0x3dc43c80c90019) (w 0x4e77680010016 0x2200ac00d0961 0x340008009803e 0x109c006800f01ee)))) (q (q (q (w 0x4c2c880f70016 0x52007c0010962 0x3dc00584270012 0x220c12a40098002) (w 0x147c22482d3106a 0x12c35284f10006 0x23a447584270156 0x37e400488f71132)) (q (w 0x298c0a3859f0c4a 0x443c800d02de 0xe007800b01ee 0xc47a84730095) (w 0x3dc43c800d028e 0x2400780010016 0x23d2001c3151dda 0xc544758879006a))) (q (q (w 0x26001800101ee 0x22044478173110d 0xc07b800d1126 0x21e402680268017) (w 0x24005831511d6 0x3bb4001800101ee 0x16c12880cc8013 0x2e2ad8857064e)) (q (w 0x1cac081824f0051 0x48c19382c70f2a 0x156c43c88570022 0x23a444c88f711fa) (w 0x2400080f711d6 0x2c47e400d862a 0x407b88eb11d2 0x2618a800d0012))))) (q (q (q (w 0x2e00080f700ed 0x9c47a80350099 0xc00080f7062a 0x2e74129400d8016) (w 0x1bec10b81e1052a 0x8c4081805b0e56 0x215c09183270d5e 0x23a444c88f711de)) (q (w 0x2431280030002 0x2c0c48315001f 0x1a005c007001a 0x151c426400d801a) (w 0x4607b80030316 0x204c030815f0499 0x4442d8123173a 0x2474481800d0012))) (q (q (w 0x3dc00186af0df6 0x27e41e84011800e 0x1bec0088a6301c6 0x2474481800d0d5e) (w 0x3dc001800b1072 0x342ad800e8007 0xe00283150006 0x407b83150129)) (q (w 0x600380030012 0x3dc21d855b0329 0x2c4c03c85250b96 0x4003800911a2) (w 0x3bb40028003001a 0x10e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h23 h55 h59 h61 h80 h95 h97 h110 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1046 u23 23),Z1894,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,Z1259,Z2057,(R Z3015 u114 114)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,Z1452,Z2240,Z3491⟩,⟨⟨(R u80 Z810 80),Z4145,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u98 Z1735 98),(R (R Z2461 u16 16) u46 46),Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R u110 (R u98 Z1948 98) 110),(R u126 Z2794 126)⟩,⟨⟨(R u80 Z388 80),Z3987,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1305 18),Z2094,(R Z3123 u128 128)⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,Z1500,Z2266,Z3577⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2597,Z3786⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3930,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1169 95),(R Z2006 u111 111),Z2904⟩,⟨⟨(R u65 Z449 65),Z4009,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2151 98),Z3319⟩,⟨⟨Z648,Z4099,Z648,Z648⟩,(R u126 Z1546 126),(R u110 Z2356 110),Z3620⟩,⟨Z917,(R u34 Z1811 34),Z2655,Z3817⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3950,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1224,Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,(R Z4029 u23 23),Z518,Z518⟩,Z1406,Z2205,Z3424⟩,⟨⟨(R u110 (R u80 Z713 80) 110),Z4122,(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,(R (R Z1629 u16 16) u31 31),(R u110 Z2377 110),Z3684⟩,⟨(R u18 Z981 18),Z1855,(R Z2696 u114 114),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R Z1903 u97 97),Z2756⟩,⟨⟨Z342,Z3973,Z342,Z342⟩,Z1271,Z2065,Z3088⟩,⟨⟨Z564,Z4054,Z564,Z564⟩,(R Z1468 u31 31),Z2250,Z3498⟩,⟨⟨(R u80 Z816 80),Z4154,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1746,Z2499,Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z1962,Z2871⟩,⟨⟨(R u1 Z415 1),Z3993,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),Z2103,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1506,Z2270,Z3589⟩,⟨(R u82 (R u65 Z862 65) 82),Z1782,(R (R Z2620 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3935,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,Z2011,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R u95 Z1372 95),(R u110 (R u98 Z2160 98) 110),Z3325⟩,⟨⟨Z659,Z4106,Z659,Z659⟩,(R u127 (R u95 Z1588 95) 127),(R u126 (R u110 Z2361 110) 126),Z3637⟩,⟨(R Z940 u23 23),(R u98 Z1827 98),Z2673,Z3829⟩⟩,⟨⟨⟨Z305,Z3955,Z305,Z305⟩,Z1229,Z2040,Z2965⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,Z1413,(R (R Z2219 u111 111) u123 123),Z3451⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4128,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u95 Z1637 95),(R u63 Z2392 63),Z3691⟩,⟨(R u82 Z997 82),Z1868,Z2706,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3902,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1072,(R u34 Z1912 34),(R Z2778 u62 62)⟩,⟨⟨Z346,Z3978,Z346,Z346⟩,Z1282,Z2077,(R Z3094 u59 59)⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,(R (R Z1473 u31 31) u61 61),Z2255,Z3521⟩,⟨⟨(R u80 Z822 80),Z4159,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1763,(R (R Z2537 u97 97) u114 114),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3921,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R Z1982 u55 55),Z2878⟩,⟨⟨(R u1 Z423 1),Z3997,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z630,Z4079,Z630,Z630⟩,(R Z1526 u62 62),Z2294,Z3598⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R (R Z2641 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3940,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,Z2017,Z2922⟩,⟨⟨(R Z483 u2 2),(R Z4019 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u95 Z1384 95),Z2174,Z3335⟩,⟨⟨Z665,Z4111,Z665,Z665⟩,(R u127 (R u95 Z1595 95) 127),(R u126 (R u110 Z2365 110) 126),Z3651⟩,⟨Z962,(R u98 Z1837 98),Z2681,Z3833⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3959,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,Z2044,(R Z2991 u62 62)⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,Z1430,Z2223,Z3460⟩,⟨⟨(R u95 (R u80 Z753 80) 95),Z4133,(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,(R u80 Z1646 80),(R u63 Z2399 63),Z3716⟩,⟨(R u82 Z1009 82),Z1880,(R (R Z2722 u55 55) u61 61),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u110 (R u98 Z1936 98) 110),Z2783⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,(R u18 Z1297 18),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u80 Z597 80),Z4063,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u95 Z1484 95),Z2259,Z3559⟩,⟨⟨(R u80 Z827 80),Z4165,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1768,(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3925,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u95 Z1160 95),Z1988,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4005,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,(R u34 Z2131 34),(R u63 Z3273 63)⟩,⟨⟨Z634,Z4091,Z634,Z634⟩,(R u126 Z1536 126),(R Z2302 u61 61),Z3615⟩,⟨(R u82 Z906 82),Z1799,(R (R Z2646 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1216,Z2025,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z513,(R Z4024 u23 23),Z513,Z513⟩,Z1400,(R Z2193 u59 59),Z3384⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,(R u95 Z1600 95),(R u110 Z2370 110),Z3670⟩,⟨Z970,(R u98 Z1841 98),Z2691,Z3840⟩⟩,⟨⟨⟨Z331,Z3964,Z331,Z331⟩,Z1247,Z2051,(R u126 Z2997 126)⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,Z1439,Z2230,Z3465⟩,⟨⟨(R u95 Z767 95),Z4138,(R u95 Z767 95),(R u95 Z767 95)⟩,(R u34 (R u1 Z1669 1) 34),(R Z2456 u46 46),Z3722⟩,⟨Z1023,Z1887,Z2736,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3886,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z1898,(R Z2751 u125 125)⟩,⟨⟨Z336,Z3970,Z336,Z336⟩,Z1260,Z2059,Z3071⟩,⟨⟨Z557,Z4050,Z557,Z557⟩,Z1453,Z2241,Z3493⟩,⟨⟨(R u80 Z812 80),Z4147,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u98 Z1736 98),(R u110 (R u80 Z2474 80) 110),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),(R u110 (R u98 Z1949 98) 110),(R Z2802 u114 114)⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u18 Z1306 18),Z2096,(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,Z1501,Z2267,Z3578⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,(R (R Z2615 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3931,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1172 95),(R (R Z2008 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4010,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2152 98),Z3321⟩,⟨⟨Z651,Z4103,Z651,Z651⟩,Z1547,(R u110 Z2357 110),Z3632⟩,⟨Z926,(R u34 Z1813 34),Z2656,Z3823⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3951,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1226,Z2034,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z519,(R Z4030 u23 23),Z519,Z519⟩,Z1407,Z2211,Z3437⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,(R (R Z1630 u16 16) u31 31),(R u63 Z2385 63),Z3686⟩,⟨(R u18 Z982 18),Z1860,(R Z2697 u114 114),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3898,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,Z1905,Z2757⟩,⟨⟨Z343,Z3975,Z343,Z343⟩,Z1274,Z2067,Z3091⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2252,Z3500⟩,⟨⟨(R u80 Z818 80),Z4155,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1751,Z2511,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z1965,Z2872⟩,⟨⟨(R u1 Z417 1),Z3994,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2106,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z626,Z4075,Z626,Z626⟩,Z1512,Z2271,Z3591⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z2623,Z3795⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3936,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2013,(R Z2911 u128 128)⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,(R u95 Z1373 95),(R u98 Z2163 98),Z3327⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,(R u127 (R u95 Z1589 95) 127),(R u110 Z2362 110),Z3639⟩,⟨Z950,(R u98 Z1828 98),Z2678,Z3830⟩⟩,⟨⟨⟨Z309,Z3956,Z309,Z309⟩,Z1232,Z2041,Z2968⟩,⟨⟨Z529,Z4035,Z529,Z529⟩,Z1415,(R Z2220 u123 123),Z3452⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4129,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u95 (R u80 Z1638 80) 95),(R u63 Z2394 63),Z3697⟩,⟨(R u82 Z998 82),Z1872,Z2707,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z1074,(R u34 Z1917 34),(R Z2779 u62 62)⟩,⟨⟨Z347,Z3979,Z347,Z347⟩,Z1288,Z2080,(R Z3096 u59 59)⟩,⟨⟨Z581,Z4060,Z581,Z581⟩,(R u95 Z1474 95),Z2256,Z3524⟩,⟨⟨(R u80 Z823 80),Z4160,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1764,(R (R Z2538 u97 97) u114 114),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3922 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R Z1983 u55 55),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z424 1),Z3998,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,Z2117,(R u63 Z3270 63)⟩,⟨⟨Z631,Z4081,Z631,Z631⟩,(R u126 Z1530 126),(R (R Z2297 u46 46) u61 61),Z3602⟩,⟨(R u82 Z901 82),(R Z1794 u97 97),(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3941,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1205 u23 23),Z2019,Z2932⟩,⟨⟨Z497,(R Z4020 u23 23),Z497,Z497⟩,Z1394,Z2179,Z3337⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,(R u127 (R u95 Z1597 95) 127),(R u126 (R u110 Z2367 110) 126),Z3652⟩,⟨Z964,(R u98 Z1838 98),Z2682,Z3835⟩⟩,⟨⟨⟨Z328,Z3961,Z328,Z328⟩,Z1236,Z2045,(R u126 Z2992 126)⟩,⟨⟨Z536,Z4040,Z536,Z536⟩,Z1433,Z2224,Z3462⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z4135,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2401 63),Z3718⟩,⟨(R u82 Z1010 82),Z1881,(R (R Z2724 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u98 Z1937 98),(R u126 Z2787 126)⟩,⟨⟨Z363,Z3984,Z363,Z363⟩,(R u18 Z1299 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u80 Z608 80),Z4065,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u95 Z1487 95),Z2261,Z3572⟩,⟨(R u80 Z828 80),Z1769,(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3926,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,Z1991,Z2897⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u31 31),(R u34 Z2132 34),(R u63 Z3274 63)⟩,⟨⟨Z637,Z4093,Z637,Z637⟩,(R u126 Z1539 126),(R u110 Z2307 110),Z3616⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),Z2647,Z3810⟩⟩,⟨⟨⟨Z244,Z3946,Z244,Z244⟩,Z1217,Z2026,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z515,(R Z4025 u23 23),Z515,Z515⟩,Z1401,(R Z2195 u59 59),Z3385⟩,⟨⟨(R Z692 u16 16),Z4119,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1606,(R u126 (R u110 Z2371 110) 126),Z3680⟩,⟨(R u18 Z971 18),Z1850,Z2692,Z3841⟩⟩,⟨⟨⟨Z332,Z3965,Z332,Z332⟩,Z1248,Z2053,(R u126 Z2998 126)⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,Z1440,Z2233,Z3467⟩,⟨⟨(R u80 Z804 80),Z4139,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u34 Z1714 34),(R (R Z2458 u16 16) u46 46),Z3724⟩,⟨Z1032,Z1888,Z2745,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R Z1899 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z340,Z3971,Z340,Z340⟩,Z1265,Z2063,Z3085⟩,⟨⟨Z558,Z4051,Z558,Z558⟩,Z1455,Z2242,Z3495⟩,⟨⟨(R u80 Z813 80),Z4149,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u98 Z1739 98),(R u110 (R u80 Z2476 80) 110),Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R u98 Z1950 98),Z2859⟩,⟨⟨Z406,Z3989,Z406,Z406⟩,(R u82 Z1316 82),Z2100,(R u126 Z3221 126)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1502,Z2268,Z3579⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R (R Z2616 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3932,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),(R (R Z2009 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4011,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1368 95),(R u110 (R u98 Z2154 98) 110),Z3323⟩,⟨⟨Z653,Z4104,Z653,Z653⟩,(R u127 (R u95 Z1583 95) 127),(R u126 (R u110 Z2358 110) 126),Z3633⟩,⟨Z937,Z1824,Z2670,Z3826⟩⟩,⟨⟨⟨Z300,Z3952,Z300,Z300⟩,Z1227,Z2037,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z522,(R Z4031 u23 23),Z522,Z522⟩,Z1411,(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,(R (R Z1631 u16 16) u31 31),(R u63 Z2388 63),Z3688⟩,⟨(R u18 Z983 18),Z1866,(R Z2699 u114 114),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3900 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u34 Z1906 34),Z2763⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,Z1277,Z2070,(R Z3092 u59 59)⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,(R (R Z1470 u31 31) u61 61),Z2253,Z3505⟩,⟨⟨(R u80 Z819 80),Z4156,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1752,Z2513,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3919,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z1971,Z2875⟩,⟨⟨(R u1 Z420 1),Z3995,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2109,(R u63 Z3235 63)⟩,⟨⟨Z627,Z4076,Z627,Z627⟩,Z1514,Z2275,Z3595⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z2624,Z3797⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3937,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,Z2014,Z2912⟩,⟨⟨Z471,(R Z4017 u23 23),Z471,Z471⟩,(R u95 Z1378 95),Z2170,Z3328⟩,⟨⟨Z663,Z4109,Z663,Z663⟩,(R u127 (R u95 Z1592 95) 127),(R u126 (R u110 Z2363 110) 126),Z3641⟩,⟨Z952,(R u98 Z1829 98),Z2679,Z3831⟩⟩,⟨⟨⟨Z315,Z3957,Z315,Z315⟩,Z1233,Z2042,Z2969⟩,⟨⟨Z530,Z4036,Z530,Z530⟩,Z1424,(R (R Z2221 u111 111) u123 123),Z3456⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4130,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u95 (R u80 Z1640 80) 95),(R u63 Z2396 63),Z3703⟩,⟨(R u82 Z1000 82),Z1875,Z2710,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3904,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u34 Z1918 34),(R u126 Z2781 126)⟩,⟨⟨Z348,(R Z3981 u23 23),Z348,Z348⟩,(R u18 Z1290 18),Z2083,Z3111⟩,⟨⟨(R Z588 u16 16),Z4061,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u95 Z1475 95),Z2257,Z3546⟩,⟨⟨(R u80 Z824 80),Z4162,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1765,(R (R Z2539 u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,(R u95 Z1157 95),(R Z1984 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z426 1),Z3999,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,(R u126 Z1533 126),(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),(R Z2644 u123 123),Z3805⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3943 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,Z2020,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),(R Z4022 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1395,Z2185,Z3339⟩,⟨⟨Z667,Z4114,Z667,Z667⟩,(R u127 (R u95 Z1598 95) 127),(R u110 Z2368 110),Z3661⟩,⟨Z967,(R u98 Z1839 98),Z2683,Z3837⟩⟩,⟨⟨⟨Z329,Z3962,Z329,Z329⟩,Z1239,Z2046,Z2994⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,Z1436,Z2228,Z3463⟩,⟨⟨(R u95 (R u80 Z758 80) 95),Z4136,(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2402 63),Z3719⟩,⟨(R u82 Z1011 82),Z1882,(R (R Z2726 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u110 (R u98 Z1942 98) 110),(R u126 Z2788 126)⟩,⟨⟨(R u80 Z384 80),Z3985,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u18 Z1302 18),Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z615,Z4067,Z615,Z615⟩,Z1490,Z2262,Z3574⟩,⟨(R u80 Z829 80),Z1770,(R u34 (R u18 Z2561 18) 34),Z3773⟩⟩,⟨⟨⟨Z194,Z3928,Z194,Z194⟩,(R u95 Z1163 95),Z1997,Z2898⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2145 98),Z3317⟩,⟨⟨Z638,Z4095,Z638,Z638⟩,(R u126 Z1541 126),(R u110 Z2311 110),Z3618⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2652,Z3813⟩⟩,⟨⟨⟨Z249,Z3947,Z249,Z249⟩,Z1218,Z2028,Z2946⟩,⟨⟨Z516,(R Z4026 u23 23),Z516,Z516⟩,Z1403,(R Z2196 u59 59),Z3390⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4120,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1617,(R u126 (R u110 Z2374 110) 126),Z3682⟩,⟨(R u18 Z972 18),Z1852,Z2693,Z3842⟩⟩,⟨⟨⟨Z333,Z3966,Z333,Z333⟩,Z1251,Z2054,(R u126 Z3003 126)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1441,Z2235,Z3488⟩,⟨⟨(R u80 Z807 80),Z4141,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u34 Z1719 34),(R (R Z2459 u16 16) u46 46),Z3726⟩,⟨Z1043,Z1892,(R (R Z2747 u119 119) u125 125),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R Z1900 u97 97),Z2753⟩,⟨⟨Z341,Z3972,Z341,Z341⟩,Z1268,Z2064,Z3087⟩,⟨⟨Z559,Z4053,Z559,Z559⟩,Z1464,Z2247,Z3496⟩,⟨⟨(R u80 Z814 80),Z4153,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z1958,Z2870⟩,⟨⟨(R u1 Z411 1),Z3991,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1319 82),Z2102,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z624,Z4073,Z624,Z624⟩,Z1503,Z2269,Z3582⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R (R Z2619 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3934,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R (R Z2010 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,Z1370,(R u98 Z2157 98),Z3324⟩,⟨⟨Z657,Z4105,Z657,Z657⟩,(R u127 (R u95 Z1586 95) 127),(R u110 Z2359 110),Z3635⟩,⟨(R Z938 u23 23),(R u98 Z1826 98),Z2671,Z3828⟩⟩,⟨⟨⟨Z302,Z3953,Z302,Z302⟩,Z1228,Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z524,(R Z4032 u23 23),Z524,Z524⟩,Z1412,(R Z2218 u111 111),Z3447⟩,⟨⟨(R Z746 u16 16),Z4127,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u95 Z1634 95),(R u63 Z2390 63),Z3690⟩,⟨(R u18 Z985 18),Z1867,Z2700,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1071,(R u34 Z1911 34),Z2769⟩,⟨⟨Z345,Z3977,Z345,Z345⟩,Z1280,Z2076,(R Z3093 u59 59)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R (R Z1471 u31 31) u61 61),Z2254,Z3517⟩,⟨⟨(R u80 Z821 80),Z4158,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1754,Z2525,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3920,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R Z1979 u55 55),Z2876⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R Z2112 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z628,Z4077,Z628,Z628⟩,(R Z1525 u62 62),Z2276,Z3596⟩,⟨(R u18 Z890 18),Z1791,Z2630,Z3799⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3938,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,Z2016,Z2921⟩,⟨⟨Z472,(R Z4018 u23 23),Z472,Z472⟩,(R u95 Z1379 95),Z2172,Z3333⟩,⟨⟨Z664,Z4110,Z664,Z664⟩,(R u127 (R u95 Z1594 95) 127),(R u110 Z2364 110),Z3642⟩,⟨Z961,(R u98 Z1836 98),Z2680,Z3832⟩⟩,⟨⟨⟨Z318,Z3958,Z318,Z318⟩,Z1234,Z2043,(R Z2990 u62 62)⟩,⟨⟨Z531,Z4038,Z531,Z531⟩,Z1429,(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨⟨(R Z750 u31 31),Z4131,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u80 Z1644 80),(R u63 Z2398 63),Z3706⟩,⟨(R u82 Z1007 82),Z1877,(R (R Z2721 u55 55) u61 61),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u98 Z1932 98),Z2782⟩,⟨⟨Z349,(R Z3982 u23 23),Z349,Z349⟩,(R u18 Z1293 18),Z2086,Z3112⟩,⟨⟨(R Z590 u16 16),Z4062,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1478,Z2258,Z3553⟩,⟨⟨(R u80 Z826 80),Z4163,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1766,(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,Z1158,Z1985,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1349,(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨⟨Z633,Z4085,Z633,Z633⟩,(R u126 Z1535 126),(R (R Z2300 u46 46) u61 61),Z3614⟩,⟨(R u82 Z903 82),(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,Z2021,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z512,(R Z4023 u23 23),Z512,Z512⟩,Z1399,(R Z2191 u59 59),Z3341⟩,⟨⟨Z668,Z4115,Z668,Z668⟩,(R u127 (R u95 Z1599 95) 127),(R u126 (R u110 Z2369 110) 126),Z3663⟩,⟨Z969,(R u98 Z1840 98),Z2690,Z3839⟩⟩,⟨⟨⟨Z330,(R Z3963 u23 23),Z330,Z330⟩,Z1242,Z2047,Z2995⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1438,Z2229,Z3464⟩,⟨⟨(R u95 Z764 95),Z4137,(R u95 Z764 95),(R u95 Z764 95)⟩,(R u34 (R u1 Z1668 1) 34),Z2435,Z3721⟩,⟨(R u82 Z1012 82),Z1886,Z2732,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),(R u98 Z1943 98),(R u126 Z2793 126)⟩,⟨⟨(R u80 Z387 80),Z3986,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1303 18),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,(R Z1498 u125 125),Z2265,Z3575⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2594,Z3784⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3929,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1166 95),(R (R Z2005 u111 111) u119 119),Z2901⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1364 u31 31) u59 59),(R u110 (R u98 Z2148 98) 110),Z3318⟩,⟨⟨Z639,Z4097,Z639,Z639⟩,(R u126 Z1545 126),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1810 34),Z2653,Z3816⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,Z1223,Z2029,Z2947⟩,⟨⟨Z517,(R Z4028 u23 23),Z517,Z517⟩,Z1404,Z2200,Z3417⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4121,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R (R Z1627 u16 16) u31 31),(R u126 (R u110 Z2375 110) 126),Z3683⟩,⟨(R u18 Z974 18),Z1854,(R Z2695 u114 114),Z3845⟩⟩,⟨⟨⟨Z334,Z3967,Z334,Z334⟩,Z1254,Z2056,(R u126 Z3004 126)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,Z1447,Z2236,Z3489⟩,⟨⟨(R u80 Z808 80),Z4143,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2460 u16 16),Z3730⟩,⟨(R Z1044 u23 23),Z1893,(R (R Z2748 u119 119) u125 125),Z3884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
