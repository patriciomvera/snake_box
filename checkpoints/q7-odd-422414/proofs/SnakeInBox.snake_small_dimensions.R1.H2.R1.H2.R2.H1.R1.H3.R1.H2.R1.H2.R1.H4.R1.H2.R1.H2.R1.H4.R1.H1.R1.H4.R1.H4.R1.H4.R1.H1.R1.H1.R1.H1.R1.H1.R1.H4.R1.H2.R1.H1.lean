import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95667712540696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 102158438002440724053245970) (lf 1666395641519816786)) (node (node (lf 96216999387271) (lf 1335397) (lf 96216999387271) (lf 96216999387271)) (lf 8929043885775664726162) (lf 123709622509769) (lf 139104664527069)) (node (node (lf 31337759301641) (lf 16643981379) (lf 31337759301641) (lf 31337759301641)) (lf 68723570810909) (lf 6510338135) (lf 3473723)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 9150666052578913616040) (lf 3539307))) (node (node (node (lf 4764852231) (lf 10469269532) (lf 4764852231) (lf 4764852231)) (lf 1360113478899417126) (lf 7852466261) (lf 66528306159669)) (node (node (lf 11879456911) (lf 123156980039726) (lf 11879456911) (lf 11879456911)) (lf 31339772796951) (lf 9150593986187708924056) (lf 3260675)) (node (node (lf 102815008776339) (lf 15369715802) (lf 102815008776339) (lf 102815008776339)) (lf 1679555) (lf 1859683) (lf 3359055)) (node (lf 56628540137479) (lf 14832771277) (lf 129758144315562) (lf 3506547))) (node (node (node (lf 900812294115631238) (lf 136349911810076) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 52232641470535) (lf 2040023)) (node (node (lf 14161207443) (lf 15369420854) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 1810525) (lf 3277079)) (node (node (lf 990878240020267148) (lf 15705350250) (lf 990878240020267148) (lf 990878240020267148)) (lf 118210990497927) (lf 2007269) (lf 3277145)) (node (lf 7046897705) (lf 7583965261) (lf 132507057873101) (lf 3441021))) (node (node (node (lf 13624500363) (lf 16107421808) (lf 13624500363) (lf 13624500363)) (lf 16174686353) (lf 53332287348809) (lf 13872528070710125199416)) (node (node (lf 10256777027746147745798) (lf 136351925076026) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33539064487979) (lf 123709890977949) (lf 3440943)) (node (node (lf 1286289) (lf 136355146301546) (lf 1286289) (lf 1286289)) (lf 15638012103) (lf 62129454243881) (lf 3309923)) (node (lf 58827026554891) (lf 123709085524113) (lf 13577312604388730732592) (lf 102264245534736)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 133605361377491) (lf 16443662563)) (node (node (lf 711647915559436422) (lf 16107044899) (lf 711647915559436422) (lf 711647915559436422)) (lf 3825639475) (lf 119311441666201) (lf 16980476124)) (node (node (lf 10330573028832560988180) (lf 119861129461846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515697) (lf 778327) (lf 3350935)) (node (lf 1417385) (lf 1053962173196812426) (lf 59930564976683) (lf 3342701))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 97318524510375) (lf 14832804051) (lf 112434676543674628493180980)) (node (node (lf 1204243) (lf 128654538260526) (lf 1204243) (lf 1204243)) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3416479)) (node (node (lf 120409073901723) (lf 133055537627226) (lf 120409073901723) (lf 120409073901723)) (lf 1876169) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 127005338443943) (lf 5436432455) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 2885804043) (lf 11678236718) (lf 2885804043) (lf 2885804043)) (lf 11879702697) (lf 12617996333166656798742) (lf 1990839)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11511308765289616048152) (lf 53332555816989) (lf 3178789)) (node (node (lf 87421510402190) (lf 16242221170) (lf 87421510402190) (lf 87421510402190)) (lf 1035937878814244998) (lf 56631493189671) (lf 3473755)) (node (lf 15637749927) (lf 6510223377) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 918828891648401546) (lf 11677319203) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610018867) (lf 66526426882073) (lf 16712114361)) (node (node (lf 118208171548823) (lf 14631329882) (lf 118208171548823) (lf 118208171548823)) (lf 1414163272302936090) (lf 121510733389981) (lf 3522869)) (node (node (lf 1843353) (lf 138554572243056) (lf 1843353) (lf 1843353)) (lf 15638143177) (lf 66528037642281) (lf 3424615)) (node (lf 129204361732267) (lf 1080978823225868432) (lf 132507057856689) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 8043744303020015894674) (lf 134706483585203)) (node (node (lf 783713206178758790) (lf 16644333688) (lf 783713206178758790) (lf 783713206178758790)) (lf 93091568025198314593337364) (lf 136903762026649) (lf 8658067577)) (node (node (lf 50029725442067) (lf 126458199326806) (lf 50029725442067) (lf 50029725442067)) (lf 680003) (lf 12986944728738600517712) (lf 3227973)) (node (lf 1876141) (lf 7315497035) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 16443482325) (lf 139104664576181)) (node (node (lf 5570256915) (lf 138550143057966) (lf 5570256915) (lf 5570256915)) (lf 12416639143) (lf 121510733439131) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 15369764960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1026937276964864194) (lf 8929278099347788546210) (lf 3424597)) (node (lf 8486322024707362447522) (lf 5033746447) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 5033517067) (lf 1597598) (lf 5033517067) (lf 5033517067)) (lf 16174686383) (lf 14564384919) (lf 1117025763931635894)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 68725987057741) (lf 3326245)) (node (node (lf 15100797085) (lf 16913309820) (lf 15100797085) (lf 15100797085)) (lf 7047028807) (lf 1612345298024710182) (lf 3375457)) (node (lf 12416524425) (lf 62127843418129) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 1140973579) (lf 12483584058) (lf 1140973579) (lf 1140973579)) (lf 63225610002451) (lf 53332287234073) (lf 2072701)) (node (node (lf 118208171532435) (lf 1876163) (lf 118208171532435) (lf 118208171532435)) (lf 12550815898) (lf 139103322218701) (lf 3473719)) (node (lf 319523) (lf 1663051) (lf 132506789404873) (lf 3211625)) (node (lf 129205167055019) (lf 63227757764691) (lf 132506990739632) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 133051108442136) (lf 1006706695) (lf 1006706695)) (lf 15906218125) (lf 5973385299) (lf 1099011914909499570)) (node (node (lf 10035389090457605750796) (lf 11677491246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12416622741) (lf 9150593986187843240136) (lf 8658034785)) (node (node (lf 50031738707979) (lf 136353804124246) (lf 50031738707979) (lf 50031738707979)) (lf 1728707) (lf 12987084341976316444752) (lf 3211591)) (node (lf 30239724216359) (lf 14027432139) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 1761367) (lf 9298276040563618513076)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 120960977617050) (lf 3457297)) (node (node (lf 10478164980977407000588) (lf 133055940280416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 5839052807) (lf 958565) (lf 3473751)) (node (lf 2751782921) (lf 1504253957957533710) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 11476787339) (lf 1294437) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 972895731106496662) (lf 66528305946681)) (node (node (lf 47830433718279) (lf 126456320278586) (lf 47830433718279) (lf 47830433718279)) (lf 16711622825) (lf 68725718491165) (lf 3260715)) (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (lf 7047028745) (lf 1044962122311188646) (lf 3490145)) (node (lf 58827026571307) (lf 132506252353741) (lf 62129722695729) (lf 10604380176))) (node (node (node (lf 3154239495) (lf 14362632278) (lf 3154239495) (lf 3154239495)) (lf 133603213631667) (lf 103972048137830297449857048) (lf 14020102025498824900700)) (node (node (lf 7896026202252887867526) (lf 15705071722) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570860085) (lf 139103053652125) (lf 3326265)) (node (lf 1368227) (lf 6107521035) (lf 132506789159081) (lf 3391851)) (node (lf 8633913991695816810658) (lf 50033618214931) (lf 1990771) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 102158438020455122562727954) (lf 1666395641519816754)) (node (node (lf 96217938927759) (lf 1876131) (lf 96217938927759) (lf 96217938927759)) (lf 8929061900174174208146) (lf 136904298930391) (lf 139104597410012)) (node (node (lf 48929945346057) (lf 16644595832) (lf 48929945346057) (lf 48929945346057)) (lf 68723570745373) (lf 794719) (lf 3522875)) (node (lf 1384611) (lf 981896882577490058) (lf 1925227) (lf 3178861))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 1360113478899417102) (lf 7852499029) (lf 68727329415221)) (node (node (lf 14026940559) (lf 11677769774) (lf 14026940559) (lf 14026940559)) (lf 31339772698647) (lf 1794139) (lf 3293443)) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (lf 1745091) (lf 63229100089443) (lf 3408207)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1062978719843958954) (lf 3539315))) (node (node (node (lf 900812294652559497) (lf 138548935098396) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695639569) (lf 47834326425623) (lf 2039991)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 66524279119897) (lf 53332555817045) (lf 3293463)) (node (node (lf 10671579287) (lf 16107044965) (lf 10671579287) (lf 10671579287)) (lf 127007083520135) (lf 1892455) (lf 3359067)) (node (lf 7046766601) (lf 6510223433) (lf 132507057873069) (lf 3506557))) (node (node (node (lf 15944059559947) (lf 16241639538) (lf 15944059559947) (lf 15944059559947)) (lf 8855234388183685070992) (lf 66526963769431) (lf 13872528070710125068344)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 33539064487963) (lf 139103053766869) (lf 3457327)) (node (node (lf 1843357) (lf 138554169589866) (lf 1843357) (lf 1843357)) (lf 13490512009) (lf 66527500755017) (lf 3342691)) (node (lf 58827831861259) (lf 132505178546321) (lf 13577380161132188794928) (lf 13087408144)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 120410953375891) (lf 16443662547)) (node (node (lf 783705509597364358) (lf 16107462768) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094074931) (lf 136903762043033) (lf 139104597410012)) (node (node (lf 7969822186296669536392) (lf 123159664394326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1507504) (lf 1843297) (lf 3547567)) (node (lf 1482921) (lf 1679437) (lf 58830516477995) (lf 3285391))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 16443416787) (lf 112434676557187076642734132)) (node (node (lf 1812127763) (lf 131953073193006) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3449251)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (lf 1745101) (lf 133606435250403) (lf 3162451)) (node (lf 127005875364007) (lf 5436432399) (lf 62129722712141) (lf 3375481))) (node (node (node (lf 5033287691) (lf 12215107638) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 12617996332616565440534) (lf 1892567)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 12416639157) (lf 68725718605853) (lf 3195173)) (node (node (lf 10671595673) (lf 16643981413) (lf 10671595673) (lf 10671595673)) (lf 1646665) (lf 1612345848116297798) (lf 3490139)) (node (lf 12416589993) (lf 7583965201) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225475784723) (lf 66526963769429) (lf 16712016057)) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (lf 1414162721943142426) (lf 139103053766813) (lf 3359031)) (node (node (lf 1843345) (lf 136355683172466) (lf 1843345) (lf 1843345)) (lf 14564270217) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 102815948431499) (lf 1080987069898653840) (lf 132507057660081) (lf 15369109520)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 11611234445) (lf 8929188018558074372242) (lf 16309313715)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 136904298930377) (lf 8658067569)) (node (node (lf 32437539397643) (lf 128657222615126) (lf 32437539397643) (lf 32437539397643)) (lf 811075) (lf 12987084341976450695256) (lf 3260741)) (node (lf 1876149) (lf 6241787981) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 96768768688270) (lf 14832803989) (lf 139104933028053)) (node (node (lf 5570453523) (lf 102266795671606) (lf 5570453523) (lf 5570453523)) (lf 12282388631) (lf 121510733373595) (lf 3383707)) (node (node (lf 33537051025429) (lf 126458870415456) (lf 33537051025429) (lf 33537051025429)) (lf 1630279) (lf 827491) (lf 3359063)) (node (lf 8486285992611741450374) (lf 1504253957957566534) (lf 59930564993069) (lf 3473785))) (node (node (node (lf 10403029131) (lf 14362591318) (lf 10403029131) (lf 10403029131)) (lf 132503030849681) (lf 14430134471) (lf 2039929)) (node (node (lf 30238247673875) (lf 119859250413626) (lf 30238247673875) (lf 30238247673875)) (lf 12416622745) (lf 53332555702301) (lf 3260711)) (node (node (lf 10671562897) (lf 128658296356966) (lf 10671562897) (lf 10671562897)) (lf 5973352521) (lf 15638257891) (lf 3408225)) (node (lf 15637881001) (lf 62128917192777) (lf 9298240007367613317292) (lf 3539327))) (node (node (node (lf 1140973575) (lf 1597475) (lf 1140973575) (lf 1140973575)) (lf 102816619602099) (lf 66526963769369) (lf 70926889558077)) (node (node (lf 100615985488007) (lf 15435874371) (lf 100615985488007) (lf 100615985488007)) (lf 12550750362) (lf 123709890863261) (lf 3506487)) (node (lf 352291) (lf 6107537483) (lf 132506789404841) (lf 3309929)) (node (lf 129204361715851) (lf 63228026200147) (lf 132506990543024) (lf 133050571571216)))) (node (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 1062946280693907596) (lf 6241820755) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 13087653934) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16443187381) (lf 9150593986187843240088) (lf 8657969249)) (node (node (lf 102815008792731) (lf 138552827412566) (lf 102815008792731) (lf 102815008792731)) (lf 1859779) (lf 15101305049) (lf 3424585)) (node (lf 56628540153895) (lf 14832738507) (lf 129207851638955) (lf 3391859))) (node (node (node (lf 9740205152083657170950) (lf 128653330300956) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189365777) (lf 48934106587207) (lf 9150688575524852891828)) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 120960977551514) (lf 3490065)) (node (node (lf 10537361549) (lf 136354475212896) (lf 10537361549) (lf 10537361549)) (lf 6912794631) (lf 1876195) (lf 3490135)) (node (lf 7046766631) (lf 1504253957554880526) (lf 110016824868412175078228012) (lf 3375485))) (node (node (node (lf 13624270987) (lf 1876126) (lf 13624270987) (lf 13624270987)) (lf 11879653521) (lf 1777753) (lf 70926621024345)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 16711622809) (lf 123709890978005) (lf 3309867)) (node (node (lf 15100797073) (lf 138553901154406) (lf 15100797073) (lf 15100797073)) (lf 99135754527527676485877768) (lf 1908841) (lf 3514795)) (node (lf 58827831877675) (lf 123709085556881) (lf 62129454063665) (lf 10939924496))) (node (node (node (lf 87420906365067) (lf 14631067738) (lf 87420906365067) (lf 87420906365067)) (lf 133603213598867) (lf 123709622509781) (lf 14020102025498824900668)) (node (node (lf 7896026205551489900678) (lf 16107044931) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33539064438813) (lf 8265136760400524181660) (lf 3359035)) (node (lf 1400995) (lf 7181262859) (lf 9150666052579048063144) (lf 3441003)) (node (lf 8633859947400709554314) (lf 63227757748243) (lf 64329148555347) (lf 10604445720))))) (node (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 120410953392339) (lf 1666395641519685682)) (node (node (lf 96217938911371) (lf 15436374118) (lf 96217938911371) (lf 96217938911371)) (lf 8929061901273685835922) (lf 123709622509721) (lf 16980541676)) (node (node (lf 48932092846101) (lf 16912449603) (lf 48932092846101) (lf 48932092846101)) (lf 11658617006051033448476) (lf 6376087639) (lf 3277117)) (node (lf 1417379) (lf 1053954476615417994) (lf 59930565173323) (lf 3244397))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (lf 1360113478899384334) (lf 102762974726248130400632852) (lf 68727597867093)) (node (node (lf 11879456905) (lf 15369355310) (lf 11879456905) (lf 11879456905)) (lf 30239992635415) (lf 51133398278219) (lf 3326211)) (node (node (lf 102815008776331) (lf 128657491050586) (lf 102815008776331) (lf 102815008776331)) (lf 1679561) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 100617059377319) (lf 15906611405) (lf 129207784521898) (lf 3277173))) (node (node (node (lf 1138699) (lf 1294371) (lf 1138699) (lf 1138699)) (lf 11879702701) (lf 12617996333166656897094) (lf 1990887)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (lf 66524279021593) (lf 53332555817037) (lf 3490073)) (node (node (lf 10671579279) (lf 16108003440) (lf 10671579279) (lf 10671579279)) (lf 1035945575462789314) (lf 57731273482311) (lf 3391835)) (node (lf 11879653543) (lf 7583965257) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 16644292728) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 53332287348761) (lf 13872528070709319761976)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272303001642) (lf 121510733455517) (lf 3506479)) (node (node (lf 1253521) (lf 133057014022256) (lf 1253521) (lf 1253521)) (lf 14564335817) (lf 66527500754985) (lf 3359079)) (node (lf 90067113590792198824411146) (lf 132506252353681) (lf 13577380161131920359472) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 119856968712216) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 133605092909203) (lf 16443662515)) (node (node (lf 783713206245908618) (lf 16241680498) (lf 783713206245908618) (lf 783713206245908618)) (lf 4094107701) (lf 136904298930389) (lf 1056863)) (node (node (lf 1269787) (lf 14362124374) (lf 1269787) (lf 1269787)) (lf 581699) (lf 53332555800657) (lf 3178821)) (node (lf 1876137) (lf 5436448843) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 14832836821) (lf 139104933028083)) (node (node (lf 3422740499) (lf 133052584837166) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3482023)) (node (node (lf 120409073868939) (lf 138553095848026) (lf 120409073868939) (lf 120409073868939)) (lf 1876173) (lf 8634112179769926238370) (lf 3277139)) (node (lf 127005338427527) (lf 5436399631) (lf 62129722712109) (lf 3408249))) (node (node (node (lf 2885902347) (lf 12483543098) (lf 2885902347) (lf 2885902347)) (lf 132503030849705) (lf 14564384979) (lf 1892535)) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (lf 12416639145) (lf 68725987057749) (lf 3260709)) (node (node (lf 10671595665) (lf 16644874360) (lf 10671595665) (lf 10671595665)) (lf 5436416071) (lf 1612345848116297766) (lf 3539291)) (node (lf 11879653513) (lf 62128917192781) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 53332287332377) (lf 136905641238745)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 102816351084699) (lf 139103322218709) (lf 3408183)) (node (node (lf 1008893188419813520) (lf 138554706460786) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 15638012041) (lf 108807751488355205353373736) (lf 3506535)) (node (lf 129205167038635) (lf 1728595) (lf 132506789224625) (lf 126453501706256)))) (node (node (node (node (lf 873787397950750854) (lf 128653061865496) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 8929206032956583854226) (lf 16309182643)) (node (node (lf 10035244958226898321416) (lf 100067235512366) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12148170901) (lf 123709622395033) (lf 8658067553)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (lf 1630403) (lf 12987084341976450695248) (lf 3293509)) (node (lf 1026919682631073954) (lf 7315529805) (lf 130307900334283) (lf 3506545))) (node (node (node (lf 13356032135) (lf 10469810204) (lf 13356032135) (lf 13356032135)) (lf 96768768655502) (lf 16443416725) (lf 139104933028021)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828762948696850582) (lf 120410684874907) (lf 3326217)) (node (node (lf 51131384569883) (lf 128657893703776) (lf 51131384569883) (lf 51131384569883)) (lf 5839069255) (lf 860261) (lf 3408215)) (node (lf 8486322021408760414342) (lf 1504246260973486094) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 13624254603) (lf 14631026778) (lf 13624254603) (lf 13624254603)) (lf 11879686289) (lf 14430134423) (lf 66528306077785)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 68725987057693) (lf 3162411)) (node (node (lf 1302681) (lf 131956831289446) (lf 1302681) (lf 1302681)) (lf 7047094345) (lf 15638257831) (lf 3440993)) (node (lf 1400875) (lf 62127843385361) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 3154255887) (lf 1597603) (lf 3154255887) (lf 3154255887)) (lf 102816485367955) (lf 103972048137830297584173128) (lf 68727329366109)) (node (node (lf 118208171532423) (lf 15436636262) (lf 118208171532423) (lf 118208171532423)) (lf 102816283967642) (lf 139103322218653) (lf 3522871)) (node (lf 417827) (lf 7181279307) (lf 136905372803273) (lf 3342697)) (node (lf 129205167022219) (lf 63227623530515) (lf 132506722107568) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 138548666662936) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 7852433491) (lf 68727597867123)) (node (node (lf 10035389090457605734408) (lf 117659421818926) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1098979476296319124) (lf 9150562459341049888920) (lf 3162371)) (node (node (lf 120407194837147) (lf 123159932829786) (lf 120407194837147) (lf 120407194837147)) (lf 11953940565911115726914) (lf 15101305041) (lf 3162443)) (node (lf 30239724199943) (lf 15906480331) (lf 129758144512202) (lf 3424627))) (node (node (node (lf 110510650499207) (lf 131951865233436) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688749) (lf 48934106587159) (lf 2040051)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 990912328639266970) (lf 3522833)) (node (node (lf 14832345243) (lf 138553498501216) (lf 14832345243) (lf 14832345243)) (lf 56630687883271) (lf 1908965) (lf 3539287)) (node (lf 3825606697) (lf 1712209) (lf 110016824881924623227781164) (lf 3391869))) (node (node (node (lf 11476885643) (lf 15436333158) (lf 11476885643) (lf 11476885643)) (lf 16174686377) (lf 53332287348821) (lf 66527500640313)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 9150418326558640242840) (lf 123709890977997) (lf 3359023)) (node (node (lf 1843359) (lf 131957099724906) (lf 1843359) (lf 1843359)) (lf 14027399367) (lf 66528037642343) (lf 3539297)) (node (lf 32438747488267) (lf 132505178579089) (lf 13577380161132188991568) (lf 95667175669776))) (node (node (node (lf 96216999387275) (lf 15033172003) (lf 96216999387275) (lf 96216999387275)) (lf 6863008549520194945170) (lf 136903762043093) (lf 14020102025498824769596)) (node (node (lf 7896026205551422750854) (lf 16107724912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3391803)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 8855486620552901755048) (lf 3457387)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 64329148424243) (lf 10200834072))))) (node (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 133605361361107) (lf 1666395090623021106)) (node (node (lf 96217938911367) (lf 15704809578) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 136903762043081) (lf 16980541660)) (node (node (lf 48932092846089) (lf 16913031292) (lf 48932092846089) (lf 48932092846089)) (lf 11658900734476825231388) (lf 778331) (lf 3326269)) (node (lf 1482915) (lf 8634058123378647646346) (lf 59930565173291) (lf 3309933))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 1360112928808026126) (lf 14564368595) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 126455514972206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3350935)) (node (node (lf 120407194820747) (lf 131956025983066) (lf 120407194820747) (lf 120407194820747)) (lf 1745097) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 96218610196615) (lf 15906480269) (lf 1941613) (lf 3309941))) (node (node (node (lf 1812062219) (lf 1335454) (lf 1812062219) (lf 1812062219)) (lf 132503030849709) (lf 12617996333166656897046) (lf 1990871)) (node (node (lf 14161436819) (lf 131953610063926) (lf 14161436819) (lf 14161436819)) (lf 11511025036863824265240) (lf 68725987057755) (lf 3522845)) (node (node (lf 10671546511) (lf 16241279077) (lf 10671546511) (lf 10671546511)) (lf 963880284776317062) (lf 57731273482279) (lf 3440987)) (node (lf 12416524455) (lf 7584096337) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 918820095555379338) (lf 16912728188) (lf 918820095555379338) (lf 918820095555379338)) (lf 32439284441139) (lf 66526426882121) (lf 16712114393)) (node (node (lf 87421443301511) (lf 14362894422) (lf 87421443301511) (lf 87421443301511)) (lf 1414163272303001626) (lf 139103053766861) (lf 3522863)) (node (node (lf 15100747921) (lf 136355548954736) (lf 15100747921) (lf 15100747921)) (lf 15638077641) (lf 66528037642313) (lf 3408231)) (node (lf 102816082665643) (lf 1008921229187940496) (lf 132507057856721) (lf 119856431841296)))) (node (node (node (node (lf 1597579) (lf 123155503644696) (lf 1597579) (lf 1597579)) (lf 7315234829) (lf 133605361344659) (lf 134706483716275)) (node (node (lf 783713206245908614) (lf 16643981347) (lf 783713206245908614) (lf 783713206245908614)) (lf 7852236853) (lf 123709622493337) (lf 25636634718)) (node (node (lf 32437539397651) (lf 15369683030) (lf 32437539397651) (lf 32437539397651)) (lf 614467) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 1482925) (lf 6241755211) (lf 1630362445917470762) (lf 3441009))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 16443449557) (lf 139104664576213)) (node (node (lf 5570224147) (lf 136351119769646) (lf 5570224147) (lf 5570224147)) (lf 12416639155) (lf 121510733439179) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 15033213024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1876181) (lf 8929260084949279064226) (lf 3293523)) (node (lf 6715398561535624495238) (lf 6375956551) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 5033385995) (lf 1294403) (lf 5033385995) (lf 5033385995)) (lf 11879702673) (lf 14564384967) (lf 1761463)) (node (node (lf 954848893111279762) (lf 13087752250) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639129) (lf 53332555767837) (lf 3309861)) (node (node (lf 1302685) (lf 16912449637) (lf 1302685) (lf 1302685)) (lf 5973286983) (lf 1612345848116068390) (lf 3318163)) (node (lf 15637815465) (lf 53331750395921) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 25839664226315) (lf 12215148598) (lf 25839664226315) (lf 25839664226315)) (lf 63225878470707) (lf 66526963769417) (lf 1121530463204868280)) (node (node (lf 100615985488019) (lf 1597541) (lf 100615985488019) (lf 100615985488019)) (lf 12550815914) (lf 123709890928797) (lf 3424567)) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 8560262142083443769480) (lf 136905372803303) (lf 3539303)) (node (lf 102816082649227) (lf 50033618231379) (lf 132506990739664) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 1744981) (lf 133605898215603)) (node (node (lf 10035389073414974177288) (lf 102266258800686) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16443154611) (lf 136903761928345) (lf 8658034801)) (node (node (lf 50031738707987) (lf 133055269191766) (lf 50031738707987) (lf 50031738707987)) (lf 1663171) (lf 12987084341976450662480) (lf 3342661)) (node (lf 1368103) (lf 7315628109) (lf 130307900334251) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 15369207836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218677297294) (lf 9003002018649834406036) (lf 139104664330421)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 120960977617098) (lf 3375377)) (node (node (lf 51131384569869) (lf 131956428636256) (lf 51131384569869) (lf 51131384569869)) (lf 6912925767) (lf 893029) (lf 3424599)) (node (lf 3825541159) (lf 1504253957957566478) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 10403045515) (lf 15033679968) (lf 10403045515) (lf 10403045515)) (lf 16174686381) (lf 14430036119) (lf 66528306077753)) (node (node (lf 30238247673863) (lf 15369453626) (lf 30238247673863) (lf 30238247673863)) (lf 12416524441) (lf 68725718556701) (lf 3244331)) (node (node (lf 15100797081) (lf 133056342933606) (lf 15100797081) (lf 15100797081)) (lf 7047159881) (lf 15504007335) (lf 3473761)) (node (lf 32438747504683) (lf 62128917192721) (lf 62129722695761) (lf 85771570872336))) (node (node (node (lf 3154239499) (lf 14362001443) (lf 3154239499) (lf 3154239499)) (lf 133603213615283) (lf 103971162662587912732344344) (lf 68727329366077)) (node (node (lf 7896026205551489900690) (lf 15704342595) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 33539064504349) (lf 139103053717661) (lf 3277113)) (node (lf 811043) (lf 7181393995) (lf 136905372803241) (lf 3359083)) (node (lf 6862972516324592599178) (lf 63228026216531) (lf 1085497268139327664) (lf 138548129792016)))) (node (node (node (node (lf 2617368583) (lf 10604478492) (lf 2617368583) (lf 2617368583)) (lf 26941189316623) (lf 6241853525) (lf 66528306159701)) (node (node (lf 9731956877) (lf 119858445107246) (lf 9731956877) (lf 9731956877)) (lf 1499191) (lf 9150593986187843141784) (lf 3187075)) (node (node (lf 120409073885339) (lf 14630559834) (lf 120409073885339) (lf 120409073885339)) (lf 1646787) (lf 123709823844560) (lf 3244363)) (node (lf 56628540203047) (lf 13758980237) (lf 129758144512170) (lf 3473779))) (node (node (node (lf 756688309946753158) (lf 133051376877596) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189333009) (lf 48934106488855) (lf 2040039)) (node (node (lf 12013723795) (lf 12214640694) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 120410617757850) (lf 3522835)) (node (node (lf 14832345229) (lf 15436914790) (lf 14832345229) (lf 14832345229)) (lf 98531217821732469624815622) (lf 1941733) (lf 3178841)) (node (lf 7046832169) (lf 6510223437) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 13624369291) (lf 15704768618) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 66526426882133) (lf 13872528070710125199448)) (node (node (lf 47832446984199) (lf 133053390143546) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 139103322218715) (lf 3408175)) (node (node (lf 1286297) (lf 133056611369066) (lf 1286297) (lf 1286297)) (lf 14564270279) (lf 62129454243913) (lf 3162467)) (node (lf 58827831894059) (lf 132506252353737) (lf 13577380161132188991536) (lf 100065222246416))) (node (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 8929061901273753084066) (lf 119311441764505) (lf 14020102025498287898684)) (node (node (lf 1253401) (lf 16241942642) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 6510338139) (lf 3440955)) (node (lf 1859747) (lf 129207314784459) (lf 9150634525732254580904) (lf 3506539)) (node (lf 8633913991695749628042) (lf 102157552558725185994768402) (lf 63228563054643) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c63f482411141 0x25ce1e385030765 0x25d618683130a95 0x1d924bbc3650661) (w 0x1ec437049798f92 0x24ea4bec76912f7 0x204a4bfc9330aba 0x11cc40b498188e6)) (q (w 0x24ca4c1c967126e 0x1eba4c0c9591302 0x1ec43c749858f62 0xcc24c4c7af130f) (w 0x1f2436e44898912 0x262e3d887548dbb 0x263e28b898d8f5e 0x157432f49918cc6))) (q (q (w 0x1acc3e3868e9327 0x265e3e487aa932b 0x1d444ccc7c90f8d 0x267628b899b8d1e) (w 0x267e4aa83d70fd9 0x268643083d70fb1 0x15444d1c6ad0ed5 0x26664cc87aa934b)) (q (w 0x1eac33049a78d1e 0x26ae4cb86ea9353 0x1e324d6c1f105dd 0x26c63e389af8f92) (w 0x16ec38887a90f09 0x1d6c35d45bb863a 0x26d60f882369367 0x1e324dbc19f0441)))) (q (q (q (w 0x132441e49b98dba 0x1f4434749bb924e 0x1a3c35887d2937b 0x21240f8884c937f) (w 0xc5c18d859c9383 0x27161eb85169387 0x271e27f85011211 0x271c48585051239)) (q (w 0x27260ef8222938f 0x17924e5c849109a 0x9ec00a465d8cba 0xbe433d49cd82fa) (w 0x1d92313c6910c4e 0xd741a44765935e 0x8cc02d85a0939f 0x274e10a868493a3))) (q (q (w 0x16724eac5bf0bdd 0xb4c0ca49d78b7e 0x239c43c801493b3 0x27763ad875893b7) (w 0x1ca24efc7930e4d 0x278e37289e18eb6 0x1d0a4f2c6ab0ddd 0x279e3a887438f92)) (q (w 0x524f4c7bf0df9 0x5243dc8e910f6 0x52483c893120e 0x524f5c87f11da) (w 0x1c5a4f6c8cf10e2 0x27be368831d0d4e 0x1bd24f8c7cd0d1d 0x13b419849bf937e))))) (q (q (q (q (w 0xb5c4ec49f389e2 0x11fe23f848893b3 0x242a244c6ad0dc5 0x214a4fac5030a12) (w 0x220c00a49f78a12 0x48c09380149107 0xc5c18c84b693f3 0x27f63e486ea93f7)) (q (w 0x1a0a4ffc6af0de5 0x1cda500c53f0a82 0x1f243994a038f62 0x1124503c7ab140b) (w 0x1ac43cb4a098cc6 0x2f407e4a0b8bca 0x22dc4378014941b 0x283e3c987ce90df))) (q (q (w 0x894371c68f0dc6 0x284e35886e69423 0x280c3924a15844a 0xee450cc449142f) (w 0x287627383309437 0x22f445c84631191 0x28865028750943f 0x1efc3de4a238892)) (q (w 0x22c41228194944b 0x22c2513c9511126 0x652513ca270492 0xc7243cc90f10f2) (w 0x5f41774a298e1a 0x15043424a2b82f6 0x28ac4ec8a2d8a7e 0x2544449819493b3)))) (q (q (q (w 0xb4c16b89d91127 0x60435386d09457 0x1b4609481488d4f 0x28be45081ef13d5) (w 0x4a4092812110f5 0x28ce0f882309463 0x49451ac0850291 0x28e60f885a0946f)) (q (w 0x1c8251dc2510615 0x28fe3a88a3d8f92 0x1cd4520c7bf0e89 0x219a522c4a91487) (w 0x1a4449d4a478d22 0x1a644324a498d2a 0x1a6c49d4a4b90ae 0x1a644644a4d8d2e))) (q (q (w 0x25ec3774a4f917a 0x29463d8872492f7 0x153a50dca1b10a5 0x226c00a4a538aba) (w 0x148c42f4a5590d6 0x24d252cc86314af 0x1a644ac4a5b8a46 0x7bc1194a5d9266)) (q (w 0x273e4e785f494bf 0x15fa0d9c1790365 0x29862f985f106ce 0x259a3e8c75b0fa1) (w 0x293652689370d32 0x17d2531c27305dd 0x1e42532c36506d2 0x118c4574a678d5a)))))) (q (q (q (q (q (w 0x132c48e4a69913a 0x1772535c833127a 0x1f243bb4a6d92fe 0xb72538c7ab14df) (w 0x2352539c189031e 0x29d6132826f05e2 0x29de19983ed08b1 0x174253cc7b10f39)) (q (w 0x17c411883a3042a 0x67c49b88a10bea 0xa9c2ad897f032e 0x1aa43d586ed0cc2) (w 0x180c3cc879b0d66 0x24cc29189310d1a 0x24ec49e861d126a 0x29f6283891c94f7))) (q (q (w 0x9444504a7f8252 0xa9c4bf819f126e 0x1aa43d586ed0cc2 0x29ec3cc879b0d66) (w 0x24cc291868d0c06 0x24ec49e861d126a 0x1dde4d787769503 0x17c2541c7c90f31)) (q (w 0xe8c2e84a858b4e 0x6340e985f50be2 0x1dde3bb858e950f 0x12fc544c39b0709) (w 0x71c0d84a8b8972 0xc5418c8458951b 0x22ec0cf8922951f 0x2a4e3df86ec9523)))) (q (q (q (w 0x263428c4a958f36 0x2a5e3d586648a33 0x2a6607a80f10029 0x255a54dc53f0ba1) (w 0x245a54ec64b0c8e 0x2a7654e89110c8a 0x1eb254fc29305e1 0x2a863308679144a)) (q (w 0x2a8e113897b054d 0x2a8a552c97b044d 0x1542553c26f03be 0x1e6c3b586070882) (w 0x1bb437886a90d5a 0x29fc1784441854e 0x2aa63db869c94ff 0x2aae0c080010d92))) (q (q (w 0x215a0f0c1d903c2 0x24e455388d514fe 0x29fe281826500da 0x29fc556c5031269) (w 0x2abe239866294ff 0x29fc558c64713e9 0x1904220890a94ff 0x24d42a18a7b0a46)) (q (w 0x29ee55889388883 0x1b8411282390882 0x29fc15386ef0d56 0x2192220c50300da) (w 0x1efc3cd4a7f8c3a 0x2ace28188569563 0x27ac091840b1515 0x27d40428087123a))))) (q (q (q (q (w 0x140c47688a10a0e 0x110455acab31517 0x180c54a82a88883 0x11040cf8ab4956f) (w 0x24cc32589f48883 0x180a220c5030882 0x99455ac6b30f32 0x2aee32789f49573)) (q (w 0x110455ec503117a 0x2afe160880e8883 0x1efc3b34ac182aa 0x2b0449d47678f36) (w 0x2b160aa88569587 0x24ec1608ac7901e 0x193c3208ac9917a 0x2462220c44113ea))) (q (q (w 0x2442565c9590c96 0x2b2e565863f0c82 0x245a53fca7f10cd 0x2462566c63d0c82) (w 0x2b36566896b0c8e 0x2220c5030881 0xc2a34ec69f0d3a 0x2b3234fc1fb0422)) (q (w 0xaac15682c104de 0x2b4612885f4959f 0x1992569c61d0c09 0x7f256ac2ab1356) (w 0x1efc36f4ad78422 0x8dc56b823495b3 0x2b6e21484fc95af 0x2b760bc817b046d)))) (q (q (q (w 0x5e40d84ad795ae 0x2b7e12e830a8363 0x2b8647081df115d 0x22f2571c5031271) (w 0x140c49d4ae58a06 0x27ac03084be95cf 0x52407a80f108aa 0x9bc46a812905ea)) (q (w 0x203c1608a8104ca 0x2b9457381550a06 0x1904327844115c6 0x11064fa86470c96) (w 0x110453ec50314f9 0x11fc55f86628883 0x215a540c8ed08b6 0xb043fd44418882))) (q (q (w 0x11062818440957f 0x89a574c26f05d5 0x1ac43814aeb833e 0x2abe1608aae8d63) (w 0x52228cc4730a32 0x193c45d4aed81a2 0x191c4944aef938e 0x67c2a849c7938e)) (q (w 0x5fc29d852e95e3 0x2bd626a867895e7 0x2352356c6ad0de1 0x2bde132826f05ea) (w 0x2be602e805f0b49 0x1a343308547054d 0x2bf60aa880e95f7 0x24ec4998ac115f5))))))) (q (q (q (q (q (q (w 0x180c4fa86410c96 0x1aac3d586ed0f3a 0x1bf437f86b30d52 0x140c13782e70df6) (w 0x24e237fc50314f6 0x1904323893b0c3a 0x22f437f89f514f7 0x235441982ff1576)) (q (w 0x140c49e8129023a 0x140c42b810d14fa 0x2aee0a784fc8dff 0x12ec2ce8405074a) (w 0x192c3238af3097e 0x23b453e86ff10ae 0x2aea560c5030882 0x11640178349064e))) (q (q (w 0x1ef435487ad1502 0x1a3426084af0cf2 0x24ec49e8a7b0c96 0x22f4320887f1532) (w 0x23b449888570c9e 0x1104560837f0a06 0x2bdc45e4a8194fa 0x2aee32389390c9e)) (q (w 0x2aec1538a950c09 0x27ac04388a1033e 0x2a0425c83ed0816 0x24f453d85a70b32) (w 0x191c49c864b1266 0x193c45e86411586 0x110453e86ff10ae 0x17c2540cac10a06)))) (q (q (q (w 0x25fc45089370456 0x1b8433082270ab6 0x1bbc35986ab0f56 0x24ec036868d0dd6) (w 0x29d41534a9583aa 0x24e449e8a7b152a 0x193c45e86411586 0x2a042cf86ff10ae)) (q (w 0x23b43238af30882 0xf9a57bc64b0a06 0x2bee2f885f306ce 0x1e641da85490c05) (w 0x19843d586b30e42 0x2bec49b83cb12fe 0x8ac3f488d504de 0x67c450808303e2))) (q (q (w 0xdfc540859f15ee 0x1a345618ac106e2 0x22f449e8a7b00da 0x24cc320893b0c9e) (w 0x192c3238af31272 0x11044768a7d10ae 0x16c2d24a818a06 0x2bcc5408ac180b2)) (q (w 0x23b4220864b0c8e 0x27d2540c9f50a06 0x12fc540814908aa 0x2bde5598a7d0dfe) (w 0x2bdc1c08a9913e9 0x1bfc5408ab30292 0x140c476887f14fa 0x263433244418882))))) (q (q (q (q (w 0x2a062df859e8dff 0x89c4b881d5126e 0x1bbc35586e1044a 0x1104450819f054e) (w 0x24dc1e58a6c8ddf 0x29b634685a70b7e 0x2a5457bc61b0d09 0x1acc3c68a6d0b3e)) (q (w 0x190422082a70dd6 0x192c18b864715e6 0x2bdc3304a9593ea 0x1a1430d860295ff) (w 0x1c843cc83b50a92 0x25fc57f87ab0d66 0x8ac57d89370796 0xdc4220868d0b32))) (q (q (w 0x2a54571864115ce 0x2bcc499806d0dde 0x1fa432583170c8e 0x1e664fa864f15ca) (w 0xaa433281030135 0x1abc37587af0d76 0xf2c4bf86b30d56 0x24dc3c6878f0f2a)) (q (w 0x8c42df8a6d0472 0x2a540cb87990b3e 0x5544078a750dde 0xdfc57984410d1a) (w 0x24cc3238ae315ce 0x2b0c0a4806d0c96 0xc5c1c0887f1532 0x27d43278ae50c82)))) (q (q (q (w 0x29f40ac85030fd2 0xb0423f880e8d57 0x21c01786ef08b2 0x24c4579806d00fe) (w 0x192c49986411276 0xdfc18b887f1532 0x17c09189eb096a 0x1aac09488d504de)) (q (w 0x24e432788bd1566 0x1a0a357c9f50c8e 0x75411b46bb8c36 0x1bec15382eb032e) (w 0x29b434446fb8dd6 0x1e6637d86b30f1a 0x2bcc22087e90dde 0x12cc3258933021a))) (q (q (w 0x1aac09488d504de 0x1abc56186471272 0x193c45e8641062e 0x2282377cab313ea) (w 0x1bbc3f480750f32 0x9bc3578ac302b2 0x1104259812911aa 0x22f4086864b0c82)) (q (w 0x1aac32389390c9e 0x8ca355cab313ea 0x67c45046af83e2 0x1bac13786fb054e) (w 0x1aae3558a7c8dd7 0x10a377c61b0d0d 0x113c01b836b039a 0x15741eb85e4889f)))))) (q (q (q (q (q (w 0xb040aa880c8df7 0x1aaa3cccaef1256 0x140c56146ab8a06 0x2acc4fa8641152b) (w 0x22f4321893a95cf 0x190c32088b895ff 0x2af65738abc9603 0x14ba573c26f0c0d)) (q (w 0x14ba581c63f0c7a 0x2872582c6490c9a 0x2c1e25b8a1d89c6 0x114c1a089f9097d) (w 0x29b44d786ea9613 0x140c49987e911aa 0xdac01b8229014e 0x7dc00a845906ca))) (q (q (w 0x4a4091814300d6 0x2af425f810d024e 0x2b8c320864f15ca 0xcc458485c709d6) (w 0x139c271859d0a7e 0x2bcc2d2817b0882 0x1aac53e86470c96 0x12c422a814886d7)) (q (w 0x2c2e28188ec935f 0x2c2c53e89af06d5 0x1e3453687e886d7 0x235437586b302b2) (w 0x2af422085031266 0x2b8c3278ae50c82 0x192c5858af30b3a 0x12ec094810d0c8e)))) (q (q (q (w 0xdae53e86ab06d6 0xbc42bd818b0501 0x9c1f581f706de 0x54198807f010e) (w 0x114c226840b080a 0x14fc2e385bf0b8a 0x167425f817b00b2 0xdac57981450b4a)) (q (w 0x193c320864b0c8e 0x1aac2208b0b13ea 0x274a1b5cab314fa 0x18ea1f5c18f0c76) (w 0x39422c457b885e 0x2a9a355c01308fe 0x2b643cd49af833e 0x18042d386ba94db))) (q (q (w 0x2a9e1f581fa8d77 0x1df255ec4c10ddd 0x164c3808b0d8f26 0x24e446a81df15d2) (w 0x2c3e0e282328e03 0x2c4656b805d046d 0x154415386ad0ed5 0x2c4658888a08d5b)) (q (w 0xcc2589c197033e 0xc5443f89311612 0x12dc27184e70a06 0x114c559844114fa) (w 0xe6c1ce86889613 0x2c561b58441070e 0x148c01a87011621 0x22f4499893913d6))))) (q (q (q (q (w 0x48c2818129126a 0x2c241b8805f162a 0xc5422b8149021a 0x192c3278ab306d6) (w 0x1bbc33144578c8e 0x1bac22d86b30f56 0x235454c8ac308b2 0x22f449d89331272)) (q (w 0x1904327868d10fe 0x43422b86470c96 0x115e2208ab30252 0x1642359c26f05cd) (w 0x140c22b46eb83be 0x17c58a84b3096a 0x12d627f8aee88af 0x1a12380c64f15c9))) (q (q (w 0x1de42c6887f8b4e 0x2adc376861b0d52 0x2aec56185230552 0x140c49a89331272) (w 0xdac220801500c2 0xdc4323864b0c82 0x52407a80f101a2 0x2a6622b87011566)) (q (w 0x1bb455bc7bf0ef1 0x77c56785931577 0x148c52a8871033e 0x223456e87ff05ea) (w 0x5ec0be8887110a 0x3d43808a99001a 0x52406880f101d2 0x2acc1b5837108ae)))) (q (q (q (w 0x3a6323864b0872 0x115e0a48455097d 0x163430185a715ed 0xebc35487790f36) (w 0x2c4c15386ad0dda 0x2b0c46a852304de 0x4a428189351266 0x29f45728ae308ae)) (q (w 0x2acc1b5844101d2 0x191c32586410c9e 0x55440540e99616 0x101c25b43af8582) (w 0x10ac209445789c6 0x1c06166830a8d5b 0x1a223cdc5eb0b9d 0x3a44fa48718b4e))) (q (q (w 0x1e743d8877a81d3 0xb923cec6010b1a 0x15c42f74a998d62 0x26e64dc8222959f) (w 0x1de256ec1970ab1 0x140c499477995b2 0x2bbe28188d495b3 0xbca584c12905e9)) (q (w 0x29f45778b0b8252 0x2a2425c4aef9566 0x7540ef8aee9513 0x2a22588c36b155a) (w 0x12fc005836b0026 0x169c2f74a898816 0x2a2654489f49627 0x2c5649c8ac3135d)))))))) (q (q (q (q (q (q (q (w 0x13fc4e38799135d 0x3a40368ab3162a 0x248a3ccc6470c82 0x22f258ac93309fe) (w 0x13fc49244b5896a 0x2c5425a8799126a 0x192c327836b1512 0x13fc4e3479993ea)) (q (w 0x1aa437e8ae91272 0x2c5425a8aeb0dbe 0x2acc3cc810d0246 0x192c32780e900da) (w 0x2bbc58889f50c8e 0x1aa62188688896b 0x6444e9821507d6 0x2c00884b503f6))) (q (q (w 0x191c320836b0882 0xa021f5c21d13ea 0x7ec09482f1031e 0x193c0bd805903fe) (w 0xc6425f44418c8e 0x26bc56c44b5862e 0x1b45568ae3152a 0x2b94323864b0c82)) (q (w 0x29f42208aef0c9e 0x8741b58ab301d2 0x1caa1f5c9f507d6 0x1cae38684418f6e) (w 0x2acc1b583eb1515 0x1edc38e40e981d2 0xfae06d880e86d7 0xaaa38ec2390bc5)))) (q (q (q (w 0x28143c64799832e 0x102620484be935f 0x1da24e3c5a90bc5 0x137419849f58f62) (w 0x198c4cb872094fb 0x17cc0e7857e932f 0x12041984a898bde 0x25ec110447b88f6)) (q (w 0x2a2e249833092f7 0x29f23a2ca930e89 0x11a43314a7d89b6 0x2a5613282f49527) (w 0x8da35dc6bb0b19 0x2c342c84aad83e6 0x26e64dc85e29567 0x1b9a56cc4890445))) (q (q (w 0x1ffc00a46e79416 0x2aa438647ff9012 0x2aaa505c31d0002 0x52554c26704da) (w 0xf7c19841838306 0x27be4f7818095c7 0x98a572c42f0d05 0x142444e4aef839e)) (q (w 0x242408a882e9623 0x25ee4bd82ac962b 0x2c5e44e8505113d 0x1e52296c53b0a59) (w 0x137c3434b198eb6 0x83e10789ee9637 0x2c7625f839b0971 0x266634789990cc5))))) (q (q (q (q (w 0x266c2894b1f8c3a 0x2c8e52087ca9643 0x14ba592c68f094e 0xaa2297c6470c96) (w 0xfdc13784a90e8a 0xdcc1bc8a0a8e8b 0x12dc02f8384964f 0x184431d4b298972)) (q (w 0xe942e84611852e 0x2cae09482f08ba3 0x4a425f859b05e9 0x2cbe12e85f0965b) (w 0x145a598c5a90b19 0x282a599c4491442 0xcc259ac3f907de 0x17d224ac495091e))) (q (q (w 0x12345454b378ab6 0x2a2e1ec8ae2891b 0x17d42f782170ba1 0x1df43c9874895c7) (w 0xbba3bec593094e 0x263c3324b39852e 0x8da4c7c55d08e6 0x279c2894b0f961e)) (q (w 0x1d6c3d04b3b8952 0x1d6259ec74b0c02 0xf1c28a4b199632 0x26fe4df82a8967f) (w 0x2d0628b8a3f0765 0xaa44ffc9ff0e75 0x2d163e7868e9687 0x22c25a3c7270f26)))) (q (q (q (w 0x1a445a4c8ab0b7e 0x262c2894b4b8d2e 0xf1c2ee498b8e6e 0x2d3e1e18516969b) (w 0x2d4628b83c71155 0x1f2445887510b7e 0x1a3c59087c7098e 0x2d562608b2096a7)) (q (w 0x2d5e3b085290a95 0x19e426581411049 0x1a3c3e8873a96b3 0x2d6e3e5868e8fa3) (w 0x2c825aec4d51641 0x1efc3e54b5f898e 0x2d8634787cb8f7a 0x1c5c18e4b638cf2))) (q (q (w 0x1efc3a985128e2f 0x1d4e26386790f7a 0x145c26383c71691 0x1eec33d47bd8a26) (w 0x2d9629085a49693 0x152c3478a0f0ed5 0x2d923b5c8ab0aba 0x1d6c3e14a0f842a)) (q (w 0x2d4e2838b528f87 0xf1c2ee87650a95 0x1d6c39d47658aba 0x1a3c3e5867e96cb) (w 0x2d4e5348b528f97 0x112406d81571001 0x21244de875b0e76 0x141c5b4c33716cf)))))) (q (q (q (q (q (w 0x227431e8b531142 0x2254453889f0c8e 0x55c4244b6b8c92 0xbac35887d296db) (w 0x2db44004b6f8d1e 0x2dac5b9c46916e3 0x18f44578b531142 0x2d4e44f8647113a)) (q (w 0x12fc4fcc9f91091 0x2dae44d886b16a6 0x22c430d85a70ea5 0x1f0c5ac47538c5e) (w 0xecc57c80550e52 0x147c1de8383066e 0x169c44d87531142 0x16541b888a70656))) (q (q (w 0x191c58b889f113a 0x10c421a842f0c36 0x228202ac62f1162 0x10d6534846916e2) (w 0x22bc323889d00aa 0x2d7c44f40558c7a 0x1ca64508647162e 0xdc419b83c71681)) (q (w 0x16fc4558647113a 0x229c45087291162 0x1ca65b58647162e 0x212237ac70b0de9) (w 0x16c19b844915da 0xb044df47c395f2 0xbfc4124b5981b6 0x10dc26084ef0cfe)))) (q (q (q (w 0x225c5ac8801091e 0x1f0c00a89cd0172 0x1f243d887bb0e6e 0x21ac34787c70f9a) (w 0x191c44e88951136 0x1864132863d115e 0x17723e1c8a70c92 0x123c3c6851f077a)) (q (w 0x2d643e388010f92 0x22ac2ae88950d1e 0x1f0c45889f30b7e 0x229c2d388a50e52) (w 0x22bc44d889d0c92 0x9943238b170c7a 0x2dac2ca80550c32 0x22bc323889d086a))) (q (q (w 0x21ac4fc40558c7a 0xbfc3e547299136 0x209430c89cd112e 0x226c26084e50862) (w 0x1f0c39484b88f87 0x30c30c47299622 0x22c4271862f0972 0x1541c080150e52)) (q (w 0x21ac5b585950c8e 0x1d9202ac5a71136 0x1ca645088ab066e 0x1d4a3b2c2ff05cd) (w 0x1d4e58b889f14d2 0x11a406d82c11411 0x228419b8b6d1002 0x22544538b170ea6))))) (q (q (q (q (w 0x22bc323889d0c92 0x20923a9c61b0c7a 0x1f2408e87bb15ea 0x169c34787c71092) (w 0x36c50c47c39162 0xef440083b308d2 0x1f0c450851f16da 0x12e41b88b11066e)) (q (w 0x18bc2188753096e 0x2254453861b085e 0x22bc323889d0c92 0x2c6428747538c7a) (w 0x174a3e1c3c70bba 0x169c4528729141e 0xbb40fb4729914e 0x225a4fcc6130b4a))) (q (q (w 0x2d6a504c2ff05de 0x28243e547bf8f7e 0x170c4fc86190b2e 0x22c441280e90e52) (w 0x115c26084e509b6 0x169c43584bf096e 0x191c44e80030656 0x1543a9863d115e)) (q (w 0x54c3ee445796a6 0x1c9c1d987298792 0x212440087cf0f26 0x227444a8b590d1e) (w 0x4a442447cb915e 0x10dc247880093f3 0x27e413e829516b2 0x1f2c45084db0972)))) (q (q (q (w 0x18645888265066e 0x2d4c22b83710b2a 0x225444e88af0ea6 0x1432486470c7a) (w 0x191443588a700aa 0x2d2c31e88ae80ab 0x120c28f405580aa 0x10de4d3899284fb)) (q (w 0x1a4c2638a690f85 0x147c5b6849c88af 0x227c2ae84571142 0x18f425b8b17115e) (w 0xe742d388a70c8e 0x170445583a3074a 0x15419885c51162 0x15632288a51136))) (q (q (w 0xcdc2ee89af0889 0x115e534869b078e 0x1ccc3e487510f79 0x1112241c337088a) (w 0xe8c28f448f866e 0x26c43474595874a 0x1d7c3db870c8ea7 0xf143128529063a)) (q (w 0x1db42ee89930a96 0x1f243ad878d0f56 0x157422287330e76 0x15742a543c5866e) (w 0x1cdc4c385dc8c4b 0xcdc1e284450782 0x1c4418e43c18aba 0x1bf63df86fc878b))))))) (q (q (q (q (q (q (w 0x10d41e0470d85d2 0x22642e288b11622 0x169c2c188a310d2 0x22bc5a5889d114e) (w 0x169c22b43c19156 0x22bc455855d113a 0xb045b84435914e 0x2dcc3324457912a)) (q (w 0x1e443c987b308ae 0x228428f83bd0bba 0x109c2148b17086a 0x15741e08331080e) (w 0x17e444d88a51156 0x229c02a83ed0b4e 0x191c44e86490c8a 0xf0631e88af1696))) (q (q (w 0x22744538a690905 0x212221ac8af1696 0x2dcc5b3448382ba 0x2c5c21a88a1066e) (w 0x17041988407113e 0x22744578b4b0782 0x191c31e88a7112a 0x1541f686450c92)) (q (w 0x168202ac89b114a 0x112a1e0c1d506e2 0x10d659a8b2701ba 0x1c461bf84dd096d) (w 0x1a8c2af874f16ad 0xfe400e8001166a 0xee4222844906f2 0x1db4390873312e6)))) (q (q (q (w 0x1d643a8875b0f92 0xf1c19b85010a1e 0x1124510850e8abf 0x1c5638a831c8e77) (w 0x15b22ddc20b0b75 0x1d7e2a585510376 0x8c1fc83ef164d 0x15441d984450ac6)) (q (w 0x1db439087330a96 0x1d643a8875b0f92 0xcdc34c850f0e76 0x1cae395831c8e67) (w 0x1d6c3a547598806 0x1e4609684be8e97 0xe0a3b5c76b114d 0x1ef62cf859d00c2))) (q (q (w 0x1d62173c6fd05cd 0xecc0578563077e 0x1c9c22484450a96 0x1ec43c987370ed2) (w 0x1bf619b87cd0f9e 0x1a0a3acca510ed1 0x1f0e31787bf89da 0x1a4434c88b11142)) (q (w 0x131c34188b090d7 0x226439989878982 0x1452399c8a310d2 0x14843b549a79336) (w 0xcac44d84a30f7a 0xb924d7c8a7066e 0x186438181d504ca 0x1f4c290870b0b3e))))) (q (q (q (q (w 0x225c17f868f0ed6 0x212408e8129104a 0x26bc44f84db0972 0x1efc458863d115e) (w 0x191c44e833700aa 0xdcc21a4703914e 0xecc2b181a106f2 0x1da4393854b0aa2)) (q (w 0x1f3c3d887930e6e 0x1ef4290868f0f9a 0x228c43488990946 0x22bc32488951136) (w 0xcdc20b832b0c7a 0xeca1bcc647113a 0x136c25b8371168e 0x2a241de8379113e))) (q (q (w 0x229c45283370e06 0x15431e8647113a 0x1a3c59184a886f3 0x1c0e2908732886b) (w 0x128c44d87bd078e 0x227445380551156 0x2284534832b115e 0x1c9e323863d06f2)) (q (w 0x128c44d87030f79 0x1cde08d82f08e07 0x1c9c54483bd0e05 0x22744538055114a) (w 0x2284534832b115e 0x1c0e323863d06f2 0xcdc31e876b115d 0x1c9e4538647113a)))) (q (q (q (w 0x18641b882650f95 0xcdc39385210b3a 0x229c323889d0c7a 0xde445080550c92) (w 0x12dc260850e8e4f 0x1bf43e483710ea2 0x2264290868f0f8e 0x105c45785f91146)) (q (w 0x227431e8a69113e 0xdc45a046fd8c8e 0x18f453486fd0b3a 0x229c323889d066e) (w 0x1c0c3938a89077a 0x15445283791142 0x2da445343798c7a 0x2a2237ec89516e6))) (q (q (w 0x192437e47039516 0x18f44578647113a 0x22644c3855e8dfb 0x22742c188a310d2) (w 0xe2e45388ab0716 0x167429083370ed5 0x229c1c5889f06fe 0x1ccc44f438b913a)) (q (w 0xe842ce84b70a42 0xe2c54483bd0732 0xcc437e88a114d2 0x17e444d88a506f2) (w 0x191c44e88a700aa 0xeca1bcc63d115e 0x2dcc21b438b866e 0x22bc44e88a71156)))))) (q (q (q (q (q (w 0x2c441bc861b0c7a 0x265c1d9455f8c8e 0xef419b845716e6 0x229c452855f1512) (w 0x18f4457889d0c92 0x18242ce83710c36 0x1543238b1106f2 0x157e19b897288af)) (q (w 0x264c3d787b10e4a 0x143a37ec3710c36 0x4743a8882509aa 0xecc39088490f92) (w 0x226c1c183370972 0x18bc21888b106e2 0x2a241de83990662 0x228453486fd1156))) (q (q (w 0x167c2ce806108ae 0x226c45283790c12 0x22bc44e88a700aa 0xde63238b110c7a) (w 0x21ac45587031141 0x22bc1bc86970d32 0x15444d88a50c7a 0x115e2b785ee86f3)) (q (w 0x2bca1bcc64506f1 0x5fc29646fd8636 0xa0e0be82828a5b 0x10420d7c179035d) (w 0x150431d44118632 0x14c60bf85308c77 0xd1a1a2c3150689 0x5f41404347862a)))) (q (q (q (w 0x105618c84148503 0x7e20fbc17b03ed 0x5ec0fe41f982f6 0x7ee0bd81fa83fb) (w 0x104a1c1c3170705 0x5e40da44138632 0xa160be8284836b 0x18e21a4c3150691)) (q (w 0x5f413f46398a82 0x7fe0bd81fe84ff 0x173a1c3c317070d 0xc5c1c245cf8a7e) (w 0xe2618b8388870b 0x16022bec53d0af9 0x14fc2e945818a7a 0x15fe29e857e8ba7))) (q (q (w 0x1ab2381c1791519 0x15042bd46ad8632 0x1c860bf8b028af7 0x1842392c17f1609) (w 0x5fc29746118a82 0x1c9e34b89928a5f 0x18a22b5c5350ad5 0xc3419f46298a72)) (q (w 0xdf6187837c867f 0x18aa2b6c5350ad9 0x5c40d1462b8a72 0x68e29b85bc82e3) (w 0x100a2dcc5370b71 0xc441ff44038622 0x1006188840087ff 0x149a0f2c17303c9))))) (q (q (q (q (w 0x5dc292452782ee 0x5de0bb85288a4b 0x1e6a294c699155d 0x1a6c4e245bd8a7e) (w 0xebe1d789188e67 0x146234fc17b0d3d 0x5cc0f045198d32 0x113e228844e83c3)) (q (w 0x2c9a228c5011665 0x13fc5af4769861e 0x1e6e1888b348ed7 0x2cea39dc5010e75) (w 0xc544e747af89fe 0x1f1e0bd8aa68f7f 0x286a3e4c699131d 0x1a8c00047cb93ee))) (q (q (w 0x1a9635280008d47 0x2d2000c6a10001 0x1b240c040b58d7e 0x1afe36581808d43) (w 0x602364c6cd0301 0x1ba414841818d9e 0x1b2e387831c8523 0xd6a18ec7130639)) (q (w 0x1cc4212435b8e36 0x1a3e3e9868e884b 0x10921adc7b106b5 0x1e4c35c44258f62) (w 0x1b163ad86c48d73 0x1b1a35ec70b0d79 0x1c2c05a46c78e16 0xa463858290816b)))) (q (q (q (w 0x1afa366c7b70da9 0x1ee436546bf8f72 0xf163d483c48d97 0x1b62367c78b0da5) (w 0x1e2c00046d38f16 0x1b263c586c88003 0x1b0a18ec78b0639 0x1d3c39746c38e9e)) (q (w 0x1a8e3a786a28dab 0x1ad236cc74f0e29 0x1c2437c46b58e12 0x1be638487068dd3) (w 0x52352c7090d49 0x61c00a417982f2 0x5fe0bf8014830f 0x520b7c16f0029))) (q (q (w 0x5f400a417b82f6 0x6160c2801482fb 0x52383c8810029 0x221400a4709908e) (w 0x1c3e44680148e17 0x52389c88b0029 0x224400a47159046 0x1cbe44380148e37)) (q (w 0x65200ac7db0029 0x340ca4007800e 0x460088194801b 0x149a0cac8750329) (w 0xc4c29245278626 0x5de18981768a4b 0x1492293c5330a4d 0x14cc0bb45258a66))))))))) (q (q (q (q (q (q (q (q (w 0x1cc6478888282ef 0x14c23a7c31b0a59 0xc6c39045318a76 0x1c9618d87248e43) (w 0x14ba308c42b0c21 0xc6c0bf452f8636 0x5be439816e82ff 0x652383c8ef0e0d)) (q (w 0xe8c2de419591e2 0x1c2642887088b7b 0x1c3a385c8f50e15 0x23f4389470f91fe) (w 0x1c5641687148e27 0x1cba38dc9030e35 0x1f8c00a472f91f2 0x1d6e34a876a802b))) (q (q (w 0x1b623a2c5050e89 0xe2a3b5c46708be 0x15fc2fa438b86ee 0x1e2e54d82170312) (w 0x5f23b2c1150ec9 0x12b23c9c00d000e 0xddc59247a986ee 0x1ede1a989ee8f63)) (q (w 0x1ee62b1856513dd 0x4c23e6c05d03f5 0xbc23e7c2f100ba 0x1d4c2f147d3818a) (w 0x198c50384468fb7 0x147c0ab849c9047 0x21ae50b83ba908f 0x12b243ac5c91511)))) (q (q (q (w 0x85c54d48819486 0x1772441c5ef0bea 0x2d1c1db48858ea6 0x440038a54910f) (w 0xadc185488b801a 0x1f6e2d487da911b 0x208a1ccc399096d 0xb64445482381b6)) (q (w 0x19e2448c8a505aa 0x289425386010b0a 0x1d942fe84a891e3 0x169c38e47658cfa) (w 0x23f62d3859c8e3b 0x174a47fc42b0d0d 0x36c2234987842a 0x264e0168178931f))) (q (q (w 0x1dca411c2c11045 0x2ac430049978db2 0x16e436c8786935f 0x271632588a69363) (w 0x11142c68b0d0e71 0xfdc1bb83370a46 0x147a4fcc8a7139f 0x29c45984a0987d2)) (q (w 0x283e30e85230e4e 0x295250bc1290975 0x27ba355c6ab01da 0x295250cc5b70b6a) (w 0x177250dc1270246 0x43425c4a518b52 0x2a361b884b694e3 0x1d92553c5c30be1))))) (q (q (q (q (w 0xbc23b2c4cb022a 0x129a557c10d04ca 0xe6c2ce4af3967a 0x222e452888a9607) (w 0x1a92200c72b0801 0x1644256804d0156 0xea42874b0586ee 0x29044ee8445094e)) (q (w 0x27c45ad89bd1406 0xcfe010833e9623 0x2c5e32f81c10ad5 0x148c2c64b239332) (w 0x169c2df88a906ee 0x2c9e1fb8b10964b 0x13de27b84f90661 0x1e2227cc6471159))) (q (q (w 0x10b457247898d4e 0x2c9659289c495cb 0x1982599ca250cf1 0x2cd62b485e5037a) (w 0x200259dc5a90cf1 0x2cf6239882502be 0x145428b8b418992 0x22bc1e389bd13ba)) (q (w 0x19f410685b8968f 0x54c424420d8cf2 0x16e628a83c90fba 0x26f44ee84731002) (w 0x156c5894b4b915e 0x2d2e5a58b209627 0x2d065a58b41115d 0x17ca592cb251161)))) (q (q (q (w 0xef41e487dd04c2 0x27745928b538a2e 0x2c144544b25937a 0x21a444c85a70b7e) (w 0xce419a871716a6 0x22741fb8447088a 0x1d2c4ee8ab7164a 0x228c4de8b5b16ca)) (q (w 0x22c426184c51132 0x2d1c4558b4b098e 0xd742f74b059682 0xd9c2f84b2586c2) (w 0xcfc1d94b478be6 0xea42a5433f876e 0x2d4e13085f49697 0xeea5abcb0509f1))) (q (q (w 0x1da434e84ab008e 0x5dc22485510046 0xefc36c8a290ec2 0x29044f089dd0a1e) (w 0x2d6c4de8a0313ea 0x2c441f783f913e2 0x19144538b5f866e 0x228c2c180550696)) (q (w 0x2c1445688691132 0x1565a08b57113a 0xce4224801d0775 0xf0c1df879b16cf) (w 0x12ac2c8850f009a 0x290455b89e113ba 0x27c45ad89bd1406 0x169c02a88a906ee)))))) (q (q (q (q (q (w 0x227458888691146 0x229a02acb4116ae 0xd2c3de8b5f0a56 0x226c2c18379064a) (w 0x128c43488991146 0xde658883ed115a 0xeec2c983370a4d 0x2d9c34e8047009a)) (q (w 0xefc36c8a290ec2 0x2774255850f0786 0x280c5208ab713c2 0xddc4f88b5b137a) (w 0xfbc02a83791152 0x2d5c44e8b1107f2 0x2c1443488991146 0x12944b940559682))) (q (q (w 0x19144534379888a 0xde419b83ef915a 0x27c44de8a0313c2 0xfe658283ee86f3) (w 0x169c2df85911151 0xf0c3cd80490d12 0x12945b383b30776 0x280c55b89e1088a)) (q (w 0xcdc4f88b5b137a 0x22741bc88ab07f2 0x130443488a316ae 0x15426388b1098a) (w 0x2ca202acb41160a 0xde644d85bf0b92 0x6e400c82a302e1 0xd6c1dc854f0cca)))) (q (q (q (w 0x1b3c18e83c30ac6 0x26144fa88991146 0x20940a788488033 0x227c1bc88b109aa) (w 0x280c22283ed0982 0xeca0b8c33713e2 0x1a920dcc393071e 0xecc3ee804b00e6)) (q (w 0x17bc1de83e30772 0x2a22151c8691132 0xd6e2a188a5077a 0xecc025801d0d49) (w 0xa8c1ad43798772 0x112422280af06f2 0x21a444e833714d2 0x156c2b187171132))) (q (q (w 0x1a24458861d0cbe 0x6e400c872d0806 0x112420d80af02e2 0x280c4c289e1088a) (w 0x228c19b89f1137a 0x130402a88af1132 0x197a00cca69113a 0x9842fa855b0dde)) (q (w 0x27c44c287dd0982 0x2bc2014171877a 0x2c7a151c4450892 0x1dc41f7861d162e) (w 0x5c445884cd0d96 0x228c1e183bf0792 0x175453488af1132 0x145c4f889850032))))) (q (q (q (q (w 0x664de89dd14d2 0x2c8a0b8c39d0709 0x1b2c3b889f1130a 0xfbe08e84b886b7) (w 0x22ac1fcc3c71339 0xffa00cca690032 0x100e30186010166 0x106e2e0837f0b39)) (q (w 0x20941e481610fb9 0x12c1be452b89aa 0x148c1bec3b90766 0x110429584030a8a) (w 0x158c1e28a290e3e 0x2264451861d0cbe 0x27844f8898514f2 0xd6c26684d1137a))) (q (q (w 0x226445183c3078e 0x145c30e84cd09a2 0x1544578647115a 0x26f44ee80190872) (w 0xd0401e803686b7 0x212450d80f500fe 0xea43ee8551032e 0xdc425d85170792)) (q (w 0x192c45385230b1a 0x22a459484050662 0x1a242d385bf0b92 0x6426088a51136) (w 0x2d6c55b89f113ea 0xd6c45889bd13ba 0x145a01ec055113e 0xf45a8435b878e)))) (q (q (q (w 0x6427c89bd13ba 0x13e626a8b3c807b 0x16ea295c9c50031 0x15742ee85e5072e) (w 0x16ee2df86888ac7 0x228c2c185631156 0x22c426088af1132 0x110437784028d9f)) (q (w 0x148c44c88a31452 0xe5c1c7858c8e3f 0x29e421c871e938b 0x148c4e288a913e2) (w 0x299c29586cf1152 0x22c45ad8b45156e 0x15400c84c109f2 0xf4286846b08de))) (q (q (w 0x6432388ad115e 0x1dd201ecb210033 0x1e1c10644f98d4e 0xefc28a420d8db2) (w 0x22644518583041a 0x18742ea846b08de 0x16bc3958402841b 0x19e410688a90a46)) (q (w 0x26f453c8a2513ba 0x192c45389f116b6 0x226445188ad0c3a 0x191c235846308de) (w 0xf402a8a690032 0x1aac22c420d915e 0x226c3448a1d164a 0x12bc344452b914a))))))) (q (q (q (q (q (q (w 0x16741bf83810a56 0x14ae2df864b0dfa 0x1a841ba85b30b19 0x16cc02481e48b5f) (w 0xdd41db858d0b26 0x1cb4369831d077e 0x228c301840304de 0x16bc51445b39132)) (q (w 0x9c4022869c8b5f 0x39407689bf14aa 0x396434889901a2 0xbd42d384b10d11) (w 0x1141bd87c70b1a 0x9c4137869d112e 0xfb4202860704ca 0x66c2d780e508b2))) (q (q (w 0x152c2a683330676 0x16cc32a86590c42 0x229c291864f112a 0x29e455b89e10c96) (w 0x27c45ad89bd13ea 0x2294456852b1152 0x116c43488991146 0x29a4235846308de)) (q (w 0x22bc01e84731002 0x8344588055113e 0xf601e8a690c8e 0x269a022c61d1675) (w 0xf445583c70032 0xf61c084ba8033 0xbc202ac2970c75 0x18242cf40e58966)))) (q (q (q (w 0x8362ad8b5281db 0x14ae1b2836913a9 0x16be25d80c50825 0xcac26e837f0e22) (w 0x195624188a08b67 0x31c3e940198032 0x1aae19b84488cb3 0x1b3e17882110f99)) (q (w 0x16942ce81ed0ba5 0x1c7e0f682f28da7 0x1a22395c3ed0c09 0xe1425d47758b92) (w 0x104c00580c50f0f 0x15c437e47c79652 0x1ef62df89d50f7a 0x111441283ed07dd))) (q (q (w 0x27c45908a0309aa 0x55440043ef866e 0x18fc45383ef08ca 0x228400c88b11092) (w 0x1454394880087df 0x26f459089dd08ca 0x139419847299092 0xe944c344e589d2)) (q (w 0x1ca2274c59d0b4a 0xfbe45083ef0982 0xfbc394c6411139 0x18fc00c43ef8032) (w 0xdf41b58a28930f 0x118419b838f06d7 0x1ca420f83c70abe 0x22ac1e385150a2e))))) (q (q (q (q (w 0x26f44ef89dd0b76 0x228c4c388a7168a 0xdf600c85831132 0xf1c455857513a9) (w 0x26f44ee8515077a 0xfbc1be84c1143a 0x228400c88a51136 0x19d42c6437d913e)) (q (w 0xf240ac87dc87df 0xdc41f786008abf 0x47425c84bb07da 0x14521f7c4d5104a) (w 0x27741f7855f8abe 0x2d6c4de8a79156e 0x261c453852313e2 0x22c44548849113e))) (q (q (w 0xfbe1be88a1115a 0x12ec1f683710d75 0x190c44a46bb8972 0x180a50dc26f104b) (w 0x225c50d8a558dde 0x29e455b86bb0252 0x229c29189f116b6 0x6445488ad130e)) (q (w 0xdf442483ef113e 0x26f44ee855e86fb 0x22841be84c11092 0x121c23e833086fb) (w 0x125c248833087df 0x10b41d0897688fb 0x157e2e085ee8923 0x1a222d7c5af096d)))) (q (q (q (w 0x18d434345c18b8e 0xbcc06182808d77 0x120c1be489785de 0x1a8436681e486fb) (w 0x27c453c86008d9b 0x286e32087c692ef 0x20044ca87510b71 0xdf42638b2708ca)) (q (w 0x16e645088b1115a 0x16e444e86410031 0xde406e88248b73 0x112c28684610e2e) (w 0x228c1fb8337088a 0x130c26288691132 0x278400c88a10e52 0x22b41be89bd16ca))) (q (q (w 0x2752412c987114e 0xf1c2a788ab0ab6 0x1da41bc8023077a 0x117405583730e2e) (w 0x12a4253844b08c2 0x228c1fb8337164e 0x2d944f088691132 0x27c44fa89bd0e96)) (q (w 0x222a011c8ad06fa 0x8c39448698c6a 0x16e44c388a7104a 0x2dc2011c0191142) (w 0x26f45b2844b01b6 0x190c4538895066e 0x22b41be83f70c7e 0x6439480190046)))))) (q (q (q (q (q (w 0x16e654589d48047 0x20943d883f70e51 0x8c45488ad0032 0x17d2011c48306fa) (w 0xfdc247437d877a 0x157e545855e891f 0x17ca394c7d1091d 0xe7425b47d1877a)) (q (w 0xf1c5284825874a 0x261e2e586849147 0x6600c863d0045 0x7da011c2ff0ec9) (w 0x169c5994765842a 0x29a6319833094a3 0x263a582c5c70d09 0x2c642f1498f88ca))) (q (q (w 0x139627284ba9623 0x2c5e31182690c05 0x16fc2958ae50931 0x2c9630e867c9647) (w 0x13ea4c6c98d0a25 0x66c2a64b27864e 0x17f41544b338aca 0x2d0615b82a6967b)) (q (w 0xcc25a8c39d0bdd 0x14ae2df852b15ca 0x1266192832b0931 0x220a3c5c39d0f15) (w 0x1e2c544488396a2 0x2b962b98b2e8f17 0x2d462ee8b190a2d 0x152a5abc4630a2d)))) (q (q (q (w 0x1eac32f435586aa 0x2d9e5b287a096bf 0x17925b4c32b0b9d 0x2c661eb87331632) (w 0x2d025b5c3f7088d 0xfdc2224b418dea 0x129c521844a96db 0x16fc336868496e3)) (q (w 0x19b43434b7393aa 0x97435d888a96eb 0x2dd42f785f50b96 0xcc41d2868496eb) (w 0x229444d83690cda 0x18fc4fc4369885a 0x169c2e483ef113a 0x22a45ba83690bde))) (q (q (w 0x229444d845b16e6 0x1a6c4558699115e 0x29a21f7c6951162 0x15d434486870b92) (w 0x19ba454c8a51136 0x974448888b0c6a 0x27e62f785f50b96 0x21a6342825710d1)) (q (w 0x22441854a698be6 0x29a42e585e916e7 0x22b24fcc9f90aee 0x22bc4fc83ef0c7a) (w 0x22c434d88ab0d32 0x10c419843ef8d2a 0x179c45483a10d0a 0x22a6452889b06ce))))) (q (q (q (q (w 0x21a2456c6350d09 0x2dca434c5f1165e 0x22a443485eb0b96 0x22ac34c88af07de) (w 0x228434a88b10d36 0xfbe00c8483113e 0x227e34088910cdd 0x1a12534c6310d0d)) (q (w 0x27843bf4b2f8c62 0x26be4d7873496e7 0x17ba5bbc6f50555 0x288a5bcc331074a) (w 0x2254288833701b6 0x18fc32183c9114e 0x227422d8b530fba 0x22bc24b8801090e))) (q (q (w 0xda434d88ab0d32 0x226c5ba84c1143a 0x22ac34c88af114a 0xda634a88b10d36) (w 0x16fc19884271651 0x124445488690b92 0x22ac458836906ca 0x1a6434d8695115e)) (q (w 0xfbc00c88a51136 0xda6063841286cb 0x22c21b2c3650ca9 0x1a5445788ab13f2) (w 0x6432a86990d36 0x1a5432a448786ca 0x286a24bc0191162 0x18cc34485c90b7e)))) (q (q (q (w 0x1f7644d86870c5a 0x1f7443485cb113d 0x228434d88ab1152 0x125c24383650032) (w 0x1e9a1b2c48307de 0x1a6432a43ef8d46 0x6600c8365115e 0x1724341866d0bdd)) (q (w 0x120e10b868486cb 0x1cca243c2390615 0x179224bc3d71622 0x4542544655878e) (w 0x168e30785a28cdb 0x5e23eec63d0501 0x22a400c0310182 0x7c417a4869843a))) (q (q (w 0x229617f867e913f 0x1452453c3770955 0x15a450c48a98792 0x7d417a48ab8ace) (w 0x13cc27783309163 0x13ce09484be89df 0x2304008800d10dd 0x286e276868893f3)) (q (w 0x1f7a511c61d0c01 0x47c1794b118792 0x2dee128823096eb 0x8c24fcc00713f1) (w 0x20411a4b7d8aaa 0x2e06129823296ff 0x8ca5c1c1f105e5 0xfdc5224b85848e)))))))) (q (q (q (q (q (q (q (w 0x31425b4a4596da 0x7f41184b6d8976 0x1f462d387d0970f 0x22f25c4c3710775) (w 0xddc2c94b8b8a36 0x14b430c8650971b 0xcdc435848e971f 0xfdc440848e90d7)) (q (w 0x12b452184449103 0x2e4e13b82ee9723 0x16942cf839d0705 0x126c193849e972b) (w 0x127e46089f88937 0x23224fcc27b05e1 0x2c0623984651602 0x8c25cbc1c90369))) (q (q (w 0x30c1774b998352 0x9041114b9b85e6 0x182c215863a973b 0x2e7e50e84b88c17) (w 0x18025d0cabb0555 0xa5c14047678ece 0x2e962d385e29747 0x2e9e0c4824714c1)) (q (w 0x8925d4ca130445 0x2cc449e46e78dce 0x2eb605f817c9757 0x2aaa5d7c9850cc1) (w 0x7bc1794205840a 0x5ec0bc82369763 0x23540ef89349767 0x16943b2859c976b)))) (q (q (q (w 0x2ede3bc85908ecb 0xf5c3f24bb98446 0x1a141d284fa9777 0x148c3004bbd8d0e) (w 0x2f061378604977f 0x88415681d51529 0x2f1655886049787 0xa9a5e3ca130441)) (q (w 0x95c1854bc984de 0x2f3603a82249797 0x5225e7c413097d 0x12ea5e8c1230182) (w 0x1e463c884130852 0x2f4e001800b01f1 0x24ca5eac4290825 0x23fc5cf4bd7833e))) (q (q (w 0x138e25a832709c6 0xb9247fc3bd166d 0x19ea17cc26705f2 0x1945554b378b52) (w 0x148c301406380c6 0x167c1ce85a480cb 0x2f6603a87d8973f 0xda5edc3370771)) (q (w 0xf2c2f24bdd868a 0x1b8e371822697bf 0x2d4634d83c716a1 0x22f2508c19f1421) (w 0xf2c3f44bd797ae 0x25a45ae883c97c3 0x2f9634d835a97c7 0x167a5f3c4d50a25))))) (q (q (q (q (w 0x1a4c2ee4be98b86 0x2fb61e383b697d7 0x1a3a5a6c69b1699 0x1a8c36d4a999532) (w 0x1c38746db83ca 0x1a225f7c949001a 0x2fce2d38bf18982 0x2fd61248245000d)) (q (w 0x34003817b0461 0x340038179032a 0x3400389ec97ef 0x6545fb4bf991ae) (w 0x8c402b899297ef 0xfdc3d749938466 0x2fe60088bf88f5f 0x2fda5fdcb9b1325))) (q (q (w 0x2fec1794bf78022 0x21725fec1e717f7 0x10a420a4bff866e 0x343844c018962) (w 0x216c008885b000e 0x1a14218863a9807 0x8c2603c689180b 0xf2c3ec4c098562)) (q (w 0x1f042ae8bae9817 0x17d41d18a9a975f 0x4840a443a38be2 0x21c0c34c0d81c6) (w 0x26343314c0f810a 0x304606384be931b 0x304e0f682af05dd 0x30560e581c70461)))) (q (q (q (w 0x17062e38c050b81 0x90e36c82430301 0xe12602c4290821 0x31c58ec4bf163a) (w 0x1aa6354863a982f 0x2e9a60cc08b0291 0x21c0a44c1b8b96 0x307e14982ee983b)) (q (w 0x210a31cc6a90c71 0xf9a354c4c70992 0x11cc3fc4c218656 0x11cc4064c239082) (w 0xf2c3e44c259256 0x309e54585f48f93 0x30a646a84c91051 0x6d2615c5bf0be1))) (q (q (w 0x8cc1188087038e 0x30be1bb83b2985b 0x21c04180850029 0x30ce07a8c1c9863) (w 0x5ec61ac40b1639 0x7bc09484b51866 0xb640034c3783e2 0xf2428b4c3985aa)) (q (w 0x30f60a282f29877 0x306261fc28105e1 0x2a7c61f4c19975a 0x20c426a892c987f) (w 0x18744af4c418d52 0x1fdc30e87f292bf 0x311631686849887 0x230a4c5c98b16d5)))))) (q (q (q (q (q (w 0x192c4614c478a46 0x312e1d285ce9893 0x3136343868503e2 0x1692627c1f11729) (w 0x19145c74c5183e2 0x29ae6208a6a971f 0x18640f886450a59 0x4c4fc80c51736)) (q (w 0x27e6325885c8a5b 0x1a1a620c5a910bd 0xa6c625c6851896 0x12c62588c0498a7) (w 0x125a602c6190c8e 0x69c5bf4c5588e6 0x20403e870896ff 0xf6c1f0833080fb))) (q (q (w 0xac018823487b7 0x27cc50e84fa87c3 0x13de21884f70742 0x6f414683930f6d) (w 0x19ec33c85dd0412 0x30820dec6930bbe 0xcdc3af47b7864e 0x8d402c81fc9843)) (q (w 0x72c0e38189182a 0x177e2ae85de98af 0x96612c825f1805 0x97e34284f70d11) (w 0x13de2838377110d 0xc2a443c05f025d 0x316e2fa8c598cd6 0x19ba62ec7cd153d)))) (q (q (q (w 0x179c2488c5f85aa 0x2152630c85b10a2 0x2d4c0b684eb139e 0xb54337845b08fa) (w 0x18fc429886310ba 0x216c42886410c7a 0x273e28580e90c6a 0x215c4f9849318bd)) (q (w 0x318462d85e9139e 0xe942d385bf10be 0x214431a86bb115a 0xb64185449390b6) (w 0x273e545851e915b 0x124c601825d1159 0x316e2df86848927 0x229a62fc6431095))) (q (q (w 0x2152630cb5b1482 0xf8c1984c6386ee 0x319e08f84b898cb 0x22123b3c7670a95) (w 0x163a442c6930b52 0x131c42a4c6983be 0x31b64f1822498d7 0x2f7a411c4691045)) (q (w 0x1a644b74c6f8f1a 0x2d12524ca49127a 0x2dc24d2c523134a 0x5744854c7187ee) (w 0x2324234880298e7 0x1ffc234871a98eb 0x118c234880e98ef 0x206c232893a98f3))))) (q (q (q (q (w 0x11cc4054c7b98f2 0x11cc3fd4c7d9216 0x320619b854e98ff 0xfa2641ca6717bd) (w 0xfa628f83270656 0x3216091812702f1 0x321e63d8c7d1231 0x2052644c37712c5)) (q (w 0x24e2645c93508ca 0xc2a646c81908ca 0x1641184c8f848a 0x219423188529923) (w 0x26fa649c6430c9e 0x274264ac2bb04ce 0x324411a49d183e6 0x97412b8c029923))) (q (q (w 0x32661f28bd8992f 0x326e16c82d51805 0x181a64ec64510c5 0x2d9e1fb8b6b16ce) (w 0x327e0e781c90469 0x217a650c5770745 0x21452f4ca382ba 0x130425c8a6a94bf)) (q (w 0x88c0ea85a0994b 0x32a631b8330994f 0x1c82298c31b0a61 0x14ec39247218a76) (w 0x14be29d852e8e4b 0x20022dec2170b79 0x31460048018632 0x174629f85d09803)))) (q (q (q (w 0x271a63ccc7918f9 0x443c949c78d26 0x2c963488b248f27 0x306a5b5c50516d5) (w 0x141c1c54c1b8322 0x123e283848e8717 0x2d4263ec0e90031 0x1a6c59f4b518a06)) (q (w 0x17060c785c0967f 0x1002655c9fb1651 0x1a6c45144018622 0x1ca628387289147) (w 0x138a36dc1730db5 0x62465044e3865e 0x10de34b84369943 0x2cd258fc691163d))) (q (q (w 0x14dc50c4b358d2e 0x1ef618f87bc9433 0x2e42440c5071101 0x1a6c24b4b918a0a) (w 0x2dc62828b70892f 0x1ee2455c5351155 0x1a6462a47b98a6a 0x1f1e4fd87c698ab)) (q (w 0x23a5f2c50317c9 0x3ea046c08d0006 0xe0a047c0f7000a 0x3de2ce859f00c2) (w 0x263a07dc1950f25 0x140c5f647938a02 0x2cfe2818b3e931f 0x11213dc27b0a59))))))) (q (q (q (q (q (q (w 0x6445d340458d2e 0x1ec628387b08a5b 0x29123dec3250f79 0x14244354a458a0a) (w 0x2e9e2828c7090d7 0x158a5f6c5091329 0x8542e745638d2e 0xf2403a83b898e3)) (q (w 0x1bf2656c501066e 0xc2a657c5570c26 0x183402a4cb194e6 0x17c259838680ab) (w 0x235e46b8bf8870f 0x2fe60018005025d 0x8ca659c4c10971 0x4543d74cb5828a))) (q (q (w 0x148c2a64cb78992 0x32ee165830a9973 0x1f5a65ec3c90fed 0x8540fe4cbf8792) (w 0x2fda660c2311922 0xc9454d4cc39976 0x33163b181769537 0x331e29e853f0be1)) (q (w 0x3062664c64d0a59 0x332e00280130016 0x6ae0d581a514c1 0x15fa666c0890469) (w 0x1744c9457f9536 0x333e1b8898e9537 0x215c668c16b0fb1 0x33561e383cb19a7)))) (q (q (q (w 0x335e4ad855d12dd 0x282266cc4c90fcd 0x2826193832b0852 0x7da66dc0630139) (w 0x7de2cf859d00c2 0xe601c80730135 0x2e42641cc830f65 0x193442e4b9187ee)) (q (w 0x337e17f8b2499bb 0x174e2cf8b9f0ba5 0x2e7e4ab855d12d5 0x2fd400680111765) (w 0x33861228249032a 0x2fd400680110e15 0x1c6a5fac249048a 0x2534003800d0022))) (q (q (w 0x24745b5890a99c7 0x187448d4ce59272 0x12cc2ce4ce7922e 0xe9c0354ce98b7e) (w 0xe9e02b82f280d7 0xbc2675c0bd05e1 0x33b60c78a630f9a 0x1405e81b30569)) (q (w 0x33c626f868899df 0x1a22679c25d0e01 0xfdc3004cf58b96 0x32e065829099ef) (w 0x13543ec8161103d 0x18e44c342918792 0x15745ef4cf98b96 0xc0e181818099f7))))) (q (q (q (q (w 0x25344a4861d12a1 0x241c30e8bee92a3 0x1c00680110e36 0x19c10d495192a2) (w 0x33fe0f8859e99fb 0x1c006801102fd 0x9cc07d4d018a76 0x25a430e89649a07)) (q (w 0x298c114830a9a0b 0x342630e88c89a0f 0xb64685c2490615 0xbcc02f81309a1b) (w 0x2e6c3ee4d0f9736 0x157433047dd85de 0x4ac60882f09a23 0x344e0f88bfa9823))) (q (q (w 0xc6c18b83210da5 0x345608f84ba8da7 0x314a13cc27905dd 0x30043434c53831e) (w 0x146c24d46118c22 0x7b413c85c08937 0x345e2348b6a84f3 0x312c6038b690c75)) (q (w 0x34661eb899096d3 0x301a68dc4b31a1d 0x167a68ecb69042e 0x1f6268fc5d3042e) (w 0x302c2f24d218482 0x15fe2bf83a29817 0x32ca691c371097d 0x2d845924cb387da)))) (q (q (q (w 0x9245cc4b258d22 0x3496095899296c3 0xb0423480db15a9 0x349e13782a895ab) (w 0x204400680110ffd 0x1cba694c811000e 0x2504008800d000e 0x34ae0f38b9a9283)) (q (w 0x34b6008800702f5 0x1d42a8897d0449 0x276c0cf8523066e 0x18f4320870b0e1e) (w 0x23e4321863f10de 0x3c00482390b7e 0x54342889b0026 0x1c3e004800f0026))) (q (q (w 0x148c110877918d1 0x2fbc38581df033e 0x1c46b8941093e 0xa14067829d001a) (w 0x77c5db89c8850b 0xa7405d8b1c9137 0x48c60c81230016 0xa14002800b0022)) (q (w 0x2f3a142c42d0032 0x4a40fd800b00c2 0x13ec0b682851616 0x124a142c42d01d2) (w 0x12343438285029e 0x18f4320864308fa 0x17242f4866f0c7e 0x1a1429f85a70b7e)))))) (q (q (q (q (q (w 0x8e456f8a3b0e1e 0xa16185825704c2 0x12363018a6d0441 0x1c2c1378523033e) (w 0x77c321863f093e 0x2a044a082ef13da 0x1c4458bef02f6 0x3ec0ca8011001a)) (q (w 0x150431686351a02 0x2b7c51d82850c36 0xa1618582570472 0x154415684430c0d) (w 0x222e29189228e1f 0x2e824bec3771239 0x224446b8c69033e 0x36c5bd852305de))) (q (q (w 0x21e40bc870b02f6 0x127c694819517de 0x3ec00880071282 0x169c2df85cb001a) (w 0xb4416a82b70a7e 0x18f414282d905b6 0x19a4342863f0c82 0x2aec1534179850a)) (q (w 0x9bc291819f18d2 0xe4420e8996850b 0x180c1a881bf0ada 0x15342a885930c0e) (w 0x148c0ef82850442 0x1bc458689a30912 0x9bc15386ed1562 0x2884288449f833e)))) (q (q (q (w 0x224606d846516d6 0x269a4cbc1ff19f9 0x132443d4a6d8d32 0x27aa55dc71513d6) (w 0x2e860068011000e 0x8ca5dbc6991339 0x2f3e001802d03fa 0x30ba67ec115103d)) (q (w 0x141c3d44c2f8a0e 0x34be5e781b48f53 0x2e82698c00d0029 0x1c3854ba19262) (w 0x34ce49f800d0022 0xeda5f7c01117dd 0x1a3a69ac22313c6 0x1a4c5a24bc7978e))) (q (q (w 0x88402482049a6f 0x9b41564205844a 0x2d946724d398156 0x34f603a87e89a77) (w 0x254a5e0c3f71781 0xee41db833706ee 0x2e060418b809a7f 0x350634983cb0fb5)) (q (w 0x24226a1c1a70469 0x1b626a2c91306ee 0x133438b4d47899a 0xe042d24d4989a2) (w 0x2d3e2378b4e9a97 0x1a9a6a3c4d11a8d 0x19826a6c2bf0576 0xf1c4854d4f99ce))))) (q (q (q (q (w 0x354e0d689da9aa3 0x20ba6aacb0d0b1d 0x353438b4d5782be 0x16a46aa8d369ab3) (w 0x2a162ad8a849ab7 0x357626a83c9134d 0x16242554d5f905e 0x1bec3f245898cfe)) (q (w 0x358616b88788df7 0x242c1eb84d5134d 0x321c68c4d6381d2 0x1a4c6b14d199216) (w 0x35960a7882e9ac7 0x321c5904d679ac6 0x20bc34a8d5c9ad3 0x53c074890b0fca))) (q (q (w 0x3576429815d02b2 0x30aa6b5c2931475 0x14742f94d6d8ae6 0x2e5e0168b969adf) (w 0x18aa171c2e3137d 0x186c395441d883a 0x15d4613472b8972 0x35c608c8b6e8aeb)) (q (w 0x1a1a6b9c3d70bc5 0x43458a8a790e56 0x1a1a395c2e713e2 0x9bc1734b158c5a) (w 0x35de17d86a09aeb 0x186c0aa83af1a31 0x3a448c86970d0e 0x13045364d798fca)))) (q (q (q (w 0x3a448583d71af2 0x94448a824f0fca 0x22e4429815d1232 0x1a1a6bccd5d1236) (w 0x30ac62b4d7b8536 0x1bbc68c4d7d83a6 0xc2a68ccd7d122a 0x346416e4d7f9af6)) (q (w 0x5640aa83af0fca 0x1a644298d7f0616 0x246c45c80e91216 0x34666bc89191aba) (w 0x214a6bcc6971a21 0x346668c8d8182ba 0x1a6442981551ad1 0x130448c80e91216))) (q (q (w 0x21e268ccd811a32 0x35a612482450d76 0x269a6c1c3d7134d 0x90c04e4d858992) (w 0x11b4269813705ee 0x1cac08186b908e2 0x26fc5a2899d134e 0x1a6c43b890d11ca)) (q (w 0x5e448a83d7105e 0x80458a891704de 0xb543f288791016 0x34340a78155056e) (w 0x242c429830b02b2 0x34646b488b901d2 0x36044688d5d1236 0x13b))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(17,63145348290971402350547985950191345693),(28,10035389090458142646279),(30,1058466873409224843),(34,114852565094406983399596124),(42,136355885252787),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(53,1067447680156934282),(62,788216806007513231),(70,95668115996815),(71,963870386419859607),(78,8117531265019256627286),(90,130869245464505973024653331),(101,1072091135083769661873400815641),(114,995415927796752562),(116,1835103),(118,1103515515208163498),(123,1062978719844090060),(125,1026919683100868776),(183,80273610948643),(184,130307833028746),(187,194621209395299),(188,16980582641),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(209,13429788193594314162220),(213,614091105974070521880817033383),(215,819750800968704134),(216,1035927981531660455),(217,1035923583082487942),(218,1035927981128999046),(220,1504253958830006342),(222,34714767393885933500583382057903757640672481845282),(240,2170465435547780508135207559380998),(242,10994520702001000833034),(251,8707921672960638042284),(252,1053944579064430763),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(258,3367548648892260790728930442054176270729756678),(262,132505110978665),(263,18112759891526742782501742838389424141),(300,1085466478122352785),(303,9335115476167445512386),(316,9335169523209788121261),(317,1099011912291967123),(318,1121520017039089872),(319,1089973376620331187),(320,1089971177462849682),(321,1089973376486105234),(322,284758853980834193189330411567),(328,711637467111596113),(337,6937420966373282454330931436748870),(369,316941062064586814320378339350),(371,4722789854223926706202),(380,11585118260682304167978),(385,1000293334364073782189368819741),(398,14794739153262386675778),(415,827042477460491792596444201032),(418,126458200129735),(419,117661167575174),(420,126457260597382),(426,13208332681419164295238),(429,12987084350772745060440),(434,76473745654662473696542925),(436,1089988771796639923),(437,454634856505791657618867499522093308493890),(444,8296332500252484392701897606357010),(446,132506721845329),(449,119860459298954),(450,128656552321162),(451,1053963822531436699),(452,128657491845258),(453,12322906983029065572432),(460,990912328639324365),(465,9298244509318241452204),(467,102815746875531),(471,9150548918297141125175),(480,129758143275051),(482,14647165200672710262850),(493,8412728724089973784721),(496,96768768532615),(500,8855450586257519452304),(501,8264825944947636494359),(503,13761568335255637671942),(508,576522881220722776),(511,12470404365078758055954),(512,282280555275775397087943393298),(513,916177787583101432530488442964),(516,1094495120404332698),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(525,1085496717980950733),(526,13724936103172250427444),(530,127243722573444371188432916),(538,4722789871818260496410),(539,4464634545523806421080),(544,3187027),(551,537330963343554408828233695367),(552,38689205292383034577305622),(555,1121528814205984976),(573,8412728726839155589314),(574,9187505488733100589209),(575,8412692696941886718105),(577,139104596926637),(579,1507377),(580,3481903),(582,287236849347309189185243791398),(583,12618090917005437370455),(584,1026942225639678146),(585,1139547611097039006),(586,8412728726838417309849),(587,34156139337734042256015377),(588,1117015867454570701),(589,1117014218187128984),(591,163354646046384696539016463816118745096239),(600,995413179554291858),(602,14698438810),(625,139102919499930),(626,68916852301775236653883546),(628,9298240006267967611082),(631,8412728729037172129949),(633,986403780672577695),(635,576519582283071502),(636,13318999609771288756258),(652,36574286124867379909812249),(658,194620672491619),(659,194621209362531),(660,13872496542762679066649),(661,76473450479740094625972418),(662,9150670557827942441133),(663,1859799),(664,16242262243),(687,596758131887771846590951170242),(689,4103505916690493054526937070523963172245274690),(693,13282160193960348811304),(694,13282196226605859799080),(698,616566985757479882396976824496),(701,1117027414004408500),(702,1080992019110232232),(703,5111781311226231937892171847663784),(704,1117024664621220008),(708,517286689427102108695301729244003095109658),(714,130307229155533),(721,74055672631994578025996458),(727,8929215044004330766538),(729,8929282601297611768013),(732,626470506330048875623198916802),(733,139104396075228),(734,130307833077937),(736,1139547061408850093),(743,1080994218401956012),(744,1135037413930541228),(745,9298240006267967209642),(751,111225898316026438285582384),(773,136355885244596),(776,9335169527059689398427),(786,13208413754460270772294),(787,14020088512500382261301),(788,13724936101522781667380),(789,13724936103172250435636),(796,1117027414004564148),(797,1117027414004367540),(810,13577380161131920498736),(812,14161502355),(814,911162559004888571988586995760),(822,104575551798932480008347677),(839,28992077918),(846,14351864145614343323654),(847,1053943479552794762),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1134992874514653275),(853,12618036868861905264662),(854,1103514963975757970),(855,1058448728581857422),(856,3547451),(857,11585073225236054728730),(858,3350793),(861,139104932823221),(862,3547409),(863,14499591230488700059682),(865,3318039),(866,3514649),(867,3547421),(868,14794739135668052885538),(869,14499591248083033849922),(870,2028384577127457100133599765872650),(871,8633918497494803005611),(872,986391133402873998),(873,1135039063264878779),(874,3318099),(876,14942313105852063088706),(877,163425616307353245215308726278),(878,3383599),(881,4722789847075960176654),(883,316946806048744545341571121166),(884,3350841),(885,13355929156954310008879),(887,16980344949),(890,3547447),(892,3350845),(893,61148828598326733016084066016172884016),(894,16242229475),(895,13023977843318680387640),(896,12282364073),(897,1035929631336022183),(899,80273610948709),(900,86871217619078),(901,1035908187906162790),(902,4722789854223926640666),(903,61484056675248051194533220460253298726),(904,1058469622188753101),(905,1080944184179867760),(906,702641815480746012),(907,15052993570294320398402),(909,1116972981198831736),(910,13577871088677286715472),(911,129205167038618),(912,2040035),(914,1859767),(915,13872496542763753201752),(916,4722884453457749278807),(919,1053922586415644778),(920,125903880405126),(921,12987016787982040104977),(923,102816283877533),(925,316941969902780279295553617942),(929,3383643),(930,2332704912893443004169322554933270),(933,3514715),(935,15705358563),(937,24764219486),(940,2941263),(941,68725987041368),(943,7302553858654636807934968194465862),(946,8670987639222433071242),(947,35063091988392191936053318),(948,247615514018863101733507317766),(949,122408203798455938494070850),(954,139104395952333),(955,1661887643309064234),(956,2973999),(958,264948790558054204299589271594),(963,8634067138824306376842),(964,13466573562360965169186),(965,5111781311226121239412233716981960),(968,599229175598864247485581377675),(969,12618009843415447429145),(972,1396207697464320022),(973,2028466291749516060052333485178886),(974,35063092006408789468790858),(980,1558304301049856026),(983,316947410253454002462005059610),(984,576519582350270546),(987,123159598211216),(988,2454431560583041301546289728946210),(990,76473487400253688167137481),(991,8892375605098747134086),(993,1139544312227045589),(995,73148646153823890047664332),(996,299615645461932319828600889361),(997,64683360916870705436606478),(998,1053937981860438171),(999,65893357053015609914392722),(1000,132502963200081),(1001,116011027546259),(1005,38690238422652149052342320),(1006,1121499123767738538),(1023,684627416971264024),(1024,116009685147786),(1041,316949224343168704206558650393),(1042,130306826453197),(1059,614086269680433218555695661215),(1076,648596970684858415),(1077,34760417753075723381850126),(1079,819735405792378934),(1080,16980344941),(1082,626472622171585122908373622984),(1084,963869287847886934),(1085,981864992377716826),(1087,16980541549),(1088,34760417753075723381850138),(1089,9298244509318241714379),(1090,4612194984016132948048),(1091,7490215850328657715346),(1093,8486484121854260568154),(1094,1441849),(1096,2332717293200714834256012706766873),(1097,1135006073687965820),(1099,1089973926376145066),(1101,32644945066125572801159182),(1103,1058448728716075162),(1105,13577366650333239771233),(1106,114852675792881974466011165),(1107,12765628835850359627802),(1108,12987084341976450695185),(1109,2535600816102142132265419658395682),(1110,16711549097),(1112,1058448728715903115),(1131,837768498281513018),(1144,4650209049288385189583074884517069763633700946),(1150,129207784521837),(1151,132502963167313),(1155,1134987379708313724),(1184,1053941280395296874),(1192,76171477310752275358351477),(1199,8929278042715825545322),(1208,8264925050529462878257),(1209,1504264404458881094),(1210,196819561537603),(1211,4722888963654916227154),(1212,3383655),(1213,16624574910307145563291670),(1214,1008926170479853643),(1215,9150621011627119288416),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,3449209),(1219,139104597450925),(1220,3088753),(1221,2596433184796368979650289248952342),(1222,316949224343182218854402818104),(1223,1504264404458881038),(1224,316949224343182218854134317112),(1225,7158129430352400441490),(1226,27717009502),(1227,39216972464638030314626379749688213642),(1228,4722911482202540408888),(1229,23690477662),(1230,576514084926324816),(1231,8855473062466563088465),(1232,1080950781651984465),(1233,3481959),(1234,38689869460746878073749542),(1235,576514084926357584),(1236,15200693644017212915768),(1237,3088695),(1238,129205167079599),(1239,1544798451580813394),(1240,2271899778577775247328590166507564),(1241,3514641),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,316946806196318497931247566862),(1245,8855419025868775497821),(1246,28723642462),(1247,4722789852024635015190),(1248,1058439931279917102),(1249,15839617219),(1250,1630361895557636173),(1251,13577366650333239574576),(1252,11142315338119512449038),(1253,91280762353413126405619726),(1254,8965991420966902775942),(1255,72846193360509896266252482),(1256,1062978716488294539),(1257,139104596893867),(1258,1139543212648366288),(1259,1139543212648317130),(1260,1139513522478481561),(1261,963850593868234838),(1262,3514721),(1263,3481935),(1264,3514703),(1265,2744623),(1266,3449143),(1267,2892123),(1268,3416379),(1269,1008886590141939808),(1270,837749804301860922),(1271,2028448957264014187371642338213922),(1272,28186771550),(1273,9335079445721964413122),(1274,3449191),(1275,14362591327),(1276,14429700198),(1277,14765744323),(1278,3383607),(1279,2810167),(1280,16980418780),(1281,3449175),(1282,3383639),(1283,3088727),(1284,8855450584058294853776),(1285,2028448957264014187361744988487686),(1286,7896026205551691227270),(1287,309521584070648513799190675530),(1288,38689426680315922522431502),(1289,3547439),(1290,1950085030084919310),(1291,990912328102273183),(1292,2535581007851665260734022372622370),(1293,139104060448981),(1294,9335079443522806939842),(1295,9150593984536427307062),(1296,2892119),(1297,13651153631026661310546),(1298,3416445),(1299,1135006074023149614),(1300,14315123807345938333762),(1301,842274846687830140),(1302,2072805),(1303,67706745750898610778406958),(1304,842260551895662682),(1305,1058448728581857446),(1306,788217356300238987),(1307,842269348257251467),(1308,1062978718233223343),(1309,16174743727),(1310,3383631),(1311,2892111),(1312,3416411),(1313,2842967),(1314,34760011924706101771681818),(1315,138549069357177),(1316,138555109933185),(1317,136354475524225),(1318,136355549806721),(1319,1117015865105063990),(1320,15385651980962586591324),(1321,13208413754460270542886),(1322,13651730146204790308914),(1323,1053929181941653603),(1324,1089999763288154211),(1325,8634085096041432768608),(1326,1117019166458519654),(1327,842269899086880907),(1328,74962293209726508034556072),(1329,102816619602090),(1330,132505715417264),(1331,3481969),(1332,139104530170037),(1333,1135030266030686301),(1334,544988887534764112),(1335,3383659),(1336,120960977616923),(1337,1116994424628682904),(1338,8264834962592855679027),(1339,972895727079022663),(1340,3449203),(1341,1008924522420543584),(1342,8412728729038447247554),(1343,1135043456143368307),(1344,1139543212648317098),(1345,3383667),(1346,132502963200105),(1347,76171219020309195453202601),(1348,74962293209726508034818248),(1349,8892357587952331268290),(1350,120960977616971),(1351,118761685803158),(1352,8486484158686758821927),(1353,113643749955257344492765209),(1354,102815746965555),(1355,15200693644016407478328),(1356,4722789854223926706218),(1357,7158129430351393734795),(1358,7651246166),(1359,102816753819802),(1360,316950433453554850310979813432),(1361,16926990841658739207225358),(1362,1400645325454360590),(1363,1085496718383251629),(1364,16616688732438838669006218255830958086),(1365,2028404384168011861222355525255174),(1366,1058442130840731787),(1367,12549775387),(1368,3416435),(1369,1914089222441615402),(1370,1860050425496748082),(1371,3416427),(1372,1860085060180271202),(1373,67707889381477186628796509),(1374,16979501149),(1375,711652312128888887),(1376,129207784038539),(1377,9150593954294085918775),(1378,15033639008),(1379,15033171992),(1380,1117015865104793657),(1381,8053899350),(1382,8053997654),(1383,1085497268072218825),(1384,132506722107567),(1385,13651153631026661179442),(1386,38690090808156164995727385),(1387,8633913992245169733770),(1388,1914056233065988110),(1389,9298167940976341516444),(1390,1044962122311188519),(1391,16174743721),(1392,9150422825756194070571),(1393,76171219020335037466517712),(1394,132506990731433),(1395,13651108582383788974135),(1396,11585073224686030372890),(1397,11142297321521912561678),(1398,87421510336535),(1399,8855486591412219510928),(1400,13208332681418425950255),(1401,287236849347507371761057022026),(1402,114852675792886373586575389),(1403,16980476021),(1404,129207784136843),(1405,8892393616199057277072),(1406,123155973406744),(1407,123153356161078),(1408,819708464468508697),(1409,1062978719844114637),(1410,139104597401773),(1411,76472970792326687528386754),(1412,986391134678106271),(1413,120409073991839),(1414,3481963),(1415,96218677321870),(1416,819734303528853558),(1417,132505110683753),(1418,139104933011676),(1419,13651153627726985224245),(1420,316946806048821131826755403793),(1421,139104597319899),(1422,1053962723422060682),(1423,4612231017210527285304),(1424,576514084926357592),(1425,76473708761182573084483798),(1426,4612231017210527318076),(1427,8265136760399987286172),(1428,8634067138824709439682),(1429,120409074057375),(1430,71032767710572707816292511),(1431,139104530301109),(1432,13356005721448725102666),(1433,13208413748962376736809),(1434,113652604392412726822567977),(1435,114852675792886373922201660),(1436,134702725243050),(1437,114852675792886373922201692),(1438,93696068076206599713513494),(1439,193521630584924),(1440,1950160347168391206),(1441,1544765462205054998),(1442,28455207006),(1443,132506990485680),(1444,15200693646216236204092),(1445,13208337187768711651403),(1446,1657386792527921249),(1447,12987084355170791571529),(1448,508966138500882520),(1449,132506722107537),(1450,995365892903387224),(1451,106390195037559124554080336),(1452,38690090763120168722120729),(1453,27918336094),(1454,4722929486155689426973),(1455,15200693644017212915800),(1456,127005338452137),(1457,4722929496601989464156),(1458,3514711),(1459,284755831186615783449415794710),(1460,76473708765688922161709228),(1461,12618090910408166268950),(1462,120960977551507),(1463,4722789853673566847002),(1464,27808651550416138681237526),(1465,2974031),(1466,120409073991837),(1467,1950089428668301334),(1468,596757225045801650684908077250),(1469,132502896591014),(1470,1049465718582927530),(1471,792729753027223687),(1472,1085463728873529489),(1473,129205167055002),(1474,1085463729074946190),(1475,70729023428980979902234762),(1476,1504313882280771598),(1477,995414826875093046),(1478,1630361895557619754),(1479,5030641769895663112414069523923122),(1480,34759975017706604842237978),(1481,133603213615274),(1482,1058470171877130378),(1483,1049465169229701263),(1484,1040428282691272873),(1485,12550750355),(1486,11142342353119804006414),(1487,9150675058121249792105),(1488,1008905284121591904),(1489,1103514961828012178),(1490,13577871061738244931632),(1491,34760011924705551143452694),(1492,1950085030084952078),(1493,896344759033901351275193958474),(1494,873796744135131270),(1495,115154907229775632706363448),(1496,102816082509963),(1497,7158124910807975280774),(1498,8634085135073625366571),(1499,544988887534731344),(1500,32644945066119525420056590),(1501,7895855044022946676817),(1502,9335151502766045298844),(1503,13651113095330943262802),(1504,111829918476942290041921591),(1505,6288294749438710112992674367979542),(1506,1878064824006098994),(1507,4722789847626051567654),(1508,11437499272096421175334),(1509,16174743725),(1510,1360113478899384337),(1511,70729023428980979902242951),(1512,986404327542382734),(1513,963870386017198219),(1514,1089992620221554834),(1515,8486511180284925698087),(1516,86871082655759),(1517,12322888963682485272590),(1518,569517102982069618609310728327),(1519,13577380161131920097297),(1520,1008885488952279121),(1521,623994321104969209628485992536),(1522,193521630584920),(1523,106390195055573523063570461),(1524,1085496717980573866),(1525,13577366650333306880080),(1526,27717009495),(1527,8929251051358054056050),(1528,16980475997),(1529,16979435613),(1530,8486529193589360418918),(1531,8412526042313250930856),(1532,837756402579759239),(1533,873801143859667114),(1534,873801143859667117),(1535,126454441107527),(1536,133055739748507),(1537,98967590600862),(1538,73753441132047226266411154),(1539,1139547061408858292),(1540,833266548190077098),(1541,111227005224261898960961584),(1542,842260551761551502),(1543,7158151948349799022735),(1544,120410080764051),(1545,1058448729185902765),(1546,101716571013289),(1547,8634062613231090950282),(1548,480374841093338395980164317318),(1549,9335169526511208620205),(1550,788217356300238983),(1551,102816753819818),(1552,7302553858654636807934968194588744),(1553,9150287705671201398812),(1554,9150566928848098377817),(1555,72846340947976033335263408),(1556,8264979100320718872634),(1557,1139543212648366256),(1558,69520060742900351029821599),(1559,1504261105521393734),(1560,788217355763310608),(1561,968370137823658119),(1562,8634062633022300250250),(1563,8080642281020750913695),(1564,1121521663957368967),(1565,12987084341976450662417),(1566,102815747006607),(1567,8929066406522781909138),(1568,1053929182612824173),(1569,9298248963432396005392),(1570,139104933011692),(1571,8486321992267675230262),(1572,118209714634806),(1573,1139544862251368620),(1574,76473561182699992212930731),(1575,8670987648018593210506),(1576,1058470170803527855),(1577,1139542662825058485),(1578,299615645646399760565159534609),(1579,1053944579802652841),(1580,16712016048),(1581,139104597450987),(1582,70729060363004822636822699),(1583,16711401526),(1584,4722848419712995123226),(1585,119857371504715),(1586,72846193301957052991029393),(1587,990912328639144093),(1588,13355929156955920621615),(1589,981871588574765149),(1590,1508732266602610702),(1591,15200693639618360639505),(1592,1080994218401956011),(1593,117658415267926),(1594,9150404799260976144438),(1595,74959009283906837427200087),(1596,1008923974476701785),(1597,1117015863091470423),(1598,15033810990),(1599,711652312129216601),(1600,1612345848116207654),(1601,13909421554458692026385),(1602,8080547694432385982598),(1603,1117015867252736089),(1604,1135035757280059467),(1605,8634085116382599127127),(1606,8929233021562488823895),(1607,12349464749),(1608,96768768655499),(1609,100615917936729),(1610,38690090763104775559356438),(1611,132503232192670),(1612,8892344068353730928655),(1613,136901614207134),(1614,15503442034),(1615,128104850071694),(1616,9298280541963685331113),(1617,15705317482),(1618,9298167934925336166493),(1619,91282607302564259926761486),(1620,76473598022154291630325941),(1621,1053963273782313164),(1622,12322888965331752443921),(1623,15235178663),(1624,1116992774958588056),(1625,120406858768467),(1626,792729753094447259),(1627,316947410253449497213042909213),(1628,13208386729564038815782),(1629,12282405040),(1630,1134986279256858705),(1631,702640713217220636),(1632,8744810635517526139046),(1633,8412539553112133042344),(1634,224308023345251),(1635,16175112368),(1636,9150670557824788324525),(1637,6604718092144692322448),(1638,53199193171153891257041030),(1639,1504313883556061198),(1640,15100788752),(1641,10603986960),(1642,10604126289),(1643,9298276032309361516649),(1644,8043428987816261165072),(1645,24846642980786600741089406530492738447876611440646),(1646,12282216550),(1647,114852565094406981989916701),(1648,1026919682966675598),(1649,1116991675178483832),(1650,846824135148410040490903928854),(1651,9298249001915302977622),(1652,76473450479738995382902939),(1653,102816283811987),(1654,8633918500243850543278),(1655,569508035411287266775788642451),(1656,139104060448987),(1657,16174735529),(1658,139104395952301),(1659,13651113095330339184727),(1660,9335169527061702672557),(1661,111225898316026437949587473),(1662,711654509138894875),(1663,1062978719843836079),(1664,124806650757288),(1665,8412557571359201657000),(1666,9298249016208954138736),(1667,6899911046516270555303),(1668,9150404784419448447030),(1669,12349464745),(1670,16711540905),(1671,8043694749677467713692),(1672,113643749955257346237980728),(1673,1058452577610760367),(1674,990912328102273181),(1675,103367622207080622914215958),(1676,9150548933146991517782),(1677,66800641754068787391594651),(1678,76473708765688922161709233),(1679,9298240006267967250602),(1680,711647913545441327),(1681,120410617364555),(1682,66195846802871445708161179),(1683,11437499272096421175318),(1684,810742502202212376),(1685,102816082665619),(1686,68915929865476964667949194),(1687,4746653355894328173782950527434919),(1688,564555065922452710034360025104),(1689,1035926881885814886),(1690,28412708573288342992797710),(1691,233104854622302),(1692,11437247068317056983059),(1693,1062225701984066208323351543830),(1694,1008885487811026959),(1695,827014676889007141744320053262),(1696,4612194984015461482513),(1697,792729753027199111),(1698,1053962173934125131),(1699,122408351372412926619615298),(1700,123315045737123898500644930),(1701,1058470171944239243),(1702,123617129618052973334986786),(1703,7626810005900735780738608136896568),(1704,1008923971859169361),(1705,69823362077430136337154134),(1706,1914089222441812010),(1707,117658012532764),(1708,20106601885204116591857456178595725346),(1709,4612194984015730294826),(1710,14362320982),(1711,529885489644037214350328119313),(1712,7896039728446342111318),(1713,67707741667894863071518737),(1714,117658415185948),(1715,67707741821023849284288529),(1717,132503299317935),(1718,9335137998015349260457),(1719,1085497267669672112),(1720,38689094625413996025823243),(1721,111225898279994891748900881),(1722,38689869402176441069002778),(1723,960671695881713977011655163933),(1724,13872496542763753201720),(1725,139102986379445),(1726,76473450259040070633119913),(1727,139102986346672),(1728,15101247574),(1729,4722875442960161013777),(1730,4722803383716654219293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6c0ac8d830fc9 0x5e448a80e91216 0x274260885302ba 0x2766ae891b1a32) (w 0x15342a883510ad9 0x9b469c82e6826f 0x2442121c68f0dea 0xe9419842e78c8a)) (q (w 0x1f9235cc5f314ca 0x664153472b84c2 0x5dc2a64d19857e 0x20bc6438b5c9a73) (w 0x1a54074814f02aa 0x18f448d88531216 0xb940eb89b09abb 0x11c423683cf0cfe))) (q (q (w 0x2c844d387bb13d2 0x160c4ca8b5b1ac6 0x1a54074890d11ca 0x2a6233fc90b09aa) (w 0x19fc4054a9983be 0x53c0aa87e5105e 0x1a5454c891302b2 0x245c13780e91216)) (q (w 0x19fc17f8d648cff 0x227445c88d11aba 0x19fe429891b013a 0x2aa43528cc51665) (w 0x57433f4cc584da 0x30ac48a467f90a6 0x180c20e86069abb 0x1a8c0ee8d70883b)))) (q (q (q (w 0x181c30f80af07fe 0x1b545ad8ab10c06 0x164427588709ad3 0x13e08c804f1212) (w 0x8ec08cc1590fc9 0x239400e8853198a 0x35c60238877121a 0x202c6c1c15510a5)) (q (w 0xaac6c4c2c11b0f 0x8841138d711b17 0x35726b8c19f05d2 0x153c11c855b0aba) (w 0x9600e8025044a 0x245411282391855 0x15442ad855d0042 0x35343b181770a9a))) (q (q (w 0x75c66280250556 0x23944898d7103ba 0x5de0cf8877121a 0x434068814910a5) (w 0x89c6c5854f80da 0x2aaa662c1df05d2 0x7740eb82bb004a 0xb9468c82a7055a)) (q (w 0x67c43b890d11ca 0x941378176804b 0x1bd44fa8cc51226 0x27c412189e91426) (w 0x960cf8b5b0d1e 0x2f220bbc69905ce 0x188430142439b12 0x33163b081810a4a))))) (q (q (q (q (w 0x1a8c0878d6510a5 0x75c121819d198a 0x2a641728d1903ba 0x5dc48b826f0d66) (w 0x1a3c4f48ab10dea 0x2434472802516b6 0x227445c88d110ee 0x1a64074867f013a)) (q (w 0x214a012c90b1232 0x30aa037c06f0232 0x156c2ae891504ba 0x21e42df8b2e82ef) (w 0x5de2ae8177122a 0x5dc48a82571855 0x2aa20bbc55b0aba 0x2394155806f003a))) (q (q (w 0x1692121c877121a 0x153c48981d5199e 0x1acc54c82e5055a 0x18f448b86fd04de) (w 0x1a3c4f089e90dea 0x150c0cf89bd16b6 0x5e448a869b1172 0x194c07488d11596)) (q (w 0x19fc012809d113a 0x75c11040259216 0x11ac3144aa98412 0x1a8c33086650f4e) (w 0x74121806f037e 0x88411c888d0556 0x99c13682e1044e 0x17e4338887711ca)))) (q (q (q (w 0x261448589190d32 0x34e2037c19f1552 0x5de2fc858302ee 0x77c5b7854f044d) (w 0x35343b181771226 0x2aa403782a7055a 0x27c450986f513ea 0x243448c86990d1e)) (q (w 0x67c48580e910ee 0x9433f88d10c7a 0x1be04e889d1172 0x2f240bbc3af10a5) (w 0x246434c868f0dea 0x99e34d86548487 0x81437b80d30591 0x7413385610d92))) (q (q (w 0x121c146819f044a 0x2aa45e482ad056e 0x265450986f50f1a 0x5e448a869b0d1e) (w 0x245c13782430ca6 0x2434472819f00de 0x227445c88d110ee 0x242c074867f013a)) (q (w 0x90c54e401d804a 0x22e4074890b003a 0x13c417406f91a2 0xbec6ab404f8226) (w 0x1c140878306840b 0x81435086c90d3a 0x90e16082bb1016 0x384353828f0a51)))))) (q (q (q (q (q (w 0x1b0c6b485250ec6 0x2ac1118209198a 0x21dc48688e50a9e 0x1a3c5098b5b1562) (w 0x9bc5b789f1130a 0x187c1ff42678d32 0x180c3038115021e 0x1d8c3828525060e)) (q (w 0x33146a686c90daa 0x3254160880b040a 0x24342c1826705c6 0x2d6c558867110ee) (w 0x81634c826f16de 0x1a84147852901c1 0x434e82090d82 0x349c2a780ab1392))) (q (q (w 0x284c43b890d11ca 0x27c44c2868f0dea 0x244c02782430d32 0x24344728b6f040a) (w 0x2d6c55b867110ee 0x648b826f0d32 0x18143b186210d4d 0x33146b480af0a4a)) (q (w 0x26fa027cb5b1562 0x3314351804f02ee 0x40ef81dd03ae 0x664173891704de) (w 0x2d6c558806f033a 0x243447289190d32 0x227445c88d110ee 0x242c074867f013a)))) (q (q (q (w 0x244431f801d004a 0x16fc2f94001803a 0x9621686b8803b 0x13e30c80c51809) (w 0x1682000cd810001 0x3192037c211042e 0x77c172409d87ba 0x3161268d7c8157)) (q (w 0x181a070c29b0d09 0x32445c341778a46 0xdf2102c1a503bb 0x130434342438472) (w 0x9b603a87e484cf 0x17d2147c7890345 0x2164c57107c6 0x2adc63442e18c86))) (q (q (w 0xb9e2bc833085c7 0x210a183c3770dd5 0x88a1bec83f0c3a 0xfdc56943dd80ea) (w 0x15e63ad88ba8a9f 0x18164b784c71255 0x259a314c1e70745 0xef40534655967e)) (q (w 0x87c11a8018814f 0x87e11c806d032e 0x1fd233fc33715e1 0x1ae6454851308c6) (w 0x1b064208cbf16ad 0x13544b78cbd16ad 0x1fc235cc6b90d82 0x24da360c3c9078e))))) (q (q (q (q (w 0x15e446546c38d26 0x1b2606d87fa8af3 0x6560ca800d1a59 0x1b56008800d0261) (w 0x1bae3f885bf0fdd 0x1bde3f9849712c9 0xa0400581fb1735 0x67c19b89a48e0b)) (q (w 0x1d8e4a48bee8eb7 0x5c23c4c6c11339 0x1f9a0b8c0610b32 0x219a3d3c7f7098e) (w 0x15c09847f198d6 0x3ec0ca82f49153 0x134c26787169293 0x67c6368bda9553))) (q (q (w 0x2e1e51e8cac96af 0x2fbe29c85350cbd 0x301600180050261 0x30ae00380111a61) (w 0x2582632c29701f5 0x2a941564ae195c2 0x31ae4be8934954b 0xbc2636c19f1901)) (q (w 0x4438a4c8184ee 0x1c4a64ac00d000e 0x333e00680070022 0x22244a188fb13dd) (w 0x27be2d384569113 0x282a68cc3ed0979 0x8440ca4d2d87e2 0x34e60cf8cb89a63)))) (q (q (q (w 0x28b45b4825d01f5 0x1f946af891a9aaf 0x25740bc89609abb 0x118c4cc4d5f92c6) (w 0x35c60c78c4a9ad3 0x894690cd2110c1 0x2d7465f4d7d9426 0x25a26c4c99d197a)) (q (w 0x25726c5c69b0d2a 0x98a6c6c8dd03be 0x26e26c7c18b031e 0x2f7a4dcc1d50b4e) (w 0x358c3f24d9192fe 0xc5c1c081829b27 0x365e2918c689b2b 0x1c43d4d999072))) (q (q (w 0x2b926cdc011001a 0x9840b64d9d8b7e 0x25146674d9f8616 0x368619b8954999f) (w 0x2382490c9211b35 0x11cc3ea4d9b88e6 0x144c28a83c90fea 0x36960ca82ee9b47)) (q (w 0x32fa6d3ca2d1a06 0x30aa6d4c3c919b2 0x11cc4b74c2b8fd6 0x366c4024dab903a) (w 0x36b626a88409b37 0x145c28984c71979 0x25a426a883c9b5f 0x25161e389449b63))))))) (q (q (q (q (q (q (w 0x36ce6d184c71b55 0x36d640e84651235 0x36ba6d6cdad12dd 0xf1c4c14daf9b66) (w 0x36ce28585130a2a 0x1f9a6dbc4651025 0x46c1794db980ea 0x2464673867c9b77)) (q (w 0x63c67c4dbd9236 0x36fe2df81f699f3 0x19346e0ccf90dfa 0x16ec09e8d9e9b87) (w 0xbc40ca82cb19da 0x5e467c8d0305de 0x185c2744d9f945a 0xda230bc4bb097e))) (q (q (w 0x13ac63382f109c6 0x309461d4dc5823e 0x1e9e6d18daf0f4e 0x36c261dc32b0941) (w 0x1c9c41c4dc7878e 0x77c4b1437d86fa 0x190c48c4dc991c6 0x5843fa4dcb8c9e)) (q (w 0x267459083c91b5a 0x33b61398cec9b9b 0x2a5a6e7c3f9199d 0x33cc6cf4a97932a) (w 0x120e2418c4a9b3f 0x32aa6e8c55d152d 0x1a2431d85cd0856 0x30a44694dd38d0e)))) (q (q (q (w 0x26741488b209853 0xe8a148cc9310ce 0x62412e8dd58ae6 0x37661e388609baf) (w 0x217c52c887118d1 0x2174426821d1b86 0x177c2d386829bb7 0xb1436c8181047a)) (q (w 0x2a5c30d861f0c42 0x21842ae843707a6 0x2c8426083931bb6 0x2164422884f176e) (w 0x26543c684730522 0x19244318b5b156e 0x190c432864d10ba 0xe4e53f8436847b))) (q (q (w 0xf1c28b8bed0ea1 0x367c430864f10a6 0x3fc11e82910c92 0x8f6649821d0a16) (w 0x1792148c21704c5 0x2fb62ae83d70482 0x1926cfcbd90445 0x1964b2895d1a0a)) (q (w 0x2cda4afc5a912bd 0x256c4ab89530c3a 0x57c3fd495392aa 0x8f611e87fa92af) (w 0x1f641e48c93176d 0x8f4321886502ca 0x1d441ad8be2847b 0x16a45b1435b932a))))) (q (q (q (q (w 0x2f8e6d68b3e966f 0x26543a886b91ab9 0x325641b8c949927 0x16ba5c3cb870ea1) (w 0xdfe195837f09d2 0x33b42dd8ce90261 0xbc40ca8cef00ba 0x28b45e58d0305de)) (q (w 0x1fd46b9896689d3 0x97437e84e899d3 0x32fa274c30b0c9a 0x308a65fccbd09aa) (w 0x368c677cdab09aa 0x53c4ca87511b12 0x2e726aec23d0c86 0x119448a4b9d80ea))) (q (q (w 0xf5c41e4d73902e 0x322c4894d898fae 0x201423288d09917 0x1fe4232882e9bb7) (w 0x8f40ac8d5c9bbb 0x1fd26aec23d02aa 0xe6c1c34ddf80ea 0x1ae10c806a870f)) (q (w 0x2f6a10cc93f17e9 0x5e467c4bdb8a12 0x157e196855e97eb 0x2d3a05fc0bf19d5) (w 0x1a5457a45038a06 0x177e34b85de95eb 0x29825a7c69717d9 0x109c5044a61998e)))) (q (q (q (w 0x1b360b986cc9413 0x15d24d8c5371361 0x14dc1474575864e 0x139625a84e4851f) (w 0x2c624c8c6991321 0x141469f4b198d36 0x2246280889097db 0x1d6a27fc4ff1315)) (q (w 0x346c17945098a12 0x140628086b88eb7 0x140a2afc3210abd 0x141c45345038d32) (w 0x15d618f85748d73 0x2d9a453c2cb1a0d 0x1a4c3ed45058a0a 0x9666380248fb7))) (q (q (w 0xdfa4c5c1691589 0xf241db437f8836 0x33ae1e48bda96cf 0x3ea02dc05b0f21) (w 0x298c2cf82ef0a7e 0xabc6098da49a0f 0x1944aa4c13998e 0xcac3c3406592ce)) (q (w 0x1e1e58e84130852 0x259c48a8d051525 0x31543894d1b902e 0x34fe3ff80150e36) (w 0x1b0428b8ba90eb9 0x974159814900da 0xbc40ea82111a06 0x5646ae8a2d05e6)))))) (q (q (q (q (q (w 0x8f40aa8c870472 0x355c1774de18a16 0x33b4603821703f6 0x248c2ef89269bc7) (w 0x1d0c53384ab19d2 0x1d5e28987510eae 0x125c3f28b910fcd 0x1f5a3abc7571376)) (q (w 0x1d5a5c8c7e70992 0xdc2d2833306e2 0xad437b8d3f05da 0x301c0e281cd0b4e) (w 0x321c11c8d8f04c6 0x1bde37e810d0a16 0x1a141cd863709f5 0x16fc2dd81950b3a))) (q (q (w 0x1bf437b8a8104ba 0x5146f182790c9a 0x50c09481250242 0x28b4285821d1bc2) (w 0x8f40aa8159029e 0x9e63218d5d0616 0x336237bc2150329 0x26744dd8d8907ae)) (q (w 0x340c2e587579642 0x321c37b82ef1616 0xb3416582d1180e 0x53c0ac815504f2) (w 0x3574516823d0a16 0xb4607d8da484f3 0x235a66ccd8f1a39 0x21e43b18c95196e)))) (q (q (q (w 0xe845444cb79242 0x1a1421884fb064a 0x20ea674c1930d12 0x249241dc83f1b32) (w 0x132449189291b2e 0x30a45ad8ab71076 0x32dc67485a71642 0x87466c864d0a16)) (q (w 0x20fe5aa86889077 0x172459084c10f8d 0x97441d84e3107e 0x53c10e8cd91796) (w 0x8f40aa8c8702b2 0x9e46ae830b0a16 0x130431d8686907f 0x1d5c494cb2109c6))) (q (q (w 0x20fc6e18d8f0eaf 0x9e46ae821d0616 0x5546438159029e 0x2c6241fc50b047a) (w 0x148c3854b198aba 0x33e44948cb696ab 0x20fc16682cb0eae 0x5640a782791aba)) (q (w 0x142c11e8155190e 0x321c0ac87888eaf 0x8f441fc50b02aa 0x32ea614cadf1253) (w 0x5640a78cb71076 0x8f42858155190e 0x2f2c13c821d1b86 0x20ee6148d5d1252))))) (q (q (q (q (w 0x6cc2608a01000d 0x6ce14182b51642 0x287434387751951 0x18dc3e342838326) (w 0x2c8426086870eea 0x20ec091864d0366 0x50c2858155190e 0x8746e1823d0eae)) (q (w 0x35744948bcb04f2 0x1bbc6b441239852 0x130467c8ce310f2 0xadc16682cb1642) (w 0x55464389290246 0x48e6ae823d0a16 0x48a0d9cd8f1975 0x8440fd41238c86))) (q (q (w 0x48e3248122847b 0x1f9c4958b4f124d 0x193c09142799246 0x1d5e2d489348247) (w 0x24ec4bf8c830cbd 0x8744b887e90c9a 0x56449d893d0c3a 0x5544858c7b1272)) (q (w 0x48c49b815d0246 0x21aa41dc64902ba 0x1112435c91d12fa 0x2c02d4929935e) (w 0x16e49483ed163a 0x23c65208ab111e1 0x29ac4be83f70ef9 0x7540308791123a)))) (q (q (q (w 0x3bc15989eb05ea 0x148c485814301e6 0x1df649c864d1266 0x29ac1fb897d15e5) (w 0x24f430e890b123a 0x16a494c9390a46 0x24a409486d1066e 0x242c49a85230efa)) (q (w 0x24cc49e89390c3a 0x22c44f5405b8c9a 0x50c07980ef0566 0x197c2a2860081df) (w 0x29143a3898514f2 0x340a079c3f70952 0x1c7c17882af15be 0x247453580f3021a))) (q (q (w 0x24cc49e861d1262 0x294439140f38c9a 0xc9c3db83bb1512 0x12e425f84fd06e2) (w 0x277c5c442af994a 0x111421487390976 0x1415783ed0826 0x1b4560808b066e)) (q (w 0x3cc09486d106fe 0x5640a7805b01de 0x242c0aa8c7b1262 0x24ec49e89390c3a) (w 0x57432689330e4a 0x16c40fb893480b7 0x19ec3dc85a70402 0xb0c26c84d70cbe)))))))) (q (q (q (q (q (q (q (w 0x2c7c59287ab0f76 0x16c46a82ff132a 0x187432687251266 0x53c419821d1272) (w 0x21f4407893b11d6 0x24f4485815518f6 0x192441d812302ba 0x3be6798ba080b7)) (q (w 0x17da079ccf919da 0x152c11c83bd0ab6 0x1d419b89c917b6 0xace2c785a7055f) (w 0x186c1bfc87f0bbd 0x25c44ca84370f1a 0x31ec49d8159126e 0x1934499890b02aa))) (q (q (w 0x2cac674454582ba 0x3cc2df8c0704e6 0x2adc4f082b281e7 0x148c0ef8a1313ea) (w 0x1a3c4f88b5b137a 0x3cc46a8dc3126a 0x24e432689330a8a 0x5643f4814f043a)) (q (w 0x16c091815d1216 0x48c42b405b8c92 0x157466e40f380b6 0x29fc3d5865f10c2) (w 0xace4318865132a 0x214c2a2c4690ff5 0xace43282b30e3f 0x25604a8243012d)))) (q (q (q (w 0x364080806317b2 0x193442e86ab01aa 0x1fec40f87d90586 0x280c35b8845109e) (w 0x7042ad8bef13e2 0x26644ca87ab0cbe 0x151443182b314fe 0x5ac0b4886510a6)) (q (w 0x3ce02d80f302c6 0x3ca080c11f05e1 0x11a440e40f38c92 0x186c58d88548487) (w 0x994303860307ee 0xace2c781d505de 0x169c1598a5919b9 0x218c10e8ced180e))) (q (q (w 0xabc69042b390be 0x31a42d383dd0fb2 0x278442987d914b2 0x268c3478a13137a) (w 0x217c0ef8b45161a 0x5ac159884d19ba 0x27c453c8b45161a 0x214c091885701e6)) (q (w 0x169c2ef42af80b6 0x6cc6908861180e 0x304a0d9c865043a 0x13a416682cb0612) (w 0xacc3a981b28567 0x58c10e864d10ba 0x6ce091885702d6 0x1e343268cfb10b9))))) (q (q (q (q (w 0x370c6908861132a 0x3cc10e82af0366 0x48c42b816b0fb2 0x16e324805b10ca) (w 0x1bdc10a8d570e01 0x301c51682f305e2 0x15ec1f4863a81e7 0x16a0d9c4df1636)) (q (w 0x43454a405b8c86 0x21e42348998855f 0xace694895119c6 0xb0e54b8b1f19ad) (w 0xace15b82cd0565 0x11245b583371245 0x13a62d485de87d3 0x2a5a355c3cb17b5))) (q (q (w 0x205235bcc7912fe 0x1c9a380c91308d2 0x623a3c5df1312 0x21ac49947538492) (w 0x1df64858939126a 0x28ca3a9c05b0ea5 0x1d4c18541a5834a 0x18743a34753859a)) (q (w 0x2c7c49c483b8b52 0x2040b6486b927a 0xbcc096811f030a 0x79c6958b0b0466) (w 0x24a60f88d0690ff 0x324c4ce815f18f1 0x36443f449518d82 0x26543c68951126e)))) (q (q (q (w 0x36b24c4c30b0472 0x26744d38c7b02be 0x24644b387f507ae 0xc2c12789891276) (w 0x7c43698bfa9313 0x25440b0835a8da7 0xb3c64382b710d6 0xd6e02d8c7d1312)) (q (w 0x321c1ad8dcd1275 0x16c63e8989059e 0x2f415a435b8c9a 0xbc411481ef0262) (w 0x1ddc2ef486b85de 0x20743bbc5230b52 0x24424a8c8131032 0x11a448d89170eee))) (q (q (w 0x11a440b477792a2 0xe4c4304951922a 0x8621c9c85d10c6 0x7545318a2709d2) (w 0x1c044a882390eee 0x26543c6805b0726 0x2a5c1618b9e8433 0x244423488128587)) (q (w 0x206430e881c8727 0x15743308ce708d2 0xb0e68d82c30726 0x1eac10c830b056e) (w 0x5a40ae8019132a 0x574432805b06b6 0x11a441d421986b6 0x238c46f88dd11b2)))))) (q (q (q (q (q (w 0x13a646d880511a2 0x1dde2ef85a910cd 0x20ee4ad82ff12a5 0x10dc3bb895f12c5) (w 0xdf61be883b0bbe 0x177c2d482431235 0x21841be87010726 0x26543c687ab0f76)) (q (w 0x1eac161424389d2 0x8e418582b7132a 0x58c10c88650486 0x8661ad815d02d2) (w 0x6449482450da5 0x26546378c428487 0x218442e855d086e 0x206466f881c8587))) (q (q (w 0xbfc6de437d8ff2 0xdf4234891b105e 0x17941de851f0982 0x15744ca878d0f76) (w 0xb0c1c9895108b6 0x7a460442c3909a 0x8e465d830b0566 0x219402d80190586)) (q (w 0x16c37e82190486 0x5740b481630ea6 0x866326835b02d6 0x259a121cdcf1741) (w 0x15fc53042b397c6 0x8c410a8cc88587 0x28ec65d8bf70562 0x641288cc719e6)))) (q (q (q (w 0x1b6210cc21900b6 0x364c41742b187aa 0x24f4231891a86b7 0x866324821886fb) (w 0xac21c9c971126d 0x20ca158c18107a2 0x284c4e443d19846 0x13a63a586b887ab)) (q (w 0x6210cc64f0431 0x32d202dc64f00b6 0xb3460380f30dee 0x15fe516830b1976) (w 0xbc445381430569 0x9141248d1d1a06 0x15fe516857f0612 0x2184432843710b9))) (q (q (w 0x1c06241861b190e 0x1c6c00a84631631 0x276c51787130e16 0x15fc10e870101d6) (w 0x298c0f7824f0472 0xc2445382b5017a 0x9146818d1d05e2 0x864516805b0492)) (q (w 0x1f1c412868881d7 0x3ac0b1886b09be 0x18dc15a80bd0d5a 0x120c68182f1114e) (w 0xc2412282491a3a 0x86402d857f145a 0x27ac2ae8b5081d7 0xad6389870b0e36))))) (q (q (q (q (w 0x28f448c8bed1255 0x145c30d87511322 0x1df409e86c10d0e 0x24040887f02da) (w 0x34ac15b8c87056a 0x374a15ac05700da 0xad40b1813109be 0x1bdc695823300ae)) (q (w 0x301c6d380f30b4e 0xc2c65d82cf059a 0x864516857f01d6 0x9240d240eb80b6) (w 0x3aa079c5c11252 0x16c37e80f30c9e 0x306c66140eb8432 0x3aa079ccf304a2))) (q (q (w 0x28b402d80f30c92 0x272c42f40eb8432 0x24d44bf8cb88263 0x69649b89391266) (w 0xdfa15ac9f30d11 0x186c185837f8472 0x265421b878d0aff 0x20fc49b89331276)) (q (w 0x5740aa8c870432 0x1d4e0ea82e48e03 0x1e2449b86b71275 0xadc0ae8159190e) (w 0x812380c701059e 0x16b415842058492 0xb142f2861f0563 0x1fa44bf84370bbe)))) (q (q (q (w 0x21f449a880f0d6e 0x24cc49d892f11d6 0x2d1453387891272 0x1e2449b42c5990e) (w 0xc2c11c82c50d6f 0x8146438243050e 0x90e075805b191e 0x90c162c24f0615)) (q (w 0x1ba4554424380b6 0x15340db82c707a6 0x2674289862112ea 0x2fbc393855d1ba2) (w 0x338c6998ba10a46 0x32543b18941199e 0x27d44c289bd13ba 0x6dc15842c793e2))) (q (q (w 0x37442ef85e50c3e 0x2d14533897f086e 0x23ac497893b1266 0x6943f4893710fa) (w 0x8e43c48939126a 0xa7c16382870616 0x323c10289f113ea 0x2442075c0eb00b6)) (q (w 0x118c48a84630df6 0xc2c11c885710ca 0x3fc0b2815f01d6 0x2d1453387010486) (w 0x1c9c30d848281d7 0x218418589f1130a 0x2f7c3f241a590ba 0xc2c11c81a50a8a))))))) (q (q (q (q (q (q (w 0x2184432885d0aba 0x864075816902d6 0x3ae5a28a670e02 0x21844328dd110b9) (w 0xb3c432871f034b 0x3ae38080eb056e 0x16c38082c502d9 0x10dc30d837e836f)) (q (w 0x321c3c489331276 0x321c35b8b4514ce 0x8640db81610616 0x338c6e88d32836f) (w 0xadc16582cd199e 0x3ac2e08c87036e 0x1e2442b41b78432 0x8160db81650e02))) (q (q (w 0x1f941eb856314d9 0x118c472890d1222 0x299c432846b08de 0x24da121c857168a) (w 0xac64b3891508c6 0x6dc0b282050486 0x8642c187010ce2 0xadc2bf40eb81d6)) (q (w 0x694432885d0e4e 0x27c45a2898514ce 0x69610c870110c2 0x5a40d2871f10c9) (w 0x3ae324870101d6 0x132459f89e70d71 0x33f442a41a5822a 0x3ae32780ea836f)))) (q (q (q (w 0x16c1288cc701e5 0x16e326821901d6 0x174a075c1e70329 0xf1c5ed420582f6) (w 0x90e26484fe8433 0xb16090811b0e29 0x1c6a163c1f31a95 0x5da166c121024a)) (q (w 0x21d4198417787ee 0xdfe1cd8382859f 0x42a1c1c2970d0d 0x32aa1afc35f06c6) (w 0x1ae442f436387da 0x17062918b8c8aff 0x215235bc3fb1a59 0x57407445078a0e))) (q (q (w 0x72c07546e993ee 0x1ba2075c235046e 0x4b43c846e98c9e 0x63c6e946fb8016) (w 0x3a426f86890b9e 0x29bc52c8b308e03 0x1a342d485dd0f1a 0x1c9e1f68bbe8e3f)) (q (w 0xdc43c684b71506 0x157430e871f0bba 0x218c42f85a90d1a 0xcac1ce85ae8e3f) (w 0x1e2c29e8882873b 0x14f429f85ee8ec7 0x3c00987088eef 0x32ac1c084b68efb))))) (q (q (q (q (w 0x1ba6374884a8f13 0x12da3bec0090ef9 0x2a0c5df83ed0ec6 0x219c30e86630f56) (w 0x120422d868d0eea 0xb0442d877d08f6 0x219428f84850ff6 0x1ba44fb80e904fa)) (q (w 0x9f642e886310be 0x2ca23b1c1f11091 0x165438043998732 0x1fea380c0e90d12) (w 0x3a43c5c2c102d2 0x2a3450747918dd2 0x9f422d844d10c2 0x219443180e90a3e))) (q (q (w 0x27dc325885d0c82 0x2a2c430427d90be 0xef41cc871f080a 0x1df442d80e904fa) (w 0x192c42e864110ca 0x1134412427d93ee 0x1c7e074847b0d12 0xe642028a8b0e01)) (q (w 0x9f4433871f0a3e 0x19043be885b01d2 0x1134388427d93ee 0x2f422c439988f6) (w 0x2f64fb83490e12 0x3a416f816317f1 0x1bc44ef83b48693 0xbba1dac6e9054e)))) (q (q (q (w 0xccc1da870184ca 0x13643dc43b58f22 0x5cc427881f0602 0x19ec33c86610476) (w 0x28943d5822515d6 0x1bc437689fd0912 0xed422c80d10556 0x34944248c99033e)) (q (w 0x1a342d385eb0b32 0x1e441de86e913ee 0x105c1f287d906e2 0x216c3be80e91516) (w 0x213c031881e8477 0x34c0ba8269012a 0x40c29a855b0aca 0x198415582a70ff6))) (q (q (w 0x27944d981690cc6 0x2bac37086e5130a 0x7c44248c99033e 0x319c11d859f03aa) (w 0x2f400b8349109a 0x1a341ef83e50fb2 0x1e4428f885d0dd2 0x1e2425b84b90c3a)) (q (w 0x334204ac0e90e22 0x21340f888490482 0x169c2cf81d515d2 0x1ac453385dd0bca) (w 0x157433087b50f66 0x12e4086809510c2 0xef442e86e90d1a 0x187407487910a3e)))))) (q (q (q (q (q (w 0x21343b1859e812b 0x179413785a70482 0x2a0c5338ad30bba 0x157433087ab0f66) (w 0x2a2c1ed88610fb2 0x187404a83ed080a 0x1ba442d89f70d1a 0x147c1de885d0efa)) (q (w 0x177204ac0e90f22 0x1bbc33040bd90e2 0x2f4346878f130a 0x1a342dd88610aba) (w 0x1e4428f83bd10ba 0x1df41cc809510ce 0x190443280e910b6 0x27dc29788630c96))) (q (q (w 0x15f4337409584fa 0x191c04a8506817b 0x1b24429409593ee 0x8ee320886482eb) (w 0x5ac5ec427d8f22 0x17ca1ccc2250693 0x67c2d3884904a2 0x25e4512854d0cf2)) (q (w 0x156c33087ab0f5a 0x254260868d15c6 0xed643386e910b6 0xed44308baf0089) (w 0x1874325885d0a46 0x137c43384c10d1a 0x8ec074809510be 0xe621dac27d10c6)))) (q (q (q (w 0x169c33c87c51426 0x1a342fa85ef0472 0xe6604a84c101d2 0x11643da80d116ed) (w 0xe642ad83610cc2 0xf6e374868d033e 0x349c13289ad1099 0x1ed406886f50552)) (q (w 0x156c1b0866108b2 0x1a341ed884915a2 0x21221b0c61d0dd2 0x151c2ad839915a2) (w 0x2a0c4c286010cc2 0x169c33c87bb0f82 0xd841f684af0b3a 0x136c19884c10d1a))) (q (q (w 0x13743be885b08f6 0x3a426f88670c3a 0xd241134361812a 0xe6637480e9033e) (w 0x7c442682ff103d 0x167c0ea83991092 0x289433e86790b4e 0x19843da87ad1426)) (q (w 0x21741b088610aba 0x1a3430e852f0c96 0x219c43184e10982 0x25413e83b509be) (w 0x1474323823b01d2 0x65204ac09501d2 0x2544fb423b84ae 0x9f668785a4812b))))) (q (q (q (q (w 0xe2204ac0950a0d 0x57404a436180be 0x101c655409581d2 0x61410240e98656) (w 0xe665e98148840b 0xf2102c17f0409 0x73401f403d824e 0x3a201fc5f506de)) (q (w 0x347c35740e994fa 0x16fc07b412783e2 0xf6e04a8994876b 0x101e34b869112d1) (w 0x259a257ccc10be5 0x1b8a26dc6910d26 0x300a26ec095033e 0x17d42f985770b86))) (q (q (w 0x254630893489c3 0xe841d28a888a0f 0xafc0cd82aa8743 0x15f662088608a9b) (w 0x269a203c40712dd 0x1d5c49b45dd812a 0x1a3603a80148cc7 0x2cc2364c3c7124d)) (q (w 0x309459046e386ee 0xb22374c095123a 0x16fc5a3471184a6 0x1d5e1928b268e3f) (w 0x1d8e5d0869919c5 0x21823bec25d04ae 0x24d23c4c8650d2e 0x640ef8ae10d32)))) (q (q (q (w 0x24723c7c09505be 0x17da3c8c92b0d32 0x28543a645f784ae 0x1ece24089f28f5b) (w 0x17da3dac0951641 0x136c20345f78b96 0x136e15b8bca880f 0x1f063f6819f0fbd)) (q (w 0x1f1613b81e701f5 0x215a41dc1891ba9 0xbc241fc095134e 0x16023e2c2f30f8a) (w 0x1b8c4304581993e 0x24f2371c86710be 0x57c16e48498cc6 0x21c608d8c3290d7))) (q (q (w 0x24f243ac1ef02f5 0x29b2361cd8b0d86 0x2544f8487f812a 0x2544cd8db29107) (w 0x24a636e8d9e914f 0x254662584831961 0xbba4a9c3db0ea1 0x25421a47cf8f9e)) (q (w 0x257e631885e886b 0x28ec1288bfd13b1 0x8ee12e823a92c7 0x28b42df825f1511) (w 0x9dc12480fa92eb 0x28b40f882ef17f6 0x262604a898c92f3 0x145a222c0950889))))))))) (q (q (q (q (q (q (q (q (w 0x2542894517812a 0x1cce04a87328a27 0x12a2255c0950955 0x25425344a9812a) (w 0x145604a8514894f 0x143a288c0950a21 0x254224450f812a 0x112e04a844a8893)) (q (w 0x12b2223c095088d 0x2541db44ad812a 0xee604a83b8876f 0xeea1d9c0950765) (w 0x25458f43bb812a 0x265604a89be931b 0x26624cdc09516b1 0x2543474999812a))) (q (q (w 0x269e04a8b5a8d1f 0x2d124d6c0951379 0x25419f49bd812a 0x208e04a8822867f) (w 0x2dba1bcc09506f1 0x25415149bf812a 0x8e04a80228547 0xdaa0dcc0950371)) (q (w 0x25400c436b812a 0x125e04a84968033 0x19b24cec0951339 0x254442466d812a) (w 0x269604a89a4910b 0x26424bbc09512ed 0x2543e44991812a 0x272604a8c548f93)))) (q (q (q (w 0x34d221bc095086d 0x2545b149cb812a 0x27c604a8b2493cf 0x2eda4fbc0951a81) (w 0x25469b4a0f812a 0x289e04a8d5a942b 0x2a622c4c0950b11 0x2543ed4a2f812a)) (q (w 0x294604a8d848fb7 0x2842531c095178d 0x2545ab4a11812a 0x87e04a821e94db) (w 0x368a386c0950e19 0x2546d74a6f812a 0x2a3604a8d749507 0x3742091c0950245))) (q (q (w 0x25459b4a95812a 0xfa604a83e89533 0x2f9a554c09516cd 0x2543d34ae9812a) (w 0x2a5e04a8a968f4f 0x23c2575c09516b9 0x25402d48f1812a 0x25604a83f880b7)) (q (w 0x1a544b2817912d9 0x57443143f98d36 0x25b6119801892cb 0x212a579cb650891) (w 0x2d0c223417582ea 0x2c7e0cf8aa49633 0x2592590c2350031 0x2ddc39e4b258c7a))))) (q (q (q (q (w 0x2ffc425844b033e 0x17fc33f4b2790ba 0x280c4fa82ad0896 0x67c11286e113ca) (w 0x217442983371096 0x5ac31f8b2517b2 0x28ec00c830b0472 0x5a4320815d02ea)) (q (w 0xfb45934b378c86 0x18fc64d85c31956 0xb6c0ae8175056e 0x17d428e83d90be2) (w 0x190c000866b0612 0xb40da4b438c82 0x2d3e5bd8b458466 0x2e6c177812d02f9))) (q (q (w 0x1c0c5a1803705e6 0x27ec5a78019011a 0x10c28e86f7068a 0x23c2ba85f50be2) (w 0x190c0ae816b0612 0xb6c16c863f0c82 0x23659b866b05aa 0x1fac00c807514d9)) (q (w 0x8e41308251077a 0x331c3bb890f1182 0x190431f808d127e 0x19ac2f8408d8c86) (w 0x8543f5c30b0e07 0x24fc61c8a3a927f 0x331c0da802d0466 0x2cde0bc8ca10c7e)))) (q (q (q (w 0x24fc5fb82d51475 0x5e46508b370462 0x179c07b493f998e 0xb545fb45e787b2) (w 0x331c51d8b3785b2 0x8c45cb82329687 0x170c0f485f1169f 0x170e31f893f1686)) (q (w 0x1d3435886b318bd 0x33f426582ff0cda 0x207c433884d07ee 0x58c592817910aa) (w 0x1904170808d02ba 0xb8632082e08d67 0x215442e8a590a09 0x2522282c8530bf2))) (q (q (w 0xddc5b846d58daa 0x21545ff885f07ee 0x19bc2f6851f0982 0xa5c2d2850508b6) (w 0xbbc44b8d0f04ca 0x190c0ba808d02c6 0x5a40ae8b250bf2 0x1416359830b0c82)) (q (w 0x67c2548aaf1549 0x212c42e83f70996 0x29044338855103e 0x7545ec82230dbe) (w 0x58c18582390a0a 0x5d4046817902d6 0x5a40ae8b250c86 0x18fc39086b30c82)))))) (q (q (q (q (q (w 0x64320815d10a6 0x331c37b85f0811b 0xc24282c66b112e 0x190c04682d905aa) (w 0x23659285f90d66 0x190c04682510b85 0xb431f81b4811b 0x21822e1c2330462)) (q (w 0x1ace43385ed8d26 0x24fe18582d5112d 0x2cda4a4c15d0d65 0x1acc552c30b145a) (w 0x574046893f03ce 0x24fc0f38aa49687 0x2a9631e8b42927f 0x1b525a1c1f104f9))) (q (q (w 0x219c5168c4b0c6a 0x219a36ac7211686 0x65444b4b5182ba 0x2d445168b1b0c6a) (w 0x2340b1815d0daa 0x2a9431e8249048a 0x17b60ae808d0bda 0x1c5a36ac1e70435)) (q (w 0x178a236c46d08e2 0x1d443c68515072e 0x131428a43cd879a 0xf5c04d44c5877e) (w 0x118c4a9850e8137 0xf041114aa58d32 0x49445843c1876e 0x2a6e0058a9a9163)))) (q (q (q (w 0x26fa5a8c1f1161d 0x28fc1dc4b5783be 0x25aa51fc3c70a2e 0x1a9a1fcc69907f2) (w 0x30458e4b598412 0x12742ca4b5b8256 0x2a4e30e8a92893b 0xf2c3128759185d)) (q (w 0x10d61fb84348c4b 0xad62df871f0569 0xf642af8573059d 0x16e2167c3250656) (w 0xef41d943d985ce 0x1d661fb84ac8b73 0x2582249c49310c9 0x307c44b4b5d8a46))) (q (q (w 0x2d165a2823096c7 0x625b3c5231271 0x18437d4b6f846e 0x9bc24646fb83f6) (w 0x278c113448d833e 0x18643928b8e93c7 0x2dc626f87c68e4b 0x28d25bbc26f1631)) (q (w 0x26bc2224a3597a6 0x2dee13782ac935f 0x1ae25c4c9b50031 0x16fc6554b8f8982) (w 0x11c34e4b978b92 0x268c3b8875e973f 0xc3c1ba879f0d96 0x180429a865b06ae))))) (q (q (q (q (w 0xcdc3b389af0f3a 0x14743de43578a46 0x270c1bac4df13e6 0x3c00980148cb7) (w 0x1d7e32088e6802b 0x30fa0fcc6fb03f1 0xfdc25446fb980a 0x1e7650e86868ecf)) (q (w 0x97a5d7c3f70895 0x220a5dbc5bf1386 0x26f25dfc60314f2 0x17c1bf4bc794ce) (w 0x2f8e5b2844a80bf 0x269a5f3c4c10951 0x277c4de4bc5978a 0x2ace55989bc97db))) (q (q (w 0x17d25f7c4c70a25 0x2c5448d4bf98ae6 0x2fea5fec4c1098e 0xd1a604c1e7048a) (w 0xb541854c13805e 0x30a658689bc9837 0x16a434983db1691 0x30e60b587e49693)) (q (w 0x31063ed8d5113ee 0x2f0e50986f51785 0x13542d386891235 0x1e5c28a85e30982) (w 0x9041eb8bc30eba 0x20bc06881590fca 0x1a6c094814f0292 0x14542648d649787)))) (q (q (q (w 0x254c621c3d70d36 0x2f0c48481190d36 0x227445c819f0002 0x242a5e1c85300da) (w 0x2f0e5e18c559b02 0xea62fc15910a5 0x26c37381c306b2 0x89437289b307ae)) (q (w 0x1c5a01dc69b0482 0x40c20f803b0d6a 0x1b9c28a801b06b2 0xf5c1e6809b0e66) (w 0x24340ae890b0d36 0x1b944ee89b311ca 0x1f9412082250dba 0x83a00dc89d033e))) (q (q (w 0x2640e18359083e 0x1ccc37385e30a2a 0x1a6c1eb83cd0136 0x1e3437289dd1366) (w 0x31cc12082250dba 0x243443b88e5033e 0x6c15582ad0512 0x89437089e510a6)) (q (w 0x2f0c62f87e50482 0x6e44e88b9033e 0x246460385a71391 0x8e46c7863f0077) (w 0x55418587e51016 0x244432285d502b2 0x6e0ae890b0036 0x246c0ac8d670fc9))))))) (q (q (q (q (q (q (w 0x6e429815d0036 0x145204dc0c70501 0x85460341c387ae 0x1f243f2420f96c6) (w 0xd660ae81591216 0x202c15b86451222 0x90408c43cd9232 0x27242d380e08233)) (q (w 0x1f940ae890b0076 0x6c1e6891902b2 0x214c08c8d831016 0x13042ee403b913a) (w 0x8543ee43cd8d12 0x242c34d83d7079a 0x21e40ac87e502ba 0x214c01d82d905aa))) (q (q (w 0x1a3a01dc01b0002 0x5d21e6c2a70dea 0x46415587e502ca 0x1a3c53186f50482) (w 0x6c15b889d1172 0x1ad601d891b0d26 0xd6a36ec2d31ac1 0x246c0af816902ca)) (q (w 0x2e7461c435b8076 0x6c15b898d18f2 0x1a3c509891706b6 0x1a4c44e89110c8a) (w 0x214a1adc03b1236 0x244a08cc89d0232 0xb540ca81ed1882 0x7541ad891905b2)))) (q (q (q (w 0x2444322811916c6 0x227448788b9033e 0x401d891b0036 0xf321adc6b50233) (w 0xadc45c82ef04ca 0xec48d86930036 0xd6c0ea81190002 0xee26484aa8037)) (q (w 0x40af873702e9 0x132459589088233 0x1f921adcc73167e 0x178a1e6cd6302ca) (w 0x1ad61eb81c317e6 0xc2c11c824f0fca 0x246c17781e713b2 0x5d40b4890b079a))) (q (q (w 0x99408c882f06b6 0x22e400082a70556 0x299c44189e50036 0x4664d689dd137a) (w 0xf5c399865d1231 0x93c43c87e50c6a 0xc2c62582390492 0xd6e15b8c8f0baa)) (q (w 0x8e41278bbb138d 0x244c1ad891b0616 0x2abc156435b856e 0x4641ad8c54879b) (w 0x26f44d68a6713ba 0x17b448c41198036 0x6c34d86971216 0x46608c835b8002))))) (q (q (q (q (w 0x4a44848bfd0bb9 0x17b64878d0d0f8a 0x55440583af06b1 0xd6634d85ed1232) (w 0x25e42e9861305dd 0x46460481f10baa 0xebe00088e70036 0x26d42f6cc0f10a5)) (q (w 0x174c5cd88e70aae 0x239c60481f10baa 0x239c60485d30dfa 0x4641d781f1112e) (w 0x155e00085d50036 0x4940a28d53046d 0x7c45c18b9b10a6 0x1b9e259837e8cbb))) (q (q (w 0x197437e8af90b4a 0xbbc44b85570706 0x4640f883af1706 0x17b208cc0010036) (w 0x8c412488791736 0x239c0f889b51812 0x4640cb80010036 0x242c62187e48233)) (q (w 0x26b44ee815d02b2 0x4094890906b6 0xd6448843af90a6 0x400d88b90c8a) (w 0x343431a8d3086b3 0x246c6438c4b127e 0x243c1ac8d63133a 0xbcc0f381190baa)))) (q (q (q (w 0xf5c0a7882f02aa 0x242c34d81590fca 0x6c00083af02ba 0x1a5c0ba899486b3) (w 0xc2c48c82b70dba 0x22e43e282491a1a 0x79c1788265121e 0x400d83af05e6)) (q (w 0x34340ca435986b2 0x79c625829716d2 0x129425e890887af 0x11456984c107da) (w 0xdc4488863f1232 0x16a42c785910a46 0x2c3453c83d71236 0xf6c4de88830f76))) (q (q (w 0x7541ac891706b6 0xebc17882f304ca 0x400d85d5121e 0x312a00dc1191226) (w 0x1a1208cc18f0c6a 0x7c454043599672 0xebe0708c0686b7 0x2a5a252c6530ca1)) (q (w 0x242c63c899d11fe 0x2ca414d860a8aaf 0x24242ab84df1636 0x26f4586859106ee) (w 0xadc4b1835b1226 0x169c4738bfb03aa 0x94418583af0b92 0x400d89150ca6)))))) (q (q (q (q (q (w 0x155e34c8c5486b7 0x15c4613435b86b6 0x304a2f6c9f309da 0x2fe411a855906ba) (w 0x245232ec5730352 0xd6c48c801b02f2 0x1b762a18aca86b7 0x239c00085e917f5)) (q (w 0x2fea39bc01b122a 0x7c42cf88e70bd6 0x6c12889148f93 0x1cdc3e485f490ef) (w 0x40f8859f10ee 0x2fea39bc01b122a 0x43e4c8e710ee 0x25e61ed89a892c7))) (q (q (w 0x25e24d4c3db0f55 0xe8c2ad8a3b056e 0x1cdc4b181e710ee 0x436e869119ce) (w 0xd6c48d801b122a 0xc2a252c4a506b7 0x94448781e7166e 0x1b746868b448dbb)) (q (w 0x4252891904a2 0xd6e1ad801b122a 0xd6c29881f10f91 0x2cb4429435b8002) (w 0x239c12f851d0eae 0x17ba252c5bf121e 0x4f425285ef8aa6 0x301c14b82f11802)))) (q (q (q (w 0x16fc0bc86890d0a 0x6c48a85310002 0x2ae43dd44a58dfa 0x169c2cb867905de) (w 0xb044cc46dd8a42 0x6c2f789148e6f 0x57453545ef8dfa 0x1b74429814f1616)) (q (w 0x18fc48c8ce70d22 0x14c437e89170b2e 0x1b7600084a51236 0x202c64382c11321) (w 0x242c26a882f02be 0x8e465347c98ca6 0xedc2ad83710be2 0x1eac50989e10cc2))) (q (q (w 0xb041ed868f135a 0xf9440587e500ea 0x361a405c3bd02d2 0x202c48587c90a32) (w 0xef448d8ce70d22 0x22e436e85ef1596 0x6c48a835b113a 0x129437e85430a62)) (q (w 0x150e1de899c894b 0x5e45fa89d9190d 0x58441745ef8616 0x9842f7891b09aa) (w 0xf9448585dd133a 0xef400d89150002 0xbc41b484bc87cb 0x1354484882f023e))))) (q (q (q (q (w 0x1edc2ee84c1098e 0x214a1b4c3bd1216 0x8fc2b544bd942e 0xb0426e82230cc2) (w 0x11d423b81d519ce 0x244c3b987410b4a 0xdcc1bb86d9063a 0x147420b84bd1212)) (q (w 0x246c1b4850b1516 0x243c47288e7121a 0x284c1ed87ab122a 0xd3c1db83710d1e) (w 0x27843f280750772 0x351211fc3bd135a 0xf7c28e8bb7097a 0x2fc21b4c371121e))) (q (q (w 0x242c2f785dd0bd6 0xedc48a823f06d2 0x26b44f087e500ea 0x2b74488423f877a) (w 0x75426e822706d3 0xddc48985a50bce 0x1d428e84bd1212 0x26721b9c3710fca)) (q (w 0xccc1b9890b047e 0x1f9403a83b70772 0x26b450989e107ca 0x245445c80010d1e) (w 0x12941ad889d0036 0x4a4429423f877a 0x88c03a872a86e7 0x740ea83df8472)))) (q (q (q (w 0x129400d89151502 0x24621f2c35b113a 0xc2c15b82d51a9e 0x74c185447590f2) (w 0x17d423ac55b08ea 0x284c1ed87ab07be 0x40ea81ed0d1e 0x284c1f2801b122a)) (q (w 0x8fc1ad889d0d1e 0x11d62f4847488ef 0xccc1128a1106d1 0x2d4c13643698776) (w 0x11d42fa823906d2 0x2fa42d2859f06e2 0x284c4f083e508ee 0xf6c34789ad0f56))) (q (q (w 0x129400d89151172 0x9b61ad889d047e 0xff44848b0b10a5 0x18fc138891915a6) (w 0x6640ce891103c2 0x1d414382251422 0xf7c3f2887903aa 0x8e412b826104ba)) (q (w 0x22e4472890d0002 0x284c48b801b122a 0x22744418a790d1e 0x85444b436986b6) (w 0x17d42f98475031e 0x6c48a891b06d2 0xf6c3d58913047e 0xb721b4c00104da)))))))) (q (q (q (q (q (q (w 0x27645b181d318ba 0x2fd40bc85f50616 0x130435c890887cb 0xbcc343810d06e6) (w 0xf7c43c81d51672 0xda45fa83e504ba 0x8fc00d89150002 0x1d2c3478a131226)) (q (w 0xd6c44e826d135a 0x9b631b8684847f 0x1a5448c808d1215 0x16fc3e6435b8d22) (w 0xda60708c1f153e 0x246c0bc85571231 0x8fc00d891506b6 0x1ed455e8998847f))) (q (q (w 0x36044858c870d32 0x97418582b705ae 0x24540bc891910f2 0x191453043df8036) (w 0x8fc0c485cb04ae 0xf9600d891502f2 0x7ec392827b0961 0x1a14343805d0b7e)) (q (w 0x9dc31882ef05e2 0x239c0bc83e507be 0x411f801b122a 0xf7e1bb8ab284f7) (w 0xf9617887cd05dd 0x321c41786ff15d1 0x5740aa814f1216 0xc2c15b88531232)))) (q (q (q (w 0x245413d891b06b6 0x8fa23ac55b0036 0x298a23ac4750c7a 0x75454e8477833e) (w 0x95c43c827705de 0x8fc2fc88b9094b 0x245413d891b06b6 0x73c11c80010036)) (q (w 0x94400c44b188ea 0x245423a84b1097b 0x97425244758036 0xd6c11f85f91172) (w 0x6c48a827b1236 0x21dc44e82390002 0xc2c5a0868e894b 0x9ec132891b06b6))) (q (q (w 0x67c252801b122a 0xdcc17844b19172 0xef42ee84c71212 0x9ec48d835b0bea) (w 0x11d4000801b122a 0xdc41db435b894a 0x12c41ad8c5486e7 0xd6e11f85f9153a)) (q (w 0x17d2258c62917f5 0x12c40f882330146 0x1294473827b08ea 0xd6c44e801b122a) (w 0x48404445578002 0x15ae1198a9b1326 0x227c4e686131581 0x8cc01685570ad6))))) (q (q (q (q (w 0x11d425881f10462 0x2454473823f04f6 0xd6c44e84a50036 0x291c43240018002) (w 0x8fe1698a3a8037 0x217c43183f70f51 0x574425427b90aa 0x1c5a23aca4f06b7)) (q (w 0xe2a252c45d08c2 0x166457d438b97da 0x179e34d8a3e8aaf 0x232a2f7c3370891) (w 0x11d4463862982f2 0x14c42ac46dd8d2a 0x28845b5472b8c8a 0x17723a0c4650a2e))) (q (q (w 0xea3d4c69509aa 0x2c3c0da403b822a 0x146c1b747c9846e 0x26b21b7c51d13e6) (w 0x1f9619b87cd95e6 0x1b72405c40f1639 0x55440146dd8d36 0x26740ae88bd1602)) (q (w 0x22f436e882f8792 0x5643ef487782ba 0x20bc3ef487790ee 0x267236ec6dd02b2) (w 0x18744f3482f8792 0x22e62df8a38913b 0x12e2484c79b0889 0x2c12443c4b7110e)))) (q (q (q (w 0x26622d1c5c70b46 0x314c5b4490f88d2 0x245661485929227 0x2b1a48bc1f505e5) (w 0x18417949199336 0x215a1b0c3610712 0x183417843898252 0x29244248ab29237)) (q (w 0x84410a89d314c2 0x191431e818903aa 0x2c2c42b4963926a 0xd841b8860d12c6) (w 0xe261c482f092c7 0x35621b0c36112c6 0x10dc330845f08ce 0x21242d586850c36))) (q (q (w 0x26f43d58b0d0b22 0x24dc526897f07b6 0x754108821514c2 0x21f447582010312) (w 0x22f431e893b125e 0x24cc323890b0c92 0x212222fc9350c8a 0x25fc2ef866115ee)) (q (w 0x24cc31e893b126e 0x77c23b44678c8a 0x85c233852d1142 0x192456488bd0472) (w 0xf6c3d5878d0c7a 0x119e49a86451266 0xe7c09d8153132d 0x86c0a4880f00a6)))))) (q (q (q (q (q (w 0x169c42b80d101b6 0x13742c882ab00da 0x2d1445081df033e 0x26f437a8b0d08ce) (w 0x117c45e81890d1e 0x24cc46a8ac906e2 0x191c48589350c8a 0x2982029c63d0c92)) (q (w 0x292452685cb04ae 0x4ee322863d0312 0x2462029c36100a6 0x2fd4526436184de) (w 0xd8449d439f9492 0x18fc1cf864b1216 0x22f40c7889711aa 0xd8602989390c9a))) (q (q (w 0xbfc419886b0615 0x193431f8189031e 0x198415b869e88cf 0x164433185f10ab6) (w 0xf6c4de87ab161a 0x11de0ea893b126a 0x119c17289e9134d 0x11dc36a88d504de)) (q (w 0x18e44e9893d0c3a 0x75403082150426 0x24ec45e839f06c2 0xdc40c7863f0c9a) (w 0x26f2030c0531272 0x7542c98b0d073e 0xdc403089330a46 0xd8649a80531272)))) (q (q (q (w 0x24542ad85f10d85 0x1dec4fa88a11a72 0x180a233c5230b26 0x9bc48a82e50ce6) (w 0x24f423386d511aa 0x1dec53c87810d62 0x180a233c5230b26 0x1a2430d838714ea)) (q (w 0x194c57f846713a6 0x164c3bd8a7906c2 0xdc40ea82150426 0x24e403089330a46) (w 0x2f22109c93500a6 0x1e0418586f5056e 0x23540ef819f0b26 0x2bfc5a287dd1142))) (q (q (w 0x6240c786530c86 0x21221b0c9330a46 0x169c0d586390d0a 0x642c68b450462) (w 0x24544d381df156e 0x148c0c88189031e 0x84c1b0839f1266 0x24d41b8893900c2)) (q (w 0x301c49e41ab80a6 0x163430185a70c3a 0x9944d38ab71562 0xe7c0d588d505de) (w 0x148c10983611276 0xdc40c780611266 0x18649a80531272 0x9944998523177d))))) (q (q (q (q (w 0x24e444b82ef0c9a 0x212412380188357 0x24d448a858d03be 0x2b4a109c9a7156e) (w 0xd864c68995087a 0x242c45e8ac904de 0x148c499864b0c9a 0xdc44d38ab10426)) (q (w 0x24f430e81ab11aa 0x24e410b86390d0a 0x184108839f1276 0x6ae0c7893500a6) (w 0x26da109c24500c1 0x22840ef85930ef2 0x24cc46a85230426 0x190c31f8aff0fba))) (q (q (w 0x8e410881ab0ca6 0xdc4029893900c2 0x180a029c935031e 0x269c49e8ab10c3a) (w 0x99457f839f180e 0x225c177829f0c86 0x2122030c5f9031e 0x1a1455b8c6904ae)) (q (w 0x63c1cf8639134e 0x85c108806111aa 0x1c3a0d5c9350bf2 0x1b8455889e513ea) (w 0x9bc4db819f0dbe 0x190457f89331216 0x77c0d586530c7e 0x8e449a806111aa)))) (q (q (w 0x19fa030c211042e 0x22f448589bd1346 0x1924323813b1266 0x18603089390c8a) (w 0x19343248b671265 0x2b241b0893c8357 0x24ec31c890b0d0a 0x235431f864b04de)) (w 0x17e429188971266 0x2ac40d588bd031e 0x213934e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(12,1425454),(13,138555109392513),(14,1139543212648169648),(17,7708172398800220013494626989596701),(18,8892326058356624605360),(28,10035389090458142646279),(29,12765583798203610259485),(30,1058466873409265803),(31,4888635183947949998675866315522182),(34,114852565094406983399596124),(39,9003105606939358675099),(41,1053965471731523680),(42,136355885252787),(45,16644497536),(47,121510666264731),(48,70730425386033076977270831),(49,16616688715103144019930474951534026758),(50,7505115550093248009750285254524978),(53,130302598029450),(55,129206173704365),(62,788216806007513231),(70,16712081633),(71,963870386419859607),(74,70376328274008),(77,1089987120515678387),(78,8892357580805304238225),(83,6493907013966452818001),(85,11585037196439035723823),(90,130869245464505973024653331),(94,616567892894588971334980010152),(95,12550594707),(98,9335137971074227364009),(101,1072091135083769661873400815641),(112,139104060121269),(114,995415927796752562),(116,601709589665870997346227650754),(117,68915671633582329186009230),(118,1103515515208163498),(119,8892339550461929816160),(121,76473708761179824573571247),(123,1062978719844090060),(125,1026919683100868776),(128,120409074057373),(140,1139547611030438069),(145,100613904670767),(147,76171182131347188388061326),(152,91282533294896197566595086),(155,891425031574052344718489354278),(157,133605696577665),(183,80273610948643),(184,15906463915),(186,963870386419859479),(187,111829881547431942942285874),(188,16980582641),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,1026919682631098536),(209,13429788193594314162220),(210,4169446099150908645405),(213,1008906929026392160),(215,819750800968704134),(216,1035927981531660455),(217,626472622208523645403536982160),(218,1035927981128999046),(219,981871590654828571),(220,183624683593798),(222,34714767393885933500583382057903757640672481845282),(225,12987084350772745043985),(238,8633913992795529773222),(240,2170465435547780508135207559380998),(242,10994520702001000833034),(251,8707921672960638042284),(252,73148646149317538956542123),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(258,76171182131329593450250374),(262,132505110978665),(263,626472622208284932630570762413),(265,4787203315891708238256460568223840),(268,12322934004627232448526),(271,3288653839),(285,1085492866602901675),(286,1053939631262097546),(287,132503299285145),(289,316947410253449497213042663446),(300,1085466478122352785),(303,9335115476167445512386),(307,16980541533),(310,139104060350645),(316,7464540824947335925644485429248047),(317,104581012674759269211103258),(318,71032730812568315245084828),(319,1089973376620331187),(320,1089971177462849682),(321,9335137989217176010933),(322,284758853980834193189330411567),(327,307042983687456028022492430370),(328,8855504605810728960144),(337,846853145309220565352855535686),(343,102815746121755),(344,9150666047630171045977),(345,106394770402125176441340001),(346,76473450479740095162761392),(353,623996742093032377854448730280),(354,6899798441129537486876),(355,1058470171944280203),(356,1085494517279621265),(358,9150427321111833264248),(359,5132063720829809794315479663788201),(360,1026923531458674856),(368,16711630934),(369,15385071005063971299375),(371,72846377841457033391915177),(380,11585118260682304167978),(385,1000293334364073782189368819741),(387,13355929156955450859567),(398,14794739153262386675778),(415,100957333674372041076719688),(418,126458200129735),(419,117661167575174),(420,123705661710351),(426,13208332681419164295238),(427,21436154476305854987908401283939860562),(428,1139540460647653546),(429,15100985398),(431,7416487435122425118868),(433,1053963273782263891),(434,76473745654662473696542925),(436,76473450263543670596026540),(437,55497419007053436558229601451265015874),(439,626467785988668796628127727752),(441,183632065593358),(442,626470808782878218963889397954),(444,1012735900393173226457181380626),(446,9298167937122211668057),(447,121510666264714),(449,139102986346675),(450,128656552321162),(452,1008926725605048416),(453,4722848424660730306640),(457,8855446057364291846193),(460,64684246680382504472526987),(462,8929291605748087439565),(463,1117025763528646785),(464,74962293182703810289180872),(465,9298244509318241452204),(467,102815746875531),(471,1139547061408858297),(473,183623811153990),(474,9335137998015014060236),(475,183623811153934),(476,183623811121166),(477,183623408467982),(480,827035228849936520822332448782),(482,14647165200672710262850),(486,11437823529069360406550),(488,9150593952648576835612),(490,15975362285431414972430),(491,5132048865247070021339483695603883),(492,5132046387855612801634709605466281),(493,3383424),(494,1360113478899417105),(495,576520133112717354),(496,96768768532615),(498,1053945129088696492),(500,103371644061172647422779414),(501,8264825944947636494359),(503,13761568335255637671942),(508,133049564938337),(511,12470404365078758055954),(512,282280555275775397087943393298),(513,916177787583101432530488442964),(515,138555110064257),(516,1094495120404332698),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(525,1085496717980950733),(526,921139219441970303187357696050),(530,127243722573444371188432916),(538,4722884447410435317786),(539,544999334170386520),(544,3187027),(546,1540279456911474758),(547,1540279456911474710),(548,1540279456911376406),(549,1540278906820018198),(551,537330963343554408828233695367),(552,38689205292383034577305622),(555,1121528814205984976),(559,73450877626716654196752458),(566,123314123386405014953541657),(570,136351656714294),(573,8412728726839155589314),(574,9187505488733100589209),(575,8412692696941886718105),(577,1139544862251368625),(579,1507377),(580,3481903),(582,2353044271366085089298874074783786),(583,12618090917005437370455),(584,1026942225639678146),(585,1139543208419901560),(586,8412728726838417309849),(587,4169450602750334599185),(588,1117015867454570701),(589,1117014218187128984),(590,614089896642359503180113969304),(591,163354646046384696539016463816118745096239),(594,123314123386405015691821122),(595,1558296054712647754),(596,1558296054712647706),(597,1558296054712582170),(598,1558295504352788506),(599,72846414644858892733243558),(600,623994626214584608231733461167),(602,14698438810),(606,16174686254),(610,1585337444088897613),(621,16174653497),(622,4722830383870988599310),(624,75264524660114467851731102),(625,139102919499930),(626,8412701696994047139994),(628,1932103070188789786),(631,8412728729037172129949),(633,986403780672577695),(635,576519582283071502),(636,13318999609771288756258),(639,316947410253454002462005059606),(640,871585959133831136442225270871),(641,193522167455817),(642,5050919227132960606946890597400744),(643,70730425165314363635752986),(644,38689869460746877603864623),(647,12987084341976316444752),(648,1585320401323098192),(649,1585337444088905816),(650,1585337444088905808),(651,1585337444088873040),(652,36574286124867379909812249),(658,194620672491619),(659,194621209362531),(660,13872496542762679066649),(661,76473450479740094625972418),(663,1859799),(664,16242262243),(673,114907555831896),(674,711652312129151063),(678,11437526317883373985814),(679,111830250545370408986271794),(683,596758131592515842923497349264),(687,8892389116998885998797),(689,4103505916690493054526937070523963172245274690),(693,480377259018836667924221132934),(694,13282196226605859799080),(698,9187564041576979701936),(700,9298140897930449190966),(701,1117027414004408500),(702,1080992564033593453),(703,12766200828187407769626),(704,9150666052577034363022),(708,63145347830456800377835441619514777626),(714,130307229155533),(721,76473524266702093262626986),(727,8929215044004330766538),(729,8929282601297611768013),(732,183632468197446),(733,139104396075228),(734,130307833077937),(736,13355960682153648021546),(737,9187298300608306823336),(743,1080994218401956012),(744,1135037413930541228),(745,9298240006267967209642),(750,70375254491216),(751,13577348635934797389872),(755,508960090112966670),(758,626470506182456906985476997296),(759,1540287703315832854),(763,1139543212446843053),(770,9298276025712023183453),(773,136355885244596),(776,9335169527059689398427),(779,623995230898868868974619549850),(786,299615645609533296217413959697),(787,14020088512500382261301),(788,1121528810581229622),(789,13724936103172250435636),(797,1117027414004367540),(810,12987624852548561412188),(812,14161502355),(813,626470808782882726412008825053),(814,72846304045474636931391657),(822,12765561280206010277917),(831,13208332681419566800943),(838,5387097863744825712655),(839,3539072),(846,14351864145614343323654),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1134992874514653275),(853,12322934004626560786446),(854,1103514963975757970),(855,1058448728581857422),(856,3547451),(857,138554572521601),(858,911230263720794993871383035921),(859,19109680895795185690677187267669344262),(860,1558304301117038618),(861,139104932823221),(862,3547409),(863,14499591230488700059682),(864,131951059804241),(865,138554573062273),(866,3514649),(867,3547421),(868,1080983763846643793),(869,14499591248083033849922),(870,247605539200129040543652315146),(871,8633918497494803005611),(872,986391133402873998),(873,9298240006265349996719),(876,14942313105852063088706),(877,163425616307353245215308726278),(878,100066229231670),(881,109417084915129653958295643),(883,121509659238538),(884,74961665939320320952074330),(885,9335119933581074186256),(887,16980344949),(890,3547447),(891,1067478468093370536),(892,3350845),(893,4908882922464940850428281351192711),(894,16242229475),(895,13023977843318680387640),(896,12550750259),(897,1121528814205608112),(898,599233708074473546525510582444),(899,80273610948709),(900,86871217619078),(901,1035908187906162790),(902,576493741612023834),(904,1085494517279613073),(905,1080944184179867760),(906,702641815480746012),(907,15052993570294320398402),(909,1116972981198831736),(910,13577871088677286715472),(911,1139543212648112304),(912,2040035),(914,614092012926716688527108096178),(915,13651540937845836177511),(916,4722884453457749278807),(917,1053969871657287846),(919,1053922586415644778),(920,125903880405126),(921,1585329197751664657),(923,4722911482202137485337),(925,316941969902780279295553617942),(928,316947410253449496662817054742),(929,3383643),(930,2332704912893443004169322554933270),(931,36574286196933771584536624),(933,3514715),(935,15705358563),(937,1414224295265525810),(939,1008927827197239452),(940,12765664862997775466522),(941,8154375214119725023388),(943,16711704662),(945,9150593965844059193473),(946,8670987639222433071242),(947,12765664863547799822362),(948,247615514018863101733507317766),(949,122408203798455938494070850),(954,139104395952333),(955,16175112400),(956,2973999),(958,9150670551227517247617),(963,73148646149317537614151818),(964,136355549266049),(965,1013396785697595447),(967,74962034901235487602073643),(968,1117015867520983130),(969,12618009843415447429145),(972,1396207697464320022),(973,2028466291749516060052333485178886),(974,9335151504965135564994),(979,871585959134110364018242748513),(980,68725986951197),(982,1562775462131056654),(983,316947410253454002462005059610),(984,576519582350270546),(985,76472970819354333613318338),(986,70375254491224),(987,123159598211216),(988,2454431560583041301546289728946210),(990,76473487400253688167137481),(991,8892375605098747134086),(992,8486322008206566809616),(993,1139544312227045589),(994,8966144543353965183130),(995,73148646153823890047664332),(996,8486322025257252274310),(997,64683360916870705436606478),(998,576509136654090262),(999,8043622687134822138002),(1000,132502963200081),(1001,116011027546259),(1005,563012083009585200),(1006,1121499123767738538),(1010,576517383058546710),(1013,136905372827824),(1016,1135026963468787805),(1023,684627416971264024),(1024,116009685147786),(1029,8966171582542505992330),(1041,38690090862199362336251929),(1042,130306826453197),(1047,70375254458385),(1053,9298244509318174343337),(1055,1008893186540273744),(1059,614086269680433218555695661215),(1060,9298240005718076661856),(1076,648596970684858415),(1077,9150418326558640242845),(1079,819735405792378934),(1080,7932942221043364503687),(1082,7158178969948368552070),(1083,12215115830),(1084,963869287847886934),(1085,981864992377716826),(1087,66526963794000),(1088,34760417753075723381850138),(1089,3440768),(1090,563012083009781840),(1091,66499000698567076326113426),(1092,594245071879327059109264850984),(1093,8486484121854260568154),(1094,1441849),(1096,284755528881373902947058376729),(1097,1135006073687965820),(1099,1089973926376145066),(1101,32644945066125572801159182),(1102,4722929499351238410332),(1103,1058448728716075162),(1105,13577366650333239771233),(1106,114852675792881974466011165),(1107,9150666008041980960860),(1108,8043492070650799079567),(1109,2535600816102142132265419658395682),(1110,16711549097),(1112,1058448728715944075),(1116,9335137998013403193519),(1131,837768498281513018),(1144,8458081755156015649691427482067026),(1150,129207784521837),(1151,132502963167313),(1155,1134987379708313724),(1156,465522895143708307142464802077541291606022),(1159,4722911482202070384665),(1161,76473708765688922161750188),(1162,576519582752784426),(1163,129205166882955),(1165,134706483388570),(1168,981883686357368922),(1172,15237722252793272983594),(1183,76473745659147929032982703),(1184,1053941280395296874),(1186,131956764057681),(1188,138554573070465),(1192,76473708774696121416466584),(1193,2891904),(1195,10604486680),(1199,128657491476555),(1202,16242188402),(1206,96768432914478),(1208,8264925050529462878257),(1209,1504264404458881094),(1210,76473708761182573486997698),(1211,576524531696156754),(1212,576527280542384184),(1213,16624574910307145563291670),(1214,1008926170479853643),(1215,9150621011627119288416),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,3449209),(1219,139104597450925),(1220,38690090862204860565749816),(1221,1253472),(1222,563016481593032760),(1223,1504264404458881038),(1224,4464634536726706651192),(1225,7158129430352400441490),(1226,576491542320398358),(1228,576527280542253112),(1229,4722911466257004249113),(1230,70375254458448),(1231,8855473062466563088465),(1232,1080950781651984465),(1233,3481959),(1234,4722884455657577693222),(1235,3408000),(1236,3088512),(1237,3088695),(1238,3506304),(1239,35063091961362347096424518),(1240,277331515939597768003812868140),(1241,3514641),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,586835264922934209310628372494),(1245,8855419025868775497821),(1246,3473536),(1247,576493191252230170),(1248,1058439931279917102),(1249,15839617219),(1250,1630361895557636173),(1253,2951812344557387202574),(1254,8965991420966902775942),(1255,72846193360509896266252482),(1256,1062978716488294539),(1257,139104596893867),(1258,1139543212648366288),(1259,1139543212648317130),(1260,1139513522478481561),(1261,963850593868234838),(1262,3514721),(1263,3481935),(1264,3514703),(1265,1508731716511252494),(1266,3449143),(1268,3416379),(1269,1008886590141939808),(1270,837749804301860922),(1271,1121528813870252141),(1272,563016481593065532),(1273,9335079445721964413122),(1274,3449191),(1275,563012083009323025),(1276,14429700198),(1277,14765744323),(1278,3383607),(1279,2810167),(1280,16980418780),(1281,3449175),(1282,3383639),(1283,3088727),(1284,1080987619922960528),(1285,2028448957264014187361744988487686),(1286,7896026205551691227270),(1287,66526963761232),(1288,4722830383871055749134),(1289,3547439),(1290,28455182449),(1292,2535581007851665260734022372622370),(1293,139104060448981),(1294,9335079443522806939842),(1295,9150593984536427307062),(1296,2892119),(1297,13651153631026661310546),(1298,3416445),(1299,563012083009732650),(1300,14315123807345938333762),(1301,842274846687830140),(1302,2072805),(1303,4722848401019082522671),(1304,842260551895662682),(1305,1058448728581857446),(1306,64684246752442847423824011),(1307,842269348257251467),(1309,16174743727),(1310,3383631),(1312,3416411),(1313,2842967),(1314,34760011924706101771681818),(1316,138555109933185),(1317,136354475524225),(1318,136355549806721),(1319,1117015865105063990),(1320,576514084724932637),(1321,13208413754460270542886),(1322,13651730146204790308914),(1323,1053929181941653603),(1324,1089999763288154211),(1325,8634085096041432768608),(1326,1117019166458519654),(1327,842269899086880907),(1328,9150670557827942449320),(1329,576487143736950822),(1330,132505715417264),(1331,3481969),(1332,139104530170037),(1333,1135030266030686301),(1334,31133049948863736691679246),(1335,106394622395774244099989596),(1336,120960977616923),(1337,1116994424628682904),(1339,972895727079022663),(1340,3449203),(1341,1008924522420543584),(1342,8412728729038447247554),(1343,1135043456143368307),(1344,1139543212648317098),(1345,871585959133813122043715788891),(1346,132502963200105),(1347,76171219020309195453202601),(1348,74962293209726508034818248),(1349,8892357587952331268290),(1350,4722884429816101527578),(1351,118761685803158),(1352,8486484158686758821927),(1353,930969599781064652067789275161),(1354,4722911480553876947000),(1355,576527279736946744),(1356,4722929496602325114972),(1357,873795096478441611),(1359,102816753819802),(1360,316950433453554850310979813432),(1361,16926990841658739207225358),(1362,544988887400505424),(1363,1085496718383251629),(1364,1504255606821888014),(1365,2028404384168011861222355525255174),(1366,1058442130840731787),(1367,12549775387),(1368,3416435),(1370,1860050425496748082),(1371,3416427),(1373,67707889381477186628796509),(1374,16979501149),(1375,711652312128888887),(1376,129207784038539),(1377,9150593954294085918775),(1378,15033639008),(1380,1117015865104793657),(1382,8053997654),(1383,1085497268072218825),(1384,132506722107567),(1385,13651153631026661179442),(1386,38690090808156164995727385),(1387,8633913992245169733770),(1388,1914056233065988110),(1389,9298167940976341516444),(1391,16174743721),(1392,9150639005139001606187),(1393,76171219020335037466517712),(1394,132506990731433),(1395,13651108582383788974135),(1396,12987084357369814777885),(1397,576529478290440221),(1398,87421510336535),(1399,8855486591412219510928),(1400,13208332681418425950255),(1402,14020088509751603503133),(1404,129207784136843),(1405,8892393616199057277072),(1406,123155973406744),(1407,123153356161078),(1409,1062978719844114637),(1411,76472970792326687528386754),(1412,986391134678106271),(1413,120409073991839),(1414,3481963),(1416,819734303528853558),(1417,132505110683753),(1418,139104933011676),(1419,13651153627726985224245),(1420,26599578134316626766872598),(1421,139104597319899),(1422,1053962723422060682),(1423,31131869222130632009891854),(1424,96768164479022),(1425,76473708761182573084483798),(1426,16711950450),(1427,569507430025630377624581038102),(1428,8634067138824709439682),(1429,120409074057375),(1431,139104530301109),(1432,13356005721448725102666),(1433,13208413748962376736809),(1434,113652604392412726822567977),(1435,9187505471139035340972),(1436,134702725243050),(1437,114852675792886373922201692),(1438,93696068076206599713513494),(1439,193521630584924),(1441,71032730812568315580629148),(1442,8486322025807343861928),(1443,132506990485680),(1444,563013732679901244),(1445,13208337187768711651403),(1446,1657386792527921249),(1447,8597218666330316988586),(1448,1058448728514699406),(1449,132506722107537),(1450,69518621698681124309262435),(1451,4722848400468722704410),(1452,123616354679158742884614178),(1453,8634062617628936134794),(1454,9150638968851158327395),(1455,15200693644017212915800),(1456,127005338452137),(1457,1089973926577488042),(1458,3514711),(1460,76473708765688922161709228),(1461,12618090910408166268950),(1462,120960977551507),(1463,93469629595694),(1464,626470808524578760987141374156),(1465,2974031),(1466,120409073991837),(1467,284752808613771781502900035606),(1468,596757225045801650684908077250),(1469,11437499272096353927190),(1470,1049465718582927530),(1471,792729753027223687),(1472,1085463728873529489),(1473,129205167055002),(1474,1085463729074946190),(1475,13023865240132715405329),(1476,1058448727910498350),(1477,995414826875093046),(1478,1630361895557619754),(1479,1558366974286454810),(1480,8043483056850581823504),(1481,133603213615274),(1482,1058470171877130378),(1483,9335137999114123043026),(1484,1040428282691272873),(1485,12550750355),(1487,117570471080877648846643206),(1488,1008905284121591904),(1489,1103514961828012178),(1490,13577871061738244931632),(1491,34760011924705551143452694),(1492,1950085030084952078),(1493,896344759033901351275193958474),(1494,873796744135131270),(1495,12618090910408099020822),(1496,102816082509963),(1497,7158124910807975280774),(1498,8634085135073625366571),(1499,9335137998015148204232),(1500,32644945066119525420056590),(1502,9335151502766045298844),(1504,111829918476942290041921591),(1506,576524531696025650),(1507,3022976),(1508,11437499272096421175334),(1509,16174743725),(1510,1360113478899384337),(1511,70729023428980979902242951),(1512,986404327542382734),(1513,963870386017198219),(1514,1089992620221554834),(1515,8486511180284925698087),(1516,86871082655759),(1517,1504258906229702670),(1518,569517102982069618609310728327),(1519,13577380161131920097297),(1520,1008885488952279121),(1521,1932092074401251350),(1522,193521630584920),(1523,1558366973212639258),(1524,1085496717980573866),(1525,13577366650333306880080),(1526,2744448),(1527,12987084357369814802520),(1528,16980475997),(1530,139104463233197),(1531,8412526042313250930856),(1532,1085494517749383337),(1533,873801143859667114),(1535,126454441107527),(1536,133055739748507),(1537,98967590600862),(1538,981871590655615111),(1539,1139547061408858292),(1540,106665178685613),(1541,111227005224261898960961584),(1542,842260551761551502),(1543,7158151948349799022735),(1544,120410080764051),(1546,101716571013289),(1547,8634062613231090950282),(1548,480374841093338395980164317318),(1549,16711590064),(1550,788217356300238983),(1551,102816753819818),(1552,7302553858654636807934968194588744),(1553,9150287705671201398812),(1554,9150566928848098377817),(1555,72846340947976033335263408),(1556,2973824),(1557,810742502202146832),(1558,69520060742900351029821599),(1559,1504261105521393734),(1560,788217355763310608),(1561,968370137823658119),(1562,8634062633022300250250),(1563,8080642281020750913695),(1565,9150593986187239162008),(1566,102815747006607),(1567,8929066406522781909138),(1570,139104933011692),(1571,8486321992267675230262),(1572,118209714634806),(1573,1139544862251368620),(1574,76473561182699992212930731),(1575,8670987648018593210506),(1576,1058470170803527855),(1579,1053944579802652841),(1580,16712016048),(1581,139104597450987),(1586,1103507265045233832),(1588,13355929156955920621615),(1589,1053965472737525835),(1590,13208337187767973240879),(1592,1080994218401956011),(1594,9150404799260976144438),(1595,74959009283906837427200087),(1596,1008923974476701785),(1599,711652312129216601),(1600,133603213615258),(1602,8080547694432385982598),(1603,1117015867252736089),(1604,1135035757280059467),(1605,8634085150470546735193),(1606,8929233021562488823895),(1607,12349464749),(1608,96768768655499),(1611,132503232192670),(1612,8892344068353730928655),(1613,136901614207134),(1614,15503442034),(1616,9298280541963685331113),(1617,15705317482),(1618,9298167934925336166493),(1621,1053963273782313164),(1622,12322888965331752443921),(1623,15235178663),(1624,1116992774958588056),(1625,120406858768467),(1628,13208386729564038815782),(1629,12282405040),(1630,1134986279256858705),(1631,9297861653862831333457),(1632,8744810635517526139046),(1634,549957784193497929607120731413282958934050),(1635,16175112368),(1637,6604718092144692322448),(1638,53199193171153891257041030),(1639,1080962878159519856),(1641,10603986960),(1642,10604126289),(1645,24846642980786600741089406530492738447876611440646),(1648,1026919682966675598),(1649,1116991675178483832),(1650,846824135148410040490903928854),(1653,12322888965331752198158),(1654,1053945129424298158),(1655,76171476923427309207920729),(1656,139104060448987),(1657,16174735529),(1658,139104395952301),(1659,13651113095330339184727),(1660,1139547061408899245),(1662,711654509138894875),(1663,1062978719843836079),(1664,124806650757288),(1665,8412557571359201657000),(1666,9298249016208954138736),(1668,9150404784419448447030),(1669,12349464745),(1670,16711540905),(1672,113643749955257346237980728),(1673,1058452577610760367),(1674,990912328102273181),(1675,103367622207080622914215958),(1676,990912328102002771),(1679,9298240006267967250602),(1680,1080950781651591215),(1681,120410617364555),(1682,66195846802871445708161179),(1683,11437499272096421175318),(1685,102816082665619),(1687,4746653355894328173782950527434919),(1688,1026919682966642856),(1689,1035926881885814886),(1692,108203104088588605979025455),(1693,1062225701984066208323351543830),(1694,1008885487811026959),(1697,792729753027199111),(1699,122408351372412926619615298),(1700,123315045737123898500644930),(1702,123617129618052973334986786),(1706,1914089222441812010),(1711,1053910490579599466),(1717,132503299317935),(1718,9335137998015349260457),(1719,1085497267669672112),(1720,1139544862251368629),(1721,8855401009271242760281),(1723,960671695881713977011655163933),(1724,13872496542763753201720),(1725,139102986379445),(1726,130875075122086897862885390),(1727,139102986346672),(1732,8855139796093801996316),(1734,8855491099955487432747),(1735,1080963428250927248),(1738,8670956114573656211590),(1741,9150422813660022513722),(1742,1139543212648358057),(1744,1080990361923018823),(1748,8043483056850581823569),(1749,9298275989428407902297),(1752,9298239962829606887517),(1754,9298122867041077305433),(1755,8486186877131357364311),(1756,981863889644150799),(1757,102815747006621),(1759,76473450479738993033724076),(1760,626472622208528154501460738222),(1762,9335142492817742848157),(1763,9298239962828600221777),(1764,9298212957725321977899),(1765,12281905238),(1771,1135039612953878697),(1772,131951999328337),(1773,7896044216647773003834),(1774,7895909108658951888924),(1775,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c2ef8257126d 0x191449d8933136e 0x122410989390c7a 0x85c11c89bd14ce) (w 0x1840d588bd0422 0x24ca0d5c9351142 0xe7c49c863f0a46 0x24d403081ab0276)) (q (w 0x127a030c2451142 0x24bc4758a27111a 0xc2a0d5c1df0a46 0x1fac49b42138cd2) (w 0x645a281d5144e 0x190c342893d0356 0x24cc291865315fe 0x223414241ab8c7e))) (q (q (w 0x169c10a8b451142 0x2bfc49982130356 0x62432986430c7e 0x16c56282dc8357) (w 0xe7c0c4818f0616 0x17e449a80610356 0x85434286c28357 0xc2c3ee85050cd2)) (q (w 0x84e3218189031e 0x79c1b0c5091141 0xe1c5a28360870f 0x2bfc499890b0426) (w 0x194c321863f0c82 0x225a109c5f90312 0xd862fc818f053e 0xe7c1b0805b1179)))) (q (q (q (w 0x1840d588d50426 0x215a1b0c9350bf2 0x29ac13282f10236 0x24741fb88f115a6) (w 0xe1e558893d0c3a 0xe1c60882810711 0x24d4325864d1216 0x24ec2fc8c07134e)) (q (w 0x148c424858e870f 0x2adc1c3893314c2 0x75410a8c07134e 0x2354109839f06c2) (w 0x6240c785f90356 0x14e0308053126a 0x2b544b88165101d 0x6ae450819f14c6))) (q (q (w 0x66c2a6843f14a5 0x1bd43b582f90302 0xe344d18a9513d2 0x2b244d3868f110a) (w 0x79c46a845f142a 0x23ac10081d50356 0x24ec09d892f10fa 0x191c4858649117a)) (q (w 0x18f44bf89351266 0x6ae02989390c8a 0x22844de89a318d9 0x6240d58b450427) (w 0x192445e813b00c2 0x25fc49986471216 0x14c49c86450c7a 0x186c56489788357))))) (q (q (q (q (w 0x24f41098b4513a6 0x1840c4897f0356 0x22f431e893b0276 0x24cc323890b0c92) (w 0x6ae02989390c8a 0xbbc13284db054d 0x37c025869c8427 0x13742c886a1015a)) (q (w 0x77c31382ab054e 0x159410988d51592 0x2adc4d186f518da 0x269c4de868f0f76) (w 0x2d14450819f07b6 0x172c2d38215127a 0x242c0d5893714c2 0x4ec49d8933117a))) (q (q (w 0x18f432286490c8e 0x8040c480531272 0x24d4497887d11d6 0x172c530405380c2) (w 0x9bc4df40618312 0x4ee1a18558815b 0x6ae5098d210445 0x8063ea82c10fe9)) (q (w 0xbba109c6931359 0x184c3a786850b2e 0x2c7217cc6450c12 0xd0e005812b0cb2) (w 0x22a21b0c1d51395 0x10b45de43878186 0x12ec56d84be8713 0x962488024873f)))) (q (q (q (w 0x10f6430869b10ad 0x24ca22fcc0b10c1 0x228c433446794b6 0x1f5223bc85f10c2) (w 0x32cc22344db88ca 0x14164418a030f6a 0x1792296c337175d 0x35cc49b454d978e)) (q (w 0x16ae3f888568b0f 0x177e3608be1126d 0x26222f2c61d12f1 0x13fc49346278d32) (w 0x215c52581228c73 0x2352091c01902f2 0x198e570878f0d32 0xee2339c69510cd))) (q (q (w 0x2a7c0ca469f8796 0x165c39546d5838e 0x6a42b98b990ab2 0x36c22441a995ca) (w 0x2e9a3b5c4650e1f 0x4f43ad47eb8666 0x1fc617782f30706 0x120a451ca031105)) (q (w 0x292402d48a98c5a 0x4c650981309233 0x4c467e874d0951 0x4c6426885307ee) (w 0x37024b1c89b10bd 0x25c60bc864d0c92 0x1dd4655842b0f8d 0x1976126865c92f3)))))) (q (q (q (q (q (w 0x309a4c4c18f112d 0x11ec4e742e785ce 0x26242e7499789be 0x18cc3ce49c798e2) (w 0x118c289479d864e 0x279e05f81489393 0x144a37bc53f0ded 0xcac2af4a178982)) (q (w 0xb1609282c48abf 0x15d2513c1ed17d1 0x1a5457443298652 0x139e27387748aeb) (w 0x70a51cc00f1535 0x1a545f741c38d36 0xcbe197879c947f 0xe723cec69900b5))) (q (q (w 0x1a44549439d874a 0x291e0058b5a874b 0x1f72405c00b1015 0x331c01247dd8c86) (w 0x296e3bb8ae2804b 0x97a53ac7771511 0xc941d0425f945a 0xf660c683d88743)) (q (w 0xda2167c32d059d 0x1a4c54c4369831e 0x2a4e34a8aea9513 0xf5a35bc3110d6d) (w 0xc8c19743d783e2 0x1e76329879c865f 0xe8254ac6971529 0xc84167432d865a)))) (q (q (q (w 0xe86348889c859f 0x83a04ac69b0129 0x1d4450b420f831e 0x246e48d8618913b) (w 0x1862073c0e71839 0x2b52392c7250636 0x13a50bc19f0aba 0x13e178868705f2)) (q (w 0x189a54cc4630c4d 0x5ac42b46278582 0x26ba54ecbd91537 0x148c26f833706c6) (w 0x236c46a88d111b2 0xd5c42e436391be 0x19342ea815d10a6 0xd5c49948d18b4e))) (q (q (w 0x105c2d388d11216 0x25e43e383ed0d06 0x193427385d51956 0x259449c435780b6) (w 0xdec06c86b6882f 0x164c2248bdb072a 0x280c4f0880f18d2 0x1b843728155156e)) (q (w 0x1d411188570dbe 0x98400c86630fd2 0xd2c4d78a3b0472 0x287419b82cb1976) (w 0x23b449984671742 0x137c497887d1216 0x28b4679841706ae 0x1934273836317ea))))) (q (q (q (q (w 0x328c49a40d980b6 0x1a1a06cc0d906af 0x265a1b1c4df12f2 0x32ac1b188d1880a) (w 0x139c26f89fb1402 0x16e61b885b886c7 0x123a46cc5cb01dd 0x242c5018155190e)) (q (w 0x28ec3bd81230c9e 0x2e842d382cb0b1a 0x24d44be8cf30d12 0x2fd449c83b508ce) (w 0x247432486fd0eea 0x48e32689331232 0x10ac318864f0f8d 0x16fc5cb85c911b2))) (q (q (w 0x293434c86890d0e 0x48a165c91900b6 0xb2c02d8a4d0d32 0x21940a788408247) (w 0xee3918a410076 0x1fd4165c15910c9 0x123e1bb86991552 0xec24782cb1bbd)) (q (w 0x3ca01dc3770d32 0x1c8a079c9190c9a 0x2bec65685a705c6 0x25ac2738dcb0a46) (w 0x24ac32689590c92 0x22bc4b889610076 0x24ec470894d01e6 0xee3fa805b1232)))) (q (q (q (w 0x1b944f08cad1b95 0x1fd401d82390446 0x22bc4ac893b1bbe 0x25c402d88e10f1e) (w 0x193448c894d01e6 0x192467c403b8596 0x4f425987568597 0x16ec2df89750b3a)) (q (w 0x192467682f10dfa 0x33cc1658ce31a06 0x246432680f30076 0x16a01dc903129a) (w 0xee01d82e3949a 0x186c3278c8701b1 0x262c48e85a70d0a 0x148c55b8b8d18d2))) (q (q (w 0x192411189390dbe 0xb7c4b88663126a 0x1d411c864d1266 0x246465d82610fd2) (w 0x1a6449880f30032 0x366171805b0076 0x1bf42ce84b30769 0xbc432485bf065a)) (q (w 0x36446a827319da 0x3cc32689190246 0xec02d86991262 0xb2c07740d985c6) (w 0xb8c02d86991232 0x6a01dc0d90076 0x16c26f80d982ba 0x36402d40ef8076))))))) (q (q (q (q (q (q (w 0x3bc2dd40f38076 0x19241b140ef81e6 0x3cc0ae878901de 0x2202077c03b00b6) (w 0x218c327885308d2 0x217443281150c92 0x1934077885506ee 0xf941288cba81e7)) (q (w 0xb2c6798d031806 0x216c2c180f3109a 0x217a079c05b0036 0x16c00d80f30b76) (w 0x5a43fd8163103e 0x2132079c03b02ba 0x217c676837712c6 0x6442a85a70b7e))) (q (q (w 0xf9432781308247 0x18c414b837510c6 0x216c0b181230d0a 0x1304077885510a2) (w 0x8e4079805b0036 0x6403a8c9704ae 0x5742858cd304a2 0x3cc6b780ef8076)) (q (w 0x33cc60140f38076 0x3bc65d80f30b96 0xec0ae805b0036 0x3bc3c4805a81df) (w 0x294a01dc03b02ba 0x2194430885d17fe 0x28b4168405b90a6 0x3ce321803a81df)))) (q (q (q (w 0x26746da87a91bb9 0x4c65f686aa8247 0x1d443381590fed 0x267465f87b484e7) (w 0x36d4263880c8597 0x10e428b851508ca 0xb8e5608b5085a3 0x313a196c38301f5)) (q (w 0x1bfc51f42e385c6 0xdd668f823286c7 0x102247c9531505 0x2d12020c10b02ca) (w 0x2c04446ff83d2 0x16ac2ee4723800a 0x1dee644892c8eeb 0x1dee3bd869518d5))) (q (q (w 0xf7a339c67310ad 0x1b0c48e89351092 0x2c420c84008f1f 0x217468888648163) (w 0x1a2438e830a8803 0x26a42004419978e 0x2741ae83e68e3b 0xc542f885f50b92)) (q (w 0x24ec04a8966813b 0x6245158d0a87cf 0xedc4c78be09103 0x23665b983b6915f) (w 0x30ba3bac77510ad 0xcdc22248df947a 0x12ec5ea84be9217 0xc0e14683029233))))) (q (q (q (q (w 0x120653a84810a3d 0x24e60cb819f16dd 0x1246216849116f1 0x204a4a9c0f30001) (w 0x242c22388c301b6 0xe3c187836a9217 0x2d942f7438f8766 0x258e5ff84448bdf)) (q (w 0x214c0ba84690fc9 0x25ae0d6823692cb 0x6a4b2c9650ff5 0x33f43a24971964a) (w 0x25d632580008e8b 0x1e2c425497987ee 0x169c550498b90ca 0x263e2fa85f30ab6))) (q (q (w 0x25d44cbc3f71045 0x6c53f81690ff6 0x1914431863f10ca 0x29f442a864d1096) (w 0x25d642d885113e6 0x94400c8bd91421 0x14740b5898f0472 0x25d442e88670982)) (q (w 0x27cc53f801b10ca 0xb04431885b10a2 0x263e42588650ff6 0xb044c7871d10c1) (w 0x6c43289750ff6 0x216c42889f314fe 0x3cc0b4884b10c6 0x10d24c7c6430e3b)))) (q (q (q (w 0x212c4298175079a 0x2d0c00c819f0c82 0x212c37e81690dea 0x2134260871d131e) (w 0x218c109874b0046 0x29f442a83db0f76 0x2184349868f0d62 0x25d442e89f310ce)) (q (w 0x216c42884ef103e 0x10d41578176879b 0x163c0ea864110a6 0xf3442f857d14b2) (w 0x2adc5588023109a 0x269c3a587bb0d62 0x1a4c10983db0d1e 0x29f442a84c110c2))) (q (q (w 0x13bc40f89f310ce 0x2174431885b10a2 0x1c72011c71d12ea 0x18f4011c023011a) (w 0x19240b4896482ef 0x25c4323886510ba 0x17e442d885113e6 0x8e4ba81770046)) (q (w 0x5de03a824114d9 0x112a109c2450031 0xabe1fb866d1486 0xeda1e6c15d1099) (w 0x16a45f544ef86ee 0xbcc1c382ee8d27 0x26b43a5827a870f 0x25c612e8bf88e3b)))))) (q (q (q (q (q (w 0x1bbe55886ef1781 0xf662df87c307b1 0x21544318bff175d 0x25d660282f28f87) (w 0x1cda4c7c1c70615 0x2abc5e249a98f12 0x21924d7c3f7086a 0x157c23d45458a8a)) (q (w 0xb0407988268abf 0x2dac521866c94b3 0x36a44ce4a4387ee 0x29643fc4a838f6a) (w 0xc6c18b85a494b3 0x2cf42234aa183e2 0x16324feca0513fa 0x23121c6c38d072a))) (q (q (w 0x118c4ce4395988e 0x2ace0ef89b6955f 0xed255cc9cd113d 0x282a1dac5bf1606) (w 0xfcc5c6804d0676 0xeec1c6834d07fa 0x13bc3d885230d72 0x26f458689df06ee)) (q (w 0x1692026c9ad0e96 0x27521a6c59d1372 0x119c5d549b9976e 0x2432505c937126a) (w 0x14cc48f894719ee 0x153c3fb45338a72 0x100229cc7e70fea 0x267469d454f94fe)))) (q (q (q (w 0x2d94223490d935a 0x1a6434a8d5e888f 0x143c2eb83a0923f 0x3622287c3db0ea2) (w 0x2d622ebc5d502ca 0x19ee33d85e3051a 0x16dc45582891989 0x351c2eb867b0b52)) (q (w 0x197c0e085671a92 0x20ac4108835086e 0x1e3452c84cd0c3a 0x29e41ed87bb0f56) (w 0x209a2ebc6971106 0x16dc4a3c0f31a9a 0x14346a48b350cf6 0x1eac3dd85d708de))) (q (q (w 0x208441a83db0f1a 0x175e30e86971056 0x20d441482fd128d 0x263442042fd9042) (w 0xaa405783fe8cf7 0x3cc145882715a6 0x2d243ed82090d4e 0x1bd453c84030a4a)) (q (w 0x34442b4868f1106 0x11041ed87ab0cc2 0x35246a38a290ec2 0x19ec231846f0a1a) (w 0x1aa426684d10bae 0x1a5c4158821106a 0x20cc420861d0ce2 0x22ac1458cc4815f))))) (q (q (q (q (w 0x1a5c3308d110ad2 0xc12104c5b70c3a 0x82414682fd05be 0x16d438b86d90df2) (w 0x27c41d08a790b6e 0x20ac41088351106 0x1eac30e8a890d2e 0x1a5c235846f07b6)) (q (w 0x82605788331082 0x8241ed850f16bd 0x187434b8833015e 0x57440f40af9082) (w 0x1f4c3e740af815e 0xa2e1fb8b768413 0xa36433888510c1 0xbf607a80f10e35))) (q (q (w 0x2e9a182cdb71265 0xef458943ff866e 0xdd45c986fc8a1f 0x7c4357825119c2) (w 0x15a6320800086eb 0x11cc645864112c1 0x6240f385c28b6b 0x5540af83868b6f)) (q (w 0x323c5c285b714e6 0xe1e07983a303ce 0x55401683a70111 0xe9e0f38231170a) (w 0x16de663823f17ed 0xe1c2db81d31475 0xe9e33883a70946 0x123a1b1c47306c5)))) (q (q (q (w 0xd8c3fd448f8ce2 0x28ec15b885710ca 0xe9c25183870ab6 0x19822dbc6711492) (w 0x2a5c4c28c8714f6 0x22f449d8ac31106 0x3cc52485b7091e 0x19c425183870ab6)) (q (w 0x79c59b43a7874e 0x32842b78b451476 0xe1c66380f3074e 0x20621d3c6710946) (w 0x215c43283630bca 0x2cdc52482c30c8a 0x5940ac855b198e 0xe1c0e982b7074e))) (q (q (w 0x2d3a1b1c6710946 0xd8c0f38a730ade 0xe1c1d3816501e6 0xd8e51d86710946) (w 0x22f44078ad51275 0x7c468f86d2870f 0x123e3488aea874f 0x20bc64684731599)) (q (w 0x5640aa87f31032 0x105c43183f90a16 0x130c1e1871687f3 0x131423687b5133a) (w 0x8d220bc9ad13ba 0x9441b1446d84a2 0xc401589b486c7 0xc616082aa8057)))))))) (q (q (q (q (q (q (q (w 0x1c3a261c3c70f51 0x7c459c45b788d2 0x179638f8bb68baf 0x2d1c33dc25f0be5) (w 0x79c07989888d23 0x1aa626087b48d2f 0x173c63881891689 0x762f2801c8da7)) (q (w 0x180a2f2c5e9169d 0xfd430346f98cee 0x1e1434e83c504d6 0x17640d1828f0f06) (w 0x12c010820b037e 0x32e41138a6306a2 0x26f44d1868f1426 0x24541c889a71562))) (q (q (w 0xbfc4f841a38a46 0x9ae30e8b488417 0x1fea1c8c64707f1 0x32c41d143f582ba) (w 0x30ba2ecc0f304a2 0x169c183470f97da 0x1e0e32283f88e3f 0x1d24586871f0d09)) (q (w 0x18f41fc471f8d72 0x206c0bc88168e93 0x20743c2c6990d36 0x1d4435a47d38d2a) (w 0xfd440746b58f1a 0x197240cc7850fe7 0x83c16e8b690c96 0xf6c35a48218a62)))) (q (q (q (w 0xfd440788170472 0x94412787d51032 0x1d0c3b3880c9057 0x70c0b687510252) (w 0x4343ea83f90a16 0x2cac1ef880c8e87 0x2024689881502da 0x5643fd47678a16)) (q (w 0x20d43b387f2906b 0xa4c14d8687027a 0xebc2d38819153e 0x3cc49f8b6303aa) (w 0x163a3b3c82b0616 0x208440985231852 0x20542d381d50ece 0x344c49f83af16c6))) (q (q (w 0xfe440c882b0616 0xbc23b3c0f31012 0x1fce0a28087139a 0x2740d48bff0f95) (w 0x17d461383bd190e 0xa6c31782dd03a6 0x191c0008175009e 0x28b46048b3701e6)) (q (w 0x2fec176806d0616 0x173c192849c8353 0x21943c4890e893b 0x2cdc15b80f30002) (w 0x312c30d830b145a 0x1fec6048d130352 0x19145ff41a98c8e 0xaa43798b650892))))) (q (q (q (q (w 0x1fec432884b08d2 0xadc0d482f104ca 0x28b46048b370002 0x191c07981750616) (w 0x3bc318804e8353 0x28b436a81c705da 0x8d43f981a88c5f 0x30245fd81ef0c5e)) (q (w 0x302451581a98616 0x3ea36ac30b0ce2 0x3ee1778c151726 0xcdc34c83c90e75) (w 0x30c427988ed1576 0x23d4428815d029e 0x3ec31782350c8a 0x28ac4048c7701b6))) (q (q (w 0x241858a2d0ce2 0x22dc18b8013001e 0x18f448180f30002 0x214207dc6d50632) (w 0x3ec0798a7302aa 0x3ee18586d50c7a 0x3bc5c986311899 0x3ec1288249048a)) (q (w 0x2be43738c5081f7 0x2ab2317c6871706 0xbbc5c18057195e 0x125c42b46d583e2) (w 0x42c22d87d910c2 0x9c4ba84df02da 0xac0d689b5028a 0x18bc37e86d502fa)))) (q (q (q (w 0xbbc5cd82951542 0x169c5c181f1027a 0x3ec34286871896 0x3bc184824f0472) (w 0x215a36ac2510492 0x2472373c865141e 0x36c1998451148a 0x10c43b8bb3006e)) (q (w 0x321c27d87570642 0x4a40a181210ece 0x130409e883f02aa 0x3cc00080fb07f2) (w 0x36c4864451821a 0x4a43b38c8710ee 0x3cc00080fb02aa 0x1064158473b949a))) (q (q (w 0x2934228873b0dce 0x18dc184824f0bbe 0x8a411581ef0c6a 0x94414b82f11672) (w 0xac612480ef0daa 0x127467887890e39 0x3ec158815d02d2 0x175c12880f30002)) (q (w 0xbc408686350c6e 0x92407786d5052e 0x2c6c00987ce8563 0x1a1c516815d0bda) (w 0x23b434c87b48833 0x292c38e44519206 0x40b682c90506 0x8d40d68bb28593)))))) (q (q (q (q (q (w 0x114416481450242 0x130409e8419190e 0x2a7c14d810d0d0e 0x28ac0f788211ad6) (w 0x2d8c0f889130ce2 0xac418580f3127e 0xac449f865101f6 0x2622158c0fb01e6)) (q (w 0x3cc07d82b103ce 0x231c34d88bc81f7 0xb263e9880e8563 0xc2c0c78669180d) (w 0x26244e982150422 0x18b4658441981e6 0x114607989d30422 0x1fec43289a91095))) (q (q (w 0x18b43fd886508d2 0x254224ec0010c36 0x1064079849d0c7a 0x2c541488cb0893b) (w 0x18b60c480f30d12 0x4f424e875b0b45 0xbcc177816b0c5a 0x127620c80fb08a2)) (q (w 0x12740bc8a731795 0x12760ae80f302d2 0x168e42b8a9910c9 0x13044c88cf51341) (w 0x442b85a308c6 0xadc0b28155093a 0x21822d1c0f305b6 0x118c69087d9092e)))) (q (q (q (w 0x1a144c385a710ae 0x127400085a30c36 0x55407d80f30032 0x55416d886502ca) (w 0x215c4d085dc8b47 0x1a2462284c1149a 0x168c1858bcb042e 0x127420c815502ca)) (q (w 0x22f44cd880e8b47 0x1ed449d46d58f6a 0x13046438a4d0daa 0x95410b862d188a) (w 0x3cc000830b1796 0xbbc132849d01f6 0x85e20c85a308a2 0x168c10b863d05b9))) (q (q (w 0x3cc0c781890832 0x215421e89ae842f 0x13041fc816d09d6 0xdbc3f5885484ab) (w 0x270c1b8825509be 0xfe40bc80010b3a 0x186c0ba87210982 0x96c0e681cf0d02)) (q (w 0x3cc10b80ef115a 0x95631a8a2d0c7a 0xf940fd800b0501 0x3cc31a889704aa) (w 0x95631e821701f6 0x304421e85df1219 0x96c337845b0a36 0x22b40e581cf0b32))))) (q (q (q (q (w 0x18f407788970502 0x312c34280f302ea 0x10660bc821704aa 0x1d5c1a280370e11) (w 0x16640fa82ed1232 0x1fc42d2408f811e 0x29431f81b1011e 0xa440b581610142)) (q (w 0x62c14982750616 0x3cc390863d0832 0x954625868501f6 0x33a047c179042e) (w 0xa72050c433016e 0x146c0b640a585aa 0x72c0e7825b0cde 0x28405280ef115a))) (q (q (w 0x95404782f1027a 0x10b4337408f842e 0x2ef445681cb039e 0x284052815d01de) (w 0x2860a782f11656 0x57433784f30711 0x22b40e581cf0b32 0x3cc07788970136)) (q (w 0x5e46258685029e 0xc2c0ac8290814b 0x284052818b0526 0x332a050c1790d0a) (w 0x5ea052cba305da 0x1d5c31f832117ba 0x4840a2814309f6 0xbc41f28b2b1162)))) (q (q (q (w 0x7340ae8159014a 0x3bc44b88ad038a 0x53c05086350862 0x85c07d80f3011e) (w 0x13243a1408f8c7a 0x161c2328ddd101a 0x1f5424b88168143 0x125c3e08a62814b)) (q (w 0x177c44840b78d36 0x2dc46389271376 0x41fc80a1014a 0x177c0bb40a18b4e) (w 0x22f43f489371266 0x18fc00c80a1014b 0x40a7815d1656 0x96c11c81d502f2))) (q (q (w 0x85c17880ef115a 0x1aec44b868901f6 0x28631e80f3011e 0x2f640d5873d0f85) (w 0x6435d889703aa 0x18fc2d7817901e6 0xf942cc80a102ea 0x18cc34480fb0002)) (q (w 0x18f407988970d0e 0x1aec07788ad04b6 0x24da050c217011e 0x24cc45e87e902ee) (w 0x5b205bc5df1142 0x2c7c42540cf9832 0x640ba885d17b2 0x18fc0a080cf02ba))))))) (q (q (q (q (q (q (w 0x2e40fd85c500d2 0xbb400280130016 0x96c05082651746 0x3bc44b88ad03aa) (w 0x23c34386890d76 0x85c07d80f30c7a 0x2d8c6c7830a80d3 0x2172047c0f3112e)) (q (w 0x21844328789142e 0x28600c87fb1096 0x1a407d800102ba 0x2ffc22440b981e6) (w 0x67c15586f316ca 0x124c42e898b08d2 0x640ba87fb1096 0x85c07d800102ba))) (q (q (w 0x2e605c80f300d2 0x33e3188277009d 0x24cc49b855d070d 0x506526893b17ae) (w 0x2820bbc60d0ca1 0x3cc000806901f6 0x205c06d88c68143 0x5642ef899c8357)) (q (w 0x400c81410142 0x1a45268c8701e6 0x145a050c0fb0172 0x5643ea8141970e) (w 0x64409878502ea 0x405c8069190e 0x1f541e480fb01e6 0x6c6079817502b2)))) (q (q (q (w 0x230c3ef83c90281 0x640d880db149e 0x405c8069190e 0x3cc0ba815901f6) (w 0x5041f588bc8283 0x50605c80f30002 0xb0415585ef0de5 0x2f5c49988bd101e)) (q (w 0x1a464380191276 0x3ec07980010172 0xb0424941b18282 0x112439e86f50556) (w 0x85c42e819f066e 0x1a464380a10032 0x3ec07980010172 0x32b410040a18282))) (q (q (w 0x1ce437a89df0556 0x67c19b84490e7a 0x1a464380190397 0x3ec07980010172) (w 0x2840ac81b10282 0x297441787ec839b 0x321c0508159039a 0x2860d880b900d2)) (q (w 0x6c40a081590395 0x321c00c80a11026 0x3cc00080b900d2 0x28605087fb01f6) (w 0x5040008c870fc9 0x230c03480b9149e 0x312a050c0f30142 0x2e61f28b69052e))))) (q (q (q (q (w 0x5060948c111231 0x1da4066861f0849 0xce419a80d50886 0x50445d84c90e82) (w 0x22fc436800107f2 0x19141b885170eaa 0x1d4451e83b91192 0x1d4451e8aa90a2e)) (q (w 0x22f452783c90a2e 0x2840a7815d104e 0x200c034800118ea 0x3ec079889500ea) (w 0x3cc3ef80f31096 0x3340ac884a819b 0xccc39540cd81e6 0xaa43798b650892))) (q (q (w 0x3566b683e504ca 0xf94625860d1225 0x156419987cc8363 0x19145b183af0b2e) (w 0x74c06a8a4d0362 0x96c18582b7038e 0x16643f841b181e6 0x736354832c8397)) (q (w 0xe6c14b80e509f5 0x72c344868504da 0x145c4fe875081cb 0x215c1608dd91322) (w 0xfe452687fb10ca 0x5d40d880ef019e 0x3340b58159190e 0x407d80690142)))) (q (q (q (w 0xc2a0e5c21701e6 0x3bc0e5826106d2 0x56464381750362 0x85c07d800102d6) (w 0x33405080f300d2 0x265c55e84fe8363 0x124c42b88550397 0x5b46e287fb1496)) (q (w 0x33407982170002 0xfe40348c870362 0x20c434c81ca83eb 0x227434341cb9082) (w 0xb0439b861b13fa 0x224212ac2431256 0x1fd449584c90792 0x9540a781cb0d32))) (q (q (w 0x20320e5c14f0396 0x72c3c287f90486 0x2f9c2dd41cb829e 0x99417883e5021a) (w 0xfdc37a8a410552 0x339448e873d0e6a 0x3ec00081cb1586 0x6c406680f3042e)) (q (w 0x7d41fc8069190e 0x166434241cb819e 0x2c2c0a0829703f2 0x33c0fa81cb1656) (w 0x3520e5c21701f6 0x15cc18582b7038e 0x40e580ef04ba 0x334079821701f6)))))) (q (q (q (q (q (w 0x3560348c870142 0x72e3c2854312e1 0x73651681cd07c9 0x2cac08687af1019) (w 0x316c260829705e2 0x33c1fc81cd0b76 0x203c3c281cb01de 0x321c06a817501b6)) (q (w 0x1a410b80fb0002 0x35606680a101e6 0x28b42df865b0b75 0x72e05080d50c8a) (w 0x73637a898b0551 0xfdc40684691255 0xfa0fac4490896 0x14744f9836f0052))) (q (q (w 0xfc00481ae807f 0x1cf40fa83330e56 0x137c34285e9039a 0xc2c19682970936) (w 0x28b4000818b06d2 0x5740ba80cd0362 0x28432283f901e6 0xf94132806901aa)) (q (w 0x1c1407d82170396 0x3cc32281cb07ca 0xfe050821701f6 0x1fec43287891335) (w 0xfc034800104ca 0x356079815d019a 0x6cc31b85990b5d 0x6be26f8b1b19e2)))) (q (q (q (w 0x1e2442a88a31a2d 0xfe40d787fb10ca 0x3541f282ef0c8a 0x3ec000815d02ea) (w 0x2840798069042e 0x283a06ac03f0362 0x6be43288571342 0x6ce3998b910a25)) (q (w 0x72e40780db19c9 0x72c28981b31375 0x18e20d9cb6513ba 0x6ae49b81ab1376) (w 0x6bc0a781b31359 0x6c406680f30002 0x1a406a8a4d190e 0x15434240cd807e))) (q (q (w 0x2cac0a084e30b32 0x3346e2816d0252 0x85c07d80b9011e 0x35401f81b100d2) (w 0x26f201fc0a10c8a 0x15611284891496 0x1a62df80e50b39 0x98c0bc8bd900a9)) (q (w 0x8e400c8197038a 0x5540b281690616 0xfc07d821713b2 0x301409d828280ab) (w 0x102050c559062a 0x284506835f0922 0xd642f48559062a 0xf941768383052a))))) (q (q (q (q (w 0x3bc067865100d2 0x28b4079817904ba 0x5540b4830b02be 0x3ec10b89d900aa) (w 0xd1c2ac4069807e 0xd3443040a18ca2 0x365413e40cd8b32 0x2f640668b9b0b4a)) (q (w 0x312a06ac0190bbe 0x191406a83e502ee 0x332050ca4d0142 0x60c5cd85df17b2) (w 0xc7c19285cf15f2 0x28600c8a4d0142 0x2dc066869b10c1 0x17411e85df17b2))) (q (q (w 0x4050863f0fba 0x73c6c782390032 0x1a0433740a184c6 0x104c23e8599096e) (w 0x1f74197839d047a 0x73c6c78a2d0c7a 0xc2c07d816504c6 0x33610b803f13b2)) (q (w 0x287458386ad0d0d 0x28b407986510276 0x12da06ac009000a 0x354027860b0d02) (w 0x73c6c782ed0b32 0x2460280cd04c6 0x1540508003000a 0xc2c0b4816502aa)))) (q (q (q (w 0x276403480f302be 0x13e01f80fb042e 0x1694306875b0d0d 0x3cc02782ef112e) (w 0x1a46c7815502be 0x27640b2830b01f6 0x2e2027c03f042e 0x13c1f28c4b0c1a)) (q (w 0x140048c05019a 0x57c07980a10006 0x5540b281690616 0x3ec10b89d900aa) (w 0x2e8a027c069007e 0xcc202ac0c30c1a 0x270c259839b0eae 0x10c402a83e50b3a))) (q (q (w 0x3cc02786890d0a 0x85c0b4815f145a 0x1452027c03f01f6 0xef43ae88571496) (w 0x7544ea8bd91752 0x301c2608b391b1e 0x8e400c86890d0a 0x5540b281690616)) (q (w 0xfc07d821713b2 0x16fc2cb808e80d3 0x1c8437e855300d2 0x59402782f90a62) (w 0x1ad2027c03f01f6 0x218442b869b1252 0x6417981d50fb2 0x10b402040698472))))))))) (q (q (q (q (q (q (q (q (w 0xc27d875701fa 0x316c2e4823d03f2 0xa5c13a82950d0a 0x97411d832d019e) (w 0x13c17982f100d2 0xc2c0b4816502aa 0x85c01f815f13b2 0xfe0798a2d01f6)) (q (w 0x5e46c6869b1769 0x247a020c0190cc6 0x1a61ab804f8d36 0x3722047c641007d) (w 0x87402088d50d2a 0x782020c06903be 0x6640ce827104d2 0x224a050c2ab0552))) (q (q (w 0x293205ccba10d2a 0x2522066c6c3011e 0xbca067c0cd011e 0x101c4a882ef00aa) (w 0x3cc0668169019e 0xf3402040cf83aa 0x33e03481df019e 0x356499869512b5)) (q (w 0x23aa072c19f0c7e 0x5e404689050d2a 0x253c34a892e81fb 0x1dc414486be8283) (w 0x148c15681c1026e 0x18fc4ad819f1a72 0x7640b983f90142 0x50432985d500d2)))) (q (q (q (w 0x2860678179011a 0x1fa209bc64b14b9 0x18fc52441738d32 0x1fdc34a87e882ef) (w 0x3cc04684748307 0x293c34a8628835f 0x6be07981af117a 0x3cc0d8c64716c5)) (q (w 0x67c3d641b3807e 0x217442a8bd90afe 0xcb432584c109be 0x2f2c185823904ba) (w 0xbbc179810d0366 0x213442d801b007e 0x6bc0b5815d011a 0x75403481df019e))) (q (q (w 0x89435c8db88367 0x1dbc3b68a130e96 0x148c22c83330aa2 0x2ef452e842d033e) (w 0x13041fc86110c96 0x3bc1968647052e 0x6bc11c825d04ae 0x5646dd8069019e)) (q (w 0xfc5858a2d05de 0x29241798143021a 0x6cc525804103aa 0x7140d8830a838b) (w 0x7540798a49007e 0x2820d8c1b30082 0x1cf439c86f51346 0x24b431e83f916d6))))) (q (q (q (q (w 0x36c07e80411616 0x36d40ea81af0592 0x5e433981550872 0x1a540d980cf0362) (w 0x18f41ff83f88143 0x354535891d0ef6 0x36c05081771616 0x53c02081d5035e)) (q (w 0x5e433981550592 0x15a40d980cf0362 0x24d2020c1b101e6 0x1a54465404f809e) (w 0x2050c0f3117a 0x181c2a886410886 0x1b7c55880f30a46 0x1b844f282ad13ea))) (q (q (w 0xb22067c19f136e 0x36c339817782aa 0x33c3a441af8142 0x292431f80d50142) (w 0x29720d8c23904ca 0x192c2c783f90a46 0x5e434285a70c8e 0x8e411086df156e)) (q (w 0x6cc0cf81368367 0x13c0d88179149e 0x4de14b80f30082 0x293c06d81771495) (w 0x4dc000817781e6 0x6c40bc876301e6 0x97412b8041009e 0x44c0878aaa826f)))) (q (q (q (w 0x27a405582eb05f6 0x6746ef82230dbe 0x252c48082650332 0x21040bc88e1111e) (w 0xa1c0278a4b029e 0x3cc0bc8a4f12f6 0xbaa0d9c04104ca 0x27a408480ab0266)) (q (w 0xaa437986ed0d8a 0x2b0c41982c9190e 0x2354525814f02aa 0x99401f81b30d32) (w 0x3cc52782610472 0x13c0d881790ec6 0x4dc12e82570082 0x25ec0cf8a5d0c96))) (q (q (w 0x6c40bc8a4f026e 0x99402080f3009e 0x27e40ba40ab8472 0xb0415382a9033e) (w 0x212c43287fb13ca 0x3cc5ec82230dc2 0x5a40bc82610472 0x319209bc26502ba)) (q (w 0x10409b41b18a82 0x23400d41378156 0x2ac09b801b82ba 0x4de4a486c28157) (w 0x5ac6c741b38156 0x3cc454827f038b 0x6cc055821d0f12 0xfc3208788839b)))))) (q (q (q (q (q (w 0x5740d980ab039a 0x2e8c005823c839b 0x3cc2418119112e 0x46413f41cf9152) (w 0x73452688a9039e 0x6cc055821d01e6 0xc942e4867a8157 0x9fc10787048367)) (q (w 0x377a0e6c29301e6 0x1d4525815902e6 0x156419b8a5c82e7 0x163c22485210666) (w 0x1bcc2d38b0d16ca 0x71c15485f10de2 0xb7464380db03a6 0xadc52781550592))) (q (q (w 0x191c52580f30002 0x10410e8179039a 0x2ac185829304ca 0x18f452641cf809e) (w 0x7d4047827e83eb 0xa4c07981cf149a 0x7320e7c0ab0616 0xa4c079827f011e)) (q (w 0x21740cf8aa2839b 0x2c943228bd908ea 0x5740b581cd0bf2 0x3cc18582b7039e) (w 0x2ac1328041043a 0x36404686b2839b 0x1d40c141cf82ba 0x7340e7867302b2)))) (q (q (q (w 0x7d40728aa283eb 0xadc0e78a490142 0x2ac13280410616 0x5743c440ab839a) (w 0x235434c88e081cb 0x235434a88e2839b 0x292412e8ca0839f 0x73c06d8b7a83eb)) (q (w 0xfe432083e50002 0x63c05580f30c7a 0x27940cf81550592 0x18fc06a89b70dc2) (w 0xb541858239043a 0x83e05080411492 0x15dc05c825718b1 0x73a10bc20f1492))) (q (q (w 0xadc37b849f16c6 0x95c18585f101fa 0x3541fc81f50172 0x83c10b863f0c7a) (w 0x50402785d501e6 0x19cc52486530142 0x191c000401b8036 0x18dc34340fd87f2)) (q (w 0x172c2e487630662 0x2f2a0a0ca0102f2 0x3cc0c7818910d6 0x50434441cf82f2) (w 0x23b434c890283eb 0x85e5fa83e4841f 0x1a42110c647007d 0x5e412e823d841e))))) (q (q (q (q (w 0x1edc0ac8a4a8487 0x90e121801a84ab 0x463688ff17b5 0x1b944fa89e10c8e) (w 0x1040b982270dc2 0x5e4527819f04ba 0x2972131c0f30036 0x6c0bc82630c8a)) (q (w 0x9b646c859084c7 0x27213ac98f0e55 0x9740c6817904aa 0x89c3bc858e813b) (w 0x9d212ac19f0a46 0x29742b98bf9013a 0x98c1fc817304aa 0x10412e82430b4e))) (q (q (w 0x6c0bc8a4f009e 0x28740a0409d81e6 0x5e4516820f04be 0xadc1378aa28487) (w 0x65c01f830b039a 0x95452e872b0c96 0x90c1ae80f3149e 0xef413683770f22)) (q (w 0x2740bc804f0082 0x278c5ed425f8036 0x43228a5d033e 0x16f412f83f90c8e) (w 0x1041de80f3149e 0x73212fc01b02f2 0xfc0cb817716f6 0x297432585590002)))) (q (q (q (w 0x27941fc853104aa 0x88c3b186e10c62 0x1a14348823904ae 0x83c0798a4f04be) (w 0xddc3c8824306ba 0x13c02083bd04da 0xd9c00d809d02f2 0x9b41bb87910486)) (q (w 0x2740278041077a 0x112a121c01b02f2 0x18c430c83ed02ee 0x31b42ad85f70ec6) (w 0x27d43238001066e 0x89c1fc86e11406 0x1d3c52e819f04aa 0x293c02780ab0082))) (q (q (w 0x6c0bc809d01e6 0x52452541778486 0x1400580c10116 0xbac08684bf1232) (w 0x19140e683f904de 0xddc3258791007e 0x27a455b859106e2 0x2d4c11c82230dbe)) (q (w 0x10410e85710bea 0x5e40798a4f009e 0x22e0bb82430036 0x426083f7094d) (w 0x8e42f9864b0282 0x1dfc509874b0446 0x3cc1bb85910f02 0x7d2060c179041e))))))) (q (q (q (q (q (q (w 0x1040608791143a 0x6c0bc820f009e 0x5dc3bb808b013a 0x22e0bb87830486) (w 0x1a242608979094d 0x1e441bb83f901e6 0x5e41078b2f0506 0x95c3b1804f159e)) (q (w 0x12340e640c182f2 0x148c342861b07ca 0x2ac10e80c114ba 0x29040798a4f009e) (w 0x10411c82230dbe 0x95c3b18b2f07f2 0x2740b9808b0b4e 0x732060c01b02f2))) (q (q (w 0x186c301826f07ca 0xef44e585850d0a 0x2ac459783f90182 0x95c11187630dbe) (w 0x2ac020821d0472 0x169c0798a4f009e 0x5e404e81730116 0x22c2d386910036)) (q (w 0x6c0bc820f02e6 0xc2c0b482dc809f 0x2760bc808b81e6 0x57460140c1965e) (w 0x2cbc06082570283 0x58c0ae812e8183 0xddc49084df0976 0x235c1c280751136)))) (q (q (q (w 0x2504008800d1856 0xadc3228b2682ef 0x2ec0ae829d02ea 0x1c941f6841102d2) (w 0x2c6c27686470002 0x8840bb863114d2 0x2ac079823904c2 0x172c2d38a2d02f2)) (q (w 0x6c02780c10b92 0xadc0ba8b268183 0x5a405d829d02ba 0xc641f684110bda) (w 0x13b432380010e4a 0x3cc3188a691636 0x28b402781790156 0x5e4060808b0036))) (q (q (w 0x13a05dc01b009e 0x6a04ec01b013a 0x45438f40c19afe 0x20b40fd82ef119e) (w 0x87400788f911d2 0x1a20fac01b0156 0x90e00d8cfd0e3e 0x248c40682c10509)) (q (w 0x90c45d89251256 0x169c00d817901e6 0x90c1f2884c8487 0x1a040fa85ed02d2) (w 0x30426084df09ea 0x172c29f80ab043a 0x274027815d0036 0x215204ec0bb07f2))))) (q (q (q (q (w 0x1b7c55b8069060e 0x169c0208bd90446 0x274130823902ba 0x18dc5b840c1809e) (w 0x27ec58d851f08f6 0x1d45dc41f589be 0x236c46987e106ee 0xf940bb81f50182)) (q (w 0x27411c82610b7a 0x14fc2d385cb0b92 0x6c0558041043a 0xf3204ec0bb009e) (w 0x2ac10e8bf507ca 0x30605d801b009e 0x290442a8cfd0afd 0x8e45ec82230dbe))) (q (q (w 0x18ec070830b02ba 0x1a140b184c109be 0x5e402086891436 0x30400d804f02d6) (w 0x27ea04ec0bb013a 0x2ca44af40bb89be 0xef4343826d0856 0x17b461385a70b92)) (q (w 0x6342b98ae517f2 0x9740ae885f10a2 0x215407483f88183 0xb9c1838255064e) (w 0x1a440d9884d0b4e 0x624055821d07ca 0x2adc42f8851031a 0x21740cf82270dbe)))) (q (q (q (w 0x574425801b0182 0x3cc027809d04ba 0x13c0ae83490082 0x13e36782ee8037) (w 0x27646e869b11a9 0x30641e869b1065 0x1b0c0ae801b0d65 0x17fc3a440e18036)) (q (w 0x333c34d8ba081d3 0x6ce0728a4c82ef 0x2552067c26f019d 0x18fc0fac9330d36) (w 0x8e4020809d019e 0x13c00d88a907f2 0x2172111c21d0156 0x1040ae884d019e))) (q (q (w 0x2ac02783f90472 0x6c45482230c7e 0x3484067404f843a 0x18fc00d804110ba) (w 0x574426816b02ba 0x2ae047863d07f2 0x4cc084846500a5 0x1b144f482e505d6)) (q (w 0x9bc69386f30dda 0x53c060874901b6 0x1904000843d019f 0x5dc164808f013a) (w 0xb6416a82db0156 0x3cc027830b056e 0x106034801b0082 0x3cc020835b0561)))))) (q (q (q (q (q (w 0x55421e40418036 0x1a63188d70809f 0x38400d80410365 0x19fc074844a8037) (w 0xef4536885c8083 0x199c185851f0472 0x190400086870cd2 0x2f6404686b301e6)) (q (w 0xc2a055c15d02d6 0x1a0464d866f15de 0x137c28d80f70b8e 0x1c8410e80ab09e2) (w 0x23431f86b30036 0x3cc425816b02ba 0xa4c18540ab82ba 0x3de05580d881c3))) (q (q (w 0x5743c488510569 0x4260c980ab0036 0x137c4f98a8b0f79 0x16ec4e18b2f1436) (w 0x3dc00d81930b7e 0x3dc084821d038a 0x167c1b883608213 0x192c01f41338b3a)) (q (w 0x71605580e48367 0x87468080ef1b7d 0x95c00e42238036 0x6c0e282230322) (w 0x2ae05580d90212 0x72084c4c10ddd 0x3dc0e2818d04ba 0x102055c01b0156)))) (q (q (q (w 0x190406a8001066e 0x280c4fa82ad0c7e 0x5e405080f313ca 0x1b845e640418156) (w 0x95c55340418082 0xb6416a80b881ef 0x60c11c80408173 0x6bc055817904c2)) (q (w 0x3cc32080010616 0x2e431f80d5033e 0x10605581790142 0x10407b866b1796) (w 0x2ac21e80418036 0x1a6c6d0876a8143 0x36c15686f316ca 0x405081550592))) (q (q (w 0x27431e83f904de 0x67c3618641007e 0x2ac02082b103ea 0x2840ac80b701e6) (w 0x19040798001043a 0x10631f80ab0082 0xcc41cd855313ad 0x316c218820f1372)) (q (w 0x29342df8a2d0d12 0x2ac0208a490036 0x284c4ef83c08143 0xef411c87a30f3e) (w 0x740508173159e 0x292400d85bf145a 0x2de0558041149a 0x180c13781b30399))))) (q (q (q (q (w 0x316c30d80f3149e 0x95c3b18b2f07f2 0x16fc6ce8a2d003a 0x104526801b1492) (w 0x4ca05bc0b70156 0xef40b980b70a42 0x7411c80a1159e 0x6c52485bf145a)) (q (w 0x2860558041149a 0x43425984ab0f21 0x7dc36f82f11482 0x95c12e89b70362) (w 0x7462d84c10472 0x293c10e8a2d0d12 0x28452e85bf01e6 0x275c1b88a8103aa))) (q (q (w 0x2ac0208a49149a 0x2cbc3be40b78036 0x2dc29d86fd003a 0x293452485bf0142) (w 0x6e00d80ab0082 0x6452682510479 0xa2c1fc40418036 0x321c39280db039a)) (q (w 0x3cc5278001007e 0x10a43c8864b0592 0x741078331143a 0x172412882b7198e) (w 0x8fc51d829b1ad6 0x6c00c85cb0ec6 0x292a050c041149a 0x2c72055c757029e)))) (q (q (q (w 0x321458c83ed146a 0x330406d826f179e 0x464383f9039a 0x5b432586451656) (w 0x28438880ab09d6 0x7410780f3149e 0x28ec15b8251198e 0x1d8c11f82c91ad6)) (q (w 0x6c00c80410b96 0x28ec14d8687149a 0x6402085cb0ec6 0x3302050ca4d0036) (w 0x6c00c80f31a5e 0xf8401a84588157 0x6412880f3036a 0x51452540b78036))) (q (q (w 0x300401280b708da 0x3ec11082f10d0e 0x35ac14d80a10156 0x7451d820f0ec6) (w 0x6c00c8251198e 0x10652680410b96 0x28609e814502d9 0x2fc04d87bf08b1)) (q (w 0x28461f82f1000a 0x3ec51d80f3004a 0x9442fa80a30442 0x18ea04dc01b0032) (w 0x28c04d86870f6e 0x8842fa80eb1042 0x31444081d3038e 0x331c00e80410316)))))))) (q (q (q (q (q (w 0x293410782511476 0x19c400d801901e6 0x22439186fa8083 0x28cc305832b1956) (w 0x8840758c910c76 0x58c0b5815d01e6 0xa6c04581c7145a 0x6418580410d0e)) (q (w 0x3143c4409b8036 0x64185815d0116 0x35ec04d80410036 0x3014666408b8616) (w 0x2a7c60f80b700ba 0x74c07d864b0412 0x176149801b0032 0x17425785550155))) (q (q (w 0x17d42f981d317ee 0x5ac0ae8cc7003a 0x3cc0b48a7302c6 0x6428e851b0616) (w 0x10404584df0036 0x176020815d0f12 0x17412880e50081 0x5da020c01b0032)) (q (w 0x1734369405d8232 0x19a43428c4b0906 0x6c00c80f30c7e 0x170a045c04102f2) (w 0x9140208d0d01e6 0x15a204dc01b0032 0xb2464782b7019e 0x10f400d801902aa)))) (q (q (q (w 0x3cc02081790562 0x5e404e809b03aa 0x64686805d0082 0x33402081790036) (w 0x323a02ec04102f2 0x22e00d80190116 0x5e468681191805 0x22c00d80190082)) (q (w 0x2cda02ec05d02ba 0x6c00c80410612 0x574384408b945a 0x5dc0068011000e) (w 0x6c00c8a2d1a1a 0x18a003c04102f2 0x41419e8139016a 0x1d3452182af0d8e))) (q (q (w 0x334c40f885d057a 0x216442788450ff6 0x9bc0db87450952 0xfe442a884d07ee) (w 0x5d442580410c7a 0x58c31f8001007e 0x142c0b4864102ba 0x1a1c26080f30082)) (q (w 0x10b431f80bc801b 0x10f40a784fb0eae 0x1a1c00d80191a1a 0x5e402e86850b8a) (w 0xa1c31a800d0082 0x1e0458041000e 0xaf41fd810719b5 0xe4693844b0892))))) (q (q (w 0x1e3435e86f5140a 0x24dc3f485e10f2e 0x36c497887d11d6 0x1daa006c0f30562) (w 0x26e6b985111442 0xac4164800d0d36 0x1fa2006c0f30002 0xb22050c6eb0d36)) (w 0x3cc00082b10136 0x3684360804f0d36 0x6c00c824f0d36 0x13e31f80f30002)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,139102852055169),(6,12053408608094740173438078396338588555328834760671843060154397),(8,1026919682631073939),(10,107212048482320),(12,1425454),(13,1056815),(14,1139543212648333488),(17,123709890822302),(18,1085489020795371696),(21,1058448728514551943),(24,11437526291493953937430),(28,10035389090458142646279),(29,2031799),(30,1058466873409265803),(31,16980295867),(32,16980574337),(34,114852565094406983399596124),(38,21269980674613375845249318367881609230),(39,616566683378401467307819540572),(41,128657894252640),(42,134702389682331),(45,108208011521560239842508838),(46,16980459649),(47,121510666264731),(48,9335169526511208628397),(49,16616688715103144019930474951534026758),(50,7505115550093248009750285254524978),(52,1139544312495554741),(53,130302598029450),(55,129206173704365),(62,788216806007513231),(69,139100637462657),(70,16712081633),(71,16980582587),(74,7584096344),(78,1080987068354535482),(80,76473302856201723653734416),(82,594280740356571452454466150447),(83,6493907013966452818001),(86,4722884429266077171738),(87,9150287690829002579996),(88,282280555386464868729455443995),(93,139103322202307),(96,1080987066341269532),(98,9335137971074227364009),(101,1072091135083769661873400815641),(108,138555109941377),(112,12148170928),(115,788217356300263559),(116,136895842115635),(118,1103515515208163498),(119,1139513522142937256),(121,183),(126,12214747222),(128,120409074057373),(132,1032518461565267796313330114615),(140,1139547611030438069),(145,76170222544830299038818384),(147,76171182131347188388061326),(152,4722875446258225520654),(155,16913399937),(157,8560329705973458714759),(160,123707139129512),(183,80273610948643),(184,15906463915),(186,963870386419859479),(187,8855446060664706367617),(188,16980582641),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14905419600110310195234),(194,873793445264703622),(195,873797843311214726),(202,1026919682631098536),(209,11693395901397533929811390012770551132068507861026),(210,4169446099150908645405),(212,76473524082046262001918104),(213,326708295049998853493360312265676650381399),(217,16980435131),(218,1035927981128999046),(219,981871590654828571),(220,183624683593798),(222,34714767393885933500583382057903757640672481845282),(225,1585329197751697425),(229,56829405717592269223790770980137918519),(231,139104395567261),(238,8633913992795529773222),(240,2170465435547780508135207559380998),(242,10994520702001000833034),(250,1080990369439555686),(252,73148646149317538956542123),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(256,9150269686871960772624),(258,76171182131329593450250374),(261,4612231017210392829981),(262,132505110978665),(265,11879686190),(267,76473487400253136330703022),(268,12322934004627232448526),(271,3288653839),(285,1085492866602901675),(300,1085466478122352785),(307,16980541533),(309,4612231017211802509372),(313,138546786983951),(316,7464540824947335925644485429248047),(317,104581012674759269211103258),(320,1089971177462849682),(321,9335137989217176010933),(326,9298239963928783028304),(327,307042983687456028022492430370),(337,846853145309220565352855535686),(344,1080987068086100022),(345,106394770402125176441340001),(353,623996742093032377854448730280),(354,842260551895662620),(355,1058470171944280203),(356,123155503915032),(357,9297861653864911741016),(358,9150427321111833264248),(359,76473708761182573151494313),(360,871585958027008468822969213008),(368,16711630934),(369,8670987648018593210537),(382,9150553421901131235448),(385,1000293334364073784938147889181),(386,8486511163792654278743),(398,14794739153262386675778),(404,1121528813467541680),(407,139104932815061),(415,100957333674372041076719688),(417,128657558823059),(426,13208332681419164295238),(429,15100985398),(433,72846414716917036459466843),(434,76473745654662473696542925),(437,55497419007053436558229601451265015874),(441,183632065593358),(442,76170997641389552667320462),(444,1012735900393173226457181380626),(446,9298167937122211668057),(447,121510666264714),(449,139102986346675),(453,4722848424660730306640),(454,1630361895557537869),(455,6774587281134563412350251209130054),(456,1761394),(457,8855446057364291846193),(458,8634112154473641828406),(460,64684246680382504472526987),(462,1090001416650145997),(463,76170591763467142023053466),(464,563016481593196636),(465,9298244509318241452204),(466,113643639274792352479641625),(467,9298240006267967332527),(473,183623811153990),(474,9335137998015014084826),(475,183623811153934),(477,183623408467982),(482,14647165200672710262850),(488,9150593952648576835612),(490,15975362285431414972430),(491,626470808745953183076002947243),(492,626471111014333120970506125481),(493,3383424),(494,1360113478899417105),(495,576520133112717354),(496,96768768532615),(498,1053945129088696492),(499,1117024664016584792),(500,103371644061172647422779414),(503,13761568335255637671942),(506,15100739608),(508,1982578),(512,931005871429635986757021212728),(513,916177787583101432530488442964),(516,1094495120404332698),(521,1089988771796639890),(522,1089990970819895442),(523,123315156417588340623687705),(525,1085496717980950733),(526,921139219441970303187357696050),(538,4722884447410435317786),(539,544999334170386520),(542,131956429013121),(544,3187027),(546,1540279456911474758),(547,1932092624492707862),(548,1540279456911376406),(549,1540278906820018198),(551,537330963343554408828233695367),(555,1121528814205984976),(559,111230030553349179210268720),(563,8634112177563386011744),(566,132502896558222),(571,111230473644551597720404065),(575,8412692696941886718105),(576,614091105974079552172769075408),(579,1507377),(580,3481903),(583,563016480385073181),(585,1139543208419901560),(586,8412728726838417309849),(588,1117015867454570701),(594,123314123386405015691821122),(595,1558296054712647754),(597,1558296054712582170),(598,1558295504352788506),(600,623994626214584608231733461167),(602,14698438810),(606,16174686254),(609,68727060832285),(610,1585337444088897613),(621,5608458770086332391440),(622,4722830383870988599310),(624,75264524660114467851731102),(626,8412701696994047139994),(627,139104395944141),(628,1932103070188789786),(631,1504261105521393678),(633,986403780672577695),(635,576519582283071502),(636,13318999609771288756258),(640,871585959133831136442225270871),(641,193522167455817),(642,66194370797589734380724246),(643,70730425165314363635752986),(644,38689869460746877603864623),(647,132498466873425),(649,1585337444088905816),(650,1585337444088905808),(651,1585337444088873040),(652,36574286124867379909812249),(658,194620672491619),(659,194621209362531),(660,13872496542762679066649),(661,76473450479740094625972418),(662,12618090917005437362198),(663,1859799),(664,16242262243),(665,1666464917665529957),(668,7505115550092362133623752429551632),(674,1116979579207753815),(678,576522881690370096),(679,7626810007714714941082748454838328),(683,596758131592515842923497349264),(687,596758131887771846591286796482),(689,4103505916690493054526937070523963172245274690),(692,16711598166),(693,480377259018836667924221132934),(694,13282196226605859799080),(698,1585335794821431325),(700,9298140897930449190966),(701,1117027414004408500),(702,1080992564033593453),(703,12766200828187407769626),(704,9150666052577034363022),(708,63145347830456800377835441619514777626),(714,130307229155533),(725,1135030266030702685),(727,8929215044004330766538),(729,8929282601297611768013),(730,70730425273406252586311705),(731,12618117929805699014681),(732,183632469254214),(733,139104396075228),(736,13355960682153648021546),(744,1135037413930541228),(745,9298240006267967209642),(747,1103511113872875695),(748,76171477306278366571520152),(750,70375254491216),(751,131956428898385),(754,72846525437937515333279914),(755,508960090112966670),(770,9298276025712023183453),(779,623995230898868868974619549850),(786,299615645609533296217413959697),(787,36574286124867380446683161),(789,13724936103172250435636),(791,9335151508813895917743),(797,1117027414004367540),(810,12987624852548561412188),(812,14161502355),(814,8892371099301103132841),(822,12765561280206010277917),(825,138553498779777),(829,9335137998563024847024),(831,13208332681419566800943),(838,5387097863744825712655),(839,3539072),(840,1139543212715163824),(841,13577366650333239771216),(843,133053457752237),(846,14351864145614343323654),(847,1504264402646474766),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(853,12322934004626560786446),(855,1058448728581857422),(856,3547451),(858,124528694049330983248199697),(859,2332724718724998253256490438705158),(862,3547409),(868,1080983763846643793),(869,14499591248083033849922),(870,247605539200129040543652315146),(872,986391133402873998),(876,14942313105852063088706),(877,163425616307353245215308726278),(878,100066229231670),(881,109417084915129653958295643),(883,1117015863494115408),(884,74961665939320320952074330),(890,3547447),(891,130304208887976),(892,111830250518345513156714546),(894,16242229475),(895,71032878224385271357874344),(896,12550750259),(897,1121528814205608112),(899,80273610948709),(900,86871217619078),(901,1035908187906162790),(902,576493741612023834),(903,576519582283071558),(905,1080944184179867760),(906,702641815480746012),(907,15052993570294320398402),(909,1116972981198831736),(912,2040035),(913,86871284777103),(915,13651540937845836177511),(916,4722884453457749278807),(917,1053969871657287846),(919,1053922586415644778),(920,125903880405126),(921,1585329197751664657),(923,4722911482202137485337),(931,36574286196933771584536624),(932,2039922),(933,3514715),(935,15705358563),(937,1414224295265525810),(939,1008927827197239452),(940,12765664862997775466522),(943,16711704662),(946,8670987639222433071242),(947,9335142475222939271192),(948,247615514018863101733507317766),(949,12618009843414642122777),(954,9298167939323516682320),(955,16175112400),(961,1892466),(963,73148646149317537614151818),(965,1013396785697595447),(967,76171182126842491328790570),(969,12618009843415447429145),(972,1396207697464320022),(973,2028466291749516060052333485178886),(974,12281913441),(979,871585959134110364018242748513),(980,68725986951197),(984,576519582350270546),(985,76472970819354333613318338),(986,70375254491224),(987,123159598211216),(988,2454431560583041301546289728946210),(992,8486322008206566809616),(994,8966144543353965183130),(995,73148646153823890047664332),(996,8486322025257252274310),(1000,132502963200081),(1005,563012083009585200),(1010,576517383058546710),(1023,684627416971264024),(1024,116009685147786),(1029,1094503367009583251),(1041,38690090862199362336251929),(1042,130306826453197),(1047,70375254458385),(1053,9298244509318174343337),(1059,614086269680433218555695661215),(1060,9298240005718076661856),(1076,648596970684858415),(1079,819735405792378934),(1080,7932942221043364503687),(1082,7158178969948368552070),(1083,12215115830),(1084,963869287847886934),(1085,981864992377716826),(1087,66526963794000),(1089,3440768),(1090,563012083009781840),(1091,66499000698567076326113426),(1092,594245071879327059109264850984),(1093,8486484121854260568154),(1094,1441849),(1097,1135006073687965820),(1099,1089973926376145066),(1103,1058448728716075162),(1106,114852675792881974466011165),(1107,9150666008041980960860),(1110,16711549097),(1111,12323433926726932578318),(1116,9335137998013403193519),(1128,5132046385739881909824718265483458),(1135,1860045476083662918),(1144,8458081755156015649691427482067026),(1150,129207784521837),(1151,132502963167313),(1155,1134987379708313724),(1156,465522895143708307142464802077541291606022),(1157,103371643899063401802555474),(1161,76473708765688922161750188),(1162,576519582752784426),(1163,129205166882955),(1164,8929210537655118545042),(1165,8966135548799899549850),(1180,765690008891220007),(1186,131956764057681),(1192,76473708774696121416466584),(1193,1753174),(1195,10604486680),(1199,128657491476555),(1201,12618608861198953406546),(1202,64684246675877803722743911),(1205,1040427732599685255),(1206,96768432914478),(1209,1504264404458881094),(1211,576524531696156754),(1214,1008926170479853643),(1215,9150621011627119288416),(1216,9150621011629736509529),(1217,9150666047626010296409),(1218,3449209),(1220,1089973926376087722),(1222,563016481593032760),(1225,7158129430352400441490),(1226,576491542320398358),(1228,576527280542253112),(1229,4722911466257004249113),(1230,70375254458448),(1231,8855473062466563088465),(1232,1080950781651984465),(1233,3481959),(1234,4722884455657577693222),(1235,3408000),(1237,3088695),(1238,3506304),(1240,277331515939597768003812868140),(1241,3514641),(1242,1058448728514674830),(1243,11142297321521979711530),(1245,8855419025868775497821),(1246,3473536),(1247,576493191252230170),(1248,1058439931279917102),(1249,15839617219),(1250,1630361895557636173),(1251,73148867591322213893497014),(1252,12987084355170791555159),(1254,8965991420966902775942),(1255,72846193360509896266252482),(1256,1062978716488294539),(1261,963850593868234838),(1262,3514721),(1263,3481935),(1264,3514703),(1266,3449143),(1267,842260551828660366),(1269,1008886590141939808),(1270,837749804301860922),(1271,1121528813870252141),(1274,3449191),(1275,563012083009323025),(1276,14429700198),(1277,14765744323),(1279,2810167),(1281,3449175),(1283,3088727),(1284,1080987619922960528),(1285,7342856270845887814182767992504394),(1288,4722830383871055749134),(1289,3547439),(1290,28455182449),(1292,2535581007851665260734022372622370),(1294,9335079443522806939842),(1295,9150593984536427307062),(1297,13651153631026661310546),(1298,3416445),(1299,1085496717980688557),(1300,14315123807345938333762),(1302,2072805),(1303,4722848401019082522671),(1304,842260551895662682),(1307,842269348257251467),(1308,96768768565387),(1309,16174743727),(1310,3383631),(1311,1585335794821455960),(1312,3416411),(1315,1053962721878532243),(1316,138555109933185),(1320,576514084724932637),(1321,13208413754460270542886),(1322,13651730146204790308914),(1323,1053929181941653603),(1325,9298244509318241820880),(1327,842269899086880907),(1328,9150670557827942449320),(1329,576487143736950822),(1330,132505715417264),(1331,3481969),(1333,1135030266030686301),(1335,106394622395774244099989596),(1336,120960977616923),(1338,9150670557827942711496),(1339,972895727079022663),(1340,3449203),(1342,8412728729038447247554),(1343,1135043456143368307),(1344,1139543212648317098),(1345,8043483056852662231128),(1346,132502963200105),(1347,76171219020309195453202601),(1349,8892357587952331268290),(1350,4722884429816101527578),(1351,118761685803158),(1352,8486484158686758821927),(1353,68725987016733),(1354,544997684231733304),(1355,576527279736946744),(1357,10604388448),(1358,86867861430287),(1359,102816753819802),(1360,129205704024239),(1362,544988887400505424),(1364,1504255606821888014),(1367,576527279267176528),(1368,3416435),(1369,91277847448039477437923375),(1370,1860050425496748082),(1371,3416427),(1372,601709890642776143012215996550),(1373,67707889381477186628796509),(1374,16979501149),(1375,711652312128888887),(1377,9150593954294085918775),(1384,132506722107567),(1387,8633913992245169733770),(1388,1914056233065988110),(1391,16174743721),(1394,132506990731433),(1395,13651108582383788974135),(1398,87421510336535),(1400,13208332681418425950255),(1402,14020088509751603503133),(1404,129207784136843),(1406,123155973406744),(1412,986391134678106271),(1414,3481963),(1416,819734303528853558),(1419,13651153627726985224245),(1421,139104597319899),(1422,1053962723422060682),(1424,96768164479022),(1425,76473708761182573084483798),(1429,120409074057375),(1431,139104530301109),(1432,13356005721448725102666),(1433,13208413748962376736809),(1435,9187505471139035340972),(1436,134702725243050),(1437,114852675792886373922201692),(1439,193521630584924),(1442,8486322025807343861928),(1443,132506990485680),(1445,13208337187768711651403),(1446,1657386792527921249),(1447,8597218666330316988586),(1448,1058448728514699406),(1449,132506722107537),(1450,69518621698681124309262435),(1451,4722848400468722704410),(1454,9150638968851158327395),(1456,127005338452137),(1457,1089973926577488042),(1458,3514711),(1460,76473708765688922161709228),(1461,12618090910408166268950),(1462,120960977551507),(1463,93469629595694),(1466,120409073991837),(1470,1049465718582927530),(1471,792729753027223687),(1472,1085463728873529489),(1473,129205167055002),(1476,1058448727910498350),(1477,995414826875093046),(1479,1558366974286454810),(1481,133603213615274),(1482,1058470171877130378),(1483,9335137999114123043026),(1485,12550750355),(1487,117570471080877648846643206),(1488,1008905284121591904),(1489,1103514961828012178),(1490,13577871061738244931632),(1492,1950085030084952078),(1494,873796744135131270),(1496,102816082509963),(1502,9335151502766045298844),(1506,576524531696025650),(1508,11437499272096421175334),(1509,16174743725),(1511,70729023428980979902242951),(1512,986404327542382734),(1513,963870386017198219),(1515,8486511180284925698087),(1516,86871082655759),(1519,13577380161131920097297),(1520,1008885488952279121),(1521,1932092074401251350),(1522,193521630584920),(1526,2744448),(1528,16980475997),(1530,139104463233197),(1531,8412526042313250930856),(1533,873801143859667114),(1535,126454441107527),(1536,133055739748507),(1537,98967590600862),(1539,1139547061408858292),(1540,106665178685613),(1542,842260551761551502),(1543,7158151948349799022735),(1544,120410080764051),(1547,8634062613231090950282),(1549,16711590064),(1551,102816753819818),(1552,7302553858654636807934968194588744),(1553,9150287705671201398812),(1554,9150566928848098377817),(1558,69520060742900351029821599),(1561,968370137823658119),(1562,8634062633022300250250),(1563,8080642281020750913695),(1565,9150593986187239162008),(1566,102815747006607),(1567,8929066406522781909138),(1572,118209714634806),(1573,1139544862251368620),(1575,8670987648018593210506),(1579,1053944579802652841),(1581,139104597450987),(1588,13355929156955920621615),(1596,1008923974476701785),(1599,711652312129216601),(1600,133603213615258),(1603,1117015867252736089),(1607,12349464749),(1608,96768768655499),(1611,132503232192670),(1612,8892344068353730928655),(1613,136901614207134),(1614,15503442034),(1616,9298280541963685331113),(1618,9298167934925336166493),(1621,1053963273782313164),(1628,13208386729564038815782),(1630,1134986279256858705),(1635,16175112368),(1641,10603986960),(1642,10604126289),(1653,12322888965331752198158),(1655,76171476923427309207920729),(1663,1062978719843836079),(1664,124806650757288),(1666,9298249016208954138736),(1668,9150404784419448447030),(1670,16711540905),(1674,990912328102273181),(1676,990912328102002771),(1680,1080950781651591215),(1681,120410617364555),(1682,66195846802871445708161179),(1683,11437499272096421175318),(1685,102816082665619),(1688,1026919682966642856),(1689,1035926881885814886),(1692,108203104088588605979025455),(1694,1008885487811026959),(1697,792729753027199111),(1699,122408351372412926619615298),(1706,1914089222441812010),(1717,132503299317935),(1720,1139544862251368629),(1721,8855401009271242760281),(1723,960671695881713977011655163933),(1724,13872496542763753201720),(1725,139102986379445),(1726,130875075122086897862885390),(1735,1080963428250927248),(1741,9150422813660022513722),(1749,9298275989428407902297),(1752,9298239962829606887517),(1757,102815747006621),(1759,76473450479738993033724076),(1763,9298239962828600221777),(1771,1135039612953878697),(1772,131951999328337),(1773,7896044216647773003834),(1774,7895909108658951888924),(1775,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577041 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c20e83fb07dd 0x1aac1d985470096 0x277c5588039055a 0x1ce439a86bd0dea) (w 0x19bc22d84490e7a 0xb2400680db0ab6 0x2f8419b843d02aa 0x13c43e88eb126e)) (q (w 0x9bc31f81f50142 0x304000803f013a 0x169c26084eb0c82 0x2c6c34286870562) (w 0x194c33882870c6a 0xfe412782390b06 0x6c00c830b0c7a 0x17402081790116))) (q (q (w 0x221a006c00701e6 0x5740b184df0826 0x5dc07780110c82 0x18f4003832f001a) (w 0x6402081791a1a 0x19a003ca2d0036 0x1a2409f809f0736 0x8cc10d89d10b42)) (q (w 0x1c12281e90b8e 0x1e00d801900ba 0x1a0a006c60907f1 0xdec2c9401181da) (w 0x364524404183c6 0x94409b404b800e 0x13e003801b0032 0x12a02ec007026d)))) (q (q (q (w 0x30b456f40678c7e 0x2343398067168a 0x64079804f00ba 0x1e02580070036) (w 0x343416a86f70e05 0x6402e82511476 0x1e003804b0036 0x13dc495401b8fca)) (q (w 0x25da025c00712c2 0x2c342c687b10cea 0x13e0038377137a 0xcec1e283550e1d) (w 0x24540f286db0dae 0x1c44189f506ee 0x19e041814880bb 0x30c38d808710c9))) (q (q (w 0x7c41778b8300ae 0x22e04382cc80af 0x2361e4815d1275 0x102c49d803f0245) (w 0x2c740a7815d02aa 0x1c6c3fa808d0096 0x21c04280830116 0x2194003805700da)) (q (w 0x15e00389ac8097 0x1f02045c0070a99 0x37645d2408d80ea 0x5ac31a88570d0a) (w 0x130c139800710c2 0x5ac42b83db0f1a 0x1c0b0881f10c2 0x26e11c826102b2))))) (q (q (q (q (w 0x1f5454984650ad1 0x3cc03a82730fae 0x2f640aa8179029e 0x363c5ec815d1a7a) (w 0x1ed204dc09b043a 0x1c2398737157a 0x11cc4c687f7013b 0x1f7c3f482010faa)) (q (w 0x5741fc80f300ea 0x26c5ec8ddf02aa 0x376423986e6813f 0x28642b88650ff6) (w 0x282055cc7f10c9 0x26c0ac816b02ca 0xfe204fc09f04c2 0x9dc1fc40a18c92))) (q (q (w 0x2de31883f8816b 0x18ea05cc61907f1 0x27341fc40bd8bf2 0x3062fc8530817f) (w 0xfe2066c60f07f1 0x17e414040cf8c26 0x3662fc841481ab 0x144a072c0070a2d)) (q (w 0x1c33240eb800e 0x3be003865e81db 0xfe207bc0070cc1 0x10341fc40fb881e) (w 0x41e30a83f8820b 0x19e2099c0070bc5 0x1c28a4137800e 0x4f6003867c8273)))) (q (q (q (w 0xfe209fc5f90ca1 0x17e437e41738812 0x60e2fc857a82ef 0x26520d7c0070f69) (w 0x1c4cd41b1800e 0x71e00383da838b 0x1a3a0e6c0071331 0x1c44141e3800e)) (q (w 0x7a600389a683cb 0x1ec20fac0071379 0x1c41141f7800e 0x82600389be8403) (w 0x16ba107c5f90f8d 0x17e42d9421b8bf2 0x88e00387288443 0x300211ec0071339))) (q (q (w 0x1c27b423f8bf2 0x95600389a48487 0x25da12ec5f9187d 0x1c5ef425f800e) (w 0x9b600385dc84c7 0x301a139c5f91a09 0x17e45b442758bf2 0x9f6003858884ef)) (q (w 0x294213fc007145d 0x1c5314281800e 0xa260038a10850b 0x1402145c0070e19) (w 0x1c2844291800e 0xa760038a6e8527 0xfe2154c0071519 0x17e45fa42af8c2e)))))) (q (q (q (q (q (w 0xad600387a68563 0x2a5a032c5f900c9 0x1c45242bd800e 0xb3600388f08593) (w 0x137216ac5f90739 0x1c37442e7800e 0xbe63e283f885d7 0x10d217dc0070989)) (q (w 0x17e40fc4307800e 0xc262fc878683f3 0x225a195c5f916c5 0x17e45d1432d8bf2) (w 0x2b600380ac865f 0x245219ac80b07f1 0x1c1ef4339800e 0x9ee2fc827a867b))) (q (q (w 0xe2a1a2c5f907ad 0x1c4e44347800e 0xd3600385048693 0xb421aac5f9138d) (w 0x1c09142d1800e 0xd5e003845e8247 0x2f12165c0070595 0x246c1fc4359800e)) (q (w 0x4c6003813086bb 0x24621afc5f91311 0x1c54143618bf2 0xda600388a686cf) (w 0x25921b7c3d907f1 0x1c5ab4385800e 0xe260038b3a870f 0x1cda1c5c0070801)))) (q (q (q (w 0x1c3ba439b800e 0xebe64083f8873b 0x141a1dccb9307f1 0x1c02643c1800e) (w 0xf162fc8532809b 0x153a1e6c007082d 0x2ae41fc43d7800e 0xf6e003882e87b3)) (q (w 0x2aba1efc5f90d2d 0x1c0d143eb800e 0xfbe003870e8347 0x1ad21fdc00717d9) (w 0x17e448943ff800e 0x101e2fc87668803 0x72a0d4c1a907f1 0x1c0d541cb8bf2))) (q (q (w 0x6ae59783f8800f 0xfe210bc5f9042d 0x441fc406980d2 0x27e2fc809e8023) (w 0x7a21fcc9e503c9 0x1d1c46344099482 0xbac13683c08817 0x8fc012845885d7)) (q (w 0x2fdc185829b0d0e 0x94466382c30352 0x69c0d681551866 0x3d401a8c090c82) (w 0x29ac17540258012 0x4341858401006b 0x21c40aa83910252 0x177c0048c090c82))))) (q (q (q (q (w 0x5746198159004a 0x1544a880348353 0x177c0d4822905de 0x193c0868641004a) (w 0x554619812902b2 0x362012c87102ba 0xdc22c8043064e 0x177c01a4043800a)) (q (w 0x24ac46f8960806b 0x36609c85190ea2 0x1fa449d84670c49 0x24744998937126a) (w 0x3662ef80d90353 0x4cc175c1c70f19 0x1a242d381a91376 0x101c30d80d90982))) (q (q (w 0x10c199803512a2 0x190443b8391089e 0x8e412485df0c96 0x21c4012823508da) (w 0x193c6198129021a 0x3d40ac815502ba 0x1543174025810e 0x944177852f024e)) (q (w 0x193c01281f10d5e 0xbba012cc33010e 0x7c4090812502fa 0x10e0f882f31542) (w 0x12845474055804a 0x62454340d98646 0x55432085d8824f 0x79c5a7417d80aa)))) (q (q (q (w 0x331c079856f166e 0x2a7c16e41a984a2 0x28ec093817d0352 0x94402a80f302aa) (w 0x2f605e8bbc82fb 0x5740e985f50f6e 0x2a7c0ac8c37032a 0x5e4179830b00c2)) (q (w 0x5f41c8864b029e 0xe42030c251198e 0xbcc51682f1068a 0x25f4505417d80c2) (w 0x7d45868369126a 0xc9e61b82f28353 0x1541938a6b0351 0x5540a7817d00c2))) (q (q (w 0x19040ae864b0722 0x132c274805680c3 0x57468680bc82fb 0x79c0bd81950646) (w 0x2f639880f3065a 0x5740aa814301b1 0x2f40c38641063e 0xb14086817d120e)) (q (w 0x1cbc094811b1462 0x484012812500aa 0xce2012c39100c2 0x754325839116aa) (w 0x186327886e80ab 0x132c17f827d05d1 0x7cc3e440bd822a 0x355206cc003010a))))))) (q (q (q (q (q (q (w 0x163a0a1c1f50a46 0x7d4586833d1116 0x217c52b8c6882fb 0x13040d7418790ba) (w 0x237404a88d48353 0x9f604a88c683e7 0xb1646380951179 0xe42174c26f070d)) (q (w 0xc1a11fc459047e 0x116c0d44327822a 0x22dc46087b3117a 0x232c5498b8a868b) (w 0xd16413845b068a 0x75446281431891 0x60c2d38b390bae 0xc0a1c3c6870d12))) (q (q (w 0x159c26c84d70db2 0x7060e0838904d6 0x231c1288bcb0745 0x21b445f88c50382) (w 0x156c15b88cb116a 0x148438086028383 0x7040f88a3b074e 0x1eac3dd8a7901de)) (q (w 0x26340e381e5056e 0x116c1c388cb1a12 0x19044648345104e 0x209c22d848e81df) (w 0x17341f241c19192 0x14ac205426b8b8a 0x63c18583e50472 0xa5c2d3829b04d6)))) (q (q (q (w 0x1a1c344861b0306 0x22dc46081c11196 0xd6c45e88c908b6 0x3bc320864b1186) (w 0x116c54940ef868a 0xc9461d4183904e 0x18843dc8b4a8383 0x50c201858d03b6)) (q (w 0x27d443688c3072a 0x7d458681e514f2 0x22d445f831d0e5a 0x8f421c864b0b06) (w 0x9f20edc34b08b6 0x23040ed88c50a56 0x1a1a0edc45b116e 0x7040ed8331085e))) (q (q (w 0x134c26786890b4e 0x6bc46584c10992 0x22dc46088c91526 0x3fc07788b308b6) (w 0x3fe413835b117a 0x2a4c465817904f9 0x209c1ad88bd08b6 0x135410540ff81fe)) (q (w 0x22ec273827c8383 0x70446580eb0992 0x122c46481c70ea2 0x22f407f880308fe) (w 0x230407788b306b6 0x3ae413845b116e 0x3be6558427041d 0x142c07584991646))))) (q (q (q (q (w 0x209c26488bb0982 0x230c1ca8c2081ff 0x79416a89f508ae 0x3ac00088bf01de) (w 0x14aa075c653118e 0x1dcc07540ef86ca 0x22d445f83c30db2 0x3fc07784cf09a6)) (q (w 0x116c07283bd118e 0x130441384c91176 0x116c5f288c1116e 0x3ac0e3875081d7) (w 0x3ac22d81ae81d7 0x3ac1ad88bc81d7 0x3ac0c188ca81d7 0x3ac0ae88bc81d7))) (q (q (w 0x3be0b180eb9096 0x2dac07fca0303c9 0x76e3a880e48307 0x2d1a105c9a303e9) (w 0x64450e85cb04ae 0x29d41de8aa4841f 0x4481831f0f06 0x137c10788ed0722)) (q (w 0x1a242e5829f0982 0x83e15887490b96 0xd62135cb7d0031 0x147427d427d87ee) (w 0x19ea14dc3210be6 0x2f2c16e81690eae 0x1a2434284310536 0x5e42e58189031e)))) (q (q (q (w 0x73c107829f04ae 0x6240f38b44839f 0x95e128801c841f 0x1caa14dc025007d) (w 0x108c12f4303832e 0x584588433187e2 0x3bc45e823d01d6 0xa440e540eb88b6)) (q (w 0x802077cb6513ba 0xb044c641cb8c3a 0x60c496892b0403 0xa841ac434581b6) (w 0xfdc0c1861d131a 0x200c406881d1036 0x201426483268307 0xa863fc880f101a))) (q (q (w 0x22f446a80db1a4d 0xd2e53c81e4864f 0x98a1b2c1251761 0x21c4b542638ab6) (w 0x23546ed81f2870f 0xe5626d87e88713 0x279a1f8c6051275 0x100e0908b9b045a)) (q (w 0x28c43ac83770e5d 0x101e204810d0242 0x102e51b815517a5 0x26d420183870409) (w 0xd2206c1f11542 0x14e201ac10d0252 0x1cac3ca87a104c6 0xcc077800704ca)))))) (q (q (q (q (q (w 0xd40a4830905e2 0x431f8877190e 0x14079840b081a 0x101c0a44033835a) (w 0x5244f380f881df 0x1034019863f006a 0x9440ae814f02aa 0x102c01f8239049e)) (q (w 0x100c07c403381e6 0x411a81ad01de 0x55435780f30816 0x2a7c5fb40338066) (w 0x28ec0a28b831076 0x30201ac251198e 0xccc2f340438086 0x74c3c780070e56))) (q (q (w 0x97406382dd163a 0x51463c82f1153e 0xc2c0a7815d02aa 0x12c0ea822d0456) (w 0x10c1d3863f187a 0xcc0368087006a 0xfc079840b0002 0x34ca019c019000f)) (q (w 0x24c431f84650036 0x20440c8818d0326 0xb6c40880db0282 0x64c2a0853d0cde) (w 0x50200dc191031a 0xd60c8818d0326 0xeca021c15f1021 0x9400c40ef86e2)))) (q (q (q (w 0x5062d4814281f3 0x24c411e845b0035 0x6443208879006a 0x190c460818d0326) (w 0xd44a289308037 0x6c0e9c3bd0eee 0x20dc23980428037 0x6c4a687a9047a)) (q (w 0x28b444980351262 0x64c0c6819103a6 0xd650380ec8037 0x25ba021cbe300ad) (w 0x19dc17240ed86fa 0x209c26481c2831b 0x22f446387df1176 0x78c0468ba88323))) (q (q (w 0x15e445e408d850a 0x2a2a0c1c183068a 0x6c24a41938036 0x74e00d89ce8387) (w 0x652116c01b17ed 0x6c27241958036 0xbe600d82f884c7 0x8ea1a2c01b14f9)) (q (w 0x6c59b423b8036 0x100e00d8d3086fb 0x157a203c01b11a1 0x6c1ba440b8036) (w 0x7600d801c86eb 0xf7200dc01b04ad 0x1fa40ef81e31426 0x8e412882610032))))) (q (q (q (q (w 0x35da12bc8d5126a 0x43c13f869d05ee 0x674174826f0226 0x21f45eb87830332) (w 0x3cc45e892f11d6 0x36c018410f8032 0x1d2449d8afd0063 0x3cc45e83910002)) (q (w 0x44c4468bc88227 0x7944f28935021e 0x20ca087c0f3117a 0x1e62087c10f029e) (w 0x28e4648805915da 0x414000411383fa 0x5145e480310192 0x8cc0cb8c0f028e))) (q (q (w 0x7944f281130462 0xdf46b582991276 0x5544078053045a 0x22f447682b718ae) (w 0x95c46a810f01e6 0x2064c2570616 0x36c1b8897d02e6 0x5141558bc9115e)) (q (w 0x8c4119819700da 0x27844f280530226 0x564407805703ca 0x3cc45e88d502aa) (w 0x14e49a80c9126e 0x41658e88010291 0xd8c52f891d0252 0x43e064825108da)))) (q (q (q (w 0x297c0ea81050f1d 0x8e43ed41058466 0x1e3a0a3c93d0227 0x8cc08281d50252) (w 0x177c49b8935028e 0x4160ac893d021e 0x4a417c89e70611 0x9240ea81ef0f1e)) (q (w 0x940828235046e 0x27da082c93d021e 0x4140a3c0530472 0x1fa449a810f126e) (w 0x24d2082c93d02b2 0x43e0ac87e9028e 0x1a7c15583330605 0x27844f2855b1266))) (q (q (w 0x15c0f288850262 0x406d87e9126a 0x24dc2ef810f004a 0x55440780f3117a) (w 0x414036893d02b2 0x2c740638b2a821f 0x43c0648363123a 0x214043814513d6)) (q (w 0x262042c93d020a 0x60403186a300e2 0x2f2406985ad0376 0x1a401c8d270266) (w 0x26cc4f2878d050e 0x7940e3808b1742 0x8e4124824500ae 0x32402989370bbe)))))))) (q (q (q (q (q (q (q (w 0x1fa4042829b11aa 0x5540ac8833101e 0x24bc475887d029e 0xe607988bd126a) (w 0x323c12481191741 0x3cc45e8ac3056e 0xc2c14d80c90072 0x44a029c039056e)) (q (w 0x28ec18589370bbe 0x564029893d056e 0x260201cc9350072 0xe442b40538c96) (w 0x65c1fc82a68073 0xbbc03e8265045e 0xadc64d81e71a56 0x3cc425824f0616))) (q (q (w 0x217c08f8b8280d3 0x268443387db073a 0x28ec047823910c2 0x30240b68c9b0616) (w 0x1a6034885710a2 0x23c03ec7a910cd 0xc2c51d824f1342 0x1a416d815f103e)) (q (w 0x180a034c857109a 0x148453f82650696 0x27041d383b905de 0x87443387db10be) (w 0xffa042c84d10c2 0x300c3ec8085038e 0x93c12288611342 0x215c11c82510492)))) (q (q (q (w 0xc4c511408580d2 0xc4c57340998622 0x1e0c082c34b0622 0x43c0d988cc821f) (w 0x118c0ab88ea821f 0x1e844038b65088a 0x43c48280990396 0x18fc325890111ca)) (q (w 0x213c3c18311061a 0xc4418680428133 0x1d24480410f91ca 0x11140ab88eb08c6) (w 0x44e186831101fe 0x201a08cc3fb0765 0x213c08780db0226 0x414087c39111ca))) (q (q (w 0x33fc2f28ad0820b 0xa7c08288cd03e2 0x41604c810f02ee 0xef4187830d0231) (w 0x82c2a84105820a 0xc340828899033e 0x41604c88f30626 0x152c1d9850f0b19)) (q (w 0x7d44fa89df161a 0xc4c187830d03ca 0x41447b809911e6 0xc341fd89728133) (w 0x5744274105861e 0x26447d810511d6 0x4161fd83ba8133 0x26604c80f31169))))) (q (q (q (q (w 0x43e2a58a770c0d 0x1fe07a807f0291 0x44e1db8a3d03b5 0x46625d8b6d025d) (w 0x1bfa097c38301a9 0xe4401f41458312 0x5b61da85ba828f 0x1cfa0b8c1710d11)) (q (w 0x11e41dd84ad173e 0x24420b9c0990ed2 0xf241ca4199860a 0x21920cec1230596) (w 0x119407241bb87d6 0x954152844a83b7 0x8b6291895c8417 0x782018c19f0061))) (q (q (w 0x26435241e18132 0x8ce04c8562845f 0x1b6211bc0990639 0x264514424f8132) (w 0xa6604c871684af 0x1a72152c0990d95 0x2641bc42db8132 0xbe604c836a85ef)) (q (w 0x18a181c0991431 0x2640de40638132 0xc3604c89b0837b 0x1292187c0991a8d) (w 0x26402643118132 0xc4e04c83cc809b 0x1720d1c0990345 0x2ec203405d8132)))) (q (q (q (w 0xc765e781dc8133 0x6d2003c025000d 0x49c56f40258312 0x215c03e881e824f) (w 0x62617f828a80fb 0x44a1a5c09512d1 0x6e4188411380ea 0xbde06e843f05ee)) (q (w 0x6c402b85fd088d 0xc4616080db0736 0x1a821b5c4df0b75 0x18fc2c042db85b6) (w 0x52442843798ab2 0x434056438381a2 0xfe41568383072b 0x5ec13781d5032e))) (q (q (w 0x8d42f4859c8707 0xc7c1bc855915ae 0x5fc1c18317062a 0x27b4437878302f6) (w 0x5540b28088846b 0x240c13781c51012 0x792044c9ed0c7e 0x8d218ac0f7130a)) (q (w 0x22614f817b0112 0x254a0ffc76503fd 0x7fc04482358c96 0x2260bd831702fe) (w 0x5ec044864d116d 0x7fe0d980898f06 0xc6404484f30e11 0x23e2044c17b062e)))))) (q (q (q (q (q (w 0x2894166813711fa 0x55c4044137862e 0x18fc48181cb02af 0x192c4ed887b07ee) (w 0x7a20e5c86f120e 0x72c4f584c7026e 0x276c48183f70c3a 0x21ec0bf864b0c7e)) (q (w 0x2243c18851120e 0x2260ff864d02f6 0x1a3209bc1a30285 0x64173885102b2) (w 0x22438581d510de 0x1a320e5c0f302f6 0x11743b4415b82b6 0x7f40128ad683ff))) (q (q (w 0xf240a987e2804b 0x20243a4890307d6 0x2d9419b817b0ed6 0x7f6044870b00ae) (w 0x22dc3ce87491205 0x5ec1c889db03fa 0x55a0fec17b10a2 0xe444ed83370b6e)) (q (w 0x2d9443787491206 0x224385817b00ae 0x21440fe88ed0142 0xc4c3ff40a182f6) (w 0xab40d0814b045e 0x1c540a889eb15da 0x4340238117022a 0x3cc43780ad04de)))) (q (q (q (w 0x170447c81f113da 0x7d40f28b0d13ca 0x5bc0ea88510142 0x1b4044870b0e0e) (w 0x11e0bd81cb10f6 0x2b44e186810171 0x994079886f004a 0x43408e84fd0412)) (q (w 0x5fc0ea84b513f6 0x27b403683210646 0xc5c18c870909e6 0x5ec04481cb008e) (w 0x62448340258a16 0x47447687150176 0x27b425a8025021a 0x754023870909e6))) (q (q (w 0x960bd83170632 0x47414582ff0e29 0x2ec48384b5021a 0xc6427989ed03aa) (w 0x276a023c17b062e 0x1d241c889030692 0x2774079886f015a 0x27ec08684c100ae)) (q (w 0x27b402389eb096a 0xc5c18c81d509e6 0x412023c70902f6 0x1544ed40a1866e) (w 0x22438583770142 0x5ec550872f004a 0x96023887b0396 0x2b408a814f0e29))))) (q (q (q (q (w 0x7f438480f310de 0x11c43d802513da 0x574476402583aa 0x96384817b004a) (w 0x201202ac5470c05 0x2264708d9b0c4e 0x2ee21c875f1205 0x2be42180af1079)) (q (w 0x78a082c0d10555 0x45649a88d507aa 0x6208bc3d710c1 0x6dc154411d9702) (w 0x54612980188297 0x55e26a87d10591 0x217a0b7c3630031 0x142c2da418982aa))) (q (q (w 0x1fba0c4c189102a 0x217c0c4815907b6 0x8f447f82bc8313 0x8412a41a18582) (w 0x302400c401f803e 0x72e0f380188043 0x620f3c3370331 0x3a415641fd96a2)) (q (w 0xd5a074c19f0cfe 0x88c46142098ab6 0x2e0c00c42539176 0xa8c22082568517) (w 0x277c0dc84cd0786 0x7d40d7823d1406 0x280c1f441b983ca 0x94e12981e501b6)))) (q (q (q (w 0x24d212bc3b11661 0x9140a241898312 0x942d2414581e6 0xbca122c013062e) (w 0xa7e38d81ef025a 0x8f2107c247041d 0xfdc027424787a6 0x295c42a886710be)) (q (w 0x287c162404f90a6 0xaae6ec807c8547 0xb1613683ab0955 0x8d2166c39112a5) (w 0x134409c432187d6 0xd2432a4363877e 0x14d429b8b4c86f3 0xeae1e0891c8707))) (q (q (w 0x1e34235846f0465 0x140c23582328763 0xe0c1e38095167e 0x42e0e1810a8467) (w 0x139c26f80991955 0x70e167836e8133 0x15c3a584c90589 0x2060408018858b)) (q (w 0x71c04a83b110fd 0xbae1758382859f 0x2a046df82110039 0x39451f86c88423) (w 0xdbe01c801881cb 0x16da123c46f048d 0x28ec00c4035806a 0x2400782448763))))))) (q (q (q (q (q (q (w 0x255c40f42458636 0x219453f81c10a52 0x148c37c431b90ce 0x254a1dac85d030e) (w 0x68c57843b788ca 0x21740c38523033e 0x7a455b81e513ea 0x61e0ef884510b2)) (q (w 0x57c32083b70ff5 0x21340e387ab0636 0xcdc1c1838e8347 0x118422e83c7167e) (w 0x7ce6cd81f2871f 0xc864328dd90641 0x9b21dbcdd90375 0xd2a1e0cdd90b56))) (q (q (w 0xde41f8846301ca 0x18842d686a681cb 0x180c20f8b4d0532 0x15741238b33138a) (w 0x9bc52b8095167e 0x213442e886110ca 0x15c4ee8859108a 0x29e44fa81c70f1a)) (q (w 0x91e0f48ab703ca 0x864230801f0d6d 0x2714303864112a6 0x25459f8a570082) (w 0x213442e886104de 0x27744f08859108a 0x2adc0f28a7900ae 0x61a00fc24703d2)))) (q (q (q (w 0x29e4137827f076a 0x1060f48ab703ca 0x16da10cc3eb0599 0x2192123c03113fe) (w 0x8e404642198432 0x1fa403a81148533 0x29d208ac0190726 0xc965cb8cab064a)) (q (w 0xce2064c0c910ad 0xea419b87610a4e 0x118c1a481b9061e 0x15c4ee850307d6) (w 0x6ac64b86908373 0xde626a82c88697 0x23743f08d9b0e65 0x6644cf823c8727))) (q (q (w 0xb3c4fc89528333 0x218442c8865076e 0xb3e33885831bb2 0x1d8421d85250c0d) (w 0xe3c230824f05f2 0x134c167864112a6 0x21640af881f0502 0x1e3402b89dd13c2)) (q (w 0x107c0f28a79038e 0x218404a8dd904da 0x1194170424f8b06 0x93c3fd80ab059f) (w 0x218404a884d04de 0x93c0d1807c849f 0x215c43080951bb2 0x7c31f8320812b))))) (q (q (q (q (w 0x7e42b80950312 0x18ac2a482b91791 0x11641f683590c0e 0xbe411b83330f4a) (w 0x8cc40d82fd08e2 0xbac6128981007a 0x9bc14084d30c96 0xe4c6118c871306)) (q (w 0x27744f086710b06 0x1e340f186f500ae 0x13040f28a79038e 0x8f422d826d083e) (w 0x19041c4403d8bbe 0x9040cf8224812b 0x20f43eb883900ea 0x35cc1c781988347))) (q (q (w 0x160c251864112a6 0x18fc0e3878d13ba 0x8f402b89e1007a 0x5540a781590bbe) (w 0x76c1504199803e 0xf40cc864112a6 0x53c0aa805713ba 0xf600f81590bbe)) (q (w 0x190405784c31b55 0x48c13681999b62 0x53c0aa803d0596 0xf600f81590bbe) (w 0x1884031821f012d 0x35e40cd808b0206 0x192c499897f152a 0x2f244a980d301ae)))) (q (q (q (w 0x24ec56181c50362 0x2354137887d125e 0x78c37a80571366 0x4ca031c1c70f56) (w 0xecc10f837111fa 0x4c406d8337055a 0x5dc499864112a6 0x55440780630c7e)) (q (w 0x53c41981590fd2 0x15c4f088d504de 0x71c3c681e30dea 0x5642ef803d126e) (w 0x148c029403d803e 0x7cc643826f14aa 0x79453c818902aa 0xf413684c1047a))) (q (q (w 0x14e00f81590bbe 0xdc42c583950975 0x11c41528719067e 0xc1441c881309a6) (w 0x15c4f08a550a46 0x107c26081e514f2 0x19046ee406384de 0x20340ed82e08117)) (q (w 0x254031808b034a 0x8f4136805713ba 0x18fc0e3878d0706 0xf40c4814f02aa) (w 0x14c00f81590bbe 0x26ec31f8062812b 0x14c04a88dd1286 0x8f40c4814f02aa)))))) (q (q (q (q (q (w 0x5642ef803d04da 0x6640914053803e 0x554136823d00a6 0x7c0ac85df029e) (w 0x14c01c811480a7 0x7e00f8159007a 0xe600f8dd90431 0x8f401ec391190d)) (q (w 0xe40ac85df02aa 0x1ea46d54039803e 0x1d2401c4053847a 0xf454a4039803e) (w 0x215c561893b02aa 0x1d243c189371266 0xb3200fc01f0072 0x6c108403983b6))) (q (q (w 0x21441a581770037 0x16ea031c01f0b7e 0x192c4a984630352 0x7c0e7849300c6) (w 0x207c0ab807c80c7 0x1eec433826102c2 0x2ac1004095838e 0xf6a04bc7fb10ca)) (q (w 0x219c3fd8097059e 0x213403180950fb2 0xf2403e40d3803e 0x1f64069815f01af) (w 0x7c4268063012a 0x1d2405583da81a7 0x213403180950fb2 0x26da069c0d3003e)))) (q (q (q (w 0x944186801903ae 0x4f42f984210472 0xef41a983cf0b4e 0xde426a82ff1526) (w 0x34c0af881f00fa 0x219c2c185d510ba 0x71c3dd81e31426 0x213403180950fb2)) (q (w 0x27bc4324095803e 0x1f40e08379077a 0x3274069815f103e 0x219c0e387bb012a) (w 0x18e426801f00c6 0x6c0bb800d18b5 0xa7204ac01f001b 0x15c4ee82cb19de))) (q (q (w 0x34e0a7815902aa 0x40e320809500c6 0x40c08ac19d12a5 0x18c0a7815902aa) (w 0x9bc55a4095812a 0x186c14e80890ea2 0x14842dd8c5b0982 0x5640aa81790036)) (q (w 0x18c00f80950f06 0x25431f806301a6 0x32e432b8bc88037 0x180c12881dd032e) (w 0x61c52b826f0032 0x78c37a885d109a 0x19c40f28a7913ea 0x50a031c1cf0926))))) (q (q (q (q (w 0x32845a281d5031a 0x6430182510636 0x3cc0208a5704de 0x1eac0f186b110ba) (w 0x219c0f28a79038e 0xfb469183388083 0x2260f28a790c0e 0x34e40a182391509)) (q (w 0xe4204ac1df1566 0xf240dd895300c6 0x6c0c481650fb2 0x1f62069c01f02f2) (w 0xf6c15e83bd041a 0x1fec05582c10dce 0x73c0bc849301a6 0x35c3ec40d3803e))) (q (q (w 0xb3206bc16502be 0x58440f8a9308ca 0x10401c83c90fb2 0x34c43380d70ff6) (w 0x7c426805713ba 0xf6a01cc01b0312 0x28ea020c7e11b36 0x77418e81b5018a)) (q (w 0x7c0e780f304a2 0x4d441c40c58036 0x64174827f012a 0x284c0a78189018a) (w 0xa740f289f503c6 0x104137805713ba 0x5540ac801f02f2 0xf6a020c01b0072)))) (q (q (q (w 0xc9204ac7d707a2 0xe444a9890b07da 0xf411e8367077a 0x277414e84c10082) (w 0x6c079805716ca 0xe40a7815902aa 0x1ea201ec01f02f2 0x238c3f088290792)) (q (w 0x36ac26a829c8083 0x9b204ac2cb012a 0xb9417f8135197a 0x9bc0f186b1015a) (w 0x3cc0938b44815b 0x7540ef801904a2 0xb2c056808a818b 0x22c1c881148117))) (q (q (w 0x27740208095018a 0x5640a7803d00ae 0x62400f803902aa 0x6ec11a40398036) (w 0x68201ec7d90792 0x9840b287fb0156 0x5e401c803d0083 0xf600f81cf0926)) (q (w 0x1f52045c64b190d 0xfb44a987930792 0x8f42738cab0c96 0xa74260808b06ce) (w 0x6c02b8b6513ba 0x53c0ac815502f2 0x6e00f8039007a 0x10405583db0fb1))))))))) (q (q (q (q (q (q (q (q (w 0x6c06b863f10ca 0x25201ec01f0072 0x6c31f805713ba 0x53c0ac81550072) (w 0x34064401b807a 0x2f2402a80f6801b 0x16da01cc26f0c3a 0xe41c88953066e)) (q (w 0x554407893b1586 0x2d9449e893310ae 0x1eac0f186f500ae 0x23540f28a79038e) (w 0x1b449c403d801a 0xdc406d80a1055a 0x75432085a512a6 0x1d240bb826f05ca))) (q (q (w 0x78c37a86b1007a 0x24cc006893d05fe 0x55440780c911aa 0x3642b814f1066) (w 0x192c49d81c512a5 0x23543c1826f02f2 0xc9c4d583a4807b 0x24ec561864b12a6)) (q (w 0xf449e863f0f06 0x215c0aa880f001a 0x36079801f0036 0x207c42a82670cd9) (w 0x147c2dc81188037 0x6400d84df058e 0x186c0cf85490bf6 0x3441c58bc9021e)))) (q (q (q (w 0x27d453c845b12a6 0x1eac4f0874b0dea 0x79454a81c50362 0x9bc0e3805703c6) (w 0x21742ae884d02ee 0x6e43282c110c2 0x254c2348bff0069 0x1fec160801b0722)) (q (w 0x21742ae816902c6 0x43a00dc86510c2 0x295c1378d2701a2 0x29e44fa81e30dea) (w 0x15144a9839103ca 0x1fec1608a9508b6 0x21942ae801b02d2 0x6e426886110ba))) (q (q (w 0x6a00fc4690621 0xa2200dc00d02ba 0x46201acd2117b2 0x254c1638bff01de) (w 0xd400c86410e42 0x5ac26f816319aa 0x218442e805713c2 0x1d240848306807b)) (q (w 0x58c0db864112a6 0x21340f4803d10aa 0x9bc52a403d82ba 0x213426f874914ae) (w 0xf2c1a382e08083 0x5ac3ec804110aa 0x29e4430885d10be 0xf60ae803d03ca))))) (q (q (q (q (w 0x45a00dc00d0036 0x71c3d588650f16 0xd5c10f86aa8083 0xe1402d81670fb2) (w 0x21942ae80f312a6 0x1041c8886110ba 0x28544d189df14ce 0x340ae886110ce)) (q (w 0x335414640418036 0x2174432885f0aba 0x574428405590c2 0xbfc0a5874880b7) (w 0x1d4c2e9408b903e 0x5143a4872104de 0x207c17f80350032 0x78c358816302d6))) (q (q (w 0x574426885d10ce 0x4341b88d18806b 0x9bc1548b310c0e 0x2adc0f28a7914ae) (w 0x13043a4885f03d2 0x2f417f82c910aa 0x217c2be8163103e 0x2134430885d10ce)) (q (w 0x78c35880570e96 0xd601a81c70f76 0x3400d804102ba 0x70c0d58c028037) (w 0x73c1b5816d02ee 0x217a020c15d0b7e 0x5a41c2839100c6 0x104079885d10ca)))) (q (q (q (w 0x340ae800d0036 0xe42020c00d00b6 0x1fec1c282c10072 0x1bd43d58a7902d2) (w 0x21940f181c703ca 0x3cc426885d10ce 0x340ae8041001a 0xaa40118a708073)) (q (w 0x6412887490652 0x2ffc02183ed01d2 0x27d4320895302ea 0x78c0f2808b0dea) (w 0x5a40b1881f05fe 0x3cc426885d10ce 0xe4011c15d02f2 0x8d200dc00d0036))) (q (q (w 0x213464e826f038a 0xe643281690ff6 0x62020c1f10031 0x69c00c405b835a) (w 0x21e043801880c7 0x62045c2310031 0x8740fd40ab849a 0x2f60f78018815b)) (q (w 0x62062c2490031 0x87404840838106 0x32611580188123 0x62069c24b0031) (w 0x2ec400c40e98452 0x3de5fd801881df 0x62081c9930031 0xf8400c4109989e)))))) (q (q (q (q (q (w 0x4566a18018821f 0x6208bcd250031 0x8746c741199ad6 0x4c61638018824f) (w 0x62099ca370031 0x8740fc4135969e 0x51644f8018827b 0x620a5c37d0031)) (q (w 0x33fc00c41578ad6 0x59e32e801882c7 0x620bacb450031 0x22e400c41878962) (w 0x39e0738018831b 0x620cbc2e30031 0xf6400c419996fe 0x6861d380188337))) (q (q (w 0x620d2c3750031 0xf7c00c402b8056 0x6a610e8216834f 0x620d5c5e50031) (w 0x19c00c404b8096 0x6b610e83e480cf 0x620d8c8750031 0x36400c41b5841e)) (q (w 0x6de1c3801881b3 0x62003c0070031 0xa6c00c41bb86ca 0x1a603480188383) (w 0x62042c0850031 0xa7c00c41c396c2 0x22f436e884a8033 0xe4006c0f3001a)))) (q (q (q (w 0x18fc01e401b8036 0xe600d800d02f2 0xe431f80230069 0x22a00dc01b001a) (w 0x57400d4023897a 0x34079835b001a 0x6e17b8568801b 0x15b201ac22d12a9)) (q (w 0x16c4444403989f2 0x1f546758812807b 0x2034296881282f3 0x73e16f800c838b) (w 0x5dc0988b9b0e11 0xbba098c00d0082 0x1417984b3025e 0x1042d281a10262))) (q (q (w 0x4ba098c00d02ee 0xbcc17780c30966 0x51c00641d7801a 0x5141c082ae828f) (w 0x22c08b80630336 0x841dc8d01018a 0x51c00681a10082 0x1692010c0f30262)) (q (w 0x214185406383ae 0x340e781cb0802 0x3161978c4a8117 0x22c1af82ef1736) (w 0x4c6010808b801a 0x164426083711a29 0x25644ad85a90742 0x99403280890a46))))) (q (q (q (q (w 0x7d4586811f0202 0x40600681e514f2 0x256a0a0c14110cd 0x21840a0819b8986) (w 0xdbc08080af03af 0x50a080c1d50312 0x320edc9331092 0x157423b41dd96ea)) (q (w 0x66e0cd81c70f1a 0x9a457a846b0079 0xd8c28185751666 0x25a401a806504e6) (w 0x1d440cd88c712aa 0x7d44d181c70f76 0xacc01ac1e514f2 0x6241b781dd015e))) (q (q (w 0x4c408081c70ea2 0x23c006403d8042 0x23e179800c80cb 0xf60e780690079) (w 0x32080c1db1269 0x7b400640b5816a 0x106020800c8263 0x3205fc0bf0019)) (q (w 0x4ac006412d825a 0x47e08f800c8257 0x32094c1290019 0xbb40064125824a) (w 0x46e08d800c8337 0x32090c1210019 0xbc400641db85de 0x77e17a800c83bb)))) (q (q (q (w 0x320e5c1cb0019 0x7ac00640bd817a 0x7b654f800c83d7 0x320f7c6590019) (w 0x2e6c00641f18da2 0x3be077800c83e7 0x3207bc0f70019 0x97400641f9981a)) (q (w 0x426084800c83f7 0x32100cb890019 0x73c366420d983e 0x846608800c841f) (w 0x3208bc1170019 0xcac00641338266 0x866196800c842f 0x3210ec28b0019))) (q (q (w 0x291c0064145828a 0x8a66dd800c843f 0x320abc1570019 0x61c006416382c6) (w 0x6360c6800c830f 0x320fec1fd0019 0x245c006422b8686 0x8c61aa800c845b)) (q (w 0x32119c4f30019 0xd740064235944e 0x9061af800c846f 0x320cbc1970019) (w 0x5bc0064249875e 0x6860d0800c82df 0x320d2c1a50019 0xfc006402b8056))))))) (q (q (q (q (q (q (w 0x69e0d3800c807f 0x320d4c1a90019 0x73c02e404b8096 0x92e584800c80bb) (w 0x320d6c1ad0019 0x6d400641b18362 0x3e607c800c836b 0x32003c0070019)) (q (w 0xcc00641bb8376 0x7060e0800c8067 0x212034c1cf00d1 0x6cc0064085839e) (w 0x3600c800c8367 0x8da00cc2ab10ad 0x2fe0d880bf01f6 0x51a069c0d30331))) (q (q (w 0x6e442f40fb807a 0x128c42c886510ce 0xe44000836f03aa 0x1d24010803d01f6) (w 0x47c00c4021807a 0x6601080fb011e 0x6600c86430076 0x44b1846310c9)) (q (w 0xf625e82c28043 0x43c532823f1af5 0xa0c1a084bd0762 0x4fc05e812b008e) (w 0x50c42f40fb8032 0x3ec13a85a710ba 0x217a07dc04103aa 0x116442e8a7f0e4e)))) (q (q (q (w 0xb2c017800108b6 0x34c08a810f0522 0x29e40e387510156 0x6d407d803d03ca) (w 0x2f409580470032 0x7741b78041023e 0x3fc010403d8082 0xe4411b83ed06de)) (q (w 0x3ee020874f007a 0x2ac3488681172d 0xb0a055c0b7032a 0x2ac148815101a6) (w 0x401083ed0172 0x71c3a8811f0722 0x4ac023805716ca 0x1d3c01e80bd01f6))) (q (q (w 0x215c0208019036a 0x2f460b81b0807b 0x2ae020803d0336 0x2de002811901a9) (w 0x2aa05ccb5d12b1 0x2ae01e8019016e 0xfb407f802110ad 0x66c0558b1d0722)) (q (w 0x8602080bd007a 0x45a01ec0a316a5 0x6404780ab897a 0x6607980690042) (w 0x6407781090115 0x58415a402182ee 0x75c034c0af02be 0x4040c481c70ea2))))) (q (q (q (q (w 0x840ea81770342 0xd403440218032 0x23a01ac1c70ea2 0x1a60a380218042) (w 0x8405bc0e501f9 0x6403481c70ea2 0x2be4084402190ae 0x259c3028b3e80d3)) (q (w 0x1d440c4808b006a 0x840bb8069038e 0x3140ed40218032 0x51c05b403583e6) (w 0x8400c81c70ea2 0x3bc084402190ae 0x194010408b80d2 0x8642b80190782))) (q (q (w 0x1d2403281770341 0x4402f8144816f 0x16fc0c68177019e 0x22a008c0411502) (w 0x55c0a2405f82ee 0xb40cb80a3019e 0x69409a81750bea 0x4402084bd0046)) (q (w 0x46010801900be 0x8e25e814b0761 0x3dc2d381d502f9 0x6401081890d22) (w 0x51c01084bd0022 0x21540b78866805b 0x4400c802d0042 0x44321803b0023)))) (q (q (q (w 0x4407c813e8023 0x5540ac82b48033 0x321c073800c8043 0x3609480f908c6) (w 0x41c04380470495 0x34425c81f10266 0x340d7834d0982 0x3e40008129066a)) (q (w 0x640088129043a 0x3410e836e801b 0x1a2a006c0110252 0x34042e3806f06fe) (w 0x6940ed80b5019a 0x1a40bf808703fa 0x36410e81210206 0x3400c80110082))) (q (q (w 0xb60e080108033 0xb40e387510041 0x641b78011001a 0x4a410e400d81e6) (w 0x5540bc40198022 0x1b443b87930043 0x87c1f68bd100ce 0x23c0dd81b1163a)) (q (w 0x2d944f081290002 0x6400880f900ae 0x10c0f3834c8077 0x7c41f680d10002) (w 0xc04380e7163a 0x4a407c80190076 0xfb4105403b8022 0x6ec0ea8089163a)))))) (q (q (q (q (q (w 0x22f4094808f08ce 0x24cc0008337126a 0x1d2407c805716ca 0xec0088019001a) (w 0xee23282528033 0x52403680830041 0x6401d805713c2 0x8600880f90002)) (q (w 0x71407181b1011d 0x401d802101a2 0x6407c805716ca 0x8600687490022) (w 0x1d24023c03b0389 0x21c073814901a2 0x3402b802116ca 0x6400880f90002))) (q (q (w 0x20340a987e68043 0x29ac13683070792 0x64000803b005a 0x3e4010811b021a) (w 0x8600687490022 0x3741a9833102e5 0x27843a580df01b6 0x119c02183ef03ee)) (q (w 0xfdc111893500ae 0x21f449788bd00be 0x1d244998337123a 0x3e400080190042) (w 0x190c00686530022 0x30d40d8400d801a 0x4fc077808f0082 0x137c0b884ba8023)))) (q (q (q (w 0x10400680550033 0x3a401b4021811e 0x296c5a3836d0192 0x64c0e983450ba2) (w 0x115422684530042 0x2c7420280190396 0x23c07780410612 0x460068011000a)) (q (w 0x1d3c04780bd017d 0x200cc011043a 0x3fc4b181690a8a 0x640018b1d07da) (w 0x441c88001043a 0x50442f4011801a 0x724590401990ba 0x352010c3a30586))) (q (q (w 0x170442a402d81c2 0x2c3401bc85d10be 0x4402f81d503ea 0x51c02a4043811e) (w 0xcf2033c0410086 0x217c43388550afa 0x20e021814680df 0x1b442e895f0141)) (q (w 0x20c25e80010042 0x1040e580670722 0x4604780430022 0x2e200cc01910c1) (w 0x121430083f50736 0x16541f6845b01d6 0x186c11882d5104a 0x29e426f8c4b0d12))))) (q (q (q (q (w 0xb6a010c01903ca 0x16c4059826906f6 0x97c30183391666 0x219c53f8a570286) (w 0x2174425886510be 0x4fc04c884510b2 0x4ac0d880170042 0x440e581d5001a)) (q (w 0x79453c81f51346 0x7d458680370082 0x18a00bc1d50082 0x102c28f402182ee) (w 0x6840d585eb027e 0x58c08b84b30042 0x860bb800d0b4a 0x3426f812f03b5))) (q (q (w 0x15400880170256 0x2ac00880170042 0xd2010c0170022 0x8402f8017034e) (w 0x5e010805f00aa 0x1d2c42a8bf10afd 0x16342d3810d00ae 0x2c3442e8a5712be)) (q (w 0x10e02f885f03ea 0x13c24083bd0485 0x81c02e80490086 0xe5c1f983fd0b4e) (w 0x295c256858d0982 0x21544af80370afe 0x5c42c885d10be 0x15c0fa874b161a)))) (q (q (q (w 0x434006802100be 0x10405540118022 0x9c0148200802f 0x21940b483848043) (w 0x34008839110ba 0x19401180188023 0x87400881d50396 0x295c3714027811e)) (q (w 0x7d4586885d10aa 0x4401387488053 0x4400b80b6804f 0xc0431180ca802f) (w 0x14410782690572 0x1f6c59881bf0406 0x335440f8a570d26 0x6443388610ff6))) (q (q (w 0x216442e884b10be 0x7d43c68b0d02d2 0x3403281e3038e 0x9c00b811f0022) (w 0x8e0da8022802f 0xa200bc011002e 0x5dc00b806900ca 0x440118011004e)) (q (w 0x32008c0110e92 0x36079801102ba 0xc240ea81b300dd 0x104006864b017a) (w 0x31c58e806e8023 0x2f402081d50022 0x1e0c00681b303ba 0x1e0c0064011801a)))))))) (q (q (q (q (q (q (w 0x46008808e802f 0x375c0ca811903b9 0x72c008800d0366 0x15c409d40118082) (w 0x46008808e8047 0x9e42a8a7f04f9 0x12dc10d816b1411 0x16441b784c106e2)) (q (w 0x219c2d484c3008a 0x218442f881f0366 0x3408f864b10ca 0x2c340e387bb03aa) (w 0xa6020801103ea 0x201bc64b0019 0x1d2c014803704f6 0x104008810d00ae))) (q (q (w 0x219c30e83148053 0x2c8415b855b0096 0xa0c25e83b1030e 0x72c3258167032a) (w 0x4ac0d8805b0046 0xa402080c10022 0x102413d4023801a 0x34014c64b0002)) (q (w 0x8c0208011021a 0x812011c00d0f06 0x4b4095800d0366 0x6cc00640378022) (w 0x15141cd87fa8083 0x884085884b14fe 0x76c10b8295010a 0x10432580010432)))) (q (q (q (w 0xac0108b6f0096 0x3408b803700b6 0x9a010c0230022 0x40d981db04ca) (w 0x8c00680210c96 0x204104872a8043 0x1c2402d8b6f005e 0x45c11c81c70f1a)) (q (w 0x44006812b025a 0x8401480210046 0x86008810d001a 0x1c8c4b6826b0079) (w 0x44006896d0206 0x8425e80210046 0x34326800d0f06 0x1e0a008c00d0c7e))) (q (q (w 0x340e58021800e 0x55416e40238022 0x5c01982130616 0x3e400680230386) (w 0x1c12440178022 0x440068017031e 0x72c0db8184800f 0x440908125001a)) (q (w 0x4400680070042 0x34326800d0c7e 0x308c2648c24800f 0x29a006c26d047a) (w 0x1ac185800d03a2 0x5940b0825b10ae 0x46690808c801b 0x244008816b0019))))) (q (q (q (q (w 0x85405685990422 0x75400382750dee 0x354320800b000a 0x6f2006c1dd007e) (w 0x371c02940178606 0x2bc0b2885706d2 0x584008402182d6 0x84008402383aa)) (q (w 0x1c006802303aa 0xb6412d830a8043 0x4c40ca80110047 0x6401081d5000e) (w 0x3604781d5001a 0x4613a821504ed 0x35400e800b0159 0x23c0ee82b10476))) (q (q (w 0x334a00ec00d000e 0x2f640498165012e 0x219c04781d505ce 0x74003885d1096) (w 0x9a415d82a68043 0x16941de8372804f 0xb9c11c81d509c2 0x8f2014c85d0512)) (q (w 0x326442b826d0036 0x2f6412c84e1077a 0x27840148859108a 0x5dc006802100ae) (w 0x1664131401b800e 0xf8c03e839d03be 0x13842f883bd1932 0xab41328bd904b2)))) (q (q (q (w 0x27844f280290036 0x67c2bb805703ca 0x1c11a885d1806 0x34010801d02ee) (w 0x6fc0ec8038801b 0x15a200dc28905ce 0x217452b8af117fe 0x1c00681f51346)) (q (w 0x26da006c84b0042 0x7b40ea885d090e 0x7d4244800d011e 0x35c2006c84b000e) (w 0x760c781ad052e 0x306c11c809b0511 0xa60cf82848043 0xc2a015cad903e9))) (q (q (w 0xa240ea820d013e 0x147a017c0070052 0x215c260845b1932 0x29fc04b83a1039a) (w 0x754173886710ca 0xadc10b82d30b4e 0x8e41858c1b14c2 0x62c003885d005e)) (q (w 0x22b4601402f9096 0x2a72019cc97046a 0x75416b82e7012e 0xcc42582190616) (w 0x21746018c9710ce 0x5dc0178235000e 0x215c2358016805f 0xb041a787fb02d2)))))) (q (q (q (q (q (w 0x157452982bf086e 0x844328a7f07ae 0x212c4338861033e 0x268c422885910ba) (w 0x7d43c687ab0f76 0xa1c003802f038e 0x219455f83d6802f 0x654690802302ca)) (q (w 0x21740ea81310052 0x8640e387ab10c2 0x1c01780171096 0x75401681da802f) (w 0x8611282270472 0xb9c01081d503e5 0x1944324023833e 0x5943fd8a9b013a))) (q (q (w 0x7d4244802317b2 0x212c00b800710ba 0x180c13881e0802f 0xb9c00d861d1666) (w 0xd440f28a79162e 0x268c69c819f04aa 0xc3c09c401b83ea 0xa246be85db1536)) (q (w 0xd4402b89dd03c6 0x7640c0819f04aa 0x295c58b88590032 0x21140f28a7910ce) (w 0x217c69c88610ac2 0x217400b81f51346 0x1ea440f4019800e 0x2f641d68a9b02c2)))) (q (q (q (w 0x216442285d50036 0x1c0cf82550676 0x218412b80188053 0x295c0fa8b0d0052) (w 0x5c42f825510ce 0x66003885d033e 0x30c06a809f0059 0x4dc12a40298352)) (q (w 0xa41208034805f 0x67c01781d50046 0x2174422885910be 0x284c00680190ce2) (w 0x212c00b800703c6 0x3200bc1b3001b 0x35c42b40198c7e 0x214c00f87fb02d2))) (q (q (w 0x3400c88650c96 0x36079884b002e 0x23a00bc1eb0279 0x1ec1cc401982f6) (w 0x2eb40a4401f82a6 0x2b2011c00710d2 0x77404780d5031e 0xce1498934805f)) (q (w 0x2c0a9886903f1 0x1f541e482d0806b 0x131c0ff84a6806f 0x37c1e1822307ee) (w 0x200c409880d103a 0xec02382d10ffa 0x15c4ee874b16ca 0x22f401989328073))))) (q (q (q (q (w 0x1fdc65e81128067 0x321c0c1403d81da 0xf449e40418002 0x56401181dc807b) (w 0x772011c00d045a 0x10e079801d01aa 0x402022c1590019 0x53c32081d5012a)) (q (w 0x27740068155011e 0x114003804300ae 0xa62021c64b0046 0x23c01681d502b2) (w 0x3cc00680070352 0x2f5c5618104805b 0x16404a8149117a 0x34047814f0032))) (q (q (w 0x78c37a805713ba 0x564320800701e6 0x8c3258043005a 0x21a2016c00d02aa) (w 0x2c078814902b2 0x2e0068007005a 0x1c04780170031 0x3400f8018802f)) (q (w 0x554020401981e6 0xfc079800d0c7e 0x55401b401f802e 0x6400f80330076) (w 0x1d4401f800d002e 0x3cc0058001038e 0x329200bc023000e 0xfdc0fb814f03de)))) (q (w 0xfc0008189123a 0x66006822b01e6 0xf1400c863f0071 0x2a401a822b0082) (w 0x40f28a79002e 0x1c011800b007e 0x5c0f3001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(3,1589294),(5,1008912979494748275),(6,13020414067),(8,76473708756678420748132467),(10,107212048482320),(13,1393953123408309991901463347836867033283280902),(14,1139542662825025583),(16,91280614653336103636221966),(18,94018043199622),(19,11437526324480443850790),(20,626470506292930167354853548047),(21,26391433527310),(23,70728875755933253222948911),(24,93696215596118192817561625),(29,69521278227975675520409625),(30,623996741465752960073286107183),(31,2072790),(32,623996741465771012958595514483),(38,284758551601791844287768707086),(43,428),(48,968354193495605302),(63,968361341395017863),(71,1392794),(74,871585959134137387815567229025),(79,815248847051022351),(80,56630687907854),(82,594280740356571452454466150447),(87,9298276037809067155484),(88,282280555386464868729455443995),(93,14430003320),(106,819754100241612915),(121,183),(124,14429708334),(141,10671595675),(142,1085460979356147758),(144,10671579283),(145,9298122869241979609168),(146,10671579275),(147,1080963428250681391),(148,14698143899),(151,9335043393282626437235),(163,2072690),(173,68007944075539751606018063),(182,1139543212648317146),(187,15436898419),(196,15705309290),(200,871582331471207821086140006454),(206,623989487541639186445048225879),(209,747788327763751478406345515036),(212,9335137997462036176943),(215,6510313560),(227,413),(238,1458330),(241,432),(242,420),(244,416),(251,58830046847058),(253,833265996957630579),(268,100067639115891),(276,11409809565),(279,1841990940500246534),(281,120410617757855),(290,1925315),(291,36573806464473370882072601),(310,6510313552),(316,7464540824947335925644485429248047),(320,53332421509149),(327,307042983687456028022492430370),(328,106394770402078996147478615),(334,12987624804171660402780),(337,9150666047630171619382),(354,436899193580371983),(371,463901001343385614),(381,193520556793933),(387,517964540790104090),(392,4464630028179209642009),(393,1837523630058856473),(407,1103481976277581939),(419,481941791085092944),(420,1585333595798208599),(432,8080637785666051260531),(454,1630361895557537869),(456,1761394),(463,76170591763467142023053466),(469,8634085152665811779610),(477,183623408467982),(499,1117024664016584792),(508,311),(513,98967926169768),(525,1085496717980950733),(597,1558296054712582170),(631,1504261105521393678),(683,596758131592515842923497349264),(751,131956428898385),(838,5387097863744825712655),(890,3547447),(905,1080944184179867760),(932,2039922),(933,3514715),(961,1892466),(973,2028466291749516060052333485178886),(980,68725986951197),(1059,614086269680433218555695661215),(1156,465522895143708307142464802077541291606022),(1262,3514721),(1264,3514703),(1274,3449191),(1289,3547439),(1333,1135030266030686301),(1352,8486484158686758821927),(1353,68725987016733),(1364,1504255606821888014),(1371,3416427),(1373,67707889381477186628796509),(1394,132506990731433),(1458,3514711),(1479,1558366974286454810),(1482,1058470171877130378),(1515,8486511180284925698087),(1535,126454441107527),(1603,1117015867252736089),(1628,13208386729564038815782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577041 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7ec185812701a9 0x1403f80f303ba 0x5e006800b000e 0x16fc0ee832f0d09) (w 0x155c1cf401981e6 0x2f5c113401f8836 0x78c4ee8a13012a 0x5c320801900ae)) (q (w 0x5240ea806d0c96 0x1fc0a7808f005e 0x34003815501ea 0x2c002800301e6) (w 0xf9c188880e802f 0xdc401e87a90546 0x2bc0208c8706c2 0x29200cc5df0002))) (q (q (w 0x177c00c863f0246 0x660798001007e 0x8e4201809f0055 0x166c2cc801f15ca) (w 0xfc31f804106c2 0x6600c81d501e6 0x284c00fc075044d 0x6740f187e917ae)) (q (w 0x53c04781d50032 0x5c000803f000a 0x2c0ac815501e6 0x14017800d000e) (w 0x3cc003800b0006 0x1e3414082788007 0x1d40104005838e 0x190400287e917ae)))) (q (q (q (w 0x5b42ef81910346 0x27740bb81210236 0x1c0f18a1300ae 0x3cc001864b0252) (w 0x7a002c00d02b2 0x55414e87e917ae 0x29ac3208b9503aa 0x5dc08d8125000a)) (q (w 0x78c509805713ba 0xc3258129000e 0x16006815901e6 0x7432080110431) (w 0x2e3c548400b81e6 0xa40d48021025e 0x15c3a5810d0016 0x2e07981e31426))) (q (q (w 0xeac32081550539 0x140c4800b14d6 0x192c02b89dd02b2 0x48408d810d000e) (w 0x1600680030252 0xc1c48e803b1019 0x29ac0aa80410c7e 0x46c002803f0002)) (q (w 0x34001810d0252 0xe006815d01e6 0xc1c840058e92 0x3600187828017) (w 0x51a008c3f90061 0x91c43240178006 0x1c3fd8bff10ba 0x3cc0058001001a))))) (q (q (q (q (w 0x66079884b000a 0x203c49980111275 0x53c0ac819c8023 0x640798001007e) (w 0x2c000800d0022 0x5740798007000a 0x119454940078032 0x2c01f80011196)) (q (w 0x1c4138803117a 0x1e0798019029e 0x1e003815d0031 0x57c003400b82ca) (w 0x341488856801b 0x400581c70ea2 0x5c00180050722 0x5a4003815501e6))) (q (q (w 0xe0048001800e 0x2002c31f0001 0xc8c00040078632 0x2e00780008013) (w 0x2006c0130001 0x21cc000400f862e 0x4e47780008023 0x2c001800d0049)) (q (w 0x664288000802f 0x2aea00ec2450001 0xf1c136801f8452 0x64119871311da) (w 0x34001800b002e 0x86000800f000e 0x86010815d0031 0x7dc25580b1035d)))) (q (q (q (w 0x53447a8abb009a 0xf0c3a588e70c96 0x2aa400a84ef077e 0x23a41bb805713c2) (w 0x7447c80190466 0x2c008801311da 0x1c000800d0006 0x7c1a44023801e)) (q (w 0x15c4ee80190466 0x2c000801711da 0x3c003800d0006 0x23d431f8903003f) (w 0x23a41bb80230142 0x7447c80190466 0x8e0078001000e 0xc4c1628111045d))) (q (q (w 0x54c0a68809105a 0x23b400c823311d2 0x1c00080130022 0x14340fb4025801e) (w 0xd1c1e1879b1212 0x240c31f88f5066e 0x8cc47482fb003e 0x15c4ee8b650032)) (q (w 0x4c476801d11f2 0x3c00380010022 0x1dc03c8024803f 0xc00580230d1a) (w 0xe341474023801a 0x9c2b2801b0b1a 0x1bd42ea8cb90a46 0x2adc0f289f503c6)))))) (q (q (q (w 0xcec05d84ef03d2 0x8cc47483770776 0x7640cf805713c2 0x18432588f505ce) (w 0x8400e88f90032 0x2c00080130022 0x3c0038003001a 0x130442340118722)) (q (w 0x18fc3c183f703ee 0x4447380a111ea 0x23a41bb84ef077a 0x15c4f080190466) (w 0x14011801d11f2 0x3c00380010012 0x2c00c802302b6 0x7a002c00d0006))) (q (w 0x23b4554807300e2 0x5411988e906ee 0x239c02b89e1023a 0x23e400c800501f2) (w 0x5c0008021003a 0x57400780070006 0x32 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h80 h94 h95 h96 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3922,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,Z2088,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,Z1285,Z2254,Z3220⟩,⟨⟨Z573,Z4099,Z573,Z573⟩,Z1519,(R u63 Z2388 63),Z3594⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,Z2699,Z3809⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3941,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z2969⟩,⟨⟨(R u80 Z387 80),Z4025,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1344,Z2275,Z3323⟩,⟨⟨Z656,Z4126,Z656,Z656⟩,(R u98 Z1731 98),Z2488,Z3680⟩,⟨Z937,(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3959,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,Z2181,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2329,Z3427⟩,⟨⟨(R Z722 u94 94),Z4144,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1781,(R u98 (R u82 Z2587 82) 98),Z3729⟩,⟨(R u18 Z985 18),(R u39 Z2014 39),Z2782,Z3876⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3977 u15 15),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1228 96),Z2228,(R Z3093 u59 59)⟩,⟨⟨(R Z534 u15 15),Z4063,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1452,Z2359,Z3539⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4160,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,(R u98 Z1828 98),Z2654,Z3773⟩,⟨Z1039,Z2055,(R Z2882 u55 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),Z2102,(R u123 Z2940 123)⟩,⟨⟨(R Z348 u103 103),Z4009,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1290 18),Z2258,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4114,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 (R u80 Z1649 80) 96),(R u63 (R u39 Z2399 39) 63),Z3613⟩,⟨(R u82 Z906 82),(R Z1904 u103 103),Z2710,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1156,(R u98 Z2148 98),Z2990⟩,⟨⟨Z406,Z4029,Z406,Z406⟩,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3331⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,(R u98 Z1737 98),Z2513,Z3686⟩,⟨Z950,(R u39 Z1959 39),Z2755,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3963 u15 15),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1213 96),(R Z2195 u59 59),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R Z1420 u32 32),Z2333,Z3488⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4148,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R Z1795 u103 103),Z2610,Z3738⟩,⟨(R u82 Z1000 82),(R u39 Z2020 39),Z2793,Z3881⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3981,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1239,Z2233,(R u123 Z3101 123)⟩,⟨⟨Z545,Z4084,Z545,Z545⟩,(R (R Z1471 u31 31) u61 61),Z2364,Z3570⟩,⟨⟨(R u96 (R u80 Z822 80) 96),Z4164,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,(R u98 Z1839 98),Z2665,Z3787⟩,⟨Z1053,(R Z2060 u103 103),Z2898,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2112,Z2948⟩,⟨⟨(R Z352 u103 103),Z4014,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1311,Z2265,(R u63 Z3265 63)⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R u34 (R u1 Z1668 1) 34),(R Z2457 u16 16),Z3635⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z2998⟩,⟨⟨(R u1 Z424 1),Z4033,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u123 Z1376 123),Z2309,Z3339⟩,⟨⟨Z666,Z4134,Z666,Z666⟩,(R u98 (R Z1745 u66 66) 98),Z2539,Z3710⟩,⟨Z965,(R u39 Z1971 39),Z2762,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3968 u15 15),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1217 96),(R u123 Z2206 123),(R u123 Z3068 123)⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,(R u96 Z1427 96),Z2343,Z3496⟩,⟨⟨(R u80 Z807 80),Z4152,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R u82 Z1010 82),Z2027,Z2804,Z3885⟩⟩,⟨⟨⟨(R u39 Z304 39),Z3986,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1251,Z2241,Z3177⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2369,Z3577⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2679,Z3794⟩,⟨Z1064,Z2067,(R (R Z2907 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3937,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1121 82),(R u34 Z2119 34),(R Z2963 u125 125)⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1328 82),Z2270,(R u63 Z3270 63)⟩,⟨⟨Z638,Z4122,Z638,Z638⟩,(R u98 (R u65 Z1694 65) 98),(R Z2461 u16 16),Z3644⟩,⟨Z922,(R u98 Z1932 98),Z2736,Z3833⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,Z1182,Z2170,Z3013⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1397,(R (R Z2325 u111 111) u125 125),Z3395⟩,⟨⟨(R Z693 u16 16),Z4138,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u39 Z1764 39),(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R u18 Z973 18),(R (R u39 Z1983 39) u55 55),Z2776,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3973 u15 15),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R Z2218 u111 111),Z3087⟩,⟨⟨Z521,Z4059,Z521,Z521⟩,(R u96 Z1438 96),Z2349,Z3522⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4156,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,(R u34 Z1815 34),(R Z2643 u119 119),Z3762⟩,⟨Z1027,Z2051,Z2872,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3996,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1274,Z2249,(R Z3198 u61 61)⟩,⟨⟨Z562,Z4094,Z562,Z562⟩,Z1507,Z2375,Z3587⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1867 39),Z2692,Z3803⟩,⟨Z1071,Z2077,Z2912,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z2089,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,Z1286,Z2255,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z574,Z4100,Z574,Z574⟩,Z1520,(R u63 (R u39 Z2390 39) 63),Z3596⟩,⟨(R u82 Z901 82),(R Z1900 u103 103),Z2700,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z2972⟩,⟨⟨(R u80 Z388 80),Z4026,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1349,Z2276,Z3325⟩,⟨⟨Z657,Z4127,Z657,Z657⟩,(R u98 Z1732 98),Z2499,Z3682⟩,⟨Z938,(R u98 Z1943 98),(R Z2751 u125 125),Z3841⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3960,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1201,Z2185,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1410,Z2330,Z3428⟩,⟨⟨(R u80 Z751 80),Z4145,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1782,Z2594,Z3733⟩,⟨(R u18 Z986 18),(R u39 Z2016 39),Z2783,Z3878⟩⟩,⟨⟨⟨Z249,(R Z3978 u15 15),Z249,Z249⟩,Z1231,Z2229,(R Z3094 u59 59)⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,Z1453,Z2361,Z3540⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4161,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,(R u98 Z1829 98),Z2655,Z3774⟩,⟨Z1043,Z2056,(R Z2883 u55 55),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2103,(R u123 Z2941 123)⟩,⟨⟨(R Z349 u103 103),Z4010,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1293 18),Z2259,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z615,Z4115,Z615,Z615⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2435,Z3620⟩,⟨(R u82 Z907 82),Z1905,Z2719,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,(R u98 Z2151 98),Z2991⟩,⟨⟨(R u1 Z417 1),Z4030,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3333⟩,⟨⟨Z663,Z4131,Z663,Z663⟩,(R u98 Z1739 98),Z2525,Z3697⟩,⟨Z961,(R u39 Z1962 39),Z2756,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3964 u15 15),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R Z2196 u59 59),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z471,Z4049,Z471,Z471⟩,(R u96 Z1421 96),Z2339,Z3489⟩,⟨⟨(R u80 Z804 80),Z4149,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1799,(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u82 Z1007 82),(R u39 Z2021 39),Z2794,Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3982,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1245,Z2235,(R u123 Z3106 123)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R (R Z1473 u31 31) u61 61),Z2365,Z3572⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z4165,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,(R u98 Z1840 98),Z2670,Z3789⟩,⟨Z1057,(R Z2061 u103 103),Z2901,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1108 82),Z2114,(R u123 Z2953 123)⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,(R u82 Z1316 82),Z2266,(R u63 Z3266 63)⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,(R u34 (R u1 Z1669 1) 34),(R Z2458 u16 16),Z3637⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3003⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u123 Z1383 123),Z2311,Z3341⟩,⟨⟨Z677,Z4135,Z677,Z677⟩,Z1746,(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨Z966,(R (R u39 Z1979 39) u55 55),Z2763,Z3862⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3970 u15 15),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1218,(R u123 Z2210 123),Z3071⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,(R u96 Z1432 96),Z2344,Z3503⟩,⟨⟨(R u80 Z808 80),Z4153,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u34 Z1810 34),(R u123 Z2622 123),Z3759⟩,⟨(R u82 Z1011 82),Z2028,Z2805,Z3886⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3990,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1262,Z2242,Z3190⟩,⟨⟨Z555,Z4091,Z555,Z555⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2370,Z3578⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1854 39),Z2680,Z3799⟩,⟨Z1065,Z2070,(R (R Z2909 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1126 u94 94),(R u34 Z2122 34),Z2965⟩,⟨⟨(R Z378 u16 16),Z4021,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1329 82),Z2272,(R u63 Z3272 63)⟩,⟨⟨Z647,Z4123,Z647,Z647⟩,(R u98 (R u65 Z1695 65) 98),(R u80 Z2474 80),Z3654⟩,⟨Z926,(R u98 Z1936 98),Z2745,Z3835⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3956,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1185,Z2172,Z3015⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1398,(R (R Z2326 u111 111) u125 125),Z3397⟩,⟨⟨(R u80 Z699 80),Z4139,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u39 Z1765 39),(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨(R u18 Z974 18),(R (R u39 Z1984 39) u55 55),Z2778,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3974 u15 15),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1225 96),Z2223,Z3088⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,(R u96 Z1439 96),Z2356,Z3524⟩,⟨⟨(R u80 Z812 80),Z4157,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1824,Z2647,Z3763⟩,⟨Z1032,Z2052,Z2878,Z3899⟩⟩,⟨⟨⟨Z328,Z3998,Z328,Z328⟩,Z1280,Z2250,(R Z3199 u61 61)⟩,⟨⟨Z563,Z4095,Z563,Z563⟩,Z1508,Z2377,Z3589⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1868 39),Z2695,Z3805⟩,⟨Z1072,Z2080,Z2920,(R Z3919 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),Z2091,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z340,Z4006,Z340,Z340⟩,Z1287,Z2256,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z581,Z4101,Z581,Z581⟩,(R Z1521 u32 32),(R u63 Z2394 63),Z3602⟩,⟨(R u82 Z902 82),(R Z1901 u103 103),Z2706,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1154 u31 31) u55 55),Z2140,Z2977⟩,⟨⟨(R u80 Z396 80),Z4027,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1355,Z2281,Z3327⟩,⟨⟨Z658,Z4128,Z658,Z658⟩,(R u98 Z1735 98),Z2511,Z3683⟩,⟨Z948,(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨Z194,(R Z3961 u15 15),Z194,Z194⟩,(R u96 Z1210 96),(R Z2191 u59 59),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1414,Z2331,Z3437⟩,⟨⟨(R u80 Z752 80),Z4146,(R u80 Z752 80),(R u80 Z752 80)⟩,(R Z1793 u103 103),Z2597,Z3735⟩,⟨(R u82 Z997 82),(R u39 Z2017 39),Z2787,Z3879⟩⟩,⟨⟨⟨Z261,(R Z3979 u15 15),Z261,Z261⟩,Z1235,Z2230,(R Z3096 u59 59)⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,(R (R Z1469 u31 31) u61 61),Z2362,Z3542⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z4162,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,(R u98 Z1836 98),Z2656,Z3784⟩,⟨Z1044,Z2057,(R Z2884 u55 55),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2106,(R u123 Z2942 123)⟩,⟨⟨(R Z350 u103 103),Z4012,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1299 18),Z2261,(R u63 Z3235 63)⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,(R u34 (R u1 Z1663 1) 34),Z2446,Z3632⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,(R u98 Z2154 98),Z2992⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3335⟩,⟨⟨Z664,Z4132,Z664,Z664⟩,(R u98 Z1740 98),Z2537,Z3703⟩,⟨Z962,(R u39 Z1965 39),Z2757,Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3965 u15 15),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1215,(R u123 Z2199 123),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,(R u96 Z1425 96),Z2341,Z3493⟩,⟨⟨(R u80 Z805 80),Z4150,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R u82 Z1008 82),Z2025,Z2799,Z3883⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,Z1247,Z2236,Z3111⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,Z1490,Z2367,Z3574⟩,⟨⟨(R u80 Z825 80),Z4166,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u98 Z1841 98),Z2673,Z3791⟩,⟨Z1058,Z2064,Z2904,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3935,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),Z2115,(R u123 Z2954 123)⟩,⟨⟨(R Z374 u16 16),Z4017,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1322 82),Z2267,(R u63 Z3267 63)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,(R u98 (R u65 Z1689 65) 98),(R Z2459 u16 16),Z3639⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z2732,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3004⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,(R Z1388 u95 95),Z2320,Z3359⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,(R u39 Z1751 39),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨Z967,(R (R u39 Z1981 39) u55 55),Z2767,Z3864⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3971 u15 15),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1222 96),(R u123 Z2212 123),Z3085⟩,⟨⟨Z516,Z4056,Z516,Z516⟩,(R u96 Z1433 96),Z2345,Z3517⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4154,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,(R u34 Z1811 34),(R u123 Z2629 123),Z3760⟩,⟨Z1023,Z2030,Z2859,Z3895⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3992,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1267,Z2244,Z3194⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,(R (R Z1499 u95 95) u125 125),Z2371,Z3579⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1855 39),Z2690,Z3800⟩,⟨Z1069,Z2074,(R (R Z2910 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3939,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R u34 Z2125 34),Z2966⟩,⟨⟨(R Z379 u16 16),Z4023,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1337 u94 94),Z2273,Z3317⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R u34 (R Z1729 u2 2) 34),(R u80 Z2476 80),Z3661⟩,⟨Z934,(R u98 Z1937 98),(R (R Z2747 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨Z174,Z3957,Z174,Z174⟩,Z1186,Z2174,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,(R Z2327 u125 125),Z3399⟩,⟨⟨(R u80 Z701 80),Z4140,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1766,(R u98 (R u82 Z2583 82) 98),Z3724⟩,⟨(R u18 Z981 18),Z2011,Z2779,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3975 u15 15),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1226 96),Z2224,Z3091⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,Z1444,Z2357,Z3536⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4158,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,(R u98 Z1826 98),Z2652,Z3764⟩,⟨Z1037,Z2053,(R Z2880 u55 55),Z3900⟩⟩,⟨⟨⟨Z329,Z3999,Z329,Z329⟩,Z1282,Z2252,(R Z3200 u61 61)⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,Z1509,Z2381,Z3591⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2696,Z3806⟩,⟨Z1074,Z2083,Z2922,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2096,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z343,Z4008,Z343,Z343⟩,Z1288,Z2257,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z585,Z4102,Z585,Z585⟩,(R Z1526 u32 32),(R u63 (R u39 Z2396 39) 63),Z3604⟩,⟨(R u82 Z903 82),Z1903,Z2707,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z2978⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3328⟩,⟨⟨Z659,Z4129,Z659,Z659⟩,(R u98 Z1736 98),Z2512,Z3684⟩,⟨Z949,(R u98 Z1950 98),Z2753,Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3962 u15 15),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1212,(R Z2193 u59 59),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1415 u32 32),Z2332,Z3458⟩,⟨⟨(R u80 Z755 80),Z4147,(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z1794 u103 103),Z2598,Z3737⟩,⟨(R u82 Z998 82),(R u39 Z2019 39),Z2788,Z3880⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3980 u15 15),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1236,Z2231,(R u123 Z3100 123)⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,(R (R Z1470 u31 31) u61 61),Z2363,Z3543⟩,⟨⟨(R u80 Z821 80),Z4163,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u98 Z1837 98),Z2664,Z3786⟩,⟨Z1051,(R Z2059 u103 103),Z2897,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3931,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1095 18),Z2109,Z2947⟩,⟨⟨(R Z351 u103 103),Z4013,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u18 Z1306 18),Z2262,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z624,Z4117,Z624,Z624⟩,(R u34 (R u1 Z1666 1) 34),Z2456,Z3633⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z2997⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u123 Z1371 123),Z2307,Z3337⟩,⟨⟨Z665,Z4133,Z665,Z665⟩,(R u98 Z1742 98),Z2538,Z3704⟩,⟨Z964,(R u39 Z1969 39),Z2761,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3967 u15 15),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1216 96),(R u123 Z2204 123),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z507 u66 66),Z4052,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u96 Z1426 96),Z2342,Z3495⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4151,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R u82 Z1009 82),Z2026,Z2802,Z3884⟩⟩,⟨⟨⟨Z303,Z3984,Z303,Z303⟩,Z1248,Z2240,(R Z3123 u128 128)⟩,⟨⟨Z550,Z4089,Z550,Z550⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2368,Z3575⟩,⟨⟨Z830,Z4167,Z830,Z830⟩,Z1850,Z2678,Z3792⟩,⟨Z1063,Z2065,(R (R Z2906 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u82 Z1115 82),Z2117,Z2958⟩,⟨⟨(R Z375 u16 16),Z4018,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u82 Z1323 82),Z2269,(R u63 Z3269 63)⟩,⟨⟨Z637,Z4121,Z637,Z637⟩,(R u98 (R u65 Z1692 65) 98),(R Z2460 u16 16),Z3641⟩,⟨Z917,(R u34 Z1922 34),Z2733,Z3832⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3010⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3392⟩,⟨⟨Z691,Z4137,Z691,Z691⟩,(R u39 Z1763 39),(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R u18 Z972 18),(R (R u39 Z1982 39) u55 55),Z2768,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3972 u15 15),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1223 96),(R u123 Z2216 123),Z3086⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,(R u96 Z1437 96),Z2348,Z3521⟩,⟨⟨(R u80 Z810 80),Z4155,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u34 Z1813 34),(R u123 Z2635 123),Z3761⟩,⟨Z1025,Z2031,Z2871,Z3896⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3995,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1268,Z2245,Z3195⟩,⟨⟨Z561,Z4093,Z561,Z561⟩,Z1506,Z2374,Z3585⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1866 39),Z2691,Z3801⟩,⟨Z1070,Z2076,(R Z2911 u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3940 u15 15),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1135,(R u34 Z2128 34),Z2968⟩,⟨⟨(R u80 Z381 80),Z4024,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1341,Z2274,Z3318⟩,⟨⟨Z654,Z4125,Z654,Z654⟩,(R u98 Z1730 98),(R (R Z2482 u111 111) u128 128),Z3665⟩,⟨Z935,(R u98 Z1938 98),(R (R Z2748 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3958,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1188,Z2179,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,(R (R Z2328 u111 111) u125 125),Z3410⟩,⟨⟨(R u80 Z712 80),Z4142,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1770,(R u98 (R u82 Z2586 82) 98),Z3725⟩,⟨(R u18 Z983 18),(R u39 Z2013 39),Z2781,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3976 u15 15),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2226,(R Z3092 u59 59)⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,Z1447,Z2358,Z3538⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z4159,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,(R u98 Z1827 98),Z2653,Z3765⟩,⟨Z1038,Z2054,(R Z2881 u55 55),Z3901⟩⟩,⟨⟨⟨Z331,Z4000,Z331,Z331⟩,Z1283,Z2253,(R Z3201 u61 61)⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,Z1510,(R u63 Z2385 63),Z3593⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2697,Z3808⟩,⟨Z1075,Z2086,Z2932,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
