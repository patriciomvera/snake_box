import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7583703057) (lf 139103053717661) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 103916399648939) (lf 129758144315562) (lf 138553095848026)) (node (lf 120407060603027) (lf 129207314768011) (lf 139104060407996) (lf 120407060603027)) (node (lf 127005338427527) (lf 7852499029) (lf 3293509) (lf 127005338427527))) (node (node (lf 11208417415) (lf 63225610002451) (lf 12987084341976450695248) (lf 126454038577176)) (node (lf 14161436819) (lf 95509714816837451367415836) (lf 1974385) (lf 2064508)) (node (lf 1302559) (lf 5436432399) (lf 3449251) (lf 1302559)) (node (lf 58827831877675) (lf 118211661586583) (lf 3490139) (lf 58827831877675))) (node (node (lf 13624270987) (lf 16443154611) (lf 1892455) (lf 102265185058846)) (node (lf 47832447049751) (lf 401441) (lf 1666395641519816786) (lf 47832447049751)) (node (lf 2214830105) (lf 62128917192777) (lf 3227941) (lf 2214830105)) (node (lf 7315267629) (lf 12765570287955624935450) (lf 3391851) (lf 7315267629))) (node (node (lf 2080514063) (lf 450585) (lf 1621353597059530792) (lf 1490998)) (node (lf 1269787) (lf 5436416071) (lf 139104664576181) (lf 1269787)) (node (lf 160532187676712) (lf 12470512451469814947858) (lf 3506487) (lf 160532187676712)) (node (lf 1360113478899417102) (lf 68725987057741) (lf 3342709) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 132503030849681) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 1204243) (lf 12550758555) (lf 68726792478765) (lf 1835104)) (node (lf 120407194820755) (lf 6241755211) (lf 1056893) (lf 120407194820755)) (node (lf 335911) (lf 14295916693) (lf 3457359) (lf 335911))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 15101305041) (lf 138548666662936)) (node (lf 954862087250813074) (lf 139100905971869) (lf 13577380161132188991536) (lf 954862087250813074)) (node (lf 10551960966121102983182) (lf 1504253957957566478) (lf 3383707) (lf 10551960966121102983182)) (node (lf 58827831861259) (lf 15101255881) (lf 3490145) (lf 58827831861259))) (node (node (lf 1155085) (lf 1499191) (lf 1612345848116068390) (lf 128653464518686)) (node (lf 118207768879251) (lf 1679561) (lf 134706483716307) (lf 118207768879251)) (node (lf 6509830169) (lf 132506252353737) (lf 3211559) (lf 6509830169)) (node (lf 12684992683) (lf 120960977617098) (lf 3244397) (lf 12684992683))) (node (node (lf 3154239499) (lf 1531963) (lf 128108541313192) (lf 123157785346106)) (node (lf 32437673615379) (lf 1646791) (lf 138554908508340) (lf 32437673615379)) (node (lf 12081004712) (lf 118211795902611) (lf 3473723) (lf 12081004712)) (node (lf 11879702695) (lf 139103322218715) (lf 3219847) (lf 11879702695)))) (node (node (node (lf 4764852231) (lf 1080961229026328744) (lf 6510338079) (lf 131951059927056)) (node (lf 3422773267) (lf 4094124061) (lf 132507057873101) (lf 1884262)) (node (lf 8043618171440365453450) (lf 14027432139) (lf 3162371) (lf 8043618171440365453450)) (node (lf 11879653543) (lf 16443482325) (lf 3277139) (lf 11879653543))) (node (node (lf 2885804043) (lf 1089973376620331187) (lf 63229100089443) (lf 119857237147676)) (node (lf 30238650343447) (lf 1532087) (lf 132506990739664) (lf 30238650343447)) (node (lf 1318945) (lf 6510223437) (lf 3359007) (lf 1318945)) (node (lf 129204227498123) (lf 15101141145) (lf 3309923) (lf 129204227498123))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 127008828350631) (lf 131953073193006)) (node (lf 118207768879239) (lf 1630279) (lf 1099011914909499570) (lf 118207768879239)) (node (lf 123705863954589) (lf 1080987069898653896) (lf 3359023) (lf 123705863954589)) (node (lf 12684992653) (lf 120410617757850) (lf 3375473) (lf 12684992653))) (node (node (lf 3154370575) (lf 32439015923739) (lf 1630362445917470794) (lf 1523770)) (node (lf 50031738740763) (lf 1908937) (lf 14020102025498824900668) (lf 50031738740763)) (node (lf 30239724199943) (lf 120410953375891) (lf 3350935) (lf 30239724199943)) (node (lf 3288719405) (lf 139103053766861) (lf 3359103) (lf 3288719405)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 778327) (lf 86871619387416)) (node (lf 10403111059) (lf 68723570860061) (lf 139104396091565) (lf 138554169589866)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3260675) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 1540282755446358038) (lf 3473751) (lf 15637749897))) (node (node (lf 10403029131) (lf 499765) (lf 133606435250403) (lf 131951865233436)) (node (lf 47830836371475) (lf 1499295) (lf 1085497268139327664) (lf 47830836371475)) (node (lf 2214846489) (lf 7584096337) (lf 3490079) (lf 2214846489)) (node (lf 1053944579064422538) (lf 1794139) (lf 3506535) (lf 1053944579064422538))) (node (node (lf 1171471) (lf 12282290327) (lf 127008761233574) (lf 123157516910646)) (node (lf 118208171532423) (lf 127008023060679) (lf 68727329415221) (lf 118208171532423)) (node (lf 123705863938201) (lf 63227623530515) (lf 3211569) (lf 123705863938201)) (node (lf 1433647) (lf 68725987057755) (lf 3391859) (lf 1433647))) (node (node (lf 97316511015053) (lf 1414162721943142426) (lf 130307900334283) (lf 126458467762266)) (node (lf 85232590957988797898440714) (lf 12175328519691929477130) (lf 139104664395965) (lf 85232590957988797898440714)) (node (lf 127005338443943) (lf 1089988771796639890) (lf 3522881) (lf 127005338443943)) (node (lf 62125695688721) (lf 123709890928797) (lf 3473791) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 91882494582086001678942224) (lf 139103053652125) (lf 86871082516496)) (node (lf 7674638247921714299016) (lf 103916399648923) (lf 129207784521898) (lf 126458870415456)) (node (lf 102814874558603) (lf 119860459298954) (lf 25636634718) (lf 102814874558603)) (node (lf 127005875298439) (lf 1745107) (lf 3342661) (lf 127005875298439))) (node (node (lf 13356032135) (lf 63225878437907) (lf 12987084341976450695200) (lf 128653061865496)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 62129722695729) (lf 7748434236364146507923)) (node (lf 18144022454295) (lf 5436399631) (lf 3482023) (lf 18144022454295)) (node (lf 32438747488267) (lf 118211594469526) (lf 3318163) (lf 32438747488267))) (node (node (lf 11476885643) (lf 12685058197) (lf 56631493189671) (lf 119857371365406)) (node (lf 47832446984199) (lf 1441222253529661472) (lf 1666395641519816754) (lf 47832446984199)) (node (lf 2214830097) (lf 132506252353741) (lf 3260709) (lf 2214830097)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3457387) (lf 7315365933))) (node (node (lf 3154255887) (lf 434201) (lf 1621357445551554600) (lf 138550679928886)) (node (lf 32437673631771) (lf 7047028807) (lf 139104664330421) (lf 32437673631771)) (node (lf 1417385) (lf 12470512453668838203410) (lf 3522871) (lf 1417385)) (node (lf 1360113478899384334) (lf 68725987057693) (lf 3252619) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 1812127763) (lf 1548349) (lf 13429788191944845393964) (lf 138553498501216)) (node (lf 120407194820747) (lf 7315497035) (lf 8657969249) (lf 120407194820747)) (node (lf 401449) (lf 1810645) (lf 3490127) (lf 401449))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 15101206689) (lf 86871887822876)) (node (lf 1237015) (lf 139100905906333) (lf 13577380161132188794928) (lf 1237015)) (node (lf 10551960966121102950414) (lf 1504253957957533710) (lf 3522823) (lf 10551960966121102950414)) (node (lf 10994736874783114616842) (lf 15101255833) (lf 3514795) (lf 10994736874783114616842))) (node (node (lf 86321394720907) (lf 3691405351) (lf 1612345298024710182) (lf 131951999451166)) (node (lf 87421443301511) (lf 1745097) (lf 134156727894226) (lf 87421443301511)) (node (lf 6509830161) (lf 123709085524113) (lf 3244331) (lf 6509830161)) (node (lf 15906218155) (lf 990912328639266970) (lf 3309933) (lf 15906218155))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 131957033337000) (lf 126456320278586)) (node (lf 50029859659795) (lf 15638012103) (lf 2072701) (lf 50029859659795)) (node (lf 1368103) (lf 133605361361107) (lf 3506491) (lf 1368103)) (node (lf 11745452199) (lf 123709890977949) (lf 3375485) (lf 11745452199)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 6376087639) (lf 1179664)) (node (lf 5570256915) (lf 8389107771) (lf 139104127639757) (lf 138553901154406)) (node (lf 1286173) (lf 14832738507) (lf 3187075) (lf 1286173)) (node (lf 15637749927) (lf 1761367) (lf 3342675) (lf 15637749927))) (node (node (lf 5033287691) (lf 1482805) (lf 194620672491619) (lf 123155772080156)) (node (lf 47830836387863) (lf 1532079) (lf 132506990739632) (lf 47830836387863)) (node (lf 18144022470681) (lf 7583965261) (lf 3408159) (lf 18144022470681)) (node (lf 129204361715851) (lf 123159665344712) (lf 3342691) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 127558852821190) (lf 1425454)) (node (lf 118209782161559) (lf 6912925767) (lf 133605831098546) (lf 118209782161559)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 3457327) (lf 123705863954585)) (node (lf 15906349229) (lf 1810525) (lf 3457393) (lf 15906349229))) (node (node (lf 87420906365067) (lf 1414163272303001642) (lf 1630362445917470762) (lf 138550948364346)) (node (lf 50031738707987) (lf 1646729) (lf 14020102025498824769596) (lf 50031738707987)) (node (lf 56628540203047) (lf 133605092909203) (lf 3375425) (lf 56628540203047)) (node (lf 3288719401) (lf 121510733389981) (lf 3383707) (lf 3288719401)))) (node (node (node (lf 13355786375) (lf 63225475784723) (lf 6376054815) (lf 102264782405656)) (node (lf 12013723795) (lf 8389107765) (lf 1080994218401956012) (lf 1966192)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3293443) (lf 8117414157133615939732)) (node (lf 1400875) (lf 1540282755446259734) (lf 3490135) (lf 1400875))) (node (node (lf 11476770955) (lf 958517) (lf 15705358563) (lf 1277980)) (node (lf 47832446984211) (lf 1433759) (lf 1990771) (lf 47832446984211)) (node (lf 53328528793625) (lf 6510223377) (lf 3522847) (lf 53328528793625)) (node (lf 1417261) (lf 51133398278219) (lf 3539303) (lf 1417261))) (node (node (lf 17043571204107) (lf 100617260679318) (lf 1908841) (lf 126456051843126)) (node (lf 118209782145159) (lf 127008023044231) (lf 1675403390463148084) (lf 118209782145159)) (node (lf 123705863938193) (lf 63228026216531) (lf 3162419) (lf 123705863938193)) (node (lf 26941189349415) (lf 53332555816989) (lf 3424627) (lf 26941189349415))) (node (node (lf 114908697059469) (lf 12685107379) (lf 130307900137643) (lf 128657491050586)) (node (lf 87421711769747) (lf 129207314784459) (lf 139104597410012) (lf 87421711769747)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3547567) (lf 127005875314855)) (node (lf 3288702993) (lf 139103322218701) (lf 3506559) (lf 3288702993))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 9298167940976811344076) (lf 100065222246416)) (node (lf 7674638256168252850316) (lf 12550824107) (lf 1941613) (lf 128657893703776)) (node (lf 120407060603019) (lf 128656552321162) (lf 8658067569) (lf 120407060603019)) (node (lf 819750800968704134) (lf 14832804051) (lf 3244363) (lf 819750800968704134))) (node (node (lf 84122371432583) (lf 11289920813158069854226) (lf 106390194929471084095471648) (lf 131951596797976)) (node (lf 86321931657363) (lf 139100906021037) (lf 62129454063665) (lf 86321931657363)) (node (lf 17044242358287) (lf 5033746447) (lf 3514795) (lf 17044242358287)) (node (lf 58827831894059) (lf 15101255893) (lf 3375457) (lf 58827831894059))) (node (node (lf 13624369291) (lf 16443220149) (lf 1612345848116297798) (lf 123155906297886)) (node (lf 84023517546404981246148614) (lf 630857) (lf 1666395641519685682) (lf 84023517546404981246148614)) (node (lf 6509830173) (lf 123709085556881) (lf 3309861) (lf 6509830173)) (node (lf 90673421238059478307651596) (lf 121510733439179) (lf 3539307) (lf 90673421238059478307651596))) (node (node (lf 25840603750411) (lf 335897) (lf 132506789404873) (lf 117660227125306)) (node (lf 50029859676187) (lf 7047094345) (lf 138554908754100) (lf 50029859676187)) (node (lf 1482921) (lf 120410953392339) (lf 3211577) (lf 1482921)) (node (lf 1360112928808026126) (lf 123709890978005) (lf 3449251) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 132503030800529) (lf 6510338139) (lf 126453501706256)) (node (lf 3422740499) (lf 4094124085) (lf 13429788193594314162220) (lf 128658296356966)) (node (lf 120409073868939) (lf 6241787981) (lf 1056881) (lf 120409073868939)) (node (lf 7046832169) (lf 2007253) (lf 3539279) (lf 7046832169))) (node (node (lf 1138699) (lf 133603213598867) (lf 123709823778976) (lf 100066027552796)) (node (lf 17044108140563) (lf 851282596235411612) (lf 13577380161131920359472) (lf 17044108140563)) (node (lf 10551960965571011592206) (lf 1504253957554880526) (lf 3211543) (lf 10551960965571011592206)) (node (lf 10994736881380184383498) (lf 14430052505) (lf 3539297) (lf 10994736881380184383498))) (node (node (lf 95117487743115) (lf 3691405335) (lf 128108608643271) (lf 1294366)) (node (lf 118208171548823) (lf 1745101) (lf 134156727894194) (lf 118208171548823)) (node (lf 88521357631641) (lf 132505178546321) (lf 3309867) (lf 88521357631641)) (node (lf 12685025453) (lf 120960977617050) (lf 3342701) (lf 12685025453))) (node (node (lf 2080497671) (lf 33539064487963) (lf 1925227) (lf 128655343566906)) (node (lf 32437673615371) (lf 1712329) (lf 68727329366077) (lf 32437673615371)) (node (lf 30239724216359) (lf 120410819158163) (lf 3522875) (lf 30239724216359)) (node (lf 11745452175) (lf 139103053766869) (lf 3391869) (lf 11745452175)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 778331) (lf 138548129792016)) (node (lf 12013707411) (lf 68723570860085) (lf 139104127639725) (lf 131957099724906)) (node (lf 103914386186389) (lf 15906480331) (lf 3195139) (lf 103914386186389)) (node (lf 11879653513) (lf 47834326425623) (lf 3408215) (lf 11879653513))) (node (node (lf 2885902347) (lf 434227) (lf 194621209362531) (lf 126454307012636)) (node (lf 47832447000599) (lf 1532063) (lf 132506990543024) (lf 47832447000599)) (node (lf 2214846493) (lf 6510223433) (lf 3440927) (lf 2214846493)) (node (lf 129205167022219) (lf 117661972889752) (lf 3424615) (lf 129205167022219))) (node (node (lf 112711552966797) (lf 12282388647) (lf 127558852821158) (lf 102266795671606)) (node (lf 118208171532435) (lf 6912794631) (lf 2007157) (lf 118208171532435)) (node (lf 123705863954577) (lf 1728595) (lf 3506479) (lf 123705863954577)) (node (lf 15906218125) (lf 53332555817045) (lf 3482023) (lf 15906218125))) (node (node (lf 87420906365063) (lf 1414163272303001626) (lf 1630362445917274154) (lf 1753174)) (node (lf 50031738707979) (lf 1663051) (lf 14020102025498287898684) (lf 50031738707979)) (node (lf 56628003266567) (lf 133605361344659) (lf 3473729) (lf 56628003266567)) (node (lf 3288719377) (lf 139103053766813) (lf 3408255) (lf 3288719377)))) (node (node (node (lf 11208351879) (lf 32439284424723) (lf 778271) (lf 119856968712216)) (node (lf 12013756563) (lf 8389107757) (lf 1135037413930401964) (lf 138554572243056)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3326211) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3359067) (lf 32438747504683))) (node (node (lf 13624254603) (lf 7852236853) (lf 16242229475) (lf 138548935098396)) (node (lf 30238650327047) (lf 499761) (lf 64329148555315) (lf 30238650327047)) (node (lf 2214846481) (lf 7583965201) (lf 3178789) (lf 2214846481)) (node (lf 3288703019) (lf 12765570287955625001034) (lf 3211625) (lf 3288703019))) (node (node (lf 17043571204103) (lf 450613) (lf 62129454243913) (lf 128655075131446)) (node (lf 1253401) (lf 117661167575174) (lf 1675407238955171892) (lf 1253401)) (node (lf 123705863905425) (lf 63227757748243) (lf 3309875) (lf 123705863905425)) (node (lf 26941189349391) (lf 68725718605853) (lf 3277173) (lf 26941189349391))) (node (node (lf 97316511015049) (lf 12685107371) (lf 129758144512202) (lf 131956025983066)) (node (lf 87421711769739) (lf 120410282221707) (lf 139104597409980) (lf 87421711769739)) (node (lf 127004935774343) (lf 6241820755) (lf 3178821) (lf 127004935774343)) (node (lf 7583703085) (lf 123709890863261) (lf 3539327) (lf 7583703085))))) (node (node (node (node (lf 1204363) (lf 132503030849705) (lf 8265136760400524181660) (lf 102264245534736)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 68727060930667) (lf 131956428636256)) (node (lf 120409073885339) (lf 5436448843) (lf 8658067553) (lf 120409073885339)) (node (lf 1384489) (lf 16443416787) (lf 3359055) (lf 1384489))) (node (node (lf 92919001325703) (lf 133602945179827) (lf 12987084341976450596896) (lf 1245208)) (node (lf 117108525670547) (lf 139100906021021) (lf 13577380161132188991568) (lf 117108525670547)) (node (lf 10551960966121102983190) (lf 1504253957957566534) (lf 3547567) (lf 10551960966121102983190)) (node (lf 58827026554891) (lf 14430150809) (lf 3473761) (lf 58827026554891))) (node (node (lf 13624500363) (lf 16443154581) (lf 1612345848116297766) (lf 126454441230366)) (node (lf 87421443301523) (lf 178126521466952) (lf 1666395090623021106) (lf 87421443301523)) (node (lf 2214797329) (lf 132505178579089) (lf 3326245) (lf 2214797329)) (node (lf 11879686315) (lf 120410684874907) (lf 3178861) (lf 11879686315))) (node (node (lf 2080497675) (lf 1405152774043533336) (lf 132506789404841) (lf 119859250413626)) (node (lf 50031738724379) (lf 14027399367) (lf 134706416484532) (lf 50031738724379)) (node (lf 1482925) (lf 133605092925651) (lf 3391803) (lf 1482925)) (node (lf 97318524510375) (lf 123709890977997) (lf 3187075) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 797232803100295312) (lf 794719) (lf 128652524994576)) (node (lf 5570224147) (lf 4094124077) (lf 139104396091627) (lf 131956831289446)) (node (lf 6862900449933387776138) (lf 7315628109) (lf 1056865) (lf 6862900449933387776138)) (node (lf 860201) (lf 1745045) (lf 3162451) (lf 860201))) (node (node (lf 1812062219) (lf 837769598330101906) (lf 1859683) (lf 102265050841116)) (node (lf 17044108140551) (lf 1135011022429913260) (lf 132507057856721) (lf 17044108140551)) (node (lf 720663361889681550) (lf 1712209) (lf 3244315) (lf 720663361889681550)) (node (lf 129204361732267) (lf 15101239449) (lf 3162467) (lf 129204361732267))) (node (node (lf 95118293049483) (lf 3691307031) (lf 128108608413863) (lf 138549069316126)) (node (lf 100615582834823) (lf 14228750536) (lf 134156727763122) (lf 100615582834823)) (node (lf 88521357631633) (lf 132506252353681) (lf 3457325) (lf 88521357631633)) (node (lf 15906250925) (lf 120960977551514) (lf 3285391) (lf 15906250925))) (node (node (lf 3154239495) (lf 33539064422427) (lf 58830516477995) (lf 131953878499386)) (node (lf 50029859659787) (lf 15638077641) (lf 14020102025498824900700) (lf 50029859659787)) (node (lf 56628003282983) (lf 133605361377491) (lf 3277117) (lf 56628003282983)) (node (lf 1450033) (lf 121510733455517) (lf 3416479) (lf 1450033)))) (node (node (node (lf 79187223900077411688054791) (lf 63225610018867) (lf 6376087583) (lf 85772107743256)) (node (lf 14161191059) (lf 68723570860077) (lf 139104396091597) (lf 1917034)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3227907) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 1540282755446358086) (lf 3424599) (lf 15637815465))) (node (node (lf 5033385995) (lf 7852171315) (lf 194621209395299) (lf 128653330300956)) (node (lf 30238650327059) (lf 1499311) (lf 132506722107568) (lf 30238650327059)) (node (lf 18144022437905) (lf 7583965257) (lf 3473695) (lf 18144022437905)) (node (lf 837765199746654346) (lf 123159531028632) (lf 3457383) (lf 837765199746654346))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 127558852591782) (lf 119858981978166)) (node (lf 118209782145171) (lf 56630687883271) (lf 68727329415253) (lf 118209782145171)) (node (lf 88521223381137) (lf 63227757764691) (lf 3522863) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 53332555817037) (lf 3506545) (lf 8707709976289488486540))) (node (node (lf 44533509398537) (lf 1414163272302936090) (lf 1630361895557480490) (lf 123159932829786)) (node (lf 85232590831888008332066826) (lf 7181393995) (lf 139104664527069) (lf 85232590831888008332066826)) (node (lf 10847144912192706764806) (lf 981902380739747986) (lf 3506497) (lf 10847144912192706764806)) (node (lf 7583703087) (lf 139103322218709) (lf 3441023) (lf 7583703087)))) (node (node (node (lf 13355835527) (lf 63225878470707) (lf 1843297) (lf 123155503644696)) (node (lf 14161240211) (lf 8389107741) (lf 1135039063399170220) (lf 1982578)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 3350935) (lf 8117414155484147122316)) (node (lf 58827026571307) (lf 14430134471) (lf 3391835) (lf 58827026571307))) (node (node (lf 11476787339) (lf 12685058227) (lf 16242262243) (lf 100066161770526)) (node (lf 47830836371463) (lf 499745) (lf 64329148424243) (lf 47830836371463)) (node (lf 6509830175) (lf 62128917192781) (lf 3195173) (lf 6509830175)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3342697) (lf 4094009387))) (node (node (lf 25840603766799) (lf 450601) (lf 62129454243881) (lf 131953610063926)) (node (lf 720660063086346376) (lf 126457260597382) (lf 139104664576213) (lf 720660063086346376)) (node (lf 725166411895472272) (lf 12470404365078758055954) (lf 3424567) (lf 725166411895472272)) (node (lf 1360113478899417126) (lf 68725987057749) (lf 3309941) (lf 1360113478899417126))) (node (node (lf 6493974569610265067656) (lf 12685107355) (lf 129758144512170) (lf 1785946)) (node (lf 120407194837147) (lf 129206375243915) (lf 139104597278908) (lf 120407194837147)) (node (lf 127005875364007) (lf 7852433491) (lf 3227973) (lf 127005875364007)) (node (lf 7583703081) (lf 139103322218653) (lf 83572547584016) (lf 7583703081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a8e19c840f064d 0x14c2352c2ed059d 0x17cc2b945318be6 0x1aa607881268d4f) (w 0x1934338840d027e 0x149c2bc46ab8cfe 0x16d42f285348af3 0x1abe07886688d5b)) (q (w 0xb3a358c43908a5 0x17cc2a846b3875a 0x1ade29885a48d6b 0x14a629485f10a05) (w 0x140c2d285f30be1 0x16da35dc4270d73 0x1af622585b78a46 0x11aa2a8c6a70aa1))) (q (q (w 0xc4435246bf8326 0x1b06293853a8d4b 0x122c2a085e30b91 0x1b160b981de8d87) (w 0x140a363c6b50ba1 0x149c2fe46c98bf6 0x14da29dc53b0a06 0x4a2365c5530baa)) (q (w 0x6940f046cd81e2 0x4fc09e860a8d9f 0x1b4e11680088da3 0x89429e85e70ab5) (w 0x1b2c094455b82c2 0x1b5e24784b08dab 0xf3421683830d49 0x16ac2d446d9879e)))) (q (q (q (w 0x16262ea85888db7 0x15542c5c5ab0b15 0x1486290855e8aab 0x222afc6b70849) (w 0x167235bc101020a 0x1b762d2859d8be6 0x159a2b5c5250ad5 0x1b7e29985678bde)) (q (w 0x1a2a2b5c56b0b41 0x160a370c50f0a12 0x1b8e2a382c70a3e 0xb3a2fbc5f70a05) (w 0x1aca372c3fb07ee 0x148c2a946b3874e 0x1ba62ba81e30dcf 0xf222b0c5250ac1))) (q (q (w 0x1bae1f4842d0d4a 0x94a2cbc5e50b2d 0x17e22b0c5390ac2 0x154e28185530baa) (w 0x149c2ab46ed83c6 0x1bbe1f882ce8aaf 0x14e2378c5ef0bd9 0x17a429f45258a4a)) (q (w 0xb1a29cc1610aca 0x147c2a345658afa 0x1b0c0b0451f82c2 0x1b0e37482c28a8f) (w 0x16942c3c5f30b0d 0x167e2f7859e8dd3 0x12d2379c5890a6d 0x143c34446f5892e))))) (q (q (q (q (w 0xa4c148863c8def 0xb0c35385f08df3 0xa4431a46a78a06 0x107432646fb8cd6) (w 0x99e29c82668dfb 0x4aa29cc4310d09 0x47a37fc1e30d96 0x12da380c4030556)) (q (w 0x11a2381c1910326 0x1c1625a84b305de 0x4aa2fdc5ab0bf5 0xbc425b47078a76) (w 0x148c2e9470985da 0x1a2c1ee86768a47 0x69413b43dd8c66 0x17942ed42998532))) (q (q (w 0x195c0b986788bb7 0x1c362f385108e17 0x1c3e0b080010a7a 0x17620cfc19f034e) (w 0x6940f245d98bde 0x7842a882c28e23 0x144c28880008aa3 0x144e08480088a23)) (q (w 0x194a130c2610c4d 0x15b2389c671034a 0x121427a45278a4e 0x5cc225456d88fa) (w 0x10c02284828e2b 0xfc02084828e2f 0x1c6e247847e8e33 0x1bba38ec48f09f5)))) (q (q (q (w 0x1c7e1e486ef87da 0x15a42e1c5d50b85 0x140412284fa8ad3 0x1c8e10f82748e43) (w 0x1c9623a856904ed 0x14022e0c5ef0b81 0x9ca393c28b090a 0x119425847298a4e)) (q (w 0x1b1e36381e08e57 0x163a396c3910a01 0x7d4308458f8bce 0x19460ec81f70ca2) (w 0xf42397c48709e9 0x121c255473186de 0x16d62f285b48e67 0xe8a2f2c3e7059d))) (q (q (w 0xb3a39ac0210046 0xc6417687378716 0xb7e17482de8e73 0x11a239dc3130799) (w 0x11a625884b5032e 0xb3a39ec38d059d 0x10b239fc3a50752 0xf942f2474182a2)) (q (w 0x11d62e184748bcb 0x15f23a1c6c70955 0x15f616380010e1a 0x1c3610a821d0e1d) (w 0x5821a4c349059d 0xbb421646e38dc6 0x1d1e1c684fa8e8b 0x102620482cd0815)))))) (q (q (q (q (q (w 0x132a205c5ab0bad 0xdac1e685d78722 0x1d2e1f583cc8e93 0xf423a6c2e90745) (w 0xa0c087473b8e76 0x2cc093474f813a 0x1ae421147518836 0xef42cf85f48ea7)) (q (w 0xb9c22b47558a06 0x1b7c13b42e785de 0xf2402283048dbf 0x9c42634757879a) (w 0x121c238427188ee 0x17e62fc85028eb3 0xebc167475b8baa 0xd0c1a4475d8762))) (q (q (w 0xbdc07283c08693 0x1d8607181268ebf 0x16a23b1c49308f9 0xd04253440b8816) (w 0xce425545a988ba 0x1d9e19c84248ecb 0x1da60bd846708a9 0x17ee28185fb0b35)) (q (w 0x140a3b5c53b0d51 0xf643a9476d8bea 0x17b42f785f48edf 0xb1a277c4ef0a06) (w 0x17ac27845838b06 0x166e2d5859a8bdb 0x9e42f7c5270bf9 0x15ec2b142798a06)))) (q (q (q (w 0x17d6098842c8ac7 0x17c42f985a50841 0x90427445f18a06 0x10e42f9c4cb09a6) (w 0x174e3ad85d28ee3 0xb4c1cb475b894e 0x1dd606081268ee7 0x17c22bfc57f058d)) (q (w 0x8c16e45f18672 0x1de6229877788aa 0x1afe22986bf08b1 0x1dee17d83e70791) (w 0xeda3bec0f10781 0xb1a069c3a301a6 0xbec1e442c78b02 0x1dfe21784ca8b03))) (q (q (w 0xf422d0c5ab0b41 0x17bc28145ab821a 0xfb427d45ef84ea 0x11f4023830287db) (w 0xfdc27d478188fe 0x10b23c2c4df0f07 0x1b9427d47878716 0x1e2e16986a28f13)) (q (w 0xa043c6c1c9036d 0x15602a87008503 0x1dba354c4170d51 0x146c0004701881a) (w 0x147628e80008a37 0x228ac5150001 0x146400045178a2e 0x5e29580168003))))) (q (q (q (q (w 0x58228cc53d02c1 0x15040b0452b8a7e 0x14fe2a181608a7b 0x7120b0c54502c1) (w 0x17f428141c58a9e 0x7162ea81c48a07 0x16ba00bc57b002d 0x17a428a45418bce)) (q (w 0x14ae2f4852a8a2b 0x14f228bc5e30a2d 0x178c2bf453d8bc6 0x62e780008a87) (w 0x146a29fc5cf0a7d 0x168c163451b8b46 0x14762b8851c858f 0x1c022a2c41b0ee9))) (q (q (w 0xbdc1e145078a0e 0x15c617b87548a9f 0x2861bb80a10999 0x12aa2bdc31d0969) (w 0x38c13a457f8ba6 0x125c23445a38522 0x173e1c285d68b5f 0x174e266838709a5)) (q (w 0x175619686f30251 0x12c425b81cf0939 0x126e0e9849a893b 0x14722ebc78309fe) (w 0x178e09580bf0172 0x1dfa2f3c29d0a3d 0x56c21645e986aa 0x1bce1fe83450bfb)))) (q (q (q (w 0x133a380c53b024d 0xcf4255475586aa 0x1dd60d086e28edf 0x14022bfc4870afd) (w 0xb6c1d1477f862a 0x1e3e1b587568f07 0x120c3c8c1cb093d 0x11c42e185988f27)) (q (w 0xbdc1698431072e 0x914280459986b6 0x140412284e68f2b 0xc4c23e479789f6) (w 0x100420182ce8f33 0x17323cec5010f37 0xe2c3a3479f8a3e 0x114a3d0c7970e8f))) (q (q (w 0xefa3d1c2d908ca 0xbbc25947a586aa 0x10e423e42ef896a 0x137c1b384ca8f4f) (w 0x1eae16c84568f53 0x1eb611384e10999 0x1ebe24784970ead 0x1ec61868309064d)) (q (w 0xe5c1cd808f06c5 0x1ece18083ce86c7 0xbec23e47b5820a 0xc5c04047b78922) (w 0x1e0e06d87828f73 0xc26187830908e1 0x12c23ddc51f0b7d 0x96422b44f789ee))))))) (q (q (q (q (q (q (w 0x1ef616c84650e9a 0x11523dfc1050e61 0x13a23e0c45905d6 0xc4c3c04245848a) (w 0x49a3e1c4390f4e 0xbc436b47c58abe 0x27c1bc47c785da 0xbec3bd87c9879e)) (q (w 0x10b21f3c2cd07ce 0xa4c35347cb8692 0x1f3e17486b08f9b 0x127616484650939) (w 0x1e5a3e8c2f5079d 0x1e5a3e9c31b059a 0xc141e747d5892e 0x1d5c1bc8007013e))) (q (q (w 0x1f660f787088faf 0xb3a3edc3390d75 0x1e423eec3f307de 0x1e4623e8483063a) (w 0x14f629e854b0355 0x6122a5c6b90849 0x8e22a84530046 0x1ae624883470961)) (q (w 0xe761ae80b90739 0x1de622982e90ef1 0xf323e4c7c90791 0xa4c16147df8202) (w 0x1d8e17d87628fc3 0x13062fb85db0981 0x12543f1c2ab0a01 0x1f9e0e3820e8fcb)))) (q (q (q (w 0x1b5a3f4c42f08fd 0xd6c3b947eb8692 0x134a2fdc5fb0ee7 0x82c25c47ed86ea) (w 0x74e0e984fe8973 0x1fbe18e83150791 0x13f23f8c05100fd 0x28426547f38932)) (q (w 0x1fd60e581b68143 0x80e101852b0ab1 0x130a2acc7dd079d 0x101a3fbc4d9042e) (w 0x7fc28f47f98596 0x30409547fb83fa 0x156e11a855a8ffb 0x177e16385df09b5))) (q (q (w 0xb3a3ffc3130e6d 0x123c3e388018e8e 0xb2416683b29007 0x102e20584268767) (w 0xdea3efc3750fbd 0xb343ea48058706 0x13ec18d849a8fab 0xd6c1cc449b89fe)) (q (w 0x202607d812e900f 0x9da405c35b072d 0x138427e456b8ad6 0x203e2938276901b) (w 0x1afa408c0e7077d 0x3ec00446bf8872 0x205621c84829027 0x204a40bc2f70781))))) (q (q (q (q (w 0x8ec279481381fa 0x7cc28c48198536 0x3bc28d481b83e2 0xfe4167481d81d6) (w 0xd1c37a481f87fa 0x7c40f981608deb 0xe341c184ca9043 0xf22412c4391047)) (q (w 0x11da413c3cf013e 0x1b741de482985ee 0xc5418146dd8846 0x143c364482b88fe) (w 0x1e9c21c8792905b 0x1de417882ce8f27 0x1d62417c439104a 0x73425a45e98bd2))) (q (q (w 0x46c0e880569063 0x105c09440578232 0x1bbc1e6483381ca 0x58c1028704906b) (w 0x20e62ab81e0906f 0x1b1e39981a50d8d 0xf3241dc31106a5 0x2241ec2cf0716)) (q (w 0x904117483f8136 0x13c2420c4d30996 0xb7c1d148438912 0x134a422c37105bf) (w 0x904269484786de 0x1c3a424c36f0996 0x8bc269484b837e 0x20f2424c36f1092)))) (q (q (q (w 0x64c0c2483d8e76 0x1872229c45308b2 0x42c289484d8292 0x20f63a6883c8a27) (w 0x1fd624187f508f9 0x1c3a427c40f0d11 0x13120b7c17502de 0x155c0ef41758bb2)) (q (w 0x7400f845890a3 0x7e0fa87e0803b 0x214e07f83f5079d 0x2156167836b1069) (w 0x85610a829504e5 0xa5623f83150905 0x215e03180710c05 0x182a42cc0710e0d))) (q (q (w 0x3041cc485b867a 0x217619c83288733 0xa4c394c7290a05 0x218628d854c90bf) (w 0x1162431c7c105b9 0x10e422a48658872 0x21a6168845890cf 0xc121c2c38506ed)) (q (w 0x139a435c3d10e76 0x74c27d44e78e5a 0x1cb624c883683a7 0x18f2272c4e709c9) (w 0x12da273c3d907b6 0x161c19448378692 0x12ce24784b28b0f 0x1a02436c37305bd)))))) (q (q (q (q (q (w 0x139e273863107c6 0x1d52437c4310cb5 0x139c1ee475589aa 0xd141a582ce87bb) (w 0x1b9437784068697 0x139e1c8879b0632 0x5a2438c105079d 0x1272439c20b041a)) (q (w 0x1c7224ec2cb0692 0x14023cac48f0f2a 0x20c2273c4fd09ce 0xf6c3a948318932) (w 0x21de022810e90eb 0x205a43cc48f09f9 0xb3a43dc76d0b3e 0x121c3ad487d869a))) (q (q (w 0xaa427f475b8a0a 0x22060d2847290ff 0x8a3e7c2f10f9d 0x6be0b181af08d6) (w 0xb7616e800506ed 0xb3a2aac55503c5 0x6da441c49108ca 0x13a2442c17f0562)) (q (w 0x17e2274c4cd0ba6 0x112235ec4310d7a 0xb243ae488785a6 0x180c0a586449113) (w 0x138443f46d18da2 0x222e249850090ff 0x1202446c3eb0db1 0x4aa447c3110636)))) (q (q (q (w 0x138c167489180e2 0x13fc18d873c89c7 0x1cf6176873909ce 0xfb2449c3a90bc9) (w 0x14243f043ed89be 0x1df620b877c8fc3 0x1cba399c5050e65 0x106c1cc472f8a0a)) (q (w 0x201e20988068733 0x1b323afc4150ebd 0x10543b94417882e 0xe7620d839c8d9b) (w 0x20b23b9c41b0ff9 0x142c3b347fd8822 0x17ee20a85fa8ecf 0x20622f8c50b0be1))) (q (q (w 0x221412d48198a12 0x106e20d85e2905b 0x202a2d4c50b0b51 0x103c42e45e38826) (w 0x1d9e20787669017 0x17c200fc509003d 0x10542b8440f881e 0x17c628487cc8ae3)) (q (w 0x16623e6c50910bd 0x141436345998832 0x217614886a68d8f 0x43e0018005021d) (w 0xf32104c209106d 0x10e43bb485f87a6 0x10c422347778d62 0x11543e0846a910b))))) (q (q (q (q (w 0x11f402381b6912b 0x1eec230489788fe 0x1eee15684fe88c3 0x1fca431c86308b1) (w 0x1cfa3f9c49909ca 0x14fc2b7489987fa 0xc1618883048adf 0x16aa44dc107079d)) (q (w 0x139427e45ab8602 0xe8c1748736913b 0x217e1aa885e913f 0x17ac1df875509e5) (w 0x13ce36485290b42 0x1cc23aac85f0989 0x105a450c043008e 0x38c31848a38a76))) (q (q (w 0x229e0948417114b 0x19e2392c1a50e49 0xbdc33b48a98862 0x229607888a49157) (w 0x22b607380f10c55 0x19922a7c4150a9d 0x199630d86410166 0x1a42428c8510a05)) (q (w 0x20f2457c66102e6 0xbc43ff48b186de 0x1ffe1b783cd0e62 0x17e22eac41d0ba9) (w 0x1c419648b38a0a 0x122c25448b585a6 0x22de03886448917 0x94a45cc1f70585)))) (q (q (q (w 0x1c437f48bb843a 0x45c0298404917b 0x5cc34648bf8236 0x23060f186cf0cba) (w 0x842461c50d0d35 0x8460428081032a 0x231631081390c8d 0xcaa463c38d0769)) (q (w 0x15ac1e048c985a6 0x7540e780848ad7 0xa6e14d85e683ab 0x160a2f3c3390e65) (w 0x179a1f0c3e107be 0x15d616185750a46 0x14422f3c5c308e5 0x203c281473381da))) (q (q (w 0x124417d8480901f 0x2336379875c9197 0x233e26985d306ed 0x1d7e36485a10ebd) (w 0x12ca468c0bd0a21 0xec437248d388ce 0xdfe1bf84dc91ab 0x235e11f824109fd)) (q (w 0x236621683af0695 0x118a46dc1f70be1 0xb8c23148dd866a 0x20ba231c4470896) (w 0xb3a46fc4390f6e 0x238625a8709063a 0x1464399c0e90e65 0x234605b88d091c7)))))))) (q (q (q (q (q (q (q (w 0x131a394c1a50e51 0x10cc1bfc4c306fe 0x146428f85410bc2 0xb9e173872a91cb) (w 0x1ae03580650a35 0x13fa473c19d03bd 0x123c25a48e989be 0x23b61a7842c91d7)) (q (w 0x1f3c16748ef82aa 0x17f61a785fc91e3 0x782470c38b11c1 0x10e443148f38d96) (w 0x71c0e7848090c7 0xa4c0fb8574839f 0xd1c43e45758a1e 0x21f60d28272868f))) (q (q (w 0x9dc13980910ab5 0x23d602880848123 0x2ac0f1816b04b5 0x23e621c87ac91ef) (w 0x123247dc34d0e55 0xc2c246479f8f3e 0x11941a684b691fb 0x24060fb86a691ff)) (q (w 0x1cca3cec8fb0f39 0x79409487070026 0x1b9c364852500e2 0x16fc23148fb8bf2) (w 0x240e03884168b7f 0x228e03885091145 0x1fb2482c06b1041 0x57446c47ed8456)))) (q (q (q (w 0x241e03181e091b3 0x242635083d90cfd 0x3e628b852f01f1 0xa8241cc8390a05) (w 0xec08f42a18ade 0x15be1698714823f 0x1842485c25d0a31 0x18fa486c33b0672)) (q (w 0x984330490f80e2 0x244e05988909223 0x1a5a376c1730dd9 0x154248ac69b091e) (w 0x184a48bc1f500c6 0x1d9248cc2c303ea 0x14442e3476583ee 0x5cc2aa88c89237))) (q (q (w 0x247610985ee8aab 0x20e248fc5250ff9 0x20e648f812904de 0xf0247ac20b11e9) (w 0x1db42a5859f060e 0xcbc043491f87ae 0x24861208168810f 0x462491c0f10ca9)) (q (w 0x1c4c34b492580a6 0x4fc2878838924f 0x31629680c49073 0x23ea296c23504cd) (w 0x149440d812904de 0x4fc28787fd1072 0x177a3fec28d00e2 0x143448045df85ca))))) (q (q (q (q (w 0x21a621788689073 0x180247dc21f0bdd 0x112a480c1450296 0x5cc4434929885e) (w 0x24ae2a0881a910f 0x1402496c7390231 0xcd435d492f87ea 0x87c1ad84c69263)) (q (w 0x143c0a2885c9267 0x24d6105861290bb 0x24de34c83d90cf5 0x74615781d10231) (w 0x3ce07980f50a35 0xefa07ac3570af9 0x48e1ad88070246 0x65c49cc1c702d1))) (q (q (w 0x24f60b988849277 0x24fe33881a50d2d 0x157e1ed855f1065 0xa62419c1851129) (w 0x1a8431d864d01c6 0x69434a42998ce2 0x1b1c30849418cde 0x1b1e303860f0c2a)) (q (w 0x157a4a1c0710c81 0x12143a1455f8672 0x52431247438336 0x4fc0a48618928b) (w 0x25260598626928f 0x157a4a5c2d30d1d 0xf8c31d455f80e2 0x123c44b43e38d42)))) (q (q (q (w 0x253e41185f2929b 0xeda228c4510745 0x36c0044951859a 0xa6434b495381ae) (w 0xf8c3da867e8533 0xf6635083d307b2 0xf8e2d2833b0b0d 0x18ea2c3c1b50905)) (q (w 0x157e34d867f0abe 0x25561d182e9076d 0x199a069c2d101a5 0x1a5a4abc62f01ca) (w 0x13ba4acc6710e52 0x65c22a44ef890e 0x1b540f0445582f6 0x256e03186128dab))) (q (q (w 0x22d2464c4191191 0x107445e48b58832 0x175e1fb85d6917b 0x244a3f9c1670fe5) (w 0x10443e249138832 0x107620e88588823 0x21d2091c4130245 0x105440b440d881a)) (q (w 0x105626f85d68827 0x15fa2ebc50d0ec9 0x72c0b4457f8a0a 0x1f1605987608ecb) (w 0x18f240bc7870769 0x1f22099c64f0266 0x37a352c42d0d4a 0xebc3e540cf819e)))))) (q (q (q (q (q (w 0x25761f4842c90b3 0x19c431d87c50c99 0x1b8a3e2c6750c4e 0x1cfa371c45f08ba) (w 0xf224afc36f0ef6 0xd1439f496186de 0x258e0558890868b 0x19fa29dc53b0f89)) (q (w 0x7dc0ef47c587b6 0x102e20584ac92cb 0x259e052815701bd 0x18aa4b4c157022d) (w 0xf324b5c145027e 0x4fc323496d87ea 0x25c6014808092df 0x1a5c36d83d90ecd))) (q (q (w 0x1a843f085750aee 0x240c326457583ee 0xae433f86710ca6 0x21422bbc6c90a4a) (w 0x249c35184770886 0xf3c17a83010d2e 0x170431d857707ea 0x1b243b6885d0b16)) (q (w 0x19c434d865303ee 0x1a6c32986910aea 0x122a221c2b10ce2 0x5840ef845f0e26) (w 0x194035816f0b96 0x19340788417123e 0x174446d80890572 0x155c36485250a52)))) (q (q (q (w 0x20e4146828f0a06 0x122e32981f70ce2 0xbd41b8878b0ce9 0x19fc1fa8827079a) (w 0x162c31d86a10916 0x7dc364885d11b6 0x110c00486710ca6 0x110e348869b0562)) (q (w 0x12b4147828d0dc5 0x1e9416f448b8586 0x10442d280ab0b3a 0x122a208c3390ece) (w 0x14c42b985370a46 0x12b61fa863a8917 0x194a221c2b70885 0x21d433f4537856e))) (q (q (w 0x110c081810d0c76 0x4361a086ba8207 0x2fc05c83d50af9 0x3f432686ab0ea6) (w 0x19fc43a891f0c76 0x1b24292802d01c2 0x7fc2964341821a 0x21742f7852d83fa)) (q (w 0x193431d87510522 0x14941a0810b020a 0x19c407086750d92 0xae4208864c8683) (w 0x110c081834101c2 0xd0633f82490d36 0x7dc19c848b1205 0x14dc326867f0ce2))))) (q (q (q (q (w 0xf6c1eb863b01fa 0x1a4433f834107aa 0xd0634d84430206 0x18ec14888390d35) (w 0x19c41a081050a6e 0x892081c4430206 0x203c13c835b051a 0x147401980310786)) (q (w 0xf5416385830aba 0x1aac3a98417017e 0x168431d80fb0c9a 0x21d448f810d0a4a) (w 0x22407086750d92 0x92416f867f0ce2 0x2404f80990d36 0x43615884430206))) (q (q (w 0x21742f780dd0a59 0x19c431d82910a76 0x434084810105be 0x2404c809f0562) (w 0x38434d82490206 0xae432640998886 0x26604c813f0207 0xb3a086c80505bd)) (q (w 0x7243f942c78b5e 0xc0a1a0c94d0e36 0x7244a643db8626 0x27c26944118e36) (w 0x211433a4443813a 0x14b62e784048917 0x19d207ac35d01e9 0x14ee348869f0bf6)))) (q (q (q (w 0x19fc29d89630219 0x1b24292864d027e 0x240c338453b8572 0x14ee29d86528aeb) (w 0x8ec10c83570989 0x106c13383070b06 0x2cc45a86bb1262 0x1c42fb85db0b16)) (q (w 0xd5e36485251122 0x25640f2821902dd 0x194c2818557124e 0xf642b644c58ce2) (w 0x13141a083010d42 0x4a435380e903e2 0xac433880710ffa 0x1b2429485250bd6))) (q (q (w 0xae4326813f0132 0x1a443298009005a 0x26629d869f087a 0x1b2429282b10ae9) (w 0x194c15c864d027e 0x24a424143d98cfe 0x249c0ed82d30602 0x22c404886750336)) (q (w 0x1a9c055818b03e2 0x16d429387fd1122 0x1b242fb85030a4a 0x19c425d8653027e) (w 0x92404c83d90562 0x2415c864d0d22 0xd5c2454099856e 0x2ac076818b03e2))))))) (q (q (q (q (q (q (w 0x1ff420e81290d4e 0x1494158867100e2 0x193409f82490d92 0x1a4432980990572) (w 0x22d21abc3d90d3e 0x1a4433a86c90b16 0x131606b88b08917 0xdd41e882f50916)) (q (w 0x1934329835707b2 0x26615b80990572 0x1bf20e9c1d30f75 0x124c3c443578572) (w 0xdcc26943d98592 0xbf41e4448b8456 0x1f4c39f453b8eae 0x9841ab86608adb))) (q (q (w 0x17fa1abc84f0756 0xeac48845758286 0x15f6166878e8aef 0x180220cc4190ce9) (w 0x185a2cec141028e 0x69448b45758aea 0x42e08587b28b5f 0x10622e5c2010edd)) (q (w 0x17942be435786ae 0x17ee24787808833 0x1a022bac59d0ae9 0x1a6a2cec6990826) (w 0x4d430046998a0a 0x15c432446a3827a 0x3c41df46ab8c86 0x4fc34246e386ae)))) (q (q (q (w 0x1c4e09f86428dfb 0x18c23a8c6fd0c91 0x185a3b3c643026a 0x524311476f8272) (w 0x1e3e1ab87528f13 0x13ce1ab891d09e5 0x13ca3d2c293115a 0xd5c2f844f38526)) (q (w 0xb2416584048be3 0x19ec2d786088f67 0x18c1f184248b5f 0x7921f1c3570676) (w 0x154e1ab81730aa6 0x14b2389c7130ced 0x14b63e18439063a 0x1a122bdc3190af5))) (q (q (w 0x11a23ddc35710f6 0x15ea3e9c319063a 0x10123fec313039e 0xae448848278fa6) (w 0xf4c3d283ab108b 0x1dba3d2c67f0a12 0x22643d2476f826a 0x16436786968f4b)) (q (w 0x534066812f0ca6 0x384078864d0576 0x1b8428184f30aae 0x14b420483d306ae) (w 0x23840f787b3076e 0xe2c3d284050632 0x1a5c243869a89e7 0x1db414986f109ea))))) (q (q (q (q (w 0xf4c27983570dc2 0x13ce33f87a50a5a 0x213e34d840f0d11 0xc7418c83d308d2) (w 0x1e941c584050f66 0x103c4a2440589e6 0x1e964a3875289e7 0x1d6243ac3390cf9)) (q (w 0x1014350487b85ee 0x15c44088636880b 0xd5c3b6859f06ae 0x14a61ab85289023) (w 0x245e1ab87530ced 0x15aa3c4c7890d09 0x22ac0d280e70522 0x24761ab86850c66))) (q (q (w 0x1912426c84d122d 0x245e4b58633026a 0x1a14455877d0c89 0x210404d84d28efb) (w 0xc844538648923f 0x1df41e084250826 0x1b242cf85250db6 0xc861ab88ad0eda)) (q (w 0x101a1e0c48f05dd 0x1f0c21c831d0f52 0x1df616487f88c93 0x1b92318c1450c61) (w 0x1bdc19043a98752 0xb1c3e1867f122e 0x1df439c83d30576 0xc861c58407063a)))) (q (q (q (w 0x132c270893502d1 0xb1c2588467089a 0xe8c39c838b11c2 0x1084408833b06aa) (w 0xc7437b86c90db6 0xc84329891d080e 0x1df41db80cd07a6 0xd5c20283a90716)) (q (w 0x247437b8753122e 0x10141d483210ca6 0x1f4a190c35707a6 0x19fa1dbc77d0c92) (w 0xea420383b70642 0x1a22190c4050716 0x1014190864987fe 0x10bc48f889e8efb))) (q (q (w 0xbdc2b8847706aa 0x9a43598789034a 0x1db42e083d30ea6 0xaec32982b906ae) (w 0xf4c35987a50dee 0xd5c1ff86f70806 0x1df619084050efa 0x1df433b86b31099)) (q (w 0xffc20186f71006 0xc8620283d30642 0x1d4c20781450c71 0x230c1e9868906ae) (w 0x1df620283a90642 0x1d4a324c4050c92 0x1acc1ab88c309e6 0x100c19083d30c92)))))) (q (q (q (q (q (w 0x1a9a190c4050efa 0x1424350440386ae 0x13ce1588910880b 0x1dbc30c81410c55) (w 0x170426a85e88c93 0xbdc3b684ef0ae2 0x17a6190867089df 0x13ce2f483ab09e5)) (q (w 0xd5c27744098812 0xff424e82ce89df 0x1e3c34443f987f2 0xf4c20483f90dc2) (w 0x1a9e1fc868887fb 0xad4370c13f0c99 0xff419086710d4e 0x15c433643fd8812))) (q (q (w 0x1dbe2b886848d4f 0x102237ec5710df9 0x1e3c3b7477d9132 0x10ec2f98355080a) (w 0xad437e86aa8edf 0xd54353877d0ede 0xc841e984050be6 0x19fc1fe843b0b9e)) (q (w 0x1a14277868687fb 0x1b843a944ef8d16 0x10141e982b509de 0x10241fe86711132) (w 0x1162190c3570642 0x19da0c0c2db0302 0x19f41e98899081e 0xc861fe84090642)))) (q (q (q (w 0x14b43d9838b104d 0x213a190c3210efa 0xc863be832107a6 0xff634781730cbd) (w 0x1932204c3570bed 0xd5c31d86970ebe 0x17a437b82b507a6 0x245a207c67f09e6)) (q (w 0x50c30144ef856a 0x157c326452d8c56 0xd5c37b8689056a 0xacc2038653076e) (w 0x103c2f483210716 0x13cc2f484ef09e6 0x1e6c1d68910876f 0x1a22190c321076e))) (q (q (w 0xac42f443b78dc2 0x1a8c29643218642 0x49e1ab8126881f 0xe5a095c3570255) (w 0xd5c213439786ae 0x108e1ab8422884f 0x4b2094c3570251 0xd5c1df412d86ae)) (q (w 0xef61ab83bc877f 0x1082212c3570849 0xd5c1cd442186ae 0xf0e1ab83c28737) (w 0xcaa194c3570651 0xd5c193432b86ae 0xcb61ab832c864f 0x1bfa277c3570e0d))))) (q (q (q (q (w 0xd5c3b044f386ae 0x140e1ab85028a5b 0x1b222afc3570ed9 0xd5c2fc45cf86ae) (w 0x9e61ab82788bd3 0x1c021b1c35706c5 0xd5c3d845f786ae 0x1a8e1ab86ba8bf3)) (q (w 0x1d6a353c3570f99 0xd5c35e46ab86ae 0x13061ab84c08d77 0x229a2a5c3570a95) (w 0xd5c2f746bd86ae 0x15ae1ab856a8bdf 0x1ca2364c3571165 0xd5c2bf46e186ae))) (q (q (w 0x1bf61ab88da8aff 0x1bb237fc35710a1 0xd5c2aa46ed86ae 0x1c061ab880e8aab) (w 0x228a383c35710b9 0xd5c41c472986ae 0x1d6e1ab88fa8ea7 0x224236ac3570da9)) (q (w 0xd5c205475f86ae 0x1d861ab87da8817 0x1b723b5c3570ed5 0xd5c04c46dd86ae) (w 0xd5e03885368133 0x57a3b6c59b0735 0xaec329476f856a 0xd0c25787808efb)))) (q (q (q (w 0x1e9615986528f13 0x12aa3d8c8b90a6d 0x16942e88425061e 0xf5c212430f867e) (w 0x38c09443318662 0x1ece479812a867f 0x212a3e6c339084d 0x22c01a80130312)) (q (w 0x4ac09481e303c2 0x1f4e11c86c10aae 0x1182374c6e90849 0x1f4c16147db831e) (w 0x9740b047d38af2 0x5c40ce81a30a36 0x155c0f181e102da 0x1e6c1a389708ff3))) (q (q (w 0x1c4096480f8802 0x209e29285ce9023 0x1bc42af4839825a 0x12c07e81189097) (w 0x213e0b2846a909b 0x1752428c1a504f1 0xa7c45c485d80e2 0x227e2cf83c29123)) (q (w 0x57a451c35b0785 0x246c246415f8576 0x16343608128914f 0x15a62b4887c9167) (w 0x3c432681510c75 0xa9c3b748db81ce 0x20023b7c40509fe 0x68445348018e56))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c3e548a78352 0x1bdc2158429080a 0x12ec21f877891e7 0xab4003805691f7) (w 0xacc46b822f013a 0x1a7c26784ff056e 0x12bc24c834f11f6 0xe0c1c7838d0e7e)) (q (w 0x123c214842b0f96 0x1bdc1a188f3080a 0x10ac41187ca80af 0x15c21d86f70852) (w 0xace20288f3091e 0xacc34f85990ce9 0x1d5c33f80570d22 0x1a5c3e5873f0706))) (q (q (w 0x10144798485091e 0x1bdc21583430852 0x16643bc869080af 0x1a5c33a8485095e) (w 0x1bdc1a184051006 0x10fc3ab867f0f42 0x10a420283a51006 0xace37b869f0686)) (q (w 0xaca257c3490ded 0x19c2159c4af0706 0x10bc13d84710ad2 0xbdc26782131046) (w 0x13fc242867f0516 0xe0c3c286970eae 0xacc3e58803071a 0xd0c21580570ca6)))) (q (q (q (w 0x15e37b84050852 0x149c33888db04e9 0x10bc23885c504f6 0xbdc02b87871046) (w 0x121434b87570cfe 0xe2c27f828b0f0a 0x200c1c684cf0426 0xe0c37b8405059a)) (q (w 0x189c05a86608567 0x12dc106876e816b 0x16640b4869108ce 0x13fc24284990546) (w 0xf0c46d86710f42 0xebc1c685950b3e 0x1a5c17b80570f0e 0x19d4159869f06b6))) (q (q (w 0x200c3ab867f074a 0x10141c582cd0706 0x236c39244298dee 0x121414582b10ce2) (w 0x1e1c1c687a109fe 0x194c34b82f700ae 0x178c168845902fe 0xebc40380b5087e)) (q (w 0x19d421486cd0d22 0x19fc159869f074a 0xe2c1c188030eae 0x2d616686f7080a) (w 0xb3c39f82f10ef1 0xebe1f487d68567 0x167c3d083d30779 0x16641ad8595090a))))) (q (q (q (q (w 0xebc33f82f70d9a 0x101439f86910cea 0x1f521adc6970dee 0x10fc15943af87f6) (w 0x10141d7880306b6 0xd6e37b869f016a 0x2d42028441058d 0x5a21dec2f100ae)) (q (w 0xef434884671062 0x1014280872100ae 0x24421dec0570962 0x1932214c6f70eba) (w 0x10ae4ad807111de 0x116605a87d9059d 0x2cc3d982b1124d 0x189c329873f0cea))) (q (q (w 0x116408186f70eba 0x10b4098842b0852 0x10141de849700ae 0x57a081c6530dee) (w 0x5a427084ff0552 0x40c1048709040e 0x125c3ae82cf05e2 0x101405a83bd0932)) (q (w 0x1bdc02b842d06b6 0x14040e681688207 0x1b5c475879508ce 0x40c3e382c7091e) (w 0x40e20280b500ae 0x19340afc2b50ce1 0x78c0ef8071034a 0x11c432985c50aae)))) (q (q (q (w 0x10bc0f7816b03d2 0xacc3848457090a 0xbc405a80571002 0xfa433f82f705d2) (w 0x1b943e383fb0d2e 0x77e37b84050206 0x77c21d84f70141 0xfa41d487c705e2)) (q (w 0x2d41ad81030dca 0x230c37b840500ae 0x2d61a5842c80af 0x4e4489410382aa) (w 0x77e459832882ab 0x20d417a80e10ba9 0x12643f142078792 0x19ac37686548413))) (q (q (w 0x123c27342b39182 0x11f4188878085d3 0x1ff40e4850086b7 0x10921d4c4990e36) (w 0xe5419643bd87a6 0x157a096c58b025a 0x11d42f4417582ea 0x222440f885887f7)) (q (w 0x9e01380ce880b 0x1494067c0570b9d 0x1ec4964429824e 0x10ae23384b680f7) (w 0x108a22cc0a50231 0x15c3c7447580ae 0x13de0388128895f 0x17b22b4c5c30bd1)))))) (q (q (q (q (q (w 0x141624385050a52 0x20da2cac8d511b1 0x166637283f708ca 0xfea202c1590809) (w 0xbec44d43fb85ee 0x175642584f48b8b 0xc400681a10e1d 0x14942fb812904ee)) (q (w 0x17b62af85670b9e 0xcce19b83330b05 0x173a19bc0570805 0x1bde16986cd8eda) (w 0xf322eac2930ba9 0x157a392c3c910ee 0x15a423b476d80ae 0x1dbe09a863a8ad3))) (q (q (w 0x1de633e80f10cdd 0x1c160b184990e09 0x136a3c3c21f04f1 0xa4c2ea84f10702) (w 0x11fa26dc5290bd6 0x242a23fc5010392 0x238c09444f18e66 0x2f412e825f051e)) (q (w 0x140c27784030d82 0xa3428c440380ae 0x1ece09288d104ea 0x1c343d984f10bed) (w 0x13c602b85030a4e 0x97c3d9c06700da 0x15cc1618403051e 0x1ee2201c0570a52)))) (q (q (q (w 0xb2435947b98622 0x1f8e0a887448fb3 0x5661ff81590859 0x1cde06f82f30e6d) (w 0xcb2400c1ef11a5 0x4e4322481f80e2 0x1a0a322c9470c3e 0x7dc34e45398a72)) (q (w 0x243442d86869097 0x209e413841690b7 0x1f6a42ec85d0ca5 0x18430247db85ca) (w 0xb8417184a690ef 0x27604e8008894f 0x1f5244dc5970811 0xd9441a47d587e2))) (q (q (w 0x15b435242cb8596 0x184a2b6c95d071a 0x114421d406180c2 0x133a228c84706de) (w 0x2502352c4df06d6 0x20d60f281e303ee 0x1052459c96d122d 0x143445c4415859a)) (q (w 0x1d061ff87409173 0x1f32426c14f1099 0x143444847cd8a16 0xc3e285830e9123) (w 0x1402205c50b0815 0x14343d848c1892e 0x1ec60ab880e8a1b 0xb0a407c1450819))))) (q (q (q (q (w 0x14242ea42c380ae 0x142e28587608a13 0xf32287c50f101d 0x210a13fc27f09f2) (w 0x200c3ab4297852e 0x25743e583430706 0x13e603186108687 0x12c22d7c0570b5d)) (q (w 0x12441ad84b51276 0x74408d45d5852a 0x153e078854e83a3 0x1af635e89570251) (w 0x8b61b9822d09a5 0x1d86098811d122d 0x1a6a2eac5d50bf5 0x149427b47cb8a16))) (q (q (w 0x194436a44f78b9e 0x3244b346d590ae 0x210e038864a901f 0x19ca461c0c90145) (w 0xa7e37c862f053e 0x120a1cbc2d3072d 0x120237cc47d0eca 0x50c30547658f1a)) (q (w 0x1efa305c9010c66 0xcd41f0478d8602 0x14f2211c423084e 0x9d41398035037a) (w 0x1e6c46082ce8a7b 0x41e083888c8f7f 0x1db2379c6f30e7d 0x7e42aa46f18de2)))) (q (q (q (w 0x22b431741f980c6 0x396452866701ca 0x4b2452c4990e55 0x694380412d8a4a) (w 0x230609e8608915b 0x18e2469c9230cad 0x227a31cc64b026a 0xbdc3b680cf025a)) (q (w 0x7dc255412d80e2 0x23563e58688913f 0x189c30985950d11 0x236e0a08143028a) (w 0x1c02479c7310641 0x184a47dc0e70522 0x2406344814b8296 0x1462436c00510d9))) (q (q (w 0x97412f881b11ce 0x68c034855291cf 0x22ee05d88ba9217 0x6260c78189088d) (w 0x17fa23fc49508fd 0x180c36881390eba 0x243621c8442892b 0xc82200c40111d1)) (q (w 0xfc624b850107e2 0xdbc39a87bd0309 0x5a427084ff0642 0x229422b870303d2) (w 0xb3c16c84650e12 0x1bfa0f4c73d07e2 0xa4c0d286e10496 0x185c0a2861e87e3))))))) (q (q (q (q (q (q (w 0x5240a0863288af 0x10c4335445788ae 0x21bc32e46178cda 0x1b160d286c48c3f) (w 0xcb2381c7d51005 0x15340d647358b16 0x153602b889a835b 0x17ea39ec3b10bc9)) (q (w 0x120a2fdc48f0f32 0x192a23ec47d0e86 0x17fa241c611027a 0x1d0e09c813d080a) (w 0xf223ccc82511e1 0xdbc1a9883b0632 0xbdc2b5435385da 0x1d4065812e8ad7))) (q (q (w 0x2a4121811c90df 0x1f4a054c0070096 0x190a02fc1f500be 0x4e432642439182) (w 0x17c28146438c4e 0x102e0fb840a80bf 0x226e07e8073025d 0x19c434b89270ad5)) (q (w 0x114c1d088408ad7 0x226e0a7889a8743 0x133c226809b0745 0x178426d444d8996) (w 0x1a9c3fd84bd09b7 0x170c243821508e6 0x141428185270d92 0x1fec26d48a58526)))) (q (q (q (w 0x12f42ef84a889b7 0x85423986a7114a 0x149c36485c30a46 0xa4c28283810a06) (w 0x8562438509061a 0xc3410a82e50ee9 0x148c2bf84a904be 0xa4c28283810d92)) (q (w 0xc9a10ac4870a12 0xe6a172c58b08de 0xd7c28d832b001a 0x131c3ac83bb0126) (w 0x162c2c182e305ca 0x1b242e185cf0b36 0x128434c855f0bb2 0x142414985050702))) (q (q (w 0x164c33881a9090e 0xc2421884608353 0x170c25281a9058a 0x136c3fd85090d92) (w 0x19c42508699090e 0x6a60ff81fd02c2 0x1c8c0d483330d55 0x22943fd84db043e)) (q (w 0x1a642818527042a 0xa4c28283810942 0x19c434b84870a12 0x249c15d864c8353) (w 0x6a612e81a8842b 0x4ac093805d0e65 0x4ae13188e280bb 0xb1615284990a01))))) (q (q (q (q (w 0x1a8c1ea83350b05 0x173c36d83310f1e 0xc36470842c85cb 0x3ac2fb808f0785) (w 0xca2075c5cf0b42 0xf3417a83d30dd2 0xef41e4432987a2 0x77c29882f50b4a)) (q (w 0x77e19480e10252 0xc9a174c3c105d1 0x8ec28243278776 0x23aa14dc7fb0536) (w 0xd6426342e985d2 0x172428885430436 0x128c246879f0b8e 0xcc00881c1031a))) (q (q (w 0x22140f286ff05c6 0x17a42db85030aae 0x15a4185855f0bb2 0x15c294421b8862) (w 0xc2e432869e85c7 0xca61ea83d70ac9 0x2a2193c3270841 0x2a607e884d071e)) (q (w 0x1fe2198c845128d 0x211c34f43338582 0xd0e1f4834286b3 0xd7e44486e510b1) (w 0xf321c7c0b10c4d 0x134c34f43bb87d2 0x12d417784e6877b 0xf461a484b48783)))) (q (q (q (w 0x9ca1eac4190d3d 0x176c47243d78e1a 0x10863e1869e8833 0x19d2186c34f0619) (w 0x38c31d4461910e 0x1bda246c21508df 0xcf40fc44a380ae 0xcf6202838e83f3)) (q (w 0x1932252c86d0d3d 0x15c27b44bd8ede 0x136e09e860c89a7 0x13de30181390bfd) (w 0x13dc0a3813d0c31 0x87c12e853c89ef 0xdbc34f45098316 0x89e113869e86df))) (q (q (w 0x1a7a114c2290d3d 0x133434f44e189c2 0x132e265869e899b 0x1a7a267c4cf0d3d) (w 0x10e434f44d189a2 0x14a6369869e8873 0x1a7a21fc4bb087d 0x12ec1bd44c98992)) (q (w 0x109e02b842686f7 0x1a7a26fc4df0d3d 0xdac34f436786ce 0xde625d837886d7) (w 0x1a7a1bac3750d3d 0x15c255437386e6 0x13d602b84f48957 0x1092254c0570951)))))) (q (q (q (q (q (w 0x12ec118442580ae 0x8ae115869e8463 0x1a7a277c05709dd 0x12ec21e453d8e62) (w 0x150e3a4869e887b 0x1a7a2afc5f30d3d 0x105434f457f8f0a 0x171e3b8869e882b)) (q (w 0x1a7a2e4c4bb0f2d 0x1ac434f45cf8f52 0x140e02b85028bbf 0x17a2204c0570811) (w 0x15c2b845e980ae 0x9e602b82788ae3 0x1a7a2e9c5d30d3d 0x1e9c34f43ed87da))) (q (q (w 0x17de25d87d68be7 0x1a7a2ffc4bb0f91 0x12ec1f340a18142 0x180e25d87a087cf) (w 0x1a7a306c6bf0d3d 0x209434f46199046 0x1aae3ef869e8d33 0x1a7a2a8c0570aa1)) (q (w 0x15c35146b19092 0x1afe3c9869e8d47 0x1a7a369c8550d3d 0x12ec27246e9905e) (w 0x1aee02b86ba89cb 0x1a7a260c0570981 0x1ddc34f44e989d2 0x152e02b854a8def)))) (q (q (q (w 0x2272398c4bb0fe5 0x210434f47338976 0x1dc6450869e8e93 0x1a7a2f7c0570bdd) (w 0x22c434f47758ffe 0x1b8602b86e08eef 0x1a7a3c2c8f90d3d 0x233c34f478f8f5a)) (q (w 0x1e5e40a869e8f27 0x1bb237fc0570dfd 0x15c20e46ed80ae 0x1c0602b8700883b) (w 0x1d6a361c0570d85 0x257c34f475b80ae 0x122e245869e8f3f 0xd023d0c7ed0d3d))) (q (q (w 0x15c3b543418976 0x1e9e25d87d48ed7 0x1b72086c4bb0219 0x15c04c46dd80ae) (w 0x1316262869e8133 0xf8a221c4430d3d 0xc8434f43e380ae 0x154e02b85528643)) (q (w 0x1a7a2bec57d0d3d 0x12ec1d747a992c2 0x1eb602b87d2875f 0x1e1a159c0570565) (w 0x15c2f6478780ae 0x1f0e02b89188bdb 0x15a23e4c8670d3d 0x15c1fd456980ae))))) (q (q (q (q (w 0x103602b840c87f7 0x1b323e9c0571071 0x15c25346cd80ae 0x1f5625d8804894f) (w 0x1a7a2b6c4bb0ad9 0x15c0ba445188a2 0x1a96352869e82eb 0x1a7a14bc057052d)) (q (w 0x21fc34f47d791e6 0x1fb602b88fa8fbf 0x21422e5c0570b95 0x15c41347f380ae) (w 0x108e02b84228fff 0x1a7a3c6c78d0d3d 0x15c485422d845a 0x7a60f4869e900b))) (q (q (w 0x17a200c4010d3d 0x1f3c34f405f80ae 0x205602b88ac8f9f 0x1a7a411c90d0d3d) (w 0x1e6434f444d889a 0x1eee02b87ba8f33 0x1a7a172c05705c9 0x15c23e43a18742)) (q (w 0xd4e1a9869e88fb 0x1a7a412c057113d 0x15c1f84827929e 0x12ee25d870287e3) (w 0x3aa0efc05703bd 0x218c34f40eb80ae 0x86e02b821a8e07 0xc9a417c8df0d3d)))) (q (q (q (w 0x203434f405780ae 0x1a7e39e88d8864f 0x21aa39ec7c50d11 0x10c08f47c586de) (w 0x13fc24b84e2823f 0x10c42f344e38a02 0x22a423945e78bd2 0x20362f485c307f6)) (q (w 0x20e633686bb0cd5 0x86443e823d02e9 0x12a211ec5030a4e 0x19523edc4ab0fb6) (w 0x2106336866b127a 0x19a22eec5dd06fd 0x1fca423c66f0a16 0xb244a847f3843e))) (q (q (w 0x1d5c1c185f69093 0xf241c185fe8bef 0x54e0a989108bff 0x5460a880ff1119) (w 0x1962426c54d100d 0x200c1a84851895e 0xc443ab82cf074a 0xd463d482ed06de)) (q (w 0x116640984590011 0x1ea2409c745118d 0x854139485585f6 0x107c30584ae842b) (w 0xbc417684b0883f 0x21662a586888963 0x12c624c84b10ddd 0x193415d87c30ca5)))))))) (q (q (q (q (q (q (q (w 0xa2c1e780e10a8a 0x1ea433a82090c16 0x20c41a483471076 0x12c428081cd05de) (w 0x1b042bc849907da 0xd3425c43498a06 0x149c2468272869b 0xa9414585030eb6)) (q (w 0xd2410f87310556 0xd2439882a50ce2 0x18ea1a4c3490976 0xaac39844b191b6) (w 0x59c15287328973 0x82c24c83c08e67 0x1cc419085008783 0x120421d483b8932))) (q (q (w 0x10417387310f26 0x474097879b007e 0xad407e804f045e 0x182a01fc49902ce) (w 0xaec0c2803f0782 0xd2441d81630012 0x12c201fc2490262 0xba40dc81d700a2)) (q (w 0x1c24c820b0576 0x1cdc08d404f856a 0x182c05280fb00aa 0x13e0988261009e) (w 0x943f882b50221 0x2404105886f00ea 0xd24027803f0006 0x139a012c13104c2)))) (q (q (q (w 0x13403f80850052 0x52c24c820b00e6 0x9406580c70012 0xedc098868904c2) (w 0x96098826106be 0x9601282ab0961 0xfe31781450cd1 0x13633886c50d21)) (q (w 0xd34190845b08c1 0x97436282a0809f 0x1f0c30981f504be 0x15e42ab85b5009e) (w 0x1a443df85030812 0x13ac39686530d2e 0x44c01283490376 0x126425c85010802))) (q (q (w 0xcbc42c404f8556 0xf4c20087bf0e56 0xaac24c850107fe 0x13e25c8025009e) (w 0x194c34483e30c25 0x73c105820505ea 0xf4c012804f05d2 0x1264155850107fe)) (q (w 0xfdc1e98858809f 0x223c26a82cf09f6 0x176c217843f0986 0x1232028c32f0812) (w 0x9cc17780510e36 0x7340e488310e46 0x9a410f87310516 0x149c02780250932))))) (q (q (q (q (w 0x39c33f40518a06 0x1ccc028867080ab 0x15431d40518932 0x152c39e863a80ab) (w 0xcbc02780250692 0x1fe3448499096a 0x194c134856b0b5d 0xf4c102820b004a)) (q (w 0x13f41c884070ffa 0x1fc0e685010692 0xd2402a804f0932 0xb14338407f809e) (w 0x15ec0f78336818f 0xa9427e8391080e 0x941a484990ce2 0x1fe03f80c7009e))) (q (q (w 0x31e03f85990e09 0x31c0f78025066d 0x14040e683d0804b 0x1fc24c857f004a) (w 0xec4130402580a2 0x9414585010dca 0x107c34440518932 0xc6425a820b07a6)) (q (w 0x14427e8391080e 0xa2c02785010692 0x1982012c499004a 0xbcc040404f8572) (w 0x1fe0b8825280a3 0x1dda063c3bb1165 0x1ac41ac84430136 0x32e3d185f68137)))) (q (q (q (w 0x8e415040e7859e 0x22e420581c3031e 0x16b42bc83390bae 0x3f63e685a70a46) (w 0x131a08ec23f0461 0x2424344414b90d2 0x63e378872e830b 0xf0a0dcc4870bcd)) (q (w 0xf141c241bb8b42 0x7261bd83208387 0x73614985090fc1 0x73e21c87b70f31) (w 0x112c0ebc5b70bd1 0x1c6c49c88ea840b 0x82e21c87690f0a 0x59e0b382271059))) (q (q (w 0x904142882b0df1 0x64c26583bd0e92 0x10e400280030bbe 0xdda118c30b0306) (w 0x1411886990aee 0x1e62118c30b0306 0xc2c0f58239852a 0x7ae118843908a6)) (q (w 0x1afa118c4390471 0x174c441846b0592 0x17cc37c82270f1e 0x64c21c8231008e) (w 0x8e60f5830b0bbe 0xb2415883030fe9 0x177c0c9843908d6 0x8e418581eb02fe)))))) (q (q (q (q (q (w 0x82c0b384e882ff 0x5fc3c4825904aa 0x7ac2ef830b0872 0x20ac3cb41678472) (w 0x59e21c823902ce 0x127c0b1846b0ded 0x64e249879882ff 0xb240f5c39f05b9)) (q (w 0x59c0c9857f0f02 0x564488420b8872 0x9f414082ad056e 0x140423f8721077a) (w 0x11c1ad84210416 0x8c421c81930be6 0x59c0f585c68327 0x1e0416481eb8326))) (q (q (w 0xb343c0420b8872 0x8a105c4390416 0x8e621c8165044e 0x8e437c817b045d) (w 0x7aa0bdc4390f92 0x1c0db41eb8d32 0x248401187930562 0x20dc050819103ce)) (q (w 0x1f0417582d90d7e 0x64c0b384390592 0x8c410581cb08f6 0x4a2003c1eb0d32) (w 0x12d2050c06701de 0xdc441e4167868e 0x64e1b282ce8323 0x19240e5c6f309ed)))) (q (q (q (w 0x7ae36f812683cf 0x1852105c43909d1 0x4ec09b868b0de6 0x1e62099c64f0266) (w 0x4ee21c81378ec6 0x1a2433f81850db9 0x1ee43f384b4830b 0xd6c17a81850262)) (q (w 0xa5430684910be6 0x10420c2c0070872 0x614247850104fa 0xd541b781c90c1a) (w 0xe8c14a801902fa 0x1f3c34c87990616 0x1416d801d0302 0x5e40b440198872))) (q (q (w 0x113c36b81af112e 0x149c1398670803b 0x109c34441798b5a 0x222c42d828b02f2) (w 0x5e614a819b0106 0x5f616483a9035d 0x37c09881ed02f1 0x5a42338199032e)) (q (w 0x743e4817d112e 0xe8c1098229012a 0xdcc116848b077a 0xbfc18980091092) (w 0x124c2f98311062e 0x1e6400382c9052a 0x7600c84390276 0x10e41b986190b8d))))) (q (q (q (q (w 0x8bc427817a812b 0x13a40b2883281bf 0xa5418a81b301be 0x2421c87990592) (w 0xc542c38019012a 0x1e6421c84910012 0x1de206fc019012a 0x194436a885708fa)) (q (w 0x6643b0808310b6 0x5a4157817b08aa 0x10e438c800709d2 0x1af2041c64d0ca6) (w 0x47c03881e50d96 0x5ac12282470ec2 0x5941138895099a 0x37c15c864d0106))) (q (q (w 0xec3eb86530922 0x6c40da85f30636 0x2402180470366 0x66c1668019012a) (w 0x1c21c8799052a 0x2741ac401d803a 0xa5400e87710eee 0x7621c80190f32)) (q (w 0xb8c2b988b90d35 0x140c03887ac8077 0x1b9c45781e2808f 0x57a041c1f70bd2) (w 0x24442ca86a10dfa 0x20c031861311aa 0x18e0fb80470c9a 0x20e03780690a21)))) (q (q (q (w 0x256269803511a1 0x2022031c0630d35 0x17ec3ca409d829e 0x284468832881bf) (w 0x1a8c2578525066a 0x37c2ea411f819e 0x57e17887aa81bf 0x6401082db0615)) (q (w 0xbd415b885c8033 0x5e626986528043 0x5ee214824d0bdd 0x149c161818b0121) (w 0xc8c35140918af2 0x13ba0bec4ef0d9a 0x241437f41818182 0x6162f486e70e22))) (q (q (w 0x194a0cbc41d0a6d 0x4bc15d80590666 0x35400e41998262 0x5e615b8178835f) (w 0x3920d8c79f0875 0x9bc0f040e58242 0x15e42ab81290586 0x6ce06785030a4a)) (q (w 0x6d63688743081d 0x184a0e4c0e30e01 0x18aa0f6c3370402 0xf32113c64f1122) (w 0x4fc345422986de 0x4cc1d58628845b 0x241a099c64f045a 0x384269422d83ea))))))) (q (q (q (q (q (q (w 0x8e60de855a8463 0x906139803504e9 0x4e434388cd0c49 0x192c31c8483027e) (w 0x91e21c8748848b 0x9ca12ac13f0c81 0x87c2818527057e 0x1c419c81de84b3)) (q (w 0x86e10d85e684df 0x9f61698735019d 0x138a140c5a50f99 0x10aa142c2a90f36) (w 0x98c26e42a1841a 0xab64108536854b 0x312157c5110651 0x1aa403680c58a2a))) (q (q (w 0x1c3a164c0a1082e 0x1c32166c19d0346 0x9d4380819d0346 0x1a1216cc5030a4e) (w 0x215c32942dd902a 0xbae3ee885485cf 0xbbe03a83ab1201 0xb62179c7d50745)) (q (w 0x198433882bf04be 0xae415d800b0ca6 0xbbc09780e1056a 0xae4488813101b2) (w 0xbfe21d855e85df 0xc2e3ee83ad0c89 0x1a0a188c7d90fb9 0x954334431392de)))) (q (q (q (w 0xeac17781e684ab 0xf2a0f3c2ef076e 0x22177c3710202 0x245c0f382ef10e2) (w 0x4ca177c9170616 0x245c1b88101018e 0x40617e86b2818f 0x19140f380c70012)) (q (w 0x40432240c785de 0x46c11f81d08203 0x2941b888c30622 0x79c09881010012) (w 0x1adc27589170c8a 0x79c48b82ef018e 0x31c0e583ab018f 0x192434f840e8203))) (q (q (w 0x31e06381010267 0x40606a81090321 0x40e44981030ae9 0x20f4066874b074a) (w 0x144a084c1e70a26 0xeac081419183ce 0x4241b28191111a 0x79c00441038262)) (q (w 0x1562084c0c70202 0x3340978041075a 0x31c08488450262 0x4bc03980088083) (w 0x10422b860b019a 0x40c098810103ce 0x79c0638513018e 0x31e0a2863a8083))))) (q (q (q (q (w 0x384252882305b9 0x40c3ad804e8207 0x44406386330522 0x194c01f804101c2) (w 0x13e22b80cd0576 0x224063c1990a05 0x13c15c86610012 0x115c066803f03ce)) (q (w 0x40e15f875a809f 0x13d42ce410981c2 0xa7c1ee85eb0b42 0x124424b82e3019e) (w 0xc7c24281d50422 0x4460408029059e 0x51640a850f0c6d 0x5120c8c5010516))) (q (q (w 0xc6c2408191053e 0xc8408882ed059e 0x1043188109074e 0x198415d8653007e) (w 0xe402280e10572 0x13c039812f0086 0x4c422b80cd0c16 0xc6c24082dc8213)) (q (w 0xc8408882ed059e 0xaec32980410eb6 0x11407082b90cc2 0x1cc09780430072) (w 0x115c066860b009e 0x42431982910262 0xe622b83a7007e 0xcc201fc0cd04c1)))) (q (q (q (w 0x6540154043819a 0x1162015c081010a 0x14c44d81e70262 0x199c2b8866c808b) (w 0x230c1aa8765018e 0x3ec0528969023a 0xc8418e80090112 0xaec02283d307b6)) (q (w 0xae433081e70662 0x14c02080431136 0x1d3416740418072 0x10435983308087) (w 0x22407d80c68083 0x19840f3889b0012 0xe402086690572 0x240415c8661007e))) (q (q (w 0x181a01cc2b90aee 0x50431d403f828e 0xeac31385f51132 0x6a43504041868a) (w 0x1041d584f6808b 0x183a027c0390083 0xeda040c64d027a 0x198201cc039009e)) (q (w 0x216329804f856e 0xeda044c0c90949 0x4f432640418082 0xad402040c78c26) (w 0x116c35c40398072 0x10bc24084470606 0x944a6848f036e 0x18a020c65302e6)))))) (q (q (q (q (q (w 0x1b1434b41098072 0x42402082d9057a 0x97c22080e10016 0x10242da85030aae) (w 0x4bc07f82b50572 0x2403a814f01b2 0x1a82020c2bb0ca6 0x97c02082d90526)) (q (w 0x36409780e10016 0x194c0048075029e 0x10615c86610576 0x1a5447a82a102d1) (w 0x1a8c28587df065e 0xf0c17b8685126e 0x16840708039077e 0x4bc07f8321019e))) (q (q (w 0xe8c1aa8075029e 0x1a02084c0d905b6 0x21d4145829303d2 0x19dc33d86a3102a) (w 0xbcc1d183670212 0xaec329803905b6 0x36409780ff01c2 0x1c9a084c075029e)) (q (w 0xfec40a86930642 0x1a3428387f3034a 0xe408486830cf2 0x4bc07080ff0ca6) (w 0xaec06c8075029e 0x140424780628213 0x5a40c382d90516 0xe419087df0fca)))) (q (q (q (w 0x20ac3fa400b8016 0x2c3c3843d0336 0x1a0c33c85070d26 0x72005c6530072) (w 0x42400582db05e6 0x38407f80410572 0x36403a814f025e 0x198415a82bb0012)) (q (w 0xbdc0dd400b8572 0x641aa866d019e 0x36416d82f30746 0x1c2416340418cce) (w 0x1f7c3378873068e 0xe0c283867301fa 0x3f608980390746 0xe7c3a4842f0409))) (q (q (w 0x199c19080fd05a2 0x3fc020866b02e6 0x53c06c812f01c2 0x194c15c865500ea) (w 0x1fd43dc830281fb 0x10f4168801b1072 0x19ac0b980fd05e6 0x2c32a86690082)) (q (w 0x36409780e101fe 0xae40a7800900ea 0x2e15d8653056a 0x6e18183db1249) (w 0xb3c029831d0231 0xd1c0b384b705e2 0x1040fb869a8083 0x6c3fa82b303de))))) (q (q (q (q (w 0xda404b85030aae 0xae425282df087a 0x53c08080050ca6 0x35404e805901f6) (w 0x22fc0af879a8037 0x78c145816b0236 0x140c2ab81f70ea6 0xaec32980390d36)) (q (w 0x16407d814f0202 0x25c1b480d5013a 0x1f4407891080eb 0xda404b80750082) (w 0x27407d814f0572 0xaec005801b01aa 0x8fc08b4075856a 0x10c020805310e6))) (q (q (w 0x29405389548083 0x1e422684b680a7 0xe3408d8119023a 0x28c03d80410716) (w 0xad415c814f00a6 0x235406a80fb013a 0xad401c801b00ea 0xaa005c00b0576)) (q (w 0x1ce4054401b80a2 0xc0a7801b029e 0x226c066804b00e6 0x1eb4281400b8016) (w 0x92c139401b83ee 0x20c28c88e7033a 0x97c12e82bf0ff2 0xbe2015c5570582)))) (q (q (q (w 0x1daa020c5170b0a 0x4435d404b823e 0x201c33f4051801e 0x1ce21c80de80a7) (w 0x15ba03ac4a31189 0x5f4341407983ae 0x163c2b2407b8946 0x17e41ef833506c6)) (q (w 0x12bc35185970b12 0x9f203ec4090bd2 0x3d40338129006e 0x16242fc8335072e) (w 0x1a8c05f86c10b2e 0x140c20485e9095e 0x19da04bc2d30946 0xaf4284409d8d5e))) (q (q (w 0x14e2cb80528147 0x732053c0c102f9 0x1db42b382e30ae6 0xe5c16980568153) (w 0x19fc34d86910672 0x1094014808680af 0xa60ab83d30fba 0x1a8a043c0c10cc1)) (q (w 0x14742d940cd8676 0x30420e40d5886e 0x3d6481853681b3 0x1e742728165041d) (w 0x123c39882e910f2 0xb0c400816881f7 0x3ec14582a90556 0x3f6078867081f7)))))))))) (q (q (q (q (q (w 0x3fe214811f0cc1 0x19fc15b80fd0d12 0x19c207ec121076e 0x1c40678525082e) (w 0x4841db80fd0ca6 0x4841db40fd8cfe 0x42615b86548203 0x19840308595071d)) (q (w 0x1ffc2698653056e 0x19c407880fd0ed6 0x1a8414987228223 0x194c15b81138cc2) (w 0x4443b684d30ace 0x48a088c67101e2 0x10b42cf859b07a6 0x6d41a7876d019e))) (q (q (w 0x44409880390cea 0x2442088c0fd0242 0x46643b81178b2a 0x4761c783ab0ce9) (w 0x42c8808706c1 0x153c20980eb06fa 0x194c15b869705ee 0x1dac3ff890300da)) (q (w 0x1494050867101e2 0x1c3b680cf0b3e 0xfe2000c0fd0222 0x12f41a7842d07fe) (w 0x1c0008131036a 0x607e81210222 0x1d9c09c84050c39 0x433f40fd8242)))) (q (q (q (w 0x30400e86748003 0x3f438941118156 0x1ac2ae40fd8242 0x48e078817880d7) (w 0x4be00088470cfe 0xc40ff88d10a31 0x1ffc3b5828f051a 0x87c2f782790806)) (q (w 0x51607886610d36 0x4025c04b0cbd 0x409788470a16 0x14da097c67f0d12) (w 0x5e40cb81250036 0x48c000866f028f 0x48c0a286708247 0x1bcc40941458002))) (q (q (w 0x172c304815b0b2a 0xffc28084ff090a 0xa2c14980e50d02 0x19f4333850d02f2) (w 0xb8c2e885030af2 0x5160a2867e81cb 0x9120a7c05f0a6d 0x23dc40841578242)) (q (w 0x84c15b8653116e 0x48415f82c10bde 0x140c3608557027e 0x57c081866082bf) (w 0x4fc0908255013a 0x23343214103828a 0x40c30981210ede 0x1872081c145027a))))) (q (q (q (q (w 0x12a0a2c243119a 0x19f4337868702f2 0x472025c0010ef2 0x5e43b5865f0182) (w 0x19bc3bc867d0096 0x48c072404b8002 0x198a072c12f0002 0xd8443d80c10232)) (q (w 0x14742d98593086a 0x153c20980eb06fa 0x1dac036869705ee 0x28433880f10ffe) (w 0x33c2d085030d82 0x39433f876d0b82 0x1104025812f000e 0x233430d404b8206))) (q (q (w 0x48425e82550c0e 0x2860258139027a 0x1e5c14a80030605 0x7840b5819b0e06) (w 0x1c4281855703c6 0xadc343865303ee 0x4fc01c80070872 0x1d4409685368007)) (q (w 0x3c401c86750242 0x190c466861281cb 0x20446686228233 0x4b409c8121097a) (w 0xc07282b70ca6 0x19d400080a101e2 0xe02581030072 0x12f400181450e25)))) (q (q (w 0xe02581390242 0x20608180070d11 0x2d2050c121018d 0x284022841507fe) (w 0x12f4098810102ae 0x20433081030242 0x4025813f0006 0xe0a786008003)) (w 0x48419f82b705cd 0x25c5030d82 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127008224264223),(1,6752210971686550626332),(3,1058472921126355058),(5,1008924524702572689),(11,130868802688602808906743815),(12,1058472920454586482),(13,508932598563856398),(14,1058472920454709362),(15,11806479189566281744401),(16,7490202291142941466650),(17,8560329705972183711912),(18,139104395567159),(19,6752269527285920596103),(20,58490514769329641162957576696148795424),(21,130877804794304515499368466),(28,1761313),(29,131945422250016),(31,837748699420696601),(32,32039854976035745423245318),(33,968390482211733654),(34,1135035761440989239),(35,26391433445407),(37,6752156881761777999901),(38,91282385720906767338438703),(39,1433654),(40,517972787932028935),(41,1896135297608638486),(42,119857236893723),(43,871613163137990795930437951575),(46,117578587760862821385158673),(47,25840670990353),(48,9663930383),(49,1080990366620311584),(53,1382630926206517263),(57,9335137998015349604466),(58,8486213926216240734230),(60,463924643527843887),(61,8486511128053828280342),(62,37783138157504615204569120),(63,11437229051170372370439),(65,213858165866511),(66,442414),(67,100061396852759),(68,1035946122064060530),(72,1072090530620873365907048841248),(74,117570065311063619425001495),(75,4243215061046968713247),(76,1035928529945018465),(77,8338914727845095194738),(78,8265123232001669980187),(81,94904920068299343196987438),(83,436896996301996063),(84,37783175091508114692096032),(90,1013430876665806993),(98,25993897478173524536410118),(99,10604380193),(101,4888640140242243132118420143284339),(102,6509821969),(103,428),(105,67707778953249512037474375),(106,4206335084793312657414),(108,391843407305375775),(111,1139543212648317146),(115,4888640140242243132118420680179827),(117,409868250168680467),(121,1824007880823758854),(122,10552361818925411074079),(124,27202970889757340920266758),(125,6490997543674864580005452604923936),(126,1085487363003785247),(127,6715051742024058527770),(128,15032655903),(131,1013430325232271517),(132,102266325909558),(133,1058466873409265803),(134,69521278376613707965841523),(135,837756402579759239),(136,8671010108833265868823),(137,11585690285458971910170),(139,139103321899153),(140,1013396788113317904),(143,3579078208104461230103),(147,1288047087694594070),(148,1288047087694594062),(149,17833279332955296104652806),(153,1013430323286081569),(155,9335110974218226589810),(157,1139539913844940914),(163,100612897505311),(165,111834161457776018038775858),(168,123709756268701),(169,123707273257119),(170,1288077325338140697),(172,1139534414742790297),(176,222104838832168),(179,1085497266796888209),(183,31131758528153741401669642),(186,63779392602162),(188,100607461679130),(189,2213875031461878554650),(190,436896994758483990),(191,5111761502976603751697256352907378),(192,391843406298734606),(194,264937001981583770549313855506),(196,196819494387753),(199,563012083009683516),(201,986406530055766216),(204,1072104134504741746658267897874),(207,32340684347767820887670790),(214,14905446625006609326090),(215,8671010164365583343730),(216,8486524714731563573362),(217,2176931999320511864846),(218,1085454381278830623),(220,4612203994514123972650),(225,995413179554685074),(226,128452353101016640017219596),(228,270248416054075421),(231,1085496718316494962),(233,9335151500564874297500),(239,66196436693305051794628622),(244,76473450461718548955234418),(245,18136064199188913963876374),(246,79172420993056),(252,4169428079252425007121),(257,33851841631294956146851856),(259,5131994389537595341749926045671438),(260,1139543211641249949),(261,9298217486067720142962),(266,94909310753677406284169246),(269,307043890308155370335036063782),(275,792357793299152848533095448606),(276,990912328974418034),(277,100617327632498),(278,166029410254865),(280,85215305531423),(284,34456378337087414027485202),(286,4243233067197262110767),(288,1414163272303001611),(290,131951999451169),(291,71032915243979706371031154),(300,517946396431958049),(304,1245239),(307,243222970133446680),(311,66196436765371992688033823),(312,7505387856700126030729720984199195),(318,56630687907854),(319,9335156003616356540603),(320,226506979418144),(322,1139543210299138205),(331,14020088509751536082989),(332,94909975052706117819007023),(333,15089999664377422553128),(335,138550948626493),(336,1085494517749325969),(338,1675407238955171865),(342,222113630158897),(343,29319882629919617180581894),(354,1139543211641364653),(356,5800994477725609761186144636305426),(357,1139531116678127770),(358,17833574512392270791196678),(367,1035946125889290374),(369,413),(370,224306882371616),(372,1139543212648005808),(373,71032472544650382047158386),(383,9298212981920484704370),(386,128656887865482),(388,1630361895557636173),(390,1085491217066885265),(391,15200626076826045120544),(393,1035951070201561121),(400,121510666362994),(403,1139540460714762354),(405,183623811121166),(406,183623408467982),(411,4026925088),(414,8892344039759516262423),(415,10551803340134145040398),(416,76473450479738993033724019),(417,1139543211977171104),(419,132505379938449),(421,123709286916241),(424,9335043413626007986290),(425,8265127751551800180850),(427,12281176079),(428,1017933926738837618),(437,120410819158130),(439,120410953375858),(442,120410684416114),(444,963886882650996851),(447,112443752373284640605503538),(459,188023401275474),(460,1540278906819895327),(461,188022327394326),(462,12618090908207934595091),(464,38386042735230309766337391595998986354),(471,1139543211977056371),(473,15034138829),(475,15033679905),(477,1139534415481421978),(490,8634089656823047585906),(491,6368825186185023938097789209231366),(492,1139544861915750605),(496,1837537373954220104),(499,8670983144970533838963),(502,1139540462795399282),(504,4612167936026800947247),(510,8855473083357954695207),(513,265742617806110751),(514,132506251927705),(516,420),(518,53332421115933),(520,76473450479738993235148974),(522,9335133493865563725938),(524,8539201487027624505849935621881896),(525,123623216985036756824997898),(526,25840670990358),(529,1837662170403053600),(532,17594266632214),(540,129208120270962),(542,15436898419),(543,15705333875),(552,70730241089731879131857010),(561,108816532138533191453835302),(564,1085497268005109960),(567,85765866643483),(570,193520556802080),(574,581900130225930512271197724686),(586,918821195066122256),(589,9335151511563212128465),(590,9298244509318174744777),(593,6912925718),(595,1657386792527667271),(596,1657386792527921200),(597,1657386792527724592),(598,139103053766684),(599,6510313504),(600,16979820577),(601,1139543212648366256),(605,1139543212648259699),(606,10604478497),(608,63779392733266),(610,8080642278820318175346),(612,134705409843314),(614,134155586650226),(615,134154512908402),(616,1099002567986659442),(617,25840670990362),(621,1035907085977788447),(623,139104664330354),(624,139104664068210),(631,17594266599438),(632,1196798353319429846262175928238086),(633,14508844000472858901004302),(636,1080943082922696719),(641,432),(642,563013732679901244),(643,68725987041312),(645,7584096288),(648,213856219643910),(650,216055242899462),(651,218254266155014),(652,213308745809960),(653,222652312666118),(654,224851335921670),(655,224853617901608),(656,3449143),(657,3481969),(658,3514655),(659,3547451),(660,842271545871089778),(661,216057524879400),(662,10551803340134145040406),(664,3383583),(667,1499182),(668,8634112177563386011744),(669,1053963273782313099),(670,986406529451376754),(671,220455571390504),(672,3187043),(673,1017933926604423282),(674,10551929453568162258970),(675,37480722275684918531293224),(678,343),(680,2213825487468602064910),(681,463901001343385614),(682,31133049948863736691679246),(683,3547439),(687,1135031365140103282),(688,1292563332980850710),(689,3547447),(691,3416379),(692,58830449360938),(694,76473598008652290116026483),(695,13208332681419566800943),(700,3547457),(702,1053963273782337650),(703,1139540463198052466),(704,1058466873409683661),(705,224306009833544),(708,3481935),(709,3514703),(714,139103321661585),(715,3449175),(717,3514711),(720,3514715),(721,1414162721943052317),(724,13577312604388663763017),(725,1058466323049701515),(730,3449191),(731,3481959),(735,123323641973908741550309414),(736,3416427),(737,3481963),(738,8670960626971792859293),(739,9298217486069867888754),(740,1139540462862499955),(743,1139534964968824946),(748,3416435),(749,3449203),(750,120906233110587044828446770),(753,1540294300586926150),(754,123709890977992),(756,424),(758,2170366398229017461856369264246802),(759,32989308665882),(760,68723436552224),(763,8634067138824977875059),(766,1085491220019650705),(767,990912328907702387),(769,139104060407923),(779,8634112156672665083962),(783,8634112154473641828406),(801,10604445729),(818,7896044219949998620695),(847,123709756219537),(849,6510215200),(850,1139531116543623282),(851,68723436568618),(853,990912325082046578),(854,2941215),(857,14430077081),(858,3383599),(864,3547423),(865,2213825487468333629454),(866,91277847448039477437923375),(867,41875550224941885146564326238527291406),(868,28455182449),(871,11142315338119512449038),(873,9335038901779036323954),(876,1013430877135569050),(877,3514721),(880,481918149437308975),(881,12765561280206010277919),(883,3481903),(884,1058472920388042866),(885,9335065931623943520416),(886,463901001410535438),(887,139103053766856),(889,123709487816849),(890,1139543210634641553),(893,1035930179346415677),(894,563012079788089376),(895,26391433527334),(896,32989308600346),(899,53330273763357),(901,8486484158686758821927),(903,1918659564040838266886),(904,11142315338119445266446),(906,13208332681418425950255),(907,129207784136843),(909,1139543212648317098),(910,1139544862318485724),(911,1139531116342493384),(914,66499000698567076326113426),(916,4612095878432226017311),(919,14020088508102268911676),(925,120410617782426),(927,15101255884),(928,1139534414742806685),(930,123709823721632),(931,16980476117),(934,118211594494102),(935,6973675491067398676618),(937,62126433886240),(938,111833718681875605451677746),(939,1053963273782313164),(940,13356005721448725102666),(941,517946946456313882),(942,15101165721),(943,1288055334098952214),(945,1139539913509396685),(948,1085494518957400233),(950,416),(953,10551929453568162258958),(954,1049459124130234482),(955,986406526230118514),(957,1058469622188753101),(958,1302574),(959,1139531665762771132),(961,1040449725516931207),(965,12322934004627232448586),(966,8670956121169920614514),(967,1139534962821079154),(968,9298240006267967611082),(972,129208120082546),(973,139103053611165),(976,1017933924591100018),(977,1085494518957662409),(978,1531950),(979,1139543211574403187),(980,990912328974811250),(982,15975096566455256473614),(983,9335137999114123043026),(984,626470505813202230350223360140),(985,17833685179344264362188815),(986,1058466873409249419),(987,1085496717980950733),(989,8634085085595334041626),(990,8892371093253520957623),(992,127008761258150),(993,1441231049622675488),(994,8634062633022300176498),(995,139104396075209),(996,1058473471284396146),(997,16106922016),(1000,120960977158219),(1001,17044175241230),(1002,119860928594035),(1005,111225344855151380770717740),(1006,121510733349021),(1007,1139531664151781490),(1008,1441220604195110944),(1009,1013430875927601309),(1012,129758144053347),(1013,9335137998015416770772),(1014,50031738830877),(1015,130306826453197),(1017,4243233054552609906714),(1018,8670987639222433071242),(1019,13651153627726985224245),(1021,224857711607857),(1023,409860003831472142),(1025,139104396075212),(1026,463903200903553035),(1029,1504264404458881038),(1030,8486484121854327742506),(1032,1288055334031802390),(1034,481918149437284378),(1035,8301998717852187885720),(1036,208915598639157),(1037,213308745850927),(1038,1824007878944710662),(1039,1504242962169978911),(1040,222104838873135),(1041,1058472916428152946),(1042,1657386792527724591),(1043,138553633423474),(1044,1630361895557619754),(1047,8892389116448727548018),(1050,91282754872004453815599118),(1052,70730646787462470421659686),(1055,98416425255046),(1056,7261682063565781206096727329161263),(1057,1080950779504091151),(1061,1135039055814598703),(1062,63228026216470),(1064,1008906378263576608),(1065,1139531115805270173),(1067,86871082655759),(1071,120406858768467),(1072,164378196393990),(1083,819734300642762767),(1084,1139544862318485692),(1086,11585037196439035723823),(1088,13355929156955920621615),(1094,1013430323420307610),(1097,123709890978007),(1098,1080990919329906854),(1099,8707921672960638042284),(1105,12765664862997775466522),(1107,2515296122368783587787465577086982),(1109,1008926170479853643),(1111,126456051392551),(1114,12322888959833321889823),(1115,1008893184392421391),(1116,1441214007192444960),(1117,11437373171306787553299),(1118,1771099121151472033814),(1123,134704537338008),(1124,1504258906229702670),(1125,1085496717511073962),(1126,123705595469969),(1128,1751930493697449994),(1129,8043618185727237677083),(1130,16107962400),(1131,139102986346675),(1132,123709823328401),(1133,16978812957),(1134,13282160193960013340712),(1138,7504798597241389314228625806295080),(1139,14316033520725362335782),(1142,1085491220019675281),(1143,1085491220019667089),(1150,13429788193594314154028),(1151,1085494517279621265),(1152,15033565217),(1159,819741997224288271),(1160,1491096),(1162,139104126632042),(1171,128655344123947),(1173,195166803992623),(1175,1139540462795194525),(1177,111829881506892948957519927),(1183,128655343083563),(1184,8855491099955487432747),(1185,837756396002205711),(1188,83568722436119),(1189,1080990361923018823),(1190,76473450479738993033724076),(1193,118209782145162),(1198,1139534415481405600),(1202,1360149213027319846),(1206,1139531116342124698),(1207,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x206131851f0845 0x98c0bb88210d85 0x145428d854904ca 0x99a050c293015e) (w 0x40e10c80e58102 0x136410c87551031 0x7cc0f880a104ce 0x107403881b30d42)) (q (w 0x18ec15b865301f6 0x38407180ed01d2 0x15e4124844102f2 0x176417185eb0a06) (w 0x47600086710eda 0x6aa091c8d100b9 0x17c309412d90c2 0x1a8423680a8825f))) (q (q (w 0x25447341458cc2 0x140c353824f0aae 0x1a8410f8145083a 0x47433884bb0cc2) (w 0xd5c094411d8002 0x53e08e87ca828b 0x140c0fb85270145 0x55e330869b0806)) (q (w 0x1a220a3c1470d0d 0x1634405414f829e 0x7dc23e87ad05ea 0x5de070817882bf) (w 0x61e0a781cf0001 0x57a0c8c08702f9 0x194c038869b0672 0x61c0a78439056e)))) (q (q (q (w 0x7f40ff87b282bf 0x1a6c0cac40309de 0x64433a41978cc2 0x10e4000815f0136) (w 0x1c400d415f829e 0x196408881948323 0x57c0c38687028e 0x1dd2088c14f0ce2)) (q (w 0x95c41f87c90e2e 0x10e400e801906b2 0x53e24785c8828f 0xf3a0afc2fb0e7d) (w 0x224c000417782ee 0x57c000811102ee 0x25220afc0010222 0x19d4097841d0d3e))) (q (q (w 0x181c0ae86d882ef 0x107402f80e10cca 0x194a0aec12109a6 0x4440af82b702ee) (w 0x101448841118002 0x4740ab867082bf 0x171a08ec46d0222 0x10e41f287910386)) (q (w 0x5fc0b1889682af 0xbec0c187c1112a 0x1e840a387f50012 0x91a0a3c2b70872) (w 0x10e42a1836b1046 0x10e404d882e82c7 0x5dc0cb867082ef 0x10e404d8675010e))))) (q (q (q (q (w 0x21e000811d0222 0x4dc0a341118202 0x23b40da411d8872 0x125209bc1310242) (w 0xe41f38121027a 0x51e0888001010e 0x5de04381210c85 0x51c0bb83eb11b1)) (q (w 0x404381210266 0x31c04341478222 0x4740b180b50242 0xfac09b87b50262) (w 0x48404381110266 0xe62043c1470002 0x194a05ac3550a9a 0x140c29382b70532))) (q (q (w 0xf4c25786888223 0x19840538688823b 0xedc08e40a78cea 0xb4387411d8242) (w 0x60c00481f303e2 0x2e405f825b066e 0x8cc46b828b0156 0x19d40e984ff083a)) (q (w 0x41b2836d070e 0xadc3ab865301ce 0x21c21f80010f4e 0x47404381210222) (w 0x32c1428168805b 0x32e21f87a70412 0x1c4405080130189 0xadc3298071083a)))) (q (q (q (w 0x1a840bc80ed01d2 0x155c12484410d2e 0xb406583930a06 0x408e843f0ed2) (w 0x106c2114013810e 0x5e40be80ed024a 0xb8c2d286890d42 0x19d4050c0cf0a4a)) (q (w 0x10fc3b480cb0026 0x21c08e802d0ce2 0x87c2d140138002 0xb633886610c76) (w 0x1e8c3d381930ead 0x33410140c5887e 0x1a9c0c5825d0342 0x87c20182930dc2))) (q (q (w 0x19c433086890d42 0x4c04386970942 0x47400080c50027 0x1e9c2fb40c5810e) (w 0x21c00080c50026 0x1ad40f04013823a 0x249c03881f70502 0xadc32986890d36)) (q (w 0x40400988d4818b 0x15f406982068027 0x1ef432986ef00e2 0x77a066c36f056e) (w 0x18630980610676 0x15440f880910a05 0xadc329892700e2 0x19d406686a10526)))))) (q (q (q (q (q (w 0x1f42066c2490ce2 0x249c31d847707ea 0xadc07080e30b82 0x10bc05081790eda) (w 0xedc06686970ce2 0x404380130242 0x18ec1fa820881a7 0x5e43c780e302d2)) (q (w 0x33406987690142 0x4841db80010026 0xedc06280870ce2 0x5ea050c0870242) (w 0x12d2062c0e30522 0xdbc1fa87af06a2 0x1f1401e8028819b 0x984070853d0452))) (q (q (w 0x334350829302f6 0xb8c2d2836f00c2 0x31431d840303de 0xedc0098001014e) (w 0x198434486710242 0xedc46a80870142 0x14ec00440138242 0xdbc1fa80298d56)) (q (w 0x1bd407086d2807b 0x10bc266406191fe 0x126427081688143 0x1072053c50109fe) (w 0xab4329851b015e 0x1a8413185f1056e 0xfac20280cb0c4e 0x38c07680e90c76)))) (q (q (q (w 0x10fc3b4867102f2 0x32e00080870026 0x6a066c1910d35 0x6e090866f1286) (w 0x32c15b80cd0ca5 0x34e228825a8197 0x1404392874f01ae 0x1e0c29d87ef007a)) (q (w 0xfa41b782290eae 0x254c11580d2807b 0x224c29d80290e4a 0x189a014c36f0f06) (w 0x149409781550b2a 0x48401e8675019e 0x4c15b8653010e 0xa01ec0010196))) (q (q (w 0xed4202869f0096 0x194c1ea85e502ba 0x48401482b7093a 0x250414980908007) (w 0x6cc0fb884b03e2 0xadc329801b00e2 0x21c01e85030006 0x406582490026)) (q (w 0x15b424d895c8007 0x179200dc3e90686 0xc12014c137093a 0x10b444685ff020a) (w 0xe409a863b07d6 0x4c04380010262 0x9c0b4403d8006 0x2428082ab022a))))) (q (q (q (q (w 0xb3c1da81050636 0x25743a287df111a 0xfac35580390262 0x215c3634027897a) (w 0x10b40fb832f0696 0xadc3298131048a 0x15f40138137027a 0xc01e84bd07d6)) (q (w 0x21c09080010026 0x1a7c06288768007 0x19c4488863b067e 0x4c00080cf0a4a) (w 0xc009815f0006 0xf6062863a804f 0x16540f682bd0805 0x19c433089110d36))) (q (q (w 0x12e01380030026 0x14b411a808d0bd9 0x18ec0c580e30b46 0x33c292829f066e) (w 0x1982048c5030a4e 0x12c065c69b008a 0x9e0018087004e 0x32a022c0450d35)) (q (w 0xa400181310036 0x4c01381310036 0x1baa00dc001010e 0x4dc0228415016a) (w 0x6c09084bd07d6 0x4c401c86750cc2 0xc0008013004e 0x1eec33b4001810e)))) (q (q (q (w 0x19dc45588a28007 0x149407a867a8027 0x1d7c29b401b819e 0x26404f810c804f) (w 0x1214406402985be 0x194c3a681a508d2 0xa400282b70faa 0x229a002c6a3065e)) (q (w 0x20a4075847100da 0x22ac00183090ffe 0x1429c8677013a 0x13ac00d80270156) (w 0x37c06785250942 0xb841574003887a 0x166c3ff85e300ca 0x1635184af019e))) (q (q (w 0x194c00280970cf1 0x1ec05c80bf056e 0x4a002c0010cea 0x168400d8005013a) (w 0x10f406f8675019e 0x1db42e080030002 0x234c07f40038002 0x19c400186570cb2)) (q (w 0x10f415b83408007 0xa440e440058002 0x25b407087008027 0x1c7428083870516) (w 0x4c31683f5029e 0x1c6c0cd8109000a 0x421e848f0682 0x11bc26940058006))))))) (q (q (q (q (q (q (w 0x206a00dc6710a6e 0x542888697047a 0x6cc1e782f5103e 0x1c407080ed01d2) (w 0x33c2c5841d09a6 0xadc329875706aa 0x14338801b07ea 0xe33080030f4e)) (q (w 0x421e84bb01bd 0x19fc07880fe800b 0x6e33886890492 0x9e34b84310d21) (w 0x176c3ab8355098e 0xfd401e40298812 0x1e9c338821f0052 0x400180050036))) (q (q (w 0x38c25683ce8007 0xc46a400581c2 0x19fc28386a08007 0xa6001801b8d12) (w 0x86440c885f02e9 0x384040826709b2 0xadc32984d303e2 0x169435085f10316)) (q (w 0xf612482e30bd6 0x1a9c20e80951035 0x17c410f80a904ba 0x19c401e86a10cc2) (w 0x1a2423680290006 0xf6285869c8053 0x130a025c0030d41 0x11ca032c2970206)))) (q (q (q (w 0x99a036c1a10912 0x196032808109b2 0x3a410c816f0309 0x249c40a86e101da) (w 0x192040c6970ca6 0x62c20485db0492 0x48c10140658be2 0x44c12e80ed0a32)) (q (w 0x2040ec80650cc2 0x149c2e0818b00da 0x17c429286db0bd6 0xb8c21885030eda) (w 0x12843488697019e 0xa4338804b0526 0xf82025c0010006 0x1cbc14d84870b52))) (q (q (w 0x174434886970d36 0x17c40c582e30bd6 0x19c4025803d0526 0x1a2401480030002) (w 0xa61d788028007 0x9ac23988fd0ad1 0x147c2e685e106fe 0x10242ed828d051e)) (q (w 0x3c41dd867e807b 0x88c10c85ed01c2 0x176c26084c306aa 0x704239404b8812) (w 0xadc04040658342 0x62401e833700ca 0x1a4434b84310942 0x1a8401484090b6a))))) (q (q (q (q (w 0x57c016403d8ce2 0x1db429385c1007a 0xb600080030a06 0x184c33a80b300b9) (w 0x14640ad873f0c4e 0xcbc22f842d02b2 0x121424984ab0952 0xaf431d83ff0a02)) (q (w 0xa2c148828d051e 0x28c042403d8ce2 0x19c401e83370ea6 0x33c29282e30ba2) (w 0xf623685030a4e 0x15a400680330a35 0x9b413584290252 0x5842f0837f0446))) (q (q (w 0x1494146828f0a3e 0xce20485db019e 0x1b8c17a80050cfd 0x12fc1c085ed04e2) (w 0x189c1bf82a50446 0x184c3fd85950bc2 0xcdc02582010476 0x168435081890066)) (q (w 0x10242ed85b5019e 0x170401e86970862 0x1a84016869b0eda 0xc00086910ce2) (w 0x18d42028620805b 0x146c02d81288067 0x17405780ad0256 0xf60b085190406)))) (q (q (q (w 0xc400682230259 0xcfc2d181dd037a 0x33c29280130a5a 0xf2009c5030a4e) (w 0x3c43948277037a 0x140c29380cf0a4a 0x98c2f8818b0526 0x17c0fd803c8063)) (q (w 0x19fc1f585fd0c26 0x101431382630062 0x17c40c580130c76 0x33c29284a10ce2) (w 0x4e2368003005a 0xc60c582630079 0xc431384050121 0x1704032808103b2))) (q (q (w 0x33c218876d0a4a 0x19c434b82930be2 0x13ac00180010d22 0xe00984a1005a) (w 0x194c23680a9009d 0x4e34d86710dfa 0x160c22e84a70889 0x141414d830909ae)) (q (w 0x1a5c2438431031e 0x16dc2e1818b0026 0xa4c36485f10a46 0xc34886710d36) (w 0xb92001c02d0002 0x1d1440b40138a3a 0x1654379815b0696 0x3c433f402d87fe)))))) (q (q (q (q (q (w 0x1a4201ec6710063 0x12e067858b116a 0x13e33080c10945 0x1a440258653056e) (w 0xbd41fa82290cea 0x38435080050c76 0xcc341400581c6 0x9f409284a28067)) (q (w 0xf400286708097 0x19fa002c0030002 0x18ec19e868901fe 0x5e42148661018a) (w 0x7fc0fe84f0807b 0xf434d840300ce 0x198421487ff017a 0x19c4002867f02f2))) (q (q (w 0x16e0028178807b 0x17624787c708d1 0x1ea402182fb0875 0xfd41d3836f0136) (w 0x2c431d86750c4e 0x2ac33080c50182 0x16c00284290ce2 0x1960008003007a)) (q (w 0x1d3421d82eb0d65 0x19d4314836f0136 0x31406080b10c7a 0x2ac03286730cc6) (w 0xc000805b0852 0x172002c03d000a 0x2e411c403d86a6 0x10a438085ef0316)))) (q (q (q (w 0x194a02dc6750be2 0x8d4112812900d6 0x17bc29282b7011a 0xa4c01880cf0852) (w 0xc12480050ce2 0x234164865680cb 0xc421485ef02f6 0x19c4149891101ba)) (q (w 0x1406785250726 0x1514330406780ca 0x19c33a86710062 0xc603280cf0a4a) (w 0xcb418380370081 0xc0417f40379192 0x36c31d800907de 0x13143bb853d0452))) (q (q (w 0xda020c0e106de 0x1ec1698125017e 0x11b434880cf0b16 0xe5a01bc0e90772) (w 0xd5434880cf0b36 0xdc21d85430abe 0x38c020867501c2 0xbd4025403789d6)) (q (w 0x18ec01b83eb079e 0x10433a80e10d22 0xc00084eb01c6 0xde00286710062) (w 0x8d40c581bd01c9 0x15cc2d282750fc2 0x7ac29985310ace 0x1ea2020c293024e))))) (q (q (q (q (w 0x43c3ee82d10042 0x1ddc16f874d0746 0x48412480410156 0x6c41ac402186de) (w 0x1062b382750426 0x1a2402085330289 0xdc02d82930042 0x412486710526)) (q (w 0x8601880050006 0x1ddc06880c90011 0x10ec31d80e10f1a 0x198404d80c502f6) (w 0x13c34840378526 0x19c448880370cea 0xc400080050042 0x1608080038006))) (q (q (w 0x48425e813d0231 0x19ca001c003000a 0x16303861b0b2a 0x1d8a010c88d0265) (w 0xc63bd83d90992 0xba201bc2d5103d 0x104438d894d038e 0x12e35386928083)) (q (w 0x5d2027c3b30f31 0xbec374405b89aa 0x58c3db82ce80cb 0x6e410d40678872) (w 0x1ac16b819e80d7 0x20e422f8221042e 0x19ac0b9884104a6 0x16d4290866d0caa)))) (q (q (q (w 0x146c0d6406b8812 0x154c3768035037a 0x1b605b80bd024a 0x131a03dc47909a1) (w 0x30c00b40818866 0x232437680d500ee 0x13e430888050ade 0x158c0b988bb1296)) (q (w 0x5c0fc8612802f 0x16d4067858b0a06 0x76401140178812 0x1de0ec87f48047) (w 0x102042c1d90681 0x7641d0404183b2 0x2560ec80fa8123 0x10e204bc0390ce9))) (q (q (w 0x193204cc42f1266 0x18c3be409b8006 0x214c02b409d8492 0x25c258878b05ea) (w 0x16942c5859b013a 0x1a6c34882e3019e 0x1df202bc09b0d12 0x26c21e8057010a)) (q (w 0x2163be809a80af 0x15ba04ec24900c5 0x158c2da88bb01aa 0x1bc03485030812) (w 0x7dc04e80970aaa 0x1a6c34888af0672 0x92404286710d12 0x17204ec05708da)))))))) (q (q (q (q (q (q (q (w 0x123c1f6803d068e 0x14041458336807b 0x12cc01e832103de 0x111c2b7845b0cea) (w 0x22bc24784090b6a 0x15c124803d8d22 0x2740428041085e 0x25c03c869080af)) (q (w 0x214020842f00ae 0x1bf43be4057813a 0xaa02ec6a10d36 0x1df40b9802b9176) (w 0x158c293805d012e 0x26c33886910a06 0x2374195405d80ae 0x77438780150892))) (q (q (w 0x1a9c12982410116 0x118c21b821f0eb6 0x7c42a0852b0b7a 0x17c412f825d11ce) (w 0x149c2b185570526 0x16d4067858b0a06 0xac04b40158812 0x158c29380150057)) (q (w 0x1a4404288af0a06 0x128433886890d42 0x11b4124805700ba 0xf2411f807a802b) (w 0xe0c2bf84ff03a6 0xc43ae82cf118e 0xc61f481510e8a 0x1d1c301802d002d)))) (q (q (q (w 0xffc1978825090a 0x18c04b84b10e82 0x542368249010a 0x1a44001864d0ce2) (w 0x5e17185d10d36 0x94c38a821f086d 0x150428880c30022 0x68c04b88e71176)) (q (w 0x7dc4b286fd03c6 0x5c350877d115e 0x10242ab85630b6a 0x19c423682490a06) (w 0x1a6c34880030c9a 0x15fc22d87ea8023 0x104217843d088e 0x1a44250846d122a))) (q (q (w 0x7bc0a9830c802f 0xb614985f10f86 0x16d400b86a10056 0x10242b985630a4e) (w 0x21445782e30a06 0xc32686710492 0x1442008c0150022 0x1bb445d8253001a)) (q (w 0x674472851902e6 0x97c12e824104e6 0x87c04b81f7057e 0x2ac05d8198801b) (w 0xd740404015812e 0x147c28c85110b66 0xae0618674802f 0x1df400880870c99))))) (q (q (q (q (w 0x974147841880af 0x1bf43a9840904be 0x44220846d0d36 0x176338821f00ae) (w 0x10cc28d835d098d 0x1464129854102e2 0x3840ce801502c2 0x176c2f782730482)) (q (w 0x97c12e85630a4e 0x87c2818409057e 0x193402e80970ce2 0x44043844108da) (w 0x7c4472401580ae 0x18ec383825f04ba 0x110423684eb012a 0x10242ed82e30ae6))) (q (q (w 0x232c359405d843e 0xb3202ac00b00aa 0x94c04580550056 0x7cc12e819b03b6) (w 0x1f84353861304c2 0x1743508113003e 0x158c293864d0d12 0x87c17185030ae6)) (q (w 0x4404382490ce2 0x1a8200fc01500ae 0x15cc326802d0052 0x92400f867105c6) (w 0x5402b8011010e 0xa6061807e803f 0x145c29788db01ed 0xa2c2f782410052)))) (q (q (q (w 0x130c1ae84d510f2 0x149c2ed84c70132 0x25c28184090ac6 0x15c020842f043e) (w 0x21c00a801f0ce2 0x67400b40158022 0x1a9c12f825d0482 0x176c01486a10526)) (q (w 0x140c20485630a4e 0x5410f809708da 0x7c22080570ce2 0x6bc04840158022) (w 0x5e21c8019003a 0xc3c14785470fb5 0x7dc171803b0ba2 0x1a2412f825d0d36))) (q (q (w 0x13ac220846d0ce2 0x5402b84390082 0x4ec003401d8022 0x7600a8011003a) (w 0x19c434d86fd0d41 0x21c326801d0efa 0x8bc105401f8022 0x11941ba802302ca)) (q (w 0x10e40b180670b8e 0x8e043864d0efa 0x5400e801f0036 0x1da00fc2490022) (w 0xdd40ab810b00ca 0x1c0b180230b8e 0x743be8017003e 0x4421c80870c9a)))))) (q (q (q (q (q (w 0x13a00bc0150492 0x5400b801d8072 0xc4003401f8022 0x44043864d003e) (w 0x5c01c8131002a 0x1dc1e386d88057 0x171c1ba81570216 0x7c00381630046)) (q (w 0x4c401c802b0efa 0x543268439002e 0x460088249010e 0x149c10a40158d2e) (w 0x5e10f80110a06 0x67c29f82210bb9 0x20d44b281bf00a2 0x5cc22f88b904ba))) (q (q (w 0x185c420866d0cde 0xb8c2b982490cd6 0x176c2da85030aae 0x7e04280110812) (w 0x87c37082bd0d89 0x3cc497870a8047 0x1f6c0b08171090a 0x1bec0fb825f12ca)) (q (w 0xa3414780230d1e 0x6943f986e10516 0x92400f821f002a 0x140c2ab82e30ba2) (w 0x130200fc4eb010a 0xe540cf84c7046e 0x117c06180bb12ca 0x19bc03581730e2a)))) (q (q (q (w 0x19ac30b88410cda 0x16d428185570492 0x21400884090bb6 0x158c00686948057) (w 0x10242ed85030a4e 0xac27580850022 0x962006c01f012e 0xac006802d834a)) (q (w 0x36042801f012e 0x1c543ac83251069 0x19b4337867302e6 0x140c2ab866b0c2e) (w 0x1db42e084090b6a 0x7e00680850022 0x87c0d280230095 0x214006801f002a))) (q (q (w 0x1932006c5030aae 0x600680010efa 0x1444049805b09f9 0x1f6c0b8802f090a) (w 0x97c4b286cf0a32 0x155c17185d103ee 0xa2c3f981a50a06 0x87c370828f051a)) (q (w 0x3422086970d36 0x11433880110002 0x2941bc40018022 0xfd44b6811b0712) (w 0xa742e887da801b 0x7dc3a982e304ba 0x155c0fb804c802b 0x4434b80850a06))))) (q (q (q (q (w 0x20a433f401f8d36 0x10d423b82f510a6 0xa34147851f0b66 0x8c125887c8047) (w 0x1934258896502da 0x149c2e08085034a 0x19c4281876d0aae 0x400f84410006)) (q (w 0x1a6c00888d50d2e 0x20a000c011008a 0xfc200fc8e7043a 0x8b4309402b8582) (w 0x140c2ab8595005f 0x92434b81a51222 0x4404280010ce2 0x45a000c011008a))) (q (q (w 0x20c38840318492 0x206c14683d68077 0x22ec041880500de 0x924457800b0cea) (w 0x184c0f981f10d22 0x7c370404183ea 0x1c44020863b0522 0x26c124804d115e)) (q (w 0x21449f86970ce2 0x140c29385630aae 0x2c017401f8022 0x19fa005c5030aae) (w 0x534006816101e6 0x19d4014826104be 0xa3c14680e10016 0x5c10f87f30516)))) (q (q (q (w 0x1a5c338809b0006 0x140c2b18085127e 0x92c01d400b8022 0xcdc370881b043a) (w 0x3612e85030aae 0x26c005825f0046 0x21449f86970ce2 0x1104008876d0b82)) (q (w 0x18433f400b803e 0x7bc00b87c3102a 0x18ec38382910fda 0xb8c2b9801f0016) (w 0x19c434b8689127e 0x21400080030022 0x220410980a08007 0x13ec14584850dc2))) (q (q (w 0x104388400b89fe 0x155c124804d115e 0x19c428185270ac6 0x2a00bc011127e) (w 0x1bd43cd82cf09be 0x1240e2401f91fe 0xc9c1eb87b1090a 0x5b43ef80230552)) (q (w 0x5a402c800f00d2 0x7bc10686cf0dfe 0x5c220802d003e 0x240425881490c4e) (w 0x17043388689127e 0x1db42f485570a4e 0x4400186970a06 0x26c0428001004a))))))) (q (q (q (q (q (q (w 0x3e20282608007 0x18ec14880310f85 0x19c41718573001e 0x3e0008003010a) (w 0x1014477803f0c35 0x50c002401787fe 0x13ac00b862f0282 0x1f8c463800a800b)) (q (w 0x12c401683ff080a 0x143b685c10d2e 0x26c001800f0072 0x60008011010a) (w 0xa4c00640038d42 0x19c400886970006 0xac3504003810a 0x4400086970ce2))) (q (q (w 0x633080850006 0x600082b90135 0xa8c000400384d2 0x2e2948000800b) (w 0x2006c2830001 0xac4000400f854e 0x5e3d280008023 0x200fc2b50001)) (q (w 0xa240004023850e 0xa613d8000804b 0x3e2015c5ab0001 0x9fc000402d8006) (w 0xc60838000805f 0x201cc2c50001 0xc03640018b8a 0x23c30f84c68007)))) (q (q (q (w 0x209a01dc0b7011a 0x1dfc38f403f86de 0x1063a680430dde 0x3e007840d0c75) (w 0x11604b88cd00e9 0x30402284a309b5 0x11625e8661012e 0x4a2018c0310265)) (q (w 0x1bb2001c4ef0006 0x198434881f700e2 0x12600b869b0c9a 0x11b400b80710005) (w 0x5a001c0cf0a4a 0xc348404b80e2 0x16fa001c6610c9a 0x2f40c681a70a3a))) (q (q (w 0x13bc37685530076 0x5cc22384090bb6 0x1a5c03885e90b6e 0x1a4400b84a1004e) (w 0x12400186610c9a 0x9e16086ec8007 0x25bc09a81390065 0x198403880268067)) (q (w 0x1240198027802e 0x782001c64d0006 0x2082019c5e90dce 0x78c0d3851b04ba) (w 0x13bc05e80b703ca 0x93c00b85030aae 0x93c0f1403b89de 0x12c01d86968093))))) (q (q (q (q (w 0x12e330864d0077 0x7cc12e824d0831 0x13ac023840903e2 0x5c20e844108da) (w 0x12e025864d0006 0x1982026c1810ce9 0x107400b404b8096 0x208421987f680a3)) (q (w 0x5a02ac81d0b62 0x1fa42614057819a 0xcc0f1824b0336 0x7dc3a9848509da) (w 0x176c2818557002a 0x15c327864b0812 0xc0258441002e 0x79412884c6802b))) (q (q (w 0x1cec217819b06aa 0x140c2ab87b71196 0x98202cc4090bb6 0x16600b80590d66) (w 0x16435080550cfd 0x176c094804901c2 0x102405e85250aae 0x5c27780cf0a06)) (q (w 0xc026846d0882 0x1c432680150096 0x193401d864d002e 0x3bc00940158cc2) (w 0x4400a40138116 0xd740a5839c802b 0x5ac0b8802d0442 0x204401981e3006a)))) (q (q (q (w 0x166c29280c1116e 0x176c2818557019e 0xee433080970812 0x4c412281f70062) (w 0x5c00a8135027e 0x1984060840900a6 0xeda016c015012e 0x4c43e980e10042)) (q (w 0x1c404b86610182 0x3f2010c017002a 0x3040168021109a 0xc00a80970cc2) (w 0xe00f864d0022 0x1ddc02180251195 0x44488401586de 0x191c13786828043))) (q (q (w 0xac0054025802e 0x10e41b783590032 0x2e001804f0006 0x1a3c3b986ad0e29) (w 0x6632588431296 0x13cc21b825d1255 0x210c1fe80190182 0x6600b80030c96)) (q (w 0x22da000c3f30001 0x1b6c113812908ea 0x16ec2dc85790d82 0x3441d182d10e2a) (w 0x38401f8009085e 0x160439d871f07a6 0x1acc1d682fb0002 0x1a6c044802b004a)))))) (q (q (q (q (q (w 0x5c010800306de 0x22bc45e40258016 0x19d400b80c103ee 0x9433a80190c9a) (w 0x66330800b08da 0x2406883a70029 0xc1b780890056 0xb4c1cd40098042)) (q (w 0x1d7c29a85970d22 0x19d400ac0c1002e 0x193400580190012 0x7d40b38604804b) (w 0xfb4023801703de 0xae0018017091e 0xb4c015807d0cc5 0x9431f86590cb6))) (q (q (w 0xee400180090cea 0x2600880190016 0x1982005c00300e5 0x10bc0018017007a) (w 0x2354004800b01be 0x6606080508017 0x36433a40258cea 0x2c004801a8057)) (q (w 0xeac01040098022 0x198400480250017 0x72004c0110c9a 0xc4a00ec0090006) (w 0x1934004801d004e 0x74000875c803b 0x2425e80210022 0x400380448003)))) (q (q (q (w 0x240018011003a 0x1ddc33a40018c9a 0x7a2003c0ab0182 0xc01180290596) (w 0x133c01781e88013 0xc1b780090d4a 0x2602b80170056 0xe9c33f800f03d1)) (q (w 0x2434480030042 0x2600b802b00ae 0xa840b48005014d 0xf4c19786130072) (w 0xc42886a300be 0x5c004865900ae 0x10741188006800b 0x6c33080170006))) (q (q (w 0x15843af4005800a 0x1c00680408013 0x22bc00440078156 0xc1ac8213002e) (w 0xdbc00380010876 0x10ec00183590b9e 0x198401280050002 0x19d400a8660800f)) (q (w 0x10ec0018007007e 0x19fa001c0050002 0xc0288689023e 0xbdc01b8012800f) (w 0x1624487812909de 0x196c32b865d0bd2 0x19640678525002e 0xc0028001000e))))) (q (w 0x61db80110c9a 0x2c33a80190cc1 0x12f2001c64d0002 0x40108003119a) (w 0x7c0088003018e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h39 h55 h59 h60 h61 h95 h96 h97 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1202 32),Z2374,Z3896⟩,⟨Z401,Z1478,(R (R Z2750 u119 119) u125 125),Z4132⟩,⟨Z651,Z1898,(R (R Z3227 u125 125) u128 128),Z651⟩,⟨Z962,(R u34 Z2134 34),Z3639,Z962⟩⟩,⟨⟨(R u65 Z128 65),Z1251,(R Z2456 u44 44),Z3934⟩,⟨(R u65 Z452 65),Z1525,Z2859,(R (R Z4167 u60 60) u124 124)⟩,⟨Z724,(R u39 Z1962 39),Z3333,Z724⟩,⟨Z1032,Z2211,Z3739,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2594,Z3965⟩,⟨Z531,(R u32 (R u28 Z1623 28) 32),(R (R Z2933 u59 59) u61 61),Z531⟩,⟨(R u32 Z789 32),Z2028,Z3491,(R u32 Z789 32)⟩,⟨(R u18 Z1089 18),(R Z2300 u61 61),Z3803,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z309 39),(R u32 (R u28 Z1400 28) 32),(R (R Z2671 u50 50) u60 60),(R (R Z4048 u60 60) u124 124)⟩,⟨Z618,(R u34 Z1800 34),Z2998,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2088 u33 33),Z3578,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2343,Z3849,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1218,Z2378,Z3908⟩,⟨Z406,(R u95 Z1487 95),Z2762,(R (R Z4139 u60 60) u124 124)⟩,⟨Z657,(R u34 Z1910 34),(R u63 (R u32 Z3268 32) 63),Z657⟩,⟨(R u28 (R u18 Z972 18) 28),(R u98 Z2152 98),Z3684,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨Z185,Z1271,(R u108 Z2472 108),Z3939⟩,⟨(R Z509 u66 66),Z1545,(R Z2881 u55 55),(R Z509 u66 66)⟩,⟨(R Z748 u31 31),(R (R u39 Z1982 39) u55 55),Z3341,(R Z748 u31 31)⟩,⟨Z1043,(R u108 Z2254 108),Z3762,Z1043⟩⟩,⟨⟨Z247,Z1341,(R (R Z2619 u55 55) u59 59),Z3976⟩,⟨Z542,(R u98 Z1735 98),Z2946,Z542⟩,⟨(R u32 Z796 32),Z2054,Z3500,(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3813,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1447,(R (R Z2697 u114 114) u124 124),Z4056⟩,⟨Z630,(R u108 (R u98 Z1827 98) 108),(R (R Z3017 u114 114) u124 124),Z630⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2094,Z3594,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u95 Z1160 95),Z2358,Z3868,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1230 u96 96),(R u63 Z2392 63),Z3914⟩,⟨(R u1 Z423 1),(R u32 Z1503 32),Z2782,(R (R Z4156 u60 60) u124 124)⟩,⟨Z669,(R u98 Z1932 98),Z3317,Z669⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3703,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1283 u81 81),Z2499,Z3951⟩,⟨Z518,(R u127 (R u95 Z1592 95) 127),(R (R Z2906 u119 119) u128 128),Z518⟩,⟨Z777,(R u39 Z2013 39),Z3460,Z777⟩,⟨Z1059,(R u108 Z2267 108),Z3773,Z1059⟩⟩,⟨⟨Z287,Z1355,Z2636,Z4030⟩,⟨Z547,Z1746,(R Z2963 u125 125),Z547⟩,⟨Z807,(R Z2058 u103 103),Z3536,Z807⟩,⟨(R u82 Z1119 82),(R (R Z2328 u111 111) u125 125),Z3826,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1464,(R (R Z2721 u55 55) u61 61),(R (R Z4063 u60 60) u124 124)⟩,⟨Z634,(R u108 (R u98 Z1839 98) 108),(R Z3199 u61 61),Z634⟩,⟨Z934,Z2103,Z3613,Z934⟩,⟨(R u32 Z1184 32),Z2363,Z3880,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R u63 (R u39 Z2399 39) 63),Z3919⟩,⟨(R u65 Z443 65),Z1510,Z2794,Z4161⟩,⟨Z719,(R u98 Z1942 98),Z3323,Z719⟩,⟨(R u82 Z1012 82),(R (R Z2193 u44 44) u59 59),Z3721,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u28 (R u18 Z1299 18) 28),Z2525,Z3957⟩,⟨Z525,(R u127 (R u95 Z1598 95) 127),(R Z2911 u128 128),Z525⟩,⟨(R u32 Z783 32),(R u39 Z2019 39),Z3465,(R u32 Z783 32)⟩,⟨(R Z1075 u81 81),Z2276,Z3791,(R Z1075 u81 81)⟩⟩,⟨⟨Z300,(R u95 Z1384 95),(R (R Z2646 u119 119) u123 123),Z4041⟩,⟨Z556,Z1780,Z2972,Z556⟩,⟨Z816,Z2074,Z3546,Z816⟩,⟨Z1129,Z2332,Z3835,Z1129⟩⟩,⟨⟨Z382,(R (R Z1473 u31 31) u61 61),Z2732,Z4127⟩,⟨Z643,(R Z1877 u33 33),Z3222,Z643⟩,⟨Z950,(R Z2114 u97 97),Z3619,Z950⟩,⟨Z1192,Z2368,Z3884,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1205,Z2375,Z3897⟩,⟨Z402,Z1479,(R (R Z2752 u119 119) u125 125),Z4135⟩,⟨Z652,(R (R Z1900 u97 97) u103 103),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z652⟩,⟨Z963,(R u108 (R u98 Z2145 98) 108),Z3641,Z963⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R Z2458 u44 44),Z3935⟩,⟨Z455,Z1533,Z2872,Z455⟩,⟨Z725,(R u39 Z1965 39),Z3335,Z725⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z3756,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2610,Z3971⟩,⟨Z532,(R u32 (R Z1630 u31 31) 32),(R (R Z2934 u59 59) u61 61),Z532⟩,⟨(R u32 Z791 32),Z2051,Z3493,(R u32 Z791 32)⟩,⟨(R u18 Z1094 18),(R Z2302 u61 61),Z3806,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z310 39),(R u32 (R u28 Z1406 28) 32),(R (R Z2673 u50 50) u60 60),Z4049⟩,⟨Z621,(R u34 Z1802 34),Z3010,Z621⟩,⟨(R u82 Z906 82),(R Z2089 u33 33),Z3579,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2345,Z3854,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1224,Z2379,Z3909⟩,⟨(R u1 Z417 1),Z1500,(R Z2778 u50 50),Z4140⟩,⟨Z659,(R u34 Z1911 34),(R u63 Z3272 63),Z659⟩,⟨(R u28 (R u18 Z981 18) 28),(R u108 (R u98 Z2154 98) 108),Z3686,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R u108 Z2479 108),Z3940⟩,⟨Z512,Z1546,(R Z2883 u55 55),Z512⟩,⟨(R Z749 u31 31),(R (R u39 Z1983 39) u55 55),Z3349,(R Z749 u31 31)⟩,⟨(R Z1046 u17 17),(R u108 Z2256 108),Z3763,(R Z1046 u17 17)⟩⟩,⟨⟨Z275,(R u28 Z1343 28),(R (R Z2620 u55 55) u59 59),Z3977⟩,⟨Z543,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z543⟩,⟨(R u32 Z797 32),Z2055,Z3521,(R u32 Z797 32)⟩,⟨(R u82 Z1109 82),(R Z2324 u111 111),Z3816,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,Z1452,(R (R Z2699 u114 114) u124 124),Z4059⟩,⟨Z631,(R u98 Z1828 98),Z3177,Z631⟩,⟨Z917,Z2096,Z3595,Z917⟩,⟨(R u95 Z1166 95),Z2359,Z3873,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R u63 Z2394 63),(R (R Z3916 u60 60) u124 124)⟩,⟨(R u1 Z424 1),(R u32 Z1504 32),Z2787,Z4157⟩,⟨Z671,(R u98 Z1936 98),Z3318,Z671⟩,⟨(R u82 Z1000 82),Z2170,Z3706,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3952⟩,⟨Z519,(R u127 (R u95 Z1594 95) 127),(R (R Z2907 u119 119) u128 128),Z519⟩,⟨Z778,(R u39 Z2014 39),Z3462,Z778⟩,⟨Z1065,(R (R u108 Z2270 108) u124 124),Z3774,Z1065⟩⟩,⟨⟨Z288,(R (R Z1367 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),(R (R Z4032 u60 60) u124 124)⟩,⟨Z548,(R u39 Z1763 39),(R (R Z2964 u123 123) u125 125),Z548⟩,⟨Z810,(R Z2059 u103 103),Z3540,Z810⟩,⟨(R u82 Z1120 82),Z2329,Z3829,(R u82 Z1120 82)⟩⟩,⟨⟨Z328,(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4064⟩,⟨Z637,(R u108 (R u98 Z1840 98) 108),(R Z3200 u61 61),Z637⟩,⟨Z935,Z2106,Z3614,Z935⟩,⟨(R u32 Z1187 32),Z2364,Z3881,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1245,(R u63 Z2401 63),Z3924⟩,⟨(R u65 Z446 65),(R u32 Z1513 32),(R Z2802 u114 114),(R (R Z4163 u60 60) u124 124)⟩,⟨Z720,(R u98 Z1943 98),Z3325,Z720⟩,⟨Z1023,(R (R Z2195 u44 44) u59 59),Z3722,Z1023⟩⟩,⟨⟨(R u65 Z226 65),(R u28 (R u18 Z1303 18) 28),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3959 u60 60) u124 124)⟩,⟨Z528,(R u127 (R u95 Z1599 95) 127),Z2912,Z528⟩,⟨Z784,(R u39 Z2020 39),Z3467,Z784⟩,⟨Z1076,Z2281,Z3792,Z1076⟩⟩,⟨⟨Z302,(R (R Z1391 u92 92) u123 123),Z2647,Z4044⟩,⟨Z558,Z1792,(R (R Z2989 u50 50) u60 60),Z558⟩,⟨Z818,Z2076,Z3553,Z818⟩,⟨Z1130,Z2333,Z3837,Z1130⟩⟩,⟨⟨Z383,(R u95 Z1474 95),Z2736,Z4128⟩,⟨Z645,Z1886,(R (R Z3224 u125 125) u128 128),Z645⟩,⟨Z952,(R Z2115 u97 97),Z3620,Z952⟩,⟨(R u32 Z1196 32),Z2369,Z3885,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2376,Z3901⟩,⟨Z403,(R u95 Z1484 95),Z2753,Z4136⟩,⟨Z653,(R (R Z1901 u97 97) u103 103),(R u63 Z3266 63),Z653⟩,⟨(R Z964 u81 81),(R u98 Z2148 98),Z3665,(R Z964 u81 81)⟩⟩,⟨⟨Z172,(R Z1259 u17 17),Z2459,Z3936⟩,⟨Z486,Z1535,Z2878,Z486⟩,⟨Z735,(R u39 Z1971 39),Z3337,Z735⟩,⟨Z1038,(R u108 Z2250 108),Z3758,Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3972⟩,⟨Z536,(R u34 Z1719 34),(R (R Z2935 u59 59) u61 61),Z536⟩,⟨(R u32 Z793 32),Z2052,Z3495,(R u32 Z793 32)⟩,⟨Z1100,Z2307,Z3809,Z1100⟩⟩,⟨⟨Z314,(R u32 (R u28 Z1411 28) 32),Z2679,Z4054⟩,⟨Z622,(R u34 Z1811 34),(R (R Z3013 u114 114) u124 124),Z622⟩,⟨(R u82 Z907 82),Z2091,Z3582,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2356,Z3861,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1227,(R u63 Z2385 63),Z3912⟩,⟨(R u1 Z420 1),(R u32 Z1501 32),(R Z2779 u50 50),Z4153⟩,⟨Z664,(R u34 Z1916 34),(R u63 (R u32 Z3273 32) 63),Z664⟩,⟨(R u18 Z983 18),(R u108 (R u98 Z2157 98) 108),Z3688,(R u18 Z983 18)⟩⟩,⟨⟨Z194,Z1280,(R (R Z2485 u111 111) u128 128),Z3944⟩,⟨Z513,(R Z1547 u96 96),(R Z2884 u55 55),Z513⟩,⟨(R Z750 u31 31),(R (R u39 Z1984 39) u55 55),Z3424,(R Z750 u31 31)⟩,⟨(R Z1048 u17 17),(R u108 Z2258 108),Z3764,(R Z1048 u17 17)⟩⟩,⟨⟨Z276,(R u28 Z1344 28),Z2623,(R (R Z3979 u60 60) u124 124)⟩,⟨Z545,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z545⟩,⟨Z804,Z2056,Z3524,Z804⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z3817,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 Z318 39),Z1453,Z2700,Z4060⟩,⟨Z632,(R u108 (R u98 Z1836 98) 108),Z3195,Z632⟩,⟨Z922,Z2097,Z3596,Z922⟩,⟨(R u95 Z1169 95),Z2361,Z3874,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R u63 (R u39 Z2396 39) 63),Z3917⟩,⟨(R u65 Z440 65),Z1507,Z2788,Z4158⟩,⟨Z703,(R u98 Z1937 98),Z3319,Z703⟩,⟨(R u82 Z1008 82),Z2185,Z3718,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u28 (R u18 Z1290 18) 28),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3955⟩,⟨Z522,(R u127 (R u95 Z1595 95) 127),(R (R Z2909 u119 119) u128 128),Z522⟩,⟨(R u32 Z780 32),(R u39 Z2016 39),Z3463,(R u32 Z780 32)⟩,⟨Z1069,(R (R u108 Z2273 108) u124 124),Z3787,Z1069⟩⟩,⟨⟨Z293,(R u95 Z1378 95),(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z551,(R u39 Z1765 39),Z2965,Z551⟩,⟨Z812,Z2064,Z3542,Z812⟩,⟨(R u82 Z1121 82),Z2330,Z3830,(R u82 Z1121 82)⟩⟩,⟨⟨Z331,(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R (R Z4122 u60 60) u124 124)⟩,⟨Z638,Z1852,(R Z3201 u61 61),Z638⟩,⟨Z936,Z2109,Z3617,Z936⟩,⟨(R u32 Z1190 32),Z2365,Z3882,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1247,(R u63 (R u39 Z2402 39) 63),Z3930⟩,⟨(R u65 Z449 65),(R u32 Z1515 32),(R Z2804 u114 114),Z4164⟩,⟨Z721,(R u98 Z1948 98),Z3327,Z721⟩,⟨Z1025,(R Z2196 u59 59),Z3733,Z1025⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3960⟩,⟨Z529,(R u32 (R u28 Z1617 28) 32),Z2921,Z529⟩,⟨(R u32 Z785 32),(R u39 Z2021 39),Z3488,(R u32 Z785 32)⟩,⟨(R u18 Z1077 18),(R Z2297 u61 61),Z3794,(R u18 Z1077 18)⟩⟩,⟨⟨Z305,(R u32 (R u28 Z1395 28) 32),Z2653,Z4045⟩,⟨Z565,(R (R Z1794 u97 97) u103 103),(R (R Z2991 u50 50) u60 60),Z565⟩,⟨Z821,Z2080,Z3560,Z821⟩,⟨Z1132,Z2339,Z3847,Z1132⟩⟩,⟨⟨Z385,(R u95 Z1475 95),(R (R Z2747 u119 119) u125 125),Z4129⟩,⟨Z646,Z1887,(R (R Z3225 u125 125) u128 128),Z646⟩,⟨Z953,(R u34 Z2122 34),Z3632,Z953⟩,⟨(R u32 Z1197 32),Z2370,Z3886,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1215,Z2377,Z3902⟩,⟨Z405,(R u95 Z1485 95),Z2755,Z4137⟩,⟨Z654,(R u34 Z1906 34),(R u63 Z3267 63),Z654⟩,⟨Z970,(R u98 Z2151 98),Z3680,Z970⟩⟩,⟨⟨Z175,Z1265,(R Z2460 u44 44),(R (R Z3938 u60 60) u124 124)⟩,⟨Z492,Z1536,(R Z2880 u55 55),Z492⟩,⟨(R Z747 u31 31),(R (R u39 Z1979 39) u55 55),Z3339,(R Z747 u31 31)⟩,⟨Z1039,(R u108 Z2253 108),Z3761,Z1039⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3975⟩,⟨Z539,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2938 u59 59) u61 61),Z539⟩,⟨(R u32 Z794 32),Z2053,Z3496,(R u32 Z794 32)⟩,⟨(R u82 Z1103 82),Z2320,Z3810,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z315 39),(R (R u28 Z1418 28) u60 60),Z2680,Z4055⟩,⟨Z628,(R u98 Z1826 98),(R (R Z3015 u114 114) u124 124),Z628⟩,⟨(R u82 Z910 82),Z2093,Z3591,(R u82 Z910 82)⟩,⟨Z1156,Z2357,Z3866,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1229 u96 96),(R u63 (R u39 Z2390 39) 63),Z3913⟩,⟨(R u1 Z421 1),(R u32 Z1502 32),Z2781,Z4154⟩,⟨Z665,(R u34 Z1922 34),(R u63 (R u32 Z3274 32) 63),Z665⟩,⟨(R u28 (R u18 Z985 18) 28),(R u108 (R u98 Z2158 98) 108),Z3697,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1282 u81 81),Z2488,Z3945⟩,⟨Z517,(R Z1548 u96 96),Z2897,Z517⟩,⟨(R Z772 u111 111),Z2011,Z3445,(R Z772 u111 111)⟩,⟨Z1053,(R u108 Z2262 108),Z3765,Z1053⟩⟩,⟨⟨Z281,(R u28 Z1349 28),Z2630,Z3980⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2961 u123 123) u125 125),Z546⟩,⟨Z805,Z2057,Z3531,Z805⟩,⟨(R u82 Z1115 82),(R (R Z2326 u111 111) u125 125),Z3823,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1455,Z2719,Z4061⟩,⟨Z633,(R u98 Z1837 98),(R Z3198 u61 61),Z633⟩,⟨Z924,Z2102,Z3602,Z924⟩,⟨Z1182,Z2362,Z3875,Z1182⟩⟩⟩,⟨⟨⟨Z113,Z1239,(R u63 Z2398 63),Z3918⟩,⟨(R u65 Z441 65),Z1509,Z2793,(R (R Z4160 u60 60) u124 124)⟩,⟨Z718,(R u98 Z1938 98),Z3321,Z718⟩,⟨(R u82 Z1009 82),(R (R Z2191 u44 44) u59 59),Z3719,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3956⟩,⟨Z524,(R u127 (R u95 Z1597 95) 127),(R (R Z2910 u119 119) u128 128),Z524⟩,⟨Z782,(R u39 Z2017 39),Z3464,Z782⟩,⟨(R Z1070 u81 81),(R (R u108 Z2275 108) u124 124),Z3789,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R (R Z2645 u119 119) u123 123),Z4040⟩,⟨Z554,Z1766,Z2971,Z554⟩,⟨Z814,Z2067,Z3543,Z814⟩,⟨Z1126,Z2331,Z3831,Z1126⟩⟩,⟨⟨Z372,(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4124⟩,⟨Z640,(R u39 Z1866 39),Z3220,Z640⟩,⟨(R Z941 u17 17),(R Z2112 u97 97),Z3618,(R Z941 u17 17)⟩,⟨(R u32 Z1191 32),Z2367,Z3883,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1248,Z2435,Z3931⟩,⟨(R u65 Z450 65),(R u32 Z1516 32),(R Z2805 u114 114),(R (R Z4165 u60 60) u124 124)⟩,⟨Z722,Z1955,Z3328,Z722⟩,⟨Z1027,(R u108 Z2198 108),Z3735,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3964⟩,⟨Z530,(R u32 (R u28 Z1618 28) 32),Z2922,Z530⟩,⟨(R u32 Z787 32),Z2025,Z3489,(R u32 Z787 32)⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3800,(R u18 Z1081 18)⟩⟩,⟨⟨Z308,(R u32 (R u28 Z1399 28) 32),Z2654,Z4046⟩,⟨(R Z612 u92 92),(R (R Z1795 u97 97) u103 103),Z2997,(R Z612 u92 92)⟩,⟨(R Z824 u96 96),(R Z2086 u33 33),Z3575,(R Z824 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2341,Z3848,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z400,(R u95 Z1476 95),(R (R Z2748 u119 119) u125 125),(R (R Z4131 u60 60) u124 124)⟩,⟨Z648,Z1888,(R (R Z3226 u125 125) u128 128),Z648⟩,⟨Z961,(R u34 Z2125 34),Z3635,Z961⟩,⟨(R u32 Z1200 32),Z2371,Z3895,(R u32 Z1200 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
