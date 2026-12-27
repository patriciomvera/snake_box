import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723570860061) (lf 1941737) (lf 15369420854)) (node (lf 17044108140563) (lf 15906611405) (lf 3547567) (lf 133055269191766)) (node (lf 8043618171440365453450) (lf 119311441764505) (lf 3318163) (lf 8043618171440365453450)) (node (lf 7046766631) (lf 14967038111) (lf 119856968712216) (lf 7046766631))) (node (node (lf 2617434119) (lf 1663171) (lf 68727597867061) (lf 136351925076026)) (node (lf 100615985504407) (lf 102157552558725185994768402) (lf 3162407) (lf 15435874405)) (node (lf 999887088878010510) (lf 1794139) (lf 3285391) (lf 999887088878010510)) (node (lf 11476983951) (lf 827491) (lf 119857237147676) (lf 11476983951))) (node (node (lf 10403045515) (lf 47834058006599) (lf 16577650871) (lf 14362001475)) (node (lf 7969822190145161576596) (lf 5973385237) (lf 3522875) (lf 7969822190145161576596)) (node (lf 35736342732817) (lf 68725987057755) (lf 3416479) (lf 35736342732817)) (node (lf 1396146674501828646) (lf 135805190037671) (lf 123155906297886) (lf 1396146674501828646))) (node (node (lf 5570224147) (lf 15638143177) (lf 1711436585662906428) (lf 16913031292)) (node (lf 102815008792731) (lf 122610110881991) (lf 3162443) (lf 102815008792731)) (node (lf 811043) (lf 121510733389981) (lf 15033171984) (lf 811043)) (node (lf 66524279021593) (lf 7181262891) (lf 15033720928) (lf 66524279021593)))) (node (node (node (lf 1597575) (lf 16912982172) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 30238247673863) (lf 5302214727) (lf 3424537) (lf 15369715802)) (node (lf 85837127663781805736280076) (lf 136903762043081) (lf 3490145) (lf 85837127663781805736280076)) (node (lf 12550758539) (lf 123710025212121) (lf 128653061865496) (lf 12550758539))) (node (node (lf 13355835527) (lf 11953940565911115726914) (lf 1117027414004498644) (lf 639040)) (node (lf 100615985488019) (lf 133605092925651) (lf 3326251) (lf 16644874360)) (node (lf 18144022470673) (lf 1558295504352788506) (lf 3506547) (lf 18144022470673)) (node (lf 63225878470707) (lf 1876195) (lf 128653330300956) (lf 63225878470707))) (node (node (lf 7453250302387237781643) (lf 98531217785703672605851654) (lf 1693419988130267192) (lf 15033172035)) (node (lf 50029725442067) (lf 16443416787) (lf 3440961) (lf 50029725442067)) (node (lf 53328528744465) (lf 68725718605853) (lf 10200743952) (lf 53328528744465)) (node (lf 1107986675685277862) (lf 1108013067185733798) (lf 136350046027806) (lf 1107986675685277862))) (node (node (lf 12013707411) (lf 99740291179273090748661770) (lf 139104597409980) (lf 827470)) (node (lf 102814874558603) (lf 9076798002144061472918) (lf 3342675) (lf 102814874558603)) (node (lf 1859747) (lf 139103322218701) (lf 16643981328) (lf 1859747)) (node (lf 1414163272303001626) (lf 129758144315562) (lf 16241680498) (lf 1414163272303001626)))) (node (node (node (lf 1335443) (lf 175926222979104) (lf 135806129692883) (lf 13087752250)) (node (lf 30238650327047) (lf 6510206993) (lf 3391773) (lf 138553095848026)) (node (lf 1302559) (lf 123709622493337) (lf 3309923) (lf 1302559)) (node (lf 1053944578863022218) (lf 123709958062240) (lf 10940022812) (lf 1053944578863022218))) (node (node (lf 40134926082057) (lf 1679561) (lf 16712130791) (lf 1876032)) (node (lf 118208171532423) (lf 133605092909203) (lf 3359031) (lf 136354877866086)) (node (lf 35736342749209) (lf 999920078253867210) (lf 3408249) (lf 35736342749209)) (node (lf 133603213631667) (lf 1892455) (lf 10603487262) (lf 133603213631667))) (node (node (lf 43432789811215) (lf 1035937878814244998) (lf 136905641238745) (lf 15436636262)) (node (lf 32437673615371) (lf 16443482325) (lf 3178821) (lf 32437673615371)) (node (lf 123705863954589) (lf 105180088500219139439820828) (lf 12214255632) (lf 123705863954589)) (node (lf 1515577) (lf 16712016103) (lf 12483584058) (lf 1515577))) (node (node (lf 12013756563) (lf 1053954476615417994) (lf 2015454) (lf 16241279054)) (node (lf 120407194820755) (lf 53332287348761) (lf 3490135) (lf 120407194820755)) (node (lf 10773348927599370633250) (lf 139103053652125) (lf 10939990040) (lf 10773348927599370633250)) (node (lf 103366643826858) (lf 16980484331) (lf 12214337590) (lf 103366643826858)))) (node (node (node (lf 2617319431) (lf 614467) (lf 1108019114164240562) (lf 15369453626)) (node (lf 84022336846697872777953286) (lf 63228026200147) (lf 3440927) (lf 128657893703776)) (node (lf 1288047087694561294) (lf 136903761928345) (lf 3178861) (lf 1288047087694561294)) (node (lf 7315234829) (lf 133606435250403) (lf 10469531676) (lf 7315234829))) (node (node (lf 2885804043) (lf 1876173) (lf 16577880279) (lf 16643981376)) (node (lf 1253401) (lf 6241820755) (lf 3522871) (lf 138554169589866)) (node (lf 53330676293663) (lf 999919527894007962) (lf 3187075) (lf 53330676293663)) (node (lf 1089973376418857106) (lf 6913024071) (lf 10603749406) (lf 1089973376418857106))) (node (node (lf 1543675923) (lf 598025) (lf 1121530463204868280) (lf 16241942642)) (node (lf 50031738707979) (lf 1540279456911474710) (lf 3293509) (lf 50031738707979)) (node (lf 123156108132508) (lf 123709890977949) (lf 1597456) (lf 123156108132508)) (node (lf 35737953558553) (lf 1925227) (lf 1335374) (lf 35737953558553))) (node (node (lf 10182981059645553156114) (lf 893005) (lf 3293443) (lf 123159664394326)) (node (lf 120409073868947) (lf 66526963769369) (lf 3440987) (lf 120409073868947)) (node (lf 12282290311) (lf 15101321431) (lf 10201096216) (lf 12282290311)) (node (lf 1548349) (lf 876647) (lf 117659958689846) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 68723839311901) (lf 1933544) (lf 126456051843126)) (node (lf 30238247673875) (lf 647243) (lf 3195157) (lf 136353804124246)) (node (lf 1286173) (lf 123709622509769) (lf 3375457) (lf 1286173)) (node (lf 7046897705) (lf 1008928926708973726) (lf 123155503644696) (lf 7046897705))) (node (node (lf 4764917767) (lf 1728707) (lf 139104933028083) (lf 138550948364346)) (node (lf 118208171548823) (lf 102158438002440724053245970) (lf 3309863) (lf 15436914790)) (node (lf 999886538786652302) (lf 1558296054712647754) (lf 3309935) (lf 999886538786652302)) (node (lf 11409866894) (lf 860261) (lf 123155772080156) (lf 11409866894))) (node (node (lf 11476885643) (lf 56630687899719) (lf 9150697582724241866934) (lf 14362894422)) (node (lf 1269787) (lf 6241820693) (lf 3350935) (lf 1269787)) (node (lf 53328528777233) (lf 53332555816989) (lf 3441021) (lf 53328528777233)) (node (lf 1396146674501828630) (lf 1108013067185963206) (lf 15369224222) (lf 1396146674501828630))) (node (node (lf 5570256915) (lf 1663051) (lf 1711436585126035516) (lf 14362001486)) (node (lf 120407194837147) (lf 9076798002144061571270) (lf 3342667) (lf 120407194837147)) (node (lf 1368227) (lf 139103053766813) (lf 1875984) (lf 1368227)) (node (lf 16644513944) (lf 130307900334283) (lf 15435874339) (lf 16644513944)))) (node (node (node (lf 1204363) (lf 175926223011896) (lf 1666395641519816754) (lf 138550679928886)) (node (lf 47832447000599) (lf 5302181903) (lf 3490073) (lf 126458467762266)) (node (lf 121506840682637) (lf 119311441666201) (lf 3514795) (lf 121506840682637)) (node (lf 15772115115) (lf 123709958095064) (lf 136349643374616) (lf 15772115115))) (node (node (lf 11208417415) (lf 1646787) (lf 1135041812513980628) (lf 14362001472)) (node (lf 118208171532435) (lf 120410819158163) (lf 3162419) (lf 16913309820)) (node (lf 35736342749213) (lf 121510733373595) (lf 3539315) (lf 35736342749213)) (node (lf 92484965266054652776169490) (lf 1908965) (lf 133051376877596) (lf 92484965266054652776169490))) (node (node (lf 42333143965709) (lf 127008023060679) (lf 1693419988130136120) (lf 15033983072)) (node (lf 50029725442059) (lf 14295916693) (lf 3506497) (lf 50029725442059)) (node (lf 53330676293657) (lf 68725987057749) (lf 10469212176) (lf 53330676293657)) (node (lf 1107986675685277846) (lf 1108012517094375590) (lf 138549069316126) (lf 1107986675685277846))) (node (node (lf 10403111059) (lf 129207314784459) (lf 139104597278908) (lf 1876046)) (node (lf 120407060603019) (lf 9076798001593970114710) (lf 3359063) (lf 120407060603019)) (node (lf 368675) (lf 123709890863261) (lf 16912449552) (lf 368675)) (node (lf 1414163272302936090) (lf 129207784521898) (lf 16644333688) (lf 1414163272302936090)))) (node (node (node (lf 1597587) (lf 1441187618913452064) (lf 1108019665061036242) (lf 12482887738)) (node (lf 47830836371463) (lf 6510190609) (lf 3490077) (lf 15033213024)) (node (lf 17044242358287) (lf 136903762026649) (lf 3178857) (lf 17044242358287)) (node (lf 3020251149) (lf 123709823844512) (lf 100066027552796) (lf 3020251149))) (node (node (lf 1138699) (lf 1745097) (lf 16712130775) (lf 15435874368)) (node (lf 118209782210711) (lf 8043744303020015894674) (lf 3408183) (lf 138553901154406)) (node (lf 53328528793625) (lf 8191345281055680184474) (lf 3424633) (lf 53328528793625)) (node (lf 133603213598867) (lf 57731273482279) (lf 10940039198) (lf 133603213598867))) (node (node (lf 10671480971) (lf 1646665) (lf 1121531563521933528) (lf 15704342595)) (node (lf 50029859659787) (lf 1761367) (lf 3195205) (lf 50029859659787)) (node (lf 123705863954585) (lf 123709890978005) (lf 12482723856) (lf 123705863954585)) (node (lf 35737953558581) (lf 15638257865) (lf 1335360) (lf 35737953558581))) (node (node (lf 14161240211) (lf 1679437) (lf 3162371) (lf 16643981390)) (node (lf 102815008776331) (lf 66526426882073) (lf 3539287) (lf 102815008776331)) (node (lf 1867938) (lf 9298167940976811344076) (lf 100065759117336) (lf 1867938)) (node (lf 103366643826842) (lf 15906726093) (lf 12214362166) (lf 103366643826842)))) (node (node (node (lf 4764803079) (lf 680003) (lf 2007157) (lf 126456320278586)) (node (lf 87421443301523) (lf 63228026216531) (lf 3490079) (lf 133055940280416)) (node (lf 88521357615247) (lf 9150593986187843240136) (lf 3244397) (lf 88521357615247)) (node (lf 1400999) (lf 8634112179769926238370) (lf 13087506460) (lf 1400999))) (node (node (lf 5033287691) (lf 1876181) (lf 16577880247) (lf 16912449600)) (node (lf 84628054252200188107210772) (lf 7852433491) (lf 3359035) (lf 138555109113976)) (node (lf 18143888220177) (lf 1810525) (lf 3219847) (lf 18143888220177)) (node (lf 4094074931) (lf 6912794663) (lf 13087522846) (lf 4094074931))) (node (node (lf 1812111379) (lf 7047159881) (lf 2072701) (lf 16643981379)) (node (lf 85232590957988797898440714) (lf 1540279456911376406) (lf 3342661) (lf 85232590957988797898440714)) (node (lf 319523) (lf 139103053766869) (lf 638992) (lf 319523)) (node (lf 66524816023607) (lf 7315742795) (lf 14362632278) (lf 66524816023607))) (node (node (lf 116558434312338) (lf 7315628109) (lf 3326211) (lf 15369683030)) (node (lf 120409073868939) (lf 66526426767385) (lf 3490139) (lf 120409073868939)) (node (lf 15503646887) (lf 15101321375) (lf 13087473688) (lf 15503646887)) (node (lf 35738222026781) (lf 876623) (lf 119858981978166) (lf 35738222026781))))) (node (node (node (node (lf 1204359) (lf 139100906021021) (lf 1990771) (lf 128655075131446)) (node (lf 30238650343447) (lf 647239) (lf 3227925) (lf 138552827412566)) (node (lf 51129237069845) (lf 136904298930391) (lf 3408225) (lf 51129237069845)) (node (lf 1400875) (lf 1843297) (lf 15369175064) (lf 1400875))) (node (node (lf 10134610055) (lf 1859779) (lf 139104664576213) (lf 548928)) (node (lf 100615582834823) (lf 102158438020455122562727954) (lf 3244331) (lf 15705350250)) (node (lf 1318945) (lf 1558296054712647706) (lf 3359091) (lf 1318945)) (node (lf 1466419) (lf 893029) (lf 15369207836) (lf 1466419))) (node (node (lf 13624369291) (lf 56630687948871) (lf 2039929) (lf 14630469699)) (node (lf 32437673631771) (lf 14564368595) (lf 3375425) (lf 32437673631771)) (node (lf 53330676293661) (lf 68725718605909) (lf 3539325) (lf 53330676293661)) (node (lf 1396146674501730326) (lf 1108013067185963174) (lf 126454441230366) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 58829979623499) (lf 139104664527069) (lf 14630469710)) (node (lf 102814874558611) (lf 9076798002144061571222) (lf 3162451) (lf 102814874558611)) (node (lf 1400995) (lf 139103322218709) (lf 15435874320) (lf 1400995)) (node (lf 1531963) (lf 129758144512202) (lf 15436374118) (lf 1531963)))) (node (node (node (lf 1335435) (lf 1441187618913452064) (lf 1666395641519685682) (lf 12482773050)) (node (lf 47830836371475) (lf 6510207053) (lf 3522841) (lf 128657491050586)) (node (lf 121508719763613) (lf 136903762043033) (lf 3539297) (lf 121508719763613)) (node (lf 15771984011) (lf 1013431976714764448) (lf 138548666662936) (lf 15771984011))) (node (node (lf 13355901063) (lf 1679555) (lf 1135043461982748884) (lf 14630469696)) (node (lf 118209782145171) (lf 133605361377491) (lf 3277107) (lf 128658296356966)) (node (lf 53328528793629) (lf 122610245066955) (lf 3252619) (lf 53328528793629)) (node (lf 92487031301390908245950482) (lf 1941733) (lf 136349911810076) (lf 92487031301390908245950482))) (node (node (lf 112710479093899) (lf 127008023044231) (lf 1693419987324829752) (lf 1876163)) (node (lf 50031738724379) (lf 14832836821) (lf 3522881) (lf 50031738724379)) (node (lf 53330676293649) (lf 68725987057741) (lf 10603446288) (lf 53330676293649)) (node (lf 1107986675685179542) (lf 1908841) (lf 12214255651) (lf 1107986675685179542))) (node (node (lf 12013723795) (lf 129207314768011) (lf 139104060407996) (lf 15435874382)) (node (lf 120409073885339) (lf 1777753) (lf 3408215) (lf 120409073885339)) (node (lf 368681) (lf 139103322218653) (lf 85772107743256) (lf 368681)) (node (lf 1414162721943142426) (lf 1941613) (lf 16912769148) (lf 1414162721943142426)))) (node (node (node (lf 873787397950750854) (lf 1597507) (lf 1108019665061036210) (lf 119859250413626)) (node (lf 47832447049751) (lf 6510157841) (lf 3359007) (lf 15369764960)) (node (lf 1288047087694594070) (lf 136904298930377) (lf 3211625) (lf 1288047087694594070)) (node (lf 7315234859) (lf 1859683) (lf 102265050841116) (lf 7315234859))) (node (node (lf 2885787659) (lf 1876169) (lf 16712130743) (lf 15704342592)) (node (lf 118209782145159) (lf 8929188018558074372242) (lf 3424567) (lf 133056611369066)) (node (lf 35736342749201) (lf 999920078253867162) (lf 3449251) (lf 35736342749201)) (node (lf 837769598262853778) (lf 7047274567) (lf 100066161770526) (lf 837769598262853778))) (node (node (lf 10671480967) (lf 729161) (lf 1121531563521933496) (lf 15705071722)) (node (lf 50031738740763) (lf 48934106587159) (lf 3227973) (lf 50031738740763)) (node (lf 123705863938201) (lf 123709890977997) (lf 524304) (lf 123705863938201)) (node (lf 31339772813337) (lf 16712016073) (lf 1597603) (lf 31339772813337))) (node (node (lf 14161436819) (lf 7315497035) (lf 3227907) (lf 16912449614)) (node (lf 120407194820747) (lf 53332287332377) (lf 3359067) (lf 120407194820747)) (node (lf 1368103) (lf 8265136760400524181660) (lf 102264782405656) (lf 1368103)) (node (lf 103366643761306) (lf 16980484301) (lf 13087719478) (lf 103366643761306)))) (node (node (node (lf 1543626759) (lf 811075) (lf 68727597867123) (lf 128655343566906)) (node (lf 100615582834835) (lf 63227757748243) (lf 3522847) (lf 136354475212896)) (node (lf 999887088878043286) (lf 9150562459341049888920) (lf 3309933) (lf 999887088878043286)) (node (lf 1400975) (lf 8929260084949279064226) (lf 10469621788) (lf 1400975))) (node (node (lf 2885902347) (lf 1026937276964864194) (lf 16577781975) (lf 639043)) (node (lf 84628054252196339615170568) (lf 6241853525) (lf 3391803) (lf 84628054252196339615170568)) (node (lf 35736342732825) (lf 53332555817045) (lf 3375485) (lf 35736342732825)) (node (lf 93091568025198314593337364) (lf 135805324288227) (lf 10603839518) (lf 93091568025198314593337364))) (node (node (lf 1812127763) (lf 14564270279) (lf 1711436585663037532) (lf 16644595832)) (node (lf 87421711769747) (lf 1540278906820018198) (lf 3211591) (lf 87421711769747)) (node (lf 352291) (lf 121510733455517) (lf 14362001424) (lf 352291)) (node (lf 66524279136281) (lf 7315742763) (lf 14631067738) (lf 66524279136281))) (node (node (lf 116558702747794) (lf 14832738507) (lf 3449251) (lf 126458199326806)) (node (lf 6862900449933387776138) (lf 123709622509781) (lf 3539291) (lf 6862900449933387776138)) (node (lf 15503515783) (lf 14967070935) (lf 10201186328) (lf 15503515783)) (node (lf 68723839311931) (lf 843855) (lf 123157516910646) (lf 68723839311931))))) (node (node (node (node (lf 1335431) (lf 12685099164) (lf 64329148424243) (lf 133053121708086)) (node (lf 47830836387863) (lf 647183) (lf 3277079) (lf 123159932829786)) (node (lf 85837127663781805736280084) (lf 123709622509721) (lf 3440993) (lf 85837127663781805736280084)) (node (lf 10994736873683535806474) (lf 1585320401323098144) (lf 126454038577176) (lf 10994736873683535806474))) (node (node (lf 11208351879) (lf 630857) (lf 1135043461982863588) (lf 1597504)) (node (lf 118209782161559) (lf 120410953392339) (lf 3309867) (lf 16242221170)) (node (lf 18144022470681) (lf 1558296054712582170) (lf 3391859) (lf 18144022470681)) (node (lf 32439284441139) (lf 958565) (lf 126454307012636) (lf 32439284441139))) (node (node (lf 13624500363) (lf 47834057990151) (lf 1693419988130267224) (lf 14631329882)) (node (lf 50029859676187) (lf 14832804051) (lf 3408193) (lf 50029859676187)) (node (lf 35736342700049) (lf 68725718605901) (lf 3383707) (lf 35736342700049)) (node (lf 828762948696850582) (lf 1044962122311188646) (lf 128653464518686) (lf 828762948696850582))) (node (node (lf 10134659219) (lf 58829979639883) (lf 139104597410012) (lf 15033172046)) (node (lf 120407060603027) (lf 9076770979996205891734) (lf 3277139) (lf 120407060603027)) (node (lf 1466531) (lf 123709890928797) (lf 15704342544) (lf 1466531)) (node (lf 1414163272303001642) (lf 129758144512170) (lf 15704809578) (lf 1414163272303001642)))) (node (node (node (lf 1597579) (lf 175926223011872) (lf 1666395090623021106) (lf 12482797626)) (node (lf 47832446984211) (lf 6510207049) (lf 3244315) (lf 136354072559706)) (node (lf 8117288054694580748428) (lf 136904298930389) (lf 3162467) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 123709958095008) (lf 86871887822876) (lf 129205167022219))) (node (node (lf 13356032135) (lf 1745091) (lf 16712130803) (lf 15033172032)) (node (lf 100615985488007) (lf 120410953375891) (lf 3391797) (lf 133056342933606)) (node (lf 18144022437905) (lf 120410684874907) (lf 3375481) (lf 18144022437905)) (node (lf 102816619585683) (lf 2007269) (lf 138548935098396) (lf 102816619585683))) (node (node (lf 1171471) (lf 963880284776317062) (lf 136905775456473) (lf 15435874371)) (node (lf 32437673615379) (lf 16443449557) (lf 3547567) (lf 32437673615379)) (node (lf 88521357631641) (lf 68725987057693) (lf 1335312) (lf 88521357631641)) (node (lf 1107986125593821334) (lf 13282128667113555558440) (lf 12215148598) (lf 1107986125593821334))) (node (node (lf 14161207443) (lf 981896882577490058) (lf 2023647) (lf 15704342606)) (node (lf 102815008776339) (lf 66526963769431) (lf 3424599) (lf 102815008776339)) (node (lf 434221) (lf 139103053717661) (lf 86871619387416) (lf 434221)) (node (lf 103916399583387) (lf 13429720636300764741676) (lf 102266795671606) (lf 103916399583387)))) (node (node (node (lf 1006706695) (lf 581699) (lf 1108019665060905138) (lf 123157785346106)) (node (lf 47832446984199) (lf 1728595) (lf 3408159) (lf 126458870415456)) (node (lf 1288047087694594062) (lf 123709622395033) (lf 3309929) (lf 1288047087694594062)) (node (lf 7315365933) (lf 106993846205060452603936802) (lf 10469507100) (lf 7315365933))) (node (node (lf 1812062219) (lf 1745101) (lf 16577880295) (lf 16241279040)) (node (lf 7896026202252887867526) (lf 8929206032956583854226) (lf 3506487) (lf 136355146301546)) (node (lf 53328528793617) (lf 999920078253801626) (lf 3539321) (lf 53328528793617)) (node (lf 1089971177395601554) (lf 7047274535) (lf 10603724830) (lf 1089971177395601554))) (node (node (lf 86871016292486) (lf 860233) (lf 1121531563521802424) (lf 16241279043)) (node (lf 50031738707987) (lf 1540279456911474758) (lf 3260741) (lf 50031738707987)) (node (lf 88521290514584) (lf 139103322218715) (lf 548880) (lf 88521290514584)) (node (lf 35737953558569) (lf 1117020816129425608) (lf 639011) (lf 35737953558569))) (node (node (lf 29139004497941) (lf 761933) (lf 3260675) (lf 119861129461846)) (node (lf 120409073901723) (lf 66526963769417) (lf 3391835) (lf 120409073901723)) (node (lf 10847144904496058220550) (lf 15101321435) (lf 10201071640) (lf 10847144904496058220550)) (node (lf 102816283967642) (lf 1135037413930598604) (lf 12214452278) (lf 102816283967642)))) (node (node (node (lf 4764852231) (lf 1630403) (lf 68727597867093) (lf 133053390143546)) (node (lf 87421443301511) (lf 63228026183699) (lf 3227941) (lf 138553498501216)) (node (lf 999887088878043278) (lf 9150593986187708924056) (lf 3342701) (lf 999887088878043278)) (node (lf 1368207) (lf 8929278099347788546210) (lf 117658213859356) (lf 1368207))) (node (node (lf 5033385995) (lf 1630279) (lf 16577781943) (lf 1597518)) (node (lf 84628054252200188107210760) (lf 7852466261) (lf 3506491) (lf 84628054252200188107210760)) (node (lf 53328528777241) (lf 53332555817037) (lf 3391869) (lf 53328528777241)) (node (lf 1499191) (lf 135805324288199) (lf 117658348077086) (lf 1499191))) (node (node (lf 3422740499) (lf 15638012103) (lf 1711436585663037500) (lf 16912449603)) (node (lf 87421711769739) (lf 122610110882003) (lf 3342663) (lf 87421711769739)) (node (lf 417827) (lf 139103053766861) (lf 14630469648) (lf 417827)) (node (lf 66524816023577) (lf 59930565173323) (lf 15033172003) (lf 66524816023577))) (node (node (lf 1237015) (lf 15906480331) (lf 3514795) (lf 128657222615126)) (node (lf 8043492070650799079562) (lf 136903762043093) (lf 3244381) (lf 8043492070650799079562)) (node (lf 1035927981061849222) (lf 14967070879) (lf 117657945423896) (lf 1035927981061849222)) (node (lf 33539064504349) (lf 201217742258254) (lf 12214640694) (lf 33539064504349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131424ac5470929 0x161a35fc1150d7b 0x151c26246c185f2 0x1b1606a81148d87) (w 0x1a5a266c4810999 0x132a360c6b10d82 0x1b1e24d821108fe 0x14ca364c0c303e5)) (q (w 0x1b3626486cb8a6a 0x8f2367c3990785 0x14d4283430b8616 0x140a299c5330da3) (w 0x151c29746d3892a 0x12ee2a384ba8dab 0x112c36bc6cd0421 0x1b5636a84b08db3))) (q (q (w 0x1b6e110822507c9 0x68a24ec4810939 0x25436246dd8316 0x1b8606a81168dbf) (w 0x1b8e09c81350ac1 0x6ce0b381b30029 0x48a255c5390955 0x76c0e046e58166)) (q (w 0x1b260fc86c88dcf 0x79c374c4bb0989 0x1bae09c81fd041a 0x100a376c4990231) (w 0x14b424246ef87e2 0x1bc61bb838e890b 0x8a427f852d09a9 0x5ec1e2435186a2)))) (q (q (q (w 0x13fe220847089ab 0x1bce10786bd0231 0x141237ac3170721 0x114a37bc53f0a82) (w 0x10f423846f987aa 0x190c2ed80148df7 0x198402980148dfb 0x142c28446ff8bda)) (q (w 0x12d2380c4cb0a13 0x1504263447d88fa 0x1c1610787038a7e 0x140c383c54709e9) (w 0x1c2e23f84be8e13 0x125c25ec5410979 0x1c2e38584fa8e1b 0x177632385dd0029))) (q (q (w 0x52387c7070a79 0x52388c5ed0cc2 0x522e9c6270ba6 0x522f0c5e10c96) (w 0x8f22e8c6110ba2 0xc2a389c36906ca 0xd5c37843018602 0x3c00980fc8617)) (q (w 0x884111833081fb 0x12c62a384b08e2b 0x131238bc6cd0895 0x11040e547198962) (w 0x1c760d281e88e37 0x71438fc47f096d 0xebc23347218936 0x14d42774723875a))))) (q (q (q (q (w 0xb6c393c4990e4b 0x13ae2a384ea8e53 0x173c00a472b8a5e 0x5ec0e745cf8bea) (w 0x1cbe1af823c8e5b 0x126a29fc5410a7d 0x76c34e447f88fe 0x5ca24dc5fd0c5e)) (q (w 0x8a22edc67b0bb6 0xebc234473189a2 0x17b40b94733875a 0x10ec23845ed8d56) (w 0x1cd603783348d57 0x11c239bc053023d 0xebc20a473986f2 0x1cf6380820e8e77))) (q (q (w 0x73a39fc2af05c9 0x17723a0c16302ce 0x1d0e07b80f301de 0x3cc3a2c0530245) (w 0x87c11182ea8e8f 0xfa60c583e88e93 0x13da3a5c39907cd 0x14ec241474d8a82)) (q (w 0x12d429a86ec8907 0x1bb63948118896b 0x16f23a7c17b0791 0x171a3a8c5c507fa) (w 0x16ba3a9c5bd07f6 0x169a3aac1fd03f6 0x523abc61b03f6 0x1d0622087490e82)))) (q (q (q (w 0x1d6633183fd0cf9 0x176631f85d90029 0x1d6e1d483af0825 0x186c2e280c50b4d) (w 0xeac1d784548ebb 0x1a7c1a4868688ab 0x151c292475f8b46 0x151e0a7811c8a4b)) (q (w 0x1c0c10647618146 0xfda3b2c4610ec7 0x10e435743f7875a 0x10dc3404767887a) (w 0x7a23b3c7670cfa 0x11ca3b4c20d0dd2 0x150429344738a72 0x1dae292852e8a4f))) (q (q (w 0x48a3b6c3ed0805 0x1cd623780f10e6a 0x11323b7c41d0819 0x68a3b8c1c50daa) (w 0x5940d141918322 0x6460c8877382c6 0x1dd60ec81db0b15 0x13023bbc6e903d5)) (q (w 0x107423044818902 0x198c21986728983 0x5a41d4839c8ef3 0x1df625d853c8ef7) (w 0x1dfe021804507d5 0x68a3c0c3f107cd 0x119a3c1c175030a 0x6a4207478587e2)))))) (q (q (q (q (q (w 0x10c4217839c8f0f 0x1cbe1ad872e8f13 0x1c6610687190385 0x5fa3c5c0f90669) (w 0x7a23c6c1a30056 0xb44236478f8352 0x88411183388f23 0x139629c84e48f27)) (q (w 0x106c225479589a2 0x138629c84e08f2f 0xe2a3ccc41d0ce9 0x77431c479b858a) (w 0x1e7e1aa823c8f3b 0x100a3d0c2010b2d 0xc0c11e43d787ae 0x5441c747a385fa))) (q (q (w 0x1e9e18a823c8f4b 0x1e7a215c42b08a5 0xbcc225435386a6 0x68a3d4c41d0f3f) (w 0x15c400a47ab831a 0x11cc26845718af6 0x7da239c2290002 0xb3c23344d18362)) (q (w 0xe6e1d4839a8f5b 0x73a39ec73d070d 0x104a3d7c1b10876 0xd5c23547b185a2) (w 0x1b4e36983868f67 0x1ed619c827d0669 0x10623dbc0870229 0x150424b47b98362)))) (q (q (q (w 0x10e421e839c8f77 0xcc40228270873b 0x12d40e14045866a 0x1ef6101820c896b) (w 0x17e238bc7170419 0xdfc1c085fb0536 0x1b143dd84f68f7f 0x8f227bc0d5064e)) (q (w 0x842188c3170622 0xc3c3d347bb83be 0x1e9e0628114861f 0xe1a3e0c341064d) (w 0x1f0e19287098e12 0x9a423d84c309c5 0x1c7c27847c58002 0x13bc36883868e3f))) (q (q (w 0xb64393811889df 0x25439481148da3 0x136e26d82288e53 0x118a3e3c43908e1) (w 0x52c10687038e06 0x142c27847c983fa 0x48c0a980b689e3 0x13343de40b7823e)) (q (w 0x133c25c47bd8a1a 0xb8c01682e48973 0x1f2e10081e8805b 0xb8a3e6c2ed0715) (w 0xe1a3e7c02d04a2 0xc141c547d185da 0x1f5604a81148fa7 0xf0c1e2802f049d))))) (q (q (q (q (w 0x1f5e1e88452805f 0xc7a3ecc0d5064d 0xc7e17182eb014e 0x104a26cc4d90451) (w 0x1e5411447db885a 0x1f761e684028f2b 0x13d227dc50b09f5 0x2540e144f58d86)) (q (w 0x1f7e1ad84668d87 0x9ba3dec7bd070d 0x1f861f383e5008e 0x11343f1c6cd0419) (w 0x10941b284668fcb 0xe3c166839086cb 0xf3422347e788de 0x1fae21b84708fd3))) (q (q (w 0x45a3f6c1df0e2d 0x8943bd47ef80a2 0x1a6034807c8ef7 0x6e203ec1690735) (w 0x88c15941b982ce 0xe6e1d784288567 0x93a1cfc169073d 0x59c0db424f843e)) (q (w 0xade11182b6836f 0xad2137c22104dd 0x58c0bf42b58446 0x94610f825082ff) (w 0x6d2213c3af084d 0xebc21641b582ce 0x9c611082708853 0x1e22216c43f0e9d)))) (q (q (q (w 0x10ec3dc474f82d2 0xe760b4839c8f13 0x1f4a3dcc4310fad 0x5740c347d386f2) (w 0xf3e1d183ce830f 0x6b2134c21904d1 0x57c0d541ad82be 0xfbe1d283ee8357)) (q (w 0xa82152c21b0549 0x86c15142a18436 0x5de0ad81768547 0xe5a124c2170491) (w 0x14c3d5439782c2 0x1dce3b9878c8f57 0x23c6c2190f89 0x11ec000447988f2))) (q (q (w 0x11d623a800088f7 0x5c2000c4770001 0x12bc0de4171893e 0x11de2698228837b) (w 0xffa114c4d70451 0x150424843ff8a46 0x6f62a081bc8923 0x122a244c5350911)) (q (w 0x142c249448b8a16 0x1236267848c8927 0x128224fc5390a1d 0x14ec23b44a18a72) (w 0x11d6296847488ef 0x20b8c52d02e1 0x148411440018a42 0x11e628084788453))))))) (q (q (q (q (q (q (w 0x12a2257c50109b1 0x130c23d44a98986 0x58e0b1801488f7 0x520b4c1690029) (w 0x59c00a416582ca 0x130e2d9801482cf 0x52267c5e50029 0x164400a44d38bd2)) (q (w 0x13662f5801489af 0x52280c5e70029 0x1c0b940158a9e 0x360068172800f) (w 0x5ca008c01102e5 0x8741cb41738baa 0x89403e43978742 0xe7e1d4839e80fb))) (q (q (w 0xe721d0c2250e9d 0x8940b4439d844a 0x5ce326817282d3 0x133a261c5bb0985) (w 0x196426944cf8ca2 0x135e2cd84d689a7 0x140226cc65d09b1 0x156400a45018caa)) (q (w 0x142e06687ca802b 0x143e006800702cd 0xb62290c1fb0419 0xf5a291c44b0e56) (w 0xb1c3d8452d87ea 0x105416484188a6b 0xfde1fb84028a73 0x464049808d08f5)))) (q (q (q (w 0x2bc05481688a77 0x43c033807a8a83 0x1b342264067823a 0x1ee20183cd0422) (w 0x1172087c297082d 0x1c3c192454f87da 0x148e04585228b23 0x11822d9c43108e1)) (q (w 0x164610080cd0b22 0xc8c20483df08b9 0x101c19243df8a7e 0x11aa2eac4610a16) (w 0x1c1423045e58592 0x179e20e83490406 0x77429145e98282 0x17ae04382d88a47))) (q (q (w 0x1472326c43f08e1 0x102232cc3ef095e 0x112a382c2d70772 0x1eea203c1c3080e) (w 0x1d3e24a870f898a 0x115a2c8c3490b21 0x175222bc1d10836 0xc922eac349019a)) (q (w 0x1e123d8c0c70692 0x6940f947c58736 0x1fc601482ea8f97 0x13e436587dd088d) (w 0x14441a284ae8fbb 0xa2412083970646 0x13ac29282d70812 0xf341d884470a5e))))) (q (q (q (q (w 0xfcc3ee840307ae 0xa6c20e827307b2 0x119e1cd84668fbb 0x1cf23f9c27d07c9) (w 0x1e5415147f5828a 0x1c9414282d68547 0xa0c19144f989f2 0xe0423844f989f2)) (q (w 0x60e0c183ce8f2b 0xb923fbc29b09f1 0x8f23fcc3810146 0x1eb21b7c36f06e2) (w 0x1fee23387ad859a 0xada3fec14b0419 0x1ffe17482e300de 0x1174230819707dd))) (q (q (w 0x200e1e983c29003 0xf5a402c24b087a 0xf343b64807887a 0xc923b6c44708ba) (w 0xe644024809852e 0x203612f84029017 0x104a407c39907c9 0xaa621c84250552)) (q (w 0xb5c16d80610549 0x111c0c1844a9023 0x102403282a08307 0x9ac1f242a18816) (w 0x1bdc1c3426b87e6 0xe1a40ac4611027 0x11c240bc20d0e02 0x1474400481986fa)))) (q (q (q (w 0x97c1e2481b895e 0x7ec3fa425f8796 0x203c13e87e08feb 0x6dc0fb480f8732) (w 0x207e40682e2903b 0x207c410c2610ddd 0x3a40fa481f87e2 0x209626282109047)) (q (w 0x1b3a2a7c54f0805 0x92c3ff46cf886e 0xfda413c233087a 0x1db21fbc23107a6) (w 0x119a3b6c53f0d96 0x9c419b43f587ea 0x11415a800b00e6 0xc0e181838a88cf))) (q (q (w 0x1bbc3f083d30ef5 0xfc403d47e187e2 0xd841ae823c9053 0x5c4252818686bb) (w 0x6e60dc81ce86c3 0xb72415c3f30805 0x8f2046c29d011a 0xba14ec30905fe)) (q (w 0x8f2416c3c304ba 0x10aa189c3190626 0xf4421887b905a2 0x8cc1ea842a8633) (w 0x10ae415829c87ab 0x83a3dcc1fd0419 0xf341e1482f83fa 0x20ce0d781ce9063)))))) (q (q (q (q (q (w 0xc3a41ac1fd0e79 0x6c40f948379056 0xd0429e854e9073 0x175610085d48a9f) (w 0x1e3426f82270491 0x8c01f805d08f6 0xb6416b8323064a 0x1cc42708268807f)) (q (w 0x116620d8458844f 0xb6416b80230491 0xfe14d803e8493 0x141a26fc7e90a9d) (w 0x13861c385050eda 0xfc441087ad0635 0x137e29784de8a9f 0x137c27585250e09))) (q (q (w 0xe1a382c29b083a 0x11dc26e45338a66 0x1376119837488ef 0x8f23b6c0950231) (w 0x1fa61f888210f5a 0xc6e11882370635 0x140c2758707007d 0x6a438c483b870e)) (q (w 0x8dc1fa471983fa 0xfd614d82d8846f 0x1c5a41ec29b05ad 0x6cc0f9483f883a) (w 0x21c14d86d09083 0x210e054811c8da3 0x1b660a381df0db1 0x1f12217c42f08e1)))) (q (q (q (w 0x1d415a47c58e26 0x10d621a8470856b 0x117240ac34f1029 0x33419248459026) (w 0x212614885f6908f 0x212e30283fb0bed 0xd0441a484d84da 0x1ef61a787bc906b)) (q (w 0x213e101834f0e79 0x1822428c2910aa1 0x21242a8485383be 0x21560c581f69093) (w 0x7da381c703105d 0x77c40b418f831e 0x1ddc417485785f2 0xd9c11e485983fa))) (q (q (w 0x342e7436786d6 0x17f242dc6010022 0xd1423b485d9092 0x13ac01f8249068e) (w 0x102201fc29b0e0e 0x21442fe4249883a 0x15ca18ac315068b 0xa442fe83170db2)) (q (w 0x107417685f10aa2 0x1bbc30583150c12 0xfec30286cf0c0e 0x98412e83fd0c06) (w 0xd0427043158bee 0x1c42d4317883a 0x11de09b8550868f 0x1efc2fb84f90bf1))))) (q (q (q (q (w 0xc5c23b85b50702 0xe5441844778682 0x149c2978409088e 0x21c16c84ed09d6) (w 0x1f7430183110ae6 0x17dc2da829b07fa 0x17f41bc837b0bf2 0x17d4304841d08ee)) (q (w 0xbb42ff85f30c02 0x11de237884b062a 0x20ac1fe83d10c05 0x18042fa830f0bee) (w 0x17e41e8842a89c3 0x17d41fe87f70c06 0xd042fb82ed0c02 0x212c23b84e10bfa))) (q (q (w 0xddc1a2442b8c0e 0x10ae21585fb0bee 0x180418a87c510b9 0x11de1f887ad0bea) (w 0x11443bd87f30f09 0x1fa423b845187a2 0x10ac30586ef07e2 0x10ae42586010bea)) (q (w 0x1bbc1f884510fd1 0x100c227847088a3 0xd043fb85f6889f 0xc3c14e85fd0bf2) (w 0x1144305844f07e6 0x212c17686010bea 0xfa227c42b0c0e 0x137c1a087050fee)))) (q (q (q (w 0x5242a8403f883a 0x17e4180857308a3 0x1b2c2238257007e 0xd0418b845d0a86) (w 0x17342f986010bea 0xfe20e82ed0bfe 0x20f419182890bed 0x117429e84eb0e0e)) (q (w 0x1442fb43018536 0x15442da86d1062f 0xc041a4859302a2 0xe3c2b985f9024a) (w 0xfc2fe83110f46 0x8f430582cd083a 0x17d41f683f307e2 0xf6418a82ed0c02))) (q (q (w 0xfe21586071096 0x17f42c987a50b69 0xcec1a0834901a6 0x98c23c83230652) (w 0xe5c02f83e50a22 0x10242068023072a 0x17cc14d883d05b2 0x17c2069c3d90b9a)) (q (w 0xc1c09285730f76 0xcec1a085fd071e 0xc403c80bc8603 0x5c403f85d503c2) (w 0x6ec175881b0356 0x102c14b829f0532 0x12ac24283970812 0x200428c851b093e)))))))) (q (q (q (q (q (q (q (w 0x1e8c18382730ae6 0x17342f986010bea 0x11740cb82ed0bfe 0x1542018c41d08c2) (w 0x102414c881b052a 0x200428c849f072e 0x117401885fd04f2 0x34c2fc88070602)) (q (w 0x13ac38385250a7e 0x14c4266848d0902 0x107422385370a5e 0xf6417685ff0be6) (w 0xf3421586071096 0xfc1eb83b10806 0xc54300844f0c12 0x153c40384708063))) (q (q (w 0x182c3f482370e26 0x113c304803f0062 0x212c18a86010bea 0xff42fb40318856) (w 0x30c0f5403f8c06 0xb3416281fd066a 0x6140c5823d0bde 0x11c41de83e704d6)) (q (w 0xc5430085f50be2 0x120420083fd0c06 0xbb420e84470a6e 0x1cbc11b40bd879a) (w 0xc440ab40d38fd2 0x217439a80e70fce 0xf1c0cf817d0b9e 0xcd442683e3105a)))) (q (q (q (w 0x8f416682c50662 0x180c05e840307e6 0x182c215860707fa 0xc42fd844501a6) (w 0x17d430083151096 0x180c2d986090df6 0xc621585f707fa 0x2f616782c50825)) (q (w 0x8f41f9819b0e95 0x10dc1cc83cb017a 0x18042fa8031007e 0x20ea018c84b062a) (w 0x62c0fa40d38682 0x2f61cc80bc82af 0x5c6078809b0245 0x17f20cbc17f0345))) (q (q (w 0x10dc05e41ab871e 0x6ee1ee845e817b 0xd120f0c0870dd9 0x18042fa83d1106e) (w 0xff430183fb0c0a 0xefc20142738bee 0x17dc1fe860308e2 0x1c12742998062)) (q (w 0xc54300829905c2 0x1b642a840318062 0x15cc303841d0be2 0x8f4188860b017a) (w 0x17f401883f307e2 0x180c13986091092 0x17dc1fd83fd0c0a 0xbb430085f5062a))))) (q (q (q (q (w 0x3cc07785ce8063 0xf9c13f826e817b 0x18041a3427387d6 0xa7e01883908533) (w 0x1c40f842cf88de 0xb241cd407183ea 0x50c2c742e18822 0xc5639783348603)) (q (w 0xf2c1e681750ee1 0x1dac20443318786 0x8f41668334868b 0xef63bb820e868f) (w 0x10621dfc06d02cd 0x97412841b5836a 0xabc12ec2eb05ca 0x10460c4881c87c7))) (q (q (w 0x7321a3c7b5068d 0x58c0d1442b82f6 0x2c4090444f82ca 0x1216055811c88ef) (w 0x127e2bf80ab0ae1 0x11ac234828106e9 0x10360d4840c88d7 0x122255c1a90381)) (q (w 0x115c23040498216 0x9c01483ca8217 0xb941258346804f 0x48a014c74905d6) (w 0x1bf2037c0f100de 0xc52175c0af0152 0x1e4c119835b0bca 0xd1e1e883c4862b)))) (q (q (q (w 0x9fe1f3827f07d5 0x18bc2db81370aa9 0x16f4062859c86b7 0x25425a43c58c26) (w 0x3400384d287a3 0x1c2e844578d4e 0x48225ac619001a 0x138604f84df80aa)) (q (w 0x130a25ac0110969 0x442e18007001a 0x442e944f98b86 0x14663188007001a) (w 0x10a620a85390851 0x164228dc0550ba5 0x14c28d4531883a 0x112e299844a8a37))) (q (q (w 0x14ce07780f30ba5 0xe6a127c25f049d 0xa44309425f8f22 0x109a1cdc5530c2e) (w 0xd0c2d7425f84be 0xbe42c044278682 0x37424245438d1e 0x16463d183908a9f)) (q (w 0x1212158c2b104b9 0x52242c38101de 0x9c22e1c05500a6 0x48a138c3390f6a) (w 0xe0419cc0b100aa 0x175605987408b9b 0x17962208179039d 0x159a2ffc3410f85)))))) (q (q (q (q (q (w 0xa442af46cf8522 0x1bb614885688db3 0xd3c34847058ce6 0x1992213c4270b42) (w 0x1e64338474b8522 0x13be27783f48ed7 0x9ca250c4a10a25 0x106c08745138316)) (q (w 0x1d7e213875e821f 0x9423bbc0ed0669 0x1e4615b87ff000a 0x148a014c37d0051) (w 0xbcc2b9452385e6 0xdec1c847998c12 0xbbc17985828f4b 0x162c178869c8f6b))) (q (q (w 0xbe42bf47bb8f6a 0x1eec34187bf8cf2 0x15f417886628f77 0x1f763a086fc8f8b) (w 0xe423f3c2910b79 0xff435643118622 0x48c0d081f68fe7 0x2a40d781cb08de)) (q (w 0x138e25484e28343 0x1b8c2a6814d0b81 0x1fde1ac86f08dc7 0x11b2188c36b0621) (w 0x8941cf47ff840e 0xe861d483a0873f 0xbaa1cec3a90739 0xe0437242eb8166)))) (q (q (q (w 0xd6e371835a8dcb 0x1f7a371c7b50f7d 0xdfc0b84425884a 0x143e008850e82e3) (w 0x1792037c37f00dd 0x8d41ea45e5816a 0x11638a804487ab 0xa8a3dac75b0fb5)) (q (w 0x86411342a38436 0xc5611d8314844f 0xc7a3dfc145109d 0x8ac3f0431f8882) (w 0x119e38a84668fb7 0xf941f3804704dd 0x143e0b9850e808f 0x1f6a208c00b0821))) (q (q (w 0x52c42b47db8462 0x12d630c84b48fbf 0x6e2012c0250fe1 0x80c3b2461982f2) (w 0x1fc619d83348fc3 0x200633a82910ad5 0x201e2a582910b39 0x11a40dc2910ac9)) (q (w 0x20b611c882b875a 0x94417448318752 0xba606e884284a3 0x47241bc2910ce5) (w 0x10fc215483b8142 0x210e10084c08857 0x1362424c011089d 0x1aa4003800d0022))))) (q (q (q (q (w 0x93e12783ca8d53 0x1bf417583810e91 0xfd433c484d8012 0x170234dc69b0d0e) (w 0x1c6a3f3c54d0fce 0xdac3d1471b814e 0x340088168909f 0x58a428c3a9000e)) (q (w 0x1e642fc48578022 0x10e4156802c8f33 0x216e21d8416805b 0xfd212fc25f08d1) (w 0x9341e4446985e6 0x5ec0e4485f80fa 0xa5c3f84861887e 0xc94087846090c7))) (q (q (w 0xe1c37b84c0821f 0x219621c88188def 0x774179808b0ee1 0x219e0d481c28ee3) (w 0x15c2434c1510721 0x1c2c2800d0022 0x1c280486b8b0a 0x21b63528011001a)) (q (w 0x21be008800702c9 0x1992214c8510851 0x1c2ec487186fa 0x21ce3358011001a) (w 0x21d630e83f90c35 0x21de1d583ad0805 0x21dc0064879800e 0x19541fc84ce90f7)))) (q (q (q (w 0x99c27b487d8026 0x254042857e89ef 0x4400385e090ff 0x3542c74881801a) (w 0x21c2fc4883819a 0x522fcc87f0ae6 0x1a544404885801a 0x4400384ce9103)) (q (w 0x115a443c6a3001a 0x4c410644578022 0xf40c3488983b2 0x1032445c1e703d2) (w 0x147c1f7440d8536 0x114a254c1870952 0x1ed21d7c3af0756 0x114e1128223045e))) (q (q (w 0x1bd228fc1b110b5 0x14741f747b582a6 0x147626687fc87df 0x1ff242dc34b095d) (w 0xd2c26d47fd83be 0x9b41f5488d869a 0x216e1a6885a911f 0x1bf2448c02102ed)) (q (w 0x9c127489381ca 0x22561fc867c804f 0x5de0bb84a1079d 0xace20c85390565) (w 0xa8a250c8950cfd 0x1d3408742a384aa 0x12ec3c7410f8a7e 0x1b544334539898a))))))) (q (q (q (q (q (q (w 0x22561a084608dab 0xd54187c30f0721 0xdac18743558de2 0xcbc1f5430f871e) (w 0x225e2fc85be865f 0x22661a080d5021d 0x226242cc18510b1 0x1bf244cc0d50e3a)) (q (w 0x1f6c389409d813a 0x1ed61bd87b48e27 0x16ae2d5841d0b5d 0x1ade35b83fb0ce5) (w 0x18d23edc1db0419 0x164a44dc62907f6 0xbbc41b489d83b6 0x227e0288672906f))) (q (q (w 0x228626783f90a01 0x36a411c1891045 0xb7206dc475091e 0x1952247c2170436) (w 0xe1a451c63f07f6 0x20dc2b448a585de 0xd043a5483785de 0x214c2b9474b870e)) (q (w 0x1e742bb48538eea 0xfec2c447758eea 0x17e4045856e8f3b 0xfec28048a785a6) (w 0x5cc006886e9153 0x4400680fe90df 0x22ae393876c81ff 0xf9a353c6a708ad)))) (q (q (q (w 0x1ea456c85110de 0x58c0e448af85de 0x8ec1ba87228393 0xd042af423b8472) (w 0x3fc0fb48b18ad6 0x76c40b40ff90de 0x3342ce481785de 0xe8c22348b38cca)) (q (w 0xd043e848b5874e 0x89410f83c28fa3 0x224e07488928787 0x221207fc50f01fd) (w 0x722442c0070022 0x11bc01341c982ce 0x5140a6854a804f 0x76c177844c916f))) (q (q (w 0x3442882729173 0x16b245dc37f10de 0x76c339489d913a 0x4426b48bd8bee) (w 0x103a45fc00d000e 0x11e2460c1a90536 0x23206bc0d701b2 0xcfc113878d0486)) (q (w 0xa6c1928329067a 0x3660628116811b 0x4b609681370a95 0x10a209bc50f0565) (w 0x1532113c46f0a1e 0x21ba096c12d0602 0x2144121c273105a 0xca609485a28603))))) (q (q (q (q (w 0xcf609c81330aed 0xcfe09c814b0add 0x4de0088851026d 0x4400680070bb9) (w 0x15f417c86728853 0x10a634484288f1b 0xa442b482f90a91 0x2212416c3870f1a)) (q (w 0xd0433a45638ac6 0x163417c86ba910b 0x16741a786749187 0xe1c1a08800918b) (w 0x20b41a088c2918f 0xbc42c348c3918e 0x89e11384569193 0x19941a086d30d89))) (q (q (w 0x34c35744578c26 0x1a2c35985e30c9e 0x7cc18a82b481a7 0xad607683630eee) (w 0x22c434885430e95 0x115a18ac82d1186 0x215a22bc6750f1a 0x150e0068173000e)) (q (w 0xb9406082cb00d1 0x1682034c0a70e36 0x22fa060c7a70d8a 0x37c08e42cb8b4a) (w 0xb61be802c8b4b 0x2132369c1bf114d 0xe7442f474b801e 0x68607781a08eef)))) (q (q (q (w 0xa232cc3a50cb1 0x81415a4029887a 0x1a62208068856b 0x13523a5c0130e95) (w 0x5143de44d5887e 0x2bc05481648f7b 0x195c41e8640905b 0xff43334657842e)) (q (w 0x1d3429383de909b 0x49e09387a687bf 0x340088163049d 0x1a2a42bc173000e) (w 0x1a5a42fc5a7019a 0xbcc2c3484d909a 0xfe435948a78cfa 0xfe435748b18d72))) (q (q (w 0xff433a46b58d6a 0x117c1a785aa917f 0xff42b248c388c6 0x22fc35948cb80a2) (w 0x158419485c0917f 0xbbc342412d825a 0xd041c343298d3e 0x169c1fc85a88d0b)) (q (w 0x1a2c1fc868c919b 0x87c117831e919f 0x23461a0868a863f 0x234e10080c503d1) (w 0x19b2421c3491085 0x19ba46ac3f907f6 0xc7a3f9c8d50fe6 0x1cfa18fc22b0446)))))) (q (q (q (q (q (w 0xcfc2db473f815a 0x5242aa433f867a 0x2a40d081c68293 0x5342e141a1835e) (w 0x52c2b841c78a36 0x2840e381208a37 0x29c3ee48d5824a 0xd0440988948fbb)) (q (w 0x7cc0d781649027 0x29c04e41f383ea 0x3bc07084d6813b 0x5260a48576912b) (w 0x15da46bc1251076 0x4842cb80a1027e 0x4fe020812501be 0xbbc2ed844105c9))) (q (q (w 0xbac3a042e585da 0x2742b842eb81e2 0x2842b6409d80d6 0x634447474181be) (w 0x1f763ee857091b3 0x6be0c581af03ed 0x1f740e480b903c5 0x7261698441063e)) (q (w 0x1f7631481390b79 0x171631981390b89 0x130a46dc20503e5 0x146a46ec5d30272) (w 0x1b9228dc5d311aa 0xd0c46646e580a6 0x20ee0a7883a91ab 0x94246fc2450ce1)))) (q (q (q (w 0x8ce15b8233058a 0x94631983f90c69 0xa2433783f90cd9 0x13ac383883d0646) (w 0xa2614d83870a06 0xade34583fd0cc9 0x7dc1f5822102cd 0x1ab20b3c1af0316)) (q (w 0xf7c41e84090772 0x140c28284eb0a4a 0xd0420e829b070e 0xb1625088b10d6a) (w 0xb141dcc2ef0941 0x6842d88000858b 0x83404c81d1090e 0x4c0f981f90ffa))) (q (q (w 0x31c06480231142 0x1f0c32b883d0196 0x13bc14d84cd09d6 0x1ad4466850d0a06) (w 0x23540df83870942 0x21ec3bd816704a2 0x8c43e88da8047 0x21ec3bd8167058a)) (q (w 0x21ec3bd81670772 0x233a011c6ab09fe 0x8c43d877b02ce 0x237c35740238d56) (w 0x97204cc3f505b6 0x35404640c78466 0xff430986710bae 0x23440d80d2811b))))) (q (q (q (q (w 0x1fc3a287510126 0x1c1c36588b50132 0x231c281850709d6 0xf6401985db05de) (w 0x127446581188067 0x231c3a8850d08ae 0x1b041fe878c811b 0x31c03f80a7011a)) (q (w 0x1e0401984410dca 0xe143bd87f3031a 0x8f2019c00b0046 0xfe42c4408d8a5a) (w 0x1aac01940938d82 0x2660fe88128067 0x32635980a7883a 0x174426980a70e21))) (q (q (w 0xed422340a78ba6 0x13ac365883d0197 0xd041c385030a0e 0x186c30f8623083a) (w 0x26431440d385de 0x2661fe86750ed6 0x8c2ed80d305de 0x68406486328343)) (q (w 0x8c2ed80d305de 0x1abc1fe86708047 0x42011c0230193 0x9f413740118e46) (w 0xf9411081650022 0x1fcc01183f10f02 0x1aca011c77b0066 0x13fc01140338132)))) (q (q (q (w 0x2660ef879e8047 0x18cc0d0c3fd0c51 0xadc355802283e7 0x8ce220873e8047) (w 0x1fcc0b3818b111d 0x21120b3c0230ef6 0xf9419b83ed0676 0x186c1fe861284df)) (q (w 0x1b2c06582d6858b 0x20bc26284c909d6 0xff42ec82af0bb6 0xd140c140cb852e) (w 0x216c2888517072e 0x133c155823d04a6 0x32c32786a10d46 0x7f437b841d052e))) (q (q (w 0x7f437b87f1058a 0x1074137826d058a 0x32413583d90f26 0x22fc0f987f30ef6) (w 0x176a064c02302ce 0x324065c2ef09fe 0x1fcc17087848193 0x8c0648471066a)) (q (w 0x21d43fa88cc8307 0x94e19d836304a2 0x9be416819d0245 0xf142ce81fb03d5) (w 0x1d740f542ab8c52 0xaac1fe86330eae 0x23640c282c504de 0x143424082530f02))))))))) (q (q (q (q (q (q (q (q (w 0x60c19d8363070e 0x11c422085db05de 0x1dec0b380c90f26 0x1ad2011c6ab0046) (w 0xadc45883410512 0x32606584ff0bb6 0x2282053c0a70bb9 0x165a065c0f901f6)) (q (w 0x23320b3c63b069e 0x3ac45882510f7e 0x10743aa88148307 0x22c443a8251119a) (w 0x60c45080e70d6a 0x74403441838196 0x7f41a7876502b2 0x9444668093083a))) (q (q (w 0x3ac35a88b110ea 0x176c17c838501ea 0x8cc45082ed05de 0x60c17682ef0bb6) (w 0x1a601180c90196 0x1bf4049c29b0bfd 0x3262ee84d30e22 0x7e419388c30d21)) (q (w 0xf9c038826307da 0x1c1c29f818b07d6 0x109c1c385030a0a 0x1dfc06180c901ca) (w 0x179c2cf40c98ef6 0x19dc449862b0d02 0x13fc064832905de 0x3260118069070a)))) (q (q (q (w 0x80c1a782ef0ded 0x134c38885d30dfa 0x3b407c84d70392 0x8c1c2877f0192) (w 0x8a064c0690ef6 0x32e034877b0efe 0x24e31b80930c75 0x34c04988350065)) (q (w 0x32415b85db0186 0x110412e40338046 0x29c039806b0066 0xce01180c90196) (w 0x27417280730391 0xcc17782f90bb6 0xce01183850196 0x1ae26783fd0bb1))) (q (q (w 0x59c049c2010ded 0x183431b863b0b2e 0x32e1018814814f 0x169c069c3fd0b39) (w 0x16aa065c0cb01d7 0x29c45f80cb0f7e 0x1dec3bf806b01ce 0xb940b2832e814f)) (q (w 0x176c04e831f0466 0x29c17682ef05f2 0x1a406480330efe 0xce3bd8023070a) (w 0xd0c22082890941 0x233c35a88cd08e2 0x1a601188a101d2 0x1dfc1f2822102c9))))) (q (q (q (q (w 0x1a404ec3f10f02 0x1a6019877b0046 0x11043e1829b0941 0x1ad446684710686) (w 0x7bc12f40a7919e 0x3263bd83f10f02 0x30c03480e5014e 0x1282034c0330046)) (q (w 0x32403482ef09fe 0x2282034c0330046 0x1a407c80fb013a 0x1a6019877b0046) (w 0x140c38383270851 0x44177833b070e 0x88422081650bb6 0x1dfc1f2847104c6))) (q (q (w 0x30c3f983f10f02 0x46019877b0046 0x27616980f505d5 0x59423680e7040d) (w 0x1dfc1f282210656 0x443f983f10f02 0x8c3bd803300d2 0x52c2a440118d56)) (q (w 0x235c0508023829a 0x1d4409c81f28067 0x494019811c80d3 0x5140a587408067) (w 0x494020813f0242 0x29e29a83728083 0x4401981a10b89 0x32409c87508193)))) (q (q (q (w 0x1552019c0110066 0x32645b85970286 0x1a4020851b01ba 0x2262008c0110066) (w 0x19ca019c4bd03fa 0x15f2020c6b107fa 0x21bc0d140698262 0x88c10f82e28197)) (q (w 0x110405683e281cf 0x3a6157878a815b 0x225a09fc76308bd 0xc1407341438da6) (w 0x59e0a0854882b3 0x152a0c1c2f30af9 0x15b20d0c13d028e 0x10743b2416782ce))) (q (q (w 0x7be0a380148393 0x6d2100c1530719 0x6d611282230026 0x1de03b81a70379) (w 0x59a0d3c3f1008d 0x1dd42f841678342 0x6f645485d88343 0x8ce30983fb0c39)) (q (w 0x94635c83fb0ce9 0x14042ec84f70bb9 0x94e03f80b50986 0x97609a812b0a95) (w 0x15aa12fc0d50649 0x7f43ef426380a2 0xa26400869e84df 0x1a32155c6d90d0d)))))) (q (q (q (q (q (w 0x1f7433342e187f6 0x1a6409c863485c7 0x5342ad42e587f6 0x1a62175c6670c52) (w 0x13d4108431f87f6 0xca60ee8330864b 0x1afa195c3790f8d 0x20aa197c889010a)) (q (w 0x1c7408743438752 0xea621c8794868b 0x8c2c181470ac1 0x1a341fd86648047) (w 0xaae15588708773 0x159c01984970fdd 0xf7e06a83fb0d32 0x199c01984c7105d))) (q (q (w 0xaac27c889b07be 0xea421c835b0f8e 0xa0405340338656 0xd12053c80f0732) (w 0x20bc26284c70976 0x7f419d87e701aa 0x21340f982b70272 0x10e401980a70ea2)) (q (w 0xf5a019c32b0752 0xff435942ab8502 0xcac21c8251014e 0x1d4a019c0330cea) (w 0x12f444c434584be 0xf7e37d87f28753 0x1f6218fc31f0ccd 0xa8a1f1c1390e12)))) (q (q (q (w 0x3041c380590582 0x124c23f8509020e 0xf8413281eb097e 0x1664418345064e) (w 0x16427e84cd041d 0x19a42ce866f03f6 0x3061fd86ce80b3 0x226c27c831f00b2)) (q (w 0xde416984050676 0x1c8408a40598702 0x9962668210820f 0xb9c14b832504bd) (w 0x22f42fb810700fe 0x5d42de80d50872 0xf4c21c83c9085a 0xdbc3f983810496))) (q (q (w 0xcc19d866b0c52 0xc7c06083df00b2 0xd6a083c3df06f2 0xf7c083838106f2) (w 0xaa41ba41078772 0x5d640783990502 0x2132125c033109a 0x1a54125836f1016)) (q (w 0x41c01987c706f2 0x97e11884dc8497 0x97c151c3f107ad 0xe140ba83850553) (w 0xe14019823b0066 0xfc442880468583 0x92c1608371008f 0x157a083c033020e))))) (q (q (q (q (w 0x524317424b8282 0x108c3eb41498046 0x143c20a43258872 0x108c1d7832500fa) (w 0x1f601981070872 0x10e41d783f11159 0x1f6019810700fa 0x16412f81750555)) (q (w 0x10e416f875b0066 0xe2409682cd06ea 0x1663e3838100fa 0x199434382c105c1) (w 0x1f43e3838900b2 0x41e429821080b3 0x100c23288510825 0x1d6c02c836f04c2))) (q (q (w 0x1f43e3843905be 0x79410340598066 0xb34019842308d6 0x4b603e8059060a) (w 0xc8c318851d09f9 0xa5c0e8826703f2 0x115435285850e66 0x1a54344866b0eb6)) (q (w 0x10e419d812d06de 0xc2418683050066 0xdba12fc07d00b2 0x97c09683710686) (w 0xcc03e80590612 0x12f40fd81e88067 0x15ec09384970c4e 0x39c3a4830700fe)))) (q (q (q (w 0x8bc1ba84d706f2 0x4c004800f045a 0x1d2c2dd80d5034a 0x56202cc64705a6) (w 0x10e4229837306f2 0xf8a03ec22d045e 0x237412982e705da 0x87c11180090c4e)) (q (w 0x1d2c2dd8013001e 0x1954133864b05a6 0xdb41f2863f0c8e 0x104c02c807d08ca) (w 0x88c11081b50832 0xcec0f28033044a 0x21dc11e40338872 0x49e411884080b3))) (q (q (w 0x1ce418f80c110e5 0xfec43640c18872 0x1d820acc873025b 0xde437d41b58702) (w 0x9340be83ca845b 0x3940b281f0845f 0x39641181270366 0x10e419580a70589)) (q (w 0xfa2053c0330182 0x105a093c28104fa 0xd0c16382d10a1e 0x10e4195812706e6) (w 0x1f3a053c0a70182 0xe6a093c2c7059a 0x1be2019c0330656 0x5d2126c36f053a))))))) (q (q (q (q (q (q (w 0x11a0bac0a7045a 0x94e06080a706d2 0x97e2c781410a99 0x5d4053823b0551) (w 0x1dda060c2530182 0x3940be822f07a6 0xdbc3f982050872 0x30401982050e66)) (q (w 0x143c0f840e5814e 0x1ccc07282050316 0x29c0608033040a 0x39639982a28183) (w 0xde41c0823b01fd 0x3fe05380330f8e 0xdc410287330499 0xcc060842301fe))) (q (q (w 0x1952019c0a70872 0x89411083fb07ca 0x18fc03e841308ca 0x10e401982250446) (w 0x1f612e825e8067 0xcc3e781270f21 0x29e3b586728067 0x306421877d0a15)) (q (w 0x3fe1b3884f104d 0x13f424e8287022d 0x1da2093c283064e 0x10ac0e781d1034a) (w 0xd4c019417582f6 0x17e40a185b48067 0x73e39382dc8287 0x211a0f8c0fd0f25)))) (q (q (q (w 0x14408c42058e16 0x3fe1ac80fe845f 0x8ee37086bd0f71 0x11ca056c37d0159) (w 0x11ca031c2b900c6 0x452126c2c300b6 0x16e04080bb00b6 0xe3a040c0f3031d)) (q (w 0xa5c28f418f8622 0x97621f83ca84a7 0x11a420e872b0f3d 0x13b43a6832284bf) (w 0x94e20d825284cf 0x1a5a12ec17b04b9 0x11bc11f82450792 0x340038848848b))) (q (q (w 0x15dc04585f0800f 0x68642981a084fb 0xe32140c369046d 0x1952141c36d02a2) (w 0xd5c38942a38db6 0xbe1e1802e8553 0x18a2160c131065d 0xbcc2f542c3917a)) (q (w 0x9a42718186858f 0xb3609887b684d3 0x133424e820d0d92 0x4ac2ce42d18262) (w 0x19e40a6862a85bf 0xdec0c742e18aba 0x4d42bf859f0b7e 0xb8431581470282))))) (q (q (q (q (w 0x19ec32181250aba 0x6de03a81b685c3 0x18120aac155031d 0xac1df418f87f6) (w 0x17ea173c6dd10aa 0x182c275835707ea 0x7ec290883f098a 0x5442f881a10b26)) (q (w 0x17c2186c1250c12 0xe1c28684cd020e 0x176c092830d0bfa 0x10f408f86070f32) (w 0xcec23784370862 0x47e1fe8602820f 0x10dc3b9430d887a 0x84a0c4c1890822))) (q (q (w 0x9cc0c74213899a 0x17dc0d1817f0782 0x54c0d0852082ff 0x180c2188391024a) (w 0x12ec01883fd098a 0x3340bf818503d6 0x17dc23785ef03f6 0x5fe2fd85f10016)) (q (w 0x2f409182e7031d 0x17dc23785f502fe 0x41c08f40bd8016 0x9c403f82e70bde) (w 0x1cd40b8806f0246 0x17d400580bd01e2 0x2da005c5f708de 0x1dfc0c7406f88de)))) (q (q (q (w 0x1bc02181a30782 0x173c2fb803f087a 0x1804437400b8016 0x11bc091802b0346) (w 0x7ec1de40438016 0x1be06185930bde 0x1bc05bc6dd031d 0x10c2fb85f1027a)) (q (w 0x68c0c2809f0ae6 0xae2c9800b0056 0x1be1ab83f10ffd 0x47a04fc8590345) (w 0x182c04f80bd82fa 0x17bc080818f00de 0x2c00280030bee 0x4942c980430186))) (q (q (w 0xac2f8846f0242 0x2dc05e85f68057 0x164c2fb800b0056 0x2c08d82ce8017) (w 0x181415487848057 0x20fc20d860b07f6 0x18243cc81a10e2e 0x47c21b84310c0e)) (q (w 0x4942fb85f50c02 0xc342f881fb02a6 0xc342fb40438bee 0x684109852a80df) (w 0x144c1ca83a1081e 0x27e0d283210536 0x17ec19a83570411 0x21540fc8075013e)))))) (q (q (q (q (q (w 0x494237884b02ae 0x1bc2ed85f102a6 0x164c16780430bde 0x14c02a85cf0056) (w 0x10dc08f400b8016 0x2c303402b8bee 0xc4434400b8056 0x2e42e800b08de)) (q (w 0x1cc2015c05508ed 0xca021c293052a 0xde43e983050866 0x1be21f872c8067) (w 0x99a03ac6bf0419 0x18ba04fc83d0536 0x6ec0f340b7867a 0x234a05ec4bd0a7e))) (q (q (w 0x1c7c43341018e1a 0x46e04582db020f 0x73c3b6412185e6 0x4c405b4123812a) (w 0x2de19f85830b82 0xb6a09ec18b07cd 0x5fe17881718116 0x16f2080c1010f4d)) (q (w 0x214439d406980d2 0x6c421d84d110de 0x6ee1d6886e831f 0x165c2db81290aa9) (w 0x3cc44a407d80fa 0x3a61be80e8839f 0x272109c35f046d 0x14056409d8702)))) (q (q (q (w 0x8de1c086fa815b 0x1f3a133c87707ad 0x7fc03b40e781ce 0x7fe11882aa80ef) (w 0xd82003c173000d 0xde42c8423182ba 0x4860ee812084e3 0xa0a031c21b00c5)) (q (w 0x1114008427386f6 0x1de0ea80768023 0x5d20eac23903fd 0xdc3b64175887e) (w 0x38c2a341ff81b6 0xbbc225423986fe 0x158c02884f88507 0xc04418800c8527))) (q (q (w 0x98e13185ca801b 0x221a14ac37d0019 0xa5443642a987fa 0x9fa14ac87307f6) (w 0x354309427f90de 0x69a155c5bd0cca 0x76c3dc41a784fe 0xb3e061880884ff)) (q (w 0x1d542ca82030c45 0xc06442866485cf 0xfaa186c1fd0e05 0x99a0ddc3e50376) (w 0x5042b043038606 0x32606485a30c5e 0x2cc2b781df0b91 0x11040e881cb0e36))))) (q (q (q (q (w 0xbbc01685da8397 0x9ec1a8402d85da 0x5f60be81a28623 0x148a0d1c1a90181) (w 0xff42be43258536 0xda402387f28657 0xdec100404786ae 0xcbe43b80068403)) (q (w 0xddc19ec00d02b1 0x166c0958626867f 0x17c409a85508687 0xd46006812c868b) (w 0x18b434780990b01 0x1a431440998cee 0x1c9414282da80d3 0xa54158435f8932))) (q (q (w 0x8841f542b1800a 0xf521b0c18b044a 0x84c3f4436f880a 0x93612c824c86e3) (w 0x1f1a12cc39d07d5 0x10e40124373852a 0x2152012c37d055a 0x143c42a41b38366)) (q (w 0xd142da43758c62 0xe2620e840c86fb 0x19fc2e382cd0b11 0x1ee435e86c4859b) (w 0x160028618871b 0x1e241598073031d 0x1fb2039c1b10876 0x14943b742b38dc6)))) (q (q (q (w 0xb5638c84c505aa 0xe421cac0a50009 0x37426c43a1867e 0x1c043dc43af81be) (w 0x150c4288346877b 0xefe4648696868f 0xac21e0c3810a9d 0xd4c1c742b18872)) (q (w 0xd521e1c3770dea 0x37c39b435586ee 0xf2e0ee81c48793 0x366469870d01b1) (w 0xd402583dd0951 0xf5608484630326 0x64c01a804b04d1 0x1d3408481eb064e))) (q (q (w 0x5c201ac491097a 0xa1c08c404b85e6 0x10fc419417186be 0x5ec008419382f6) (w 0x1fa41c8426982f2 0x93a1ebc5b30502 0x214401343dd90a2 0xf862878860804f)) (q (w 0xc0a0ffc1ff0229 0xc141bc81d507e6 0x8b42c2857b0f46 0x161a0eac57d0f3a) (w 0x8b611683038656 0x1ee2023c0470715 0xc72085c1fd0216 0xc761f888210f5a)))))))) (q (q (q (q (q (q (q (w 0x1a9a195c0dd0ae1 0xc5c2a843a98752 0xf8e44f8568862f 0xa6c2c082f30d1d) (w 0x1a6a16ec2db05ba 0x8b21f4c5830116 0x1fac353422d810a 0xfd620c86a687e7)) (q (w 0xfe619f83570e29 0xde4219830501cd 0x21fa115c2230456 0x3d439b422d845a) (w 0xc1621786a681eb 0x18a2158c2b10d4d 0xa442aa42df85be 0x15da204c62f0c52))) (q (q (w 0x4c42a4440d8046 0x4d42b744118a9a 0x1e7a09ac411028e 0x13cc29b82c704a6) (w 0x94e35381b105a2 0xb4606a81fd03d1 0xbc604382f102e1 0x10461fe881b1099)) (q (w 0x29e05383010895 0x1a9a156c2ad0d4d 0x10e435344138876 0xe661cc86a6882b) (w 0x1a9a1cfc405073d 0x10142214417886e 0x6c60d886a68833 0x1a9a211c4050ef5)))) (q (q (q (w 0x1ebc35344278d56 0xd961b286a68853 0xc62212c4250d4d 0x10142334319880a) (w 0x10b620287fa8857 0x1a9a0dcc4050371 0x2194353442f8a3e 0x43e08786a6886f)) (q (w 0x84a15ac4050569 0x10140634213880a 0xa062028280818f 0x1a9a09bc1370d4d) (w 0x63c35344399072 0x10ee202881c831f 0x1a9a016c02d0d4d 0x1014002437386e6))) (q (q (w 0xe562028394800b 0x6da0d9c1b30d4d 0x1cc35341b7880a 0xdc6202837080e7) (w 0x3fa012c0250d4d 0x10141eb40ff880a 0xfa620283e887af 0x1fca053c405014d)) (q (w 0x1e5421e839d0a26 0xe0419c80f70006 0x110e1fd85d8880b 0x5a407b85130379) (w 0x3ce079840501de 0x110a07bc3810ba9 0x10ec0d94443880a 0x110c280818b06c2))))) (q (q (q (q (w 0x6ce0df80f3080a 0x1bec21187810411 0x11c2074c0e9021a 0x12140748513073a) (w 0x3a60d980710702 0x3a41b0c38107bd 0x3a40c5836081d3 0x3a437d82b081d3)) (q (w 0x3a61c081b30156 0x1e5207bc0f70b9d 0x6bc3f941b38016 0x3dc05581b30326) (w 0x3a6079840501d2 0x1d1c029818908e1 0xe0407980e90dca 0x3c4157802881d3))) (q (q (w 0x3c6102850a8053 0x1261368049066d 0xc029818d032d 0x3ce06f87448007) (w 0xce43a4874502c5 0x12c443340f78702 0x6261198163898a 0x6820c9c3690635)) (q (w 0xc4422f419782a6 0x1fda0d7c41d0982 0xdec14f41b382a2 0x17f4092812b0b6a) (w 0x8162c985f1028a 0x4942f8814d0355 0x1ed41b341ab8aa2 0x17c41be814d0bfa)))) (q (q (q (w 0x154410285f50c02 0x5342a841ab8356 0xdf2102c5fd0be2 0x6ae0d5820506f6) (w 0x4941a287a50b69 0x11442fe42058062 0x6ae0d58573040a 0x81601881510f49)) (q (w 0xe2a07fc0ff0715 0xc407f426d8062 0x3fe30085f5007e 0xc642fd87990da1) (w 0x176c136836d06b2 0x18040aa857301fe 0xfc01881ab0bea 0xcfc10285b5062e))) (q (q (w 0x3fe40688028063 0x18a4102c7e30891 0x81214fc2c30ce6 0x22440e0420583b6) (w 0xb943a941c18386 0x50416542af85c6 0x16b2158c5190ac6 0x8f2165c5690282)) (q (w 0x105c1f8842501fe 0x178207fc39904d6 0x71e0298055038e 0xbe11a83ab005d) (w 0x188a11ac41d0a45 0x182c2c686bb0242 0x8f61bf833c8243 0x174a017c02f10ad)))))) (q (q (q (q (q (w 0xb9600a85e1029a 0xc4618f82ef0d6d 0x13ca0bec05502f9 0x17f41f481d904ca) (w 0xc662ed81490c5e 0x160a18dc7c50ccd 0x20f42af43198632 0x13142758291050a)) (q (w 0x8f432643378422 0xd1611e84708673 0x5640c588510f01 0x1bfc2f485c286c3) (w 0xd9e2998743039e 0x10c40fa80710d52 0x3bc0ab407180aa 0x1c4127839f02d2))) (q (q (w 0x14c02a8361033a 0xcdc1ba815880a7 0x68419a8319014e 0x5440a7810d0f76) (w 0x6dc036811d024a 0x176c0fb843b0412 0x1b4077836680db 0xd1421f84310d52)) (q (w 0x14c02a8361047a 0x4b2029c19f033a 0x214400383ad027a 0x18ea003c05310e6) (w 0x1fe2029c2e70f42 0x4943784055860e 0x1605a800480db 0x1c607e83590e29)))) (q (q (q (w 0x1832053c39106b5 0xf22029c05305ce 0x21dc39740b5829e 0x3f643b829c81df) (w 0xd72086c8770fd1 0x21dc189412d90ee 0x55e43b850e827b 0x21ba0cfc877061d)) (q (w 0x21dc11341b790ee 0x82643b88ba83eb 0x32a046c8770119 0x21dc1a940cb90ee) (w 0x93e43b884e844f 0x55209bc877026d 0x21dc138415590ee 0xce43b803284e3))) (q (q (w 0xd1a0d3c877034d 0x21dc1e1429d90ee 0xc4e43b8354861f 0xf5a18cc87706e1) (w 0x21dc1f0433790ee 0xa643b8028868b 0xf2a07fc87701fd 0x93405f43478116)) (q (w 0x2062126c2770176 0x87412442778866 0xfec31e42498436 0x5de0c0817686a7) (w 0x155a1aac1390c49 0xe0a1aec63d0522 0xd743244361852a 0x48c028855686bb))))) (q (q (q (q (w 0xcfc1ae43678c82 0x48c37d864086d3 0x155c028812f0247 0x85410b81550af2) (w 0x48a1b6c3690436 0x86c10b80510252 0xda41b685990aae 0x4a61b486fa8247)) (q (w 0x1e1a1b4c1db0421 0xd9a10ec21b043a 0x48c32483550252 0x48e31e821b042e) (w 0xd4c329820907e5 0x211a094c1230b72 0x8042cc86450676 0x8540a98155061e))) (q (q (w 0x16cc32d43558436 0x15e41aa864905de 0xb5c24782ed0116 0x16e411e821b042e) (w 0x14a427d84f10246 0x190210ec129043a 0x48c2dc821d046e 0x4340c9842c843b)) (q (w 0x149c124865f07e2 0x85c17682d709da 0x190432d821b042a 0x16640a286488327) (w 0x133415a835706d2 0xb5c04f84f30c8a 0x196c10d8219042e 0x1bec31286410b66)))) (q (q (q (w 0x48c2dc8129047a 0x27e19d821d0c1e 0x15e43248153066d 0x8f410a82f305de) (w 0x1e142978796828b 0x51416b809f09d6 0x86c10b862503b6 0x1bec32085b30cb6)) (q (w 0x48c2dc8129047a 0x191204fc3530ca6 0x54c19d830f0646 0xb5c17786490402) (w 0x14a42bc84f109f6 0x27c32f8249046a 0x1bec32d86410326 0x85410c82170b66))) (q (q (w 0x8f41a986530436 0x27e09185b90252 0x18f2091c4eb0e1d 0x27c094c64f07fa) (w 0xd5c410838a813f 0x34329414586ee 0x1f44085419387f6 0x27c32685f28217)) (q (w 0x64c31e409f8252 0x27e1ae809f06ee 0x162094c12504e1 0x4bc2db4193854e) (w 0x4be09a85770aaa 0x192c313814d0ab1 0x4de2378136826b 0x82418f4201852a))))))) (q (q (q (q (q (q (w 0x16a407082cc8413 0x1f0408783db0406 0xd0414a846f0186 0x1c1c286849d0a0a) (w 0xb3c21740e18a06 0x7f420d82330872 0x1c1c231845d03f2 0x43e282853f0a06)) (q (w 0x7e410681d110c1 0x13340d880e10872 0x1464011810f0a1a 0x8ca070c341070a) (w 0x146401180e1105e 0x38628684cd070a 0x3841c3829d0f75 0xa5423785190046))) (q (q (w 0x19f2070c341070a 0xa442b1410f877e 0x24e1a780928407 0x8563b6804f065d) (w 0xec0cc847907dd 0x118c030801d04ea 0x4543d883270212 0x125438384910a7e)) (q (w 0x27c1a484c5098e 0x21409887188077 0x22ac16d406183b2 0x1482084c285050e) (w 0x4941e0411582c6 0xde4127838e82c7 0x11d20ccc3790722 0x27c0004217813e)))) (q (q (q (w 0x86604f84788003 0x14ea10dc09f08f5 0x27c114421d813e 0x8d604f84ae8453) (w 0x136a124c09f0e61 0x27c32c4271813e 0xad604f885a84eb 0x36a166c09f1119)) (q (w 0x27c06b40db813e 0x10e04f804281af 0x6ba0ffc09f03fd 0x27c12641af813e) (w 0x936218829c813f 0xbc2019c22b0065 0xddc144422b8266 0x27e0ee809e8513))) (q (q (w 0xc3a14ec1db080d 0x5e406542cf82a6 0x1d741fe83c48197 0xb1418688be85af) (w 0x79c01e81e885db 0x7a629c820e807b 0x142416c8863070d 0xbc626284cb09d6)) (q (w 0x16c16d801b03fd 0x122c23f84f1017e 0x6e04286c3096e 0x2fc02d801701b5) (w 0x7742be4017806e 0xe140a440378ce6 0x8f408e405b8172 0x26e04d80dd010b))))) (q (q (q (q (w 0x8f405a4015802a 0x540db817c816b 0xbac1fe8565016a 0x1034064835b024a) (w 0x146200ac38500b6 0x6ea00ac015029a 0x10041f240db90a2 0x88410f83c70322)) (q (w 0x6740b281690336 0x3740c581bc81bb 0xff431f816481bb 0x1e4a06ec0dd099e) (w 0x7c2038c37700e2 0xa208ec71506c6 0xecc20540298156 0x22fc1fe88d08157))) (q (q (w 0x1e0c0f6414d8602 0xf8c18b81a90dce 0x12c425d8117009e 0x18a41618825092a) (w 0x69c0a68126809f 0x5961fe84230d16 0x5a63c786e90fb5 0xa5417e824f00cd)) (q (w 0x155409d859680cf 0xa5426f413b82ce 0x29a058c0b1024a 0x2c4053c125052a) (w 0x62e2e2869682fb 0x5f40c8c30706b5 0x2c6058812f0162 0x1694058816305c9)))) (q (q (q (w 0x5240518125052a 0x51c24f40a38192 0x189c2ac874900aa 0xa541698223001e) (w 0x13403340558162 0x174a026c30701be 0xc1c0ea804d03de 0x4941b583c10726)) (q (w 0x4ec0ea404d8162 0x49414a8391060e 0x19c026812880cf 0x10f412c88a0809b) (w 0x3c110805501ba 0x49403383c1009a 0x62a026c0a30162 0x29a02ac2e307fa))) (q (q (w 0x543174067809a 0x1340c88066802b 0x16ea026c04d025e 0xf540f540678686) (w 0x29e14a86fa8147 0x2c6142828703c1 0x167400d80ed0f95 0x76438c87bd0c26)) (q (w 0x199c09983210bae 0xa54331808706ee 0xff4126810e8037 0xcfc14a87bb0636) (w 0x3b600686b681bf 0x20fa087c2950bb5 0x9bc45f412983fa 0x8f41b04133829a)))))) (q (q (q (q (q (w 0x19cc11585c882c7 0x1fcc11f825c82fb 0x13ac1f882db073e 0x5f40ef870f00f6) (w 0x1b5c3d4407b86fe 0x77c03d818b8512 0x13e203dc37f02fa 0x58c1bf807b010e)) (q (w 0x91203dc0df021e 0x14dc16d844d079a 0x77c0bd826509e6 0x1a74333884d010e) (w 0xdfc28c807b0b82 0x1ee06f810f02c6 0x64626282110c5d 0x66e2e480b10ce5))) (q (q (w 0x5fa0cec07b0341 0x1fca091c23f0246 0x20a41cf81230652 0x7e400d412388de) (w 0x17dc0918289107e 0xdfc0cd81430456 0xa5403d85db02c6 0x18a200dc19d01be)) (q (w 0x176c06f801b0162 0xa1408d401b852a 0x16dc414818a8237 0x66c0ce801b0ea6) (w 0x58c1bf85db01be 0x12540c8401b852a 0x1a742fe81dd042a 0x58c1bf801b0b82)))) (q (q (q (w 0x6e14a807b0bb6 0x6e00d823d016d 0x20a203dc3bd0d09 0x77c129412383be) (w 0x1fcc0f1834482c7 0xb12091c0df0246 0x38412841338266 0x48c099800d0772)) (q (w 0x63c0bc81ce8267 0x6c404085410852 0x1fcc07083b88103 0x48c2f687bd0102) (w 0x14640ef813300e6 0x37c14a80ed06c2 0x5f434140738036 0xae415d82828103))) (q (q (w 0x7c10d84e9054a 0x34406782c705b6 0x1c3c3db811909d6 0x58c2eb86130e9e) (w 0x77c08780870456 0xdfc28c84f90102 0x37c14a80730642 0x3418f401f8036)) (q (w 0x3fc0fa4073803e 0x192c039831f109a 0x82200fc01b003e 0x7c05b85190296) (w 0x1ce1cc8330803f 0x20614a801b026d 0x21e1da83bb0ee1 0x7141c38019013d))))) (q (q (q (q (w 0x123425c8503017e 0x1ca427984eb01a2 0x11bc039401982fe 0x27e428833080e7) (w 0xa542ed822b0bed 0x19b205bc37f09f2 0x77411f8073010e 0x5c082838680e7)) (q (w 0x127424685030176 0x78400c84f309d6 0x5e0ee817f0e52 0x8fc039809f0fe5) (w 0x77433485d7002e 0x13e40cd80b70162 0x176c00d80df08de 0x2041bf81430642))) (q (q (w 0x16c440801f052a 0xb6200bc33f1102 0x1b2c23e8725053a 0x15f414885488033) (w 0x5c00683770b06 0x5c2be80170f3a 0x8ac4394017849a 0xa543ac8377109a)) (q (w 0x13e200dc33d002e 0x6e00d801f847a 0x5e00d80170605 0x6e08c8215062d) (w 0x46202dc837021d 0x21cc11e835f0526 0x1ba039c10f00b6 0x1be039807f02ae)))) (q (q (q (w 0x11bc0f2839507b9 0x5e0bd8017052a 0xc7c30b80270db9 0xa540bd801700de) (w 0x842013c299002f 0x19cc16180190992 0x662ed809502e2 0x16c00c81090c51)) (q (w 0x5c2ed8027012a 0x1b1c00d405b852a 0xda200dc2950bb6 0x126c00d406f898a) (w 0x9c04a805b0c5e 0x93414a80170bb6 0x13344174017803e 0x5c11e835a8037))) (q (q (w 0x88406e83ea802f 0x21ca004c0090026 0xcfc00b80138552 0x3600687f2802f) (w 0xba004c00f0011 0x802007c29508de 0x2144007401f802e 0x36c19683f4801f)) (q (w 0x5c237885102ae 0x25414c4017803e 0x261128008803f 0x3e00780170fe5) (w 0x3c1f94017884e 0x1aec0fe878e804f 0x552017c6390c12 0x3c326405b8cc2)))))))))) (q (q (q (q (q (w 0x20642881a680e7 0x8ba043c1fd02d1 0x27e2628553092a 0x19cc2fb827f0ce9) (w 0x13a058c6290c26 0xd4408886130556 0x13e00783f300e6 0xf3441786cd088d)) (q (w 0x151205bc41d0806 0x2dc1f6845f0036 0xb7a05bc41d03fa 0x1a431f82e302aa) (w 0x13c034c00f0222 0xa1c379404f86a2 0xe5c15040bf83fa 0x11b41b1880681b7))) (q (q (w 0x3761f881f903f6 0x76c0b481130385 0x86206fc3170352 0xffc2fb80e18122) (w 0x80c02e80d10bae 0x12c406f86f3022e 0x37410784c5092a 0x220435483d90762)) (q (w 0x37e027839b00e6 0x139c10e851101b5 0x8a4138823502d6 0x3441a583a504ea) (w 0x130422f828d051e 0x1254292853f022e 0x107441784c5098e 0x2fa06dc80103fa)))) (q (q (q (w 0xc5c13180870226 0x2fe08886ed01b6 0x12ec01e80cf01c1 0x21c38c81fd07fe) (w 0xb0c33a84c50352 0x175c33980b10bee 0x13c19083b1017e 0x37c1cd807307b2)) (q (w 0x96c29f81ae817f 0x1d9410284c7057a 0x6a413f80d9107e 0x126c02881fd083a) (w 0x199c2b0869f0bfa 0x37c05f86930d3a 0x1cc02783210736 0x144414782b480a3))) (q (q (w 0xcd414b840f072e 0x2fe00783d90676 0xafc0ca828f04e9 0x2fc39e8461061a) (w 0x149429f81e7051a 0x131426380c30976 0x6a41ec882f03d2 0x86c16640bf83fa)) (q (w 0x57404882f70746 0x8143b280d1019e 0x21c3758719107e 0xfca048c1fd083a) (w 0x11c2028c00f00a2 0x25438c40cf801e 0x146028851881a3 0x182c2d780c502d1))))) (q (q (q (q (w 0x131c29f84c10c46 0xd641ab8053041e 0x27c1b440d98676 0x176c30985ef012a) (w 0x27e03980a70d52 0x3c03883190715 0x227406885ae81b7 0x5a413640d18b26)) (q (w 0x3c02980d1018a 0x19d4145812081a3 0x21fc0d4871907a2 0x3440aa80310342) (w 0x1aa406c809f01b6 0x14403880a70bb6 0x3c0398111009e 0xd6a028c519004e))) (q (q (w 0x1b2038c0510222 0x13c038807d06b2 0x7c2028c0510222 0xc4400c4071801e) (w 0x72204fc5db1096 0x212c35b825103b6 0x27c40280ef00a6 0x1c419d8051073e)) (q (w 0x1c60398111009e 0x27c1cf83d309a9 0x4b4028839f100a 0x14402780711146) (w 0x1c60288111055e 0x47410981930089 0x27e1cf8805001e 0x662ed82ef0031)))) (q (w 0x6404f809104a1 0x1cc42581a903b6 0x44435b831f0466 0xabc0388051009e) (w 0x14444d80510222 0x33 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(1,1058472368484376715),(2,9076766460451847463027),(3,1040449174217416819),(4,1925315),(5,135801901146166),(6,1884378),(7,223),(8,8486502173637977514081),(9,230),(10,15032909857),(11,1499250),(12,9150625515231645687839),(13,1950127362490720288),(15,100061396852759),(17,123155503390753),(18,986406525491798130),(19,1892466),(20,1040451924875534483),(21,999917325514956935),(22,8080281956762583310425),(23,777502516148259315945191202842),(24,1013409982253522998),(25,1121522766153703624),(26,567608602161276519391595796357003050434577),(27,1116976275706552375),(29,436943330464079867606855939024829863378959),(30,1414163272303001611),(31,15436529718),(32,16644882552),(33,1747451637511389201),(34,8634076146574324023500),(35,1139537164663242968),(36,4766915968430546500521529831440523),(37,12618117929805699014681),(38,1761313),(39,1117019715812147231),(40,1117021915707818015),(41,138550948626493),(42,126458870874145),(44,116561924391106),(45,9298172445122100404348),(48,37783174906860529969782809),(49,2028471242300489109506482273075206),(51,107212988186657),(52,5234761759),(53,126453636219014),(54,123709823868961),(55,1855549571292651552),(57,1892535),(58,19647258430245742634549270),(59,126034796605192810220724249),(61,309514329630174497402702463008),(62,10604478497),(64,16980467930),(66,87971601793174),(67,309521584070432314625576140826),(70,9335169520462686912706),(73,309521584070576445756839034909),(76,113648177610738079072419930),(77,720663362091032723),(78,8080642278820653785222),(79,42041865983705432064042549647894626419),(81,517281375679174862666744349348436142931985),(83,1892567),(85,111829918476949987696984103),(86,1035948325248360595),(88,96723363845178457974226976),(90,87421711753355),(91,37783396492985339442847776),(94,126035128903319903525101618),(95,2620635668952291125038166008145144173776265248),(96,37783396492986988307562525),(99,4990042282019808936601927029932147),(100,15033663521),(101,12282085511),(103,246),(105,10469826588),(107,14942272559708702466054),(110,76473229046681587860086843),(114,9335169523212673941692),(115,74357424408491479600349384),(116,14429937823),(117,15436316700),(120,37782326473739374294351901),(121,999886538987978891),(122,999919524538212491),(123,74356870758439948632899730),(126,1121515618656944322),(128,37781108803955435071840278),(131,12654984380961251581974),(133,4237620758467613838740568924691081802153418784),(134,1139539912905294018),(138,284745856257174233466464870422),(141,284752808613758270704017924121),(143,126456051654710),(147,3394610780561505247258),(148,309521584070535900715809177632),(151,10604445729),(154,15033983009),(157,85772107784217),(158,1121515617918664857),(159,37783211994006760236449824),(162,1139539913442287817),(164,15033630753),(166,1135033564565086301),(170,1013431974969450649),(171,179),(172,234),(178,4766935775166914181580897579687962),(179,85772108046369),(180,299616248522722925113529073690),(185,195),(186,571983612040409045366091284506),(187,472934040799076358),(193,684613669787197518),(195,1342130966025822218),(196,97024930938033243708383254),(203,9150598470542459920441),(204,1013428126678778013),(207,9187491980682326179997),(208,136351656902713),(209,37783396492986988307603485),(211,139103993348314),(213,12214255649),(214,11289920813158069854226),(217,123709756268701),(218,968361341596418201),(219,171),(220,74355800919345115539062899),(224,93702598165047054264844328),(227,1008893737504464929),(229,74961333740315296645193758),(249,1884224),(258,36574286156377732552253472),(265,1139547059865100403),(267,1787947744971800582),(268,1823976541990764550),(269,1841990940500246534),(275,1013431426891710658),(278,1013393482733314071),(280,32040223802813787805122570),(281,15704997946),(283,15503909023),(284,986375740105891990),(285,309512515282083774287235506190),(289,129207784652938),(292,1747451636638908488),(293,981834201152364573),(294,2040039),(296,16913350780),(302,127008761233591),(303,309521584070549423609117614102),(307,136355281420488),(308,999899733798363233),(309,129207784661197),(312,1837523629186318408),(313,1139534415279677597),(315,16711901399),(318,819738700904136727),(319,96718677800160054364004384),(320,1139547060267753587),(335,74960115953424575723175968),(337,15839289450),(342,120410953375858),(344,1277985),(345,4543789635498434097596882393235481),(347,15436824666),(352,2398346975798534291481),(353,136351656296505),(354,15436562490),(355,12618117929806504124441),(357,1116978477548445729),(359,1013430325702025369),(360,94905288935630121780789279),(362,3579439765654531617179110517549393493321203744),(363,1035930179481075739),(366,846825948315481241548315213846),(368,14362001441),(371,1135009371148263485),(372,8191178615430451536019),(374,76170812975724454893592608),(376,6511203194343999572902320936321046),(385,15436283928),(386,16711925874),(389,139103322202272),(393,1121520016971808928),(394,106394770402113081544810528),(395,100059182260239),(398,9335169523211801641112),(402,36574286205931623916429337),(405,48060594305462168882036760),(412,15503646879),(419,11437526309087280939033),(429,15033679905),(434,1139540463198052466),(436,1441218405574565920),(439,9298280544711256645747),(441,1761394),(452,916113412467674390415538610231),(454,309512515282083774287235506198),(459,194620672491619),(461,15033909306),(464,15101264032),(468,8458373909005213131386417303740447),(471,9150301219222755262584),(480,968361891486474387),(484,999887088878067851),(487,1621353597059530792),(505,15503966322),(507,138554170466505),(508,139103322202307),(516,1835072),(520,15436873807),(521,16577388658),(522,16577650802),(524,9150697576126098096243),(529,15436898419),(531,14899667058),(533,579423041886100378984556101747),(538,16711925943),(539,14698602610),(551,873778601589293190),(556,1121523865061097589),(564,103367622207080622914215958),(577,3219733),(580,3449113),(584,3416349),(586,3383583),(597,11437499272096421175334),(600,3383607),(602,1523770),(605,3383611),(606,3416379),(608,14020088512500852293692),(614,3547457),(620,1116972981198831736),(623,999887088878010503),(624,999887088878035079),(626,3187027),(629,3383639),(632,3514711),(636,1294366),(644,3514721),(652,64),(658,3383667),(659,3416435),(664,37783396492986989851140125),(671,3416445),(696,684627416971264024),(737,87420973473808),(742,118208171556999),(745,80273610948672),(748,80273610948686),(749,1753174),(752,1008886590141939808),(754,118209782366343),(852,2031736),(859,16644915320),(869,3449209),(874,13909362977973501091862),(877,15839617219),(879,86441553801713007995387935),(883,11437526296992653131814),(887,16980467944),(891,309521584070576447957808676896),(895,9297875165764312416380),(898,16643981409),(902,2580767),(904,1134987379708313724),(907,36574286084320138514333728),(908,309519768837001462063827255318),(936,15436333086),(937,15704768542),(943,1135030266030686301),(946,37783211921949166198521888),(947,135797337276502),(951,13651153631026661179442),(956,135797739798606),(959,129207784136843),(960,139103993348266),(973,1013431976714739923),(975,13872496542762007986201),(980,113643639274792352479641625),(981,129203757637771),(985,1139544861244612796),(988,11806479192865622130720),(996,309517654397557380915957006361),(998,123709958094937),(1002,10551929453568162258970),(1005,11806461178467179749408),(1008,37783211921949165929889821),(1010,36573843362462369485094944),(1017,1917158),(1024,16912449633),(1032,846853145309220565352855535686),(1035,299610809352780439751368302624),(1037,126450683093071),(1039,76473634947177533052436681),(1047,1441220604597854240),(1053,8191178614880561479833),(1055,309521584070535900715876286496),(1061,15704965174),(1062,15436873824),(1064,227),(1070,15033876534),(1071,8486484144393913065499),(1075,11437499272096421175318),(1077,1245208),(1084,135),(1088,1835104),(1093,94911671576630870917136428),(1101,1916992),(1105,1917123),(1106,12987052816778924843040),(1107,8486466127797655748697),(1111,71331087906225955992436768),(1113,981870485908709403),(1115,85768417058849),(1116,113643491624268673533354039),(1119,16913318012),(1120,111829881506892948957519927),(1122,1134992874514653262),(1125,126449139048463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9a038c2ef016d 0x19c11340198032 0x44403683f706b2 0x64028804f0616) (w 0x228c1134067824a 0x64027835707ee 0x1e6c215406d80a2 0x444109809f008a)) (q (w 0x1b400c8051009e 0x2f42d44091801e 0x5a420e84c7018a 0x212c12881a90fb6) (w 0x24402986b70466 0x832048c07300a2 0xb2421540bd8312 0x84c04f87b3008a))) (q (q (w 0x1c641284045801e 0x2f40fc80450466 0xc40aa81a1045a 0x6402781110122) (w 0x3c036807300a2 0x2460618086808b 0x19742fa86610666 0x88c110861107f2)) (q (w 0x64027806d008a 0x3c1f9800f00e6 0x6603380511136 0x108c022c1b70f01) (w 0x13e00c87f30032 0x44002c4410009 0x47c0584067801e 0xbbc26685db00ce)))) (q (q (q (w 0x1d9437b854503b6 0x7f4020841d0982 0x176a036c2c5117e 0x22fc426806700e2) (w 0x2fc3014067858a 0x1b9a038c3fd0d42 0x13140d483b70962 0x2c433685f7053e)) (q (w 0x1b40a6806700e2 0x104426841d03fa 0x13c00c82c5117e 0x102027c0190fe6) (w 0x5542c340678032 0x11a038c00f0b4e 0xfc414086db021a 0x22fc007804f0032))) (q (q (w 0x1944038409f8032 0x27c00c87f280e3 0x51410380e4813f 0x31600c82c4817b) (w 0xcec00787cd016d 0x20bc263853f08c2 0x27c06281fd083a 0x18fa027c067009e)) (q (w 0x554038806787fa 0x27e00780b90206 0x13c05bc01903e5 0x104c13481cc809f) (w 0x2942be40d1801e 0x2960e881df01a2 0x3c1f8881f04cd 0x9406540d1855a))))) (q (q (q (q (w 0x32e20a80d0804b 0x3461d383a508bd 0x3c2ce81550af9 0x11e007804681b3) (w 0x36e0ed811f0585 0x232006c0190019 0xd9402386ef04c2 0x11e1ec83f10546)) (q (w 0x176a046c0c305e1 0x213406580df915e 0x5c06d83f1008e 0x3400c80410fe6) (w 0x3600c88bf009e 0x3c00881570bc9 0xea426380b08197 0x13c0fe84150196))) (q (q (w 0xadc06a81270082 0x116c00c814d018a 0x29400840b1801a 0x205c17785f700f6) (w 0x53409380b10bb6 0x116c02081fd009e 0x6415b80d5001a 0x34a058c00f018a)) (q (w 0xb041168071013e 0x12b40c3816f035a 0xec10b8001094a 0x7ac0af805f0072) (w 0x131400e84bb05a2 0x36c3dc823b071a 0x354058884d084e 0x1fcc02083d9056e)))) (q (q (q (w 0x340fe804f0032 0x10a000c00f018a 0x107c275881109ca 0x1ee438b83b5098a) (w 0x19a4052855b0fca 0x942ed84110cda 0xc840fe8011005a 0x1d200ec00f109a)) (q (w 0x176c00f82ef011a 0x7406d87b9086e 0x402081fd109a 0x6402780c5001a) (w 0xb1c2be401d801e 0xd6419a88cb052e 0x46406182d7013e 0x1254275801f00ea))) (q (q (w 0x1ee421b84c50bb6 0x64020842701b6 0x4062800d03fa 0x3c00e8111009e) (w 0x644264001816e 0x1c2006c0010272 0x4c4095806907fa 0x60008019001a)) (q (w 0x36007805b0b19 0x600c800103e5 0x39a00cc00f0869 0x7600782a705fe) (w 0x19ca00fc30906dd 0x107434740258306 0x3c2016c40b0d22 0xed402540398692)))))) (q (q (q (q (q (w 0x15f401b8025089a 0x1942012c0410cda 0x3c07a403780ce 0x10e17780928077) (w 0xb60d488c10059 0x46a015c00f0055 0x163435d867503ba 0x16e00784e0809f)) (q (w 0x67a02fc00f05d1 0x3c0084067801e 0x1a600780c68023 0x55203ac00f1075) (w 0x3c182408d801e 0x29600783c88127 0x3ca024c00f0091 0x3c26f40b1801e))) (q (q (w 0x12ac0558448801f 0xb82055c1a9083a 0x2c06740b7809a 0x31600087508017) (w 0x12ec0f380dd1099 0x1e040c28369098a 0x6fc0678419009a 0x6a40f98423034e)) (q (w 0x113a063c0410736 0x22bc42640cb838e 0x176c1f8840903b6 0x31e06380cf082a) (w 0x16c45b809b0195 0x2134011c1250046 0xc00480c703e6 0x1a72063c1bf018a)))) (q (q (q (w 0x31e06380d38e0a 0x8403140db917e 0x1dbc1a682f70bc6 0x1c6405584ab007a) (w 0x6a403680870252 0x149425d84b103b6 0x34426486cb098a 0x7f413f84c70a7e)) (q (w 0xed4142866c81bb 0x95c12484e51022 0x22e403d834d0696 0xdcc2ed82ef114a) (w 0x1b2c28480d101ba 0x132426584eb0a7e 0x9fc0fe84c5098e 0x7cc16281db01b6))) (q (q (w 0x8a063c84d018e 0x7cc0018023826a 0x6fc06280c701b7 0x178404d80c8818f) (w 0x213206ec12500b6 0xc72063c041018e 0x9cc0a88199011a 0x108c05e81a681c3)) (q (w 0x31c004804701c2 0x6541184047818a 0x23413e85da81cb 0x39e31381510332) (w 0x145201ac3490069 0x1941e780790906 0x2ec0c0841f0842 0x113416c82410386))))) (q (q (q (q (w 0x12c04583470f3e 0x941fe8587114e 0xdc0cc40658bb6 0x13ac365848900ca) (w 0x9fc26284c90962 0x40c0a8809f117e 0x22cc01a406583b6 0x94167855b056e)) (q (w 0x167406784150bb6 0x961ec83fd0156 0x1a2c42f83490145 0xd62d382cf0aca) (w 0x81403b818101c9 0x12ac01e81e7027e 0x12c40ed81a9083a 0x14fc06884c50976))) (q (q (w 0x5da03bc7db098e 0xd1c2268241048e 0x10543b388a70096 0xd42c38077019e) (w 0xf64012866d0b4e 0x13ac25d84b103b6 0x14fc24884c50a4a 0x1f6c26486cb098e)) (q (w 0xb9c03288bf006e 0x11c0f982c500ca 0x156a012c0c7018a 0xd604f859d0282) (w 0xd42be81470ab5 0x5042b2403587fa 0x1592023c0b900e2 0xd40238587028e)))) (q (q (q (w 0x104063802503e6 0xd6046812e804b 0x11e22f840108b1 0x12e36f870d05a1) (w 0x1424262853d0215 0x162032c4bf0976 0x10cc07e836f003a 0xf9c0ca8046803b)) (q (w 0xf40f381850462 0x1314417404787b2 0x151402340598976 0x19a42be801b027a) (w 0x6a4004842304d6 0x74c0eb81d103fa 0x1a8405f401b8e32 0x18402c801b07fa))) (q (q (w 0x2400e85db012a 0x108c02288bf04d6 0xb1442681f30ea2 0x19200ec055004a) (w 0x12c16881650ef2 0xadc0a688bf01aa 0x6a40f9884d0ea2 0x69c0128445058a)) (q (w 0x7602a8423003a 0x8e41f688c505d9 0x6c0c2807f07ce 0x11445f81fd03ce) (w 0x7cc01284230352 0x22fc42680590172 0x740f98423008a 0x22c38c401b858a))))))) (q (q (q (q (q (q (w 0x6c2be404783b2 0x108c02288bf008e 0x9dc2ed82c503e6 0xff440d401b804a) (w 0x6e426801b0097 0x1562228779019d 0x53c02d809b0bb1 0x15414d80390b3a)) (q (w 0x9c401e821a80ab 0x20c044827900ca 0x1f243bc825505ea 0x764023807b0e32) (w 0x19a42eb80550afa 0x12c0fe81a9088a 0x7cc15b814d117e 0x6c0d382c5109a))) (q (q (w 0x740018423004a 0x36c4264003837e 0x24c0df801d0006 0x7c0194003804a) (w 0x6e21180450866 0x7603883fd01b1 0xb3c3a880950201 0x7e1818009003a)) (q (w 0xa6c01c859b0039 0xc0c04f801f056e 0x22fc00d85db008e 0x7cc16281a9008a) (w 0x24c2118003004a 0x24189401b804a 0x3ac01b8066803b 0xadc0d4829b0072)))) (q (q (q (w 0x21200fc2c5117e 0x69c00f403380fe 0x49400e80b70846 0x24c01280030036) (w 0x41c2344003804a 0x7040b6888a8037 0x7610c84a3094e 0x7e001805109f1)) (q (w 0x961f880a701bd 0x1c4201bc1db1102 0x6d401583c10122 0x122015c14f016a) (w 0x1c4437f803b031a 0x2c42b8403981c6 0x4a438c82f900fe 0xa407185cd0072))) (q (q (w 0xc52014c02b03b6 0x200413f84cb0a12 0x1dba014c02b0052 0x149413d803d00c6) (w 0x1d9417d80890976 0x4a438c84c5027e 0x9fc20e81fd010e 0x160c2ef86930d3e)) (q (w 0x76c0d4802b0052 0x16c04d87108053 0x4a4027814f016a 0x4a2015c1db05de) (w 0xac34f827f05aa 0x6a401b80290bb6 0x23c00e402983b6 0x7ec08a803d012e))))) (q (q (q (q (w 0x177c2d184b10976 0x29c01284c50bb6 0x6a41d883d906d2 0x17400e402583b6) (w 0x219c01e815b0042 0x131425884bb0956 0x14c00ec7db02d2 0xf640ed8029004a)) (q (w 0xe6c0d480030762 0x860698519003e 0x5401180dd0291 0x840648125014a) (w 0xc9430a4015803e 0x15d40d985db083a 0x38404681990c46 0x188400a801f02a2))) (q (q (w 0x15dc12f862c8043 0x68431c80e70c76 0x1a44045801a8047 0x30c019400d801a) (w 0x54400680870e32 0x1aec023858a8037 0x6cc2ed80230036 0x38404681990342)) (q (w 0x21aa00dc1bf02a2 0x131425888670116 0x54c0cb851906d2 0x29c08685db0742) (w 0x1ea2012c1bf0502 0x6842bb827d0daa 0x68c2ed862d059e 0x6fc2cb863b046e)))) (q (q (q (w 0xa40ed801c8053 0xec41ec802500a6 0x12d400d81a90006 0x6e354801f002a) (w 0x842ca81410aa5 0x8a00ec01b0c1a 0x86070808d0366 0x15da011c30b0101)) (q (w 0x68c31682cf0276 0x18e401085970c76 0xcaa010c0b7037e 0x1fc0458085001e) (w 0xe2404c4025814a 0x6fc0d0800d083a 0x144412380d6801b 0x5841cb86730d1e))) (q (q (w 0xb74016800d005e 0x13c425e85270a5e 0x219c25b84b30962 0x2340d081b3004a) (w 0x15aa006c3d9037e 0x1682012c5af0282 0x133410540298496 0xa40ed83890a56)) (q (w 0x59c16782cb004a 0x8c010800d00a6 0x49402680b7003a 0xec400f80150036) (w 0xc01380090006 0x2412680028013 0x27407b400382b2 0x5ec03480b3015a)))))) (q (q (q (q (q (w 0x110400280b30372 0x2bc0074005815a 0x403985b48013 0xfa000c0c50006) (w 0x4006c0190006 0x2132000c001049a 0x3e3af81f300da 0x3aa00ac00310b9)) (q (w 0x10442688bf0086 0x1411c85db058a 0x178200cc0150142 0x16c02f83af0022) (w 0x284058814f00ea 0x3e00a8019001e 0xc0c0fe841d0565 0x7cc1628041117e))) (q (q (w 0x3e0078015000a 0x7cc426814d00d9 0x42118045001e 0xce4000400f8fe6) (w 0x419c80148023 0xc005400f801e 0xbcc41f88be802b 0x176c05e81fb03be)) (q (w 0x1fcc16280eb0606 0x540d982cf000a 0x1cc28c8001001e 0x102002c001002a) (w 0x400a80050022 0x24052806a800b 0x3c000815100be 0x400180310672)))) (q (q (q (w 0x72c2ed400f801e 0x14c43f081a50536 0x22fc20e83490182 0xb1415b80eb034e) (w 0x5403984230fe6 0x146400080050222 0x2a426c4011801e 0x21e40bd81750f56)) (q (w 0x10434781fb019a 0x16b431086090d6e 0xc28c800f0022 0x15c2002c0050002) (w 0x174c2e1808d028e 0x17c052844f0196 0x400181ab0012 0x1600282b1024a))) (q (q (w 0x16002824d0019 0x6001800b0001 0x60008005002d 0x89412e83fd0ca1) (w 0x18fc00185f5043e 0xe07d80018002 0x2002c0f90001 0x3a4000400983ee)) (q (w 0x600380008017 0x1e428877f0485 0x3608b87d5062d 0x22007c03500f9) (w 0x113a004c157036e 0x14001887900ae 0xe00480070012 0x212c35b849500dd))))) (q (w 0x176c44d8753001a 0x4c00480c3014e 0x3c1ad40038006 0x93400980730006) (w 0x400940038026 0x4c01380030016 0x2e6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h87 h88 h90 h95 h103 h120 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u88 (R u87 Z1212 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1215 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1217 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1218 87) 88) 120)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1510,(R u120 (R u88 Z2898 88) 120),Z4043⟩,⟨Z513,(R u98 Z1948 98),Z3339,Z4121⟩,⟨Z669,Z2253,Z3756,Z669⟩,⟨(R u18 Z974 18),(R u127 Z2427 127),Z3930,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z102 1),(R u98 (R u65 Z1692 65) 98),Z2978,Z4063⟩,⟨Z544,Z2086,Z3498,Z4141⟩,⟨(R Z775 u95 95),Z2276,Z3823,(R Z775 u95 95)⟩,⟨(R u87 Z1167 87),(R u34 (R u18 Z2551 18) 34),Z3951,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1751,(R u127 Z3063 127),Z4081⟩,⟨Z614,(R u34 Z2132 34),Z3596,Z614⟩,⟨Z791,Z2332,Z3875,Z791⟩,⟨(R (R Z1363 u31 31) u59 59),Z2635,Z3972,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1839 98),(R (R Z3200 u61 61) u64 64),Z4102⟩,⟨Z647,Z2201,Z3661,Z647⟩,⟨(R u18 (R u1 Z840 1) 18),Z2364,(R Z3909 u72 72),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1414,(R u55 Z2716 55),Z4000,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z520,(R u55 Z1970 55),Z3434,Z4126⟩,⟨Z695,Z2257,Z3762,Z695⟩,⟨(R u87 Z1063 87),Z2462,Z3935,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R Z1729 u2 2) 34),(R Z3015 u90 90),(R (R Z4067 u96 96) u103 103)⟩,⟨Z550,Z2093,Z3525,Z4150⟩,⟨Z779,(R (R Z2302 u47 47) u61 61),Z3840,Z779⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z3956,Z1248⟩⟩,⟨⟨Z244,Z1769,(R (R Z3093 u59 59) u64 64),Z4085⟩,⟨Z625,(R u98 Z2151 98),Z3616,Z625⟩,⟨Z795,Z2339,(R Z3895 u72 72),Z795⟩,⟨(R Z1389 u95 95),(R Z2645 u119 119),Z3979,(R Z1389 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1875,(R (R Z3225 u125 125) u128 128),(R Z4106 u103 103)⟩,⟨Z652,Z2221,Z3706,Z652⟩,⟨(R u82 (R u65 Z866 65) 82),Z2369,(R Z3916 u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z4012,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1631 u24 24) u31 31) u64 64),Z2941,Z4052⟩,⟨Z529,(R u40 Z2020 40),Z3452,Z4132⟩,⟨Z724,Z2262,Z3773,Z724⟩,⟨(R Z1074 u86 86),(R (R Z2486 u104 104) u128 128),Z3942,(R Z1074 u86 86)⟩⟩,⟨⟨Z161,(R u98 Z1735 98),(R u127 Z3049 127),(R Z4072 u96 96)⟩,⟨Z556,Z2106,Z3572,Z4156⟩,⟨Z783,(R Z2323 u125 125),Z3859,Z783⟩,⟨Z1274,Z2594,Z3961,Z1274⟩⟩,⟨⟨Z309,(R Z1795 u103 103),Z3111,Z4092⟩,⟨Z632,(R u98 Z2160 98),Z3632,Z632⟩,⟨Z807,Z2351,(R Z3901 u72 72),Z807⟩,⟨Z1394,(R u120 Z2678 120),Z3986,Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R Z1901 u103 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4111 u103 103)⟩,⟨Z657,Z2230,Z3722,Z657⟩,⟨(R u18 (R Z900 u2 2) 18),Z2375,Z3921,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u120 Z2781 120),(R Z4035 u96 96),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u34 (R u1 Z1666 1) 34),(R Z2964 u125 125),Z4058⟩,⟨Z533,Z2070,Z3463,Z4136⟩,⟨(R (R Z749 u31 31) u47 47),Z2269,Z3810,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1095 18),Z2525,Z3947,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1740 98),(R u127 Z3056 127),(R Z4077 u96 96)⟩,⟨Z565,(R u34 Z2122 34),Z3579,Z4161⟩,⟨Z787,(R Z2328 u125 125),Z3866,Z787⟩,⟨(R Z1286 u90 90),(R u55 Z2606 55),Z3967,(R Z1286 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),(R u40 (R u34 Z1812 34) 40),(R Z3123 u128 128),Z4098⟩,⟨Z638,(R (R Z2193 u47 47) u59 59),Z3639,Z638⟩,⟨(R (R Z827 u72 72) u96 96),Z2359,(R Z3905 u72 72),(R (R Z827 u72 72) u96 96)⟩,⟨Z1400,Z2700,(R Z3994 u103 103),Z1400⟩⟩,⟨⟨(R Z484 u2 2),(R u40 (R u34 Z1917 34) 40),Z3325,Z4115⟩,⟨Z663,Z2242,Z3737,Z663⟩,⟨(R u87 Z960 87),(R u127 Z2414 127),Z3926,(R u87 Z960 87)⟩,⟨Z1500,(R u63 (R u55 Z2817 55) 63),Z4039,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1516,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z4044⟩,⟨Z515,(R u55 (R u40 Z1961 40) 55),Z3413,Z4122⟩,⟨Z671,Z2254,Z3758,Z671⟩,⟨(R u18 Z985 18),(R Z2430 u103 103),Z3931,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z103 1),(R u98 (R u65 Z1694 65) 98),Z2992,Z4064⟩,⟨Z545,Z2088,Z3505,Z4142⟩,⟨(R Z776 u95 95),(R (R Z2297 u47 47) u61 61),Z3824,(R Z776 u95 95)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3952,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1754,Z3068,Z4082⟩,⟨Z618,(R u34 Z2135 34),Z3613,Z618⟩,⟨Z792,Z2333,Z3876,Z792⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2641 u119 119),Z3974,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),Z1852,(R (R Z3201 u61 61) u64 64),(R Z4103 u103 103)⟩,⟨Z648,Z2217,Z3670,Z648⟩,⟨(R u82 (R u65 Z859 65) 82),Z2365,(R Z3911 u72 72),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z2732,Z4005,(R (R (R Z1446 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z4049⟩,⟨Z522,(R u55 Z1977 55),Z3437,Z4127⟩,⟨Z712,Z2258,Z3763,Z712⟩,⟨(R u87 Z1064 87),(R (R Z2482 u104 104) u128 128),Z3938,(R u87 Z1064 87)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1730 98),(R Z3016 u90 90),(R Z4068 u96 96)⟩,⟨Z551,Z2097,Z3553,Z4152⟩,⟨Z780,Z2311,Z3841,Z780⟩,⟨Z1256,(R u98 (R u82 Z2583 82) 98),Z3958,Z1256⟩⟩,⟨⟨Z262,Z1780,(R (R Z3094 u59 59) u64 64),Z4086⟩,⟨Z627,(R u98 Z2152 98),Z3618,Z627⟩,⟨Z796,Z2341,(R Z3896 u72 72),Z796⟩,⟨(R Z1390 u95 95),(R Z2646 u119 119),Z3980,(R Z1390 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1886,(R (R Z3226 u125 125) u128 128),(R Z4107 u103 103)⟩,⟨Z653,Z2222,Z3716,Z653⟩,⟨(R u18 Z886 18),Z2370,(R Z3917 u72 72),(R u18 Z886 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z4014,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1632 u24 24) u64 64),(R Z2959 u125 125),(R Z4053 u103 103)⟩,⟨Z530,(R u40 Z2026 40),Z3456,Z4133⟩,⟨Z735,Z2265,Z3793,Z735⟩,⟨(R u18 Z1082 18),(R (R Z2487 u104 104) u128 128),Z3944,(R u18 Z1082 18)⟩⟩,⟨⟨Z194,(R u98 Z1736 98),(R u127 Z3050 127),(R Z4073 u96 96)⟩,⟨Z557,Z2112,Z3574,Z4157⟩,⟨Z784,Z2324,Z3860,Z784⟩,⟨Z1280,Z2598,Z3962,Z1280⟩⟩,⟨⟨(R u87 Z340 87),Z1799,(R Z3118 u128 128),Z4093⟩,⟨Z633,Z2170,Z3633,Z633⟩,⟨Z810,Z2356,(R Z3902 u72 72),Z810⟩,⟨Z1395,(R u120 Z2679 120),(R Z3988 u96 96),Z1395⟩⟩,⟨⟨(R u65 Z450 65),Z1905,Z3317,(R Z4112 u103 103)⟩,⟨Z658,Z2233,Z3724,Z658⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2376,Z3923,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u120 Z2782 120),Z4036,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u34 (R u1 Z1668 1) 34),Z2965,Z4059⟩,⟨Z539,Z2076,Z3465,Z4138⟩,⟨Z752,Z2270,Z3813,Z752⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2537,Z3948,(R u88 (R u87 Z1156 87) 88)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1742 98),(R u127 Z3057 127),(R Z4078 u96 96)⟩,⟨Z588,(R u34 Z2125 34),Z3589,Z4167⟩,⟨Z788,Z2329,Z3868,Z788⟩,⟨(R u18 Z1293 18),(R u55 Z2613 55),Z3968,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1813 34),Z3177,Z4099⟩,⟨Z643,(R (R Z2195 u47 47) u59 59),Z3641,Z643⟩,⟨(R u18 (R u1 Z833 1) 18),Z2361,(R (R Z3906 u72 72) u103 103),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1401,(R u55 Z2703 55),Z3996,Z1401⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u34 Z1922 34),Z3327,Z4117⟩,⟨Z664,Z2243,Z3739,Z664⟩,⟨(R u87 Z961 87),(R u127 Z2418 127),Z3927,(R u87 Z961 87)⟩,⟨Z1503,(R u63 (R u55 Z2820 55) 63),Z4040,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1536,Z2912,Z4045⟩,⟨Z518,(R u55 (R u40 Z1964 40) 55),Z3415,Z4123⟩,⟨Z678,Z2255,Z3759,Z678⟩,⟨Z1023,Z2435,Z3933,Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1695 65) 98),Z2997,(R Z4065 u96 96)⟩,⟨Z546,Z2089,Z3521,Z4144⟩,⟨Z777,(R (R Z2299 u47 47) u61 61),Z3833,Z777⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),Z3954,Z1235⟩⟩,⟨⟨(R u65 Z238 65),Z1763,Z3071,Z4083⟩,⟨Z621,(R u98 Z2145 98),Z3614,Z621⟩,⟨Z793,Z2335,Z3879,Z793⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2642 u119 119),Z3975,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),Z1860,Z3220,(R Z4104 u103 103)⟩,⟨Z650,Z2219,Z3697,Z650⟩,⟨(R u82 (R u65 Z862 65) 82),Z2367,(R Z3912 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1447,(R (R Z2747 u119 119) u125 125),Z4006,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1629 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),(R Z4050 u96 96)⟩,⟨Z525,(R u40 Z2013 40),Z3439,Z4128⟩,⟨Z713,Z2259,Z3764,Z713⟩,⟨(R u87 Z1065 87),(R Z2484 u128 128),Z3939,(R u87 Z1065 87)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1731 98),(R Z3017 u90 90),(R Z4069 u96 96)⟩,⟨Z554,Z2102,Z3559,Z4153⟩,⟨Z781,Z2313,Z3854,Z781⟩,⟨Z1259,(R u98 (R u82 Z2586 82) 98),Z3959,Z1259⟩⟩,⟨⟨Z282,Z1792,(R (R Z3096 u59 59) u64 64),Z4090⟩,⟨Z628,(R u98 Z2154 98),Z3619,Z628⟩,⟨Z797,Z2343,(R Z3897 u72 72),Z797⟩,⟨(R Z1392 u95 95),Z2647,Z3983,(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1898,(R (R Z3227 u125 125) u128 128),(R Z4108 u103 103)⟩,⟨Z654,Z2223,Z3718,Z654⟩,⟨(R u18 Z890 18),Z2371,Z3918,(R u18 Z890 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2753,Z4016,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1659,(R Z2960 u125 125),Z4055⟩,⟨Z531,(R u40 Z2029 40),Z3460,Z4134⟩,⟨(R (R Z747 u31 31) u47 47),Z2266,Z3794,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2488,Z3945,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1737 98),(R u127 Z3051 127),(R Z4074 u96 96)⟩,⟨Z558,Z2114,Z3575,Z4159⟩,⟨Z785,(R Z2325 u125 125),Z3861,Z785⟩,⟨(R Z1282 u90 90),(R u55 Z2600 55),Z3964,(R Z1282 u90 90)⟩⟩,⟨⟨(R u87 Z343 87),(R u40 (R u34 Z1810 34) 40),(R Z3119 u128 128),Z4094⟩,⟨Z634,Z2174,Z3635,Z634⟩,⟨Z816,Z2357,(R (R Z3903 u72 72) u96 96),Z816⟩,⟨Z1397,(R u120 Z2690 120),Z3992,Z1397⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1911 34),Z3321,(R Z4113 u103 103)⟩,⟨Z659,Z2236,Z3733,Z659⟩,⟨Z917,Z2377,Z3924,Z917⟩,⟨(R (R Z1497 u95 95) u125 125),(R u120 Z2793 120),Z4037,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1669 1) 34),Z2966,Z4060⟩,⟨Z541,Z2080,Z3467,Z4139⟩,⟨(R Z773 u95 95),Z2273,Z3816,(R Z773 u95 95)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z2538,(R Z3949 u103 103),(R u88 (R u87 Z1158 87) 88)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R Z1745 u66 66) 98),(R u127 Z3061 127),(R Z4079 u103 103)⟩,⟨Z589,(R u34 Z2128 34),Z3591,Z589⟩,⟨Z789,Z2330,Z3873,Z789⟩,⟨Z1311,Z2622,(R Z3969 u103 103),Z1311⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1827 98),(R (R Z3198 u61 61) u64 64),Z4100⟩,⟨Z645,(R (R Z2196 u47 47) u59 59),Z3644,Z645⟩,⟨(R u18 (R u1 Z836 1) 18),Z2362,(R Z3907 u72 72),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1404,(R u55 Z2704 55),Z3998,Z1404⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1936 98),Z3333,Z4118⟩,⟨Z665,Z2250,Z3741,Z665⟩,⟨(R u87 Z962 87),(R u127 Z2420 127),(R Z3928 u103 103),(R u87 Z962 87)⟩,⟨Z1504,(R u63 (R u55 Z2823 55) 63),Z4041,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2922,Z4047⟩,⟨Z519,(R u55 (R u40 Z1968 40) 55),Z3427,Z4124⟩,⟨Z694,Z2256,Z3760,Z694⟩,⟨(R Z1046 u23 23),(R (R Z2458 u47 47) u64 64),Z3934,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u34 Z1719 34),(R Z3013 u90 90),(R Z4066 u96 96)⟩,⟨Z548,Z2091,Z3524,Z4148⟩,⟨Z778,(R (R Z2300 u47 47) u61 61),Z3835,Z778⟩,⟨Z1236,(R u34 (R u18 Z2561 18) 34),Z3955,Z1236⟩⟩,⟨⟨(R u65 Z239 65),Z1764,(R (R Z3092 u59 59) u64 64),Z4084⟩,⟨Z622,(R u98 Z2148 98),Z3615,Z622⟩,⟨Z794,Z2337,Z3881,Z794⟩,⟨(R Z1388 u95 95),(R Z2643 u119 119),Z3976,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),Z1866,(R (R Z3224 u125 125) u128 128),(R Z4105 u103 103)⟩,⟨Z651,Z2220,Z3703,Z651⟩,⟨(R u82 (R u65 Z864 65) 82),Z2368,(R Z3913 u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4008,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4051⟩,⟨Z528,(R u40 Z2016 40),Z3445,Z4131⟩,⟨Z719,Z2261,Z3765,Z719⟩,⟨Z1069,(R (R Z2485 u104 104) u128 128),Z3940,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1732 98),(R u127 Z3045 127),(R Z4070 u96 96)⟩,⟨Z555,Z2103,Z3564,Z4155⟩,⟨Z782,Z2320,Z3858,Z782⟩,⟨Z1273,(R u98 (R u82 Z2587 82) 98),Z3960,Z1273⟩⟩,⟨⟨Z300,(R Z1794 u103 103),Z3105,Z4091⟩,⟨Z630,(R u98 Z2157 98),Z3620,Z630⟩,⟨Z804,Z2345,(R Z3899 u72 72),Z804⟩,⟨(R Z1393 u95 95),(R Z2670 u56 56),Z3984,(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1900 u103 103),(R u127 Z3258 127),(R Z4109 u103 103)⟩,⟨Z656,Z2229,Z3719,Z656⟩,⟨(R u18 Z894 18),Z2374,Z3919,(R u18 Z894 18)⟩,⟨Z1481,(R Z2776 u56 56),Z4034,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u34 (R u1 Z1663 1) 34),(R Z2961 u125 125),Z4056⟩,⟨Z532,Z2064,Z3462,Z4135⟩,⟨(R (R Z748 u31 31) u47 47),Z2267,Z3799,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2511,(R Z3946 u96 96),(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1739 98),(R u127 Z3055 127),(R Z4076 u96 96)⟩,⟨Z562,Z2115,Z3578,Z4160⟩,⟨Z786,(R Z2326 u125 125),Z3864,Z786⟩,⟨(R Z1285 u90 90),(R u55 Z2601 55),(R Z3966 u96 96),(R Z1285 u90 90)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R u40 (R u34 Z1811 34) 40),(R Z3120 u128 128),Z4097⟩,⟨Z637,(R (R Z2191 u47 47) u59 59),Z3637,Z637⟩,⟨(R (R Z824 u72 72) u96 96),Z2358,(R Z3904 u72 72),(R (R Z824 u72 72) u96 96)⟩,⟨Z1399,(R Z2697 u84 84),(R Z3993 u103 103),Z1399⟩⟩,⟨⟨Z471,(R u40 (R u34 Z1916 34) 40),Z3323,Z4114⟩,⟨Z660,Z2240,Z3735,Z660⟩,⟨(R Z940 u23 23),(R u127 Z2411 127),(R Z3925 u96 96),(R Z940 u23 23)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2804 u86 86),(R Z4038 u103 103),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 (R u65 Z1689 65) 98),Z2977,Z4062⟩,⟨Z543,Z2083,Z3491,Z4140⟩,⟨(R Z774 u95 95),Z2275,Z3817,(R Z774 u95 95)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z2539,Z3950,(R u88 (R u87 Z1161 87) 88)⟩⟩,⟨⟨(R u1 Z212 1),Z1746,(R u127 Z3062 127),(R Z4080 u103 103)⟩,⟨Z590,(R u34 Z2131 34),Z3595,Z590⟩,⟨Z790,Z2331,Z3874,Z790⟩,⟨Z1341,Z2628,Z3970,Z1341⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1828 98),(R (R Z3199 u61 61) u64 64),Z4101⟩,⟨Z646,Z2197,Z3651,Z646⟩,⟨(R u18 (R u1 Z838 1) 18),Z2363,(R Z3908 u72 72),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1413,Z2706,Z3999,Z1413⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3337,Z4119⟩,⟨Z666,Z2252,Z3745,Z666⟩,⟨(R Z967 u84 84),(R u127 Z2424 127),Z3929,(R Z967 u84 84)⟩,⟨Z1506,(R (R u55 (R Z2829 u23 23) 55) u56 56),Z4042,Z1506⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
