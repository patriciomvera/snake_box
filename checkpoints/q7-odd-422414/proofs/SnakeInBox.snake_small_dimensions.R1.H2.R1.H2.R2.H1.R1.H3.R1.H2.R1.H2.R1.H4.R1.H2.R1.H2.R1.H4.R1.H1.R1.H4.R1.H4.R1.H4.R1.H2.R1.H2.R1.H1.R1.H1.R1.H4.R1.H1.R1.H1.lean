import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128652524994576) (lf 155655) (lf 155655)) (lf 6912532487) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 3288653839) (lf 118211795902611) (lf 139104597278908)) (node (lf 47830836371463) (lf 1499191) (lf 51133398278219) (lf 3473719)) (node (lf 120409073868947) (lf 68723570860085) (lf 66528037642281) (lf 3408231))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 129207314800843) (lf 68727597867061)) (node (node (lf 79724190736521) (lf 1917034) (lf 79724190736521) (lf 79724190736521)) (lf 7583703081) (lf 6241853525) (lf 3260675)) (node (lf 118209782145159) (lf 1515577) (lf 68725718605901) (lf 3506497)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 1925227) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 119857371365406) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 5302214671) (lf 1135041812513849524)) (node (lf 5570453523) (lf 11289668611578937106450) (lf 48934106587159) (lf 3359007)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 6375989279) (lf 3440975)) (node (lf 10805829783) (lf 1745097) (lf 1941613) (lf 3309941))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 1513252360850833424) (lf 136904768684216)) (node (lf 99516339658901) (lf 7852171315) (lf 66526426882133) (lf 3211559)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3211609)) (node (lf 88521357631633) (lf 118210990497927) (lf 138554573168812) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 15638012041) (lf 133605898215603)) (node (node (lf 87420906365067) (lf 128657222615126) (lf 87420906365067) (lf 87420906365067)) (lf 166029477330958) (lf 133605361377491) (lf 1056863)) (node (lf 87421443301523) (lf 30239992635415) (lf 12765570287405265141786) (lf 3359035)) (node (lf 8043618172539944263826) (lf 8389107765) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 128657491869899) (lf 139104933028083)) (node (node (lf 720655664502898824) (lf 2064508) (lf 720655664502898824) (lf 720655664502898824)) (lf 131953275011240) (lf 14832804051) (lf 3350935)) (node (lf 7896026205551489900678) (lf 3825655833) (lf 139103053766869) (lf 3195205)) (node (lf 8117414155484147122316) (lf 12483739806) (lf 1630362445917470762) (lf 3285391))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 113813078204559) (lf 13872528070710125199448)) (node (lf 10403111059) (lf 102816485367955) (lf 12617996333166656897046) (lf 3490079)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 194621209362531) (lf 3244369)) (node (lf 10671546511) (lf 56630151028807) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 95117487743115) (lf 1523770) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 63227757764691) (lf 68727329366077)) (node (lf 954862087519248530) (lf 7852236853) (lf 12691900403601361141784) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 12685107371) (lf 127558852821190) (lf 3473755)) (node (lf 368681) (lf 127007486173319) (lf 132507057856689) (lf 3473791)))) (node (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 126456052383911) (lf 58829979623499) (lf 1099011914909499570)) (node (node (lf 113810124972175) (lf 138552827412566) (lf 113810124972175) (lf 113810124972175)) (lf 7583703085) (lf 1089990970954121427) (lf 1056893)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 120410684874907) (lf 3506491)) (node (lf 1286173) (lf 103916399665309) (lf 136904835915945) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 630859) (lf 139104664576181)) (node (node (lf 792721505079361672) (lf 138553901154406) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284441139) (lf 16443449557) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 3825639449) (lf 138553297944788) (lf 3162439)) (node (lf 18144022454287) (lf 3825606689) (lf 130307900334251) (lf 3359091))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 13893189774) (lf 136905641238745)) (node (lf 14161240211) (lf 133603213598867) (lf 119311441748119) (lf 3293473)) (node (lf 17044376608779) (lf 1116994424628740248) (lf 16242229475) (lf 3342675)) (node (lf 18144022437905) (lf 56630151012359) (lf 13429788191944845393964) (lf 3539321))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 50033618214931) (lf 14020102025498824769596)) (node (lf 17044108140551) (lf 16443154611) (lf 119311441666201) (lf 3457327)) (node (lf 102814874558611) (lf 12550824091) (lf 127008761233574) (lf 3293533)) (node (lf 1482925) (lf 1035945575462789254) (lf 16175169712) (lf 86871082516496)))) (node (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 58829979607051) (lf 66528306159701)) (node (node (lf 927820697673220230) (lf 131956025983066) (lf 927820697673220230) (lf 927820697673220230)) (lf 925745) (lf 1744981) (lf 3162371)) (node (lf 118208171532435) (lf 12416639127) (lf 120960977551514) (lf 3375425)) (node (lf 121506572230797) (lf 139100906021021) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 110511187370119) (lf 100066161770526) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 893005) (lf 136905641074869)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 16443416725) (lf 3375385)) (node (lf 101715631349911) (lf 8120639513) (lf 6376087631) (lf 3162443)) (node (lf 10551960966121102983182) (lf 1441222253529661472) (lf 129758144512170) (lf 3506547))) (node (node (node (lf 10403045515) (lf 1490998) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 7583948873) (lf 136905574121688)) (node (lf 99516071190675) (lf 1089973376486105234) (lf 118761685926038) (lf 3260709)) (node (lf 32437673615379) (lf 33539064487963) (lf 57731273252903) (lf 3473751)) (node (lf 2214830097) (lf 118211393167559) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 2080497675) (lf 1687630) (lf 2080497675) (lf 2080497675)) (lf 15906218125) (lf 12470512451469814947858) (lf 139104664395965)) (node (lf 30238650327059) (lf 12685058197) (lf 1117012018962530504) (lf 3309875)) (node (lf 120409073885339) (lf 4094124085) (lf 62129454243881) (lf 3260771)) (node (lf 6912548903) (lf 729161) (lf 64329148424243) (lf 117657408552976))))) (node (node (node (node (node (lf 141838208024582) (lf 131951059927056) (lf 141838208024582) (lf 141838208024582)) (lf 56628540137479) (lf 13490512009) (lf 1666395090623021106)) (node (node (lf 5301723143) (lf 138552290541646) (lf 5301723143) (lf 5301723143)) (lf 2886000655) (lf 133605361361107) (lf 139104060407996)) (node (lf 47832447049751) (lf 31339772796967) (lf 12765570287955625001034) (lf 3506487)) (node (lf 120409073868939) (lf 68723570860077) (lf 13282160193960348811304) (lf 3424615))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 120410416439435) (lf 13724918087124272185396)) (node (node (lf 97316511015053) (lf 1966192) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 7852466261) (lf 3285391)) (node (lf 6715326495144419672198) (lf 3825655861) (lf 68725718605853) (lf 3522881)) (node (lf 8117288054694580748428) (lf 1532087) (lf 59930564976683) (lf 3244397))) (node (node (node (lf 900812294652502150) (lf 1294366) (lf 900812294652502150) (lf 900812294652502150)) (lf 3959775243) (lf 5302181903) (lf 1135043461982617780)) (node (lf 10134659219) (lf 11289920813158069854226) (lf 48934106488855) (lf 3408159)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 1859683) (lf 3457359)) (node (lf 10805829775) (lf 1736904) (lf 68727060930667) (lf 3342709))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 1513271052548505616) (lf 1121530463204868280)) (node (lf 117108525703317) (lf 4094107701) (lf 66526426882121) (lf 3309863)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3359067)) (node (lf 88521357598865) (lf 127007083520135) (lf 1974385) (lf 3383707)))) (node (node (node (node (lf 9799024774) (lf 86871619387416) (lf 9799024774) (lf 9799024774)) (lf 127004935774343) (lf 1044953874296258696) (lf 134156727894226)) (node (node (lf 113809185431691) (lf 131955757547606) (lf 113809185431691) (lf 113809185431691)) (lf 166029074677774) (lf 120410953375891) (lf 25636634718)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 121510733439179) (lf 3391803)) (node (lf 8043618172539944263818) (lf 8389107757) (lf 132506789404873) (lf 3178857))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 119860593516682) (lf 136905641320661)) (node (node (lf 792713258540826760) (lf 128658296356966) (lf 792713258540826760) (lf 792713258540826760)) (lf 131953275011216) (lf 16443416787) (lf 3449251)) (node (lf 7896026205551422750854) (lf 8120639543) (lf 121510733455517) (lf 3227973)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 1630362445917274154) (lf 3375473))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 10994736881380184383498) (lf 13893189830) (lf 13872528070710125199416)) (node (lf 12013723795) (lf 133603213615283) (lf 12617996333166656798742) (lf 3522847)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 194621209395299) (lf 3342673)) (node (lf 720663361889681550) (lf 56630687899719) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 63228026200147) (lf 68727329235005)) (node (lf 1237015) (lf 12416622771) (lf 136903762043093) (lf 3359023)) (node (lf 87421711769747) (lf 12685107355) (lf 127558852821158) (lf 3490139)) (node (lf 160532187676712) (lf 127008023044231) (lf 16175169768) (lf 3506559)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 126455112851590) (lf 58829979639883) (lf 133605831098546)) (node (node (lf 113810124955787) (lf 1785946) (lf 113810124955787) (lf 113810124955787)) (lf 401449) (lf 981902380739747986) (lf 8658034801)) (node (lf 100615582834823) (lf 12416639155) (lf 120960977617098) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 136905372803273) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 128653330300956) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 6241755211) (lf 134706483601589)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 14564368533) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 8120639541) (lf 121510666338460) (lf 3211591)) (node (lf 18144022421519) (lf 8657510449) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 9597722763) (lf 113261912113206) (lf 9597722763) (lf 9597722763)) (lf 102266125508746) (lf 13893157006) (lf 136905641238713)) (node (lf 14161436819) (lf 837769598330101906) (lf 119311441649815) (lf 3178789)) (node (lf 32437673631771) (lf 1116994424628641944) (lf 16242262243) (lf 3359063)) (node (lf 2214846489) (lf 56630687883271) (lf 13429788193594314162220) (lf 3187075))) (node (node (node (lf 1140973575) (lf 138550948364346) (lf 1140973575) (lf 1140973575)) (lf 15906250925) (lf 63227757748243) (lf 14020102025498287898684)) (node (lf 30238650343447) (lf 12685090997) (lf 136903762043033) (lf 3522863)) (node (lf 120407060603027) (lf 12550758555) (lf 1908841) (lf 3318163)) (node (lf 12081004712) (lf 1646665) (lf 16175136944) (lf 100065222246416)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 12175256455500821782538) (lf 66528306159669)) (node (node (lf 927828394321764490) (lf 136354072559706) (lf 927828394321764490) (lf 927828394321764490)) (lf 7583703057) (lf 5973385299) (lf 3187075)) (node (lf 118209782145171) (lf 12282388631) (lf 120410617757850) (lf 3408193)) (node (lf 121506840682637) (lf 139100905971869) (lf 1080992019110232232) (lf 3457387))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 7315628109) (lf 139104664330421)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3522841)) (node (lf 101715094462601) (lf 66524279021593) (lf 6376087583) (lf 3244363)) (node (lf 10551960966121102950414) (lf 1441222253261226016) (lf 1062978719843958954) (lf 3539315))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 7583948817) (lf 136905574121656)) (node (lf 117108257235091) (lf 1482805) (lf 118761685827734) (lf 3309861)) (node (lf 50029859659795) (lf 33539064422427) (lf 56631493189671) (lf 3490135)) (node (lf 2214797329) (lf 127007486189767) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 8707709976289488486540) (lf 12470512453668838203410) (lf 139104127525053)) (node (lf 47830836371475) (lf 16443220149) (lf 977398781112287384) (lf 3359031)) (node (lf 120407194820755) (lf 4094124077) (lf 66527500755017) (lf 3309923)) (node (lf 56628540153895) (lf 860233) (lf 63228563054643) (lf 119856431841296))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 10847144912192706764806) (lf 15638143177) (lf 134706483716307)) (node (node (lf 5301854223) (lf 1753174) (lf 5301854223) (lf 5301854223)) (lf 166029477363750) (lf 120410819158163) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 31339772796951) (lf 12765570287955625000986) (lf 3522871)) (node (lf 6862900449933387776138) (lf 68723570860061) (lf 13282196222757367775272) (lf 3457383))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 129206509461643) (lf 13724936101522781667380)) (node (node (lf 97316511015049) (lf 1982578) (lf 97316511015049) (lf 97316511015049)) (lf 132503030800529) (lf 7852499029) (lf 3293443)) (node (lf 7895918115861830975622) (lf 66524279136309) (lf 12839352759550854397980) (lf 3547567)) (node (lf 8117414157133615939732) (lf 1532063) (lf 58830516477995) (lf 3309933))) (node (node (node (lf 1138699) (lf 126454441230366) (lf 1138699) (lf 1138699)) (lf 7181131819) (lf 43435743043599) (lf 2039929)) (node (lf 12013707411) (lf 11289920815357093109778) (lf 47834326425623) (lf 3440927)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 63229100089443) (lf 3490127)) (node (lf 10671579287) (lf 1630279) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 113262180548666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 1728595) (lf 2072701)) (node (lf 810733705035423890) (lf 7852204085) (lf 66526426882073) (lf 3162411)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 128108608643271) (lf 3391835)) (node (lf 88521223381137) (lf 127008023109831) (lf 62129722695729) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 1663051) (lf 134156727894194)) (node (node (lf 87420906365063) (lf 133055269191766) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 133605092909203) (lf 8658067577)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 121510733439131) (lf 3440955)) (node (lf 8043618171440365453450) (lf 8389107741) (lf 132506789404841) (lf 3211625))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 128656686538890) (lf 136905641320629)) (node (node (lf 792721505079378060) (lf 131956831289446) (lf 792721505079378060) (lf 792721505079378060)) (lf 131953274978448) (lf 14295916693) (lf 3482023)) (node (lf 1253401) (lf 66524279136297) (lf 139103053766813) (lf 3293509)) (node (lf 1302559) (lf 4094107681) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 113813011087502) (lf 13872528070710125068344)) (node (lf 14161207443) (lf 133602810945683) (lf 12617996332616565440534) (lf 3178785)) (node (lf 1269787) (lf 833265998702641304) (lf 133606435250403) (lf 3162451)) (node (lf 1318945) (lf 56630687948871) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 94567664820362) (lf 128655343566906) (lf 94567664820362) (lf 94567664820362)) (lf 15906218155) (lf 63227623530515) (lf 14020102025498824900700)) (node (lf 17044108140563) (lf 12685058227) (lf 119311441764505) (lf 3408175)) (node (lf 87421711769739) (lf 103916399648923) (lf 1044962122311188646) (lf 3178845)) (node (lf 1417385) (lf 963883583378350214) (lf 132506990739632) (lf 3539327)))) (node (node (node (node (lf 4764852231) (lf 1245208) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 50033081278475) (lf 2007157)) (node (node (lf 113810124955783) (lf 126458467762266) (lf 113810124955783) (lf 113810124955783)) (lf 7583703081) (lf 1089988771796639890) (lf 1056889)) (node (lf 118207768879239) (lf 101717107957911) (lf 990912328639266970) (lf 3277117)) (node (lf 121506840682651) (lf 103916399599773) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 110510650499207) (lf 136349911810076) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 7315497035) (lf 139104933028053)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 16443482325) (lf 3211535)) (node (lf 84122774184073) (lf 3825541145) (lf 138553297895580) (lf 3293511)) (node (lf 17044242358287) (lf 1441222253529727024) (lf 129207851638955) (lf 3424627))) (node (node (node (lf 10403029131) (lf 117659958689846) (lf 10403029131) (lf 10403029131)) (lf 128655344107691) (lf 113813011087502) (lf 136905641107641)) (node (lf 7748434236364146507923) (lf 1089973376620331187) (lf 118211661586583) (lf 3195173)) (node (lf 50029859676187) (lf 1531963) (lf 1892455) (lf 3408215)) (node (lf 2214846481) (lf 12027664488512367419398) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 2080514063) (lf 117661569302606) (lf 2080514063) (lf 2080514063)) (lf 12684992653) (lf 63228026183699) (lf 139104664527069)) (node (lf 47830836387863) (lf 12416622741) (lf 136903762026649) (lf 3162419)) (node (lf 102814874558603) (lf 846779546229620890) (lf 66528037642343) (lf 3514795)) (node (lf 1368103) (lf 5973286983) (lf 132506990739632) (lf 102264245534736)))) (node (node (node (node (lf 9597689991) (lf 133051108442136) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 12175328513094859710474) (lf 68727329415221)) (node (node (lf 927828394254614662) (lf 138553095848026) (lf 927828394254614662) (lf 927828394254614662)) (lf 7583703085) (lf 6241820755) (lf 3195139)) (node (lf 118208171532423) (lf 12282290327) (lf 1810525) (lf 3440961)) (node (lf 121506572181645) (lf 139100905906333) (lf 1117020816129196200) (lf 3506539))) (node (node (node (lf 110511187435657) (lf 113260301500446) (lf 110511187435657) (lf 110511187435657)) (lf 3959791659) (lf 1695823) (lf 1135043461982863540)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 1761367) (lf 3244315)) (node (lf 119307280507017) (lf 94300641405253634983526424) (lf 6376054863) (lf 3342667)) (node (lf 10551960965571011592206) (lf 696393) (lf 129758144315562) (lf 3228021))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 7583932433) (lf 136905573990584)) (node (lf 99516339626131) (lf 3825639475) (lf 118211594469526) (lf 3326245)) (node (lf 32437673615371) (lf 32439015923739) (lf 1612345848116297798) (lf 3539287)) (node (lf 10625473221738958618640) (lf 113812943986823) (lf 131957302050988) (lf 3441021))) (node (node (node (lf 5301723147) (lf 128656685744206) (lf 5301723147) (lf 5301723147)) (lf 3288686631) (lf 120410953392339) (lf 139104597410012)) (node (lf 47832446984211) (lf 16443154581) (lf 1117012018828214424) (lf 3408183)) (node (lf 120407194820747) (lf 4094124061) (lf 66527500754985) (lf 3342691)) (node (lf 3691307015) (lf 7047159881) (lf 1666395641519816786) (lf 1179664))))) (node (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 14564270217) (lf 134706483585203)) (node (node (lf 81605370651179753903570950) (lf 126458199326806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 166029477363726) (lf 133604958691475) (lf 1139544861982818492)) (node (lf 84023517438318590189256710) (lf 31339772698647) (lf 12765570287955624935450) (lf 3211577)) (node (lf 8043492070650799079562) (lf 4094074909) (lf 13282196226605859799080) (lf 3506535))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 129207314768011) (lf 13724936103172250435636)) (node (node (lf 6493974569610265067656) (lf 2031736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318323159184) (lf 14564368595) (lf 3326211)) (node (lf 7896026205551489900690) (lf 3825655849) (lf 12839492372788570325020) (lf 3178821)) (node (lf 8117414157133615939724) (lf 1499295) (lf 1630362445917470794) (lf 3342701))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 7181000715) (lf 12322848423038629232654) (lf 66528306077753)) (node (lf 14161191059) (lf 133602945179827) (lf 12617996333166656897094) (lf 3473695)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 194620672491619) (lf 3211601)) (node (lf 10671579279) (lf 47834058006599) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 50033618231379) (lf 68727329366109)) (node (lf 954862087250813074) (lf 4094074901) (lf 12691760790363645214744) (lf 3244331)) (node (lf 85231410240267290920763402) (lf 12685107379) (lf 128108608413863) (lf 3440987)) (node (lf 88521290514584) (lf 118211393151111) (lf 13577380161132188991536) (lf 3441023)))) (node (node (node (node (lf 1006706695) (lf 113259898847256) (lf 1006706695) (lf 1006706695)) (lf 100066833784966) (lf 50033081294923) (lf 134156727763122)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 401453) (lf 133605361344659) (lf 8658067569)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 121510733373595) (lf 3473723)) (node (lf 8043618172539877081226) (lf 95509714816837451367415836) (lf 136904835915977) (lf 3228009))) (node (node (node (lf 7305658333200028598407) (lf 1277980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 128657491845258) (lf 139104664576213)) (node (node (lf 792721505079378056) (lf 136354877866086) (lf 792721505079378056) (lf 792721505079378056)) (lf 1466419) (lf 14832836821) (lf 3514795)) (node (lf 48932092911641) (lf 66524279136281) (lf 139103053717661) (lf 3342661)) (node (lf 18144022454295) (lf 4094042145) (lf 130307900334283) (lf 3482023))) (node (node (node (lf 5033385995) (lf 138549069316126) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 113813011087502) (lf 13872528070709319761976)) (node (lf 12013756563) (lf 133602945163411) (lf 119311441748167) (lf 3244321)) (node (lf 17044376608787) (lf 1116994424628740264) (lf 15705358563) (lf 3293523)) (node (lf 2214846493) (lf 47834057990151) (lf 13429734148749316948012) (lf 3506553))) (node (node (node (lf 94568470126730) (lf 131953878499386) (lf 94568470126730) (lf 94568470126730)) (lf 12685025453) (lf 63228026216531) (lf 14020102025498824900668)) (node (lf 30238247673875) (lf 12148170901) (lf 136903762043081) (lf 3440943)) (node (lf 120407194837147) (lf 12550824107) (lf 127558852591782) (lf 3244381)) (node (lf 1482921) (lf 1035941177416278150) (lf 132506990739632) (lf 85771570872336)))) (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 58829174300683) (lf 68727597867123)) (node (node (lf 711647915559436422) (lf 128657491050586) (lf 711647915559436422) (lf 711647915559436422)) (lf 401425) (lf 1089990970819895442) (lf 1056881)) (node (lf 118209782161559) (lf 12416639143) (lf 120960977617050) (lf 3350935)) (node (lf 86322065875085) (lf 139100906021037) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 92919001325703) (lf 138548935098396) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 761933) (lf 139104933028021)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 63225475784723) (lf 14832803989) (lf 3277079)) (node (lf 101715094462613) (lf 8120639529) (lf 6376087639) (lf 3342663)) (node (lf 10551960966121102983190) (lf 1441222253529727008) (lf 129758144512202) (lf 3473779))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 128654404575370) (lf 7583948877) (lf 136904835801273)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 118761685926086) (lf 3227941)) (node (lf 50031738724379) (lf 33539064487979) (lf 57731273482279) (lf 3424599)) (node (lf 2214830105) (lf 12027736546106405347334) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 5301739535) (lf 119860592590926) (lf 5301739535) (lf 5301739535)) (lf 15906349229) (lf 12470404365078758055954) (lf 139104664527037)) (node (lf 47832447000599) (lf 16443187381) (lf 136903761928345) (lf 3277107)) (node (lf 120407060603019) (lf 1548349) (lf 62129454243913) (lf 3162467)) (node (lf 3691323431) (lf 7047028807) (lf 1990771) (lf 113259361976336)))) (node (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 12175328519691929477130) (lf 68727597867093)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 7852433491) (lf 3227907)) (node (lf 118209782210711) (lf 828762948696850582) (lf 68725718605909) (lf 3473729)) (node (lf 121508719730837) (lf 851282596235411612) (lf 1117024664621220008) (lf 3539307))) (node (node (node (lf 110512261177481) (lf 117658348077086) (lf 110512261177481) (lf 110512261177481)) (lf 7181017131) (lf 5302214727) (lf 1117027414004367540)) (node (node (lf 5570256915) (lf 138555109113976) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 48934106587207) (lf 3391773)) (node (lf 119307817394313) (lf 101717107974297) (lf 6376054815) (lf 3359055)) (node (lf 10805829787) (lf 178126521466952) (lf 129207784521898) (lf 3277173))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 7583899665) (lf 1121530463204868280)) (node (lf 117108525670547) (lf 4094074931) (lf 1777753) (lf 3162407)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3178841)) (node (lf 88521357631641) (lf 127008023060679) (lf 138554371817644) (lf 3539325))) (node (node (node (lf 2080497671) (lf 131955220676686) (lf 2080497671) (lf 2080497671)) (lf 3288686607) (lf 133605092925651) (lf 139104597409980)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 1794139) (lf 3424567)) (node (lf 120409073901723) (lf 8389107771) (lf 66528037642313) (lf 3359079)) (node (lf 6912663591) (lf 14564270279) (lf 1666395641519816754) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff2460c48909ad 0x1f8c3bf429b8536 0x1b063f186c08eff 0x1f3437748c38e32) (w 0x231e02d8450918b 0x232644f8575114d 0x6da465c7e30e31 0x1ac439148cd82c2)) (q (w 0xeec35787208e47 0x1f343e547218d92 0x192c467c71d0f97 0x8c22948d18776) (w 0x23560b0886891a7 0xf0a46bc54d0ad1 0x1f8c37548d989e2 0x23762ba864891b7))) (q (q (w 0x1ace35987e10d15 0x114246fc7e30f8d 0x1f8c3f048e180e2 0x1c263f1870891c7) (w 0x7ac39687730db5 0x1ab43c248e5877e 0x1f1a474c56311cf 0x23ae34588e391c6)) (q (w 0x232c37548ed91ba 0x237e46f86fa8dd7 0x112a477c4210a25 0xf9422548f189aa) (w 0x23d6115859e91e7 0x114a47bc7e30f55 0x1abc3e748f980ba 0x23ee02c84508f9f)))) (q (q (q (w 0x114a47ec6b10d95 0x1f143d148ff811e 0xa12480c5d10dae 0x94229490383fe) (w 0x241e14c83ba920b 0x1fb2484c7eb0d15 0x1b2e365868b0d62 0x242e37887af0d8d)) (q (w 0x114a486c3c508a5 0x45426d490f8122 0x221429b88929223 0x24560b081b89227) (w 0x210a48bc0590a31 0xa1a48cc8930a76 0x7543fe491b848a 0x247e168800a923b))) (q (q (w 0x1b4c37ac7d30de9 0xc2a490c1eb0586 0x159c2ce49238656 0xdfc1da49258802) (w 0x24a617b8642924f 0xa5614a85810bcd 0xb4a495c90b0371 0x9b433f492d85d6)) (q (w 0x1c2438c492f84d6 0x24ce2ea85ea9263 0x1dbc49ac7c50e55 0x24e62928937877e) (w 0x183a49dc4f30cc1 0x17542db493d8c52 0xee446181ba927f 0x250e2c986589283))))) (q (q (q (q (w 0x1d0a4a2c3430281 0x1dd43a247438f5e 0x251e35586fe8e8b 0x25263ec87db0e35) (w 0x252e0b981770015 0x1c423b1c7e30ec5 0x1f6c38547118d5e 0x1daa4a6c6c30e17)) (q (w 0xe6445447118e22 0x1a44454494f90d2 0x254e0ba800a92a3 0x1f9c345495582e2) (w 0x236627688d88fcf 0xa244abc6ad0de1 0x24c43c471f8e3e 0x14f444249598016))) (q (q (w 0x62c004818892b7 0x20f429f88748313 0x150429e883e8317 0x1f8c37d418b8316) (w 0x21d646f830e8df7 0x1c623e7c7cf0c99 0x257e187895d8df6 0x1b2418786af0e05)) (q (w 0x1d5e3e6875692c3 0x259626589638d8a 0x1b123a9c7e30ea5 0x1bbc1444967928e) (w 0x1bc43d787e892d3 0x25ae14486f18d16 0x1d6a379c6b10de5 0xcac44747cf8f9e)))) (q (q (q (w 0x25b63ed87d8911f 0x1972357c6af0d91 0xcac45346c989e6 0x1b524b8c85912df) (w 0x1c1e0f587070faa 0x1b6416286a30ded 0x25ce39383be8d47 0x1aa60f586a90db9)) (q (w 0x197236ec0cd0a2d 0x14fc42149758c52 0x25e624584d892ef 0x1bf2480c90103d5) (w 0x18a4306497b8e16 0x25fe2a685b892fb 0x1d544c0c7db0ec9 0x260e1f284528eab))) (q (q (w 0x15824c2c3d908a5 0x18a432c49878f06 0x262e3a186c69313 0x221a355c6ab130d) (w 0x229a443c88b0b12 0x1a4c453488b8d1a 0x263634a88a6930f 0x3a237fc8c50dfd)) (q (w 0x67e17c84b7033e 0x114c225805d012d 0x1d063e68740896f 0x2252462c4230a25) (w 0xdf441b498f88de 0x232c3f0499186fe 0xe343f0c68b0772 0x21ac1be88309197)))))) (q (q (q (q (q (w 0x26562ba85609327 0xcf2390c7210375 0x25dc442433d8e0e 0x265e2a288468e0f) (w 0x22944ccc5451141 0x267617780e89337 0x267e41781551125 0x2686144890b0375)) (q (w 0x13b44d1c48109b1 0x89411585f2934b 0x1fae3ba87ea934f 0x228a4d4c6cb0375) (w 0x10142f94987930e 0x1eb635687ac9357 0x26b603085bd0aa5 0x16f24d7c58b0815))) (q (q (w 0x1e524d8c26b04ee 0xfa422947958fc6 0x26d62b985f29367 0x26de1c2824506c5) (w 0xd461a981ef06a1 0xeea1a9c2970775 0x26e634482970e3e 0x228a4ddc4650a35)) (q (w 0x1ed24dec5730be6 0x1f8c3d849bf8f9a 0x1f8e2e085f08f63 0x114a4e0c5c10bd9) (w 0x7c41a749c387ce 0x8b4153434f83da 0x271e1138210938b 0x272642b81ff1129)))) (q (q (q (w 0x1f5a4e5c1ff1371 0x8d420549cd8f2a 0x27463e3864e939f 0x1f224e9c02b08a5) (w 0x14e444947c992da 0x1f4c34c49d590f2 0x7ac00186d313af 0x276e11f824713b3)) (q (w 0x1eca4eec6171099 0x1ec43e349df8fb6 0x278e14685f093c3 0x17aa4f2c2450515) (w 0x1f6c3c049e78b82 0xcac45a47b38f66 0x27764ee884e93d3 0x27ae14386eb0771))) (q (q (w 0x1a6634d86990005 0x2a34dc42308a1 0x237c32749ed82f6 0x1a6c00549ef861e) (w 0x1bb24f8c109021e 0xcac40f49f38fb6 0x24c41b149f58652 0x27de12288709263)) (q (w 0xc3a4fcc17f0a2d 0x1ac438949fb83fe 0x1c4e19488108d63 0x1f5a4fec1ff0ac5) (w 0x1ab438049ff8e12 0x17c03085be8d5b 0x280e21084509403 0x281602d805d0b7d))))) (q (q (q (q (w 0x256c489842110f1 0x282619583ba940f 0x193a4e8c57513a1 0x17542dc4a0b8aea) (w 0x1cfe47b873e941b 0x23de43c85411085 0x1a02507c9190842 0xc2a508c61506ee)) (q (w 0x175433e497b92f6 0x285615d86029427 0x144c50bc5290785 0x256e4ad88789433) (w 0xc3250dc3d90895 0x1b4a50ec3b712ba 0x1d360f5874d0fa6 0x1e6a50fc1810a2d))) (q (q (w 0x288e3878a218f5e 0x289634182fb0cf9 0xc2c356c6ad0f09 0xaec1b047858ac6) (w 0x28a612285aa944f 0x16ac511ca2306c5 0x28b63ed87969457 0x12ac24a4a2f8dfa)) (q (w 0x28ce1ed84529463 0x1fe251ac5c10d05 0x1f343cc47f983c6 0x17f42d387b58f6a) (w 0x28e6358835e946f 0x1e5a51dc58b0bd5 0x16b4143879793e6 0x10f404a895893e7)))) (q (q (q (w 0x7fc1854a3d93aa 0x290614685f2947f 0x1ce2521c4b50d05 0x108428d47398fa6) (w 0x291e2b9864e948b 0x200e14c82971005 0x19ca505c6891415 0xf6426d4a498b86)) (q (w 0x2936244851a9497 0x13723e6c7cd0f05 0xf0a527c029005a 0xffc26c4a51895e) (w 0x167252ac3ef14a7 0x295e2f585f10462 0x145a52cc3e709b9 0xa1252dc3c3095e))) (q (q (w 0xffc1e146ff8dfe 0x297e2e089e294bb 0x1902530c4a90785 0x298e32c866105ee) (w 0xaae15681ed0555 0xab62b086ad061d 0xd32532c6150cb1 0x8d42cd4a6785d6)) (q (w 0x146a534c6590cba 0x28842d54a6b884e 0x29be4ab828694db 0xefc00189d70e4d) (w 0xac415c89d88e4f 0x19e417d864293af 0x29ce2a1860c94e3 0x19f253ac3770d05))))))) (q (q (q (q (q (q (w 0x129c2894a778962 0x7fc37f831094f3 0x1bfe45188590532 0x136201fc03f0785) (w 0x23644884a7b8912 0x29f625a860a9223 0x112a53fc4830a2e 0x13bc32c4a818842)) (q (w 0x8d432e4a838b32 0x294c26e4a858cb2 0xc344ae83ba94a7 0x1a8e35181ea92bb) (w 0x2a1e29f80f5036d 0x6e2544c7db0d85 0xdfc0ea8361129a 0x1a2c471864c9517))) (q (q (w 0x1f92546c61711c7 0x1a2c2818a8f9302 0x103c20a87269523 0x2a562a6860a9527) (w 0x145c28980610859 0xc344b381ba952f 0x1a441c683b692cf 0x16b41ae86029533)) (q (w 0x135426984ba9537 0x2a762e185a689a7 0x2a7e01084030085 0x16242f94aa18466) (w 0x1d9654487649547 0x11841df89350e91 0x11c4233872688c3 0x24d614689b48e93)))) (q (q (q (w 0x2a2619c83bb0c9e 0x2a9620981550a0d 0x17cc2f582730bbd 0x1dac3ba8908954f) (w 0x1e6c3d787689553 0x1e6e20985ad0a06 0x1ebe1e1847d0855 0x2c4056801d0085)) (q (w 0x2aae1f284dc803b 0x2ab62298025096d 0x1ee247dc06111f5 0x1ee63b585fd0eea) (w 0x1cf2020c2330081 0xc20e86a70e2e 0x1854157860e955f 0x113e038844e9563))) (q (q (w 0x15aa4b2c965036d 0x2a2559c2090b1a 0x8941094ab580ce 0x1a2c3f5875a956f) (w 0x2ae636588cc8fd7 0x1f9255dc7e50d15 0x1f6634587d90fb6 0x1cbc1df47e58cda)) (q (w 0x2af63eb866e8e5f 0x19ca55fc31b09b1 0x22c22849499292 0x2b0e3ba875a9583) (w 0x1fb23f4c7e90d15 0x1a2c1b28ac58d62 0xd844ff8672958f 0x1c9438249ff870a))))) (q (q (q (q (w 0x1a2c18687ed0e0b 0x2b2e07b832f1593 0x2b3626b802b09b1 0x2b3e22880270895) (w 0x135a568c7050621 0xfc2569cacd07de 0x6da56ac44b159e 0x15d42ae4ad78206)) (q (w 0x15ac113866095b3 0xc4c3064adb8b22 0x1644104856a95bb 0x18b4163860c95bf) (w 0x1cae39583be95c3 0x2b8e2b5802d07d9 0xfa42b84ae58ad2 0x15a447a857095cf))) (q (q (w 0x2ba62c4865891eb 0x2bae1f489050ae1 0xd92576c6290cf9 0xd1c27d436582c2) (w 0x2bc62a1855c95df 0x13f2579c1610a0d 0x2bd626b84dd022e 0x182a396c72d077d)) (q (w 0xbc43214af78a86 0x193a57cc60b0c26 0x86c2c348eb91d6 0x17c210dc55d0ac6) (w 0x13d432e4afb84d2 0x2bfe2b985ea95fb 0x146a3b5c7750ed5 0x2b143454b018306)))) (q (q (q (w 0x2bee57d85bc958b 0x1e1c581c5730ab9 0x1d6e3ad87750bd6 0x6a23bac1030619) (w 0x38c25d4b0580da 0x2b165628360960f 0x10aa584c5290cf9 0x2c2e2dc85b700c6)) (q (w 0x14123a0c7410f05 0x17b23c1c68b151e 0xf9426b4a8f8ae6 0x2c3e2c485ea961b) (w 0x2672588c3290775 0x28f448c499d818a 0x29c625a8a70947b 0x2372589c6971145))) (q (q (w 0x4344d248dd8d26 0x2c561ed89ae934b 0xa52466c53b1199 0x1a4446542958d26) (w 0x1a9635280029197 0xa353c6a70005 0x1a7c001469d8d3a 0xe35080028d3f)) (q (w 0x7aa350c6d303d5 0x1b5c0f546d38daa 0x1b5e36c81ea8dab 0xefa0f5c6db03d5) (w 0x1fb434543bf8e52 0x1afe3ed86be8d17 0x1dda35dc7250d75 0x1f4c39846d98fa6)))))) (q (q (q (q (q (w 0x1b7e3e986de8db7 0x1a72372c7d30dc9 0x1f54369469d8faa 0xefe3ea83be8da7) (w 0x1ef2392c7c50f1d 0x1f1434f47298f8a 0x1b563e286d48d3f 0x1de2395c7c50e55)) (q (w 0x1ea400147318f52 0x1b5e3d486d68007 0x1cd2368c7730da1 0x1dcc3a747358ee6) (w 0x1dc63b987708e9f 0x1cb2352c7730d49 0x1c5c353472d8ee6 0x1c5e11589248d4f))) (q (q (w 0x2b5a3b9c691124d 0x17c4d647778a7e 0x138c270872c8ef3 0x13340da84468f1f) (w 0x26043ab87430a12 0x1ea655d87e70fd2 0x9cc0f6859d0be5 0xc5449647bd8bbe)) (q (w 0x1f1600f8212862b 0x18323e9c37d076d 0x1c623eac49301a6 0x1a9437c47db8d66) (w 0x24961bf83608fdb 0x1dda493c15306c1 0x12a453e49ad82aa 0x1834255861294fb)))) (q (q (q (w 0x111c4c581b895af 0x2c6602e842e962f 0x177258dc4530896 0x1aa258ec68104ee) (w 0x10342284b1f8716 0x2c8e3158ae89643 0x2c961e783c70e4d 0xeea57bc46515ed)) (q (w 0x150c3094b278fb6 0x2cae353877c9653 0x6da596c05b04ad 0x233c32746cb8d96) (w 0xa342b988cf8776 0x1d42597c5f10bd6 0x11943074b318d4e 0x2cd607581ca9667))) (q (q (w 0x2ca615784651651 0x2a9a539c2af14e5 0x28b42d34b378b12 0x2cee1f584dc9673) (w 0x1574281876b0f0d 0xeda3c3c413079a 0x1f8c3394b3d8fb6 0xfc42294b3f851a)) (q (w 0x10bc5a0c05d000a 0x1a025a2cad51687 0xe643404b478956 0x16fc13685e09693) (w 0xf1c5494b4b8b6e 0x150c30a85fc969b 0x2d463968790969f 0x2d4e2e7872d0f49))))) (q (q (q (q (w 0x2d56369878d0b05 0x131c2d38a210eb1 0x11bc20983cd0a8a 0x17342e588e48eb3) (w 0x2c7658e867c96af 0x18d433e4b598c6a 0x1194206851296b7 0x2d7e2108b4a96bb)) (q (w 0x19725b0c46509b1 0x148c2824b638c2a 0xbec3414b6582aa 0x2da617d863e96cf) (w 0x140a3b3c9bf0ecd 0x9c26e47b98f72 0x19f45b4868296d7 0x2a462098a9096d3))) (q (q (w 0x13625b6c2230b05 0x14bc1e14b6f8222 0x1a0a5b9c68316e3 0x2c1a5bac5f104de) (w 0x1e9a5bbc62f08fe 0x12bc53b4b798d52 0x135c066849694ef 0x2df61ef8b7b89b6)) (q (w 0x15a25bfc7a30b9d 0x2e0e1ef8b818b16 0x2e0a5c2c3df0ad1 0x10042f54b878a9a) (w 0x2e2e08884da9713 0x2be25c6c3df09b5 0x15342db4b8f8a9a 0x193c17286249723)))) (q (q (q (w 0x18bc23f860a9727 0x2e4e5c98648972b 0x15ba5cbc11709b5 0x18c43064b9987be) (w 0x2e762ea8a969737 0x5dc5cfc4270a31 0x19245b6864c9743 0x2e8e18282c096db)) (q (w 0x17fc2fe80c108ed 0x2cee0908b3a974b 0x169a5d3c3c509b5 0x1e4a5d4c43b0866) (w 0x19d42f54bab8d52 0x2ebe1ef84d6975b 0x162c529831d0add 0x5dc5264bb187be))) (q (q (w 0x2e7e0c18b9e9767 0x15aa5dac03b0471 0x1a0a5dbc5710802 0xa34057436b86d6) (w 0x2eee33a860a9773 0x136a5dec54d1615 0x2e2426b4bbf87d6 0x2f0e20289329783)) (q (w 0x2f025e2c2af0619 0x18325e0c5d51786 0x19fa5e3c6310596 0x1c641dd46058c0a) (w 0x2f2e06b80d49793 0x1252302c6051615 0x2a225e6c51901a2 0x1dca5e7c7230f96)))))))) (q (q (q (q (q (q (q (w 0x1f825e8c2a1066e 0x4045494bd386fe 0x2f5e1e684c697ab 0x2d5c19b82a10769) (w 0x19cc33886210c3e 0x2df61e08b7c97b3 0x2a9a4e0c5731381 0x3ac5b04bdb8b16)) (q (w 0x2f7e232860097bb 0x24068842d0a31 0xeda5f0ca97092a 0xf0a508c8e31422) (w 0x4745df4be38a56 0x2f9e08e84da97cb 0x83a5f4c5d5161d 0x2fae2b58569005a))) (q (q (w 0x2fb61ef84ef09b5 0x2fbe19084df0cb9 0x2b6c330831717d5 0x3ec26643178ad6) (w 0x164c1e14bf188e6 0x13bc27583c297e7 0x2fde2c7856897eb 0x2efa5c2c58f1709)) (q (w 0xffc5724bf98242 0x13d41e14bfb8ad2 0x12d45314bfd89ee 0x30062c48ae917ff) (w 0x300e1e0859314c5 0x1a0a5e6cbcd0a25 0xeda602c5d91362 0x5cc28b4c0786fe)))) (q (q (q (w 0x302e1bf83b89813 0xc7a606c589062d 0xd0432d4c0f855e 0xe4c3404c118c6e) (w 0x17f260ac6371827 0x17ca60bc7e7137e 0x15cc2b04c19845a 0x197260ec6591837)) (q (w 0xbec3204c1f8682 0x308e1ce86829843 0xd143304c258bb2 0x17b41168660984f) (w 0x522614c5d50b2a 0x15cc4994c2b8076 0x166c0f78640985b 0x30c62a185b8985f))) (q (q (w 0x1fac5ebc46f17ad 0x307e3168c1e8fd7 0xc5a619c48f0c25 0xa8c2fa4c358a9a) (w 0x30e613b8680986f 0xb4a61dc5c10cfd 0xbac067831306e2 0x183a61ec65b0c1e)) (q (w 0x29a61fc62d0596 0xe642994c4180d6 0x310e3148aed0cfe 0xf0a622c5db0cfd) (w 0x1f543054c478906 0x31262a68b848fab 0x15a2625c2310b35 0xffc56a4c4d87ca))))) (q (q (q (q (w 0x129c4774c4f8896 0x314e212844a98a3 0x197262ac26d04a5 0x234c26d4c578c72) (w 0x18d453448d387ce 0x22c22a4c598782 0x25cc39c841c98b7 0x317615185f08e73)) (q (w 0x23ba62fc4230895 0x1aa2630c4b50956 0x2d641e14c638542 0x285c5ad83c296b3) (w 0x31965f1851896b7 0x319e30e82b30bfd 0x31a61e083d916f5 0x1094635c8c70b7d))) (q (q (w 0x2f0c53b84f898db 0x12bc6284c6f8baa 0x31c61ed844a98a3 0x352639c42111e5) (w 0x185c33840db81b6 0x31de1e0853298eb 0x157a631c29d18c5 0xc320fdc57d03f6)) (q (w 0x40c0dd45f98bf2 0x31ee16e892098f3 0x188a63ec025041d 0x114a63fc72d0f82) (w 0x10942284c8180e2 0x123408d84d89907 0x321e315860a990b 0x60428d4c8988fe)))) (q (q (q (w 0x164c5534c8b891e 0x123426c4c8d8786 0x30d62c48c34991f 0xf0a648c4830c15) (w 0x324e2ea8bc314ee 0xf944798b1908a5 0x32561ec8b1a9633 0x11523dec7bd14ad)) (q (w 0x17542f84455881a 0x326637b82c0992f 0xf142ae8573154d 0x9242d64c9b88a6) (w 0x2b9e1068ae6993b 0x302264fc20d0add 0xfa42b74c09891e 0x129c24b4ca1841a))) (q (q (w 0x136c0668b0c9947 0x3245554ca587ca 0x101447a4ca781a2 0x16345204ca98ad2) (w 0x16441a586609957 0x2fde1ed8bf6995b 0x15aa657c37d06c5 0x8941074cb1934e)) (q (w 0x32d61ee84529967 0x2e2a65bc46f0991 0x5ac0e54b8b91b2 0x32ee23784c69973) (w 0x12da4e8c6b313a1 0xd8a65ec3d911a6 0xf6426b47118e22 0x2f0c58d4cbf8912)))))) (q (q (q (q (q (w 0x19d432c4cc187fe 0x33162c985eb1987 0x259a663c6370cb9 0x18c433f4cc981e6) (w 0x333635883629997 0x2a5a667c6ad0ab9 0x2d5a668c3c3094e 0x14125abc6210c3e)) (q (w 0x25c43254cd382ae 0xa4066800a99ab 0x33661f384da99af 0x336e35086e50495) (w 0x16fa66ec33910c1 0x25246054cdf8a9a 0x1bae37582869293 0x33860ac815d0d4d))) (q (q (w 0x338e1998389076d 0xe241db82e50ce1 0xa3c14986a099cb 0x56c0af86a499cf) (w 0x33ae21c85d299d3 0x33b61bc8331076d 0x33be147829303d5 0x2a7c55082370cc1)) (q (w 0x32ce0128cb29543 0x182a678c40d089d 0x1534679c4b1094e 0x154c61e851699eb) (w 0x124a61ec5890ad2 0x12c5574cf7894e 0x33ee52f83b899f3 0x33f628c80d10a25)))) (q (q (q (w 0x131a67fc39b0d01 0x2a7a3aac5090eaa 0x340605480ad045e 0x233e14c8575119d) (w 0x2c411b84090039 0x9bc1398682803b 0x341620283c29a07 0x341e165862d0c19)) (q (w 0x17c257bcaf71539 0x14ec0dc4d0984de 0xf6c1e14d0b82aa 0x25c427988149a1b) (w 0x3240054d0f8652 0x23fe1f388fe9a23 0x2a689ca170a2d 0x1c1c68ac11b0242))) (q (q (w 0x2ffe5ff86589a2f 0x29a268cc8fb0a29 0x16a2617ca63185e 0x1ecc2fe4d1b8b82) (w 0x347e30a865e9a3b 0x1c1c1f38c6d0015 0x12242a88a8111ee 0xf6450c4d218916)) (q (w 0x1c1c5078d211502 0x23da690c91911ee 0x1b5439d4d238896 0x135c66b84da9a4b) (w 0x15cc0fa89ee9a4f 0x291a694c5690ae2 0x293c37d856f0f8e 0xabc065800b061a))))) (q (q (q (q (w 0xcbc69485530c1e 0x12c42758815114e 0x3ac540868909da 0x317c68b885909be) (w 0x2aac48c83e5161a 0x21d2523c8f70e0e 0x15bc197864d03ea 0xf0c5fa8405114e)) (q (w 0x3ac344860f0c2a 0x32c68b885909be 0x8c005810d102a 0x2c3462f8a4708a6) (w 0x1c1c555891907ca 0x34142b44d2991ee 0x2a045238d290aa6 0x23dc38383e5161a))) (q (q (w 0x1c144fd4a479232 0x1a242b9864f0fa2 0x1f4645384df113e 0x282c2e085eb1145) (w 0x1bec51087c70b4e 0x266c3e889fb0e02 0x2a044508a47113e 0xcbc20680eb09be)) (q (w 0x345c42c8bf5114e 0x236440a84dd18be 0x135c48c88f71a46 0x8c00547d18e0e) (w 0x184c22980cb13f7 0x13742a78c5f0fa2 0x246447b87071502 0x17044ff47d1948e)))) (q (q (q (w 0x17c0c185bd10d2 0x20bc06482af0016 0x14ac26c860f029a 0x318452688a90a3a) (w 0x283c69088ef18a2 0x24641f38a470d12 0x23dc3e883d90786 0x231400549ff8e0e)) (q (w 0x2b5c53e84d90196 0xf0c4ff854f19e6 0xf641f38a471232 0x27fe38388f70fa2) (w 0xc3c356c6ad0ac5 0x266c0ff83291417 0x3ac68b8859113e 0x27fc1e284af09b2))) (q (q (w 0x2c4d28815148e 0x1c1c47b87d107ce 0xdf451185ac98c3 0x5340b9882f048a) (w 0x287c28b840d10d2 0x228448c8c610a26 0x291c44f89ff1336 0x1c1c3e883e70016)) (q (w 0xe144174a2391ee 0x318628e852b0ce2 0x286445486891a32 0x23dc1ec8a230846) (w 0x1e044b689190e0e 0x27fc4cd85730aba 0x291c44f87d1078a 0x1c1c275866116c6))))))) (q (q (q (q (q (q (w 0x1454295882e96c7 0xd8a68bc14d02a6 0x1e2435885a90cd2 0x15741228781145a) (w 0x3462690c89f0ae6 0x286427589ff17fe 0x23dc3e883d90846 0x348e51189190e0e)) (q (w 0x5dc17a813701c9 0x25b463085150976 0x194c690855d0f02 0x2d8c68b8d230ae6) (w 0x266c45083c50d12 0x24523889f13fe 0x288c2118a191152 0x246447b87d107b2))) (q (q (w 0x1c1c27584d91086 0xad42be874c81cb 0xd842ae8ba50482 0x1ac43bf87b106c6) (w 0x20bc3ef87d7070a 0x25dc344852b18c2 0x185c24c891909fe 0x345c07288a71a32)) (q (w 0x28644548b0110d2 0x22844cd8a230846 0xf14523889f1232 0x1c1c47b87d107b2) (w 0x39642189ff114a 0x146c26c805f1a21 0x3945078c510b7e 0x1c1c3e883e71232)))) (q (q (q (w 0x291c4ff855111ee 0x1c1c3e883d90786 0x22c005405f91ee 0x23744f085fc81cb) (w 0x23dc288844a8977 0x17c38384cf1232 0x246450785188afb 0x133c5fa8ca88e9b)) (q (w 0x1e062f1805f0e0e 0x17c2678c5f11ed 0x233a3e8c7071232 0x186c39786a90676) (w 0x229c0e884bb0c32 0x23645fa823f102a 0x117c225840d13e6 0x23c3fe829b08ba))) (q (q (w 0x23dc34487d10016 0x137c452848b08ca 0x227c4cd88a1099e 0x122442185530f02) (w 0x1d34383891900be 0x23dc22980710afa 0xcee02f8707099e 0x1e6222ec9e70b4d)) (q (w 0x137c344879f179e 0x1ff40e88bf5114e 0x122c211800b11fe 0x228c47b88d9102a) (w 0x246402f88430676 0x227c4cd845d0e0e 0x154c1e18b83080a 0x12242068a0f1142))))) (q (q (q (q (w 0x246423e833b1146 0x133c225805f0e0e 0x746383805f11ee 0x234c22889170015) (w 0x246402f848b11ee 0x2a19dc1d10e0e 0xcec211845d91a6 0x17c24588f703a2)) (q (w 0xf0a0e8c7071232 0x11f4225833b87b2 0x17c0e8850b11ee 0xee202fc7071232) (w 0x285c4c841d19262 0x287222fc9d517c6 0x257225dc6890652 0x257c1dd457d8652))) (q (q (w 0x1d3608e800a8e0f 0xb4a3c0c0cb0015 0x184c30587d185e2 0x233e2e4866e8fbf) (w 0x137247bc3ff07dd 0x116c3fe491794aa 0x229424486129233 0x257615782bb1263)) (q (w 0x122430582f10c25 0x25de12e89d892bf 0x12244af82d30c25 0x15f6344857c92bf) (w 0x17c4cdc17d13d9 0xca438349e193aa 0x15c4115820e8e0f 0x2cac2a549e78ad2)))) (q (q (q (w 0x4405c82bb13db 0xc2c2b182450486 0x1dfc1428289061e 0xeec38c88db0df6) (w 0xee24f9c1ff0d12 0x5124ffc37d03b2 0xca440a84f301ae 0x283e42c832112e2)) (q (w 0x229440a848d1795 0x26e415782bb03b6 0x27fc4178a0f0616 0x1bbc46d89470e32) (w 0xe9c42c86890512 0x244c08c83a510d2 0x1ff414b81c700e2 0x283e02f89d50122))) (q (q (w 0x2aac2b784a71a09 0x7fc44f83e5194a 0x21644ea8a0f03ea 0x244c02f8119074e) (w 0x28766878858941f 0x27cc0eb88d91029 0x9e40374a23878a 0x1ff42f880ad148f)) (q (w 0xa3414c82971146 0x137426c8a1d1446 0x5ac068889f105e 0x46450781cb194e) (w 0x216448989d50012 0x17c1d28869074e 0x23ec1f3800a941f 0x129c26d48fb88a6)))))) (q (q (q (q (q (w 0x72a511c3e714b2 0x283c51e805f11f6 0x27ca47dc91313aa 0x27ce194829703b6) (w 0x1ff422880571a01 0xf141f2889f13e6 0x28f41d2886913aa 0x2054507811d0016)) (q (w 0x216448988fb0222 0x28f4229805f074e 0x17a47dc9d5141e 0x12141e149f3874e) (w 0x1084540851b07b6 0x285a507c2451142 0x150c0d288a9176e 0xd7c301837706fe))) (q (q (w 0x123c06388a50576 0x16b251ec8fb08ca 0x22842b88a558a86 0x146c20684210892) (w 0x1c644ff882f147a 0x236c3858a2d13be 0x21a450782870dda 0x1ff44ac8297074a)) (q (w 0x1a240388091012a 0x7d421e88fb00be 0x27cc42c81ff113e 0x229415d84ba8ddb) (w 0x20bc4c8860f03ae 0x145c6898be3096a 0x42406580cd102a 0x108c434800b0786)))) (q (q (q (w 0xe9407583e907b6 0x1bb40e5845308a2 0x7fc44f88fb00be 0x26ca25dc9f310b2) (w 0x227c25d899b012a 0x216447d805f03fe 0xa644de44bb93e6 0x239c1428561051a)) (q (w 0x9141b1870f12ae 0x114c21083c51142 0xdf40a684bb159e 0x5fc434816f105e) (w 0x266c04a89b3113e 0x2cd2376c05f11f6 0x1bec144830f00e2 0xa9405749bd91b6))) (q (q (w 0x1b42ee8095007a 0x2c1e180e703e6 0x31c25682fd04f2 0x1a0434184210846) (w 0x145c28c81a5034e 0xdf4454882f0a5a 0x1a241da877306ee 0x1b637688fb00be)) (q (w 0x23ec02f89f10395 0x35c5fe814493e3 0x25644ff882f141f 0x24404a81c90ffa) (w 0x25c4194881513e2 0x17c344806d0642 0x1bb44f98859087a 0x1c44f8881480db))))) (q (q (q (q (w 0x236c4de82890652 0x216402f806d0e32 0x1b637684bb13e6 0x8dc22989f1153d) (w 0x1ff42f98091015e 0xa3414c82971146 0x21a4376805f00da 0x296a036c05f074a)) (q (w 0x122c25dc4d914a6 0x234044800b0ddb 0x256602f81c912b6 0x229423285431429) (w 0x256c526851b0b7e 0x15bc20287ae937b 0x2640138bbf09ba 0x91445089bd00ba))) (q (q (w 0x236c3d882870476 0x272c0fa8719113e 0xca40ed89b90776 0xe9c42c895b0d12) (w 0x72403883a510d2 0x25643fe829700be 0x272e01389109373 0x1b44dc881512b6)) (q (w 0x298c4b849f191f6 0x22a45c587730802 0x20bc5f1852d09e2 0xe9c4ad868913fe) (w 0xa5c02f83a510d2 0x26f412288a093e7 0x1c6446d87b1050e 0x146428d84a913e6)))) (q (q (q (w 0x26402e805b149a 0xa5c4dc881513e2 0x23ec03889590ffa 0x1b41d3885912b6) (w 0x256602f83a510d2 0x1bfc1bf85d51151 0x16dc4de823b06be 0x227c2a288a1084e)) (q (w 0x277c301854313ce 0xaec18686fd0e16 0x119424484d5114a 0x2c07583a510d2) (w 0x2054194811d0232 0xe9c42c895b0222 0xf7c4f346ff80be 0x151422f889f1373))) (q (q (w 0x288438585ad06be 0xaec18687010dfa 0x21644ad88a50aa6 0x21a44508245074e) (w 0xed222fc05f074a 0x1a9467781eb06f6 0x7dc0fe82b90562 0x1c8c382830f061a)) (q (w 0x257c2a185ad0f3e 0x109c450824508be 0x1bfc28d8517081a 0x20540058329008a) (w 0x3ac08e81110232 0x23ec34489590396 0x1b41d3885912b6 0x117e02f83a510d2))))))))) (q (q (q (q (q (q (q (q (w 0xd8c67782430d49 0xac439186b1076a 0x158c3c287890572 0xd8237fc1ff0d12) (w 0x1bfc2a1895d12f6 0xfac50e889f03fe 0x256c26e84d9078a 0x15c237fc00d10b2)) (q (w 0x7d40ff889f07d6 0x25c450e865c8f0b 0x18543c2830b0642 0x26fc30186010a86) (w 0xaec1b0870d128e 0x1bfc2328489114a 0x27840e2882f06fa 0x21a422f814d02de))) (q (q (w 0x17c1d383a510b2 0x1b6036895b11f6 0x7162df8c550b6d 0x15ba22fc7970b55) (w 0xa5c2be46ff880a 0x1c361f285708afb 0xf0a3c2c3c50ac5 0xf944f348fb87be)) (q (w 0x8040fc89d892b3 0x25ee299868092bb 0x196a4dec5450bf9 0x16f24f0c2d905e2) (w 0x1a824f8c40d0b82 0xe9c42c49f38dca 0x28564ef860093ff 0x1b251ec6f30509)))) (q (q (q (w 0x270c0054a5b8382 0x2cae15d830a953f 0x114a588c2991621 0x294c1e14b35899e) (w 0x22925d2cb3516c7 0xabc15d85430c22 0x1bec3bf830b0ac6 0x1a04454461183fe)) (q (w 0xedc5e7c37706fe 0x12c44fa86110e32 0x2e9425784ed09d6 0x1a2459a84dd078a) (w 0xe9c42c806d039a 0x260c44f83a510d2 0x2f3c434461180be 0x20525d2c05f074a))) (q (q (w 0xa5c19487fd03c6 0x73434483b9076e 0x22925e7c05f00da 0x19644b7830b0576) (w 0x1bec3bf85610ae6 0x12a45d28bcf0e32 0xe94434847f0956 0xf641e181ff00be)) (q (w 0x184426c84db078a 0xe9c42c8983113e 0x17c03681c100be 0x1dfe52583c28c23) (w 0x292e202840109b5 0x25bc5d2ca1d0cc1 0x17c1d388590642 0x150c2b5889e979f))))) (q (q (q (q (w 0xc2c30181f503fe 0xeec38c86fb0f62 0x1b40e68689179e 0x21641d288690576) (w 0xf0a3d8c05f074e 0x11943d88bcf9496 0x12ec24488a508fa 0x17c4ea806d037e)) (q (w 0x315613e835e8f63 0x1c6437d87090616 0x20bc194837d076e 0x1ff40f181e1102a) (w 0x21a415d87b1052e 0x21641d281cd0d12 0x12ec24488a5074e 0x275402f806d037e))) (q (q (w 0x5ec37646118c22 0x17c52d861082f7 0x1bb633c8c208c23 0x137426c802711ed) (w 0x23de26f8ba68f63 0x9601280270ae1 0x275624084af09b1 0x184252dc2971815)) (q (w 0x1846036805f0386 0x5bc5d3c52d0a31 0x256c50384509843 0x171c4ec4a078c22) (w 0x318602380bd0562 0x17c3448b1113fd 0x16aa653c06d039a 0x329c38c8795146a)))) (q (q (q (w 0x103421088a1048a 0x77c2968c21102a 0xdf41bf882f1152 0x244c4ad806d00be) (w 0x228251ac3770c22 0xa241228071140e 0xee438c88db050a 0x28d403681cd0532)) (q (w 0x31842d54ca78d12 0x1e54143835f06c6 0x7dc12288db0e12 0x1034450871903fa) (w 0x114450383b9194e 0x17c34488590386 0x18444ad806d039a 0x19ba51aca350532))) (q (q (w 0xe9c51a47c98f92 0x12a424a4a3580be 0x28d41d2886898c3 0x329e4518a3580be) (w 0x17b2687c1ff113d 0x1704146888f110e 0x16ac1dc83b70a8a 0x1c2451087190b5a)) (q (w 0xaec0e6835f0e1e 0x176c0638b04910f 0x1a0428b86831462 0x224441581e10a5a) (w 0x221c1bb837f06fa 0x39c5824887911a 0x302425586310bb6 0x14b434085170d06)))))) (q (q (q (q (q (w 0x20ac447c1df03c2 0x1c4a415c37706fa 0xee41db82970ff2 0x215403681cd0d12) (w 0x1c4e308805f074e 0x123c1e18cb50015 0xabc2a1861314fe 0x1c243ca835f0b5a)) (q (w 0x91444387130e32 0x10342118a071112 0xe9c42a81c308a2 0x256c0df83a510d2) (w 0x18444898a35194e 0x1c4e344805f00da 0x1c4c1bf882b1121 0x108c4448245110e))) (q (q (w 0x21542288a07081a 0x256c6538a350d12 0xe9443481c3074e 0x244c02f806d037e) (w 0x223c41747138c22 0xddc1bf837d1152 0x114421183a510d2 0x1b40df81c3194e)) (q (w 0x18444ad891300be 0xf0c2418d128ff3 0x153c5dd85169057 0x2c6868b89091e) (w 0x20ac1e08cb508a6 0x329c2288423140e 0x17c03681bf0386 0x221e308895b1226)))) (q (q (q (w 0x2226553840108a5 0x2ba43918971076d 0x16b425784b50f3e 0x120c2a1854f0a2e) (w 0x221c44483c314fe 0xe9c0e686890ff2 0x256c6538451081a 0x70c50388a1048a)) (q (w 0x21a4489806d037e 0x6fe308805f074a 0x288438c8cfb0b55 0x1a241af870f0e12) (w 0x329c228840d039a 0x281c450824512b6 0x229415d806d0386 0x18441d28869037e))) (q (q (w 0x70e02f83a710b2 0xf042948b471a25 0x1ff407b857c8c23 0x20bc0ef81e1102a) (w 0x229415d81c306fa 0x21a43898859037e 0x73402f83a7074a 0x16242b5405f80da)) (q (w 0xac41c0835e80db 0x70e1ed86fe837f 0x225a2becb030cb1 0x10041f846898a8a) (w 0x1c3e1ff83f08dff 0x17aa389c5450bfd 0x17640f947f98b26 0x24b4175836f0b72))))) (q (q (q (q (w 0x1f52443c65d150a 0x1a04285888f97ea 0x18341b783670b7e 0x196a448c6290c16) (w 0x2244489c92d1a0a 0x183430580d3110e 0xe5c33f48878c52 0x24b417581f30bb2)) (q (w 0x221a448c65d150a 0x182c069889119e6 0x1782443c6290c1a 0xd340f6822d0be6) (w 0x2ff41e184050cb6 0x244c1b78d070b72 0x183430580d3110e 0x2143f8436f99e6))) (q (q (w 0x1d43fb489180ee 0x26a2448c891107a 0x343c42c4913810a 0xa64081894092b7) (w 0x20bc442868f071a 0x228c42188591152 0x281e08184c89283 0x219441e81531051)) (q (w 0x28d60a9882e9463 0x16e2582c0f30e41 0xfb44f34b478bae 0x2a5ddc42b000a) (w 0x120c5dd842515d6 0x2d1c53483c31912 0x7cc496824f0b7e 0xdbc542865d05d6)))) (q (q (q (w 0x2bae306860b01a6 0x2eee0e680b11239 0xbc09b81a91281 0x26e0c588910136) (w 0x2c403881e51281 0x271c0c5809b0156 0x2c1a688431776 0x14442858427074a)) (q (w 0x34c49687d516be 0x26e30682eb0c16 0x62e34886971175 0x17c5dd88030e42) (w 0x2c465e88911086 0x292c1a680eb0272 0x26c2048321074a 0xf042c784010812))) (q (q (w 0x9dc13c827315d6 0x2d1c44385bf0b72 0xbac0f9892d049e 0xdbc32c8a850cba) (w 0x26e306860b01a6 0x1a2a0d4c2990bcd 0x14461bf836f9472 0x24a23e4c7c90c95)) (q (w 0xfb2494c60d15ae 0x15342b84941976e 0x2bae2a6856a9473 0x124a644c3c50ae1) (w 0x290c31f4ca78952 0x290e61c867c8c7f 0x18f261cc5d90b71 0x17542f6463d8c7e))))))) (q (q (q (q (q (q (w 0x32f63be85488c7f 0x19fa67dc48d122d 0x151442d4d178c52 0x34862b9856a9a33) (w 0x228a599c6151665 0x211a48cc8791232 0x177433f4d238b86 0x136456681229a53)) (q (w 0x34b613681f29a57 0x179a697c1770a31 0x34ce14c8d318aea 0x7ca658c5971961) (w 0x34de1518d35854a 0x2e8a69cc03d0285 0x284a5d1c2dd0172 0x17b25b3c5d516ce))) (q (q (w 0x1840c245ed8b12 0x18dc1c9867e9a77 0x30662ca8c189a7b 0x141a69fc5d50cfd) (w 0x5e428b4d418826 0x1d063a0855c9a87 0xfba68ecd1d0ab9 0x351624b8b7b000e)) (q (w 0x26a6a3cbf519ed 0x167a56ec54d15ba 0x195e32b8235080a 0x235a6a4c2450b51) (w 0x94a6a5c40507fe 0xb1c04d4d4d80c6 0xc7426d4d4f8c1a 0x222e44588a89aa3)))) (q (q (q (w 0x23a62a288e90fd1 0x354e43084e51019 0x355645384e51029 0xbc430380d305b1) (w 0x15743d986029aaf 0x35566aa88848f67 0x356626b840115a5 0x1f426adcd250839)) (q (w 0x136430580cb0636 0xc6e56b8cf308fe 0x210a3e8c5950be5 0x15c037491d923a) (w 0x357e07581489abb 0x214a6b0c0e10295 0x18ec1e14d63810a 0x2ff41a48d608c77))) (q (q (w 0x1014204814a9acb 0x12d43764d678b3a 0x2c263178b088ddb 0x2bca605c6911815) (w 0x1a3463a4af38a76 0x29263478a4898eb 0x32da503c53f140d 0x14e45524cb78a6e)) (q (w 0x2dde2768b76954b 0x24525b2c53b16c9 0x14e45eb49158a76 0x2fc629f8bf097af) (w 0x31e2671c68d19c5 0x1a4c699453f8a7e 0x1fae29c87ea98f3 0x2a32476c69311d9))))) (q (q (q (q (w 0x14e43cd4a8d8d1a 0x1d5629b87548f37 0x1e1a672c69119c9 0x15043d447878a7a) (w 0x2cbe34a8b2e8f53 0x4a2544c6951511 0x2dda093c127000e 0x14dc65d41298a5e)) (q (w 0x31a62778c6896ef 0x2c4252dc69114b5 0x14e45484b118d2e 0x2f4e3488bd29523) (w 0x1d62288c6910a21 0x190c30647598a7a 0x8c5b54cbb95ae 0x2ddc30b87ce96d7))) (q (q (w 0x235c2a68ae28f9f 0x2dde2a2855e95c7 0x167a699c3ef09b5 0x22fa6b4c56b176e) (w 0x16da6b5c8b10aea 0x16126a6c5b91a9a 0x17842dc4d6d9756 0x22ac2ba88b49adf)) (q (w 0x35ce1cf86809ae3 0x16b24a0c9410ae1 0x10845674d758826 0x35e62ed85f09aef) (w 0x48a0c3c0c9030d 0x10240214d7b8192 0x176c31e8c449afb 0x360625586409aff)))) (q (q (q (w 0x218238ac6d70e29 0x354c42a4d838c2e 0x30be25a8c2e9aa7 0x182a6c2c5750c95) (w 0x12245664d878912 0x362e0bc85189b13 0x19fa580c4271601 0xffc5284d8d8c7a)) (q (w 0x364626c84dd1b1f 0x36326c9c4570e5d 0x12bc32e45dd8bba 0x103428d4d958c6a) (w 0x1a343ec8c749b2f 0x141459986708fb3 0x2424359876b0fae 0x36662c685f29667))) (q (q (w 0x27ba6cdc3cd1079 0x27be19784e501ee 0x7ca186c2bb0619 0x111a6cec341068a) (w 0x19726cfc9090e8a 0x7fc4294da1869a 0x54c4164da390f6 0x36960dc8915105b)) (q (w 0x1e5e14287971a91 0x117e122845f1235 0x15146a487b50bfd 0x16245f547b58576) (w 0x36a6314865a9b4f 0x224a515c2451455 0x20b26d5c8790826 0x194c33f482d82c2)))))) (q (q (q (q (q (w 0x3524517830a9b5b 0x28be15d854503fe 0x161c21a849f16a1 0x180c2ff83f70442) (w 0xa142af85630b5a 0x255c2a28245145e 0x277c3808a2111ce 0x7fc15d830b0dfa)) (q (w 0x40c07988108dfb 0xab60ff82ac9023 0x204440680f510a9 0x7fc07988169023) (w 0x28be20685aa90ab 0x22ba51eca3d0d15 0x12ea5a8c86103fe 0x10dc3934daf8912))) (q (q (w 0x100420288c09b63 0x2c5e2a08b169b67 0x36d61e68085088d 0x25da6dbc103061d) (w 0x36e614482850092 0x248c2af861514e5 0x1f2c4a387cd0c96 0x30e61278c3894e7)) (q (w 0x36426ddc2990771 0xae41884dbd81d6 0x86417281ea9b7f 0x370e08a800a9b83) (w 0xd040914dc5821a 0x371e00480050692 0x37264a886371319 0x6926e5c08510f1)))) (q (q (q (w 0x1d43904dcd8a62 0x7fc4554dcf852e 0x3746144891b10ba 0x2c9a154c22d0551) (w 0xd2c0f94b278656 0x375606584d89ba7 0x2b2388c7110a0d 0x6e26ebc27904e6)) (q (w 0x19ca6ecc16100ea 0x1e942e74ddb8d22 0x2c7e1c48b1e8b9f 0x92a631cc630f85) (w 0x318c3114ddd8092 0x3774144462385ca 0x4c1024ddd850a 0x1aa26efc285050e))) (q (q (w 0x280a192c32d064a 0x2edc1e14de180e2 0x1a8436f8dde9bc7 0xe5c1c981f28dbf) (w 0x2b062118ac09bbf 0x26ca6f2c48f143d 0x1c45904de7811e 0x37ae51085a89bd3)) (q (w 0x25026f6c42119f9 0x8945f54def804a 0x335e2118cd69be3 0x196a6f9c15d0d31) (w 0x1b545bf4df58b12 0x17c42d9845096ff 0x3336666868a9bef 0x124a6fcc5c1161d))))) (q (q (q (q (w 0x17ca6fdc61315ae 0x17c3454dfd8b16 0x38061dc87231bff 0x18fa701c0ff0d31) (w 0x165c2f94e058b1a 0x382606b812a9c0f 0x151a705c49f0c4d 0xbc43404e0d8efa)) (q (w 0x18545ef4e0f85da 0x384630a8a1297bf 0x1a02709c4b30355 0x16643314e158c52) (w 0x185426f8ae89c2f 0x386e2a18d489c33 0x31ae2108c6b0389 0x157c2b183f70b0d))) (q (q (w 0x387e4d583c29c3b 0xcb619681f70615 0x388614581b50621 0x1a846f9c1591be5) (w 0x380e07c8e029c47 0x180a1b7c24506dd 0x151c705c5ff1c16 0x1a8435486d90f86)) (q (w 0x389e2a688869c4b 0x17fa714c5c71a91 0x1dec0f585470c36 0x38b650b86809c57) (w 0x38be03f80790d49 0xb4a718c23d0509 0x18bc3404e3381a6 0x179c1fd85849c6b)))) (q (q (q (w 0x378a2c2c26104ca 0x20fa6f1c54d0c5e 0x12bc70f4e379022 0x30b6616855e9c3f) (w 0x250271cc90b050d 0x18ac6484e3b8a9a 0x9a413985bc9923 0x38fe5f985f29c7b)) (q (w 0x7ca720c24506bd 0x2f463d4e438546 0x2b263dc36306be 0x17c5e94e4580d6) (w 0xbdc179867e9c8f 0x392e2a286029c93 0x25d46d484051895 0x38542028b709897))) (q (q (w 0x24ca726c9751b52 0x7d418f4e4f8462 0x2e6a728c0eb0512 0x39562a68e53858e) (w 0x192c32784a30c49 0x2de65bc85d28c4b 0x1f8272bc4350ba5 0xa3464b47e18532)) (q (w 0x396e2ed8b0e9cb3 0x382a72ec3ff0add 0x34a272fc2bf0f86 0x28ec5b94e618c6e) (w 0x163c27b86609cc7 0x28b42d64e65868e 0x3872733c5451576 0x39ae3548e698f26)))))))) (q (q (q (q (q (q (q (w 0x2452736c29917a5 0x38bc6774e6f810a 0x30ce1678c329ce3 0x2d0a514c4131451) (w 0x37a42d54e739982 0x39de19f8d609ceb 0xb12412c32b1049 0x1af40b442c58fda)) (q (w 0x242c14541698d3e 0x1a9467747ed8376 0xb1605e82c49217 0xeea73cc3c50899) (w 0xe3a14fc327053e 0xf344fe438f8e2a 0x39ee15287d08e2b 0x17b273ec3230d41))) (q (q (w 0x33a273fc27704de 0x101427d4e8180fe 0x3a0e32e865b095e 0x20326b1cd631071) (w 0x202a66ec9f519ba 0x3a1625e881101ee 0x6ea5a3c24f168d 0xd2432e4e87810a)) (q (w 0x1f52745c6371d13 0xa8c6bc4e8d8c52 0x3a462198aae9d1f 0xf5a4b5c1ff12d5) (w 0xa644514e938e66 0x7fc1e688e89d2b 0x3a662ca85ea9d2f 0x3a6e402832b0fe5)))) (q (q (q (w 0x3a761dc83b7052e 0x10b274fca3b16a1 0x38122d9c0630b66 0x12e44ce4ea1854a) (w 0x267634c87a08973 0x2452751c2af1589 0x2f4c66686af04fe 0x2f4e0b0837f1212)) (q (w 0x2cf2752c35b050d 0x3a9e42688390656 0x1c9a754c5890cc1 0xa8c7224eab82b6) (w 0x3ab61fa83d69c8b 0x2a2757c231015d 0x65c0544eb180d6 0x3ad603581a69d67))) (q (q (w 0x3ade033808b0151 0x2a275cc03b0151 0xddc13d4ebb80b6 0x3ad61ce8eb49d7b) (w 0x3afe29580e30345 0x692760c0e10281 0x22d2761c0e10736 0x89405749f793ee)) (q (w 0xe3c16f89229d8b 0x30ae1a18c2a9d8f 0x345a764c37d0fdd 0x512765c5d9073a) (w 0xa645934ecd81c2 0xa946cc4ecf8d2a 0x381e1528e069da3 0x1f825e9c69117a5))))) (q (q (q (q (w 0x150c64447e18d2e 0x93c2eb827a9913 0xaec562427b80d6 0x1a7c35e81669da7) (w 0xd24316865c82cf 0x3b5630a8e888d7b 0x3b5e43e85c310fd 0x2202412c8251069)) (q (w 0x196a76cc8530656 0x7ca76dc34b0b22 0x3b7e1ce8edd8736 0x3b8627a80e30289) (w 0x180a771c52d0d05 0x1f12772c2bb08de 0x9d40d147c58452 0x9bc6bc42758742))) (q (q (w 0x58c0b286a49dcf 0x3bae1cb81f29dd3 0xd92776c4690e4d 0x6bc2824365848a) (w 0x1422777c46f196e 0x7ca778c15f0832 0x7fc5bb4ef384d2 0x21bc12288b29deb)) (q (w 0x21cc48a884e9def 0x3bee74186809df3 0x22b277eca310d95 0xd046634eff879a) (w 0x337c1368b909e03 0x3b5e76b88829e07 0x13ea3eaccf30fa9 0x36a44ba8cf30b32)))) (q (q (q (w 0x3bf64898efc8b33 0x2d2a782c5d51a99 0x2272783c51b0c12 0x58444e4ef99df2) (w 0x22c2294f0990e6 0xf9465484da9e17 0x21cc12288b69e1b 0x2df466b88f29e1f)) (q (w 0xf9465488f5161a 0x9442df48f59ad2 0x13741ff84fc961b 0xf1457a4ca989b2) (w 0x335e016821295eb 0xa1a788c5c30fc9 0x8dc6be492b9256 0x3c4e13c85e09afb))) (q (q (w 0x3bc2742c3011d09 0x14f46da4ef18a76 0x241e34b89069b6b 0x9ea698c6931a61) (w 0x7c46bf427b8546 0x373e0ea8dce9aff 0x16123e4c68d0f91 0x150448941e983d2)) (q (w 0x14f629e8e968a83 0x3bba2c2c5391b3d 0x280c64d45378a6e 0x2f6634b8bd89227) (w 0x350213dc39504f5 0x14ec6ec45398a72 0x1f3e34687ce8a77 0x38fa593c695164d)))))) (q (q (q (q (q (w 0x366c4224d418546 0x367e2c48a409b37 0x22526ecc2771add 0x326274bc83102ae) (w 0x177c2f84c998006 0x3c3411588f49ddf 0x144a47acc4d0e1a 0xe144934f0d8912)) (q (w 0x2ebe5d783c2924f 0x248437080010409 0xb7c10b80018da6 0xd941b1828b04c2) (w 0x1c2c4ab82451236 0x1b860b086c30d8e 0x14e261dcc3b1a61 0x1ac0584f1582ae))) (q (q (w 0x25e608d89789e2f 0x2bc055806703cd 0x3c6e14c82849e33 0x319278ec08b1905) (w 0x7940a04f1f82ee 0x3b740d24f2181ae 0xec01e8b711d6a 0x318c3124edd81ae)) (q (w 0x3c8e23f860e98c7 0x1144206890d0ea9 0x3c9629685168eab 0xb0a793c03d0151) (w 0x1f6c1a94f2986f2 0xf042538d328fb7 0x18c4634d33892e 0x231e2378e4a80c7)))) (q (q (q (w 0x35fa699cd33122d 0x392e7828a0d04d6 0x284635987191421 0x112a795c28d1815) (w 0xfc2054f2d9712 0x96c490403f8b2e 0x3cbe179839e8b2f 0x3cc606780d10c25)) (q (w 0x3cce42385391079 0x3bb279aca7d0a61 0x46c6d74eed88e6 0x3ce654085529e6f) (w 0x94a6b9ca431ae5 0x38f62f885bd1c7a 0x1c511849714b1 0x15bc32b831e9447))) (q (q (w 0x3c8a32bc70d0c12 0x23e42254f238c5e 0x3b243fa48f987b2 0x3cee25681429d93) (w 0xfba764cec9076d 0xa6438f4f3d8802 0x3294005471f920e 0x2a5c2138512994b)) (q (w 0x38de7428e369e7f 0x102c4d3801f041d 0x282a00fc58b0ade 0x30bc5344a0b83fe) (w 0x3a164698122985f 0x248a7a0c1ff1245 0x120c54b4f438566 0x3d1e04981ca9e8b))))) (q (q (q (q (w 0x3d0642f8f411159 0x10ba647c119191d 0x23ec4604f49800a 0x2f9e1f38be69e97) (w 0x19745428a670c19 0x3d362c48bfa94cf 0x16242b582250fa1 0x15343ef4f4f9b4e)) (q (w 0xbd40744f5195a6 0x2c2a074c1430292 0x2aa429c4f538baa 0x3a9e02f8ea69eab) (w 0x9e013802309b5 0x39be44b8e6f10f9 0x1a36346868f1171 0x3d5e02f81610a09))) (q (q (w 0x17c42c8b27114d 0x3d6e05c89209eb3 0x334a404c1d31011 0x3a8c5994cd39552) (w 0x3a8e0ab8b3380be 0x14c27aec0890015 0x2ca42814f5f8782 0x104c1228e410b5a)) (q (w 0x17c3ca87630e12 0x185432e89708f2b 0x1f5c1da86710642 0x1e543eb8b3f0e32) (w 0xdfc4a8851d1142 0x1e564498879074e 0x76e40a81db0ff9 0x14c2594cc8f1ea1)))) (q (q (q (w 0xd541d38b290952 0x1e5645487951ebe 0x1194554caa91ead 0x2cfe79585f09653) (w 0x2cca3b2c7650a71 0x1bc41454f2b82c2 0x3cd27a8c05f03fe 0x175c0f94f358a9a)) (q (w 0x3d862f985f10b2a 0x1e5428e8f2b1085 0x1e56449837f12a2 0x17c43c8f551141) (w 0x309e2ca8c269e57 0x190a3cac7951151 0x170c451464385b6 0xdfc3398f559142))) (q (q (w 0x1a347b1cabb12da 0x3d963ca851d00be 0x26521c2c3851d45 0xf2477488590406) (w 0x356c44f8b5703d6 0xe9c56984650a06 0x172c2e6862102ca 0x2f440b0884300be)) (q (w 0x2ccc33986711146 0x25b44c0868b0e46 0x17c3f387cd1576 0x3cd4453868d06fe) (w 0x16843ca851d1ebe 0x11645ec42039eca 0x2aec391896d0b9b 0xdfc43b851d0d16))))))) (q (q (q (q (q (q (w 0x226c44c868d00be 0x3d8a101c2030f2a 0x3cd43ca851d00be 0x19c430a8a688d1b) (w 0xdfc02f8abb12da 0x80c3468f5f0a3a 0x32c18a42038f2a 0x80e34882028d1b)) (q (w 0x1e5632c85650c15 0x135a599cd231091 0x80c4544b578f2a 0x20260e788088407) (w 0x80e10184af0a61 0x1f7a5e8c4131539 0x348e64784d9023e 0xf7c2b78d51003d))) (q (q (w 0xf844884d518b16 0x3a8e02f86b29ab7 0x22826a8cd5116e1 0x3d9628e8f639522) (w 0x119443c898d1126 0x20ba691c54f1a46 0x26044508f159e2a 0x3d9e4c6805f1576)) (q (w 0x9140ab837d0e21 0x17c450882f1b56 0x224c7b388788e23 0x3da60ab882e9ecf) (w 0x3d927b3c51d1ecd 0x14bc5d78465131a 0x80c7b3889310f2 0x210a691c3551a46)))) (q (q (q (w 0x2604450882f154a 0x21e44c6805f1576 0x20bc0e788429ecb 0x3d967b288929ecf) (w 0x22846d58af31085 0x1f7c06586129ed7 0x26047b54f6d89b2 0x263428e8f6b9576)) (q (w 0x348e449805f1a46 0x50a7b5c05f1ed5 0x2a7b7c0d7021a 0xe9c4dc4f7180ce) (w 0x15345f28b950786 0x228c4648c629ee7 0xeec1bc828d192e 0x318e4538665076e))) (q (q (w 0x1f1c63183a712e1 0x3dcc34586b30e46 0x80c4c68d230bee 0x2d847ab4c6380be) (w 0x2aec365898101d6 0x2634631884302c2 0x14ca5b0c05f0a3a 0x2a52631c54d172a)) (q (w 0x14745de86751652 0x224a594c05f0406 0x334c4174b6196c2 0x2b4c2328bbd80be) (w 0x80c6318c770a3a 0x2ca44214cd39a46 0x25c2594c2031ee6 0x3d5c1da8843023e))))) (q (q (q (q (w 0x119414684db06ee 0x2f0464b8b890c0a 0x110c4ca4f738baa 0x216414c896b03fe) (w 0x17c3f387cd074e 0xf145788f6c9eeb 0x205426c84d7022e 0x210c7ab81d308ca)) (q (w 0x3dcc45188c91eea 0x1f9c38c876b0f9a 0x2ca444f86b31212 0x334c43c88a716e2) (w 0x348c10183550a3a 0x2634449805f16c2 0x2ca614c83b495e3 0x1c4628e87111125))) (q (q (w 0x3564306848d0629 0x2dc42c78a4b0a9e 0x19644ba83550e22 0xc561018af10c52) (w 0x2982388c62915b9 0x19c48c4a6198ee 0xe6c17a816d0342 0x4740e0834d0016)) (q (w 0x7062468b8b023e 0x228c42186971551 0x292c0e0805f1126 0x29845b885930802) (w 0xc543888d5908ca 0x196454289750a3a 0x7061018af10c52 0x2edc26d802913cd)))) (q (q (q (w 0xf0a18ac54d07be 0x18162ea86051782 0x1c460e084af0a65 0x1854305824514a9) (w 0x2a444718a2d08ca 0x22846d588791576 0x236440a833900be 0x70426f851d114e)) (q (w 0x80c6498893131a 0x3c5443c4a558382 0x147455d89811142 0x298652a898700be) (w 0x11944768ab11589 0x2ef444f815706fa 0x261c453882f1146 0x14745308c6300be))) (q (q (w 0x7041018a5509be 0x2b2442c48ed9126 0x183c075811f055e 0x238c23286151b22) (w 0x21e428e8f6b1522 0x205419c805f1142 0x274444f4a61914e 0x205419c8a611a96)) (q (w 0x229c4518b7111b2 0x29544c381c109be 0x224c02f820311da 0x295666e83ba91db) (w 0x23b42778b710e21 0x2cf20e0c2030382 0x75c411420380be 0x2bda388c8091016)))))) (q (q (q (q (q (w 0x3c445488a2d0c2a 0x202602f84131576 0x217a476c3291025 0x3d42530c81b0652) (w 0x37546954aa9810a 0x1bc602f86f09563 0x1d9602f87650371 0x242a56ec1c110d1)) (q (w 0x2fc07f815f19ca 0x15043b2896d0e32 0x2c9c55d86b31522 0x229c4218859010a) (w 0x242e02f88791142 0x2bc6033806b04ad 0x2b744a883a51215 0x2b741d188a90a3a))) (q (q (w 0x190a485c893166e 0x135c30782c5095e 0xc3c1e282af03fa 0x6bc0af84471592) (w 0x14e41d28843010a 0x26044a3874308ca 0x2aec3f387e91522 0x228442c89710826)) (q (w 0x25442fb851d10f2 0x242c0e0805f10d2 0x224c0e088690746 0xe9456e4643966e) (w 0x28741578a3e9217 0x1f9c5698613128e 0x227c42c8f6308ca 0x21e457bc05f0a9e)))) (q (q (q (w 0x190c7af851d12a2 0x190e4498add0746 0x22a445088091145 0x190c445851d10f2) (w 0x2f444e68a489013 0x222e45488a11146 0xdd23cdc79b1141 0x254c0d049cd84ae)) (q (w 0x2d5c25a853092a7 0x2cf64048bf51012 0x169c5b0cf551151 0x1da451088a10826) (w 0x1da602f814d0a0a 0x1da41ba823b0f35 0x2cf4232860910f2 0x704321854310d2))) (q (q (w 0x150c44547698a3a 0x1da41bb88790a3a 0x1cfc22347698c86 0x279c2b983c50bce) (w 0x104c14c8085062e 0x2284451884316c2 0x21e41d2805f12a2 0x349c2b8431790d2)) (q (w 0xe8c18b800507d6 0x214582431790d2 0x287442188150532 0x74c02f88591146) (w 0xe9439fc843102a 0xe8c43c84f312a2 0x20243b48869062e 0xc5e44986430382))))) (q (q (q (q (w 0x147443c818b15ed 0xe8c32183171ebe 0x21023b4c1c110d2 0x215c1d2896b010a) (w 0x21dc14c805f0746 0x1a3c44a81c110ce 0xc5c3b48899113a 0x150c0e243178c86)) (q (w 0x12a42578ad28c87 0x1e6e1958a728ed3 0x20260ff88551089 0x222e45681ff10bd) (w 0x3d7c79a87690a61 0x2aa44244317862e 0x3682539c8ad10be 0x12a425a8c3f150a))) (q (q (w 0xc566a583149553 0x3a1a3f3c05f0fcd 0x2f124b0c05f12c2 0x3644309870501d6) (w 0x147454884650d16 0x17c5934af780be 0x14744858f64960b 0x2cf663183169217)) (q (w 0x368c483879b0e39 0x2ef643d857510a6 0x21fa5e2c5750f35 0x2ef64408ed9177a) (w 0x232438e81ff0f35 0x2f461958907113e 0x242c59e87690a65 0x11946de490b98ee)))) (q (q (q (w 0x25c44218a9112c2 0x263428e88931142 0x21040b38f32967b 0x12404280830172) (w 0xa141448923061e 0x1c6446d86fb0ec6 0x2cf20b3c32b0776 0xe942c5856f03ea)) (q (w 0x228a59ec87907be 0x318e02f88a71d9e 0xc5c4858b71167a 0xeda59ec85915ba) (w 0xa3c38c87051d8e 0x2c9c359868b0526 0x17c4408ed91b46 0x224c57b88a08d17))) (q (q (w 0x3ac52585f28d67 0x7fc0b38961051a 0xcac0c888471156 0x356c7b880b0964f) (w 0x204c0f2803d091a 0x3ac07987fb1b22 0x59c4b0828d052e 0x2bdc44a884103fe)) (q (w 0x147419583a5164e 0x2dc44c681910382 0x1a2c453854f062e 0x26340c886650382) (w 0x2b7418b8b3d1216 0x3d020b3c85918c6 0x1dec157854b0d5a 0x9440ba86a506ea)))))))))) (q (q (q (q (q (w 0x136c00583c5008a 0x206c24684f11ab6 0x3cc07f80f91b22 0x21240ff896101d6) (w 0x17dc1958bd1115a 0xe9445388590b42 0x59c3028315177a 0xe645b8898d0a5e)) (q (w 0x59e18b890b15ba 0xd44054819d05fd 0x7cc27884070596 0x176c1128cb31aa2) (w 0x247451d8dfd0cea 0x7341d2858b0ade 0x7061cc8b7107be 0x11945d784f10e7d))) (q (q (w 0x224c4508a91074a 0x70443c8add0a3a 0x2b745b8898d0a5e 0x59e18b890b02ce) (w 0x26340b3854f0d65 0x229c42c832b10f2 0x2145e2896882cf 0x228c42181ff0532)) (q (w 0x59c3028315113e 0xe9443c88a710b2 0x2b741cc852f16e2 0x59e18b890b131a) (w 0x312a0e0c05f0f05 0x12bc5544225845a 0xbfe0b38add0a66 0x1da418aceeb12f5)))) (q (q (q (w 0xc5c0b3862915ba 0x12a418a435198ee 0x2a141a4835116ae 0x2b7417f84f312ea) (w 0xbfe18b81670c52 0x254a00ec01d1231 0x292c6ad81370272 0x9e44be8a6705a2)) (q (w 0x164c7268d290a9e 0xe645fa86590b1e 0x66400e41378c52 0xd241548375032a) (w 0x17642d881f30596 0x39345418137110e 0x18a45fa86590b26 0x14bc621839916e2))) (q (q (w 0xc5c56e816705fe 0x351200ecadd0746 0x4de00e8ad30ed2 0x6ea09cc05f036d) (w 0x17c263416780be 0x6e602f81b8836f 0x141a0ddc05f0379 0x17c28241bd80be)) (q (w 0xbfe02f85028553 0x133218ac05f0995 0x17c264431780be 0x131e02f850886a3) (w 0x26a2223c05f088d 0x17c4d044c980be 0x133602f87208997 0x259a281c05f1195))))) (q (q (q (q (w 0x17c545450580be 0x142602f8a8c8a0f 0x2b2a299c05f1591 0x17c471460580be) (w 0x1ab602f8aba8d17 0x1fa2359c05f1211 0x17c3dc472180be 0x1e0e02f8ac68e7f)) (q (w 0x1442365c05f0d95 0x17c474451180be 0x1fa602f8c168f73 0x36923f2c05f0fc9) (w 0x17c3ec48cb80be 0x238e02f8ac48fb3 0x39b21b7c05f06dd 0x17c73348e980be))) (q (q (w 0x242e02f8a3c9213 0x33324a9c05f12d5 0x17c6e7496780be 0x25ae02f8bd292d3) (w 0x33224d0c05f1d9d 0x17c3f049a980be 0x28f602f8ed28fc3 0x2742495c05f1255)) (q (w 0x17c78849d180be 0x1fb602f87ec94cf 0x3bf2475c05f11d5 0x17c3ed4a8380be) (w 0x259602f89648fb7 0x3a1a545c05f1571 0x17c5084a8d80be 0x259607a896480bf)))) (q (q (q (w 0x20e2508cac30629 0x24b2408c8111c6e 0x250c1e14aa98626 0x1d0422349438c52) (w 0x175c57d4741879a 0x2aee4b183169573 0xfc421780091a55 0x3602562c45308a2)) (q (w 0x2b1e5748ea905ee 0xd32564c0670345 0x230c0dc4acb85ee 0x268e08d89a295bb) (w 0x355a57bc12119b1 0x2bee32e831f0746 0x6e22cdca4b0b35 0x38e40b34b2782a6))) (q (q (w 0x127405f8726967b 0x2d5e10c82848e4f 0x13400b821912ed 0x6e41448287016e) (w 0xb8c47e86f302ce 0x2ebe2458aaa92ef 0x8242c683431769 0x2ef631a8ae8976b)) (q (w 0x2f1658782731545 0x35b25e8c5d70bd9 0x2d5c36f4bd38446 0x305e19a86d48dbf) (w 0x198457d822b0b35 0x25dc1dc4c4389b2 0x4e24bbc7230776 0x2d60768131016a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(14,1094496220117393614),(15,8892371093802672767158),(18,127008760782983),(19,118761685377159),(31,72845750580094885512421521),(32,900821639964467334),(47,76472675234545006165819424),(49,13892935819),(54,1121528813870399654),(77,9187577560622870315190),(90,708186330525489717430808944659),(109,64383048328715367900954771),(114,932325396946477190),(116,534854175943384603354314457224),(147,963870386419859607),(148,9335146994218279608473),(155,69521389070625237620080840),(156,1288047087694594070),(179,1288047087694561294),(180,27202970889757340920266758),(189,986406526565662867),(195,8043492070650799120522),(196,981886983952629915),(197,16913399937),(207,121508719665298),(212,1657395039200706664),(219,1540279456911474758),(220,1288047087694594062),(221,1288046537603203086),(222,1558296054712582170),(223,11585118260682304167978),(224,576511335945879578),(225,1040450824827379878),(226,1058470170803519626),(232,38687840102695747849551898),(237,10201727009),(244,911232676960712175905661231149),(245,222104838832168),(253,13208413748962376736809),(257,70372771168288),(269,891425031574052344718489616454),(274,76473745663680668939722921),(314,5111711970866114490478215791067284),(317,8892389092256384262289),(330,1657391190910009385),(333,9664602161),(335,11806492698165737947153),(340,1558296054712647706),(341,16107577488),(342,3837386676579871416342),(354,34456525915544701768908806),(383,1558296054712647754),(390,11437499272096421175318),(394,1540279456911376406),(395,1540278906820018198),(397,1094498968695120058),(402,1842038771873669164),(406,1396182408629731369),(413,118211728761031),(414,36269877760486248263516184),(423,136351858475181),(424,1540279456911474710),(425,1441222253261094929),(434,11585037213481465954335),(437,1139540462862295195),(439,576519580202524722),(450,73446966471072129072193565),(455,37478951172067865624117276),(479,216059672625224),(547,1504245711217672206),(551,113813011087375),(554,113812742193227),(558,972895730904744074),(559,3984978645767281836046),(560,378345254753468432),(603,932353985121222790),(604,134702188167317),(605,986406529988247702),(611,1558295504352788506),(612,576478346570022926),(613,1771058585456223633422),(614,38687692479194765440761870),(617,73752592532275843088703636),(641,68722698223645),(642,16926990841650492131688462),(643,37781108803954884980383758),(644,563016481593032760),(648,68723436568618),(665,576491542320398358),(667,7018560508610361091499881717309471),(668,12765628834750780792858),(669,10551947470165694996497),(670,38689869460746877604061239),(671,10551929453568162258958),(672,576504185160458262),(702,108208048433055081740124230),(706,4722776353871411855374),(715,282266651374322594358569009170),(716,626472924476808980763803721880),(717,8855486620552029077654),(729,130305953980587),(742,940931148534689195368192270396),(743,14905473674646081077292),(750,626472622208523650349258932396),(758,1121528814205984944),(764,93696068076206599713513494),(770,4722911466257004249113),(776,1139531116543705242),(785,36272091640024608841080881),(786,7627107077052457967525339045756980),(797,139104664223925),(798,9150688575525389566132),(799,1139543212648366256),(801,1058456975589851235),(811,330794342172799683370721218246018749218966),(836,8634058074443668545626),(837,576527280542253112),(838,102266997989527),(844,213856219643910),(845,120410415939723),(846,216055242899462),(847,218254266155014),(848,213308745809960),(849,34456525915544702910005266),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,1896072624640409638),(854,3408000),(855,3514655),(856,3547451),(857,3506304),(861,3547417),(862,1121529912375025817),(863,3416349),(864,3383583),(868,1121530462063755417),(869,576478346570055702),(872,3318049),(873,216057524879400),(874,218256548134952),(875,220455571390504),(876,3187043),(877,3187015),(878,990912324880752787),(879,747746613439941906456316837930),(880,5821333838919515698717910599196686),(882,3186987),(885,176474837827598),(886,134706416558269),(888,2482304),(889,3547439),(890,3186995),(893,3383607),(894,297140370178357800864439533623),(895,1049465171377447046),(898,3547447),(899,38687655585709916623675414),(900,3383611),(901,3416379),(902,1040455773166624934),(903,1035947225669755014),(904,86871888822305),(905,13651113095330943262770),(906,13208332681419566997559),(907,136355079839911),(911,508937546768842766),(912,3473536),(913,3547457),(914,3252585),(915,28110587807869520008265734),(916,3252597),(917,218258695880776),(918,222656742391880),(919,224306009833544),(920,3285347),(922,3318087),(924,32039633624114613744893962),(927,35063091961364546388115530),(928,31435871780660140250316814),(929,3481935),(930,3514703),(932,27506272503542194532073478),(934,968361341193699466),(935,3318099),(937,3383639),(938,62567150450249943745183770),(939,3449175),(940,284758853980834210783664201807),(941,12655551931824233791558),(945,3383643),(946,264946977058585738679398121486),(947,3039579),(948,8486497687635838484680),(949,3514715),(952,3318109),(953,1441220604195176496),(954,11437373169657520209951),(955,10551929453568162258970),(956,1090000867430719627),(959,972895731240788118),(960,98416425255046),(961,576493191252230170),(962,1612398074918617126),(963,2170475350252355925755882562535503),(967,1824024375511933004),(970,75264635376620353927921863),(971,32644945174211963858010150),(973,1042418960044743255793500348454),(980,316940156329556390618482655263),(982,3481969),(983,7933050324479804768394),(984,8486470663288824971407),(985,34760454700612563551961138),(986,35063092006408789804146743),(988,4722884455657577693222),(990,9298276038364058403016),(994,15436406921),(996,37783396497499936803749944),(997,3449209),(998,3449191),(999,309521584070549424160954171448),(1000,136905372336297),(1001,11806492700365767835677),(1002,9003105606939157668054),(1004,563016481593065532),(1005,70372502536209),(1007,8966135548799832473746),(1008,7583793184),(1009,16174678125),(1010,576529479565672540),(1011,3440768),(1012,576524531696156754),(1013,38689869442725882091987023),(1014,1549697656571709014030),(1020,136905372827849),(1025,16107307057),(1028,8486213926214093299735),(1032,963870386419859479),(1042,1116992773615460380),(1045,1139544311085990042),(1046,981870484633411611),(1066,8486186851288941322263),(1082,1697887849535553558),(1091,9335174031210683580598),(1092,9298244509316563935374),(1093,1080990366620844071),(1095,75264635376617605283127508),(1096,113260302041103),(1120,1094495120471548102),(1121,2629919),(1122,990912328639307915),(1123,111829881547431942942285874),(1124,136354877808745),(1125,86446239585456102966550542),(1126,10551947470165694996502),(1127,114852675792886373519163437),(1128,38690090862208706440200224),(1129,118761685901447),(1130,102260688543771),(1131,1094503917638443206),(1132,14564384921),(1133,3383599),(1134,13872496542763753201752),(1135,3088695),(1136,13893189647),(1137,576493741612089370),(1138,3099395317540793450536),(1139,3481959),(1140,68727060520992),(1141,576527279736946744),(1142,981868287690743863),(1143,1058466873409683663),(1144,968389932254576791),(1145,127008023109834),(1146,74962330121229603585056975),(1147,118207567044679),(1148,118211393167499),(1149,127008023150791),(1150,3547423),(1151,118211392708743),(1152,37480722275684918531293224),(1153,1360143716006101034),(1154,113812742398087),(1155,175929444204576),(1156,4722884455657577725994),(1157,70371965747238),(1158,13892698183),(1159,113812742332561),(1160,118210788794503),(1161,886441239347285044121161228386),(1162,10551947470165694996494),(1163,8486470663288824971398),(1164,16107815056),(1165,1360145915297792014),(1166,10604380193),(1167,1094477525801844870),(1168,34456378341592113233592338),(1169,1396182408629731366),(1170,1414199006430904346),(1171,11585118260681968443421),(1172,9298276039463032791218),(1173,1771076599854733148174),(1174,837771247731761298),(1175,139104596893867),(1176,1017933926738837618),(1177,139104396075240),(1178,16174096433),(1179,191870416814152),(1180,3431499767861029175324),(1181,1121523864993988761),(1182,1139547611231568050),(1183,1139543212648317130),(1184,8523413693231168536710),(1185,9335174031211086151892),(1186,55314591967526261657600136),(1187,3449143),(1188,316950432973831391612175253536),(1189,120407060603014),(1190,2580767),(1191,103914385932346),(1192,2064513),(1193,576517380843634702),(1194,102814874558598),(1195,3481903),(1196,8523413693780991590534),(1197,15436529703),(1198,3800263490556664102922),(1199,73450582456316567458594962),(1200,23878351220444054044270614),(1201,2810143),(1202,26599578080260235488083993),(1203,576493741612023834),(1204,576491540709556241),(1205,562999985160060959),(1206,3416445),(1207,16643465271),(1208,16644489273),(1209,213310893555784),(1210,1139547611231617208),(1211,15975456854975201927182),(1212,986407080079843475),(1213,9335151499467107565724),(1214,1139547611231699122),(1215,1094504467595583658),(1216,3416411),(1217,127008023109774),(1218,118211393167502),(1219,16644964481),(1220,1139547611231748312),(1221,2744607),(1222,2031745),(1223,8486484121853924925523),(1224,138548934582331),(1225,1035930179346415677),(1226,13208413754460270542886),(1227,8633787858466026315806),(1228,128650578813027),(1229,120407194820742),(1230,200662080110598),(1231,119857236664347),(1232,66528037232672),(1233,972895731307700371),(1234,118211795427475),(1235,16174620839),(1236,16926990841650492131713038),(1237,132505715417264),(1238,86441553801710807428620317),(1239,8892371093802672767112),(1240,129206173802669),(1241,127007485706375),(1242,16174678121),(1243,11585118287070851473434),(1244,8523413693780588937350),(1245,120410080493651),(1246,13651113095330943262802),(1247,3449203),(1248,132502963200105),(1249,118211392684167),(1250,101716705247376),(1251,126456253825191),(1252,1035947773277192231),(1253,118207768813703),(1254,70729097265498519908860042),(1255,7969898772231695442056),(1256,4722911480553876947000),(1257,113809588076679),(1258,995413729444282515),(1259,17833685210871661313736710),(1260,1918659564040838266886),(1261,3947837442596651810822),(1262,9298275992726473170974),(1263,3416435),(1264,75264561540079722029277330),(1265,16175169585),(1266,1360145915297710094),(1267,1040455772025569414),(1268,1117021357562339383),(1269,4722636725238385344526),(1270,4206335084793312657414),(1271,38690090808156164995727385),(1272,129204025663563),(1273,164380478373928),(1274,136349642858551),(1275,1117021362931564587),(1276,990912328639144095),(1277,83022926962826),(1278,1612345298024710199),(1279,1302582),(1280,129207784136843),(1281,129207314800782),(1282,129207784038539),(1283,12617969311018801094687),(1284,11806492734450561318944),(1285,3800470670434315460630),(1286,1139543212648317098),(1287,75262421393492053551399059),(1288,1932092624492609558),(1289,1139544862318485724),(1290,1878064824006098994),(1291,139103053766856),(1292,1139531116342493384),(1293,118211393175753),(1294,119311441510457),(1295,990912328639144083),(1296,3481963),(1297,8929206034605582499975),(1298,139104060407989),(1299,11585073225236054728730),(1300,13355929156955451023419),(1301,3984978645767349035034),(1302,3416427),(1303,1630414672786972714),(1304,7600896314770914394139),(1305,127007486189710),(1306,85765866643483),(1307,35063092006408789468790858),(1308,1094503917571063974),(1309,132506990731465),(1310,4722884429816101527578),(1311,1396172513092231218),(1312,16175136817),(1313,139104597278893),(1314,1058466323049865370),(1315,130302598029450),(1316,14020088508102268911676),(1317,128107534688406),(1318,1094495120404332698),(1319,118211594215559),(1320,14832836808),(1321,118211594494102),(1322,96723215973969597569564704),(1323,1117025214578606280),(1324,968389382498336903),(1325,1441220604194979857),(1326,14564360391),(1327,16174129201),(1328,1080963976328511545),(1329,9298280542513307254996),(1330,136904768684149),(1331,4722929496602325114972),(1332,9187577558973267247304),(1333,1058466323049431179),(1334,1914089222441615402),(1335,233649442471950),(1336,136355885326525),(1337,594280738806936855076787576874),(1338,139104060407869),(1339,139104060383445),(1340,990912329109119178),(1341,1094495120471548054),(1342,133605831188693),(1343,1094498968963555482),(1344,129207314800838),(1345,510087517066062512720043040790),(1346,136905573990569),(1347,10551929440923711389721),(1348,113650834045416353091026969),(1349,4722776342873476685846),(1350,1288072926284996630),(1351,132506990280809),(1352,4722848418613416312911),(1353,27506161805062804009533446),(1354,1099011915513651410),(1355,1053963273782313166),(1356,1441220603993653277),(1357,7505387856700126030729720984199195),(1358,13356005721448725102666),(1359,968387729137189002),(1360,1121515067826962569),(1361,136905372786864),(1362,104576031414278396255133725),(1363,138554640253160),(1364,102266997989522),(1365,1040449725517127830),(1366,932353985725317264),(1367,32039412254177976394006534),(1368,65289927304997659861041304),(1369,1085494518957400233),(1370,5903665248452677296264),(1371,126455716831366),(1372,132506923385005),(1373,1292580927314640918),(1374,15200693646216236204092),(1375,972895731106373811),(1376,120410415964299),(1377,3514711),(1378,2609500284231494576556797430521154526917017734),(1379,76171514204273961841918163),(1380,66496823744058005491163275),(1381,1103483625746530456),(1382,118761685926023),(1383,13893189767),(1384,1950088878576943126),(1385,8486475169637500305608),(1386,1035945575932575944),(1387,133605831123122),(1388,13208413754460270772294),(1389,1121523315976634537),(1390,1445673074652561422),(1391,1121523315976364201),(1392,1121529913046130869),(1393,73450914556265487358607560),(1394,8560329705974331457736),(1395,1040455772629557383),(1396,1121530463808970968),(1397,1094503917638443174),(1398,1139547611231781084),(1399,75263639121825537983979703),(1400,1053936331586150541),(1401,12765561280205473407007),(1402,74961333870937287085711431),(1403,972895730905047175),(1404,9298276039463033012434),(1405,75263602214811197378969750),(1406,1121530461929537689),(1407,16175169641),(1408,1058466323049701515),(1409,1612416766616289350),(1410,66524144861216),(1411,73752592536779443454320793),(1412,1139544312226996437),(1413,1062978719844090062),(1414,1058470170803527819),(1415,136905372827879),(1416,1441214006856777753),(1417,1966209),(1418,8892371093803075444872),(1419,23879015370781403396653070),(1420,1053969321029198031),(1421,128657491878086),(1422,1139544862251368668),(1423,224858516987944),(1424,13892698187),(1425,9187573055923462799573),(1426,26297235985448724523532298),(1427,10551803340134145040398),(1428,1441222257086529592),(1429,11437499272096421175334),(1430,128654404575375),(1431,8892393559566422835232),(1432,186368428949510),(1433,8855491084563197567006),(1434,977399330801049742),(1435,1135044011470176487),(1436,1878060425422848074),(1437,1040449725516931207),(1438,1771076599854733115406),(1439,11807001704435070492704),(1440,8486466158039729242251),(1441,70730646931632093518192840),(1442,8634112174271495790792),(1443,1085496717980688557),(1444,1139544860908806301),(1445,1135039063265132746),(1446,225331384385924658206408327174),(1447,1666466567536140370),(1448,1117019163639873575),(1449,33853944816845430664527916),(1450,33853797224871843798024232),(1451,1360118426768850985),(1452,9335174029561348980936),(1453,1139547610761879752),(1454,120960976576587),(1455,9298240006267967594703),(1456,138554573144173),(1457,118211728785558),(1458,12765709898993713274909),(1459,1139543212648267957),(1460,9335169527061367455956),(1461,118211594018951),(1462,7627077366491404415415201427030088),(1463,972895731106177177),(1464,139103053611165),(1465,1139540461520126109),(1466,1139543212715376813),(1467,13208386729564038815782),(1468,37480832969660159670714408),(1469,8929206035155875692742),(1470,8929264583050610270409),(1471,33853944816841031007174696),(1472,1085494518957547718),(1473,1085494518957662409),(1474,1121523315976626377),(1475,8966203116541158547657),(1476,132506990485703),(1477,118210788843673),(1478,1040450275608436886),(1479,76171477315286115515269330),(1480,1094504467595583690),(1481,7627107077052457967525339046019156),(1482,1139544311555875029),(1483,972895730301067417),(1484,1044962121573015718),(1485,1139544311555596466),(1486,76473450488742895968469198),(1487,1058466873409495179),(1488,1058466873409249419),(1489,1378133375638200343),(1490,9187523502030756167737),(1491,1139531115805253786),(1492,1630361895557636173),(1493,198465338834984),(1494,1139545412074275037),(1495,8523382168583599734931),(1496,8892371093253520957623),(1497,8966104026352293486731),(1498,72846303851798961763590289),(1499,127008761258150),(1500,720655664502865969),(1501,792710509358227487),(1502,9335174030110903435477),(1503,1040450275608019079),(1504,9335137998014275797193),(1505,1139543212648243401),(1506,136905372786861),(1507,1139544311555645621),(1508,1855553418979311648),(1509,63475173277808086433841299),(1510,8929215044004330766538),(1511,128107534778518),(1512,9187564045425672847533),(1513,36271648864101102483046444),(1514,1845914700889494800027447644577810),(1515,103367400792108542938767439),(1516,940931148534689195368192213052),(1517,1135039612953878729),(1518,118761684885527),(1519,1666466566462398514),(1520,73148646153823890047664334),(1521,121510733349021),(1522,1040450275608092807),(1523,972895730904850567),(1524,1139547611097555175),(1525,1044962122311057576),(1526,1121523315238314134),(1527,136905572950073),(1528,12618090908207934595091),(1529,136905372803284),(1530,16711885015),(1531,1121523315976560841),(1532,1040450275608289415),(1533,8560329705974532849870),(1534,16711884953),(1535,9298280542513307295960),(1536,76171514204273961841959128),(1537,9298280542513911234761),(1538,1139539913106604205),(1539,11806492736649853075488),(1540,1094495670428213395),(1541,1441220604195110944),(1542,1121528813870399704),(1543,828762947891413043),(1544,1139547610493149365),(1545,1139544860908806325),(1546,1139547609687875765),(1547,1787960391637499929),(1548,136905372410025),(1549,1612416766616059942),(1550,108208048433055081739894822),(1551,1121529912375042229),(1552,1139531115805270173),(1553,1139540462862180509),(1554,1139539913106366621),(1555,1121528812863414441),(1556,9335174030111171870889),(1557,65288746528717261354746001),(1558,108208195993507317894889510),(1559,623997044361407791259945992392),(1560,129758144053347),(1561,1094498968963309715),(1562,9187573055923731357912),(1563,1085497268139040913),(1564,1139539913509134509),(1565,911200342474988358849300062256),(1566,5050924178894851949597395089244358),(1567,1121529911972421813),(1568,53199119357155448965939336),(1569,616566683599771424286001520790),(1570,1139544862318100653),(1571,133605361344712),(1572,9187573052624927908041),(1574,1044962122311327951),(1575,1035947225669820618),(1576,1058466323519676623),(1577,129206509420683),(1578,11584825526706189508647),(1579,1121515068766748853),(1580,9335174029561080512725),(1581,932356186828841099),(1582,132506990256273),(1583,120410416398475),(1584,1089992620221554834),(1585,136355548422176),(1586,986399382491603098),(1587,13651153627726985224245),(1588,9187568539678377894089),(1589,1058470171944542394),(1590,129207784562827),(1591,9335169526511544508630),(1592,127007486197961),(1593,1058472920723677391),(1594,14020088512500852293692),(1596,1657391190910009447),(1597,6368958884011645846577117779017768),(1598,100066833784975),(1599,36272091640008665385730100),(1600,13893156879),(1601,129206508961931),(1602,1094493471136735379),(1603,1121529913046376658),(1604,127004733890631),(1605,1094495119531794579),(1606,1135044011470176468),(1607,1094493471136538771),(1608,1121529913046425813),(1609,139104396075225),(1610,1053962174002225353),(1611,139104396075184),(1612,17531416866987303042629638),(1613,886441239347352598115571785826),(1614,13355924648406880313355),(1615,1044962120432017543),(1616,1044962121035997319),(1617,1089990971155439762),(1618,8523368657784717525126),(1619,995415378779332754),(1620,9150553451042148909206),(1621,132506654679089),(1622,1121523315305160857),(1623,1414162721406165018),(1624,1085494518957547689),(1625,100067437764751),(1626,113812943519879),(1627,12618090910408166268950),(1628,5903674262249538740366),(1629,9298276039463032750258),(1630,224308023312483),(1631,8966104026902922125513),(1632,9335137988668561154249),(1633,9335174027911947329752),(1634,9335174030110232346825),(1635,1139547609419415733),(1637,1139544312226742453),(1639,1400676665629884486),(1640,8634067138825179218120),(1642,113648177448561211406712936),(1643,126457193234599),(1645,32038674276311596202786826),(1646,136351656902713),(1647,1094503917571096746),(1648,1842004685268148230),(1649,1441220608355901472),(1650,14020966716625668972576),(1651,26038665265),(1652,1824007878944710662),(1653,1639378441600868396),(1654,11806492700365566509081),(1655,27112407089),(1656,113812741644303),(1657,133605831155925),(1658,1094503917571219669),(1659,981904030141407378),(1660,32039412254177976394047494),(1661,73450730012249808406995078),(1662,120960977551507),(1663,1139544860908757149),(1664,7342524800849396482188),(1665,139102986313901),(1666,15638143188),(1667,1121529913046163637),(1668,132506990387373),(1669,10551947455322220896270),(1670,127007821783239),(1671,15435489319),(1672,85222285721734),(1673,1139531116342476954),(1674,118209782145162),(1675,1139547611231781052),(1676,8486321992267675230262),(1677,1630433364417462314),(1678,35063091988392191936053318),(1679,1121523865061097589),(1680,127008760971369),(1682,181972664418344),(1685,65289927304997658451706002),(1686,130304208887976),(1687,990912328102027403),(1688,13577348635934797389872),(1689,599232500292500697545736077446),(1690,1085466478122467473),(1691,132503232192657),(1692,65289410570967669760229521),(1693,7490215850328657715346),(1694,1139547610761617589),(1695,1139544862318485692),(1696,1121528812594897041),(1697,990912328639144093),(1698,4908912642396202648349303235002568),(1699,1121516168547033234),(1700,1630362445917470779),(1701,1094503917571219657),(1702,1062978719843827884),(1703,9187577560622870315189),(1705,9150548930945954291766),(1706,136353804386393),(1708,8597218685024632193230),(1709,118210990121095),(1710,111611974221965),(1711,7969822190145161461783),(1712,65288783476248604570755208),(1713,927841589400092687),(1714,9187293788211378331784),(1715,614088687900872197106937569428),(1716,9150666051479267508390),(1717,9298276032309361516649),(1718,36271648864101102147436584),(1719,9298240006267967209642),(1720,9150639029324163661929),(1721,9335151500564874297500),(1722,13355924648408021327914),(1723,129207314800775),(1724,139104395591853),(1725,6715326496793754263686),(1726,128103306305670),(1727,9335169527061702738093),(1728,1135041812513841332),(1729,9150404784419448447030),(1730,113643749955257346237980728),(1731,1099011914909573335),(1732,1094495120471548039),(1733,990912328102273181),(1734,9335169527061367193780),(1735,14832836807),(1736,121510464995478),(1737,1837530776011923528),(1738,1139547609755197624),(1739,120410617364555),(1740,132506654736553),(1741,8486430102296889712670),(1742,136901614297260),(1743,136905372786737),(1745,1035941176207327271),(1747,9187564043226314096808),(1748,1139547611231748280),(1749,119860592730187),(1750,9335174027362258354361),(1751,1094495120403939478),(1752,3431472739662302363654),(1753,1094502817254269129),(1754,12322888959833657655327),(1755,11437373169657520111647),(1756,747734221765796387574675292166),(1757,1441222257086529568),(1759,11437247068317056942099),(1760,1819518574713471015),(1761,968358042658816138),(1762,118207768879242),(1763,9187311814154826997899),(1764,16443154561),(1765,13824679951),(1766,623987674079266907793443209364),(1768,91282533493058972573630478),(1769,1121498024121827481),(1771,1067448230181216398),(1772,76171182140359338062487722),(1773,1711436585126035516),(1774,91284894117785883143143462),(1775,139100906021032),(1776,129207314800655),(1777,9335156016812174139558),(1778,1094495670428459155),(1779,127007485730951),(1780,13892149263),(1781,1914089222441812010),(1782,1058466873409659027),(1783,8523413693231168536719),(1784,8560329705972183736487),(1785,1751932692720738310),(1786,1121530463808970936),(1787,8892389103251701981326),(1788,136905372786797),(1789,8966135553199758000274),(1790,132506654941360),(1791,3539072),(1792,70372771102752),(1793,1751930493697449994),(1794,9335137998015349260457),(1795,132504641413265),(1796,529893348768813499840763961478),(1797,921139219441970303187357696050),(1798,224307486441571),(1799,139102986346675),(1800,1139543212648267893),(1801,66498926925102680015872140),(1802,1139547611231649980),(1803,9187577545777181294761),(1804,1121528813869506649),(1805,1630427866926506043),(1806,891425031574052344718489354278),(1807,132505983983792),(1808,767614100285683726121861111835),(1809,17833574498879822037737478),(1810,61479310120983581885907971940762877992),(1811,9335174031210683621558),(1812,13355951674954057474093),(1813,8195009592078595304595239553302568),(1814,1139544860841803964),(1815,222653185146895),(1816,1360119526280503334),(1817,950361788171845811),(1818,1139544311153205436),(1821,73450914551752541345202310),(1822,8892393622246237094026),(1823,136905372631216),(1824,1414189110893436978),(1825,1085466478122434705),(1826,8892109854235006476430),(1827,68723436552224),(1828,139104060121269),(1829,76473708765689471985008826),(1830,9335174031207529119901),(1831,1139543212647915689),(1832,91280688606980219370397710),(1833,1139544311555612853),(1834,9335147005214604058805),(1835,13429788193594314154028),(1836,139104396075057),(1837,1139547611097522349),(1838,1044962121707233446),(1839,8276139231400080858972935762116627),(1840,76473745650166568704188588),(1841,9335137998565105172637),(1842,1121523314298642585),(1844,1010267275345448851108805279782),(1845,7261399777570449922909246547361830),(1847,708172432675393188987698151455),(1848,234214120738668559),(1849,5132046387553455102184899208667339),(1850,13356375013869389955087),(1851,65288746582760457151651976),(1852,113813010628679),(1853,136905372278929),(1854,1747427995192492072),(1855,1121528813870096557),(1856,1824007878944710671),(1857,9187577548526832779416),(1858,534855084371860353594118299794),(1860,1121530462130839705),(1861,1139547609419391129),(1862,76473745663672971553325268),(1863,139104395567249),(1864,32039965665507386935296006),(1865,14462706763836066160646),(1866,1966129),(1867,8486484144393913065499),(1868,136905372827817),(1869,1116992772810154000),(1870,96723215973965199523151904),(1871,74962293209710562028486695),(1872,9335137998015349203089),(1873,3383424),(1874,11142108172536653242382),(1875,74960116142588953004081182),(1876,1121528813870317752),(1877,225330477396380492665574211590),(1878,12027736552154121953286),(1879,8596943934656338837640),(1880,6383294111765278867592),(1881,48362825760364177378099336),(1882,76472675437228434505547921),(1883,7637672708777528352904),(1884,6235720156976579199116),(1885,6309507128873035325576),(1886,8707655931444491026493),(1887,66196547657538609962229900),(1888,55617266144289887205113992),(1889,76472675473257231524511897),(1890,6235751686022261489800),(1892,792337845949288195908287332368),(1893,9335174031210683146397),(1894,65288783476248604570755222),(1896,132506654679185),(1898,1121515066619011189),(1899,9298240005716868702286),(1900,1117005969499996217),(1901,1121530463137374361),(1902,626446022704158281875865084041),(1903,139100905865373),(1904,75263491412736369298186390),(1905,1139540462795194525),(1906,111829881506892948957519927),(1907,139104395698349),(1908,1824007880823758854),(1909,1139514622124392616),(1910,34759827421229969580310534),(1911,1135039612953428140),(1912,12765628834200420605963),(1913,98967926169768),(1914,13208386729564038815799),(1915,1080992565912535083),(1916,708177872841491411418101317646),(1917,76473745668169972097417368),(1919,8855473044873370263623),(1920,1139547609419407541),(1921,1094503917571096749),(1922,9335137998015013798060),(1923,623995230898868868974619549850),(1924,9298140900131283918875),(1925,113812742217867),(1926,1094495670428688586),(1927,1135035761441079339),(1929,138554573168781),(1931,6494033124652764766344),(1932,53198565918797843389309064),(1933,166033839439910),(1934,129206508986507),(1935,986399382491603083),(1936,55616380669045303061651592),(1937,1139544310817661106),(1938,1139531116342124698),(1939,7416311777693990502540),(1940,92487031332919954129707026),(1941,8634004038394227417114),(1942,1085497266461556937),(1943,851282596570955932),(1944,133605830647955),(1947,8966104026351018393747),(1948,1089995919091949766),(1949,65289853522512868277403784),(1950,1049465170840576134),(1951,990912328639299723),(1953,11437526324480443850790),(1954,8966171583096624423118),(1955,7637672709877644050571),(1956,128657491845255),(1957,8966158071747785187540),(1958,75264524642109967430238414),(1959,1121528813870399670),(1960,576517380843585550),(1961,9335137998015014060238),(1962,131957099831405),(1963,12765561280206010277919),(1964,136351656050720),(1965,34456378341592113233592343),(1966,716152614832693382),(1968,1121528814138458288),(1971,10604478497),(1972,85768014356507),(1975,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310e27983471885 0x7ac19183790769 0x7f411e82430d4a 0x1bcc144828703ee) (w 0x6640544c4b8e46 0x31de7938b708333 0x6ec664c6af0d65 0x1c8c3eb8bd8999b)) (q (w 0x1a441bf8dff1d46 0x334e4b686ac97b3 0x3366033816d0345 0xe7a691c2450f05) (w 0x17a1cfc6831a12 0xffc540405f8d2a 0x5fe0bf85189a4f 0x131a694c981098d))) (q (q (w 0x131a3b3c6030ece 0x11bc0e04d51881a 0x368623784c69aaf 0x19726d2c2f30d01) (w 0x151445a4dbd9c92 0x1e1e2a287869b9f 0x291a4cec99d0ba5 0x291e22880ab00ae)) (q (w 0x7ca5f9cbf30cc1 0x37562ed86591b92 0x38de4a887f90b26 0xf0a71cce4903e5) (w 0x26345f9822d1c6e 0x2c4c4c68e679c7e 0x3a1e77381f29cdb 0x2a142ea8e490cfe)))) (q (q (q (w 0x26344a886350cba 0xbcc7434ec79626 0x18d432e8a851d9f 0x25447368b13131a) (w 0x229437e88589da7 0x1a0237ec89f1142 0x25444c686350952 0x1514667830c9dfb)) (q (w 0x227c45088a510b2 0x3a2c04b8ac4999f 0xe9450b81f31b8e 0x333c4348681188a) (w 0x19642b98a8512a2 0xc64075865d0642 0x136426b8acd078a 0x153c5ca8ed31dfa))) (q (q (w 0x18d45de865d1d8e 0x39b41e08b13131a 0x19fa04bcbf512a2 0xc664a88d3d1dd6) (w 0x95a04bc0971319 0x2b52667c26900c6 0x17cc0318593085e 0xbcc0f94e6d9546)) (q (w 0x2c4a769c65d1d8f 0x263404b8ccf1cda 0x39b65428ed2999f 0xf0a769c92f0cfe) (w 0x18d47694eeb8ff2 0x2c4c2ea898d1dd6 0x2d12667cccf12a2 0x325c55185f30b26))))) (q (q (q (q (w 0x3b3e76789509da7 0x36b676985e91b59 0x17aa775cdc90cb1 0x25c7678dad1baa) (w 0x37564c68c1912a2 0x198277ec5931985 0x28947434f118bd2 0x10ba743c9510d06)) (q (w 0x2b542a88b41141a 0x25d478887f9161e 0x25c4a88ed31baa 0x333e5898ccf131a) (w 0x3b1a6eac2bb10dd 0x1a04542865d1486 0x254431a85291487 0x33166628a169e23))) (q (q (w 0x399e5898f111ccd 0x2474421881102cd 0x37241a486629e23 0x26347338cce9e2b) (w 0xe8c47e8f10999f 0x169c434879f074a 0x2fdc44f854508be 0x25c70a8553114a)) (q (w 0x17ac2e089ab051a 0x114c0388951080a 0x2a04450840d1626 0x333c4c684f707fe) (w 0x19d44e2865a8f3f 0x17ac2ed898d0f3e 0x101458989ab12a2 0x3064767479f999e)))) (q (q (q (w 0x19dc32d8e67931a 0x10142f5898d0f3e 0x330466789511626 0x25441ff8b130896) (w 0x6e4421479f999e 0x114c03881c7123a 0x25442538d13029a 0x3c463cf83c3199e)) (q (w 0x1514799ccf31149 0x3c443618a2d0b4e 0x30f4450854f113e 0x12c450b8421081a) (w 0xf0c53b85c1094e 0x26344a88ccf0f3e 0x27e45158868987b 0x259440a4f119142))) (q (q (w 0x2214788891d1086 0x30f41e2898d17fa 0x17046898377029a 0x12c453b84a70d02) (w 0x137c04b8a170786 0x10344a8879f199e 0x12524b2cb130842 0x286467e84a7188e)) (q (w 0x1e7c6678097142e 0x37d24b2c96512a2 0x2f141e184b1138a 0x26344b28ad51da6) (w 0x254404b8ccf0f3e 0x258e4b1835094ef 0x2c4a53bca771625 0x2d0c66789511926)))))) (q (q (q (q (q (w 0x29dc4b2879f012e 0x37d47338680812f 0x2c4c52883c30962 0x1e7c6678951131a) (w 0x5345154097812e 0x20423cfc5c10a2e 0x10142298c110122 0x6dc1a884fb078a)) (q (w 0x259626f8465094e 0x1d5c4b2879f1ce5 0x313c20685a70f32 0x17045fe8bf5110a) (w 0x15141bb8c1510d2 0x383c2a7897d114a 0x37d444f85d51142 0x7cc6e486811cce))) (q (q (w 0x39ec4a88e870bb6 0x19744c680971626 0x7cc6e486811cce 0x2c4c73d8e870bb6) (w 0x1e7e4a88097131a 0x2c4c4c68cc512a1 0x37242f4865892cb 0x259476982a303e6)) (q (w 0x2c4c04b8e7b12a2 0x94c5064a2b931a 0x25d45a08551085e 0x1fe47248d3d15aa) (w 0x7cc6e48ae91456 0x25444b28ed30546 0x25c5898e7b0f3e 0x37246de4965931a)))) (q (q (q (w 0x25442f882a303e6 0x263404b8b131cf6 0x61c1ba83a89457 0x13640458091165a) (w 0x17a41a082eb148e 0x19747458aa10952 0x7cc58d83c30cb2 0x176c2ea867b0cea)) (q (w 0x38dc6628b711456 0x39ec3cf895112ca 0x25964c680971626 0x117c43482c906e9) (w 0x1c40478b2d0016 0x114c785840d0a1e 0x22841ff8cc10896 0x17042ea867b0786))) (q (q (w 0x35040f9828d12a2 0x387c4c68e7b095e 0x2c4c04b879f12ca 0x117e3fc8a50812f) (w 0x26345898965012e 0x3d2462740978f3e 0x143e58d8bf50e1e 0x1d6a3cfc09710f1)) (q (w 0xf343ac8bd70b82 0xafc3b3475b8a8a 0x9044ce476788ea 0x58c3b342498492) (w 0x1d6c5fa88848ecf 0x1e7c4c68b1309be 0x18a4679888e8eb7 0x2544449875b114a))))) (q (q (q (q (w 0x101432d475b931a 0x182c62380d31552 0x1bf2447c62912fa 0xc8411681f31822) (w 0x17ac2f9865b0bb6 0x1d6c44785e30c8a 0xd542a7889f1142 0x1bf64a8898d1626)) (q (w 0x1bf24b2ca1719a1 0x1fe42778be10cea 0x223c4b283c1080a 0x2544450854f0eb6) (w 0x227c589898d012e 0x2c4c4a88c9306aa 0x3a6432883188dfb 0x25442ea89330633))) (q (q (w 0x17aa3adcb13131a 0xc66589898d0632 0x1d6445286290fa9 0x263426f89511126) (w 0x2a323acc8850f3e 0x1d7429688fd0e22 0x204476783150d02 0x196c1d2822d1086)) (q (w 0x1e7c589898d0746 0x2f823eac88512a2 0x1f54447c6290cea 0x25941e089ab080a) (w 0x2fd444283cd0eb2 0x153c18c85c117fa 0x1bf4434875b1142 0x137c04b8951113e)))) (q (q (q (w 0xc663cf8b13131a 0xdd443482450f2d 0x1c12b8cf70a1a 0x15bc0fa820f000a) (w 0x12bc30783c307fe 0x3b3c0f9868105d6 0x18a46d4822d1b3a 0x2fd45fd85430aa6)) (q (w 0x24cc14685c11142 0x16245518b0f178a 0x263404b89510632 0xd1449643199626) (w 0x182c17580d303e6 0xffe4c6895112fa 0x1bf6132825f06c5 0x72a3acc2bb0621))) (q (q (w 0x151450540998132 0x2164450889f0652 0x356432c475b902a 0x2b4a3eacae90f2f) (w 0x2df43ad492d961e 0x2544496875b9782 0x3ac26b83c50bee 0x136408f8b6f012e)) (q (w 0x1d6c4a8492d8632 0x3ac26b83c50bee 0x47c1e1831909b2 0x1f545b784d90c6a) (w 0x2544237898d110a 0x11945898319012e 0x24215411f89fe 0xe9455485bd0eb7))))))) (q (q (q (q (q (q (w 0xbac0f985d5125e 0x16542c4860f0a9e 0x25d44c486290c16 0xc6404b8951114a) (w 0x13fc08f898d125f 0xe7a08fcb1308ca 0x5bc5ce8951144a 0x254404b851713f2)) (q (w 0xe7c3fc8a16873f 0x47c4c689511126 0x164c6618b1308ca 0x2634449839f142e) (w 0xc644a88465023e 0xc6477e411f9626 0x285c3fc8951131a 0x25444c68b13073e))) (q (q (w 0x18542a28a36873f 0x12545c18659113e 0x229445085c10782 0x263418c89890aa6) (w 0x17542168009081a 0x19624b2c09712a2 0x25944cec3c30c6a 0x27e64a8898d0632)) (q (w 0x5fc3408f2f0cc5 0xc641e18a170c6a 0x282e4a88c21131a 0x28ae4c683190cb1) (w 0x21a444f87b510b1 0x7cc0bf8b83184e 0x185431b8675111e 0x27e450583c11456)))) (q (q (q (w 0x25c4c488a50aa6 0x176c2e0898d0632 0x5fe4a885d51142 0x21a41e682bb0f65) (w 0x30542a28859110a 0x227c1d3847d114a 0xf0c50b8c4703e6 0x15cc2c985950b12)) (q (w 0x176c2ea88a102fe 0x25444c6811f1626 0x164c5ad417f873e 0x17d21cfc951131a) (w 0x17aa3d9c68304de 0x5fe589817f073e 0x12421cfc5eb1625 0x19f431a87b59a8a))) (q (q (w 0x25c4a88aed13f3 0x16242c9817f0632 0x282e4c68b13073e 0x1ed44ba8ecf1a2d) (w 0x16542c48a0b0952 0x25c4a8839f0b26 0x5fc4c68b130632 0x25441ff8974873f)) (q (w 0x3ba21ffc98d0632 0x1f042ae84c707a2 0x1e7431387cd0ed6 0x15142d38a370f32) (w 0x305443483ff114a 0x126431a84a905b6 0xf0c0f9889f0a9e 0x15cc2c985950b12))))) (q (q (q (q (w 0x191458989510cca 0x12664508413131a 0x104c2a28a65146d 0x263418c8989114a) (w 0xf7c248462792a2 0x227c5de85690786 0x12644c485530c4e 0x17042ed85d51142)) (q (w 0x2c4c18c8951073e 0x5fc449898d023e 0x17542a98c0c873f 0x17dc18c8951161e) (w 0x5fc4c6839f125e 0x3d4c4a844919626 0x2a3c68e4499812e 0x18540f983cd04de))) (q (q (w 0x1a0c33e8a25110a 0x151408f8951125a 0x17dc2a884991142 0xe7c4978491113e) (w 0x3a64589817f131a 0x19623cecb13131a 0x221430a87870ae6 0x1e7428e892d0e7e)) (q (w 0x126445084130a8a 0x227c449811f0632 0x24bc2fb84910aa2 0x2c4c0bf898d073e) (w 0xf343ea88848e7f 0x18543cc87cd0aba 0x189c51b85a70ae6 0x175445084130a8a)))) (q (q (q (w 0x124444f873f0b82 0x5fc449839f125e 0xc6404b8951131a 0x1a6208fc11f1626) (w 0x55441a417f808e 0x12462ed87f8873f 0x210a313c58915c9 0x2c4a39fc11f010a)) (q (w 0x25444c68319198a 0x7cc6818c968f0f 0x164c4a18c1117c2 0x1e1c4a880970782) (w 0x2c4c18c898d184e 0x1e7631a83c28f33 0xc644c6899d12a1 0x2c3c499888e925b))) (q (q (w 0x223e5748bbd0b12 0x1d0c18b8b5d088d 0x40c36286c70eae 0x53458b46c58a7e) (w 0x24be2898d13081a 0x6e24a1c5d516b5 0x1e2428c88fd029a 0x15143a0855d081a)) (q (w 0x311c45289431142 0x1e644968573125e 0x227c1e686c510b2 0xc6404b84bd111e) (w 0x1e1c39f898d1626 0x1b1608f884312a2 0x35643c4c47d0785 0xc6404b892d0b12)))))) (q (q (q (q (q (w 0x1eca3ccc98d1626 0x164c60881f30bb6 0x2c4c18c8c270f32 0x22143c38951131a) (w 0x103422347998d8a 0x53426d8519078a 0x1d0c0b381b901d6 0x1ece3dd87b711fa)) (q (w 0x227c2a2893f1141 0x25442fe8543181a 0x1ede4c68b130632 0x1eee18c8a4312a1) (w 0x7cc44f8c291331 0xc644a88397181a 0x223e2a1898d1626 0x18062828bdd0c01))) (q (q (w 0xd2c2328a1f1a55 0xe5c44781f30bfa 0xc8430082bb10d2 0x210c3d9879910b2) (w 0x185418c873f023e 0x1eec31488a50c6e 0x25443c386c5110a 0x26f44504601931a)) (q (w 0x356444f894308ca 0x25c3308ea90b26 0x47c42187b31626 0x229430a83190e7e) (w 0x1b1444287bb0c52 0x1e664c689510f0e 0xf0c23289650f6d 0x194c3008683173a)))) (q (q (q (w 0x18d431488a50f32 0x22143d987bb0c2a 0x2c4c18c80970d8a 0x25443c3873f131a) (w 0x308a300c11f1086 0x74c40a46c58bb6 0xa470447999086 0x24ec11c814b0292)) (q (w 0x309c152834b0076 0x372467f42398b2a 0x1b143cc823903e6 0x18040e6891d1ece) (w 0x263408f8b130632 0x2162300c78712a2 0xc64613873f0a7e 0x2634589811f1086))) (q (q (w 0x224c20988a08f0f 0x1b1c3a184471266 0x1cfc4a883cd0f0e 0x263458985950c02) (w 0x2b6c61485528f0f 0x227a3d9c5951312 0x26343d988850f0e 0x1e1e4a883191626)) (q (w 0x104c0b3898b088d 0x224c42c88a101e6 0xd2c5bd8815078a 0x30a454286610c6a) (w 0x309c300873f0f0e 0x16544c4811f1086 0x25444c683191626 0x3d9c11c87988f0f))))) (q (q (q (q (w 0x47c5898319123a 0x1e1e3c381cd131a 0x164c78a8e430be5 0x2c4c18c895116e2) (w 0x3d9c48e8787131a 0x7ca3dbc11f0f32 0x3a2c0f947bb8d8a 0x3d9c3cc87b70d8a)) (q (w 0x47c589831912a2 0x2ce23dbc787131a 0x22942e086c30a8a 0x38543438413122a) (w 0x30541cd88a110d2 0x223e0f98dc916ce 0x25443dd83191dd5 0x1eee3c3898d1626))) (q (q (w 0x223c58986c512a1 0x25443dd8589113e 0x1e1c39f898d1626 0x224c08f88430f6e) (w 0x2ea412447bb8c02 0xf443b385a70b5a 0x1d9458b8545145a 0x232c0b088a50d86)) (q (w 0x153c434841307fe 0x37245b38c151142 0x178c4a8866503e2 0x47c42187b70e7e) (w 0x227c3dd86011126 0xf464c68b130b12 0x1d0444289f915a5 0x126445084130a8a)))) (q (q (q (w 0x176c57688a50aa2 0x162444f83d103e6 0x25c4a885730b26 0x1cfc4c68b130632) (w 0x25e30088930f0e 0x131c2378b7b1109 0x22944498b17078a 0x263418c80971312)) (q (w 0x6e4361898112a2 0x1cfc30087bb133e 0xf4608f88430f6e 0x10342098c051141) (w 0x254432c863507a2 0x1804449898d0632 0xaec4d443d1812e 0x205442c88690642))) (q (q (w 0x3c546088c150cc6 0x22941e881f31b92 0xc644a880971312 0x1edc3c3873f131a) (w 0x39b204bc11f1086 0x6f433f840d1362 0x1b0c45089810baa 0x2dc44cf81b90eca)) (q (w 0xc644a88a2b0b26 0x1edc39f898d1626 0x1804449811f1086 0x1e7408fc0970a3a) (w 0x2eb218cc951131a 0x47c58983190b26 0x1e7c04b898d12a2 0x47e5e281f2812f)))))))) (q (q (q (q (q (q (q (w 0xc6657486370f66 0x7ca1e8cea31791 0x19642ed8c190c6e 0x7ca1ffc5eb0cc2) (w 0x18061ff84998b2a 0x1972329c6531889 0x3b9c32986c38f3a 0x18061ff85930c02)) (q (w 0x2142329c0750371 0x1cfe6e8886b12a6 0x2732154c46f0551 0x36441d28dc7030e) (w 0x17a44bd84a91da6 0x34f46628b710baa 0x7c41ff8593182a 0x18dc32e82f305d6))) (q (q (w 0x1c426441878c02 0x25c4218711158a 0x76c1a98ec88e23 0x7245238ea30e32) (w 0x3b4c6c880eb0e22 0x1a046628b710952 0xd041798321012e 0xf0c2f486370cba)) (q (w 0x35f40c385d50b26 0x39241ff86011d16 0xbcc7168dad11a6 0x164c30086370cba) (w 0x11bc18b418787fe 0x61e18c818687ff 0x25c43487d3105d 0x18060c388788633)))) (q (q (q (w 0x1c1e07981d30e0d 0x16f2388c3cb0ab9 0x148c1c247418cf6 0x1d960e98a86870b) (w 0x111a3b3cac3062d 0x1e1e3a281bb098a 0x3aaa3ceca150d59 0x148428f84c71de2)) (q (w 0x2a441e783c71302 0x11bc20987a90d5a 0x1ea604281ba8f3f 0x131c0dd8445062d) (w 0x1ede53687208f67 0xde01b81131289 0x1abc3ddc0970d65 0xd4a465c139111f))) (q (q (w 0x8b40584353812e 0xae015840a925b 0x2a49fcf270785 0x159432c494381a2) (w 0x19645658660928b 0x2596510872092a3 0x170c3478ea31579 0x241c04286ea931b)) (q (w 0x2ff44ba46eb8532 0x267e501854e933b 0x114a4d4c29907a1 0x314432e49b19a1a) (w 0x14a41e0863516b2 0x26a634b89a8937b 0x1a8a4e6c0b90d45 0x7c473049f985be))))) (q (q (q (q (w 0x28561108b549417 0x13ea331cbfd0cc5 0xc0c70e4a1f895e 0xa342b988d09457) (w 0x114a468c5f10bd6 0x1f9a2b6c56d1966 0x104c3db4a378f9a 0x143406884928f6f)) (q (w 0x28dc2af44938952 0x290e20984c6946f 0x2762523ccd30ce5 0xd8c02480110482) (w 0x1acc35786cb0372 0x2a22532c6ad0e16 0x364a536c7190f8e 0x25c7004a7788b2))) (q (q (w 0x1aca547c37d1513 0x2762550c3cd1422 0x87c007826105ce 0x4cc1dd80b50262) (w 0xdfc523400f82ce 0x4c63a481b6816b 0x145a099cd8f08a5 0x1f4a10fc5131a76)) (q (w 0x3c1db42e7839e 0x291e04b86ac801f 0x16b2554c1cf0a05 0xcac438496592ca) (w 0x2b1604b83d0957b 0x2b2e44c816110dd 0x1e0a572c43b16fd 0x1a3c3594b138576)))) (q (q (q (w 0x2cb66498600962f 0x11ea59cc0971215 0x2d0618a83170936 0x28347828269192d) (w 0x1a0c13585b89687 0x2d76664891496ab 0x380c1b083790d41 0x37cc73e4b7f836a)) (q (w 0x275c5bf86cb0a66 0x2dfe04b8dff0d62 0x2b925ceccc90371 0x170c5174bad84c6) (w 0x2b7656e83b8945f 0x34e236ec0c90db9 0x393c64b4bbd83ca 0xca407984cc9793))) (q (q (w 0x5142038a5097af 0xa347024c238282 0x30f60b881a09853 0x19820cac1950331) (w 0x66632d863514ba 0x132a52ec085088d 0x18dc3314c4580ea 0xca418746638692)) (q (w 0x9cc3fc82aa9987 0x26664cc889e8557 0x3316421854110f1 0x21221ffc3cd07fd) (w 0x2ff40924cc98532 0x1c4c419412597ea 0x228c5b081a88e27 0x28443dd41a9812e)))))) (q (q (q (q (q (w 0x333e25584969423 0x21fa668c2991175 0x333c32e4cd38532 0x262c52e4cf39946) (w 0x5d4564498b951a 0x340e0e68f67123a 0x247268ec0851089 0x2b2053c1cd014e)) (q (w 0x1b840dc406980d2 0xfec5e946e182c2 0xd043168df497a7 0x7ac71784c89a57) (w 0x3d41d982dd043a 0x3dc18a43b3851e 0x34ee3ab87e69a73 0x228c14d84cb1085))) (q (q (w 0x84c66b89048537 0x335e03880ae8997 0x38b26a2c1e70161 0x344a6c7c3c10c6a) (w 0x61a6c9c3c108fa 0x23c65a4d9d97ea 0x18bc241860e9b5b 0x12de78584b69b7b)) (q (w 0xa2c14482991ded 0x37267928f669b8f 0x182a6e8c5db16e9 0x1a446034e058c52) (w 0x1a5e34b8dba980f 0x33625dac2a51769 0x231454b4cd983c2 0x23164628f3e9b77)))) (q (q (q (w 0x1da25ebc1d317ad 0x1425b47698782 0x1a3e3478a66896f 0x8e201fc3c1007d) (w 0x195c555423983ca 0x299e0f28c768caf 0x23423cdc6950f35 0x25c1dc46958d2a)) (q (w 0x59c360871911a3 0x1a4e34989d098ef 0x195a05ac6910169 0x45c621465787ca) (w 0x1d414b8adc8d23 0x2b762798d8893a3 0x153a061c0c30255 0xdac28b4c438b22))) (q (q (w 0x20e21b5c6790cee 0x15641eb46778656 0x256401289828cf3 0x38de03889829c13) (w 0x204a1c1c383119d 0x266451b48cf81ea 0x183a51bc89f114a 0x18ac3ca468d8d1a)) (q (w 0x390e2f08b0a8f2b 0x63c0c480550355 0x9d613a81a48313 0x20f443b816110c9) (w 0x290e0b08a429c9f 0x398624682d10c25 0x63a733c40b0785 0x2d843db418f80b2))))) (q (q (q (q (w 0x62c44988791142 0xb1616e82c48317 0x3854576827703e5 0x7340d38f668f6f) (w 0x229c4648cd49cdb 0x213266ac9871146 0x2af44284e738cee 0x217c19588b8957b)) (q (w 0x21146c2884c9cfb 0x21e437588a29b0b 0x9dc57646eb9086 0xcac6034aed9c2a) (w 0x3a660868f209d0f 0x210a755c8d91edd 0x21443f4dcb9b96 0x43406a4ec99092))) (q (q (w 0x209c1c688729d9f 0x18c467f48279322 0x6260c481a49323 0x3b4e24782d10c1d) (w 0x146a775c3cd036d 0x2522630c51918c2 0x34b42df494986fe 0xe9c48e45b78b6e)) (q (w 0x3bfe77f887e9dfb 0x3c1642d81031089 0x1ff2785c3a71085 0x2eca0ecc82f03b2) (w 0x18b46a74bb3884e 0x136468885169a9f 0x3c342448acd084e 0xc40f181429a23)))) (q (q (q (w 0x344067893c9e1b 0x339413186a09e23 0xee41db821d0ce6 0x19ce21d89388773) (w 0x291a61ec0d71879 0x29446004ce592da 0x13642b38afa9e2b 0x159e08b834709b6)) (q (w 0x2bee1e681030559 0x282642e8a091169 0x50a793c32b0d29 0x28ea17ac14905ea) (w 0x18a45424f2f8bb6 0x3cd61be8828950b 0x29b23c3c6af0f0d 0x9144b34a6d89ca))) (q (q (w 0x3d0621b82fe9e7f 0x34a27a4ca8503e5 0x104c52387bb0f0e 0x13944054787810a) (w 0x1746524d29909a 0x234e46988f308a6 0x72479c2f71b49 0xdf44b34ca5949a)) (q (w 0x1c67d4da582ae 0x300e2fb8c0299f7 0xc9c6738e310d41 0x1f47a84e318646) (w 0x3f46df4f5f8486 0x10c421c85a69b7f 0x88c10c855e9ec7 0x2d562ec8b548433))))))) (q (q (q (q (q (q (w 0x38544ba8a851d8d 0x3d962a68f309d8f 0x3dae23f84ed09b1 0x38d27b6c3df003d) (w 0x2c6400e4e358a5e 0x293c5d8820e9ee3 0x18c43408f710912 0x3cbc2b789a703e6)) (q (w 0xf0c64983df0b16 0x1c641818772949f 0x914751836f1216 0x75c4174f2f86fe) (w 0x21b42a2886a83af 0x346668c885c9ee3 0xf0a7b9c2451205 0x37fa628cc511a4e))) (q (q (w 0x1e4c2c34f75812e 0x3de63a284469eef 0x200a7bdc6e90495 0x223c0dc4f7d8be6) (w 0x34ee04b8d3a9eff 0xc3a763caed1d8d 0x1df419288eb0986 0x1c84473855f0a96)) (q (w 0x3a0a192cdff0e0a 0xf0a261c629133a 0x69a67accf51a96 0x2403380e705f2) (w 0x3e0607a8a8a85f3 0x3e0e2378161098d 0x10d41328d250835 0xa5c03a89768837)))) (q (q (q (w 0x3e1625381429a4b 0x212c44687651039 0x22c41c68830903b 0x212e14683d0871b) (w 0x274a446c9dd1b09 0x12e432e49d38046 0x51e0a4814703ca 0xb6225ccbfd1d15)) (q (w 0x361600384b9133a 0x200c4348e471151 0x3e1e6928dfe9d17 0x5240a381cd1d15) (w 0x18ac1e184090b26 0x198432e82f105b2 0xc7c6c2800717fa 0x51e1d183470226))) (q (q (w 0x51c103820d0995 0x228c47488a8828f 0x37cc3b24d8590d2 0x33b41d38ce71092) (w 0x1c8c14c881b10de 0x1eec6ff83d10d5e 0x21a23b2c00d012e 0x37cc5434e8b8746)) (q (w 0xdec3508f0b1f13 0x228c67683350fc2 0x3c2e0068097102a 0x33b66768e23150d) (w 0x22147458f0b0ec9 0x1c8c3dd86af028e 0x1d961d180971bfe 0x206c4378ced1091))))) (q (q (q (q (w 0x388e2c48ca099db 0x213c4108f8919cd 0x1a1a785cc0706f2 0x61c2ed86551c3e) (w 0x33b40f988691e16 0xddc1468293051e 0xd1410183d1120e 0x221400683210682)) (q (w 0x1c8c3dd86af028e 0xd061d180971bfe 0x210c45485070ff9 0x12bc28b814d10d2) (w 0xabc18989bd0cba 0xf0c241862b0c1e 0x26cc038808f0746 0x32841d38e230b1e))) (q (q (w 0xd1657383e91e72 0x34545df86571445 0x2c6a283c20d000a 0x83451c834507d2) (w 0xe9c3cc465587d2 0x382c0758c0e8caf 0x1a1e322881d0272 0x1a1c4168b731e11)) (q (w 0x1a1c60b880a8d0f 0x10e42e887a30e52 0x302c2f3837b0b82 0x1c8c3d589df1d16) (w 0xd041bb82e30d5e 0x37fc75186ad07a2 0x163c14c87e10f76 0x2b9c2a985a10a86)))) (q (q (q (w 0x19541d381470f32 0xd1428383a3041a 0x25c7118ca10ae6 0x2a1a1a2ce231146) (w 0x141e410884f1e12 0x271418f859913c1 0xaac5568023054e 0xf742c98cb51b5a)) (q (w 0x1c64683c31c7e 0x10842a781470746 0x1262155c345159e 0xd0410f865b0736) (w 0x285c31a8ee7094e 0xe8c0038d8f030e 0xaac1e081470cae 0x3c3c48488b68933))) (q (q (w 0x3a2a2e8c8b1117a 0x7c439185df167e 0x25c2e882d91bfe 0x51c32b83a3000e) (w 0xd145678421081a 0x153c18f8c910932 0x165426582ab13a6 0x2b3c2108499154e)) (q (w 0x51c32b8341068a 0x3e0441042ab874e 0x225224cc89d109e 0xd022e8c84512d6) (w 0xd061d381470cae 0x10f40c38b2d0a1d 0x1a846f988e28a1f 0xc7c42182e5055e)))))) (q (q (q (q (q (w 0x16542e084cb0cde 0xa4c14785f30be2 0x380410187d7051a 0x21a424c837f1d46) (w 0xe9c1a089d30a1e 0x22140a386570556 0xd1404b800d0746 0xaac5fa8af68557)) (q (w 0xedc1468ebc8557 0x3e1c42143418776 0x23fc3fe89c3012a 0x2561558765012e) (w 0x25604a81470cad 0x3b020a3c3e71221 0xf7427c42ab867e 0xdc615802f01c6))) (q (q (w 0xaac75881f3040e 0xc40a383a71ece 0x2540e68efd011e 0x12b47c240378226) (w 0xf7401c840a828f 0x81e0908a588073 0x35a201bc0370cad 0x167a1a2c56b046a)) (q (w 0x19b21f3c409046e 0x1cbc30f868b0942 0x1f5c38c83b5163e 0x1eac2f3857f1d46) (w 0x37642dc44099d46 0x5b404481ca8997 0x143e6f8856a89f3 0x1c344ac8c7d1385)))) (q (q (q (w 0x187e4c188848bbf 0x234c58c8d4b14a1 0x2dba32ac01d07ca 0x1a3432e465789e6) (w 0x19b623f862b09b2 0x11fc56946878786 0x13e2346c3c109d6 0x251426b476583c2)) (q (w 0x159406584dc903b 0x37ea416c60b0c1e 0x27bc45342c7858e 0x2a4245ec859102a) (w 0x39d2488c51f08ce 0x251639084c91442 0xf424d9c52d1b15 0x1f6a1e8c293066a))) (q (q (w 0x25c75147db812e 0x131a4f0c719137b 0x1dac0ad86cb0176 0x10e448046b38d66) (w 0x16ce2d986829203 0x2c9a4f7c32f061d 0x139469c494d929a 0x11c407d87b294b3)) (q (w 0x80c1ac853288e3 0x2d02365c0970d96 0x139402f47518ea2 0x5840dd47b38672) (w 0x28462728a10950f 0x119428c840d1535 0x180a54dcf250a5a 0x1a6439582b708da))))) (q (q (q (q (w 0x174c5bc87a10f46 0x5413182210bca 0xa2c48583f70096 0x239c6ff86f316ee) (w 0x10d435689df0e42 0x80a15bc54512ca 0x185c4c6446d99ba 0x1ab61f288d28bcb)) (q (w 0x1e8e1bb83ab1875 0x28a2236c09708d9 0x26045234aad8b82 0x2cfe2e08e1a959f) (w 0x242a51cca391149 0x3362485c967075e 0x12cc17c4b4185f2 0x1a1a17cc16d19b2))) (q (q (w 0xf64487468797ea 0x221c4524b738786 0xaec62a8b2a910f 0x305e2e080b4981f) (w 0x22f261dccf51a21 0x256c44f88a30aea 0x217a45ec987114e 0xa6a4c3c81b01ee)) (q (w 0x256c3fe810300ea 0x34c28b429b90b2 0x3156237888481a7 0x1ef263ec3c508a9) (w 0x184c45247bd9112 0x16742008b1a8c27 0x15b62b685f28b3b 0x184a648c9d706bd)))) (q (q (q (w 0x17ee23285430bf6 0x2292650c9bf1c49 0x214543493d927a 0x33b62c78e5c950f) (w 0x2292663cbf5198d 0x8d40a54cfb99f6 0x2e722cfc3e70b3e 0x20525cec097010a)) (q (w 0x25c5944d1181ee 0x34e66b888b29653 0x25c23786170fd1 0x24960b089249a97) (w 0x25c29085cb0fc9 0x57c20a84c68b97 0x11c60ad8470882b 0x18ce5c786331529))) (q (q (w 0x19823f2c97f1149 0x1224452497f9836 0xb662fb82d88913 0x2292165c2cb1149) (w 0x18b445242cd859a 0x18c631888a48c5b 0x2292306c60d1149 0x183c452460b8c16)) (q (w 0x15362a688a48c1f 0x2292320c5f70c81 0x17dc2a9491f923e 0x182630488a48aa7) (w 0xed21ddc0970775 0x17dc16b43b5812e 0x125e2fb849685af 0x2292314c6291149))))))))) (q (q (q (q (q (q (q (q (w 0x25c326462f8c5e 0x193e04b864e8c9b 0x192a324c0970c91 0x11fc452464b812e) (w 0x120e24188a488ff 0x1252243c4871149 0x123c45244958bee 0x123624688a4891f)) (q (w 0x179a303c6071149 0x25c33745e7812e 0x19c604b86708cdf 0x229216ac5f705a9) (w 0xb44452462b8c56 0xb3e16788a485a3 0x13221dbc097076d 0x25c26644c9812e))) (q (q (w 0x1de62fb8778899b 0x1542526ca4d1149 0x17dc53145518bee 0x29fe53f88a494c7) (w 0x14ca57ccaf91149 0x25c3024533812e 0x2e3e5c788a48c0b 0x2dea5b4c5f716d1)) (q (w 0x2c8c4524b7b8bee 0x2e565ca88a49647 0x22925c3cb871149 0x25c34548d791ae) (w 0x2db604b8b6c8d17 0x1f9a094c1291149 0x25c39047e7812e 0x2a4604b8a908e43)))) (q (q (q (w 0x1e0a5c9c0971725 0x29f44524783812e 0x2b5e56b88a494fb 0x3002584cb091149) (w 0x31244524c018bee 0x30d661a88a49893 0x2df25c8cb911149 0x23044524b7d8bee)) (q (w 0x2f862fb8be09183 0x22925e6c5f71799 0x32144524c47988e 0x307e60f88a4990b) (w 0x1faa645cc8b1149 0x32fc45247eb812e 0x31a62fb8c68997f 0x27aa604cc091149))) (q (q (w 0x257c45249eb812e 0x26e04d88a492bf 0x2292683cd071149 0x17dc5ff482b9056) (w 0x1bb62fb86ec97ff 0x1ee231ec5f70c79 0x25c3f447b9812e 0x24a649488a48fd3)) (q (w 0x22924bec97d1149 0x2b8c4524cbb9976 0x35c66c488a495c7 0x35fa6c3cd871149) (w 0x345c4524d7f8bee 0xc6e18d88a49a2f 0x36325cdcb9b1149 0x17dc2ee4d898bee))))) (q (q (q (q (w 0x362e6d488a48bbb 0x229261fcc3f1149 0x25c47147df8fbe 0x36366d788a491c7) (w 0x16125e3cbc71149 0x36cc4524585812e 0xdbe04b836e9b53 0x22926d7ce151149)) (q (w 0x3934452497592ea 0x376672a88a49b67 0x22926f8ce531149 0x37ec4524ae195c2) (w 0x37fe71388a49bf7 0x7a2312c0970c49 0x337c45241e9812e 0x37966f288a499bf))) (q (q (w 0x2292484c0971211 0x25c7534de39bc6 0x254e04b89529c03 0x259a2a0c0970a81) (w 0x25c14f4967812e 0x25a604b8968853f 0x229229ec0970a79 0x25c51e4e159e06)) (q (w 0x23d62fb88f4947b 0x229254aca951149 0x16644524e1b9e0e 0x23ae04b88ea8b33) (w 0x2292541c0971505 0x3c8c4524c339866 0x389e2fb8e4a9c47 0x288a545c0971515)))) (q (q (q (w 0x17dc6994a238bee 0x392e79b88a49a67 0x2292726cf311149 0x25c7a8401d803a) (w 0x295604b8a549ca7 0x229272acf451149 0x3d2c4524e5d9d96 0x1e6e3cd88a49ceb)) (q (w 0x22920e0c0970381 0x25c1c24c8f991e 0x17dc6174385914a 0x29ce04b8a72985f) (w 0x2b1a112c2251149 0x25c4bb4ac78bee 0x355e04b8d5692ef 0x312a383c0970e0d))) (q (q (w 0x25c39f4c4b812e 0x1ed62fb87b48e7f 0x2292745ce8d1149 0x26244524e059c0a) (w 0x36062fb8d809313 0x2292173c09705cd 0x25c378499d933a 0x2c4e04b8b128de3)) (q (w 0x2f5a532c09714c9 0x25c3e94bd7812e 0x3a3604b8e9c8fa7 0x2292007c097001d) (w 0x25c5504aeb95d6 0x1e7e04b879e9543 0x33324b2c09712c9 0x25c6624ccd812e)))))) (q (q (q (q (q (w 0x34ae69588a4998b 0x328a679c5f719e5 0x17dc51b4ca38bee 0x2b744524a37812e) (w 0x1e7604b879c95bb 0x27426decdbd1149 0x17dc66749d1812e 0xe0e04b8382999f)) (q (w 0x22923cac7951149 0x17dc6304c87990e 0x2bb657688a498c3 0x229274ecf111149) (w 0x32944524ea39e92 0x26464c888a4994b 0x22926a7cd4f1149 0x25c6d247b78f6e))) (q (q (w 0x80e04b82029b4b 0x348a4a4c0971291 0x25c5ae4d23812e 0x2a1654288a496bb) (w 0x22925d9cbb31149 0x3b4c4524e619cc2 0xee604b83b89d4f 0x3d7a504c0971411)) (q (w 0x19544524eb1812e 0x293e52788a48cab 0x1262425c0971095 0x38d44524499812e) (w 0xf4604b83d09c6b 0x229275ec0971f0d 0x17dc78a44c38986 0xb1e16388a48bef)))) (q (q (q (w 0x2292760c0971e7d 0x20b44524ecb9eca 0x33d667a88a4905b 0x2232769c0971e55) (w 0x3b1c452488d812e 0x19b633688a49d8f 0x229253dca7b1149 0x25c6924efd9ed6)) (q (w 0x102604b84089a4b 0x3cba1a0c0970681 0x1a344524f03812e 0x244604b89108d1b) (w 0x1aca4a2c0971289 0x25c19246b3812e 0x74604b81d0864b 0xada71dce3b1149))) (q (q (w 0x25c48542b7812e 0x1a1e34388a4812f 0x2292485cc3b1149 0x1af44524c3b9996) (w 0x18ce31988a48d7b 0x13cc452c5671275 0xba665c3470d22 0x32a427e84cf080e)) (q (w 0x3c2e2a28d749e0f 0x192a4dac9b50c95 0xca41014f118c2e 0x3c8e66e8ac49e2b) (w 0x37aa31dc63b0d01 0x19ba6f5c7210a8a 0x153c5704f2b86fe 0x1ee44354f2f9a56))))) (q (q (q (q (w 0x265c6a44f3190da 0x1e7279bc845108e 0x1ac415a8e4105d2 0x15d45bb42e99eea) (w 0x2f4e5e985e69e73 0x21b44358ef510a1 0x3d163df8e0a9e7f 0xca47a4c2bb0a65)) (q (w 0x3d4615d8d229e97 0x183c7afc6150d15 0x3dae04081ba9ecb 0x19ba53cca791799) (w 0x19ce30b8c750ce6 0x183a69dcd3b196d 0x9bc1d04f81819e 0x3e16157860e8743))) (q (q (w 0x80a7c3c4650c15 0x5347bf4f8986fe 0xa342e089489eff 0x3e2e1908ac49293) (w 0x31126d4cda90bd5 0xe9442681031d3e 0x20d44028a8f10e2 0xa3415181d9160a)) (q (w 0x17c429685db0602 0x36a450b85db110a 0x176c5ba85db142e 0x31162c985f496eb) (w 0x2dd468b826f16b6 0x1dc4a94b5b8bb6 0x124450b4077851a 0x3b9c6bf4b759ba2)))) (q (q (q (w 0x2d6e5ad8b751b53 0x36225bac39d1afd 0x192a74fc1f1072e 0x2bfe3f387cb15fe) (w 0x2bfa7c6c07112a5 0x229c2ed867f0c2a 0x76257fc5db1a12 0x25c457f4d099d1e)) (q (w 0x164c61b4aff8602 0x30dc5b886c4986f 0x2df462a4c378bb6 0x311403b889f0f3a) (w 0x2ff4300867f0c2a 0x76c15d86c516e2 0xe943fe889310d2 0x345c6848c37123a))) (q (q (w 0x2d6c57f85db1dce 0x1b142488b7095ff 0x2e065c48b808923 0x2e264388f73115d) (w 0x3c9a5bac49116e9 0xe7433f861515fe 0x3dcc1c74c378bb6 0xd4c14b829f0646)) (q (w 0x1bcc62e8e8d100a 0x22d44578f750e46 0x9641808665186e 0x176c248819115fe) (w 0xa7c51d83c2853f 0x176c1ce8b751c6a 0xd4e4738720853f 0x17ac2b98c378abe))))))) (q (q (q (q (q (q (w 0x150c58288af16a2 0xa347798a0d0fca 0x7c4180829f192e 0x2dd42488aff03da) (w 0x28ac705429f8bb6 0x1b5c35487bf0f26 0x17c2248c323064e 0x178c248884b9096)) (q (w 0x2bfc2ed82590cca 0x28ae3f389bf0f9a 0x2cb25bac2931cd5 0x31567a98c45887a) (w 0x176c22fc45f0c01 0x350403b88009a13 0x18d468485db0be2 0x3dc41cb86830cfe))) (q (q (w 0x19142ed8a2b0a8a 0x1de5ad855118aa 0x3a7c55e83770405 0x212a31ac5db1afe) (w 0x195c442484b8bb6 0x2a94232898f108a 0x205c22f88951522 0x1a0c28e884b0652)) (q (w 0x21ac4558831072e 0x260431a8c5500ee 0x2bfc2ed8301148e 0x1de2a88b5b053e) (w 0x3a5c418837d1479 0x2834344849088bf 0xd7c19581570476 0x178c1be87d3144e)))) (q (q (q (w 0x154457f82590cca 0x3dd435887230576 0x117c3f389bf0f9a 0x18d65ad829f00ee) (w 0x1c4a344c5451065 0x19fc6bf861518aa 0x1a2424847138bb6 0x9ac1018a0d0656)) (q (w 0x117c31a871306ee 0xaec3f387cd137e 0x19942f1855100ee 0x2d6c14f8aff04b2) (w 0x9ae4b8831880ef 0x36a214fcf691125 0x2a2203bc0771cb6 0x117e6bc828d15fe))) (q (q (w 0x117c1bb8d1712dd 0xa3456280770bb6 0x1de2ed8aff0be2 0x5560e781551739) (w 0x221426f80eb1a75 0x30ec74c8d611e42 0xe6c01e81cd1c92 0x21e454888a088bf)) (q (w 0x11bc166860e8c6b 0x175433a863508ca 0x14b4449851d08be 0x2dc401e8eab110a) (w 0x117e3cc81cd123a 0x11442ce80a30be5 0xbd458a80c90342 0x10bc0f98d651982))))) (q (q (q (q (w 0x242ea85db0cf6 0x381c01e80d70a5a 0x38e46b3459d96e2 0x17c42f587f90546) (w 0x734703859d1476 0x1e6406b891d16e2 0xa8c78b445f88be 0x167470381f28b3b)) (q (w 0x1e645b8803d08be 0x117e7b381cd123a 0x6740338dc30285 0x4544aa818e8bb7) (w 0xe6c07082f50342 0x2eec53382a503e6 0xf42ce852d0bb6 0xf0c48e81cd0f32))) (q (q (w 0x176e7b3852f08be 0x392409585e90055 0x7cc73b82f51ac2 0xf42ce845f054a) (w 0x50a015c1cd1ece 0x2bc0ce806713f6 0x7342ed802b1776 0xf0c48e8799007a)) (q (w 0xae7b3852f08be 0x18c443482cb0c1d 0x1dac769853702c2 0x7cc3dd8cc11586) (w 0x33dc44289ab054a 0xac26f8bc309e2 0x224c1e1803d0b3a 0x14740e6891d0f32)))) (q (q (q (w 0x3d9c296852f08be 0x4bc69d402b9086 0x3dd2097c30d11da 0x3444097819d8e0a) (w 0x205443489ff110a 0x1e62097c7990a5a 0x135a097c12f074a 0x117e0548d01080e)) (q (w 0x13e627c80eb0a65 0x294a29bc1190e99 0x303a2cec537092e 0x1ac462585db875e) (w 0x72c0388f750e0a 0x14dc2ce80b302d6 0x73419482bb09f2 0xf0c1d2886913fe))) (q (q (w 0x4bc3cc881503b6 0x2052097c52f0a5a 0x4be09781d783ae 0x59a27cc1fd0621) (w 0x32c6c6459d92c6 0x17a64af89311c9a 0xf0a31ac6151f09 0x15342ea8b091702)) (q (w 0x37d41468f8a8ceb 0x12943f4467b9546 0xfec388446988d2 0x5960b28b128d13) (w 0x7ca16ac2ed05a9 0x26fc3f347118692 0x1d361bd8e248e27 0xeda425cc890c05)))))) (q (q (q (q (q (w 0x1c8c1da48ed8656 0x138c50a495f9eea 0x189c7a68c0292c7 0x355c335879c8c4f) (w 0x19ae15d846f147a 0x37aa4b7cce51491 0x97c12549ab8b86 0x289e157836e93f7)) (q (w 0xf0a072c0e51239 0x26a44374a2b91f2 0x3ac64084c894cf 0x2a552c8431523) (w 0x33455287990226 0x15c03081a2954b 0x12de25b8aa495ff 0x2b223b3c7670f75))) (q (q (w 0xf143b34aa583ca 0x1354075888508ca 0x4aa25bc4b71593 0x2c2625b80cd13a6) (w 0x134406684b71d09 0x314c0054b159612 0x13540668b15022a 0x23c45844b159612)) (q (w 0x3344e9800a91e3 0x114a478c8f10846 0x21324e9cb0909aa 0x15cc32383210cbe) (w 0x1fa40ff8ef5061e 0x211c2328ccf132e 0x1f9c3e68f750e0a 0x11fc515845c8c8f)))) (q (q (q (w 0x33407588450c8e 0x23c458a8b0909a2 0x134446984b71072 0x3d9a22ecb0909aa) (w 0x24fa25bc1cd15fe 0x15e0458c5b00ae 0x2c2422e84d51521 0x274c01180e488bb)) (q (w 0x26a2011c45d019a 0x221222ec8491ce6 0x3ac1e284d5062e 0x114a323cac308ca) (w 0x8e01181c91592 0x24ea0e4c4970039 0x67418745958b2a 0x192c30b88a88cbf))) (q (q (w 0x23c607b89ee91a7 0x126c05f8b3108f5 0x2041e68aa10ece 0x11ee26488cb008e) (w 0x188a24dc9710ee9 0x25bc1018a89094a 0x119449e4623931a 0x14cc56182af06a2)) (q (w 0x211207bc0f70f76 0xf142ac85730ade 0x23c452c88eb03ea 0x3dd4382880b065e) (w 0x20fc69487bb1586 0x133c387432f8c8a 0x274e1838ac4931b 0x1ab24f7c24512c9))))) (q (q (q (q (w 0x29c43074a5997ea 0xcac72c83ba94e3 0xf0c25a890a9523 0x242e2a68b871b0e) (w 0x1ab2564c1030ecd 0x97466d4aff9926 0x2c561058a389613 0x38225c0c54d18d5)) (q (w 0x349c65f4b878a9a 0x2f0e24484211432 0x2d625c8cc171721 0x307c0f945298a52) (w 0x30d255ccab9184e 0x3bcc64b4c1799ea 0x15345598dd9141a 0x7cc1168d8a983f))) (q (q (w 0x16246958aa3178a 0x30ee5fa8ec6984f 0x145a629cc7118c9 0x31945f184270f5e) (w 0x3d426647af97da 0xc841a38799102a 0x18545f740f59086 0x2fb63ce85331a76)) (q (w 0x1a125f7c01d1875 0xeea297c4b10a5e 0xf0a342c1b91186 0x33f40c248c38c72) (w 0x34746d141858a32 0xf0c23e8a1898ab 0x13741ec8cfa98b7 0x120406d4cbf891a)))) (q (q (q (w 0x14c42548d9081b7 0x36dc02382c48a63 0x1c143bb853f0622 0x310c6c54cdb91fa) (w 0x46c5d745998b32 0xa641498b78975f 0x153465d426384c6 0xf0c67a8b8c96f3)) (q (w 0x25c447588a6971b 0x26a621c8d70ae6 0x28e41068c430ca2 0x2efc1f584df11ae) (w 0x11fc26c46518a9a 0x2e3667a8b8d177f 0x1c6434b8e7d0405 0x3b644d44c43937a))) (q (q (w 0x2144bb4ce590fe 0x26844534d019eea 0x1f434c4d0990b2 0x1347014d118106) (w 0xe944244d1d973a 0xa2c1ab886f1a3a 0x2e416f8ce71a22 0x39f4187830b160a)) (q (w 0x342442f888b1172 0x255c3f3894719ca 0x32e268ecc430e42 0xa0466d4cb983c2) (w 0x13247ba8ac500fe 0x3a0409c4d278206 0xfd43244d2982ce 0x2a522bdc57b0aba)))))))) (q (q (q (q (q (q (q (w 0x1832319c6330c62 0x36c254ac2af0c2a 0x161417f84c7008e 0x11bc27184e11526) (w 0x131c0bf875e85ff 0x5fe54984e9088e 0x28e2274ca4b1731 0xa6328802907d6)) (q (w 0x12c13386a50b9d 0x376c05d8011086a 0x4e45b281bd0326 0x1b043b186bf12da) (w 0x64e29187190e36 0x33ea133c27f164d 0x33c0648931133e 0xedc10e8c7a8193))) (q (q (w 0x148e39186b111a2 0x13222c2c7930b05 0x1bc448d45cf8206 0x27947388b388ca3) (w 0x364235fc72112ae 0x151445946f1821a 0x312c1d885da8ebf 0x176e0e681cb00e2)) (q (w 0x267e35281050621 0x72a549c3291589 0x2e320f1c1e30122 0x7fc4784b658232) (w 0x2e6608684d891e3 0x197a63dc48d1d9d 0x262a32fc85f1116 0x534465498b878a)))) (q (q (q (w 0x1a2c31a85329a57 0x35960d68f668c6b 0x2a0a0e4c1c9194d 0x5dc6304a83835a) (w 0x16602c869a9acf 0x2c9a6bfc2970ff9 0x3af43f7488f911e 0x1fd675e87f48fdf)) (q (w 0x2a3a3f7c7ef111e 0x1fc441d8823052e 0x391a3f7cf670fde 0x1fc441d884f052e) (w 0x2a3e75288d0911f 0x1abc39186f30372 0x1fd46c3c7bb1eea 0x3941d1888f1afe))) (q (q (w 0x114403887ef0a5a 0xe8c00480051582 0x1642118519074e 0x211c4e888008fdf) (w 0x1ff44e888428feb 0x27460a98966911f 0x2aee0818abb0eed 0x12b40a380410289)) (q (w 0x3a1c45a4041894e 0x2b0645b885d10da 0x39214dc29b1085 0x1a6c04980050012) (w 0x11f419d8c5e9aff 0x2162211c4230a36 0x35fc34d80710b9e 0x210c3f78423110a))))) (q (q (q (q (w 0x16602c869b0126 0x2a049c2bd0621 0x145a211c0591bda 0xabc06a469b8912) (w 0x317e1f58c9e8fdf 0x19321a9c35316ed 0x179a2fcc32b0bf2 0x26f459c87ab0aae)) (q (w 0xe2c19b86a096ef 0x1c646718a89158a 0x18547c34c9f937a 0x32726bfc8dd1dd6) (w 0x1341b04c9d882e 0xc144654d9186be 0x2a142cd430591c6 0x35dc2114da99312))) (q (q (w 0x370e2a689289b63 0x1f7a00fc3db003d 0x379c00547df8a9a 0x1ac1ce81aa9beb) (w 0xd2c5fe814a9c73 0xc341d6835e9c93 0x1f9c7ba89470d62 0xadc6f54e4d8576)) (q (w 0xefc3a38462856f 0xf347bc87ba8e8f 0x37566ea885e9cb7 0x18ea740c93b1015) (w 0xbd231dc39b16e2 0xf0a742c1150062 0x13ac3364e8d81c6 0x8f412189d88cdb)))) (q (q (q (w 0x8f412189d69d1f 0x3dd4358836112ce 0x3a7e71781ea9d2f 0x2b464ad8ad11ee9) (w 0x1cca773c54d17d5 0x380c66647338d3a 0x35c71c81f29de7 0x3a479d84d89c73)) (q (w 0x3c5e76088a081d3 0x3bca793c95b1671 0x7dc0fe86a11be6 0xa1c1448243047a) (w 0x26d2779cf750de6 0x194443449b58f8e 0x12347c046519142 0x3da60a384969e77))) (q (q (w 0x328e26d8ca309b9 0x847b488d91599 0x7640b780071946 0x73408e89cb0396) (w 0x3de677e83c29ed3 0x356e08e8d5b1ed2 0x1c7868eb301d1 0x272c6ad80310396)) (q (w 0x41a074c1cd023a 0x2e4083c0030d6e 0x7fc25e8a3f061e 0xeb41938e968d6f) (w 0x240c02486b7157a 0x3dd438286f312a6 0xa34006889f10b2 0x3a427981cd015e)))))) (q (q (q (q (q (w 0xe941d3812d035a 0x356c01881cb029a 0x3a60e6811d1396 0x3a607488d917c9) (w 0x7340e5816f03ad 0x272e04681da8d6f 0xfac65180e90d6e 0x131a35bc007023a)) (q (w 0x22844498dab159e 0x11940a681c71386 0xfac26e8489171a 0x72a0e3c6b7023a) (w 0x4740e681c71396 0x3a44e541c781d2 0x21a47a888a08d6f 0x5341d283a710b2))) (q (q (w 0x73408e86b70396 0x75c0b7842a9397 0xe944e189cb038a 0x7342a886b70396) (w 0x71c074811d000a 0x272e002842a8d6f 0x3c1c2038ec50421 0x71c0038d470786)) (q (w 0x3a40eb816f074e 0x129c04681cd0396 0x71e08e84db09ba 0xa0c13e80ef1895) (w 0xabc3c1830b0a66 0x2b3466e84b10c1e 0x3dd4382847f0cda 0x21a40e383e10786)))) (q (q (q (w 0x72c42c814d102a 0x73404683a7074a 0x71e35b80e9023a 0x76a108c54f15f1) (w 0x273a074c0e9038e 0x1ac1e181f307c2 0xc401380a8838f 0x1e64074891d039a)) (q (w 0x3a43cc402781d2 0x50c07181c687c3 0x24740188e850292 0x73401383e1022a) (w 0x23640748f6701d2 0x1792013c0e90f32 0x5dc45081a706ee 0x3d9c0e680671742))) (q (q (w 0x5cc28a40e9923a 0x34bc00541c78916 0x71e7b38027038e 0x3d2417283b11de5) (w 0x1f5c0d881af0ce2 0xdfc15d89bd11c6 0x19421f0c8691086 0x9cc038828d0b7a)) (q (w 0x7cc05480b104d2 0x216408b82ab1856 0x236428e81cd07c2 0x1e645f1803d00ce) (w 0x71c02c8ca5123a 0x3d9c013800b02ee 0xf8646c8bbc84e7 0x9cc08680d717c6))))) (q (q (q (q (w 0x24747b38799038e 0x5cc6e488a8838f 0x22a2139cf670916 0x9cc0058177174e) (w 0x71e7b38027038e 0x12dc02e80e3127d 0x22a4005852d00ce 0x1e6401381cd04e6)) (q (w 0x9ce0e3891d1ece 0x2a940d380e10741 0x3afc49f44b780ce 0x1e640e6806700ba) (w 0x3aaa28ac91d1ece 0x9d235bcbe3007a 0x3b3c35b81a505da 0x145400580d70916))) (q (q (w 0x3d9c3cc8027039a 0x9cc4a58665123a 0x71e0138f67038e 0x2a0bdc11902f5) (w 0x9ce0e3817b004e 0x28141a789c51ddd 0x100c2a881491232 0x292c5c58a6307be)) (q (w 0x11f46108c6509e2 0x72c25d876500ba 0x16408883a71b1a 0x3ac7a544bb839a) (w 0x13c640a81db0eca 0x153c73a84070151 0x17a45d9852b17c6 0x19c42c84f10d36)))) (q (q (q (w 0x76c43483a70112 0x71c0e682730976 0x4447ae81ca84e7 0x9c13981d703b2) (w 0x266c0e381cd02f6 0x3cea0e3c027038e 0x28744538a3d1ebe 0x21645b784df09e6)) (q (w 0xdf4068814d074e 0x21a40e3818d105e 0x2e3467d418d83ae 0xdf47608a3d1142) (w 0x9c005882f053e 0x78c42c81d70222 0x21a40e3818d074e 0x6360eb811103b2))) (q (q (w 0x24fa0f1c03d0785 0x63404481cb00aa 0x7340eb811103b2 0x15451e8efc80ab) (w 0x21640a6882f06fa 0x63404483a70396 0x75c43481d90222 0x32e40054055839a)) (q (w 0x1534569418d8a6e 0x7418d847f05f2 0x44440a83291e92 0xe9c42c876501d6) (w 0x9ce0e688690782 0x69406a82d516c9 0x120406f89d50f62 0x14dc005818d02d6))))))) (q (q (q (q (q (q (w 0x7341d3802704e6 0x24478e818c84e7 0x1540e3802704e6 0x18d426f86ac84e7) (w 0x19b418d88a70a9e 0x8c40a83291e92 0x6343b280eb0222 0xe9c42c80270122)) (q (w 0x63602a827310d2 0x19412a826900d1 0x1a60b6808900ce 0x69406a8377144d) (w 0x5ac24080df13aa 0x10a403485370016 0x21a413988a1031a 0x1540e38027039a))) (q (q (w 0x2b4117804280d3 0x5b45a040438152 0x1c1435885da831b 0xf0c529848d1eea) (w 0xe9c42c80b302d6 0x1d94005806910d2 0x7212ac055004e 0x6341948b731e92)) (q (w 0x3ac0888537102a 0x2164034886904aa 0x1540e381cd074e 0x9560b68f4680d3) (w 0x227c134c8d90d59 0x1c44ff81db12a6 0xa5c005816b0396 0x44412a80270ffa)))) (q (q (q (w 0x26212ac1cd03b6 0x2c01381cd02d6 0x2660ed8111004e 0x328c1ef8b710a61) (w 0x7404c80091a66 0x76c088802704aa 0x254c1468f7c84ab 0x2e2c52583df113e)) (q (w 0x14c0d180e30786 0xe9c0e5885900e2 0x4440e6809902da 0x154034825503b6) (w 0x1041e14055838e 0x7345c584d907b2 0x15446c8111004e 0x1f62020c06903b6))) (q (q (w 0xa64781405586fe 0x28f41d68f4880d3 0x5b62798ec68133 0x183a12ac47f09ad) (w 0x53458942738c56 0x34405081a2853f 0x114407280d71ede 0x3d5c263851d081a)) (q (w 0x1364421846502c2 0x9c0e683a9022e 0x224c4348f67123a 0x136217cc041038e) (w 0x1dac17c431b891a 0x1043cc88d90f76 0x10a6020879885f3 0x2c2a25dc6171e55))))) (q (q (q (q (w 0x22a425d85c10aa2 0x229c17c89bd0fae 0x3c2a25dc869038e 0x291c51688a1048a) (w 0xbe443c889f0976 0x12ee43481c71126 0x17fc30d861911c9 0x2e5c42c82bb03f6)) (q (w 0x171c56c83c50792 0x1f9c3e685450b8a 0x13c62a284130b4e 0x128c27383bf0ec1) (w 0x115c22c86930c96 0x2c2c2e08d310762 0x12f42ba84f11142 0x229c4498551025a))) (q (q (w 0x28b44de87c70f56 0x21e444f8a4713be 0x71c17c842910d2 0xf0452b43bf9146) (w 0x104c2d385c116d2 0xac7a988a10a8a 0x291c51688930aa2 0xefa273c879113e)) (q (w 0x71c25d84e711b2 0xefe21482f90082 0x34c225dc10d19f5 0x3ad425b44e78762) (w 0xbd4116818f03e6 0x100c0a480b10152 0x73446c84db07de 0x2c03381c7003a)))) (q (q (q (w 0x9c17c84290976 0x10448e83bf1ece 0x2a41468f8c89e3 0x145603381350162) (w 0x131c42184411999 0x1eec3b5889308ca 0x110409e8ad28883 0x5340c780a9007a)) (q (w 0x45c42c85150346 0x2c03384f101d6 0x73448e8879113e 0x740208f67004e) (w 0x10a41df84bb038e 0x1854347413d85f2 0x39144548a691146 0xec01e81f316e2))) (q (q (w 0x22c78e8eb71142 0x24747b38799039a 0x43418d42f98a3a 0x7435e82f90016) (w 0xc6e3cc84f3004e 0x26940a28d410e21 0xefe279810d01ae 0x323431c83490d91)) (q (w 0xefc0058f1d05f2 0x31a45b88c2f1cf6 0x13cc48e8f67004e 0xbe618d81cd0f32) (w 0x45c1908f4910b1 0x3cf4699866101d6 0x1da401e8b7b1d56 0x9c18d82f9026e)))))) (w 0x1e64279891d1ece 0x137839a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,53174921293816299727917475598088454154),(14,995415378846400626),(15,8892371093803075444918),(17,14161666199),(18,127008760782983),(19,14429511713),(20,1058472920454586482),(21,1139543211708235809),(27,113811735502881),(28,8560262141533687586951),(31,8892303531561723437201),(32,118209983537185),(33,60452194623461913275760774),(42,563016481593065531),(43,64080706283422559432220811),(44,14698537099),(47,9335043359741414146080),(49,13892935819),(52,563012083009413175),(54,1121528813870399654),(59,139104395567159),(73,11437499269896189689875),(74,136903090692231),(75,265735470309449754),(76,4243016879569996300310),(77,9187577556224219463794),(83,6493965560761608634401),(90,68726725247035),(97,7896026205551422775430),(100,69521315270104604231188594),(105,990912326558498963),(109,64987621918987124745617555),(114,7637663695530825400353),(116,4462672378298273122475626348814369),(122,75262458390563537725816846),(123,626472919716927443170583044121),(131,25993012034457986477932550),(143,1121528813870022824),(146,9187455916698049331334),(147,963870386419859607),(148,9335020892325443477618),(151,1139532211961094177),(152,6936809416135599331503817682403334),(153,121510599188622),(155,616563660953190001583801720865),(156,1288047087694594070),(158,1117019165855006753),(163,7859263322892843270280),(170,50033080918045),(178,4243160996958571937803),(179,1288047087694561294),(180,27202970889757340920266758),(182,9335174018564957085810),(189,120410952949907),(191,31608697295079588116064290290408068527680766754822),(194,66499000662538279307149450),(195,1139547611097399503),(196,4462669911486872350414054800654482),(197,9298240005717674803242),(198,544757696257681158551547027595),(199,8043618172539877081231),(201,436943330585811472800078855681969345478671),(202,8154168030943002083464),(204,1139547610493280440),(206,311),(207,121508719665298),(212,1657463217445486696),(219,1540279456911474758),(220,1288047087694594062),(221,1288046537603203086),(222,1558296054712582170),(223,11585118260682304167978),(224,50583642456090),(225,1040450824827379878),(226,1058470170803519626),(227,120410953170977),(228,8154442781860782784658),(232,2213875027614258954266),(235,10470228001),(236,10470162465),(237,10201727009),(241,116558501388425),(244,111234457600773039487164461),(245,222104838832168),(253,13208413748962376736809),(257,4026990624),(259,968389382498607239),(264,76171477274750968814780530),(268,1612345298024603689),(269,891425031574052344718489616454),(271,66499000698567076326113426),(274,76473745650164368942637170),(284,616566985314505793359047762065),(292,2515296122368783587787465577086982),(298,972895731307823218),(305,558506282278354993),(307,86440373038946707107471389),(308,127008023109785),(309,11807033202148497391648),(313,1121513419297931378),(314,623988277582909994478114914452),(317,8892389092256384262289),(330,1657391190910009385),(333,72544035498893660140527648),(335,698121168120897578),(340,12765664863547799822362),(341,55315034689386229911437448),(342,3837386676579871416342),(347,37480943641132247355310118),(354,34456525938062699905761286),(355,68312352552513623454531698),(357,102816485367922),(358,99517816004722),(359,100617327632498),(360,102816350888050),(362,851282596369686643),(363,819754100241612915),(364,837768498751094899),(371,1441184320109928477),(372,517972786523103285),(378,7969808679346279465096),(383,57491565274013368737156950738342133766),(386,18136064266755552825303066),(390,11437499272096421175318),(394,1540279456911376406),(395,1540278906820018198),(396,1441254145809383456),(402,20106885893416393068330141798646513702),(406,1396182408629731369),(407,7895918115859816964126),(413,118211728761031),(414,36269877760486248263516184),(416,96722773211589328304013344),(418,9150666051479267647654),(423,136351858475181),(424,1540279456911474710),(425,517972787999858726),(434,11585037213481465954335),(437,9335156003616356540603),(439,58827899101234),(449,14020088509751536082989),(450,563012631691485213),(454,1135033560404377661),(455,37478951172067865624117276),(463,9150287688078612226075),(464,1135011022429913265),(473,215418795910374265792569221138),(474,175925887434800),(475,175925887434784),(476,117279825469335655615528992),(477,175925618933792),(488,2751725593),(496,64987179102553213584441489),(499,136355549880457),(511,103367400792108542871592982),(516,309521583996839002460630941736),(522,12765556771658379026443),(525,269898132273184108093777444874),(529,1058466873409659014),(547,1504245711217672206),(551,113813011087375),(554,113812742193227),(558,9150666024536668110878),(559,532377692914555063382530179212),(560,378345254753468432),(564,517967839459205205),(566,1116992773347049504),(568,856757880895007686586643243027),(573,282281462117727569246406565910),(575,118211795902578),(577,120410819158130),(579,117112149532786),(580,120410953375858),(582,118211661160562),(583,120410684416114),(584,503677388511116232134092336718140674596908),(585,121510397894811),(586,963886882650996851),(587,981901281160478835),(588,623987672086856398450318598176),(589,93700901424897285605965855),(603,41875144457904848849307853798786605195),(604,139104932503705),(605,8486470661086244921458),(609,9335174019114646044786),(611,1558295504352788506),(612,17594266599438),(613,9298240006267967348906),(614,2066251526631850164238),(617,73752592532275843088703636),(627,111225640025577860217905185),(628,1040449724912812182),(636,1396146124410241031),(641,68722698223645),(642,16926990841650492131688462),(643,5801393134317497642352485331558432),(644,563016481593032760),(647,1044962122311057585),(648,68723436568618),(650,3245574296003587065323773148061751),(657,1072090530620873365907048841248),(660,76473745650166570784825544),(663,9335115470120399896733),(665,30790016974870),(668,12765628834750780792858),(669,10551947470165694996497),(670,4243233078744013463607),(671,10551929453568162258958),(672,43432857034774),(678,129208120270962),(680,15436898419),(681,15705333875),(691,75264229494199290384801945),(694,72846340961487381637677238),(701,113652235457531251960594505),(702,108208048433055081740124230),(706,15053047625036465766440),(714,9187564034427402395801),(715,282266651374322594358569009170),(716,626472924144713527747822157938),(717,8855486620552029077654),(718,26599578134303431016497166),(719,614090803631881119930512515220),(729,9335043406478376927403),(731,1058470170803470504),(741,563013732679770189),(742,940931148534689195368192270396),(743,391843406298734606),(744,69521278119894782356971552),(749,589421237993840665280265473181736889491474),(750,626472622134709627167352127603),(751,8523413693780991590568),(754,4612231017211802509372),(755,1657386792527921200),(756,8338914727845095194738),(758,1121528814205984944),(763,76171514199764863985188979),(764,931024605758256128664122351638),(765,97863179329587),(768,1139547611097399374),(770,544983387359035417),(771,134704335839346),(772,124808731189362),(773,134155586912370),(774,134155586650226),(775,134154512908402),(776,1139531116543705242),(777,124258908258418),(783,127007485706326),(785,37783359595007339110301728),(786,931043344219167655751412285492),(787,623997044324473768516387455091),(788,139104933027954),(789,136905641074802),(790,136905640812658),(791,139104664330354),(792,139104664068210),(793,9150643533480057020530),(794,63473070155292609173970966),(797,139101644169373),(798,9150688572223633391731),(799,1139543212648366256),(800,1135041810500321395),(801,1058456975589851235),(803,235859405758615),(804,1693419988130267224),(805,1693419988130267192),(806,1693419988130136120),(807,1693419987324829752),(808,128655343091726),(809,1288047087694594065),(810,1040453024588947570),(811,1121514518809403545),(815,8855473083357954768918),(817,1139547610493132953),(821,37783175023969513712836634),(822,1121514519010951282),(823,1711436585663037500),(824,1711436585662906428),(825,7707625170971705306018316785516572),(826,9335137998015349612658),(827,819742001720664094),(828,98531328466168114862940166),(829,1121530463808970784),(834,2066251526631850197006),(835,1121514518138536050),(836,1612345298024849481),(837,66528238829624),(838,9187514494833447780466),(840,9187559539076192723097),(841,544997684231733304),(842,8892393559568301883424),(843,175929444237344),(844,213856219643910),(845,990912328974418034),(846,216055242899462),(847,218254266155014),(848,213308745809960),(849,34456525915544702910005266),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,1896072624640409638),(854,127008090284239),(855,3514655),(856,3547451),(857,409868250168680467),(861,3547417),(862,1121515066619011186),(863,32340942624702301068320786),(864,3383583),(865,1139547609419546808),(866,1139543211641249949),(868,1121530462063755417),(869,2176968032515577339926),(872,3318049),(873,216057524879400),(874,218256548134952),(875,220455571390504),(876,3187043),(877,3187015),(878,120960977133715),(879,747746613439941906456316837930),(880,2312459644815663473045341129138190),(882,3186987),(885,8855364983769000132640),(886,134705007009907),(888,995413729242980499),(889,3547439),(890,3186995),(893,3383607),(894,1414190210337841178),(895,1049465171377447046),(898,3547447),(899,247724370334834713),(900,3383611),(901,3416379),(902,1040455773166624934),(903,1035947225669755014),(904,1121498023584923801),(905,371),(906,13208332681419566997559),(907,136355079839911),(911,508937546768842766),(912,424),(913,3547457),(914,3252585),(915,28110587807869520008265734),(916,3252597),(917,218258695880776),(918,222656742391880),(919,224306009833544),(920,3285347),(921,179771359182854),(922,3318087),(924,32039633624114613744893962),(927,91282533493061179851276302),(928,9335110968719057592490),(929,3481935),(930,3514703),(931,504449342854725648),(932,27506272503542194532073478),(934,503638508511097502809358146676074482122792),(935,3318099),(936,1010262439420710375717817466898),(937,3383639),(938,62567150450249943745183770),(939,3449175),(940,11437499272096353927190),(941,119860593516691),(943,8855491060922825105507),(945,3383643),(946,716158662482206859),(947,47834259308566),(949,3514715),(952,3318109),(953,1441220604195176496),(954,11437373169657520209951),(955,10551929453568162258970),(956,1062974317032202355),(959,972895731240788118),(960,98416425255046),(961,32438948806682),(962,1612398074918617126),(963,3948013107173992423450),(964,120410953375944),(967,1824024375511933004),(970,75264155639667351533183090),(971,75264635318065312367788238),(972,10604445729),(973,127243907139973097386860582),(974,63779392602162),(975,37783175096029308653264927),(977,911200342474686613275548295225),(980,1288072926217846806),(982,3481969),(983,5050901892951276789328367901163670),(985,9335043359741346840601),(986,569518312498392242719450267763),(987,9335174018562608398450),(988,517972787932479526),(989,428),(990,76171477306278366437564558),(994,15436406921),(996,37783396497499936803749944),(997,3449209),(998,3449191),(999,309521584070549424160954171448),(1000,136905372336297),(1001,1441184320109936669),(1002,75264635367604908268863694),(1004,563016481593065532),(1005,3758358545),(1007,71032915243979706371031154),(1008,7583793184),(1009,16174678125),(1010,1062978720179241074),(1011,420),(1012,63779392733266),(1013,4243215057748501389391),(1014,1549697656571709014030),(1015,7748326147773932134451),(1018,70727990267159723423039514),(1020,136905372827849),(1025,16107307057),(1028,8486213926214093299735),(1032,963870386419859479),(1038,75264635322574959376261330),(1042,1116992773615460380),(1043,138550948626493),(1045,1139531115671011442),(1046,73753072219680453824766066),(1061,111834161457776018038775858),(1066,8486186851288941322263),(1082,1697887849535553558),(1091,9335174026812032729202),(1092,9298244509316563935374),(1093,1080990366620844071),(1094,7626810007714714941075601494573086),(1095,711647909988532250),(1096,113260302041103),(1106,75264155639668449299849369),(1118,9150666050926558773335),(1120,986407080079966322),(1121,136905640968373),(1122,120960977617035),(1123,111829881547431942942285874),(1124,136354877808745),(1125,17594266632214),(1126,10551947470165694996502),(1127,8043465012764586795031),(1128,175925887369248),(1129,13873086517063852032056),(1130,102260688543771),(1131,1058473471284658290),(1132,14564384921),(1133,3383599),(1134,13872496542763753201752),(1135,3088695),(1136,13893189647),(1137,32989308665882),(1138,3099395317540793450536),(1139,3481959),(1140,68727060520992),(1141,66527433523256),(1142,1441218405239021600),(1143,1058466873409683663),(1144,11437526317885521584153),(1145,139102986379445),(1146,74962256293718162583183475),(1147,118207567044679),(1148,118211393167499),(1149,127008023150791),(1150,3547423),(1151,118211392708743),(1152,4575283480916958478376),(1153,1360143716006101034),(1154,113812742398087),(1155,175929444204576),(1156,517972787932512298),(1157,8892389116448727556210),(1158,13892698183),(1159,113812742332561),(1160,4612167953621134778447),(1161,886441239347285044121161228386),(1162,10551947470165694996494),(1163,8486470663288824971398),(1165,1360145915297792014),(1166,10604380193),(1167,842271545871089778),(1168,34456378341592113233592338),(1169,1396182408629731366),(1170,11585118278274758623263),(1171,11585118260681968443421),(1172,9298276030114432434290),(1173,1771076599854733148174),(1174,6826056503580221866120),(1175,42041298039091981039655947453574930446),(1176,1017933926738837618),(1177,139104396075240),(1178,16174096433),(1179,191870416814152),(1180,3431499767861029175324),(1181,1121523864993988761),(1182,1139547609016713330),(1184,8523413693231168536710),(1185,116008879734918),(1186,62565896143685233074757654),(1187,3449143),(1188,8744553896798023278624),(1190,11621714496409299034126),(1191,103914385932346),(1192,9187523502580377649304),(1193,56628540211214),(1194,102814874558598),(1195,3481903),(1196,8523413693780991590534),(1197,15436529703),(1198,3800263490556664102922),(1199,4026990640),(1200,23878351220444054044270614),(1201,2454448892348718348022446475845676),(1202,58830449360938),(1203,32989308600346),(1204,30788406132753),(1205,562999985160060959),(1206,3416445),(1207,563012083009683516),(1208,16644489273),(1209,213310893555784),(1210,1139547609419415666),(1211,1950085029078229006),(1212,986407080079843475),(1213,9335151499467107565724),(1214,1139547610090455154),(1215,108208048306936699987476518),(1216,3416411),(1217,127008023109774),(1218,118211393167502),(1219,8855256894083166822423),(1220,1139547610493419634),(1221,7342159966391041777686),(1222,1035947225468428422),(1223,8486484121853924925523),(1224,1139531664151781490),(1225,1035930179346415677),(1226,13208413754460270542886),(1227,8633787858466026315806),(1228,128658296430691),(1230,1139547607271678066),(1231,1002825126782159350724638687242),(1232,66528037232672),(1233,972895731307700371),(1234,118211795427475),(1235,16174620839),(1236,7583760416),(1237,4612203994514123972650),(1238,86441553801710807428620317),(1239,8892371093802672767112),(1240,127007821783182),(1241,1139531115805499549),(1242,15201202581012011188280),(1243,11585118287070851473434),(1244,8523413693780588937350),(1245,120410080493651),(1246,413),(1247,3449203),(1248,132502963200105),(1249,118211392684167),(1250,101716705247376),(1251,126456253825191),(1252,1035947773277192231),(1253,119860593516679),(1254,34456525915544702910005271),(1256,270248416054075421),(1257,247724370401951767),(1259,17833685210871661313736710),(1260,1918659564040838266886),(1261,3947837442596651810822),(1262,9298275992726473170974),(1263,3416435),(1264,321),(1265,16175169585),(1266,1360145915297710094),(1267,1040455772025569414),(1268,1117021357562339383),(1269,270242368740130830),(1270,4206335084793312657414),(1271,58830449360955),(1272,129204025663563),(1273,164380478373928),(1274,136349642858551),(1275,1117021362931564587),(1276,34456636623030742931537938),(1277,10994750418568285085706),(1278,1612345298024710199),(1279,1302582),(1280,129207784136843),(1281,129207314800782),(1282,129207784038539),(1283,12617969311018801094687),(1284,96723216208173269390852128),(1285,9335174029561348718773),(1286,1139543212648317098),(1287,75262421393492053551399059),(1288,544983388365463574),(1289,1139544862318485724),(1290,33853797224871843798065196),(1291,139103053766856),(1292,1139531116342493384),(1293,118211393175753),(1294,119311441510457),(1295,995414829023428760),(1296,3481963),(1297,8043748803866770071667),(1298,139104060407989),(1300,13355929156955451023419),(1301,118211728760971),(1302,3416427),(1303,13356357008817132494890),(1304,7600896314770914394139),(1305,127007486189710),(1306,85765866643483),(1307,1053968764360261670),(1308,1058472919313989746),(1309,132506990731465),(1310,517946946456313882),(1312,16175136817),(1313,104576031409769848825667615),(1314,1058466323049865370),(1315,416),(1316,14020088508102268911676),(1317,128107534688406),(1318,986406529451376754),(1319,626470506182407361891413753970),(1320,14832836808),(1321,118211594494102),(1322,11807033199947459985440),(1323,1117025214578606280),(1324,136904701567183),(1325,1441220604194979857),(1326,1504245711217672223),(1327,16174129201),(1328,1080963976328511545),(1329,9298280537014675341427),(1330,2170366398229017461856369264246802),(1331,1080966169043075104),(1332,9187577558973267247304),(1333,1058466323049431179),(1334,15201202550773159034905),(1335,233649442471950),(1336,9150580471538992431218),(1337,72544035498893657992978474),(1338,139104060407869),(1339,224307956056143),(1340,8117553800061971415155),(1341,986407080079573106),(1342,124259646742642),(1343,1017933926604423282),(1344,129207314800838),(1345,7600896313663080882198),(1346,1139547609419292786),(1347,10551947481162623213590),(1348,4026925088),(1349,409860003831472150),(1350,1288072926284996630),(1351,96725207668329622987300878),(1352,96723400707168341942788128),(1353,30239791251481),(1354,124252666609715),(1355,1053963273782313166),(1356,1441220603993653277),(1357,503678055741790088286143465109240276279323),(1358,13356005721448725102666),(1359,968387729137189002),(1360,463919145969901590),(1361,136905372786864),(1362,66496713050082214595928203),(1363,138554640253160),(1364,68722698215453),(1365,1040449725517127830),(1366,13356510121307381817403),(1367,32039412254177976394006534),(1368,65289927304997659861041304),(1369,1085494518957400233),(1370,5903665248452677296264),(1371,126455716831366),(1372,75264524660118867374694514),(1373,26297162157928485549760538),(1374,1116994974383554617),(1375,972895731106373811),(1376,792357796619918102712984354848),(1377,3514711),(1378,3758489632),(1379,76171514199764863649734771),(1380,391858252256043039),(1381,8855419042361449373723),(1382,118761685926023),(1384,1035927973544738838),(1385,8486475169637500305608),(1386,1035945575932575944),(1387,124259109585010),(1388,13208413754460270772294),(1389,1121523315976634537),(1390,9187464955233519591538),(1391,1121523315976364201),(1392,1121520564311597170),(1393,71032952232058840738758770),(1394,33853944816850376856010792),(1395,1040455772629557383),(1396,1121530463808970968),(1397,1058473471284396146),(1398,1139547609687761010),(1399,75263639121825537983979703),(1400,1053936331586150541),(1401,12765561280205473407007),(1402,74961333870937287085711431),(1403,972895730905047175),(1404,9298276030116244635762),(1405,31435871731116144759070751),(1406,1121530461929537689),(1407,9335137998015349579983),(1408,1058466323049701515),(1409,1612416766616289350),(1410,66524144861216),(1411,73752592536779443454320793),(1412,32038784983802034270830602),(1414,1058470170803527819),(1415,136905372827879),(1416,1441214006856777753),(1417,517946396431958042),(1418,8671010155020405497970),(1419,28723617905),(1420,1053969321029198031),(1421,128657491878086),(1422,1139544862251368668),(1423,224858516987944),(1424,13892698187),(1425,9187564043225643262066),(1426,26297235985448724523532298),(1427,10551803340134145040398),(1428,175929444237368),(1429,11437499272096421175334),(1430,1139547611097555022),(1431,8892393559566422835232),(1432,186368428949510),(1433,8855491084563197567006),(1434,977399330801049742),(1435,1135044011470176487),(1436,3221569574),(1437,1040449725516931207),(1438,1771076599854733115406),(1439,1630433372470599739),(1441,1139543212648317114),(1442,8634112174271495790792),(1443,1085496717980688557),(1444,1139544860908806301),(1445,1135039063265132746),(1446,225331384385924658206408327174),(1447,1666466567536140370),(1448,1117019163639873575),(1449,33853944816845430664527916),(1450,1139539913509404845),(1451,1360118426768850985),(1452,9335174029561348980936),(1453,1139543211574140983),(1454,409860003831472142),(1455,9298240006267967594703),(1456,138554573144173),(1457,118211728785558),(1459,1139543212648267957),(1461,118211594018951),(1462,931039717331005828323848421448),(1464,139103053611165),(1466,7261399777570449922909246882938918),(1467,4169450606049607680042),(1468,76171477279255116050219122),(1470,8523377665534265466995),(1471,1196798353319429846262175928238086),(1472,8671010166567828144242),(1473,1085494518957662409),(1474,1121523315976626377),(1475,8671010164368804855922),(1476,747790745615525802462866235440),(1478,1058472920454709362),(1479,76171477279255118197964914),(1480,71032915207917369683574843),(1481,931043344219167655751412547668),(1482,1139534964968824946),(1484,972895731106128019),(1485,1139534962686836850),(1486,43432857034778),(1487,1058466873409495179),(1488,1058466873409249419),(1489,1378133375638200343),(1490,9187523502030756167737),(1492,1630361895557636173),(1493,198465338834984),(1494,33853944816850376856051752),(1495,8523382168583600005267),(1496,8892371093253520957623),(1497,8670956121169920614514),(1498,8892371075658583056529),(1499,127008761258150),(1500,720655664502865969),(1501,792710509358227487),(1502,65289410557456870878118033),(1503,972895731307430002),(1504,9335137998014275797193),(1505,9335110967620418527346),(1506,136905372786861),(1507,1139534963089514610),(1508,139104396075177),(1509,63475173277808086433841299),(1510,8117553798412569755763),(1511,128107534778518),(1512,9187564045425672847533),(1513,7464223873909382567510261274902572),(1514,1845914700889494800027447644577810),(1515,247724369865023502),(1516,4612231016110881308731),(1517,1135039612953878729),(1518,118761684885527),(1519,1666466566462398514),(1520,70730278001254219290099827),(1521,121510733349021),(1523,972895730904850567),(1524,1139547611097555175),(1525,1044962122311057576),(1526,616528899539132577154924429334),(1527,9335174017465445892210),(1528,12618090908207934595091),(1529,1121528812863652024),(1530,16711885015),(1531,1121523315976560841),(1532,1040450275608289415),(1533,8560329705974532849870),(1534,16711884953),(1535,9298280537015010918515),(1536,76171514199764863985320051),(1537,9298280541962477576307),(1538,1139539913106604205),(1539,1441220604195176480),(1540,990912325082046578),(1541,1441220604195110944),(1542,1121528813870399704),(1543,777520040665260331767880409137),(1544,1139547610493149365),(1545,1139544860908806325),(1546,1139547609687875765),(1547,1121528814138876018),(1548,136905372410025),(1549,1612416766616059942),(1550,108208048433055081739894822),(1551,9335137998015349317746),(1552,1139531115805270173),(1553,8154289630882257092756),(1554,1139539913106366621),(1555,9335174030110903165042),(1556,9335137998015349202993),(1557,65288746528717261354746001),(1558,108208195993507317894889510),(1560,129758144053347),(1561,1017933924591100018),(1562,9187564045425673175154),(1563,57181517660198),(1564,1139539913509134509),(1565,1139547609688105074),(1566,56826413324833400894414988),(1567,1121511768487010418),(1568,53199119357155448965939336),(1569,1117024661197520928),(1570,1139547611097555151),(1571,120410684850290),(1572,9187537021627811831922),(1573,15975146110450277695502),(1574,1044962122311327951),(1575,1035947225669820618),(1576,129207314882767),(1577,8523382164185217736858),(1578,69520835506141546326319119),(1579,1121515068766748853),(1580,9335174029561080512725),(1581,1139531116678037704),(1582,132506990256273),(1583,1044962121572868231),(1584,8080637785666051260531),(1585,136355548422176),(1586,986399382491603098),(1587,13651153627726985224245),(1588,9187460451637516640371),(1589,1058470171944542394),(1590,129207784562827),(1591,9335169526511544508630),(1592,127007486197961),(1593,1058472920723677391),(1594,14020088512500852293692),(1595,2213825479221526577166),(1596,1657391190910009447),(1597,64986330538815023928729714),(1598,113808983547975),(1599,36272091640008665385730100),(1600,13893156879),(1601,129206508961931),(1602,972895729294139506),(1603,1121520566325100658),(1604,127004733890631),(1605,986399381619105906),(1606,1135044011470176468),(1607,972895727683526770),(1608,6368825186185023938097789209231366),(1609,139104396075225),(1610,1053962174002225353),(1611,139104396075184),(1612,17531416866987303042629638),(1613,886441239347352598115571785826),(1614,13355924648407215857675),(1615,1747465383017054240),(1616,69953138594112420575669741950050074664),(1617,8043748798918967836787),(1619,995415378779332754),(1620,9150553451042148909206),(1621,132506654679089),(1622,1121523315305160857),(1623,1414162721406165018),(1624,1085494518957547689),(1625,100067437764751),(1626,113812943519879),(1627,12618090910408166268950),(1628,5866771763054372855950),(1629,9298276030114096889970),(1630,224308023312483),(1631,8486470658337264525426),(1632,9335137988668561154249),(1633,1396146123604959254),(1634,113260301123606),(1635,1139547609352306869),(1636,131951998935070),(1637,1121528263040491673),(1638,17044175241230),(1639,1103501769634365555),(1640,138554572242993),(1641,131955220398129),(1642,13873068568094002561140),(1643,792721505079328783),(1644,8117283551094550700171),(1645,71946777681972486200700469567958466566),(1646,136351656902713),(1647,1058472919582457970),(1648,1842004685268148230),(1649,1441220608355901472),(1650,9150666037732418633760),(1651,26038665265),(1652,1824007878944710662),(1653,1639378441600868396),(1654,1121523315372531878),(1655,27112407089),(1656,113812741644303),(1657,9187460449436949430387),(1658,129208120189042),(1659,981904030141407378),(1660,32039412254177976394047494),(1661,8486470661086043594866),(1662,120960977551507),(1663,1139544860908757149),(1664,43433930784799),(1665,8117409652433872838689),(1666,15638143188),(1667,1121520564580032626),(1668,136351656583200),(1669,10551947455322220896270),(1670,127007821783239),(1671,15435489319),(1672,213860313350159),(1673,1139531116342476954),(1674,118209782145162),(1675,1139547610761625714),(1676,8634112154473641828406),(1677,1630433364417462314),(1678,9150666050928169631776),(1679,1121523865061097589),(1680,127008760971369),(1681,58827831918618),(1682,238046415151121),(1683,34457595853725325345423391),(1684,14943150779228091572246),(1685,85214298890262),(1686,130304208887976),(1688,13577348635934797389872),(1689,569518312461471699435135221875),(1690,1085466478122467473),(1691,132503232192657),(1692,9150666053128802877545),(1693,517963990832963606),(1694,1139547610761617589),(1695,1139544862318485692),(1696,1121528812594897041),(1697,990912328639144093),(1698,53198565936816090390823048),(1699,1121516168547033234),(1700,1630362445917470779),(1701,4612231017210795745367),(1702,1062978719843827884),(1703,1121525514999603314),(1704,1558357077607989274),(1705,9150548930945954291766),(1706,136353804386393),(1707,517964540790104090),(1708,8597218685024632193230),(1710,111611974221965),(1711,7969822190145161461783),(1712,65288783476248604570755208),(1713,927841589400092687),(1714,10469253151),(1715,66196584740177941193908339),(1716,9150666051479267508390),(1717,9298276032309361516649),(1718,36271648864101102147436584),(1719,9298240006267967209642),(1720,986407080079450226),(1721,9335151500564874297500),(1722,13355924648408021327914),(1723,129207314800775),(1724,139104395591853),(1725,6715326496793754263686),(1726,128103306305670),(1727,62480652945560966867165760774480781391),(1728,1135041810433212531),(1729,9150404784419448447030),(1730,138554572750880),(1731,265738768441663502),(1732,9335169523759611019379),(1733,1139547610493157490),(1734,986406526230118514),(1735,1139547609620979900),(1736,1414163272303001611),(1737,1139531116678127770),(1738,1139547609755197624),(1739,120410617364555),(1740,132506654736553),(1741,8486430102296889712670),(1742,1139547611097391311),(1743,136905372786737),(1744,12765664862997775466522),(1745,1035941176207327271),(1746,50031738830877),(1747,9187564043226314096808),(1748,626472924366146531821647741042),(1749,119860592730187),(1750,113812943544455),(1751,1139547609687883890),(1752,129207382008015),(1753,9335174000970690699378),(1754,12322888959833657655327),(1755,11437373169657520111647),(1756,747734221765796387574675292166),(1757,1053963273782313099),(1758,1139531116543623282),(1759,11437373171306787553299),(1760,1819518574713471015),(1761,76171477279255116385763442),(1762,118207768879242),(1763,11142914413086481104910),(1764,9335038905074752634913),(1765,13825720335),(1766,623987674079266907793443209364),(1767,9150638968851158327395),(1768,139104395952301),(1769,1121498024121827481),(1770,8855274924974552252467),(1771,1067448230181216398),(1772,9335110974215340597362),(1773,1711436585126035516),(1774,91284894117785883143143462),(1775,139100906021032),(1776,129207314800655),(1777,9335156012413858660466),(1778,990912327095312498),(1779,127007485730951),(1780,13892149263),(1781,517973337956999210),(1782,1058466873409659027),(1783,8523413693231168536719),(1784,1139534962821079154),(1785,1751932692720738310),(1786,1040445323175141514),(1787,8892389103251701981326),(1788,136905372786797),(1789,8338910223695174844530),(1790,132506654941360),(1791,9335174026812368273522),(1792,9150404802557564420126),(1793,1751930493697449994),(1794,1139547610090717298),(1795,132504641413265),(1796,1040455773166624950),(1797,921139219441970303187357696050),(1798,224307486441571),(1799,139102986346675),(1800,1139543212648267893),(1801,66498926925102680015872140),(1802,1058472919582482546),(1803,9187577545777181294761),(1804,1121528813869506649),(1805,623994324019964650324212531314),(1806,891425031574052344718489354278),(1807,132505983983792),(1808,767614100285683726121861111835),(1809,1139528917520367730),(1810,61479310120983581885907971940762877992),(1811,76473708761182573218447475),(1812,13355951674954057474093),(1813,8195009592078595304595239553302568),(1814,1139544860841803964),(1815,222653185146895),(1816,14316033520725496619046),(1817,950361788171845811),(1818,1139527816330846322),(1819,127008023109647),(1820,5131994377749018893908951772061841),(1821,71032915262005098922950770),(1822,8892393622246237094026),(1823,136905372631216),(1824,1414189110893436978),(1825,76171182131347190468690092),(1826,8892109854235006476430),(1827,68723436552224),(1828,9187239745015581409416),(1829,8080642278820318175346),(1830,4243016879570600337430),(1831,8043708259925788049435),(1832,91280688606980219370397710),(1833,56628540162062),(1834,8634067138824910782578),(1835,13429788193594314154028),(1836,139104396075057),(1837,463918595677175822),(1838,9335174026808475754610),(1839,8276139231400080858972935762116627),(1840,1017931725836279922),(1841,9335137998565105172637),(1842,1121523314298642585),(1843,1044953875034456200),(1844,1010267275345448851108805279782),(1845,7261399777570449922909246547361830),(1846,8117414156033902870561),(1847,708172432675393188987698151455),(1848,234214120738668559),(1849,1116992773749678110),(1850,8523382169133892927602),(1851,65288746582760457151651976),(1852,113813010628679),(1853,136905372278929),(1854,1117024661197946937),(1855,1121528813870096557),(1856,75264192528635952915267608),(1857,9187577548526832779416),(1859,11806479223651947700256),(1860,1121530462130839705),(1861,76473745587107379573063794),(1862,109961700122773),(1863,2176950011520534855686),(1864,32039965665507386935296006),(1865,14462706763836066160646),(1866,1966129),(1867,2213875031462415384582),(1868,64986551913254707258335368),(1869,1116992772810154000),(1870,1139547605325471858),(1871,1918659564041710747663),(1872,9335137998015349203089),(1873,9335174016363585175666),(1874,11142108172536653242382),(1875,1098998718152204402),(1876,1121528813870317752),(1877,7932820613957418115208),(1878,12027736552154121953286),(1879,8596943934656338837640),(1880,463914196288331787),(1882,76472675437228434505547921),(1883,7637672708777528352904),(1884,6235720156976579199116),(1885,6309507128873035325576),(1886,2147737617),(1888,58827899101210),(1889,76472675473257231524511897),(1891,1139547609688113266),(1892,1080977170870697999),(1893,1058472916428152946),(1894,65288783476248604570755222),(1896,132506654679185),(1897,1053955568677117978),(1898,1121515066619011189),(1899,9298240005716868702286),(1900,1117005969499996217),(1901,1121530463137374361),(1902,626446022704158281875865084041),(1903,139100905865373),(1904,75263491412736369298186390),(1905,1139540462795194525),(1906,111829881506892948957519927),(1907,8671014676762847412338),(1908,1824007880823758854),(1909,12618036865563303231567),(1910,34759827421229969580310534),(1912,12765628834200420605963),(1914,13208386729564038815799),(1915,1080992565912535083),(1916,708177872841491411418101317646),(1917,76473745668169972097417368),(1918,968391028141899890),(1919,8855473096552094556231),(1920,1139547609419407541),(1921,563008781253271600),(1922,8486322015906839584791),(1924,9298140900131283918875),(1925,109412029908202684592807978),(1927,1135035761441079339),(1928,13872514559911175979064),(1929,138554573168781),(1930,32989040082969),(1931,128646887464986),(1932,53198565918797843389309064),(1933,166033839439910),(1934,129206508986507),(1935,986399382491603083),(1936,55616380669045303061651592),(1937,1116992773346951200),(1938,1139531116342124698),(1939,126456051400746),(1940,92487031332919954129707026),(1942,1085497266461556937),(1943,9187564044872695849074),(1944,70730646787462470421659686),(1945,124259378307186),(1946,927827290380279867),(1947,896339319089276680710371368990),(1948,108203325485551235583762470),(1951,886435798775119776134854410298),(1952,1558295504352813130),(1953,11437526324480443850790),(1954,990463861641951598581708652594),(1956,517946396499173398),(1958,75264524642109967430238414),(1959,1121528813870399670),(1960,517972784979566618),(1961,9335137998015014060238),(1962,131957099831405),(1963,12765561280206010277919),(1964,136351656050720),(1965,34456378341592113233592343),(1968,1121528814138458288),(1969,199018786078797),(1970,7748434218219788238904),(1971,10604478497),(1973,10551893411576601034759),(1974,8892371093803612315830),(1976,8634112156672665083962),(1977,11142315362309506523184),(1978,432),(1979,15053083657681976754216),(1980,968383881316319346),(1981,14905446625006609326090),(1983,85214298890254),(1985,104576326557677776622018591),(1988,68723436617760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc846798d591275 0x3ac08b88591e92 0xbe627980271a66 0x269448b8bbd0f69) (w 0x9c17c810d01ae 0x1e64279891d1ece 0xc6e4d283c285f3 0x136c66783c50af9)) (q (w 0x3b7c1d043bf89b2 0x4d4364818905f6 0x1f9c3e683bf0276 0x2b4450803b0a8a) (w 0x3940338f1d1d6e 0xbe4634831b0016 0x227c48e8f67004e 0x21a409b879909e6))) (q (q (w 0x71c020813d039a 0xe8474681aa8277 0x19c75b80ad007a 0x1e640e6800b01ca) (w 0xc6a17cc91d1ece 0x2b218dc10d197e 0x62455283a1031e 0x145442c43a180ce)) (q (w 0x12da1dfc1cd022e 0x10a605880a9031e 0xefc26d83ef0806 0x2c17c80670742) (w 0x4ec76386bd0636 0x3d9c0e38027026e 0x13cc44f8869123a 0x4f402081cd0f32)))) (q (q (q (w 0x4ee0338428826f 0xf0a09eca3d10b1 0x35c4d2810d07c2 0x1047b38041123a) (w 0x2ffc2b3813c85f3 0xc6e3ec88a6827b 0x14744498161027a 0x2dc4454886906fe)) (q (w 0x71c356801d16fa 0x210c0208f67026e 0xd1c452413d8082 0x13640718496877f) (w 0x2641bb80eb0356 0x13621f0c1cd147a 0x3b7c24b813b026a 0x53455281a701c6))) (q (q (w 0x32b41df885907c2 0x19c43481c7039a 0x3d9c01382f90016 0x10409b813d123a) (w 0x58c00b81068277 0xf84491830d02c2 0x12f442c82bb0656 0x19c0228869025a)) (q (w 0x3d9c01382f90016 0x3dd4382813d123a 0x41e02081c71126 0x6241798edf0741) (w 0x136424b80e3028a 0x71c0e681171856 0xbe4005891d1ece 0x4b609e80270082))))) (q (q (q (q (w 0x4b409d8107114d 0xf0c2698254820f 0x7cc17d82f3028a 0x2b401d803d04de) (w 0x68c0c4818f0152 0x2c03381c7039a 0x24747b3802705f2 0x4b6083813d0082)) (q (w 0x17402d8cdf0ca1 0x2c4054828d00e2 0x19c09b81cd026a 0x247401382f90016) (w 0x1047b3812d020e 0x2c41168148820f 0x23ec26d41358076 0x38c09b81070277))) (q (q (w 0x23640208f67025a 0x2ad2020c0410f32 0x2f8c005803d00ba 0x122434d8a4d0de2) (w 0x1e6401381cd02f2 0x41e020891d1ece 0x247c0b880d718f5 0x1e6402080270016)) (q (w 0x145409a412d9ece 0xf7c44f4135913e 0x23641e189531cce 0x734058828d0462) (w 0x38c03883a310b2 0xe440f9803b1a06 0x39400e8e6d072a 0x41c004802700ca)))) (q (q (q (w 0x3d9c096806702ea 0x4de48e87990082 0x38607083910341 0x93402d8eb903e5) (w 0x5d448e806701c2 0x1043cc8f67025a 0xcec02b405b839a 0x69c0d0801d01c6)) (q (w 0x17475c81f3072a 0x19c070805b026e 0x734083812d02ea 0x24747b387990082) (w 0x16e16b837480af 0x5d4126805d8746 0x1ac1ca8c3d0016 0x10401381cd03e2))) (q (q (w 0x15c48e8f670f32 0x104070805c820f 0xe8c020405d839a 0x137c50e8508825b) (w 0x15c27988a7025a 0x1041cc88a90f32 0x45c615412d9ece 0x19040718d02826f)) (q (w 0x3d9c1cc87990dda 0x392428e831a827b 0x1e6401d81cd1a06 0xf7c09a4163923a) (w 0x58c07183c310b2 0xe6409688a9026e 0x41c0f9805d06ee 0x38448e80570012)))))) (q (q (q (q (q (w 0x1043cc8f6702ea 0x2df466a4135839a 0x15c322861701d2 0xd2c70b40e99146) (w 0x26f43e380e9114e 0x67c1e18135007e 0x4dc09e816301c6 0xddc1cc88a9025a)) (q (w 0x2402b891d00ba 0x3d9c0ba80e103e6 0x41c0e680410f32 0x3840f9803b1d76) (w 0x1e6402081cd02ea 0xfe083891d1ece 0x7cc01d892d1d31 0xfc005817101c2))) (q (q (w 0x1e640208027039a 0xfe083891d1ece 0xf0c0f982c901b5 0x43406b8bbd0076) (w 0x2c46c8eab02e2 0x2474083803f00ce 0x9c0e687991ece 0x9e02083a50082)) (q (w 0xc407384b309b5 0xddc62081ab0042 0x9c1dd83b7051a 0x1ac08e808d03c2) (w 0x1a8201fc1f313c2 0xa4c4418e531a22 0x2b141bf837b06ae 0x10615c82b10406)))) (q (q (q (w 0xfc0198bb91589 0xc2c00e80411322 0x72c0b780271656 0x7fc04681e1023a) (w 0x10ac2de403f833a 0x10603b85d504a6 0x3aba02bc3211749 0x347402b859b046e)) (q (w 0x388c1e1405d804e 0x18ec1e282d31946 0x7fc2b98a4b0ac2 0x206206dc7e70f9a) (w 0xeac7b98a091276 0x17402080db1d2e 0x15540a6800d004e 0x1c6419383290642))) (q (q (w 0xfc7ba86f3137a 0x5bc1d283a71386 0x2340f0811d0396 0x24ec45f40418016) (w 0x15cc74b837f1042 0xeac7b9854a80bb 0x38c474b8ca30db2 0x1742af8561078a)) (q (w 0x1f9c37987cd0082 0xca419583271eea 0x340ff803f0642 0x72c0b7814d1386) (w 0x2c04681e1023a 0x228201fc3a710b2 0x1dac0a684c71b56 0x72c0b789c30f76))))) (q (q (q (q (w 0x1374232808d03c2 0x5bc449811d07d6 0x2340f0811d0396 0x328c5c64041913e) (w 0xfc020889f07d6 0x2340f081cb02de 0xe94434800b023a 0x1065e785f2807f)) (q (w 0x71439f828d1d2a 0x12047ba86f30856 0xe9c67d89170aa2 0x244038817b000e) (w 0x2dc202ec1191972 0x7d40d28dcd09d2 0xa643f0828906ee 0x9c4518f750de6))) (q (q (w 0x1c40b581e102f6 0x31c24081191972 0x17dc74c846c811b 0x7cc5b8837705e6) (w 0xa8c27481a30342 0x29465980a3054a 0x1204063808d0082 0x7841d38027091a)) (q (w 0x17408c8cb902d6 0x682020c3a5007e 0x350469a408d85da 0x37406f8ca91546) (w 0x20b42f940c781ae 0x6940d182d50146 0x3545b184af0962 0xe941d381e1018e)))) (q (q (q (w 0x46426c816b1972 0x228c50e89a88147 0x17402084d90146 0x4641d283a7004e) (w 0x117c021403f807e 0x198411989508083 0x21a2021c0a91afa 0x44466e80eb1e92)) (q (w 0x27fc01f8765074e 0x12b40c6405d874a 0x722051c1e119b2 0x28c254805d0912) (w 0x1d9408880090046 0x140f08041007e 0x1d9408880670112 0x1344020405d807e))) (q (q (w 0x19c044800503c2 0x172020c7650222 0x141d381e10086 0x1d9408880670112) (w 0x257201fc03f0082 0x1c6459c8a8f008e 0x1067ba86f3137a 0xa64021c9771ee9)) (q (w 0x136c59a84dc80bb 0xc9435587e68113 0x8f4181835e8147 0x312c68886a11c62) (w 0xec41938323075a 0x2f740e040a98de6 0x1cec20f40c79196 0x40c54540d58d3e))))))) (q (q (q (q (q (q (w 0x25cc36d83d681b7 0xc841e2897e81bb 0x3ac011830f09ae 0x3860ad88ca81bf) (w 0x38e00980150f71 0x39e026804f12c9 0x2ba2074ced103e5 0x33ba083cea905ee)) (q (w 0x8745ab410d99d2 0x26242c78a168233 0x150c581411d9d8e 0x4d61bf8f14825b) (w 0x1c5418882af0bf5 0x32dc44d413783fe 0x58e1bd86de827b 0x3d4a0b5c52d105d))) (q (q (w 0x17e41a8416f8a9a 0x5c63e589470eae 0x321a0bacd3b1125 0x12bc709417b8906) (w 0x1ac6a08e7f1646 0x6365b0866e8313 0x224a0c7c6a50dc5 0xd24766419f91aa)) (q (w 0x1d5c0b8813c8357 0x193c46f8b2a827b 0x40c3ac41c78ae6 0x8c63968dc08393) (w 0x1dda11bc69d1d25 0x1eec3578859033e 0xdfc311424d910a 0x18c41cd8d3e84a7)))) (q (q (q (w 0x9be4d6883484ab 0x42c164c1731795 0x148a16ac48f059e 0x338c67342d7851e) (w 0xbde1bf8ec085e7 0x7ca17cc5d51cc5 0xe6c1ce88d11852 0x7ca17dc2f906ee)) (q (w 0x22a218dc6c5144a 0xe6e42c83259d0e 0x22a21cec19f1739 0x151c6a587e91c22) (w 0x147445086a70efa 0x3d5c52184150202 0x229c2378471150e 0xe74013888510d2))) (q (q (w 0x1abc52389810aaa 0xe8644987bb1586 0x5bc1dfc7871141 0x5be0138885087a) (w 0x8ec6fd875b19bd 0xdfc4928967055e 0x22a43c388a10a9a 0x584523870b02de)) (q (w 0xe74013888510d2 0x5be44983a1087a 0x51401880cd0255 0x3a446d040cd8296) (w 0x260c4428d5701f6 0x1dac038807900fe 0x5843dd8a8b16ba 0x21e42d08869073b))))) (q (q (q (q (w 0xcdc56243a182de 0xdec71781eb19de 0xd9476082bf056a 0x21f47ba8b5d0d62) (w 0x6b44328e4f1102 0x2c846d043d782de 0x26040388983110a 0xf860b08a4716ba)) (q (w 0xe861d083d710d2 0xf5e4408a9110a5 0x207a1f5ce3716b9 0x25ac45b43ef965e) (w 0x10a646c88208807 0x110623f8abf1c45 0x117e362899103e5 0x3a2236c16f10f1))) (q (q (w 0x38bc37c40e99322 0x125e16f82c30903 0x7a258ca4f1ed9 0x3b02259cb711982) (w 0x584450882f06fa 0x2c6c1ed8b71096f 0x134e19b89d889a3 0xe844348c1f096d)) (q (w 0x74412287f4896f 0xa341e18e3506ee 0x1b140f98ed11b32 0x2c6c1ed84b70c76) (w 0x6b4434816109a2 0x7461d0846d183e 0x744236c1ad0751 0x21944b5888283a3)))) (q (q (q (w 0x7ca25bc1d102de 0x2421282c71c2a 0x162c46b42c78a9a 0xb3c56b83c307b6) (w 0x33d435682c70016 0xb1e2a68ab315ce 0x348c35984971d81 0x1c4228840d02c2)) (q (w 0x100c2aa83010dc2 0x74425b82c710d2 0x27920e8c46d0742 0x15c422981f500e2) (w 0x7460e888928743 0x1f742b987cb0c91 0x17042d7866f0ad2 0x14743ec44038c2e))) (q (q (w 0xb5e16b8e46892f 0x313426f81f5038d 0xc6a0e3c6ad0e1a 0x37a448d431b8baa) (w 0x1dac37983af098e 0x22843dd8f751d82 0x21a4015819f0636 0x5bc43c8d651da2)) (q (w 0x224c23781ad123a 0x12de0e88027110a 0x2d4c3b185210551 0x15cc46987c90f8e) (w 0x9642eb82a30bde 0x514190833f03e6 0x178c26f84e309c2 0x51608585a10c2e)))))) (q (q (q (q (q (w 0x17cc38b84030895 0x68c067831f0be2 0x50405280a11846 0x3542052c0d70216) (w 0xf143e3844b0ec6 0x29419087cf0c9a 0x2c06b81450eaa 0x11bc6f381cd1e3a)) (q (w 0x1e645da8027110a 0x3c5c45388a90c2e 0x21a40b088a906fe 0x6b448e8893096e) (w 0x7440b788791aca 0x3b44015845e814b 0x22a417b88a0828b 0x5840a282c70553))) (q (q (w 0x24746b2889310d2 0x74443c80a5035a 0x67c04c40a582de 0x29442c810310d2) (w 0xb1e0e88027110a 0x29f456b82cd04e9 0x279c76580d71a1a 0x379c2a68f1d0016)) (q (w 0x5140e687990552 0x21a40b080a51ece 0x24740b78879058e 0x2960e88893035a) (w 0x21e20b7c41d0d65 0x224c0b081d1973a 0x1a82163c86904eb 0x6d402e42cd9c06)))) (q (q (q (w 0x1b7a19fcb9d0a82 0xccc1bd8403848a 0x241c34b8299073a 0x15547ba87230de6) (w 0x229c4518301087a 0x224c43482c7014a 0x9341f58868873b 0x936449839d058e)) (q (w 0x226c44c89a110ad 0x107605288a2873b 0xabc6e58e510f51 0xc841d683b111c6) (w 0x3dd447e86f3035a 0x1a9c706860288bf 0x2ca4143810106ae 0x117c6e582990f52))) (q (q (w 0x1c8c4428555035a 0x9c7ba88fd0de6 0x21640818098896f 0x11c45218415096e) (w 0x23f4561876b13be 0x11bc7ba87bb148e 0x21e44348893033e 0x10741268027110a)) (q (w 0x5427080dc8133 0x1d9c69d81bb07ea 0x10cc7ba88fd0f52 0x11bc3dd876b098e) (w 0x14455740dd9aae 0x40407d891b050e 0x10cc14c80dd0366 0x355c379876b098e))))) (q (q (q (q (w 0x11bc2aa8f750f76 0x21a421e8027110a 0x224c0cf88a3114e 0x26604c824d014a) (w 0x221407d84d3114d 0x1fc03c80eb171a 0x2d7454582e306f6 0x93643489a90fc2)) (q (w 0x4641bd83790001 0x241c1b282991672 0x1bcc35889f70d2e 0x155445a8f750e46) (w 0x3ec4ec43658602 0xdec0388983110a 0x1e45458333066e 0x1f8414c8d8700fe))) (q (q (w 0x93443483651352 0xb1c04c80a51146 0x26a414c8402849b 0x1bcc34b837b06f2) (w 0x224a1b2cf750e46 0x2684437424d849a 0x221406d8858883b 0x21a412682c707d6)) (q (w 0x36e052824d073a 0x8ec71d89cb19bd 0x1bcc144828703ea 0x228c14c80851eea) (w 0x21e2126c02710f2 0x5840138885077e 0x2640528869049a 0x2482126c89301b6)))) (q (q (q (w 0xabc11e8dfb0166 0xccc19b88e312ce 0x167a1cec027075a 0x15345758bb71d1a) (w 0x17643f243bf99ea 0x82478d81f30476 0xefc4548dd903ea 0x1c8c379839d0ee6)) (q (w 0x228c0cf82991eea 0x15343cc8869114e 0x6b47b381cd014a 0x82618080db0132) (w 0x171427184e108c1 0x42c0829511d6 0x25c1d6837b06f2 0x1eac1228d231d82))) (q (q (w 0x228c0cf88a1137a 0x2942aa8869114e 0x75404c8027110a 0x934180843d01b6) (w 0xdec4eb40978412 0x4c594807903ee 0x14cc39187051b6e 0x67c4b88ccd1eea)) (q (w 0x216408188691146 0x36c04b8027110a 0x9fc4b34097814a 0x2a240a681b90133) (w 0x1a0c25583770a2e 0x28ec50b83c31426 0x2967ba88fd0baa 0x220c6f982f31c8d)))))))) (q (q (q (q (q (q (q (w 0x19ba06dc08500fe 0x185c67187d915ca 0xa4c14788a906fe 0x1bcc39180db151e) (w 0x8264de87d71eea 0x2661bf80991c8d 0x8245ce81b91106 0x23f443488a7014a)) (q (w 0x178c2d080971eea 0x93635286e8814b 0x228a104c2091739 0x268442c4295867e) (w 0xe7614a887885e7 0xccc67340a5814a 0x361c10181011be6 0xdfc0428541173a))) (q (q (w 0x242c454888507d7 0x21a405280970cea 0x29643c8295114e 0x16421085d51c79) (w 0x13465f18db0896f 0xdfc0d684970309 0x12dc45484d110d2 0x16421088a718e2)) (q (w 0x1720c2c0a5012e 0x361a24bc86f11c2 0x125c45182991bc2 0x25c05281850842) (w 0x125e50b8db0830b 0x2e020b8c10302e1 0x29604b80a5030a 0x1f7a0c2c1f51e35)))) (q (q (q (w 0x153453f84831d96 0x22a41bf8c7489a3 0x2c92269c51d0056 0x11943b3835109c2) (w 0x5340ae81590a2e 0x1eec56186af0f52 0x192c15a896289af 0xd8437e8509076a)) (q (w 0x10ec26b81af08be 0xdfc30b87d90cde 0x1ac4269831b1152 0x3dd438c87c70fae) (w 0x15542f18bb5137a 0x21a43cc8885012e 0x9c48e8f67114e 0xc6e05281ad10f2))) (q (q (w 0x14b41f98bd91151 0xd867b3851d17c6 0x23aa26bc45709ad 0x81430185810982) (w 0x1dec37183570a8e 0x40422f86a5076a 0x90c26b81af01f6 0x372c14c82870512)) (q (w 0x1c644df86f306c2 0x228c4de87e71eea 0x16842aa83010636 0x229c4348885012e) (w 0x2940d68879004e 0x25c40818f488637 0x221418d845f90b2 0xc6e052802710d2))))) (q (q (q (q (w 0x8c26bc031028d 0x2f8c4778423179a 0x25c18d842118e2 0x3d9c3cc8027039a) (w 0xc6e0d680a5123a 0x2e3c454850b1721 0x3d9c28e852b0a5a 0x7cc69b8c4089bb)) (q (w 0x940188bb51cee 0xf8c4d740258a9a 0x33d401284d10786 0x8341df40258062) (w 0x302400580250752 0x73404b84dd1742 0x24747b388690f32 0x9618d80a5035a))) (q (q (w 0x21e4052ca351739 0x372c4f2431b90d2 0x3dd437988691142 0x154c0d68bb703ea) (w 0x25c18d8be3004a 0x14b402a88a88637 0xc6c43488a71ece 0x15604b81ad0a3a)) (q (w 0xa4c147804513b1 0xc7c544820d0016 0xddc07580fb0202 0x2a0c16d88f31c1e) (w 0x12ac4428d730d02 0xc6e04b847d090a 0xc6c5f08b830785 0x942a98097152e)))) (q (q (q (w 0x20bc0a98ec08637 0x21a418d88271142 0x7ca18dc055004a 0x2e0c5f043bf8c76) (w 0x154c36283bf0782 0x5c0c78204877f 0x5740ac891b042e 0x2e74042854113ca)) (q (w 0x1bcc18085550412 0x5c264418f9eea 0x36c6f986bf002f 0x14444b38ce7057e) (w 0x9141bf8e4719c6 0x1c640c7887d1106 0xefc2f188a7137a 0xc6c43485531566))) (q (q (w 0x36e04b802500aa 0x154c5c18789152d 0x26f438c826a831f 0xdfc1b7420581b6) (w 0x21c443088bf0576 0x944de87191582 0xe6c434420981b6 0x63c04b42098412)) (q (w 0x7ca0c7c02500aa 0x1a041bb8a891956 0x2f841e084ab0c76 0x63c10486c5152e) (w 0x36c4de8719040a 0xe7402a8025012e 0x7d469088d281b7 0x21432889e50762)))))) (q (q (q (q (q (w 0x1f1c2a98ab3077e 0x63e7ba86f3137a 0x21a4102c45f1109 0xa643284209804e) (w 0x63c451808504d7 0x3d9c45088790412 0x15406d8869114e 0x1560128097035a)) (q (w 0x5342e08a751d81 0x12142068d130b56 0xf6c50b83c319fa 0x21c44fb80db8742) (w 0x2c7ba86f3116a 0x63e02c855315ce 0xa3c15a83b30679 0x391c603821d06de))) (q (q (w 0x28b40c788bf06fe 0x22144de8a470e32 0x2b9c00580b3175e 0x25c02c85530602) (w 0x63e01288b510e2 0xc6e626858d0bbd 0x2dfc1bd824106bd 0x1dd40ae8013064e)) (q (w 0x22140e487770a7e 0x1abc4a386b10636 0x1eec3f38f750576 0x21c445a818f10c2) (w 0x2a0c7c0250aa6 0x9065738059175e 0x2c379824501b5 0x2db206dc05915ce)))) (q (q (q (w 0x1e340a98525077a 0x1b4c53287710f1e 0x19bc19b843b03d6 0x301c67187d90706) (w 0x36c454837f0c2e 0x2214450800b0166 0x155457388690482 0x25c02c855309fe)) (q (w 0x1f1c7ba87230bc6 0x291c51689bd0fae 0x36e0128055031e 0x71e42c832b038d) (w 0x63c06d8869040a 0x36e02a80250aa6 0x21a41bd84031141 0x26a414c87e105c6))) (q (q (w 0x1bcc2aa83011146 0x63e01280db1eea 0x21644b882bb0ee9 0x1f9c4a3818f10d2) (w 0x154c06d88f5110a 0x37ca06dc055004a 0x162c2b6418f8202 0x3c9424283c31a1a)) (q (w 0x12143f7420582e6 0xf6c1bb83c306de 0x1bcc26983a1034a 0x42c4de8f750fae) (w 0x228443481cd0aa6 0x2c0b9879901ae 0x3d9c02c891d1bce 0x229c02a80970412))))) (q (q (q (q (w 0x90606d8025035a 0x246c1bb81b11d81 0x35c0b98299034a 0xd8437980370016) (w 0x9044518f750412 0x21a44538f671142 0x6b406d81cd0f32 0x25c02a8059004a)) (q (w 0x395457a892e80ab 0x12245d88a17010a 0x122468a8aaa81b7 0xc14173424180b2) (w 0x26f438c815306fa 0xc6e6dd800a85cf 0x3cd4760433d9812 0x372c4a689b68737))) (q (q (w 0xe860d6882f02a6 0x15bc07581f50fd9 0x9142c583df14a6 0xe8419e8be31b96) (w 0x228443c80db1152 0x940d684891676 0x36e4348055012e 0x7cc40a8bb50ff9)) (q (w 0x264436287b31d7a 0xfac454433d8a5a 0x2e740a9882f067a 0x25c06d888510f2) (w 0xe7443488a700aa 0x150c5d4893881b7 0x138c4548cbb0ce2 0x7cc3458d7909c2)))) (q (q (q (w 0xabc00082db05c2 0xec4149828f06de 0x19444f2828d075e 0xc042aa8bb51b96) (w 0x1bcc4de87d7110a 0x9aa000c0271eea 0x28b400088a31b96 0x247445081cf148e)) (q (w 0x6b406d879910d2 0x25c02a802509fe 0x3fc0b34001914e 0x6000846c81b7) (w 0x2ca2135c5430c19 0x54c65743a18e32 0x1ac419e882f048a 0x914291433d9eea))) (q (q (w 0xdfc723828f0767 0xc047ba833d1152 0x228404b8241110a 0x229c0008869004a) (w 0xd94451424180aa 0x9044508869067b 0x90618080250aaa 0x3d9c01b82d50015)) (q (w 0x1540d682410f32 0x11b404b800100b2 0x2aac07586348003 0x216424484df0656) (w 0xd7418840558d5a 0x2a3c6f98ce6812f 0x3b4c44942418372 0xd965ce839a85ab))))))) (q (q (q (q (q (q (w 0xe6e3dd86af1cdd 0x1acc2d380810491 0xb545d48b5d1aea 0x224c0cf8dab10f2) (w 0x178c332839b1332 0x291c51685511ea6 0x27421cdc8690002 0x154471343bd86fa)) (q (w 0x28c41b243bf8002 0x21a405281ad10fa 0x80412040a5877e 0x227c6e582e913ca) (w 0x14b454b84651142 0x26f438c81ad014a 0x3dd437987bb0d5e 0x41cd83bf10d2))) (q (q (w 0xba650d8c5a814b 0x25942d386b30491 0x10ec5458b5d0022 0x28b459085a715e6) (w 0x2d74523876b00e2 0x266444988a10f76 0x29433280010bc6 0x27ba124c869077e)) (q (w 0x20ba174c2e9081a 0xd960a681531536 0xdec21a87a50ba5 0x3b046a48e2f12ca) (w 0xba444280fb048a 0x28b445085e30cca 0x1abc0dc88cb148e 0x26fc51683650f76)))) (q (q (q (w 0x266445087e7148e 0x2941df88690492 0x10cc67c40a58002 0x446ab8f8301f6) (w 0x18f4178831e8493 0xddc3d183210b82 0x1f844d48c7903ea 0x1eac04483c5132a)) (q (w 0x1c43f387cd137a 0x3ac124888505e6 0x227c4518b5d1516 0x10f4449819f114e) (w 0x43dd876b04ea 0x9d643485a1014a 0x10343b381b51cb5 0x14b4792851908ca))) (q (q (w 0xf340a68153105e 0xe6e052839c85d3 0xef4417852d1b61 0xe6c21085bf0476) (w 0x9d4000855110d2 0x1a64235897284eb 0x290c1e48ba90d66 0x21e416a8dab193a)) (q (w 0x228444987bb0ed6 0x3ce41e2801b1902 0x227c4518ad916ba 0x67c4508869114e) (w 0x1f9c3e689991126 0x29413a8a47145a 0x100c455401b8002 0x22b44d0885a8737))))) (q (q (q (q (w 0xde403c841a877f 0x21e21e4c1f912ca 0xf243f043df8886 0x26f43d58c79048a) (w 0x3ce40dc83df087a 0x227c451836515b2 0x26644508869114e 0x26fc516801b09fe)) (q (w 0x1f9c52386af0f9a 0x405282750f76 0x19bc19b8bac8037 0x301c7238ce30ce2) (w 0x229c454861706fe 0x26f438c87d710d2 0x2962f185a10036 0x9d64b588e91131))) (q (q (w 0x29600d80a51b09 0x8745d4849d11c9 0x1f64671857b0706 0x1f5c3e68a2d0406) (w 0x391c3f487190f8e 0x26f43f38a4706fe 0x229c44f88a90c2e 0x2944cc88a110d2)) (q (w 0x259200dc0010036 0x382c1ab85a91cae 0xdec35487a70f86 0x2963f389bf06f2) (w 0x294110821706a5 0x2962a28203158a 0x2594008804b0d49 0xd641ab88cb0372)))) (q (q (q (w 0x7ac3e18e0b057e 0x1abc1bc837b0d52 0x85e3f389bf0f76 0x2402133c2670779) (w 0xeac698838384ca 0x99a1dec333066e 0x192a133c7bb0d5e 0x127433943c9926a)) (q (w 0x5840a983590fb2 0x1f841de89a886b3 0xf7e4de87ab0b42 0x22021f1ce070785) (w 0xdec02043eb88a6 0x2a442a7440386f2 0x20ba22fc8590bd2 0xf8c3fe446b9e4a))) (q (q (w 0x264436281f31d7a 0x40c36543e3905e 0xf8a255c97110b2 0x6c235848302d6) (w 0x21a44548153029a 0x91420143e3833e 0x108445087e10532 0x228c44f82e910f2)) (q (w 0x54c0b5851902b2 0x12244428001029a 0x5340a9846b0036 0x22a41f1819f10d2) (w 0x100e4c283c287c7 0x137635487c30c49 0x2c6a274cbc114ad 0xcee2a78b950676)))))) (q (q (q (q (q (w 0x2bdc2208a2b0015 0x110619d8c93190a 0x24cc229840114ad 0x145603884f18baa) (w 0x1437f8d370be5 0x1ff458d8451085e 0x1c428a854f1be2 0x1eec35781b90ca6)) (q (w 0x6c23681d10882 0xef443d44418002 0x3b245ce8697120e 0x26f43d58719035a) (w 0x228c1ef889e8a2b 0xdec19b8f5a87bf 0x1f844d48d2306f2 0xf7c45183011142))) (q (q (w 0xdec19b8e9e87bf 0xcde3f089a906f2 0x6c00083df1195 0xf8c43488a70882) (w 0xf7c17988a287bf 0xbce45383e30882 0x22a21efcb3108f1 0x4b449942f385e6)) (q (w 0x32d41e144419ea6 0x11e6305800b0c5e 0x13a2103c2070015 0x1be479444e98baa) (w 0x14967178d231d82 0xf740054531916a 0x114c23c84830786 0x1eec35781b900e2)))) (q (q (q (w 0x16425b854f1866 0x145445344b783a2 0x1eec35781b90b42 0x2864030842d0a2b) (w 0x3ac6c6848914a6 0x286403082071196 0x12246c68a530192 0x6e403888cb01d6)) (q (w 0x29da030c7bb0d5e 0x1ec6bf86a709c2 0x229c43c88a3113e 0x26f43e385150a9e) (w 0x1abc0dc80111586 0x18444280fb0f76 0x14c2103c8cb096e 0x149445945158602))) (q (q (w 0x81c6f08515066e 0x6e4030888501f6 0x12dc3dd88cb0d5e 0x24a418f40618602) (w 0x348c00582af005a 0x114c2a788b71866 0x21444180591406 0x1abc07581b900e2)) (q (w 0x21a403087bb1196 0xbcc1f1801b0002 0x21bc26f869280c3 0x40c442845f14f6) (w 0x21c44358851157a 0x81e075801b0002 0x4a419bc48916c5 0x3cc41a8885103e))))) (q (q (q (q (w 0x3ac43082e70206 0x22143bb88588253 0x16bc2978b6288bf 0x285c50c8377043e) (w 0x294c06488ed0a9e 0x21642f48d8d14f6 0x81c094845f0912 0x1c6400d82f3035a)) (q (w 0x6e403880eb137a 0x18446587bb0d5e 0x29ea064c3e30002 0x3cc442882111b2) (w 0x3ac06488630206 0xf8c00d80611196 0x1224274406185e6 0x4a61c58a888193))) (q (q (w 0x67c0dc809910d1 0x26603087bb0d5e 0x1acc263851f07bd 0x1dac03d84130a72) (w 0x1eec35781b90022 0x12040dc42079196 0x33bc64f421f8586 0x338c03c8e2f0d32)) (q (w 0x2342179c9bd0e32 0x13c06a43df99de 0x84206ac4470862 0x20d4005852b084e) (w 0x205419c82028423 0x1a6c08b81210422 0x12247258d8d149a 0x11ec44f4117829a)))) (q (q (q (w 0x144412d81ea8423 0xc35286f70586 0x391c10e82110202 0x21e41bf82030666) (w 0x63c1dc42118602 0x1464038851d02ce 0x13fc10884211406 0x5640ae814d06fe)) (q (w 0x1abc4de87d70e32 0x54179418f8f76 0x902108c4c90ece 0x119410881b50202) (w 0x63c2a78a7f15f2 0x1c644428159029a 0x1bcc3dd86af137a 0x80c45383331eea))) (q (q (w 0xdfc3328153022e 0x21a404c801b0002 0x2e42cb411780c2 0x238c4b3821d0666) (w 0x229c72382031196 0x21a408b837f0602 0x230208bc0610036 0x37146c6418f9316)) (q (w 0x153c412814d1766 0x21642f482e7060a 0x2212108c37f0406 0x80c66e82110956) (w 0x26408b886906fe 0x6e000801b00c2 0x125a030cbc903e5 0x26621085d51e5a))))))))) (q (q (q (q (q (q (q (q (w 0x1dfa08bc3d91ef1 0x222108cefd11b2 0x40417f4089822e 0x1fac1e6847107fe) (w 0x1eec3b58ac30d5e 0x247478e81c4822f 0x38c08081ba843b 0xafc293876d0d32)) (q (w 0x231c7788d4b08d2 0x21e410e88a11332 0x36842068433022e 0x355c357876b137e) (w 0x15440e787bb0fce 0x229c4348001113e 0x9c442846f035a 0x45e449819f0036))) (q (q (w 0x228403884131cb5 0x1f9c3e68441015e 0xa9401d8879079a 0xac362899103e6) (w 0x3d9c0138885039a 0x87648e87991126 0xb0e0de89f11bb5 0x1ec55084e30e91)) (q (w 0x131c72d81b30102 0x2f52173c027110a 0x1404775876709c6 0x11c4290851f05ce) (w 0x1eec3b586af1586 0xbfe0138885079a 0x8ec17f82c305a9 0x874454837f12ce)))) (q (q (q (w 0x26f43eb81ad1126 0x87643c87bb0ed6 0x119c207878f1725 0x26f43e381c1037a) (w 0x1efc3bd87bb0ed6 0x140477542d58e62 0xb5421b82e70f1e 0x1eec3b58ac30ef6)) (q (w 0xb9a16ac027110a 0xb9e29c8413086e 0xb541bf82ff0b99 0x15d456c82e70a96) (w 0x21e41e6821d1146 0x1c644498027110a 0x1eec3b589bd0fae 0x2d1210ec7e70f9a))) (q (q (w 0x26440f98e071792 0xb56013802b0d8a 0x19bc2bd86fd16a5 0x183c30986150a86) (w 0x1f9c3e687c708ca 0x14842d08f750d62 0x259c11d82c30a3e 0x26f43eb87bb0ed6)) (q (w 0x2b541f9873885cf 0xb9c263840d00a2 0x168416185210a3e 0x1dac4de87d7004e) (w 0x259c11d843d0f76 0xdfc49282af0552 0x3d9c2f182d51152 0x3dd4358891d1126))))) (q (q (q (q (w 0x6b444f88a7043a 0x1cac2718b9285ab 0x10dc293876f0e52 0x6f626381bd093a) (w 0x190c56c42e78aea 0xb9c206844b078a 0x73c01388851e3a 0x1eec3b589bd0f8e)) (q (w 0x149a173c7e70f9a 0x1f1c0de42ff926e 0x6f63dd876b137a 0x6ec3a480131329) (w 0xc1626084e3097e 0xc1446e86150c15 0x138417f430588ca 0xf2c17f433989c6))) (q (q (w 0xce446e81b7094a 0x104420c83050382 0xb9c2a788a1037a 0x1f1c48e81cf110a) (w 0x1eec56186af137a 0x15d401387e70f9a 0x6c000889f114e 0x199c27341bd835a)) (q (w 0x11820e0c8dd0d26 0x2282173c1c109c6 0xb9a161c96f0586 0x8ec16185210a3e) (w 0x228c0de837f12ce 0x1dac10e843d05aa 0x1eec3d587c70fae 0x7540138885137a)))) (q (q (q (w 0x444f8893022e 0x6c0cf88a710d2 0x24e425081c0822f 0x1eac22c845717b2) (w 0x2a0dec9bd0f8e 0x35c11a83c30072 0x137c0a18149028e 0xd4401d80590046)) (q (w 0xba423281f310f2 0x5ac6e48ec31d6a 0x2b0c0138885039a 0x24747b387990f76) (w 0xe60d7814d035a 0x138c27084310e8d 0x22140de8aa11cb6 0x15ec1ac4143804e))) (q (q (w 0x36c44cc87e90bfe 0x1f5c3e3861709a6 0x1f9c4df87cd137a 0xe4454814310f2) (w 0x13fc44f81af0362 0x7060d681d5039e 0x876522854f0c15 0x120c0058dad0785)) (q (w 0x8d602c891d091e 0x1f5c33886150439 0x145c28e837f137a 0x21e40a681c1046a) (w 0x6c401c88a90286 0x13fc44f88a7035e 0x7060d681d5039e 0x15442f28b5f1141)))))) (q (q (q (q (q (w 0x10dc397421d9152 0x338427184e11492 0x108400683511142 0x145c28c800b08ca) (w 0x228c1b0821d1812 0x50c43c80590382 0x6c401c88a906fe 0x754442814d035e)) (q (w 0x26f43eb84ff039e 0x227c01387bb1586 0x360d68f67114e 0x2a01cc6af0f51) (w 0x144c0a381770062 0x10345e6851919fa 0xe407581b31cb6 0x3d9c3cc87bb039a))) (q (q (w 0x5ac434800d123a 0x227c43c8117039e 0x9c44281ad0002 0x335c0dd40398036) (w 0x5020a1c1cd0d5e 0xd0c5dd8519032e 0x40c72d8859081a 0xa940a180eb0366)) (q (w 0xe44c881f30076 0x1e643dd81cd0d8a 0x21a4006891d1ece 0x21e408b81cf02d6) (w 0x22140d68001113e 0x3bb201cc01b004e 0x3dac18b807b08ae 0x1abc01388850376)))) (q (q (q (w 0x50e22c87bb1586 0x144c0a3c4d70015 0x396c2068bcd19fa 0x2e840a180eb0366) (w 0x3d9c3cc81cd1332 0x2b640e7816b123a 0x227c1e687e70f9a 0x50e0138885035a)) (q (w 0x2a5c3bd85a10a95 0xc5c23284570f1e 0x2b643dd8ac31542 0x22141e687e70f9a) (w 0x105c2a54177804e 0x1e3c53b877b0d4e 0x396c22b8d7f09c2 0x5dc0d9810101f6))) (q (q (w 0x228c56c85430286 0x221443c83cd0072 0x1eec56189bd0f8e 0x227c01387e70f9a) (w 0x4434800d114e 0x45c00d81cf02d6 0x5041a18e388073 0x35c76e810b1d86)) (q (w 0x73401b800b02e6 0x16448e8f670f32 0x25c44ad8db68283 0x5ac01c814110b2) (w 0x251c0e788851152 0x45c0d680270fce 0x3bb201cc0010036 0x3dac18b807b09c6))))) (q (q (q (q (w 0x5061e681bb1542 0x10342d185bb1141 0x17040a081b31cb6 0x185c3ec866f0876) (w 0x1f5c01388850aa2 0x1eec56186af137a 0x1d420a0c23b113e 0xc5c03d80c10d4e)) (q (w 0x2b0c35781bb1ed6 0x118c2d2868880f7 0x1a9c39e874b083e 0x3ec72d843100a2) (w 0x50403d81b30202 0x9c44283cd037a 0x1f343dd81cf03aa 0x259c471889f0fce))) (q (q (w 0x37b4154405186fe 0x1f6401b851d0016 0x1641bf86650412 0x3401c805110f2) (w 0x427f8869114e 0xaa201bc1170036 0x3ac164407b9406 0x1c404781bb0016)) (q (w 0x3d9c3cc823500f6 0xdc02c81ad123a 0x238c157805110f2 0x3401c866506fe) (w 0x45c27f8869114e 0x400d87bb0d5e 0x364e28ea88003 0x3b440f98bf5020d)))) (q (q (q (w 0x34551401b978a 0x369a006cbc51e9a 0x2f1476881f31822 0xd2432d40378b12) (w 0xa841dd40398c5a 0x1ee00e816c80a3 0x36a028c32700a1 0x164c34340818102)) (q (w 0x46c67d40db8be6 0x45e0818858820f 0x46e2fb84ef1801 0x46c28b8bf5158d) (w 0x24bc2678c0c8283 0x50e5c283c5142e 0x15a2006c0370019 0xde49985530286))) (q (q (w 0x162449985530019 0x7cc2138c04801b 0x2fe44bc8f010016 0x163c2c88a1717ea) (w 0x5b65fa811c8287 0x2edc1e184830f29 0x33d4005820d1472 0x30cc57085b7084e)) (q (w 0x2b4a0bbc54d15be 0x300a0cbc47d09d6 0x2fd43ea41af89de 0x63a0d9c4890c52) (w 0x10340758121024a 0x12240d6851b1b1a 0x1fe44a485f28243 0x49628e8be30b26))))))) (q (q (q (q (q (q (w 0x12243148bf50f2d 0x6b46e58036831f 0xde000858910f2 0x5040a6801b111d) (w 0x9146cf89ea8037 0x22a41bf801a8377 0x416381ad006e 0x2e84005401b90d2)) (q (w 0x11ac417816b0916 0x198201bc14d02a6 0xdc342832117ea 0xde0a1829918be) (w 0x5740ac80f113b1 0x2cf4198833506f6 0x91437589eb1256 0xa6440a80371142))) (q (q (w 0x228c0d68ccb1b96 0x20bc3d788a0806f 0x2c9c48d80eb029a 0x372c14c8a8d0372) (w 0x1a5c38c86c111b6 0x228c01b88a906fe 0xb1c00081ad0036 0x391a00dc87910d2)) (q (w 0x3445480379b3e 0x21a4000801b052a 0x26641b2400d90f2 0x21a45a18b9d1142) (w 0x6e3f389bf0aa2 0x3c60d781970785 0xb1c14a88790036 0x345238a2d10f2)))) (q (q (q (w 0xad472041438002 0x2e74080824101aa 0x22a41bf8dcb198a 0x1c6427f81ad0036) (w 0x1d143578869137a 0x2fc47ba86b10de6 0x22141e687bb1586 0x50c14a889f10f2)) (q (w 0xb1c0068a47145a 0x372c0dd400d90f2 0x6b461388a906fe 0x22a200dc1771142) (w 0x21a4322816d04a6 0x38b20a1c1771142 0x27ac6c583770b1e 0x372c14c824501ea))) (q (q (w 0x3d60bb88a10c52 0x31fc49c82e1124d 0x19bc252845908ae 0x1c6c384896d1492) (w 0x2d841bf86970e32 0x50c44280f51152 0x5dc450801b1146 0x21a427f8645035a)) (q (w 0xba45ce401b90f2 0x21e443481b3110a 0x302c14680da81eb 0x5340dc86c10e32) (w 0x372c43c81070242 0x227c07a88a9035a 0x4163800d0036 0xecc06a40db90d2))))) (q (q (q (q (w 0x1d1407d8101051e 0x3dd423d8e47173a 0x36c44283cd0f76 0x372c07a88a906fe) (w 0x21a418084ff035a 0x3400d889f10f2 0x21e414a8001058e 0x22c200dc46d001b)) (q (w 0x231400540d58a22 0x136456684b50dba 0xf0a06dc47d103a 0x36c53180f58b1e) (w 0x136c23e88fa81b7 0x48646c810789b2 0x35220a1c20b03e5 0x54e43488a91eaa))) (q (q (w 0x3b9a0b5c62b15f9 0x23ba0b6c58b1962 0x31c42fb8c51158e 0x3a3c14f41778842) (w 0x119423982e5148a 0x180c2ff81fd03ee 0x14cc4a389bf0392 0x65e08182bb0fce)) (q (w 0x6ee2b8890513cd 0x1e720dec52d1ecd 0x6c475241c18c2a 0x5b62a6816c83ab) (w 0x11da104c4d10785 0x87630185ff093e 0x394a11ac0710805 0x40c0d881ff012e)))) (q (q (q (w 0xdba04bc027110a 0x87a129c2b50702 0x232c35780b905be 0x87e3dd8d231d82) (w 0xf5214ac16b1c7d 0x40c07f80f90e66 0xa964d582b6853f 0xaa615e82b313b5)) (q (w 0x251c264831100fe 0xf4c4ed42b58fce 0x15e415e82b3054a 0x7fc79f83111e62) (w 0x251c436885110d6 0xc3a152c7e70f9a 0x7fc03f8311058a 0x1a947bd42c5808e))) (q (q (w 0x394c4a9804d04b6 0xb1e07c80ff036a 0x1c1409c82c502cd 0x1a7435a42c591fa) (w 0xb260088087810e 0x5fa16ac4b50c1d 0x109c630417f87f2 0x2e620bec00902fa)) (q (w 0x1b7426c42e58916 0x4dc3b342e78916 0x3ac46df89ed020a 0x16840ff83cd0e2a) (w 0x1f9c3e68f750e0a 0x108c6388a1685d3 0xc162a3860285ff 0xcc64be8e331c09)))))) (q (q (q (q (q (w 0x180c2328d9712c9 0x183219ac7e7137e 0x3bfc4fe433985a6 0xd6601388848687) (w 0x8605780210dfd 0x1b0a1b0c46f17d9 0x3b942a643818b1e 0x10ac0e243b38a86)) (q (w 0xeee747835e8773 0x210a1ecc9e11521 0x343c49143e38002 0x21a415d8f750e0a) (w 0xa4414243f3914e 0x3dd405186f3047a 0x1372051c1ff0aea 0x1f1c150829d06f2))) (q (q (w 0xcac4de8b050406 0xa764d088a28523 0xd6444f80a31145 0x21a41f985a1053a) (w 0x1f3461640a3914e 0xf6405142a18fce 0xfe638a887887b3 0xa84457440f913e)) (q (w 0x150c18083d916a2 0x13c2150c0a31686 0x357c18743d98122 0x1c1431f822d045e) (w 0x7cc61b8f750ae6 0x76c0ec81ff04aa 0xfcc1f183d9113e 0x7345a1854300ee)))) (q (q (q (w 0x28c150802718de 0x1f9c3e6840e845b 0x2d0c2a1832b045a 0x229c15083590146) (w 0x8b66df80a88147 0x22a2117c54b13f9 0x95619588691f12 0x1c472942a18146)) (q (w 0x3a5c0a6835d0396 0xc3c075810506bb 0x3dd438281ff1246 0xf66195895f0526) (w 0x21a444f88a906fe 0xf8c15081cd06b2 0xa4c1ae40a38146 0x257c18580eb020a))) (q (q (w 0xa867ba8705061e 0xc2a051c0a3114d 0x2f7c6ac435d952a 0x3a8a1f9c6610cba) (w 0x72207ce5d0d7a 0x103a0c7cc3b031e 0x1fc6dc440f97fa 0x36fc0828db88823)) (q (w 0xd5c20fc1ff0622 0x10c618083a88857 0x31a45fa8c590785 0x240c0248b088867) (w 0x389221bc86b12a6 0x10dc15d837b083e 0x1f8402889a905c6 0x1bcc4de87190532))))) (q (q (q (q (w 0x1f9c4df8f750e0a 0x10cc44288a3083f 0x19142d0855118d6 0x25ea21bc0a30cca) (w 0x26a41bb83211b66 0x228c220c6290fc2 0x36ba225cbc30cda 0x26a41bb83210986)) (q (w 0x112c45184598fc2 0x179a21bc0a3086e 0xc0402b85730706 0xa644de87ab0cca) (w 0x107c442405785c6 0x1f8402889a900ae 0x26f438c86650c8a 0xe0e27983f280af))) (q (q (w 0x36fc1f9c1050d31 0xca440d8383110a 0xc447188eb10642 0x222c43f8dd51656) (w 0xc0402b88ad10de 0x26fc7ba87050de6 0xd0c45640578fce 0x150c0c7888508b2)) (q (w 0xc0421b8057110e 0x28c3f387cd0b42 0x92c05c824c80af 0xc3c024801104ba) (w 0x254c4818b2b0616 0x7dc712434383fe 0xaec1bd8b2b06f2 0xa64594834310d6)))) (q (q (q (w 0x15cc0cc8452886f 0x8ec2dc85c10bce 0xa644a9890300e2 0xd7c11e8e248897) (w 0x112c43582bb08bf 0xc841d683270646 0x1c6433285a1086e 0x1c1437989bd0f56)) (q (w 0x1f9c4df8f750d62 0x28c322855100ae 0x3dc40a444b9146 0x362c26f8bfd0642) (w 0x30da07bc3591312 0x15cc44f846383fe 0x221c2a180f708cf 0x15c05183010896))) (q (q (w 0xa641a18b288897 0xc441f986a088d3 0x21a415d8dbf047a 0x12423483270646) (w 0x16840ff89531206 0xc8c22f43f38532 0xaec21b83ad064e 0x19142d083f310d6)) (q (w 0xfce1ac86650146 0x21fc116c22d1655 0xc041f9886f1116 0x1c1437989bd0e32) (w 0x1f9c4df8f750d62 0xfce225805706b2 0xd643f387cd07f1 0xc044438543113e)))))))) (q (q (q (q (w 0x15c22583f30146 0xc44008869880af 0x1a840ff89531b7e 0x36441af823d1c4a) (w 0x10dc1d683270646 0xfce15d83590532 0x15843ce85731a3d 0x136c26c83c508ca)) (q (w 0x3dd4382831101d6 0x213a1fcc7e70f9a 0xfe2225c84911d2 0x11ae442845f89e6) (w 0x22c420f882103fe 0x26a44748b110642 0xaec4de87190c8a 0x11de02b8d8488db))) (q (q (w 0x224c33581611085 0x39b223dc8a906b2 0x170478980b50a3a 0x8ec0a685b90996) (w 0x22a41bf8511147a 0x154402b88690576 0xfcc45d40b588ee 0x1c1437989bd0e32)) (q (w 0x1f9c4df8f750d62 0x3ac07e85da88fb 0x1206358870506b2 0xc163be84730609) (w 0x122e35486a10d32 0xc9c19181ff03fa 0x53424085330622 0x144451e8d91047a)))) (q (q (q (w 0x21a415d847d06fe 0x1c1435889bf016a 0x11dc1ac8f750fce 0x15c05186450b42) (w 0x11f60a68480816b 0x36fc0828d910d31 0x2a0224bce310622 0x127663585430f0a)) (q (w 0x8f4193807f13ad 0x2ca449289530486 0x228c42182991e36 0x21e424e889306fe) (w 0x21a445481ff05d2 0xd6405a8057113e 0x1bcc4de871908ee 0x1f9c3e68f750d62))) (q (w 0x22c41748882893b 0x1b6400a822e893f 0x254c1218e31010e 0x36fc15083b11206) (w 0x1bcc1ac81cd03fe 0x1f9c3e68f750e0a 0x87835a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,220453289410566),(6,927843790100889631),(7,53174921293816299727917475598088454154),(11,175657979733983239),(13,113262180171807),(14,995415378846400626),(15,8892371093803075444918),(16,576949579437717825921834164366),(17,14161666199),(18,1117021915707818015),(19,1761313),(20,1058472920454586482),(21,1139543211708235809),(27,9187564043219535093792),(28,1121523862712033394),(31,118208171581585),(32,2089234281818564469141735863443474),(33,26390426804238),(40,1441214006856851488),(42,69823546725036851175825522),(43,9335133494415654862903),(44,14698537099),(45,465521978768795551508016021619),(46,62124554706958),(47,9335043359741414146080),(48,1139543212647940268),(49,13892935819),(52,563012083009413175),(54,1121528813870399654),(59,139104395567159),(61,76473745551076932749303922),(64,10551893424771143294983),(67,26420718873394440310709514205198032912),(68,7933032280940679905394),(70,54710497992602620552970380),(73,11437499269896189689875),(74,136903090692231),(75,93695551315155562006831131),(76,1139543212648259791),(77,9187577556224219463794),(81,1117021915640709175),(82,60150082125198666234387639801284591648),(83,6493965560761608634401),(84,1072150977612830373816752676882),(90,8855495627749337227319),(97,7896026205551422775430),(99,65289926773522866186215450),(100,626472622171607642006760382578),(102,35893496844314223907341769931154948241),(105,990912326558498963),(106,9298194897142962077738),(109,623997043955520868795530535027),(110,299616249887921613548036505622),(111,59489240974911546821687636308655530022),(112,409845160357314579),(113,517972787932028935),(114,7637663695530825400353),(115,58830448975883),(116,626470506182420849047104528498),(120,623997044324469261068536496243),(122,136904835915988),(123,9335174025155248054305),(131,1040451924943102102),(134,3357541635535877136390),(139,100061396852759),(140,166030081343529),(141,76171514199764863985311859),(142,9335174024612539990130),(143,1121528813870022824),(144,1040451924875485334),(146,616566985499198413525607735328),(147,963870386419859607),(148,68722698330144),(150,1612416774937829446),(151,1139532211961094177),(152,6936809416135599331503817682403334),(153,121510599188622),(154,562982392705581081),(155,886458763679773548575596142614),(156,1288047087694594070),(157,1040450275608526998),(158,1042420474522404676952757035030),(160,623997044324473764668163440755),(161,1040430481513177223),(162,626470506182141617623064789025),(163,527426233476203905599208038538),(169,109417084915129655837417570),(170,50033080918045),(177,6125540258509114407266811015200810),(178,4243160996958571937803),(179,1288047087694561294),(180,27202970889757340920266758),(181,1121513417552896114),(182,8892389116447519326322),(183,6693457639999320171120349900070922),(184,127243907144467899847467039),(186,981847946591658006),(187,623997044324491785664011559027),(189,1121520566727778418),(190,8670956120620299018355),(191,3858483556528270033699254185840827575096721414),(194,166037463900202),(195,1139547611097399503),(196,616566985867926131068355354738),(197,9298240005717674803242),(198,114857251103395483030028348),(199,9335174024062515658866),(201,436943330585811472800078855681969345478671),(202,8154168030943002083464),(203,4766908537161503903782619054530591),(204,1139547610493280440),(206,311),(207,119859249930267),(212,1657463217445486696),(213,75263602079690012673384598),(215,9298280541962410467443),(217,76473745654661923806494834),(219,1540279456911474758),(220,1288047087694594062),(221,1040455772629680310),(222,1139532216457740321),(223,11585118260682304167978),(224,134697892593714),(225,1040450824827379878),(226,1058470170803519626),(227,571996610391686210433418420283),(228,93695994163116321102151711),(232,113251845398554),(234,91276150149420263764385819),(235,10470228001),(236,10470162465),(237,10201727009),(241,116558501388425),(244,111234457600773039487164461),(245,222104838832168),(253,13208413748962376736809),(257,4026990624),(258,5132046386646613168019437572563091),(259,2535583483127539239161829783756826),(260,71032915284519799867490418),(264,968387729607016562),(267,20605468108577185647608628124340977695),(268,1612345298024603689),(269,891425031574052344718489616454),(270,916177787546131378791088799762),(271,34458333727990772299718682),(274,76473745650164368942637170),(278,71950834716031702429770653236115849249),(280,35364179619045444489150503),(282,118211728760847),(283,30830486416546749686562822),(284,616566985314505793359047762065),(288,6491118875392635957800618090938374),(292,470969905621178990970224987483604441554959),(294,164378196393990),(297,563013182521040949),(298,1135009368799371296),(305,558506282278354993),(307,265739318197477405),(308,127008023109785),(309,134152364900451),(311,5801383212056397883288890477117471),(313,1121513419297931378),(314,8855419008822787964959),(317,8892389092256384262289),(328,307045703955184263449752821792),(330,9187564017384435163250),(333,72544035498893660140527648),(334,131949515956256),(335,23576710133417695275835402),(336,3245579232649809877552921831727142),(338,4746653355894327899029282692218902),(340,34760565164878382554742790),(341,55315034689386229911437448),(342,3837386676579871416342),(346,2332742040212665789989130447609878),(347,37480943641132247355310118),(353,7708172355278779772847694530707482),(354,1072090532207288853195393327126),(355,32040334510305874335195159),(356,23575160390722379587903498),(357,102816485367922),(358,16624648679265192862998538),(359,100617327632498),(360,102816350888050),(362,995412629731557490),(363,1072093857159130172446988386336),(364,837768498751094899),(370,986407080079597715),(371,990912329042026643),(372,71028598223926865468809271),(377,37783396119155231135227910),(378,7969808679346279465096),(379,68726657867802),(380,9335137998015349358749),(381,96723400707168349325598752),(383,76473229100791863128440966),(386,1010270901938413232110975729683),(390,11437499272096421175318),(394,1540279456911376406),(395,1540278906820018198),(396,1441254145809383456),(397,8634067138824708964486),(402,11807051180804623753248),(406,1396182408629731369),(407,7895918115859816964126),(408,76473745587089785239273586),(410,66194370739048437453832234),(411,986406530122432626),(412,73752813762583294704238706),(413,76473192202799566863065202),(414,8854919096619766300704),(415,62127708831775),(416,96722773211589328304013344),(417,6288294727676274688678202649796656),(418,9150666051479267647654),(423,136351858475181),(424,1540279456911474710),(425,517972787999858726),(428,704545),(430,93700089475438910080737318),(432,75259875432023017860251670),(434,61484137663792733836753941482558447643),(437,9335156003616356540603),(439,58827899101234),(448,9335174025712856924344),(449,7505108117011849831872943969165362),(450,563012631691485213),(454,1135033560404377661),(455,37478951172067865624117276),(461,50183103494211076549645555246727299116),(462,131955220021279),(463,9150287688078612226075),(464,226506979115064),(473,916146661986501892092209881143),(474,175925887434800),(475,175925887434784),(476,8670987648019868369034),(477,777444480735463047443096158214),(478,911161350079068966706804662329),(479,8855473083358559125536),(484,13873036977468017672241),(488,2751725593),(491,6490997545790706143291930548224032),(492,396188871837227353909527797815),(495,1819630175345082400),(496,69823103552755339480006687),(497,16644522142),(499,136355549880457),(501,1117001568769474638),(503,614091105973728196074280321048),(505,2268332881595202464728532426447414582028821019387863949345),(508,5050854846392788943917650935169062),(511,103367400792108542871592982),(513,118211728760974),(516,309521583996839002460630941736),(519,9335174026807401980018),(520,6125438744705404007011740865937423),(522,12765556771658379026443),(525,269898132273184108093777444874),(526,8855274891435621933088),(527,38219077714048012317306156213068029984),(529,1058466873409659014),(532,1135026417538400280),(533,422000315428108184450040054416680165924904),(536,12483543095),(537,626472924366146532921159835763),(539,33800793904509212887382192755900804076714208985143),(544,76473745551075277307519008),(547,1504245711217672206),(549,9298239963925561212958),(551,113813011087375),(554,113812742193227),(556,9335174015259643879456),(558,9150666024536668110878),(559,5050852361142391573011155040747558),(560,378345254753468432),(561,57181517660215),(563,128108540477495),(564,6491138687271034112440052677541943),(565,5050775599489378770818591887867942),(566,41875732756724796627552593963787935776),(568,856757880895007686586643243027),(571,8855495627749336735776),(572,626465971935775482002084544626),(573,76170370127769742374002721),(574,1072104133065485879142332456983),(575,118211795902578),(576,1072104134504584120671309930519),(577,120410819158130),(579,117112149532786),(580,120410953375858),(581,503637012845616318142613956946020192567302),(582,118211661160562),(583,120410684416114),(584,503677388511116232134092336718140674596908),(585,121510397894811),(586,963886882650996851),(587,52178487129277160108127187550456922150),(588,623987672086856398450318598176),(589,93700901424897285605965855),(590,8855495627749337579575),(591,5111749121459520320472487589011511),(600,5132046386646207308121320438808690),(601,626470506182425377938855084189),(604,139104932503705),(605,8486470661086244921458),(609,9335174019114646044786),(611,1558295504352788506),(612,17594266599438),(613,9298240006267967348906),(614,2066251526631850164238),(616,71032915284526946693070962),(628,76473708761182573487120594),(636,1396146124410241031),(641,68722698223645),(642,16926990841650492131688462),(643,5801393134317497642352485331558432),(644,563016481593032760),(647,1044962122311057585),(648,68723436568618),(657,1072090530620873365907048841248),(660,76473745650166570784825544),(665,30790016974870),(669,10551947470165694996497),(670,4243233078744013463607),(671,10551929453568162258958),(672,43432857034774),(678,129208120270962),(680,15436898419),(681,15705333875),(701,113652235457531251960594505),(706,15053047625036465766440),(714,9187564034427402395801),(716,626472924144713527747822157938),(717,8855486620552029077654),(718,26599578134303431016497166),(729,9335043406478376927403),(731,1058470170803470504),(741,563013732679770189),(743,391843406298734606),(744,69521278119894782356971552),(749,589421237993840665280265473181736889491474),(750,626472622134709627167352127603),(755,1657386792527921200),(756,8338914727845095194738),(758,1121528814205984944),(768,1139547611097399374),(770,544983387359035417),(771,134704335839346),(772,124808731189362),(774,134155586650226),(775,134154512908402),(776,1139531116543705242),(777,124258908258418),(783,127007485706326),(786,931043344219167655751412285492),(787,623997044324473768516387455091),(788,139104933027954),(789,136905641074802),(791,139104664330354),(793,9150643533480057020530),(803,235859405758615),(805,1693419988130267192),(806,1693419988130136120),(807,1693419987324829752),(808,128655343091726),(810,1040453024588947570),(811,1121514518809403545),(815,8855473083357954768918),(817,1139547610493132953),(822,1121514519010951282),(823,1711436585663037500),(825,7707625170971705306018316785516572),(827,819742001720664094),(828,98531328466168114862940166),(829,1121530463808970784),(835,1121514518138536050),(837,66528238829624),(838,9187514494833447780466),(840,9187559539076192723097),(842,8892393559568301883424),(843,175929444237344),(844,213856219643910),(847,218254266155014),(848,213308745809960),(849,34456525915544702910005266),(850,222652312666118),(851,224851335921670),(852,224853617901608),(854,127008090284239),(855,3514655),(856,3547451),(857,409868250168680467),(861,3547417),(862,1121515066619011186),(863,32340942624702301068320786),(864,3383583),(872,3318049),(874,218256548134952),(875,220455571390504),(876,3187043),(878,120960977133715),(882,3186987),(889,3547439),(890,3186995),(893,3383607),(895,1049465171377447046),(898,3547447),(899,247724370334834713),(901,3416379),(902,1040455773166624934),(903,1035947225669755014),(904,1121498023584923801),(905,371),(911,508937546768842766),(912,424),(913,3547457),(914,3252585),(915,28110587807869520008265734),(920,3285347),(922,3318087),(928,9335110968719057592490),(929,3481935),(930,3514703),(934,503638508511097502809358146676074482122792),(935,3318099),(937,3383639),(939,3449175),(943,8855491060922825105507),(946,716158662482206859),(947,47834259308566),(949,3514715),(953,1441220604195176496),(954,11437373169657520209951),(955,10551929453568162258970),(956,1062974317032202355),(960,98416425255046),(961,32438948806682),(963,3948013107173992423450),(967,1824024375511933004),(972,10604445729),(973,127243907139973097386860582),(974,63779392602162),(975,37783175096029308653264927),(980,1288072926217846806),(982,3481969),(987,9335174018562608398450),(988,517972787932479526),(989,428),(990,76171477306278366437564558),(994,15436406921),(997,3449209),(998,3449191),(1000,136905372336297),(1001,1441184320109936669),(1004,563016481593065532),(1005,3758358545),(1007,71032915243979706371031154),(1008,7583793184),(1009,16174678125),(1010,1062978720179241074),(1011,420),(1012,63779392733266),(1013,4243215057748501389391),(1020,136905372827849),(1025,16107307057),(1028,8486213926214093299735),(1032,963870386419859479),(1038,75264635322574959376261330),(1042,1116992773615460380),(1043,138550948626493),(1045,1139531115671011442),(1061,111834161457776018038775858),(1066,8486186851288941322263),(1082,1697887849535553558),(1091,9335174026812032729202),(1092,9298244509316563935374),(1093,1080990366620844071),(1094,7626810007714714941075601494573086),(1096,113260302041103),(1118,9150666050926558773335),(1120,986407080079966322),(1121,136905640968373),(1123,111829881547431942942285874),(1124,136354877808745),(1125,17594266632214),(1126,10551947470165694996502),(1127,8043465012764586795031),(1128,175925887369248),(1129,13873086517063852032056),(1131,1058473471284658290),(1132,14564384921),(1136,13893189647),(1137,32989308665882),(1139,3481959),(1140,68727060520992),(1141,66527433523256),(1142,1441218405239021600),(1144,11437526317885521584153),(1147,118207567044679),(1148,118211393167499),(1150,3547423),(1151,118211392708743),(1153,1360143716006101034),(1155,175929444204576),(1156,517972787932512298),(1158,13892698183),(1159,113812742332561),(1160,4612167953621134778447),(1161,886441239347285044121161228386),(1162,10551947470165694996494),(1163,8486470663288824971398),(1165,1360145915297792014),(1166,10604380193),(1167,842271545871089778),(1169,1396182408629731366),(1170,11585118278274758623263),(1176,1017933926738837618),(1177,139104396075240),(1178,16174096433),(1181,1121523864993988761),(1182,1139547609016713330),(1184,8523413693231168536710),(1185,116008879734918),(1186,62565896143685233074757654),(1187,3449143),(1191,103914385932346),(1193,56628540211214),(1194,102814874558598),(1195,3481903),(1196,8523413693780991590534),(1197,15436529703),(1198,3800263490556664102922),(1199,4026990640),(1200,23878351220444054044270614),(1202,58830449360938),(1203,32989308600346),(1204,30788406132753),(1205,562999985160060959),(1206,3416445),(1207,563012083009683516),(1208,16644489273),(1210,1139547609419415666),(1211,1950085029078229006),(1213,9335151499467107565724),(1214,1139547610090455154),(1216,3416411),(1217,127008023109774),(1219,8855256894083166822423),(1220,1139547610493419634),(1222,1035947225468428422),(1223,8486484121853924925523),(1225,1035930179346415677),(1227,8633787858466026315806),(1228,128658296430691),(1230,1139547607271678066),(1231,1002825126782159350724638687242),(1232,66528037232672),(1233,972895731307700371),(1235,16174620839),(1236,7583760416),(1237,4612203994514123972650),(1240,127007821783182),(1241,1139531115805499549),(1242,15201202581012011188280),(1244,8523413693780588937350),(1245,120410080493651),(1246,413),(1247,3449203),(1248,132502963200105),(1249,118211392684167),(1251,126456253825191),(1252,1035947773277192231),(1254,34456525915544702910005271),(1257,247724370401951767),(1259,17833685210871661313736710),(1260,1918659564040838266886),(1261,3947837442596651810822),(1262,9298275992726473170974),(1263,3416435),(1265,16175169585),(1266,1360145915297710094),(1267,1040455772025569414),(1268,1117021357562339383),(1273,164380478373928),(1274,136349642858551),(1275,1117021362931564587),(1276,34456636623030742931537938),(1277,10994750418568285085706),(1278,1612345298024710199),(1279,1302582),(1280,129207784136843),(1281,129207314800782),(1282,129207784038539),(1283,12617969311018801094687),(1284,96723216208173269390852128),(1285,9335174029561348718773),(1286,1139543212648317098),(1287,75262421393492053551399059),(1288,544983388365463574),(1290,33853797224871843798065196),(1291,139103053766856),(1294,119311441510457),(1295,995414829023428760),(1296,3481963),(1297,8043748803866770071667),(1300,13355929156955451023419),(1301,118211728760971),(1302,3416427),(1303,13356357008817132494890),(1305,127007486189710),(1307,1053968764360261670),(1308,1058472919313989746),(1309,132506990731465),(1310,517946946456313882),(1312,16175136817),(1314,1058466323049865370),(1315,416),(1317,128107534688406),(1318,986406529451376754),(1319,626470506182407361891413753970),(1320,14832836808),(1322,11807033199947459985440),(1323,1117025214578606280),(1324,136904701567183),(1325,1441220604194979857),(1326,1504245711217672223),(1327,16174129201),(1328,1080963976328511545),(1331,1080966169043075104),(1332,9187577558973267247304),(1333,1058466323049431179),(1334,15201202550773159034905),(1335,233649442471950),(1336,9150580471538992431218),(1337,72544035498893657992978474),(1340,8117553800061971415155),(1342,124259646742642),(1343,1017933926604423282),(1346,1139547609419292786),(1347,10551947481162623213590),(1348,4026925088),(1349,409860003831472150),(1350,1288072926284996630),(1352,96723400707168341942788128),(1353,30239791251481),(1356,1441220603993653277),(1358,13356005721448725102666),(1359,968387729137189002),(1360,463919145969901590),(1361,136905372786864),(1363,138554640253160),(1364,68722698215453),(1365,1040449725517127830),(1366,13356510121307381817403),(1368,65289927304997659861041304),(1371,126455716831366),(1372,75264524660118867374694514),(1373,26297162157928485549760538),(1376,792357796619918102712984354848),(1377,3514711),(1378,3758489632),(1379,76171514199764863649734771),(1380,391858252256043039),(1381,8855419042361449373723),(1384,1035927973544738838),(1386,1035945575932575944),(1387,124259109585010),(1388,13208413754460270772294),(1389,1121523315976634537),(1390,9187464955233519591538),(1391,1121523315976364201),(1392,1121520564311597170),(1393,71032952232058840738758770),(1396,1121530463808970968),(1397,1058473471284396146),(1398,1139547609687761010),(1399,75263639121825537983979703),(1400,1053936331586150541),(1404,9298276030116244635762),(1405,31435871731116144759070751),(1407,9335137998015349579983),(1408,1058466323049701515),(1410,66524144861216),(1411,73752592536779443454320793),(1414,1058470170803527819),(1415,136905372827879),(1416,1441214006856777753),(1417,517946396431958042),(1418,8671010155020405497970),(1419,28723617905),(1420,1053969321029198031),(1421,128657491878086),(1422,1139544862251368668),(1423,224858516987944),(1424,13892698187),(1426,26297235985448724523532298),(1428,175929444237368),(1429,11437499272096421175334),(1430,1139547611097555022),(1431,8892393559566422835232),(1433,8855491084563197567006),(1435,1135044011470176487),(1436,3221569574),(1438,1771076599854733115406),(1439,1630433372470599739),(1441,1139543212648317114),(1443,1085496717980688557),(1444,1139544860908806301),(1445,1135039063265132746),(1446,225331384385924658206408327174),(1447,1666466567536140370),(1448,1117019163639873575),(1450,1139539913509404845),(1452,9335174029561348980936),(1453,1139543211574140983),(1454,409860003831472142),(1455,9298240006267967594703),(1456,138554573144173),(1459,1139543212648267957),(1461,118211594018951),(1464,139103053611165),(1466,7261399777570449922909246882938918),(1467,4169450606049607680042),(1468,76171477279255116050219122),(1475,8671010164368804855922),(1476,747790745615525802462866235440),(1478,1058472920454709362),(1479,76171477279255118197964914),(1485,1139534962686836850),(1486,43432857034778),(1487,1058466873409495179),(1489,1378133375638200343),(1493,198465338834984),(1499,127008761258150),(1503,972895731307430002),(1505,9335110967620418527346),(1506,136905372786861),(1507,1139534963089514610),(1512,9187564045425672847533),(1513,7464223873909382567510261274902572),(1515,247724369865023502),(1517,1135039612953878729),(1521,121510733349021),(1523,972895730904850567),(1524,1139547611097555175),(1525,1044962122311057576),(1527,9335174017465445892210),(1528,12618090908207934595091),(1529,1121528812863652024),(1530,16711885015),(1531,1121523315976560841),(1533,8560329705974532849870),(1534,16711884953),(1536,76171514199764863985320051),(1537,9298280541962477576307),(1539,1441220604195176480),(1540,990912325082046578),(1542,1121528813870399704),(1543,777520040665260331767880409137),(1544,1139547610493149365),(1545,1139544860908806325),(1546,1139547609687875765),(1547,1121528814138876018),(1548,136905372410025),(1549,1612416766616059942),(1550,108208048433055081739894822),(1552,1139531115805270173),(1554,1139539913106366621),(1555,9335174030110903165042),(1560,129758144053347),(1561,1017933924591100018),(1562,9187564045425673175154),(1564,1139539913509134509),(1566,56826413324833400894414988),(1567,1121511768487010418),(1569,1117024661197520928),(1570,1139547611097555151),(1571,120410684850290),(1572,9187537021627811831922),(1573,15975146110450277695502),(1575,1035947225669820618),(1576,129207314882767),(1577,8523382164185217736858),(1578,69520835506141546326319119),(1579,1121515068766748853),(1580,9335174029561080512725),(1582,132506990256273),(1584,8080637785666051260531),(1585,136355548422176),(1586,986399382491603098),(1587,13651153627726985224245),(1589,1058470171944542394),(1590,129207784562827),(1593,1058472920723677391),(1595,2213825479221526577166),(1596,1657391190910009447),(1598,113808983547975),(1599,36272091640008665385730100),(1600,13893156879),(1601,129206508961931),(1603,1121520566325100658),(1604,127004733890631),(1605,986399381619105906),(1606,1135044011470176468),(1607,972895727683526770),(1608,6368825186185023938097789209231366),(1609,139104396075225),(1610,1053962174002225353),(1611,139104396075184),(1612,17531416866987303042629638),(1613,886441239347352598115571785826),(1616,69953138594112420575669741950050074664),(1619,995415378779332754),(1622,1121523315305160857),(1625,100067437764751),(1627,12618090910408166268950),(1629,9298276030114096889970),(1630,224308023312483),(1632,9335137988668561154249),(1633,1396146123604959254),(1635,1139547609352306869),(1636,131951998935070),(1638,17044175241230),(1640,138554572242993),(1641,131955220398129),(1642,13873068568094002561140),(1645,71946777681972486200700469567958466566),(1646,136351656902713),(1649,1441220608355901472),(1650,9150666037732418633760),(1651,26038665265),(1652,1824007878944710662),(1653,1639378441600868396),(1654,1121523315372531878),(1655,27112407089),(1656,113812741644303),(1657,9187460449436949430387),(1658,129208120189042),(1659,981904030141407378),(1663,1139544860908757149),(1664,43433930784799),(1665,8117409652433872838689),(1666,15638143188),(1667,1121520564580032626),(1668,136351656583200),(1669,10551947455322220896270),(1670,127007821783239),(1671,15435489319),(1672,213860313350159),(1673,1139531116342476954),(1675,1139547610761625714),(1676,8634112154473641828406),(1677,1630433364417462314),(1678,9150666050928169631776),(1681,58827831918618),(1682,238046415151121),(1683,34457595853725325345423391),(1684,14943150779228091572246),(1685,85214298890262),(1686,130304208887976),(1690,1085466478122467473),(1692,9150666053128802877545),(1693,517963990832963606),(1694,1139547610761617589),(1695,1139544862318485692),(1696,1121528812594897041),(1697,990912328639144093),(1698,53198565936816090390823048),(1699,1121516168547033234),(1700,1630362445917470779),(1702,1062978719843827884),(1703,1121525514999603314),(1705,9150548930945954291766),(1706,136353804386393),(1707,517964540790104090),(1710,111611974221965),(1712,65288783476248604570755208),(1713,927841589400092687),(1714,10469253151),(1715,66196584740177941193908339),(1716,9150666051479267508390),(1717,9298276032309361516649),(1718,36271648864101102147436584),(1719,9298240006267967209642),(1720,986407080079450226),(1723,129207314800775),(1725,6715326496793754263686),(1726,128103306305670),(1728,1135041810433212531),(1729,9150404784419448447030),(1730,138554572750880),(1731,265738768441663502),(1732,9335169523759611019379),(1733,1139547610493157490),(1734,986406526230118514),(1735,1139547609620979900),(1736,1414163272303001611),(1737,1139531116678127770),(1738,1139547609755197624),(1741,8486430102296889712670),(1742,1139547611097391311),(1743,136905372786737),(1744,12765664862997775466522),(1745,1035941176207327271),(1746,50031738830877),(1748,626472924366146531821647741042),(1749,119860592730187),(1750,113812943544455),(1751,1139547609687883890),(1754,12322888959833657655327),(1755,11437373169657520111647),(1756,747734221765796387574675292166),(1758,1139531116543623282),(1759,11437373171306787553299),(1761,76171477279255116385763442),(1762,118207768879242),(1763,11142914413086481104910),(1765,13825720335),(1767,9150638968851158327395),(1768,139104395952301),(1769,1121498024121827481),(1771,1067448230181216398),(1774,91284894117785883143143462),(1775,139100906021032),(1777,9335156012413858660466),(1778,990912327095312498),(1779,127007485730951),(1781,517973337956999210),(1783,8523413693231168536719),(1785,1751932692720738310),(1786,1040445323175141514),(1787,8892389103251701981326),(1788,136905372786797),(1789,8338910223695174844530),(1790,132506654941360),(1791,9335174026812368273522),(1792,9150404802557564420126),(1793,1751930493697449994),(1794,1139547610090717298),(1796,1040455773166624950),(1797,921139219441970303187357696050),(1799,139102986346675),(1804,1121528813869506649),(1805,623994324019964650324212531314),(1806,891425031574052344718489354278),(1807,132505983983792),(1808,767614100285683726121861111835),(1810,61479310120983581885907971940762877992),(1812,13355951674954057474093),(1813,8195009592078595304595239553302568),(1815,222653185146895),(1816,14316033520725496619046),(1818,1139527816330846322),(1819,127008023109647),(1821,71032915262005098922950770),(1823,136905372631216),(1824,1414189110893436978),(1825,76171182131347190468690092),(1826,8892109854235006476430),(1827,68723436552224),(1830,4243016879570600337430),(1833,56628540162062),(1836,139104396075057),(1837,463918595677175822),(1839,8276139231400080858972935762116627),(1840,1017931725836279922),(1842,1121523314298642585),(1844,1010267275345448851108805279782),(1845,7261399777570449922909246547361830),(1846,8117414156033902870561),(1848,234214120738668559),(1849,1116992773749678110),(1850,8523382169133892927602),(1852,113813010628679),(1853,136905372278929),(1854,1117024661197946937),(1856,75264192528635952915267608),(1857,9187577548526832779416),(1859,11806479223651947700256),(1860,1121530462130839705),(1861,76473745587107379573063794),(1866,1966129),(1869,1116992772810154000),(1870,1139547605325471858),(1871,1918659564041710747663),(1872,9335137998015349203089),(1873,9335174016363585175666),(1875,1098998718152204402),(1876,1121528813870317752),(1878,12027736552154121953286),(1879,8596943934656338837640),(1880,463914196288331787),(1886,2147737617),(1888,58827899101210),(1891,1139547609688113266),(1892,1080977170870697999),(1898,1121515066619011189),(1899,9298240005716868702286),(1900,1117005969499996217),(1901,1121530463137374361),(1903,139100905865373),(1904,75263491412736369298186390),(1905,1139540462795194525),(1907,8671014676762847412338),(1908,1824007880823758854),(1914,13208386729564038815799),(1915,1080992565912535083),(1916,708177872841491411418101317646),(1917,76473745668169972097417368),(1921,563008781253271600),(1922,8486322015906839584791),(1924,9298140900131283918875),(1925,109412029908202684592807978),(1927,1135035761441079339),(1928,13872514559911175979064),(1929,138554573168781),(1930,32989040082969),(1932,53198565918797843389309064),(1933,166033839439910),(1934,129206508986507),(1935,986399382491603083),(1936,55616380669045303061651592),(1937,1116992773346951200),(1938,1139531116342124698),(1939,126456051400746),(1943,9187564044872695849074),(1945,124259378307186),(1947,896339319089276680710371368990),(1948,108203325485551235583762470),(1951,886435798775119776134854410298),(1952,1558295504352813130),(1953,11437526324480443850790),(1954,990463861641951598581708652594),(1958,75264524642109967430238414),(1959,1121528813870399670),(1960,517972784979566618),(1964,136351656050720),(1968,1121528814138458288),(1969,199018786078797),(1970,7748434218219788238904),(1971,10604478497),(1976,8634112156672665083962),(1977,11142315362309506523184),(1978,432),(1979,15053083657681976754216),(1983,85214298890254),(1985,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c403982430d31 0x2ca46df8f1b0512 0x228c4ad80870532 0x21a4454837f113e) (w 0xc0402b85a1087a 0x1c6423b8359016a 0x3dd438286f3137a 0xba443c4057893a)) (q (w 0x15c043c869113e 0x15e23b8359016a 0x41434c824302c9 0x208422f88851b7e) (w 0xc4471883210652 0x22c444e81ff1656 0xaec7ba87050de6 0x227c50e83f8816b))) (q (q (w 0x2dc34c8105110a 0x364413e86a10622 0xa4c1908323147a 0x301c1bf8511051e) (w 0xaec63580b51c8e 0xc042a88c4510d2 0x1c144de871900ae 0x5960518f750d62)) (q (w 0x2f9c64788f90015 0x10aa117cbf50d0e 0x2b1448182e3064e 0x3dd438286f31512) (w 0x11de2d784508857 0x18ac04885f10136 0xa3414b8e3f100e 0x22c411788850856)))) (q (q (q (w 0x15c21e8301165a 0x150c231422f8146 0x26c32d88170ae6 0xc8471f862b02d6) (w 0x4d47238c07051a 0x5944348431045e 0x15c18089bd0e32 0x5ac5f941658146)) (q (w 0x11ec434422f97fa 0x3dd423e8ad088c7 0xaec05a837f147a 0x3114635846310d2) (w 0x15c05181650aa2 0x150c23340b58602 0xf0c315809b0cb2 0xd240f985d70ff2))) (q (q (w 0xc041178bfd0696 0x16bc23385ea88f7 0x11440f98d4f0a86 0x75c73d80911c8a) (w 0x2d41d4847b03b6 0x15c1808165039a 0x344471840b58146 0x7fc72d8b2b1b7e)) (q (w 0x267a0b2c8831162 0x90c13e8cef1b7e 0x301c2888e470646 0x26f438c82bb02ca) (w 0x21a47ba87050de6 0x22140be81c5081a 0x2d0c05a80a301e2 0x3c621880570aa2))))) (q (q (q (q (w 0xe0c77481051109 0xc841918a3d19de 0xdfc7238311102a 0x256c15d8135180e) (w 0x3c443488a91126 0x1c144de87190602 0x2d43f389bf1eea 0x15c2a88b430146)) (q (w 0x21e44ad822c81e3 0xc04078835910d2 0x2d47ba86b10e0a 0xf145fa88c081e3) (w 0x1f342f4854313fa 0x205a0b2c3010fce 0x21ac45881350cae 0xc041d4848902ca))) (q (q (w 0x20bc01f87fc82cb 0x21a4454838514b6 0x1c640c781651126 0x3c41d480b5137a) (w 0x203a0b2c3010146 0xba444f417d852a 0x391c190828d02fa 0x21a424f8135180e)) (q (w 0x2d44de871900ae 0x59444280f10146 0xddc4f18a8882cb 0x15c0b285d51a2e) (w 0xd6202bc0f10146 0x2d40788057010e 0x1a940238b1280af 0xcb462581eb0506)))) (q (q (q (w 0x3f41bd83791656 0xd644af8705020a 0xa6415d8f750a66 0x19dc424883b1352) (w 0x21c2043c301109a 0xdec65040a3883a 0x1f843f383270646 0x22e44d488e9016b)) (q (w 0x15c2aa85a1053a 0x312a051c0a30576 0x238c58983af0506 0x3f459585db029a) (w 0x14cc38286b101d6 0x3c615d83591eea 0x94043816590d2 0x5f619580a300ae))) (q (q (w 0x1c143588c0f0ee5 0x180a116c37f0e46 0x7f42a386a508e6 0x7ac35083110db2) (w 0x36440a6823d0902 0x1ac44df88e306be 0xeb419383230e0a 0xaec0788f750fce)) (q (w 0x28c1ac817d10e2 0x942aa85a1010e 0x2a44192408780ae 0x229c43489bd0e32) (w 0x41427c40a3810e 0x229c1968e2a82fb 0x364411e817d0d4a 0x185469f837706be)))))) (q (q (q (q (q (w 0x26fc30185ff08e6 0x3dd43f387050d62 0xaec1ac85550b42 0x28c4348b430a86) (w 0x210a043c057010e 0x122a121c32b01e2 0xc8c11ecd91047a 0x3c41bf8511064e)) (q (w 0x5f4121884d117e 0x1f9c38286b1137e 0xaec1ac85a11eea 0x942aa8869010e) (w 0x213a043c0a300ae 0x28e7ba80f1045a 0x21c2a68b430539 0x2de2121c8a700ae))) (q (q (w 0x123c5f581ef05a6 0x13441048b8f0b16 0x90c12a42098a9a 0x1c141ae4243914e) (w 0x2baa12acf750d16 0x95447581f50ae6 0x8a45f542558a9a 0x8a62a683e715d6)) (q (w 0xbd41a7822703e5 0x191c38142958292 0x43c18787df13ce 0x7d414a80eb0212) (w 0x90c0e680251086 0x21c2a68b430452 0xce2087c30100ae 0x7bc0a481091bc6)))) (q (q (q (w 0x210c0878d69068a 0x8a412181cd004a 0x15c043854d1686 0x355412a410f8602) (w 0x9c67a832b021e 0x229c04380570486 0x26f41bf83a0821f 0xcac43488a91146)) (q (w 0x192a174c8a7021e 0x1c9436a85830c42 0xa3c14981dd0d9e 0xe144af87c7052e) (w 0x1394271837f137a 0x21a42f1855506b2 0xcac454889304aa 0xba41048243004a))) (q (q (w 0x43c1808057010e 0xe043304025914e 0x2fec56d408797fa 0xa642f3410f8b22) (w 0x15a411381988413 0x26a2121c5910ad6 0x21a445182bb016a 0x199432285550b42)) (q (w 0x945f4802500ae 0x30946e940b580ae 0x6f625c81bd010e 0x12e40eb812f19fd) (w 0xc8404341d78c6e 0x2d541d4812f01e2 0xc040eb824303e6 0x21a405a8057004a))))) (q (q (q (q (w 0x1e640de8f6683af 0xca40438814837b 0x940de80f10642 0x6f643480b500ae) (w 0x90e44987130765 0x15c43481d7037a 0x353205ac0b506b2 0x75e05a81bd8bc2)) (q (w 0x5041738a010015 0x189c016811b17ea 0x162403681770ad2 0x15c05a802503ae) (w 0x180c0a689ba805b 0x1f9c4df82bb1626 0x1b62a1823b0b6a 0xeb419183270775))) (q (q (w 0xaec7ba86b101e2 0x5f430184731b0a 0x36a08dc8690576 0x46c1d440db97ea) (w 0x3dd43f38705137e 0xb406d88850a86 0xc0402b8025016a 0x2b1c60085128237)) (q (w 0x94587811a8283 0x1c63041d780ae 0x32cc29a820f032a 0x33b420389a7054e) (w 0x29e45288e1f095e 0x36c0eb85af0282 0x2d401283010236 0x3a22016c02d00ae)))) (q (q (q (w 0xc8c3a640db97fa 0x46e4d487e100a2 0x118a0a0c0b51b09 0x8f41af4195816a) (w 0x28c1d68323064e 0x1c1435889bf02fa 0xaec1ac8f750fce 0x5040ca81ad10d2)) (q (w 0x2d402b85550b42 0x1c420d6c02d032b 0x75e5fe8ea9195a 0x224a107c0b51151) (w 0x21a211ec84312d6 0x9402b820f006e 0x11dc5874037835a 0x76c2f980910a1e))) (q (q (w 0x76e2c481d70f32 0x76c313824310d1 0x6b401b802706b2 0x9402b8301005a) (w 0x2f140a0402d816a 0xde0168057004a 0xc8c0a0c5c117a5 0x1b405187ab0b7a)) (q (w 0x228c14c89bd032e 0x5dc2db854310d2 0x191402b85550842 0x7b40f880b5004a) (w 0xdc1ac802d04b2 0x2a4354830480db 0x26fc5948323064e 0x3dd43f387190d62))))))) (q (q (q (q (q (q (w 0x228c43c837f137a 0x168443482bb1152 0xb412c80b50aaa 0x1b402b803706b2) (w 0xb402b8025178a 0x945e28194806f 0xb601b802d00ae 0x361201bc487190d)) (q (w 0xc0402b80251bfe 0xdc1e1406d805a 0xb4c0f881bc806f 0x2d7c5fb80371bf6) (w 0x6f2054c54d1bfe 0xf0c2c78ee703da 0x2d62a68dff09a2 0x37ec16981f11c85))) (q (q (w 0x241dc41958a9a 0x2a405a854d032a 0x946ff806d004e 0x305c016830100ae) (w 0x9602b8025005a 0xb92016c3c10a51 0x2494449405789e6 0x1d7c456406d9152)) (q (w 0x1b5c15e8f448153 0x97407180b593b6 0x1a5c1918dc71e36 0x299c0ff85750af2) (w 0x3dc479f886d10de 0x26f438c830110d6 0x26fc3e68f750de6 0x11aa0cac0250fce)))) (q (q (q (w 0x206420f81ff0642 0x1c6445988ab086e 0x26fc15d8705137a 0x3dd437987e7032a) (w 0x2c4445a8645004a 0x26f438c88b31342 0xeac5954197804a 0xaec1b781ff1ee6)) (q (w 0x3ba477189c8835b 0x2f4c0f581fd0b82 0xa644d480511e36 0x6b445683bf1326) (w 0xdbc1bb837906f6 0xaec0cb82451ea2 0x1eac38c8301032a 0x3dd438286f3137a))) (q (q (w 0xb843f441958cca 0x3c6c26289db0c06 0x27f42bc810501fa 0x21b443782a503fe) (w 0xc044358f711e7e 0x26fc3e68f750de6 0x11a20cbc0250fce 0x22cc45583f30656)) (q (w 0x1c1437989bd0e32 0x1f9c4df8f750d62 0xd640cb8665004a 0x120478241bd832a) (w 0x3d440d68e4d029a 0xd640cb81bd048a 0x1c143798301032a 0x113443241959eea))))) (q (q (q (q (w 0xf14206844500e2 0x7fc4fe8a9d1b8e 0x3dc4436886f10e6 0x1f347ba86f310d6) (w 0x945238a2d0fce 0x11b45604197832a 0x26f438c83011166 0x6f60cb8195004a)) (q (w 0xaec12281ad01a9 0x7fc24b835881ab 0x22ac0de822d06fe 0x65c15d80d5116e) (w 0x1bcc38286b1032a 0x2d620cac0251eea 0xe2c5e94197942e 0xa6450441bd8b86))) (q (q (w 0x46c45941db9166 0x26fc15d89bd0e32 0x70433f411b8fce 0x11c2e08699017e) (w 0x246c3508bd303fa 0xa6402889071e36 0x1bcc4de87ab0e32 0xddc7a882451eea)) (q (w 0xaec1b7837b06f2 0x7b624a8f248383 0x704451420f9b1e 0x155463186450236) (w 0x21a401281950cca 0x22cc47488b68237 0x46e08d8d84832b 0x69425680d70929)))) (q (q (q (w 0x27620d2c52d1e4a 0xde41bd80fd03ee 0xdbc0238e4d1e36 0x228432882451ea2) (w 0x1c1415d817d0de6 0xa641ac80251eea 0x754240884882fb 0xdbc726814d075e)) (q (w 0x5f44598ef71ea2 0x3dd437988690576 0x282a08dc11b004a 0xc044be833105da) (w 0x36e20bec11b004a 0x1eac5e941c181f2 0x1f844de83230716 0x7564d082991352))) (q (q (w 0x36bc5b8858f01ed 0x8b63148edb1dbe 0x90e69c82911169 0x268412182991711) (w 0x1bcc33288690236 0x90e45180251eea 0x91418082991e4d 0x95601288a110d2)) (q (w 0x22e41ec83af1ee5 0x22844218255115a 0x1bcc12181cd06b2 0x9400088691eea) (w 0x1b542a48e288487 0x95636686cf0db2 0x106a148c0fd1a21 0x1714025878f0262)))))) (q (q (q (q (q (w 0x35242d6857f0cf2 0x1cdc3e185490c4a 0x1f1c35481eb0efa 0x291c51687bb1586) (w 0x7f40fb82991236 0x3dd437982451e36 0xcac594837b06f2 0x772098c9bd0e32)) (q (w 0x1f412a89d70c0a 0xde41bd813108b6 0x246c0fb81fd06fa 0xcac14c8f1b1652) (w 0x1c641ac85550cca 0x28b47ba86f3137a 0x229c4508245148e 0x46c121800110d2))) (q (q (w 0x6da098c02518c6 0x3d9450a8465078e 0xa3c72082af0562 0x1ac44758359075e) (w 0xa4429941b79eea 0x228a121c9d70d42 0xc0c59c41318262 0x39041588263076a)) (q (w 0x170421a8d1706ee 0x1c643588a2d1a92 0x26f47ba8a4712ca 0x5f42a188a1048a) (w 0x46c01286650262 0x1a4454411b90d2 0x120c58340699146 0x26c4315852b09ea)))) (q (q (q (w 0x5f60fe830e8263 0x9408d80691141 0x4140be406990d2 0x5f659f856a8237) (w 0x862f98021121d 0x3d0a12ac52d0965 0xa46435838f03fe 0xc04148895b1655)) (q (w 0x1c1419582030cca 0x2c14149828f1eea 0x18440f642918322 0xc040e38893040a) (w 0x224c2168c20838f 0x3ba434c8045038e 0x7ac589814d016e 0x2cac0fe827d19ce))) (q (q (w 0xa444348379061a 0xa3c7ba87050862 0x80c1bb8b050526 0x942a9832b00d2) (w 0x26f438c832b0632 0x860488020808b 0x10c43fe803f03c2 0xa34034832b0fb6)) (q (w 0x2ab434141c7960a 0x7440087f70ff6 0x94180803f0bd2 0x36fc68841ed8862) (w 0x256c43c8ce713ca 0x71c0f688851142 0x2c1401283010a9e 0x28b47ba87050de6))))) (q (q (q (q (w 0x21a41bc8377148e 0xcac10187db008a 0x71c6fe83c2838f 0xddc582828d1c6a) (w 0x11419580690406 0xcac4de87190632 0xf6444f4045914e 0x3c9a0e3c359039a)) (q (w 0x91418081c7075e 0x114450843110d2 0x7dc12141c7804a 0x9aa03ec01300fa) (w 0x17041b78d49055e 0x7b6340867d06ee 0x193426f801f0785 0x9540f686150c5e))) (q (q (w 0x1b4427281dc803f 0xac443c81eb036e 0xdbc14b828f0526 0xcac450835912be) (w 0x162c0be8a3a836f 0x38d459c83c303ea 0x7c0db8377075e 0x1f1c2f183010322)) (q (w 0xcac5238a2d137a 0x7e45082450aaa 0x15cc3df83790c49 0xa342f5873112be) (w 0x259405685c10a92 0x11442068d5d0b56 0x28b44de87c70122 0x20ac4494091948e)))) (q (q (q (w 0xa340a681571bfa 0x178c4af8ec1036e 0x2b62aa832b1142 0xde448d807d1671) (w 0x21e405683af06f6 0x3c400f81d90122 0x71c2aa8869048a 0x403b86650656)) (q (w 0x22841ac81cd0862 0x3dd437987bb1586 0x7e012804500d2 0xaec022c3ad06dd) (w 0x954074407d81e2 0x7e00f88a68123 0x130a056c2b3071d 0xcc41758e0f198e))) (q (q (w 0x2eac2c340e992fa 0x98414980ac81e3 0x1c141018ac50616 0xa3c48140ad9eea) (w 0x367c5624157847e 0x6ce0d98bee82fb 0x154c6c5832102f9 0x10b20dbc5891e9e)) (q (w 0x7843b28c210042 0x3ba44218895007e 0xa046778b130482 0x20c41bc828d04fa) (w 0x7fc0fe80eb0ffe 0x1f6c3e98203158a 0x26f438c8b2b061a 0x3dd438288fd0de6)))))))) (q (q (q (q (q (q (q (w 0x71e012886900d2 0x6b40e4846b1031 0x3dd438286f303fe 0x7f44ec41c98576) (w 0x5640ae8e2106f6 0x22ac1228d2306de 0x3dd438286f30392 0xeac6c8415d8576)) (q (w 0x4146df842b0d32 0x2064718845f110a 0x1bcc0ff81ad0622 0xaec7ba86b10e0a) (w 0x2252082c3290642 0x3ba40888109041e 0x77c03880130396 0x264c0f5891b1672))) (q (q (w 0x5341bb837b0756 0x205c1228d2306de 0x57442181051156 0xc841918329064e) (w 0x1bcc01282bb038e 0x3a400f88691eea 0x7c01283010a9e 0x1a40128301036e)) (q (w 0x55c2484013803e 0x1dd40b2884281d3 0x4c1ac8f750e0a 0xaec02288690576) (w 0x4c01288a110d2 0xbac2618e0e808b 0x153c022897d0662 0x9c00f80250602)))) (q (q (q (w 0x11407b41058026 0x7c00981050b12 0x354434401380d2 0x2b141c48b74803f) (w 0x1f344de8719076e 0xc9c73540458fce 0x1bcc382801e81ab 0x9445080131eea)) (q (w 0xe2414989cc803f 0xedc562830b061e 0x3dd438289bd0e32 0xf1460d8aa681ef) (w 0x4c454410588a6 0x42474388a68213 0x42643489bd0e32 0x34444eb8e310615))) (q (q (w 0x36fc4418eb10106 0xc042f48885020a 0x1f34382801f0a9e 0x55c0ff80690fce) (w 0x21a445b8f730526 0x394c0388f750de6 0x940098f0f1162 0x34443d08cea8107)) (q (w 0x22144418dbf1452 0x20dc0f0803f0042 0x201c041889d1b4a 0x55c729828d052e) (w 0x3c3c4588f7303fe 0x1c1437985e3116e 0x4c5238a2d1eea 0x1a42188869004a))))) (q (q (q (q (w 0x4d411788148043 0x26f438c8c070642 0x7c03481090042 0x7fc150401f90d2) (w 0xb22010c359039a 0x25c023830f1a22 0x3b041d882b919ce 0x14440df81ff1ca6)) (q (w 0x227c04f837f1e06 0x1ac4382891d1152 0xa8201fc2451eea 0x3dcc0ff83af0762) (w 0x11e1ac81cd1162 0x3c0c1d88021113d 0x21a401f804706fe 0x4c7ba86f31142))) (q (q (w 0x323200fc01f004a 0x2c7c2c2402182f6 0x39c08d8c90807f 0x1aa43be80478a92) (w 0x6fc14782931d82 0x28c4548f0306fe 0x15541958869048a 0x1ac43828001003e)) (q (w 0x22841ac80131eea 0x11a041c109004a 0xa3c1498ec10db2 0x6fc03e8ce70762) (w 0x21344fb8f0306fe 0x22840418871117e 0x1c14000801f0aaa 0x940098f750d62)))) (q (q (q (w 0x3522000c10906b2 0x291c51688691bf2 0xc047a785431142 0x400f802500d2) (w 0x4e5f18c088003 0x36a200fc00110b1 0x245446740258046 0x315c1e1404782ce)) (q (w 0xf0a034c1af17ea 0x1f60d78bf51346 0xef2041c48704e5 0x26f462189a90f56) (w 0x7c1d383e2812f 0x28e00089fe803f 0x26a4379837902c5 0x42614c8f750fc2))) (q (q (w 0x446000833d1141 0xde41bd835b0081 0xa643f08da10166 0x212442288410016) (w 0x1047c188928083 0x291c0e28981081a 0x254219888518da 0x1544635801f0752)) (q (w 0x268c679404190d2 0x22145fa840309b2 0x232c19080eb0492 0x3c2444e80711352) (w 0x26043578ef91176 0x10f452387bb04ea 0x31ac2d0801f0752 0x21a402088430aa2)))))) (q (q (q (q (q (w 0x2f0c33684408083 0x313a08dc01f08b2 0x46c45141358b5e 0x5cc29a411b8082) (w 0xb3c2478083148a 0x25402c84230016 0x2efc201415d803e 0x794507416397ea)) (q (w 0x221464185070016 0x3ac413832102c6 0x1a5c4838071100e 0x22ec44e853b119a) (w 0x9d435787191df2 0x25422587bb137a 0x1040ae801f0752 0x10608d88690752))) (q (q (w 0x204a08dc42105fd 0xf44206880b1f06 0x170471285bd010e 0x4245e9823b06ae) (w 0xc844c089df0f56 0x291c4de837906f6 0x43f089a90532 0x19942aa85a10c8a)) (q (w 0x25452c88850236 0x21a084c01f0752 0x424451411b868e 0x4266c2804110d2) (w 0xdc2db84250015 0x153456f8bf715c2 0xea404a80410212 0x3b840f14037803e)))) (q (q (q (w 0x2c020c10b1e42 0x73404a8f1d0213 0x1e641a3891d1ece 0xdc00f83a902bb) (w 0x32643e08e0a806f 0x59603f80791c5e 0x1f8402e89df05c6 0x299c00580b3148e)) (q (w 0xdc32280011ee2 0xea400f80951146 0x10040cc41ad80b2 0xc8403884530786) (w 0x228c14c89a91b0e 0x6b400f8037005a 0x3b8c411402d8cca 0x20ec79b837d0b82))) (q (q (w 0x1f840168a2d06ee 0x36144518037148e 0x11d405c8602805b 0x277c171816501c2) (w 0x219c52387e100ba 0x21bc41d8f7114ce 0xdc00f86450002 0x7ac2bc8a368333)) (q (w 0x6b603c8e2f12ba 0x3b444286911031 0x56469188cb01f6 0xe6a076c01f057e) (w 0x361c171837b035a 0x414c87e11352 0xd8a0accf750de6 0x2b2c0528119042e))))) (q (q (q (q (w 0x22b477b88b30152 0x28b437980ed02b2 0x19145238f750e16 0x66401b83a9003e) (w 0x2572076c665005a 0x277c20c86a91cbe 0x2594171837b03f2 0x2b145448b39148e)) (q (w 0x21044238299048a 0x3b44248845132e 0x7c32286650332 0xb66c2802d006e) (w 0x3b602c8c330015 0x5662a7801f012a 0x1e0a0cccf3318b1 0x6642208ef71596))) (q (q (w 0x21a42a7897d055e 0x6520d6c01f02b2 0x9d40d68f09043e 0xea4000815910d2) (w 0xb6421802d006e 0x21a20acc2e30379 0xdc01685550222 0x33dc6538ec6805b)) (q (w 0xb3c247893c8223 0x65604a80590016 0xc4c6c585651635 0x6b60ca8e05127a) (w 0x9142a28119042d 0x87a08ccf750de6 0x238432841b79e12 0x227c484840d0532)))) (q (q (q (w 0xdc43488a1048a 0xea400f811b1146 0x54a08dc02d0f32 0x291c51688a10a8a) (w 0x2842284153806e 0x35c0b98f210346 0x1645f1800b0216 0xd1c48e81cd012a)) (q (w 0x58417b40a18f32 0x228443480d79126 0x68e08d88a9006e 0x68c0508a2f1145) (w 0x22a40a9889f17ee 0x154c5238a2d0236 0x9141d48d65003e 0xb443480371142))) (q (q (w 0x6540cc8e8a8143 0x22a407680d68237 0x9c04a854f0236 0x73408440d79142) (w 0xb43cc8347123a 0x3b61d4801f012a 0x3b4045816b1361 0xb43cc8347123a)) (q (w 0x28406b83a9003e 0x359401b801f10d2 0xb642183a9005a 0x3c74442807d0015) (w 0x2d744c088070492 0x22745458a471d7a 0xea404a843d1e12 0xb46228c6b0b42))))))) (q (q (q (q (q (q (w 0x21a411e801f0aa2 0x259a01bc55118d6 0x266405283650232 0x277c4508245113e) (w 0x178c3228a47145a 0x7c0168665006e 0xdc450407d90d2 0x29408c8ec08117)) (q (w 0x22c44f819f0143 0x178c3228a47145a 0x21a400f802d0cca 0x34c18f407d80fa) (w 0x84c09281730dba 0x99c1908e7b1066 0x3af47238c071002 0xea404a88b70016))) (q (q (w 0x26f438c8059005a 0x297c6f5408b803e 0xa346c340a59c8e 0x244c2e080710be2) (w 0x1f9c3e685451bd6 0x5c6f940d3848a 0x1afc6738ec11c5e 0x94c723837f19de)) (q (w 0x2c05980d31162 0x254434808b048a 0xdc00f802d0752 0x22c200bc05900fa) (w 0x7c3228f090142 0x22c05285d08117 0x28b443488a1048a 0x5c01685e3148e)))) (q (q (q (w 0x47a00bc07d006e 0x3044622855315be 0x1c44bb40378b12 0x5dc59b801e80fb) (w 0xea40168017006e 0x8f444e408b803e 0xdc045886907c2 0x7c01680170752)) (q (w 0x7c622802c802f 0x153c79983c2806f 0x61c0ca8cc1006e 0xde016801f0752) (w 0x7c62884211571 0x1982045c02d0752 0x1bfc3878499068e 0x3ac0b18453110a))) (q (q (w 0x3c2477c88cb00e2 0x1abc01b83a9012a 0x2212050c01f0f76 0x8bc336827f008e) (w 0xa3c1908e3f0a46 0xdfc7238c07051a 0x3dd435787190142 0xb400087bb137a)) (q (w 0x5c0458869003e 0x862a78020808f 0xb5a045c001036d 0x2284122808b06fe) (w 0x11c01080011eea 0x7c0168017006e 0x18ac646402190d2 0x309c167848f0c1e))))) (q (q (q (q (w 0xde04a80590016 0x362c66084a715dd 0x29642c48187035a 0x305c1d48b37006e) (w 0x5c00f802d0042 0x1fe456a40179086 0x37ac48485c1081a 0xde6a081f28043)) (q (w 0x914010816b1e5e 0x9c44f815d1142 0x247473d8799068e 0x11e5e281d68043) (w 0xea43cc88690042 0x28c00b801f005a 0x400d8838802f 0x34421401b802e))) (q (q (w 0x28c006c0170036 0x8620380ae8037 0xb63e28ab7014d 0x1d9c449846514d5) (w 0x1eec56183cd07fe 0xbbc046408b86b2 0x22c075831f05b2 0x7345008a05005a)) (q (w 0x227c7b3801710f2 0x442c8799068e 0x359a016c00b0aa2 0x3c2c4848893081a) (w 0x19c01688a1048a 0x5c43c80270016 0x1c8451088691ece 0x2ff40a4402d913e)))) (q (q (q (w 0x73401681130062 0x6c42c8799068e 0x734020801f0002 0x21643cc83471ece) (w 0xb600f80010036 0xa22020cdb51085 0x22e14c80171b96 0x53470d806d1085)) (q (w 0x291c38582af11c6 0x1c843a18041081a 0x4b4309404186fe 0x1d9c26f84650cc2) (w 0xf3418f80eb1542 0x22a2036c72111ce 0x1e641ac899d0082 0x1046e586508083))) (q (q (w 0xa6404581f500da 0xd1c3908957005a 0x21e43cc8869113e 0x400d885906b2) (w 0x6a016c017003e 0x3b841e14041923a 0x39941a381cd00db 0x228c016800110b2)) (q (w 0x6c7b38799003e 0x109c632408b8082 0x1de44218a871126 0xa642b985e70b82) (w 0x3ac18e89410ade 0x1eac7b3800b0116 0x1eec3578869137a 0x216473283ed10f2)))))) (q (q (q (q (q (w 0x7c451802d0002 0x9c00b87990082 0x42c036408b8036 0xd1c7b381cd0116) (w 0xb400088591cca 0x1e64020801f1146 0xaac16c406d8036 0x8340898031063e)) (q (w 0x442c81cd000e 0x9140c285708063 0xfb403688a10aa6 0x1c844ab8e650062) (w 0x3d9c020802d004e 0xd1c451801710d2 0x400d88590f32 0x5ac1e14031803e))) (q (q (w 0x1e641a380311cca 0x228c016800110b2 0x28c020801b003e 0x33c06281a08037) (w 0xa344e0855c803f 0x228432885451a92 0x3c7a016c8690036 0xf8c0e28bfd1806)) (q (w 0x5fa018c01b1686 0x1fac6ab81010942 0x224c0b0846f07fe 0x10345f8802d0062) (w 0x74c44f8db5079a 0x19143cc8f6710d2 0x1dac56187450aa2 0x239c5238a2d0f76)))) (q (q (q (w 0x2141f183590e42 0x210c00b800d10f2 0xb65fe8ea8802f 0x3442c8799068e) (w 0xf8c00d80170002 0x1e641a3822e802f 0x6c00b800110b2 0x98a000c3e3001a)) (q (w 0x444702400d8666 0x60518000802f 0x26ac45f401b86aa 0x27a47884031915e) (w 0x217445a88b71a72 0x22e2020c9bd0f8e 0xb2c00040318062 0x22e1c9800080db))) (q (q (w 0x2046c3910001 0x9440004095849e 0x28e48f80008143 0x2052c1830001) (w 0x5e400040a78302 0x3161b68000815f 0x2067c3750001 0x6c12540d38732)) (q (w 0x3b600d82c081af 0x2080c3a30001 0xdc40004109874a 0x44e1b980008217) (w 0x208cc3670001 0xb44000411b86d2 0x4961cb8000823f 0x253a096c3950001))))) (q (q (q (q (w 0x2e7c00041498036 0x576645800082a7 0x20b0cc150001 0x6c5d141639a0e) (w 0x5ce69e800082d7 0x20bbcd430001 0x6c6ee41799602 0x60661f800082ff)) (q (w 0x20c1cbc70001 0x6c1c741859bca 0x5a600d8168830f 0x20cac27b0001) (w 0x2c34000419992aa 0x6861b58000833f 0x20d1cd030001 0x30e400041ad9bbe))) (q (q (w 0x6f600d86a2836f 0x20dfcb470001 0x3a9c00041c59cc2 0x7265a48000838f) (w 0x27ea0e5c01b1931 0x26cc00041d38036 0x77600d8cda83b3 0x20efc01b1a4d)) (q (w 0x16c00041e19826 0x661e800080b7 0x27e20f1c01b058d 0x6c16241ed8036) (w 0x2b600d80ac83f3 0x59207bc01b01ed 0x14b42d9401b8036 0x180a0b2c0d303b2)))) (q (q (q (w 0x3e405c80bb1a32 0x3142868dae8173 0x218c6c185fc840b 0x373c457420d9a32) (w 0x216c4d58862841f 0x85e58288388427 0x380c14f878b0435 0x87e2a28c9a8437)) (q (w 0x3b6211ec2171099 0x1c146db81dd0102 0x84c42f40818206 0x81470241dd90ba) (w 0x18ac534420592fa 0x6e400888ca8427 0x2b22008c7bb0d5e 0x2214449885908de))) (q (q (w 0x90e24d88588483 0x9162478a710309 0x22c445b8d6b1de9 0x2024299424990c6) (w 0x92e3f389470616 0x347414c807d1405 0x216a03ecf7508ba 0x26a45a8832b012e)) (q (w 0x25e39089571e36 0x228c2d086650476 0xa64481889e849f 0x1c844ab823b04a3) (w 0x36da12ac85904a7 0x986424888b1cfa 0x93c1ac885904aa 0x1772127c7e7128e))))))))) (q (q (q (q (q (q (q (q (w 0x93c08d8d8904da 0xa1c4818c548237 0x21fa127c2991e36 0x255c42c824f14e6) (w 0x9562a88b5f0e42 0x1cf471785cb02dd 0x1aa40f580790c2e 0xe241438b511392)) (q (w 0x25c14c8f1b0716 0x228c39089571886 0x5be22e8d1d087a 0x211478281b101b9) (w 0xa1c4818b511392 0x1c844ab82991e36 0x2164130885906b2 0x1f9c4a3816f06b2))) (q (q (w 0x2540f9821504aa 0x77206ec23b0b42 0xc60208031053a 0x228c12489ab113d) (w 0x37439088e70082 0x228a06ec11b0476 0x78c0dc407d80fa 0x25e04b88a28237)) (q (w 0x13220b7c5a10cca 0xa0c208411b8236 0x26a414c805d05c6 0x7cc05982151146) (w 0x310c1bb805b036e 0x1c8422e895702de 0x8220b7c0dd0aa2 0x17040f581e38446)))) (q (q (q (w 0x17746c4825584b2 0x1fc03c80b30d4a 0xddc171805d00b6 0x26f43d58c431352) (w 0x3740b7845d1146 0x227c4b8846882df 0x1c644ab894710b2 0x98e4de87210fce)) (q (w 0x98c44f88c91de9 0x1f9c473894704c2 0x5bc1ac88590e42 0x16e412a8d6e82df) (w 0x170c0f189da84ab 0x95402080310492 0x16c03f80b31c5e 0xa641bb82e312ee))) (q (q (w 0x1eac4738c431352 0x26f43908f7508ba 0x228c0b780dd0aa2 0x95626580ce83c7) (w 0x3c4c02d801f019d 0x33a00fc5b90996 0x9ae1bb8267855e 0x15440e7801f105d)) (q (w 0x39cc446401f839a 0x170c464820884db 0x10412489bd0f56 0x2164130826d003e) (w 0x239c4a381e306b2 0x26f439087e70f8e 0x36e200fc0dd02de 0xa0c06ec05b0166))))) (q (q (q (q (w 0x144128816f8476 0x26a417183770e32 0x3dd44bb807f0fc2 0x26f414c872112ae) (w 0x15645f8801a83c7 0x26f43d5820916ee 0x1c844ab8f1b0532 0x257407d8d288493)) (q (w 0x3c6c124826503d6 0x26a4171872112ae 0x3dd44bb80790fc2 0x221410a816f0532) (w 0x6dc219885703e6 0x78c42d88531406 0x34044bb807100fe 0x199400f86450aa2))) (q (q (w 0x1eec56186af1eea 0x1c844ab8a4713be 0x1f844d482e306ee 0x27cc0bf40fb8532) (w 0x144124c25d03c7 0x211441c81ff1206 0x255c38c85a101f6 0x1f844d482e30e42)) (q (w 0x7a207dc9bd0532 0x36e43c881eb03fe 0x94c02d80b30d4a 0x1c6400f864500a2) (w 0x1f844d482e306ee 0x3dd44bb807900fe 0x1eac14c872112ae 0x2f419a4251937a)))) (q (q (q (w 0x16c46588570476 0x6c05980b901c2 0x25dc1288d1910ba 0x3dd4332801f0c8a) (w 0xb8c1bb8a4713be 0x3ec14c87e11352 0x8ec07180dc8037 0x7fc481895300a2)) (q (w 0x6c4228839108e 0xa641bb82e301f6 0x1c644ab87e11352 0x7ca00dc9bd0e42) (w 0x27cc0e940dd836e 0x36e454440fb84be 0x3841918cef04a3 0x8540818db71a52))) (q (q (w 0x226421981f3110a 0x3b2403f8a03036e 0x255c4a3811b00e2 0x1eec39087e70d5e) (w 0x217c424801f0aa2 0x168400d888b115a 0x3fc1c389da84a7 0x197c10182930172)) (q (w 0x55c24880ad158a 0x277c4ab88e7056e 0x22cc52387210f72 0x22b444582530152) (w 0x199400d884910be 0x7aa00dc01f0c8a 0xe2c056c89519d2 0x274c4588b5f1196)))))) (q (q (q (q (q (w 0x1f8459c8903049e 0x26a4191871900a2 0x26f414c805d00fe 0x5bc127c72112ae) (w 0xddc191805d00fe 0xa643f089a900a2 0x255c4de87190aa2 0x35a0b7c8590e42)) (q (w 0x1a8402482538dca 0x3c6c144838b0712 0x7fc14c87e100a2 0x5bc4228839109e) (w 0x26f4390871912ae 0x564458416f8b42 0x2cc02d425f9156 0x240c136cdb90476))) (q (q (w 0xc8c03f825f03fe 0x26a4028897706ee 0x1c647ba82990fc2 0x1c844ab89bd0f56) (w 0x1c463e8d6284e7 0x17454e82830f72 0x218c68c81dd10ba 0x291c516827310b6)) (q (w 0x9d6227883c84e7 0xf1421f8289081a 0x265c3dc8299153a 0x20e4423884f03fe) (w 0x28b44ab8273108a 0x19140b78a470e42 0xacc191830a82df 0x2a241c5817e84e7)))) (q (q (q (w 0x1a7c71786e719de 0x22645a5840d0d66 0x3b2403f807916be 0x212445d85a10236) (w 0x11213dc72112ae 0x2a4459815701aa 0x251c139827b008b 0x1f9c357895711ce)) (q (w 0x22ec44587bb0e42 0x6c0b7885f115a 0x6e00f86450aa2 0x16c01d80cb1e41) (w 0x8ec19080dd019e 0x15442d08f1b08d2 0x255c4de87191146 0x24743f389470e42))) (q (q (w 0x7fc7b380d30f32 0xaa200fc859113e 0x231c15b83d30af2 0x7c45087b906a6) (w 0x34c0d281ff1126 0x19947b38799113e 0x21641ac8027039a 0x7e52389df1146)) (q (w 0x3c6c157823b04a9 0x1544081895b0622 0x1c844ab885906b2 0x228c42187e7128e) (w 0x1fc4ed88a08077 0xc441448327057a 0x256c6db82731e36 0x21641ac81030532))))) (q (q (q (q (w 0x1f9c4a3872112ae 0xf146788d9a8197 0x1ee414c8a9d0512 0x211c427899703fe) (w 0x7c01d80cb108a 0x291c3908a2d12ae 0x6c451885906b2 0x7e06981a48037)) (q (w 0x6c2a881bf00c1 0x248c15e8e2e81ab 0x1ee206ec8b519de 0x240c06e816f856e) (w 0x9cc39089571ca6 0x276a06ec7e7128e 0x46c05c80ff0526 0x1eec35784c912a6))) (q (q (w 0x1f9c4a38273137e 0x974107849084ab 0x9fc5628a89160a 0x239c2f180dd04aa) (w 0x3763f389bf0e42 0x3fc4ed8e2f0515 0x85418782bd19de 0x7cc1958923160a)) (q (w 0x9cc06e88af1156 0x255c33280771a1e 0xa1e3f389470e42 0xddc544800d076d) (w 0x25942e084351b12 0x26f438c86651bd6 0xa0c13e8976801b 0xa4449a855e8523)))) (q (q (q (w 0x1c844738d191eea 0x3204429429d90b6 0xf1414e8d0112ee 0x217400682910ac6) (w 0xa1c42d8d1910c2 0xa1e39088e71eea 0xddc133c23b04cd 0x265c0ff800d0616)) (q (w 0x213442386771c02 0x251c14388451072 0x3600d80d50fce 0x2cb406ace591a01) (w 0x39ec0f942879086 0x1f8c6f5429d9002 0x240c03a828d053a 0x151407442a19ca6))) (q (q (w 0x1d413f829d158a 0x178c0ff82a104aa 0x1c8447389570c8a 0x1652074c7e7137e) (w 0x205c442829d8696 0xa9673d87fe8543 0x1dc07481f31a4a 0x3a642c8f750cca)) (q (w 0x6c00682871086 0x1e47018ce6801b 0x2c1408d8273061e 0x1eec35788bf0656) (w 0xa1e0ff87e7128e 0x46e3dd86af0235 0xcac18780f905e5 0x7fc2d0811b00fe))))))) (q (q (q (q (q (q (w 0xc3a153c7e7128e 0x9cc5828ce71c06 0x2143f389471db2 0xa9c14342a980f2) (w 0x4a2153c5a1001a 0x1acc71789d919de 0x280c44d8451081a 0x7cc4408273042a)) (q (w 0x1fc0428079054e 0x7fc143811b00e2 0x15440df85a1001a 0x4a63f389470036) (w 0x192c153c3fd007d 0xcac47682150a12 0x22bc45881f30c2e 0x26f438c87c70252))) (q (q (w 0x6c0df800d0bc6 0xa9c32641298aa2 0x1c643e388ed0c96 0xa344da42a78656) (w 0x213433b8217137a 0x6c006812913ba 0x29745228ed88253 0x33a4027864b10ae)) (q (w 0x8044ae85570ab6 0x13406b421790c2 0x17fc23282170516 0x1b9437a80ed0f3a) (w 0x2dc1478cef19ce 0x168426481b912ee 0x1eec3a286af1eea 0x1c844ab89bd0f8e)))) (q (q (q (w 0x1aca05bc7e7137e 0x280c42b8451081a 0x1c403f8d6305e6 0x26f438c8ce3016e) (w 0x20e443188611b06 0x2de006812910b6 0x91c11f82cd0569 0x15143dc81fb056e)) (q (w 0x3d0c39088e7116e 0x3b63f3894703fe 0x151435281fb03d5 0x2e407f8247047e) (w 0x239c2648e530236 0x7fc7a189bf0e42 0x412094c7e7128e 0x39a2082c72111ce))) (q (q (w 0x3fc11082470d4e 0x13244a98e530172 0x7fc2af87e7137e 0xbca10bc72111ce) (w 0x1fc3f389bf0172 0x3b4195830f0252 0x3b60ff87e7128e 0xf14038808507d5)) (q (w 0x83c45a89fd042e 0x1c8447385e301da 0x2c1414982a681db 0x3b445788b10c2e) (w 0x2762094c9bd0bc6 0x259407185c90096 0x254a025ce531bd6 0x12c4ed80151482))))) (q (q (q (q (w 0x17fc7a18573057a 0x7fc77a81fb13fa 0x2134423884f132e 0x239c094884513ba) (w 0x1f9c4df89470e42 0x19bc21d8726802b 0x3040e582df0fb2 0x80400c87b88183)) (q (w 0x13240dc80e70182 0x17fc3eb87bb0d5e 0x239c2bd87e7137e 0x3064de87c70e42) (w 0x30403887bd1ac5 0x34644308d8310ba 0x216c41c820d10c6 0x2dc3f389bf002a))) (q (q (w 0xfe205bc00d0036 0xc84081888517ea 0x251c0ff830b0622 0x88c6db41298fce) (w 0x157c70e83f707aa 0x30720e5c1ff13fa 0x136426d8d81078a 0x3ac081888517ea)) (q (w 0x339c128420f83fe 0x1e403f8699064e 0xaf42d0811b12ae 0x83c18781290566) (w 0x1f9c4a3872111ce 0x3cc150425183fe 0x1eec35784c90a7e 0xa9603a82a48543)))) (q (q (q (w 0x3412881f30542 0x154400d80b7037e 0x254c1468f6084a3 0xddc13642ab908a) (w 0x9cc14b88d11672 0x1c844ab89bd0e32 0x39ec3f887e7128e 0x1cc3f8426d842a)) (q (w 0x7fc1558e7b04da 0x6fc128884503e6 0x1ce00d80b70aa2 0x85e08d8545042d) (w 0x94603881ff0209 0xb7410c89db0095 0x232c1878311017a 0x3bd43dc83f70436))) (q (q (w 0x94443e88830a8a 0x85c03f808500f2 0x239c32285e303fe 0x12e3f389470e42) (w 0x33a40d38be31129 0xe3467781e500d6 0x2b143ff83770712 0x19741908ebd0406)) (q (w 0x6bc27984d91b02 0x3fc0798885102e 0x14fc0dc81f301d6 0x1eec35782a10992) (w 0x10ba035c04b1162 0x35f409f83f105ca 0x16c05580070012 0x9dc69682791bae)))))) (q (q (q (q (q (w 0x11442298aa70be2 0x1ffc0f988890546 0x21403a82a510f6 0x1ae025806b00e2) (w 0x394c110823f01e1 0x41442240ab92a6 0x110c41e40f180e2 0xfdc63380ab01e2)) (q (w 0x265c0ff8ef513fa 0x1ac4228847109e 0x1c843f388e7137e 0x191400685e300e6) (w 0x1fca035c01b016e 0x6fc0f98ebd1cf6 0xb7c1db40739072 0x257430e85ff02d6))) (q (q (w 0x26fc4de871904b2 0x80400186f70fce 0x1f4414689768007 0x1a9c7bb410583e6) (w 0xa2400c83f70442 0x41209fc7b906a6 0x2e4073813f0006 0x19142f184c90372)) (q (w 0x1eec3578f7510c6 0x1f9c4df872112ae 0xe42e8d1910b6 0x416038821f1ac5) (w 0x239c039885d0006 0x1ac42d88390e42 0x6c2a8800d016e 0x361d889528007)))) (q (q (q (w 0x280c22983c50481 0x34038808510f2 0x1f9c4a3830f004e 0x21640ff83590206) (w 0x3872035c89f0006 0x27a42a2832b0432 0x1dc0f940738bc6 0x21e403982511cf6)) (q (w 0x2147178791123a 0xc3c18882bd001a 0xd6442c810303fe 0x1f9c4a3872111ce) (w 0xc00d806b113e 0x9fc04b40039086 0x31a006c6650b42 0x236428e81eb19d2))) (q (q (w 0x383c12e80511136 0x310c4518b051e46 0x2ce411d807d019e 0x26f438c82db001a) (w 0x1fc0ff80030116 0x36e2006c5a10236 0xc4405e8c430532 0x984081877700a2)) (q (w 0x7fc03f800d110a 0x1abc00182db0236 0x255c4de87190f76 0x16843f389470e42) (w 0x22b44d088ae801b 0x3ac2cd400d801a 0x2fd41908659061e 0x6e31b81ef198e))))) (q (q (q (q (w 0x365432d8d050cb9 0x6c4428db70642 0x5843f3894703fe 0x15cc331401b8c6e) (w 0x22b45888209102e 0x340b985c10036 0x26f43d587190006 0x6e0f88d6e801b)) (q (w 0x9ea035c551049d 0x22b43dd86af03fe 0x3400d823b00d6 0x3600182db0aa2) (w 0x3c6a00dc2530d41 0x1f8448383270492 0x21240ff806b8532 0xc16d800d108a))) (q (q (w 0x1c844ab89bd0e32 0xa7a006c8590b42 0x1ee4123807387ee 0x3c6c21e82b51dea) (w 0x228c483832703b6 0x1c640458a0b1a3a 0x1c844738957137a 0xa7c15a407d83fe)) (q (w 0xfdc1238579067e 0x1ee439088e71dea 0xc4451809783fe 0x1e400d40318082) (w 0x3c6c12a825d012e 0x1c643f08907064e 0x7fc3908957137a 0x6c02288ba8037)))) (q (q (q (w 0x7fc03e80310c8a 0x1c84473895705b6 0x97c50588ae8063 0x1f84483832b06ee) (w 0x1c6401888ad0532 0x180a018c9bd0f56 0x276c15e83110176 0xa6478d895301c6)) (q (w 0x265c0ff8ef50af2 0xc44228849108e 0x1c84473895705b6 0xc63f389bf128e) (w 0xa0c1e2845512c9 0x1c844738f3915b2 0x39e43dc404180e2 0x77454e8291081a))) (q (q (w 0x1044308a0b10c6 0x1741bb80711ac6 0x217c68c885d0fc2 0x34018885b1072) (w 0xc3908f751442 0xc60ff8b38801b 0x230a020ca6f0e41 0xd245fe865d1806)) (q (w 0x1a60348884808b 0x21ec09c8a030159 0x7dc4e980710716 0x2a2468086af03fa) (w 0xb6c3dd8b390082 0x1f645888450006 0x3e41848ce90439 0xa04264853f0372)))))))) (q (q (q (q (w 0x1eec357874f03fa 0x24a04bc7e7137e 0xa2c03c8e2f1c06 0x1f9c4ab8947012e) (w 0x339c36c85470e42 0xc16d807d19de 0x132203ec8450b42 0x205c0798a9304fe)) (q (w 0x34001807d008a 0x17540b9407d908a 0x1f6006800300fa 0x25e026824d01ad) (w 0x1f4056cb05115d 0xa4c4de82a6816f 0x178c4588617016e 0x2de03e88af001a))) (q (q (w 0x175469f86150d29 0xcac05b808b0177 0x34001807d115e 0x33c1bb88d080fb) (w 0xc411d8129055e 0x276205bc9bd0e32 0xc16d8129057a 0xa3c149807900fe)) (q (w 0x1f405b85a10236 0x31e1c581e2816f 0x7fc5628a89064e 0x1684143872112ae) (w 0x24e07c80928253 0x4a4149828f13b2 0x46c03f8079016e 0x7fc2d0800305b6)))) (w 0x2de03e87e7128e 0x2b1419480451015 0x253 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936696433977102327948),(1,8486322028005226135667),(6,72544035498893660811845664),(7,53174921293816299727917475598088454154),(8,17594266632199),(9,986398280094212210),(10,41875712501564385193057825532959711264),(11,76473745587107379572523122),(13,38884584281562564253254266693087395871),(14,995415378846400626),(15,626463856462953445856338190451),(16,8006792248282808721550),(17,14161666199),(18,5132066196407472388682942389018738),(19,1761313),(20,1058472920454586482),(21,1139543211708235809),(22,1121528813870055577),(24,56628540211242),(27,9187564032777866510481),(28,1121523862712033394),(29,5111761502371956153742033247166497),(31,37783064406563713448386600),(32,3221569550),(33,26390426804238),(34,9298280541960128372851),(35,136905372786841),(37,343046002966314916616013626080507443019807),(40,1441214006856851488),(42,69823546725036851175825522),(43,1121516718168154259),(44,14698537099),(45,56826228947471803238989939),(46,62124554706958),(47,9335043359741414146080),(48,1139543212647940268),(49,13892935819),(52,76171514199739022776885334),(53,792372903211465852897049493536),(54,12148170866),(57,31737180776745326719721482),(59,139104395567159),(61,76473745551076932749303922),(62,4766935764288168481764548696006688),(64,589416584438462397473152014944244250968095),(65,1121513417150193778),(67,1139547610426048665),(68,7933032280940679905394),(69,16980091061),(70,12685058205),(72,5132046386645912025092207265587314),(73,11437499269896189763603),(74,15772000427),(75,3910907925651341328390),(76,1139543212648259791),(77,9187577556224219463794),(80,15771984011),(81,98415552807026),(82,14698111115),(83,14698111123),(84,8855491124144945102947),(85,2434166483349640330912404716552206),(86,9150620944553017212960),(87,14698127515),(90,4125806661722910745488932868929089597750968326),(91,41875448802989138164951686944372555807),(92,916146359717950851494646571027),(93,76473450479718097949753376),(96,1393961290849892361498300627416598312667832334),(97,7896026205551422775430),(98,12685041819),(99,747753566571217134994999017510),(100,626472622171607642006760382578),(101,70730646769448074797654047),(102,35893496844314223907341769931154948241),(103,103366039781530),(105,16980091037),(106,9335137998005147533343),(107,1342130966025822218),(109,136905573703833),(110,2765620475704093335794492169065336953926582303),(111,59489240974911546821687636308655530022),(112,409845160357314579),(113,517972787932028935),(114,7637663695530825400353),(115,58830448975883),(116,42041886283447103328841237457373757471),(118,343045836812815443501529513104624907976735),(120,5111763977949803382188908650676239),(122,136904835915988),(123,37783137972837786142949408),(125,4021867618219371855882),(128,183),(130,487326225001291229959941519470338859515919),(131,1040451924943102102),(132,159),(133,1466523),(134,3357541635535877136390),(135,9187519004480456212649),(136,76473745551076383328977010),(137,1400987),(139,100061396852759),(140,1548467),(141,3911173644626761605134),(142,9335174024612539990130),(143,12013690994),(144,1040451924875485334),(146,16980091053),(147,963870386419859607),(148,41875732783957967920985411225091571742),(150,12684992669),(151,1139532211961094177),(152,616563963110808357464184045682),(153,121510599188622),(154,71637525817834145519943887),(155,886458763679773548575596142614),(156,1288047087694594070),(157,1040450275608526998),(158,1042420474522404676952757035030),(159,411081039993184872933157981938937529221130),(160,7464513553994379998260925821222956),(161,1040430481513177223),(162,626470506182141617623064789025),(163,527426233476203905599208038538),(164,12684861564),(169,129207382007947),(170,50033080918045),(171,1360145918250639405),(172,7464236255425580095622086169927728),(174,120410080436338),(176,139104932823221),(177,136904365744242),(178,1139531116073803933),(179,1288047087694561294),(180,3320540048901900681222),(182,8892389116447519326322),(183,4575310503067901050918),(184,127243907144467899847467039),(186,981847946591658006),(187,120960977617053),(188,129207314825355),(189,1121520566727778418),(190,1121528813869006880),(191,11143175551486863441958),(192,136903292002418),(193,139103388999794),(194,120960977100914),(195,4575067278447493840924),(196,616566985867926131068355354738),(197,9298240005717674803242),(198,114857251103395483030028348),(199,9335174024062515658866),(201,436943330585811472800078855681969345478671),(202,1085496714423672977),(203,9335174029561348972744),(204,10537361542),(206,311),(207,129207784521867),(208,1139545410597699773),(209,990878789373354017),(210,5131991912145547659635698408038515),(212,1657463217445486696),(213,75263602079690012673384598),(214,16980091048),(217,9335174030109829611634),(219,139103993348269),(220,1288047087694594062),(221,1040455772629680310),(222,4206091864026900660242),(223,132506923581613),(224,50179594204055519082128993680099565574),(225,1040450824827379878),(226,124259243548786),(227,134155116634226),(228,139104597278877),(229,4014621474257271621708025832087259142454239238),(232,113251845398554),(233,1342132619454013450),(234,4612194984565754224672),(235,1121528813869957273),(236,139102919409821),(237,96723216235223459558146080),(239,4206249492763375829023),(240,139104597278901),(244,111234457600773039487164461),(245,222104838832168),(246,4206132396423546994706),(252,130870426294833414276374550),(253,13208413748962376736809),(257,4026990624),(258,9335174021863760420978),(259,2535583483127539239161829783756826),(260,202317723697256),(262,7505115550092952816780514607906870),(263,7261726635149371460279452370722839),(264,968387729607016562),(265,75264487744112722557075570),(267,318542514434572906367846973927593678725134),(271,7261726632733512483762764874866791),(274,76473745650164368942637170),(276,74962256311735307656568946),(278,626472924033776341080682717217),(279,1121528810715684978),(280,35364179619045444489150503),(282,118211728760847),(283,30830486416546749686562822),(284,616566985314505793359047762065),(286,9150404802556759113758),(288,8043744286520898011167),(289,11438098318468906893343),(290,9150571452794127147122),(293,8486213926214160539698),(295,2810220605137840506753078704188082482120491039),(303,61149599552751706422435309837928046640),(304,6288161067935538878933655857324087),(305,9150620988537509388394),(307,103364428193835),(308,127008023109785),(309,93468823625779),(311,5801383212056397883288890477117471),(313,1396179110094872614),(314,7453376405371531542543),(323,5111781275860650132079703943807007),(328,1950082280768929823),(330,614083548195174838264646516872),(333,72544035498893660140527648),(334,1121528812796190873),(335,23576710133417695275835402),(338,75264524637575024002457615),(339,8356662278288595752161862511558688),(340,41210246496357492853045970423842594831),(342,3837386676579871416342),(347,37480943641132247355310118),(353,7708172355278779772847694530707482),(358,16624648679265192862998538),(362,995412629731557490),(377,37783396119155231135227910),(380,9335137998015349358749),(381,96723400707168349325598752),(394,1540279456911376406),(395,1540278906820018198),(397,8634067138824708964486),(407,7895918115859816964126),(411,986406530122432626),(413,76473192202799566863065202),(416,96722773211589328304013344),(417,6288294727676274688678202649796656),(424,1540279456911474710),(428,704545),(432,75259875432023017860251670),(449,7505108117011849831872943969165362),(454,1135033560404377661),(462,131955220021279),(463,9150287688078612226075),(474,175925887434800),(484,13873036977468017672241),(488,2751725593),(491,6490997545790706143291930548224032),(495,1819630175345082400),(503,614091105973728196074280321048),(516,309521583996839002460630941736),(519,9335174026807401980018),(522,12765556771658379026443),(532,1135026417538400280),(537,626472924366146532921159835763),(547,1504245711217672206),(560,378345254753468432),(568,856757880895007686586643243027),(572,626465971935775482002084544626),(575,118211795902578),(580,120410953375858),(582,118211661160562),(583,120410684416114),(585,121510397894811),(600,5132046386646207308121320438808690),(605,8486470661086244921458),(609,9335174019114646044786),(611,1558295504352788506),(612,17594266599438),(614,2066251526631850164238),(628,76473708761182573487120594),(641,68722698223645),(642,16926990841650492131688462),(644,563016481593032760),(665,30790016974870),(670,4243233078744013463607),(671,10551929453568162258958),(672,43432857034774),(678,129208120270962),(680,15436898419),(681,15705333875),(716,626472924144713527747822157938),(718,26599578134303431016497166),(741,563013732679770189),(743,391843406298734606),(755,1657386792527921200),(758,1121528814205984944),(768,1139547611097399374),(771,134704335839346),(772,124808731189362),(774,134155586650226),(775,134154512908402),(777,124258908258418),(783,127007485706326),(787,623997044324473768516387455091),(788,139104933027954),(789,136905641074802),(791,139104664330354),(793,9150643533480057020530),(807,1693419987324829752),(810,1040453024588947570),(815,8855473083357954768918),(823,1711436585663037500),(825,7707625170971705306018316785516572),(827,819742001720664094),(829,1121530463808970784),(838,9187514494833447780466),(843,175929444237344),(844,213856219643910),(847,218254266155014),(850,222652312666118),(851,224851335921670),(854,127008090284239),(855,3514655),(861,3547417),(862,1121515066619011186),(864,3383583),(889,3547439),(893,3383607),(898,3547447),(899,247724370334834713),(902,1040455773166624934),(911,508937546768842766),(912,424),(913,3547457),(922,3318087),(928,9335110968719057592490),(929,3481935),(930,3514703),(937,3383639),(939,3449175),(947,47834259308566),(949,3514715),(954,11437373169657520209951),(955,10551929453568162258970),(960,98416425255046),(963,3948013107173992423450),(972,10604445729),(973,127243907139973097386860582),(974,63779392602162),(975,37783175096029308653264927),(980,1288072926217846806),(982,3481969),(987,9335174018562608398450),(988,517972787932479526),(989,428),(997,3449209),(998,3449191),(1005,3758358545),(1008,7583793184),(1010,1062978720179241074),(1011,420),(1012,63779392733266),(1025,16107307057),(1032,963870386419859479),(1038,75264635322574959376261330),(1042,1116992773615460380),(1045,1139531115671011442),(1061,111834161457776018038775858),(1066,8486186851288941322263),(1082,1697887849535553558),(1091,9335174026812032729202),(1096,113260302041103),(1118,9150666050926558773335),(1124,136354877808745),(1125,17594266632214),(1128,175925887369248),(1129,13873086517063852032056),(1131,1058473471284658290),(1132,14564384921),(1136,13893189647),(1139,3481959),(1141,66527433523256),(1142,1441218405239021600),(1144,11437526317885521584153),(1147,118207567044679),(1150,3547423),(1151,118211392708743),(1155,175929444204576),(1158,13892698183),(1160,4612167953621134778447),(1163,8486470663288824971398),(1166,10604380193),(1169,1396182408629731366),(1176,1017933926738837618),(1177,139104396075240),(1181,1121523864993988761),(1182,1139547609016713330),(1185,116008879734918),(1186,62565896143685233074757654),(1187,3449143),(1193,56628540211214),(1195,3481903),(1196,8523413693780991590534),(1197,15436529703),(1198,3800263490556664102922),(1199,4026990640),(1200,23878351220444054044270614),(1204,30788406132753),(1206,3416445),(1207,563012083009683516),(1208,16644489273),(1210,1139547609419415666),(1213,9335151499467107565724),(1214,1139547610090455154),(1216,3416411),(1217,127008023109774),(1219,8855256894083166822423),(1220,1139547610493419634),(1222,1035947225468428422),(1223,8486484121853924925523),(1227,8633787858466026315806),(1232,66528037232672),(1236,7583760416),(1240,127007821783182),(1244,8523413693780588937350),(1246,413),(1247,3449203),(1249,118211392684167),(1251,126456253825191),(1257,247724370401951767),(1260,1918659564040838266886),(1261,3947837442596651810822),(1262,9298275992726473170974),(1267,1040455772025569414),(1268,1117021357562339383),(1274,136349642858551),(1278,1612345298024710199),(1280,129207784136843),(1281,129207314800782),(1283,12617969311018801094687),(1284,96723216208173269390852128),(1285,9335174029561348718773),(1286,1139543212648317098),(1288,544983388365463574),(1295,995414829023428760),(1296,3481963),(1297,8043748803866770071667),(1301,118211728760971),(1302,3416427),(1305,127007486189710),(1308,1058472919313989746),(1315,416),(1317,128107534688406),(1318,986406529451376754),(1319,626470506182407361891413753970),(1322,11807033199947459985440),(1323,1117025214578606280),(1324,136904701567183),(1326,1504245711217672223),(1328,1080963976328511545),(1334,15201202550773159034905),(1342,124259646742642),(1343,1017933926604423282),(1346,1139547609419292786),(1348,4026925088),(1350,1288072926284996630),(1352,96723400707168341942788128),(1356,1441220603993653277),(1358,13356005721448725102666),(1359,968387729137189002),(1361,136905372786864),(1363,138554640253160),(1364,68722698215453),(1365,1040449725517127830),(1368,65289927304997659861041304),(1373,26297162157928485549760538),(1377,3514711),(1378,3758489632),(1384,1035927973544738838),(1387,124259109585010),(1390,9187464955233519591538),(1393,71032952232058840738758770),(1396,1121530463808970968),(1397,1058473471284396146),(1398,1139547609687761010),(1400,1053936331586150541),(1404,9298276030116244635762),(1405,31435871731116144759070751),(1407,9335137998015349579983),(1410,66524144861216),(1415,136905372827879),(1418,8671010155020405497970),(1419,28723617905),(1420,1053969321029198031),(1422,1139544862251368668),(1423,224858516987944),(1424,13892698187),(1426,26297235985448724523532298),(1428,175929444237368),(1431,8892393559566422835232),(1433,8855491084563197567006),(1435,1135044011470176487),(1438,1771076599854733115406),(1446,225331384385924658206408327174),(1447,1666466567536140370),(1448,1117019163639873575),(1452,9335174029561348980936),(1453,1139543211574140983),(1455,9298240006267967594703),(1456,138554573144173),(1459,1139543212648267957),(1461,118211594018951),(1468,76171477279255116050219122),(1475,8671010164368804855922),(1478,1058472920454709362),(1485,1139534962686836850),(1486,43432857034778),(1499,127008761258150),(1505,9335110967620418527346),(1512,9187564045425672847533),(1515,247724369865023502),(1517,1135039612953878729),(1521,121510733349021),(1528,12618090908207934595091),(1530,16711885015),(1531,1121523315976560841),(1534,16711884953),(1542,1121528813870399704),(1547,1121528814138876018),(1548,136905372410025),(1560,129758144053347),(1562,9187564045425673175154),(1569,1117024661197520928),(1570,1139547611097555151),(1571,120410684850290),(1572,9187537021627811831922),(1576,129207314882767),(1577,8523382164185217736858),(1582,132506990256273),(1585,136355548422176),(1587,13651153627726985224245),(1590,129207784562827),(1593,1058472920723677391),(1595,2213825479221526577166),(1596,1657391190910009447),(1599,36272091640008665385730100),(1600,13893156879),(1604,127004733890631),(1606,1135044011470176468),(1609,139104396075225),(1610,1053962174002225353),(1611,139104396075184),(1622,1121523315305160857),(1627,12618090910408166268950),(1629,9298276030114096889970),(1630,224308023312483),(1633,1396146123604959254),(1636,131951998935070),(1638,17044175241230),(1640,138554572242993),(1641,131955220398129),(1642,13873068568094002561140),(1646,136351656902713),(1649,1441220608355901472),(1650,9150666037732418633760),(1651,26038665265),(1652,1824007878944710662),(1655,27112407089),(1656,113812741644303),(1658,129208120189042),(1659,981904030141407378),(1664,43433930784799),(1668,136351656583200),(1669,10551947455322220896270),(1670,127007821783239),(1672,213860313350159),(1673,1139531116342476954),(1675,1139547610761625714),(1676,8634112154473641828406),(1677,1630433364417462314),(1678,9150666050928169631776),(1684,14943150779228091572246),(1685,85214298890262),(1690,1085466478122467473),(1693,517963990832963606),(1698,53198565936816090390823048),(1699,1121516168547033234),(1705,9150548930945954291766),(1706,136353804386393),(1712,65288783476248604570755208),(1713,927841589400092687),(1718,36271648864101102147436584),(1720,986407080079450226),(1723,129207314800775),(1725,6715326496793754263686),(1729,9150404784419448447030),(1733,1139547610493157490),(1734,986406526230118514),(1737,1139531116678127770),(1741,8486430102296889712670),(1742,1139547611097391311),(1743,136905372786737),(1744,12765664862997775466522),(1745,1035941176207327271),(1748,626472924366146531821647741042),(1749,119860592730187),(1750,113812943544455),(1751,1139547609687883890),(1755,11437373169657520111647),(1756,747734221765796387574675292166),(1758,1139531116543623282),(1761,76171477279255116385763442),(1762,118207768879242),(1765,13825720335),(1768,139104395952301),(1779,127007485730951),(1783,8523413693231168536719),(1786,1040445323175141514),(1787,8892389103251701981326),(1789,8338910223695174844530),(1791,9335174026812368273522),(1793,1751930493697449994),(1794,1139547610090717298),(1796,1040455773166624950),(1799,139102986346675),(1804,1121528813869506649),(1807,132505983983792),(1813,8195009592078595304595239553302568),(1815,222653185146895),(1818,1139527816330846322),(1819,127008023109647),(1821,71032915262005098922950770),(1833,56628540162062),(1836,139104396075057),(1845,7261399777570449922909246547361830),(1846,8117414156033902870561),(1848,234214120738668559),(1849,1116992773749678110),(1850,8523382169133892927602),(1856,75264192528635952915267608),(1857,9187577548526832779416),(1861,76473745587107379573063794),(1866,1966129),(1869,1116992772810154000),(1870,1139547605325471858),(1871,1918659564041710747663),(1872,9335137998015349203089),(1873,9335174016363585175666),(1878,12027736552154121953286),(1879,8596943934656338837640),(1886,2147737617),(1891,1139547609688113266),(1892,1080977170870697999),(1898,1121515066619011189),(1899,9298240005716868702286),(1900,1117005969499996217),(1901,1121530463137374361),(1904,75263491412736369298186390),(1907,8671014676762847412338),(1914,13208386729564038815799),(1917,76473745668169972097417368),(1930,32989040082969),(1932,53198565918797843389309064),(1933,166033839439910),(1948,108203325485551235583762470),(1952,1558295504352813130),(1958,75264524642109967430238414),(1959,1121528813870399670),(1964,136351656050720),(1969,199018786078797),(1971,10604478497),(1978,432),(1983,85214298890254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca478a826b0495 0x202a0b5c0451016 0x3bc19088850706 0xaf4188830b01fa) (w 0x1c46fb883d1a22 0x339c0b5823b1ca6 0xc16d8129051a 0x26fc4a381ff001a)) (q (w 0x3be05b807d0fce 0x39cc4ee83c90479 0x3405b80ef109a 0xc205bc9bd0f8e) (w 0x283464b823b051a 0x342a8807d016e 0x2de374817e80fb 0xb3203ec07d10b1))) (q (q (w 0x132411f824703ee 0x1c844ab80410512 0x38bc5f8806881df 0xc84193838b03d6) (w 0x114c1e28ac51512 0x3bc038808510f6 0x22c43dd8ac305b6 0x20c40f281aa80d3)) (q (w 0x221440b815109e6 0x6e407580f31c06 0x1eec35784c90a7e 0xa040498e2e81fb) (w 0x339c3ff80fd0253 0x540348ebd19de 0x251c006800305b6 0x1f445588450fce)))) (q (q (q (w 0x584099860080d3 0x21443d80ad0267 0x2b616d80ef00e2 0x22bc0a8818711d9) (w 0x13240dc80fd1c06 0xa4c14787ff0252 0x2b475e8cef19ce 0x211445580690cca)) (q (w 0x1abc006800305b6 0x251c4de87190f76 0x2342034c07d0fce 0x72c2a280d704ba) (w 0x1a9c37387370f26 0x24c03f80850d3e 0x12432281ff0bc6 0xc841948e808093))) (q (q (w 0x366c44280ad958a 0x3bd43dc857301e2 0xc44a98049108e 0x1c8447389bd0e32) (w 0x1a40ff87e7128e 0x3be006807d002a 0xb6c0498e71042d 0x7fc3f389470bc6)) (q (w 0xa4c1478e6a81e3 0x191407780f1132e 0x178c00182db002a 0x1f439088e7001a) (w 0x210a00ac06903fe 0x37473940498092 0x33c157830b0092 0x1c6401889530476))))) (q (q (q (q (w 0x251c39088e7137a 0x22c33281ff0fce 0x21470f86008093 0x19144218161042e) (w 0x210a077c28d0bc6 0x199402480ef01ba 0xc03481ff002a 0x257200ac07d001a)) (q (w 0x1324123823f0172 0x1c844ab80410512 0x412024c7e7137e 0x1a642e872111ce) (w 0x191409f828f12b9 0x302077c5e305b6 0x3bc430820d1b06 0x6e402480b901ce))) (q (q (w 0xb6c43180690992 0x1c844ab87bb0d5e 0x20e442d87e7137e 0x1ee2034c85d1a32) (w 0x10341e285ad0522 0x1c46b1845108a6 0x28847ba82db0092 0x346441c885b0e42)) (q (w 0x642b1404990ba 0x2e407386a512ba 0x1eec35784c90372 0x1f9c4df872111ce) (w 0x9fc15b85628173 0xa3c67780b90502 0x217403486650092 0x5442d88391a32)))) (q (q (q (w 0x3403e872111ce 0x224a006c00305b6 0x21e42068a031b42 0x6c4042876b0b7e) (w 0x254c3dd823b00e2 0xd642a8889f0062 0x1260228798802b 0x124739834312bd)) (q (w 0x1c843f38957128e 0x168442c8015108a 0x228200ac003001a 0x1c40428879043e) (w 0x1c84473889f12a6 0x1c4486883c8093 0x7fc4a9853d0f72 0xd640248845108e))) (q (q (w 0x560068859002a 0x251c024c3b11b6d 0xd6444f81ff0fce 0x54421800d10b2) (w 0xbf40d18256802b 0x2d9c70781e1019e 0x7c400a808b0056 0x3200ac00d0006)) (q (w 0x98a01dc0150076 0x383c451812f01b6 0x168400a80cf05e2 0x3401d80030116) (w 0x8ec74a80308077 0x227c00a88590076 0xec065800c8077 0x2a74590883c80d3)))))) (q (q (q (q (q (w 0x211c4cb884f0a7a 0x1c8451088a300d2 0x254c0388359002a 0x3442c803b113e) (w 0x2164024835880d3 0x1a466487e7128e 0x3442c889f03fe 0x24c3524049802a)) (q (w 0x15e40f583d3109a 0x55c3dc82471e72 0x9841318f1b1dea 0x22c44f8a0b03fe) (w 0x255c47389470092 0x5401d87210fce 0xb6c006835910b2 0x367bf80038006))) (q (q (w 0xf7a01dc98f1575 0x20c41c68e2f0326 0x23fc00581990166 0x22541e2803b110a) (w 0x1d43ff8a0308a6 0x168416d800d00e2 0x22c42a88a010bc6 0xc0a68b9d10f6)) (q (w 0xee30b82a6801b 0x3dfc15288af137a 0x22c400681f3042a 0xc2a881bf0bc6) (w 0x270c4a184d8801b 0xbcc402404997ea 0x2aa441a406980ea 0x66470182f319ce)))) (q (q (q (w 0x124143806911fe 0x1e403880111402 0x3e407585a10236 0x12616d814d1196) (w 0x203c17980451101 0x46c5ce80491106 0x3e407980110b42 0x3d62022c14d1196)) (q (w 0x83c1398e0319ce 0x168408d807903fe 0x1f9c4a3872111ce 0x40c44280451196) (w 0xc0a6800d1196 0xc5a006c8430aa2 0x3442c4045826e 0x1441c480fa801b))) (q (q (w 0x22b43f081d5049e 0x26f438c85a11162 0x3445fa84d88093 0x28045af8a230016) (w 0xe2c14c80b680d3 0xa1c62188a31c5e 0x1c844ab85a100d2 0x6e446580f901d6)) (q (w 0x1eec3578777110a 0x36e2034c1ff029a 0x1a5c03ec29900a2 0x1a47648273016f) (w 0x3e403c804903fe 0x154446580110372 0x1eec3578003029a 0x1c844ab89bd0e32))))) (q (q (q (q (w 0x12600687e7128e 0x1a5c14c8051018d 0x213c42481ff04e6 0x1c642d08049108a) (w 0x251c3908957137a 0x3642c800d0fce 0x1262a881131419 0x14419183071b71)) (q (w 0x241c34b829900d3 0x29c54f40b9915a 0x29e2a88a010866 0x228c621827300f9) (w 0x4405c81ff014e 0x1c844ab89bd0e32 0x221407c87e7128e 0x6e403888cb0206))) (q (q (w 0x3402487bb0d5e 0x35a008c003029a 0x1ba478d869704ba 0x446d18ec91c5e) (w 0x255c07c81b900f2 0x1c8446586af0e32 0x2e7402487bb137a 0x342d08003029a)) (q (w 0xa7a006c8591086 0x4677a87b90aee 0x2a44fe80730abd 0x1260ff872111ce) (w 0x21f477a80730f71 0x227c02580ec80e7 0x9cc00d404b801a 0x227c0ff804b0092)))) (q (q (q (w 0x2e7446581b900f2 0x1eec3578003029a 0x6e00687e7128e 0x7ec2ff82bd13b5) (w 0x319c72980ab0c2e 0x1ee41fb87e7137e 0x1c844738ef503fe 0x19dc00c830e8097)) (q (w 0x319c4a380ab0096 0x1ee41fb87e7137e 0x1c844738ef503fe 0x9fc056823c8097) (w 0x366c22288850b5a 0x12c0388453107a 0x213c4cb8a210bc6 0x1c844738ef50ae6))) (q (q (w 0x7fc42387b9078a 0x111413a404b908a 0xa6454e8953081a 0x1ee41e2804b1092) (w 0x211c4cb884f03fe 0x1c84510801b108a 0x4cc074401b801a 0x12e0ff866501ba)) (q (w 0x42039c1ff00e5 0x9cc035401183fe 0x1cc02580490022 0x1c403c889f03fe) (w 0x5344658b9d0372 0x23f437989bd0e32 0x1f9c3e68f750e0a 0x2b1411180b48023))))))) (q (q (q (q (q (q (w 0x26fc071827f160a 0x8fc3f387cd1dea 0x1c140ff827302de 0x6435240499eea) (w 0xcac491830f057a 0xa2414c8cef0156 0x1c1437982730092 0xfdc0b782471eea)) (q (w 0x1ee43f387cd1dea 0x2114423899703fe 0xc00d86650022 0x1f82006c859001a) (w 0x21fc669890700d2 0x1ddc07c88851306 0x21403f80711196 0x1bcc47e89bd0e32))) (q (q (w 0x1c6405b40119eea 0xb747ba86f3137a 0x1fc0498311061e 0x14ca00ccf750e0a) (w 0x1e44ec82b30646 0x6e0fb81b500fe 0x1e7425183f50461 0x2fc5f8853306a2)) (q (w 0x171c2e2801b017a 0x2b0c00c8283128a 0x221445181b50f76 0x3400880711306) (w 0x1e440f481ea8033 0x16c0b288288093 0x34a4059814f10ee 0xddc50580491c5e)))) (q (q (q (w 0x26843f080510646 0x21443f8ce5120e 0x23f44de87ab0e32 0x12e0da814d1eea) (w 0xc8c44b8ce90091 0x1f840288bf7032e 0x22cc0ed89071342 0x1554008804b0032)) (q (w 0x1c6403f8553001a 0xa12008c9bd0f56 0x9cc19389db19de 0x9944a24019861e) (w 0xa041418a890036 0x1bcc03f8e2f0032 0x6e0da8f750e0a 0x79438681a51135))) (q (q (w 0xcac4fa8e9b01a6 0x24c299882503ea 0x6c05e815b029e 0x1c1403a814d036a) (w 0x6e2a98f4f1eea 0x3dd447e87770c3d 0x6e038801b0097 0x220415482811609)) (q (w 0xa041874051810a 0x6d450489e900b7 0x3d3c028804b0036 0x3dd438c87050022) (w 0x1c42a9800d137a 0x1a941398cee8023 0x1c141458289048e 0x1bcc26480ff01f2))))) (q (q (q (q (w 0x241c451401b9eea 0x26f438c801b060e 0x174459401b8992 0x274c144401b8036) (w 0x276416d81f280d3 0x17c42e085ab009e 0x7d413e856b0b1a 0xa4c147828d00ee)) (q (w 0xa2c13989da809f 0x6c0348293009e 0x291c51687050aa6 0x6e437980ff01f2) (w 0x22842648f7511fa 0x2164421800d0022 0x1b0438c83d68023 0x41a00dc1670a82))) (q (q (w 0x34c17c404f9926 0x1c643608d0b1052 0x13c06a83d710ee 0x6c0758103110a) (w 0x13e72c84cc8037 0x44421801b0019 0x22c75081f28037 0x22444408ed90176)) (q (w 0x210c006801b010a 0x1754587801100ee 0x1a200dc00d0022 0x3dd426486f31d2a) (w 0x1f600d884300e7 0x1f2049c5cf1109 0x203a053c84300a2 0x26a41908329010e)))) (q (q (q (w 0x29c03e8ec9010a 0x6e421800d0036 0x11cc5f88ead140d 0x1eac02487351c5e) (w 0x26f419383231586 0x1fc4d487e10f76 0x311404988a30093 0x15543228a59110a)) (q (w 0x10f4421800d0022 0x38dc039407d8036 0x210c006801115fe 0x210c04980a78036) (w 0x1264d080488153 0x342aa80a91146 0x221400d843d1086 0x1c1402d40a9814e))) (q (q (w 0x226c17d839e8157 0x3dd446587231522 0x221408180a90132 0x210c00d807d014e) (w 0x4642c800d0022 0x1dec677854718cd 0xec45c401b99d2 0x340466882990526)) (q (w 0x17fa03ecce5137a 0xa24181823b1862 0x1f842e086690082 0x1bcc0ea82991352) (w 0x21243f389bf1eea 0x442aa8073109e 0x367c0344073801a 0x3dd426486f30133)))))) (q (q (q (q (q (w 0x2f441388340814f 0x75c19080950bae 0x38642fe40a99276 0x25a056c46f196e) (w 0x25e144828b04b6 0x20844fa8509103d 0x3ac083812109be 0x61c1598e2a816b)) (q (w 0x22fc0aa8ce911da 0x6c44d40b7913a 0x220a00dc2930076 0xa4c05a801b016e) (w 0x26fc0dc8069051e 0x3fc35787230de6 0x3dd44de87e701e6 0x16842aa84c90f76))) (q (q (w 0x6e05380930bc6 0x32053c2930075 0x6e03980110036 0x5f2054c5890151) (w 0x1c8c054880b0652 0x33a054c00d1eea 0x17b405780b58b62 0xddc1468823055e)) (q (w 0x3c545628a990a66 0x2de7ba87230652 0x208c05cc19503ad 0x1c8c3ed8a990fe2) (w 0xc8401640bb9eea 0xb605b880b0176 0x2b0c01680ad1081 0x20fc3f389bf0f76)))) (q (q (q (w 0x2a431380990a86 0x213c7ba86f300e6 0xb600d800d0022 0x21344de80a70479) (w 0x6c427802d0133 0x342aa80730bc6 0x22ea00dcdcb0022 0xc8c54c402d80ba)) (q (w 0x380c0b4807399ce 0xf1452e84170826 0x22cc40d84f309b6 0x3e407580690532) (w 0x1c8c3a280ff01e6 0x14fc442802d0372 0x1bcc26487bb0d5e 0xb6008801b1eea))) (q (q (w 0xb6016805d10fd 0x3b244418ed703a9 0x342aa802d010a 0x1f2016c01b0022) (w 0x44006802d0aaa 0xc1c4ed828a805b 0x48444d405d8646 0x80c1c48cef19d2)) (q (w 0x3ac45a881f00ba 0x6e407f80f301f2 0x1a414987bb0d5e 0xec7ba86f30992) (w 0x26f42aa80690526 0x22a47ba86f30992 0x14fc4428f4f0bc6 0x1442a987bb0d5e))))) (q (q (q (q (w 0x44006802d1e9e 0x752016c01b0aa6 0x342aa88491666 0xb4008884f0036) (w 0x178c7a780988077 0x154c00685550076 0xb4008884f0036 0x180c18480968037)) (q (w 0x3824555854308ca 0x40c07f81b9110a 0x1bcc4df80eb01f2 0x3dd43f384c90d5e) (w 0x24a016c5a10f76 0xb601685531c12 0x1c400689830035 0x228c21e80488077))) (q (q (w 0xb42aa803b110a 0x8da016c00d0036 0x90444983f501c2 0x207a024c88502ea) (w 0x150c3f488d90c2e 0x288c214846512b2 0x31cc3568a591556 0x3ac0798103110a)) (q (w 0x2d3c57440518992 0x11bc65b84df181a 0x44028801a80d3 0x1cc2814051801a) (w 0x11bc44e81690d32 0xf144428bf1062e 0x6d46408a030076 0x3dd40258ac30e46)))) (q (q (q (w 0x34008801b0f76 0x14403f807900e2 0x1466fa88048077 0x5a400c82810a05) (w 0x13fc02880b30d4a 0xaf4179401980b2 0x1c1445080190486 0x1c47ba804b0de6)) (q (w 0x132403a807f00f2 0x154c70488850206 0x662a98f4f1152 0x2214081843d0091) (w 0x132400c807f00f2 0x40c008802d0aaa 0xec2a98e09110a 0x2164421800d0036))) (q (q (w 0x46671810c801b 0x26a43f087ab02b1 0x22c5054019937a 0x36080800c8037) (w 0xaf4239884b17e1 0x1340fa81fd02d2 0x372c3d480410512 0x2b0c357810310f2)) (q (w 0x26fc7ba86f30f76 0x13fc016c3590fce 0x344518299039e 0x1040a682668077) (w 0x5246e587a906c2 0x19947b388791126 0xd643dd86af0206 0x15cc0e985e68093)))))))) (q (q (q (q (q (q (q (w 0xf14352856f0dd2 0x57c3b381f503fa 0x11bc23880410512 0x21e44498dcb0f52) (w 0x1dac56186af0206 0x1eac7ba86f30f76 0xa6401d8359137a 0x168400688591146)) (q (w 0x7e057801e8077 0x2c92025c5cb1649 0x1d9c20a84e108ae 0x220c2378d3b08e2) (w 0x1abc44e88bb117e 0x1363dd876b1586 0x7347b3801f0f31 0xb200fc00d004e))) (q (q (w 0x73c42c88a30532 0x61a016c00d09fe 0xacc0fb804104ba 0x36dc14c8b2900e7) (w 0x25c44518dcb0486 0x1c8c0e788590cca 0x1f61ac8f750e0a 0x1ea4238815f0095)) (q (w 0x228c449861709c2 0x9c453824110f2 0x1eec3b58ac30d5e 0x1f9c09e807d009a) (w 0x12e1ac88590206 0x22a443c879f1125 0x228c45082990092 0xb4025800d06b2)))) (q (q (q (w 0xb600688590076 0xee31380b90aa5 0x138c0fb803f0ce5 0x5c44698db709c2) (w 0x22a401d88a712e2 0x15540138f670f32 0x216448e81cf0bc6 0x1c143e387d706b2)) (q (w 0x7c7ba89bd0fce 0x7e016800d09fe 0xf3c5928b4d1e81 0xec27088a68077) (w 0x56c0af876700d2 0x34ec561876b137e 0x1eec3f38ccd08de 0x21e4042801f1126))) (q (q (w 0xd6442c8103005a 0x372c666401f801a 0x341ac88590206 0x40400f8003029a) (w 0xb60578c52803f 0x5dc2428023028d 0x1640e68be30786 0xee3cc8f67123a)) (q (w 0x379c080855313cd 0xb4210803b07b6 0x347b3891d003e 0x12408080028093) (w 0x12e0068f67015e 0x33a026c5b5019d 0x17f2034c095025a 0x6ec2a181f31daa))))) (q (q (q (q (w 0x32b41b082af00d2 0xf1442c87e7137e 0x1a61ac846f0ece 0x1dac6668cf1098d) (w 0x379c4f3407d8f76 0x1f40a680690aa6 0x281c3b384df078a 0x247400f88590206)) (q (w 0x224c23787991ece 0x341ac87bb1586 0x1ca034c1010096 0x90c6db8b290362) (w 0x228c14c832b00fa 0x9043918705078a 0x3d9c0c880271eea 0x40c453889308de))) (q (q (w 0x1182039c35910b2 0xfd427086170b96 0x40c1208d3b00e6 0x247404f843d10b2) (w 0xd6445188a71126 0x340348101004e 0x1f2034c01f0096 0x534039c767078a)) (q (w 0x7c42c80030206 0x12c449846f00d2 0xe080800d06b2 0x8da01dcbdb0075) (w 0x36dc0af815b03fa 0xf141fa832b00fa 0x3dd41208d3b0e0a 0x11bc453843d004e)))) (q (q (q (w 0x15541ac88590206 0x224c00f8799008e 0x40400680030092 0x224c2378072808f) (w 0x54081814d015e 0x3d9c00f835910b2 0x404001800d008e 0x330c40740039086)) (q (w 0x424001400d9b46 0x18243a080ce8007 0x2840bc842702a6 0x13ea00ac1c70016) (w 0x6b475182250042 0x18a44bd808b024a 0x34c05a867e803f 0x28c04e8083003e))) (q (q (w 0x546ff818f0016 0x7e0018629110e 0x8cc78c80530161 0x46477d834d044a) (w 0x240888181127a 0x546ff818f003e 0x260018629110e 0x1c400ac50510b1)) (q (w 0x33c15780a300ca 0x66c19085af0b62 0x34c0e48efb0cfe 0x221c421862903ce) (w 0x37fc0c787991022 0x3bea004c0090006 0x133463b832106ee 0x210c31488911006)))))) (q (q (q (q (q (w 0x3bea00fc0030f32 0x24f448380c50642 0x29438c81111146 0x3a7409c800b0d82) (w 0x210c3148009029a 0x63c4088799003e 0x33a004c0031bfe 0x16bc2d8851b0c12)) (q (w 0x3512010c6290cfe 0x34c0d6806f044a 0x20ac01a8021024a 0x52010c0050006) (w 0x3bec1908879010a 0x1e6440888430c52 0x56001893d055e 0x894019806f1a89))) (q (q (w 0x5409280d3035a 0x37fc0c78811003e 0x1600480050006 0x140888d2b0041) (w 0x204400f8009000e 0x210c6ff8887031e 0x33a002c0030f32 0x1b40c085b10926)) (q (w 0x3b1c0d6834d0cfe 0x221c3148975150a 0x2464980048013 0xc0808dff031e) (w 0x714122804c800b 0x36340bc81230f02 0x560018489149a 0x7e001854d1371)))) (q (q (q (w 0x241c38e87cb19a9 0x185431783c3003e 0xc4518cdd0d02 0x2e340e28122803f) (w 0xddc62140218a9a 0x14001801d003e 0x1400a801f8f32 0xce0148d1c802b)) (q (w 0xc3cc8005002a 0x245c244801e802b 0x5400180211af6 0x1e6400280030066) (w 0x2046b18166802b 0xf1418a875d11fa 0x210c71d89e703ea 0x7e44280030a9a))) (q (q (w 0x1f1c546864f1101 0xc543ae875311fa 0x2bac51c8573078a 0x60c0db81f30416) (w 0x22f42a68843003e 0x5444288111aaa 0x1e640028cdd0006 0x2d9c6e88060802b)) (q (w 0x7600180c9003a 0x7400fc0290041 0x214027401d8006 0x8459788808043) (w 0x744088d551086 0x33743cc80150baa 0x2140064005800a 0x1c6426686fb1ac6))))) (q (q (q (q (w 0x12006c9070532 0x372c26640058202 0x5645188110532 0xb8c3d681410fc9) (w 0x31dc363823b04ba 0xc0428a8d167a 0x214a00ec2990aaa 0x2982010c80f0652)) (q (w 0x210c00a8021003a 0x1e64001801f1022 0x747a68c34803b 0xc00f854d0c8a) (w 0x563cc8014803b 0xf040f9858d15c5 0x15340df8af90c66 0x1aec007880e8067))) (q (q (w 0x1e4042872311fa 0x11941a8859d0eba 0x33746aa80150066 0x210c0028799003a) (w 0xc00f8811110a 0x43c07a8ee6800b 0x210c2a08ce4802b 0x202c1948838803b)) (q (w 0x21644ad8960803f 0xd608d88168067 0xcc042885901e6 0x7e47ba40338b42) (w 0x214c43d80f3008f 0xc0198049901e 0xca401a40339086 0x7c04285a110b2)))) (q (q (q (w 0x143cc80330042 0x2b1414780f6800b 0x160808004803f 0xa6440a8bd710b1) (w 0x21400181b31146 0xd668488a28067 0x1a043178a4f0275 0x5340758d8d0caa)) (q (w 0x80c5ce854106ee 0xc0198cdd006a 0x3a0c3db403590f2 0x77a025c6290b32) (w 0x1362a088530042 0xc01a88851022 0x340443c40358f32 0x21640798814809f))) (q (q (w 0xa0426440538a82 0x214c44180f301ee 0x2a8c66e8053101e 0xa3414c828f1146) (w 0xd43cc8003009e 0x2044001804c806b 0x215438f404d910a 0xb7c4ed400d801a)) (q (w 0x8541018e530496 0x3fc40b881903e6 0x1dc2a080f901e6 0x153c0c1800d1146) (w 0x2140018005006a 0x21643cc803319ba 0xd43cc80030092 0xa4c02e80f6801b))))))) (q (q (q (q (q (q (w 0x3dd468086f3051e 0x3fc42a88211032 0xc2a080f901e6 0x3da019c859010a) (w 0x84024cf150716 0x203c4298da31106 0x14001800d0066 0x1e6402680350f32)) (q (w 0x15247b140059086 0x12006c77b164a 0x1e6a002c1090202 0x256c44f88a71192) (w 0x26a2010c00310b2 0x6445440338652 0x12200cc2991142 0x21644ad88a90652))) (q (q (w 0x197a01ac003102a 0x217a024c9a9130e 0x351c6d4404d9352 0x4045c38023091a) (w 0x2ac2027c0031786 0x404027893d17ea 0x8438e404f8006 0x4040278a55170e)) (q (w 0x1400188a30532 0x167448388488043 0x114c6c580710642 0x1d744c684050e46) (w 0x129c1a8800709f6 0x204444284650222 0x13e26f80030202 0x24f408c81351a2d)))) (q (q (q (w 0x221c0048c51009e 0x1400181011bfe 0x50c4f340098042 0x6dc1e183db176e) (w 0x4042a68b9b15ae 0x124442404f8006 0x7cc1f48b1480a7 0x60c63681b70146)) (q (w 0x13e001854d009e 0x4040048cdd00a5 0x260108005009e 0x292a010ccdd0091) (w 0x295c49984e90046 0x8e0278d9d0baa 0xa344308b510e0d 0xfbc2ea8c97165e))) (q (q (w 0x33742ea8d551086 0x13c0048023188a 0x229a004c0050202 0xc52c810100aa) (w 0x140048b190047 0x11e45b580a28093 0xcec02c84891262 0xc024854f038a)) (q (w 0x2d62024c009000a 0x89c54281c3143e 0x14080804b069a 0x2402480030036) (w 0x77c4d4884880a7 0x14c66e8885009a 0x13600181010092 0x8cc017808f0535))))) (q (q (q (q (w 0x2c7426189c7069a 0x164051819707ba 0x25f4702811f0222 0x49c442801b0c52) (w 0x40402680090a9e 0x840248003000a 0x4040248885009a 0xc314867a8043)) (q (w 0x42c6de402f8042 0x13600183c31056 0x2164029c00303bd 0xcbc42640558202) (w 0x337444280551072 0xbe0808049005e 0x58c0258c190699 0x8402480030202))) (q (q (w 0x26004802f0a9e 0x213453686fb11e1 0x1544058839108a 0x33740178021110a) (w 0x1e6400480490202 0x1c45eb88148013 0x210c08088591306 0x8600288a30532)) (q (w 0x228a017c54d16bd 0xca40ef40198032 0x216444288150006 0xcc42440498202) (w 0x84024880b1072 0x305c59b40218202 0x8600480210006 0x10840ae8d770015)))) (q (q (q (w 0x172019c0590006 0x2401a4049864e 0x860808021006b 0xfa011c0230009) (w 0xf44508820307ee 0x354c43188eb1352 0x2044029880d10c2 0x33740048023110a)) (q (w 0x262aa81010042 0x2aac64a847f09f9 0xf9464084c901d6 0xc0808b870d5a) (w 0x279c56b8d0c8047 0xfe00181010146 0x28e4036822b03e5 0x1c1f48dfb11ae))) (q (q (w 0x1e40074007807e 0x354c38c86b911fa 0x26f47ba84c9101a 0x8c442881103be) (w 0x4040108cdd0012 0x164218003000a 0x3dd456280ab0991 0x40400280348013)) (q (w 0x3e0ce8db6800b 0x1608487990009 0x3dd42a081f910f5 0x1c428240218006) (w 0x142c32e844d0642 0x11a011c2af0c0e 0x13cc73a40358006 0xc2a6817b000a)))))) (q (q (q (q (q (w 0x305c0178014807f 0x4046ff817b007e 0x28a01fc0030a9a 0x1224498802902f2) (w 0x2b5a023c0030a9a 0x72025ca7f0216 0x210c027801d822e 0x72029c047110a)) (q (w 0xc4218053005e 0xf0a00ec047110a 0xc2a6804b02da 0x40401f801d005f) (w 0xfe1e08212803b 0x255c38c832300d5 0x4542768336808f 0x12ec0bc800b1ae2))) (q (q (w 0x12e00280030912 0x14e44281030041 0x2164421801d0096 0xf0a00ec1010066) (w 0x18ac00a80031892 0x56001854d0136 0x18ac00a8bf70785 0x56001854d0136)) (q (w 0x10a019c39d1085 0xfc4518299046a 0x14019800309e6 0xd2019c843002a) (w 0x221442c889f0206 0x26a40ff8046807f 0x211442489bd0e42 0x54019803f1072)))) (q (q (q (w 0x4044518d090b42 0x11e0018c168067 0x12e2d0811b113d 0x1af402580371121) (w 0x14279829d0d1a 0x14c01980470006 0xde42c8033008e 0x3af42eb8c5d0ffd)) (q (w 0x1c4044404b83e6 0x12c0ff811b01be 0x16843f389470f9a 0x13cc35e829d008e) (w 0x12e0198003000a 0x175c62e80350ffd 0xd2c1a4896903e6 0x2214081822f0642))) (q (q (w 0x11c01b80050096 0x210c42c80030066 0x1d0c52e8878806f 0x2bac0fa83110e02) (w 0x10340f982af0b1a 0x13540cf86330c26 0x3ac4f3800b078a 0x6fc5c68029038a)) (q (w 0x21e2014c0030a9a 0xa444281030a82 0xa642c80370066 0xa47048c6d000d) (w 0x74001854d037e 0x7b449140078066 0xa4c44f801d83fe 0x80c4a380f9051e))))) (q (q (q (q (w 0xcac3f38021160a 0x1c42c8003114e 0x3ac1084029806e 0x14453832b0012) (w 0xa401b88590006 0xa601a889e8013 0x210c0038009007d 0xc20740078202)) (q (w 0x21d43274009800a 0x175401586828067 0x2bac6f78eae8057 0x52a01bc0030a9a) (w 0x82c11382950186 0x6dc0c181f3006e 0x15340278cf50452 0x247401381cd000a))) (q (q (w 0x3d9c069802b0012 0x118201bc003000e 0x13843d68c790872 0xcc57d83cb0e02) (w 0x256c46482ad061e 0x40c1958037113e 0xd6442c891d013e 0xac4518009114e)) (q (w 0x210c0038f6701a6 0x1d5c3e680448013 0x2de46e18d608057 0x141148533055e) (w 0x40c0048f67039a 0xc67a885906b2 0xce003801512e2 0x184c6fd80d90199)))) (q (q (q (w 0x15340028b791b86 0xabc29940378006 0x25c4019802f006e 0x9c0e6801519ea) (w 0x40c004891d0006 0x56003885906b2 0xa2437789470055 0xd6443c8dcb079a)) (q (w 0x57404780e48057 0x247400184211406 0x15dc63f402f800e 0x19bc104851f0a42) (w 0xc8c1d680fb0586 0x6c411d8db7064e 0x25b43d5894700f2 0x1f9c4a980310ed6))) (q (q (w 0x224c58b8a47137a 0xc14c802b005e 0x40c00488a90b42 0x227c4ad885906b2) (w 0x263228007002a 0xc11c86bd03e5 0x228c0ca8bfd000a 0x24747b380050012)) (q (w 0x25c40074009800e 0x216400a895b0012 0x404421800706b2 0xc5fe811c800f) (w 0x13dc6234009800a 0x145ad8e051d46 0x2212007c00302c6 0x5607581031b1a))))))))) (q (q (q (q (q (q (w 0x2d8445481d51145 0x191400480188057 0x2459b40198aaa 0xf7401140098032) (w 0x65c05184f7163a 0xc314800500b2 0x381410280150042 0x662a7800312fa)) (q (w 0x122402b85350635 0xc0bd800515ba 0x22b41c686968043 0x40c4de80350e32) (w 0x642a78021110a 0x5401440198012 0x240018019015e 0x640078c8c8033))) (q (q (w 0xc004854f02f6 0x62469a4009800e 0x162401c8aa303ca 0x36ba007c0050006) (w 0x216200cc0d30a5a 0x40c29940098012 0x207449e8885055e 0x163c1e18a7d0952)) (q (w 0x2ff404389890642 0x18a476d81f315da 0xac00180050036 0x7ca00dc555000e) (w 0xe431480771db6 0x2a9c00280030b12 0x6e003801b0b12 0x5c279802500f5)))) (q (q (q (w 0xc4be8e05023e 0x70401a4017800a 0x255c03f825f03fe 0x10c19383230f56) (w 0x26a43f089bd0e42 0x153c00b88a30532 0x1c004801b0c8a 0x47c2798cf6802f)) (q (w 0x1dc4be8e051d46 0x860018163000a 0xc9c1918e9f0091 0x55c00f80f901fe) (w 0x228444f895b006a 0x8439089571152 0x1c2a78003002e 0x210c42c80090036))) (q (q (w 0x5e42c8c630013 0x4646c984b11a25 0x6e00184890216 0x183c0d08a4f1ce9) (w 0xc244801b1b7a 0x21e4519804c8037 0x40c2a084c900e2 0x6e00b801b110a)) (q (w 0x220476c805b1609 0x1f9c4a385410992 0x17c47b8446803f 0x25c443c8dcb1b56) (w 0x7c07588a1114e 0x1c00487210e86 0x86001801b0caa 0x8601082690009))))) (q (q (q (q (w 0x3a6c44d809104dd 0x1eec0ef86af0656 0x7c03a80770006 0x8444281030992) (w 0x216400b80090036 0x540a681d0802f 0x9a40048003003e 0xb540c24015800a)) (q (w 0x1444d8811f091e 0x77a00dc0590006 0x1d400f801b0656 0x221408184c900e2) (w 0x21640048003002a 0x21e40088206802b 0x2c1445488a11126 0x1c6400f80ff114e))) (q (q (w 0x540018009137a 0x4625e8007002e 0x2c47f8ebd0ff9 0x28ac6e28aab091a) (w 0x1400886ad09da 0x25c40ef40118006 0x240018011110a 0x16c264401190b2)) (q (w 0x251c001801c802b 0xa4c00a80f9113e 0xcac58288ed051e 0x251c4de8719114e) (w 0x216400480110fce 0x3a2a004c1011086 0x34c71a822d0a9e 0x9c00280030032)))) (q (q (q (w 0x26c41908ee08023 0x47c3ba80e50256 0x2f42994015855e 0x7dc6b681690646) (w 0xa2411f824703fa 0x21e46e587a90082 0x1abc39089570206 0x102a00bc3590f76)) (q (w 0x11240098bfd007a 0xb40988de70016 0x15cc1fd801700b2 0x3c45181a90532) (w 0x64448e80050aaa 0x444de87ab0c8a 0x1c45080031ece 0x4e27f800910b2))) (q (q (w 0x183464686150319 0x5ec6db82af075a 0x4c2a7895b15a2 0x22a44de87d70206) (w 0x3d9c00887e7128e 0xd6442c80070006 0x91c59240138012 0x2444238845714ba)) (q (w 0x228443c8dab0316 0x1d5c52389811152 0x1abc39087430fce 0x228c44983590f76) (w 0x147c1bb896e802f 0x3d8c11d8461019e 0x38bc14440198b52 0x37ec3bd81f50166)))))) (q (q (q (q (q (w 0x642a185490ad6 0x155439089570006 0x10f46f38199002a 0xa642b983fb002e) (w 0x3c4518b610352 0x27c01381cd000a 0x22a44de87ab123a 0x251c5238a2d1142)) (q (w 0xc7b380110fce 0x224c1ac8859000e 0x6f2007c0090026 0xb741938dfb0166) (w 0x2b440ab8db7055e 0x3c2a7889f12b6 0x1c844a389570026 0x228401381030fce))) (q (q (w 0x241ac8859000e 0x10b2007c8430006 0x19c005882b1b5a 0x14b40ec81851cda) (w 0x2bc48e800701a6 0x4600180091ece 0x102458f8cbd1ec5 0x228c5b082991652)) (q (w 0x291c51688a10006 0x22a400389bd0e32 0x216400788a70656 0x39c6448a5c8027) (w 0x1ea405e8169082e 0x21e200ac7210e86 0x256c00980150076 0x7d40fe81f703fe)))) (q (q (q (w 0x4419582431b6e 0x3d9c0c888a109fe 0x251c081800f114e 0x1c3dd86af0fce) (w 0x46004835910b2 0x10420688e11b55 0x61c132823f0b56 0x1c6414c8b2905be)) (q (w 0x5144514015937a 0x36dc0fb895b002a 0x2284332832b0486 0xc7b38191123a) (w 0x291c516800f114e 0x216400387e7128e 0x56008800906b2 0x29740af8ce90019))) (q (q (w 0x36ac3c3891108e2 0x22841ac800310f2 0x1d5c5238a2d1302 0x1abc39087430fce) (w 0x2444980070f76 0x18c000800a801b 0x600280cf15e2 0x150c2c68d1b0be9)) (q (w 0x32ec0f9828d04fa 0xddc096808d076a 0x346f381990002 0x7dc0ff895b0026) (w 0x90c6db82af03fa 0x4400a88a90656 0x1f9c5168719128e 0x3d9c0e68a47137a))))) (q (w 0x1c48e88a10006 0x3c453835910b2 0x42408088430012 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h102 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z936 23),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,(R u23 Z1135 23),Z2094,(R (R Z3226 u125 125) u128 128)⟩,⟨Z530,Z1341,Z2281,Z3577⟩,⟨Z663,Z1507,Z2665,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),Z1892,Z2978⟩,⟨⟨Z380,(R (R Z4136 u48 48) u112 112),Z380,Z380⟩,(R u32 Z1200 32),(R u34 Z2128 34),Z3323⟩,⟨Z558,Z1394,Z2337,Z3618⟩,⟨Z718,(R Z1548 u96 96),Z2700,Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3971,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R u40 Z1962 40),(R Z3016 u114 114)⟩,⟨(R u1 Z426 1),(R Z1256 u17 17),Z2174,Z3460⟩,⟨Z612,Z1424,(R u63 Z2402 63),Z3683⟩,⟨(R u95 Z756 95),(R u98 Z1736 98),Z2753,Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R (R u40 Z2033 40) u48 48),(R (R Z3122 u123 123) u128 128)⟩,⟨Z497,(R u18 Z1297 18),Z2226,Z3500⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3726⟩,⟨Z805,Z1781,(R (R Z2805 u102 102) u114 114),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u98 Z1841 98),Z2958⟩,⟨⟨Z328,Z4119,Z328,Z328⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2102,(R u63 Z3235 63)⟩,⟨Z539,Z1355,(R Z2302 u61 61),Z3589⟩,⟨Z667,(R u32 Z1513 32),Z2678,Z3792⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R (R Z1899 u97 97) u102 102),Z2992⟩,⟨⟨(R Z401 u104 104),(R (R Z4140 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2148 98),Z3328⟩,⟨Z563,(R u32 Z1400 32),Z2361,Z3633⟩,⟨Z722,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2722 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z1997,(R Z3092 u59 59)⟩,⟨(R u65 Z443 65),Z1267,(R Z2193 u59 59),Z3465⟩,⟨Z616,Z1436,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3691⟩,⟨(R u95 Z767 95),Z1752,Z2762,Z3859⟩⟩,⟨⟨⟨Z276,(R (R Z4056 u48 48) u112 112),Z276,Z276⟩,(R u82 Z1103 82),Z2067,Z3195⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R Z2249 u48 48),Z3524⟩,⟨Z643,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3738⟩,⟨(R u18 Z890 18),Z1791,Z2898,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z965 u81 81) u87 87),Z1860,(R Z2963 u125 125)⟩,⟨⟨Z335,Z4123,Z335,Z335⟩,(R u23 Z1186 23),(R Z2111 u97 97),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),Z2320,Z3595⟩,⟨Z671,Z1532,Z2682,Z3799⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,(R u82 Z1009 82),(R u40 (R u34 Z1906 34) 40),Z2998⟩,⟨⟨(R Z405 u104 104),Z4157,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1236,(R u98 Z2157 98),Z3339⟩,⟨Z588,(R u32 Z1406 32),(R (R Z2376 u102 102) u112 112),Z3642⟩,⟨Z726,(R u32 Z1623 32),Z2733,Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3111⟩,⟨(R u65 Z450 65),Z1280,Z2200,Z3473⟩,⟨Z620,(R Z1443 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3706⟩,⟨Z782,Z1765,(R Z2778 u50 50),Z3864⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,(R u82 Z1114 82),Z2077,(R Z3200 u61 61)⟩,⟨Z517,(R u82 Z1323 82),Z2258,Z3540⟩,⟨Z650,(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3747⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1872,Z2968⟩,⟨⟨(R Z349 u87 87),Z4129,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u32 (R u23 Z1191 23) 32),Z2117,Z3317⟩,⟨Z551,(R u95 Z1373 95),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z706,Z1536,Z2693,Z3805⟩⟩,⟨⟨⟨Z176,Z3964,Z176,Z176⟩,Z1021,(R u40 (R u34 Z1917 34) 40),Z3007⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u98 Z2163 98),Z3432⟩,⟨Z597,(R u32 Z1413 32),(R u63 Z2396 63),Z3661⟩,⟨(R Z748 u31 31),(R u32 (R Z1630 u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4041 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u40 Z2017 40),(R (R Z3118 u123 123) u128 128)⟩,⟨Z488,(R Z1286 u81 81),(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨Z630,Z1453,Z2604,Z3721⟩,⟨(R u32 Z791 32),Z1777,Z2788,Z3874⟩⟩,⟨⟨⟨(R u23 Z314 23),(R (R Z4105 u48 48) u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1121 82),(R Z2088 u33 33),Z3222⟩,⟨Z524,(R u82 Z1331 82),(R Z2270 u112 112),Z3560⟩,⟨Z654,(R u32 Z1501 32),Z2654,Z3771⟩,⟨(R u23 Z924 23),(R u40 (R u34 Z1810 34) 40),Z2922,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3914,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z937,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u23 Z319 23),Z4113,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1141 23),Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨Z531,Z1343,(R Z2297 u61 61),Z3578⟩,⟨Z664,Z1509,(R Z2670 u50 50),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),Z1893,(R Z2989 u50 50)⟩,⟨⟨Z382,(R (R Z4137 u48 48) u112 112),Z382,Z382⟩,Z1224,(R u34 Z2131 34),Z3324⟩,⟨Z559,(R u32 Z1395 32),Z2339,Z3619⟩,⟨Z719,(R u127 (R u95 Z1592 95) 127),Z2710,Z3813⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3972 u48 48) u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1037 23),(R u40 Z1965 40),(R Z3017 u114 114)⟩,⟨(R u65 Z434 65),(R Z1259 u17 17),Z2179,Z3462⟩,⟨Z613,Z1428,Z2488,Z3684⟩,⟨(R u95 Z758 95),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2755,Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R (R u40 Z2037 40) u48 48),(R Z3123 u128 128)⟩,⟨Z498,(R u18 Z1299 18),Z2231,Z3505⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨Z808,Z1782,Z2859,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3919,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z953,(R Z1850 u104 104),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2103,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2307,Z3591⟩,⟨Z668,(R u32 Z1515 32),Z2679,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R (R Z1900 u97 97) u102 102),Z2994⟩,⟨⟨(R Z402 u104 104),Z4153,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1232 u87 87) u96 96),(R u98 Z2151 98),Z3333⟩,⟨Z564,(R u32 Z1401 32),Z2362,Z3635⟩,⟨Z723,(R u32 Z1617 32),(R (R Z2724 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1048 u17 17),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3093 u59 59)⟩,⟨(R u65 Z446 65),Z1268,(R Z2195 u59 59),Z3467⟩,⟨Z617,Z1440,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3696⟩,⟨(R Z772 u111 111),Z1754,Z2767,Z3860⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u82 Z1107 82),Z2070,Z3196⟩,⟨Z512,(R u82 Z1316 82),Z2252,Z3536⟩,⟨Z645,(R u95 Z1476 95),(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z966 u81 81) u87 87),Z1866,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z341,(R (R Z4124 u48 48) u112 112),Z341,Z341⟩,(R u32 (R u23 Z1187 23) 32),(R Z2112 u97 97),(R u63 Z3269 63)⟩,⟨Z546,(R u95 Z1368 95),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z695,Z1533,Z2690,Z3800⟩⟩,⟨⟨⟨Z173,Z3956,Z173,Z173⟩,(R u82 Z1010 82),(R u34 Z1910 34),Z3001⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,Z1239,(R u98 Z2158 98),Z3341⟩,⟨Z590,(R u32 Z1407 32),(R (R Z2377 u102 102) u112 112),Z3644⟩,⟨Z729,(R u32 Z1624 32),Z2736,Z3835⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1070 u81 81) u87 87),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3112⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),Z2205,Z3488⟩,⟨Z621,(R Z1445 u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3716⟩,⟨(R u32 Z783 32),Z1766,(R Z2779 u50 50),Z3866⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4064,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1115 82),Z2080,(R Z3201 u61 61)⟩,⟨Z518,(R u82 Z1325 82),Z2259,Z3543⟩,⟨Z651,(R u95 Z1487 95),Z2647,Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1799,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R Z1874 u33 33),Z2969⟩,⟨⟨(R Z350 u87 87),Z4131,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u23 Z1192 23),(R u34 Z2119 34),Z3318⟩,⟨Z554,(R u95 Z1379 95),(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨Z712,Z1545,(R Z2696 u114 114),Z3806⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z1023,(R u34 Z1922 34),Z3010⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,Z2166,Z3439⟩,⟨Z599,Z1414,(R u63 Z2398 63),Z3665⟩,⟨(R Z749 u31 31),(R u32 (R Z1631 u31 31) 32),(R Z2749 u119 119),Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u40 Z2021 40),(R (R Z3119 u123 123) u128 128)⟩,⟨Z489,Z1288,(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨Z631,Z1455,Z2610,Z3722⟩,⟨(R u32 Z794 32),Z1778,Z2794,Z3875⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,Z1126,(R Z2089 u33 33),Z3223⟩,⟨Z525,(R u82 Z1332 82),(R Z2271 u112 112),Z3572⟩,⟨Z657,(R u32 Z1502 32),Z2655,Z3773⟩,⟨Z926,(R u40 (R u34 Z1811 34) 40),Z2932,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u17 17),(R u98 Z1839 98),Z2946⟩,⟨⟨(R u23 Z320 23),(R (R Z4115 u48 48) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2097,(R Z3228 u125 125)⟩,⟨Z532,Z1344,(R Z2299 u61 61),Z3579⟩,⟨Z665,Z1510,(R Z2671 u50 50),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z1894,(R Z2990 u50 50)⟩,⟨⟨Z385,(R (R Z4138 u48 48) u112 112),Z385,Z385⟩,Z1227,(R u34 Z2134 34),Z3325⟩,⟨Z560,Z1398,(R Z2351 u48 48),Z3620⟩,⟨Z720,(R u127 (R u95 Z1595 95) 127),Z2719,Z3816⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,(R u23 Z1038 23),Z1971,Z3071⟩,⟨(R u65 Z440 65),(R Z1260 u17 17),Z2185,Z3463⟩,⟨Z614,Z1429,Z2499,Z3686⟩,⟨(R u95 Z762 95),Z1746,Z2756,Z3854⟩⟩,⟨⟨⟨Z244,Z4053,Z244,Z244⟩,(R u18 Z1094 18),Z2064,Z3177⟩,⟨(R Z506 u66 66),(R u18 Z1303 18),Z2233,Z3517⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),Z2623,Z3735⟩,⟨Z814,Z1789,Z2872,Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z963,Z1852,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z331,Z4121,Z331,Z331⟩,Z1182,Z2106,(R u63 Z3265 63)⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2309,Z3593⟩,⟨Z669,(R u32 Z1516 32),Z2680,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R (R Z1901 u97 97) u102 102),Z2995⟩,⟨⟨(R Z403 u104 104),Z4154,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1233 u87 87) u96 96),(R u98 Z2152 98),Z3335⟩,⟨Z565,Z1403,Z2365,Z3639⟩,⟨Z724,(R u32 Z1618 32),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R (R Z2006 u104 104) u111 111),(R Z3094 u59 59)⟩,⟨(R u65 Z447 65),Z1271,(R Z2196 u59 59),Z3469⟩,⟨Z618,(R Z1441 u96 96),Z2525,Z3697⟩,⟨Z777,Z1763,Z2768,Z3861⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4060,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u82 Z1109 82),Z2074,(R Z3198 u61 61)⟩,⟨Z513,(R u82 Z1319 82),Z2253,Z3538⟩,⟨Z646,Z1479,(R Z2643 u119 119),Z3742⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3931 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1867,Z2965⟩,⟨⟨Z344,Z4127,Z344,Z344⟩,(R u23 Z1189 23),(R Z2114 u97 97),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z547,Z1370,(R Z2324 u111 111),Z3602⟩,⟨Z701,Z1534,Z2691,Z3801⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,(R u82 Z1011 82),(R u34 Z1911 34),Z3003⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,(R u98 Z2160 98),Z3384⟩,⟨Z593,(R u32 Z1411 32),(R (R Z2381 u102 102) u112 112),Z3649⟩,⟨Z735,(R u32 (R Z1628 u31 31) 32),Z2745,Z3837⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4039,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1071 u81 81) u87 87),(R (R Z2010 u111 111) u119 119),Z3113⟩,⟨Z455,(R Z1283 u81 81),Z2211,Z3489⟩,⟨Z622,Z1447,Z2594,Z3718⟩,⟨(R u32 Z785 32),(R Z1768 u33 33),Z2781,Z3868⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4103,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1119 82),Z2083,Z3220⟩,⟨Z519,(R u82 Z1328 82),Z2265,Z3553⟩,⟨Z652,(R Z1498 u125 125),Z2652,Z3763⟩,⟨Z917,(R u34 Z1801 34),(R (R Z2911 u104 104) u128 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R Z1875 u33 33),Z2972⟩,⟨⟨(R Z352 u87 87),Z4132,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u32 Z1197 32),(R u34 Z2122 34),Z3319⟩,⟨Z556,(R u95 Z1384 95),Z2329,Z3616⟩,⟨Z715,Z1546,(R Z2697 u114 114),Z3808⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,(R u23 Z1025 23),Z1958,(R Z3013 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2170,Z3445⟩,⟨Z600,Z1418,(R u63 Z2399 63),Z3670⟩,⟨(R Z750 u31 31),(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),Z3845⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u40 Z2027 40),(R (R Z3120 u123 123) u128 128)⟩,⟨Z491,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z632,Z1464,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨(R Z799 u48 48),Z1779,(R (R Z2802 u102 102) u114 114),Z3876⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4109,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1130 23),Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨Z528,(R u82 Z1334 82),(R Z2275 u112 112),Z3574⟩,⟨Z659,(R u32 Z1503 32),Z2656,Z3774⟩,⟨(R u23 Z934 23),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),(R (R Z3909 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u98 Z1840 98),Z2948⟩,⟨⟨Z322,Z4118,Z322,Z322⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2100,(R Z3229 u128 128)⟩,⟨Z534,Z1349,(R Z2300 u61 61),Z3582⟩,⟨Z666,(R u32 Z1512 32),(R Z2673 u50 50),Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1898,(R Z2991 u50 50)⟩,⟨⟨Z400,(R (R Z4139 u48 48) u112 112),Z400,Z400⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2145 98),Z3327⟩,⟨Z561,(R u32 Z1399 32),(R Z2355 u48 48),Z3632⟩,⟨Z721,(R u127 (R u95 Z1598 95) 127),(R (R Z2721 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1039 23),(R Z1984 u55 55),Z3086⟩,⟨(R u65 Z441 65),Z1265,(R Z2191 u59 59),Z3464⟩,⟨Z615,Z1430,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3690⟩,⟨(R u95 Z764 95),Z1751,Z2757,Z3858⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u18 Z1095 18),Z2065,Z3194⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),(R Z2245 u48 48),Z3521⟩,⟨Z639,(R u95 Z1474 95),Z2630,Z3737⟩,⟨(R (R Z826 u96 96) u112 112),Z1790,(R Z2881 u55 55),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z964 u81 81) u87 87),Z1854,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,(R u32 (R u23 Z1184 23) 32),Z2109,(R u63 Z3266 63)⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2311,Z3594⟩,⟨Z670,Z1525,Z2681,Z3795⟩⟩,⟨⟨⟨Z139,(R (R Z3952 u48 48) u112 112),Z139,Z139⟩,(R u82 Z1008 82),(R (R Z1903 u97 97) u102 102),Z2997⟩,⟨⟨(R Z404 u104 104),Z4156,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1235,(R u98 Z2154 98),Z3337⟩,⟨Z584,Z1404,Z2374,Z3641⟩,⟨Z725,(R u32 Z1620 32),Z2732,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3980,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R (R Z2007 u104 104) u119 119),(R Z3096 u59 59)⟩,⟨(R u65 Z449 65),Z1277,Z2198,Z3471⟩,⟨Z619,(R Z1442 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3704⟩,⟨(R u32 Z780 32),Z1764,(R Z2776 u50 50),Z3863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4061,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u82 Z1113 82),Z2076,(R Z3199 u61 61)⟩,⟨Z515,(R u82 Z1322 82),Z2257,Z3539⟩,⟨Z648,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R (R Z2908 u104 104) u119 119),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1868,Z2966⟩,⟨⟨(R Z347 u87 87),Z4128,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 (R u23 Z1190 23) 32),(R Z2115 u97 97),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z548,(R u95 Z1372 95),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z702,Z1535,Z2692,Z3803⟩⟩,⟨⟨⟨Z175,Z3960,Z175,Z175⟩,(R u82 Z1012 82),(R u40 (R u34 Z1916 34) 40),Z3004⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1245,(R u98 Z2161 98),Z3427⟩,⟨Z594,(R u32 Z1412 32),(R u63 Z2394 63),Z3651⟩,⟨(R Z747 u31 31),(R u32 (R Z1629 u31 31) 32),(R (R Z2747 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1072 u81 81) u87 87),(R u40 Z2014 40),Z3117⟩,⟨Z486,(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z628,Z1452,Z2598,Z3719⟩,⟨(R u32 Z789 32),(R Z1769 u33 33),Z2783,Z3873⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4104,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1120 82),(R Z2086 u33 33),Z3221⟩,⟨Z522,(R u82 Z1329 82),Z2269,Z3559⟩,⟨Z653,Z1500,Z2653,Z3765⟩,⟨(R u23 Z922 23),(R u34 Z1802 34),Z2912,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R Z1877 u33 33),Z2977⟩,⟨⟨Z353,(R (R Z4135 u48 48) u112 112),Z353,Z353⟩,(R u32 Z1199 32),(R u34 Z2125 34),Z3321⟩,⟨Z557,(R Z1391 u123 123),Z2335,Z3617⟩,⟨Z716,(R Z1547 u96 96),(R Z2699 u114 114),Z3809⟩⟩,⟨⟨⟨Z186,Z3970,Z186,Z186⟩,(R u23 Z1027 23),(R u40 Z1959 40),(R Z3015 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4167,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,Z2172,Z3452⟩,⟨Z609,Z1423,(R u63 Z2401 63),Z3680⟩,⟨(R u95 Z753 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u40 Z2030 40),(R Z3121 u123 123)⟩,⟨Z492,(R u18 Z1293 18),Z2223,Z3498⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3725⟩,⟨Z804,Z1780,(R (R Z2804 u102 102) u114 114),Z3879⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4110,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1132 23),Z2093,(R (R Z3225 u125 125) u128 128)⟩,⟨Z529,Z1337,Z2276,Z3575⟩,⟨Z660,(R u32 Z1504 32),Z2664,Z3784⟩,⟨(R u23 Z935 23),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
