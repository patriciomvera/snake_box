import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155659) (lf 1450033) (lf 12691900403601495457816) (lf 3211601)) (node (lf 113811198828687) (lf 12416639143) (lf 16175145191) (lf 3383707)) (node (lf 1269787) (lf 175925887434784) (lf 1666395090623021106) (lf 10604027934)) (node (lf 1466531) (lf 113813078204559) (lf 3211543) (lf 133053390143546))) (node (node (lf 4765048839) (lf 32439284441139) (lf 778327) (lf 3318163)) (node (lf 5570256915) (lf 136901614297241) (lf 129758144512202) (lf 119856431841296)) (node (lf 120407194820755) (lf 14430101703) (lf 136905641320629) (lf 14362632278)) (node (lf 127005338427527) (lf 16174948559) (lf 3227941) (lf 126457662455886))) (node (node (lf 2885902347) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 17044108140563) (lf 846779546229620890) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 10551960966121102983182) (lf 127557309087880) (lf 16712106168) (lf 12483674170)) (node (lf 1400875) (lf 120410953375891) (lf 3408183) (lf 131956025983066))) (node (node (lf 17043571204107) (lf 16443187381) (lf 1612345298024710182) (lf 3539315)) (node (lf 118209782161559) (lf 139100906021037) (lf 1657386792259289136) (lf 10469810204)) (node (lf 270367) (lf 119860593516682) (lf 3227907) (lf 119858981978166)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3547567) (lf 136355146301546)))) (node (node (node (lf 1335431) (lf 7583703081) (lf 1558297154224275482) (lf 3342675)) (node (lf 97316511015053) (lf 66524279136309) (lf 16712081641) (lf 3506559)) (node (lf 50031738724379) (lf 614467) (lf 134156727763122) (lf 133051511095326)) (node (lf 1417385) (lf 114363102445710) (lf 3277083) (lf 14362001475))) (node (node (lf 13355835527) (lf 63225878470707) (lf 6376087631) (lf 3490145)) (node (lf 10403111059) (lf 1116994424628740264) (lf 1941613) (lf 131951059927056)) (node (lf 1286173) (lf 14430036103) (lf 138554908754100) (lf 15436374118)) (node (lf 3288670247) (lf 1728595) (lf 3162407) (lf 136353267253326))) (node (node (lf 13624254603) (lf 4094074931) (lf 128658297348258) (lf 3309933)) (node (lf 30238650327059) (lf 4094124061) (lf 139104396091565) (lf 136349643374616)) (node (lf 10805829775) (lf 58829979623499) (lf 208915598835820) (lf 14631157850)) (node (lf 10994736873683535806474) (lf 133055538421906) (lf 3359035) (lf 15435874405))) (node (node (lf 43432789794823) (lf 1499191) (lf 127558852821158) (lf 3342709)) (node (lf 118209782145159) (lf 1532087) (lf 132506990739632) (lf 133051376877596)) (node (lf 2214797329) (lf 7315497035) (lf 3326211) (lf 131953610063926)) (node (lf 11879686315) (lf 118211594469526) (lf 3260741) (lf 138554572243056)))) (node (node (node (lf 89070240874630) (lf 132503030849709) (lf 14698504347) (lf 3473751)) (node (lf 7674638256168252850312) (lf 66524279136297) (lf 1925227) (lf 86871082516496)) (node (lf 50029859659787) (lf 1630279) (lf 66528306159701) (lf 1425571)) (node (lf 1368103) (lf 62127843434573) (lf 3359007) (lf 15704342595))) (node (node (lf 92919001391241) (lf 92487031301390908245950482) (lf 6375989279) (lf 3309923)) (node (lf 14161240211) (lf 33539064422427) (lf 68726792478797) (lf 86871619387416)) (node (lf 10537312397) (lf 127007486173319) (lf 66528305946681) (lf 16107462768)) (node (lf 7046832169) (lf 63228026216531) (lf 3244331) (lf 128657222615126))) (node (node (lf 11476885643) (lf 7852204085) (lf 860261) (lf 3408241)) (node (lf 47830836371463) (lf 68723570860061) (lf 1974385) (lf 10940022812)) (node (lf 1318945) (lf 58829979607051) (lf 16980549869) (lf 16107552880)) (node (lf 129204361715851) (lf 5973385237) (lf 3277117) (lf 16643981413))) (node (node (lf 96216999387271) (lf 11437233557518980268054) (lf 66528037642343) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 1499295) (lf 1085497268139327664) (lf 10940039198)) (node (lf 88521357598865) (lf 44535523139655) (lf 3514795) (lf 12482797626)) (node (lf 15906250925) (lf 118211594469526) (lf 3211591) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 2064602) (lf 3359067)) (node (lf 1812127763) (lf 8120639529) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 85232590957988797898440714) (lf 56630687883271) (lf 112434528969722038816768052) (lf 12483584058)) (node (lf 10847144904496058220550) (lf 7583965261) (lf 3490079) (lf 16912449603))) (node (node (lf 1006739467) (lf 133602810945683) (lf 193520355377184) (lf 3178857)) (node (lf 99516071190675) (lf 1414163272303001626) (lf 68727060930605) (lf 100065759117336)) (node (lf 1302559) (lf 1908935) (lf 1693419988130136120) (lf 16644333688)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3277107) (lf 138552827412566))) (node (node (lf 9887797121271134789642) (lf 12685058227) (lf 57731273482311) (lf 3359091)) (node (lf 87421443301523) (lf 8389107757) (lf 62129454063665) (lf 10469531676)) (node (lf 2214846489) (lf 129207314800843) (lf 3129438) (lf 102266795671606)) (node (lf 3288703019) (lf 48934106488855) (lf 3440961) (lf 136354877866086))) (node (node (lf 113810124955787) (lf 1396146124410372118) (lf 13282160193960349040680) (lf 3391869)) (node (lf 828750302635278484) (lf 4094107681) (lf 64329148424243) (lf 10603749406)) (node (lf 417827) (lf 12322848423588720623686) (lf 3211535) (lf 12483076154)) (node (lf 11879702695) (lf 66526426882073) (lf 3244363) (lf 11879702695))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288702993) (lf 1794139) (lf 3260753)) (node (lf 7600842271574514024582) (lf 12282290327) (lf 132506789404841) (lf 3408255)) (node (lf 17044376608787) (lf 175925887369248) (lf 134706483716307) (lf 126454441230366)) (node (lf 1859747) (lf 114363102478534) (lf 3490073) (lf 136351925076026))) (node (node (lf 11208302727) (lf 63225610018867) (lf 778319) (lf 3375457)) (node (lf 5570453523) (lf 136901614280857) (lf 129758144512170) (lf 9664503824)) (node (lf 120407194820747) (lf 15503843527) (lf 139104664576181) (lf 14630469667)) (node (lf 6715398561535624495238) (lf 14027448465) (lf 3260709) (lf 128656685744206))) (node (node (lf 5033385995) (lf 8929061901273753084066) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 30238650343447) (lf 1548349) (lf 139104396091627) (lf 10201374744)) (node (lf 10551960966121102950414) (lf 1663051) (lf 16712007864) (lf 1425475)) (node (lf 58827831877675) (lf 133605092909203) (lf 3424567) (lf 133055537627226))) (node (node (lf 17043571204103) (lf 16443220149) (lf 128108608643271) (lf 3178869)) (node (lf 118208171532435) (lf 139100906021021) (lf 132507057856721) (lf 126454307012636)) (node (lf 2214830105) (lf 128656686538890) (lf 3260675) (lf 12214640694)) (node (lf 3288702989) (lf 12617996332616565440534) (lf 3178821) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 7583703057) (lf 1558297154224209946) (lf 3359063)) (node (lf 6493974569610265067656) (lf 3825655849) (lf 136905372803241) (lf 3539327)) (node (lf 32437673615379) (lf 680003) (lf 133605831098546) (lf 136350046027806)) (node (lf 1482921) (lf 113813011087502) (lf 3293467) (lf 14630469699))) (node (node (lf 11208417415) (lf 63225610002451) (lf 6376087583) (lf 3514795)) (node (lf 12013723795) (lf 1531963) (lf 68727060930667) (lf 133050571571216)) (node (lf 10478020867438799962132) (lf 15503777927) (lf 138555110105268) (lf 15704342563)) (node (lf 3825541159) (lf 50033618231379) (lf 3211559) (lf 138552290541646))) (node (node (lf 10403045515) (lf 7852171315) (lf 133056343859362) (lf 3342701)) (node (lf 47830836371475) (lf 8389107771) (lf 131957302050988) (lf 138548666662936)) (node (lf 10671579279) (lf 58829979639883) (lf 1711436585663037500) (lf 1425509)) (node (lf 129204361732267) (lf 5973385299) (lf 3391803) (lf 15704342629))) (node (node (lf 9961593089371192508422) (lf 31339772796967) (lf 127558852591782) (lf 3252619)) (node (lf 6715326495144419672198) (lf 1532079) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 270361) (lf 7315529805) (lf 3350935) (lf 133053121708086)) (node (lf 12684992683) (lf 14430126230) (lf 3293509) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 120410684874907) (lf 3490135)) (node (lf 7674638256168252833928) (lf 66524279136281) (lf 59930565173323) (lf 9663963152)) (node (lf 50031738740763) (lf 56630687948871) (lf 66528306159669) (lf 12214255651)) (node (lf 56628540153895) (lf 7583965263) (lf 3408159) (lf 16107044931))) (node (node (lf 10268844169) (lf 92487031319405306755432466) (lf 5973352481) (lf 3342691)) (node (lf 14161436819) (lf 32439015923739) (lf 68726792478765) (lf 10200834072)) (node (lf 12684861589) (lf 127008023044231) (lf 66527500640313) (lf 16241279011)) (node (lf 7046897705) (lf 50033618214931) (lf 3309867) (lf 131955757547606))) (node (node (lf 13624369291) (lf 4094074901) (lf 893029) (lf 3457393)) (node (lf 47832447049751) (lf 4094074909) (lf 62129722695761) (lf 11678220316)) (node (lf 18144022470681) (lf 99739700883462732043010058) (lf 16980549821) (lf 16241770610)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3350935) (lf 16912449637))) (node (node (lf 113809185431687) (lf 1396146674501828646) (lf 62129454243881) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 1433759) (lf 1990771) (lf 11678236702)) (node (lf 88521223381137) (lf 44535523139599) (lf 3547567) (lf 113262180548666)) (node (lf 15906218125) (lf 5973401685) (lf 3342663) (lf 15906218125)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 1786012) (lf 3391835)) (node (lf 3422740499) (lf 8120639513) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 120407194837147) (lf 12027664488512300269574) (lf 112434676543674628493180980) (lf 13825064995)) (node (lf 127005338443943) (lf 5436448785) (lf 3522847) (lf 117661569302606))) (node (node (lf 1812062219) (lf 133603213631667) (lf 1585318751787155488) (lf 3211625)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 62129722466349) (lf 102264782405656)) (node (lf 18144022454287) (lf 1630345) (lf 1693419987324829752) (lf 16912449571)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3309875) (lf 14630559834))) (node (node (lf 86321394720907) (lf 16443154611) (lf 1612345848116297798) (lf 3391859)) (node (lf 118207768879251) (lf 8389107741) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 2214846489) (lf 120410416439435) (lf 3162371) (lf 12214362166)) (node (lf 4094009387) (lf 47834326425623) (lf 3473729) (lf 138553901154406))) (node (node (lf 113811198697611) (lf 12416639155) (lf 13282196222757368004648) (lf 3416479)) (node (lf 828746454143238280) (lf 4094042145) (lf 1666395641519816786) (lf 113260301500446)) (node (lf 811043) (lf 12322848423588720623630) (lf 3244303) (lf 126456320278586)) (node (lf 11879702671) (lf 8120901717) (lf 3359055) (lf 11879702671))))) (node (node (node (node (lf 1138823) (lf 7583703085) (lf 50033349713947) (lf 3162451)) (node (lf 1187857) (lf 1515577) (lf 16712016103) (lf 3441023)) (node (lf 32437673631771) (lf 175925618933792) (lf 134156727894226) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 3522841) (lf 138550948364346))) (node (node (lf 10134610055) (lf 63225878454323) (lf 778271) (lf 3408225)) (node (lf 12013707411) (lf 136901614182553) (lf 129758144315562) (lf 126453501706256)) (node (lf 120409073868947) (lf 13893165191) (lf 139104933028021) (lf 14631067738)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3309861) (lf 131955220676686))) (node (node (lf 5033517067) (lf 1482805) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 47830836387863) (lf 4094124085) (lf 132507057873069) (lf 126454038577176)) (node (lf 10551960965571011592206) (lf 50033081294923) (lf 2072701) (lf 13825851470)) (node (lf 58827831861259) (lf 133605361344659) (lf 3506487) (lf 136354072559706))) (node (node (lf 43432789811215) (lf 16443154581) (lf 128108608413863) (lf 3277173)) (node (lf 118209782145171) (lf 139100905971869) (lf 132507057856689) (lf 128653330300956)) (node (lf 2214830097) (lf 128657491845258) (lf 3285391) (lf 126456051843126)) (node (lf 7315267629) (lf 118211661586583) (lf 3195205) (lf 133057014022256)))) (node (node (node (lf 1335435) (lf 11216124826914660876304) (lf 12765570287405265141786) (lf 3408215)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 16175145129) (lf 83572547584016)) (node (lf 50029859659795) (lf 811075) (lf 2007157) (lf 138549069316126)) (node (lf 1482925) (lf 1712209) (lf 3391773) (lf 827459))) (node (node (lf 13355901063) (lf 63225878437907) (lf 6376054863) (lf 3539297)) (node (lf 14161207443) (lf 33539064487979) (lf 62129722712141) (lf 136349106503696)) (node (lf 10478020867438799962124) (lf 127008023109831) (lf 2039929) (lf 15704809578)) (node (lf 3825606697) (lf 63227757764691) (lf 3309863) (lf 119861129461846))) (node (node (lf 11476787339) (lf 4094107701) (lf 133056612294818) (lf 3285391)) (node (lf 47832446984211) (lf 33539064504349) (lf 138554371817644) (lf 86871887822876)) (node (lf 10671546511) (lf 50033081278475) (lf 208915598835772) (lf 15436464230)) (node (lf 129204227498123) (lf 7852433491) (lf 3506491) (lf 16107044965))) (node (node (lf 96216999387275) (lf 31339772796951) (lf 127008761233574) (lf 3375481)) (node (lf 7896026205551422750854) (lf 1532063) (lf 132506990543024) (lf 138548935098396)) (node (lf 270353) (lf 5436448781) (lf 3449251) (lf 136351656640566)) (node (lf 15906218155) (lf 118211594469526) (lf 3342661) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 132503030849705) (lf 120410617757850) (lf 3539287)) (node (lf 1204243) (lf 3825639449) (lf 1630362445917470794) (lf 10939924496)) (node (lf 85231410240267290920763402) (lf 47834057990151) (lf 68727597867093) (lf 12215148598)) (node (lf 56628540137479) (lf 5436465169) (lf 3440927) (lf 16241279043))) (node (node (lf 11342651529) (lf 133602945179827) (lf 193520355442768) (lf 3424615)) (node (lf 7748434236364146507923) (lf 11584825526706189451290) (lf 59930564993069) (lf 10939990040)) (node (lf 12684861581) (lf 1035945575865442438) (lf 1693419988130267224) (lf 16241680498)) (node (lf 11879653543) (lf 63227757748243) (lf 3211569) (lf 133055269191766))) (node (node (lf 13624500363) (lf 7852236853) (lf 958565) (lf 3482023)) (node (lf 47832446984199) (lf 8389107765) (lf 62129722695729) (lf 100066027552796)) (node (lf 2214846493) (lf 99740291179273090748661770) (lf 16980484285) (lf 16644423800)) (node (lf 8633913990596238000266) (lf 48934106587207) (lf 3375425) (lf 128658296356966))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 66527500754985) (lf 3219847)) (node (lf 84122774184073) (lf 102266796621982) (lf 64329148555347) (lf 100066161770526)) (node (lf 319523) (lf 44535523106831) (lf 3383707) (lf 117660227125306)) (node (lf 8707709976289488486540) (lf 8120901719) (lf 3162443) (lf 8707709976289488486540)))) (node (node (node (lf 2617434119) (lf 797232803100295312) (lf 2064540) (lf 3440987)) (node (lf 5570224147) (lf 136901614297269) (lf 130307900334283) (lf 9664225296)) (node (lf 120407060603027) (lf 12027736546106338197510) (lf 112434676557187076642734132) (lf 13825761358)) (node (lf 127005875314855) (lf 7583965201) (lf 3178789) (lf 119860592590926))) (node (node (lf 2885804043) (lf 133602945163411) (lf 1859683) (lf 3309929)) (node (lf 98966516703378) (lf 1414162721943142426) (lf 110016382146554406048989228) (lf 113259898847256)) (node (lf 17044242358287) (lf 1908945) (lf 16712106216) (lf 16912769148)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3326259) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 12685090997) (lf 1612345848116297766) (lf 3424627)) (node (lf 118208171548823) (lf 95509714816837451367415836) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 2214846481) (lf 129206509461643) (lf 3187075) (lf 113261912113206)) (node (lf 3020251149) (lf 12617996333166656897094) (lf 3506497) (lf 131957099724906))) (node (node (lf 113810124955783) (lf 101717107957927) (lf 13282196226605860028456) (lf 3539325)) (node (lf 828750302635278472) (lf 3825606689) (lf 1666395641519816754) (lf 117658348077086)) (node (lf 1368227) (lf 12322848423588720590862) (lf 3326223) (lf 128655343566906)) (node (lf 11745452175) (lf 5973385241) (lf 3457359) (lf 11745452175))))) (node (node (node (node (lf 1204359) (lf 3288670225) (lf 1558297154224275530) (lf 3277139)) (node (lf 82209907429036952849072140) (lf 3825655861) (lf 136904835915945) (lf 3473791)) (node (lf 50029859676187) (lf 581699) (lf 134156727894194) (lf 131951999451166)) (node (lf 1482915) (lf 114363102478478) (lf 3244315) (lf 13825065027))) (node (node (lf 11208351879) (lf 32439284424723) (lf 6376087639) (lf 3440993)) (node (lf 14161191059) (lf 833265998702641304) (lf 129207784521898) (lf 128652524994576)) (node (lf 120409073868939) (lf 15503909063) (lf 136355885498548) (lf 15435874339)) (node (lf 1384489) (lf 16174948497) (lf 3326245) (lf 133054732320846))) (node (node (lf 11476770955) (lf 3825639475) (lf 133606435250403) (lf 3244397)) (node (lf 47832447000599) (lf 4094124077) (lf 139104127639725) (lf 131951596797976)) (node (lf 88521357615255) (lf 58829174317131) (lf 68727329366077) (lf 14362722390)) (node (lf 10994520700901422022666) (lf 119861130453138) (lf 3522871) (lf 138553095848026))) (node (node (lf 43432789794827) (lf 9002857885867424759956) (lf 127558852821190) (lf 3309941)) (node (lf 118208171532423) (lf 139100905906333) (lf 132506990739664) (lf 131951865233436)) (node (lf 270365) (lf 5436448843) (lf 3293443) (lf 128655075131446)) (node (lf 7315365933) (lf 14430126278) (lf 3227973) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 97318524526737) (lf 14698569931) (lf 3424599)) (node (lf 7674638247921714299016) (lf 8120639543) (lf 16712016041) (lf 85771570872336)) (node (lf 32437673615371) (lf 1459221260487196738) (lf 68727597867123) (lf 1425443)) (node (lf 98967590600866) (lf 5436465229) (lf 3490077) (lf 15435874371))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 6376054815) (lf 3162467)) (node (lf 12013756563) (lf 33539064487963) (lf 62129722712109) (lf 138548129792016)) (node (lf 12684894365) (lf 118211393151111) (lf 66528306077785) (lf 16107044899)) (node (lf 3288670217) (lf 63228026200147) (lf 3162411) (lf 14362124374))) (node (node (lf 13624270987) (lf 3825639445) (lf 827491) (lf 3375473)) (node (lf 30238650327047) (lf 68723570860085) (lf 138554573168812) (lf 10469269532)) (node (lf 720663361889681550) (lf 58829174300683) (lf 208915598770236) (lf 15704899690)) (node (lf 129205167055019) (lf 7852466261) (lf 3522875) (lf 16241279077))) (node (node (lf 113809185431691) (lf 31339772698647) (lf 1908841) (lf 3424633)) (node (lf 1253401) (lf 1499311) (lf 132506722107568) (lf 10603487262)) (node (lf 88521357631641) (lf 1695823) (lf 3482023) (lf 138550679928886)) (node (lf 11879686285) (lf 14430027926) (lf 3162439) (lf 138555109113976)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 16980336797) (lf 3293529)) (node (lf 1812111379) (lf 8120639541) (lf 1630362445917470762) (lf 11678122000)) (node (lf 85232590831888008332066826) (lf 56630151012359) (lf 68727597867061) (lf 12482723875)) (node (lf 10846928731713944436742) (lf 62127843434513) (lf 3473695) (lf 16643981379))) (node (node (lf 1138699) (lf 133603213615283) (lf 193520355442720) (lf 3457383)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 68727060930637) (lf 11678187544)) (node (lf 6936696433977169445004) (lf 1712327) (lf 1693419988130267192) (lf 16643981347)) (node (lf 12416524455) (lf 63228026183699) (lf 3162419) (lf 136353804124246))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 1892455) (lf 3506545)) (node (lf 84023517546404981246148614) (lf 4094009373) (lf 62129722499121) (lf 102265050841116)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 139104597409980) (lf 16912859260)) (node (lf 1417261) (lf 48934106587159) (lf 3408193) (lf 131956831289446))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 66528037642281) (lf 3375485)) (node (lf 720660063086346376) (lf 4094107697) (lf 64329148555315) (lf 102265185058846)) (node (lf 352291) (lf 43435743043599) (lf 3178765) (lf 119859250413626)) (node (lf 11879702699) (lf 5973401625) (lf 3195211) (lf 11879702699)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 778331) (lf 3490139)) (node (lf 3422773267) (lf 136901614297257) (lf 130307900137643) (lf 117657408552976)) (node (lf 120407060603019) (lf 12027736550504384708614) (lf 139104933028083) (lf 14362001443)) (node (lf 127005875364007) (lf 12396716465226540220432) (lf 3195173) (lf 13825253454))) (node (node (lf 5033287691) (lf 133603213598867) (lf 63229100089443) (lf 3342697)) (node (lf 1237015) (lf 12550758555) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 10551960966121102983190) (lf 1908873) (lf 136905574121656) (lf 12215238710)) (node (lf 15637815465) (lf 133605361377491) (lf 3359031) (lf 128657491050586))) (node (node (lf 1171471) (lf 12416622741) (lf 1612345848116068390) (lf 3506547)) (node (lf 118207768879239) (lf 139100906021045) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 2214846481) (lf 129207314768011) (lf 3195139) (lf 117659958689846)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3522881) (lf 133056611369066))) (node (node (lf 113811198697607) (lf 101717107957911) (lf 136905372803303) (lf 3359103)) (node (lf 828750302635262088) (lf 175925887434800) (lf 1666395641519685682) (lf 119857371365406)) (node (lf 1400995) (lf 12322848423038629232654) (lf 3457297) (lf 131953878499386)) (node (lf 792729753094504590) (lf 8120901657) (lf 3490127) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa3f8c3bf07cd 0x108c1bc44bf88a6 0x11723fac3930fe7 0xe1a3fbc17502f6) (w 0x16423fcc38b066e 0x1fee2ea85918d02 0x1b1a3fec6810ba9 0x4fa3ffc7e707fe)) (q (w 0x107c0b088018226 0x200e3e2870b0f06 0x19ba2efc5730bbd 0x17662ec88058ce2) (w 0x189a403c44708cd 0x14d2337c66f0ce2 0x44c3bd480988e2 0x1644311480b8f7a))) (q (q (w 0x1562407c143101b 0x19fa408c5750cfe 0x156431188138d02 0x172240bc43b102b) (w 0xe7434845c98d02 0x18842d248198e0e 0xc3c40dc1850bd6 0x207e2b78636903b)) (q (w 0x204c336482188c2 0x2024411c5591027 0x209601283889013 0x1562413c5730b35) (w 0x15cc34548298d12 0x1b9a2cdc59b0ab2 0x73c37b482b8592 0x37c1f741cf8de6)))) (q (q (q (w 0x20be0898140905b 0x109437f483182c2 0xfd440b4833883e 0x138241ac7750f06) (w 0x193c182843b0a66 0x42299c5d50c46 0x16da41bc181047e 0x8c42ce85b78ce6)) (q (w 0xa3c1394231830a 0x20ee16582fe9073 0xfba41ec2610a55 0x95c120483f866e) (w 0x7ac0f685569083 0x21162e485d49087 0x5841658301056e 0x212626184e6908f))) (q (q (w 0x1422425c19f08d1 0x122429e484d8a3e 0x21462ba8676909f 0x1774429c62b0c51) (w 0x17f242bc43910ab 0x18ac2ff45fd8caa 0x15b62b685c28bff 0x175a2e1c80d0871)) (q (w 0x1bfa42cc6790cf6 0x1a0430c485b884e 0x21762b885cc8c33 0x164c2e5c67b0b95) (w 0x217642e861e90bf 0x42392c7250021 0x1c6400848618e7a 0x218e19683828e33))))) (q (q (q (q (w 0x1d1a342c6850ab1 0x2196210879b0102 0x219e37d842f0f35 0x219c218842d0df9) (w 0x16fe34085be90cf 0x1752434c5d90a71 0x87c15c486b8b7e 0x183e338860e90db)) (q (w 0x1a04305486f8b2a 0x1652438c66d0c17 0x1c5400848738ada 0x1d7c14787b68e2b) (w 0x1d7c1fa876c90eb 0x21e633d867890ef 0x16e22b8c5710b31 0x15962d182330aca))) (q (q (w 0xc3a2ccc721031d 0x1cf40c747218bc6 0x6142b585a68e7b 0xc3c127881a8ad7) (w 0x169e28f8540849f 0x1dd240dc3e50715 0x147c283487b8842 0x21fe22384a290fb)) (q (w 0x188c2fdc6810bf5 0x220e33d861a9103 0x14f2442c3210711 0xa142a048878a3e) (w 0x216e42d86fc9113 0x216c217842b0f59 0xb2c16486ec90b7 0xc0c3fe867e9117)))) (q (q (q (w 0xb243c047fd8ab2 0x1c44008488d8dd2 0x1c7638e8010911f 0x224621084250df9) (w 0x1c24449c43f0e09 0x225e21286f0912b 0x13ba44cc33709dd 0x13a244dc1b50372)) (q (w 0x1a2244ec4ed067a 0x166c0a146898c56 0x15be2b78652913f 0x194e3a383f50ea9) (w 0x22861d084810681 0xe2a32ec6710cb9 0x13404548a386ca 0x1a0432c4047808e))) (q (q (w 0x22961b184148d03 0xc02453c1bb0439 0x1fc37948a990b2 0x22ae21284230df6) (w 0x22b632d867b0b81 0x4232cc8510cb1 0xae2428c0e701c6 0x22c618088af908a)) (q (w 0x1674459c6730ab5 0x1c2a45ac1850006 0x19ec32d48b78a1e 0x108c43288908cb7) (w 0x22de45b870c90cb 0x156e2ae855b0005 0x1b222aec8790ca1 0x1cfa328c28d051e)))))) (q (q (q (q (q (w 0x15cc2e748b9851e 0x112e0c1844a8ae7 0x153415c85c90ced 0x22ee1ac838a8b9f) (w 0x22f6026804f094d 0x128a45fc28f0609 0x109437d48c18986 0xb2445848c38846)) (q (w 0x8a428048b18452 0x225e44b8010918b 0xfa2463c4250de5 0x1ec46348c981b6) (w 0x190e32a8642918f 0x1d22465c2290571 0x19ec32048cd883e 0x233e21f849a8c83))) (q (q (w 0x139a468c573056d 0x12a427348d38902 0x1816339860491ab 0x19cc2fa48d78bc6) (w 0x236628787aa8beb 0x1f603e8081111d 0x153a46dc3590829 0xc8c1c448dd8956)) (q (w 0x23861df841491bf 0xe1a31ac6710c69 0xc841c1404b8096 0x238e19783f08ce3) (w 0x14f42a182610a51 0x2396286853c8a53 0xa14473c46f0a85 0x23ae12b82a691d3)))) (q (q (q (w 0x42476c121111d 0x19dc2a746b58d6a 0x22cc2f145758aea 0x22d22f1c30f0006) (w 0x14aa459c221044e 0x1ada131c55304c6 0x1d12477c73f051a 0x18ac32b48f18846)) (q (w 0x23ce1df83ea8caf 0x14f247ac3590705 0x15940c248f7891e 0x10bc062813e8acb) (w 0x23ee33d859291f3 0x57415c885f0281 0x204c29c48fd8596 0x23fe28788138ab2))) (q (q (w 0x1a0a480c815086d 0x156420389039106 0x178a483c41f120b 0x11aa1a6c345069a) (w 0x50a484c33d066e 0xc02485c27510e6 0xacc280486990d2 0x12ac24a490d8936)) (q (w 0x244623f84ee921f 0x200430dc8fb0c35 0x178a47dc1130816 0x1562489c3b30756) (w 0x18dc32a86878d0e 0xd2c083840a8c6f 0x139c0f884cc922b 0x18ac414491789de))))) (q (q (q (q (w 0xbe429c49198c3e 0x203421d491b886e 0x247603283950282 0xfc248fc105027d) (w 0x14c0254921865a 0x143c48d854c8097 0x18ac32f405387ea 0x18a248dc61f09f6)) (q (w 0xefc3a446298cae 0x248e43982748caf 0x15a492c39309b5 0x56c35b405780b6) (w 0x15643448612924f 0x2002494c3e10d13 0x1a0c2ac492b8b36 0x24be17186d2925b))) (q (q (w 0x19e633c867b0d05 0x24c62a486838ab2 0x1ada2f6c5ed061d 0x19dc2a5493381f2) (w 0x166e2cd813e926b 0x1d44238863708b5 0x24de07086b68c6f 0x1d3242cc8590a9d)) (q (w 0x138c29e46378c6e 0x24e6165874089c7 0x184a49dc6f305da 0x34c49446138c56) (w 0x19fc16585749253 0x1bcc17685590e82 0x156433c854e8aeb 0x19fe2b9868a8cf3)))) (q (q (q (w 0x1d4249ec559057a 0xbb4379493f9012 0x171e2f085c69283 0x250e2ac82750d16) (w 0x25161f3802d07d5 0xe344a3c8150869 0xcbc012838a9293 0xba449c494b91c6)) (q (w 0x136c31484349273 0x253e06e86f2929b 0x1a5c4a8c0750de5 0x25560b086f292a7) (w 0x4fa4abc15f0de5 0x1a241ee495981a6 0x256e238845a8d13 0x150a13dc27b0a81))) (q (q (w 0x25762438469036e 0x257e243819d08d1 0x258628380b3078d 0x251a2f3c5e7061d) (w 0x15742a449478726 0xcc4236455d89b6 0x259623f853c92c7 0x1bca472c8e50a91)) (q (w 0x214406d8927924e 0x1a5a388c7110022 0xd0c252485182da 0x25a618883ec92cf) (w 0x102a4b5c50d0a99 0x17ac187496d8226 0x25be21e85048bd7 0x1414285825b0a55))))))) (q (q (q (q (q (q (w 0x208e411853a92e3 0x254e0b0816d12a5 0xffc1f580db0d6d 0x41c497874092e7) (w 0x235c187492f8226 0x2226444830091af 0x18ac30f49759276 0x25de09384148c3f)) (q (w 0x15624bcc9410e81 0x34c13a467f8cfe 0x24fe49f874c92f7 0x25f6083810912f1) (w 0xd8233fc67f0571 0x25fe25184a100aa 0x24de45c829b126d 0x240e2ac89030811))) (q (q (w 0x2606100846f09d1 0xf9a4c1c3130fe9 0x11fc2734985865a 0x26260328140930f) (w 0x68a224c1830891 0x60c22641a382fa 0x74e0bf81d2889b 0x6920eac17f03a9)) (q (w 0x60412141a582fa 0x9060c082408487 0x1f2420c1811081 0x5dc0e4407980f2) (w 0x726228847880fb 0xc7a23cc4550a35 0xc241ab431f860e 0xd56184835486af)))) (q (q (q (w 0x11ea1a9c30906a5 0x114423e447b88a2 0x146e22a851c88fb 0x8ca28cc4550a31) (w 0x5e4117423382f2 0x65e0ba8196845f 0x12f2260c4530981 0xc2c1de44bd88a6)) (q (w 0xee618583b8877b 0x71a1ddc30b0775 0x5d40cc41c782ee 0xc76183831c8333) (w 0x110a18dc3070635 0x5ec220444382f6 0x11160bd84448883 0x200228ec3231141))) (q (q (w 0x107c20548018856 0x20c621288309143 0xd32118c1790461 0x10c448e434d8612) (w 0x262e20f8900923b 0xa489c30b1225 0x15a400145678ace 0x157e2af80028ad3)) (q (w 0xa2b0c5610005 0x16740c240038ac6 0x16762cf81848ac7 0x6122cfc5a10309) (w 0x16940c245a18b46 0x168e2f2830e830b 0x1562187c5e9061d 0x19ec2c645598d16))))) (q (q (q (q (w 0x15fe32a857e8b1b 0x163a2c1c62b0b05 0x17842c2458f8c56 0x1696339862e8b0b) (w 0x16a22f0c6730bdd 0x19cc2d745a98ce6 0x179633a85f68b5f 0x16722afc6750abd)) (q (w 0x19d42d1459d8cea 0x158633585608b47 0x179a2cfc66b0b3d 0x193430145e78cd6) (w 0xe32680028bd3 0xc3a2d0c64d0b41 0x18842c5430f8c9a 0x17be31086168b17))) (q (q (w 0x17aa2b3c6210acd 0x174c2be45eb8c42 0x16f62e985bc8afb 0x422b4c5d30ad1) (w 0x61c008417d82fa 0x60e0c18010830f 0x420bfc17f0021 0x1bc400841818302)) (q (w 0x17de39480108ba7 0x42301c7350021 0x1b4400846178e62 0x18ae39c80108c43) (w 0x42317c72d0021 0x240c740118d2a 0x36006818e8013 0x110a007c00f031d)))) (q (q (q (w 0xc34220418f861a 0x110e18684448883 0x11020c7c44f031d 0x113c2214441889e) (w 0x111621789588887 0x2472326c42b11f5 0x10bc494465582be 0x19ce43d88348cd7)) (q (w 0xae233ac3110705 0x9fc420467b8b96 0x3400481808d17 0x1b4616483008d2b) (w 0x1752378c4751039 0xbc439f47299022 0x16ee2b385ba8e5b 0x1cc629c887107bd))) (q (q (w 0x1cd616481050571 0x1bca33dc67b0b25 0x13c1b247398282 0x1a1a41ac3890706) (w 0x1d3c3a8890f0c86 0x344065856890e3 0xb642b5487b8286 0x24761d4896e91f7)) (q (w 0xc12494c3a91241 0x216418149598e52 0xd2c431874490b3 0x176429d496f8686) (w 0x139c100846f060a 0x15a430445d989da 0x3c004888e931b 0xea4284498f801a)))))) (q (q (q (q (q (w 0x1d4425586789323 0x80442c46798e9e 0x11fc27384ef0952 0x125c022835290b3) (w 0x26561db834c9327 0x265e21484090816 0x1cc2341c6830a99 0x1ca41804731818e)) (q (w 0x13e627c854c8e53 0x266625381ed099d 0xa1449b829b1265 0x24de05f83ee9267) (w 0x1cc24cdc0c707bd 0x143427d47318526 0x17ac31e499d887a 0x12f42f586488c7b))) (q (q (w 0x18ec0e4499f83ce 0x13c44749a18b3a 0x232406f888e9347 0x12dc40e48c987d2) (w 0x48c47649a58972 0x269e25584da91db 0x26a62b485f30639 0x15024d5c3a907d5)) (q (w 0x26be14289ad8a1a 0xf9a48dc91b080d 0x101c18889b18752 0x77c26049b38fea) (w 0x26de24d89b5892a 0x101a4dcc8d70775 0xd2c48249bb8696 0x101c1b88434920b)))) (q (q (q (w 0x183c441885307ba 0x26f6342892d1052 0x6c18f49bf8762 0xe4c1bd87f5063f) (w 0x14d40d981c89383 0x10fc27a81c99026 0x191c4db8685100a 0xebc2d185e70c76)) (q (w 0x24b4320834b120a 0x1d04114873e8c77 0x15a42f949b785e2 0xedc02089c38036) (w 0x102c3fa837b1382 0x220c1a589050932 0x20a42ff892d0c82 0xec4e149c58726))) (q (q (w 0x1fd41bd89c1076e 0x27061c984070816 0x5124e1c0dd07d5 0x1bcc034837d003e) (w 0xedc202834d1386 0x18c422084fb0752 0x27144e083450bd6 0x1d2c26d852f08e2)) (q (w 0xfec1fa870f0e86 0x156441383ff0d6e 0x24b444186850cba 0x204432788290bfe) (w 0x9942ab401f8726 0xc0c18282c31266 0x80410d8219131e 0xe341ca84ed0d2e))))) (q (q (q (q (w 0x4ec37942658872 0xdec21c813b9386 0x17fc42983a90816 0x24b441489051106) (w 0xea41f844058696 0x1b4c17285569267 0x263c29a81670a1a 0x139c10d821908de)) (q (w 0xe341ca869709da 0x24044298805086a 0x27163ab88290d0a 0x263a4e3c16b086d) (w 0x5ac35b49c98432 0x10d41c7863a9397 0x27360b583008c77 0x11dc27081ad0a6d))) (q (q (w 0x14dc2388440939f 0x614124824d09fa 0x12dc2f58631139e 0xfec2a4854d0972) (w 0x197440288790ade 0x1a144968687128e 0x15224e7c3930a1e 0x143c4e789d18956)) (q (w 0x13ea4e9c92d10f2 0x1d3422083271362 0x79427084710a5e 0x17ac3238631097e) (w 0x27563a1874b0bce 0xe4c4ea83451365 0x10143aa865307f6 0x1a1432e861f0bfe)))) (q (q (q (w 0x1d2c3a1870f13a6 0xffc35b83931052 0x15bc4a38653003e 0xf2200fc7550d0e) (w 0x26ce1f783e7015a 0x25fc22589d3864e 0x275632987570986 0x15344ebc1611275)) (q (w 0x13cc4ea850f13b3 0x27563aa892d10f2 0x12f2132c4c304c9 0x276e2a4854d03ce) (w 0x191c13287570a1e 0x275421c838f0bce 0x1d441b787430e96 0x24b443c85590bbe))) (q (q (w 0x1d3c3aa83fb0ca6 0x50400b899684cb 0x1b4c37981070b36 0xe5434b817302e2) (w 0x1c3c3a581510872 0x12f632384bc82e3 0xc9c323c48108cd 0xdfc0348568932f)) (q (w 0xf9c37983110222 0x17fc38787431386 0x20a430f834b0816 0x17b448283b70752) (w 0x5c41328405071e 0x194c1fd83ff0d6e 0x7c20187430e96 0x20a4429861f0ae2)))))))) (q (q (q (q (q (q (q (w 0x130c4e241718eaa 0x11bc46a42658eae 0x143c29a854911ab 0x21e4342880504ca) (w 0x214c21a838d125a 0x12cc0c242659052 0x15242a6824d0366 0x143c47f85eb0a6a)) (q (w 0x1d3c482863b075e 0x5c421a838f04ca 0x24b4429880510f2 0x1d0c3a588290d0a) (w 0x7c3a887550e1e 0x14dc4c08304803f 0xb2c3a082e91172 0x99607081a282e3))) (q (q (w 0x111c31dc32708cd 0x136c23784710e9a 0x1a1c202856f0e9e 0x3841f749818726) (w 0x1adc2548980938b 0x24bc37949d587fe 0x140c06e84090aae 0x27761f383ef0752)) (q (w 0x10f422386370622 0x1d3c49688830eae 0x25fc3a88393080a 0x100c1b784050e9e) (w 0x27541c983ff0d6e 0x7c3a986530ea2 0xc9c1f749d58eaa 0x145c144853693bf)))) (q (q (q (w 0x13840d48197030a 0x18dc238831708ba 0x18d4387874b0e9a 0x1a1c2b78685100a) (w 0x111c4bf41978ea2 0x18c4221819713c3 0x12dc2d185eb0b56 0x1d3c4c084a90972)) (q (w 0xdbc3a1874b080a 0x1d4c32983fb0806 0x1d541ff86b7003e 0x65e4ea87510726) (w 0x1bcc08686070775 0xe3c4e1840b061e 0x24b420283a91106 0x1d0c3a5834b120a))) (q (q (w 0x12e62238996880b 0xeea4c0c1610ae9 0x241c45083bb8142 0x18c4221845b06e2) (w 0xe3c18785eb0c0e 0x152429789810872 0x18d4441887910a6 0x1d2c342892d1052)) (q (w 0x130c3ab84a90e86 0x10143a784b90e9a 0xfd41fd83ff0d6e 0xcdc27349818ea6) (w 0x25fc4ee89d58672 0x24b444187570806 0x10143a7875306de 0xfd41fd83ff0d6e))))) (q (q (q (q (w 0x7c32981971302 0x3741f749dd8eaa 0x278e4ea81610de6 0x6ac4f2c2d90309) (w 0x91422e83050606 0x8643a6898f0886 0x804237848d0c62 0x139c2f586970972)) (q (w 0xe341c7839509da 0x18d442989e30872 0x156434288290bbe 0x1d4c38787430e96) (w 0xffc35b84050e9e 0x65c4c083f507f6 0x27743aa801f0ca6 0x10161008304832f))) (q (q (w 0xeee45083bb080d 0xc7e1bd831f06f1 0x27924c0c197128d 0x110c1b8845b08ea) (w 0x17ac30386310776 0x145c28a838f061e 0x214c2a4854f086a 0x20a431a888310f2)) (q (w 0x1d5c3a68685125a 0x1d2c24884c30972 0xf4c3a9870f0e86 0x4ec1bf43bb8952) (w 0x1d340b584590d6e 0x26e41e68535132e 0x10d4050843d071e 0x17fc429840b092a)))) (q (q (q (w 0xea440288830c82 0x1a1449688291202 0xeec3a7834b120a 0xf4c3a1874b0952) (w 0x278c17888ee8277 0x58423786f30a76 0x10d41c6875509ce 0x20a4480880510a6)) (q (w 0x26043a8813b0d0a 0x4ee3aa801f032e 0xdfa1ddc44712e1 0xd342ad840b0076) (w 0x110c1f08461003a 0xe3c2f587210c62 0x220c2ff8853086a 0x24b4414860f0c6a))) (q (q (w 0x26f41d583b30d0a 0xeec3a686078626 0x1d0c3a584910986 0x1d4400f87530e1e) (w 0x1d1c4de83a91302 0xdfa477c1970276 0x260618a83e1002e 0x10d4020838f1226)) (q (w 0x17fc429840b0932 0x20a430788830c82 0x1d3c1a58685125a 0x1c3c3a584a911de) (w 0x65c09d8747137a 0x181c223874c91df 0x1d0c3a5849112fe 0x1d4c201836f0e1e)))))) (q (q (q (q (q (w 0x126c189818e8c0f 0x156c01d804106fe 0x17ac39086311302 0x214c2058435071e) (w 0x183c44186410bfe 0xd2c342892d1052 0xeac47786070e9e 0x4ec3a389bd0766)) (q (w 0x7c38787430e96 0x111c250401f832e 0x65e10087fc8277 0x14d429d825108f1) (w 0x23be193846a8c0f 0xde401f80170ad1 0xa640c2498186fa 0xc0c182824505ae))) (q (q (w 0x1d2c100821b131e 0x2741de42d78e1e 0x201a4dec3dd07c2 0x12543a749dd8902) (w 0x26f4188837113ba 0x1c843188605031e 0x1d343a1874b0bd6 0x7224f1c7530952)) (q (w 0x26f20e4c685100a 0x1d0c3a589e591ae 0x1a5c10c82d693cf 0x27a608e888e85af) (w 0xee24f5c3a90a09 0x27b627e84fb0146 0xdf41bc803f06ad 0x39c06f892686af)))) (q (q (q (w 0xf0444747118e22 0x27be18883ee924f 0x105c4f8c1670da5 0x214c02989f38eae) (w 0x20a4480880510f2 0x1d243aa8685125a 0x2682029c747003e 0x14e40f3824d0366)) (q (w 0x1d2c2a4854d0a6a 0x279a4fac7550e1e 0x27744fa83110a2a 0x1d343a987470eaa) (w 0x9342b549f58ea2 0x14d40d9863f0966 0x204c0e485490a9a 0x24b443c8685100a))) (q (q (w 0x11bc14c853a8367 0x1254259818509ce 0x18140c789bd06e2 0x278c2f587210c62) (w 0x1d3c0d985170a2a 0x1c3c3a1874b13ea 0x1d443a3801f0eaa 0x20143078053128e)) (q (w 0x24b443c86410d0a 0x214c21a838f071a 0xbe42a641b39052 0x72649688791026) (w 0xc4c0e4851513c9 0x1d543a1874b0366 0x24040298747003e 0x10d41c786850c1e))))) (q (q (q (q (w 0x24044f9882910a6 0xf9a029c01f0e92 0xefc25c891708c6 0x238408f841c8367) (w 0xfac388824d86be 0xefc28281b30892 0x724286850f0ea6 0x10d41c689010a8a)) (q (w 0x253a0d9c82910a6 0xc9c1f341c982ae 0x24040d989f286e3 0x14c3aa89470ea2) (w 0x173a029c01f0e92 0x1b4c3a082d10452 0x1054080811f024e 0x223c070835f0e7e))) (q (q (w 0x1adc4b983eb128a 0x27b20d9c50f07fe 0x181422089db0cb2 0x17ac39086310c92) (w 0xe9c0af86968b9f 0x3741a084390de6 0x68c32f803510a6 0xfbc23584fb01c2)) (q (w 0xc9c240843d105a 0xea42e7838f132e 0x1d0c3a584910366 0x1adc3a483fb07ea) (w 0x115c28784d107fe 0x177c28781708b9f 0x10cc34288050ab2 0x18144f68493063e)))) (q (q (q (w 0x12c42d187210be2 0x17fc2a4854d0952 0x24b4414865d10f2 0x115c2e7874f0d0a) (w 0xfec1fa87430e96 0x6ca0b8c7530a1e 0x152425484a1081e 0x235c4f641b38a1e)) (q (w 0x6cc3a7843f0962 0x24b432e88790a92 0x5c43a6844b0d0a 0x1d0c3a587530a1e) (w 0x5c61fd83f50e92 0x9341b8844912e1 0xefc4b98945111e 0x1d24329854502e2))) (q (q (w 0x5c63aa8053003e 0xfbc23581b504c9 0xc9c240889d105a 0x275446441b38986) (w 0x112c250835f081e 0x26320d9c4c30366 0x13ec27e89ed0146 0x118401b852f032a)) (q (w 0xc44447873f08b6 0xfac1f3894501c2 0xfd4387874312e6 0x6d61ff86b707f6) (w 0x158c1a384b50929 0xdc2b4855b0bda 0x1cfc447822b0326 0xc5c1f780e101be))))))) (q (q (q (q (q (q (w 0x144c22d845d0622 0xf0427d85010a5e 0x1d0c3a581b50752 0x1adc3a483fb0e1e) (w 0x9963a6843f07fe 0x18d432e8641132e 0x1d3c2268685125a 0x1adc32987530366)) (q (w 0x1d243aa805307fe 0x6ce0b88757003e 0x177c278856705ad 0x1544081806500d2) (w 0x14142cd889f0ab2 0x212401b844902ae 0x223c37983270da6 0x105c05f83370672))) (q (q (w 0xfac1f389451386 0x1d5c0d983bf12e6 0x194c387874302e2 0xffc35b801f0e92) (w 0xfba081c75500a6 0x105c19386d30392 0x1d541ff86b702e3 0x1c444f741b38ca6)) (q (w 0x12841a1835f0fea 0x112c23884db0952 0x273c3ab81b30e9a 0x1c3c3a1874b0922) (w 0x14c00f87490ca6 0x1a1c2b785ff0eaa 0xe4c41488530872 0x6ce3a981030ea2)))) (q (q (q (w 0x1b4a0e4c50f13a1 0x1bcc16bc157082e 0x5c4329431f81ba 0xffc35b801f0e92) (w 0x20a4429843900a6 0x1d3c0e487570726 0x24b443c87530366 0x9943aa81030ea2)) (q (w 0x194c3a981b30e9e 0x18d43aa8053003e 0x24b432086850cba 0x6ce08f88e082e3) (w 0x1fd40ab83430da6 0x270c38883110de6 0x5c41df83eb07ce 0x20a42ff88530872))) (q (q (w 0x194c08187510726 0xffc35b801f0e92 0x4ea00fc75500a6 0x11a2029c4471332) (w 0xfba081c46d0672 0x27541f341718666 0x9962e1813e8393 0x155a0e4c4c30391)) (q (w 0x175418243478a06 0x37c06d888e896b 0x15be05b80b48a07 0x1ff21a3c34712fd) (w 0x2c1e345cf8596 0x14c42a6460586c2 0x1926403874c8c1f 0xe4432cc4b709b5))))) (q (q (q (q (w 0x1fd605f89aa8723 0xada464c4890a51 0x12a411484a30382 0xbc42ba87410e7e) (w 0x172c379893b05da 0x14a246bc44b125a 0x2664250494f890a 0x2666286853e92e7)) (q (w 0x21e4180854d050a 0x10e431686250bbe 0x1f2312c859071a 0x5c22d8c59f0b62) (w 0x11fc312485981ce 0x26f640a84388c4b 0x253c46b49cf8726 0x235e3a9801f0eae))) (q (q (w 0x1c824a7c1bb0a85 0x21224e8c3570bea 0xe341c987510912 0x276c0b3843893b7) (w 0x105c369882910a6 0x276e3a4801f11ae 0x1d1a31ec63d08f5 0xbc0d149e381c6)) (q (w 0x26de17689b693cb 0x279623489e508cd 0x13a44f2821b0d2d 0x12a423f862502da) (w 0x24ec17885750cf2 0x18963ab801f0de6 0x14342ac85df12e9 0x24b443c893b0a9a)))) (q (q (q (w 0xcc1d3834092eb 0x1a5c06e83350912 0x5ac0b6814f0d6e 0x14027897502a2) (w 0x4041d4841506c6 0x19e43a082b90a02 0xdbc49d82ed136e 0x197421f86f3003e)) (q (w 0x1d3449685cb0d0a 0xcd63ab86250e9e 0xbc41b1c95d13c9 0x2222312c01f090a) (w 0xb240b388898a1a 0xbb44db874109fa 0x15642ef86850cba 0xa1420284f09277))) (q (q (w 0x122429e85430aa2 0x10e41c683930ea2 0x177c4148853003e 0x10fc49d44058ab2) (w 0x105c36986250e9a 0x276c3a7844d066a 0x1d243798753003e 0x150c14089e4866b)) (q (w 0xf8a312c46912ba 0x13ea49dc3b50196 0x1214233497587aa 0x18ee242863a93b7) (w 0x14a24f6c3f30869 0x232400f49ef88fe 0x27d60b0843893e7 0x222616588890a99)))))) (q (q (q (q (q (w 0x27d6414885313e9 0x27ce4f987510726 0x6ec4c749f7866a 0x26764ce853c93f3) (w 0x105c36981570809 0xcd619a874913ee 0xc02202c92707cd 0x6c431e49278596)) (q (w 0xc0a31ec4db09be 0x19c2ad49f78596 0x27ee44f859b013e 0x27f6292829d0a7d) (w 0x71a4ffc33d0a51 0x28062b185af8b5e 0x280e342865d09f5 0x235a502c9d30e8d))) (q (q (w 0x26041f148d793e6 0xd343a883150726 0x1404286809f12ca 0x1c3c22b844109f6) (w 0x17ac31885ed0762 0xc563a1874b068a 0x246c4b3c1e912cd 0x14940dd843d131e)) (q (w 0x13a42a186250a1a 0xec4261847f12ca 0x101c1f983149237 0x187c32e89bf0812) (w 0x20a434285ff0c26 0x1d4c19a801f0762 0x100c4e943158922 0xc5619a83150e8e)))) (q (q (q (w 0x130c245894f09d1 0xa9401880fc929f 0x26fe261897e8063 0x14944c782a51395) (w 0x136c237853d0a86 0x25fc4f9c4a9098e 0x1d441c986230872 0xdbc201844b137e)) (q (w 0xc5419a88110c9e 0x128218ac01f11ae 0x13d42ae48d78896 0x1d4443883930956) (w 0x1d4c19a89050696 0x12c42f144f58e9e 0x126c24a83170082 0x11fc3a6843f08b6))) (q (q (w 0x18d432088a109ea 0x24b41d783b70c3e 0x1d2c48288290d0a 0x1d4c00f870f0e86) (w 0x11bc19a874f0696 0xc5c294801e862f 0x263a18bc3150eae 0x270227ac2e505ce)) (q (w 0x11fc3a889050762 0x7c387874308ae 0x20a430f85ff0696 0x1d4c19a83150e9e) (w 0x1d1c4d889048abb 0x10fc22d83110626 0x1a1431a855d0e9a 0xcd418a874f0ea6))))) (q (q (q (q (w 0xec4502455d88de 0x1d3c3a98403120a 0x4524d8c335062a 0xb042c5892f12fa) (w 0xacc3a081c70b66 0x14f428684fd043e 0x4040e081df0082 0xedc20584950936)) (q (w 0x241430f865d0c82 0x10fc4148685125a 0xc5c2ae89b10e9a 0x1d3c1a58753003e) (w 0x265208ac335062a 0xe3427741c7875e 0xc5632e86848583 0xf9a18bc38d09d9))) (q (q (w 0x22a42a643358672 0x1adc0b58939076f 0xcd22aec2850542 0xf1428548a9877e) (w 0x24e62548556925f 0x4fa27ac4f513e1 0x5ac21d497d8186 0x265615086b707ee)) (q (w 0x1cfa4d8c393134d 0x272a13fc27f1286 0x10624e0c98f0546 0x12243a849cb8806) (w 0x1a5c0dd89c893e3 0x13c61c6839509e2 0xff40ca89fb0e41 0x9d413b838f0de6)))) (q (q (q (w 0x10dc21c80e30d6e 0x223c281874d0e7e 0x9341b8855d0e22 0x1d5c38787430e96) (w 0x2fc4a286850ada 0x14f428683bf07d6 0x1d244548543050a 0x45440886231396)) (q (w 0x87c13f455d803e 0x157419384490a16 0x2fc4548543050a 0x7c1df83e707d6) (w 0x9fe08a89cb0e92 0xd5c18984850e99 0xe444f685e70bf2 0x124424487510726))) (q (q (w 0x1d5c00f87430e96 0x204432786231396 0x9fc3a388290bfe 0x26c44f8435788de) (w 0x7c23783570e9e 0xd5e408864f0eae 0xe4618883130c91 0x14342a484b713a1)) (q (w 0x1d2c1c989ed0a7a 0x272c3ab801f0e86 0x17fc40886770c46 0xd5c1c884911052) (w 0x157608a827f0e8e 0x10e41bc89671381 0x139c274838d0376 0x150c28685490952))))))))) (q (q (q (q (q (q (q (q (w 0xe442ae87510a7a 0x188c08a8757003e 0x20a42ff88110cee 0x9fe1ab827f0e8e) (w 0x1d5c00f84ab11c9 0x1d3c1ab88110cee 0x275c21c427f84fe 0x153425484f10eae)) (q (w 0x150c28685210a92 0xd5c13f87510a7a 0x45440886230cee 0x250213fc757003e) (w 0x13144fc435782c2 0x150a1bcc4e709de 0x13d449c4391850a 0x188c327843909b6))) (q (q (w 0x23dc1c9881109e3 0x45428f853d08de 0x155a2aec01f04fe 0x15744f845e78992) (w 0x45413f851f0a7a 0x2584282401f803e 0x9fe1a18674822b 0x1054080814b0e71)) (q (w 0x209c30583dd0752 0x17c21b862d0c46 0x157619684668297 0xf74203838d04fd) (w 0x188c309861f086a 0x7c3a288111052 0x74a305c3b104ff 0x254c1c3464983da)))) (q (q (q (w 0x1d3421f845a8ceb 0x1ce61c188630622 0x16d2454c1a91039 0xfba106c20d0b3a) (w 0xf9a2dac32f104a 0x23961d488258642 0x1d1449cc3211365 0x25862018941803e)) (q (w 0x259e29e850d13b1 0x26c6039806f111d 0x272639085f506a9 0x136c250846f1339) (w 0x130c46b499d93e6 0x27fc4ce87511236 0xda41b384390cea 0x1d0c3a584911392))) (q (q (w 0xd0c3a983b10e8a 0x35439648d78086 0x21ec04c86f30ab6 0x19d4188805f07c6) (w 0x1c3c3a18383070e 0x1d42396c01f0e8a 0x21ee237847f134e 0x21ec2a1899506c5)) (q (w 0x11bc18c845a90f7 0x143404f853d0ab6 0x246e21f84fb0a02 0x13ec280824b0a35) (w 0x18f41d087508497 0x1d3443d824b0926 0x1994396838d1236 0xd2439085ed061e))))) (q (q (q (q (w 0x1d2c46b874f089a 0x7c3a2870f0e86 0x193c31183f30a5a 0x18d430985711022) (w 0xd0c30586850cba 0x187c20384090086 0x92e3a983b11052 0x1cfc114816112f1)) (q (w 0x14342a089950693 0x271a31ec4fb0a02 0x131c2ab472d87ee 0x1d1a43dc9c109ea) (w 0x10e2125c9610496 0x1a5c379815f101e 0xe3402f89b1029a 0x1d141ac83830716))) (q (q (w 0xe0a407c0bf003e 0x266a46bc3590646 0xa040d1491b87ee 0xe2c2a18027036e) (w 0x235c1918909090a 0x1d2400f874506b2 0x8242b540278496 0x113424286248503)) (q (w 0xafc20a4027804e 0x13444781d30782 0x14f215fc5b5070e 0x18964ff8551067a) (w 0x128425381ed057e 0xc4420242bf86b2 0x10fc39c845b06b6 0x239427d44058b6a)))) (q (q (q (w 0x1014237853d0a1a 0x1ce63a9874f087e 0x1cfc01b822b0ad1 0x38438885f30a02) (w 0xf9c1f7831b0752 0x116c22e83110042 0x17ce3a3870f0e86 0x1d5c27d831f1355)) (q (w 0x11bc29e89670a1a 0x10e40b586b70be6 0xe3439c431f8e8e 0x19dc31a865d063e) (w 0x10fc40886850c46 0x1d143a382bf0e9e 0xafe3a98749003e 0xce429e85510a51))) (q (q (w 0x112c1ac84a10706 0x112c1ac84a10c4a 0x24042a38974863f 0x13b410089530606) (w 0xd0c43884950952 0x116c18883830712 0x1d143ab852908de 0x20442ea843f003e)) (q (w 0x1904342865d0c6a 0x151e3a9874f125a 0x135c16184f50605 0x12a42ea84f10aae) (w 0x1bcc02081448c4b 0xf6c4db85ed0ad2 0x13ec27e83ad076a 0x1d4425686250a1a)))))) (q (q (q (q (q (w 0x125424d8489091e 0xe0c1c4834300be 0x11bc22d83110632 0x1d1438787430e96) (w 0x20a42b8843f003e 0x1904342865d0c6a 0x22d218cc811125a 0x227c0ca81930076)) (q (w 0x34c0b0859b04ee 0x26dc0eb82230de6 0x13f44c7873f076a 0xa1415082a509f6) (w 0x14f42a1850d0a4a 0x151c39686b70632 0x10fc38787430e96 0x19742b688110c46))) (q (q (w 0xc663a9874f0d0a 0xc622a3c8110c49 0x1d3422582bf063e 0xc6600f87450e92) (w 0x14344ca834909f9 0x116c237853d0a86 0x10e421a863d07aa 0x18d432e8319071a)) (q (w 0x10fc40886850c46 0x112c15f831f0e9e 0x92c3a480270e9a 0x9e3a9801f0e8a) (w 0x218c2da89a30711 0x10c4e4424b865a 0xc660a186f2857f 0xfba18fc35912e5)))) (q (q (q (w 0x2614196824b015a 0x1d1c329860a8497 0x2fc0a683188693 0x1c441f7414d80be) (w 0x13602683868633 0x9c3a489410691 0xd6433843498ea6 0xf9c056880e8c17)) (q (w 0x1d143058321107e 0x254c0a5460b803e 0x1d141c183870622 0x194c4a48747003e) (w 0x9c00f874506b2 0x1d120a5c3490c16 0x1ada1a4c01f0496 0x182e1ff83ef0a06))) (q (q (w 0x11342ae833d0691 0xd2600f87450296 0xc8c2aec9530711 0x7c3a289010c4b) (w 0x1cb6287854c8c7b 0xd2432989490c79 0x19bc21b4349804e 0x101c38889328c7b)) (q (w 0xe0c1c48343009e 0xd6c18c466f8642 0x240418cc3210706 0x1012388c01f0e8a) (w 0x6d41d484fb0a5e 0x1d144a084030e22 0x197431a843f003e 0x1d4c3aa874d0d0a))))) (q (q (q (q (w 0x1a5c4e18956836b 0x1d4427d83a50752 0x1adc2f984710a5e 0xe3421a843907fe) (w 0x7c3a283d3036a 0x18d44088623087e 0x1d543a686850cba 0x76424b41b58ea6)) (q (w 0x6ac0c284af09ba 0x144c29d845d0bd6 0x24fc23883990a22 0x1c3c3a1874b0ea2) (w 0x2044336864f087e 0x24b432086850c6a 0xe342ae44058e9a 0x1142f145f3886a))) (q (q (w 0x12a424a849706ce 0xed400e846f09ce 0xf741f0845b075a 0x10142f9831108c2) (w 0x194c4808435071a 0x1d0c3a581b50e8e 0x10fc00f87450e1e 0x20a430988110c46)) (q (w 0x24b432086850c6a 0x1d4c3a787550e9a 0x9e013814b0692 0x11720a5c2050501) (w 0x50a0dac4750326 0xd0c1c3428181a6 0x1d22202c9b10693 0x20a430f866f0632)))) (q (q (q (w 0xe3421b801f0e8a 0x201a18cc815086a 0x25522f9c323090a 0xc4422d471185e2) (w 0x254c2ba838909a6 0x18c4221838d02c2 0x1d2c13f83ab0bd6 0x1d1424884f30e86)) (q (w 0x10d41cc8437003e 0x19d22bac6850c6a 0x1d1c2ba874906b2 0x1d3421b87570632) (w 0x10d41c687510be6 0x7c3a28027102a 0x243c48e84068633 0x15ac31f847a8aeb))) (q (q (w 0x137c0d881e108f7 0x146233ac25509b6 0x15d239cc5eb0cce 0xf0c3a489b10692) (w 0x15242868505077e 0x24b433b861f0c82 0x92c22488111052 0x1d3c255801f0e8a)) (q (w 0x25441c4480f8ea2 0xf741ef831101a6 0x152412a8739079a 0x204441486770c26) (w 0x1d2c388873f0cf2 0x12ac00f87450e86 0x203c3a387510e9e 0xe341ce83990d2e))))))) (q (q (q (q (q (q (w 0xc6440a8437086a 0x1d4401384f30eae 0x23dc43d43198eaa 0x147c40a84370a82) (w 0x5344948406901f 0x18b4413838912de 0x218e19686230c32 0xd0c1c5814d107d)) (q (w 0x18b44138863080e 0x195c19686230c32 0x1a5a32bc9850752 0x218e0b6824b0746) (w 0x7cc04646578cae 0xcfc1e185571362 0x23dc28289c109ea 0x1a5c22485410a7a))) (q (q (w 0x5441c6839d0496 0x1d1440a8437086a 0x203c28f8751003e 0x7ce01387550632) (w 0x44c0a2801b0639 0x20a42b880d30cd6 0x118e231853c863b 0xc7437980750712)) (q (w 0xeac28285a30be2 0x1d0c3a5827f0752 0x115c1cc838d0a3e 0xe7434b87110e7e) (w 0xd5c3a08751086a 0x205421b801f0e8a 0x1bcc03a88de863b 0xc743a482d785ae)))) (q (q (q (w 0xe3421b801f0e8a 0x205421a839d0d2e 0xc44344431d8ea2 0xd5e00f87450712) (w 0x141c1d480b31362 0x1a5c18e84490a0a 0x205421a838d073a 0x147c40781f30e8e)) (q (w 0x7c3a287550632 0x92a0f9c751004e 0x1d1440a8435071a 0xea413f4319803e) (w 0x1bca18ec7470776 0xc4403a83e101a2 0xe0c1c385690777 0x17b42ba834306a2))) (q (q (w 0xe741cc850d0d2e 0x190421a8549071a 0x188c33b86130c3e 0x20a449683ab0766) (w 0x1d3c255827f1022 0x1c3c3a1874b063a 0x7c3a287570ea2 0xd64029431d8e8e)) (q (w 0x63c4c9887089eb 0x145439085a50bea 0x190421a85490732 0x204449686230cee) (w 0x1d2427a874f0956 0x1d2c22b8319063a 0x13cc00f87450e86 0x7cc3ab852d0ea2))))) (q (q (q (q (w 0xe34337431d804e 0x20a4311861f086a 0x7c3a2898b1022 0x9344f4841c89eb) (w 0xefc1ac894b082a 0x1414286893e849b 0x1d241df824d0892 0x7cc00f874509ea)) (q (w 0x137227ac31d004e 0x15d60c2854f03c2 0x11742f581ab134a 0x10d429d843d0732) (w 0x19b433b86350a0a 0x143428b86230c9e 0x204434283a90756 0x1d0c3a5827f127e))) (q (q (w 0x1d443a684710e1e 0xe0c18889e68beb 0x184c21a838d0732 0x204441485150c46) (w 0x1d241ac8751127e 0x26c2335c01f0e8a 0x13cc3354689878a 0x7840d6856a8cd7)) (q (w 0xe642f684dd0a76 0x145c28a864f0cda 0x24fc4088679129a 0x17d4335874f0956) (w 0x1d3423884f50e8e 0x1d0c3a58757063a 0x7cc3a880270e1e 0x11bc1918806863b)))) (q (q (q (w 0x201408a850d0a6a 0x100c00f87450c4e 0xe3431244f5888e 0x1d1427a8437086a) (w 0xeec48944f5803e 0xd0c1a88383070e 0x63c30384d3092a 0x1c8418785a50cca)) (q (w 0xe341ce83990d2e 0x19b43098641086a 0x20a449683ab0c46 0x13d43a7827f1022) (w 0x13cc38787430e96 0x1d1422b85450ea2 0x1a5a0c7c747003e 0x10d41c6839d05ae))) (q (q (w 0x63c3a48815086e 0x1d4400f87450632 0x63e013831d03e6 0x204433688b90a75) (w 0x11c440a84370e22 0x7cc0c787510e9a 0x9541cc8738831f 0x10e20f9c5490cea)) (q (w 0x9fe125838d10c6 0x2044327867703e5 0x17cc3a784ab0cf2 0x13cc38787430e96) (w 0x1d1c1f984570ea2 0x1d543ab881504fe 0x10220f9c01f0e8a 0xf3c39c42d79356)))))) (q (q (q (q (q (w 0xd741c3430f84aa 0xc764d8888f0633 0xe341ce85b50d2e 0x153c187854886a3) (w 0x21441d1866e861f 0x20941e183510872 0x9343a488290c3e 0x9c00f87450e8e)) (q (w 0x241c3a4424d8ea2 0xf541c1834306b2 0x18c4221845b0622 0xe6418785eb09a6) (w 0x12443a1874b071a 0xc9418e43ab87e6 0xc764d883a30712 0x2dc06cc0d901ed))) (q (q (w 0x59c0b086d30de6 0x5b434b81510066 0x10e40b68697063a 0x1a1433b86350756) (w 0x1d343a884f31022 0xfdc35b801f0e8a 0x1d5c0f98815049a 0x1682126c027031e)) (q (w 0x137c332847303c2 0x9541cc851909b6 0x19dc2a4830f079e 0x12ac40886790c9e) (w 0x7cc3a6824d0e9e 0x1c3c3a1874b0eae 0x63c3a8802709e6 0x20dc11e82f483e7)))) (q (q (q (w 0x26c403980750a12 0xe7420386970752 0x204441484f10c3e 0xd743a4801f0e8a) (w 0xe0c1c4834306b2 0x7c3a28339067a 0x14f423788f70ea2 0x1d5401381f30a3e)) (q (w 0x1d1432b827e849b 0x9343a78027003e 0x9cc06a819884ff 0x15ac2d6824904ea) (w 0x82418085eb0bda 0x15b426e84330732 0x151c2ea864f09e2 0x1d0c3a588110d0a))) (q (q (w 0x14f423782850e1e 0x75c150873f07e6 0xfdc35b82a3131e 0x9fc3a388f70a82) (w 0x147c0c7875108ae 0x9fe3aa802703e6 0xd0c20784070e91 0xe7434b89b1070a)) (q (w 0x204441484f10c3e 0x147c3a8801f0e8a 0x141428380b30752 0x9fc2248339067a) (w 0x14f447b846f049a 0x9c3aa81f30a3e 0x3744fa86f283e7 0xcb412583ef071a))))) (q (q (q (q (w 0x14b432983ff0d6e 0xafa06ec01f0e8a 0x136c204840706d2 0x2044414864f0c3e) (w 0xefc1e1874906a2 0x1d2c24888250752 0x11c400f87450e86 0x1174010831a8497)) (q (w 0xea420384930c6e 0x12b42d185f1104a 0x11c43a1874b09b6 0x204432787510e9a) (w 0x1a1431a88290c3e 0x1aa126c01f0e8a 0xdc22f8143032a 0x140c18886f30e7e))) (q (q (w 0xf9c4e180bf01c2 0x1014203427f87d6 0x15f413f83a90786 0xe741cc86970bda) (w 0x1d2c126838d0866 0x1d3c23883f50e86 0x1d441fd874d0496 0x18d4414861f0ae2)) (q (w 0x194c1ff86b70d0a 0x37400f87450a5a 0x92e19087f081bb 0x194c12580dd0e91) (w 0x1d140c781f30a5a 0x245a06ec027003e 0x19c20c7c3a10912 0x9361a181f38742)))) (q (q (q (w 0xde213fc3c307d5 0x122429e85430a42 0x63c00f87450742 0x374013801f0e8a) (w 0x147c42742bf8eaa 0x9c3aa82bf064b 0x34c40042bf81ba 0xde6190883486a3)) (q (w 0x16d41c489a30705 0x20941e183a10642 0x9021d5c01f0e8a 0x194c48043bb84b2) (w 0xeae1d584058a5a 0x263c37980b901b1 0x226426281610436 0xc742ae833913aa))) (q (q (w 0x1adc01981510742 0x2e60b6869702d6 0x25c41c486891069 0x2e448b84490672) (w 0x1a5c35b80330a3a 0xeac1d0816d02d6 0x7c3a280dd004e 0xfba05cc2bf0a5a)) (q (w 0x10dc3168827029a 0xe241c1804f0c16 0x7c3a283a10642 0x130c44e40d9880a) (w 0xc761d0855c829b 0x254c29189eb06ad 0x1324224821b131e 0x1d1c32988491132)))))))) (q (q (q (q (q (q (q (w 0xc74190833913aa 0x1adc34b80330a3a 0xe8406c816b02da 0x37415f852d0172) (w 0x7e013801f0e8a 0xe2a013c4850a79 0x71424d40b98662 0x376309865e81b3)) (q (w 0xafe24382a50a85 0xc1218ec32313b5 0x175421d853b09b2 0x1a144088853100a) (w 0x18a427043319052 0xe0e1d883de86af 0x223a1d5c3b107b9 0x143c434440586b6))) (q (q (w 0xc841e183e68867 0x13c620783e68927 0x14f227ac4f31191 0x147627385038aa2) (w 0xaea2a3c5250a81 0x14544d2455d8ae6 0x424204457d8a2e 0xac056817c8be3)) (q (w 0xdb41e8824e8be7 0x4b409581ad03c6 0xfc41c08414849f 0xa6c3b643818782) (w 0x17d622384a687e3 0xe2a168c2d10a9d 0x104e471832f0826 0x15a2303c32f07dd)))) (q (q (q (w 0xc02305c10b021e 0x1532312c29705aa 0x18de16a830104a2 0x194e08681110acd) (w 0xa5616282950601 0x1cfa32bc1f908d5 0x1ec1c5466b85e6 0x19c633586f48cdf)) (q (w 0x10ca33ac19b08d1 0x12a418b46798596 0x6960dc81a4862f 0x1a2638a8837125d) (w 0x1a5e11b85210a0d 0x12e054804b0e29 0xe2a35bc8c7112d 0x230c448832f1156))) (q (q (w 0xcbc03983888da7 0x1c4611484fc8e1f 0x230c1c586d30d6d 0x1ade44888330782) (w 0x9da2fcc59f0bf1 0x143414284fb115a 0x1ada369c53d0a86 0x103c44888c30642)) (q (w 0x230c44888251066 0x1d0605581808d6f 0x142c282825b0481 0x1d361df850a8e97) (w 0xefc282825b0a15 0x1d3c120850a8e9f 0xbcc35b4751877e 0x11b40dc81a28eaf))))) (q (q (q (q (w 0x594181480f88ce 0x1d5c46641658592 0x20ce193880e902b 0x192625386490941) (w 0x20de21187570e89 0x11b203cc0790d6d 0x38c4324851865a 0x218e35b883700f2)) (q (w 0x219203cc079106d 0x205403c81210702 0x1e643186b7106e 0xa3435a80bd01f1) (w 0x59c45840bd850a 0x61c3a88603017a 0x1c5438c86210306 0x2f42098744817b))) (q (q (w 0xbb417884230eae 0x53c091811b0202 0x2f635b8079102a 0x1d1a08dc31108c1) (w 0x2f62108757017a 0xbb621087570e8d 0x48c1c0c81b0829 0x1d14073888f06b6)) (q (w 0x1d5c35b80bd05da 0x2f603c8423102a 0x2f409089e3029d 0x20543ab86b700f2) (w 0xcb440740798842 0x1d5c47688cc817b 0x104c40a414f8d6e 0x1e435b8147029e)))) (q (q (q (w 0x53e190838a828f 0xe02209c65b09fd 0x1d5c466814706b6 0x1d5c07180e7111e) (w 0x8a413940e78d6e 0x53c1e08404828f 0x107c303874907d6 0xfba073c75701ce)) (q (w 0x113c45a414f865a 0xce41f7432d861a 0x1d5c07388f08703 0xde641f837881cf) (w 0x1e435b814901cd 0xe341a4407985da 0x52623f846881cf 0x88611082cf056d))) (q (q (w 0x139a167c43f09f9 0xb842ab42ed8912 0x210412b8695098e 0x1414059854111ee) (w 0xf7a1a4c51f0a0e 0x41436d43df81a6 0x1b9a202c7730df6 0x13fe3bf8707020a)) (q (w 0x242a310c4c50945 0x1e400f46b581a6 0x21043a4c2eb0d6f 0x141c28280b30a82) (w 0xb2c46885588eaf 0x340048718902b 0x342e9481b801e 0x13a241bc00f0012)))))) (q (q (q (q (q (w 0x18f429c4863899a 0x95c13e82a88c7b 0x131c251427d836e 0xffc36042a98396) (w 0x130c27446c18f8a 0x21a646c87a690cb 0x1d92438c51f0aad 0x14344c8487b887e)) (q (w 0x132e2658556911f 0x1c6038806d0ba5 0x13a2310c1cb0c41 0x1cc2e948918376) (w 0xe4c21c407380de 0x22ae01980f6912f 0x13a22f0c5e10ac5 0xb7c2ab48b188fe))) (q (q (w 0x197428042df8a4a 0x230e24484ee9173 0x14f2463c5250a79 0xb7c27188c309ca) (w 0x154444842df8a4a 0x138e24588f70a86 0x20da18ac31509f9 0xc5216fc2df09c6)) (q (w 0x1bd43818229112a 0x11340db829f08d2 0x1434245894f0a86 0xb7c37b851f0e12) (w 0x155a14fc8f700f2 0x122446342df8986 0x1bfa14fc29f106e 0xd2c20543158696)))) (q (q (q (w 0x13960e586f289c7 0x20dc448c19b0de5 0x121c4488468912b 0x7443794891906e) (w 0x40a466c4a71193 0x111c41b81d30336 0xce44f248d180aa 0x8f446881890396)) (q (w 0x20da468c4470472 0xcac2e944e589ca 0x73a468c05511a2 0x174a0e7c8d10556) (w 0x174a199c3330786 0x142c195897f078a 0x111c24f8055039e 0xd7c2e941cf8646))) (q (q (w 0x181630288d1878a 0x25c412d84c71129 0x40c30285050a16 0x128c19183270656) (w 0x23340e7c447039e 0x15444b8425b888e 0x1cc244ac3c50a0a 0x29c07d86b107f2)) (q (w 0x8fc28583a90be6 0x6740cd86f50c92 0x7b42918837036e 0x143422384a70276) (w 0x67c1748648833b 0x1ac41fc87310dea 0xea42f980a701f6 0x14340ce8971107a))))) (q (q (q (q (w 0x96c2e98895022a 0xcec08186fd10ce 0x73c09d83270656 0x45619184470e16) (w 0x4ec25381ed1121 0xc8c223832b0c0a 0x67619981150a42 0x2794017823d0ba5)) (q (w 0x19dc2a441b788d2 0x72c25188110952 0x22442238189036e 0x142c242832710ce) (w 0x111c2868521033a 0x67638681150646 0x6de28382350ead 0x9ec12041cf888e))) (q (q (w 0x111c28285070166 0x8f411d8756847b 0x111c0ce8507039e 0x210c43f419d822a) (w 0x8d44af8837098e 0x111c28f83490a0e 0x40c0cf86f2839f 0xbac1b14103888e)) (q (w 0x111c2908241090a 0x4540e7819d0016 0x111c08187570206 0xc9c3024103822a) (w 0x6740028323094e 0x40c2858115039e 0x73c0ce88c9088e 0x12040294103822a)))) (q (q (q (w 0x8d428380538a46 0x7440e6880f106e 0x11b40dc800500aa 0x4560818807088e) (w 0x74c05981a10ba5 0x148434b85050a0e 0x174c0d081d2833b 0x141428380b3046e)) (q (w 0x127c41b8053039b 0x111c23681b903da 0x14e08a8103100e 0x73e0cf82e903a5) (w 0x1874402828f0a6d 0xf0c37f885b080e 0x1bcc0d085d311a2 0x25c41d481cf0dea))) (q (q (w 0x734385850d0a46 0x111c236818d033a 0x454081880708de 0x1394029813b0686) (w 0x201c223846d0372 0x19a423c40538206 0xe5c0478690822b 0x193c26e84db0402)) (q (w 0x1bfc37d84291022 0x234445e835d0092 0x141437981a10ba6 0x20dc19e833f0a46) (w 0x11bc26184c70e0e 0x40c403846d0372 0x14c25184a9094e 0xbac120413b888e))))))) (q (q (q (q (w 0x141c379818d033e 0x634081846d0a56 0x14c251813b099e 0x40c4038485088e) (w 0x4ee08188070902 0x25c20cec10313b9 0x8e441b84c7090a 0x201c23681b90166)) (q (w 0x111c02984a30206 0x131c295413b8276 0x148c26741cd906e 0x141c24281cd031a) (w 0x14c251819d0276 0x40c403846d0372 0xa0c1f74053888e 0x4ee1ac83868207))) (q (q (w 0x25620cec077070d 0x1a1a0e6c16b051a 0x1b220e7c43f1042 0x1afa11ac3f507ee) (w 0x8d611a87b707fe 0x218a11bc0530e11 0x54c4be423b8916 0x8f619c854282a7)) (q (w 0x5b4348425b87ce 0xe4c3ae427b82c2 0x2ec07f42838ed2 0x3fa195c2a305d3) (w 0x1dc4d84333867e 0x1ce03a8072867f 0x1a5203ac42b12d9 0x10bc1ef4363801e)))) (q (w 0xe0e2138382872f 0x26221efc4291229 0x10844f643f98862 0x10ae215882e8863) (w 0xa02267c42f1275 0x10944144281885e 0x9cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,1425502),(19,16712106215),(24,9187239745015581425809),(35,6494024117452704669832),(37,62871780391747587306209334),(38,936862535503929483),(41,1094503917570736158),(43,61057026490673648194666635),(56,6457072074813548388382),(57,932325396946477086),(58,1558295503815794719),(60,95),(62,1342130966025822218),(92,1040445326933213319),(94,69823804979453883109982342),(108,13355924648406880313355),(110,3039575),(115,113808983597131),(129,118210789040295),(138,15053101674829869383732),(141,1612398074918617126),(157,1058466322915647630),(163,11437499272096421175334),(164,1121528813870399654),(165,15089945614031377539106),(166,139104396075184),(167,127008023109782),(169,86441664338046867269173273),(178,1441184319573041169),(184,127008022642823),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,99515601338502),(199,1135044011470176463),(203,97313087782944),(204,1324114368224616454),(206,936862535503962257),(209,819750800968704134),(210,1049465169229701254),(217,8966104026352293486731),(218,13208413748962376736809),(219,1121530463943147701),(227,284756435538809092576119111686),(228,1139543212648227026),(230,51680737886233),(231,4243233078744483151910),(233,837765199746654346),(234,1053944578930204810),(249,132505581248714),(262,277328793864097631546246447120),(272,11585118260682304167978),(279,11289668611578937106450),(280,282280554095039643588122443794),(281,11289920815357093109778),(282,136353804386393),(283,1058472916629209118),(285,76171514199766510232502441),(286,16711737528),(288,837769598330101906),(289,1089973376620331187),(293,133605361377487),(294,132505581248587),(295,3166841945927421353194763392032168516887224346),(301,136903627784376),(305,16645005501),(306,3468348191421851975702),(317,10604380193),(318,136351858450599),(319,133605092409491),(320,10551929453568162258958),(321,1080977172481056822),(330,1441184319908610073),(335,9335174030106943537182),(340,1139539913509036205),(351,136904701190297),(352,132506721845329),(359,13651113095330943262770),(360,1711436585125765149),(363,12766115255396575436826),(367,1139544862318485692),(372,6789217058629136621704),(374,136905372827856),(391,7707625170669437038700102599409730),(394,8043492043707663343646),(395,132502963200081),(396,1058460275534053515),(397,1468220762757849094),(398,136904701657295),(399,9298240006267967594703),(402,139104933011697),(405,9187293788211378331784),(406,245127845437653925773738852358),(408,4464621024278556901408),(409,1049439878985752724),(410,15638126802),(415,113809252556943),(419,626471110829865676385589772476),(420,9335174031210683580598),(422,247615514018881117781284241414),(424,86441553801713007995387935),(425,12175256455500821782538),(426,12175328513094859710474),(427,1589832797848731696),(433,98968060395688),(440,15503909074),(444,1053962174002225302),(448,15638126742),(449,12618090910408166268950),(456,16712007737),(459,12617969311018801094687),(469,103367400751576146292432966),(475,563013729122713632),(476,12470404365078758055954),(477,851282596369686674),(478,12470512453668838203410),(495,12765628834200219279389),(504,1116992766971658265),(508,10551893412126692425745),(514,7600896314770914394139),(521,1878064824006098994),(533,10551947470165694996494),(536,193519885656144),(537,37783396492985339107278880),(544,194620672491619),(545,194621209395299),(546,10551929453568162258970),(548,15705358563),(549,16242229475),(550,16242262243),(561,1121530463137849543),(572,13724936101522781667380),(573,297137347494842329581366870050),(574,1621361844068098088),(585,133605092876435),(602,226503153811488),(604,1094507216374653143),(606,14610325769466728251436),(607,13429788191944845393964),(608,13429788193594314162220),(613,9335151511563211866284),(615,12618090908207934595091),(625,12765628835850292420634),(626,3506207),(632,120410953310406),(634,138555177181299),(636,14020088509200169664563),(639,8855274911783164182555),(641,139104932962536),(652,13724918087124272185396),(653,13724936103172250435636),(654,1139547611097530576),(660,138555177189608),(665,124523824041331083014701088),(675,139104932528309),(684,3539038),(685,14351864145614343323654),(686,1950091627960025114),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,2312442300355490579888528234397714),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,63475173277808086433841299),(696,3514655),(697,3547451),(698,549959450738272593770551726788949766897698),(702,2535600817311215543855833111920674),(703,3481873),(705,3514649),(706,3547417),(709,3318043),(710,3416349),(711,3514653),(712,3383583),(716,963869287847886934),(717,423355959239458838),(718,14499591230488700059682),(719,14647165183078376472610),(720,14794739135668052885538),(721,1769969634775760962),(722,3187043),(723,139104933011640),(724,3186983),(727,1751932143837470730),(728,262473513392650549699564290058),(730,118211460325511),(731,3186995),(733,11326598117525976858630),(734,3350835),(735,3383607),(737,157786227474464),(739,3547447),(740,3383611),(741,3416379),(743,563001634427633696),(745,711649014735487006),(748,72846488431799447536992288),(751,3547457),(752,12064621012759039246370),(753,247613398103490317664657686534),(754,3219787),(755,1139544862318100653),(756,3285329),(757,1824012830304206914),(758,1837523629186318402),(759,3318105),(760,12765570287405265018909),(762,1094503917571096746),(763,1035908187906162790),(764,12212194965348715659298),(765,3383631),(766,3481935),(767,3514703),(769,1089951383434608754),(771,118211392749703),(773,123615100291544634567647238),(775,14020088512499107201081),(777,3514711),(779,1080944184179867760),(780,3383643),(781,2842911),(783,3514715),(784,1085496717980590253),(786,1441220608355901472),(788,3023201),(789,1116972981198831736),(791,1053922586415644778),(794,3449191),(795,1711543788650274848),(797,136904701657303),(798,4464634535077439012896),(800,3416427),(801,3481963),(803,132506655146182),(804,8670987639222433071242),(806,3357640720225304567830),(808,136349642858551),(809,122407096840658888262115334),(810,396360199998488593),(811,1044962120431968431),(812,13577366650333038248013),(813,3416435),(814,3449203),(821,12215115830),(823,932356186829086859),(824,12214255646),(825,9150548933140145455136),(826,1044962122311000233),(828,37783396492985339040170016),(829,1292566082363998234),(831,423371354281492506),(832,3383667),(833,68727262134332),(834,3440734),(835,3473502),(836,601707171482019217629267410998),(837,837771247530205330),(858,232759023588511171590498803726),(859,174),(864,1117012564556595289),(872,1441184320109936669),(873,616564261504849560192244039702),(888,20106703344301110340738612848971055138),(903,968388282986668167),(904,13651113095330338922551),(906,819735405792378934),(908,837749804301860922),(910,927821796849270862),(912,1747451636638908482),(914,981864992377716826),(916,51681073496096),(918,1711436585998639164),(922,1414162721943052317),(924,297140974715023048832253968436),(926,1135006073687965820),(928,98416425255046),(932,187),(933,8966135548799832473746),(934,1094498968963571890),(935,1094498968963571893),(936,73450582456316567458594962),(1016,133605361377478),(1017,1504246261309063238),(1018,14429085719),(1019,196819561537571),(1020,13893189774),(1021,2629919),(1022,51681073430560),(1023,1117024659184681049),(1024,10551947470165694996502),(1025,86447346669393529881427990),(1026,3449209),(1027,1094503917638443206),(1028,4464634545523806421080),(1029,8486484160886587252763),(1030,2892063),(1032,3383390),(1033,544999332895195192),(1034,563001634427650090),(1035,51682952740896),(1036,1080950781651853342),(1037,837768498281513018),(1038,247613398103490327562007412770),(1039,3481959),(1041,544992735825428536),(1042,14430126287),(1043,3547423),(1044,3506270),(1045,1080949679992578107),(1046,118210788794503),(1048,1288079525166702606),(1049,8523413693779313803398),(1050,1053962173532463302),(1051,810742502202261534),(1052,1396182408629731366),(1053,1441220604195176496),(1055,14430118038),(1056,837771247731761298),(1058,2629947),(1059,4611951761595084128287),(1060,1139543212648366288),(1061,1044962122311065775),(1062,1139547611231568050),(1063,16712106225),(1064,1040455773166624934),(1065,3514721),(1066,2892097),(1067,176477925146656),(1068,127008022716551),(1069,119861130018911),(1070,2842939),(1071,2580767),(1072,1134987379708313724),(1073,9298244509318241452204),(1074,1139543212648366256),(1076,9298248997517256466510),(1077,2629943),(1078,1414228693312036890),(1079,2810143),(1080,1139547611231781052),(1081,2547999),(1082,1117010367546572857),(1083,1117010367546597430),(1084,3416445),(1085,8486321992267675230262),(1086,1139547611231699122),(1087,1094504467595583658),(1088,2892111),(1089,3416411),(1090,118211460325518),(1091,139104933011688),(1092,14020966784797604536352),(1093,138548934582331),(1094,1089973374874959933),(1095,133602609111123),(1097,8633787858466026315806),(1099,1585329197550264352),(1100,132506722033840),(1101,132505111175335),(1102,16175169712),(1103,423355959239426062),(1104,190221619118106),(1105,8634058125027579117706),(1106,8634062630277010899082),(1107,833263249520951440),(1108,2028448957263792763390713772957730),(1109,720660063086346385),(1110,3039543),(1111,1445688469694595098),(1112,1121528814205984944),(1113,16616688732438838669006218255830958086),(1114,2028404384168011861222355525255174),(1115,9298275992726473170974),(1116,1896078671618916402),(1117,1058466322848465038),(1118,129207784038539),(1119,1441218404903419936),(1120,1139543212648317098),(1121,136905372598448),(1122,13651108582383788974135),(1123,139104932921525),(1125,11585073225236054728730),(1127,13355960682153647882282),(1129,132506990731472),(1130,132505110683753),(1133,1058466323049865370),(1134,1711436585461702716),(1135,127007553347726),(1136,1094495120404332698),(1139,16711614569),(1140,16710967353),(1141,833265998635532440),(1143,127558852731046),(1145,133605361377430),(1146,1058466322915647686),(1147,16712106153),(1148,10551929440923711389721),(1149,123617277192007761833295906),(1150,309513421755047010233657466894),(1151,4612231017210527285304),(1152,6308954144),(1153,51683154083866),(1154,481936843282726991),(1155,6107578442),(1156,15503859878),(1157,232749654376493142173167042574),(1158,7505387856700126030729720984199195),(1159,13356005721448725102666),(1160,1121528813870252208),(1161,247615514129579597171806781446),(1164,2842718),(1165,12617996332616565317657),(1167,86441664356061815668711446),(1168,1040449725517127830),(1169,1292563883072307222),(1170,1657386792527921231),(1171,1441220604195176480),(1173,3468397745861227175958),(1174,3407966),(1176,68727262249054),(1177,118210788769875),(1178,1855551773738893372),(1179,14430027799),(1180,133055538454735),(1182,423370803921633306),(1185,423369154989801494),(1186,14430126215),(1187,62128715923535),(1191,1139547611097555113),(1196,51680804995104),(1197,13208413754460270772294),(1198,136904701657257),(1201,1040455772629418119),(1202,136905574195431),(1204,118211594076231),(1205,208923651973180),(1208,1135043461848514770),(1211,986403780672577675),(1213,11437373169657520209951),(1215,1062978719844090062),(1216,67963555842068352477073370509482319890),(1217,12322934004626561294410),(1218,127008023134415),(1219,1121528814205984976),(1221,6107627552),(1222,12507189738243388162054),(1227,132506655146199),(1228,136904768422005),(1231,277331515939669829996165742653),(1232,277330306866276245182980882466),(1234,2535581007852255610587576606720034),(1236,252563344687434976083396608006),(1238,16711614581),(1239,16711065657),(1241,133055538454726),(1242,7383693401798483610300883088785451),(1244,282280555275775397087943344146),(1245,12765628835850292445263),(1246,6308888608),(1247,9335137998015014060238),(1249,118211594150041),(1250,118210789040281),(1252,262473514573395310948597121034),(1254,175925887434777),(1255,62128715849760),(1256,454634856505791657618867499523742844371010),(1257,133056410894551),(1258,16175169735),(1263,15503909014),(1264,8966180598543021719758),(1266,8560329705972183711912),(1271,1135044011537342695),(1275,1441220604195110944),(1278,1139547610493149365),(1280,247605539200120032794440384522),(1281,522480785271013458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e2196c17b0659 0x115439c45f38616 0x187618489c88c0b 0x26920c4c1890475) (w 0x114c2be423b88a6 0x1a5622886f08afb 0xeaa210c4211235 0x108c44b43ab884e)) (q (w 0x108e2118946884f 0x1ff234bc4291209 0x15ec03546f18592 0x14ac283457b8ac2) (w 0x1cc621f845c8de7 0x69239cc3590ff1 0x1fba017c02f08ca 0x74a0d2c7db08e2))) (q (q (w 0x74e25184a100aa 0x119603f807b0ba5 0x13ea3abc34b0935 0x149c2f344fb8762) (w 0x340078182901f 0x3c0be48218012 0x17462d085d082fb 0x2e2417c4710a6d)) (q (w 0xefc4a240b980fe 0x210e1af8976907b 0x17b2433c96b0a81 0xcf42a148918296) (w 0x1024447854c867b 0x225618986fa911f 0x14e38480530e09 0x238244bc22904e9)))) (q (q (q (w 0x5fa028c05100aa 0x1c72464c00f0012 0x1c76007800d0012 0x2792466c1050dbd) (w 0x147c29f48d188fe 0x233608988cc91af 0x236606980c30d7d 0x1e435d83ff1201)) (q (w 0x42408986cc91c7 0x1ae4062875e8213 0xe9427748d991b2 0x23b619b87f091cb) (w 0x54a478c0d304ed 0x5641804153820a 0x9440c24905851a 0x3aa128c4550356))) (q (q (w 0x2c00282a3053a 0x24561478958853b 0x245e15182a50e39 0x23ea48dc31306f9) (w 0xe6432c48fb85aa 0x24761af84a68cb3 0x6620d0c1a112c5 0x7041104929803a)) (q (w 0x24be03b813a8443 0x24ee2b185a90331 0x156a49fc643092d 0x11fc29f4941821e) (w 0xa142a088748a7f 0x12f62cf84bc928b 0x1a1a2cfc2a30a81 0x15624a3c4ab127e))))) (q (q (q (q (w 0x584394455d8aba 0x1e440a4949884a 0xb2c4a486fc902b 0xb2c43a89489297) (w 0x1e4341494d8dfa 0xa142a0850d0596 0x150a4a5c94d1296 0x252c3ba494d88fe)) (q (w 0x25461e3850a9297 0x223a4a5c2f31295 0x10e2447c8791106 0x47446d4953873a) (w 0x255e067855a92ab 0x9924acc1c103fd 0x16624afc4250226 0x21924b0c2e505ce))) (q (q (w 0x24543db49638906 0x6fc0dd88d712cf 0x6fe10087b912c2 0x2ec13382a312cd) (w 0x84410a85990a46 0x169c43a42678402 0xe7442b8305050a 0x8040df82670f66)) (q (w 0x6fe4a587b90ebe 0x84c019832b0b31 0x245434f87b7041e 0x80420b885b037e) (w 0x99e4a587b90ebe 0xb14291c3991121 0x24544a489bd07f6 0x1edc43a850d1026)))) (q (q (q (w 0x1ebc3c488710aae 0x250a2ccc75f0e3e 0x6fc34f47b7855e 0x6fe133817300f2) (w 0x242133c05f12b1 0x2b407b48578066 0x4cc01a8509078e 0x258420b8553025e)) (q (w 0x14241d48902806b 0x22742cc87b2825f 0x216c089812f0aa2 0x6fc01a84170f5a) (w 0x252c3dc86fd0eea 0x4be28f88f6806b 0x10dc1d4884d0469 0x164444186230812))) (q (q (w 0x216c08988010b26 0xd446c84170f5a 0x252c3dc86fd0eea 0xf441b685e2806b) (w 0x10dc06480cf0072 0x504096812b0872 0x16442c68853123e 0x4142ea85d70bba)) (q (w 0x4ac4a283008257 0x1c7c3d7878900f2 0x6fe16486fd0ebe 0x1ebc3c480790255) (w 0x147c43a83010e3e 0x252c3dc875f037e 0xd436e82c90dfa 0xf3428d40358eea)))))) (q (q (q (q (q (w 0x6fe2d485628257 0x87c11480350f69 0x54a01ac75f0eea 0x178a0a9c1050cf6) (w 0xfc11ac3cb06ce 0x10dc21c80c9019e 0x200421580750812 0x17342b8861f10a6)) (q (w 0x105c3d681130572 0x1c7c3d7878900f2 0x414457436d8dfa 0x33c01c855a87a3) (w 0x41448f81410192 0x15c409681e30ac6 0xa1c15c85cd0b1e 0x1e2418183010516))) (q (q (w 0x4143af871f0f5e 0x1d7c1b686dd07a2 0x8d201cc0790dfa 0x10e406480cf007a) (w 0xaf403a8409086e 0x1864429813f0282 0x17542ee85910b92 0x217403a412d8226)) (q (w 0x156c01e803f057a 0x4fc0a080c9019e 0xebc20041e38226 0x220c3118409086e) (w 0x1ed40f185930b22 0x158c0c285ef0b4e 0xa1443a828f0516 0x1d7c38f87af0f12)))) (q (q (q (w 0x215a11ac11301de 0x1a7c3d98173074e 0x17c2b182070412 0x1ebc3c4814103c6) (w 0x78e10081130e3e 0x1f4103834b073d 0x16cc0c2814b0c02 0xd9c2f585ed0b46)) (q (w 0x10dc21c80450796 0x188c15e80750812 0x164c2c885cb1106 0x4b411a830503c6) (w 0x1b7420b87ad0226 0xe416382c9058a 0x1d7c38f87af0f12 0x22a201cc0790dfa))) (q (q (w 0x9c421b82c70796 0xa5418283670812 0x220c2b68623120a 0x16542c8812d04ca) (w 0x44c400864d0b26 0x1ebc3c484170f5a 0x54a022c28d0e3e 0x236402286dd0592)) (q (w 0xd403c80390d7e 0x252c3dc875f0eea 0xbcc37e81610dfa 0x1224281889c806b) (w 0x11623e845c8073 0x158c096c10b1281 0x54e06489568297 0x140201ac0350e8d))))) (q (q (q (q (w 0x1104095c4fd0256 0x158c2b585a50cd2 0x8d648488d283c7 0x614220851309f9) (w 0x2cc12042718c62 0xdb626184ec852b 0x4521d7c8d90df9 0x223a08ac56b079e)) (q (w 0xbbc01a43d18226 0x22f43fc44018e8e 0x44c43683d08883 0x11f61d388c287a3) (w 0x976130825d0aad 0x3ea281c43f0a01 0xe9c46940fb8066 0x14ec1e784788aa7))) (q (q (w 0xda426044798a6e 0x12041d384ee86d3 0x24b4320849a8b33 0x18fc02245a3887e) (w 0x1bf417987468b4b 0x17be14786d48b53 0xa02119c5bb0465 0x161c08c45bb80ca)) (q (w 0xc2c1f141198ac2 0x27c1194561860e 0x81c182423382f2 0x1112300c28b0b0f) (w 0xb7230cc0d31246 0x174612482dd8ba2 0x462318c2870ac5 0x150a33dc06700d2)))) (q (q (q (w 0x121c235448f891e 0x19441f886b88d3f 0x236406386b087e3 0x3446446bf87a6) (w 0x167e292859e8dbb 0xf5e30f83d70811 0x1bf610c821b06c5 0x240441483d70b35)) (q (w 0x1ab4147869887af 0xb0623782c08e3f 0x18a621386291249 0xd5e1c98357084d) (w 0xf5a3a3c55b0c89 0xa3c39443d78226 0x1d82394c70b0dea 0x267a3afc7ad01a6))) (q (q (w 0x1eb62a4854d06d6 0x102a42bc2a31041 0x24b44de888306ce 0x21761c6809290b7) (w 0x1d620cbc2c3032d 0x120c277486d8226 0x35e2c080d68907 0x160626382e710e1)) (q (w 0x239243ac0bb01f1 0x232447c21b091a 0x8a433f489180b6 0x22be21387689153) (w 0x71e20581c70811 0x102e15185210a81 0x22f614783f50a75 0x159a464c31308c1))))))) (q (q (q (q (q (q (w 0x17bc37548d3807a 0x1d7414787a88bdf 0xb9c172881a91af 0x2400786169213) (w 0x59c36d4923801a 0x8a41d885009283 0x252e0b386f0928b 0x178a0fac05d03e9)) (q (w 0x7a436e43ad875a 0x1df41ef86d683d3 0x1dfc417878287bf 0xd8c4a8482f8ef6) (w 0x1e14215870c92a3 0x25860ab891e92af 0x1ac24b3c16b0d8d 0x25424b5c16102d6))) (q (q (w 0x1c924a8c00f1042 0x25b6007800d0012 0x1af635e83ff0f51 0x1fba4b7c3ff0f05) (w 0x1aea1ffc6cb07fe 0xe4c3ff496f92de 0x1af621b84390d7a 0x5a60af81690d61)) (q (w 0x5a4348815b0d19 0x19261ac864882d3 0x74a4b9c36310f9 0x21bc40041d38986) (w 0xe4c40b49758706 0x255e4ab87c692ef 0x25e63c281130f8d 0x26006800902f9)))) (q (q (q (w 0x24c20bec4711045 0xfdc3d9497d8956 0xe7437349898d8e 0xfdc3ba468f8d1e) (w 0x238c3c143f78d76 0x2060408464931f 0x1afa128c17504a1 0xb8c484446584d2)) (q (w 0x10b6216891a85c7 0x25822f8c41f0be1 0x107c4a946bf884a 0x11ee228847a9213) (w 0x2802407c18d101d 0x10bc35a491b82ee 0x12f622984bc885f 0x22ca132c42504c9))) (q (q (w 0x107c1e8442582f2 0x138e21484e287a3 0x1a0a35ac21908f9 0x10a40e3441f883e) (w 0x10a61ca842c838f 0x1c0a341c1ed0db9 0x17f42164895912a 0x22ce2b08788885b)) (q (w 0x1ee23bac3f50ee9 0xc4449b47b987ea 0x152611d854892a7 0xe223bac7750f05) (w 0x5ac35d433f867e 0xc66037831892c3 0x4da0e8c1d11239 0xbbc00f491d82e6))))) (q (q (q (q (w 0x59c0b086cc9323 0x264e0b086fa82cf 0x174a4cac1610e05 0xcc046499b82c2) (w 0x61400b88d2933b 0x267e20b86ea91a7 0xb5e414861f05ad 0xb5a3aac2ef0ea9)) (q (w 0x140216bc59b017e 0x1324d1c17902f6 0xec4281404d80aa 0x26961e483ea8a07) (w 0x203a2c3c2990b0d 0x74e0e988c103d6 0x61c0c088c10de5 0x8c20c0c18302fe))) (q (q (w 0xa64106418783b2 0x8c6179801e83d7 0x2be05780b10a15 0x2c60b6816b0d19) (w 0xeb20b5c3a50631 0x11941d743ad876a 0x7e401181a2875f 0x13bc23583411136)) (q (w 0xc9c3f840238902 0x23dc47585068347 0xcdc1f343418a82 0x1bce03c87288d1b) (w 0xa6014802507dd 0x1bfc37d86970e09 0x1e408984088e53 0x226e03286ae8813)))) (q (q (q (w 0xb5a475c2cb11b9 0xb2c37942d78226 0x26ae0b086fe934f 0x23724d8c1610e09) (w 0x1e448042b18562 0x8c603c8230936f 0x26e603c899111ad 0x1a5a4e0c52112c9)) (q (w 0x1e42e749c78752 0x272603c89908b9f 0x24044a488790c1d 0xfe2307c079125a) (w 0x170e03c83950b86 0x9da4e5c4090e51 0xf424ebc2910326 0x26f21e8c5930b96))) (q (q (w 0x9ac23049d980f2 0x26ee4dd870488c3 0x1e744edc3930f81 0x11ac081802293bb) (w 0x20b2081c481064e 0x2ac285482d8652 0x26443a5c3eb0e96 0x40c22489cb0752)) (q (w 0x24b444189bd071a 0x264603c82310556 0xea41f580e10e95 0x40c22489cb13c7) (w 0x9ec155896b074e 0x1e44c889190462 0xb1434a84789323 0x1d824f2c301058e)))))) (q (q (q (q (q (w 0xa1414780fd01c2 0x1ef40b9803313ca 0x17ac08186a10cce 0xfec1c6838f072a) (w 0x26f42ef866d0d82 0x13cc2ac88111202 0x1c8c3dd878b0a8a 0x26ac081c0790f8a)) (q (w 0x8c420c89910f3a 0x11243a546a18836 0xea41f5837101c2 0x220c42986bd1396) (w 0x1e4155892d1052 0x1e420489ba8d7b 0x1e41b883a91232 0x272c4f1896a86e3))) (q (q (w 0x1e4155892d1106 0x1af44c983710892 0x273a1b8c6a10462 0xdc43ce87c11356) (w 0xdc603c82310d42 0x3da204c2170b31 0x20ca350c0b701b6 0x111c42c82f305e2)) (q (w 0x5340cb834685e3 0x65e03c84c30392 0x1c1a16bc07905ad 0xb5c35ec6fb0726) (w 0x65e03c89bd032e 0x1e44de810313b5 0x1b0614b85628207 0x10640cb81030f39)))) (q (q (q (w 0x40e1b8841b0462 0x20ce081823102cd 0x6f410d80ff0161 0x4cc17388210376) (w 0x7240a6834705ca 0x2c60a884c312fe 0x9f41b1803305d1 0x9ec4b588070372)) (q (w 0x11b426385510a0e 0x278422382f1064e 0x1b44cd413382a2 0x155c09a808b0052) (w 0xbf429b801f0a1a 0x249427084a90402 0x2044238864f0cda 0x58438587070d7a))) (q (q (w 0x1a844ca827b1326 0xcc03c815112d6 0x4cc118827b12d6 0xdc408188330162) (w 0xf0c34540298832 0xe0422483350a0e 0x14f42d382ab090a 0x22e20c80290a3e)) (q (w 0xbbc18087b70ec1 0x7c132862d0bbe 0x1f0437f8393084e 0x2fc14281970f3a) (w 0x1604410401f80f2 0x25ac15182a10692 0x12241c08231003e 0x23dc2d3808b0836))))) (q (q (q (q (w 0x1064014851f0a7a 0x130c1a381c8803f 0x90442082e88053 0x2c61c989668117) (w 0x17ca081c3a912d1 0x66c34f413587f6 0x66e4b088e2832f 0x4d20dcc4270efd)) (q (w 0x58421c8437071e 0x138c05089c30dee 0x66c1d486230c3e 0x1e0c34b88111052) (w 0x1dcc3be877907a6 0x271c282413580f2 0x147c013877d0892 0x1ddc20c84f3026a))) (q (q (w 0x18a2013c01f0ee6 0x4cc403877f08de 0x278419384b90952 0x4ce20c801f0ee6) (w 0x53417a821505c5 0x95416e40298052 0x177c4028301105e 0x18b431382050412)) (q (w 0x1dfc238842706ae 0x151437b81610052 0xa3c3bc87730e2e 0x1dec09487830eb2) (w 0x106c09984190462 0x1dfa014c01f004e 0x122425489610c52 0x14f412e82a308de)))) (q (q (q (w 0x160447b88210b4e 0xa41a4851f0836 0x106400f8773004e 0xbac3a2401f8e92) (w 0xa60b0870a804f 0x240a099c1610de9 0xc54382413580f2 0x6f641089728337)) (q (w 0x1ea200fc9c9003d 0x6440ff41c990d2 0x50c13b820100be 0x177c41385c7060a) (w 0x1e431e427d80f2 0x4fe03c813e8543 0xf720a1c0790285 0x1e421d42ab80f2))) (q (q (w 0xbc603c843685c7 0x5120a0c0790281 0x1e4203414580f2 0xc5603c843885fb) (w 0xf821a3c0790869 0x1e41f1435780f2 0xdc603c840c86c7 0xdea1eec0790a65)) (q (w 0x1e41be437b80f2 0xdfe03c837e86fb 0x242a1f0c079113d 0x1e447e43e380f2) (w 0x103603c88fe880f 0x250a20cc079123d 0x1e4408441b80f2 0x10de03c8812886b)))))))) (q (q (q (q (q (q (q (w 0x1a1221cc0790ab1 0x1e4496443b80f2 0x14ce03c882889c7 0x26022abc0790d0d) (w 0x1e449e455980f2 0x166e03c859a8be7 0x205a313c07913a1 0x1e40e7462980f2)) (q (w 0x18f603c8a02839f 0x1bc20e6c0790399 0x1e4404468580f2 0x1a2e03c89308d0f) (w 0x245233fc0790cfd 0x1e44a3469f80f2 0x1ede03c87fc8de3 0xf5a2d1c0790b45))) (q (q (w 0x1e442d43d780f2 0x157603c855c8ffb 0x252a2b0c0790ac1 0x1e4454480780f2) (w 0x5f603c817c9013 0x208a408c07912f9 0x1e4459481380f2 0x208e03c8976902f)) (q (w 0x24aa198c0790661 0x184c1ab407980f2 0x23641d786f49053 0x20ce10886b6875f) (w 0x1ada420c86f06c5 0xd0c17e485983fe 0x21a6032814290b7 0x138426f81e708f5)))) (q (q (q (w 0x11ee4a9837c83cf 0xdc2270c80d0629 0xbcc3a9480d8fea 0xff42f6486f8e12) (w 0xa9e13082a6913f 0x4140b287fb0281 0x180e1ad860282cb 0x1fee1cc86230629)) (q (w 0x502454c38f0629 0xf0449048b3820a 0x2206440831491b3 0x7c64c381f11221) (w 0x3040788097027d 0x3060b0886e812f 0xfd42998853068d 0x238e413843890df))) (q (q (w 0x1bc44848fd828a 0x23fe43c84e29123 0x16562ca856d11e1 0x1ada480c3b10269) (w 0xec41b84903842a 0x37606e83629217 0xdc248ac29f0e15 0x1d1c260461b8c36)) (q (w 0xa9415186dc8983 0x1d1e114877e8dbb 0x246611481130c31 0x1ada0cfc19f0d6d) (w 0x1ec35b41fb83f6 0x248610b86b6923f 0x13060e281c30981 0x1ada0cfc19f08d9))))) (q (q (q (q (w 0xcd429e446d9096 0x24ae419889c9097 0x113223ec21708f9 0x122c443895d129e) (w 0x22c41088744925b 0x1494496871d0992 0x208418e471d92ca 0x149438e83a103e2)) (q (w 0x12d238ec965125a 0x20cc27644b5886a 0x1476244851c925b 0xc04498c4350ba9) (w 0x14761d0851c927b 0x1d12013c0270ee5 0x1e6a3a2c51d05de 0xc4405f83db07da))) (q (q (w 0x11bc142845b0836 0x10ec31a853d0a82 0x13f4280850d0752 0x10ec32e87a10452) (w 0x147438e87450eba 0x9e28e87a7004e 0x25041edc38d13b1 0x902176c41705da)) (q (w 0x245c05985e705c2 0xd0428285070b3e 0x14743a285a70a3e 0x1e9c21f80268483) (w 0x1e8424884490482 0xd82013c71d0a3a 0x2304250805505da 0x147401387a30986)))) (q (q (q (w 0x9c192844a804f 0xcdc23340278e3a 0x906309836280ab 0x126a170c41309c5) (w 0x1a5a176c17702f6 0xddc1b143258762 0x13b20a2c371028a 0x5842d44341874a)) (q (w 0xd8e01280f686c3 0x150a01ac7490069 0x155a153c53d054e 0x10d449a43778c86) (w 0x104e1d188de87db 0x1592233c39d0629 0x9cc13b82490136 0x8142ef85c70602))) (q (q (w 0x141e25a84390412 0x132a29ec2490ac9 0x26820c6c18d0a4a 0x9ac02245418362) (w 0xec41a583708b53 0x179e3b0875d0ece 0x178a34bc8ff0a9d 0x1d404e83cb007e)) (q (w 0x5c30f87fd0be2 0x166c29985710282 0x22d22f1c9b7020a 0xaec01e80170386) (w 0x14cc2b8859b0282 0x17b22f8c4e30b96 0x20a4299471d87e6 0x22d23cdc3130e8b)))))) (q (q (q (q (q (w 0x6bc00a81e104a6 0x3cc182809701e2 0xb2c34b40158286 0x3c6287868a812f) (w 0xc0410182070d81 0x244c15540f38606 0x94e1cd8720835f 0xc02155c1550da1)) (q (w 0x3a430b4015802a 0xddc24d40e581ca 0xd5c3af86fe81d3 0xa3c3c143778756) (w 0x1f04089877e8757 0x1a5e11485f28d17 0x1b0644b886b124d 0xc2418684950f21))) (q (q (w 0x22161d188849053 0x207c2ab48b580ee 0x2004089880c91bf 0x7b424f81d4901b) (w 0x1fb2026c1ff009a 0x4ec3ef841711d6 0xd4408287c30dd2 0xbcc3b58709088a)) (q (w 0x1ed20eac0c105de 0x1c2406082d707ae 0x1fb420b87c30462 0x1edc3c0888d0596) (w 0xe8c0ea41ed8182 0x75645a80770f6a 0x209c0ea84270f4d 0x10d421c86230cee)))) (q (q (q (w 0x82c3a986ab0182 0x1320eac78103da 0xd041c38389005e 0xbbc10b807711ca) (w 0x1f9435b802f874a 0x52c0a0404d83aa 0xa1c14582c70297 0x12d43db8827019e)) (q (w 0x180a0f6c43907c2 0xfac30387f90782 0x34c21587b50f86 0x10e41f08827017e) (w 0x7fe11887090182 0x54c15c82c50ac5 0x4b4318449f827a 0x109424f859b0836))) (q (q (w 0x1eda212c4390ae6 0x18042128203058e 0x18403184350baa 0x1ccc3e7879503fe) (w 0x7fe11887090182 0x209c067812d0281 0xb142b1843907c2 0x1e5418283010406)) (q (w 0x8c438487330f9e 0x52a24fc0c10c02 0x7b441380cf0406 0x1e54143843907c2) (w 0x1c2406087330f9e 0x304300849f0462 0x17c49882ef0ed6 0x1adc177876b03fe))))) (q (q (q (q (w 0x13602686ab0f02 0x1ed20a5c931124d 0x195a0ffc351101a 0x130c4ea814d0902) (w 0x53224fc8c10896 0x127e24f860383ee 0xa1414788670fd5 0x3042ea8677124e)) (q (w 0xc9c01146318596 0x10d43184657907e 0xbbc3b5849f0fda 0x109224fc6b70fca) (w 0xb1c145806700d2 0x1754181830503da 0xd2c0ff41ed886a 0x7fe11887090182))) (q (q (w 0x6b413982ad0601 0xa3c15546318352 0xe420b87eb0dd2 0x7fc3e180970fda) (w 0x7b4100889d0952 0x187c3a982ef0ed6 0x10e429985d5104e 0x1e9c24f87df086a)) (q (w 0x1e540ea87e5009a 0x1c2406087330f9e 0x110201cc7810462 0x16cc03e404d86b2) (w 0x3060b988aa80fb 0x75606988410501 0x10aa0ffc2cf0f7d 0x72c35b42cf91c6)))) (q (q (q (w 0x11064e487588397 0xbc224fc0770711 0x85c27745b387ea 0x122e24584ee8d57) (w 0x59a374c07f0d6d 0x147c2824709882e 0x170e0af85c28a0b 0xfaa2d8c1770b61)) (q (w 0x5540b247338166 0x1506228854082cb 0xeb21bbc3d306ed 0x5dc26043ad8616) (w 0x16442ea83028983 0x2ac399476b8286 0x1e0614786f48e67 0x7a3cac8550b65))) (q (q (w 0xe8c38747a78ff2 0x1ed644d870c8e1f 0xf4616583d11061 0x1bec3ce81130ee5) (w 0x57c1ca89d88f87 0x1f963c0870a8fbf 0x1f9a1d5c3ab0eb1 0x249a3f5c769051e)) (q (w 0x21063e2880d851e 0x1a46383820b0d21 0x2d2433c20b0f6d 0xb6c3c2488d81b6) (w 0x1872445c88b0dae 0x1a0c253461d86ce 0x8a43f646838942 0xaee15d82bd0596))))))) (q (q (q (q (q (q (w 0xaf63b280d30e05 0x25aa154c2a90d6d 0x2c41a347ed8462 0xd7c0d940b185e2) (w 0xd1e1c9877e8367 0x6da245c2150915 0x34c20c41b78a42 0x18dc0f285628a43)) (q (w 0xc0c18081ad0a9e 0x16c60ec85b09137 0x22ae15c82b70082 0x22d61fa883d0801) (w 0x238e1078213106d 0x1c1a472c2ef0ed1 0x22fc3f048eb85e6 0x97c07b48bf8ece))) (q (q (w 0x1b435b40f781fa 0x41c08486d681fb 0x1b6a083c8cd0eee 0xfe434c41098592) (w 0x14cc06985710eba 0x21b43b0425f8b36 0x4be09781bc90db 0x1b9a0dec21512c5)) (q (w 0xbc20aac70702aa 0xc0c1808315049e 0x16442c685d50c46 0x7a2c6c2c90b26) (w 0xdac24a48cd91c2 0xe84461436786ce 0x2be22380ae9227 0x194636486511399)))) (q (q (q (w 0x1b263be843f0ef5 0x165a43dc87b0ecd 0x21a41ca8065085a 0x7f60fe86b6885b) (w 0x1ada48bc5ff06fd 0xd74337493180ee 0x25060898370926b 0x1eec3e784fb0f5d)) (q (w 0x1c1227dc455089e 0x1ebe38186ff0a06 0x1ada3e7c3a11069 0x2a446d466f8cde) (w 0x135c04b4835815a 0x7524a1c5cf13b2 0x15224a3c31100be 0x17c22a4c2970532))) (q (q (w 0x26c13687630eb6 0x166c103824702ee 0x173c49e855d0cfe 0x98c28442478596) (w 0x20840a442638776 0xac30340098012 0x1ada015c851017a 0x20cc46140bd8916)) (q (w 0x188c2fd87f28293 0x118e23183e68777 0x25a245c38d11a9 0x1e0c3f085f18956) (w 0x4fc031812c8bf7 0xbac01c48338286 0x13602686488073 0x4342cd809d06e1))))) (q (q (q (q (w 0xdea1b8c5330c3e 0xdee20a83431102 0xdec08084e10281 0x166c157827486f7) (w 0x192621c85c70186 0x276201cc0390ea5 0x32c0a247538726 0xf641be41458766)) (q (w 0x1521bec8230726 0x24f21d9c1f108fe 0x2072440c8fb051e 0x14dc0f083fb04aa) (w 0x10ec40283011026 0x26da402c4350baa 0xe6c0c285eb07f6 0x175431285870406))) (q (q (w 0x1fc1c5481d886a 0x106a461c359065e 0x23562cd893d055e 0x252e105815d0b9d) (w 0x11ee032847b10d1 0x25a1a4c3490071 0x1d3401c494f8952 0x1a64032875c8e9b)) (q (w 0x1ab403287a892a7 0x1b1c063876892c3 0x258e31c8044818f 0x1f3a285c50b0071) (w 0x89415c47cf8672 0x213401c42cd859a 0x9fe13f8038909b 0x1eda4b3c6910969)))) (q (q (q (w 0x25a63bf882b02aa 0x19fc09a867709f1 0x270400444f9886a 0x584471497383e2) (w 0x1c3441d86f691c7 0x25f60f284bc92ef 0x1dea0a2c10d0289 0x22aa4c0c77f12b6)) (q (w 0x261e0d68229050e 0x26461ca84e110d1 0xe202bc06d00ad 0xefc01c406d90fe) (w 0x8e611c8038877f 0xe2284c5090071 0x13cc2264447888e 0xf2627983c8889b))) (q (q (w 0xe228fc51f0071 0xf0c01c43c5878a 0x90e27982428787 0xe211fc23f0071) (w 0x13cc225487f91c2 0x14a627985288897 0x26ca470c9710071 0x12e401c497189e6)) (q (w 0x268627989ee8973 0xe24d9c4f313a5 0x13cc49c47f18fe2 0x124e24980389273) (w 0xe2125c24b0071 0x1d3c01c47518ea2 0x1a2634480388e9f 0xe2293c4f30a4d)))))) (q (q (q (q (q (w 0x20f401c487d90fa 0x203e279880e907b 0xe2438c8710071 0x23b401c405180a2) (w 0x23ce479803891db 0xe22d3c5a70071 0x13cc0e945f58bea 0x6060c0803883a7)) (q (w 0xe24d2c4f31349 0x1d2c01c401f803e 0x16062c080388e97 0x7220d1c1a30071) (w 0x254401c41c989e6 0x1416282803892a3 0xe2443c8870071 0x4bc01c47a78f4e))) (q (q (w 0x23364668038825f 0xaea0dbc1b70071 0x22d401c42bb89e6 0x6ce0d98038916b) (w 0xe21e8c3d10071 0x98c01c40af815e 0x13ce27984fa84c7 0xe227dc9730071)) (q (w 0x76418140398816 0x9b42b182c7056a 0x15cc2ef828b050e 0xc0e415877e856b) (w 0x2292205c43f0ead 0xa3449e4973877e 0x84c107800c9377 0x17542df8896801b)))) (q (q (q (w 0x155c21f893e841f 0x24fe165854a8427 0x2066383881909bd 0x106a4dec4710e61) (w 0x208c3b449c18452 0x271e01f890a9387 0x1e2099c66b0265 0x19ae09986f5075e)) (q (w 0x1d64099814b0edd 0x272e14284b48297 0x27362eb88790a95 0x9ea495c4c91255) (w 0x275432349cf8462 0x23c40a386f68c8f 0x18fc2d4812a93a3 0xa2c2d0856b0cca))) (q (q (w 0x214c18a45a9850e 0xa142d349d38bba 0x9d4494827293b7 0x1c6441880809253) (w 0x1bd2418c05f0e4a 0x27863ac8761059e 0xcc0a8825d05d1 0x1ca60b0872885d3)) (q (w 0xea41d882390a11 0xba426185510e52 0x1a841b084171356 0x25ac0a8827b0066) (w 0x1f3c04484ee8473 0x3dc05481370ff2 0x13242aa8365001e 0xe9c20b800b0986))))) (q (q (q (q (w 0x2264478033016e 0x864199825d001d 0x223c044834109ce 0x2dc13d83a702a2) (w 0x24a044c23912d6 0x13ba07bc21900ba 0x3c10d8219891a 0xe9c019808901ee)) (q (w 0x59c0a8827b12d6 0x460af8010801f 0x1cc03883630105 0x24c048813100b6) (w 0x25ac1d380331242 0x584007815104f6 0xfd40be400f82ce 0x1d3405588f280e3))) (q (q (w 0x1bf404740738ea2 0xe4c1ca87690d32 0x20c1dd83148107 0x1d7402780490266) (w 0x92c38a83110676 0xd0c476883d0fe2 0x1d3411f874f10fe 0x20f4344408380e6)) (q (w 0x20e0418073024e 0x48c1c682650de9 0x20d408087150096 0x4cc4c2844911b6) (w 0x2fc41e8083077e 0x2124457404b91e6 0x21e431182d10ede 0x106425485930b22)))) (q (q (q (w 0x1d6437a86d5094a 0x210c09181b300a2 0x4cc20880a90e2a 0x1d7447980bf107a) (w 0xefc025868d066a 0x19c2b4889e80a3 0xdfc178838f00d2 0x16442fe86230fe6)) (q (w 0xff43d640898b2e 0x19dc18a82f1084e 0x1dbc21a808f8c46 0x1d6420c86d5082e) (w 0x1d8c044873f05d6 0xc44099875b0e26 0x1fc43ae8491017e 0x1ae404a83430096))) (q (q (w 0x60c07186f501b6 0x1d04284850d0106 0x23cc028887f06be 0x1532025c3bf107a) (w 0x1122028c59310f2 0x12c3f88083064e 0xe4c09989d88097 0x111c26186468107)) (q (w 0x4cc2d9876c8113 0x14cc429804b006a 0x150c14289268127 0x177c04984890266) (w 0x20c3b4876f0872 0x147c42740938eb2 0x1a6410b873e8153 0x18a41c6839506da))))))))) (q (q (q (q (q (q (q (q (w 0x1da404980a910ee 0x20e02581330106 0x24e09989c30eb9 0x138a07bc65d0875) (w 0x98400441239106 0x854108894d12ca 0x4c61478300824f 0x84621c85df05fd)) (q (w 0x4c211cc8ff11b9 0x12ac109423f8f2a 0x98623a853684bb 0xcc2132c8550609) (w 0x2762168c28f07ea 0x82c26f42e98a46 0xe8c1c242ff873a 0x44c30d433380de))) (q (q (w 0x90429943359002 0xcd61a183348483 0xe2a19dc7b90fdd 0x3b4012802d081e) (w 0x2b41e389c9015a 0x2b41d1833e805b 0x1c62076c02d07ca 0x1c9400882eb00f2)) (q (w 0x2b405f808100f6 0xb406f80ed0d6e 0x1e43a487188103 0xd742e987250022) (w 0x2fc06f80810716 0x3b401683e5015a 0x3b40b489d88103 0x3ac01685b5071a)))) (q (q (q (w 0x20605689c90102 0x129a076c9350d6d 0x94076817f0306 0x2b404088bb06b2) (w 0x50a040c02d07ca 0x17c01285d31336 0x15c41c580ad017e 0x19bc01683e50a66)) (q (w 0x1dc2076c02d07ca 0x103c076433f85d6 0x174c01288a281db 0xb407683e5015a) (w 0xd0c1c540258102 0x1bfc1f283a905fa 0xb407685330c3e 0x2352012c025123e))) (q (q (w 0x8a445c4341851e 0x17dc38c843f0876 0xe3418a435d8c5e 0xf84311805f0712) (w 0xf9401280bf086a 0xe8c13d435f805a 0x26721b2c35f06c7 0x9ec03783330092)) (q (w 0x3ac01683e506ca 0xd7c0a880ad000a 0x37c0b440059392 0x17c45140118022) (w 0x2b405f801107c2 0x9404080ed07ca 0x228a008c02d000a 0x1400886b700ee))))) (q (q (q (q (w 0xb41f2808101da 0x22c28440058462 0x4dc07a80bb0a56 0x961e4801e8023) (w 0x14dc29d850f0675 0x2844c683bc805b 0xc4c3cd82410796 0xf842cd803b00d2)) (q (w 0x1e24069881680df 0x2614002814e8103 0x1fcc18b88288117 0x14cc27185ff0c82) (w 0x2862488309060e 0x1be42998065122d 0x1a74184830705e6 0x1e1c35b80a1042e))) (q (q (w 0x3ae17986f88143 0x58422282af0601 0x25343cb40ed92f6 0x171c0768285051e) (w 0x158430a85df104e 0x8c437c80ed81a6 0x1e2207ac7490ee2 0x28605080f50116)) (q (w 0xb2c493898713ed 0x19842ef857301eb 0xc3425c82290a02 0xbac3b8830b0f1a) (w 0x22c209bc0a10f22 0x5320a7c4c3024e 0x5a614783050402 0x5340fb88c500d9)))) (q (q (q (w 0x1e5c0b485d50d02 0x4dc3cc84c3029e 0xc2c18682eb0ee2 0x2312036c0a10f22) (w 0x1dc409bc30b061a 0x20344888796829f 0x53c0448799074e 0x1a7410b82eb0ee2)) (q (w 0x183403285df0cb6 0x34c2b081d50c2a 0xc1c0b0806d0f12 0x1b605087910616) (w 0x1e1c04580ed0f11 0x2502036c33f00da 0x1d0a050c30b0612 0xbcc3a1406d80da))) (q (q (w 0x1b603686f901db 0x1e2a0a7c35903e5 0xbac39c877106a2 0xc2c18381d500be) (w 0x28439c878a83ab 0x7de37c82eb0ee2 0x7dc03b815f0d39 0x1834413888303aa)) (q (w 0x1be406988170c2a 0x1a720afc78905e6 0xe3423781d58d56 0xdfc3f9845b00ca) (w 0x205c30885fd103e 0xc34184830701a6 0x3ac036878f0f12 0x7520afc15f0f0e)))))) (q (q (q (q (q (w 0xdfc3f98065071a 0x2843c5814f0f0e 0x155c2fe85330c3e 0xbcc37c8309060e) (w 0x11bc0af82eb0ee2 0x19446f845a80cb 0x1b43c7830d060e 0x53e05080ea80cb)) (q (w 0x1dc409bc0f7026d 0x196032874282bf 0x116a0eac2eb0e85 0x1e5c21d863511ce) (w 0x1e3c1868307051e 0x12520fbc28500da 0x190c22d87f30916 0x10ec2ab86350bfa))) (q (q (w 0x1e3c1868309060e 0xc5e032879100da 0x177c0fb816d0609 0x1a7427482010872) (w 0x116c23784e7074a 0x12a4183843b0c6a 0xc342ab8643092a 0x1b43c780650f22)) (q (w 0x19618b87870612 0x282036c1610df1 0x1dc4125878b0246 0x282091c74305d6) (w 0x48c07540a18c3e 0x34c12041238e86 0x48c3c480ed0df2 0x57a076c30b060e)))) (q (q (q (w 0x3b6076812383aa 0x1e62040c08101d5 0x11bc2698887012e 0x256c22d87f30f2e) (w 0x10ec2ab86350bfa 0x1e1c1868309060e 0x1e4c3c7813701da 0x1d0c175877100ca)) (q (w 0x2bc1e288da81d7 0xaac20b86d8815f 0x1d0c14782f30df2 0x1edc26b89d881db) (w 0x21c417982c300da 0x20a425480ed0f2e 0x10e42ab85df0c86 0x1e4c3a181d50ee2))) (q (q (w 0x28437c406d80ca 0xbac17985330ee2 0x1e2c03980808143 0x14cc30f8613029e) (w 0x48c1758771088e 0x206134874301d6 0x1e6403680a10f15 0x1e442ab8643121e)) (q (w 0xc3418481230102 0x1963a180650f26 0x1b622382eb00e5 0x1d0c03282ef0eb5) (w 0x19c088814080cb 0xb844d7841a8103 0x3ae1d384ec8143 0x3b6105815d0969))))) (q (q (q (q (w 0x40e22d81030a01 0x119a091c35910fd 0xba209bc16d04ca 0x1b420a7c06505f6) (w 0x20343bf415d82c6 0x57e3f487690fce 0xec086801b1351 0xec41f0859b0482)) (q (w 0xb9c0fa416380ca 0x5ec464872683ab 0xfd417141f582ea 0x9d4439813e83ef) (w 0x9961c088ee827f 0xbf2173c3a30631 0x27243b442e98796 0xbf6181893c85f7))) (q (q (w 0x7640d688d31165 0xbf44b48571044a 0x14cc2cd867f0aba 0x1dfc38387cd0e5e) (w 0x1940aa83030dce 0xc26069859a860f 0x166c17e826d0cfd 0xbbc3b483030efe)) (q (w 0x1c1c09281010d6e 0x486090811d02aa 0xa82092c2310e0d 0x1f9c14987e70ffe) (w 0x56c38341558d8e 0x10d404787e882b7 0x12440ad8155109a 0x143424987a5114a)))) (q (q (q (w 0x36c05586c70a12 0x1f3400588f301c6 0x23e03283c50242 0x1da40478989136d) (w 0x19441982528157 0x6ec0f7892281c7 0x244046832b01fe 0x38c35481730066)) (q (w 0xfcc02f84ff016e 0xf842cd8571071a 0x1cbc29989d9136e 0x34c383877f0f9a) (w 0x1ecc05582310e0e 0x1c1a048c769011e 0x38e11880ab82c2 0x105c3f440918122))) (q (q (w 0x58411f83030596 0x23c3d9877f0e0e 0x105c181408f8fce 0x177c3b4815f047e) (w 0x3fe3f385b30c5a 0x1da40488231011d 0x18a2047c7491392 0x170a048c74506ea)) (q (w 0x1e94179870709fe 0x34c4c841558d52 0x5440aa816f0e0e 0x1da43d286a901f2) (w 0x2c3a080a501f6 0x23c1218257000e 0x2963d989c90d6e 0x171442989890161))))))) (q (q (q (q (q (q (w 0x1da4063828d04ea 0x1b1c3d987a5043e 0xfac35b82ef014a 0x2cc003800b0e82) (w 0x9440ca8566800f 0x194069897b04f2 0xbcc38388e5014b 0x196c2b686b709fa)) (q (w 0x138c21d81c50386 0x2543eb85a3087e 0x1f743bf821f0e5e 0xd0c3d9808f11b6) (w 0x2c609080b3082a 0x1c1c18e816101fd 0x1adc17987b31392 0x1c46d844d0162))) (q (q (w 0x1ccc04780b30242 0x2c627f8306800f 0x56c14280f90d8d 0x1c1c1f0841b02a2) (w 0x17c20787f88167 0x1dfc11480b2818f 0x34c06380a7011e 0xbcc38382ef0ed2)) (q (w 0xbac1e087b3015a 0x251c47a40a78d6e 0x172c27140ad8e72 0x640b083e08167) (w 0x4b421d856d04f2 0x1cbc14582870ac6 0x1943bf87070f9a 0x1f740e182291382)))) (q (q (q (w 0xae415b877f11b6 0x23c11480bf0166 0x105c3f482cb0462 0x2ce3bf8121014e) (w 0xa3406181590d81 0x2cc05a80b70d8e 0x8c4383877f011e 0x29c20b87e9000e)) (q (w 0x25411880b10242 0xfaa053c2fb011e 0xbac05340b381b6 0x1d2400340a78d6e) (w 0x2d61c789d8800f 0x1a404885690e3a 0x1942cd83e1021e 0x1cbc04a8161018f))) (q (q (w 0x1dfc05387a50f9a 0x1c1c3d980d30e92 0x1afc42f873481f3 0x3e607c82fa81ff) (w 0xf0400580e507d5 0x96c3f3400b81f2 0x30c20d82850526 0x1da411487070d8e)) (q (w 0x223405b80b08187 0x48404a800b0186 0x1c04787490efe 0x1e11880f90782) (w 0x249a005c20f0da1 0x36c13f408f93a6 0x1a2c114813e812b 0x26d43ab40b18efe))))) (q (q (q (q (w 0xe8c4ce40c38696 0x17603b817300ba 0x159a001c0650005 0x1942b440e580ca) (w 0x48603285ea81f3 0x17b20aac0650e41 0x1942ad415980ca 0x5be032855e82b7)) (q (w 0xc3a0ddc0650ab1 0x19430241ef80ca 0x87e0328626841f 0x194a11dc0650475) (w 0x1942be423f80ca 0x94e032860a8487 0x54a12dc0650d29 0x194096415380ca))) (q (q (w 0x4660328118825b 0x8ca13fc0650f59 0x19433d423380ca 0xa8603284c08527) (w 0x52179c0650849 0x1940f6401580ca 0xbee032871c83db 0x15ea181c0650bc5)) (q (w 0x194291430780ca 0x93e032824e8617 0x1522186c0650b19 0x194419430f80ca) (w 0xc660328804862f 0x1ba195c0651039 0x1ec30b406580ca 0xbe175802e80df)))) (q (q (q (w 0xf1a083c139020d 0x55c1814025804a 0xc0e082855c82af 0x1ee03d835b0ff1) (w 0xcce3b484670d31 0x1d9c3be880d0fc1 0xe34270433f8fc6 0x1ada056c0ad0502)) (q (w 0x7842a0407b80f6 0x204c4a484b504aa 0x5521adc161086e 0x237c398435f82b6) (w 0x24604883e086cb 0x12d416c82990ac5 0x10d42ea86250f6e 0x3661a780d886eb))) (q (q (w 0xb142b1815311d5 0xd3e39787cd0efe 0xdfe15b80410571 0xe1633f826d0b35) (w 0x3600680bb1239 0xb1c40f865d0b51 0x155c21d84b5087e 0x1f7434f85cf0f6e)) (q (w 0xbca05dc72f0f9a 0x17542e381c50c62 0x10d421c8697059e 0x1f343eb80bb071f) (w 0x7b21d2c7dd0e5e 0xe9404587a5071e 0xe3e3ee872f0f9a 0x1f041c782c71279)))))) (q (q (q (q (q (w 0x186420080b1019e 0xe3e3bf82290d16 0x158a1d2c381110d 0xc8c01143bb82b6) (w 0x25141d880dc8047 0x1bda06ec43d088e 0x58438643bd82c2 0xf1e4e48132878b)) (q (w 0x21ba1e4c8210d05 0xe9c10c43cb871a 0x14ca10ac21504f6 0x1da210cc313122e) (w 0x211409843e58e8e 0x150429b43fd9196 0x1edc2c7824e881f 0x13944db89d91292))) (q (q (w 0x86e10d8482849f 0x71e0a08069038d 0x35a208c1270d6d 0x200403480d782de) (w 0x55220cc0810856 0x2040a989b707f6 0x71a0aac5330ae2 0x71e299861f0ae2)) (q (w 0xb1416381a90419 0x1096098869f1072 0x25aa215c3c112a9 0x3223ac231105a) (w 0x70402382b70586 0x10e42b986b700ae 0x16c1de81510452 0xcc0b384751336)))) (q (q (q (w 0x232006c27b12d6 0x4cc070883f01fa 0xcc02d8151001a 0x1ec466827b12d6) (w 0x59c23a899b023e 0x36c05b80c0801b 0x9ec0b3896b001a 0x59c20b83c4801b)) (q (w 0x23419b84f0808f 0x54402d804f0066 0x13e13d816712d6 0x266c02bc0330d41) (w 0x25ac23a8151009e 0x8c4006827b02ce 0x13e2fd87ee801b 0x16e40482f91381))) (q (q (w 0x3419b802507cd 0x9406d83ee804b 0x96118896b066e 0x96012823106c5) (w 0x1ada046c00507cd 0x1a844cd40c1805e 0x5440b380331122 0x8c4012827b08ea)) (q (w 0x25fa07ec23112d6 0xf1422580f10952 0x8c4006802901fa 0x13f411483c6823f) (w 0x138c32d89b1087e 0xf1408f80290a1e 0x47e11883bd132a 0x144c288856b02b1))))) (q (q (q (q (w 0x4cc11481b509fa 0x12bc4ad8311138a 0x11c43fb843f095a 0x1254229843b0c6a) (w 0x249219bc43f0696 0xcdc4d8897f0952 0xa44d5844b08e2 0x196c32084350c9e)) (q (w 0xef44c9899509c6 0x3411880fd0fda 0x47c00782310156 0x3407e801f0462) (w 0x544019889081fb 0x47e13d816712d6 0x7c08f80951335 0x4ca08fc96b08ea))) (q (q (w 0x2fc07082851382 0x1a8419c89a50a86 0x59c08f803312e2 0x340a8896b04f6) (w 0x3f41188025077a 0x22c4d9801e804b 0x1ada006c025001a 0x1d24006402591c6)) (q (w 0x90c0908574801b 0xa2429a85150cb2 0x21e4327866d0522 0xfd427184351026) (w 0x3f611889b081c3 0x47e2cd87f50269 0x55203ec0e500f9 0x10d431180791152)))) (q (q (q (w 0x90e07c82fa826b 0x23ca144c06904a5 0xb044094337817e 0x13bc3ee42c18c52) (w 0x80429b846f09b2 0x265c3ea4363871a 0x113441c84f708ba 0x10ec31a84390b8e)) (q (w 0x11d629783f50f62 0x6a418c839b0419 0x144c0a787dd08ea 0x7844ec83630a5e) (w 0x1cac1fd88bf127a 0x19b42ea82690f96 0x73a18cc52d086a 0x3a21b1c0190036))) (q (q (w 0x9e2020c0410086 0xf640dd44758452 0x121444341bb8196 0x65e0cb86b687b3) (w 0x120e39180650f79 0x1762245c2cb1375 0x1040a0448d871a 0x23e408880148083)) (q (w 0x177c4138585051a 0x18543ac87170ef2 0xe0e062838312ea 0x160c2b885d50029) (w 0x4fc2e285bf021e 0x1ddc1468229112e 0xe0c39187bb0ec2 0x3942d64015818a)))))))) (q (q (q (q (q (q (q (w 0xe0e00c80c58332 0x12ae11483b10eed 0x225c256c2f7130d 0x19c08788fc8983) (w 0xa440cc85ab02de 0x171c114889704f2 0xa8c43a42918872 0x61416380f28547)) (q (w 0x50c06880e502b6 0x18b42ef88270b0e 0x1954171810b021e 0x1d8c4a98699072a) (w 0x11d2079c75d0e26 0x16ec352447581a6 0x254c21444c98eca 0x1a8c06344298d32))) (q (q (w 0x132421480d3085a 0x15c42ff863503ea 0x97c299843b0216 0x1f94198870684bf) (w 0x119c18344298e16 0x32c06880f8885b 0x26dc0b187fd05f6 0x132614280ec88cf)) (q (w 0x3d2269c15b0c71 0x138c2e584350baa 0x1dbc1a8878481eb 0xbae17584d78f8e) (w 0x21b423389c7059d 0x268c299861f0eb2 0x119e1d884e30cb6 0x268c23380d302c5)))) (q (q (q (w 0xec4271865b09e6 0x21dc0494163806a 0x137e22285e688cf 0x382270c3f5136d) (w 0x17c41e240e188e2 0x13b64a1870c89cf 0x1db2075c21701d5 0x10043ac887701e6)) (q (w 0x1c2c20386ac81e7 0x17c43b444078f06 0x2172277c7590ece 0xce0b983150066) (w 0x20e06980830eb9 0x13c621385b30f51 0xbea0dfc1bf1251 0x165414041bb8376))) (q (q (w 0x14264d3870c89ef 0x110e22180f90c65 0x1d6436a81570ec1 0x22820abc7630e26) (w 0x572288c9d906e6 0x14440a0415d8536 0x14cc441829b8ae2 0x62c10e451189c6)) (q (w 0x53416f85530a4e 0xd7a0c5c4c3101e 0xb041f083fb00d2 0x1e0c25a820102aa) (w 0x22a43bc87170756 0x214c089810d10da 0x87629985710102 0x1de43c181550eb1))))) (q (q (q (q (w 0x55629988531152 0x109214dc29b0a65 0xb64207435f8452 0xbbc10e829a881f) (w 0x145635b84e31106 0x23f4450837310dd 0x220c089813301a6 0xd8409c802909c6)) (q (w 0xef435b82ef001a 0x1d7a099c1390a2a 0xa3c46a80bf13be 0x1f143bb89c90ec2) (w 0x4ce09981391356 0x1db43f782cb1195 0x14563b185b086e7 0x1002291c2cb07f9))) (q (q (w 0x149e05f80d313be 0xb1c0d481c505e5 0x1a7c34b8147019e 0x235c03c82cf07fa) (w 0x1f0c3d487a30eba 0x4e43cf871b0ee6 0x1eaa295c4390b8e 0x1dcc3d4875d101a)) (q (w 0xeac20687848a6b 0x7e411a453b8f06 0x62e261814d0316 0x2fc06986570801) (w 0x27243ae88d711aa 0x8ca0fcc1330ee6 0x106c03080630492 0x8d649e83e10b36)))) (q (q (q (w 0x7e44e483a10045 0x7e61eb84008047 0x264a2a0c08b0ebd 0xd0c0ce45498272) (w 0x4cc0608548833b 0x8e011813904f6 0x824099c1530ac5 0x1e416382c5007a)) (q (w 0x19fc2f981ed059e 0x1cdc3b687e70452 0x14422a4c1130fa2 0x1d4c3e045118226) (w 0xe741ee45518f3a 0x22c3ba43dd8416 0x1e0c1d583308aab 0x1da22aac5550aaf))) (q (q (w 0x1dfc3d289c9026a 0x1f9c3e087cd0e5e 0x1e22acc7530046 0x15643ae87730a4e) (w 0x149e01185511392 0x149c01185550efd 0x15ac17d40239392 0x149c04581f88aab)) (q (w 0x1fc03740238046 0x1fe168840080df 0x1d84147854111a9 0x272401187770f8a) (w 0x1dca011c1610a4e 0x1c7a293c69b0fbe 0x150625a88d70fbe 0x130c44e82011392)))))) (q (q (q (q (q (w 0x15dc0ee80588ab3 0x54c15b80871152 0x43c2e4857f10a6 0x1dac2ea85db0bba) (w 0x59416589f7080e 0x25843f78229072a 0x4e439b876d0d5a 0x173c34f876e80b3)) (q (w 0x1ea202cc059010f 0xc5a02cc059010e 0x158c2b881dd82a6 0x80c25682870b9a) (w 0x33c03e455b840e 0x42c2ad86c1108e 0x8a41018407021e 0x1db435689610fde))) (q (q (w 0x101e09c87d10e6e 0x14cc41385ff08f5 0x22b4494447b8872 0x2182138c5ad04e2) (w 0xdc0b883eb0782 0x324067827101ca 0x10bc1f18401017e 0x8a41478203040e)) (q (w 0x1dbc39d87d30d5e 0xa5c219417188ae 0x2fc4ef80f310ee 0x272434c805110d2) (w 0x14628785270596 0x143c028828f076d 0x101c01181710596 0x2724293855900b2)))) (q (q (q (w 0x4f436040518922 0x254c3da828f0a46 0x164203813900a2 0x12444e485270ab2) (w 0x1d7407a87aa80a3 0x272424880510f3e 0xeda028c5590a4e 0x154a02cc2cb0a1e)) (q (w 0x1a7c3c140f38986 0x19b416a840e82e3 0xeac38b8435127a 0x5c43c187850a1e) (w 0x134422b875901e6 0x3d20b8c0511392 0x1db43f787d10922 0x175c43c872c840f))) (q (q (w 0x8340f283ec852f 0x18944fb8927035a 0x1dbc165850f052e 0x100214bc7630e26) (w 0x25ec0c880bf04ca 0x17542df8839112e 0xf8e1478229060a 0x6a40a385c70871)) (q (w 0x134416382c5041a 0x1f4c39d828f010a 0x764072827087db 0x225c15b801d0352) (w 0x17542df85c91072 0x43c08583ed0262 0xa3c114849108ae 0x1f2138c7d30e76))))) (q (q (q (q (w 0x172c0a082bb00ce 0x51c2e285c10ae2 0x324067820d0352 0xff409f82c7058a) (w 0x1cec3e983e304e2 0x8a404284d10922 0xa5c1478059051e 0x2140b880f3040e)) (q (w 0x4fe26889c900a2 0x1eac103c2cb076d 0x3cc09f88d70392 0x1464e4805102e2) (w 0x3ce3bf87530ee5 0xb1449e413f80a2 0x15cc32d84ad03c6 0x10e427182050412))) (q (q (w 0x1db43f3822903da 0x13fa0b8c7d10e6e 0x20aa0e4c139082e 0x1da40e483fd082e) (w 0x12442a281710046 0x1444e4875308ae 0x105c36d4171827e 0x8a42e487350393)) (q (w 0x4c420b810884e3 0xbbc3ae82710baa 0x8c0b887a90d6e 0x3d43f74171827e) (w 0x1fa2138c7d10eda 0x124413887eb00b2 0x1c4c187876e80b3 0x6fa14bc28f0a62)))) (q (q (q (w 0x8a439d87d3058a 0xa5c0a58927127a 0x19dc2e382050412 0x10e404383fb0baa) (w 0x9c402c8823086a 0x14424884571392 0x1d72028c171027e 0x1eac35b82ef01ea)) (q (w 0x12440b880510f3e 0x8240df4051827e 0xd6a02cc2c7058a 0x12e43ba89c90756) (w 0x1c5c028845709a2 0x1b4339413f8f06 0x1dfc1c986b705de 0x1b60288023027e))) (q (q (w 0x188c12988a905f5 0x24421a859b00d2 0x1f4439b813f87c2 0x2461fa809082e3) (w 0x10044e4808302e2 0x1b402880230972 0x19c03482f282e3 0x7b41f082050412)) (q (w 0x1cdc3b687e7052f 0x100404180910fa2 0x8c0b889c900e6 0x1b60368051088e) (w 0x10044dc8795124d 0x1dcc04484b90f56 0x1cc03f40898f52 0x2243d289c90eba))))))) (q (q (q (q (q (q (w 0x144223806d0f52 0xea405640518046 0x47439c841500be 0x100406980ff0dd6) (w 0x1adc05c862b0116 0xd643c1876d0452 0x1384200406d80f6 0x1b4044c08b00ff)) (q (w 0x1b601180511392 0x1340d080af02fd 0x1ec03684470bea 0x146011805106b2) (w 0xa42036c0d30681 0x142048c10b00d2 0x265c3ba405182c2 0x67a056c44d136e))) (q (q (w 0x148437540af864e 0x15c44db85b310ee 0x100421a85330c46 0x113405689970173) (w 0x1b52056c9c900a2 0x268c37586db0122 0xea435f859b07c2 0x15c41f783e7017e)) (q (w 0xc9c21d865d0a66 0x272405680f30172 0x1204236409188ae 0x1dd429d40ad889a) (w 0x3fe069813e8173 0x4763e887370eda 0x175431185350b66 0x2b420080b9086a)))) (q (q (q (w 0x2b6028844d132e 0x10042d984f10fcd 0x113421a8623015e 0x14d4213815e815f) (w 0x2bc21a85d50c46 0x8c0488417015a 0xbc2048c16100a2 0x8a439a40ad85f6)) (q (w 0x2be3c1876d0dd6 0xd7a05cc39508f5 0x57e3b7873b0fa6 0x5c622884531249) (w 0xbc202cc0590261 0x566454815907f6 0x68405f88d90c55 0x21440c8802b04f2))) (q (q (w 0xada015c76d00f6 0xbcc163817f8386 0x25ec08780190516 0x100423a84450502) (w 0x15c42b685730056 0x14cc21d84390452 0x1e0c3f089c90eda 0x113401187d10e6e)) (q (w 0x205439d402b80a2 0x224015419f82f2 0x105c027402b8122 0xdac2598554809f) (w 0x19f431683150a9e 0x80c01786ac8123 0x188c04882f0805f 0x83418b8591104e))))) (q (q (q (q (w 0x1f44268802f0ac6 0xb2c06987e10e6e 0x1db4143828b0fde 0xae0b0802a805f) (w 0x1ab44b0839506f5 0xe1415540918f52 0x10d42ea81050592 0x25cc02480328343)) (q (w 0xe14328810110fe 0x105c3f782cb124e 0x188c2ea83bf0122 0x1cdc0f68201086a) (w 0x68437587a90fa2 0xcc08e84008067 0x4e4014802b0046 0x1ea44e4876d0f06))) (q (q (w 0x23cc200403380a2 0xc3435f409181a6 0x83a08ec0d3020a 0x276404b854d06d6) (w 0xfcc21a86770596 0x34c46a8287136e 0x13dc017876a8523 0x11ac1c4819100be)) (q (w 0x34c19184810742 0x1adc3f782cb0eda 0x100408e86eb082e 0x1e0c39b87d10116) (w 0xbe011876d00a2 0x1baa08ec1a10ed9 0xbc3f3811d009e 0xa43c189c90066)))) (q (q (q (w 0xbe01180510272 0x2e410085990d35 0xce3ac87730d3e 0xeac019877506b5) (w 0x272401784570e2e 0xcdc46a403389a2 0x50a027c04b051e 0x13c03f411d819e)) (q (w 0xac01789c90066 0x68c33940338046 0x8c3b9877f0726 0x119a178c0330056) (w 0xbc4027840100da 0x2724017802b0046 0xba011c1610066 0x8e0b080230112))) (q (q (w 0xae1f082890b35 0xc1a017c0770825 0x1dca019c03b013e 0xa6a027c77707be) (w 0x27243b0875d10da 0xc0a036c5330c3e 0x105c36a40898592 0x7641fc81ea8513)) (q (w 0x41415582cd0112 0x10d42ea86d5100e 0x10e42b985330ae2 0x1c4c3b687630eba) (w 0x1b422089c9082e 0x85c2a0406d89a2 0x1b4134814d0402 0x7ae011844b03a6)))))) (q (q (q (q (w 0x5dc36f86e10269 0x232c34b81a10212 0x9a4083804f015e 0x10e42b985330c3e) (w 0x106c0ec85d0809f 0x1a7c098840b036a 0xeac3bd86c902aa 0x1c5c3b987830efa)) (q (w 0x175413487770ef2 0x190421d8635086a 0x13c094802309c6 0x1f143ef8424809f) (w 0x175428887230f76 0x8a421d856d086a 0x4d6295879c8213 0x13e134804f0212))) (q (q (w 0xb4c0c288a90241 0x144c12484fc8213 0x7841fd810905ba 0x1a7c09889b7036a) (w 0x1dcc3c1877b0d92 0x17542a287790e2e 0x197431a84350c46 0x3241dd41098876)) (q (w 0xb1c0c9819501b2 0x20e421f88d5058a 0x1b3c37085ef0262 0x9a405786e30dca) (w 0x10ec2b684350baa 0x68411484390ae6 0x4240d084170db6 0x7ac2718641009e)))) (w 0x13442a2802300da 0xdb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,14161666199),(3,131956093378672),(4,9187564043223227007144),(5,34758794281953104350126102),(6,1761313),(7,139104395444257),(8,188591442872195216207427061292494920106301537737867378),(10,4422025862301046253849942012715033),(15,119861197521010),(17,136354945515551),(18,810745250310135841),(19,139104932995150),(20,136350046027809),(21,123615579906890551083130902),(22,931007081019790585770514645048),(23,127007485976721),(24,9187239745015581425809),(25,23575935203518019092471814),(26,14362787926),(28,136901345615986),(32,86442144147048117584379915),(34,891425031574052344718489354278),(35,120407127457825),(37,986406528108871734),(38,8670987648569691291822),(39,337598992326523045656825698608656568025119),(40,1117021915707818015),(41,1040418382992457758),(42,127558852821201),(43,7932820613957418115217),(44,29233489526839273614888698357685578835960189435936),(45,4243016879569996300310),(46,7637740271568837353617),(50,2312449737668424247267662166745110),(54,626472622171477013421330006047),(55,8855369496720516964464),(56,544997684231725112),(57,8338914727845095194738),(58,1558295503815794719),(60,409860003831472150),(61,14698537099),(62,32038157726939636452900870),(63,117660227412000),(64,10551947481160811274251),(65,4766908536861892264854642502131735),(67,9297978734806208741408),(68,32438411845661),(69,15503909071),(70,118211393142935),(71,562993937846304800),(72,66195551488298987227963415),(73,1080977172481114166),(74,118207768846450),(75,8389492795),(80,9186996507748172447766),(82,421969577030705656456758333513648002187274),(83,1080984320984899696),(84,139104932995186),(85,131951999451169),(86,15054128486197249015840),(87,777501304935043455967577399327),(88,39881261899389527615064919489227513878),(89,118211594100883),(90,5302231072),(92,968317352741691409),(93,4868357695575536308212293714706464),(94,136905372598441),(96,16174932113),(97,7383693401798483610300884095459404),(98,30829084315358019092299782),(99,2028456385810464504892163100950546),(107,212942008510136900825406062598),(108,13355924648407215857675),(110,4766938253766190357717882698653718),(112,309521583996816497658714054690),(113,16107044897),(114,1823976541990764550),(115,113808983597131),(116,58830449360938),(117,132506990272657),(118,62126165319697),(120,68727597850732),(121,1080977172749303840),(122,37783175091530654948974624),(123,371),(124,1841990940500246534),(125,828746454143238289),(126,15704342561),(127,247614304908503979427350446111),(129,7505377983404543734616880419979314),(131,981886983817388059),(138,2515308503280075520234416035397666),(140,222846737750257574251306500102),(141,1612398074918617126),(142,10551785325735635435527),(143,968323949811458074),(144,222657816199244),(145,8670956121173276180594),(146,16107044894),(147,1121528813869998255),(149,921139219441970303187357696050),(150,14351832620417824284678),(151,1139547607003398258),(152,1441218405239021600),(153,2028377149487147582856308617043978),(154,41210814492983770222041689563295121439),(155,62126165458961),(157,1058466322915647630),(159,247614304908503967882344128534),(160,1288047087694594062),(161,1288047087694561294),(162,856757880895007686586643243027),(163,11437499272096421175334),(164,136905372598445),(165,1135009372893020214),(166,139104396075184),(167,34155844131263923389603874),(169,14351814606019314769930),(170,41209840848156351547838317052777717783),(171,8043618185734082969631),(172,15054128497742993547296),(173,1751918947952836614),(174,1441218405171699737),(175,435612942355255766498880383385895665139728),(177,36225803781362843976263949142540419103),(178,2176931990524217401358),(179,10604478497),(180,96723400707168341942788128),(181,1085496716705276043),(183,1769933346462318598),(184,202317723639887),(190,544997684231733304),(191,11585037196439035723821),(192,74962293205176722878677106),(193,124804368777350),(194,14905419600110310195234),(195,2312442299146564760276648040136722),(196,9298280541963685331113),(197,76473708761182573554008179),(198,9335174029561348718773),(199,1135044011470176463),(203,136904701427881),(204,1324114368224616454),(205,8634058098081557733406),(206,936862533691777099),(207,138542424866851),(208,265742616732360733),(209,127008291610738),(210,9298276032309361516649),(215,56826525286097205461726659307928371206),(217,8670956121169920614514),(218,13208413748962376736809),(219,136904365744242),(220,12987588794061976715296),(221,55497297285360226941985524556241297431),(222,9335137998015349252265),(223,51509653890049997393332488773183012898),(227,284756435538791053435712299034),(228,1139531116073041948),(229,15772000427),(230,3691380761),(231,517972787932479526),(232,1058470171944280203),(233,626472622171607639805522198643),(234,76473265746556739791331473),(238,7890565455356656166736593024065546),(241,4125806661722910743014263376384913609589063714),(243,61146921975063847792675913575528988706),(244,98967926169768),(246,247611886318976968973818789919),(247,940872213216484013513196118092),(248,1121528813870252205),(249,132505581248714),(250,1612415116274950179),(251,1585333595127021600),(252,7896044183110117752863),(253,1450127),(254,1400975),(255,916146359274931756155043266610),(259,563013729055604768),(262,277328793864097631546246447120),(263,4427745561524495286324),(264,4026990640),(265,517973337956999210),(266,1085463728806412321),(268,463918595677175822),(269,1085494517749325969),(270,41210956469844951006652784098117148699),(271,6774587281134452704862012097265734),(272,11585325462549315379253),(279,11289668611578937106450),(280,159),(281,34456525915544701768908806),(282,282267860447734166629275320337),(283,1058472916629209118),(284,68727060914236),(285,37783101318056362429972514),(286,16711737528),(287,14942272545964605792262),(288,47834259308566),(289,247614909666638241569009909766),(291,450647957179610338971116322833),(293,120410953343090),(294,132505581248587),(295,30225359252794556111101978),(296,1819518574713471015),(297,15089702383366206349318),(301,299613227610234533879222730786),(302,4612203994514123972650),(303,4665464295147507620796584285175839),(304,13872496542763081728041),(305,74961149299900563212877938),(306,127008022773910),(307,792729752825061391),(312,623996739915803103572584259616),(317,10604380193),(318,1072108970797892674968132771862),(319,940872213068901052624753295441),(320,10551929453568162258958),(321,1080977172481056822),(324,1139531114462232604),(328,309521281802183002012665511967),(329,1825612476385536330874805383479311),(330,950361788171845811),(331,2292159897098957734867316498489366),(333,12765556770005957468186),(334,9187311814154826997899),(335,9335174030106943537182),(336,2515296122368783587787465577086982),(337,9187293788211378331798),(339,1121523862779265176),(340,139103993348269),(341,1441184320109928477),(344,114852565058373784709718043),(346,71952335094390630085134960507564015639),(349,94909974516707936260407322),(350,8486322015906839584791),(351,136904701190297),(352,8892123343588780605472),(359,409860003831472142),(360,544997683157721120),(363,968323951623405599),(367,1139544862318485692),(368,63779392602162),(369,193519952724000),(371,129206508986507),(372,1558295504822640714),(373,5801393134317350144945693674176543),(374,199018785882147),(377,136122750940485778154724214206602305159174),(381,1837523629521952844),(382,8855274910680699306016),(383,202317723697169),(387,23575307942155871548686342),(388,391843406298734618),(389,34155844131274918505881634),(391,940872213253386511607575027746),(396,579392512634829878631049125920),(397,1468220762757849094),(398,136904701657295),(399,9298240006267967594703),(402,517972787127312463),(405,309521583517102044509360095249),(406,29922832695026112912244742),(408,544997683224838176),(409,12987588791867315503136),(410,61356343022191452939870230),(411,120410952581143),(413,1135043459901522009),(414,16711819448),(415,792357796619918102712984354848),(419,1080966170586767418),(420,9335174026812032729202),(422,247615514018881117781284241414),(423,39880612835046621321395870992745816074),(424,86441553801713007995387935),(425,12175256455500821782538),(426,12175328513094859710474),(427,1540279456911376406),(430,4746653355892999837050313785360439),(432,14362001441),(433,517972787932028935),(434,517972787999858726),(435,1630361895557537869),(436,13429788193594314154028),(438,1139543212648169648),(440,409868250168680467),(441,777502516148259315945191202842),(442,117270416733627991049125920),(443,846816880043695580120248672326),(444,1053962174002225302),(446,100949475293838794884833294),(447,1414163272303001611),(448,15638126742),(449,30829084315358019092340746),(450,18136064266755552825303066),(455,39881586497192807100286866479332458527),(456,16712007737),(459,12617969311018801094687),(466,1139547609352028274),(469,1116994974383554617),(470,284756435391235138334423597062),(471,963870386419859479),(473,1121528813870399661),(476,12470404365078758055954),(477,247603725516224686323537100806),(478,102265185058849),(479,120410953375858),(481,118211661160562),(482,138549069316129),(483,442401),(484,1058456975187476648),(485,14026743895),(488,4612199478816646881294),(491,409875398806208543),(492,139104932913266),(493,1712160),(494,1855549574513688593),(496,17594266599438),(498,8855274924974552252467),(504,136351656902713),(507,963872585039945786),(508,10551893412126692425745),(511,1135043455740772441),(512,14362820694),(514,7600896314770914394139),(516,132506654728337),(518,563016481593032760),(520,136905372786865),(524,389298149470488493894053819065873750753298),(525,30790016974870),(527,68727262109756),(528,1540278906819895321),(529,7584022607),(530,435612939698086789559169020407340656230416),(531,193521630437408),(532,74962256073004388922425374),(533,8670956121173276205203),(534,7139687978509574490378925498253318),(536,193519885656144),(538,413),(539,66528238829624),(540,432),(541,420),(544,12482723894),(545,34458297014635613919461382),(546,10551929453568162258970),(547,129208120270962),(548,15705358563),(549,15436898419),(550,15705333875),(560,108202661326179745518772275),(561,9187577554025263587538),(562,711652309847171095),(570,93695994163116321102151711),(572,931043344219167655751412285492),(574,136905372328081),(577,4665493985154719288114523450630166),(581,562982392705581081),(582,72846488039968137544138784),(583,16711614633),(585,118211392725106),(591,936862535235526801),(597,65893319875754501448589363),(598,777461105199692869254003482673),(602,3758489632),(606,277331515939561726010775109666),(607,13429788191944845393964),(608,6369444173131509922946491580030998),(612,101712409124881),(613,9335151511563211866284),(615,12618090908207934595091),(617,1625818158386462726),(619,5801393134317497750423480742182943),(623,470998320466051795553780915749505871372314),(625,416),(626,3506207),(627,9297870644020326653985),(630,9297870644017105207326),(631,8855491099960185692214),(633,1666451723256750181),(634,138555177181299),(636,4612203982416341590042),(637,9187564043225106022514),(641,111829881547431942942285874),(642,1139547610090717298),(643,2312474499490454489182211777249312),(644,76171477040524195503800350),(645,124258908258418),(650,450642212826580781818586660874),(652,13724918087124272185396),(653,13724936103172250435636),(654,139104932995279),(655,139104933027954),(660,138555177107571),(665,428),(666,792357796619792001923417751584),(669,76171477058551791911370810),(670,2312442301262406305528384630046738),(671,1121530463808970936),(675,139104932528309),(676,41210936098283714778547633101478297631),(680,1080983771161509920),(683,74960263824619689279438880),(686,32989308600346),(689,14315123789751604543522),(690,2312442300355490579888528234397714),(693,15089887040847405711394),(694,3449143),(695,63475173277808086433841299),(696,3514655),(697,3547451),(704,9335174026808475754610),(707,1441218403963764753),(709,3318043),(717,17594266632214),(718,14499591230488700059682),(719,139104932503705),(720,14794739135668052885538),(722,1010267275345448851108805279782),(723,139104932528242),(724,33801217365467661710479232388333880489371964375074),(727,1751932143837470730),(729,193522167373856),(730,118211460325511),(731,3186995),(734,3350835),(735,3383607),(739,3547447),(741,3416379),(743,68723436552224),(751,3547457),(752,12064621012759039246370),(754,3219787),(756,3285329),(759,1116992773615460380),(760,68727060914235),(764,12212194965348715659298),(767,3514703),(768,1441182120080048145),(769,1139543212647899307),(771,118211392749703),(775,563016477901586463),(777,3514711),(779,1080944184179867760),(780,26296202859679909463449626),(782,32040223946949319195189258),(783,3514715),(784,1085496717980590253),(786,1441220608355901472),(789,1116972981198831736),(792,792375319070627035314632597536),(794,3449191),(795,1711543788650274848),(797,136904701657303),(798,63779392733266),(800,3416427),(804,18438295717155610491609113),(806,3357640720225304567830),(813,3416435),(814,3449203),(821,64684246675877801239207990),(824,12214255646),(826,1044962122311000233),(828,37783396492985339040170016),(831,32989308665882),(834,32438814507037),(835,544999334170386520),(837,8855419042361449373723),(839,1080949682140225564),(840,1080950781651591198),(843,517946396431958042),(847,66524144861216),(858,136905372311697),(859,174),(862,1080977170870444062),(868,8634112156672665083962),(872,1441184320109936669),(873,616564261504849560192244039702),(878,1121498023584948377),(884,13892706439),(888,563012083009732650),(889,9150404802557564420126),(900,139102919049249),(903,118211392708743),(904,13651113095330338922551),(908,837749804301860922),(921,14429872275),(922,1414162721943052317),(924,129207314800782),(926,1135006073687965820),(928,98416425255046),(932,187),(933,8338896710697806643314),(937,7583948832),(938,16644497528),(943,8043744286519219970071),(954,1117010367815032890),(960,819742001720664094),(979,981902929823907954),(983,7505070978810781734718419558088734),(987,4026925088),(993,8043708259925788049435),(1010,1116992773749678110),(1013,1117024661197946937),(1016,120410953269362),(1019,196819561537571),(1020,13893189774),(1021,226506979254304),(1022,50032946708506),(1025,86447346669393529881427990),(1028,517946946456313882),(1029,8486484160886587252763),(1030,11806479223651947700256),(1032,68727262290027),(1033,66527433523256),(1034,68723436568618),(1036,111230030553349177867632670),(1037,837768498281513018),(1040,124806650757288),(1042,14430126287),(1043,3547423),(1047,931005871798895159290219675704),(1048,5801308951070280309111458366570630),(1051,810742502202261534),(1052,1396182408629731366),(1053,1441220604195176496),(1054,120410952753266),(1056,792356586586802898517040226336),(1060,1139543212648366288),(1061,136905573982418),(1065,3514721),(1066,2892097),(1067,9187500967539139477657),(1068,96768433111182),(1069,190229135450194),(1072,1134987379708313724),(1073,9298244509318241452204),(1074,1139543212648366256),(1075,62126433763345),(1077,2629943),(1078,8043618185727237677083),(1079,8120885328),(1080,1139547610761625714),(1083,1117010367546597430),(1085,8634112154473641828406),(1086,1139547610090455154),(1087,986406529451376754),(1088,1012672735531866478068896120864),(1090,118211392708750),(1091,139104932921458),(1092,14020966784797604536352),(1093,138550948626493),(1097,8633787858466026315806),(1098,8486430102296889712670),(1099,11437499272096421175318),(1100,132506722033840),(1101,960756330244797695200460029984),(1102,16175169712),(1105,8634058125027579117706),(1107,833263249520951440),(1108,193519348719648),(1109,6368939089060312379133258705018920),(1111,12987588791862953426976),(1112,1121528814205984944),(1114,8080511648040630501465),(1115,9298275992726473170974),(1118,1693419987324821559),(1120,1139543212648317098),(1121,8670956121173276352647),(1123,139104932921525),(1127,13355960682153647882282),(1128,75264524642109965081100456),(1130,2176968032515577339926),(1131,1117005969499996217),(1134,1711436585461702716),(1136,1135043460707532914),(1140,16710967353),(1144,11437373169657520111647),(1145,120410952876146),(1146,1058466322915647686),(1147,16712106153),(1149,15089999657227509891106),(1152,63228026216474),(1153,16174686377),(1154,1441184869798633497),(1155,6107578442),(1156,1585329197348552721),(1157,12765664862997775466522),(1158,7505387856700126030729720984199195),(1159,13356005721448725102666),(1160,1121528813870252208),(1161,136905372590256),(1162,9335137963375833579550),(1164,284753715308032908034016804895),(1165,30225285546889652440727562),(1168,16174686353),(1171,1441220604195176480),(1173,16980517037),(1174,132506990543021),(1175,8670956117324985655441),(1176,13892722831),(1177,118210788769875),(1179,14430027799),(1180,119861197529203),(1181,252569993078367505851036745734),(1182,4026990624),(1183,1711436585663037499),(1185,68727060520992),(1186,111829881506892948957519927),(1188,4026990623),(1189,563012079787958289),(1190,136905372786872),(1191,15905824827),(1192,8043744285425212391538),(1195,708177872841491411418101317646),(1196,792729752825872427),(1197,13208413754460270772294),(1198,136904701657257),(1199,3357667741823068790806),(1201,960749673774033640112840310822),(1202,136905574195431),(1203,8855148803290304872478),(1205,10604445729),(1206,981883686357368922),(1207,1116994972370542650),(1211,96723363565939879458504734),(1212,9298140900131283918875),(1213,11437373169657520209951),(1214,277331515939561726011110653986),(1216,886437612163849164542370693178),(1217,12322934004626561294410),(1221,6107627552),(1223,1116994972370288672),(1225,113260301500449),(1226,126454441230369),(1228,136904768422005),(1231,1139547059864403996),(1232,1135044011470151795),(1233,203417369329699),(1237,119857371365409),(1238,16711614581),(1240,128653464518689),(1241,127008224501875),(1243,720928),(1246,108203325485551235583762470),(1247,9335137998015014060238),(1252,183),(1253,12415533088),(1254,1445724207648178236),(1255,1179681),(1256,767579045237236939775961128998),(1258,16175169735),(1259,11437526317883373985814),(1260,655392),(1261,139104931954745),(1262,1080983771161509969),(1263,15503909014),(1264,65893320177534707198853134),(1275,1441220604195110944),(1278,1139547610493149365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0e986031181 0x93424a41098046 0x8043ba889d0952 0x27243ac869f136e) (w 0x1df436484e30c82 0x42403680230f06 0x12541b882a083a7 0x1e4167801701d2)) (q (w 0xd0c1d0838683d7 0x1ff402f864103d6 0x44c167843f09c6 0x8c3e287d90fc2) (w 0xf6c1c3424d89a2 0x1ff432081eb0686 0x21ec4f0805f09c6 0x27243b0886d0ece))) (q (q (w 0x13442a280230272 0x7ae0e9810900da 0x1a5c02f89590d6d 0xb3608982cf0543) (w 0x7fc21f852f0205 0x64418c82cd0f7a 0x34c41c82c10802 0x18d432e8201017e)) (q (w 0x10ec34f88d50ada 0x8c126828f0452 0x7ac084806d0a8a 0x4144cf41eb83a6) (w 0x2be20b80ae849b 0xb0621c85730eaa 0x2432169c9c90ecd 0x272443d83e90752)))) (q (q (q (w 0xe2402f8143017e 0x14cc2b883a10642 0x35a16ec43b0cba 0xa2439a815d045a) (w 0x272443d80e9038a 0xb742cd8141002e 0x15c421a85d507a6 0xbb421c85730a66)) (q (w 0x5762d9840081af 0xb4c21a862301ae 0xd0c0f9815c81af 0x35e21a862301ae) (w 0x125424c81c50659 0x100425481f30686 0x6a444e83190192 0x26dc46a897b003a))) (q (q (w 0x20e410082c5058e 0x8a434f8131051e 0x17542b6864101ae 0x8c21a843b09c6) (w 0x4240e981eb0582 0x144c0a7406d80da 0x1a7c098882f07f6 0x35e3ac83ab0aae)) (q (w 0x10d42ea866d1392 0x1de438b87830efe 0x1db2084c06d0046 0x22bc3ae41d39392) (w 0x188c03689c903d7 0x15243d441f3886a 0x5c42b1422d8f8a 0x4e43e1868b025a))))) (q (q (q (q (w 0x50413386968513 0x5d400e81a90512 0x235416282c70322 0xa3c09888390402) (w 0x8a435b822d0d3e 0x175403681f304d2 0x14cc2b884350c9e 0x1f20f9c43b0ada)) (q (w 0x2024064803d058e 0x5c4e4876d0d2e 0x1f144018113059e 0x14cc2b881390e6e) (w 0x187c01f8074845b 0x17941aa403f8a66 0xc1c03583710af2 0xf7400b803f00d7))) (q (q (w 0x1da416780790ffa 0x10d4389876110da 0x4b43dd8562807f 0xa840a040758226) (w 0x5d400e81a900ea 0x235416282c70322 0xa3c09888390402 0x272401f82290d3e)) (q (w 0x15c421a85d5045a 0xdbc21d856d0a66 0x424248806d03e6 0x4b40338140803b) (w 0x24f4162856302a6 0x12b41028209019e 0x27243b681ed052e 0x1e0c39b87d10f52)))) (q (q (q (w 0x15cc29985710fce 0x1a5c0e9403f8872 0xd64253824d0382 0x12442258783007e) (w 0x42603680f2807f 0x136c34d838d125d 0x4da0f9c64f07ba 0x10d40f941378416)) (q (w 0x1341ac84a10952 0x1dfc3bd84710212 0x1b400e803f0896 0x43c1a741098046) (w 0x1094163819307f2 0x1adc09888d5028e 0x27243b487eb07ca 0x1e9439787cd0fae))) (q (q (w 0x14cc2b884350baa 0x7ce011843b0ada 0x82406782c51275 0xa5c0988839040a) (w 0x1c9c3b282290d3e 0x10d42ea87a10f92 0x53a116c43b0ada 0x4c419882c507f6)) (q (w 0x1e7c3ae88d70d3e 0x8b423887f7084e 0x7401f81f31392 0x10d431185d500da) (w 0x8c084843b0c6a 0x29c037873883e7 0x1a9403b873880df 0x1dc20b868e84cf)))))) (q (q (q (q (q (w 0x11c426d838d0276 0x22403783dd04ce 0x128425384a90382 0x193c0f9804d06b2) (w 0xfc2258109086a 0x76011806d003a 0x1b42a2804f0ed1 0x272409a8427003a)) (q (w 0xfe00e84350c46 0x1c5c3c180d70efd 0x10d433685d50ef2 0xc1c30082f2809f) (w 0x32434b81c3038a 0x1db408982cf019e 0x1cdc3e287e11006 0x10d42ea81390fa2))) (q (q (w 0x1da2037c5330ae2 0xc1a03bc7eb071e 0xe2c01b834306e2 0xc4402f836f1146) (w 0x21ec4f0895b06c6 0x1d9c3b287130ec2 0xf7421d86350272 0x2724027806f00ee)) (q (w 0x7421a803f06de 0xc1a01bc06d0046 0x1d434b8141038a 0x5d406780c90632) (w 0x8141048331058a 0xa3c098883904ea 0xf7401b82290d3e 0x2724027806f00ee)))) (q (q (q (w 0x10d42ea803f06de 0x10ec2b685330ae2 0xde011806d003a 0x188c3f384270f51) (w 0xb1c1a7403f886a 0x235449e81b501b2 0x1f743f58769087e 0x10ec31a87a50fae)) (q (w 0x8c35b84e30c82 0x188c213875c809f 0x10fc081406f886a 0xcc420080bf0632) (w 0xa3c168827500ef 0x8b4238806f0452 0x2724079803f009e 0x10ec32e86350ada))) (q (q (w 0xfe011806d003a 0x81412a85e10635 0x4c4168882f0042 0x26044de81b50d3e) (w 0x1dec36487590756 0x1c5c3c1877d0efe 0x10d433685d50ef2 0x2ba010c43b0c6a)) (q (w 0x162027c4390ae6 0x1d94114869f051e 0x17543eb87c90e4e 0x16621d856d086a) (w 0x25ec05f86070801 0xf943b4861711aa 0x10ec2b680a70fd6 0x127c35b406f80f6))))) (q (q (q (q (w 0x21ec4ad831107b6 0x16421a83dd0d32 0x226011843b0c6a 0xa3c168807711a9) (w 0x1bc23880890452 0x2724010804f00b2 0x197431a803f06de 0x8c036801d0876)) (q (w 0x984440401d806e 0x5644e487590756 0x1e143bd87730a1e 0x188c3bc87170f06) (w 0x8c00e84350cda 0x158c09683f88043 0xb1c0ca81a9041a 0x8a40988839058a))) (q (q (w 0x1f6c3b787d30e76 0x1c4c14c897c806f 0xb2c49386250a96 0xdc287880d1152) (w 0x272429a8271010e 0x188c2ea84d10042 0x14cc2b884350cee 0x124400e843b0ada)) (q (w 0x44c27c40218046 0x1db201bc7ef0f8a 0xdc02680f505de 0x1f443c187ef0596) (w 0xfec13f40378922 0x10d433b89d91316 0x128425480f0807f 0x143c01f877706b2)))) (q (q (q (w 0x124422587790f0a 0xf43188132807f 0x4c415d82c5058e 0x1e44e480870ede) (w 0x25e43e9873b12ae 0x10d42ea81390f8e 0x10ec2b685330ae2 0x183a026c4390ae6)) (q (w 0x166026804f8596 0x33c036c12d0ac5 0xaec2c38203058a 0x1dbc0af81310982) (w 0x24fa037c7d30e76 0x12a40e0806f0a1e 0x272425084a7010e 0xdc01f805906b2))) (q (q (w 0x19dc2ea84910896 0x15cc21d856d086a 0x134400e80230872 0x230c38c40218042) (w 0x14da01bc07b0856 0x19b433b83fb061e 0x11c428784350d0e 0x1e0c3bf87850ef6)) (q (w 0xc7c026403f8e2e 0x10d431184270f56 0xfc22587ef0fd2 0x1f4407a81d2809b) (w 0x8c01f804d009e 0x860108491003a 0x2764258832b073d 0x17a40ac837501e2))))))) (q (q (q (q (q (q (w 0x1362dc85bd0b6e 0xfec12d836713b1 0x4c429d853705b2 0x1341178269051e) (w 0x190431284fd0146 0x177c429866d0cba 0x10d421d84e309a2 0x10e428785330c7a)) (q (w 0x1e143bd86c9007e 0x1de438b87830efa 0xb3430483b8807f 0x64406483cd0ad6) (w 0x140427e82c5058e 0x6d4100841b12f6 0x8a41478131028e 0x19744e4876f010e))) (q (q (w 0x10ec2ef85c70c6a 0x1cec3f18439087e 0xfc3ed87ef0fa6 0x136011801d0042) (w 0x1660e184b3092d 0x43c2b181dd0419 0xbbc3b68373050e 0x19040d680590d6e)) (q (w 0x173c49e85710ae6 0x14cc21f843909c6 0x1f4439b87d90fc2 0xfc02682cb09a2) (w 0x13c011801d0042 0x74010803f009a 0x2fc499404d8046 0xa3c20d8501005a)))) (q (q (q (w 0xc444e4876f0452 0x1fa421f81a512b6 0x19b43ed87ef0fc6 0x10ec32e8635086a) (w 0x1f8446e87e6805b 0xb2c30784350cee 0x8c01f804d005a 0x3a200ec021003a)) (q (w 0x4ac156849706d2 0xb1c2b5864b0cd2 0x8621d865d058a 0xb60e181e5092d) (w 0x840d881a906c9 0xfe21f893d096a 0x13625489cd0601 0x10d42ea81690881))) (q (q (w 0x1c3c02b8718809f 0x1a6c3b9817305ce 0xf74213877512de 0x25e4027868b136e) (w 0x10d43118783020e 0x1dcc4e4821c809f 0x141bc40578eee 0x27244db87750e96)) (q (w 0x8c224801d00ae 0x20bc12a814e80af 0x1d641d5869f0262 0x1a2c4db83fb1392) (w 0x1e0c38b877900ae 0x13c21a866d0baa 0x2724436404f8046 0x1be0c9883880af))))) (q (q (q (q (w 0xb1415780cf00ea 0xa3c09888d503c2 0x175408987230d3e 0x15c21d856d086a) (w 0x13c08987c50f7a 0x1cc3ba404f8046 0x1d640b489b70892 0x17543c1801d1392)) (q (w 0x1dca02bc023086a 0x1dd43f88321084e 0x188c02b877f136e 0x15e00e8785086a) (w 0x1fba03bc3a10711 0x5a42244089849a 0x27240ae804b00e6 0x28e21a86230baa))) (q (q (w 0x28a057c0d311a9 0x602051c01d0046 0x22d422480b30366 0xefc4db88e107fe) (w 0x2cc19d89b68167 0x22408280a30dda 0x8c00e804f00ae 0x109c12586da8147)) (q (w 0x10d431184170dce 0x10d4311810502ba 0x7402780570112 0x12400840b38146) (w 0x2724430817304c6 0xefc479887f01b6 0xcec1ff88b50d5e 0x463f489b707ba)))) (q (q (q (w 0x12610c813d00c9 0x28c05980110dd9 0x15c0828089086a 0x46080801d009e) (w 0x13e1c0889907dd 0x1a7c22282010802 0x15c435b82ef0eb2 0x15e2cd80bf0a66)) (q (w 0x82410282550229 0x1a7c49e817d105e 0x1dfc4e487590756 0x7421a866d00ae) (w 0x1e0c38b87790022 0xfba02bc0230ef6 0x19a423c40898642 0xa6c3d440a38ad6))) (q (q (w 0x2ce3e285330c3e 0x17c059832100ed 0x34c20087c5059e 0x1de4e4876d0b36) (w 0x19c104820505e5 0x54c15a40b383da 0x166c21c80ed00c2 0x1ea402f888481af)) (q (w 0x1f9c05980d70d5a 0x34c067840100ee 0x27243b6859b059e 0x443e887370f8a) (w 0x804027405780ae 0x1ff40d7404f8d3e 0x1d74189806710ee 0x111415e87630e26)))))) (q (q (q (q (q (w 0x4e400f84010ebe 0x15c40a080170c26 0x744e4859b0a66 0x2240ae40778046) (w 0x166c31180bf00ee 0x15e0088057086a 0x1db203bc0bf0111 0x1fa048c0bf0122)) (q (w 0x7402b809111e6 0x444e4859b017e 0x15e07586b68023 0x27243b683851279) (w 0x1e0c16587c50226 0xdbc00f407f8022 0x36c399856e8123 0x1dfc0b581810786))) (q (q (w 0xcac2da830b0d36 0x27644c783fb071a 0x10d42ea86251316 0x1c5c3bc81070202) (w 0x203404887c30eee 0x175409c886d0d3e 0x5543bb4091886a 0xa6428a40eb8e2e)) (q (w 0x21c493880d0aba 0x124403380eb0596 0x166c21a85d50c4a 0x7403f80910282) (w 0x15144e485330ae2 0x1dc29a40eb8022 0x1754048859b01d6 0x442a289c9086a)))) (q (q (q (w 0x8ca048c07f003a 0x23c44bd8111032a 0x1ddc3ac83ab088a 0x3ae00e80230ef6) (w 0x19fc2ae80cb030d 0xa6443687630b36 0xb2c0438927101a 0x15b431289c901d6)) (q (w 0x14cc21d85d50ae2 0x1fc0488401086a 0x1fe0088545003a 0x21e4eb853d04e9) (w 0x54c119806f0ac5 0x4440868087019e 0x189409882d9023e 0x1dec3bb87590756))) (q (q (w 0x15b43bc87170f06 0x8c21a85d50876 0x1be00e89c90022 0x21e43681131081) (w 0x5c18384190ec1 0xe140bc809b007a 0x166c33f855d0282 0xfc40778087048e)) (q (w 0xf4c03782cb124e 0x175419f85330ae2 0x1fc0088545086a 0x1894075406f9392) (w 0xf5c3b0407f8f06 0x100403f8087088a 0x17542b8856d00de 0x272421a85330876))))) (q (q (q (q (w 0xb6c44d406f8022 0x264068815b0232 0x100c02480650086 0x10e21a86770baa) (w 0x12622a84530a95 0x106c1f0809f0525 0x1c5c2a2841d0252 0x48c3b980bf0eb2)) (q (w 0x8c03988f30892 0x7403784030022 0x1fe08089c90756 0xb6404f89d70a79) (w 0x10ec49e841b0ada 0x4403f840101a6 0x1e0c38b8779003a 0xeac3ac80230ef6))) (q (q (w 0xcdc2cd807f9392 0x1002043c06f003a 0x1fc04380918612 0x18aa03fc9c90eb2) (w 0x6cc47980df01b6 0x68440684490bde 0xb2c49e804b00e6 0x1db2025c4350baa)) (q (w 0xfc402584010522 0x272403f82cb127a 0x7403780230022 0x100421a86230b66) (w 0xb2c49e83f10096 0x4403789c900fe 0x1072008c023003a 0x17c39c401d8366)))) (q (q (q (w 0x1932037c2810097 0x100203fc95f01ce 0x27240414087823e 0x42041c40300ca) (w 0xa1419e401182c2 0x21244328201096a 0x266008847f1342 0x229a04dc9a10021)) (q (w 0xecc488894d024e 0x264226847f00aa 0x27f446840558022 0x244410d8009042e) (w 0x26c1d3847f03e2 0x4404c844d00aa 0x26623f888680ab 0xf6c00880bd09f5))) (q (q (w 0x1f340e3409b80aa 0x277434587a50e5e 0xe4c3e1811e813f 0x26c4ee8139013e) (w 0x58c1c9809e81b7 0x115c4ee86b705de 0x27e4ec809b01b6 0x202206dc2090609)) (q (w 0x1fa43bf87690596 0xd1c3b940df8d16 0x44c00f809081cf 0x24614189dd01ce) (w 0x2762073c01f03f1 0x3ae4e480918122 0x3be3d289430f55 0x47206dc28b01b5)))))))) (q (q (q (q (q (q (q (w 0x27c07540f180d2 0x16bc32240eb8136 0x20424a80c303be 0x15c407486411152) (w 0x14cc1a584e30c46 0x1dcc364877d086a 0x112c4df84f48187 0x268c1a6875c820b)) (q (w 0x242c4db83f30196 0x100427983b101a6 0xb3c08982d7002e 0x414079855100f2) (w 0x14cc21d861f0cba 0x32e4e480eb0022 0x1dcc05c847d0d35 0x51412189b6820b))) (q (q (w 0x20407881050802 0x15c4309861f1152 0x1d6421a85330c46 0x1de438b87770ee6) (w 0x41e3af8482820b 0x42600f840107ae 0x1d7403c80d3010d 0x414084879d0f86)) (q (w 0x2724075813905ea 0x32c04880cb0022 0x151427a40799392 0x134400887770186) (w 0x44c26f80868123 0x21e299861f0ae2 0xea442540c38122 0x10041da80a48197)))) (q (q (q (w 0x7fc280850d0196 0x8a421f80d9005a 0x1e743b087bf03da 0x30c3de87230f76) (w 0x10ec32e856d0122 0x24600884e30c82 0x24407980870aa1 0x21e03c89c901d6)) (q (w 0xc4c06982fb06ad 0x3c407c801f0802 0x184c1b888a90102 0x14cc1a586230ae2) (w 0x1dcc3ac877d086a 0x2063bc87170ef6 0x41c200409181ce 0x246048879d003e))) (q (q (w 0x27240758079010e 0x34412980ac80f3 0x1cbc3e6813f1152 0x2b617d89b6810f) (w 0x14cc2ff837d07c1 0x94c3e680ac8187 0xf840a080c301a2 0x30e2998571016a)) (q (w 0x1d4c3e680b50159 0x30c034806701f2 0x14cc3098313099e 0x4e420b8404815b) (w 0xefc28f884a816b 0x143402688b08187 0x259409382cb050a 0xdb2026c76f129a))))) (q (q (q (q (w 0x11f435b40cb874e 0x3463b980b90d36 0x10fc01f802d0b51 0x8040a686a7005b) (w 0x1a94351869303da 0x18d426880b90d32 0x9c2a2843b0cba 0x34435b852d08fa)) (q (w 0x19c45483ac8173 0x34c14080f10482 0x1dec3b987590626 0x10d431187790e2e) (w 0x116a033c5330ae2 0x21ec189803f11d2 0x14b43b287630ece 0x39e21d863503ea))) (q (q (w 0x19a4063844f0255 0x25ec015810b050e 0x15c411480d3088a 0x10ec32e856d0a66) (w 0x85c06580e7018f 0x134429681f504be 0x1adc2a2843b0c6a 0x2e42008067004e)) (q (w 0x272402a84e30c82 0x3d43f140558022 0x12409f40b98f96 0x19dc06980c70596) (w 0x15427a40c7886a 0xea436940558022 0x11ac1f380bf0322 0x39e242832713be)))) (q (q (q (w 0x7aa075c05501e5 0x118a07cc4350c46 0x13f4280850d0752 0x1974114863b087a) (w 0x272407580f90876 0xe0a082c01100aa 0x235408581750356 0x111401d80f308ea)) (q (w 0x15b407c80d30502 0x1004299843b0ae2 0x1544e48457020a 0x13041948936820b) (w 0x1f3400381ed0c2e 0x10e42b9843b0ada 0x1e21a8623084e 0x1c9c0a388e908b9))) (q (q (w 0x18d42b6817502f6 0x74400341078876 0xb405d40078922 0x1d4c3eb87cd0fba) (w 0x151429686b7000e 0x190421d865d0c6a 0x724008844b09c6 0x3e407581a1020e)) (q (w 0x4144e4807900aa 0x1c4c05640078022 0x2d2016c7650eba 0x111423a8175018e) (w 0x1c2008067005a 0x14cc21d85710ada 0x1e4008852d020a 0x14a2003c0551392)))))) (q (q (q (q (q (w 0x188c0dc402d890a 0x1bc439d4067886a 0x2b60bb817b0e56 0x6ea05ac0ef0ee5) (w 0x24c141813f1152 0x1d743b187590e26 0x14cc2ff84350c46 0x1dbc4a187688127)) (q (w 0x76403640c78eb2 0x2054404828b050e 0x1fa40f682cb124e 0x10d42ea872f0f9a) (w 0x8a4299857101e2 0x2d406380670ea6 0x272402a800700db 0x3be41e818281d7))) (q (q (w 0x3e607581a300f1 0x169c36a82850555 0x24c2004105882e 0x2cc0bb819e8127) (w 0x1a4033808702e2 0x188c069859b07c2 0xf6405a84350c9e 0x3e4200809b0126)) (q (w 0x19e00880eb1392 0x1dba034c1050eb1 0x17543ac80691112 0x312034c4350cee) (w 0x42c13c81ab02ea 0x142a043c229112e 0x25ea002c0050e82 0xac412e4093850a)))) (q (q (q (w 0x95423983ba8137 0x140427e8103013a 0x10ec32e86350572 0x27605f84390ae6) (w 0x26e21a86770135 0x71427e84550139 0x8a434b843f03b6 0x33c21d865d1012)) (q (w 0x188c216409d8b36 0x194085810f086a 0xe644ec40b38226 0xf40ed807c816b) (w 0x202434b80c902ee 0x47c3de4017802e 0x1f60bd8442807b 0x31600680e106c1))) (q (q (w 0x100403980810eed 0x206224875901a6 0x226190808d0111 0x1dfa070c3db11e9) (w 0x3e63bb869b1212 0xe8426189d511e9 0x41e35e89d8820b 0x42637d84270e0d)) (q (w 0x45635b838d0339 0x46643e82950a09 0x40a08ec0730801 0x224c1148897017e) (w 0x197431a84390b8e 0x22dc38841038876 0x49e37b87031126 0x1ada099c6210d6d))))) (q (q (q (q (w 0x19d435b413584fa 0x4fe46186b6827b 0x1ada0a2c8310d6d 0xbac35b405d80ba) (w 0x56610a86b682ab 0x1ada0adc1bd0d6d 0x13435b415d8812 0xbe01786b6809b)) (q (w 0xd8201bc0370d6d 0x314386400d801a 0x282062c7010dde 0x251422340a18762) (w 0x9540c2415f887a 0x4c405a8121040a 0xfec18280db0a6e 0x5f42ea866d001a))) (q (q (w 0x1c04377843500e2 0x9a43f2870708e2 0x2d6008870b0e06 0x10d42ea800f02d1) (w 0x2d6008870b016a 0x1c3416580c51279 0x253c27540c58dee 0x22f4237886f071a)) (q (w 0x844336800d0402 0x3143838435127a 0x1f9405a870d0596 0x9a437b870b0e06) (w 0x28a05ac2310022 0x19b41048205058a 0xa3c21a869f127a 0xfd424681f68147)))) (q (q (q (w 0x11bc1e58848818b 0x502090c3f51026 0xe40974131802e 0x7f425341418b02) (w 0x112c49c83590e72 0x25ec0ca803282d7 0x1dfc07684450502 0x171c41386f70ef6)) (q (w 0x123a019c1750872 0xa8c42c88370dba 0x119434881731262 0x225c4bd86cd017e) (w 0x64401982290da2 0x175425a820113a2 0xdbc21c85c7086a 0x90400d842c82e3))) (q (q (w 0x1ce43bb810d0762 0xa04069803b00be 0x1c5c37b877f088a 0x10e441384350c46) (w 0x436134803506de 0x1a2c17d84bb05fd 0xc1c27989b700ea 0x5d400c873904a6)) (q (w 0x11d401d810b00be 0xd41b784450502 0x4ec1bb407584d2 0x13741c6893108b2) (w 0x4ac25f82e31032 0x15ac332864b05f6 0x1fec3db82c70b42 0x1c043818707095a))))))) (q (q (q (q (q (q (w 0x43411480750dde 0xd40b8828b050e 0x9a422582a902d6 0x172c2a2852d0922) (w 0x193c31184e30cb6 0x10e42e38827086a 0x5c605a85330c26 0x124c14e86e90289)) (q (w 0x169c09787a7074a 0x92c43884c7093a 0x5164ed893c825f 0x10e4413812f0586) (w 0xcc283412f8692 0xce38b87790efe 0x1c1c4db83f3029d 0xb1405786ef0e02))) (q (q (w 0xce49e84b50066 0x5c4097803513b6 0x5c605a826906de 0x4220b9c0070ded) (w 0x42621a8623000e 0x30c00f417b82e2 0x27641c982fc803f 0x169c14284170066)) (q (w 0x7c01a810700f2 0x2d4134817102f6 0xa8c0188836803f 0x1c2405089aa8063) (w 0x340a88031017e 0x112c0b082a90452 0x59c1de896b04f6 0x59c0a080b5003e)))) (q (q (q (w 0x8c405a801f12d6 0x115422784fc803f 0xce11886f68063 0x3b434d89311109) (w 0xe741cc806a8143 0xec39c89d90eee 0x6541f0859b00be 0x1dec38b849104de)) (q (w 0x11bc4cc406b86de 0xc441d4845f05c2 0x9e405f83ef07d6 0x10ec31a84390b8e) (w 0x1ce444280f88187 0x30c13683e100be 0x434050828500d6 0x14cc42986f701d6))) (q (q (w 0x8c43bf877b016a 0x158c096813080d7 0x23540f082c5019e 0x10e44138949096a) (w 0x8a421d865d0062 0x654096859a8143 0xb1c061856304de 0xa1c25680750f6e)) (q (w 0x3ac06d80a1050a 0x1c3439d87db0fd2 0x15cc32e803101ea 0x175432788270b8e) (w 0x124421a84390876 0x1ac114801f016a 0x253c251406b8462 0x30e1e288150382))))) (q (q (q (q (w 0x112c00f83bd0452 0x166a035c23100d6 0x1c344ab8979002e 0x209c32e803101ea) (w 0x5e11484390876 0x222c36b8101049d 0x1de438b80370246 0x406037803481db)) (q (w 0x1ac13480ed81da 0x43600f85330ae2 0x7bc11d834305d1 0xe341cc8637070e) (w 0x1ddc49889d91316 0x1ac296810d01f2 0x214c30f87790e2e 0x19dc00f87850a66))) (q (q (w 0x2d421a85d501b6 0x3ce37b80f30efe 0x1ec215813f10c1 0x1c340d086ed0202) (w 0x40621c882704d2 0x382025c04b07c1 0x9b402587030236 0x6b414388ab04d6)) (q (w 0xb2c2e789270092 0x124418f843d0202 0x15cc21a86770baa 0x12e21d86350872) (w 0x35c01a88850d5d 0x255c4bc84d700be 0x1c3439d87d30fd2 0x10e44138269003e)))) (q (q (q (w 0x6e00d845e81af 0x219c04b830709aa 0xe1401d868b1016 0x173c21d863507c2) (w 0x10d42ea89270596 0x4364a1870681c3 0x9ac136822701c2 0x6b414388ab02f2)) (q (w 0xb2c2e789270092 0x12441b7804b01ae 0x19dc2ea80f3003e 0x12e21c8573086a) (w 0x188c3f484270f55 0x6c3d040d7886a 0x25c14b830709aa 0x173c21d86351296))) (q (q (w 0x43c1f086770092 0x10d42ea8927070a 0x1f42d2401b8596 0x1f5c3d280f10056) (w 0x209c1c2810f0036 0x9ac0bc843b0c6a 0xa1c455822704da 0x173c0d684390ae6)) (q (w 0x19dc02485d5124e 0x35c08682cb086a 0x1e4083401b8922 0x14b4025801a8057) (w 0x3cc03580b5003e 0x24c439c401b8462 0x20da025c23104f6 0x107c28688f700ba)))))) (q (q (q (q (q (w 0x26ac165803902c2 0xef41e2827b12d6 0x12c05a801f02ce 0x12e118806b0036) (w 0x10c404b84b7043d 0xc4c0b080ab0d7a 0x100c1658049001a 0x10d433b86230922)) (q (w 0x26541e285330bfe 0x884107405d9326 0xd0c1a284a9094a 0x107c4c180970862) (w 0x340b080ab0d7a 0x10e42b984350c46 0x26ac16585330bfe 0xef41e2899300ba))) (q (q (w 0x1ac00f852d132a 0x8c402580b50036 0xdc445854e8037 0x1284254806f006a) (w 0x9a408283590f0a 0x209c21a86770036 0x1bdc49c801f8872 0x44430e40378896)) (q (w 0xec422283f3120e 0x27644c58037006a 0x1de437b801f0eee 0x209c1b7849104d2) (w 0x40200fc44b0872 0x5c07a836f004e 0xc400d851d0922 0x2d421d865d0452)))) (q (q (q (w 0x222200bc231003e 0x7e21a86770baa 0x9c21c882701d9 0x9a405a801b06de) (w 0x7943db40378dee 0xe6c0f784bd05b2 0x1ddc4ec898b0c6e 0x30434d8601006e)) (q (w 0x1754268852d0922 0x1de438b84350cee 0x6c05a80270f0a 0x5e00b823106de) (w 0x5542cd80770069 0x209c386810112f2 0x6c1b780270872 0x244a01bc269016a))) (q (q (w 0x6c01b85cf0402 0x5e1188017016a 0x244a01bc4c51259 0x150a025c73903f6) (w 0xe3401b405d8912 0xa14152808f12a2 0x1fa01bc03900ba 0x273a035c3d100be)) (q (w 0x5e00d80170182 0xb7a02ac0550ded 0x240c0f482c30a4a 0x23040e0814d056e) (w 0x112c21c857309ea 0x5c05a80550452 0x32c06140778036 0xef413d82291242))))) (q (q (q (q (w 0x8c4225801b00ee 0x344041803480ef 0x1c5c3bd87730dee 0xa1402e407f8462) (w 0x175400b87ab124e 0x2d400d80a9086a 0x7404a80ee8107 0x1cf200ec0a900e6)) (q (w 0x17414282a5124e 0x23e05481b70266 0x1c343ed80d300c9 0x19621d863503ea) (w 0x22ac381889508c1 0x124145828701fe 0x19416585cf124e 0xd40fa808f087a))) (q (q (w 0x19dc2ea8491003a 0x18d421c8573086a 0x1fc04184030876 0x8c413480a9002e) (w 0x7603b80b50036 0x1262e781cd0d95 0x1b2c14686491209 0x23e21a85d50e1a)) (q (w 0x4b403e826b12c5 0x3c4455810f0216 0x1ac41458287070a 0x249c36286b30d86) (w 0x124047848b0596 0x13442968491003a 0x15cc41384350baa 0x20c21d86350872)))) (q (q (q (w 0x9a4054801700fe 0x1dc05a801b0462 0x24ac03c829e803b 0x1f600f870c8093) (w 0x7402480790dee 0x2d400d8231002e 0xc04435897a803b 0x45c00185888093)) (q (w 0x19fc1bf80cd01aa 0xe21c85730836 0x8c40db8133106d 0x174262885680ff) (w 0x10f422d846f09d2 0x8c40b0815900fe 0xc4c21d86351242 0x265413d896b1326))) (q (q (w 0x1dc118801d001a 0x5e00b80b50036 0x6e38583f50851 0x5c02880350462) (w 0x7600b808b04d2 0x8c400b8051020d 0x5d40df401d803a 0x51c16382c50352)) (q (w 0x10e42e3893d096a 0x8a421d865d0062 0x1674163837e80ef 0x27440cc85ab02de) (w 0x35406684770a26 0x204c21b85cb0b8e 0x8a427184390836 0x3422b807f87ea))))))))) (q (q (q (q (q (q (q (w 0x9a43858781003a 0x1c0437786f70e0e 0x76118801700a2 0x20da041c8550189) (w 0x24ac0ad818b05ca 0x1c3445b8206812b 0x9a43858781012a 0x130c0418168812b)) (q (w 0x20e1fa86790e1a 0x16fc41c819104c9 0x1b4400585d5017e 0x20c01a80950d9a) (w 0x8a4134870b0f02 0x484206870c8017 0x1e04005800d07ea 0x14437b82690e16))) (q (q (w 0x2e118801d002e 0x5c0288231046d 0x26b427e400b8016 0x1ba028c0f7003b) (w 0x1be27280070ae2 0x20e2cf8485054d 0x18ec04ac06f0069 0x2a6134800b002e)) (q (w 0x25740548083106d 0x9a400580170552 0x5c04580068107 0x206c48c896c8153) (w 0x30e2cf800a816b 0xd41fb80150d75 0x1c8c06d81e2802b 0x44c32d85d50f76)))) (q (q (q (w 0x18642e085bf058e 0x5411488970092 0x2c405a82450186 0x9a4054803501a6) (w 0x151429684570922 0xaa400b800b12ba 0x2c403b86f68163 0x20e00b84570106)) (q (w 0x1bc41b859f0d61 0xaa44ae863b006a 0x1be134800b002e 0x19740b180750eed) (w 0x15c41b7864f0b8e 0x27c21a84390876 0x5c22b826909ca 0xf241d8833480eb))) (q (q (w 0x34c2a3881b12da 0x257413480a9006a 0xa1415480170016 0x2a42a388368153) (w 0x20c142828d00de 0x2c00b895d0552 0x5c073800a80df 0x9a40378095087a)) (q (w 0x25622b80768107 0x25414284850a85 0x5c04186f7012b 0x22c04f40838016) (w 0x36c345409f802e 0x10d403a859b0baa 0x1d6134803501a6 0x2a6041809f048a))))) (q (q (q (q (w 0x10e403a82870269 0x72c134803501a6 0x5203ac083013e 0x9a400b800b057e) (w 0xb1432d81e2802b 0x17043dd8723058e 0x8a444b80dd0092 0x14b422b8491002a)) (q (w 0x27c01a80d30a8a 0x65c18881a704d2 0x121c1c880170016 0x5c05480751042) (w 0x56041806f0016 0x131c0e5885b0949 0x1ac42cf82bf1042 0x197c309861f0842))) (q (q (w 0x26cc01a815f0762 0x20c00a86f70dfe 0x9a4005801700de 0x56c4638008802b) (w 0x2c00a847f1256 0x20da00ac231002e 0xaa44b5859f02c2 0x5c005823112ba)) (q (w 0x72c0ea4049802a 0x9415f8821098e 0x9ec4b581670b3e 0x5400b800b0462) (w 0x13f4255863c802b 0x122012c43b0cba 0x3ac37b4015802a 0x5c00a802c8093)))) (q (q (q (w 0xef402440158016 0x1be11883bc805b 0x27641c684111221 0x20e223831c80eb) (w 0x19c00b80150016 0x5c00a849100a6 0x584029400b8462 0x2c00b80150922)) (q (w 0x11c4081400b8462 0x1f9400d8707006a 0x4438587030dee 0x116a00ac00b04d2) (w 0x1b341ea868509b2 0x18d420b89d9136e 0x197444985010e0e 0xcbc04640178876))) (q (q (w 0x24c43fc401b8c0e 0xea41e0835c80a7 0x250c30b408d8016 0x234412409f90c2) (w 0x246a00dc07b0036 0x7042578135050e 0x1fe41a180e9092a 0xa04222805f0076)) (q (w 0x1dfc37b80db01a6 0x17543bc86c90efa 0x190421c8827086a 0x6c01a800b09c6) (w 0x25ec4b3403b84d2 0x171c1d1833d050a 0x8f41c4408d8872 0xa044bd805f050a)))))) (q (q (q (q (q (w 0x1c0a054c269006a 0x209c04680a9002e 0x5400584390b8e 0x8a4134801b006a) (w 0x70c46740178076 0x1fe417980870686 0x11d402f810f0032 0x209c0698281088a)) (q (w 0x138c32084390b8e 0x8a40188269006a 0x13b4046c43b0cba 0x29c05680b901b6) (w 0x1ec21a85d5013e 0x10fc02c812a814f 0x21c143866305e6 0x11144bd812d021e))) (q (q (w 0x171c41380d30502 0xc427186410872 0x21e21d865d0452 0x175405680db09da) (w 0x21a054c0b9086a 0x1c1c05d88150c62 0x2a439787d70fd2 0x171c21a85d50172)) (q (w 0x29a054c2290872 0xec00b80a90026 0x2c134801b006a 0x1b200bc0150a5a) (w 0x13b4383401b84d2 0xb4084801b0077 0x53c25a4017802e 0x8fc333851a8037)))) (q (q (q (w 0x88c1cb83cf06c6 0xec40128281088a 0x151449c80350a06 0x184c21c882704d2) (w 0x14b421d865d0a66 0x1df4364877b0e2e 0x243a012c7770016 0x1e1407c89d9022a)) (q (w 0x1df43bf86f7004a 0x190421a86230d92 0x5c00a800b09c6 0xfc17b8808804b) (w 0x1f5c3ee80bb0d16 0xc427186410e5e 0x2c21d865d0452 0x5d404387be805b))) (q (q (w 0xa0423a83510032 0xb406d8939006a 0x209c21a85d504d2 0x14b400584390b8e) (w 0x24e401a40198a8a 0x5413480190f5e 0x19740128229002e 0x25e200ac00b0876)) (q (w 0x2c056809d0136 0x64405803c8033 0x37c05680db011a 0x10d42ea82690172) (w 0x5401280170016 0xac01280150076 0x43c02d4015802e 0x34c23a8175014a))))) (q (q (q (q (w 0x8a400684390b8e 0x5c2f88706802f 0x13f4271864100b2 0x197421f8501076a) (w 0x11c00682290876 0x1bc21f89451356 0x5400689b1132a 0x8c4005843b0cba)) (q (w 0x441188126802b 0x5401180328033 0x113418e8048804b 0x9411880150016) (w 0x8c11887e4804b 0x25422b807704d2 0x1c1a012c015004a 0xa43f286ef00fe))) (q (q (w 0x5422b82690046 0x1bc1148031001a 0xc7421d865d004a 0x560058015089a) (w 0x264c19287091355 0x2c012800d01fa 0x2aa00ac231002a 0x5400580fd09ce)) (q (w 0x56118802500de 0x632011c0110065 0x9a443e811904b2 0xd2012c0150016) (w 0x9a404585a70126 0x125c000891a8057 0x12a40eb82490a7a 0xb0c43884cb0056)))) (q (q (q (w 0x1de438b8067028a 0x190421c85c70efa 0x10d42ea80db09c6 0x94224843d0a3e) (w 0x54005877f0046 0xf3c28c40018066 0x23ec3348811136e 0x8c296823905aa)) (q (w 0x175406d87790e2e 0x43c28015086a 0x1bc005877d0efe 0x1c0423880a28003) (w 0x8c4381870b0dde 0x5400085450022 0xae00881248047 0x1f9403840238046))) (q (q (w 0x8c400687030052 0x494011801104d2 0xb1400d40238022 0x1c2c377870107f6) (w 0x421486f30fca 0xac11882690022 0xbc21189928037 0x3413d802907ea)) (q (w 0x49400d80230462 0x276c09b40238022 0x941ec84488057 0x8e01180150016) (w 0x139a012c2310e19 0x8c00d80fd0462 0x6c071800b0002 0x25e408f87c68037))))))) (q (q (q (q (q (q (w 0x112400a826900e6 0x3ea016c00b0046 0x27c00286af016e 0x1ec059801300c6) (w 0x2bc22284d7050a 0xb401a828101a6 0x209c224801504d2 0x1fa439d87db0872)) (q (w 0x4e404781a10dda 0x1600580230002 0x100c03980650069 0x9a400280790f56) (w 0x2c2248023002a 0xa4408e40058272 0x249c1c289430d16 0x5413480050596))) (q (q (w 0x112400d852d0002 0x1600584350baa 0x4e00280230049 0x400989430249) (w 0x79c3db4005800a 0xbc357820b073a 0x22c01a80af050e 0x14b4000826900ce)) (q (w 0x1cec00284570036 0x10d42ea80db0c9e 0x8c01280230fd2 0x14b400a82908027) (w 0xd409280010036 0x144a182690116 0x49200ac0010026 0x144a1801500ce)))) (q (q (q (w 0xf12002c0010026 0x17c407140138462 0x8c00280fd0026 0x106a000c0010016) (w 0x66c05f8499055a 0x22437d8417009e 0x227436680350952 0x190416483f50402)) (q (w 0x138c37989b7096a 0x1f94382870b04d2 0x4400582690dee 0x3a002c2310002) (w 0x1600080050462 0x437b851d00cd 0x5ca007c231000a 0x4e00280010a3a))) (q (q (w 0x21f408c82570b4d 0x541188012802b 0x1400582690892 0x8c414f400f801e) (w 0x64c01f80a08027 0x171c0a3807702ea 0xc427186410872 0x6e21d865d0452)) (q (w 0x1a011c17f0b51 0x14b449589150a3a 0x8a003c001000a 0x10e42b9843f0042) (w 0xc427186410c6a 0xa2c21d865d0452 0x5411880068043 0x1400582690892))))) (q (q (q (q (w 0x51c142853e800f 0x11a400481910a4a 0x11fc495844d12ba 0x171c00580070132) (w 0x14000800f0872 0x242928964800f 0x24ac005844d027a 0x221c000800508fe)) (q (w 0x1bc003400988fe 0x8a44bd8012801f 0x3421c85c7001e 0x4002892b000e) (w 0x5dc01089948027 0x4c17c82b70462 0x10e42b9800f0452 0x14b42a2800109a2))) (q (q (w 0x1c00580fd000a 0x2c1348449002a 0x40028009000a 0x10ec32e8018800b) (w 0x102003c00b000a 0x2621c882700c2 0x3940a9822b0835 0x158c31f8045032a)) (q (w 0xb5416c88fb030a 0x18d421a85d50602 0xd8c269400f8876 0x9b41358143008a) (w 0x3c14280510456 0x30434d86010012 0x175426886f700aa 0x18d421c8827086a)))) (q (q (q (w 0x4003852d0876 0x1b243be87790e2e 0x143c2877b0016 0x6c386400f8462) (w 0x4e21a85d5124e 0x7c39d80210fb5 0x14b426880b90026 0x14000800f0462)) (q (w 0x1bc003c0070016 0x9442c58116801f 0x5c00181cf1012 0x7d406c83130596) (w 0x13f42808993076a 0x140c09480c100b2 0x26540b3827b087e 0x340008231078a))) (q (q (w 0x197431a800701fa 0x1427186410876 0xe00782290016 0x6143bb823f023d) (w 0x33c01a81a900e6 0x9a420d897b04e6 0x1c5c21c85c70892 0xb5425a80030ef2)) (q (w 0x10d42ea830105b2 0x1e00287850016 0x180411a80c90ac9 0x9da007c4350baa) (w 0x83406081930102 0xb64003800f0d36 0x9a418084b505aa 0x10d42ea800309a2)))))) (q (q (q (q (q (w 0x1c5c00584390b8e 0x143c2877b0ef2 0xe440d40078002 0x1aec1d080bd0292) (w 0x40018007051a 0x10c01a40078022 0x2443b9859b00e6 0x112413480070102)) (q (w 0x1de438b80030016 0xcc00287850ef6 0x9a40088508800f 0x52439e400f800a) (w 0x1cc04883a10072 0x2bc10080350312 0x2c2248269096a 0x1400080070006))) (q (q (w 0xa1402e80008007 0x3c002808f0006 0x7c0034003800e 0x1f4003800f0006) (w 0x8c40038005001e 0x25a003c06f0007 0x10dc28b820d0966 0x22f41fa883b0362)) (q (w 0x1f943778701010a 0x9a413d83c50052 0x10d433685d509a2 0x411880fd001a) (w 0x44001800b000a 0x1ad42664007800e 0x4118827b00ae 0x1c001800b000a)))) (q (q (q (w 0x4400786f68007 0x75c43140078462 0x6c429c8517041a 0x5b445e83f508de) (w 0x3421a866d09a2 0x1c0438689770402 0x9a43f2870b0dde 0x421a85d50022)) (q (w 0x8c4003800b000a 0x1e0ae89ce800b 0xc00280750001 0x60008003000e) (w 0xe00089c90de9 0x1e11880058022 0x1a62005c001018d 0x128425482ff00a6))) (q (q (w 0xd2006c76906b2 0x21b43b0816b1202 0x1bd421a864f001a 0x8c44e4844b0002) (w 0x3e4988332801b 0x116c2a184d51395 0x10ec31a83110672 0xcf426486988027)) (q (w 0x4c1c440178746 0x19043fc8343092a 0x1da400b800f09c6 0x14cc429887b0ece) (w 0x1c00680010eca 0x272411880010dea 0x55c0a0866a801b 0x1d6409787390ec2))))) (q (q (q (q (w 0x3400a84490dea 0x1a62007c0070002 0x3400789310056 0x2c0008769000e) (w 0x4ea005c2311392 0x27dc3b7400d87b6 0x18b436a85df082e 0x1a64199820b02ca)) (q (w 0x1da4006805f1262 0x34226831c801b 0x340b18760801b 0x43ac86f50116) (w 0x2c22b800706de 0xf64006c2311392 0x1dba007c0070016 0x34041800f09de))) (q (q (w 0x272400080070016 0x2e00083c6800f 0x1e00083c7000d 0x441b7802709e9) (w 0x3600086f5000e 0x1d8401b83af00d5 0x1d6400680890096 0x441b780270ede)) (q (w 0x8c400080070dea 0x3e013804c801b 0x17e2009c0110ce1 0xadc2588353044a) (w 0x5e02c82130936 0x44c00b82b30039 0xb2c1238285035a 0x15cc32e864113ee)))) (q (q (q (w 0x242ea876f0296 0x9c21c843b09c6 0x1c4c3ac887b086a 0x43b287670ec6) (w 0x540c740098022 0x4406086990012 0x4224800706de 0x260008671001a)) (q (w 0x1c1b7800f0025 0x272400480010eb2 0x1a2003c001078e 0x44e4807901d6) (w 0x2c0018005000e 0x7490462 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1182,(R Z2247 u36 36),Z3690⟩,⟨Z346,(R u95 Z1372 95),(R u100 Z2679 100),Z3881⟩,⟨Z618,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,Z3424,Z4062⟩⟩,⟨⟨(R u1 Z104 1),Z1236,(R u63 (R u48 Z2388 48) 63),Z3756⟩,⟨(R u1 Z424 1),Z1430,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z657,(R u100 Z1777 100),Z2995,Z3996⟩,⟨Z962,(R u100 Z2043 100),Z3491,Z4108⟩⟩,⟨⟨(R u1 Z211 1),Z1282,Z2511,Z3803⟩,⟨Z513,(R Z1498 u125 125),Z2779,Z3930⟩,⟨(R Z748 u31 31),(R (R u100 Z1850 100) u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4018 u23 23)⟩,⟨Z1023,Z2103,Z3574,Z4129⟩⟩,⟨⟨Z302,(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z548,Z1535,(R (R Z2884 u55 55) u64 64),Z3953⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1900 u97 97) u102 102),Z3321,Z4040⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3620,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1200 32),(R (R Z2299 u46 46) u61 61),Z3706⟩,⟨Z382,Z1398,(R u100 Z2690 100),Z3885⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3446,Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R u63 Z2396 63),Z3762⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),Z2753,Z3914⟩,⟨Z671,(R u100 Z1781 100),(R (R Z3016 u106 106) u114 114),Z4006⟩,⟨(R u18 Z971 18),Z2064,Z3498,Z4112⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R (R Z2537 u97 97) u114 114),Z3816⟩,⟨Z524,(R u32 Z1503 32),Z2794,Z3938⟩,⟨(R u95 Z758 95),Z1860,(R (R (R Z3198 u46 46) u61 61) u64 64),(R Z4024 u23 23)⟩,⟨(R Z1046 u23 23),(R (R Z2115 u97 97) u106 106),Z3589,Z4141⟩⟩,⟨⟨Z318,Z1341,(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨Z558,(R u127 (R u95 Z1592 95) 127),(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨(R u48 Z795 48),(R u34 Z1911 34),Z3327,Z4046⟩,⟨(R u82 Z1103 82),(R (R Z2218 u108 108) u111 111),Z3637,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1212,(R u110 Z2311 110),Z3721⟩,⟨Z404,Z1403,Z2700,Z3897⟩,⟨Z633,Z1746,Z2968,(R Z3982 u23 23)⟩,⟨Z917,Z2014,Z3460,Z4093⟩⟩,⟨⟨Z184,Z1259,(R u63 Z2402 63),Z3773⟩,⟨(R u65 Z450 65),Z1455,Z2761,Z3919⟩,⟨(R u110 Z715 110),Z1791,Z3087,Z4010⟩,⟨(R u18 Z983 18),Z2076,Z3521,Z4119⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z530,Z1510,Z2859,Z3942⟩,⟨Z777,Z1872,(R u110 Z3220 110),(R Z4030 u23 23)⟩,⟨Z1065,(R u34 Z2132 34),Z3602,Z4149⟩⟩,⟨⟨Z332,(R Z1362 u31 31),Z2652,Z3861⟩,⟨Z588,(R u127 (R u95 Z1598 95) 127),(R Z2911 u128 128),Z3962⟩,⟨Z808,Z1959,Z3337,Z4051⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3644,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,(R (R u110 (R (R Z2376 u102 102) u106 106) 110) u112 112),Z3733⟩,⟨(R u1 Z417 1),(R u32 Z1412 32),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z643,Z1766,Z2989,Z3986⟩,⟨(R Z940 u23 23),(R u48 Z2025 48),Z3465,Z4101⟩⟩,⟨⟨(R u1 Z195 1),Z1271,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3793⟩,⟨Z488,(R (R Z1470 u31 31) u61 61),Z2768,Z3923⟩,⟨Z724,(R u100 (R u98 Z1828 98) 100),(R (R Z3094 u59 59) u64 64),Z4014⟩,⟨(R u82 Z1000 82),Z2086,Z3559,Z4123⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1319 82),Z2597,Z3833⟩,⟨Z539,(R u32 Z1515 32),Z2878,Z3947⟩,⟨(R u32 Z783 32),Z1892,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4034⟩,⟨(R u18 Z1077 18),Z2179,Z3616,Z4156⟩⟩,⟨⟨Z341,(R (R Z1367 u31 31) u59 59),(R Z2670 u36 36),Z3874⟩,⟨(R Z614 u108 108),(R u32 Z1618 32),Z2922,Z3967⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z3384,Z4057⟩,⟨(R u95 Z1160 95),Z2233,Z3665,(R u95 Z1160 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1196 32),Z2276,Z3692⟩,⟨Z352,(R u95 Z1384 95),Z2680,Z3882⟩,⟨Z619,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2946,Z3975⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z3437,Z4063⟩⟩,⟨⟨(R u65 Z117 65),Z1239,(R u63 (R u48 Z2390 48) 63),Z3758⟩,⟨(R u1 Z426 1),Z1436,(R (R Z2748 u119 119) u125 125),Z3910⟩,⟨Z659,(R u100 Z1778 100),Z2998,Z3997⟩,⟨Z964,(R u100 Z2044 100),Z3493,Z4109⟩⟩,⟨⟨(R u1 Z212 1),Z1283,Z2512,Z3806⟩,⟨Z518,Z1500,Z2781,Z3932⟩,⟨(R Z749 u31 31),Z1852,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4020 u23 23)⟩,⟨Z1032,Z2106,Z3575,Z4130⟩⟩,⟨⟨Z305,(R u82 Z1332 82),Z2623,Z3842⟩,⟨Z551,Z1536,Z2897,Z3955⟩,⟨(R u32 Z789 32),(R (R Z1901 u97 97) u102 102),Z3323,Z4042⟩,⟨(R u18 Z1088 18),(R Z2196 u59 59),Z3632,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1202 32),(R (R Z2300 u46 46) u61 61),Z3716⟩,⟨Z400,(R u32 Z1399 32),Z2691,Z3886⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z3979⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3447,Z4083⟩⟩,⟨⟨(R u65 Z128 65),Z1251,(R u63 Z2398 63),Z3763⟩,⟨(R u65 Z446 65),Z1447,Z2755,Z3915⟩,⟨(R Z694 u46 46),(R u100 Z1782 100),(R (R Z3017 u106 106) u114 114),Z4007⟩,⟨(R u18 Z972 18),Z2065,Z3500,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R (R Z2538 u97 97) u114 114),Z3817⟩,⟨Z525,(R u32 Z1504 32),(R (R Z2802 u102 102) u114 114),Z3939⟩,⟨(R u95 Z764 95),Z1866,(R (R Z3199 u61 61) u64 64),(R Z4026 u23 23)⟩,⟨Z1053,(R u34 Z2119 34),Z3591,Z4143⟩⟩,⟨⟨(R Z323 u23 23),Z1343,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z559,(R u127 (R u95 Z1594 95) 127),(R Z2908 u119 119),Z3959⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1917 34),Z3328,Z4047⟩,⟨(R u82 Z1107 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3639,Z4165⟩⟩⟩,⟨⟨⟨Z88,Z1214,Z2320,Z3722⟩,⟨Z405,Z1404,Z2706,Z3898⟩,⟨Z634,Z1763,Z2969,Z3983⟩,⟨Z926,(R u48 Z2019 48),Z3462,Z4095⟩⟩,⟨⟨(R u100 Z185 100),Z1260,(R u48 Z2453 48),Z3774⟩,⟨(R u65 Z452 65),Z1464,Z2762,Z3920⟩,⟨(R u110 Z716 110),Z1792,Z3091,Z4011⟩,⟨(R u18 Z985 18),Z2077,Z3524,Z4120⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z531,(R u32 Z1512 32),Z2871,(R Z3943 u23 23)⟩,⟨Z778,Z1874,(R u110 Z3222 110),(R Z4031 u23 23)⟩,⟨Z1070,Z2170,Z3613,Z4151⟩⟩,⟨⟨Z333,(R (R Z1363 u31 31) u59 59),Z2654,Z3866⟩,⟨Z590,(R u127 (R u95 Z1599 95) 127),Z2912,(R Z3963 u23 23)⟩,⟨Z814,Z1962,Z3339,Z4053⟩,⟨(R u82 Z1121 82),(R u48 Z2224 48),Z3651,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,(R (R u110 (R (R Z2377 u102 102) u106 106) 110) u112 112),Z3735⟩,⟨(R u1 Z420 1),(R u32 Z1413 32),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z648,(R Z1768 u36 36),Z2990,Z3993⟩,⟨Z950,(R u48 Z2026 48),Z3467,Z4103⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R u48 Z2460 48) u64 64),Z3794⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),Z2769,Z3924⟩,⟨Z726,(R u100 (R u98 Z1829 98) 100),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨(R u82 Z1007 82),Z2088,Z3560,Z4125⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z542,(R u32 Z1516 32),(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨(R u48 Z784 48),Z1893,Z3317,Z4036⟩,⟨(R u18 Z1081 18),Z2185,Z3617,Z4157⟩⟩,⟨⟨Z342,(R u95 Z1368 95),(R Z2671 u36 36),Z3875⟩,⟨(R Z615 u108 108),(R u32 Z1620 32),(R (R Z2933 u59 59) u61 61),Z3969⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),Z3385,Z4059⟩,⟨(R u95 Z1163 95),(R u48 Z2235 48),Z3680,(R u95 Z1163 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1197 32),Z2294,Z3697⟩,⟨Z353,Z1394,(R u100 Z2681 100),Z3883⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),Z3439,Z4064⟩⟩,⟨⟨(R u65 Z125 65),Z1242,(R u63 (R u48 Z2392 48) 63),Z3759⟩,⟨(R u65 Z440 65),Z1440,(R (R Z2750 u119 119) u125 125),Z3912⟩,⟨Z663,(R u100 Z1779 100),Z3004,Z3998⟩,⟨Z967,Z2047,Z3495,Z4110⟩⟩,⟨⟨(R u1 Z213 1),Z1288,Z2513,Z3810⟩,⟨Z519,(R u32 Z1501 32),Z2783,Z3934⟩,⟨(R Z750 u31 31),Z1854,Z3177,(R Z4022 u23 23)⟩,⟨Z1043,Z2109,Z3578,Z4131⟩⟩,⟨⟨Z309,(R u82 Z1334 82),Z2630,Z3847⟩,⟨Z554,Z1545,Z2898,Z3956⟩,⟨(R u32 Z791 32),(R (R Z1903 u97 97) u102 102),Z3324,Z4044⟩,⟨(R u18 Z1089 18),Z2211,Z3633,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1205 u23 23),(R Z2302 u61 61),Z3718⟩,⟨Z401,(R u32 Z1400 32),(R u100 Z2692 100),Z3895⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),Z2965,Z3980⟩,⟨(R u82 Z910 82),Z2011,Z3452,Z4087⟩⟩,⟨⟨(R u65 Z129 65),Z1254,(R u63 Z2399 63),Z3764⟩,⟨(R u65 Z447 65),Z1452,Z2756,Z3916⟩,⟨(R Z695 u46 46),Z1789,Z3071,Z4008⟩,⟨(R u18 Z981 18),Z2067,Z3505,Z4114⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R (R Z2539 u97 97) u114 114),Z3823⟩,⟨Z528,Z1506,(R (R Z2804 u102 102) u114 114),Z3940⟩,⟨(R u95 Z767 95),Z1867,(R (R (R Z3200 u46 46) u61 61) u64 64),(R Z4028 u23 23)⟩,⟨Z1059,(R u34 Z2125 34),Z3595,Z4145⟩⟩,⟨⟨Z329,Z1344,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z564,(R u127 (R u95 Z1595 95) 127),(R (R Z2909 u119 119) u128 128),Z3960⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1918 34),Z3333,Z4048⟩,⟨(R u82 Z1109 82),(R (R Z2220 u108 108) u123 123),Z3641,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1215,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z406,(R u32 Z1406 32),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z639,Z1764,Z2977,Z3984⟩,⟨Z937,(R u48 Z2020 48),Z3463,Z4097⟩⟩,⟨⟨(R u100 Z187 100),Z1265,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3787⟩,⟨Z455,(R Z1468 u31 31),Z2763,Z3921⟩,⟨(R u110 Z717 110),(R Z1798 u97 97),(R (R Z3092 u59 59) u64 64),Z4012⟩,⟨(R u82 Z997 82),Z2080,Z3546,Z4121⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z532,(R u32 Z1513 32),Z2872,Z3944⟩,⟨(R u32 Z780 32),Z1875,(R u110 Z3223 110),(R Z4032 u23 23)⟩,⟨Z1074,Z2172,Z3614,Z4153⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),Z2656,Z3868⟩,⟨Z593,(R (R u95 Z1600 95) u96 96),Z2920,Z3964⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,Z3341,Z4054⟩,⟨Z1126,(R u48 Z2229 48),Z3661,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1229 u96 96),(R (R u110 (R (R Z2381 u102 102) u106 106) 110) u112 112),Z3737⟩,⟨(R u1 Z421 1),Z1424,Z2732,Z3904⟩,⟨Z651,(R Z1769 u36 36),Z2991,Z3994⟩,⟨Z952,(R u48 Z2031 48),Z3488,Z4104⟩⟩,⟨⟨(R u1 Z206 1),Z1277,Z2488,Z3799⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1473 u31 31) u61 61),Z2776,Z3928⟩,⟨Z735,(R u100 (R u98 Z1837 98) 100),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4016⟩,⟨(R u82 Z1008 82),Z2089,Z3561,Z4127⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z545,Z1525,(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R u32 Z785 32),Z1894,Z3318,Z4038⟩,⟨(R u18 Z1082 18),(R Z2191 u59 59),Z3618,Z4158⟩⟩,⟨⟨Z344,Z1369,(R Z2673 u36 36),Z3879⟩,⟨(R Z616 u108 108),(R u32 Z1623 32),(R (R Z2934 u59 59) u61 61),Z3970⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),Z3390,Z4060⟩,⟨(R u95 Z1169 95),(R u48 Z2236 48),Z3684,(R u95 Z1169 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1199 32),(R (R Z2297 u46 46) u61 61),Z3703⟩,⟨Z377,(R u32 Z1395 32),Z2682,Z3884⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z3977⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z3445,Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1247,(R u63 Z2394 63),Z3760⟩,⟨(R u65 Z441 65),(R Z1441 u96 96),(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨Z664,(R u100 Z1780 100),(R (R Z3015 u106 106) u114 114),Z4005⟩,⟨Z970,(R u100 Z2056 100),Z3496,Z4111⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),Z2525,Z3813⟩,⟨Z522,(R u32 Z1502 32),Z2788,Z3936⟩,⟨Z751,Z1855,Z3195,(R Z4023 u23 23)⟩,⟨(R Z1044 u23 23),(R (R Z2112 u97 97) u106 106),Z3579,Z4132⟩⟩,⟨⟨Z315,Z1337,(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨Z556,Z1546,(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1906 34),Z3325,Z4045⟩,⟨(R u18 Z1094 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3635,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1211,(R u110 Z2307 110),Z3719⟩,⟨Z402,(R u32 Z1401 32),(R u100 Z2693 100),Z3896⟩,⟨Z632,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2966,(R Z3981 u23 23)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2013 48),Z3456,Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1256,(R u63 Z2401 63),Z3765⟩,⟨(R u65 Z449 65),Z1453,Z2757,Z3917⟩,⟨(R u110 Z713 110),Z1790,Z3085,Z4009⟩,⟨(R u18 Z982 18),Z2070,Z3517,Z4116⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z529,Z1507,(R (R Z2805 u102 102) u114 114),Z3941⟩,⟨(R Z772 u111 111),Z1868,(R (R (R Z3201 u46 46) u61 61) u64 64),(R Z4029 u23 23)⟩,⟨Z1064,(R u34 Z2131 34),Z3596,Z4147⟩⟩,⟨⟨Z330,Z1349,Z2647,Z3860⟩,⟨Z565,(R u127 (R u95 Z1597 95) 127),(R (R Z2910 u119 119) u128 128),Z3961⟩,⟨Z804,Z1958,Z3335,Z4049⟩,⟨(R u82 Z1114 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3642,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,(R u110 Z2365 110),Z3730⟩,⟨(R u1 Z411 1),(R u32 Z1407 32),(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨Z640,Z1765,Z2978,Z3985⟩,⟨(R Z938 u23 23),Z2021,Z3464,Z4099⟩⟩,⟨⟨Z194,Z1268,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3789⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),Z2767,(R Z3922 u23 23)⟩,⟨Z718,(R u100 (R u98 Z1826 98) 100),(R (R Z3093 u59 59) u64 64),Z4013⟩,⟨(R u82 Z998 82),Z2083,Z3553,Z4122⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2594,Z3831⟩,⟨Z536,(R u32 Z1514 32),Z2875,Z3945⟩,⟨(R u48 Z781 48),Z1877,(R (R Z3225 u125 125) u128 128),(R Z4033 u23 23)⟩,⟨Z1076,Z2174,Z3615,Z4154⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),Z2665,Z3873⟩,⟨(R Z613 u108 108),(R u32 Z1617 32),Z2921,Z3965⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3372,Z4055⟩,⟨(R u95 Z1157 95),(R u48 Z2230 48),Z3663,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,(R u63 (R u48 Z2385 48) 63),Z3739⟩,⟨(R u1 Z423 1),Z1429,Z2736,Z3907⟩,⟨Z653,(R Z1770 u36 36),Z2992,Z3995⟩,⟨Z961,(R Z2034 u36 36),Z3489,Z4106⟩⟩,⟨⟨(R u1 Z207 1),Z1280,Z2499,Z3800⟩,⟨Z512,(R u95 Z1487 95),Z2778,Z3929⟩,⟨(R Z747 u31 31),(R u100 (R u98 Z1841 98) 100),(R (R Z3119 u123 123) u128 128),(R Z4017 u23 23)⟩,⟨(R u82 Z1009 82),Z2102,Z3572,Z4128⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z547,Z1533,(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨(R u48 Z786 48),Z1898,Z3319,Z4039⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3619,Z4159⟩⟩,⟨⟨Z345,Z1370,Z2678,Z3880⟩,⟨(R Z617 u108 108),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2935 u59 59) u61 61),Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3395,Z4061⟩,⟨(R Z1178 u119 119),(R u48 Z2242 48),Z3686,(R Z1178 u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
