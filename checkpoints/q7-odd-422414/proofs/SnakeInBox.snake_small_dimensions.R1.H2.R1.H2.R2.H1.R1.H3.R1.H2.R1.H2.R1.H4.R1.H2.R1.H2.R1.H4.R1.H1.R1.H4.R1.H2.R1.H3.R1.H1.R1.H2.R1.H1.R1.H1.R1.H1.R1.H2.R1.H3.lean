import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 15906218125) (lf 133055135768722) (lf 3359031)) (node (lf 96217938911367) (lf 66524279136281) (lf 15101198496) (lf 3391851)) (node (lf 32437673615371) (lf 1499311) (lf 130307833036972) (lf 15033630744)) (node (lf 1368227) (lf 120410282221707) (lf 68727329366109) (lf 16912859260))) (node (node (lf 9597689991) (lf 1466419) (lf 5973368855) (lf 3506497)) (node (lf 5570256915) (lf 136902151184537) (lf 1612345848116297766) (lf 3178869)) (node (lf 85837127663781805736280084) (lf 614467) (lf 1666395641519816786) (lf 10469810204)) (node (lf 127005338443943) (lf 15906480331) (lf 8658067521) (lf 15033909306))) (node (node (lf 1138699) (lf 6863008549520194945170) (lf 66526426767385) (lf 3457359)) (node (lf 30238650343447) (lf 12550824107) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 68727329415221) (lf 10604027934)) (node (lf 11879653513) (lf 114363102445710) (lf 3514795) (lf 138551351017536))) (node (node (lf 95118293082253) (lf 31339772796967) (lf 68725718605901) (lf 3490139)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 129758144315562) (lf 119856431841296)) (node (lf 123708011454623) (lf 15638077641) (lf 1135041812513849524) (lf 15704342563)) (node (lf 8633913991695816810658) (lf 941365585509941392) (lf 3195173) (lf 136354072559706)))) (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 6241820755) (lf 3522871)) (node (lf 1187857) (lf 66524816023593) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 85232590831888008332066826) (lf 1581121) (lf 7315529777) (lf 133051108442136)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 14020102025498824769596) (lf 113261912113206))) (node (node (lf 13355835527) (lf 32439284424723) (lf 6376022039) (lf 3195205)) (node (lf 14161207443) (lf 1531963) (lf 128108608413863) (lf 3342709)) (node (lf 846764701413228684) (lf 11953940565911115726914) (lf 134706483716307) (lf 136349911810076)) (node (lf 127005338427527) (lf 1062963875027697804) (lf 3162371) (lf 133053390143546))) (node (node (lf 2885902347) (lf 7852204085) (lf 12765570287955625001034) (lf 3342675)) (node (lf 2080563219) (lf 1548349) (lf 128108541313192) (lf 3441023)) (node (lf 35736342749213) (lf 127007486173319) (lf 112434676543674628493180980) (lf 136350046027806)) (node (lf 1400875) (lf 5436465225) (lf 3375385) (lf 119860592590926))) (node (node (lf 17043571204103) (lf 1396146674501828630) (lf 12839492372788570325020) (lf 3318163)) (node (lf 720660063086346376) (lf 139100905971869) (lf 8389501035) (lf 133050571571216)) (node (lf 123705863938193) (lf 50033081294923) (lf 66528305946681) (lf 12215238710)) (node (lf 4094009387) (lf 7718215763) (lf 3326245) (lf 15705309290)))) (node (node (node (lf 89070240874630) (lf 4362477613) (lf 7852499029) (lf 3440955)) (node (lf 7674638247921714299016) (lf 94300641436780481642561560) (lf 133056343859362) (lf 3482023)) (node (lf 120407060603019) (lf 11806492703664571351088) (lf 1657395038864932912) (lf 10469269532)) (node (lf 1482925) (lf 1679437) (lf 16980541628) (lf 126456051843126))) (node (node (lf 13745036271623) (lf 92487031301390908245950482) (lf 1540282755513368598) (lf 3342661)) (node (lf 15944596496403) (lf 11584825526706189451290) (lf 127558852591782) (lf 3449251)) (node (lf 18144022454295) (lf 14228750536) (lf 134156727894194) (lf 11678236702)) (node (lf 3288670247) (lf 43435743043599) (lf 3260675) (lf 113262583201856))) (node (node (lf 13624254603) (lf 12685058227) (lf 120410684874907) (lf 3473751)) (node (lf 3691241495) (lf 68723839311931) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 18143888220177) (lf 5436416071) (lf 136905641320629) (lf 12214255651)) (node (lf 10994736873683535806474) (lf 123709085573325) (lf 3375389) (lf 133054732320846))) (node (node (lf 9961593089371192508422) (lf 12416639143) (lf 778319) (lf 3260771)) (node (lf 828750302635262088) (lf 9298023808194401632412) (lf 68726792478765) (lf 86871619387416)) (node (lf 123708011454617) (lf 58829174300683) (lf 13872528070710125068344) (lf 13825851470)) (node (lf 7315365933) (lf 7718199315) (lf 3309863) (lf 15435874405)))) (node (node (node (lf 2617368583) (lf 4362477585) (lf 16443416725) (lf 3375425)) (node (lf 1812127763) (lf 136901614297241) (lf 893029) (lf 3391859)) (node (lf 120409073868947) (lf 12953559201) (lf 64329148555347) (lf 105563585773596)) (node (lf 56628540137479) (lf 7315529805) (lf 1056863) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 8120901705) (lf 3342667)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 7047274569) (lf 3375485)) (node (lf 10551960966121102983190) (lf 6912811079) (lf 68727597867123) (lf 10603749406)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 3350935) (lf 126456722931776))) (node (node (lf 11476885643) (lf 16443187381) (lf 14698496154) (lf 3342681)) (node (lf 819742003801809030) (lf 68723839311925) (lf 130307900137643) (lf 100065222246416)) (node (lf 123705863954589) (lf 7047159881) (lf 139104933028053) (lf 14630469667)) (node (lf 129205167055019) (lf 123709085573265) (lf 3473695) (lf 14630559834))) (node (node (lf 113810124972175) (lf 35737953558569) (lf 15101198496) (lf 3408231)) (node (lf 50029725442067) (lf 1581215) (lf 139104127639757) (lf 102264782405656)) (node (lf 319523) (lf 99740291233316286277107722) (lf 16712106168) (lf 15436464230)) (node (lf 11611234445) (lf 120410819158163) (lf 3326251) (lf 16912449637))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 133055538421906) (lf 3408183)) (node (lf 113810124955783) (lf 35737953542169) (lf 1859683) (lf 3457387)) (node (lf 50029859659787) (lf 1499295) (lf 138554371571884) (lf 10201374744)) (node (lf 1400995) (lf 129207314800843) (lf 68727329235005) (lf 102266795671606))) (node (node (lf 13355786375) (lf 32439284441139) (lf 6376071239) (lf 3522881)) (node (lf 10403094675) (lf 136901614182553) (lf 1612345848116068390) (lf 3228021)) (node (lf 85837127663781805736280076) (lf 680003) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 127005875314855) (lf 13758980237) (lf 1056889) (lf 12483076154))) (node (node (lf 1812062219) (lf 1482805) (lf 12691900403601361141784) (lf 3490127)) (node (lf 2080579607) (lf 12550824091) (lf 136904835915977) (lf 3359103)) (node (lf 1318945) (lf 127007486189767) (lf 68727597867093) (lf 126454441230366)) (node (lf 15637815465) (lf 113813011087502) (lf 3547567) (lf 1835075))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 68725718605853) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 1062978719843958954) (lf 15033565200)) (node (lf 88521223381137) (lf 15638012041) (lf 1135043461982617780) (lf 16241279011)) (node (lf 8633913990596238000266) (lf 1008921229187940496) (lf 3227941) (lf 138553095848026)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 792729753094504590) (lf 7852433491) (lf 3211577)) (node (lf 114910844690577) (lf 66524816023577) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 85232590957988797898440714) (lf 35738222010417) (lf 7047094321) (lf 136349643374616)) (node (lf 1417379) (lf 981897982156300426) (lf 14020102025498287898684) (lf 119858981978166))) (node (node (lf 11208417415) (lf 63225878470707) (lf 5570617367) (lf 3227973)) (node (lf 12013756563) (lf 33539064487979) (lf 127008828350631) (lf 3252619)) (node (lf 846763051944411276) (lf 1679561) (lf 134706483585203) (lf 138548935098396)) (node (lf 127005875298439) (lf 1695823) (lf 3187075) (lf 136351925076026))) (node (node (lf 5033385995) (lf 4094074901) (lf 12765570287955625000986) (lf 3359063)) (node (lf 3691175955) (lf 35738222026805) (lf 136355079848104) (lf 3473791)) (node (lf 18144022437905) (lf 113263121064070) (lf 112434676557187076642734132) (lf 138549069316126)) (node (lf 58827831877675) (lf 44535523123217) (lf 3522841) (lf 15034073166))) (node (node (lf 43432789811215) (lf 1396146674501730326) (lf 778331) (lf 3514795)) (node (lf 828750302635278484) (lf 139100905906333) (lf 7315742797) (lf 136349106503696)) (node (lf 123708011454621) (lf 58829979623499) (lf 66527500640313) (lf 12483674170)) (node (lf 7315234859) (lf 63228026200147) (lf 3162407) (lf 16242180210)))) (node (node (node (lf 1105927) (lf 3288702993) (lf 7852433429) (lf 3506491)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 133056612294818) (lf 3506545)) (node (lf 120409073885339) (lf 11806492703664571351072) (lf 1657395038596497456) (lf 11678220316)) (node (lf 98967590600866) (lf 5436448843) (lf 16980476092) (lf 128655075131446))) (node (node (lf 40133852274697) (lf 92487031319405306755432466) (lf 1540282755110715414) (lf 3211591)) (node (lf 46731190542357) (lf 1414163272303001642) (lf 127008761233574) (lf 3473785)) (node (lf 18144022454287) (lf 1630279) (lf 134156727763122) (lf 100066161770526)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 3285391) (lf 119859653066816))) (node (node (lf 10403045515) (lf 12148170901) (lf 14698561738) (lf 3490135)) (node (lf 3691175943) (lf 68723570860085) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 35736342732825) (lf 5973286983) (lf 139104664576213) (lf 12482723875)) (node (lf 129204361732267) (lf 114912858316945) (lf 3359007) (lf 136353267253326))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 778271) (lf 3309923)) (node (lf 1269787) (lf 1581243) (lf 8389501005) (lf 10200834072)) (node (lf 123708011454609) (lf 58829979607051) (lf 13872528070709319761976) (lf 14631157850)) (node (lf 7315234829) (lf 63228026183699) (lf 3162411) (lf 15704342629)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 134154714497172) (lf 3408193)) (node (lf 3422740499) (lf 106115288703129) (lf 958565) (lf 3424627)) (node (lf 120409073868939) (lf 12953526433) (lf 64329148555315) (lf 113260167282716)) (node (lf 10846928731713944436742) (lf 7315628109) (lf 25636634718) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 5973286937) (lf 3359055)) (node (lf 1237015) (lf 12685107379) (lf 7047274537) (lf 3391869)) (node (lf 10551960966121102983182) (lf 6912860231) (lf 66528306159701) (lf 113260301500446)) (node (lf 7046897705) (lf 114912858300615) (lf 3416479) (lf 128655746220096))) (node (node (lf 13624369291) (lf 16443220149) (lf 120410617757850) (lf 3359067)) (node (lf 819742003734659206) (lf 35738221912093) (lf 129758144512202) (lf 102264245534736)) (node (lf 123705863954585) (lf 14027399367) (lf 139104933028021) (lf 1835043)) (node (lf 129204361715851) (lf 123709085556881) (lf 3490079) (lf 126458467762266))) (node (node (lf 113811198713999) (lf 35737953558553) (lf 1843360) (lf 3424615)) (node (lf 50031738724379) (lf 1532087) (lf 139104127639725) (lf 105563317338136)) (node (lf 352291) (lf 120410416455883) (lf 16712007864) (lf 15704899690)) (node (lf 15906218155) (lf 133604958691475) (lf 3162419) (lf 128658296356966))))) (node (node (node (node (node (lf 1138823) (lf 138554169589866) (lf 1138823) (lf 1138823)) (lf 11879702699) (lf 1744981) (lf 3424567)) (node (lf 113811198697607) (lf 66524816023605) (lf 63229100089443) (lf 3539307)) (node (lf 50031738740763) (lf 1433759) (lf 7315726417) (lf 126454038577176)) (node (lf 1466531) (lf 120410416439435) (lf 14020102025498824900700) (lf 105565330604086))) (node (node (lf 10134610055) (lf 63225610018867) (lf 6376071191) (lf 3547567)) (node (lf 12013707411) (lf 7084382990303170461848) (lf 1612345298024710182) (lf 3277173)) (node (lf 103914654638235) (lf 811075) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 127004935774343) (lf 15906513101) (lf 8658034753) (lf 126456320278586))) (node (node (lf 2885804043) (lf 3825639475) (lf 1794139) (lf 3539279)) (node (lf 3691192343) (lf 12550758555) (lf 136904835915945) (lf 3383707)) (node (lf 18144022470681) (lf 113812943986823) (lf 68727597867061) (lf 128653464518686)) (node (lf 15637881001) (lf 1712209) (lf 3383707) (lf 16241279043))) (node (node (lf 1171471) (lf 30239992635415) (lf 68725718556701) (lf 3277149)) (node (lf 101715631349911) (lf 139100906021021) (lf 129207784521898) (lf 126453501706256)) (node (lf 106113677893785) (lf 1044949476249747592) (lf 2039929) (lf 16643981347)) (node (lf 1417261) (lf 1728595) (lf 3260709) (lf 1835109)))) (node (node (node (lf 1335435) (lf 1450033) (lf 6241853525) (lf 3359035)) (node (lf 6493974569610265067656) (lf 66524279021593) (lf 133606435250403) (lf 3441009)) (node (lf 120407194837147) (lf 35738222010401) (lf 1657395038865129552) (lf 138548666662936)) (node (lf 1417385) (lf 1053955576194228362) (lf 16980541676) (lf 15033876534))) (node (node (lf 13355901063) (lf 63225610002451) (lf 1540282755513466950) (lf 3260741)) (node (lf 14161240211) (lf 33539064487963) (lf 127558852821190) (lf 3375481)) (node (lf 846764701413179532) (lf 1745097) (lf 133605898215603) (lf 10603487262)) (node (lf 6715398561535624495238) (lf 44535523139655) (lf 3195139) (lf 138550948364346))) (node (node (lf 5033517067) (lf 7852236853) (lf 12765570287955624935450) (lf 3408215)) (node (lf 30238650327047) (lf 35738222026797) (lf 1925227) (lf 3506559)) (node (lf 35736342749209) (lf 126457260597382) (lf 139104933028083) (lf 1425443)) (node (lf 58827831861259) (lf 5436465169) (lf 3244315) (lf 126457662455886))) (node (node (lf 43432789794827) (lf 1396146124410372118) (lf 6376087631) (lf 3162467)) (node (lf 828746454143238280) (lf 7084401006900703232156) (lf 7315742765) (lf 138548129792016)) (node (lf 106113677861009) (lf 58829979639883) (lf 13872528070710125199448) (lf 12886327360)) (node (lf 4094042157) (lf 7718264915) (lf 3211559) (lf 16644833400)))) (node (node (node (lf 1006706695) (lf 35737416572945) (lf 16443416787) (lf 3522875)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 827491) (lf 3539313)) (node (lf 120407194820747) (lf 11806492703664571285536) (lf 13577380158383141290032) (lf 100066027552796)) (node (lf 1368103) (lf 6241755211) (lf 139104597409980) (lf 133053121708086))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 8120901717) (lf 3162443)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 1908841) (lf 3187075)) (node (lf 18144022421519) (lf 5302198343) (lf 133605831098546) (lf 102265185058846)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 3293443) (lf 15033958464))) (node (node (lf 11476787339) (lf 16443154611) (lf 120410617757850) (lf 3539287)) (node (lf 100615582834823) (lf 68723570860061) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 35736342732817) (lf 7047028807) (lf 139104664576181) (lf 12885426211)) (node (lf 129205167038635) (lf 123709085573321) (lf 3408159) (lf 138552290541646))) (node (node (lf 96216999387271) (lf 1515577) (lf 6375989279) (lf 3342691)) (node (lf 32437673631771) (lf 1581239) (lf 8389500973) (lf 11678187544)) (node (lf 7084274890716363292816) (lf 99739700883462732043010058) (lf 136905641238713) (lf 1835182)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 3244331) (lf 16241279077)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 6376071251) (lf 3440961)) (node (lf 5570224147) (lf 136901614280857) (lf 1892455) (lf 3506547)) (node (lf 6862900449933387776138) (lf 106115557171361) (lf 64329148424243) (lf 119857237147676)) (node (lf 10847144904496058220550) (lf 7315496973) (lf 8658067577) (lf 113262180548666))) (node (node (lf 900812294115631238) (lf 133602945163411) (lf 8120901657) (lf 3408207)) (node (lf 17044108140563) (lf 12685107355) (lf 8121032777) (lf 3416479)) (node (lf 10551960966121102950414) (lf 5302181895) (lf 66528306159669) (lf 119857371365406)) (node (lf 12416524455) (lf 114363102478534) (lf 3449251) (lf 133053792796736))) (node (node (lf 13624500363) (lf 16443154581) (lf 120410617757850) (lf 3391835)) (node (lf 1253401) (lf 68723839311917) (lf 129758144512170) (lf 105562780467216)) (node (lf 106113677910161) (lf 15638012103) (lf 136905641074869) (lf 1835171)) (node (lf 129205167022219) (lf 123709085524113) (lf 3522847) (lf 128657491050586))) (node (node (lf 113810124955787) (lf 66524816023607) (lf 15101198496) (lf 3457383)) (node (lf 32437673615379) (lf 1532079) (lf 130307900154029) (lf 113259898847256)) (node (lf 417827) (lf 129206509478091) (lf 136905574121656) (lf 16241770610)) (node (lf 15906250925) (lf 133605361344659) (lf 3277107) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 5973385299) (lf 3506487)) (node (lf 113811198828687) (lf 66524279119897) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 50031738707987) (lf 864793395251757214) (lf 7315726385) (lf 128653061865496)) (node (lf 1859747) (lf 129206509461643) (lf 14020102025498824900668) (lf 12214362166))) (node (node (lf 11208351879) (lf 63225878454323) (lf 6376022087) (lf 3178821)) (node (lf 14161191059) (lf 9150449853405433594024) (lf 128108608643271) (lf 3309941)) (node (lf 846764701413228692) (lf 630857) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 127005875364007) (lf 15906480269) (lf 1056833) (lf 128655343566906))) (node (node (lf 5033287691) (lf 4094074931) (lf 51133398278219) (lf 3244369)) (node (lf 30238650327059) (lf 102816351084699) (lf 136904835670185) (lf 3408255)) (node (lf 18144022470673) (lf 127007083520135) (lf 112434528969722038816768052) (lf 133051511095326)) (node (lf 15637749897) (lf 5436465229) (lf 3244303) (lf 16643981379))) (node (node (lf 17043571204107) (lf 1396146674501828646) (lf 12839352759550854397980) (lf 3342685)) (node (lf 101715631349909) (lf 139101174472877) (lf 1941613) (lf 128652524994576)) (node (lf 123705863938201) (lf 1663051) (lf 66528306077785) (lf 16912449571)) (node (lf 3288703019) (lf 6107603027) (lf 3309861) (lf 15436873830)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 7852466261) (lf 3391803)) (node (lf 7674566190327676371080) (lf 94298575369917379513745432) (lf 128658297348258) (lf 3457393)) (node (lf 120407060603027) (lf 35737953509409) (lf 1657395038865129520) (lf 86871887822876)) (node (lf 1482921) (lf 1053962173263995018) (lf 139104597409980) (lf 12214640694))) (node (node (lf 13356032135) (lf 63225878437907) (lf 1540282755513466902) (lf 3293509)) (node (lf 14161436819) (lf 32439015923739) (lf 127558852821158) (lf 3424633)) (node (lf 1302559) (lf 1745101) (lf 134156727894226) (lf 10940039198)) (node (lf 8486322021408760414342) (lf 44535523106831) (lf 3227907) (lf 12885450816))) (node (node (lf 10403029131) (lf 12416622771) (lf 12765570287405265141786) (lf 3424599)) (node (lf 2080563207) (lf 35738222026781) (lf 1630362445917470794) (lf 3539327)) (node (lf 35736342749201) (lf 1646665) (lf 136905641320661) (lf 1425571)) (node (lf 10994520700901422022666) (lf 12396576851988690042896) (lf 3277083) (lf 128656685744206))) (node (node (lf 43432789794823) (lf 12416639155) (lf 6376087583) (lf 3228003)) (node (lf 828750302635278472) (lf 9298023808194401697948) (lf 68726792478797) (lf 85772107743256)) (node (lf 123705863905425) (lf 50033081278475) (lf 13872528070710125199416) (lf 1425475)) (node (lf 7315267629) (lf 6107586579) (lf 3227943) (lf 16913268860)))) (node (node (node (lf 1543626759) (lf 4362477609) (lf 14295916693) (lf 3350935)) (node (lf 1812111379) (lf 136901614297257) (lf 860261) (lf 3359091)) (node (lf 120409073901723) (lf 11806492703664302850080) (lf 1990771) (lf 102265050841116)) (node (lf 56628540153895) (lf 6241787981) (lf 139104597409980) (lf 136351656640566))) (node (node (lf 110511187370119) (lf 133603213615283) (lf 5973385241) (lf 3244363)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 8121032807) (lf 3219847)) (node (lf 17044242358287) (lf 56630151028807) (lf 2007157) (lf 105563719991326)) (node (lf 3288670217) (lf 12322848423588720590862) (lf 3326211) (lf 12885729344))) (node (node (lf 13624270987) (lf 12685090997) (lf 14698561690) (lf 3211609)) (node (lf 819742003801809042) (lf 35738221977629) (lf 130307900334283) (lf 11678122000)) (node (lf 35736342700049) (lf 7047094345) (lf 134706483601589) (lf 12886237248)) (node (lf 129204227498123) (lf 114912858284177) (lf 3440927) (lf 15034171482))) (node (node (lf 113809185431687) (lf 35737953558581) (lf 1843408) (lf 3359079)) (node (lf 50029859676187) (lf 1581231) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 8265006124671624773776) (lf 99740291179273090748661770) (lf 16712106216) (lf 1425509)) (node (lf 12684992683) (lf 133605361361107) (lf 3309867) (lf 16643981413)))) (node (node (node (lf 4765048839) (lf 864788446778294416) (lf 5973368903) (lf 3473729)) (node (lf 3422773267) (lf 106115288604825) (lf 1612345848116297798) (lf 3539315)) (node (lf 1286173) (lf 581699) (lf 63228563054643) (lf 15033663516)) (node (lf 96218610196615) (lf 14027432139) (lf 1056893) (lf 119859250413626))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 66526426865689) (lf 3440975)) (node (lf 1677910035) (lf 103916399648939) (lf 8121032745) (lf 3473789)) (node (lf 10551960965571011592206) (lf 56630151012359) (lf 68727329415253) (lf 15033679902)) (node (lf 15637749927) (lf 114363102478478) (lf 3482023) (lf 136352327729216))) (node (node (lf 86321394720907) (lf 1499191) (lf 68725718605909) (lf 3440987)) (node (lf 48932092846103) (lf 68723839311901) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 123705863954577) (lf 13490512009) (lf 1117027414004367540) (lf 15435874339)) (node (lf 6862972516324592599178) (lf 1008921229322191048) (lf 3178789) (lf 133055537627226))) (node (node (lf 113811198697611) (lf 66524279136297) (lf 15101198496) (lf 3342697)) (node (lf 50029859659795) (lf 1532063) (lf 138554371817676) (lf 119856968712216)) (node (lf 811043) (lf 129207314784459) (lf 2072701) (lf 16644423800)) (node (lf 15906349229) (lf 119860996235410) (lf 3309875) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c406c2190ed9 0x5e40bf84a0901f 0xf0c1ad83be9023 0x205640785129027) (w 0x174a40bc6c50ced 0x206630c85d38d8a 0x206e3f384b70fd9 0x4e240ec6c50c31)) (q (w 0xf4c1df481f820a 0x188a411c07b1043 0x170431046238b86 0x1aba310c5db062e) (w 0x209e30e88258d62 0x1abe35786b10d19 0x1e82414c219062d 0x1234256482b820a))) (q (q (w 0x20be25b856c905b 0x20c63ed81050f49 0x20ce2e286c30b35 0x1b0a41ac6c50d59) (w 0x205c35648378d8a 0x12dc417849f102f 0x1836362860c9073 0x62431786690bcd)) (q (w 0x16fc33e483b8652 0x4241fc4a5107b 0x20dc3564841847a 0x20bc421c59b106f) (w 0x20d641a8600908b 0x132a423c38308a5 0x1b143454849837e 0xcc2425c5130d86)))) (q (q (q (w 0x1772426c3d307ae 0x1aac343484f8b86 0x62427b85e30d0f 0x13dc343862a90a3) (w 0x1b342cd44f78652 0x166c2e186ce8d0f 0xb3c38e45dd8bba 0x76439a48538626)) (q (w 0x41409d41d98e62 0x205625b881490ab 0x144a42bc14f0dc5 0x8fc00848598ad6) (w 0xf641e0485b830a 0x17ee35a85fa90bb 0x8c60c482310bbe 0xc4242fc27d04cd))) (q (q (w 0x9642b1486185a2 0x2196127824090c7 0x219e0fb81fb0b1d 0x1ed2434c60d0c31) (w 0x18aa0b2c16502ce 0xca4331886b8d56 0xbdc398486d88ce 0x59c39f42f985f2)) (q (w 0x21c6348864090df 0x19ac32148738d96 0x16f62de86048c87 0x181635d86bd0c35) (w 0x11ac39e461b862a 0x21de362865a90eb 0x183a309c5c10c25 0x21e62ea860f8d7a))))) (q (q (q (q (w 0x1ae2309c6130cc1 0x1d5c008487b90ee 0x1d763ae80108eaf 0x116243ec6c90b35) (w 0xf44198487f86f6 0x1d2a441c7b11103 0x11cc39d488588e6 0x22262398736910f)) (q (w 0x1802443c471110d 0x209c2b846018d8a 0x223630086189117 0x1adc314488f84d6) (w 0x181a314c3290cae 0x195e2ed826b0b82 0x175c448c6b10c9d 0x192a44ac4311127))) (q (q (w 0x226635688978d8a 0x18fa44dc5bd0bad 0x1af435d489d9122 0x17062e085da913f) (w 0x1fb22edc81d0c95 0x192e3c687b504fa 0x62430586b70bc1 0x8cc2d985fc9143)) (q (w 0x189c19445b38bca 0x6242dc85e88bcb 0x17a62a685788b73 0x422fec4730e7d) (w 0x153429848a38156 0x229e24684dc914b 0x197231dc6c50c75 0x193632688a98d7a)))) (q (q (q (w 0x1efa455c54d0aed 0x1762456c5a30b4e 0x22c61db88af90e2 0x15e2459c5a30fd9) (w 0x22c409e48b584ea 0x1cc245bc7310ee2 0x11d439848b988e6 0x11cc43a48bb8ee2)) (q (w 0x22f61c2845290eb 0x22fe16882cf0e55 0x166c18a881d0d85 0x1c8a460c2df103b) (w 0x1ea2461c7a5059e 0x1e02462c727059e 0x128a463c71305be 0x11cc3a448c9896e))) (q (q (w 0x1886310813c9197 0x1d12466c74f0021 0x23463a388cf890a 0x137a469c4850fd1) (w 0x137e1be81d309fa 0x1e943a180f50e45 0x1b3633586cc91ab 0x1a3a46bc5dd0279)) (q (w 0x212c2cd48d98b7e 0x7dc0ff84e09097 0x23761a483c091b7 0x184434dc6b10d35) (w 0xf0c1cf838e8c23 0x1b1434b48df8782 0x6340c882a691c3 0x18163028312854f)))))) (q (q (q (q (q (w 0x177c471c6b50b51 0x1d22472c1890006 0x1af434c48e78a72 0x15c4212826891d3) (w 0x17142dd86ad0c06 0x10962cc86970d32 0x107413488350ae1 0x166421285250852)) (q (w 0x1a6435e8678884b 0x16ee473874a8853 0x16a62d585a90005 0xf022d5c35b0699) (w 0x14e42924679805a 0xf0c2d583be8d2f 0x9ec13e870a8b57 0x1da413e876c8d33))) (q (q (w 0x170e2e18614906b 0x1392248c1870921 0xf0a473c05900b6 0x15c27248eb8706) (w 0x14e421248ed80aa 0x1a3c2df861e91df 0x23c616485908b7f 0x9f439b48f38a6e)) (q (w 0x23de446826891eb 0x1a0a47cc5370b21 0x96c2c646838d22 0x8ac15a48fb8b26) (w 0x23fe273858c91fb 0x1002340c6bd0d01 0x121426a4901882a 0xb2427385929207)))) (q (q (q (w 0x241e2e182b2920b 0x18d2484c4e7099d 0x21c46646358d6a 0xe0c22e40838106) (w 0x20a62cc8828810f 0x162a485c5590b21 0xa043df490d89d2 0x2446182876c921f)) (q (w 0x19ea489c4e90a21 0xf5444149158d62 0x14c1df48838f62 0x246616a8718922f) (w 0x11da48dc9110e6d 0x64410f491d86c2 0x206040876c843f 0x15dc2bd82590ac1))) (q (q (w 0x222648888888ac3 0x247e3dc84850f75 0x9d4490c4b50af5 0x15e40e284c89247) (w 0x6b425749258aee 0x22061ea8880924f 0x24a62e286b90b15 0x17162e2868b0a21)) (q (w 0xca400188e30c4d 0x2c401980310c4f 0x54407080e30166 0x88c11488e48063) (w 0x2c623887708067 0xad2059c2c90b25 0x11ac3b941518b86 0x1da413d86f491c7))))) (q (q (q (q (w 0x24b61fb84569257 0x1dc444083830779 0xccc24687790676 0x15dc0e28578925f) (w 0x9a444683169263 0x16ce2d981889267 0x104c1ce81f31075 0x16242c582850512)) (q (w 0x1ae418981210246 0x1402090c6190ba2 0x14bc1d081ff09ae 0x4e2091c5910b1a) (w 0x12420f9c4730186 0x1af42ea439d8956 0x5cc1ed847c8827 0x166c41b85708957))) (q (q (w 0x1b1a41bc5390ba3 0xdbc31349359152 0x3dc090493786d2 0x4862d2814905be) (w 0x12c61b0835b0961 0x163249cc48d0a5d 0x16c1c6493b83fe 0x4f249ec45708a6)) (q (w 0x64a49fc2691136 0x24c42c6825703fe 0xb7c18949418af2 0x222c18949438b42) (w 0x5a41f0488b8b4a 0xcbc196847708f6 0x13541578526928b 0x196e494865a855f)))) (q (q (q (w 0x13a426749478892 0x8c1af803e9293 0x104e209865c9297 0xf3c194886b0c8d) (w 0xfbc1f38626879f 0x127c25d819a8c8f 0x1b2c2cd486b894a 0x19f44a7c691129b)) (q (w 0x19a42f8886b0cfb 0x11d406780030b6a 0x10cc064836f0676 0xedc00c84b90c8e) (w 0x19ec32084a5093e 0x1b2c35886910c9e 0xdbc19d84750d92 0x3dc226486b86d2))) (q (q (w 0x3d409c495186da 0x245e02d891692a7 0x136a4aac80f062d 0x25661be895789f2) (w 0x1c4a4adc54f0995 0x226c134495d8172 0x10bc449813c9137 0x225644a813892bf)) (q (w 0x118c164812b0e25 0x194a4b0c5850b0e 0x10c4366c59b0d9a 0x25962ee881e92c7) (w 0x1c4a4b3c6c70b35 0x1af436342e585ca 0xca235dc59b0d76 0x1ae42c346318c62))))))) (q (q (q (q (q (q (w 0x12ba4b5c6c512d3 0x256c256896d805e 0x14bc2a98503031a 0x4e24b7c32f091a) (w 0x19f424f49718bba 0x11da4b9c4b70cfb 0x205c2b94975878a 0x205e3bc84b7093e)) (q (w 0x1de24bbc17108f5 0x153c492497392e6 0x1db4168876a92f3 0x25ee39882f905fe) (w 0x1a3a4bec2f30ed5 0x25fe286894f929e 0xf144bc877f096e 0x139c471834d077a))) (q (q (w 0x19ac32949818ef2 0x258e06889628ca7 0x1dac36182d11251 0xbe417f859b0eda) (w 0x77442d49298e62 0x260e231871283bb 0x1cc423d892902b2 0x139c2a9878112c6)) (q (w 0x24a63b8833b08da 0x258c17c8835102d 0x1da4494852f0906 0x1de43b8833b08da) (w 0x1b0c168896a902f 0x1dac4b5c59b0eda 0x154c3c082fb05ea 0x1dc423684e70a6e)))) (q (q (q (w 0xb440a849858ee6 0x1cc43b686cf020a 0x261e18182f50b36 0x2614297848312e5) (w 0x1dfc19d846d102e 0x26043b889790eea 0x19f24c2c7790ee6 0x12dc0fd84e50906)) (q (w 0x19f62a9832f0a06 0x1b0c23186c50241 0x166c398876d0e26 0x11ec0ad817102ce) (w 0x1d343b785530f02 0x4863b8846d0eee 0x1b5c4c4c16f08fd 0x1a2c28683c5079a))) (q (q (w 0x12dc24f86770d8a 0x25764ae841a8cef 0x120c33b498b88c6 0x10f437a81210a5e) (w 0xcec27389850872 0x1dc44bc87750efe 0x19de3bc87731302 0x1cc403580d1116d)) (q (w 0x5bc0ad83c50dae 0x1dc423d84770286 0x26062e186ce916f 0x19da4c2c59b0572) (w 0x21143bc467788a6 0x263e17f8730931b 0x118c36286b90b09 0x4ac2cd87130d86))))) (q (q (q (q (w 0x140c05581ff0402 0x139c3a783870022 0x1aec4b049918f02 0x26441c5805100b6) (w 0xcbc273877311c6 0x1e0420c85370a6a 0x16e26b852f0aa6 0x16c1c488a308ad)) (q (w 0x19dc26b874f0a6a 0x20bc357850c80b7 0x182233bc779096e 0x9a436786098c4a) (w 0x31414086af8b36 0xccc1e283bc8d77 0x1de4273867d0cee 0x19de2a7877f0a6e))) (q (q (w 0x19dc3b8833b0cf9 0x228e3bc854f0efe 0x8ec4b0c9870ed5 0x264e29982211323) (w 0x228e3b988e31146 0x26561df80290779 0x19de3bc86771251 0x166c40785c50d85)) (q (w 0x140c0c8824105e6 0x1d3c4ca83c507b2 0x1dfa2e2c00709ce 0x171440b8929924a) (w 0x1da43ba86770a66 0x238c2bf832f1146 0x212a33bc05b0ee6 0x12dc23d8171101e)))) (q (q (q (w 0x1bd44ca83c507b2 0x4842a7877f087a 0x1dfc21e84390dea 0x22dc37a48178a9e) (w 0xcec492877f087a 0x205c29985c50ee2 0x16c2bf832f0ed2 0x15ba2e2c7750ef2)) (q (w 0x1a4407686b304ea 0x14341e1868f0042 0xf1433e84b70666 0x106429b84e7132a) (w 0x354090854f0efe 0x1dfc21e84390dea 0x1dd42e289930a9e 0x16c3bc88e30cee))) (q (q (w 0x4140a840218ee6 0xc0c2cd87310d9e 0xaec128876b0482 0x8843a785910592) (w 0x154c299800701ab 0x843c088e300b6 0x34435740218ee6 0xbfc1798731106a)) (q (w 0x8843a782410ed2 0x1dfc3c088e31322 0x155c2a785530442 0x8426b852f0a6a) (w 0x8602d80070ee6 0x82090c2d50569 0xbd44b5415188a6 0x1d3c161876b0482)))))) (q (q (q (q (q (w 0x155c2a987810162 0x14bc29a892d0a6e 0x840a884d70706 0x8602d800709ce) (w 0x210202dc2c703bd 0x12bc1a581ad070e 0x7ec4ad84e5095a 0xcbc281848d031a)) (q (w 0x154c29a874f12de 0x86010848d0a5e 0x153c297848d1249 0x8601085a30efe) (w 0x5461de89950699 0x106638981590e61 0xe942e2c4770ee9 0x8433ec3310cef))) (q (q (w 0x1a3e1d284768043 0x16402d46b38662 0x205e229877280b7 0x2492420c2990de9) (w 0x4e2425c331082a 0x1a3c42548a381a2 0x1bd245bc0210eea 0xd9c4a3495b82de)) (q (w 0x1c4c46384e508c6 0x12dc1e2897e928f 0xfdc47185c509ce 0x168c01086770662) (w 0x19de3bc88b70efe 0x113a45bc4b7093d 0x32449b83b9026e 0x193c3208433019e)))) (q (q (q (w 0x1af435886910cba 0x25ae36386c90d96 0x15ea4b7c26f0af1 0x264626284af037a) (w 0x154419884fd0325 0x26442bc8993882a 0x9bc2984997891a 0x13140d184ae9333)) (q (w 0x15344a085909337 0xe2c002834a9283 0x21064208768933b 0x14c44cfc0af07fd) (w 0x139402d84589343 0xfdc19883a109fa 0x18ac194405b891a 0x1db409589468c57))) (q (q (w 0xb0c16082bb0402 0x9040c9841705e6 0x2bc137824f07fe 0x265c47189930a62) (w 0xf9427384451322 0x25043c08677091a 0x42137c74f0042 0x131402c84af034a)) (q (w 0xe844c984e508b2 0xff402d83310a62 0x1d3c137877307ee 0x69633b848d0042) (w 0xbc00883870695 0x132c27284ad095e 0xd2a137c18d03f6 0x12b44a3c4af005e))))) (q (q (q (q (w 0x265e1a484b29327 0x212625688490965 0x9bc29880d50a05 0x19f419783fb082a) (w 0x111447180210e9e 0x9be0d28677091a 0x63c00884cb12d9 0x139422c856300b2)) (q (w 0x16c1d084f90a62 0x1dcc1fb83fd0662 0x1d3c0d2884904de 0x8633b848d0042) (w 0x250402dc59f0f01 0x1d3c01085a30efe 0x6960b886f48043 0x9be3b488350502))) (q (q (w 0x25ea33bc8c70625 0x19f615982b9020a 0x24924a0c54d0b19 0x114a4b6c7810a9a) (w 0x26963b989a386fe 0x1e024d3c88108ed 0x26ae2cf89a99282 0xcc4440837d02a1)) (q (w 0x584463876c82a3 0x1daa4d6c47b02b2 0x994398867d05fe 0x664323843301a2) (w 0x72424f84a50972 0xdbc26d84e10906 0x19044ba83b306ce 0x1a4430a864f0cf6)))) (q (q (q (w 0x1b2436586250d62 0x1d343b7859b0d9e 0x1da419883910eee 0x5443b8833b0162) (w 0x1de401089ab0eea 0x844d48331134a 0x26be00c84a49353 0x21aa4d8c1690dad)) (q (w 0x190429a83b30906 0x1b2c4c386910442 0x25d42cd87310ed6 0x1d343b7830305f6) (w 0x2c44d4825f0eee 0x1dd40a887710676 0x26943bc80211356 0x1202320c96d0662))) (q (q (w 0x1a461e283cd1362 0x14ba317c62f0651 0x20bc24f85370906 0x1b1435886ad0cf6) (w 0x12dc2d186c30d92 0x14d412a85628d97 0x1b2c2cd486b8a5e 0x210c2b946cb8b46)) (q (w 0x25b60b0847a9087 0x261e14581530625 0x2052365c6cb0efd 0xf141ed8171129e) (w 0x10f423b847b0dea 0xcec3bf85a30d96 0x238c3ba81510ee2 0x190419887791346)))))))) (q (q (q (q (q (q (q (w 0x13de0f784f68c83 0x1daa365c8350625 0xb9608280f705ca 0x724160867d0ed5) (w 0x19ac330467d8442 0x19ae4bc86408cc3 0x166a4bcc98f0ed5 0x34413449819302)) (q (w 0x5c43458814931f 0x10f436186f50d8a 0x26363bc898d0b36 0x26a61e289a587b2) (w 0x10f414588c71115 0x5bc0b986f50eda 0x11dc197894507c2 0x26a4445c47b0286))) (q (q (w 0x1dfc3ba847708f6 0x19042a985370cd6 0x238c42380b09353 0x25824d4c9a91363) (w 0x1aee35d876905f6 0x258607b80fb12f1 0x25724bcc0b90835 0xd9c4c5844d12c2)) (q (w 0x185432e867d09c2 0x1b3c36386250d7a 0x88435d859b0dea 0x26a43bf86410a66) (w 0xad235dc0210cd6 0x16343c0495d9302 0x26a401086bb1303 0x1dfc19d89728d77)))) (q (q (q (w 0x1dcc42387710ef2 0x14bc241866b0d76 0xe2a35dc9b11352 0x25ce26e84db00ba) (w 0x16324c5c8b70ef1 0x16743c089a98aa6 0x26ce06887689363 0x19ac3bf89b10d75)) (q (w 0x112a320c0210c82 0xeca335c59b126a 0x132c4c946bb8676 0xb1c0ef8935831a) (w 0xb1e02e838b08ae 0x8f40c684cb124d 0xd2442d801103be 0xcbc2a78849058e))) (q (q (w 0xb1e02e85350a5e 0xafe15f81f703bd 0x11da163c74f058d 0xb1c1988927873e) (w 0x1904453848d09b6 0x166a163c7750042 0x1ac09d464190e6 0x1ac458813a90e7)) (q (w 0x26c62d1877e9163 0x185433e49ab9356 0x1e042cd86cf0c4a 0x136c02e82bf0b2a) (w 0x843a7852d09ba 0xb1c19884150ee6 0x50c365877e857f 0x11ec2bb897b0606))))) (q (q (q (q (w 0x185617c876d0e62 0x127c25a835912d6 0x1864327867b085a 0x1b0c36486c50d62) (w 0x1d343b7833b0b36 0x1c4a327c7790eee 0x16040b5844b12c2 0xf64286898d102a)) (q (w 0x12dc23b847b078a 0x197436186c50d16 0x1de42cd86c70d7a 0x193c3b8884b0efe) (w 0x105420288e307ca 0x1e043b984830662 0x105415f85310b1a 0x238c16380210662))) (q (q (w 0x123e0c3848e857f 0x124a0d6c1810359 0x60c0ef4493830e 0x7860c181e083bf) (w 0x6ba0f1c18303c5 0x61412041af8302 0x193e0c288648483 0x20a32ec309101d)) (q (w 0x5ec0e8407d80fa 0x7462d1882e8107 0xde22a4c49b0a91 0xc841bb43798642) (w 0xdd6190837486ef 0x152a260c4970981 0x126c2a3454b8936 0x8ce0be82328a8f)))) (q (q (q (w 0xfd20cdc1790335 0x5ec0e743f58646 0x6760bc819c839f 0x12221a0c31f0681) (w 0x5fc243448982fe 0x122e0bf848a890f 0x20e233dc46f103d 0x5f4118467d8b46)) (q (w 0x1ac619089368463 0x22c2323c3230c8d 0x168446046bd88ea 0x16d62da80028d87) (w 0xa2dbc5b70005 0x16bc00145ad8b5a 0xe2d880028b5f 0x6222d8c5df0311))) (q (q (w 0x178c0c445df8bc2 0x6262f381888bc3 0x166a194c62d0651 0x18942e5459b8d9e) (w 0x178e35a866c8b97 0x17ca2f3c6b50bd5 0x1adc2d645eb8d6a 0x177e35b85de8b5b)) (q (w 0x17ba2f9c6ab0cdd 0x1aac35145ef8d56 0x16be35585ae8c4b 0x18aa2f0c6ab0bc1) (w 0x1a24338462b8d56 0xe34480028c5b 0x16d2194c6890651 0x19a431745b58cd2)))))) (q (q (q (q (q (w 0x17e630b85f88c5f 0x422dbc6170b6d 0x61c00841818302 0x60e0c18010830f) (w 0x420c2c1850021 0x1cbc008418b8316 0x2600481928023 0x64a006c00d0325)) (q (w 0xc94244400f801e 0x121e19284868327 0x64a192c3250915 0x12542434193892a) (w 0xc9624a8324890f 0x228a244c5a110c1 0x168c40a448b88e6 0x19a623989628c2f))) (q (q (w 0x1e041fb859f057d 0xb1c19884150b1a 0x262c3bf42bf8042 0x245424f84b50aee) (w 0x1de4298848310fa 0x14a449384da8cdb 0xb1c15f80210cda 0x10e421a862e8cdb)) (q (w 0xcec4d5866c8cdf 0xffc0a880af0ee2 0x1de4163802111c6 0x1da2336c2bf065e) (w 0xf443b8427384e6 0x1ac4bd467188ee 0xf6c15b83b70dae 0xea43078871078a)))) (q (q (q (w 0x77c0fc8967129a 0x16407982c50ed6 0xdfc27084590392 0x14a42c687811356) (w 0x136c49780b10ee2 0x84336837f02a2 0x54615f832f058e 0x15e40d582c10c9d)) (q (w 0x14c41a488490966 0xfec20a838b0306 0x249c02e833107ee 0x123426d82c7114e) (w 0x1aea0a8c1510042 0x13a44c041f986da 0x1dec25b850d09ce 0x212c3bf82bf82a2))) (q (q (w 0x48607d8120858b 0xea60a8848f0a5d 0x11ec47189a51115 0x11dc1e287810b3a) (w 0x14dc2a9854f0efe 0x15ba1d4c3310752 0x143c2c385298616 0x20cc46c889f0d5a)) (q (w 0xb12336c94d12ce 0xcc420a894d11b2 0x1642162c3c50ef2 0x16943c0876d0632) (w 0x5ac38946898b3a 0x212c3bf46a388c6 0x11dc23d82c50d12 0xcc41d488e3082a))))) (q (q (q (q (w 0x26340a088b8858b 0x11dc23d83c507b2 0x153c3c0877f0b3a 0x14bc49e85370aa6) (w 0xcc416283f7125a 0x612162c151091e 0xafa0c2c00d0012 0x253446c8477078a)) (q (w 0xafc2368670857f 0xea61678312857f 0x1de43b982bf0589 0x1a261458942857f) (w 0xafe49282bf0efd 0xafe15f85a31251 0x7e2355c28b062d 0xf443b8846d0c82))) (q (q (w 0x1dcc3bc8477078a 0x7e60a882c50ef6 0x1442320c8330c31 0x153402d46b5929e) (w 0x16d42ff46b79362 0xafc35b81f88bff 0xafe16882b483f3 0x1ade2b88899085d)) (q (w 0xb3c35dc0f50569 0x50435e87308d8b 0x11643b880f30676 0xf6c1cf83d10dae) (w 0x11ec23b8143078a 0x7e616281f90ef2 0xb1623b83a51355 0x1b1e29884150a69)))) (q (q (q (w 0x153c3c0859d0efd 0x22bc09d46c98aa6 0x41e08381ce8d97 0x191c2fb85a9089e) (w 0x13bc022862f0bca 0x135419e833509e2 0x19841d983b5099e 0x253434388710d06)) (q (w 0x120c3a6876f0eee 0x24242c644ef86da 0x13bc4a687810d06 0x120c2028477078a) (w 0xeac44544ef86da 0x14dc2a9854f0efe 0xeac49e877309de 0x13be0a883310ef6))) (q (q (w 0x203417a82f30481 0x1a2c3c084e90a22 0x29436b883301aa 0x106c1e283d904a6) (w 0x5443bd853308ee 0x35627787710662 0x1dec4a486831299 0x94c091878084a7)) (q (w 0x3543b9845306ce 0x203206ac48302a2 0x1ae428885850d46 0x1a8e40b81238d16) (w 0x13a4129883306ce 0x1e041e283d90dae 0x14dc2a9847708f6 0x120c277877101aa))))))) (q (q (q (q (q (q (w 0x3560a883310ef6 0x153c3bf85371115 0xcc406a852f0aa6 0xeec41986a289df) (w 0xf6442486d709d2 0x11ec3c083c509de 0x14dc2a9854f08ee 0xcc43bd80d50a5e)) (q (w 0x16a206ac15103f2 0x18bc2f285f7020e 0xcf419a81eb0736 0x1354224844f008a) (w 0x19841da83b3099e 0x253434388710d06 0xdb43a6876f0eee 0x10f40688030820f))) (q (q (w 0x1da413786f50e26 0xbd40b8816b0efe 0x12d440685770c2a 0xdac1b9850d0a22) (w 0x1dbc3bb825309d2 0x11dc1e2847b0e9a 0x20cc34585c90c32 0x7fc28040318ef6)) (q (w 0x1062129c58d0b22 0x10c2da80f901fe 0xecc2278673067a 0x21c43308193076a) (w 0x1dbc4a68687020e 0x145c3b8836d0e9a 0xf14202849d0ef6 0x1dfa07cc47b08ee)))) (q (q (q (w 0x84c2bb85b90a8a 0x144433a84b50372 0x1a2c09181930a1a 0x1d343bb88330062) (w 0x13a423b83c508f6 0x94c36b87810ef6 0x1dcc23b80f907b2 0x3541f283f7082a)) (q (w 0x7e4198849d0a2e 0x50422b403182a2 0x238a06ac8e31172 0x35423d40f987ee) (w 0xcc401880f901ab 0xf6440785108063 0xb742dc40f9878a 0x48e4638314820f))) (q (q (w 0x118c4a841b9901e 0xf3446c851083f3 0x162c36b880f0d7e 0x15fc4b689ad02be) (w 0x11ec0ac898308f6 0x1c4c0b5880c8427 0x22a434581f90a22 0x1ac1da863d0c76)) (q (w 0x1b5c27482130e62 0x11ec23b83c507b6 0x196c4a841f986da 0x15fc38988c708c6) (w 0x1dec0fc80308427 0x190418b41f982a2 0xc40fc867084df 0x10662db867483f3))))) (q (q (q (q (w 0x1db2277c16908f9 0x1922109c7310426 0x2446645c98b6e 0x14ca30ac00d001e) (w 0xa24472463d87ca 0x19c06482d705b6 0x4e418a8317002e 0x20cc2e086190276)) (q (w 0x250216bc65d0d0e 0x1b2c1da42db8d1e 0xb96172806b0cb7 0x25b43b6880f1039) (w 0x11ec0a182e50e62 0x1dc41b682c90dae 0xf6c1d283d10b26 0x1e040a8877b078a))) (q (q (w 0x196a0fcc03103f2 0x164a172c06b079a 0x7e423b465b8632 0x19c60e5883a83f3) (w 0x1c4c351c0f703e5 0x50c0b8816b0dea 0x91425f82308d7f 0x17442b682630136)) (q (w 0x194c41986ad085e 0x69423d46cb8d0e 0xbd44d941a5887a 0x194c0d2842f05f2) (w 0x34431041a58d0e 0x1da441a814900d6 0x44c17d87310e26 0x1b2a08bc76d022e)))) (q (q (q (w 0xb2415a83110ad6 0x1e042c685930a6e 0x144428984e909da 0x20cc30786190d16) (w 0x203c08b876b12ce 0x145c3bb81a50eda 0x7e43b981510ef6 0x1ad208bc0f30dae)) (q (w 0xf9408b41a589d2 0xf4422984590ee2 0xf141ed839f074a 0x1dfc01881f90ee6) (w 0x15ae32e881c822f 0x1daa08bc11708ed 0xc4c38982d10226 0x43439841139286))) (q (q (w 0x1cc40f986f4821b 0x11ec0a1816102e2 0x1164079859b109e 0xdec1df46b5873e) (w 0x235c032806b0ee2 0x5c439886f50186 0x1ad423e814302c2 0x231a255c4ab0dae)) (q (w 0x55c18a81f3021a 0x59c091410d81e6 0x43437a847b0286 0x144434a8623109e) (w 0x1b5c22c865d09d2 0x1dec1e283db073e 0x231c2b5410d8f02 0x48e0a1815f02b2)))))) (q (q (q (q (q (w 0x3cc32ec3e508ad 0x30c0f9842f0d6b 0x170432981230e62 0x1daa091c1430d0e) (w 0x43423b46cb85f6 0x7ca086c4ab0eda 0xb6c08644ab8bba 0x5440fc8773022e)) (q (w 0xf44058410d8062 0x114c1fe807c822f 0x22e4058837b077e 0xc408688e3022e) (w 0x94c27f89aa8063 0xc419886c902a2 0x1af2018c031058a 0x188c33b410d828e))) (q (q (w 0x54606286b6822f 0x112a0fcc6410625 0xb162c481210a3a 0x259c35c860f1152) (w 0xb6e07d82d51066 0x84e0af81730425 0x30c21785db062d 0x1bd4398843d0516)) (q (w 0x59c0ac880f0eda 0x176e0a1816902d6 0x1cc437a80f70955 0x50c1f0815f02de) (w 0x19de27384da8c83 0x162235bc4150b21 0x14e423182df0c36 0x13940fd85028c37)))) (q (q (q (w 0x1bd2367c4db0d93 0x1b040b786230d12 0xb7c30d8589101e 0x50c29c876d08c6) (w 0x58435f87308c37 0x139c05987808d13 0x1db407c861b0ad6 0x1c4c32083d90d12)) (q (w 0x1a2c0a183ed0bb6 0x1df434385c11066 0x1dfc23d84770062 0xc5448280f88c37) (w 0x203c41986190d16 0xa040a8464187b2 0x30c0a5895e82a3 0x23cc2b846bf887a))) (q (q (w 0x225c31186ad0626 0x1ac09e46c18caa 0x106620c84868e5f 0x1d3e17d80c10ed1) (w 0x1ddc22b80f305ad 0x203636b874d0ede 0x20560a182df0ad5 0x33c06480670831)) (q (w 0x159c09c813b0a42 0x116430b851501e6 0xe0c2e988e111b2 0x140430c861f099a) (w 0xb240ff84e7062a 0x20543c085910b1a 0x1c4c40683e5082a 0x203c36b83e10e62))))) (q (q (q (q (w 0x5bc0ad81670eda 0x1dbc21e86f502e2 0xc43be83310e9a 0x45a20cc3c50286) (w 0xf9421786550d82 0xa2c25580f308ae 0x1cc43b686f50186 0x25140af817302de)) (q (w 0x10640a1833107c2 0x1c4a08bc47b08ee 0x59c3b6873105ae 0x1dbc3bb817102b6) (w 0xb5e36b81430e9a 0x5843b686410245 0xb5c37a81f30e62 0x115c079859b109e))) (q (q (w 0xf0a091c3d90286 0x3cc199813b00ca 0x174c44b8459085a 0xc5428086190706) (w 0x16442c682c903fe 0x203c39888150f02 0x50c0b8815b0eda 0xf942ed871307b2)) (q (w 0x1b3421742d78246 0xccc47544ab8186 0x1b040ff842d0a02 0x20543c085910b1a) (w 0x58403e876d0516 0xb5c37a84ab0e62 0x10541fc85db0e26 0x45c1ec812307ca)))) (q (q (q (w 0x11ec23b81430832 0x186c3b9877f0662 0x1cc403586be80fb 0x45e0b881610dea) (w 0x25c2091c5dd10e5 0x11f216bc0c3028a 0x52c0f94419878a 0x14e4273898083e7)) (q (w 0x209446c857101f2 0x10f4414861d0c3e 0x1bd43b686d70516 0x2c40ad816102be) (w 0x50c06a84151172 0x1f43be847b08ee 0x1f63bf83310062 0x35627a84f31075))) (q (q (w 0xb6c4b8874f0ed5 0x1bd416dc0f708c6 0x57c0b787130e62 0x11ec0a183e1128a) (w 0xcc423b80310efa 0x183409044ab8ee6 0x24ac189822b0c32 0x1c4c3b6876b0ed2)) (q (w 0x58417f830312f6 0x50c097815902b6 0x13ec12b86148a03 0x24c42bc858d0b22) (w 0x12ac3c045158ab2 0x12ae198807d0a2a 0xf844a284e90425 0x11ec19884770ee2))))))))) (q (q (q (q (q (q (q (q (w 0x159e2ac82528427 0x1f410985718f02 0x1dcc255877b0662 0x1bd416d87128427) (w 0x1cc40a1817102d6 0x248c28942db8a02 0xb6c3b6880f062e 0x50c41986190d16)) (q (w 0xf643c083c505b7 0x12ae23b85150efa 0xf641e282db0ef9 0xc423d877308ee) (w 0x12ac2b8807d0426 0x84c3b9847b0062 0x115a109c33100fa 0x1b2c49542db81e6))) (q (q (w 0xb5c30c831301ea 0x1cc43b686f505be 0x5cc0b787131066 0x50c1f0894502be) (w 0xb5e198847708f6 0xd9c255c0f308b1 0xb5e16b87808a03 0x15c6198807d0a2a)) (q (w 0xc4c164859105ad 0x186413a831b0eda 0x24f420a88330af2 0x1f423d81430ae2) (w 0x210216bc3310426 0x18642e981f30916 0xc6c398876d0226 0x15e4079814104ea)))) (q (q (q (w 0x145420a84590f02 0x1b5c0a188470706 0x2482089c47707b2 0xf1407c850d0636) (w 0x1e042ac858c81f3 0x1a2c07c84e709d2 0xb5c089877b1066 0xcc4109847708f6)) (q (w 0xe0c367407d80fa 0x44e29b857881f3 0x3ec162414184ea 0x16fc28941f388c6) (w 0x23dc4144213862e 0x1da449580c50456 0xc0c37a876d0ed6 0x22e40ad816105fe))) (q (q (w 0x11ec0a180310efa 0x11dc05883d90dae 0x118c225407d80fa 0x1aac37a42c581ee) (w 0x5ac0b3876d101e 0x96c2af42d78286 0xb5e0b482d68abf 0x157e2c6855f0b25)) (q (w 0xc0c3b5822b0ed1 0x136c1b384488ae3 0xb1e163848d07ca 0x12fc28981b50add) (w 0x1776115897c8bb7 0x1db230dc32b12e5 0x186c163461d862e 0x21aa163c445091a))))) (q (q (q (q (w 0x123426d461b891a 0x15cc12485488c3f 0x1554298456d8ada 0xe5c1ca83b28c83) (w 0x11c00b85b68d57 0x116235fc3b70766 0x1b2e08886c18712 0xedc1d9804706f1)) (q (w 0xe8e1d1808e8d9f 0x1434289839b09ed 0xe5426744f7896e 0x16e433f474f8736) (w 0x1b0608d86c08cff 0x840fd832b0a05 0x2036246861f09ca 0x205622c805909c9))) (q (q (w 0x205e259835d095d 0x100240fc619062d 0x268c417c459015a 0x11da41ac32f06fe) (w 0x5ac23d483986b6 0x85c14484889083 0x2186168881c9097 0x21961c5800b07fd)) (q (w 0x1ac2397c0c30e5d 0xcec216488b819e 0x112407f888a9147 0x1db2458c44b0866) (w 0x231c4c341b98372 0x5540dc48c18e26 0x6e636b87130eda 0x1db40dc88c112b5)))) (q (q (q (w 0x230641687788373 0x35414482170621 0x162c2c485450a86 0x6e616b81b88a87) (w 0xdb419d88c10ef5 0x1b5c03583b5076e 0xf141ee836106b6 0xf1c279850c85af)) (q (w 0x188c0dc847a8a8b 0x6e63bf87750b36 0xed2466c36708b1 0x1cc403588730a02) (w 0x1dd423d814302c2 0x1a1c32185c10372 0x3dc3b94501879a 0x1cc436b88730a02))) (q (q (w 0x5ac0b081730e26 0x1dd40dc847b0286 0x1dd20dcc6870b82 0x1a3c2af450188f6) (w 0x1f419787750372 0x1cbc37a48e38eea 0x203c0b081710e62 0x1a1c46c85c10a22)) (q (w 0x58636b8143129a 0x140423b83c507ba 0x1dd40dc855f09ce 0x1162397c8e3065a) (w 0x100400580ad071a 0xb5c018438d927a 0x1744479831285af 0xf9408b876c8ba3)))))) (q (q (q (q (q (w 0x2634416893d0ad6 0x16342c985370592 0xd6c0b086d709ce 0x11dc1e2836107ba) (w 0xcac0dc877f0756 0x14040a1872f0062 0x2cc18a41178eea 0xf740b0880f09ce)) (q (w 0x6e43978031078a 0x1db42cd86230286 0x1dcc34385c10d12 0x11dc3ba8501022e) (w 0x16e435440b38eea 0x6e62618560822f 0x14062f085f50105 0x15ae36786350bc9))) (q (q (w 0x15c2397c02f0359 0x1cbc256457185fe 0x1dfe4c8872f895e 0x26442bd82710e5d) (w 0x130c2564271895e 0xa542ee876891c7 0x17764178452852b 0x20be27d88db0b25)) (q (w 0xc4a46dc2a10af5 0x43c22b48f385a2 0x2416168831491ef 0x24260cd85b50be1) (w 0x164a491c37f12ad 0x672493c4fb05c6 0xd9c2ee49298bda 0xcb41b085609257)))) (q (q (q (w 0x24bc41a807c925f 0x2cc3ba877308ee 0xecc196892a926f 0x24ae41a833b00fa) (w 0xcbc2b084b512fd 0x11dc1e2892f00fa 0x24dc3bd84e90166 0x162a49bc7750f02)) (q (w 0x1db416f86c30a12 0x1ae41e686d702e6 0x73a361c1431066 0x1dca4a1c5b10bd6) (w 0x6f4152494f906a 0x1cc42bd830302b6 0x1ac2ad84b105f2 0x24ac1da858d0ef2))) (q (q (w 0x1a1c0b0864309ce 0xf1423d85dd06ce 0xf7436b8361065a 0x24dc23b894f00fa) (w 0x24ae3ba87730166 0x11dc197839f0bb9 0x148249bc7750ee6 0xe324a7c87d0d36)) (q (w 0x24ac49b807d065a 0xe363b987750756 0x149a495c06b0c41 0x133424e84870ae2) (w 0x13ec17585928ae3 0x18542418990926f 0x254629b855b0a42 0x255e196832f00f9))))) (q (q (q (q (w 0xcd4219809b0d7d 0x1afe33986750c5e 0x74132836f1211 0x128c1d9809b0362) (w 0x1afc243833b0866 0x14342c085210a4a 0x118c38986910a26 0x1d343b7877708be)) (q (w 0x1c4a35fc54507da 0x143424086910d86 0x20cc34584e7074a 0x1cc433985708903) (w 0xf241d688b10c5e 0x11243a6876f0eee 0x5c1db43ad87da 0x3542d483350866))) (q (q (w 0x143410b82110b62 0xa543b683ad0a26 0x14fc2a0809f0af2 0x120c29085270a6e) (w 0x1d343b7877709b6 0xd9c225804b0a8a 0x1f424083ed0892 0x1a6c35f86610372)) (q (w 0x190c329887d122a 0x12d4419868b0d0e 0x2cc3c089570ac2 0x1df41c684cd0eea) (w 0x14fc1e486b081ab 0x7433b85850a1a 0xcec21984a30132 0xd9c06a87790922)))) (q (q (q (w 0x1a6c35f844b0892 0x190c3298661122a 0x1a1c43e868b0d72 0x1ddc2b084b51066) (w 0x255c05984cd0e9a 0x1df41f687810eea 0x120c26e401d871a 0x14dc4a8852103ee)) (q (w 0x1f427c85930b1a 0x13ec24189728133 0x15dc29b89510a42 0x1a6c04c832b0986) (w 0x1dd422283ab10fa 0x1df41f6801d0166 0x3143b44099871a 0xa7414980d58dea))) (q (q (w 0x18520dcc55b0af2 0x13e427d807d098e 0x88413282728527 0x2ec29b85750a4a) (w 0x6e4149858d032a 0x99625a84a307da 0x35614b82a301a9 0x138c07d8367089d)) (q (w 0x249c0fb87130ed6 0x185427d8593126e 0xfb40dc857b01aa 0x245434d843304ca) (w 0x1a1c43e86530cc2 0x2643bc84910676 0x1dd43be838d07da 0x1db200ec01d0166))))))) (q (q (q (q (q (q (w 0xf6c407409992aa 0x144c23d84770d12 0x1dd403e838d12ea 0x20cc343868b0b82) (w 0x9c405984b50986 0x356059801d0926 0xecc24f8505099d 0x259c32189150d02)) (q (w 0x121419d868710fa 0x1dec1b680d50ef2 0x763be838d003a 0x1b3406ac3ed1145) (w 0x7de30285888373 0x4e2132c3fd0a69 0xe8422942718182 0xccc19d88c084e7))) (q (q (w 0x236030808c8527 0x1854463803b02c6 0xa84151876d101e 0x26842974295841a) (w 0x1dd448e8030852f 0x2fc2da42a1803a 0x1bd432386730866 0x127c14a8019064a)) (q (w 0x1dbc3bb85130946 0x2fe032834f0e9a 0xa560a186890c39 0xa5423f82d712f5) (w 0xedc1b780bf0a0e 0xb1c3bc82930766 0x139c27984e90ef6 0x198448a85850b12)))) (q (q (q (w 0x1ae42e086430ca6 0x1a1c43e86190d16 0x145c1d587731066 0x15dc2a885370f02) (w 0xc4150857b04ea 0x2fe059801d0eea 0x7de3b688c703ed 0x16dc12380cb0d5d)) (q (w 0x12ec00c85e10336 0x1de4192849f094a 0x18e440685f30bde 0x1b3c1b380470c6e) (w 0x1dec14983b3076e 0x162427984f509d2 0x1ae432189150b0a 0x1114419868710fa))) (q (q (w 0x1d343b78777017e 0x15dc29b87810a2e 0x74150857b04ea 0x5cc0fb40bf8166) (w 0x1b5c23f814302d2 0x1e0405f83c5079a 0x15ec13a85770a6e 0x2fe05987750542)) (q (w 0xf740a1816b0131 0x186404cc47708f6 0xa842bd82751066 0x1e043b984630e26) (w 0x743ba8031017e 0x119438941f78166 0x190c1cd80990ad6 0x20cc34381610c32))))) (q (q (q (q (w 0x1e041a7876f0eee 0xf741e2847b088a 0xa4c266857b04ea 0x2fc0fb847706c2) (w 0x2cc3ba801d0062 0x1dec27481608133 0x11ec1e283dd0132 0x74018878108ee)) (q (w 0x24742bb40998eea 0x1dd401880990a9a 0x7ca00ec0b3003a 0xcbc2ee403185aa) (w 0xdec2ee409981f2 0x2fe0fd81de8167 0x24920b0c55d0af1 0xdda0f9c32d0ab2))) (q (q (w 0xcc20fbc5e50c6a 0x13ec2c742938ab2 0xa8620a8846852b 0x2ca163c5670661) (w 0x12c0fb40b3865e 0x2661c1809885af 0xe1c2728055077d 0x84410b85b880ab)) (q (w 0xeb6068813c871b 0x151a232c3fb0661 0x14ba240c62f0d4e 0x34c0ce44bb8a9e) (w 0x2082271c26904ce 0x34433d450586fa 0x15860d889288abb 0x127a2b5c62f0d4d)))) (q (q (q (w 0xd241e1457186ae 0x17860e684d48aeb 0x15ea2f7c3fd11ed 0x238a2f9c4c50546) (w 0xe9419846058686 0x18761a283c08c2b 0x144a31ac3ed085d 0xfb44af4677896e)) (q (w 0x255c4d346898186 0x763ba801d0ee2 0x196e1f0868f0cb5 0x1df411580c1127d) (w 0x9d437a854d0ed2 0xbd403581470ed6 0xbcc2bd88db0aee 0x170c15b469185f2))) (q (q (w 0x16e02d801c8d4f 0x11ec0b983610cb5 0x5ac38985c50d22 0x1db40b986d70ee2) (w 0x7402d847b0b4e 0x16e00e89b10eea 0x167c3c08515058d 0x17141e8888107aa)) (q (w 0x7402d89b10eea 0x16e07d844a803b 0x15ba28ac48d1091 0x2a40c045c58c96) (w 0xa2c3cb465b8056 0x1afe24684e48d23 0x16da2dfc5bf1225 0xc4a361c0fd0202)))))) (q (q (q (q (q (w 0x208a366c28505b2 0xc143b446d786fa 0x1c4e03f83c28deb 0xe7237ac6f50e65) (w 0x2b4229439d8a2e 0xba42c8474d88b2 0x113c326842c8ed3 0x15ae2b5856c8c9b)) (q (w 0x252a23ec3d908f9 0x1dae04780930382 0x1b220d7c1bf035d 0x14c2364c61f091a) (w 0x1c3a3b8c2370aa2 0x10a4290477385aa 0x1dde1d280548853 0xc5a3bcc27b1265))) (q (q (w 0x954120477b911e 0x1de23c0c5350a5e 0x16fc48247798b32 0x9ec3bd45bf8432) (w 0x17f618285fc8ef7 0x12b425981bf0359 0x17f62fe8774835b 0x2fe27280bf09b5)) (q (w 0x14823bac3330949 0x8ac2924521890a 0xd9c27384e0901b 0x14964748524901f) (w 0xa92410c22b04cd 0x15e44988257063a 0x208e1898888863b 0x223e01380290965)))) (q (q (q (w 0x115a451c22b11dd 0xb4c15946b78d6e 0x11ec2fe42d38446 0xd361ae834c9163) (w 0x61427d82e30b1d 0x15e4498864f049e 0x1534298852f015e 0x13741d084e485c7)) (q (w 0x1af61e686bc8743 0x144a45dc8bb0039 0x34421748c1879a 0x1cec07a871a918f) (w 0xbf401048e38f3a 0x61432781d509ba 0x2bc4988579049e 0x22ea010c5310a5e))) (q (q (w 0xa5c07c82ff05fa 0x14c429780af0c9e 0xb8c1d08021065a 0x93c0c2864f03aa) (w 0x14bc05789310af2 0x241c2cd40218a62 0x16d42fb41d585a2 0x42327c1cf05ff)) (q (w 0x22ee0078009001a 0x24006800f0ead 0x23de40b834a91df 0x1ee2483c48d0965) (w 0x123425749098676 0x74c27d84dc9227 0x24a61b683b2924f 0x191a2c7c54d0b1d))))) (q (q (q (q (w 0x18f2499c36f06d2 0xf74198463d8a6e 0x7ec45d493f87b6 0x1cc03b80109297) (w 0x255625b850e92a3 0x15e42ad82570b21 0xdb4226495b8ab6 0x10a6214849e92bf)) (q (w 0x25fa4b0c1d30e61 0x14c24b1c59f09d2 0x135e26b802112de 0x25ae24689990041) (w 0x684120800b017d 0x15440ee88bb0346 0x25b6246852f0a6a 0x22ec4bdc1a10e61))) (q (q (w 0x13144bd84ae92fb 0x12342a8897b9176 0x187c246877692ff 0x266c45d4777870e) (w 0x1ddc36482e3046a 0x14c40578011070e 0x1dde1a4848d12fe 0x187c008837d08c9)) (q (w 0xd243bb81fb03ae 0xfec00844658686 0x13941d083870662 0xd0c1a4848d08ca) (w 0x1dde26284ae88cb 0x187c27e896d1176 0x154419883a106fa 0x1234232852f0a9e)))) (q (q (q (w 0xb5a232c3430692 0x112422584350872 0x1ae444b8877085a 0x4ac38784630b0a) (w 0xff4056873d10ea 0xb5e1f287410e72 0xb5a02ac0550021 0xa5c29b856304b6)) (q (w 0x21ac02a83fd014e 0xe9c1d284f90e96 0xdf430f85a309ce 0x1234266832f0722) (w 0x1cc202ac7490756 0xdf627282d783b6 0x12341fd8011070e 0x161623b873e89fb))) (q (q (w 0x14bc2a986c90776 0x119402a833109fa 0xccc24683490686 0x77c0d088f680ab) (w 0x17402a848d1176 0x1cbc1ae834a88cb 0x8f4232818d03a6 0x15424680070472)) (q (w 0x63418081de86bb 0x155412084cb08cb 0xcbc4cf886b052e 0x441a389930716) (w 0x123402a805d06ba 0x4ae095877289fb 0x11943b9c9611175 0xfdc29785570482)))))))) (q (q (q (q (q (q (q (w 0xd1c27e837f0662 0x174246835d0022 0xd7415481d886bb 0xd2c00383fe8553) (w 0x1196198837f06bb 0xd1c4b983fd0021 0x14d436384650656 0x123426c805d0552)) (q (w 0xe2400842a980aa 0x219643284fd87fa 0x21ac12a84fb12f9 0x205c432852f0a6a) (w 0x137402a832d068e 0x21de24682a90742 0x14bc2a989350a05 0xcc426e805507ee))) (q (q (w 0x123415483a110ee 0xaa41d08877133a 0xdf4154c055091a 0x13e4435437d891a) (w 0xd76246833106ba 0x15aa43bc32f0d91 0x1ab428683c9078e 0x10b4328889711b2)) (q (w 0x105c07686f1087a 0x14bc2d181c507ca 0x21dc2bf85530996 0x8c016835d080a) (w 0x11b44c9834b096a 0x145c3a087390e7a 0x15439d8333091a 0xaa430f84e70e92)))) (q (q (q (w 0x14bc2a9850286bb 0x18aa2b5c32f07ee 0x10b431b84350872 0x1a2c31d88970d9e) (w 0x24436a83cd0a1a 0x21ac2d181c307ca 0xe9c1d284f90996 0x8c2b583310722)) (q (w 0x264c1a584b5111e 0x13343a08739110e 0x1d2402a873b0666 0x139430f81fb09ce) (w 0xd74222848d0552 0x14d4055845a8047 0x10f40a841c387fa 0x29c07686f10697))) (q (q (w 0x8fc29a83e50cb6 0x68c0d08733017e 0x155445d85a3037a 0x1234272861f03f6) (w 0xbec05f41a38a6e 0x10f40a88733034e 0x196c05380ed0de2 0x21ac431859d07ca)) (q (w 0xa5c29b81a30e96 0x221c1be80110386 0xcb41a3835f102e 0x12343a482a90046) (w 0x7ec4bd402380aa 0xd1c432861f09ca 0x153c02a848d0656 0x252a053c0230aa2))))) (q (q (q (q (w 0x264c1d0861f098a 0x1234053833108ca 0x8c2a8854f00aa 0x12bc017896c814f) (w 0x187c0fd88bb098a 0x42076c023091a 0x12bc397802f047a 0x3b41cf858482a3)) (q (w 0x15442a783310742 0x161a076c48d0046 0x8040ff86b90256 0x13742cf883309ce) (w 0x12340c6815103a6 0x2ac052873512f6 0xd1c443801110b6 0x29c29a80ed0986))) (q (q (w 0x15424685370aa2 0x82052c74b0046 0x1234053c531046a 0x2bc4b7824081db) (w 0x4ae246852f0a62 0x3b4095823b0041 0x8c24680a50a62 0x13ec43388a6814b)) (q (w 0x14c411a899b1176 0x3b6246854d05c6 0x75c26e84d709c9 0x123401180ed014a) (w 0x205c0d387308257 0xe84095854f0662 0x8d44cd88bb03ae 0x123401180ed014a)))) (q (q (q (w 0x130c17e877e8257 0x9040ee83a10662 0x14246854f0aa2 0x8c07680a50016) (w 0x123409580210256 0xe84432412b8046 0x294002805509ca 0x1b1c29a802301da)) (q (w 0x29416b848d0256 0x1b22011c02301da 0x1562aa84cb0656 0x22ec11a85310aa2) (w 0x1740ed81d7035a 0x123425981bf000a 0x42052c023105a 0x14c40ef80af0352))) (q (q (w 0x4ae2a887710a5e 0x8dc00881a903bd 0x5462978531015e 0x136445d812b00aa) (w 0x123425981bf03f6 0x1560528023105a 0x68e0d382fb03bd 0x3ec387886f024d)) (q (w 0x5c439b41c3889e 0x15bc13e80eb0e7e 0x1bc40e1865f104a 0x2b439e88750696) (w 0x6a40ec801109fa 0x16740d187330e62 0x21ac3a583e50cb6 0x96c12c825d0aaa)))))) (q (q (q (q (q (w 0x5443a485370aae 0x123425981910256 0x294011882d096a 0x1dcc02a861f06ce) (w 0x20b424684b3037e 0x24436a40558046 0x143c286820d079a 0x1cec23688330d16)) (q (w 0x23b41c380510e7a 0x1cc40d4801109fa 0xd841b185550a5e 0x1d2426588bb0b46) (w 0x6fc25a80ed09f6 0x1394011882d0966 0x123402a84dd09ce 0x69c17e824080a3))) (q (q (w 0x14c4048c7310322 0x6fc265832d0ac6 0x644011882d0966 0x137402883a10a06) (w 0x1b1a052c48d00aa 0x29426183310122 0x8c259882d0a06 0x123402a83a109ba)) (q (w 0x153c28a405180a2 0x130c1984091865a 0x22ec27d809110d6 0x6fc05782390a5e) (w 0x1374011882d0966 0x14424680550742 0x22ec27d856280a3 0x6442aa85028123)))) (q (q (q (w 0x1b1c19884c30122 0x13741d080510a62 0x20b425981bf00aa 0xefa011c48d0046) (w 0x1ec1df40518706 0x644178405587b2 0x20fc4a6409185de 0x10f437c40a5890a)) (q (w 0x10f437b40af8f56 0xd8426540ed8f2e 0x1fb421e87008257 0xcb419783e082a3) (w 0x68e0a282708323 0x1cfa0d3c5f90c71 0x74e3da81c390ae 0x241203cc07912a1))) (q (q (w 0x3c0c241d78b42 0x7662cf890c830b 0x18d20eec473118d 0x11bc162423588d6) (w 0x8ee23a8872846f 0x35211fc46f10a9 0x51435140d588da 0x96e2ce86cc8483)) (q (w 0x120212ec4730759 0xc840fb42718936 0x6e623681b883ef 0x193a154c5a70b7d) (w 0x168c42242c582f6 0xbbe2ce883685af 0x176a172c47505c9 0x11ac32642f18b46))))) (q (q (q (q (w 0xd1e23786888643 0x3621a5c59d0cd9 0x151206bc0d7000e 0x168443040d98b3e) (w 0x7562d081d486bb 0x20721afc5a309ed 0x5b406b437d859e 0x171c038415d82ba)) (q (w 0x24fc23c40718b5e 0xe461c1805482db 0xeb6416848d128d 0x116222dc4850941) (w 0x12a40d744658706 0x19d419241af805e 0x120602e85aa88d7 0xefc19983670641))) (q (q (w 0x12bc40b84ca8643 0x177c305828e8953 0x200425b880a851f 0x136c02e81de89af) (w 0x17b40cd405d89ba 0x77e33f84c08337 0x130626e83a10a05 0x13de3fe84b7100d)) (q (w 0x16aa27ec8f70965 0x113a2a2c005070e 0xdb426a455586da 0x8dc43d85888aaf) (w 0xa36146883a846f 0x24006800f030d 0x15ae00781808ac7 0x161637483cd0fa1)))) (q (q (q (w 0x15ba2cec1e91285 0x2142ba45bf896e 0x171e2ac85788aeb 0x66a2edc3610af5) (w 0x18f42c445f98bbe 0x20cc33086b90896 0x8c3a2460b8d0e 0x8ac13440238e8e)) (q (w 0x1a1c32183b88c6b 0x18f649d85908c77 0x193600780090305 0x1f5a327c0f50e39) (w 0x193a328c7cb06da 0x243ae464f820a 0x1c3a32fc00d001e 0x1c5a336c0fb020a))) (q (q (w 0x30c37b467f81ee 0x167c4a6468981a2 0x1b36068826a8d47 0xc4a0d1c0f50345) (w 0x140a367c27b029a 0x9240c443a7874e 0x2032397c49b0366 0x9f4137473187da)) (q (w 0x118c2d0823684df 0xcec1db423785be 0x41e16c81068ee3 0x9242a3838d0d51) (w 0x1dfe1c484e48ee7 0x23723fec1a9132d 0x1a0c268480d80ee 0x20ee1c1874c906f))))))) (q (q (q (q (q (q (w 0x16a241fc3831329 0x6843bb48458202 0x15e242ac48d0eef 0x20dc3514857853a) (w 0x1a9c2cd485b89d2 0x21860a1847a8d4f 0x218e443838310e9 0xffa432c2191181)) (q (w 0x16a2433c5350d8e 0x724105486b819a 0x21ce0b3847a90df 0x152a43bc54d1261) (w 0x179c2d8487b8816 0x94412a8590911f 0x9562a6859084a3 0x183630c860d11f9))) (q (q (w 0x15ea460c5a30b7d 0x3f442248c78986 0x21aa46ec5b1108b 0x21ec293486b818e) (w 0x1aa4243887b8a46 0x178e2d885b90bc6 0x13f2171c48d05c5 0x7f427048f7891a)) (q (w 0x121429341f583ea 0x15cc207854883fb 0xa6446345498ade 0x8f611e8264918f) (w 0x169425b852912a9 0x14a60b7847a84cb 0x1c52482c15908f5 0x17fc119490d84fa)))) (q (q (q (w 0x24d6035825c8bff 0x42e2d785cd0215 0x17360be809f0bfd 0x122a2ffc215062d) (w 0x24ee068889b9136 0x42a4a3c2770b61 0x82085c06d00de 0x15ea010c52b0a5a)) (q (w 0x110a263c331098e 0x1a4437b452b8c52 0x243c37d452d8d32 0x31437846298d32) (w 0x3432646918d12 0x1a662ad88568c9b 0x1b621a0c6330681 0x2572319c6eb04fa))) (q (q (w 0x9f40fc46f78442 0x1e2a0fcc7490e66 0x3fc313485781a2 0x252e14e8562921f) (w 0x1e0a4a8c0610251 0xbac4a84961820a 0x2dc174812692a3 0x13ec175858e824f)) (q (w 0x2de05b80ea85d3 0x2572138c35704e1 0x15442bc458f8456 0xcec252496d853a) (w 0x2436486872892df 0x25ee3c4827d0fa5 0x25f611583ed0a4d 0xa424bfc2a30ac5))))) (q (q (q (q (w 0xfa431342919142 0x40c1b9844e87d3 0xdb407b82e49143 0x61400788669303) (w 0x1e942df87aa9307 0x261e0c288668b7f 0x262e3d6823f0e95 0x263636d80f50da5)) (q (w 0x261e0078563130d 0x22924cbc383017d 0x224c33d4185830a 0x262c3f148a5846a) (w 0x1eb408287e29317 0x34004856a9333 0xa5617382948ad7 0x1c72173c4b71085))) (q (q (w 0x13924cdc9530cf6 0x8041d3499d8306 0xe9e0bc872e8403 0x1dc2348c25f0d21) (w 0x11b4494447188e2 0x1dc62d388648e5f 0x2552237c46f1141 0x125c0ef48658b46)) (q (w 0x125e0bd894283bf 0x11ea2cec17b0b39 0x51c4c048a182c6 0xce0be80329253) (w 0x48a31dc46d0c75 0x169c2a1412388ea 0x11b6236895e88eb 0x9ba2a1c55304a5)))) (q (q (q (w 0x167c0d2426f8b4a 0x7ee0fd864c834b 0x135a4a1c4e90fd1 0x11c24aac84305de) (w 0x7fc260495f879a 0x210c4aa84f69303 0x1aee16a86ba89ef 0x1cf235ec0f50d79)) (q (w 0x13024aac66d0c9e 0x1cc2a2499f8306 0x15160ed877e80e7 0x1ec23bfc3010039) (w 0x15563dd87b30aaa 0x17fa0fec3ed03f9 0x18642e845ff8512 0x24243d845d19066))) (q (q (w 0x8c60f382309343 0x14d24d2c3050039 0xfa2055c0ab015a 0xfdc44043e987e2) (w 0x18f417685909357 0x26c62398744935b 0x16424d9c3011171 0x108c21449b5824a)) (q (w 0x21445c441d883a 0x10a623b85fc8847 0x1d0a008c4730021 0x238429049b788e6) (w 0x74433e86ad084e 0x1d1c46885bb083a 0x10764658473096e 0x2cc45e890104a5)))))) (w 0x109e0058875110e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,711649014735487071),(14,1425502),(16,9187573052623585460403),(17,1040418382992457758),(24,63145348290971402350547985950191345693),(25,2028404386284037923462673126735878),(40,1058466322915647630),(42,1013423729169260689),(45,104575551798932480008347677),(46,8707921672960638042284),(56,193138594659002634868287946758),(57,1058472370161983627),(60,932325396946477086),(62,1013422079767593088),(64,864778549227216960),(65,1342130966025822218),(67,1058466323049865370),(70,53199119357155448965939336),(72,1135012671898730652),(76,9298249013467222335695),(82,38689869460746878073749542),(83,9187577560622870315189),(85,133605830647955),(87,1116994972370542650),(88,13825851487),(89,133055605498061),(91,6789217058629136621718),(95,8670987639222433071242),(106,12618090917005437370447),(107,100066162573463),(108,1657393389329047629),(118,1116992773347287094),(124,9298217483321558556876),(131,123617277192009961460531234),(133,14955417426364607916704153666395979791),(134,24181431293125247895814161),(137,16711614581),(139,13761721467540317995042),(144,11585118278274758623261),(145,4722722284834474115089),(147,9334867740801054752921),(149,136355079921832),(160,16711065657),(168,136354475475033),(174,869294794446397585),(176,136903493353653),(178,88521223381056),(182,123709286514833),(192,91819019944070),(193,94018043199622),(194,76473745663672969002844328),(195,124804368777350),(196,14905419600110310195234),(197,95117554827398),(200,117112015798416),(201,194621209362531),(205,1765440743427858438),(206,1324114368224616454),(209,86441664356074460052430873),(210,563008783602286640),(211,2711851),(214,8523413684433464967302),(215,128106460790951),(220,4722884453457749278799),(225,1008893187613794337),(231,1342104577746755594),(232,1693419988130259032),(233,1008911880251637793),(234,4612109392530448465962),(235,11806479192865622065184),(236,1711436585058926652),(238,1540279456575709215),(239,297137347494716228791800496162),(240,1053944579064430763),(241,1053944578930204810),(249,139104932905173),(250,129206173704365),(251,262473514573395310948597170186),(252,5030488239637206808193806773780510),(253,130304208887976),(254,13651108587333000847410),(256,16913375373),(265,38689463510759173253365792),(271,864790646137094288),(280,2312442299146564760276648040136722),(281,11289920815357093109778),(282,1540294300586934294),(283,37783211917454912755327005),(285,10551893412126692425745),(286,1094498968963309715),(287,10551947470165694996494),(288,1288079523287638041),(296,16980025523),(297,139104597393612),(298,139104933011644),(301,11806479223652350337056),(302,1288059732145463310),(306,931042135182645055383241498685),(311,4464535439940503601184),(312,2434178864865653283477311055216692),(313,130306826453197),(326,164713282643592123120496281013406914592793),(327,2028399433919380983149711151349784),(328,2434136759790973803798492227059736),(329,1139547611365736648),(330,1139544861915488429),(331,1099011914909565140),(336,1103511116020621519),(339,1116998273120780461),(340,37782879826512643830841361),(343,7505387856700126030729720984199195),(351,11585118263981107462170),(354,19949416044135956002979846),(355,1139547610627539144),(361,11585118260682304167978),(363,544999333499224152),(365,14698561563),(369,9335174031210683621558),(370,2914918847612801204241),(371,4722911475055714828344),(372,9335174031210683146397),(375,4612231017210527285304),(376,13873608934620693921833),(380,1581086),(383,11031450212346624032774),(398,9187577530932499062936),(400,515045625596326953935000191002),(402,194621209395299),(404,14794739153262386675778),(416,14462706763836066160646),(419,34759975017676365386424334),(421,37783396497499936804028481),(422,128108541304966),(430,4612109392530448449568),(431,500916249595990120877827675837286534676546),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(446,38689094508320405579890717),(454,15089887047994768236578),(456,8670983144970063831185),(462,124807925784691),(464,129207784546474),(465,62871706699349633019265160),(467,1819518574713471015),(468,96718788228419618752167965),(470,8966176093294126809288),(487,247613398288011824690650169360),(500,2332724717515814161207132285911046),(506,12470512453668838203410),(521,2842911),(524,15100805201),(526,623996742129925826414818156639),(529,932331993881960543),(530,36574286205933820859310130),(531,9335142501060321566815),(532,1704031),(557,13208386729564038815782),(562,129207314800794),(565,224308023345251),(566,12765628834750780792858),(567,12765628834200420605963),(568,1504258905759932430),(570,517282369375258673271751436169384236122146),(574,123708950970513),(576,8486434613047034208390),(579,194620672491619),(580,11806479192865622130736),(581,1288059732145463322),(583,15705358563),(584,16242229475),(585,16242262243),(587,30225285546889652440727562),(596,1117019716348870822),(597,14698496027),(600,127007620407462),(605,1121529913046376658),(608,1135036313881641130),(611,1121512869139513513),(619,1135043460975263849),(623,8670987641972487217325),(625,93702598165047054264844328),(631,123709018054801),(635,5111781311528204660937307819016248),(638,1040455772562309254),(640,262473513392650549699564290058),(642,1058459725644046478),(650,9150679564477508681926),(658,1878064824006098994),(660,15100747921),(661,297135835857880420980431011864),(662,1116992773347090489),(673,1139544312092729548),(674,1058470171944280203),(675,13724918087124272185396),(676,7627107077052457967525339045756980),(677,13724936103172250435636),(682,7018293144695921616952871096942618),(683,13355924648408021327914),(686,10551947470167238508575),(687,1139547061408858324),(688,1765467132310904838),(689,124806650757288),(691,1139547610627612876),(693,98967590600871),(694,7627107077052457967525339046019156),(696,13208332681419164295238),(698,1040445326933483655),(706,1089984369185931345),(711,38689869402176441069002778),(717,28992077918),(718,30225396254380090508771338),(724,14351864145614343323654),(725,1035941727305842822),(726,14499438098204019736582),(727,14647012050793696149510),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(734,3449143),(735,931005871429762087546587136056),(736,3514655),(737,3547451),(738,7626800096939443895889563747254376),(739,139104932765880),(740,12507189738243388162054),(741,3547417),(742,282270278373146871828672757766),(744,626436349969165539818105929760),(745,3383583),(749,136903225057464),(750,133055605539018),(751,14499591230488700059682),(752,13355924648406880313355),(753,4125806661722910743014263376384913609589063714),(754,14315123807345938333762),(755,3186983),(756,139104933011640),(757,3186987),(759,133605360902291),(761,136904701190297),(764,247604330274300416515931127814),(765,3186995),(766,1835103),(767,96718788480624495413166097),(768,3383607),(770,1121523315976560841),(772,3547447),(773,4929066279031579845472555744329754),(774,11843327642267988451354),(775,3416379),(776,3039547),(777,2842939),(778,130306356682952),(779,111228259737975696661471312),(781,76171477315286115515269330),(782,936862535436583047),(783,1094504467595583690),(784,2596381181641910286021285139103758),(785,3547457),(786,3252597),(787,2028448957264014187361744988487686),(788,1116998270905163831),(789,14647165200672710262850),(790,3285347),(791,14942313105852063088706),(792,15052993570294320398402),(793,9150404794861318774800),(794,11437499272096421175318),(797,4722776353871411855374),(798,16980541613),(800,1139544311555596466),(801,3514703),(803,247615513981974117185715519494),(805,1117015865776586809),(806,98967590625448),(807,981870484633411611),(808,1008926177123721291),(809,3514711),(811,1292563883072208918),(813,116009685147786),(814,14698102867),(815,123157383315624),(816,3514715),(820,576509135513116703),(821,4722789871818260496410),(822,711654509138894875),(823,14942407690241203339330),(824,145657470096019569166547312004427082432546),(827,13577380165529899761712),(828,936862532081139847),(829,10551947470165694996502),(831,6862891406993494630427),(832,3416427),(833,3481963),(835,28723642462),(836,100065758928919),(839,15906644173),(840,86871619592215),(843,13651153631026661179442),(844,139104932503705),(845,3449203),(849,28455182430),(851,4722789854223926640666),(853,12322848430735546228806),(855,4722789852024635015190),(856,2028466290842674116885172300431366),(857,130307229122760),(858,14697521179),(859,1139531116543705242),(861,11585118260681968443421),(862,23878867747289217819189265),(863,1094503917571096746),(864,129207314636939),(865,123615100291544634567647238),(866,11584848044704326213661),(867,133605831123122),(868,9298253517067185127626),(869,129207314391179),(870,1396146674501730335),(871,96718788228420168440864793),(875,1058459725644292241),(890,12214255646),(891,6604510890821396422682),(905,932356186829086859),(919,12322906976431257542726),(920,13651113095329869160503),(934,14698496147),(935,1630361895557636173),(939,864771402066083904),(942,123155101335686),(948,139104596959389),(949,62871485144761566481203340),(952,1657381842779119633),(953,2434178864865468816027776591470626),(954,1612398074918617126),(955,1121523315976298665),(956,235228254538158044434768535574),(957,316932297130984129881297854486),(959,1499230),(960,8966135548799832473746),(1022,1040455772629491847),(1030,1040445877024596103),(1031,129204025663563),(1032,196819561537571),(1033,113813011112078),(1034,1058470171944501387),(1035,127008761258150),(1036,2629919),(1037,136354878718057),(1038,4722789856972772868128),(1039,15200693613226860347424),(1040,11437499272096421175334),(1041,96721149695407621577048096),(1042,3449209),(1043,3088705),(1044,11806344084876599492625),(1045,1008908577219534875),(1046,1094503917638443206),(1047,139103993151661),(1048,8486484160886587252763),(1049,27717009502),(1050,133056679338189),(1051,1914089222441812010),(1052,15101141191),(1053,129207314800787),(1054,3481959),(1055,1058466322915647623),(1056,15101075613),(1057,4722911475605470642232),(1058,117570471193471488694116358),(1059,129207314825423),(1060,1117019716349132998),(1061,11806479223652350386217),(1062,116562259992721),(1063,3547423),(1064,2515288693821595256373964144181282),(1065,6490910862178492698276088439570464),(1066,9187573052624927580329),(1067,981884780364947479),(1068,111225898316013242266624048),(1069,563008783870836778),(1070,1013423728900579470),(1071,11437526296992653131814),(1072,1843233),(1073,129206240657503),(1074,1657391190574424112),(1075,1094498968896159890),(1076,2629947),(1077,117570471175457090184601610),(1078,247616118703174372530829410332),(1079,792729752825872427),(1080,3481935),(1081,15100780697),(1082,14631026783),(1083,139104933011625),(1084,2580767),(1085,921139219441970303187357696050),(1086,28186771550),(1087,120410416455834),(1088,123709286916303),(1089,8301989711202151415872),(1090,138549069316191),(1091,13825720415),(1092,12885680192),(1093,16617195854583186365523331486006304786),(1094,2629943),(1095,10884029392041627942946),(1096,3449175),(1097,2810143),(1098,28413003703170326669246486),(1099,3383639),(1100,3088727),(1101,16926990841650492131721238),(1102,2810191),(1103,3416445),(1104,123705595469969),(1105,37783396492989187330867255),(1106,34759975017691208860557334),(1107,1094504467595583658),(1108,3416411),(1109,139104933011688),(1110,16644571265),(1111,2744607),(1112,1310815),(1113,16644833409),(1114,16712106041),(1115,1612355193965133894),(1116,11678236767),(1117,810742502202261534),(1118,120410617798795),(1119,1134992872366907451),(1120,1693419988130259000),(1121,8486340029205837258813),(1122,8929061886975671803965),(1123,1121523314298642585),(1124,1612355193964904486),(1125,136350046027871),(1126,14698102859),(1127,8633787858466026315806),(1129,1053965465825370211),(1130,8486340030308973068315),(1131,4722789838828884639758),(1132,3481969),(1133,136904768495769),(1134,16616688732437931716369072554770653190),(1135,8634058125027579117706),(1137,7600896314770914394139),(1138,2028404384168011861222355525255174),(1139,129207784136843),(1140,3416435),(1141,1058466322848465038),(1142,129207784038539),(1143,864790096045736000),(1144,16980541501),(1145,96718788498638895130804256),(1146,7084261359569871495198),(1147,8966176092742692946054),(1148,16980082805),(1149,16980476085),(1150,11585073225236054728730),(1151,16980541549),(1152,134706416476306),(1153,13355960682153647882282),(1154,15100797085),(1155,1094503917571063974),(1156,1035933472713662528),(1157,139104932765884),(1158,9150404801458388541468),(1159,136128068440738034159215693611858126782470),(1160,12886204480),(1161,1094503917638443174),(1162,3449191),(1163,114363102093451),(1164,7084252354570109820987),(1165,12885426206),(1166,15638208713),(1167,8634112159971199967296),(1168,16711614569),(1169,1139539913509396685),(1170,136905574105288),(1171,1139539913509036205),(1172,3948013102772724670481),(1173,21269554674675570541391111796107165713),(1174,133605361361050),(1175,1135044011537080521),(1176,16712106153),(1177,247615513981987629636415406086),(1178,10551893424771143294993),(1179,139103992914077),(1180,1099011915513651410),(1181,2066283061724913590298),(1182,1053962723422486732),(1183,123709286916241),(1184,139104933011692),(1185,128657893859437),(1186,123709354000541),(1187,960671696029278924051612762146),(1188,1630371791766306890),(1189,9187500967539139477657),(1190,28455207006),(1191,4722888963654916227154),(1192,9334831712004035788945),(1193,86441664356061815668711446),(1194,981871590654828571),(1195,123709353738368),(1196,1139539913509298381),(1197,16980582581),(1198,4722789854223926706202),(1199,1504258905692315662),(1200,6863008500583537827867),(1201,563008784273490000),(1202,38689094625413994817773590),(1203,27918336094),(1204,15200693646216236204092),(1205,9187577560622870356153),(1206,136905506594969),(1207,1612345298024783910),(1208,4722789838828884672534),(1209,8707921672962785788108),(1210,1843281),(1211,15101075609),(1212,1098995421160906905),(1213,9150512902143969075257),(1214,13651108582384392953911),(1215,9187500967539676381337),(1216,9298226495469085237418),(1217,8966135553197476249768),(1218,4722789853673566847002),(1219,1094494568299462824),(1220,123709018022033),(1221,708177872841491411418101317646),(1222,6862891436128740794384),(1223,1396146674501828639),(1224,136904701657257),(1225,1044962122311254216),(1226,114363102478471),(1227,71032730817082911062605962),(1228,9298140900131283918875),(1229,708167594684214036332414230550),(1230,8670987639219748421766),(1231,76170997623344365080494214),(1232,1035941176878358592),(1233,129207314825421),(1234,1302622),(1235,15101231311),(1236,139104530301141),(1237,8966131050149685371087),(1238,9335151485171711508636),(1239,13208332681418425622535),(1240,128653464518751),(1241,12282216543),(1242,1139544856949137563),(1243,126454441230431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c2290c11b08b1 0x7cc4d3441d883a 0xe061c084528b77 0xf8233ec41701d1) (w 0xc0c4d948d1925e 0xe1448b84588607 0xe061c0893c91c3 0x222248bc4730e69)) (q (w 0x8643bc492f82e2 0xb2417088228ef3 0x20942b785370b22 0x166434a868d0c46) (w 0x9f449786f085c3 0x1ccc2fe88a30502 0x1cca346c30308e6 0x1d1a34ac30308e6))) (q (q (w 0x1a3648b84730d1a 0xf5422983bb1091 0x221c2fe84290926 0xeec29080109047) (w 0xfe442485218692 0x124c44083d51046 0xfe644385fd0852 0x26dc1fc868d08f5)) (q (w 0x232c44285fd083a 0x61c21188ea87f3 0x11ec34686c10a42 0x218c3a685fd0852) (w 0xfe404c8491110e 0xfe644288871196 0x1b5417c82a91111 0x22e217cc91708e6)))) (q (q (q (w 0xf641e282f905fa 0x10762fe88b10286 0x84a211c4730da9 0xc6c25a88890432) (w 0x1074442421384ea 0x107644384291362 0xa842bc82130aed 0xfe44588143083a)) (q (w 0x108c44083c50b32 0x221c2fe842907b2 0x1a443bc86f08427 0x17f40b581671112) (w 0x22221fcc4730286 0xa0413e86f112ee 0x28c20d8537084a 0x1d1c11583f9023a))) (q (q (w 0x220434a891708e6 0x11ec46583d90846 0x115c44385fd0852 0x185c13e82e08147) (w 0xbcc25b82fd1112 0x10540518823136e 0xf641e2842704a6 0x232c440869507a2)) (q (w 0x84c214847b0286 0x149a051c8870bfa 0x120c11588fd0c22 0x47423988e70e8e) (w 0xaf40798695122e 0xf942c882c9024a 0xa84092c74d08b2 0x11ec0518863108e))))) (q (q (q (q (w 0x84c44384291102 0x49442340a38bfa 0x22c4163855910c6 0xf4444082130146) (w 0x17f4443842907aa 0x11cc37840a390ea 0xa0413e888902e2 0x42092c6950bfa)) (q (w 0x221c470874d132a 0x222417b88b88023 0x108c34286231052 0xbe416186c68427) (w 0xd9c10989490906 0x4941fb845708a6 0xf141ec88810286 0x232c051847708f6))) (q (q (w 0x26c444285fd110e 0xf442a18880824b 0x49444384290427 0xa92092c0a30bfa) (w 0x14cc18d824f01ce 0x153c2bc89310836 0x22c4214888107ee 0xc0c2fe8125110e)) (q (w 0x26ac00840e78146 0x39c4438863108e 0x4643a80a30bfa 0x28e0c3818b133d) (w 0x1f2073c15b08f5 0x197434b407d860a 0x62e1fb8846824b 0x2c2127c3a509b5)))) (q (q (q (w 0x1f2058c011060a 0xf541e880110b32 0x4621485fd0162 0x7e203ec6290f09) (w 0x52436940b18022 0x41422541f9829e 0x9ec49542bd8022 0x1be436d82190182)) (q (w 0x5ac0b381690f36 0xaf20b5c0110286 0x1c72161c67b0826 0x1cda170c73d0292) (w 0x51638c86fb028a 0x182a179c14d0ddd 0x269217cc0110dee 0xbdc00e43038022))) (q (q (w 0x441ae431b8022 0xfe6008877e86bb 0x3ee16a80fb05f1 0xbe613f819704d5) (w 0x106e2bb84a70a5d 0x72179c14905e5 0xdb44a4401d8022 0x108e1ee8988883b)) (q (w 0x4403e86af0f09 0x1c7c0a4873e884b 0x195c09c44278f6a 0xa142d844298022) (w 0x14862a6896a88e7 0x1c3a2ccc66d0569 0x51417986f102a6 0xbce17e801c828b)))))) (q (q (q (q (q (w 0x1f022fec9430fdd 0x2fa305c59f0b4e 0x86431046118906 0x1b5230bc01100d6) (w 0x19aa0aac70f02aa 0x158c0c246298022 0x5560fc8154830b 0x83403281950415)) (q (w 0x182418b813d04d6 0x7e60088623109e 0x4f209cc0110271 0x44216413d8022) (w 0x4ee008813a885b 0x113209fc011027d 0x44225444d8022 0x112600884488897))) (q (q (w 0x10ca218c0110861 0x4421744338022 0x113e008844e885f 0xeda1dac0110769) (w 0x441d943b78022 0xee600883b88767 0x188232bc01111ad 0x4417746218022)) (q (w 0x19ae008895285df 0x20ca342c0110d5d 0x441a5468d8022 0x166e008859a8697) (w 0x259a34ac01110f9 0x4434346af8022 0x1b06008894c8d0f 0x25c237bc0111309)))) (q (q (q (w 0x4401847798022 0x1aae00886aa8063 0x16a0eac01103a9 0x444b1405b8022) (w 0x29600880a48eff 0xdf2411c011129d 0x4416b437d8022 0x20a6008895c85af)) (q (w 0x9ba0d1c0110345 0x44351426f8022 0x20ce008885a8d47 0x20720d2c0110349) (w 0x44353481d8022 0x163e008858e8d4f 0xb9a27bc01109ed 0x444cd42e78022))) (q (q (w 0x210e0088842908f 0x22522aac0110aa9 0x444b2485b8022 0x4600885d090c7) (w 0x216a2e8c6610d0d 0xbdc3be48758186 0x10c2442c7bd10fb 0x1a4439948878ca6)) (q (w 0x15444c148898d12 0x81400e4297852e 0x224e4498432840b 0x16a44ac20b0039) (w 0x19ec33f405b8c26 0x1ac09e46138272 0x228e18287468cff 0x22c63a383050ef9))))) (q (q (q (q (w 0x1df212cc2590549 0xf7a152c7950602 0x22bc1db43df873e 0x22e607a813a915f) (w 0x2f407080970271 0x2f6427859a812f 0x1ae423a48cb827e 0xb442cd868d0c46)) (q (w 0x52445848d78b42 0x1ef43f588a10e4e 0x227c35748e190fa 0x1ba40a788b091cf) (w 0x22c643e87bd11c2 0x22c4384814d1145 0x21f63be887d0f7a 0x1b72451c14b0df5))) (q (q (w 0x227406a48b1879a 0xfb431440d588e2 0x23861e283b2913b 0x1e12086c3cd0219) (w 0x113a48bc6fb0532 0x22bc33f44138826 0x169c3da48af80d6 0x1202497c9a71257)) (q (w 0x7840f1800500fe 0x78e2d387bc83c3 0xa8e151829d0c99 0x150a240c5a711dd) (w 0xf941f681e31272 0x95c24049438c16 0x182c4178591129b 0x15e431e894c929f)))) (q (q (q (w 0x15642c8894d9262 0x24be456892f0c16 0x1eca4a9c5a70e31 0x169c39b495d8b4e) (w 0x25962d386fa92c7 0x7ae0f881eb056d 0x258a03ec52d00f9 0x169c3dc4963860a)) (q (w 0x24bc2d387b092cf 0x260e0b4847a92e3 0x213c12085290df5 0x21d24c2c2350caa) (w 0x130c4b281451342 0x4bc456892f0846 0x94a0a2c92b1306 0x1634492868f0a42))) (q (q (w 0x17a4455854d028a 0x254c07b898503c6 0x24ac456860b1306 0x10bc49983b4828b) (w 0xcf419a889110e2 0x4f445785d70bb2 0x1b741e6886100d6 0x1d543db892b028a)) (q (w 0x24a441787ba828b 0x11ec1cf816712a6 0x17cc19888ef08ee 0x1ac06a8967118e) (w 0x78c34c892b079a 0xa642bc85590bd2 0x3443c280c30df6 0x356456860b028a))))))) (q (q (q (q (q (q (w 0x3540f1c5290db9 0x24ac0a280c30df6 0x15e4498894e81ab 0x113c1b3894e828b) (w 0x250c2bc89310aaa 0x182c2ac8445125e 0x175445481f3115a 0xf6c49f89650482)) (q (w 0x254c07b84770a52 0x24ac456860b1306 0x20bc34c848083e7 0x1eec4d083670be6) (w 0x24a4086817505ca 0x24bc305811f01ee 0x7cc36e812f115a 0x436495847b0286))) (q (q (w 0x3fc33184690895 0xed41b486b10c56 0x107c19e88a910e2 0x4f445785d50bb2) (w 0x2594061843b086e 0x50c086895302ce 0x24ac305857f08f6 0x3543d787550f6e)) (q (w 0x7cc36e806b079a 0x4361fc878481ab 0x5d20a2c1451159 0x1564477893f0be6) (w 0x182c41781450ab6 0x24ac23d8477115a 0x9740618916828b 0xed4322884f0cfe)))) (q (q (q (w 0xcc436e85db00d6 0x50c1e288ad127e 0x11dc1cf836708f6 0x253435b41f39256) (w 0x116445681f30ab2 0x90630580d512ba 0xf741ed8145058d 0x11dc456860b1306)) (q (w 0x1a3c16341459256 0x22ac4a082e306c2 0x26840a281910802 0xf9422880ad0866) (w 0x11dc30588ad125e 0x5bc18e40ad9256 0x7cc2ac81910b22 0x22b449780ad08a6))) (q (q (w 0x224423b895d025e 0x11ec0a181390bae 0x3cc495860b01aa 0x1772056c3f90482) (w 0xa640c885e903e6 0x34437d87850a52 0x22b449780ad0186 0x182c06a847712ba)) (q (w 0x169c00e89631256 0x356005838a815b 0x207a056c0ad12e1 0xfb421941458d1a) (w 0xc4c34686188323 0x211c309879e83e7 0x136c1cf89728483 0x148c34d86948533))))) (q (q (q (q (w 0x3040a6877a85cb 0x264c1ad84ac863b 0xf3619c849e866b 0x10ba1edc97b0f61) (w 0x21621eec43d0186 0x108e360814511b2 0x20a07dc46301f5 0x1341ca8377034e)) (q (w 0xad415e844f03d2 0x1a742e186610572 0x69e08285270d3e 0x1aba15cc6530865) (w 0xec421943778a4a 0x48a1cac44f027e 0xd404a4123828e 0x9642bd409580ea))) (q (q (w 0x1a0c36042598aee 0x167c34689688763 0x26c2d9443789d2 0xc4c133826b048e) (w 0x85c10886230c12 0x16ca133c1450b36 0x12d43b8444b848e 0x16442ac888088a3)) (q (w 0x139c132448188ee 0x190c34342658a6e 0x14861b6844e895b 0x1eca292c8e70b15) (w 0x1ee22aac0ad10a6 0x72c47245b3916e 0x4ec15b8045002e 0x183c34385c10ef2)))) (q (q (q (w 0xf1c31845d98d5e 0x221c343460b8792 0x92c47246458676 0x3840db801503da) (w 0x4f40718317012e 0x25e1688524802b 0xc4c107821508e5 0x5241d440e1862a)) (q (w 0x5600a831281c7 0x1eca0dbc0ad0d5d 0xec426a420f85c2 0x1eac13e879a842b) (w 0x2b40a287368497 0x1e7c107855485c3 0xec611586f6841f 0x1a1a239c8790d75))) (q (q (w 0x223447944d58b3e 0x197421945258c6a 0x157406880f30fbe 0xc143ca87470916) (w 0xf04199887d0602 0x10cc20383f48aab 0x10442a3465d8862 0x1ae416880970b0e)) (q (w 0x224c09c45478d1a 0xf0c07983e50666 0x1552347c45908a6 0x9d440382c70bb6) (w 0x9bc404884f0ca6 0xd742cd8687028a 0x1e54068868f0706 0xc0c3a3887d0602)))))) (q (q (q (q (q (w 0x740598309015a 0x34432b468f8f52 0x1943be83010f2a 0xc0c3a3887d0d1e) (w 0x1faa347c309015a 0x14441e2858509de 0xb24462859309ce 0x1a3440e88090d16)) (q (w 0x2b43d4887d06ba 0xa922c2c68f0612 0x4142cd884f0916 0x1d1c43e85850fbe) (w 0xc2405687a90606 0x15541ec87ea854b 0x22843f5455580f6 0x1a122c2c27b0e12))) (q (q (w 0xb2c15685b110d6 0x40439385850626 0x1d8c3fa87c501ea 0x1864181874710fa) (w 0x161618480ad0d1a 0xad4347c2cb0311 0x33403680330b6a 0x213c3bc813b018e)) (q (w 0xc24056859b0b86 0x194c2aa87d10b0a 0x1f142cd8687109e 0x1d1c43e87630fea) (w 0x1e5418480ad0606 0x8443be86e90602 0x1ea415282170432 0xb3446e813a854b)))) (q (q (q (w 0x213c066827704f2 0x166c32b8145103a 0x16c22aac309015a 0x4dc43582b50596) (w 0x1a1442289468b0b 0x170c01985850ef2 0x161618480ad0b36 0x1a761c381db09c9)) (q (w 0x9e4036806f0b09 0xc5418b8555059a 0xc24056868d0c32 0xa9615288848aab) (w 0x20a35bc3831029 0xe7c1d145f78bee 0x1ba606088628747 0x67e03a819f0415))) (q (q (w 0x188237bc3831025 0x1f5a310c27b0182 0xb92384c14308f6 0x7f43e642e5890a) (w 0x1c9e3e487d10f9e 0x1c0439f814d0f69 0x1d8e46987e68e8f 0xf7a0c8c33b0321)) (q (w 0x2f411f43df86c2 0x1dee1b389488ee3 0x14323cac16908f9 0xf021a8c35106aa) (w 0x1a521cfc3c3073e 0x11cc33547a99122 0x1ef40fe87b288e7 0x1ef23d7c7bb0f72))))) (q (q (q (q (w 0x2b43dd87b905ca 0x1ef60d4881685cb 0x723e2c0750039 0xfdc29947d1810a) (w 0x51c36e47df8aa6 0x51e0aa87190e6e 0x150a0aac31b0159 0x16844794543865e)) (q (w 0x67e10e819e8fd7 0x11f21c0c8bd0701 0x53431047f582de 0x17fe2d285fe8c43) (w 0x14022d3c5a70c2d 0x1684292450182f6 0xfa619183e88a4b 0x13da212c0ad0849))) (q (q (w 0x169400844f78b46 0xc2405683148023 0xb9e2d182e6862b 0x25a2d1c14f0b4d) (w 0x159427b40978b42 0xa7c14d800889ef 0xa7e47a87328537 0xefa109c21308ed)) (q (w 0x23822d0c8130c2a 0xfb416145a586ce 0x106e2a7841a8587 0x1e2a2d3c2fd0f4d) (w 0x1eaa30ac6ff0182 0x148230bc6f90516 0x4a42134521820a 0x86421141298286)))) (q (q (q (w 0x1fb440d85c48847 0xa7c3a445c59166 0x92e1258782900f 0x7fe12a81ff1281) (w 0x1bf2404c27d0fd5 0x1f243c4879d0dd2 0x86436a46fd8e76 0x207240ac7370f93)) (q (w 0x5dc077481f8432 0x1c5c16f87ac82ef 0xcec21642df917e 0x136c0fd84e4908f) (w 0x1104143828c83f7 0x249c00e4287887e 0x7ec2a880a6851b 0x1240f38500814f))) (q (q (w 0x166221fc2b50566 0x22ea220c70f059e 0x23210dc21b043a 0x2072046c075006a) (w 0x19dc3df421d8f92 0x11b22a8c0ad0f72 0x21c41dc45998ba2 0x121445b45d18d82)) (q (w 0x19b438b46778676 0x3de327879f01ee 0x19b638d82cf0f61 0x1c6e3d9814f0dc1) (w 0x612429c9610f15 0x87439b485990ee 0x14544d0421d815a 0xcf432e48718666)))))))) (q (q (q (q (q (q (q (w 0x1f7433b87da867b 0xbd438c46778fc2 0x1bbc140828b0e2a 0xe4c1cc84ce8503) (w 0x6ec0d984a090eb 0x21dc12b81848377 0x2aa0c2c2550bd2 0x54c38f40ab891a)) (q (w 0x1e9c24287a484ab 0x21de32183b88bd3 0x174605689090ba1 0xf2c49987a90865) (w 0x34425684710772 0x1ec44d083010f0a 0x7403a80850dba 0x1d543db80ad00ca))) (q (q (w 0xa448387b90026 0x1ecc0408737004e 0x2161b385d080eb 0x1cdc05680bd0275) (w 0x3cc0428458817b 0x213c45c40bd817a 0x2f43d843cb8b36 0x1d404080650fa2)) (q (w 0x9e0138029120e 0x9c43087c503a5 0x43c3ab40278102 0x1942e8402980a6) (w 0x11741b380870f62 0x1d5a014c0270052 0x9c01483fd0d96 0x15c22c4029893a)))) (q (q (q (w 0x117404287b080af 0x15c3ab83fd010e 0x15e24e802700ca 0x1d63cd80ad0795) (w 0x2060a1847b084d 0x1c6439b806500ea 0x15c02987570232 0xa648880270052)) (q (w 0x65413686090b35 0x1e1427e822101a2 0x2ac11e80870a6a 0x1234476875707fa) (w 0x9c05680290f72 0x72013c9110e6e 0x7fc0c2402980f6 0x1b7443988a280a7))) (q (q (w 0x53c43986d080af 0x11e202bc057029a 0x11943d9407587aa 0x34409c867b01e6) (w 0x1c6c39e40858f36 0x1cf40fe8744810f 0x9433c40bd8e86 0xd1401b8364821f)) (q (w 0x46634e801c806f 0x132a0c2c18f043d 0x7ca0c7c363038e 0xbec38a41c785be) (w 0x8641ae826f0e2e 0x5bc0b886d30e32 0x1ca438f847b0286 0xbbc21e86ee82e3))))) (q (q (q (q (w 0x5c639481710502 0x109a0ffc98109b9 0x87e0a1814708fa 0x71e38c890d038e) (w 0x1eea17dc3030e91 0x1d821a2c6e70432 0xd8e0bd817f0aae 0xd963f485990f95)) (q (w 0x146c1e5c6a90a8d 0xb4c26881d5071a 0x170c351868309d2 0xf5616884370b36) (w 0x9a21e5c38d0795 0x88c3f588290262 0x166c304862304ee 0x414233443d85a2))) (q (q (w 0x199c11588fd0d76 0x166c2e1838d0796 0x10f404b839705a2 0x146c138850e88bb) (w 0xb4c26881d507aa 0x170c351868311b2 0xb4421b84110b36 0x9c62748097072e)) (q (w 0xe5c13883570ce1 0x12240d2850f04f2 0x166c31186a311b2 0x25c16884370822) (w 0x1464216427189d2 0x5c21842d38ca6 0x2841ba85b5076e 0xb4c2938949088e)))) (q (q (q (w 0x1d94318835506b2 0x194c32187f70f8e 0x23a435186830d0e 0x10dc208859f0d5e) (w 0x734274809705a2 0x77a169c6390f56 0xb4c193874f090a 0x25c35186830a16)) (q (w 0x167c27483cb071a 0x1d9410881890f56 0x1d220efc7f7042e 0x77c3bf845d060a) (w 0xf2c00e822b11fa 0x1f1c3b2827107aa 0x167c2cd85c30fee 0x25c16884370822))) (q (q (w 0x25e3d5880309d2 0x167c04b843d05f5 0x1a2c1af40978f56 0xa9617e82a483bf) (w 0x113a169c6b7132d 0x198407f8779013a 0x17c1c742fb8d0e 0xd561cc885080bf)) (q (w 0x3043bc82ad04d1 0x1df21acc59b0c12 0x26c17f42a5854a 0xadc15a81eb0106) (w 0xfbc064839483d7 0x10dc12481f285ff 0x1a12083c38d020e 0x2b43bc81f3055a)))))) (q (q (q (q (q (w 0xc043b640ad8612 0xd9c15742f585ea 0x115c1f284590613 0xe5629c843686eb) (w 0x1cba1ccc53705ad 0x53c1ae43b7895a 0xc3c28943d58432 0x121420e44318ade)) (q (w 0x10f620a8252883b 0xccc22ec9070549 0xe7c031876a88cf 0x1ac3c4406387a6) (w 0x14d415243d38db2 0xf94241851f095b 0x1ae035895e8a17 0xcfc3158571076d))) (q (q (w 0x8540e782c50bea 0x55434a891506da 0x1f041ca87ba839f 0x1cdc3e482e0858b) (w 0xbc219fc80705c3 0x3c2178c479078a 0x63e0c784cb038a 0xf24289830f1085)) (q (w 0x554346868b097a 0xcf6000833c876f 0x1b420b0c29d02c1 0x1bc21e4c6d5029a) (w 0x55e1e48157029e 0xbfa15fc105057d 0x22dc3d242ff81fe 0x8ac13b843e8793)))) (q (q (q (w 0x229c15244bd836a 0x8e611c82a48a1f 0xa9228dc5310549 0x14cc152451f8a5e) (w 0x123624682a48a5f 0xc5a249c5170925 0x554188431782aa 0x14c62a682a48623)) (q (w 0x15ca299c5530549 0x5542b7453582aa 0xfde1fb82a48a8f 0x10021fdc3fb0549) (w 0x145c20144018a2e 0xff61fe82a48807 0x1432288c1550a21 0x5542c5450d82aa))) (q (q (w 0x154e0aa85868a9b 0xa922b7c1550b11 0x554189454f8a9e 0x144e0aa85128627) (w 0x24022b8c1550cad 0x145c24845738a2e 0x161e49682a48923 0xa922c4c1550d09)) (q (w 0x26a4152458b9282 0x167e0aa86688b33 0xa922a1c5430549 0x145c2af45d18c36) (w 0x17d641682a48abf 0x166a30dc1550d19 0x55434a459b82aa 0x195e0aa86ae8c73))))) (q (q (q (q (w 0x1b02334c1550d0d 0x5542b6467182aa 0x19e636382a48adb 0xc2342c1550ef1) (w 0x5544ab403182aa 0x187e30f82a48d0f 0x20d22eec5170bb9 0x5540dc468d8a2e)) (q (w 0x145628a82a48373 0xa9204cc5170131 0x1b2415245ef8bde 0x2960aa80a48d2b) (w 0x208a357c96b0549 0x5541be46c182aa 0xeb61d682a486fb 0xa92320c6410549))) (q (q (w 0x55441446c78f02 0x1b3e0aa86ce8d93 0x207231dc1550c75 0x219c15246e782aa) (w 0xb8e17182a48ddf 0xa922a4c1550a91 0x215415246bf8d7e 0x2c60aa80b08e37)) (q (w 0x16fa353c1550d4d 0x5542c745bf82aa 0x13de28b84f68b1f 0xa9238fc9390549) (w 0x145c468423d847a 0x1dae0aa88628e5f 0xa920fcc15503f1 0x55431442e985d2)))) (q (q (q (w 0xa940aa80fa8c53 0x8601082a481f7 0x22720b5c15502d5 0x261c152476d82aa) (w 0x5160aa81448ef3 0xa9218ec1550639 0x5540714297852e 0xec60aa83b081c7)) (q (w 0x48a2ecc1550bb1 0x554133412382aa 0x1ba60aa86e884cf 0xea2310c1550c41) (w 0x55400a43a982aa 0x1df648982a4802b 0x1912070c15501c1 0x55410a464582aa))) (q (q (w 0x1e060aa88ca842b 0xa923d4c5170f5d 0x145c39342138426 0xb9628b82e48e4f) (w 0x2ca1a8c15506a1 0x5541bb40b38a2e 0x145e3ef82a486ef 0xa9220dc41b0549)) (q (w 0x216415244bb8976 0x1f160aa881e8f5f 0x108a0f9c15503e5 0x5543b8442382aa) (w 0x1bf60aa86fc8ee3 0xa923e3c8710549 0x2ac15240a7814e 0x9e01382a48157))))))) (q (q (q (q (q (q (w 0x9c21b2c15506c9 0x5540e3427182aa 0x14e02982a4838f 0xa921e5c1550795) (w 0x5541ac418b8316 0xbee0aa82fa86b3 0xa92083c155020d 0x55421847c991ee)) (q (w 0xa964b682a482ab 0xc52218c6330db9 0x16c416682b103ce 0x188c13c827704c6) (w 0x12142ab42b18b86 0x1f7e13d81f28aaf 0x51202dc05b0241 0x121441b41218a5a))) (q (q (w 0x12dc22d46718ce2 0x1e1411582e488b7 0x2076115858885cb 0x1b9a40fc06f027d) (w 0x14a436c48238592 0x20b644886389053 0x20a43c64835846a 0x50c23d878c9053)) (q (w 0x210e1f2851e906f 0x7ca428c0f30d09 0x2484289485585a2 0x4840a2868b04ea) (w 0x59c1e282190c36 0x11ec23b86d90f0a 0x210641b89831082 0x1cd242cc5370a8d)))) (q (q (q (w 0x7ca431c6cd1042 0x7cc3cd4867859e 0x151c413831290e3 0xd4078482784fa) (w 0x9543da40f18536 0x1af436c42558e02 0x20dc42085290e2a 0x4bc44487830f1a)) (q (w 0xebc0f5850c8537 0x3d416a88b900da 0x1e3442788410e2a 0x195c2cd88d90c1e) (w 0x1e1c3a887990d46 0x1e320f5c783106e 0x7ac1718515123a 0x17d425a80cf099a))) (q (q (w 0xa6c199833b0f22 0xa6e1ab83cc83d7 0xc4a1abc69b0c71 0x188c18843af84fa) (w 0xb143df43118b36 0xb7c48c87c0858b 0x1db42c18376879b 0x160e11583ed0b1e)) (q (w 0x1af60ec889f0cad 0x14323b6c4e90ce1 0x226429a487d878a 0x4142094535885e) (w 0xfdc19844138cf6 0x43c1cf84930962 0x221601284b311d6 0x51215cc2b90cd1))))) (q (q (q (q (w 0x83433585510496 0x170417e820b038e 0x154630d868b0cd2 0x7243d6876d0f4d) (w 0x71c2a888d50cd6 0x4e4129801d05fa 0x17041e2814302ce 0x10541fb847b0cd2)) (q (w 0x43c1cf888112ee 0x23ac01580d70176 0x2a406d8025005a 0x1a2c28941c787f2) (w 0x25dc40a861b096e 0x1d0c08783c507b2 0x36c06b81c70e92 0xac44283f90152))) (q (q (w 0xfe405480db005a 0x10540728578838f 0x71c23b888108f6 0xf8a072c3f901ae) (w 0x3940878401065a 0x36c0168025073e 0x7820e3c3f90152 0x13240c6819f05fa)) (q (w 0xcb40e3801d0aee 0x9447584010ae6 0xfe405480db005a 0xd141ae85a6833f) (w 0x134a0e3c7bb100a 0x83410581c909d2 0xac32b8681034a 0x71c3f783c5004a)))) (q (q (q (w 0xd8446d81d3003a 0xfdc0298331109a 0x39447580d7033e 0xf0c1b3810f073e) (w 0x2a406d8025005a 0x108c371419f87f2 0x194c21787b50fda 0xf9405d81d30cd2)) (q (w 0x2a406d810f078a 0x67e072819f07f2 0x6961e682df0f35 0x1fba0cfc31b033d) (w 0x1f9c242894904a6 0xfdc32b86810fd2 0x23ac0cf884d082a 0xd9c087839f01ca))) (q (q (w 0x36c012802d0786 0xac44283f90152 0xfe405480db005a 0x12dc25c852a81cb) (w 0x144c21784490736 0x1a2c32986610a22 0x1cf440a861b0cd2 0xf943a087390e86)) (q (w 0x59c1798612833f 0x213c05d847b0286 0x1ecc21186e0838f 0x11ec0e387e10286) (w 0xb4015845d124a 0x19a4329842f0b36 0x43c1e2819f07ca 0xe3c015845d12ee)))))) (q (q (q (q (q (w 0x141e18367065e 0x105406d802d004a 0x100c1ff832d080a 0x35c06e80e50152) (w 0x43a0cfc0bb07f2 0xfe406d819f07c6 0x3941ff832f065a 0xa54078419f8152)) (q (w 0x23fc28640f182ba 0x77c224415d8d26 0x10e40ae86610c36 0x1f0c3f2881b0a6a) (w 0x1f5c32587ed0fce 0x2ec2bf805301e2 0x133420a8417080a 0xcbc1c7802b08ba))) (q (q (w 0xf0c1b3800507fe 0x43c1e28025005a 0x100c06b819f0fea 0xfe405480db01ca) (w 0x40c48740f187ca 0x1124227843908c2 0x13543298661085e 0x1d6c3e187e50fde)) (q (w 0x249405d87d70fda 0xe3c22e873f01e2 0x141f283c306ce 0x94016802b0026) (w 0x1014197832d0806 0x67c3fa83ff082a 0x2a406d80d701ca 0x104c3d6402587f2)))) (q (q (q (w 0x9f4056402b8fc6 0x961818024805b 0xfd2054c5fd099d 0xae420380a10b92) (w 0x10c037833b0c8a 0x1dca050c5710d0a 0x1af40f986e70822 0x206433540d7886e)) (q (w 0x3960a480d101c6 0xc52078c3030e7d 0x75a087c737102a 0x57616887eb097a) (w 0x21620cfc3050edd 0x34415c41c7896a 0xc7c0cf873903af 0xc043c3419f8646))) (q (q (w 0x14520cfc76f033e 0x123419686790042 0x11740d4801c8043 0x77e1fd84ba8353) (w 0xe2c1e088810256 0xffa095c1bf0302 0x4ac00586c70042 0x81c10486bf0742)) (q (w 0x6b42fa845d05fa 0x861fc81a9091a 0xe84095c8390661 0x15e20d4c021091a) (w 0x6b60d4854f0d5e 0xbc0c083870759 0x140c0c684a90996 0x1afc287802f891a))))) (q (q (q (q (w 0x6a419680210742 0x11da0c0c1ad091a 0x6fe1c581ad8776 0xe8435f81810016) (w 0xbb20c0c48d0042 0xc6415d83bb128a 0x1644128847708f6 0x19e40c084fb0a66)) (q (w 0x123428786bf0352 0x14cc4d641818042 0xf84198898302e6 0x11dc23d825106b6) (w 0x60c0ed868682e7 0xcc4299871f07f6 0xb040b983490686 0x5ce01084f90302))) (q (q (w 0x13e40b986790255 0xa62095c021091a 0x16640b9c4771102 0x5ca095c48d0256) (w 0x6b44b94173891a 0x123430f8173065e 0xcbc34a40218042 0x60401084d90256)) (q (w 0x5cc359802082e7 0x4ac195869482e7 0x5cc0c0802109b2 0x1b4081813a8043) (w 0xddc0a085888257 0x4e440c83128283 0x8640a7814482e7 0xe0c127883e8303)))) (q (q (q (w 0x1d3408e418381f2 0x24fc23b411d88b2 0x1b740a587368353 0x1bb20abc1570df6) (w 0x54c1d441ad9306 0x71e0e3851a82a7 0x113c02186ab0c4d 0x10d4358863b0892)) (q (w 0x76e0cf83ed0872 0x5e40bf896f0ebd 0xe9c0cc85b483c3 0x67c068898f04da) (w 0x93e22388468413 0x1cc20a9c27b02a5 0x172c00a425191d2 0x19540338623109e))) (q (q (w 0x560cf8235068e 0x16ba11ac19f0cdd 0x67c0014295833e 0xa660cf85b48007) (w 0xd7a15dc19f0b6d 0x67c31542c1833e 0xbf60cf832885bf 0x1792182c19f0c5d)) (q (w 0x67c3184319833e 0xc8e0cf85a8863f 0x11d2194c19f0b59 0x67c436432b833e) (w 0xd160cf86c2865b 0xca1a3c19f10d5 0x67c4224033833e 0xd7e0cf85cc86b7))))))))) (q (q (q (q (q (q (q (q (w 0x235a085c19f0215 0x67c2ec4377833e 0xe2e0cf8584870f 0xf3a1c7c19f0aa9) (w 0x67c305439b833e 0x1c60cf8070873f 0x9c2143c19f050d 0x67c0e74271833e)) (q (w 0x2860cf80a0839f 0x5207bc12f01ed 0x3d435340158296 0x1e6c2c787848297) (w 0xe9e106819f8dce 0x86431943ad8416 0x166c31186e70626 0x1a240a8885a8777))) (q (q (w 0xeec162417782ee 0x341d38202858b 0x5d4162877702c2 0x11ec0d2809109fe) (w 0xfdc2b9849304a6 0x15444083d108a6 0x16ac1fc83bf0016 0x3cc1c2800500fe)) (q (w 0x87c027811b00b2 0x13e088811505ee 0x15cc2bb81af0759 0x164079800b0702) (w 0x24608d8111034a 0x24604883f70835 0x1e0c3cc82a90db1 0x122a0b0c7930f0a)))) (q (q (q (w 0x5840bac0d11126 0x213422983e5043a 0xf1438983330122 0x1fc2d583f9077e) (w 0x87c0798385000a 0x46c08881a5022a 0x2cc2c5409185ee 0x204c04882c7074a)) (q (w 0x2461c2807f077e 0x634153803d02ed 0x23ec2c9833f05da 0xefc40985a1109a) (w 0xcbc21e403d81b6 0x216c39f403d807a 0xccc01e845282c3 0x3cc1c2807f0e26))) (q (q (w 0x87c002800b0236 0x13c088811505ee 0x1e3201ec3f90122 0x7cc39b417783ae) (w 0x114c1f28177100e 0x13c048803d034a 0xfe41c287130666 0x45417b821f0236)) (q (w 0x5440b0403d8222 0x15404580eb1112 0x26b420b8257030a 0x15dc28184530b22) (w 0x168410582a103ea 0x1afc253839d074a 0x87c01e86b709c2 0xefc389833305ee))))) (q (q (q (q (w 0x3cc1c2807f0b56 0x36c08d811100b2 0xfe4002800b022a 0x200a002c38508b2) (w 0x1e4c3dd87a71012 0x1400e400b900a 0x1441d899c800b 0xf63a68005030e)) (q (w 0x1b6a027c3f90f31 0x1ac36e40598302 0x210a035c7b90e6e 0x1fe0e888470a6e) (w 0xad2045c3710bc1 0x1a12048c2b30092 0xc5206dc6c904c6 0x11428040eb8c1a))) (q (q (w 0x46e0338346822b 0xf20a8c3230b61 0x1b1a0b0c83f0706 0xbac0964177891a) (w 0xfe441b406180c2 0xcec43b8668825b 0x61e060889a830b 0xeba0d7c04500e1)) (q (w 0xc4a0ebc8fd10d2 0x7d62a58283049a 0x80e3d981050f35 0x154a05cc0b90661) (w 0x5c4395421d8a6e 0x2d4030800e82e3 0x24c0e0803e801f 0x25542c7403f811e)))) (q (q (q (w 0x23e04b880a80c3 0x24e2c7830d1039 0x51a04bc2170b61 0x17da0a3c15710e6) (w 0x18dc1bc41c18532 0x1bc1a2421f852a 0x95e07f8684849b 0x29600c801b0149)) (q (w 0xa0e024804b0429 0x19ca14ac22b04d9 0xb443ef42a7860a 0xad6110850a8553) (w 0x65423342c58572 0xaec235829a85d7 0xa642f8429b9266 0x1e7a17bc19d05db))) (q (q (w 0x1f5a182c22b07da 0xc2c25e430d9056 0x1e021bcc635065f 0x17b4194806d0202) (w 0x18d4136827f033a 0x9fe2cd86090456 0xa5205bc29d016d 0xde41c7429581a2)) (q (w 0x1f2c3d0878d01a2 0x183c3da875b0fca 0xa762cd86090cae 0x1b021bcc0d11149) (w 0xf543cf43818a6e 0xe1639e87e30dc2 0x183c30d861902b9 0x15743d6415d8cae)))))) (q (q (q (q (q (w 0xd021cec7e30f32 0x6c1a983418652 0x1c521d2c8350572 0xc3424543a79082) (w 0xeb633485c10f1a 0x392004c00909f9 0x1e2c38e87e104fa 0xf3616880d681cb)) (q (w 0x1e3c3a887830f26 0xf2c13843cf8f0a 0x3440f5878887c3 0xc4c10c843083d7) (w 0x223c2714313862a 0xc442b0826a862b 0x1ed4325832905a2 0x1e0440f806d0eb6))) (q (q (w 0x1824082883701a2 0x6dc45482ff0b36 0xca633486530b82 0x1bbc35f83a101a9) (w 0xafc35382210392 0x9f442b80ac81ab 0x14a436d43e38f16 0xfee068879687eb)) (q (w 0x1c54294852d01c5 0x21cc37f43ff87a6 0x1e2440487d48803 0x100e3d8879d0fa6) (w 0x1eac12582ef0f59 0x104e43980ae85df 0x1a3a190c3210781 0xa6407085ff059a)))) (q (q (q (w 0x34405640e18646 0x1a4123835e882f 0x15c4342858900ce 0x8e4320406983e6) (w 0x3dc0d281728473 0x91e068876a82e7 0x9bc03682170715 0x226c16680cd0ee2)) (q (w 0x1f943f6822b03ae 0x1f2c3c6864b0eb6 0x1f5c1fc87a1020a 0x3444c1861283af) (w 0x19a40c085c10db6 0xffa20dc7830496 0x188c211c0d11082 0x106c2cd87710ed6))) (q (q (w 0x1b8220dc1d707f2 0x18d40c086150a52 0x18241fc878b04fa 0x106c3cf87e10b36) (w 0xfe41d641d783ae 0x8fc08d867a875b 0x16c42f1869f109e 0x9e449d411b8456)) (q (w 0x3ac16682cb0236 0x8ac082849d0432 0x1ca4439812081d7 0x46e3d5821906fa) (w 0x1bac294807d1275 0x1e5c082822b0236 0x10e41a0411b8f56 0x40c07f8433003e))))) (q (q (q (q (w 0x122c06886cd03ba 0x174c300889707da 0x127410c83170c32 0x3da090c7530756) (w 0xccc1f681750f2a 0x1b6c1ec807b0782 0x1e0c125801d0242 0x75c1fc83ad0236)) (q (w 0xb3c2ae83a68237 0x4862cd83bb109e 0xc840ba852901d9 0x1ec42e833307da) (w 0x41409083d9003a 0xeb41fc81d70236 0x180442b863481db 0x1e2c10c83170c32))) (q (q (w 0x1b844c180e48237 0x1f843c5827d0236 0xfe41d680ed0f3e 0x20dc068809281cb) (w 0x3943d0830d07f2 0x1b6c29486f881db 0x21c45086fe8237 0x46c0828092810f)) (q (w 0x486068814d029e 0x1e7c3f0827d1039 0xfe441b80d10242 0x942072c0e501da) (w 0x157449d85d50ad2 0xbd43c2822b06f2 0x3b63cd82030f66 0x4860a1847b0f69)))) (q (q (q (w 0x39607287bf01da 0xd1c16682cb012d 0x192c3c681f3028a 0x1dac036875b0fca) (w 0x25e1fc87a10ee2 0x25c3c482470f39 0x1b8204bc7d707f2 0x33417640ed9306)) (q (w 0xbec225858909c6 0xebc1b68211042e 0x1e0c12587a704de 0x182431187a30f56) (w 0xd8c2cd884f0256 0x1daa095c1b70d02 0x188c09587710846 0x3b4107412b8b36))) (q (q (w 0x1f843c5827d0302 0xfe42cd8623025e 0x14a436f40ed812e 0x4ac1ed86fd0302) (w 0x25c01083f901da 0x25e072849d025e 0x3b607280210f41 0x4ae07280210fd9)) (q (w 0x3941fc80210c95 0x1df441281c683af 0x24ec0ca85d70442 0x1e3406884290aba) (w 0x4ac0eb8105091a 0xfe4072802101da 0xbec225898e81db 0x85c36d805506ce))))))) (q (q (q (q (q (q (w 0x60400e86090422 0x1e842cd826f03e6 0x1d4c3d587830496 0xfe404b80e50f46) (w 0x4ae1238796812f 0x25c1fc82470f19 0xb3c0648386838f 0x21043c987150ed6)) (q (w 0xa14144878f0ea2 0x1c520ebc10504fa 0x75c123884110ce 0x3b404b81c70256) (w 0xf8c3f0409787f2 0x25e1fc80970f3e 0x1ecc17a82470f09 0x25e04b80ed8f36))) (q (q (w 0x1f22043c0870fad 0x1b343778195000e 0x166c2c486090442 0x394010848d0c96) (w 0x1e04b883701a2 0x199c23481930e9d 0xa6415d84090ce6 0x207c290832900da)) (q (w 0x1fa41b282ff0f02 0x1f2c3d0830d0eb6 0x20dc0688081023e 0x1984329859b109e) (w 0x4bc0db86810cd2 0x150c0b6412b90c2 0x39424e812a838f 0x21c04b83f9000e)))) (q (q (q (w 0x25c0a6812f0102 0x205c05c818e800f 0x1de2043c48d0efa 0x2e624689270472) (w 0xadc10882230229 0xb444258489057e 0x186409f80b90fde 0x180c30085c10c1e)) (q (w 0x6540d086cd0c0e 0x1ff434e80870eba 0x1f94325801d0dae 0x1fb43eb81d3061a) (w 0x8424687470f42 0x4bc0408143099a 0x20dc068800701ca 0x12b205cc09707f2))) (q (q (w 0xdcc1f282150906 0x1984038846f039a 0x8a436680190cd2 0x166c2c486090442) (w 0x1d6c32587e90f02 0x53c3d087d7061a 0xfa095c83701a2 0x1fd4031834300be)) (q (w 0x15403d880d0782 0x2040a1805707b2 0xfe405c812b025e 0x39404b80070756) (w 0x1e04b8121003a 0xfe1ae826f0f31 0x7ca02bc6090b35 0x23a419785e30596))))) (q (q (q (q (w 0x6dc10882170b86 0x1e5c115838f0b36 0x202a02fc7f70eca 0x18e3fb879702ba) (w 0xb3416582170629 0x1b4037838a812f 0xe3c2b88211042e 0x1fdc3b287970173)) (q (w 0x4ae06880b881cb 0x1d6c3f283f90f1a 0xf20a6c7cb0f42 0xe0c00e818f8aea) (w 0x7362ba801c8343 0x1ed400381a10299 0x75e0d281f2829b 0x1eac02f857f00c5))) (q (q (w 0x14a4296405f8fa6 0x1c5416783bb03e6 0x77629486d280c7 0x14a4008c0af0021) (w 0x42e116810a815f 0x1a142b88589023e 0x168c36d80af03ae 0x1e743c1824b01a2)) (q (w 0x18a107c4450ea6 0x34401642399082 0x17c1078239047f 0x1c26683f9093a) (w 0x63402e405f829a 0x117440b84a9005e 0x2fc051837f0356 0xbe180848d047a)))) (q (q (q (w 0x161c1fb80ab02ed 0x11dc1b0833480bb 0x2ae24689230662 0x24fc0f984ef0349) (w 0x1e7412585a30db6 0x1c5407a8684817f 0x8e413e81f28473 0x210211cc0e5034a)) (q (w 0x2fc0728239005a 0xfe40f5805d0156 0xb60a6800700be 0x225c36682eb0865) (w 0xf6c20186190c02 0x17441f2802d0f12 0xfe40f5805d0156 0xb6003814d00be))) (q (q (w 0x116408e82a11369 0x141c1847b134e 0x1c0d0802c80bf 0x2fe0f186fa805b) (w 0x15c407e806f04fd 0xbd43c280d10d0a 0x1efc3cd8755093a 0x47601680e58f62)) (q (w 0x1d5a11cc02d05e9 0x743e385450f7a 0x17441f283fd0572 0x1e1402e80d10156) (w 0x53408e848d0472 0x1d5a055c02d000e 0xe0c002874d039a 0xb6003802d0156)))))) (q (q (q (q (q (w 0x20dc32580d11039 0xb43d083f90157 0x53601a867c823b 0xbc0d58923010d) (w 0x1ef4424402f891a 0xf9415c8333060e 0x1d7401781eb02ee 0x50c00386cb0bde)) (q (w 0xb409784270e8e 0xb4a017c11d091a 0x12340178383031e 0xb44308007023a) (w 0x1ca411586c4805b 0xeba017c7ab0f2e 0x2ac3d04087812e 0x2ae115898e812f))) (q (q (w 0xfe43d0878d0c96 0x38a08ec6390b7a 0x186407a82cf01b6 0x33409e40e38c36) (w 0x1e343258416827b 0x1e8411f878c82ef 0x15220c7c3f90fda 0xaec01986a9097e)) (q (w 0xab43c0881f00da 0x170430d86ad059a 0x162411182290cd2 0x179c19e819c8067) (w 0x85c1c685b10c92 0x19a432983110422 0x6ac16880328357 0x16242de82230d9a)))) (q (q (q (w 0x1d6c3f2864b0c72 0x1e843e5883701a2 0x111424e83f9031e 0xce3f6811d000e) (w 0x120c28b83670151 0x654259884d0786 0x9ac1a4880d00ee 0x8842de86810eba)) (q (w 0x162431c81b70bde 0x1fa441b80d10c96 0xfe40c7842703a6 0x4740168033000a) (w 0x1a12019c12f000e 0x1ed203bc571049a 0x38c1e940338066 0x14b448688b90a52))) (q (q (w 0x19a40f985c10496 0x1e72054c3f90066 0x15c434287530216 0x34408f881d0b12) (w 0x83c017407d80fa 0xcc1fc859b0b86 0x1c84095402f800e 0x19b416780630e22)) (q (w 0xcc1fc80a9005e 0x21040b3807c805f 0x1c222847b005e 0x22e2017c3f90066) (w 0x1b6a031c71507fe 0xfe412581810352 0x243420b407d8066 0x186c30c806301c6))))) (q (q (q (q (w 0xe3a031c6690b82 0x1fdc3b283bb0616 0xf6c296827d0a52 0x1f40318841082e) (w 0xbc1fc80330a86 0x41194063805a 0x179c2fd84e3033a 0x96c16e82170b62)) (q (w 0x1eb413783af04ce 0x1d4c3d587830496 0x16f4017849d0f46 0xfe430d86190c72) (w 0x26c1c3400180c6 0x19ac3c78751048a 0x6d407a80e30d8a 0x6940f986e7121a))) (q (q (w 0x166c2e186690b82 0x210411f808e805f 0x18640058001005e 0xcc01680630c36) (w 0x344212400187f2 0x4072400b8f0a 0x68c09180be80c7 0x5a40e3407d81ea)) (q (w 0x2a449a86dc8153 0x1e143cd807d0e32 0x1c6407a848a80fb 0x64c3bd40a98f36) (w 0x1dc079867508b2 0x1f0406880778d0a 0x1704340806300fa 0x1ec43c28669036e)))) (q (q (q (w 0x43aa879b0f76 0xcc0168007093a 0x2bc02c400187f2 0xfe401987ab0496) (w 0x18641ec831280b3 0x1c5430d8477059e 0x21cc48640639082 0x34407180ad0a5a)) (q (w 0xfe4000805900c6 0xbc3c940598066 0x16401987831082 0x1eb2017c3f9005a) (w 0x38c3d587a7072a 0xbba031c171034a 0xbc03180330826 0x18e016805907f2))) (q (q (w 0x2b403ec27d011d 0x16401780d100c6 0x27c0384063805a 0x162400c80af8086) (w 0x99c2b8868500d2 0x3441d587a30ea6 0xbc068807d015a 0x4016805900c6)) (q (w 0x21cc3358718805f 0x19a400580d10b82 0x1e143cd822b0066 0x1ff2005c3f9005e) (w 0xd9c3ab89490906 0x3cc05484590bde 0x1a1400e86830b82 0x84c3e086a30cd2)))))))) (q (q (q (q (q (q (q (w 0x1eec3c2800b01a2 0x1c0008005005e 0x21841fc8033005a 0x11f40ab40018066) (w 0x1f5a003c14310e6 0xb3c0a5400b86ca 0xce07986a6805f 0xc2202cc86f0039)) (q (w 0x3cc1ba406387ca 0x2fe1fc879680d3 0x4141ad87d90b61 0x84410b811481cb) (w 0x171413783b10a7a 0x1fb43b883f90f1a 0x1ab43eb830d0fca 0x1e8426680010c36))) (q (q (w 0xd6c036813a8217 0x7cc16585b1068e 0xcbc1088217019a 0xfe43cb838f0172) (w 0x1eac3b287f70fa6 0x166c2e186690b82 0x7241d880be8247 0x48c1c184e50956)) (q (w 0x48e26684910f56 0x5820a5c0f308c9 0x6120abc50d078a 0xf941b382b9026e) (w 0xcec079845708b2 0x139c1cf850c82c3 0x14ec1648595071a 0x9bc1d785370a7a)))) (q (q (q (w 0x74180878d0b8a 0x12dc3f2875b0f96 0x186408581230fce 0x430d86ad0d16) (w 0x136c2738156831f 0x12dc345818f0706 0x124409187e70c36 0x1c2085c10b0002)) (q (w 0xf0c020836705f6 0x10603283ab11be 0xbec19183eb0631 0x22c29083370e9e) (w 0x19843e5800b0ca2 0x1d6c3f487d70cd2 0x192c0c0400b8fca 0x2c00e80410602))) (q (q (w 0x1dc422d8333003e 0x1d6c3f687e7116e 0x1f5c18687e90f42 0x1a0431c89150ec6) (w 0x2e000810b036e 0x8ac137827d010d 0x18643f8875f0f22 0x10631c85bd0c36)) (q (w 0x74180848b0f19 0x1d8c3f487a100d2 0x170434d86810016 0x42c3348639036e) (w 0xc043cb400b8002 0xd6c2d8406982ba 0x209c180878c810f 0x14e425b82d1003a))))) (q (q (q (q (w 0x1e843f687e70fde 0x1342005c00b0002 0x1f82085c1cb09e2 0xe1c079810508ae) (w 0x148c1f2822f044e 0x1a6c3b287f70d82 0x7bc26841238c72 0x25d428841578396)) (q (w 0xb24185859309ce 0x1b9c19780be831f 0x1a2c3d587f7031e 0x13342cd85c30c36) (w 0x1bac4c18728817f 0x1eac05f81810752 0xa6205fc61b0c32 0x4ec10a8017008e))) (q (q (w 0x8bc15682ab0d0a 0x16e40c486a910f6 0x19a42e082cb059a 0x1f82023c6390d36) (w 0xabc15e83670956 0x8bc28e8411070e 0x1aa4385887b03ea 0x924375838d0a52)) (q (w 0x11c37381230432 0x18643b287f70376 0x245433486610c36 0x48e24286390d36) (w 0x7cc0a28217008d 0x2fc40184850246 0x1eac40581b70d02 0x43fb87650ffe)))) (q (q (q (w 0x21cc38240478016 0x7c41aa40bf8e46 0xa2418588650a26 0x16fa091c4b7050a) (w 0xb24091818f91f2 0x1e8c30d86ad0d16 0x43d280470ea6 0x8641fa4193899a)) (q (w 0x6760f986e70c2e 0xc2c43284ed0bf1 0x1a2c13e82850512 0x6743a987a30c36) (w 0x116c1e4801f031e 0xb240c987a70bd2 0x11c00587a5033a 0x18e448a861b0d5a))) (q (q (w 0x48c382418f8002 0x64e14587030de6 0x48a0d1c8730e45 0x68c43987110e42) (w 0x1b920c9c4cd0326 0x1c8c0c081a39306 0x164429b88c08353 0xb2430d86ad0352)) (q (w 0x1a2c1678193059e 0x45445c41938c36 0x45633485c1005e 0xa020d4c4e710f9) (w 0x84436881151306 0xa2c14287030432 0x8640ee41ab8512 0x5c11781c0838f)))))) (q (q (q (q (q (w 0x1b140bd81e7008a 0x1704017866b1172 0x7362cd85c30cd2 0x6ac0e68873038d) (w 0x13340c981f30dce 0x63c0058001008e 0x165c11a83988327 0x21940c484e709d6)) (q (w 0x1c1c38186f30e0a 0x66e00f819a8357 0x116c0eec5df116e 0x1c943888721090a) (w 0x9f431c89151186 0xc2c0d588730512 0x186c345828b0512 0xb3416582cf0592))) (q (q (w 0x177c0cd849e8357 0x12dc10b845b090a 0x230c39287110e42 0x11dc0d485968337) (w 0x68c25b88c10a6e 0x1a2c055819b0302 0x24542de861b0d5a 0xb2c16782c90c72)) (q (w 0x2ae0d58145059a 0x121422d815703b9 0x1c1c38186f30e0a 0x65422d87f082af) (w 0x8bc00e820b070e 0x7340bd81c900ca 0x3d401788b90d8a 0x245433485c1038e)))) (q (q (q (w 0xa142cd85c30c72 0x1b9c10681f30512 0x68e1fc88408337 0xa2c14481570336) (w 0x7cc37383af050a 0x2c0c781930156 0x245430d8619008e 0x40db86810c72)) (q (w 0x48c0c081ac8157 0x200430d868b034a 0x48e26687670ff2 0x2c09183af009d) (w 0x430d8619008e 0xa242fc404f8156 0x7c3b387f904fa 0x48e3d682cd0596))) (q (q (w 0x55e43a84eb0a19 0xe342078353063d 0x48c0a284f71182 0x1eb430d86ad0596) (w 0x22dc22d87670ff2 0x24544008805090a 0x8442fc41238c72 0x1b9c1d782850512)) (q (w 0x7c0ab812303e6 0x2014242845b116e 0x1fe43b384d7009e 0x245434080ab1002) (w 0x18e40db86190d16 0x7e02380010c36 0x743fb84cd00d1 0xd4424f40478f56))))) (q (q (q (q (w 0x1d3c29f831f0972 0x121435e8437020e 0x6d4023880309d2 0x7cc46c883d0d06) (w 0x1eac16886a306ba 0x11e3fb87650ffe 0x13cc27a82350311 0x151c1a5825b0512)) (q (w 0x186c25b86190d5a 0x1e8c3a987a505ae 0x68c0b8404f8a72 0x7cc13e857f039a) (w 0x13a41ae804705a2 0x14e430d86b90aa6 0x2c023804f05a2 0xb92005c01f0002))) (q (q (w 0x1164101401f87f2 0x89c1c3404781e6 0x13e34286c90136 0x80c023806308ad) (w 0x164c3e0406381e6 0x1e6a055c4e700d3 0x1a0431c869b00c6 0x2c3da4063836e)) (q (w 0xc040688784820f 0x1ec2091c685003a 0x1c641c184ef1162 0x48c10180f5008e) (w 0x12dc3cd850d078a 0x186c34587b90f7e 0x11e00581070002 0x115c2c684150abd)))) (q (q (q (w 0x1372083c0f30406 0x2ac16486a70392 0x124402384e7020e 0x400587c10f36) (w 0x19c41068058808f 0x6ec2a3405990ca 0x16341648537009e 0x19402c84e700d2)) (q (w 0x12840ca80630276 0x2454023891f0f76 0x12dc34586ad0b82 0x1f0430d86690c72) (w 0x1efc3cd87b70eaa 0x11e000800b0f72 0x14e42a982ad0249 0xbc4147405981e6))) (q (q (w 0x1bec115822702ca 0x13d41f282870d2e 0x1c6402c845709e6 0x1d54079820301ea) (w 0x1a2c29c879b0f6e 0x1a6c30d86b90d5a 0x11ea02cc7b50c72 0x2ae38c806982ca)) (q (w 0x1ae43cd87b30062 0x166c2e186610c36 0x78a018c6690f6a 0x48e3d881078476) (w 0x48c07c83d100a1 0x37c03286fb0062 0x1ed402c86850276 0x1ee424882d71182))))))) (q (q (q (q (w 0x1efc02385390afe 0x19a42e0861b0d5a 0x14e400f80010016 0x2c3cd87bf008e) (w 0x185c008400b8002 0x1642008c7ab10e6 0x674164859304ca 0x3dc00887a0803f)) (q (w 0xfe442940119332 0x3940cb885e8063 0x7b416582ad019a 0x9bc13e83af015a) (w 0x186c30c81050eb2 0x1f6c01886390b7a 0x5b2018c1050fc2 0xc4008404782d2))) (q (q (w 0x7c3d040118002 0x1e9430d868b0d5a 0x7e00087ab0f5a 0x740c083010a59) (w 0x11ec02381670dd6 0x1ca422b83f70fda 0x1c52018c0f501e6 0x210202cc90d082e)) (q (w 0xfe402c8177047e 0x4400f803101ea 0x4dc05040118016 0x1d4198401f830a) (w 0x85c108838a8063 0xac203ac38f00da 0x166c0c08067068e 0x34434240ad8d0a)))) (q (q (q (w 0x1c1429486e4819b 0x19c07040df8fce 0x30405680de81c3 0x1a143f8875f0f22) (w 0x2b633485c10276 0x20a2060c0d10f05 0x3243c7875101c2 0x3041fd88890916)) (q (w 0x5c30d8619025e 0x1a1433485c10276 0x7ca008c01107f2 0xfe4060c79701b6) (w 0x1eac16887e1020a 0x6641af40df8022 0x122c366898f0206 0x1e943cf87830496))) (q (w 0x8c2070c00b0002 0x1a1436486a70192 0x202414488530f1e 0x384168803f0fd6) (w 0x17042de825b07f2 0x186c33486390c32 0x442bf800b01be 0x7f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019714067316767),(1,1805962143481282566),(2,14698537099),(3,8301967183855884673057),(4,69823804938906642385535142),(5,9150449853950691901471),(6,98967590600843),(7,626452067739111748440538898577),(8,74960485203569018073776159),(10,156546505979496175667890609727859991953425),(14,174),(15,2312449737668129076844484677066779),(16,1058472921126355058),(17,1040418382992457758),(18,14161666199),(19,8670956108524597166144),(20,13892722831),(21,5111707018196975146580953457221654),(22,9150643533478849101855),(23,292766414190927901),(24,1013426478284112032),(25,85216178167850),(27,8560226112736668622983),(30,1058466322848497798),(31,74961444461316533595144223),(32,569507428660697427955360948256),(35,123709286490257),(39,19109822904841900322993826641530314778),(40,1058466322915647630),(41,16980582514),(42,1013423729169260689),(43,311),(44,614073271366017999388314689564),(45,37782326473739374294351901),(46,71032915284526946693070962),(47,76473229073770265364086942),(48,65892287042749350055206967),(49,475425194379431181811578036251),(52,123705595469888),(53,100953792304873442019762240),(56,23575307942155871548686342),(57,1058472370161983627),(58,16616952418620175685494819693216784390),(59,4036732989058965424496084658378625555399696406),(60,932325396946477086),(62,76171477274726769692713015),(63,931034281038656337069283672143),(64,105563720744993),(65,1342130966025822218),(66,5801351041031837422464199469301791),(67,2028387053007461865898507810070534),(69,13355924648407215857675),(70,435807790716356108556700885127),(71,76171477274726773383766071),(72,1414163272303001611),(73,34759015656392787813941270),(74,62870636662092568835793031),(75,614085966415834529482183811103),(76,9298217483321558556787),(80,282281462117691515710375976982),(81,1135036308512653446),(82,517972787932028935),(83,9187537018878160076914),(84,708159737773470411592571289631),(85,1013415479542808604),(86,569507427959495949531314642970),(87,23575935203518019092471814),(88,74960116142554318387806238),(89,120410416455795),(91,9187293788211378331798),(92,2028436574538595664733254357082134),(94,916146359718113004726369271838),(95,1035951616198672408),(96,5030488228150087078975854466031642),(102,30238717501466),(106,234984163611756619906005992062235605587249794872762394),(107,2535598340524221206903788415500320),(108,1657393389329047629),(109,18136064266755552825303066),(113,2398342472198974070813),(115,15100797081),(117,172866049626291123854322721713044879661772491586789393),(118,8043645209524696252447),(120,1835038),(125,563012631691485213),(131,5801326277696140563380931064487962),(133,13356005718149585920045),(134,12885426230),(135,96721149830542548432846878),(137,16711614581),(138,17614299346060539164616153832834195485),(139,13761721467540317995042),(140,129207784562827),(141,1013412174632255504),(142,9150593972442068049951),(144,12885426209),(147,9334867740801054752921),(148,67706930294907139951525921),(149,247611886540355916105133588511),(150,442401),(156,1288047087694594070),(158,10551785325735635435527),(159,1288046537603203086),(160,9186996507748172447766),(162,35737886392352),(163,1013415479879008289),(165,129207314800667),(166,64383085141138172070207623),(168,247603725516224686323537100806),(169,11806208973589176360985),(170,931042135182645053182674739233),(174,309519770349819128640803627040),(176,986344948544823323),(178,88521223381056),(181,557129238669591904271804588063),(185,41875103907943641952497364479131246614),(186,3025581310300999901210),(187,614085966415816450758485999647),(192,35737886253073),(193,9298217483321558556807),(194,56630151036942),(195,16926990841650492131721241),(197,1058466323251191922),(200,12618090917005437296662),(207,475425196851330895593882255386),(208,129208120205519),(210,1135012671697158205),(211,2332739577330310856690096788619295),(214,1135030811692597264),(215,23575640055607891937320966),(220,517970588104065103),(223,8302016730051875758218),(224,32038157726939636452900870),(225,1008893187613794337),(231,1193230081073897613502191620003070664092303370),(232,1693419988130259032),(233,1008911880251637793),(234,562985691509047338),(235,76169411023201239434723360),(236,1711436585058926652),(237,3858483556694910338239653052761086873103908870),(239,1121520566324584562),(240,196828017057827),(245,71031992798687426248957975),(249,35738154893344),(251,262473514573395310948597170186),(252,8782716688776668839248514517295126),(253,1058470170803470504),(254,13651108587333000847410),(255,1135036313881780394),(256,16913375373),(257,8043645209524696244251),(258,1450155),(260,51509958133621389988142747642973274122),(266,58830449360938),(269,6641625099887354978334),(270,1711502556964683836),(271,262470491963684835303855570950),(280,2312442299146564760276648040136722),(282,1824024376250146892),(283,37783211917454912755327005),(288,86446239720617418101612566),(293,9150449853955188408377),(295,103366958025214777635758155),(297,139104597393612),(298,1008911880117485601),(299,409845160357314579),(300,9187523489386238115992),(302,1288059732145463310),(312,20771621588241142665477075745131331618),(313,130306826453197),(321,58830448975883),(326,139103993348269),(328,2434136759790973803798492227059736),(329,1139547611365736648),(330,11437499272096353927199),(331,75263971181233261386203250),(333,267897818497450872452845121608247792125835546718191622),(334,4543769840549462101653424280174623),(335,7084369466306188484638),(337,1121498023584948377),(338,136901345615986),(339,1598832848935682120),(340,4611978784842451255321),(346,6644457523),(348,5503500310),(349,1841990940500246534),(351,94905288935630121780789279),(352,61147003124510512802469198710606266440),(353,34760011924690155161772054),(354,54430523613206),(355,1139547610627539144),(365,14698561563),(367,1787984033285242952),(368,7084261372214187917342),(369,9335174026812368273522),(370,579425458704555253046377447483),(371,66527366414392),(372,9335174026808475754610),(377,187),(379,30829084315358019092299782),(380,11437526317883373985814),(382,1805998431794724936),(383,104584702257691367454269459),(385,159),(386,8043618148895544500275),(390,1008926175780921371),(393,792356585627828941550120304672),(394,51509653890049997393332488773183012898),(395,1441187618644951072),(396,1747451636638908488),(397,193),(398,2398324453952576544793),(399,1837523629186318408),(401,1751918947952836614),(402,194621209395299),(405,63144820480378256014618095235453386786),(406,30226576990133590396829724),(407,6368961373795884011951493940174897),(410,1044962122311278798),(415,74960485185573316563566622),(416,252563344724350982228952563718),(418,15089702383366206349318),(422,128108541304966),(427,371),(428,18438295717155610491609113),(429,14351832620417824284678),(430,562985691509030944),(443,309521583517151596751725486114),(444,34759975017691210404069407),(448,134697892724818),(450,76170370253894177144913985),(453,1115125743146102711470055765401584230054576134),(455,2028436574538595664740951072702495),(456,8670983144970063831185),(458,563016481593188412),(461,30226244908204568443682832),(462,708177872841491424612240850975),(463,1837523629186359375),(464,129207784546474),(465,7564079388915934544008),(466,19109721470517611150461989022739849226),(468,11806208973589243494429),(472,517946396431958042),(473,1504246261309063238),(474,1504246261309063182),(475,4464508426040528871457),(476,1504245711217672206),(485,20771621605574722358410737808524582946),(486,2535598340524221206903788348391456),(487,4746559272451342255168236735086624),(490,562985691508891665),(494,1540297598517370905),(495,1049461872507076811),(496,170161124192868127677012247563640565563426),(500,284756435243629658348332335110),(507,120410819158130),(508,183),(512,1013429773462618136),(523,2398342472750273396767),(524,15100805201),(526,109412398879115155631464527),(531,1008911880251736097),(534,188022394601542),(535,188022394601494),(537,188021991850006),(539,68727262240828),(543,6368939089060312379133258705018920),(544,777474102996887604790609461278),(549,2312442301262406305528384630046738),(550,1558296054712582170),(551,1558295504352788506),(552,1657452761279111185),(562,129207314800794),(566,12765628834750780792858),(568,1504258905759932430),(569,37781108803955435071840278),(574,123708950970513),(576,1139547610023583932),(579,194620672491619),(581,1288059732145463322),(582,129208120270962),(583,15705358563),(584,15436898419),(585,15705333875),(587,30225285546889652440727562),(598,124258908258418),(600,127007620407462),(608,1135036313881641130),(611,1121512869139513513),(618,3506301),(623,8670987641972487217325),(638,1040455772562309254),(642,1058459725644046478),(646,202317388120144),(649,202317119488048),(655,134155586912370),(656,104576031409769848825667615),(658,309519768837001462063827255318),(660,15100747921),(663,134154512908402),(664,139104933027954),(665,139104664330354),(673,139103926132850),(676,931043344219167655751412285492),(678,1711436585126035516),(679,136905641074802),(681,1711436585663037500),(683,109412029908202684592807978),(686,10551947470167238508575),(689,124806650757288),(691,1139547610627612876),(693,98967590600871),(694,931043344219167655751412547668),(695,1711436585662906428),(696,17594266599438),(705,4612203982416274448410),(707,120410818691186),(708,30790016974870),(711,517946946456313882),(717,432),(718,30225396254380090508771338),(719,48383209693215),(722,1504317188130594886),(725,1035941727305842822),(728,14315123789751604543522),(729,108207347222540873015803968),(732,15089887040847405711394),(733,1139547610359275727),(734,3449143),(736,3514655),(737,3547451),(739,139104932765880),(745,3383583),(749,136903225057464),(750,120410751975539),(753,4125806661722910743014263376384913609589063714),(756,8634112156672665083962),(757,3186987),(759,120407060537458),(761,136904701190297),(766,138554170409069),(770,1121523315976560841),(772,3547447),(776,8670879544034477555811),(777,86445058993852977741291542),(781,413),(782,936862535436583047),(784,2398324453952106733582),(786,3252597),(788,50583642456090),(790,3285347),(794,11437499272096421175318),(796,420),(798,16980541613),(801,3514703),(802,56630755057686),(803,247615513981974117185715519494),(805,1117015865776586809),(806,98967590625448),(807,981870484633411611),(809,3514711),(811,416),(813,116009685147786),(814,103375628089504462335557650),(815,123157383315624),(816,3514715),(820,428),(827,886440030163260558101455781967),(830,7859263322892843270280),(831,10551893412126692392977),(832,3416427),(834,17594266632214),(838,129207314784371),(840,86871619592215),(844,139104932503705),(845,3449203),(851,32989308600346),(853,1504253408134668358),(858,14697521179),(861,11585118260681968443421),(862,68726658138172),(863,1058472919582457970),(864,63779392733266),(868,32989308665882),(869,129207314391179),(870,1396146674501730335),(871,11806208974138932191257),(883,35738154827808),(884,3357573164031870754841),(890,12214255646),(891,1058466322848489614),(900,14630469665),(909,9187537021625127215218),(915,916146359718113031114648567858),(919,76171514055635930872676467),(931,1008911880251703329),(934,14698496147),(942,123155101335686),(945,1053968771675218019),(948,139104596959389),(950,563013182521401386),(954,1612398074918617126),(959,68726658236496),(960,17044175241230),(970,123708950945937),(980,916146359718113023418067058738),(983,1139547607003398258),(994,35738154696721),(1000,13892706439),(1007,292766964819165209),(1013,11806479192865622130720),(1022,1040455772629491847),(1027,9150449851754554531870),(1028,96718677800160054364004384),(1031,129204025663563),(1032,196819561537571),(1034,864777999537807390),(1035,127008761258150),(1039,10551893411576601034759),(1040,11437499272096421175334),(1041,103908211294240),(1046,343),(1047,139103993151661),(1048,8486484160886587252763),(1049,68726658187306),(1053,129207314800787),(1056,123707273224246),(1059,1540287703315791951),(1062,116562259992721),(1063,3547423),(1064,85214298890262),(1066,562985691509096480),(1072,1843233),(1073,93698613920561147794612262),(1074,1657391190574424112),(1080,7084387426824400338976),(1081,15100780697),(1084,2580767),(1085,921139219441970303187357696050),(1087,120410416455834),(1089,8301989711202151415872),(1093,16617195854583186365523331486006304786),(1096,3449175),(1098,96768433111182),(1099,3383639),(1104,123705595469969),(1114,16712106041),(1115,1612355193965133894),(1117,810742502202261534),(1124,1612355193964904486),(1126,14698102859),(1127,8633787858466026315806),(1130,8486340030308973068315),(1137,7600896314770914394139),(1141,1058466322848465038),(1144,16980541501),(1149,16980476085),(1153,13355960682153647882282),(1154,15100797085),(1157,139104932765884),(1160,12886204480),(1162,3449191),(1165,12885426206),(1167,8634112159971199967296),(1176,16712106153),(1179,139103992914077),(1182,1053962723422486732),(1187,960671696029278924051612762146),(1188,1630371791766306890),(1189,9187500967539139477657),(1192,9334831712004035788945),(1196,1139539913509298381),(1197,16980582581),(1212,1098995421160906905),(1214,13651108582384392953911),(1215,9187500967539676381337),(1217,15100780689),(1221,708177872841491411418101317646),(1222,6862891436128740794384),(1223,1396146674501828639),(1224,136904701657257),(1228,9298140900131283918875),(1232,1035941176878358592),(1233,129207314825421),(1235,15101231311),(1239,13208332681418425622535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x87a00fc8cd003d 0x11c41dc83930096 0x126c24c85528097 0x27c17c844a81bf) (w 0x7cc2c485bd05ba 0x2c00880d10c72 0x1e943d587530f46 0xfe412587830002)) (q (w 0x27e1fc8783019a 0x2843e9846500f9 0x1d943ff879701a2 0xb440f984450afe) (w 0x400883f9013e 0x5da01fc00b007e 0x16401f88091082 0x186c30c80f301ea))) (q (q (w 0xfe00883f9013e 0x1a14142809b0461 0x30406d86c90d4e 0x6d435c80df007e) (w 0xb441ae861b03e6 0x2c00883f9013e 0xfe0a5848a8023 0x7a02cc01101d9)) (q (w 0x7e222875501e6 0xeac028818b1105 0x7c0834027804e 0x1ec405080c30df6) (w 0x170422287b90eaa 0x59401840518cd2 0xf7422c86fb06f6 0xb6c38c83e507ee)))) (q (q (q (w 0xc63da80f301ea 0x144018848b0219 0x19a42e086530f6a 0x443cd87bf00b2) (w 0x76a005c0010016 0xcec17f8191019e 0x194c32185c10372 0x472008c6690cc2)) (q (w 0x1532018c00b10c2 0x191a028c44d101e 0x1bc03686450872 0x1662278185026a) (w 0x211c15c84391115 0x118422f8059088e 0x19842e0865305fe 0x15b204dc33b0cd2))) (q (q (w 0x11341f38369046a 0x198430d86ad0c52 0x18b435286730cd2 0x16411a824e813f) (w 0x190c339809f0d56 0xcec33486610ca6 0xdb43558058813f 0xeda02cc33b08da)) (q (w 0x26c06c832b046a 0xc94339809f05a2 0xcec25b88b700b2 0x1f943ad87d70f96) (w 0x186c35c868b0c32 0x245433486610c86 0xc944d740c18c72 0xc6433980450646))))) (q (q (q (q (w 0x10e411a841f027e 0x19409f40c38842 0x386199842b0782 0x39619383970581) (w 0x189416f84390ad9 0x394076c4690cc6 0x12dc227844d0812 0x22dc03d861081cb)) (q (w 0x38607083bf00f7 0x384426853312f1 0xccc03d40e187ca 0xb9a03dc3bd077e) (w 0x101418782c10872 0x1ec1e2884d0a26 0x3941b380e10c52 0x1a2c0a484cd00e6))) (q (q (w 0x19842e0861b0d5a 0x12dc31c89150cd2 0x11a417e866480e7 0x13ac1cb850c80f7) (w 0x113420480ed01c3 0x186c356868b089e 0x2322072c6690cc2 0x107c09f86470032)) (q (w 0x147a076c4210872 0xf9407681d10a6e 0x1ea07bc7e50eb6 0x1ea07cc439086a) (w 0x74421684110672 0xdcc07b862901f2 0x123c3f480e506d6 0x2040a487ef00e6)))) (q (q (q (w 0x1ab43f281d30e8e 0x19a432985c10c36 0x1fb425b8639122a 0x4bc00580010fce) (w 0x1604187886480e7 0x1dfa03dc1d105ce 0x1ec21c80c30736 0x113420483ef08c2)) (q (w 0x1ab4345814f089e 0x19a433085c10c36 0x30e25b8639122a 0x14635e80510fd1) (w 0x10e41cd877f03ed 0x144230845f00f6 0x1a9c0e480c3009a 0xeac25b807305a2))) (q (q (w 0x1ab435c86610182 0x53c30d86690d16 0x43f387d70062 0x1f943ad87ed0f42) (w 0xeda018c00b061a 0xa6c23840518872 0x19141b78135019e 0x198432181e100b2)) (q (w 0xfbc31c89150cd2 0x16404f832480e7 0x204433486610c86 0x1ca02cc639122a) (w 0x1a2c06c836f01da 0x12dc40885c10c36 0x11343148639122a 0xc2039c6690cc2)))))) (q (q (q (q (q (w 0x1ea018c00b10c2 0x3641bb832d081a 0x186c356868b00a2 0xdc3ae407b896e) (w 0x2d40e2884d0662 0x9407480ef0cfa 0x1f2c1bd8039000a 0x25440b084590cbe)) (q (w 0x1d1c0a18457024e 0x3cc09781d3084e 0xe5404c87e8804b 0xc7a01bc7ef0922) (w 0x10e421a81d901c2 0x4c21787e9068a 0x11643ae83e50706 0x12dc01b85ef08ae))) (q (q (w 0xb4403d87cb000a 0x3cc09880250fde 0x1ae434584450292 0x1f9c33486530c36) (w 0x1d6c09784270fda 0xf1c0aa40378fca 0x10cc03683e90a32 0x1ab4345813f103e)) (q (w 0x19a432985c10c36 0x5343ae403980a2 0xd9c2ee874d08a6 0xe405d8135030a) (w 0x1d1c0a187630d96 0x1f943ad81d3084e 0x18e448a88b7096e 0xe609787e70676)))) (q (q (q (w 0x24f433984cd0649 0xd41e383a3046a 0x4441b3875d0766 0x1941f2845708a6) (w 0x50c09f86450866 0x19a432986430b82 0x245445b81d30e8e 0x109c2f7833b0c72)) (q (w 0xdc41924035825e 0x8d41cf86730576 0x6141e3807f086a 0x4d406780c908e2) (w 0x22dc2418039006a 0x186c35687cb0676 0x245433486530c86 0x1d6c3f687e70c72))) (q (q (w 0x43d080370fca 0x45a01ac0310016 0x12dc3538549059a 0x88c1148071008a) (w 0x1b34134813f0332 0x1e3432580d105f2 0xd41d583f9012e 0x170430d86ad029e)) (q (w 0x1f9c31c85bd0cd2 0xdc3f2875b0fda 0x400580310f42 0x1f9c0a4807a806b) (w 0x4fa01cc7e50eb6 0x1e340688229035e 0x17bc3ae801307f2 0xe43e58005023a))))) (q (q (q (q (w 0xd416886c90d4e 0x1fb4213875b006e 0x11140a7812f0f42 0x2c33485c10062) (w 0x218400540058002 0x10642384005800a 0x11e42d284528063 0xc201ac43307ca)) (q (w 0x50c19d8035026a 0xc633486530c86 0x192431f88910cb9 0x4cc07e83450096) (w 0x1ed201ac33b0262 0x26c0394037800a 0x24542d984b700b2 0x1ecc10180110c72))) (q (q (w 0x1ee43df87b70eaa 0x2c00289a10f62 0xc43dc40118002 0x1400087b10022) (w 0x51a002c0370016 0x11f40058037025e 0x2c01b80050286 0x2e0378074800b)) (q (w 0x4613c8217062d 0x2012018c06f0279 0x163201bc7f302ba 0x14dc1f2825304e6) (w 0x1d9a01cc5230a4e 0x5ec0bf87611066 0x6cc0bc82f68097 0x8ac31a80fd04da)))) (q (q (q (w 0x166021801900a3 0x142037c34f0661 0xa9c24340738202 0x118c02d407586a6) (w 0x1ee439871c80b7 0x9d4256865b01dd 0x654136826b0442 0xdfc19888170076)) (q (w 0x70201dc48d0712 0x31c0bd804503d2 0x5e00b858f0762 0x1fe37b818b0661) (w 0x1e943cf81910f39 0x19fc4c64097905a 0x1704097868511c6 0x20ec03c40998cd2))) (q (q (w 0x18407d407991d6 0x18638782d50e7a 0x7204dc2070039 0x15400e409f89be) (w 0x2d61c8801c80ab 0x72060c71b0039 0x25400e40c383f2 0x236046801c812b)) (q (w 0x72063c21b0039 0xfb40a0401d8ffa 0x130c14985788193 0x262b18008819f) (w 0x366241897d0919 0x1cfa03fc50500fd 0xc0c070c31b000a 0xb3c4c1870e81cb))))))) (q (q (q (q (q (q (w 0x1cdc0f980e985c2 0x1cd4072825f100e 0x394430831b000a 0xc6c04240ed8606) (w 0xba415287ae810b 0x3de18d87b481df 0x9744c78199015d 0x1cd43d281810916)) (q (w 0x5e42cd8609109e 0x22ec15184c6815f 0xa405b88951216 0x2ec348881502c6) (w 0xea431a898f0e1e 0x218c0ca80af0456 0x7cc0a282c9041a 0x182430d86190636))) (q (q (w 0xc32057c3ab0b36 0x1cfc24580f308ca 0xa7205bc59b109e 0x133412f873f0636) (w 0x2de0768053016e 0x34404980250619 0x1e8407b873f0636 0x109c07780b70fce)) (q (w 0x3b418d80b70e8e 0x21439b40258606 0x125429140858636 0xc0c04240b78936) (w 0x2ba05dc59b109e 0x34412040af8606 0x39c0b3805f0e6a 0xa34057827b0df2)))) (q (q (q (w 0x256423d859b109e 0x9407680bb0922 0x1b9c164848080bf 0x8ac05b80af065e) (w 0x18e434d859b0b86 0x13344ac80bb00be 0x1244146802501da 0xae435a820280bf)) (q (w 0x166c42780d10916 0xc6c4d0891b0636 0x1ad415c40af80be 0x213c068848b012e) (w 0x1e943ce833b0b36 0x2ee1818734812f 0x1a4202fc05f012e 0x105c31a82e10a52))) (q (q (w 0x21a077c59b0c12 0xa54245801902f2 0x21cc378408784ba 0xb3416780870e1e) (w 0x9ec13b832f0dce 0x170c304884f01de 0x1a6c11580b70b36 0xc0c07782790c72)) (q (w 0x133418d80af00be 0x14c0128861004a 0x213c042402581da 0x5743f7405f8b36) (w 0x1a6c05b808581ee 0x8ac01284cd0c72 0x60c01e40af8f42 0x41439f403d8706))))) (q (q (q (q (w 0x3be3f787d70b06 0x13740ff82010251 0x7542c781c901e6 0x8ac3f787b505a2) (w 0x1244012831b0f42 0x1aa057c303015e 0x1c6402f87b11306 0x8ac05787370d76)) (q (w 0x1f0426a86430f36 0xc6c2cd85c3004a 0x17e057830310c2 0x1b6c37c827b0301) (w 0x344309879510e6 0x124401e80f98f3e 0x13542e0805f015e 0x1b6a07ec0250f5a))) (q (q (w 0x1b9c37c821902de 0xc6c0b581a50fbe 0x41e3ce810388f6 0x2bc012873501fa) (w 0x5c34240fd80be 0x5743a5898b1332 0x18e4427869b016e 0xf400bc22b0b36)) (q (w 0x17c2488025099a 0x8640d6410d81fa 0x1f54071838f0e56 0x2dc0ae874b0ece) (w 0x8ac08686390d36 0x2bc01284cd01fa 0x2ba02fc30300be 0x1d2a02fc05f10c2)))) (q (q (q (w 0xfe2cd884f007e 0x1e2057c14b01b5 0x2bc3a1810f0eea 0x6d413b843f04c2) (w 0xb441ae87eb01be 0x133401e8483007e 0x170c30d86b90c32 0x1e631c89150b36)) (q (w 0x97c012839d0e95 0x128a07ec59b109e 0x1c4283810d8036 0x10c41887c50796) (w 0x18e448a857101b6 0x1ae416880df06ba 0x186c30c87eb04ee 0x98413182290e7e))) (q (q (w 0x6d413b843f02fa 0xb441ae87eb01be 0xc6c1d5807901fa 0x17c0128565099a) (w 0x1ae430c87a101ee 0x3b42cd85c30c36 0x141c08687cc80f3 0xf541e580b900e2)) (q (w 0x37c1ae8639122a 0x4042b882770d72 0x186c30c87eb01b6 0x98c130817d05a2) (w 0x170c13b843f0452 0x1fac1ae81b50b36 0x186c35c80df0c32 0x1fbc39f810d85a2)))))) (q (q (q (q (q (w 0x942b28079099a 0x1e8407b805f01da 0x69443986f880f3 0x8640c086e704f6) (w 0x1e6c01280b50db6 0x7ac05040b58636 0x97c22280b50f3a 0x2863d2875300be)) (q (w 0x1e6c2cd884f01f1 0x28408380b58636 0x9418d879b0e6a 0x2bc3f540a180f2) (w 0xc6c013803f05a2 0x186403c805f004a 0x1ec2013c0a10c36 0x7e18d87b9003e))) (q (q (w 0x1d9c3fc80b90fa9 0x7ac342801f021a 0x1594266825f004e 0x28402f802501da) (w 0x43c29486f0803f 0x1cdc3a582d10552 0x1e4012831b003e 0x7e050861b0c32)) (q (w 0x1ba407d80ab0df5 0x9e18d87c10f66 0x36c08284010c9d 0x3f416882a90fd6) (w 0x1e4013861b0c32 0x7c050802500be 0x43c45086f0804f 0x1d2c03082d10552)))) (q (q (q (w 0x28400f80270e6e 0x9418d861b0c32 0x1fa00fc30300f2 0xc0c18d81d30052) (w 0x6c16284a4804f 0x8a402280710332 0xc3415f87810d4e 0x170c3ad873f01a2)) (q (w 0xb4431c89150b36 0x74c3eb808901ee 0xc6c3f387a10fde 0x7c01383ab004a) (w 0x1ba00dc30300be 0x15bc279832d1346 0x111429b854f0aa6 0x66401a402781be))) (q (q (w 0x14bc11086c904da 0xae41f28407004e 0xb4439f80d10b3e 0x1ae426684450f6a) (w 0x1fbc2cd86090c36 0x1f9c19d8081023e 0x18e448a87cb03c2 0x196425c8442804f)) (q (w 0xf9c03682bb093e 0xae43c0881f056a 0xc3415f82ff0b3e 0x1f5c3da873f01a2) (w 0x37419d81e1004e 0x1e843f787470f96 0x942b2831b0fce 0x170c427801f00be))))) (q (q (q (q (w 0x19a433086530b36 0x6c0768639122a 0x1c040401b8606 0x6c430801e800f) (w 0x7e13d81868037 0x962ae8879057d 0x1cdc3d980d10585 0x9ec0628524804f)) (q (w 0x9ec1ac86ce8053 0x186c30c874b0e1a 0x42400185ce806b 0x1b2404880cb01a6) (w 0xe2cd85c30b12 0x3c201fc0d108e5 0x17e18d801b005a 0x2c2030c2190289))) (q (q (w 0xa7c39a873701d2 0xc6c016825f0e92 0x17e02f83030036 0xb2c0d881790629) (w 0x7cc0a28821059a 0x1a6c05b859b0c12 0x1cfa036c22b0c72 0x218418d801b005a)) (q (w 0x1a64016c30300be 0x1be067857a80bf 0x34405c81a10f95 0xc6c3da87a10036) (w 0x1c639f87e50eb6 0x2644146805f0cbd 0x7c380801b005a 0x8ac18d87b5061a)))) (q (q (q (w 0x2e40d3401f8f42 0x7c24180d107da 0x1cfc11580710fae 0x1e843da875b0fca) (w 0x7e181831b099a 0x1a34037893712fd 0x1da412a405f8d32 0x1b02037c55b0d32)) (q (w 0x18e434d8523060a 0x1bc146865e80e3 0x7c00d802d1322 0x17c21340798636) (w 0x6c01683030e8e 0x7e03c831b003e 0x7c3eb835701b1 0x7e00d87a100f2))) (q (q (w 0x15ac0fd83830011 0x26146899112b6 0x15ac0fd81bf0965 0x364c8895b001a) (w 0xe8447d89910c99 0xa34004800d09f2 0x156425883308013 0x15ec4988477037a)) (q (w 0x242b1868d098a 0xb400d801f12b6 0x65402b8862801b 0x15ec25880e704ea) (w 0xcc4261847704b2 0x18f4417855906fe 0x7c18d800d031a 0x3612f801b005a)))))))) (q (q (q (q (q (q (q (w 0x1c202bc95b0ac5 0x120c498805f8a6e 0xb4006801f0012 0xb400480570036) (w 0x18f202bc01f0036 0x3402b848300be 0x6c016801f0012 0x1d9c13c85e28013)) (q (w 0x1ed40ae82cd00da 0x1e8411580b70566 0x6c24e84cd0636 0x166c2e180090aca) (w 0x3601686390d36 0x74c3a3809509f9 0x90c1ef800d0286 0x26c102864d095e))) (q (q (w 0x72426d83031322 0xc6c01e84c10a06 0x1a3400d8009005a 0x242668084801b) (w 0x1a6c3d0822b016e 0x252c2bc401f8c72 0x1d1c29185370be6 0xc0c3d0801f0456)) (q (w 0x6c00684830636 0x3601686390d36 0x1e84004830301dd 0xfb4015400d801a) (w 0x7e3a587e301a2 0xa544c781b3128d 0xc0c041873f0bd6 0x1f943ad822b099a)))) (q (q (q (w 0x166c36480490c12 0x8ac3f782d103aa 0x79400480f70f42 0x8dc38b400d801a) (w 0x1be42bc88730a6e 0x1e6c016827504f6 0x3fc1a0402b8636 0x174c44b81390866)) (q (w 0xc5c00c80670c32 0x5418e843b0c42 0x21cc36d86f90432 0x34401581731306) (w 0x1e8c3a983ab093a 0x243d6831b0f36 0x340d0879f07da 0x5d200ac0bb0036))) (q (q (w 0x69c22f846100ea 0x9c1f683790406 0x1edc3e087b30e6e 0x2424e84cd0636) (w 0x8ac00d81a10756 0xd9c02a86ec804f 0x1f8c3a5801f01d6 0x159426687670ff2)) (q (w 0xb400681a10012 0x7e00a80270036 0x9401f807b0dfd 0x21cc02d870e804b) (w 0x9439e86f107da 0x684013801f0052 0x54115801b001a 0xc6c00340158606))))) (q (q (q (q (w 0x5600680150606 0xc406880730915 0x1cdc2cd884f0c12 0x127418d879b0f62) (w 0x1cd200fc0150036 0x11da012c79d0206 0x11ec0b4868d0e5e 0x1a6c05b832e804f)) (q (w 0x18e403686e70b86 0x9c0d2822b0b36 0x1274266831b004a 0x34004802d0036) (w 0x92013c01f002a 0x7c00a800d0012 0x7c00484cd002e 0x32004c303004e))) (q (q (w 0xcc2004c00910c2 0x28c0ef8297013e 0xf4060801d0232 0x36171848d0c0a) (w 0x6c004825f005a 0x1f9400587ca802b 0x1e8406885710eb6 0x242668023002a)) (q (w 0xc0c18d87b50036 0x59c06880988017 0xc0c23f85290046 0xcc4261833504b2) (w 0xf44c880a706fe 0xc6c005802100ba 0xb424682e3099a 0x2e004825f0036)))) (q (q (q (w 0x1afc22c81c90065 0x240a1805d0076 0x166c304825f0036 0xc3406a40158016) (w 0x166c2e180150fae 0x1fbc06880f705a2 0xc6c01181d30e8e 0x3424682e3099a)) (q (w 0x97c00d802d0012 0x11ec181800b0f42 0xe2004c00b0286 0x2e31c869b119e) (w 0x13b40618277092d 0xd9c10a84cf0392 0x122c079804308b2 0x1cd400880d104ba))) (q (q (w 0x1e8c2f487a70f36 0x213c30d86190636 0x2432b86810b36 0x9d44c782e0801b) (w 0x166c30483d70bb6 0x5e3e8861c802b 0x9d41e0834d0af5 0x6e12e898f00ca)) (q (w 0x5c00d800b0e85 0x2cc2b38331002a 0x166c304884f0636 0x3411580e10012) (w 0xd9c0e589028017 0x642d5838b00a2 0x122c14a80650202 0x182442780d104ba)))))) (q (q (q (q (q (w 0x2dc32b86810b36 0x1cfc31c869b0456 0x12c3da80370022 0x16c200ac61b0c32) (w 0x263c1ad85410366 0xb94085848b052a 0x1f0448d87bb123e 0x1824427825f0eaa)) (q (w 0x2dc32b86810b36 0x5e31c869b0456 0xe2c242810b10f5 0x40402882770d42) (w 0x974245898f06b6 0x166c304884f01a2 0x8ac05b86570d02 0x1cfc00dc6390d36))) (q (q (w 0x186c30c804b0022 0x5200bc017006e 0x3400580170026 0x3842b280090636) (w 0x247c03180cc8017 0x36004831b0f76 0x3443ad80b90f95 0x18e434d822b016e)) (q (w 0x2c3d087b50e7e 0x6c3ee400b8636 0xa542ae801902f2 0x1864006801104ba) (w 0x166c304884f0c36 0x38405e85650012 0x1a6c3d0822b0016 0x1ea2005c0090c72)))) (q (q (q (w 0x2431c869b0636 0xa440808092801b 0x263c0bc81b30412 0x166c30480d1052a) (w 0x18e434d822b016e 0x9c418780028027 0x4c39b872d05a2 0x1a0429c810b0a82)) (q (w 0x2dc291897d0cae 0x1a6c242852707e2 0x1fba001c22b0c72 0x25f43eb80030072) (w 0x1214115811f01ba 0x1f9c3d084270e8e 0x1a6c18d800b0fd2 0x1ffa001c0090c72))) (q (q (w 0xb2c0a8400b8082 0x5e40cc809d0422 0x208431a814503e6 0x8ac05b859b0c12) (w 0x186400886390d36 0xc0c00140138c36 0xf941c082528007 0x2ea00ac45710fe)) (q (w 0x17a400a80f3019a 0x25c39a40158012 0x1b6c13d8060802f 0x5c0ad815f0df2) (w 0x1e6c001847b002a 0xb642ce40158636 0x9dc1088496802f 0x13400b88710dce))))) (q (q (q (q (w 0x543d6876d1292 0x17a43d3879b0022 0x186418d87a30f4a 0x2432b86810c36) (w 0x1d142dd8004802b 0xc0c00180090636 0x2b443988d48033 0x1b43a1827b0e0a)) (q (w 0x97c1818019090a 0x2418d891f0006 0x1d1409587ce803b 0x9ec0b38704803f) (w 0x1b43a180ad11aa 0x2dc12f801f090a 0x5fc31c869b0456 0x7e004831b123e))) (q (q (w 0x8638381530e49 0x1214036827b0e09 0x7c0ad81590042 0x11ec01c891f003a) (w 0x1a6c30d86190636 0x8ac00180090c72 0x344428401d802a 0x149c1b383e508aa)) (q (w 0x246c3dd891f1292 0x18e434d831b0f82 0x8ac00486570d02 0x2fa00fc01d002a) (w 0x1b43a1827b01c6 0x150404386f08043 0x213c01a82a90216 0x195c340859b0c12)))) (q (q (q (w 0x18e434d8523016e 0x22d418940238456 0x21cc29481a503e6 0x186c30c825f0636) (w 0x186c30c80110046 0x1a6c24285230a6e 0xc010822b0c72 0x2400e801f006e)) (q (w 0x6a00ac303002a 0x166c427825d014a 0x5405a80ba8037 0x208c2cb401d8006) (w 0x73c02283b50a12 0x148c20583f30a6e 0x1a6c33486430a4e 0x13b427385570c72))) (q (q (w 0x1a041b684cf09d6 0x10241cf401f8cae 0x114236844f076a 0x89424b85b90506) (w 0xdb426784ed003e 0x190c00e879d0aae 0x195c34086690cc2 0x17a43d287a30ea6)) (q (w 0x4400a879f0f4e 0x1e6c004861b0c32 0x1f1436d401d8636 0x1343ce8055002e) (w 0x1db44a4841d06ce 0x1e7c008801d0f5a 0x1e942f487a70f36 0x186c30c831b0f46))))))) (q (q (q (q (q (q (w 0xc00486570d02 0x1e542204017802a 0xc6c002833f0e7a 0x4400d401d84be) (w 0x1cf42b2861b0c32 0x6400e81fd0eb2 0x170c181800d0042 0xc31c869b0b36)) (q (w 0x3600b822b002a 0x6631c869b0f51 0xe1407187950e39 0x1a6c01081fd0e7a) (w 0x8ac00c80370c72 0x3418d8003002a 0x3618180170012 0x18e434d822b0f51))) (q (q (w 0x3440f080b88033 0x2dc48a8727017a 0x6431c869b0456 0x2400a8017001a) (w 0x39c383401b8636 0x1fec3ee8191018a 0x2433486530f9e 0x7f433b8726803b)) (q (w 0x1a6c48a825f0016 0x2e11580090c72 0x127c13a84b50af9 0x1c9c045833b0026) (w 0x121429385230a6e 0x1a0431c869b122a 0x1c12009c22b0cae 0x4c036827b01ce)))) (q (q (q (w 0x3400c801d0016 0x240018015002e 0xa005c01b0636 0x122a001c00b10c2) (w 0xa54068825d00b2 0xc24e891b0017 0x166c304884f0f36 0x3618d81210636)) (q (w 0xc18d80010175 0x5605982c68027 0x95c1d240178f3e 0xeac302801707da) (w 0x5e3a9849d0926 0x8b4112821102a1 0x46c13d898f028a 0x5c3ce80310cfe))) (q (q (w 0x34412e848b0086 0x166c304884f0006 0x186400887a30ea6 0x1e8405d80090c36) (w 0x201a008c00d0026 0x97c18d80010606 0x1cfa009c49d00da 0x166c304884f0016)) (q (w 0xc0c0018011093a 0x15ec22886d4802f 0x2c378873b0a52 0x213c30d868b134e) (w 0x171c13d859b0c12 0x1b413a8013002e 0xc24e800d0022 0x11ec3d040118606))))) (q (q (q (q (w 0x439f40178286 0x1cfa000c0030636 0x5438480c901a2 0xc24980010c0a) (w 0x2400880170456 0x1e008831b000e 0x197c04980f312a1 0x1d7200ac14301a2)) (q (w 0x31c4a8808d0222 0x1bc00780151176 0x109c0e181430fae 0x148439f400f8e8e) (w 0x1f2c4c8800f07da 0x124c18d87e90002 0x19a4330800d0006 0x1c0048011002e))) (q (q (w 0x6181801110c2 0x21cc2bc81a50439 0x1e6c13a827b0df2 0x1b6a003c7ad0636) (w 0x1c0c081d70f2a 0x13a43cd861b0d72 0xc6c00287a70f5a 0x1cd43d081070012)) (q (w 0x4003c31b0f36 0xc6c0058736801b 0x18244278003093a 0x154a007c00d0b36) (w 0x1d2c16884e90226 0x213c30d86b90016 0x2401b859b0c12 0x127403682750002)))) (q (q (q (w 0xc006800f0026 0xe5404740038606 0x5c16880090fd2 0x2e00080030fde) (w 0x9c4187898f0e7d 0x166c30484370a82 0xb4431c869b016e 0x8ac3f781d502f6)) (q (w 0x1fa407b800b0aca 0xc00b80010012 0x6181800310c2 0xe18d80050175) (w 0xc6c3cd88b503e5 0xc29888f10a62 0x2414003800b8002 0xc2b280d7034a))) (q (q (w 0x1e8c3a980010f42 0x2c3d6831b0f36 0xe00b80090f4e 0x1e18d80051235) (w 0x2e072800100a5 0x9dc111898f01e1 0x1f942fe87ef07c2 0x1fa42cd86090eb6)) (q (w 0x2c072856501ee 0x2e00180010012 0x1e0008053000d 0xc6c2cd884f0151) (w 0x2c48d8069001b 0x269c3d8400f8636 0x11ec2c3816900d6 0x1ba434287b301e6)))))) (q (q (q (q (w 0x439b800d01a2 0x19a4321800b0006 0x3c488831b0df6 0xfdc4d3400d8636) (w 0x3cc03b84570f62 0x34437486850f66 0x1f043dd87550006 0x195c340800b0002)) (q (w 0x246c18d86fb0012 0x1c006849d001e 0xb3c38740078636 0xc0c19f80b1008e) (w 0x1c0008543000a 0x97c00480030016 0x3600080530636 0x1f418188550e95))) (q (q (w 0x1c001831b000a 0xf32007c009001a 0x1cac39287210e22 0xc00080e310e6) (w 0x3c2b280070016 0xf32008c009001a 0x1d2c3a2872d0e82 0x1c1c37983cc8027)) (q (w 0xd416882a901be 0x4c30d86b90022 0x1c006800f0aca 0xc0c00480010006) (w 0x1e34000c00b10c2 0xf3c3cc400387f2 0x85c1228114800f 0x1b9c36481f303ce)))) (q (q (w 0x133407a82cf005e 0x1e3c3c1831b0f0a 0x400188410e2a 0x13a004c0010dea) (w 0xc6c3c2819f042e 0x43c787510f06 0x2c02980068017 0x1ccc00280f50aca)) (w 0xc4208715059e 0x1e4c3c1831b0f0a 0xfe418180010012 0x1798001025a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h43 h48 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),(R (R Z2114 u97 97) u107 107),Z3572⟩,⟨Z343,Z1404,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3803⟩,⟨Z632,(R u127 (R u95 Z1597 95) 127),(R (R Z2802 u114 114) u120 120),(R Z3931 u48 48)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1887,Z3194,(R Z4033 u23 23)⟩⟩,⟨⟨(R u65 Z115 65),Z1235,(R u43 Z2174 43),Z3618⟩,⟨(R u1 Z424 1),Z1439,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨Z950,(R u98 Z1937 98),(R u63 Z3268 63),(R Z4056 u48 48)⟩⟩,⟨⟨Z194,Z1282,Z2243,Z3684⟩,⟨Z518,(R u95 Z1484 95),Z2671,Z3879⟩,⟨(R u95 Z753 95),Z1769,Z2972,Z3973⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z3337,Z4078⟩⟩,⟨⟨Z287,Z1343,Z2337,Z3739⟩,⟨Z588,Z1530,(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨Z813,(R u98 Z1837 98),(R Z3016 u114 114),Z4007⟩,⟨Z1071,(R Z2060 u120 120),Z3489,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z1172 95),(R u34 Z2122 34),Z3579⟩,⟨Z353,Z1412,Z2512,Z3823⟩,⟨Z640,Z1606,(R u56 Z2875 56),Z3937⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R Z3200 u61 61),Z4038⟩⟩,⟨⟨(R u65 Z127 65),Z1247,(R u43 Z2183 43),Z3633⟩,⟨(R u65 Z447 65),Z1447,Z2630,Z3849⟩,⟨(R Z721 u110 110),(R u34 (R Z1729 u2 2) 34),Z2946,Z3959⟩,⟨Z962,(R Z1955 u110 110),Z3317,Z4062⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R Z2297 u61 61),Z3706⟩,⟨(R u43 Z525 43),Z1500,(R (R Z2696 u114 114) u120 120),Z3883⟩,⟨Z780,Z1791,Z2990,Z3979⟩,⟨Z1023,(R u56 Z2017 56),Z3432,Z4104⟩⟩,⟨⟨Z305,(R (R Z1364 u31 31) u59 59),(R Z2355 u48 48),Z3756⟩,⟨(R Z613 u108 108),Z1545,(R u56 Z2755 56),Z3915⟩,⟨Z818,Z1854,Z3087,(R Z4017 u23 23)⟩,⟨(R u18 Z1081 18),(R u43 Z2067 43),Z3496,(R Z4136 u48 48)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u56 Z1197 56),(R u34 Z2134 34),Z3593⟩,⟨Z402,Z1420,(R (R Z2538 u97 97) u114 114),Z3830⟩,⟨Z653,(R Z1628 u31 31),(R u56 (R Z2883 u55 55) 56),Z3941⟩,⟨(R u82 Z910 82),Z1905,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4044⟩⟩,⟨⟨Z146,Z1259,(R (R u43 Z2195 43) u59 59),Z3641⟩,⟨Z460,(R Z1468 u31 31),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z725,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),(R Z3963 u23 23)⟩,⟨(R u18 Z971 18),Z1971,Z3323,Z4067⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2320,Z3721⟩,⟨(R u43 Z531 43),Z1504,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z788,(R u34 Z1800 34),Z2995,Z3983⟩,⟨(R Z1046 u23 23),Z2039,Z3451,Z4111⟩⟩,⟨⟨(R Z323 u23 23),(R u95 Z1372 95),(R u63 (R u43 Z2399 43) 63),Z3771⟩,⟨(R Z617 u108 108),Z1550,Z2762,Z3919⟩,⟨Z822,Z1868,(R Z3094 u59 59),(R Z4022 u23 23)⟩,⟨(R u18 Z1094 18),(R u43 Z2080 43),Z3505,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z1202 56),(R u98 Z2163 98),Z3614⟩,⟨(R u1 Z417 1),Z1430,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z663,(R u95 Z1635 95),Z2920,Z3946⟩,⟨Z937,(R u34 Z1917 34),(R u63 Z3235 63),Z4049⟩⟩,⟨⟨Z184,Z1271,(R u43 Z2231 43),Z3670⟩,⟨Z498,(R (R Z1473 u31 31) u61 61),(R u56 Z2653 56),Z3873⟩,⟨(R Z747 u31 31),(R u43 Z1754 43),Z2966,Z3967⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3328,Z4073⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3732⟩,⟨(R Z563 u107 107),Z1513,Z2736,Z3901⟩,⟨Z807,(R u34 Z1813 34),Z3003,Z3997⟩,⟨Z1064,Z2046,Z3464,Z4125⟩⟩,⟨⟨Z335,Z1399,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3786⟩,⟨Z625,(R u127 (R u95 Z1589 95) 127),Z2787,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4028 u23 23)⟩,⟨(R u82 Z1108 82),Z2097,Z3525,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,(R (R Z2116 u97 97) u107 107),Z3574⟩,⟨Z344,Z1406,Z2488,Z3806⟩,⟨Z633,(R u127 (R u95 Z1598 95) 127),(R (R Z2805 u114 114) u120 120),Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z3196,Z4034⟩⟩,⟨⟨(R u65 Z118 65),Z1236,(R u43 Z2175 43),Z3619⟩,⟨(R u65 Z437 65),Z1440,(R (R Z2619 u55 55) u59 59),Z3845⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z952,(R u98 Z1938 98),(R u63 (R u56 Z3269 56) 63),Z4057⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R Z2249 u48 48),Z3686⟩,⟨(R u43 Z519 43),(R u95 Z1485 95),Z2681,Z3880⟩,⟨Z777,Z1778,Z2977,Z3975⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3339,(R Z4085 u48 48)⟩⟩,⟨⟨Z288,Z1344,Z2339,Z3745⟩,⟨Z590,Z1535,(R Z2751 u125 125),(R Z3909 u48 48)⟩,⟨Z814,(R u98 Z1841 98),(R Z3017 u114 114),Z4011⟩,⟨Z1074,(R Z2063 u120 120),Z3491,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3582⟩,⟨Z399,Z1413,Z2513,Z3826⟩,⟨Z643,Z1617,(R u56 Z2878 56),Z3938⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),(R Z3201 u61 61),Z4040⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R u43 Z2185 43),Z3635⟩,⟨(R u65 Z449 65),Z1452,Z2636,Z3854⟩,⟨(R Z722 u110 110),(R u98 Z1735 98),Z2948,Z3960⟩,⟨Z963,Z1958,Z3318,Z4063⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1305 18),(R Z2299 u61 61),Z3716⟩,⟨(R u43 Z528 43),Z1501,(R (R Z2699 u114 114) u120 120),Z3884⟩,⟨Z782,(R (R Z1794 u97 97) u107 107),Z2991,Z3980⟩,⟨Z1032,Z2018,Z3439,(R Z4105 u48 48)⟩⟩,⟨⟨Z309,(R (R Z1366 u31 31) u59 59),(R u63 (R u43 Z2394 43) 63),Z3763⟩,⟨(R Z614 u108 108),Z1546,(R u56 Z2756 56),Z3916⟩,⟨Z819,Z1860,Z3091,(R Z4018 u23 23)⟩,⟨(R u18 Z1083 18),Z2070,Z3498,(R Z4138 u48 48)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z1198 56),(R u34 Z2137 34),Z3595⟩,⟨Z403,Z1424,(R (R Z2539 u97 97) u114 114),Z3831⟩,⟨Z654,(R Z1629 u31 31),(R u56 (R Z2884 u55 55) 56),(R Z3943 u23 23)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1906 34),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4045⟩⟩,⟨⟨Z159,Z1260,(R (R u43 Z2196 43) u59 59),Z3644⟩,⟨Z472,(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨Z726,Z1746,(R (R Z2961 u123 123) u125 125),Z3964⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z3324,Z4069⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3722⟩,⟨(R u43 Z532 43),Z1507,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z789,(R u34 Z1801 34),Z2997,Z3985⟩,⟨Z1053,Z2041,Z3460,Z4112⟩⟩,⟨⟨Z330,(R Z1391 u123 123),(R u63 (R u43 Z2401 43) 63),Z3773⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),(R u56 Z2767 56),Z3920⟩,⟨Z823,Z1872,(R Z3096 u59 59),(R Z4024 u23 23)⟩,⟨(R u18 Z1095 18),Z2083,Z3517,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R (R Z2166 u108 108) u110 110),Z3615⟩,⟨(R u1 Z420 1),Z1432,(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z664,(R u95 Z1638 95),Z2921,Z3949⟩,⟨(R Z938 u23 23),(R u34 Z1922 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4050⟩⟩,⟨⟨Z185,Z1274,(R u43 Z2232 43),Z3680⟩,⟨Z512,(R u95 Z1474 95),(R u56 Z2654 56),Z3874⟩,⟨(R Z748 u31 31),(R u43 Z1763 43),Z2968,Z3969⟩,⟨(R u18 Z985 18),Z1985,Z3331,Z4074⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2327 u110 110) u125 125),Z3733⟩,⟨(R Z564 u107 107),Z1514,(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨Z810,(R u98 Z1826 98),Z3004,(R Z3999 u48 48)⟩,⟨Z1065,Z2052,Z3465,Z4127⟩⟩,⟨⟨Z336,Z1400,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3787⟩,⟨Z628,(R u127 (R u95 Z1592 95) 127),Z2788,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4029 u23 23)⟩,⟨(R u82 Z1109 82),Z2100,Z3553,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4161,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z1157 95),Z2117,Z3575⟩,⟨Z345,Z1407,Z2499,Z3809⟩,⟨Z634,(R u127 (R u95 Z1599 95) 127),(R u56 Z2871 56),Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R Z3198 u61 61),Z4035⟩⟩,⟨⟨(R u65 Z125 65),Z1239,(R u43 Z2177 43),Z3620⟩,⟨(R u65 Z440 65),Z1441,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z953,(R u98 Z1943 98),(R u63 Z3271 63),Z4059⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2276,Z3688⟩,⟨(R u43 Z522 43),(R u95 Z1487 95),Z2682,Z3881⟩,⟨Z778,Z1779,Z2978,Z3976⟩,⟨(R u82 Z1011 82),Z2011,Z3341,Z4097⟩⟩,⟨⟨Z300,Z1355,Z2348,Z3746⟩,⟨Z597,Z1536,(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z815,(R Z1850 u108 108),Z3071,Z4013⟩,⟨Z1076,Z2064,Z3493,(R Z4133 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R u34 Z2128 34),Z3589⟩,⟨Z400,Z1414,Z2525,Z3828⟩,⟨Z648,Z1618,(R u56 (R Z2880 u55 55) 56),Z3939⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4041 u48 48)⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R (R u43 Z2191 43) u59 59),Z3637⟩,⟨(R u65 Z450 65),Z1453,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R Z723 u110 110),(R u98 Z1736 98),Z2958,Z3961⟩,⟨Z964,Z1959,Z3319,Z4064⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1306 18),(R Z2300 u61 61),Z3718⟩,⟨Z529,Z1502,Z2700,Z3885⟩,⟨Z783,(R (R Z1796 u97 97) u107 107),Z2992,(R Z3981 u23 23)⟩,⟨Z1043,(R u56 Z2021 56),Z3445,Z4108⟩⟩,⟨⟨Z315,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3765⟩,⟨(R Z615 u108 108),Z1547,(R u56 Z2757 56),Z3917⟩,⟨Z820,Z1866,(R Z3092 u59 59),(R Z4019 u23 23)⟩,⟨(R u18 Z1087 18),(R u43 Z2076 43),Z3500,(R Z4139 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1199,(R u98 Z2151 98),Z3596⟩,⟨Z404,Z1427,(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z659,(R Z1630 u31 31),(R u56 Z2885 56),Z3944⟩,⟨Z917,(R u34 Z1910 34),(R (R Z3228 u110 110) u125 125),Z4047⟩⟩,⟨⟨Z172,Z1265,(R u43 Z2226 43),Z3661⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2647,Z3866⟩,⟨Z729,(R u43 Z1751 43),(R (R Z2964 u123 123) u125 125),Z3965⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),Z3325,(R Z4070 u48 48)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R (R Z2324 u110 110) u111 111),Z3724⟩,⟨Z546,Z1510,(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨Z791,(R u34 Z1802 34),Z2998,Z3987⟩,⟨Z1058,Z2042,Z3462,Z4113⟩⟩,⟨⟨Z332,Z1394,(R u63 Z2402 63),Z3774⟩,⟨Z621,(R u127 (R u95 Z1586 95) 127),(R u56 Z2768 56),(R Z3922 u23 23)⟩,⟨Z824,Z1874,Z3112,(R (R Z4025 u23 23) u48 48)⟩,⟨(R u82 Z1103 82),Z2089,Z3521,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u43 Z2171 43),Z3616⟩,⟨(R u1 Z421 1),Z1436,Z2594,Z3840⟩,⟨Z665,Z1644,Z2922,Z3951⟩,⟨(R Z940 u23 23),(R u34 Z1924 34),(R u63 Z3265 63),Z4053⟩⟩,⟨⟨(R Z190 u66 66),Z1277,(R u43 Z2233 43),Z3682⟩,⟨Z513,(R u95 Z1476 95),(R u56 Z2664 56),Z3875⟩,⟨(R Z749 u31 31),(R u43 Z1764 43),Z2969,Z3971⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3333,Z4076⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z565,Z1515,(R (R Z2748 u119 119) u125 125),Z3903⟩,⟨Z811,(R u98 Z1828 98),Z3007,(R Z4000 u48 48)⟩,⟨Z1069,Z2055,Z3467,Z4128⟩⟩,⟨⟨Z341,Z1401,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3789⟩,⟨Z630,(R u127 (R u95 Z1594 95) 127),Z2789,Z3928⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,(R (R Z3123 u108 108) u128 128),(R Z4031 u23 23)⟩,⟨(R u82 Z1115 82),Z2109,Z3559,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1166 95),(R u34 Z2119 34),Z3578⟩,⟨Z346,Z1410,Z2511,Z3813⟩,⟨Z637,(R u95 Z1600 95),(R u56 Z2872 56),Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,(R Z3199 u61 61),Z4036⟩⟩,⟨⟨(R u65 Z126 65),Z1242,(R u43 Z2181 43),Z3632⟩,⟨(R u65 Z441 65),Z1442,Z2623,Z3848⟩,⟨(R Z720 u110 110),(R u34 Z1719 34),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨Z961,(R u98 Z1950 98),(R u63 (R u56 Z3273 56) 63),Z4060⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),Z2281,Z3691⟩,⟨Z524,Z1490,Z2693,Z3882⟩,⟨Z779,Z1782,Z2989,Z3978⟩,⟨(R u82 Z1012 82),(R u56 Z2014 56),Z3385,Z4099⟩⟩,⟨⟨Z302,(R (R Z1363 u31 31) u59 59),(R Z2351 u48 48),Z3749⟩,⟨Z603,Z1541,Z2753,Z3913⟩,⟨Z816,Z1852,Z3085,Z4015⟩,⟨(R u18 Z1077 18),(R u43 Z2065 43),Z3495,(R Z4135 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u34 Z2131 34),Z3591⟩,⟨Z401,Z1415,(R (R Z2537 u97 97) u114 114),Z3829⟩,⟨Z651,Z1623,(R u56 (R Z2881 u55 55) 56),Z3940⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),(R (R Z3225 u125 125) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R (R u43 Z2193 43) u59 59),Z3639⟩,⟨(R u65 Z452 65),Z1464,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z724,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3962⟩,⟨Z967,Z1965,Z3321,Z4065⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),(R Z2302 u61 61),Z3719⟩,⟨(R u43 Z530 43),Z1503,(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z785,Z1799,Z2994,(R Z3982 u23 23)⟩,⟨(R Z1044 u23 23),(R Z2033 u48 48),Z3446,Z4109⟩⟩,⟨⟨Z318,(R u95 Z1368 95),(R u63 Z2398 63),Z3769⟩,⟨(R Z616 u108 108),Z1549,Z2761,Z3918⟩,⟨Z821,Z1867,(R Z3093 u59 59),(R Z4020 u23 23)⟩,⟨(R u18 Z1089 18),(R u43 Z2077 43),Z3501,(R Z4140 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z1200 56),(R u98 Z2152 98),Z3613⟩,⟨(R u1 Z411 1),Z1429,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z660,(R Z1631 u31 31),Z2912,Z3945⟩,⟨Z926,(R u34 Z1916 34),(R (R Z3229 u110 110) u128 128),Z4048⟩⟩,⟨⟨Z176,Z1268,(R u43 Z2227 43),Z3665⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),(R u56 Z2652 56),Z3868⟩,⟨Z735,Z1752,Z2965,Z3966⟩,⟨(R u18 Z982 18),(R Z1983 u55 55),Z3327,Z4071⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3726⟩,⟨(R Z561 u107 107),Z1512,Z2732,(R Z3900 u23 23)⟩,⟨Z794,(R u34 Z1811 34),Z3001,Z3988⟩,⟨Z1059,Z2044,Z3463,(R Z4124 u48 48)⟩⟩,⟨⟨Z333,Z1395,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3784⟩,⟨Z622,(R u127 (R u95 Z1588 95) 127),Z2778,Z3923⟩,⟨Z827,Z1875,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4026 u23 23)⟩,⟨(R u82 Z1107 82),Z2096,Z3524,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1234 u120 120),(R u43 Z2172 43),Z3617⟩,⟨(R u1 Z423 1),Z1437,(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2932,(R Z3952 u48 48)⟩,⟨Z949,(R u98 Z1932 98),(R u63 (R u56 Z3266 56) 63),Z4055⟩⟩,⟨⟨(R Z191 u66 66),Z1280,Z2239,Z3683⟩,⟨(R u43 Z516 43),Z1478,(R u56 Z2665 56),Z3877⟩,⟨(R Z750 u31 31),Z1765,Z2971,(R Z3972 u48 48)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3335,Z4077⟩⟩,⟨⟨Z275,Z1341,Z2335,Z3737⟩,⟨Z575,Z1516,(R Z2749 u119 119),Z3906⟩,⟨Z812,(R u98 Z1829 98),(R Z3015 u114 114),Z4005⟩,⟨Z1070,(R Z2058 u120 120),Z3488,Z4130⟩⟩,⟨⟨Z342,Z1403,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3800⟩,⟨Z631,(R u127 (R u95 Z1595 95) 127),(R (R Z2800 u114 114) u120 120),Z3930⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z3177,(R Z4032 u23 23)⟩,⟨(R u82 Z1120 82),(R (R Z2112 u97 97) u107 107),Z3560,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
