import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2574888 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16242221170) (lf 90119) (lf 90119)) (lf 1400875) (lf 8043744303020015894674) (lf 3457327)) (node (lf 112711552868493) (lf 7852236853) (lf 1558296054712582170) (lf 3359083)) (node (lf 963853893275631750) (lf 103916399665309) (lf 893029) (lf 138548666662936)) (node (lf 6509830173) (lf 13490512009) (lf 9298262528114529304756) (lf 133053121708086))) (node (node (lf 1543626759) (lf 11879686315) (lf 14564368533) (lf 3408193)) (node (lf 44532435656719) (lf 12953510069) (lf 68725718605853) (lf 3277173)) (node (lf 32437539397651) (lf 35738221944865) (lf 1908937) (lf 376867)) (node (lf 106113677893777) (lf 1679437) (lf 139104597410012) (lf 119859653066816))) (node (node (lf 13745036271623) (lf 62125695688749) (lf 118761685926038) (lf 3408207)) (node (lf 10403094675) (lf 864791196094234776) (lf 139103322218709) (lf 83572547584016)) (node (lf 120409073868947) (lf 1859779) (lf 138554371768524) (lf 1335402)) (node (lf 1466531) (lf 5436432399) (lf 3383707) (lf 1597546))) (node (node (lf 5033385995) (lf 63225878437907) (lf 123709622509721) (lf 3318163)) (node (lf 1237015) (lf 68723839311931) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 5839052807) (lf 134706483585203) (lf 1876014)) (node (lf 10846928731713944436742) (lf 123709085556881) (lf 3522847) (lf 14630559834)))) (node (node (node (node (lf 1138823) (lf 16912449642) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 5973385299) (lf 3309875)) (node (lf 139279) (lf 16443154611) (lf 120410684874907) (lf 3539307)) (node (lf 10330573015638421438472) (lf 139100906021021) (lf 1941733) (lf 102265050841116)) (node (lf 4362346513) (lf 15638143177) (lf 205616325509174) (lf 13087752250))) (node (node (lf 4764917767) (lf 12685025453) (lf 1761367) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12953510041) (lf 53332555702301) (lf 3309943)) (node (lf 50031738724379) (lf 175926222913568) (lf 1630362445917470794) (lf 12482723875)) (node (lf 123705863905425) (lf 7315628109) (lf 1139544861982818492) (lf 12885770304))) (node (node (lf 84122371432583) (lf 62126769446959) (lf 1777753) (lf 3162451)) (node (lf 14161207443) (lf 1414163272303001642) (lf 139103322218653) (lf 100065222246416)) (node (lf 981886983818403986) (lf 696393) (lf 1657386792527921200) (lf 16241680498)) (node (lf 434217) (lf 183623408467982) (lf 3522833) (lf 16241942642))) (node (node (lf 13624254603) (lf 133603213615283) (lf 15101272277) (lf 3490145)) (node (lf 5838675991) (lf 68723570860061) (lf 123709890961569) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 14430036103) (lf 134156727763122) (lf 16912449582)) (node (lf 819747502366670982) (lf 1728595) (lf 3260709) (lf 133055537627226)))) (node (node (node (lf 1204363) (lf 94569476931722) (lf 7852499029) (lf 3391803)) (node (lf 3154239499) (lf 1499191) (lf 120960977551514) (lf 3285391)) (node (lf 119307817394325) (lf 139101174472877) (lf 1908935) (lf 117658213859356)) (node (lf 53328528777233) (lf 1663051) (lf 1908953) (lf 12483076154))) (node (node (lf 13355786375) (lf 15906218125) (lf 5839151175) (lf 3293509)) (node (lf 7674638256168252833928) (lf 1499289) (lf 123709890977997) (lf 3219847)) (node (lf 6107127819) (lf 1597507) (lf 1941613) (lf 1597603)) (node (lf 1008894837687255184) (lf 13758980237) (lf 3195139) (lf 14362001475))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 53332287332377) (lf 3424599)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 8265136760400524181660) (lf 13087408144)) (node (lf 33537051025421) (lf 1679561) (lf 7852679267) (lf 12482723886)) (node (lf 1876137) (lf 6510223433) (lf 3490073) (lf 123159664394326))) (node (node (lf 11476885643) (lf 133603213598867) (lf 123709622395033) (lf 3195235)) (node (lf 84023517546404981246148614) (lf 68723570810909) (lf 123709823778976) (lf 13087473688)) (node (lf 157232310468630) (lf 7047028807) (lf 68727329415221) (lf 13087719478)) (node (lf 7046832169) (lf 120410953392339) (lf 3211559) (lf 15033253984)))) (node (node (node (lf 1597587) (lf 7315234859) (lf 16443416787) (lf 3277117)) (node (lf 385039) (lf 1396146124410372118) (lf 68725987057755) (lf 3482023)) (node (lf 1946378259) (lf 7084401006900703232156) (lf 1630375) (lf 10469851164)) (node (lf 53330676293657) (lf 99740291233316286277107722) (lf 1711436585663037500) (lf 138550948364346))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 119311441748167) (lf 3342663)) (node (lf 3422740499) (lf 12953395353) (lf 121510733455517) (lf 3473789)) (node (lf 120407060603027) (lf 811075) (lf 68726792478797) (lf 14631067738)) (node (lf 417827) (lf 15906611405) (lf 3350935) (lf 15033172035))) (node (node (lf 1812062219) (lf 1466419) (lf 14564384981) (lf 3473755)) (node (lf 99516339658901) (lf 102816283967642) (lf 9298167940976408625308) (lf 9664544784)) (node (lf 121508719730843) (lf 1876173) (lf 7718330419) (lf 14362001454)) (node (lf 1026919682631073954) (lf 7583965201) (lf 3408159) (lf 14362214486))) (node (node (lf 86321394720907) (lf 1482805) (lf 1794139) (lf 3178857)) (node (lf 118209782161559) (lf 106115557187765) (lf 13060808269526108487714) (lf 15369175064)) (node (lf 1318945) (lf 7047159881) (lf 16443662517) (lf 12214640694)) (node (lf 15637815465) (lf 133605361377491) (lf 3309867) (lf 1876074))))) (node (node (node (node (node (lf 155655) (lf 16913309820) (lf 155655) (lf 155655)) (lf 58827026571307) (lf 8929188018558074372242) (lf 3506479)) (node (lf 1171471) (lf 1482931) (lf 1558295504352788506) (lf 3391851)) (node (lf 1253401) (lf 139100906021045) (lf 958565) (lf 10940022812)) (node (lf 2214797329) (lf 14564335817) (lf 942167) (lf 138550679928886))) (node (node (lf 2617368583) (lf 12684992683) (lf 16443482325) (lf 3473729)) (node (lf 82209907429036952849072140) (lf 12282405017) (lf 68725987057749) (lf 3342709)) (node (lf 50029725442067) (lf 175926223011888) (lf 1908905) (lf 1335342)) (node (lf 123705863938193) (lf 5436448843) (lf 139104597409980) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 972895731106496662) (lf 3457359)) (node (lf 14161191059) (lf 1531963) (lf 123709890928797) (lf 85771570872336)) (node (lf 120409073868939) (lf 598083) (lf 138554371768492) (lf 917539)) (node (lf 1859747) (lf 183623811153990) (lf 3178761) (lf 917571))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 14564384969) (lf 3375457)) (node (lf 1677910035) (lf 33539064504349) (lf 1585320401323032608) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 12027664485213765386246) (lf 133605898215603) (lf 868398)) (node (lf 12282306727) (lf 123709085524113) (lf 3178789) (lf 15369715802)))) (node (node (node (node (lf 1204359) (lf 16241279088) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 7852433491) (lf 3326259)) (node (lf 3154255887) (lf 1548469) (lf 120960977617098) (lf 3244397)) (node (lf 84122774184073) (lf 106115557138589) (lf 2007269) (lf 105563585773596)) (node (lf 6509830161) (lf 14564270217) (lf 16443580633) (lf 117660227125306))) (node (node (lf 4765048839) (lf 15906250925) (lf 5973401683) (lf 3178821)) (node (lf 7674566190327676371080) (lf 1581239) (lf 68725987057693) (lf 3342711)) (node (lf 3959644179) (lf 12953559201) (lf 1630362445917470762) (lf 12483584058)) (node (lf 123708011454617) (lf 14027432139) (lf 1139544861982818492) (lf 12885819456))) (node (node (lf 110510650499207) (lf 62125695688721) (lf 53332287348821) (lf 3277139)) (node (lf 12013756563) (lf 1414163272303001626) (lf 139103053717661) (lf 102264245534736)) (node (lf 981886983818403978) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 1712209) (lf 3211543) (lf 16912449603))) (node (node (lf 10403045515) (lf 102816619585683) (lf 123709622493337) (lf 3514795)) (node (lf 3691175943) (lf 68723839311925) (lf 123709890896033) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 1646665) (lf 133605831098546) (lf 102266795671606)) (node (lf 1384489) (lf 63228026200147) (lf 3309861) (lf 138553095848026)))) (node (node (node (lf 1335435) (lf 1417261) (lf 6241820693) (lf 3473723)) (node (lf 3154239495) (lf 3691405351) (lf 120410617757850) (lf 3375473)) (node (lf 14563877013) (lf 139101174472861) (lf 1908903) (lf 119857237147676)) (node (lf 53330676293661) (lf 6107537483) (lf 16376463576) (lf 15369453626))) (node (node (lf 10134610055) (lf 26941189349391) (lf 5839151127) (lf 3342661)) (node (lf 1204243) (lf 12953493657) (lf 139103322218715) (lf 3375485)) (node (lf 6107389979) (lf 581699) (lf 68727060930667) (lf 14362001443)) (node (lf 1008911880453062808) (lf 14832771277) (lf 3260675) (lf 14362894422))) (node (node (lf 900812294115631238) (lf 106114751766673) (lf 53332287234073) (lf 3211609)) (node (lf 46731190542357) (lf 103366643826858) (lf 9298167940976811344028) (lf 117657408552976)) (node (lf 51131384569877) (lf 1745097) (lf 7852679219) (lf 12885426222)) (node (lf 1482925) (lf 7583965257) (lf 3522841) (lf 14362124374))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 15101272217) (lf 3260771)) (node (lf 118207768879251) (lf 68723570745373) (lf 123709555343520) (lf 117657945423896)) (node (lf 157232310468622) (lf 4899528713) (lf 13724904574675183108148) (lf 117659958689846)) (node (lf 1384615) (lf 133605092925651) (lf 3309863) (lf 15033303136)))) (node (node (node (lf 873787397950750854) (lf 4094042157) (lf 14295916693) (lf 3326269)) (node (lf 9664848010) (lf 12282388631) (lf 53332555816989) (lf 3506545)) (node (lf 1946378251) (lf 9298023808194401697964) (lf 127558517047462) (lf 10469900316)) (node (lf 53330676293649) (lf 120410282221707) (lf 1711436585662906428) (lf 12885450816))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 118211661586583) (lf 3195211)) (node (lf 3422773267) (lf 1581225) (lf 139103053766861) (lf 3506557)) (node (lf 102814874558603) (lf 1630403) (lf 110016824868412175078228012) (lf 15033172003)) (node (lf 811043) (lf 14832738445) (lf 3482023) (lf 15033983072))) (node (node (lf 2885804043) (lf 32439284441139) (lf 119311441764505) (lf 3490139)) (node (lf 117108525703317) (lf 1548349) (lf 1843297) (lf 9664593936)) (node (lf 121508719763613) (lf 1026937276964864194) (lf 7718199347) (lf 14630469678)) (node (lf 1368103) (lf 62127843418129) (lf 3440927) (lf 133055269191766))) (node (node (lf 112709673787531) (lf 4094074931) (lf 51133398212635) (lf 3211625)) (node (lf 118209782145171) (lf 106115557187757) (lf 1089996469384528034) (lf 10201415704)) (node (lf 2214830105) (lf 14027399367) (lf 139104664576213) (lf 15369420854)) (node (lf 1384585) (lf 120410953375891) (lf 3326251) (lf 917605))))) (node (node (node (node (node (lf 548871) (lf 917610) (lf 548871) (lf 548871)) (lf 58827831877675) (lf 8929206032956583854226) (lf 3522863)) (node (lf 1140973575) (lf 12685058227) (lf 121510733439179) (lf 3457387)) (node (lf 10330573015638421454868) (lf 103916399599773) (lf 1876195) (lf 10469359644)) (node (lf 4362346521) (lf 15638077641) (lf 942135) (lf 105565599039546))) (node (node (lf 4764852231) (lf 11611234445) (lf 14832803989) (lf 3506497)) (node (lf 82209907429036952849072136) (lf 1499317) (lf 53332555767837) (lf 3211639)) (node (lf 32437539397643) (lf 175926223011872) (lf 59930565173323) (lf 12214255651)) (node (lf 123708011454621) (lf 6241755211) (lf 139104597278908) (lf 12885729344))) (node (node (lf 40133852274697) (lf 62125695688745) (lf 118761685827734) (lf 3490127)) (node (lf 10403111059) (lf 33539064487963) (lf 139103322218701) (lf 10939924496)) (node (lf 837755303000948874) (lf 630851) (lf 130307430383788) (lf 1335408)) (node (lf 434211) (lf 183623811153934) (lf 3375377) (lf 1597552))) (node (node (lf 10403029131) (lf 102816619602099) (lf 119311441666201) (lf 3408225)) (node (lf 1677910023) (lf 68723570860085) (lf 1585320401054597152) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 14430052551) (lf 134156727894226) (lf 917550)) (node (lf 11342766215) (lf 123159329734856) (lf 3195173) (lf 14630600794)))) (node (node (node (node (lf 1335431) (lf 16912449648) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 6241853525) (lf 3522871)) (node (lf 3154239499) (lf 1482901) (lf 990912328639266970) (lf 3260781)) (node (lf 10805780631) (lf 139101174472885) (lf 1908963) (lf 10469531676)) (node (lf 6510092321) (lf 15638012041) (lf 2007273) (lf 119859250413626))) (node (node (lf 9597689991) (lf 12684992653) (lf 5973401671) (lf 3195205)) (node (lf 7674638247921714299016) (lf 12282306713) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 6107127827) (lf 12953460897) (lf 1630362445917274154) (lf 12885426211)) (node (lf 123708011454609) (lf 14832738507) (lf 3162371) (lf 133053792796736))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 53332287348809) (lf 3293523)) (node (lf 14161240211) (lf 1414163272302936090) (lf 139103053652125) (lf 105562780467216)) (node (lf 981886983751221386) (lf 1679555) (lf 1657386792259289136) (lf 16912769148)) (node (lf 1417379) (lf 6510223437) (lf 3277079) (lf 16913031292))) (node (node (lf 11476787339) (lf 133603213631667) (lf 14564368537) (lf 3539297)) (node (lf 5838659591) (lf 68723839311917) (lf 123709823844560) (lf 105563317338136)) (node (lf 2214813711) (lf 5436416071) (lf 2007157) (lf 105565330604086)) (node (lf 3288670247) (lf 63228026183699) (lf 3326245) (lf 15033213024)))) (node (node (node (lf 1597579) (lf 3288703019) (lf 14564368595) (lf 3506491)) (node (lf 122887) (lf 3691405335) (lf 1810525) (lf 3408241)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 1859783) (lf 123155772080156)) (node (lf 35736342700049) (lf 7181393995) (lf 2072701) (lf 12483117114))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 5839052823) (lf 3162439)) (node (lf 1812111379) (lf 1581237) (lf 123709890977949) (lf 3391869)) (node (lf 85232590957988797898440714) (lf 614467) (lf 62129722712141) (lf 14362632278)) (node (lf 319523) (lf 15906513101) (lf 3293443) (lf 14630469699))) (node (node (lf 900812294652502150) (lf 106114751733905) (lf 12691760790363645214744) (lf 3359067)) (node (lf 86321931657363) (lf 103366643826842) (lf 9298167940976811278492) (lf 119856431841296)) (node (lf 103914654638235) (lf 1876169) (lf 64329148424243) (lf 548910)) (node (lf 1876141) (lf 7584096337) (lf 3293467) (lf 15369683030))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 14564270233) (lf 3309923)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 119856968712216)) (node (lf 157232310435854) (lf 7047094345) (lf 16980549875) (lf 119858981978166)) (node (lf 1450153) (lf 118211795902611) (lf 3326247) (lf 133055940280416)))) (node (node (node (lf 1105927) (lf 7315267629) (lf 14832836821) (lf 3350935)) (node (lf 9664848006) (lf 12282290327) (lf 51133398294557) (lf 3539313)) (node (lf 3959660571) (lf 9298023808193998979228) (lf 1908841) (lf 133051376877596)) (node (lf 88521223381137) (lf 119860459299010) (lf 1711436585126035516) (lf 13087801408))) (node (node (lf 13356032135) (lf 1450033) (lf 118761685926086) (lf 3244363)) (node (lf 5570256915) (lf 1581209) (lf 121510733389981) (lf 3539325)) (node (lf 120407060603019) (lf 1663171) (lf 110016824881924623227781164) (lf 15033720928)) (node (lf 1368227) (lf 15906480269) (lf 3514795) (lf 1876163))) (node (node (lf 5033287691) (lf 63225878454323) (lf 123709622509769) (lf 3539291)) (node (lf 954862087250813074) (lf 35738222026805) (lf 53332555800657) (lf 133050571571216)) (node (lf 121506572181645) (lf 1630279) (lf 13651113095330339110962) (lf 15033172014)) (node (lf 30239724216359) (lf 62128917192777) (lf 3473695) (lf 138552827412566))) (node (node (lf 95118293082253) (lf 7852171315) (lf 1558296054712647754) (lf 3309929)) (node (lf 118209782145159) (lf 106115557187741) (lf 827491) (lf 10201464856)) (node (lf 2214830097) (lf 14564270279) (lf 16980549845) (lf 12214681654)) (node (lf 1908905) (lf 133605092909203) (lf 3359023) (lf 1876080))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279082) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 1744981) (lf 3162419)) (node (lf 3154255887) (lf 12148170901) (lf 121510733439131) (lf 3506539)) (node (lf 10330573015638421454856) (lf 139100906021037) (lf 1908965) (lf 100066027552796)) (node (lf 6509830169) (lf 14027399305) (lf 712759) (lf 12482797626))) (node (node (lf 2617434119) (lf 15906218155) (lf 9003002018649834406036) (lf 3522881)) (node (lf 114908697043081) (lf 12953510057) (lf 68725987057741) (lf 3252619)) (node (lf 50029725442059) (lf 1441187618913386528) (lf 59930564976683) (lf 12215148598)) (node (lf 106113677861009) (lf 6241787981) (lf 139104060407996) (lf 15369502784))) (node (node (lf 9740205152083120300038) (lf 35737416622097) (lf 118211594469526) (lf 3539279)) (node (lf 12013723795) (lf 33539064422427) (lf 123709890863261) (lf 9664053264)) (node (lf 981870491076804746) (lf 696387) (lf 1657386792527921232) (lf 16241279011)) (node (lf 368681) (lf 183623811121166) (lf 3457297) (lf 16241279043))) (node (node (lf 11476770955) (lf 102816485367955) (lf 14564384921) (lf 3473761)) (node (lf 3691192343) (lf 68723570860077) (lf 12986944727638820388896) (lf 10200924184)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 134156727894194) (lf 16241279022)) (node (lf 12282290311) (lf 114912656949392) (lf 3227941) (lf 14630649946)))) (node (node (node (node (lf 1597575) (lf 138554706460786) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 7852466261) (lf 3359035)) (node (lf 122891) (lf 2007221) (lf 120960977617050) (lf 3309933)) (node (lf 10268893321) (lf 106115557073053) (lf 15638225095) (lf 13087506460)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 2007257) (lf 123157785346106))) (node (node (lf 10134560903) (lf 15906349229) (lf 5973401623) (lf 3227973)) (node (lf 7674638256168252850316) (lf 1499305) (lf 123709890978005) (lf 3187075)) (node (lf 3959644171) (lf 106115489988768) (lf 1630361895557480490) (lf 12886237248)) (node (lf 864779649611399312) (lf 15906480331) (lf 3187075) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 53332287348761) (lf 3342675)) (node (lf 14161436819) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 9664225296)) (node (lf 1286173) (lf 1745091) (lf 1990771) (lf 12214255662)) (node (lf 1417385) (lf 7583965261) (lf 3424537) (lf 119861129461846))) (node (node (lf 13624270987) (lf 133602945163411) (lf 15101272265) (lf 3162467)) (node (lf 5838921751) (lf 68723839311901) (lf 123709823844512) (lf 10201096216)) (node (lf 1812127759) (lf 5973286983) (lf 68727329415253) (lf 12214362166)) (node (lf 7046766631) (lf 102158438002440724053245970) (lf 3162407) (lf 15369764960)))) (node (node (node (lf 1335443) (lf 4094009387) (lf 14832804051) (lf 3522875)) (node (lf 3154239495) (lf 3691307031) (lf 53332555817037) (lf 3457393)) (node (lf 1269787) (lf 139100905906333) (lf 1859751) (lf 15369207836)) (node (lf 53328528744465) (lf 7181262859) (lf 1711436585663037532) (lf 12483166266))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 12617969311018801217558) (lf 3211591)) (node (lf 1812127763) (lf 1482905) (lf 139103053766869) (lf 3416479)) (node (lf 102814874558611) (lf 680003) (lf 62129722712109) (lf 14630469667)) (node (lf 352291) (lf 14027432077) (lf 3326211) (lf 14631329882))) (node (node (lf 1138699) (lf 105564995944616) (lf 123709622509781) (lf 3391835)) (node (lf 117108257235091) (lf 103366643761306) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 121506840682651) (lf 1745101) (lf 7718330451) (lf 1597486)) (node (lf 1876149) (lf 6510223377) (lf 3359007) (lf 14362165334))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 8265118743802991411352) (lf 3342691)) (node (lf 118207768879239) (lf 95509714830349899516968988) (lf 1859683) (lf 123155503644696)) (node (lf 157231907782670) (lf 5436416009) (lf 16443662549) (lf 123157516910646)) (node (lf 11879653513) (lf 133605361361107) (lf 3244331) (lf 138553498501216)))) (node (node (node (lf 1006706695) (lf 7315365933) (lf 16443449557) (lf 3375425)) (node (lf 9597698182) (lf 100617260679318) (lf 51133398229021) (lf 3539315)) (node (lf 6107144219) (lf 1581121) (lf 1621353596925313064) (lf 138548935098396)) (node (lf 123705863938201) (lf 112163810721930) (lf 139104664527037) (lf 117660629778496))) (node (node (lf 1122313) (lf 35737416622125) (lf 972895731106496662) (lf 3359055)) (node (lf 5570453523) (lf 1384601) (lf 139103053766813) (lf 3383707)) (node (lf 120409073885339) (lf 1728707) (lf 139104127393965) (lf 868387)) (node (lf 1400995) (lf 8707854109071898132620) (lf 3547567) (lf 868419))) (node (node (lf 2885902347) (lf 32439284424723) (lf 15101272279) (lf 3244381)) (node (lf 954862087519248530) (lf 35738222026781) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 121508719730829) (lf 5839069255) (lf 134706483716307) (lf 827438)) (node (lf 30239724199943) (lf 62127843385361) (lf 3490079) (lf 123159932829786))) (node (node (lf 112710479126669) (lf 4094074901) (lf 1558296054712647706) (lf 3342697)) (node (lf 819738705199775878) (lf 139101174472891) (lf 860261) (lf 133051108442136)) (node (lf 4362346525) (lf 15638012103) (lf 16980549813) (lf 12214730806)) (node (lf 15637749897) (lf 133605361344659) (lf 3408175) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d72408c3f90879 0x14ea409c6d70496 0x9443a948158a02 0x92436648178496) (w 0xf0a40cc8170d8e 0xe0c1ad481b87aa 0x207e0438236903b 0x187c2ebc6bf0bad)) (q (w 0x187a411c1711043 0x208419348258d7e 0x20a60998170904f 0xca4313c5bf0c4d) (w 0xca42de86249057 0x45c16a482d8bbe 0x20c6099878e905f 0x17f2419c46506b5))) (q (q (w 0x63427248358d7e 0x20e62eb8662906f 0x1afc307483b82ea 0x17f641285fc8c1f) (w 0x207241ec3f90915 0x1afc349483f8756 0x210e1df835a9083 0x1a2a422c5bf0bc1)) (q (w 0xd2c29d862f0d4e 0x1a2e10082d68a77 0xca2423c8350d25 0x126c38d48498492) (w 0x1a642ee484b8fce 0xb7c38d484d8c02 0x214607b8444909f 0x634429c13302e5)))) (q (q (q (w 0x215e103823690ab 0x21660c681890dad 0x216e0e082710035 0x98c2f186af0c0d) (w 0xb8419146078396 0x217e426817290bb 0x21860c380e702e9 0x168a431c28304e5)) (q (w 0x187a432c223044e 0x12cc3d748678c1e 0x20fa434c7a10f46 0x123c27784f1082a) (w 0x1a9c317483f8922 0x12b6256834b0cbe 0x5d232fc5750ad1 0x1992435c3271042))) (q (q (w 0x6a436c6b50d6e 0x1aca437c7b30e6a 0x19ac33448718b82 0x138c43ac62510e7) (w 0x190e34c864290ef 0x180c322c66b0c89 0x21ee41c84e290f3 0x21f635a86b70c41)) (q (w 0x21fe09c813d0035 0x198c440c6bf0ca9 0x22162de86149107 0x1764308c6b70c21) (w 0x2216442865a910f 0x1e24395887f0f19 0x1edc39c801a90ff 0x4fc09b813b0e73))))) (q (q (q (q (w 0x220435947b790fe 0x1d343e6801a90ff 0x1e74397801a9113 0x1cf43dd801a8e5f) (w 0x1e24395801a8e7b 0x1314260835a8e57 0x20ce22d88329117 0x1802446c875064d)) (q (w 0x188c11c86018b76 0x52c0088148911f 0x5400c81448293 0xcf419f848a8297) (w 0x224e12c82ca9123 0x1db2328c6ad0ca1 0x6a44ac79f0b0e 0x1812393c7710e4e))) (q (q (w 0x161c3c146058b7e 0x226625d835a912f 0x177a44dc6b70d69 0x1cd40ec45bd8b7a) (w 0x18ac1a545df8faa 0x142428585a28e6b 0x200c3a681d8913b 0x72c2dc85ec8e9b)) (q (w 0x17b628585668b73 0xbfc16a489f8a0a 0x228e1fd84409143 0x22960de81c1053d) (w 0x229e19d833f088d 0x159a454c5870eed 0x21c431f48ab8aea 0x22b6447832690e3)))) (q (q (q (w 0x198c457c6bf0c7d 0x195a459c3c71163 0x15d42c948b58d6e 0x22e632185dc916f) (w 0x22f60ba88bb878e 0x22fe17082df0e3d 0x230638282ef0ed1 0x6a461c82d02e9)) (q (w 0x6a462c7230eae 0x1592452c8a7114a 0x5d2463c5050a16 0x1102464c239109a) (w 0x233622d88cb87ea 0x1a02467c5bb0d2d 0x81c16646bf8d7e 0x91c19448d185d2))) (q (q (w 0x2356447832891a7 0x235e033806d0151 0x14ac2a488410d01 0x1a06412868091b3) (w 0x1aca46dc87d0649 0x7f41c748dd8d7e 0xa0c14582d491bf 0x238e30f832491c3)) (q (w 0x178c472c6af0b59 0x824473c1cb000e 0x81c11d42038406 0x8dc2fe832691d3) (w 0x16bc2d6800691d7 0x16be44d86948b5b 0x185a34ac8670599 0x210431f45bf8b7e)))))) (q (q (q (q (q (w 0x1a5c2dd86228c2f 0x18fe25b88988b77 0x50424746978916 0x226634c86849083) (w 0x1a0a476c2070a59 0x14c42d346838d6e 0x8da478c2db11df 0xcfc2494847908e)) (q (w 0x1abc32448f3867a 0xbfc2d246498c56 0x1d9412386da91eb 0x23da47cc24911ef) (w 0x14cc2ce48f79032 0x23f628e859291f7 0x152a47fc3f90925 0x12c41ad49018a66))) (q (q (w 0x2416174870a9207 0x241e01c803d088d 0xd6a484c41d06b5 0x11741ad441f883e) (w 0x8a418c490b88ae 0x243e237835a921b 0x1e12488c259053d 0x105c1ad4913840e)) (q (w 0x164c1478580922b 0x245e25789028b03 0x246628e856d0b25 0x6a48dc2830581) (w 0xcba372c6f10dca 0x1acc2ce491d8516 0x239431545c18b82 0x239a472c34b000e)))) (q (q (q (w 0x13ba12fc25b04be 0x160248fc441082e 0xa7a490c5930a16 0xecc277492384da) (w 0x9b416c492589e6 0x24a617d82d6924f 0x24ae278838309dd 0x1382496c2db0b4d)) (q (w 0xd5c26a492f911a 0x19ac34d44d389a6 0x1a6e1fc844089ab 0x1592428c83310a1) (w 0x12cc2d249318846 0x7f60fe85929267 0x24d6223837d0881 0x24de1d983bb0159))) (q (q (w 0x24e60b8883909c1 0x24ee24983ad091d 0x15aa49ec0e902e1 0x1adc2ec493f84da) (w 0x250e44381729283 0x25160d683e109e1 0x47449e88870599 0x252622f8440928f)) (q (w 0xe7a4a5c22f0b41 0x2536247848b00e6 0xf9a4a7c2ef0649 0xd4c27684ef0346) (w 0x170432a495186ae 0x137a4a9c47d0b83 0x25561ea83c51162 0x195a4abc5330a51))))) (q (q (q (q (w 0x120441486579282 0x11ac1ad49418266 0x11a4487495988e2 0xe5408f8480921f) (w 0x1a1434c865892b7 0xe54297847d0d0b 0x257e41c84e492bb 0x4740b8496182e6)) (q (w 0x1b040be86e092c7 0x2bc016805492cb 0x1264240402d8162 0x25a644184e092cf) (w 0x2064194496b88fe 0x135626a866892db 0x152a334c26d0acd 0xf54271496f87aa))) (q (q (w 0x139445883c292e3 0xf1445c817492e7 0x25de16d82d692eb 0x151a4bcc95f02e1) (w 0xf543b2497b87aa 0x25fe0c386e692fb 0x1c124c0c5770ac9 0x18cc1a549838612)) (q (w 0x20e641c81708c67 0x18324c2c627129d 0xec220460d8c52 0xba4165403b887a) (w 0x151c26a84de930f 0x206c30b85469313 0x117c276498b87aa 0x263e44184e2931b)))) (q (q (q (w 0x26461dc83b509d9 0xd2c33786af0c55 0x264e2c3874e8c57 0xd2a4cac3d509bd) (w 0x19944ca462f8c5e 0x165a35ac6b50d6e 0x1d4235bc5470b5e 0x15d42d049958266)) (q (w 0x6c079897e932f 0xb3a391c7570e46 0x12405549998266 0x26760d186c69337) (w 0x267e1e583d909e2 0x12024d0c2b108ed 0x267427a49a38266 0xd2a4cec3cb07b2))) (q (q (w 0x17840ba46318c62 0x138a2f0c62901c2 0x269e1e289a59162 0x4cc08f89830ea1) (w 0x1926324834a9307 0x196a459c8b309c9 0x50c249465b8cd6 0xc9441286549353)) (q (w 0x109e06d84268cab 0x1682412c4b70b41 0x16843b449ab8982 0xb524d6c4950932) (w 0x6b436349af85fa 0x2240b949b18ea6 0x22445d81729367 0x26d604486c69177))))))) (q (q (q (q (q (q (w 0x7a213bc1c104ed 0xcfc20041e9837a 0x13ee0e184fa8803 0x101213ac1c104e9) (w 0x6fc1084405867e 0x100e19f84028423 0x1512139c1c104e5 0xcf41cf45458a12)) (q (w 0xe7619e839c873f 0x150a2a0c5090a81 0x70443145438a12 0x23de18f88f690c7) (w 0xe621b1c33306c5 0x6dc1064399866a 0x147e27f851e841b 0x98a281c5030ae5))) (q (q (w 0x140429e42638372 0xfbe19b83ee8a7b 0x782105c1b70415 0x6ec27c41e1836a) (w 0x15ce07988cc89f3 0x2542303c1b90c0d 0x6dc10148cd8986 0x16d62da80068407)) (q (w 0x1a2dbc5b7000d 0x16cc00345b18b62 0x16ce2f181ca800f 0x72a2f1c5e50395) (w 0x17a40e545e58bce 0x72e2f581ca8bcf 0x16221a5c62d0695 0x1aa42c445e98d4a)))) (q (q (q (w 0x162635585888bd7 0x171a2e7c6ad0b9d 0x19ac2e845c78d32 0x172631485c88ba3) (w 0x19ba2e9c6290ba5 0x1abc31a46298d5e 0x17be35785ee8c5b 0x18ea31ac6b10ce1)) (q (w 0x1ac42d8463b8d62 0x178e35885e28b63 0x17921a5c6b10695 0x1a9c31745e58d4e) (w 0x19ae34886728c5f 0x1a337c6910d19 0x1a442f340078d22 0x175633085d48bcf))) (q (q (w 0x16d2326c6610c99 0x198431845b58cc2 0x17d630e85f48c63 0x182a2fdc61d0bf5) (w 0x187430d460b8c3a 0x16de30e85b68c37 0x6a0dec1bd0035 0x6fc00d41c38386)) (q (w 0x7060e0801a837f 0x6a0e6c1cd0035 0x1d1400d461d8e92 0x19c6381801a8cc3) (w 0x6a339c7410035 0x340ec401b8d8a 0x4e00981d8801b 0x76200bc01703b1))))) (q (q (q (q (w 0xce427c41d98e62 0x141427d44f989fa 0x70e1a081c289f7 0x15120ecc7bd03b1) (w 0x1f2430e468d876a 0x19863e286608c3b 0x19ca338c70f0ce1 0x1b4400d46738f82)) (q (w 0x1a460bd89468037 0x261a34cc8b50c81 0xa6c43146a58252 0x4c00681c08d4f) (w 0x1aae1ca84828d53 0x2502356c2df0649 0x1c410846af872a 0xb5411182108d63))) (q (q (w 0x334368c2d90d8b 0xb1c29647038022 0xc9c2dd854a858f 0x1d0632b81728e63) (w 0x258c38281a31369 0x1d160bc80e902ea 0x15aa3a4c4171261 0x5ca3dec5670832)) (q (w 0x251e1e489319172 0x1b1c3828089023e 0x25460bc81ad034a 0x10f24c3c50d0b25) (w 0x261c3a449b58a2a 0x26e620e89b78846 0x1d843ab890f130d 0x1d5c3b0835b0aee)))) (q (q (q (w 0x1d841ad8981130f 0x195c24149bb8eae 0x16941178544937b 0x254a4d5c9ab137f) (w 0x1d4c45f85330942 0xaac3a887050ed2 0x9b43b288cd1356 0x1d8c1ca85870e9e)) (q (w 0x261c3de89b90eb2 0xfcc20a84190eb6 0xd6c4dd83e907ee 0x255a4c3c7570ec2) (w 0xbb42dc49ab91ba 0x26e6460832685db 0x4a42ce887f0901 0xcba4ddc2e90942))) (q (q (w 0x16ec19349c1861e 0x12844ad49c385c2 0x271e467854a938b 0xbbc4d849c987b2) (w 0x1acc0b9859d0112 0x256c32e8881108a 0x24940bc8533023e 0x26c62638705092a)) (q (w 0x69440b49cb8eca 0x1a4c4e2854b0e0a 0xf1432088af116a 0x1b1c3b285330112) (w 0x272c27683cb07c2 0x14a240bc395124a 0x256a4e5c6bf09ee 0x1c1446084a10b82)))))) (q (q (q (q (q (w 0x205c4c345c18b2a 0x267438248178ec6 0x27360678400933b 0x19da4e7c4f70ad5) (w 0x38c4e8c4f90b6e 0x5c44ab8095011e 0x1964422889902e6 0x47c4ad817b0cba)) (q (w 0x13c24e9c3950942 0x275626383e10346 0x1b1c044818312e9 0x1c14263899f13aa) (w 0x1b9c3ac80e913a6 0x1c843aa847308be 0x1d8c1ca87650a9e 0x1d4a40bc817130e))) (q (q (w 0xaac4c945c18b82 0x264e2eb88e292eb 0x193a4a1c9430599 0x34462499f8b6e) (w 0x15a24e9c013002e 0x276612c89d787d2 0x260c4edc99302e1 0x1d4c0bc82db01d2)) (q (w 0x277e1ec854a93bb 0x11cc373832b13b9 0x16941da84ed09e2 0x13143ac8575132e) (w 0x27764c388170ed2 0xb54169853f0d61 0xf124f1c5a713c3 0x279604489319262)))) (q (q (q (w 0x279e04483d91261 0x273e12c83e9139d 0x27744cb83b51319 0x261c40b8769098a) (w 0x14cc1ca89ba902f 0x27a617f85a693bb 0x1c14170813f0ea1 0x11024f5c94f064a)) (q (w 0x65449e49ed81f2 0x67c4dc49ef822e 0x1b9c239892502f2 0x1a74313884513de) (w 0x1d9447b85330a96 0xf841d586c70922 0x1da425887630796 0x175c30f89ea9373))) (q (q (w 0x27be2488117127a 0x13dc2cc856d0ac9 0x226c0d189571182 0x279c2ec86c70d06) (w 0x5e449d8117127a 0x249a4f8c7690a66 0x1cd2362c26d0d8a 0x16742cc86290822)) (q (w 0x10dc27c835f05c2 0x1a0c44d865112ae 0x1d7c3a285d90bb6 0x3a429983a10eaa) (w 0xd7c362875086bf 0xe6c4f883e90912 0x161c3a789ef0722 0x1da43b1854f0eca))))) (q (q (q (q (w 0x13b422484f102f2 0x13b423986e70962 0x12c44ba87531372 0xfe41d5848a86bf) (w 0x24f221bc4b1131a 0xcac3a981791326 0xb6c08b84730dce 0x169424884f109da)) (q (w 0x265c2ba83af076a 0x12c421b875906be 0xd7e4c388170eb6 0x166a244c369088d) (w 0xd741e146519136 0x1d1631383248d8b 0xf0a40bc87f08fd 0x14cc1ca859710e2))) (q (q (w 0x14cc1ca895290e3 0x1d64288843c92a7 0x160c3ac49758b06 0x10744ba8592930f) (w 0x1d841ad8423082e 0x25d61af87670eae 0x166a4dcc65708fd 0x205e1748129102e)) (q (w 0x11fa4f7c6430791 0x27c62cd86a50aaa 0x27ce2a386170785 0x16922e0c1ad0b81) (w 0x1b1421e49f58612 0x27de07084448d8b 0x16844fcc5310a8d 0xec06288c493f7)))) (q (q (q (w 0x1cc46249fd8882 0xec245848f018a 0x28061f889ff8882 0x166240bc4a1102d) (w 0x14cc2a34a039136 0x11a44ba84ee940b 0x281e3ab876106b6 0xf9c46685330b81)) (q (w 0x11a44ba84ed0eca 0x281c3ab876106b6 0x26fe4df85a08b83 0x17043b48a078afa) (w 0x1d5c3b0835b12ea 0x12422e0c75b0ec6 0x282e1c88a09822e 0x17042348a01130d))) (q (q (w 0x1d5c3b0835b12ea 0x122a234c35f0ece 0x15b435b45c18722 0x128409489f092eb) (w 0xca42dd854c93e3 0x47c250847e941b 0x284611e832e941f 0x1b9a509c037088d)) (q (w 0x6340c387530552 0x14a410c853c942b 0x14f63b089d28433 0xd8a324c64907dd) (w 0xf1440d89d3804a 0x2544724a1787aa 0x942db86389433 0xf1450b83ed00b2)))))))) (q (q (q (q (q (q (q (w 0xf5423e84811036 0x132c266835a942f 0xc4c50ec5a71437 0x6040c687050ea6) (w 0x1c1250fc7610eae 0x1d5c08f8983143a 0x138a4c1c4810ec2 0x287645a8665143e)) (q (w 0x274e1e289d30785 0x287e33188811305 0x165a510c1990649 0xfa421e4a238a66) (w 0x289640d847d06ba 0x111421e80c90809 0xfbc3268674944f 0x11f429480bd09f2))) (q (q (w 0x1acc44086bf12ce 0x2f44e8464d8b2e 0x11f42948059004a 0xf0c4e8c3c50902) (w 0x198c45788810d7e 0x274a514c39509be 0x192c31b83ef0692 0x9405e80070b62)) (q (w 0xf14240847d00b2 0x198c45788810786 0x3e422240bd89be 0x17401085b693a7) (w 0xcba515c3c70786 0x4f44624a2d8342 0x28be245849107f6 0xf1c1e1805d0731)))) (q (q (q (w 0xec61d880aa9463 0x1c8e39180f712fd 0x23124bfc0fd0911 0x41b14a3387f6) (w 0x27fe1fc89fe946b 0x10f251bc5b90cfd 0x21b42704a3986ca 0x84251ec59b1477)) (q (w 0x5c251fc2d9060e 0x290e0708a41908a 0x1112522c2ff05ad 0x21ec0b84a4786d2) (w 0x124406684029493 0x1c0e06787029497 0x29361a9837b144d 0x293e1a98365144d))) (q (q (w 0x1242528c3f91471 0x22d45074a538722 0xe7c2484a558bb2 0x25342018011019a) (w 0x295e45c83c48807 0x16024dcc9b902e1 0x12e41ad4a5986a6 0x1d143364a5b897a)) (q (w 0x297e1b3844494bb 0x29861e286170a95 0xba4271886d0b39 0xa0c13b486d8956) (w 0x296c3824a63853e 0x147c105836b10da 0x14ac33f85f7072e 0x15442dc85e512ae))))) (q (q (q (q (w 0x16740f8821b0ae2 0x14cc2a3854b0b2e 0x1c843af87610eae 0x199c46786630d7e) (w 0x125427186651136 0xd9423184448bcb 0x118c22c835a8bef 0x299607e8a4688b3)) (q (w 0x11b623a846d06b5 0x160223ac08f1431 0xecc40e4a198846 0x14842c0481d883a) (w 0x1c1425c8a5b14cf 0x29a63b087570302 0x1b161c884850d89 0x10f2525ca4b0915))) (q (q (w 0xd6c1ae839b1466 0xe4428e85211316 0x1d5c5008a2f0b02 0xb841924a338ec2) (w 0x12ac519870494d7 0x16143a78a6509c6 0x1da41ea85830eb2 0x28042c04a338ece)) (q (w 0x199c46785470a3a 0x16143a78a151466 0x1d941ea85830eb2 0x123a519c7670ec2) (w 0xe6c46283fb0272 0x14cc5194a2f945e 0xc9a519c7690eca 0x17044b94a6d85c2)))) (q (q (q (w 0x10e6224835d0872 0x23042e0c2ab0ea5 0x28bc38284ab0b3a 0x147421c851b03ce) (w 0x1d643a7854708b2 0x160c2c288cf1136 0x1d5c27286670cca 0xf5422487690ec2)) (q (w 0x1b9c233898694df 0x14cc5378a71830e 0x13ec3b38a330eca 0x1d6c3b487630eae) (w 0xa740f44a338eba 0x111428d803903e6 0x123c1cd89fc83d3 0x984473429d8916))) (q (q (w 0x149404a855d04ba 0x14dc1ea881b078e 0x6cc02a80a884bb 0x9741ae844501f2) (w 0x93c3a286470d3e 0xc1c3a988190ea2 0xb6c29e8311045a 0x16842d3856d0afe)) (q (w 0x151c2a68531047a 0xf5439087550ebe 0x1444222425d8eba 0x1d44422896301c2) (w 0x1ac12e81430d3a 0x231402b839b0922 0x1c1414e83e907f6 0x1484291835b145e)))))) (q (q (q (q (q (w 0x28043b087570a3a 0x9763ae8a1514ca 0x169c14f830704ed 0xa7429f83fb0876) (w 0x14f41b2851906b6 0x164c14781e9055e 0x1d3c500876504ba 0x1d842c185850eb2)) (q (w 0x1d5c27d87630ece 0x139212ec75b1466 0x9de1ea844914e2 0xa3e28e858b13f5) (w 0xb6c18887450ea5 0xa9429e853f0b4e 0x10e4147851b03c6 0x116423386e7030e))) (q (q (w 0x160c2c287590e9e 0x9dc3368667119e 0x1d843ab876507aa 0x1d6c3b38a3304ba) (w 0x9763ab84fb0eba 0x29a413bc5e50ec9 0x1da43b1876712fa 0x1b9c0c38276851f)) (q (w 0x25f42c1875908ce 0x1d9c14787690ec6 0xa3e1b281e884ef 0x1d6422c829d8a42) (w 0x9dc31f84bb0b06 0x1d843ab84fb04ba 0x9763ae875b0ece 0x9de2bf83030b49)))) (q (q (q (w 0xb4c16b80cb04e9 0xd4c1c285808a4b 0x179642289b28abb 0x147408b85470d3a) (w 0xeac2c086c70922 0x1574234835707c2 0xf2c27781790ec2 0x1da43b1853309da)) (q (w 0x1a7e12e875b0eca 0x12bc2588a6708d1 0x1d8412e875b0d3e 0x12c615581ae895f) (w 0xd743a7844501f2 0x45c0aa88bb0b0a 0x1b1c2d384911496 0xd5c1f083b50756))) (q (q (w 0xf2c27781790ece 0x1d6c25784b309da 0x7a4201415584ba 0x11a41a9838506f6) (w 0x12cc27684fb02aa 0x1d6c12e8757095e 0xe1604488c282ab 0x554257c45f130d)) (q (w 0xa7a0aac76704ba 0x1a7e07d825d84d6 0x233c2cb89190a8d 0x2316332889b0cce) (w 0x239e15282af0a79 0x24661a9835708d1 0x15324c3c88508fd 0x25b43a949c39386))))) (q (q (q (q (w 0x14cc46284e292db 0x6643b283d513f7 0xac415586e70ea6 0x1d8c3b385850e9e) (w 0x1d743b481550932 0xc5418b853c93fb 0x2856099820a9403 0x120c08b82d71329)) (q (w 0x14a429685570402 0x151c34988810d7e 0x1d9c3b183950a62 0x28042d3876507aa) (w 0x147424a849b0e0a 0x220450b49958a46 0x2624349836f115e 0xf541ca898b0a8e))) (q (q (w 0x14c450e89829317 0x1d941ea89951316 0x1d5428e85830a42 0x1d8c1ca87670e42) (w 0x262e4fe875d02aa 0xd6c4cac53f0b4d 0xabc500853d149e 0x1d643a7857d0afe)) (q (w 0x1c142c185850b26 0x1d9c3b084950936 0x1d743ab815508f2 0x138a50ec98b13fa) (w 0x6643b283d5143e 0x14f437387530a7e 0xabc15882ab06b6 0x16143ac874f149e)))) (q (q (q (w 0x164c2be857f0b06 0x1d5c3b384790ec2 0x1d740aa8763072a 0x262e50e898b13fa) (w 0x267624a84a11339 0x26341ae83cb13e5 0x160c3ac89b1144e 0x11a428e87650a66)) (q (w 0x1d9c3b08a670b02 0x5543b1839508f2 0x26c63b4898b1232 0x1a4c2a689511031) (w 0xf841ae83c3115e 0x26342778a270796 0x11a444585830eb2 0x1d5c28e85210eca))) (q (q (w 0xe5423c87670ec2 0x262c48c81550ec6 0x20ac32349199362 0xf843b283c31032) (w 0x24944c681790796 0x11a4445875306ba 0x1d3c52782ab03d2 0x24642c185850eb2)) (q (w 0x13ec23c87670ec2 0x5543b183950eae 0x41a234c9b11316 0x1cd41b980e102da) (w 0xfac1f685ad088e 0xd74012805907d2 0xf0c1e2896708fa 0x198c2e988af1102))))))) (q (q (q (q (q (q (w 0x1d543af84df0cda 0x160c3ac84990e42 0x1d8a1f5c4490ece 0x25f41f58919872a) (w 0x116423383a10dce 0x1d843ab85830eb2 0xfae234876702aa 0x16d429785f91429)) (q (w 0x9402c83ed0aae 0x1afc1e1848108fa 0x14dc33188af1102 0x1d544aa898909be) (w 0x16921f6c3d50e42 0x125424d87051402 0x1d943b183ed0a6f 0x55428e858b0a46))) (q (q (w 0x1d741f587690892 0x285a4a8c4690ece 0x22bc44083c306e2 0x1d5426f83ed0cc6) (w 0x25ca1f6c5830e42 0x78c0cc851b06ba 0x78e1898a010ea6 0x1c140f1858f0b49)) (q (w 0x1b9c22484950936 0xfb43b241e388ce 0x16143a7844903c6 0x13ec4be85830eb2) (w 0x1da40aa89510ec6 0x11a43b3875d07d6 0x220c24041e38eae 0x55448c81e287d7)))) (q (q (q (w 0x5563b38469095e 0x10f20f1c58f0acd 0x236c2cd43ed86fe 0x12be1ff856a88d3) (w 0x2f246dc5210b25 0x2f6390875512fa 0x24661ea85331311 0x2f60aa854f0179)) (q (w 0x28a232ac2e10ca9 0x1d9424c83d50a66 0x1c842a787630892 0x1d743b481550eaa) (w 0xc9443a84e492a3 0x1d4c4c4c19912ab 0x1d9416d831307aa 0x125424d85a50e0a))) (q (q (w 0x10a423386e7017a 0x15d42248763072a 0x10c423e40bd82aa 0x198c45788811036) (w 0x1d944c5c3d509be 0x1d643b183950892 0x26c63ae8951017a 0x26b44fec22f0b49)) (q (w 0xabc29e89b1092a 0x1d642c3874f054a 0x5544a88575017a 0x5b424040bd8eba) (w 0x1a4c4578881078a 0x14cc462854709c6 0x1d9424c839507aa 0x11f20b6c51d0ec6))))) (q (q (q (q (w 0x193444089518812 0x23142cb84df0d66 0x12641ca83d50a66 0x164c2b687650852) (w 0x153c3b1876902da 0x2204512416d82aa 0x10b44f9464d915e 0x1d941ea85331316)) (q (w 0x262e24c83950a3a 0x1d44240826d105d 0x198c16d82e11102 0x113c0cc84e108d2) (w 0xac415586e70ea6 0x12640aa85930ada 0x1d642c3874f1316 0x1d8c1ca876902da))) (q (q (w 0x233c4fc898282db 0xf5433186671102 0xc440c98752905f 0xa2c500853d0e0a) (w 0x1a4c4e587489307 0x14c41dc854706b6 0x138c4c185a50b46 0x1d5c1ea8521105e)) (q (w 0x14740fe83950ec2 0x1d940aa85750b26 0x7f429b816d0ec6 0x55405e816d0aea) (w 0xd2428f40bd8eba 0x178c350867b0a06 0x7c4140821b0bce 0x226c2a585970b3a)))) (q (q (q (w 0x137c3338665119e 0x153c1ea85331232 0xa06073817082db 0xd261dc83af0915) (w 0x1c843af816d0ec9 0x14de0aa84490ec6 0x1da4350c4bb132d 0xfe422c83490a6e)) (q (w 0x14de0aa87610eae 0x1d7c3b2844902d9 0x1d8c3b481550e42 0x6cc058416d8eba) (w 0x2074118838b11ee 0x16942d1863f097e 0xca4192823d05b6 0x664270866d0c4e))) (q (q (w 0xabc37387530a7a 0x15d415282b10556 0x1d642c3874f02da 0x1d743b087570a6e) (w 0x11240aa80bd0eb6 0x25e4070844682db 0x123c08b84490872 0x119c373818712fa)) (q (w 0x18ac27c438b87f2 0x66417089548873 0x9b437387530ea2 0x5542b482b10556) (w 0x161c3a784490b1e 0x5b424a838b0eb2 0xf540aa80bd0eb6 0xe5c10545378eba)))))) (q (q (q (q (q (w 0xc944ab852b05c2 0x198c27c86270d7e 0x13942fd86750cda 0x66410986330c62) (w 0x11dc3a9853d06d6 0xac415582af0dce 0x153c3aa875f054a 0x1d3c25384a30892)) (q (w 0x12541c587590b0e 0x55405e875b02da 0x1d8c299875d07aa 0x13921c5c537082a) (w 0xe2c3b243978332 0xd2422c438b8ed2 0x239c3a7447787f2 0x8bc23b87590b0e))) (q (q (w 0xe2c2ba89970b4a 0x1d843ab816d092a 0x5b60aa80bd0eb6 0x1d942b2853312e9) (w 0x1d8c28e897d0a1e 0xe2e21e84950ed2 0x23fc09e81810e09 0x1c8c35988af0d8a)) (q (w 0x23142b684e30b2e 0x11044ff84950b26 0x1da429983d507f2 0x27fc1fc838b0eca) (w 0x113c1cb438b8ec6 0xac415586e70ea6 0x14de13682d4872f 0x27ac16d82e10ea2)))) (q (q (q (w 0x19b40cc8627064a 0xaac1cb86e70ea6 0x1d3c1ea81550562 0x5541c587590b0e) (w 0x18fa1c5c7650ed2 0x1d5c4ff83f907da 0x27f44cb43978ec2 0xa94290853d0c7e)) (q (w 0xe5c3ac85870e9e 0xe2c2ba859303fa 0x1d5c05e875b02da 0x2f63ae81550ec2) (w 0x15a20b6c3d51409 0x1a821c5c57904d2 0x159a1cbc45908ee 0xd7a1f6c565139a))) (q (q (w 0x11de0aa80bd0a42 0x22bc44086bf13a1 0xe5443885970d66 0x1c843aa87630a66) (w 0x164c2b687690a9e 0x5541af846f08ee 0x11a2315c75b017a 0x11a2350c7531182)) (q (w 0x178c27982eb02f2 0x1d4c40c821307c6 0x19ec15782ab0a7a 0x1d642c3851f0e9e) (w 0x233c2a581f114a2 0x14cc35b85970d72 0xdac390875f0ec6 0x164c2bc856d0ed2))))) (q (q (q (q (w 0x5541af846f08ee 0x1a8229ec0bd0c56 0x13cc0bc81a3035a 0x14f41e583d90d8e) (w 0x11dc2c9856d0ed2 0x55405e835f08de 0x5e40d2896c88ef 0x11de23b87648a7b)) (q (w 0x13b427783e30a79 0x188c40c89c68a7b 0x13bc29e83e3034a 0x3a4461453d89da) (w 0x1d8c299853c8c57 0x1c1424a846f133a 0x55405e835f0942 0x1a8623b87690eb6))) (q (q (w 0x161c3a782b10961 0xf8c3b185330a7a 0x13b427787590796 0x12543b286a113fe) (w 0xd7c237876908ee 0x3fa23bc0bd02aa 0x15d446d44b18012 0x2f41af846f08ee)) (q (w 0xba44f840bd82aa 0x11de503835a82ab 0x5da29eca5b0921 0x35c06846a18266) (w 0x1ade1a984d081af 0x110235cc3ad1211 0x2602362c3fd01f6 0x50424946c787e6)))) (q (q (q (w 0xa14139470587fe 0x120432b81768e43 0x135427247238266 0x10123abc5470ea3) (w 0x22141664415882a 0x13c4237888a8ebb 0x1914343475f89e6 0x1d8e3a089c48ec3)) (q (w 0x6f23b2c12908fd 0x111201cc0390192 0x10b4272476988c2 0x191c336882f878e) (w 0x22161ca848090e3 0x1672460c3950ee9 0x17f411b421d843a 0x2466175832491cf))) (q (q (w 0x25b611f82430b65 0x25d6170869514d9 0x4b609681310b69 0x25f626384c306b5) (w 0xb74192498189da 0x8fc12181ca85bb 0xb5c14282d89307 0x5c00987269317)) (q (w 0x137a4cec00d0ef6 0x240a1f5c13307d6 0x3342454903883a 0xe5429749ad8922) (w 0x271e441847c9363 0x22c41e249cb89c2 0x26763bd899c9163 0xb524e0c2531381))))))))) (q (q (q (q (q (q (q (q (w 0xc2c4ce49cd84e2 0x3040b549d1861e 0xe3401640c182ce 0x169a0ffc0b103fe) (w 0x12ba1c6c2290456 0x12be3b8872710b6 0x27ae13485790acd 0x27c617d82f91339)) (q (w 0x27ce16b80cb05a5 0x27e615982b91339 0x123a4fec11f02e5 0x28642c949ff8c7e) (w 0x10f401c84449403 0x240410388468073 0xd6c20e848e908f 0x1a5634a8326940f))) (q (q (w 0x15ac2b2828904e5 0x285e1fc856a942b 0xfe42b282890ad5 0x2864139856a9433) (w 0x24ec5034a1d87f2 0x287e1b2835a940f 0x139e48084d509cd 0x16942d183b909a1)) (q (w 0x28a612586ca944b 0x11122fec5fd0469 0xb02517c38906fe 0x28ce0fe828b0656) (w 0x111c2208365140d 0x28fc16a4a07914e 0x96c17282c8947f 0x24460ed891084b7)))) (q (q (q (w 0x1532528c5750cd1 0xf543ab4a6787b2 0x29a61ec86d68eaf 0xf54458c8b109c9) (w 0x29c612488c294df 0x29ce3d1818b0d99 0x29d63cb811d0e35 0x230a53bc4ab09c1)) (q (w 0x161c3e74a7981ce 0xf541e24a7b8eea 0x82c2da85f894fb 0x4c006872a94ff) (w 0x1012395c0170f26 0xf12540c487082e 0x185e1ca89010c2e 0x5c3974a8387b2))) (q (q (w 0x2a163d3800d0026 0x1492543c28b05a5 0x105c2004a89860e 0xe7e49d839e9517) (w 0x13408a4a8d8926 0x2a3e4328210809b 0x169c548c2270a89 0x2a3e54783570846)) (q (w 0x1392141c283150d 0x22bc1e24a8787aa 0x2a561ca83c29527 0x5aa54bc3950789) (w 0xede26384f1076e 0x11f41ae89ef0cb1 0xad415d800c93df 0x13bc49284d69533))))) (q (q (q (q (w 0x2a762ba85a29537 0x275a54fc3b90a89 0xd4c26b49d78ada 0x13dc2954aa186a2) (w 0x168c54f85a49547 0x110401d80fe953f 0xf841f1835a954b 0x2aa609e8490954f)) (q (w 0xca2555c0510229 0x4a44c34aad8c3e 0x2abe0398144930f 0x2ac62bf83030b45) (w 0x98a559c13f091d 0x17cc30481e10392 0xb3401180bb0b6a 0x183c11a82370592))) (q (q (w 0x81c191861f106a 0x8dc02c82cc8047 0x8c30f88350c1e 0x14aa011c2070646) (w 0x12542d34059840e 0x1826290835a8393 0xf9a55ac0730299 0x13b455bc35306ae)) (q (w 0x202255cca010b02 0x22944374abb872a 0x1bfc22787f490df 0x2afe1c38052957b) (w 0x19ca140c17b0501 0x1fe454c8013002e 0x782560c2bb056a 0x19ec2f7834b000a)))) (q (q (q (w 0x13fc0f7851f0cf2 0x14e1c08052800b 0x1dfa1c0c8ef0a95 0x9544ce48ef87aa) (w 0x12d441f4ac384a6 0x2b1e48584f2958b 0x5ca564c09902e9 0x11744814acb8132)) (q (w 0x1fc18c85a6959b 0xd0427d43bd877a 0x1a36115868c89f7 0x27e2540c0cd1501) (w 0x216453949f98552 0x1ae619e86b890b3 0x1aa22bdc57b1049 0xe0c52646a9802e))) (q (q (w 0x21460078850904b 0x19224a6c8911299 0x6dc53f4649866e 0x100e4488402949b) (w 0x272040c0810779 0x1aa204dc09b0012 0xeec040409d83b2 0x1fdc0c0871e8103)) (q (w 0x1aa63c9872a877b 0x512395c0331425 0x13820a2c0090016 0x226c47d4a1390e6) (w 0x14cc2954a738cca 0x29fe116832e8a57 0x10602080850149 0x295a042ca370a3d)))))) (q (q (q (q (q (w 0x31416a4a37872a 0x1ac635882d494af 0x2a4a342c6850a5d 0x22044e24acf872a) (w 0x131c4854ad18d66 0x2b561ec890095a7 0x3400980170385 0x99404e4ad78a0a)) (q (w 0x6f600b81bc84cb 0xea56cc3f90ac9 0x4642db4adb87f2 0x3942db41198236) (w 0x2b7609f84908237 0x24024f6c3e913d9 0x9922d7c8fb0b5e 0x2b7e16c82d7060a))) (q (q (w 0x2422570c26d05a5 0x110422388a706fa 0x242628e8a6686fb 0x2a1a571c8cf15a9) (w 0x1a4c4804ae590e6 0x11fc4eb859a95cf 0xaec15a8ad693af 0xa941578ad695d3)) (q (w 0x2bb618182d495d7 0x2bbe038807511fd 0x1be400980170dc9 0x5d2578c6f9001a) (w 0x252c2d24af3886a 0x5c00681be9297 0x2bde08e871295eb 0x1c6257cc17310a6)))) (q (q (q (w 0xb241658207023a 0x2bee57c85d90c22 0x2bda57ec3950fbd 0xbfc1694af78266) (w 0x168e17f85a295ff 0x245600789150075 0x2c0607780e70de5 0x2c0e3b582070ef9)) (q (w 0x4c00b800d0e79 0x6440c786c0960b 0x2c1e08f87088323 0x2c0437480e90ee5) (w 0x2c2e54b877c9613 0x2c360c181870dad 0x2c3e11b884d10a5 0xf12582c7ef1609))) (q (q (w 0x14b243cc23710f2 0xfe45034b118722 0xdfc1c488109627 0xdec1c188108713) (w 0x2c5e04c883a962b 0x2641e44b1992e2 0x2c7612483269637 0x147a58fc1850649)) (q (w 0x2644644b2183de 0x1a8604c86a09193 0x2c8e12380871185 0x98c281860b0d45) (w 0x12fc2d2426384fa 0x9f63ee87cf0e22 0x140e2c285870fb5 0x141e28585070b25))))) (q (q (q (q (w 0x182e47c88190f55 0x162351c1f504ad 0x7dc12b48198a66 0x15a20fbc0af0156) (w 0x31c22048f984da 0x2c9e129832e964b 0x1b4a3aec75d0901 0x5e41e580a1015e)) (q (w 0x2ca63138a208143 0xbb2595c4a30c61 0xf5448042ed85d6 0x129c2518632965b) (w 0x2cae2538b2a965f 0x128c2a883dd0871 0x23ec2cc8901094e 0x1884311889b119e))) (q (q (w 0xde42724439864e 0x2cb21eec3dd0a8e 0x10e2596c623119e 0x2cb419344398a66) (w 0x28604180a0965b 0xd8a1d4c3a90a75 0x14ba29dc5b70c72 0x183c35f82cd1416)) (q (w 0x282e09785ac8c73 0x13cc27784c3154d 0x2cce4ea89591663 0x5fc3e886d30e22) (w 0x1f540bc818d0312 0x2cd60c286f30f66 0x100259bc25114cd 0x2c2259cc56b0f7a)))) (q (q (q (w 0x22d44eb4b3b857a 0xc3c2ef49d79136 0x12d40d2883e967b 0x1f5408b811d0e22) (w 0xc2c59e483f8f66 0x2cfe4438176967b 0x20fc3e74b41859a 0x2a9c279483f8266)) (q (w 0x2d1606788629687 0x2d1e09984991491 0x7225a4c2bd0de5 0x21cc2a584e30a62) (w 0x7263118625119e 0x1f745a5c5750b49 0x2d3e32b895a969b 0xc9c30f85d71365))) (q (q (w 0x175c0b94b5184a2 0x175c30f8b1e96a7 0x2d5e08e82ca96ab 0x13bc278846b154d) (w 0xe6651a839888d7 0x179627185e50cd9 0x177a51ac2bb0bbd 0xf545244b598622)) (q (w 0xb8421c881896b7 0xa4c16444398492 0x1f5a5aec2351033 0x187c35f87d90872) (w 0x1d643e987b1064a 0x81c3eb443985c2 0x20d43078b5d16bf 0x1f641248a6d0c3e))))))) (q (q (q (q (q (q (w 0x1e7c59a82e10ee6 0x2d863c587590fba 0x2d7641a860f16b9 0x2d2242ec61f10b9) (w 0x180c5a4c5bd10c2 0xb245a4861496c7 0x2645b1823b0526 0x1dcc5b0878b0eb2)) (q (w 0x282e0958a0a9693 0x16cc5058b3f059d 0x77c14b829303ba 0xb1414a8176967f) (w 0x2cfc5b1823a858b 0x1d6439987d30f62 0x26417282e70ee6 0x1e2c3ee87591692))) (q (q (w 0x1d643c58b5f16c2 0x180411d4b498fa2 0xb345a08613052e 0x16f416282ce96c7) (w 0x8ec2ff86030c22 0x2d8c17382e5167e 0x1ccc3e987b10132 0x1d645af883f0ee6)) (q (w 0x1e2c5b08b490fba 0x20fe24c859a858b 0x13c427984c7121d 0x2d2614982ce967f) (w 0xc8a5b0c2490fb1 0x81c5b08b5d0c3e 0x2d8e3b98b5d8fae 0x1d643b98b5d0f15)))) (q (q (q (w 0x284c3434b5d8f3e 0x1f5c37980590332 0x164c27b844908da 0x133425f852107da) (w 0x14c424a84cb1436 0x1f542ba8a9d1696 0xb6c28187d10f66 0x1e7c5ae82df0e22)) (q (w 0xb143ac87730f16 0x284e1868b588997 0x137a5acc31115d1 0x112411d84e10142) (w 0x1a1c2c9860510e6 0x8ac11885210d12 0x14c42a2835b00b2 0x2a7424a83b9082e))) (q (q (w 0x15a427b8b590b4a 0x15d43d987d51156 0x2a72050c7d7040e 0x13dc5ac80590a62) (w 0x2d645a2856496b3 0x96416486131132 0xb143eb82070aea 0x2062309c7590f16)) (q (w 0x2845ac86890b7e 0x1f5c10386131156 0xb143e884cb0ee6 0x1dcc281878b0eb2) (w 0x24c04685b48c27 0x24e0678272811b 0x1514455856503a6 0x2d2c3eb83b916b2))))) (q (q (q (q (w 0x1d643c58575153a 0x132c162861305b6 0x15241ba851e9033 0x87e10d821f0a96) (w 0x140c12c82930141 0x2cec30682988143 0x206434487d10142 0x132c16287730a06)) (q (w 0x16d214cc78b0eb2 0x186417b81250242 0x9f2090c1cb0bce 0x77409082e30266) (w 0x284167829903be 0x81c2a285bf0426 0x20643eb83b90d12 0x140c2ba8a9d1696))) (q (q (w 0x1e2c39987d30f62 0xb142ca87590ee6 0xb6c265831f0fa2 0x132438840a18c26) (w 0x48616d82df1696 0x1e2c281879f16c6 0x28416287590ee6 0x222c48788da824b)) (q (w 0x177c54e8b4b0a7e 0x1f5415a82bb1426 0x28416285750f66 0x13ec28d40a1824a) (w 0x1dcc0508502824b 0x84e42682368143 0x9f624c813313ad 0x9f214cc3950eb9)))) (q (q (q (w 0x268a13ec1331126 0x194c22a42c5872a 0x92459642e38696 0x81c16442f785c2) (w 0x132e24c897088ab 0x1f743e884390f15 0x1f443cf818d0f3e 0xca41ea81c88873)) (q (w 0x179e24a89708393 0x1a720e4c2490391 0x1034472460d9056 0x139405d83790a6a) (w 0xb342a6854b12e2 0x183c46788730592 0x188c3128091012e 0xf5419388eb0c3e))) (q (q (w 0x1ec416d87d90492 0x1d6410387330fa6 0x1e7c3e887d70f16 0x2440e487d88123) (w 0x10e43cf87d10eb2 0x2463cf87d1031a 0x175c04bc09910a5 0x72604c8b0e8177)) (q (w 0x15f42988b111495 0x10e625989330b4e 0x25d229ac39511d9 0x243c27746138266) (w 0x9245af86128c33 0x1f743e787d90eb2 0x98a309c79f0f16 0x258c16580b90aa6)))))) (q (q (q (q (q (w 0xe9c1ba84ad023a 0x166448085490822 0x183c44d88cf11f6 0x187c31086230bae) (w 0xa443e987b114da 0x11e417084db0142 0x24430987d70a66 0x1f643ee878b0f3e)) (q (w 0xdd4124875886eb 0x222a1bac7d90f3e 0x81c0e444ad87c6 0x1f3c3c587590fae) (w 0x184e5b087588393 0x11aa0e4c1c90f3e 0x1a0c21c446b8352 0x23ac2ff82db0242))) (q (q (w 0x1f5c103809910ae 0x2443cf878b0eb2 0x1e7c30981c906ea 0x1bcc15880a08123) (w 0x2463cf8091030a 0xa9c59e8b270bbd 0x48605080910542 0x13920e4c247103d)) (q (w 0x88c18e42a19076 0x8ea153c2d505b2 0x176218ec175109a 0x10cc41c437593ae) (w 0x26e221cc96b09c2 0x10ae21c842b085e 0x10e64578af3078d 0x17fe3368663108a)))) (q (q (q (w 0x1394217842d1179 0x21c435442d8bfe 0x184e2b686508bff 0x1b6a2ffc2470bfd) (w 0x24e2328c3d707aa 0x161c3644653823e 0x1f4e2c3877e8f17 0x29c240cc5870dd1)) (q (w 0x3a4564483b8132 0x7640098af4917b 0x24ce2ba83ec91db 0x24e600b8013028d) (w 0x25d618383031609 0x172e07885b10b95 0x2002329c49b0ca5 0x1ac41694a13918e))) (q (q (w 0x91c04588ea8d63 0x25be124896e9497 0x25c257ac3d50f55 0x21aa587c96f09aa) (w 0xe544b34b1185de 0x2cee4228172965b 0x187c41a82970471 0x1c6c177880c967b)) (q (w 0x2d660358146968b 0x2d7638d811f0fcd 0x21d64b888751091 0x27f25afc62711a5) (w 0x24e416c4b61969e 0x12542714b6391da 0x2d9e42289fc96cb 0x2d4e30f811716a5))))) (q (q (q (q (w 0x9f2215c1330855 0x264a5b4c61105c2 0x83c16b4b6b85be 0x2dbe03e816696db) (w 0x2dc6004800b028d 0x2dce19288491689 0x2bb6009826515d9 0x1c725b1c09d16c5)) (q (w 0x4cc3b54b758956 0x2de603f816296ef 0x2ad25b7c31716dd 0x58a060c3bf0182) (w 0x5ca55ac4b901b6 0x2dee16f811d1326 0xca459ecb3d1185 0x6dc0da823a96fb))) (q (q (w 0xccc19a894696ff 0x2e0e03c80aa9703 0x59a5c2c5211435 0x225c3ee40c18182) (w 0x2e1e0f381c2912f 0x1dfc5c4c5870fb1 0x2e3613482d49717 0x1aa618b83150d51)) (q (w 0x4c00680170cc1 0x202424c87e4971f 0xc6c11681629723 0x12542988b0e9727) (w 0x2e5e0c0870a972b 0x256a4ccc2071331 0x1a144d14b998936 0x1d844ab4685840e)))) (q (q (q (w 0x2e6e43f85968ec3 0x18725cec22111d9 0x3400980170b0a 0x4740b9461d933a) (w 0x2d9e5b3865c973f 0x279a5d0cb990302 0x2ce24f3c395023e 0x2b5a5d1c09d002e)) (q (w 0x27f25d2c311061a 0x1b0a43dc49b10f6 0x2a7a5d3c1810316 0x2ce25d4c1d3061a) (w 0x81c4024bab813a 0x2d9c4e24bad8f2e 0x28a6514879696cf 0x1c525d7c5870bbd))) (q (q (w 0xbec5934bb182fa 0x1bf40cc87aa964f 0x6340c386ec9767 0x5c56b8baa976b) (w 0x4c00687389757 0x94c5784739802e 0x2ede0c581870d82 0x2ee60c381810dc1)) (q (w 0x1ce25c7c7fd171d 0x23b457f47398fc6 0x1b840cb86c295ff 0x12ac38d41918322) (w 0x94c5c74bbb901a 0x2efe04c89fc977b 0x61c3604bc18e3e 0x63c38d4bc38316)))))))) (q (q (q (q (q (q (q (w 0x45c49e4bc58dfa 0x2f2632b8884978f 0x2f3608b8bcb82e6 0x5840b3842501b9) (w 0xc3c1858738884b 0x2f4604e88aa979f 0x2d2c4a5830d174a 0xcc491430d8aea)) (q (w 0x4860d0812097a7 0x2fc22884530c91 0x198c4cc847f09c2 0x175c1d18611116a) (w 0x20a44a08b470bb2 0x2fe0998499030e 0x25063cc81330fd5 0x25e24e0c1a11381))) (q (q (w 0x214c3f34bd5822e 0x2645374bd78f2e 0x1e64103880894df 0x2f6e1d7849097b3) (w 0xa8604c83d50541 0x29ce2558a7309c1 0x2a4e33183d71525 0x4c0ec800d0379)) (q (w 0x7660708b40837b 0x2f76384811f0f19 0xa625efc099046d 0x20a438942998266) (w 0x217c11b4be192c6 0x1bf422787d890bf 0x2f9647d87e697c7 0x152436c53310d9)))) (q (q (q (w 0x2f9e05480af070e 0x1aa25dec2551779 0x48404846a98612 0x295e0638a568243) (w 0x15725dbcbb71769 0x13fc042455d86aa 0xea628083a8810b 0x17fa599c19d1665)) (q (w 0x62459145ff8312 0x279e0be89e69647 0x87a29ec8f30a79 0x6e412f421f838e) (w 0xe0e1c1855c84bf 0x21ea2aec1810ca5 0x160c2ef46538302 0x2fa611388ec90f7))) (q (q (w 0xe3a57fc09d15fd 0x8841084beb86ba 0x2fbe29987f097db 0x17725f8c33f0ac9) (w 0x92c36c4ae395c6 0x1c7a5f9c207175a 0x12843844bf58252 0x60c3614bf78f1a)) (q (w 0x21c0be89fc97f3 0x27f636f87eb0e3e 0x1c6a5fdc17b0e3d 0x25642794bfd82f6) (w 0x25940bd8bf897ff 0x2fe644287d692cb 0x1b5a600c3d9108d 0x13825d3cba71762))))) (q (q (q (q (w 0x2ff437e4bb18932 0x300e0bd871497fb 0x1c224fbc35d13ed 0x1b7a602c78d138a) (w 0x27643b24c078112 0x1d9630788810596 0x2d5a4ecc24b1801 0x242c48f4b5785d2)) (q (w 0x247e1f088a7154e 0x78251cca3906b5 0x178c30385f10006 0x140402c40038372) (w 0x9ec0f6800309fa 0x2664166823b0436 0x1a0c300820710ae 0x4cc2ec85dd0c22))) (q (q (w 0x7b612c89988373 0x126c4b888831109 0x6e404b421b8252 0x169a27ec0990373) (w 0xc4c278832f0d1a 0x30143ca45e38992 0x3ec45146078f32 0x65e0cb86cc8d1b)) (q (w 0x1baa451c0990475 0x1892600c7850332 0x28ec41f4ae595ca 0x33c5314a3b8932) (w 0x126447d40cf853e 0x30261ea8a94980b 0x302e16b830715d9 0x2bb6605820f15d9)))) (q (q (q (w 0x6fa2d4c5310b51 0x302e16b82d504d6 0x1bb22fec5fd064d 0x6345cb4197832e) (w 0x303625f848e972f 0x1e82605c3091815 0x1cba607c7a90d56 0x1a6454a4c11831a)) (q (w 0x1ebc255870a9827 0x32c066856a982b 0x66c0cc86c0982f 0x30660c687a68337) (w 0x28fa2f1c1a50bc5 0x117c2834a3f84d6 0x30761cd848a9837 0x10f220dc41b0229))) (q (q (w 0xf9a60fc33f0676 0x50c2484c218706 0x9244474c238736 0xfec420488f9092) (w 0x307660e894c9083 0x1222612c2490a91 0x81c2974c2781c2 0x30ae22f8c1e9853)) (q (w 0x25324ecc08b13b1 0x10fa616c35707ee 0x9444ef4c2f86ce 0x30c617788fa93bf) (w 0x287e4088c1f143d 0x246e0fe891b0acd 0x30ce0eb81d10581 0x1df438388d10ed5)))))) (q (q (q (q (q (w 0x1e5c6188798986b 0x2d2a61bc7090f2a 0x13ba519c5751466 0x16ec1914c3992fa) (w 0xcfc00c8a149877 0x30c06e4a158682 0x45414680de987b 0x304e609888481bf)) (q (w 0x30fe40488850fd5 0xe725facbf50fd5 0x2f943f243ad875a 0xe54103887897cb) (w 0xdc01984449883 0xde04b87e48067 0x1e843d489dd0f5d 0x1b0a4eec7ab0e16))) (q (q (w 0x11fa621c18902fe 0x39c1c24c458266 0x1e1437586cb04a2 0x5e40d2819f0346) (w 0x2f0c58686f6870b 0x1abc5a387f0961b 0x2d1e0c687a88d5f 0x6343d04c478fe2)) (q (w 0x304e0998c129893 0xb844d1887f11f5 0x1fcc3ef87f115fa 0x1e9c4be4c4b8f46) (w 0x5ec3764c4d93ba 0x6143704c4f8e16 0x4a4174875c98a3 0x66437d4c53872a)))) (q (q (q (w 0x14cc1634c558f52 0xe5453587ab11f6 0x22043368627110a 0x199444d86630d7e) (w 0xb845f24c5789c2 0x1f9c35a8c598f42 0x315c53587a88d6b 0x316e270866d0c4e)) (q (w 0x6343d583d507d5 0x1ad462d8c47072a 0x22c43c43eb89b6 0xb6c50884e68d6b) (w 0xb1616287e689cf 0x22041ca82c71109 0x22443042c78d7e 0x68415586d50eea))) (q (q (w 0x30da508c66d108a 0x1e643ca870915a2 0x30de0c2879c95a3 0xdd214cc2070531) (w 0xdd657d809704b2 0xa6438c809902fe 0x2be214cc2e10266 0x2bdc04c88d1110e)) (q (w 0x2c7c073882295f7 0x224e44989d6963f 0x115429789cf08f9 0x22043078395040e) (w 0x2a4c27149cf8d7e 0x1b5a549c3d70116 0x66e0cd86f7032a 0x224a62dcc490fbd))))) (q (q (q (q (w 0x224e30f86210c1e 0x2ee05e80bb0c3d 0x219e165886714d5 0x2f21ebc3d70bc9) (w 0x247458245e58132 0x28e64638a38923b 0x2a5214cc2990179 0x10f44578c5d86ba)) (q (w 0x254c47d83e90d66 0x226429a4c5f87aa 0x318e1f184f298c3 0x164a139c3fd04e5) (w 0x130c26385070c12 0x1c6c5d68c528c13 0x3132629c2c3100a 0xa6624a8aa10532))) (q (q (w 0x14841b2855f03d1 0x131c304897d1472 0xa64632c4c3189b 0xde404242998a0e) (w 0x319e1e88648810b 0x2204439847d09c6 0x103c535861f0c4a 0x166c29c839518ae)) (q (w 0xf34633440f8b3a 0x21cc23e84e30812 0x103c35986bb1102 0x212207c39518ae) (w 0x240426f816d03e2 0xb1c1ea86630d26 0x1eac3d487a30a66 0xb8417282e70e5a)))) (q (q (q (w 0x16fc05c82ca810b 0x19742ec8829081e 0xb140998b69031a 0x317c3d5854f0ff6) (w 0x224c19240b98852 0x2e43d48133031a 0x125414c80851896 0x2e606386a6810b)) (q (w 0x7c62998b9b1109 0x221204dc09b00ed 0xdd214cc8fb10fe 0x2f454d81790132) (w 0xb160998495136e 0x22142998c610cb1 0xb141748c530e32 0x319405e84950266))) (q (q (w 0x184413e42c58a0e 0xeec0ff427d8bb2 0x143c2b242c78766 0x39c05f43758b26) (w 0x16fc0f68566817f 0x2214342865d09ee 0x1aba0f6c133072a 0x1df41ea818701ce)) (q (w 0x7b440287f10df6 0xa544cc41ed857a 0x1c8c3bf865d0b7e 0x4cc1ca81f1110a) (w 0x39c58c41f18132 0xaf437d440f830e 0x20143f8877d081e 0xaac0f6856d03e2))))))) (q (q (q (q (q (q (w 0x214a0f6c495017a 0x7c6271866d108a 0x21604282c503d9 0x15942b382b504e5) (w 0x69459f41ed8556 0xb162838c6484e7 0x5e453682490179 0x1a161ba843c8a73)) (q (w 0x14e2353c4170846 0x2a6c62c86bd0c4e 0x31343d087e7092a 0x14e604287e30d4e) (w 0x1aec4398c4912e1 0x125429c87df18b2 0x266a29cc0850fce 0x5e457d46af8066))) (q (q (w 0x1c4c54d80bd0fca 0x1aee04282c50d4e 0xcbc15a82bd176d 0x14cc462897102f2) (w 0x125415d8bcf0fca 0x1f7c1ea84d30a72 0x21604287e70d76 0x1a9c19281791535)) (q (w 0x22fc61f865d0c4e 0x3194042849517ea 0x268a29cc0851006 0x20241ca818d131e) (w 0x125429c87f707aa 0x21440687af0fd6 0x2a6c0d689fc8a73 0x226429784f70e92)))) (q (q (q (w 0xe5432e8659108a 0x2fd44048c3f17b2 0xb0c05e87eb092a 0xb1629c8085058a) (w 0x196432185e514f9 0x1fdc40483951346 0x20343f58495058a 0x5fc6284085810a)) (q (w 0x14e622f8084858b 0x112424a83eb1895 0x1fca1f5c0850a72 0x2f429a86bb97de) (w 0x268c32c88990fe2 0x1f7c3f88395092a 0x14d629985348e47 0x20143fd80bf0efd))) (q (q (w 0x103c3be40bf8dfa 0x198c35f85350df6 0x2f405f83d509be 0x125421482ab0a9e) (w 0x2fe23387230892 0x2f941ea8a1109cd 0x1384332889b0fce 0x2fc37a87e5030e)) (q (w 0x112424a872308ce 0xfac042853909a6 0xfae1ea87e6817f 0x1f7a273c39512ad) (w 0x61c4b44535812e 0x20241ca84951346 0x119c38084490fd6 0x21405f85390fee))))) (q (q (q (q (w 0xf8c0d484f2810b 0x14e61b38850817f 0x1d72391cc550fe1 0x2bf4103812905be) (w 0x1c52428c7f10e2a 0x21fe5cb87a302fe 0x224e06a80f30229 0x297a35bc3510d6d)) (q (w 0x92419148c581fa 0x1e8c42880bc8647 0x148444548518fbe 0x15d42c9850712d3) (w 0xb1c04d81cc9337 0xeec0d982c114ca 0x194457b8a488137 0x384087810d0162))) (q (q (w 0x218c455850f088a 0x8a4432809b0562 0xecc1dd828b0632 0xff420b84d1144a) (w 0x21441d681fd0d0a 0x52424a85750b26 0x21fc16180851336 0x141c5c280851336)) (q (w 0x26e04285750b26 0x4360cd81970f45 0x318a087c3750885 0x105c21e4197835a) (w 0xee4290850f06b6 0x7f40f68ba5153a 0x26c2ba85070b26 0x222a04dc0850586)))) (q (q (q (w 0x213c3d5419b88ba 0x1d7410380bc83db 0x1fc438a8afd0252 0x273c33142c788be) (w 0x137c1ea8bb28633 0x4a43b2444389c2 0xc6633183190e32 0x138426f83d51789)) (q (w 0x125416380bd0632 0x289416d84670892 0x117c0428575083a 0x2ca433642c78136) (w 0x112424a87a109c2 0x15d420e8a2505b6 0x1bd4389818f010a 0x117c16387df08ce))) (q (q (w 0xaec39c43198136 0xb1c18c8ba90622 0x26c22f841d144a 0x1972163c0850aea) (w 0xc4c23e87a71652 0x22741f4839505b6 0x1f8c46387f90df2 0x12541638a1b0fde)) (q (w 0x118c233845f010a 0x30ac26740858136 0x15942ba834d069e 0x21404dc341067e) (w 0x20245a78bc0810b 0xb1462742c78e3e 0x1c7c0bf87ae858b 0xe5450787188633)))))) (q (q (q (q (q (w 0x2b443c2434f88fa 0xe541ec86b488bb 0x182c3d487ab0d9a 0x201448485928e73) (w 0x166c1ca856d0db2 0x220444d88cf08fa 0xc9c30f86210c46 0x184c310475d85de)) (q (w 0xbbc1f483270d0a 0x2a0c36146138eba 0x1b323aec7190e36 0x184c3d487ab13ce) (w 0xb1c30580990eba 0xfa42b686848c27 0x220444d834f0b36 0xbbc4a7861f0c42))) (q (q (w 0x2640738a708ecb 0x1c1c38d86e1109f 0x2645b347658eca 0xb1c3b2870b0f52) (w 0x24dc1148ae08ecb 0x51c49c806b00e2 0x1b1453282a700aa 0x1d9415782a504da)) (q (w 0xd7c22e86130352 0x141c5508085092a 0x117c35384d702f2 0x21f458e445d89a6) (w 0xbbc618835f0c27 0x1c4c3d087e50fce 0x2a8424a845d0fd6 0x1a9a22ec17909a6)))) (q (q (q (w 0x2d743b146a788be 0x2645b04763900a 0xfa41a7476582f2 0x17641ae88b5087a) (w 0xf6408f81731176 0x5e43b187650db2 0x92c3ae434f8132 0x2641a7871b0d86)) (q (w 0x28a163c179058e 0x21142e4817302a2 0x92c2a585af0d3a 0x1f9c36a853307b2) (w 0xb1c3f587130fca 0x5e422f835f0132 0x1a9c54d845d035a 0x134c22f8aa1092a))) (q (q (w 0x5461ca8a928147 0x291a163cb251549 0x2f2436c434f81ee 0x1b321afc3d702e6) (w 0x1b420a8c7a902a2 0xfa44f743d790b6 0x248a22ec441088a 0x6fa269c1e701fa)) (q (w 0x2b8429b8071026e 0x1e140c6878e8b93 0x1d7609b81c28d4f 0x25f23b2c3d51009) (w 0x28e4283855f053a 0x130c263845f0c12 0x25c41908900853b 0x1a1c35f88730d26))))) (q (q (q (q (w 0x237447d432187aa 0x1fc43f984e7098f 0x6fc16946098fee 0x16ba428c85b026e) (w 0x139c12483d50642 0x1e143cb878f017a 0x2122190c7950f32 0x1fcc2d7c4e70d02)) (q (w 0x1a063fb87f10f46 0x26c43d488491009 0x19b433186270d7e 0x8040bc868109c2) (w 0x70c09d82d7084a 0x2732431c44909ee 0x1d72431c863026e 0xe543b2475d8276))) (q (q (w 0x2f23b2c3c9078e 0xe2c14e849510c6 0x141422c83bb08ce 0x2641af868090c7) (w 0x45c0ab80ab10b2 0x2c5c270435f892a 0xd7c21281790d02 0x111c070802f017a)) (q (w 0x218c00583690e56 0x119c22c881d0776 0x14141c589b50892 0x28c14e84f70642) (w 0x1bea1afc495010a 0x1a063be8805081e 0x2cea431c75d05a9 0x2ac32e88590132)))) (q (q (q (w 0x125408b815708fe 0xcc01782d510fb 0x1382463c0bd148e 0x1fda391c7f10e46) (w 0x14a422188dd8d76 0x22643318723072a 0x45c23f86591102 0x231c224846705aa)) (q (w 0x133c1d983bb10c6 0xd7c1f484170ac6 0x28c14e84f70642 0x1a021afc495010a) (w 0x443684681910a 0x23aa163caa5058e 0x7dc3d4860b0132 0xecc100806d12ba))) (q (q (w 0x158c0e184cf05b2 0xb1c1f483fd082e 0x2ed405e80850642 0xafc24a84f70c12) (w 0x28f4404472395d6 0x15a4100856d1362 0x138433186bf05b2 0x20c1ae876490c7)) (q (w 0xb4407f8077088e 0xb6c431827110b6 0xb462708663115e 0xe543d48b1d1009) (w 0x189c16883e91396 0x13dc5da84e10cda 0x2d185b6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,18943669321190374361728577888852500514),(22,515043509127709532471063355532),(25,118761685377159),(27,10552519453158706372640),(28,7969961822627082592394),(29,118761685926023),(32,82209907429036953385967623),(38,65289410570967669760229511),(41,896308694488260742),(44,13355929156955920621615),(64,76472122120488911333630093),(66,1094496220117393467),(70,14942159963120948363279),(72,117660630597718),(73,950361788171845811),(75,1288079525166833696),(77,1094496220117393603),(78,1026919683100868776),(80,117660227911766),(81,9298253509369731408028),(92,12483715223),(93,176477723648032),(94,46),(95,1013428676904296593),(96,39216688545572550453213186462837874828),(103,8929174493463661822102),(107,64383048328715367900954771),(111,534854175943384603354314457224),(134,1008911879848984609),(135,9003105601441398145174),(140,15089733908563463725062),(141,123615100178949695544115210),(144,963872585375948886),(146,133056477839526),(150,14942272563556993163270),(162,102265051635847),(164,119859250954395),(165,107214867234971),(168,475412499994174883708998639648),(170,940939013525403965817992208413),(182,13577366650333239771233),(200,702645114417979425),(203,1013428676904624273),(205,76472970819354333613318338),(220,282282671080314557490545295374),(222,1026919682631073959),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(228,1360122824748253201),(229,14905419600110310195234),(230,873793445264703622),(236,5571186958676338622478),(240,1324087979945549830),(241,133605831155890),(244,1044959372861169862),(246,864776897878794299),(248,29319845736435870559633422),(251,62871226944392128122437772),(254,16376332457),(255,70427603630808318149271692),(257,2170465435547780508135207559380998),(261,10994520702001000833034),(262,10994736881380184383498),(264,11544125578),(265,1292559484488859662),(268,7383693401798483610300883088785451),(269,34156102444244243623182365),(270,14020088496554242351149),(271,1657522582549143597),(301,11585118260682304167978),(302,842273746773524627),(303,2028404386284037923462673126735878),(305,4317051569788667977746),(306,8412557571359201657000),(313,8412728721889943888029),(314,1089971177462849682),(315,139102986395829),(318,86749393237972751969910843),(320,1288059731944095769),(321,12550840490),(327,1044959372861169865),(332,37783101309053563839152154),(334,8966131051249465311389),(336,4169401058203879604246),(339,76169411027718040785748122),(354,105563586494497),(355,65289927305000408841404568),(360,6957779319338084479782887497365132977443401425355080400061859102435508271),(366,1441187618846318624),(369,247614909629780805311978291224),(374,123617277192009961460531234),(379,309519165923789298674753200160),(390,9335147001365575245992),(396,1135012669683630113),(398,1734183115005916004366),(400,623989486730117525500345409594),(401,1441214007528095791),(420,130306826453197),(421,14499591248083033849922),(423,118761685459079),(431,41875611054850116383228091369761767515),(433,1468220762355195910),(442,1099011914238410951),(446,8412710711340798935190),(448,111230510447942460804562992),(449,138554707157193),(450,68008940267284170283630647),(452,1094502817254269129),(453,133604757168309),(454,139102986313901),(459,76473524235186244270350530),(460,6694002338150520328914122431856711),(462,14631403723),(463,986403780739416202),(468,307042076882487431396084695084),(470,14832845003),(472,62871706699349633019265160),(475,8301958174457740894356),(478,1135030261869674529),(491,8965991420965225054342),(494,111234162421339913628229664),(501,119853277724753),(502,9003105606939157643476),(503,12470512451469814947858),(512,981902380739747986),(513,8929215044004330766540),(514,1089990970819895442),(519,4169401060403439853593),(522,1089990971155439762),(525,65289853522512868277403784),(527,9039931536143424225474),(530,465519862336850895076083253388),(531,73752592536779443454320793),(533,3579082731498989117472),(534,436896997979717646),(539,1094498419207758029),(540,15238298682211642376206),(545,12987372602589373497432),(554,11585037196439035723823),(556,1026940026482163906),(558,65289927034732198289293326),(564,4612208486566060326944),(565,8412728728487013326993),(566,1026940025743884441),(570,247613398103517356855681761295),(571,9335079442972044492994),(580,118211594076295),(598,76472970819354333076275345),(599,601707171482019217629267410998),(600,819738705199775883),(611,13392899209596144156732),(613,12987070839973862924320),(617,1094492919501873287),(618,3023201),(627,13356005721448725102683),(636,23757471843),(637,1982691),(638,34458333872108710631170080),(641,16242098231),(643,1876184),(655,197919140020264),(658,8929070911221921120426),(661,13356005721448725102634),(666,86446461225628507155324960),(667,1094478076094898330),(668,8412683683695116361863),(669,212947450041573385342862573574),(670,8412701696994047139994),(672,16913375436),(673,16913375404),(674,15906472108),(686,436899197539819542),(697,118211795427475),(701,1139544312226996437),(704,9298249011818089087188),(708,224308023181366),(721,1139544861982597307),(724,1139544860908814445),(726,14351864145614343323654),(727,309519165923793816568434384928),(728,14499438098204019736582),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,3023169),(734,3514655),(735,3547451),(736,12281446446),(739,3481873),(740,73449401725068868234485894),(741,1744450650320982378149293051691014),(743,3449113),(744,3514649),(745,3547417),(746,3318043),(747,3383583),(751,963869287847886934),(752,238054401114126),(753,139103321989277),(754,15),(755,1585388572453380128),(756,215511930159158),(757,222108999925814),(758,133606032556210),(759,3186983),(762,3350823),(763,14430052502),(765,3350827),(766,19647258394225192691089440),(767,292766964282212369),(768,3481903),(770,3547439),(771,12766281925972358037562),(772,76170591218472206100815932),(773,105562780344367),(774,202864257794080),(775,3383611),(776,3416379),(777,14056927926662726017056),(779,37783101309053013345042446),(780,8412728728487684751520),(781,3350845),(782,8929251052458102587560),(787,3547457),(788,3187043),(789,3210026229191667818510),(790,3187015),(791,14647165200672710262850),(792,14942313105852063088706),(793,15052993570294320398402),(794,3219811),(796,1022604971449958754996294475818),(797,3219787),(799,9335079443522806939842),(801,3481935),(802,3514703),(804,282280555275775397087943393298),(806,1022603762376592208827599511626),(808,9664471121),(809,436899197002948622),(810,1562817794536857632),(811,2842911),(813,3514715),(815,139104530088114),(816,80273610948720),(820,1099011914909311159),(821,3285347),(823,3285357),(824,702641815480746012),(825,80273610948714),(832,856709518918522714012843892762),(833,3416427),(834,1099011914238451922),(837,103366643630123),(838,986407080079843475),(840,3210003717241516040217),(842,19647258443765338347929626),(843,76472970792326687528386754),(844,2842959),(845,1094495120471548054),(847,968376736504135827),(848,1288079525166833686),(849,12886352044),(850,11585118278274758623261),(851,1008911882129981473),(852,1139514620849135674),(853,1558304301049856026),(854,1441187618846146589),(855,534855084408654759800486330503),(856,103366643826860),(858,2951812344557387202577),(859,1008927827197239452),(860,1026942225639629000),(861,123153691811936),(863,3383659),(866,1094493471136735379),(867,133605831139541),(872,102816283836554),(882,684627416971264024),(897,14161502355),(898,1094495119531794579),(912,851282596369686674),(913,103678991188683160358599686158442154712923115586424173627399954492),(915,819735405792378934),(917,118211594018951),(919,864771402066083904),(920,34156139261156903793066016),(922,14315123807345938333762),(924,7084198292682883588138),(926,1008886590141939808),(928,190767415115790),(930,238048629981216),(932,133605831188693),(934,1135006073687965820),(936,1661881594719895584),(939,4169450606599229603872),(942,1022419930287661190),(943,9335079445721091948704),(944,12359881541468409315402),(945,539789009847581242009411887118),(946,1504255607963172878),(948,1013428126947156118),(965,100065222516752),(987,707150362641645626),(990,133605831123122),(1001,12214730839),(1032,1094495120471548102),(1033,1008885488952279089),(1034,13429788191944845393964),(1035,4612208486017445355549),(1036,100065759387672),(1037,1504264404458881094),(1038,1026942225639678146),(1039,1360113478899417105),(1040,2629919),(1041,176473763954710),(1042,1089990971021205705),(1043,1292568831210160160),(1044,1288079525166710806),(1045,238048629882912),(1046,157784281055264),(1047,106397794988025603334340622),(1048,1008908577555570715),(1049,8412692696941886718105),(1050,3383599),(1051,1585320401054597185),(1052,194065949999126),(1053,508942495175147542),(1054,1094495670428688586),(1055,14020088509750865256508),(1056,990912328974688403),(1057,4787213233618450788608549353701516),(1058,3547423),(1059,309519165923712734181814820878),(1060,1441214007527989280),(1061,981870488190722141),(1062,2482463),(1063,4169256924873861890073),(1064,601697498931764154283123097734),(1065,1288079525166710798),(1066,10551974509357860085774),(1067,11142315338119512449038),(1068,123158188392481),(1069,8965991420966902775942),(1070,1855551770315939888),(1071,1771099123350495248398),(1072,1288082823433101326),(1074,139104596893867),(1075,37781330209935160542232602),(1076,8154325639884241059904),(1077,2398346971950310670350),(1078,309519165923789306921090285597),(1079,6752183951195412414550),(1080,15938423776683032313870),(1081,3514721),(1082,4169401060404110942240),(1083,1445708812874547232),(1084,2951812344557387202574),(1085,963869287847886963),(1086,2497984306411610403265439336535336464392273967),(1087,123158188490785),(1088,3383643),(1089,2892123),(1090,1558304301117038618),(1091,2580767),(1092,1134987379708313724),(1093,9335079445721964413122),(1094,1589806406616612896),(1095,4169256920475211399182),(1096,14765744323),(1097,65289927079803932852248712),(1098,117660630564928),(1099,138552827887740),(1101,3416445),(1102,16980418748),(1103,16309330098),(1104,1139516821147631770),(1105,166029410254886),(1106,7932924192900087103622),(1107,14430003350),(1108,123157516910679),(1109,139104530219186),(1110,19647258394225192422604814),(1111,3383631),(1112,3579064711052293046286),(1113,3579064711052024610830),(1114,3416411),(1115,139104530268376),(1116,2744607),(1117,360326455244308497),(1118,1288077325338148889),(1119,1134992872366907451),(1120,981884781506158646),(1121,292760366205812750),(1122,972895730502393991),(1124,216198623187435542),(1125,972895731307430035),(1126,123709555384477),(1127,3481969),(1128,94905289007684416478355482),(1129,1441187618040840209),(1130,2398292928205429145614),(1131,6494024117452704669832),(1132,34156139382775536758947882),(1133,16376332489),(1134,138553498378336),(1135,7969930299079226892424),(1136,12550840474),(1137,226503757889568),(1138,2028448957264014187361744988487686),(1139,1445681871819456526),(1140,11142315338119445266446),(1141,19647258394225192691040270),(1142,1026919682631098536),(1143,100062068351030),(1144,139102985756733),(1145,14698438810),(1146,1139544860908855483),(1147,9664208945),(1148,1099011913835569335),(1149,14020088508102268911676),(1150,16376332393),(1151,1094495120404332698),(1152,13577366650333239574576),(1153,68917073748282960992862402),(1154,7084252354570109820987),(1155,118211594215559),(1157,8412728726839155589314),(1158,7084401006900703273116),(1159,1026944424662892738),(1160,100615380688935),(1161,7084387452663326171179),(1162,68916926151810173283926151),(1163,8412728729038447247554),(1164,1441220604597805088),(1165,73753441132044478427087000),(1166,67706967134359789363265632),(1167,68917073721255861844885649),(1168,1135040162575352020),(1169,1094477526070509718),(1170,123709555318944),(1171,1094477526070542490),(1172,869297544030929050),(1173,123709823721632),(1174,139104060407869),(1175,29319845722916825407553568),(1176,360328654267564046),(1177,9335147000265929572564),(1178,118211594494102),(1179,8154384215269987958920),(1181,120410617782426),(1182,1288077324331466777),(1183,1094498968359362743),(1184,1135026965348057115),(1185,2213875024315052933134),(1186,1013430876196315281),(1187,333304857480085518),(1188,123709488251030),(1189,139104597278893),(1190,120960977617100),(1191,1441220604597633053),(1192,12765561280206480253002),(1193,37783101309053563839332412),(1194,3579064711051689295904),(1195,13356005721448725102666),(1196,8412728726838417309849),(1197,1558304301117038621),(1198,3948044635120968810538),(1199,1292586425275514912),(1200,3579064711049474424846),(1201,1288061931168702486),(1202,85772108693537),(1203,12765709902292852490266),(1204,9335101965369637314754),(1205,29319845736440270149648410),(1206,117269494144196338226946082),(1207,13577312604388260847663),(1208,1585329197751697440),(1209,3579064711052293357600),(1210,9335061411529963667552),(1211,102815746965565),(1212,3579064711049474424854),(1213,1657386792527921249),(1214,8412728729037172129949),(1215,118211594346631),(1216,68917073725758914401157277),(1217,122105197422654854925770786),(1218,1950127362490499101),(1219,11621863147636018077725),(1220,3579064711051689295897),(1221,102816485294234),(1222,123709823836368),(1223,1562802403186180128),(1224,130307229155533),(1225,157784281153568),(1226,1139531665762648237),(1227,139104530301148),(1228,11585037213481465954351),(1229,9335146999716375101634),(1230,819754099772031030),(1231,12507189738243388162054),(1232,8265118743802991411383),(1234,1508759207657734176),(1235,3579082725450802528270),(1236,986403780672577675),(1237,14056981996249688064074),(1238,120960977551507),(1239,869297544366366874),(1240,1630361895557619754),(1241,157232310468625),(1244,3394610782210772647958),(1245,4612172457219889520669),(1246,1292583126337929242),(1247,139104597278924),(1248,106114483200145),(1249,309519165813032273038830600224),(1250,1558314197728321565),(1251,1589821252104241226),(1252,1914091971287580689),(1253,29319845736440270149992480),(1254,1094478076094660755),(1256,7121294492848293650486),(1257,972895730301067417),(1258,123708816728209),(1259,1032515441575152628765896966170),(1260,4612194984013112664081),(1261,292766963275612182),(1262,9298140903431966556219),(1263,1657386792527601681),(1264,9335119967121279770802),(1265,9335043405927614472370),(1266,360328654267564049),(1267,508965587872096273),(1268,1139540462862344379),(1269,133605830910133),(1270,972895729294188627),(1272,7121294495598012334134),(1273,103366643761299),(1274,1139544860908806301),(1275,118761684787223),(1276,106114416058422),(1277,534827880072593335069107159072),(1279,76472970792326687394119834),(1280,9298249011818089128152),(1281,1878069771875745852),(1282,13577366650333239771216),(1283,8412701704141543784598),(1284,120960977551387),(1285,14351864159359312551942),(1286,4169432579004432777248),(1287,1558314196654506013),(1289,15369650290),(1290,133603750527158),(1291,1094498968963571890),(1292,1094498968963571893),(1293,9335079443521531822237),(1294,73450582456316567458594962),(1295,73450656243293413999018188),(1296,1441205211435073561),(1297,14020088509751939129436),(1298,76473561110659443088392348),(1299,8929206035155875692742),(1300,837748699420827695),(1301,1012735900393173226457181380626),(1302,869298093987963025),(1303,128107534688406),(1304,100957481266341228285886534),(1305,76473524199155795634692248),(1306,963876435210371158),(1307,1292591923034980366),(1309,37783211944481459865616416),(1310,37783211944482009621430304),(1311,9334894775043001311370),(1312,238046415110166),(1313,238054401114138),(1314,1139516821147566234),(1315,118761685434503),(1316,3579082725447983906838),(1317,2398346971401226027025),(1318,163425616307353245215308726278),(1319,1089990971088363721),(1320,1139544311555645623),(1321,120960977158219),(1322,1292601818639646749),(1323,103366643605651),(1324,9298249011818089087177),(1325,8412710713539151020189),(1326,194068164870176),(1328,4169450593403546238990),(1329,8929061901822569136274),(1330,118761685704839),(1331,1657386792259026961),(1332,1008885488952279121),(1333,1441220604597854240),(1334,11806479192865622065184),(1335,4169401058205691666464),(1336,4169256920474808664078),(1337,309519165923789311319203905565),(1338,102265051283483),(1339,12987070831177165439005),(1340,2398324453952173842446),(1341,119861130215514),(1342,1504264404458881038),(1343,869291496716894349),(1344,133055739748507),(1345,37783101309053011197304846),(1346,864790096045736000),(1347,1585329197751664672),(1348,76473487157030168680571050),(1349,995415378779332754),(1350,120410617364618),(1351,1139527816330961034),(1352,15906472107),(1353,3579082722150455705617),(1354,1504261105521393734),(1355,1504261105521393678),(1356,125357278986375),(1358,139104530301116),(1359,139104597016748),(1361,1630427866926506026),(1362,7969961829223346929810),(1363,8412728724089973784721),(1364,990912328102027403),(1365,65289410570967669760229521),(1366,226503757791264),(1367,914332989407846546),(1368,139104060137653),(1369,990912328639144093),(1370,66196547657538609962229900),(1371,14295900304),(1372,76171255904813786406256784),(1373,138546787344459),(1374,8929233021562488823895),(1375,941344690761965702),(1376,12953419882),(1377,7121262966551994310710),(1378,68917073739262014017216666),(1379,68917073721255315042222240),(1380,157233317150742),(1381,157233317150746),(1382,68917073748282960992985282),(1383,1860045476083662862),(1385,68917073748281861346967709),(1386,13577366650333239312401),(1387,124806650757288),(1388,1099011914909573335),(1389,1094495120471548039),(1390,990912328102273181),(1391,68915671624569631903293594),(1392,1094478076094898346),(1393,10588994110392291950609),(1394,1445717609303179296),(1395,15200680128819680116784),(1396,15235293356),(1397,15235211436),(1398,76472970648196653763477643),(1399,1094495120404078731),(1400,810742502202212376),(1401,1288077326948761614),(1402,105559626489920),(1403,119857236893723),(1404,10552519480646496944142),(1406,1008926170479853643),(1407,76472970675220451356410024),(1408,117657945169943),(1409,837769589873303595),(1410,1008905284121591904),(1411,837755298705260571),(1412,117659959230487),(1413,12323244746403310125070),(1414,123155504037921),(1415,34156139337732941200875552),(1416,37781330155877120197443598),(1417,8966144560948835467414),(1418,1094495120404390089),(1420,4169401060402902859798),(1421,183623408468015),(1422,11806425149670160719904),(1423,2398346975798601400345),(1424,197919140020263),(1425,35737282199569),(1427,869297544030847121),(1429,122408351372412926619615298),(1430,12765709907790813421594),(1431,123315045737123898500644930),(1432,68917073725751215135105169),(1433,8412728714190879137937),(1434,117653516066849),(1435,1657386792259166225),(1436,8966135553199758000274),(1438,97018695348527944450703374),(1439,8412728721889943617693),(1440,2213875024314650247182),(1441,68917073725761113021481105),(1442,1134992875521056829),(1443,105560230600737),(1444,11584821020907001929754),(1445,139104530170044),(1446,8966108529401225248854),(1448,4169256927621634277393),(1449,176482018394126),(1450,157784281153561),(1451,1414199006430904349),(1452,981870491076804751),(1453,4169401060401896177686),(1454,119857237327899),(1455,1950094375933706257),(1456,3948017612969488916494),(1457,68916815340722098231640220),(1458,1585388571379499040),(1459,4612167953617443332110),(1461,1292568831142920221),(1462,846779545893945483),(1463,76472675437228434505547921),(1464,119857237680263),(1465,11807051200046479826976),(1466,8928926761944420720733),(1467,837769592356388891),(1468,66498483964537087903039633),(1469,292766413519822862),(1470,2398324453953180532750),(1471,166029410197518),(1472,36835787227150),(1473,62870046285209169762017416),(1475,1022417731935420554),(1476,14362214455),(1477,14362787952),(1478,1094478076094881946),(1479,98967590600816),(1480,1135026959979126877),(1481,41875144472763757057525538908229812372),(1482,71637008782007446792429600),(1484,1558304301452582941),(1486,1026919682966642856),(1487,1288061931168702478),(1488,481938492549734414),(1489,601707776203323071159241900200),(1491,123155772473377),(1492,139104597057717),(1493,73450656238788712510881960),(1494,102262097961003),(1495,963869287847886903),(1496,12987070831177367224352),(1497,864774698855833633),(1498,105563317608481),(1500,85772108308513),(1501,1134992875521319005),(1502,869293696008462448),(1503,1288079524361404445),(1505,83572548182049),(1506,702645112270495777),(1507,1288114711417847833),(1509,3948017612969488891918),(1510,5718972598593731690510),(1512,76473524235190090077667496),(1513,8965959893569615552647),(1514,5718927560397696532502),(1515,10552519497142728130574),(1517,1067474072664383642),(1518,981886983817609243),(1519,166029477404714),(1520,10552519480646496944150),(1521,963853890657984601),(1523,435805674616520401644369838214),(1524,1067478468093370536),(1525,8560262142083443261511),(1526,11879669898),(1528,134156727894211),(1529,6862837346205176291371),(1531,8043618171438351753274),(1532,12766110719910909493274),(1533,1134992876326101017),(1534,85772108431393),(1535,68917073689727917956006041),(1536,7084387477404552478753),(1537,1008892084880678937),(1538,114852565058373787260248124),(1539,138548129792015),(1540,12322934006826255736902),(1541,626456299680560257235109888134),(1542,1139531116342124698),(1543,12766128789284396204058),(1544,7084207325725359611937),(1545,3948017612972710477883),(1546,9298023790046486437952),(1547,133605830647955),(1548,125906967076897),(1549,15369773271),(1550,120960977617035),(1551,14497276099),(1552,1135040161031749776),(1553,990912328303599755),(1554,13577312604388730609711),(1555,118211593953303),(1556,13355924648406880313391),(1557,15101255875),(1558,133605428519125),(1559,7969961829224621981831),(1560,114852565058373786924490781),(1561,125906967773336),(1562,777482566437148365988521435162),(1563,107215268880409),(1564,68917073725754515951714461),(1565,202864257892400),(1566,954879131560116373),(1568,32342123342433154566053902),(1569,85771571175457),(1570,1558296054712647739),(1571,123158188081185),(1572,981890278393331745),(1581,1008926176184057889),(1582,1504311684130103376),(1583,4381532826388754834147125586780220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574888,get4 s2574888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218e3d78b1d1019 0x112423382d10c11 0x56416d83ad0e46 0x2bac05e815b02be) (w 0xd7c182830115ae 0x28c14e84f70642 0x542168c495010a 0x182c42c809910d6)) (q (w 0x111c40e81f701c2 0x18242b1803b0e56 0xb4400483690da2 0x57c182815b017a) (w 0xc841af82db02b2 0x21424a84f70a0a 0x19320afc0a3053a 0x2c3c3498c0108ce))) (q (q (w 0x9241ea85331202 0x1e5c3c780bd072a 0xb463ca87990f0a 0x1722190c61311f5) (w 0x29a435a435f89a6 0x1fc43f986d7072a 0x182609d8850875b 0x2a94309c5611235)) (q (w 0x83c476864d857e 0x273416a82d710b6 0xb444f583590c12 0xb5235ac495053a) (w 0x3dc017887d0c26 0xec523803307d2 0xeec1d980bd0d6a 0xd7c24a829d05a2)))) (q (q (q (w 0xee24a829d05a2 0x546271888d02a1 0x254c1f482bf058d 0x1fdc3f887f3160a) (w 0x1b6462f86de858f 0x1b452581f70db6 0x193416c46138402 0x2164309464d8022)) (q (w 0x80403681f70e72 0xb1c1eb80130c9a 0xc1416d80bd13d6 0xf5c157801283ef) (w 0x7de18289eb03ee 0x3401c85230a35 0x56c0fb800906d2 0xd6401d8159060a))) (q (q (w 0xb444f583bb0766 0xf5a01cc495053a 0x213c37b403b8c12 0x5663d187770fe6) (w 0x1bf40adc0e71591 0x31743d441f78efe 0x228c0ed88750a36 0x211445781f707aa)) (q (w 0x138433686630c0a 0x5e4476852302b2 0xb5c2128201041e 0x27ac01d86090022) (w 0x119c2e48449017a 0x1bdc0c28158858f 0x220c34041598f46 0x45c0ac8bb509c2))))) (q (q (q (q (w 0xa5c58543d78892 0xf5404c8b190c27 0x193434588a28c9b 0x181442288af03ee) (w 0x564270866d0cc6 0x2f41eb842502f2 0x1254163800b09a6 0x27ac1dd8359053a)) (q (w 0x1ea2163c4670892 0x218c0fb8b1d11f6 0x199431388451136 0x5645da84e10cda) (w 0x5662338449017a 0xb6c0ac826d03c5 0x133c1688039058e 0x125414e815f0e92))) (q (q (w 0x2c3a01cc0a3010a 0xa743ef875b1892 0x1e843f287e70a66 0x28c24a80390fd6) (w 0x103c15e86ea8073 0x1e3c05e82ab0ed6 0x204c1d641598f2e 0x184c564415f8fe6)) (q (w 0x181442288af0476 0x264271866d0cc6 0x6840af865103c7 0x19c134842502f2) (w 0xb5c4e682d50402 0xaf417e86090076 0x8040af403b817a 0xbf40ab81a105ae)))) (q (q (q (w 0xb5c5868bcc82bf 0xcbc54c82211382 0x1fbc3f8809902be 0x57e15e82fd092a) (w 0xb5c328820103c5 0x12540bc81570342 0x2c340b941e385fa 0x24043a642c78132)) (q (w 0x2ef459383d51582 0x196442288cf058e 0x7d411e86810cba 0x2fb416b42c7856a) (w 0x78c19782c7022e 0x125401d800902be 0xd7c05e82bd05fa 0xa7424a815905fa))) (q (q (w 0x1d6c20787748077 0xbf415e835f0dea 0xec3c687e70fbe 0x21424a8039053a) (w 0x6244d940398146 0x28e0cc88748077 0x108c1c581fd0581 0x66c4cd4159882e)) (q (w 0x57e04280390f26 0x286c0cdc45911b5 0x6044c741e3899a 0x1e3424a87091732) (w 0x2143cb83d50f2a 0x1e4c01c857503c6 0x216042815f0f1e 0x57e38d81930fe5)))))) (q (q (q (q (q (w 0x2b20f1c18d0eed 0x117c4cd429d87ca 0x1fcc4f386d68583 0xb1e3ef87150fe2) (w 0x1e820acc41d02b1 0x644328892f02a2 0x7ec05882c70c16 0x15d40fe84490d46)) (q (w 0x2bc20a8c1b3017a 0x2a144ba8b8f0146 0xeec0a883070606 0x134416d83070766) (w 0x21424a8159144a 0x2f401c82c10aea 0x54656b8bd08147 0x1a1420b8a25060e))) (q (q (w 0x119c28381fd056e 0x15d404282c10146 0x3fc51740a38072 0x3fa0acc88b16e2) (w 0x289420b810f16e2 0x2fa452289f302b2 0x164c0fe82b5057a 0x168c44e83b908b2)) (q (w 0x15d404280a305fe 0x22740cd40a38072 0x286c26685750612 0x2140518309113a) (w 0x1c457040a38072 0x189c58e410f8a6e 0x43c1838aea82b3 0xff452884d30386)))) (q (q (q (w 0x28c042857511f2 0x15d42b240398072 0xe604d8038810b 0x26e4be8ad3149d) (w 0x2e8a051c34117e1 0x23ca0c8c3ed0af2 0x20a4583419b8296 0x2240ba42b782e2)) (q (w 0x1bfc20780bc8583 0x69e0d681a70fea 0x8dc2a58527100d 0x92459e8848858f) (w 0x1b74599871c85a3 0x6340c4817f0fea 0x202c3e4809905a2 0x200415e87ad0ece))) (q (q (w 0xb4604c82d086b3 0xf2c1ea84f30fe9 0xe2e42282c086bf 0xeb63b382d11015) (w 0x58a1ebc9f7078d 0x94443543ed80f2 0x12cc41244238112 0x13bc279888b084b)) (q (w 0x26a267c7c91002 0x1f24400809b896a 0x1bfc0c283ac89a3 0x114c31943ad86b2) (w 0x6b4277457988a2 0x28042c0835707ca 0x2544cf45818706 0x12041e383ef00ba))))) (q (q (q (q (w 0x177445a864308fe 0x2cc1ae82810bb2 0x1fa407f843d023e 0x125448b8915082e) (w 0x101c48f84ef0e3a 0xf941ad81ad119a 0x1d1c3e387c91002 0xd6437f85870a06)) (q (w 0xf2c14883ad0f5a 0x18f431b839880bb 0x1264229862f0696 0xf144b884e50946) (w 0x190c331816d078e 0x5d42ee85d7119e 0x2dd40d34399830e 0x17941cc44078342))) (q (q (w 0x1741d083e10fea 0xf2c1c185810a3a 0x161c3e387ff1002 0x202c1ac86ff01ce) (w 0x203c1d687ad0dba 0xb40ff8a5880bb 0x160615a861c8733 0xd64400839914fe)) (q (w 0x16021ccc2910576 0xaec400839904a6 0xe663d686dd0522 0xe640d684070fe9) (w 0x1eb4405880f00ba 0xd8a02ec6dd075a 0xd2c07f8637003a 0xe442298445135a)))) (q (q (q (w 0xf1c1e284e506ba 0x17742eb86430cc6 0x1fa43b380991592 0x12a424d84a507aa) (w 0x69c3fa871d092a 0x1ffc0bc81ad0342 0x39c2c385030f8e 0x1eb440583590dfe)) (q (w 0x20520d3c291075a 0x90428f897b0a4e 0x2f4464831d048a 0x1a3c31b83630056) (w 0x114c318834b0cfa 0x25c427283a508a2 0x190c33183c7078a 0x61c2ee85d7119e))) (q (q (w 0xd7c2f287f510c2 0x1742ca81a7099e 0x161c28187c70ffe 0x202c1ac86ff01ce) (w 0x2b2405e402b8dba 0x139402ec66d108a 0x117c3fa818707aa 0x39c281802b0892)) (q (w 0xae40583590dfe 0xf143b3824b058d 0x177446786010c86 0x2241ec818302ea) (w 0x1bfc073880b0056 0x117c277402b86b2 0x8f40328be6834f 0xd664108a6a858f))))))) (q (q (q (q (q (q (w 0x187c536435f90a6 0xac437f43998bae 0x92404c862a875b 0xac3c083ad080f) (w 0xeb2254c7db1016 0xac3c084a9030a 0x13bc268871c8953 0x1c722c0c17902fe)) (q (w 0x247c26880e11622 0x13bc492880f1842 0x26440084cf09e6 0x117c2c0880b0492) (w 0x18c42f44cf8952 0x4642db835d128e 0x38407280e3088a 0x1c741d680991186))) (q (q (w 0x1d1c3e384d100c7 0x162440582490f02 0x117c2c0802b0852 0x1f1c03143ad8952) (w 0x162440582490e8e 0x160401587810852 0x2832031c4a908be 0xd7451544d18492)) (q (w 0x38407188af088a 0x1b741948b230c3e 0x18c0cf81a30dfe 0x133c1d6898d0796) (w 0x10a422f85890b02 0x1d1c3e382490952 0x18e05e880b0056 0x18c1d6c2ab0f59)))) (q (q (q (w 0x22b2031c02b0f02 0x5d2254c53f125a 0x175c45784cf87ae 0x168e07d88ca8b03) (w 0x1e0415582490f59 0xac455e46098056 0x184e015878100c6 0xf1a30ec61f1091)) (q (w 0x125c271462b8132 0xeb43c0462f879a 0x15fc54f43ad8056 0x18f645c8a7c8aff) (w 0x2b7a326c0e30b6d 0x84c0ba4681827e 0x402342c0870427 0x2392345c0090022))) (q (q (w 0xeb205ac413016a 0x139433686270652 0x11a209c0630fea 0xc9413f810906e6) (w 0x170c4b685cd01e2 0xa403085ad000e 0xf140b980b715e6 0x90c04c8ac90c56)) (q (w 0x174c4578413048e 0x19b43318627108a 0x1d1c3e387ff09ca 0xeb403187f50056) (w 0x78411d40078ece 0x9c02f85b6808f 0x5cc11c8237016e 0x2642eb88351592))))) (q (q (q (q (w 0xeb42c08aac81e3 0x26430987db0892 0xf5400341098ece 0x1e40580630fea) (w 0x42213fc1db11a9 0x182403187f507aa 0x63400387671016 0x1e03187f5075a)) (q (w 0x18e08a881d0161 0x1084143811101b9 0xb54033816902ce 0x19e09d801105ae) (w 0x22ca06ec099128d 0xb6c2d4410987aa 0x189c467832712de 0x924272866d0cce))) (q (q (w 0xbbc58e411187aa 0xdce124882a850f 0xb621d6c24b103d 0x2a32135c26b018a) (w 0x11f2209c1410192 0x147455c4421916a 0x16a632b82808b03 0x100a2d6c2830a49)) (q (w 0x61445e44038966 0x13240d184ee8b6f 0xe2e1c586468b87 0xe22e6cc1f0f65) (w 0x45c4a345d38966 0x224424589ff0722 0x4cc4de88528c13 0x13b41e583c48c27)))) (q (q (q (w 0x2f2c2ee84950c86 0x1e3232bc39502e6 0x2c7a15bcbe1056e 0x61449e468f830a) (w 0x1ad621981708d47 0x1bfe3f485830f9d 0x1bca38ec11f0501 0x48438882a902f6)) (q (w 0xad451a41218142 0x4860bc8121164e 0x4860908b350f3d 0x1b4c0c482bd0f3d) (w 0x60c37942a98242 0x48609086d30552 0xaa63eb85870ef9 0x2a72287c50f0b25))) (q (q (w 0x14c429987dd060e 0x48404c8b7c8de7 0x2ac42ef47238ee6 0x14c429986f30fba) (w 0x1c8e39180bc8de7 0xf2427b835d0a35 0x76c34186430a52 0x2b2446485d90bba)) (q (w 0x1ce63e884731612 0x1d1e1ea87510a95 0x1c8c3a8c2bb0f3d 0x48437987468eb7) (w 0x225c57186d28e8f 0x2c2418689451592 0x243c239846f1206 0x1ecc3ec87470fa2)))))) (q (q (q (q (q (w 0x1c8c3cf87d50242 0x2843b985030892 0x1d1c39c430d817a 0x1f643798099072a) (w 0x484224830d14f6 0x140c3ad80a1017a 0x13b43e8430d8ee6 0x152c24a83cb07aa)) (q (w 0x177444d88cf0b2e 0x1f643798ac90bb2 0x225c2b68b090242 0xc3445b8593057a) (w 0x1c8c3cf80bd0eb6 0xc3605087730a06 0x165e17c82fb0bbd 0x2f7a39cc1211595))) (q (q (w 0x1ce408b82d70402 0x18144228597017a 0x1f6437985490d3a 0x140c186851d0a46) (w 0x1c8c3cf80a10ee6 0x9243a8430d8fae 0x1bce18680bd0fb2 0x2c6424a84ab1699)) (q (w 0x1c440d68b090fa2 0x165c4e08b27057a 0x924125879f0da6 0x1dcc28181210142) (w 0x1f6405e86f3061a 0x1ac2186c6f30bbe 0xc3413481d30516 0x2863b980a10a06)))) (q (q (q (w 0x924424809911cd 0x2fe23880be861b 0x16b2238c46b1116 0x140e110822b153a) (w 0x10022bfc1d30afd 0x100620b8487019a 0x28a2243c91709dd 0x165e11c823b17e6)) (q (w 0x177e225844d0c65 0x1bce19781f51739 0x1c462458aaf091d 0xbc617882f30b65) (w 0x2e3a179c17f0d59 0x1982356c303060e 0x264a391c1370276 0x3f4330473985b6))) (q (q (w 0x160c3ec474781f6 0x1f9c09987968ea3 0x1d9e5da87a28eb7 0x1c7211ac2490469) (w 0x221c5ab477394aa 0x16ee2dd896e8f03 0x2a321d8c3ab0761 0x1eb600881410e06)) (q (w 0x2aaa2ddc5bb1639 0x23341f247c7833a 0x13240cf84f087cb 0x32e0658b5889e3) (w 0x1fda3e4c13702c1 0x62421147db94fa 0x1fa63058bde8847 0x1d9a3b1c7630fcd))))) (q (q (q (q (w 0x2ed43b3c6f7030a 0x1ffe12489008feb 0x1e7a400c583000d 0x68c30c48078b06) (w 0x84230cc97d13aa 0x2652405c0ad044a 0x1fca407c4c5060e 0xbbc190481397c6)) (q (w 0x106620c84048643 0x205640682490f5d 0x213e56488b91635 0x21fc42c813b07d9) (w 0x30643f7485182f2 0x194453487f290c7 0x21f61ca89308ca3 0x141c5a148878fe2))) (q (q (w 0x1c6c04c8762911b 0x1ad45074763901a 0x1ad644085d7023e 0xa9a44cc59516e5) (w 0x45c13685370516 0x187c2eb893d056e 0x1b8438580e91132 0x20042c382c50e0e)) (q (w 0x187a44cc59508f2 0x14cc3d548a38d6a 0x12842ce88ad8f52 0x1ea451187aa9173) (w 0x51c06685690ada 0x1e141368537021e 0x1acc45c82db05d2 0x228c4a7876d0d6a)))) (q (q (q (w 0x20042c3814f0942 0x37405e46b588f2 0x161c2c184fc81bb 0x2ce23a9c7a90ea6) (w 0x2b8409b82011546 0x200413684290a6e 0x1ac41808a849147 0x21145e386ec9173)) (q (w 0x14dc45186890562 0x9b415788b9060a 0x22b43d487530f0a 0x20042c3870b0eda) (w 0x26c23a9c6b508f2 0x13dc57088a38402 0x11e413684291672 0x22b64008537026e))) (q (q (w 0x22b440288231091 0x248c0708a410d12 0x2ce405e81c303ce 0x14dc0878117026e) (w 0x9b423c8429060a 0xac444c48239002 0x1d4c35a8823017a 0x22661b980bc9047)) (q (w 0xf1a456c5870efe 0xe5415448b987b2 0x5bc1e448c78852 0x191c32e88c70906) (w 0x5be21a8433115a 0x5bc2f28a710179 0x1d4c2c388230efe 0x1df42d7877e82df)))))))) (q (q (q (q (q (q (q (w 0x29c2219c58709ee 0x1dfc21482bf1612 0x2f421989eb1756 0x1dec214880108f2) (w 0x22436444338b0e 0x10ce2f284328b5f 0x1ef428582af0321 0x2004575826d0cd2)) (q (w 0x238447641918852 0x64421947bd83e6 0x5be3a9847902de 0x2f20c8cb230179) (w 0xac437544339092 0x1e5c05e876b080e 0x5be3a9816f0b0e 0x101e1b683710a8d))) (q (q (w 0x20fa2a3c78112c5 0x226c1658c450aaa 0x4cc2ec8611116a 0x2f4a2aac49910a6) (w 0x88c52b4035806a 0x2b5c2f6475384d6 0x9b449382230f7a 0x24fa0f9c28b03e6)) (q (w 0x295c0df81c3067e 0x1d4c10841bf95c2 0x14da135c01104d6 0x7ce136829f03e6) (w 0xa7c0f98517182d 0x2a22135c26d04d6 0x145e548854503a6 0x17b60088141147d)))) (q (q (q (w 0x1d4e1ad84591189 0x1b323c0cc0d10fd 0x1ef6621870b02fa 0x6fa015c5850055) (w 0xd4429c41bf821e 0x104e00884128a73 0x29e2411c011147d 0x141c50048ad830a)) (q (w 0x140e1148502918f 0xf9228bc5170a81 0xd5429c43e586a6 0xf961ab83e48a73) (w 0x21c123882702e5 0x15062338ada848f 0xace15c82b30019 0x2b5a413cae51091))) (q (q (w 0x2a72464c3070606 0x23241ad85a50772 0x148e2ba85230a42 0x169231ec63d02e9) (w 0x69427748c99192 0x233607486f49197 0x236e17f889d15fd 0x23863fb81ad180d)) (q (w 0x2002472c08b0db5 0xeac1ce48e7953a 0x2e605c8568873b 0xdd21d5c44f12e5) (w 0x300c37b43758aee 0x1d0423f48f99772 0xb8413e885488ff 0x1bd4073877484fb))))) (q (q (q (q (w 0x524032816a8e83 0x2e4c0b24149829a 0x1fac27e87989207 0x4cc35549099012) (w 0x246e15d8bb4922b 0x1d9e48d82bb0ecd 0x246e57c8bdd02e5 0x15ae1fe82710ad5)) (q (w 0x210a496c83510ad 0x1ac0a64843871e 0x20241ca8612829b 0x1faa497c7eb0f32) (w 0x20343ed89399576 0x265c117809c8fb7 0x21fa4b7c8ab1696 0x1f7a4c9c17902ce))) (q (q (w 0xc343f94887910e 0x264305885e9337 0x25a4d1cbe7133f 0x8bc4cb49ad908a) (w 0x29f453449b59696 0x22b437b49b7878a 0x26f6170868e915b 0x1dda4e6c8331125)) (q (w 0x20ac34448ad915a 0x27be2ba88f4939f 0x283a4dec9bd0f45 0x3cc06849f787d2) (w 0x1c24177879881a3 0x5240b248bf917e 0x27f646281cc8293 0x24604882ab0141)))) (q (q (q (w 0x19b24ffc3d50f2d 0xf44597415982b2 0x2b82500c4e109ca 0x2b12506c10f0422) (w 0xf8c30c4a0f827e 0x3543e443e3967e 0x242c1f28aa68c33 0x107a1f2c9d5158e)) (q (w 0x107e26485c31256 0x1c1c36489e70ef9 0x200405045c38efe 0x8a411588e68f93) (w 0x187c4408bf891cf 0xaac3cf81210652 0x1f3c16b81170142 0x88411e88e70122))) (q (q (w 0xe3411484b3092a 0x289c1b2888a8443 0x2a7411084290b9a 0x1304114822b03aa) (w 0x2faa110c38d0966 0x29445c851d007e 0x233c2e38643166e 0x45201fc25107b2)) (q (w 0x1e9c445428d851a 0x1c3c445438d8f3a 0x2f72260c4c90e2e 0x88419745c795ee) (w 0x15d40fe42218622 0xc462c1809083fb 0xefa473c28b02a1 0x6245a8492b80de)))))) (q (q (q (q (q (w 0x1db40c486c89423 0x28ae5bb8774944b 0x182c36d81891055 0x3844ed4a2f8f56) (w 0x28e60bf871a946b 0x195a51fcc3b0a95 0x4843eb890f0bca 0x252440087b30f9e)) (q (w 0x252c40781d50832 0xa6c16b811713e6 0xc1c2d3822705a6 0x11dc48789fc8f9f) (w 0x1f3c44881430806 0x252c40781d50afa 0x169c11382d713e6 0x9242a54403860e))) (q (q (w 0x27f64858a4e8f9f 0x155c451c8a305ad 0x1afc442847d022e 0x21241ca861f1102) (w 0x1e7c3ec87d70eb2 0x125418388010242 0x1bfc00384030556 0x222a2abc4030966)) (q (w 0x7542ab8c2b13fa 0x100e20184b3101e 0x169c26484b3028d 0x43c29b826b044e) (w 0x100e183840315c2 0x1eac366860b15a9 0x8b41128ae08aaf 0x8b647f8038844b)))) (q (q (q (w 0x48c10a82331499 0x14b44808025024e 0x1afc4678a95110a 0x198c33388af1102) (w 0x1b6c328853312e2 0xe5436b84ab0d9e 0x25c410d8663159e 0x1b5c25586db0ca2)) (q (w 0x13dc49f86c8804b 0xfa435f89570b0e 0xbbc61889530d66 0x26ec36584a10d9a) (w 0x1e2a091c3950a66 0x1bca091c1230556 0x49e16a82d704d2 0x960a78ba70049))) (q (q (w 0x48c3698039034d 0x1b7436d802508f2 0x48e15586c90b0a 0x1b0408f85a91389) (w 0x1b2401281230356 0xa6436d40258556 0x1b3417784a10252 0x141c4734025804a)) (q (w 0x1102091cb4b03fa 0x2d2094c3f308b6 0x16143b640b586ee 0x7f605f8916829f) (w 0x2e32091c9b50245 0x62436d421585f2 0x4cc24142338f56 0xb565f6880a84d3))))) (q (q (q (q (w 0x2ce406680c903e5 0x13ca17cc26d127e 0x1c5a1bbc507123e 0x247c2d4c7a702fe) (w 0x11843de817909e6 0x1ef2359c87f058a 0x11840bc80f906ee 0xdde15582c510fe)) (q (w 0x19c6397817f0ce1 0x22fa243c0bf090d 0x1942369c2db021e 0x219a36ec3cb131a) (w 0xb841ac8829052a 0x1bfe0738978852b 0x1c8238bc45f09e5 0x15d4042856707fa))) (q (q (w 0x203412886de8acf 0x2d2a390ca6b0652 0xbdc39745678ace 0x1d6644486610ce6) (w 0x1c42287c50f0879 0xc3c00b478b87f2 0xdd421e430b8616 0x1cfa187c45906b6)) (q (w 0x6ee0db81bb1362 0x8ea1bac1a307c9 0x184430082cf1222 0xf960b985d90bba) (w 0x1cfe2778945121d 0x269a379c2b50de5 0x124c2478391092a 0x198c5b2848a8f4f)))) (q (q (q (w 0x5cc49885d70722 0x15e2245c7a7022e 0x2241af464d8c9a 0x1e9e0d58bfe86bf) (w 0x1a72400c4b509dd 0x13bc0bc8a05130a 0x15b447e8c31092a 0x202e17785330b32)) (q (w 0x1af4313817f129d 0x60c160480b9016 0x9ec1228002901f 0x180416788570476) (w 0x2d042ec85dd0c22 0x16c213dc20702ee 0x9ec2f8812f0256 0xc74122824103c2))) (q (q (w 0x22da095c2070426 0x245a097c12312d2 0x110213dc039162a 0x132427745b1819a) (w 0xb1404d84ee8be3 0x117c37886f902f2 0x16c13085ca90cf 0x2d5c010c2cd0042)) (q (w 0x16e08e8963173e 0x9441e585811385 0xdd404d86c109da 0x175c307805b0dc2) (w 0x1c0417083250c3e 0x1bc437c86ef0dc6 0x1bb437e845f0852 0x16e00388670b0a))))))) (q (q (q (q (q (q (w 0x1bb437e82510701 0x13b412883cb0c1a 0xdd426483170d82 0x1bb437e86f10df2) (w 0xabc1528af110ce 0x84165426188be 0x175c3078963173e 0xb7c08e83250c3e)) (q (w 0x219c02d82610dc2 0x1bbc37185850dd2 0x1bac00386ed0852 0x1be437883748043) (w 0x1bb416281890d82 0x1bc437c812e80b7 0x1a6a130c45f0042 0x25c56486f501c2))) (q (q (w 0x1c04536861f0bae 0x1bb4373824904c2 0x1bf4010805b0dd6 0xac374402188be) (w 0x1bf414c86fa80b7 0x98638086f5092a 0xb141b28a350889 0x1be413084b5122e)) (q (w 0x986376845f0de2 0x188444d88fb0df5 0x1c0424a86fd064a 0xe0637684b5058a) (w 0x130c513837f1241 0x1bd408f86e112fa 0x117c37886f90702 0x12d401c437f84c2)))) (q (q (q (w 0x160642780bc8703 0x23fc1ae80e10722 0x47c37a88110d36 0x117c08b86e1058a) (w 0x986130837f0702 0x98417783810dc1 0x2a921bfc7010dda 0xdfc04d4381880a)) (q (w 0x1c0413082ef0dc2 0x98637686f10df2 0x1bc444584c513f9 0xe413084b30df2) (w 0x48c130c2610966 0x26442a2437f88be 0x2a9c0d783090b4e 0x13bc27686f10df2))) (q (q (w 0x84201826108be 0x1bc437c84768a8b 0x15141ab835304c2 0x1b821bfc37f00b6) (w 0x1bc437c83751016 0xdfc38086ed0dfa 0x117c13084ed0796 0x2b7437a45458df6)) (q (w 0x2245308391072a 0x151436081af04a2 0x1bb437e86fb0a66 0xf2c27787010042) (w 0x117c130837f09da 0x9864fb86f48043 0xaec110828311b5 0x145a110c2ff0de6))))) (q (q (q (q (w 0xaac4f48a331322 0xa0c2e9802a8507 0x1ba422f86f90442 0x16a110c0210556) (w 0x295a02dc0210556 0xfe434d8aa50656 0x16c01082ab08be 0x2bc2141c05b0072)) (q (w 0x9ec61082b5164e 0xa0c27989250576 0x8422f86f10df2 0xf5c16042218442) (w 0x10dc50f42838112 0x2adc37d89e70dea 0x6b437086c100b6 0x88427788cb09da))) (q (q (w 0x8437e845f0df2 0x10f4408826080b7 0x22ec2ec835d116a 0x1c04360811d1366) (w 0x28cc0bc81ad0dc2 0x1be413d84ef1196 0x84155845f0de2 0x8861e5805b0dd6)) (q (w 0xecc610842507cd 0x1ba4110802a84c3 0xaa110c0210556 0x32407f8145045a) (w 0xe441ae8445087a 0x22408e89311176 0x6b437086c107b2 0x13b4279827302f2)))) (q (q (q (w 0x117c37886f90442 0x8415586e90dfa 0x1bda015c05b0dd6 0x116450f40c9831a) (w 0x1a0a2c4bd0972 0xad45784221942e 0x23d2139c2bb1382 0x1f22195c4010ac2)) (q (w 0x15d4432437f8556 0x2274274812e87af 0x27cc2f18147002a 0xdfc1eb892905fe) (w 0xaac281832e87cf 0xf9c4f7440185fe 0x27bc259837f0802 0x15414e43e786fe))) (q (q (w 0xcb435b8b710196 0x6c454e853f0462 0x24a40e78b4b02ae 0xf5c169840107ce) (w 0x15617f837f057a 0x206433688451279 0x148c2c9844909c2 0x125444e8055096e)) (q (w 0xcac04285750146 0x5e449481171696 0xaf41eb82d30802 0xaac05082ff06fe) (w 0xaac05083e71152 0xbfc2ba8a9e80ab 0x16a02ac37f00aa 0x39c015405b8356)))))) (q (q (q (q (q (w 0x32e259848e8147 0x1a120abc2ff0d61 0x1cfa0d8c24b0306 0x73e0d6875f095a) (w 0xa7601c8389122d 0x265a195c65f000d 0x28c580437f8072 0xe262c380a08147)) (q (w 0x11aa1ebc2b10589 0xf9e23084870072 0x4842c382b10e0d 0x5e40bf870f07ce) (w 0x21fc16287bd0b52 0xf9c1588894884b 0x16a40bc84250f3a 0x109643f82c50f7a))) (q (q (w 0x2ee4586818704e5 0xe54402427389b6 0x203c0448a36890f 0x12e62c180a0895b) (w 0x1f9c3bf87730e35 0x1b02281c80d0dfa 0x1a28bc189030a 0x159400343f987f2)) (q (w 0x15162b480068a47 0x13ea2b2c85b000d 0x158c00344fb8a9e 0x157e2af80068ac7) (w 0x101213ac54f04e9 0x15d400344058a9e 0xfce1f980068ad3 0x1a1fbc3f7000d)))) (q (q (q (w 0xff400343ff87fe 0x15862b0800687fb 0x1a136c26d000d 0x9c400345758aee) (w 0x9be137800684e3 0x1a2bbc8ff000d 0x265c00345a9927e 0x174e49180068b97)) (q (w 0x289a21bc437000d 0x1d2400345e38a9e 0x15ee2bd80068cbf 0x293a342c6c7000d) (w 0x204400346b78a9e 0xe5e1cb80068d8f 0x20921c1c54f0705 0x1b1400346e78a9e))) (q (q (w 0x1bce38280068d8b 0x1a382ca1d000d 0x153c53147499432 0x1dce52880068ebf) (w 0x1a3e4c9eb000d 0x153c46344af895e 0x20462a78a809017 0x1a40cc8ab000d)) (q (w 0x2b64003482595b6 0x19a6334800690b7 0x1a432cae1000d 0x2bbc0034867953a) (w 0x231e58a80069157 0x1a473cb13000d 0x2ce400348fd9696 0x24464eb800691ff))))) (q (q (q (q (w 0x1a067c54f019d 0xe40034921982e 0x134e26980068073 0x1a491cc2d000d) (w 0x43c003483d907a 0x17262e48006821f 0x1a494ca1f000d 0x153c0924931942a)) (q (w 0x249e4938006824b 0x14922d6c54f0b59 0x24cc00345258a9e 0x21604280069267) (w 0x1a45bc8b7000d 0x7cc00345378a6e 0x6fe0df800683e7 0x1a20ac54f0829))) (q (q (w 0x9ac00345418a82 0xd601a800684d7 0x106244fc89f000d 0x26d400344198a9e) (w 0x5460a88006927f 0x1a116c22d000d 0x49c003495392de 0x258e5068006824f)) (q (w 0x1a2b5c56b000d 0x9f40034225844a 0x159e2b3800684fb 0x1a3c5c78b000d) (w 0x85400346d38da6 0xc3e1878006842b 0x1a05cc0b9000d 0x1a6c00341238246)))) (q (q (q (w 0x4a609480068d37 0x26a17cc2f9000d 0x4bc003409b8a9e 0xe062a78380825f) (w 0x98213dc27b000d 0x51400342618a9e 0xa7614e8006828b 0x1a1bfc37f000d)) (q (w 0x109400343e787ce 0x7f60fe846a800f 0x2a320f6c1ed0f2d 0x261c352442587f2) (w 0x6ae0d580a28a9f 0x1daa064c1990191 0x30243bf41998b0a 0x2540bb46a58efa))) (q (q (w 0x14ac10085ac82ef 0x288c16d852b8aa2 0x1e0c3bf877d11f6 0x199444d86630d7e) (w 0x119c374818f09c2 0x1ddc22484950e0e 0x256c3be455188be 0x112427086631102)) (q (w 0x154425d87750b5b 0x117c3748777031e 0x1dc424a846708b2 0x27a22a8c7070ef6) (w 0x278a47dc2ff13c2 0x116413b884104ea 0x1dfa4b4c77b0ee2 0x492088c59f0222))))))))) (q (q (q (q (q (q (q (q (w 0x16842c5836903ca 0x25a4183899d0222 0x9d439388fb0eda 0x2f422488411846) (w 0x116413b845f0eee 0x16b2088c77b0ee2 0x154408887750936 0x1ba422f8777031e)) (q (w 0x2f2088c70708ce 0x14ac51141e5977e 0xaec4f842758efa 0x1dfc14382750eda) (w 0x199431386bf1136 0x12ac53b866d0cc6 0x1ddc0c781110f06 0x1124233845f0dd2))) (q (q (w 0x1dda088c0bd0e0e 0x2974270427588be 0x18e4478805884ef 0x2f6c2d342878d7e) (w 0xb2416782db022e 0x198c2df82870ab2 0x2f45818a870cda 0x11243b8877b0c7e)) (q (w 0x29ca143c77d0ed6 0x1124143878305d2 0x1ddc0c781110ed6 0x1dc422c870708be) (w 0xa1e3be84630ef6 0x1dfc143821b0ee9 0x63c088876b0efa 0x446383845f0eee)))) (q (q (q (w 0x44608884670dd1 0x12e20c7c4710d91 0x117c25c41118222 0xa1e543877e8437) (w 0x1ba4164c2bd0ed9 0x257a24dc187031a 0x1c1a227c8bd089e 0x1ddc26484b982f6)) (q (w 0x1dda295c6e9030e 0x1dec0c0817d031e 0x1dda0c7c52b0ee2 0x63c38384c90316) (w 0x1db44e089f88aa3 0x13242a886c903c6 0x63e295818f0e0e 0x1dec238849b0eed))) (q (q (w 0x12e437444718ee2 0x107c2d2449b88e2 0x1ddc3b689d50626 0x1ba424d8187030a) (w 0x5e43b8877b08e2 0x44c1db441f831e 0x1ba43bb84ef12b2 0x28940c1818b0626)) (q (w 0x63c0bc87710ef6 0x1df2089c41f0d92 0x5f4383418f9882 0x44e20f86c90226) (w 0x1c1c0bd82bd0dd1 0xedc0bf876c876f 0x1dec1f143b78e0e 0x78c1db81790ee2))))) (q (q (q (q (w 0xc6e114831a83c7 0xaf451281e30591 0xb2612c854483c7 0x26721c1c3831871) (w 0x1db436489c10576 0x1ba41db81850306 0xad43b643b783c6 0x78c37483b7030a)) (q (w 0xede0d18b3083c7 0x1dec3b881a307c5 0x175c4578282883f 0x187c469874e88e3) (w 0x232c1e5876d08e2 0x107c04d898d0d92 0x1dc43bd85830142 0x188224dc21b03c6))) (q (q (w 0x2c2421144b99406 0x23f4278898d05b6 0x12d452944238992 0x4cc4578775078a) (w 0x29b4508861f022e 0x9441ec81e305c2 0x108c1da890e89e3 0x1e0c26481230b96)) (q (w 0x126c3b8877b09e2 0x1df2211c41f0d92 0x1c943bc874f0256 0x22e41b081e30ede) (w 0x2c2416085dd0c86 0x13bc239845f0142 0x694364849b03c6 0x107c2d784230eda)))) (q (q (q (w 0x11fc21888ba8257 0x1dd401c81330142 0xf640958495096a 0x126c0f1877f0b5e) (w 0x4ae20f86c90ed6 0x13ba1b0c4b50071 0x11cc277442388c2 0xd840b780a088ff)) (q (w 0xb0c24d81e3057a 0x11fc26487830256 0x1dec3b88a0f0eea 0x12b43be447f8256) (w 0xd84256c3d91612 0x126c3bf86e90d92 0x13bc22f84ac89e3 0x107c364877f09e2))) (q (q (w 0x1dec3b88a0f0eea 0x11fe23f86e90256 0xfe41e28b090715 0xe2e56e8ab30722) (w 0x126c095856913e9 0x117c2388aac895b 0x6943b6825103c6 0x1b243bf83d908fe)) (q (w 0x5bc3c14251883e 0x78c1c58775095a 0x69409582c30936 0x1b243bf83d90b5e) (w 0x67c12880a1083e 0x13ac01f438b88fe 0xe2c2ee897d09d2 0x16bc1288b090582)))))) (q (q (q (q (q (w 0x6940cf876d0efe 0x1dec20f86c908fe 0x49a01fc1e30ee2 0x16aa093c1a105fa) (w 0x30443dd41a18982 0x44a128c00f002a 0x644e641138b0a 0xe2e2c381208583)) (q (w 0x1fd4089c2ab0225 0x107e08982c50992 0xe3223fc1130f79 0x2fc260817f0226) (w 0x21fa05fc47f083e 0x1e0205fc0bf0226 0x31c47340cb8196 0x44e38282211242))) (q (q (w 0x29da110c3f90109 0x45c11087831072 0x78c559848f0e0e 0x11241fc844701c2) (w 0x44c363845f0eee 0x116449442218ef6 0x1dec1fc87711276 0x2b456181b2871b)) (q (w 0x111c01885af0156 0x5c40b980e10106 0x138433185d703c6 0xeec41285410892) (w 0x50c26c84af0766 0x78c1c68117027e 0x1dec089874907f2 0x107e32f849509b6)))) (q (q (q (w 0x12ec3368a4306f9 0x117c3bb841f09c2 0x50c25788250892 0x1dec08983f903c6) (w 0x197c1c6441f892a 0xe3408b841e871b 0x1ddc4778972871b 0x12bc412844908be)) (q (w 0x8841c8814306ba 0x44c1c6883d091e 0x8861fc877b03c6 0x1e0c3bf84ab16b5) (w 0x38413a81e30b96 0x45c1a48369088e 0x2acc3838825091e 0xfe44a6427587f2))) (q (q (w 0xfe4244427584ea 0x1ddc33182868693 0x1c440b8803f0bae 0x112413a834901c2) (w 0x45c0f1800b104a 0x111a13ac3f9091e 0x9d439380c50a2a 0xfe441e848f00e6)) (q (w 0x15b416442758442 0x1dac1748a3d0596 0x2922143c78303c6 0x1bcc0a181c3184e) (w 0x1c1c1168117050e 0xfe452d863f0d72 0x16fc1ea84950442 0x2b343bb8a870cda))))) (q (q (q (q (w 0x11243b8877b04ea 0x9d63bf846303c6 0x88413a85150d8d 0x160c22c80a08443) (w 0x258213ac77b0ee2 0x78c29e8099022e 0x5643b642878ef6 0x1dfc16d8313150e)) (q (w 0x13340f183af0b4e 0x564477828682b3 0x86c3bb81110892 0x1e0c3a7827506a2) (w 0x86c477877682b3 0x13944d6866c850f 0x1dac0ac8775050e 0x86c3bb81e30892))) (q (q (w 0x163c4fa41598e9e 0x4443c18159099a 0x2744516415984ea 0x92c3b686c90576) (w 0x233c48087ff047a 0xf5454386670efa 0x4440f184490efe 0x5643a7821b0eee)) (q (w 0x22fc48287ae8223 0x142c43d866882b3 0x68440142758a0a 0xd5416d82e105be) (w 0x1ff20d0c5090a16 0x11cc28342878492 0x306c5d742c99866 0xba60e881d703aa)))) (q (q (q (w 0x9d21aac4b51565 0x7440eb81d51836 0x21ea13ac2e90ef6 0x7540eb81d11836) (w 0x2f422a87f8871b 0xc9c30f860f04b2 0x227c54287930342 0x9d40eb81d5071a)) (q (w 0xa1c05e41a183a2 0x75c0e88a850342 0xac437c41a183aa 0x74454281a1030a) (w 0x68616481d503ae 0x75c44f80931425 0x9d60d0886284b3 0x1ffc16d889d1005))) (q (q (w 0x199c31388cf163a 0x141c2248a870cda 0x1fbc1ea87f904ea 0x75c0e88a850342) (w 0x2c3a0d0c7fd03aa 0x2f213ac4990a66 0x161412c41a18342 0x7540e881d711b6)) (q (w 0x9660d082ab0ef6 0x11241ca89c709bd 0x141c3fc83d50932 0x1f541f4885b0fc6) (w 0x14142c285871426 0x684155877b0a16 0x7540e882590e9a 0xcba0e8c7fd03ae))))))) (q (q (q (q (q (q (w 0xba43bd41d585fa 0x7443f781a10556 0x52c25a88908343 0x7460d188008297) (w 0x138a0ebcc110e79 0x1cc0b14259938e 0x6741f6406980d2 0x56445f878480e7)) (q (w 0x5e4034887e82b3 0x1e1443687ae80d3 0x1c2c3d187a90f56 0xb260d08980850f) (w 0xdd2174c4050071 0xaf407f43278342 0x68422c8aa486eb 0xebe0d28924871b))) (q (q (w 0x222a1adc1a106b5 0x68441943ed8342 0x11fe0d0863e883f 0x243a256c1a11215) (w 0x68400b44af8342 0x4e0d08012802f 0x1162006c1a10019 0x68423b44598342)) (q (w 0xe5e0d0839688ef 0x296a260c1a11039 0x68423644cd8342 0x13660d08a1a88db) (w 0x1a5a04ec1a10139 0x68450344df8342 0x13c60d08aa689d3 0xdf2132c1a104c9)))) (q (q (q (w 0x684473437d8342 0x11ae0d0846a8a0b 0x23b2283c1a1167d 0x68448f45098342) (w 0x14ae0d0853c8a17 0x24a229ec1a115d9 0x68448b45418342 0x15460d0897c8a8b)) (q (w 0x1822031c1a100c5 0x6845b1458b8342 0x167e0d086808b1f 0x2e722d5c1a1158d) (w 0x6840de45ad8342 0xace0d082b2837b 0x5422d7c1a10ea5 0x6844a941518342))) (q (q (w 0x183e0d08a0e8c13 0xf8a31fc1a11085 0x68418743e38342 0xc2e0d0830a861f) (w 0x4ba334c1a10e7d 0x6840e7412f8342 0x7f60d081fc839f 0xf9a14ec1a10539)) (q (w 0x6840a243e78342 0x26e0d0809a828b 0x1e9a13dc1a104f5 0x6841c146818342) (w 0xede0d083b68707 0xb02093c1a1024d 0x68408942c18342 0x6860d08acc8227))))) (q (q (q (q (w 0x26da34bc605103d 0x43235cc6d70112 0xca40418179015e 0x924313860510ae) (w 0x8c402c87f30d12 0x2bac3d180bd0456 0x13dc2c387770556 0x130423687d11266)) (q (w 0x1eec2c98459083a 0xee429887f10ad2 0x197a086c8fd10ce 0x434290835b0a1a) (w 0x219c1dc878f0f76 0x2d4083410d91fa 0x28205ac3a7020a 0xbb4192423187f2))) (q (q (w 0x90c30f8633074f 0x180c3228b1a883b 0x272260c3350666 0xb644c58307055e) (w 0xb6614b876f05ae 0x1e6c16c897710d5 0x45c5c042d9948a 0x215c3c3823905b2)) (q (w 0x8de26082370402 0x5d42a482970009 0x1a2435f88450d26 0x8dc3e5853312ae) (w 0xce419a84c10472 0x8de1a38343068a 0x9a619b833504d1 0xce419a89cf12ad)))) (q (q (q (w 0x2c6a16cc7c30492 0x1502260c3350666 0xdfc2bd84bb072e 0x1a0c29485310b42) (w 0xcd42b484c10c82 0x1c5a2bdc3390662 0x206c1e187b90796 0xb6434381790c8a)) (q (w 0x1efc2bd87cb12ae 0x1e6c2c285870f62 0x1d5419c83350666 0x255c3df42d98f86) (w 0xce419a86410d06 0x1efa260c4c10f86 0x1f2c02a85850af6 0xb663aa82d90982))) (q (q (w 0x19043418c290f7d 0xce419a83331636 0xb663aa82d90f0e 0x206c1ea81931349) (w 0x12cc25f87b90e1a 0x64e19a8333092a 0x1b4c3e184c712ad 0x125425984b50f96)) (q (w 0xaac3cd8339066a 0x13063df82d90ede 0x1c3410382df0d29 0x50c09e80070f0e) (w 0x1dbc155879b022e 0x191a263c7bf05b2 0x13c41e186cf0d2e 0xcd419984ed0796)))))) (q (q (q (q (q (w 0x1e6c19887c30492 0x81c16c876f0556 0x124403a89270f0e 0xfdc3e18249098e) (w 0xaac3cd84c1183a 0x1efc3aa82d90ede 0x1f2c0bc8a6c87ef 0x1a24313812f09de)) (q (w 0xcc419a82070a5e 0x1dbc155879b0672 0x8da260c75505b2 0x1b4409f80070132) (w 0x13043c3826d098f 0x1dbc155879b0492 0xfdc3df875505b2 0x26ac61843f78f86))) (q (q (w 0x12d43e5870d0f86 0xce419a84950966 0xb643b782ab0f36 0x308c26344b38f7e) (w 0x1e6c12487bf04da 0x1d5416c876f0556 0x14cc2e587ca8983 0x8d400288d90a62)) (q (w 0x81c29786890c0a 0xcd412484c10f0e 0xd1c1a183450672 0xb643b782ab0f36) (w 0x12bc3e187bf0eaa 0xd0e19884b307ee 0x172a1a2c4b708ed 0x14a43e585310326)))) (q (q (q (w 0xaac3cd833912ae 0x190434182d90ede 0xcd41a187b91036 0x64e3e187bf0666) (w 0x96619b833504b1 0xf2c3e587610785 0xccc22f898d0246 0xe43e18339066a)) (q (w 0x48c3e543438326 0x25cc12c84490932 0xd0c3dc83d50192 0xcd419982b10072) (w 0x1f0c3da82ab0f36 0x64c16c876f0f7e 0xf5406483aa84b3 0x1e6c19a83330f72))) (q (q (w 0x1f0c16c876f0556 0x45c29b40c98dde 0x196c191848305b6 0x255c34486870c4e) (w 0x2bac06484030f96 0x1ec417c87550562 0xce419a87bf04b2 0x1ed4155879b066e)) (q (w 0xb643b787c30326 0x190c58d87548193 0x64c3da82690cb2 0xcd419980c90f0e) (w 0x64e2c187b08193 0x1e6c0c68249046d 0x1ee416c876f0556 0x1d543df80990f86))))) (q (q (q (q (w 0x20ac12487c2846f 0xb643b782ab0f36 0xcd419983c90c8e 0x26c1bb42598132) (w 0x324198845f09de 0x8dc0bc82d90ede 0x1d54064819304b2 0x23c09881728193)) (q (w 0x324071811a811f 0x64e1bf88948237 0xa41b880610a75 0xa840848961016e) (w 0x3241ea809914de 0xb4114825680c3 0x8de1a68326805b 0x28d212bc2af0019))) (q (q (w 0x10a4372886f030a 0x1d7439788ff0562 0x4ec09f8137022e 0xc1412b826d0556) (w 0x96643282db0602 0x56a134c82d02e5 0xd6a16cc18516aa 0xfc4278432387e2)) (q (w 0xcce27884ec8663 0x1b3206bc3f501ad 0xcd628b86ed0306 0x94219bcc370de1) (w 0x251425643398032 0x1fdc19386de8687 0x1f345fd81870306 0x6560ca88d28307)))) (q (q (q (w 0x89c433816f1019 0x1dfc08788650422 0x1f6418f85830b0e 0x2e1a108c79705b6) (w 0x14dc17c85d3026e 0x1bf207ac0f5021e 0xa9412b410f88ce 0x12540918b9084af)) (q (w 0xc7e323882e85f3 0xd1e00382b917f9 0xc243d58b5d0d1d 0x23f21a6c2db05fe) (w 0x1dfc1a683ab8072 0xd3607b86fd09a6 0x2f43f9818703ed 0x1c6c37e87c5064e))) (q (q (w 0x1dfc407871d0db6 0x2ec21e4c6fd09a6 0x18bc24c834b12a2 0xd8c3f98637030e) (w 0x2a5c1e5836d131a 0x198c05e80991636 0x17742eb88b50c86 0xd3440683c90bb2)) (q (w 0x3dc37e8039072a 0x1f9c21487fb01c2 0xd360648805003a 0x272c23381870df9) (w 0x272a1b6c4490932 0x23d44fa8bb31096 0x11243f3856908ce 0xfa4523836d101a)))))))) (q (q (q (q (q (q (q (w 0xe541b4834d088e 0xdb601c88050fce 0x291c1b6845f0fe5 0x2ec4406434d869a) (w 0x175c16d86630756 0x1bf43f381f705b2 0x11245d987ab0efe 0x49a0fbc0bd08ce)) (q (w 0x22c438d86dd0e46 0x7dc04c81871742 0xd343f38805072a 0x2f423386fd0892) (w 0xb663f981f78072 0x11840cf81fb1125 0x5040a1866083f7 0xbce31382f286db))) (q (q (w 0x2eec26f839101b9 0x1eac179866d09c2 0x64073877f0556 0x5043cb80cd022e) (w 0x37609c871b0302 0x2eec25284750b15 0xf3433184e1092a 0x5c44bc85d707a2)) (q (w 0x24d41ae844901ba 0x1d0c05984470882 0x33406281170ff6 0x32409c871b0302) (w 0x3744a487f281bb 0x16143bf40dd819a 0x16f404c8b9e85e7 0x45c5d682cd0c2a)))) (q (q (q (w 0x5040f6871b0f2e 0x2f409c87ab1472 0x1fcc0fe86da8283 0x1c6c5fe818102fa) (w 0x374087869a8303 0x1dfc06285870fb2 0xaac3bf85850556 0xac437e40dd8282)) (q (w 0x441ff8a8c821f 0x1d1c274414181ba 0x5042c187d907f6 0x50606e80110efe) (w 0x1f641ff839f0aed 0x440a085870b0a 0x204c22140dd81ba 0xd543f941418fe6))) (q (q (w 0xdf21cfc181031a 0x2a5c402437d81e6 0x126443b8a6a8757 0xfd613d84ee8793) (w 0x161c3ec845f0a0e 0xff4230844087ef 0xfda1ffc7d901e6 0xf2c1d543f78032)) (q (w 0x177432187e70a0e 0xf8c36d80890076 0x37400c826b0eb6 0xfdc3bf82ab0f56) (w 0x3741af87e68077 0x2034264893e8113 0x9ac5c787970112 0x1eac0bc82a5055e))))) (q (q (q (q (w 0xec0d186db034a 0x1dfc05181908113 0x6943d5819f0112 0xee01d81a30db6) (w 0xb6c17085c90f2d 0xaac3d580190016 0x1b6c12380bc8113 0x642c187d9064e)) (q (w 0xb8415587ab0076 0x1eac06e87970eb6 0x160c01d41918556 0x117c1c1850686bf) (w 0x239446a43838032 0x76c1c181a311ee 0x2f41af87d90d3e 0x1eac01d85950322))) (q (q (w 0x4dc60541918556 0xd7e00880190016 0x2f447b88e504d1 0x3743ad82ab0f56) (w 0xc9c0c8880d06be 0xec00c85830fb2 0xd7e0bc83e28323 0xaac0c882330032)) (q (w 0x2f201dc03b05e6 0x1eac51c80dd0ec6 0x16143bf803b0556 0x160c22f87d88323) (w 0x6435b83ec8707 0x6442c187d901ba 0xe0c2d183330323 0x1f642c2877f0032)))) (q (q (q (w 0x64427743338b06 0xaac01d8383035e 0xe0e19985850efe 0xd7427683cb1175) (w 0xe0c23087690322 0x1f643a383330db6 0xaac3d58a390b06 0x2d7400885850efe)) (q (w 0x20320c8c0dd0076 0x1c23986b5025e 0x1c6c06e87e70032 0xcce0c883ff0076) (w 0xffc19982ab0fa5 0x271440643338322 0x1f6422f812f100a 0x1c742ec88b50b0e))) (q (q (w 0x1bf43f382ab0efe 0xe5410c89b08707 0x5c4047811a8433 0x13e410c8689108a) (w 0x192c327866b0cde 0x1dfc137832a8433 0xfa410c83ef0b0e 0x120c406849d093e)) (q (w 0x1d0c05989c512b6 0x2ff437e8b5d0e36 0x64440283950076 0x79210cc0dd0fce) (w 0x1f9c10c865d108a 0xec5fe80dd0e36 0x2245a2403b8666 0x22615587ab101a)))))) (q (q (q (q (q (w 0x102c2df82630595 0x2ec451d896b0cda 0xcac40680890932 0x1f9c059826b0f2e) (w 0x634137829101ba 0xec3f982ab0f56 0x226362844907fa 0x203449f8aeb1031)) (q (w 0x198c2708bb1092a 0x1f6440986a30bae 0x63415886fd0112 0x1f9c155826f0f56) (w 0x22601d87f301ba 0x3cc22041e59716 0x22d41d184808433 0x26e452485d90c92))) (q (q (w 0x1144229849902e2 0xcac37e880d030e 0x110407080c701e6 0x1f9c3fd80b30892) (w 0xff4214803b0fe6 0x1eaa059c0dd03ca 0x23f416d83130d1e 0x13845d88495101a)) (q (w 0x15742eb871b0cc6 0x31e0c380e702e2 0x31c37e84670431 0x1dfc0f283fd0166) (w 0x1fcc06e87e70112 0xff406840898076 0x79606482028167 0x18c2101c0c90b69)))) (q (q (q (w 0x32439a42638192 0xc4e064863284df 0x4b2195c0c90695 0x324011412d8192) (w 0x46606481188047 0x2cba199c0c91655 0x324046434b8192 0x97e064825e811b)) (q (w 0xea21d1c0c91415 0x3242bc43a98192 0x3c606480f087df 0x177a171c0c905c5) (w 0x32450043f78192 0x102e064864c87ff 0x107205ac0c90169 0x9dc3d540c98192))) (q (q (w 0xb6c18482ff1096 0x1eac108832484ef 0xe416180550423 0x1384336862708f2) (w 0x203413b88fd092a 0xaac108427788f2 0xb0c3ec85870efe 0x9dc5d8866d0c4e)) (q (w 0x1eac17d8ae88423 0x10f220ec2db064a 0x14340fb85930abe 0x228a0fbc2ab0a2a) (w 0xc945a2875d0d7e 0x201420e81f70f56 0x13dc2ca8479069a 0x1c6c09387aa883b))))) (q (q (q (q (w 0x19dc31482f105da 0x14bc28484f903d6 0x1d0c3fd8201041e 0x1b6c35f880505ae) (w 0x2f424c84871526 0x20fc16d8967022e 0x272c1f485230ada 0x15ac1a68661090e)) (q (w 0x126423c841d0f92 0x198c440866d0c4e 0x9dc5d886651136 0xaf43d541278422) (w 0x57e26d8bc502be 0x264406849908b9 0x20141ca88fd01fe 0xd3405e80390ad6))) (q (q (w 0x5e40938be303ee 0x11e417d832f057a 0xaec5c741eb8556 0x57a0f5c2b503d6) (w 0x1124093817903aa 0x2ef45e1415f83d6 0x1c8a0eac2b5057a 0xfa428141eb869a)) (q (w 0xb5c4f981eb154a 0x16b45f182fb0802 0xaac15d82bd171e 0x49c1968449056a) (w 0x57e23c815f03aa 0x38405e8487109d 0x2ecc21e844106ba 0x10842ec41d582be)))) (q (q (q (w 0x3844028ac9072a 0xf445241eb817a 0x7cc14f844500e2 0x9b41fe83e903d6) (w 0x1c6c310894e807b 0xb6c08b82591222 0x126401e8865124e 0x9b401c8123101a)) (q (w 0x57c5d984490f56 0x82a01ec47917c6 0x288419482170192 0x220427c862712ba) (w 0x11f42fd86750cba 0xe841ca83ef04c6 0x11141b2835b100a 0x11243e287430ff6))) (q (q (w 0x3fc24c845308a2 0xff41f4866100ae 0xe4091880d07e6 0x11e45f1803d0892) (w 0x57c3d58bb30dfa 0x11e45f1834d0586 0x1c612c8926807b 0x3f40df87391591)) (q (w 0x2d4c0f940c981c2 0xb6c0c280c9064a 0x11141a680fe8193 0x2a920f5c2710d8e) (w 0x7ac28885930ac2 0xaac22f82bd04e2 0xfe41cd89a883d7 0x7ac3f9815f0fce))))))) (q (w 0xd9428a868506b6 0x1f1413883690382 0x7ae4d78b5c8383 0x159406280dd0112) (w 0xfbc7c50cc2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,105563586183201),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(16,1013428126544494616),(17,2312459633631955943477452344778786),(18,43525941674080269544693776),(21,123709487775768),(22,4219236431610674567745759043788940),(25,118761685377159),(26,842273745229897842),(27,10552519453158706372640),(28,121510666362994),(29,15100698736),(30,522467219468821130265733324889),(31,123707273224246),(32,82209907429036953385967623),(35,747804641768571413518958575622),(38,65289410570967669760229511),(41,896308694488260742),(42,139102583791803),(44,13355929156955920621615),(45,8302003213204605640728),(46,23689691158),(48,279806186760325540492054118432),(49,36723858606824665919647665611294736520),(51,8117544776917985763467),(52,67707963380147953391984673),(56,842273747042017394),(57,66496713050082214595928203),(64,76472122120488911333630093),(66,139103389237362),(68,80821755969562),(70,1823983689890152463),(71,157236269940747),(72,14362820694),(73,950361788171845811),(75,1288079525166833696),(77,8302030246897467498611),(78,98968060395688),(80,14362787926),(81,123705259122711),(89,64986330538815023928729714),(90,3122240456195116118801717691929368286359273478),(92,1098993770282803314),(93,176477723648032),(94,46),(95,1139532212229529633),(96,39216688545572550453213186462837874828),(99,282284182459094138541838647321),(100,4361186062643993103653557311315982),(101,9335038905077034336289),(103,7785363769252576936051),(104,64987511238522682488291475),(107,64987621918987124745617555),(110,14698045552),(111,534854175943384603354314457224),(120,15238852603523117629472),(122,4422095188759291723594349929357426),(132,4169401058205423108110),(134,76472823213858402522251360),(135,12281839640),(136,119309226369078),(137,8338914727845095194738),(140,1841990941238583302),(141,1841990940970115082),(144,14362001441),(145,139102986633330),(146,127556637737075),(147,56521488429089210382352416),(148,968391028141899890),(149,1013412182954844214),(150,1824007879146037254),(151,1139534415279964274),(160,106393737231308272828285020),(162,8154447287108536344690),(164,544759510679549847462585991314),(165,1013430325769355419),(166,981886983751221391),(167,105565331021888),(168,1139509673315336306),(170,940939013525403965817992208413),(171,1139516821147631788),(172,1135012671697158205),(173,1288059733152104473),(175,7121285448261884977243),(182,13577366650333239771233),(183,7084112724291507142688),(187,157231907782663),(192,986394981491933217),(193,1135025311919120409),(199,450637680314019446738584461326),(200,123704924070000),(201,76473265935718370306310208),(202,1441187618040782865),(203,1013428676904624273),(204,102266796138554),(205,120409610993820),(208,8302030249098034733250),(211,123709823836320),(213,1013416029835419671),(216,4169175852932267163665),(220,282282671080314557490545295374),(221,24294154275),(222,98967590600871),(223,6936818045460558168178),(224,64987105477725198975123568),(225,124804368777350),(228,1360122824748253201),(229,14905419600110310195234),(230,873793445264703622),(231,1139534413803561105),(232,1013430327178403985),(234,4381532852081158821752234985660507),(235,8265006116423945207841),(236,5571186958676338622478),(240,1324087979945549830),(241,12214255649),(242,264949393471234821048244518918),(244,1044959372861169862),(245,65893578454480739097247771),(246,864793393506418749),(248,29319845736435870559633422),(249,842273745968218226),(251,58337570558808844080660592),(253,8302003200008452776083),(254,1013430325701976209),(255,70427603630808318149271692),(257,1823976541990764550),(262,10994736881380184383498),(265,1771099123350495215630),(266,869297544567668850),(268,972895731106128019),(269,123709622239347),(270,14020088496554242351149),(271,1657522582549143597),(272,986406528108871734),(274,842273747243212914),(278,995413728706117746),(280,986404329085616214),(281,105562780860449),(282,11142342363015744405542),(283,1013428127416950929),(291,2398346971400554889233),(296,1008913531800797217),(299,12282331271),(301,11585118260682304167978),(302,842273746773524627),(303,247605841542286926641138581510),(304,8302030246898474025075),(305,1824012830304206920),(306,842273747646120104),(308,292760366205845518),(309,102816619323506),(310,102816619585650),(311,1747451636638908488),(313,106113073422369),(314,309519165923789312968807014432),(317,8302030246898474434674),(318,37783138157505163483897870),(319,6161505280986202767374),(320,1288059731944095769),(321,100955858448327420332474385),(323,623989486730117557385377087520),(326,7969808679346279465096),(327,1044959372861169865),(330,37782289463144991911313434),(332,37783101309053563839152154),(334,8597196169775274279026),(336,4169401058203879604246),(339,76169411027718040785748122),(340,14362787946),(345,106114416058503),(347,10552519497145680920598),(352,64987289796530653948436616),(354,105563586494497),(355,3407841001077535926276414782881841),(356,8302007725051442905245),(360,508942495712141344),(362,7674615729923577430152),(364,554663032063874665171211141232),(366,1441187618846318624),(369,30226429398166602210934808),(372,8154442783510117376146),(374,123617277192009961460531234),(377,12214755440),(379,309519165923789298674753200160),(380,8043753256336153649245),(389,869298643206906003),(390,508942495175229472),(391,7933045819780464394354),(392,14362820723),(393,1837523629186318408),(396,1135012669683630113),(397,9298023808194401697969),(398,1734183115005916004366),(399,130576975463104840372322318),(400,309519165923766780675810918429),(401,8080642294216836841666),(403,1013428126678753425),(405,1769969634775760968),(408,68010157995617108249559185),(409,14942425704640249831496),(410,105563317993505),(411,107215269855265),(412,123158390112289),(417,68010194898114652940017809),(418,9335038906727107461314),(419,761194106583908385),(420,986406525961560178),(421,15053106169082507141192),(422,8043748792870646988912),(423,118761685459079),(426,1013430326775996573),(428,1292601816894627872),(429,116561924391106),(431,1013416579323535393),(432,1013431426622922866),(433,1468220762355195910),(438,986391133134307440),(441,1950120765420855328),(442,869294793775267974),(443,118209782186017),(446,8154429269961918849171),(447,1139540462728306802),(448,539807147055739804713321906291),(449,557138911293796099892550959133),(450,68008940267284170283630647),(452,14362787895),(453,14361747489),(454,64987511355638264978669714),(459,9335038908926868865138),(460,10588994084000791658528),(462,14631444683),(463,66196437130213044890640417),(465,1751932692922064902),(467,1012731670813146649328397598752),(468,37480722275694266527842348),(469,1504263854300463118),(470,1360149213027319825),(471,1013428677173059741),(472,7564079388915934544008),(475,1013428676434567313),(478,1135030261869674529),(484,37782510941179012280967200),(491,105565398466593),(494,111234162421339913628229664),(497,1013416579524960401),(498,453131391273612222179236331534),(499,68010010327060885093359730),(501,119853277724753),(502,1139534415615557826),(503,15052993577442018426905),(505,118211795902578),(506,68010047315151565473710194),(507,15052993577442018517068),(508,120410953375858),(510,118211661160562),(511,123323420671525002857349152),(513,1139534413333717165),(514,981901281160478835),(515,1657386792527667271),(517,2028481147634191950828891317288966),(519,4169401060403439853593),(521,120409073836179),(522,981904029939548275),(524,1103501769634365555),(525,65289853522512868277403784),(527,977399330331181209),(529,1013430876867133593),(530,986406526230020210),(531,73752592536779443454320793),(533,3579082731498989117472),(534,436896997979717646),(537,175929444278304),(539,1013430327111688306),(540,15238298682211642376206),(551,3579060207450853736473),(554,11585037196439035723823),(556,119311441690818),(558,65289927034732198289293326),(564,4612208486566060326944),(565,1013430875457790097),(566,119310703411353),(568,15237983500606470619153),(571,1139531665695637698),(575,1139532216458084546),(579,7516938315),(580,118211594076295),(581,8080619713538214330382),(589,1013409982253522998),(596,42041298004418472395073340302524940302),(598,1013429227600052418),(599,123709622419650),(600,819738705199775883),(604,1445724207648178236),(613,12987070839973862924320),(614,995415927595483293),(615,100955858448327420332474382),(616,4169432579004432769056),(617,968376736503881842),(618,3023201),(620,1139532215182966941),(627,13356005721448725102683),(632,1013426478418247825),(636,23757471843),(637,1859699),(638,34458333872108710631170080),(641,76170370235878679660855378),(642,986406526230118514),(644,98967590625448),(645,8302003221998886633617),(647,1099003118145429714),(655,197919140020264),(658,6936818044912748806259),(661,986399382491603098),(666,86446461225628507155324960),(667,846779546565034098),(668,118210990121095),(670,9334894775043940892811),(672,8080646800016024371314),(673,16913375404),(674,1013431426891710658),(675,4611951758295341178902),(679,37782326473739374294351901),(680,1013431425616593053),(682,309519770017737200168606105614),(683,111228259602857261540048943),(688,134704335839346),(689,124808731189362),(690,7158178972145177116786),(691,76472897009856740022730866),(692,16980549746),(697,118211795427475),(698,16443416690),(699,986406529451376754),(703,16980082869),(704,40686628110358),(708,224308023181366),(711,8043622688235273388188),(715,11142671169219251716110),(719,8080516178031825715357),(724,1017928977057505394),(725,8302003221452083970208),(726,98967926169768),(727,7933054826979316392071),(728,972895727415115923),(729,14315123789751604543522),(731,1288077326546231321),(732,15089887040847405711394),(733,34156139337718097458356256),(734,3514655),(735,3547451),(736,12281446446),(737,819740903752818742),(739,119859250954267),(740,58639839069354975934070898),(741,139104060407922),(742,14497112150),(743,3449113),(744,3514649),(745,842273746773524594),(746,3318043),(747,3383583),(752,238054401114126),(753,8043753311868605218931),(754,15),(755,1585388572453380128),(756,215511930159158),(757,222108999925814),(758,1139531114798833811),(759,3186983),(760,1139534415279685789),(762,3350823),(763,14430052502),(766,19647258394225192691089440),(767,292766964282212369),(768,3481903),(770,3547439),(771,12766281925972358037562),(772,9335070435771178877042),(773,105562780344367),(774,202864257794080),(775,8302021228152870928541),(776,3416379),(777,3357676757270472687630),(779,37783101309053013345042446),(780,56826413324833400894414988),(781,3350845),(782,1855545173246074912),(787,3547457),(789,183623811121199),(790,3187015),(791,1585320401255899168),(794,3219811),(796,1022604971449958754996294475818),(797,3219787),(798,4169401050506291494926),(799,321265106447908639050821812313487859351688),(801,3481935),(802,3514703),(808,15033565265),(809,436899197002948622),(810,1562817794536857632),(811,68010046828697923658924046),(815,124259646742642),(816,80273610948720),(820,8302025731752900952209),(824,7084252366119948566561),(825,80273610948714),(832,8301971694054998024345),(833,3416427),(837,117657945956491),(838,986407080079843475),(839,292766964819116057),(840,3210003717241516040217),(842,19647258443765338347929626),(844,2842959),(845,986407080079573106),(847,968376736504135827),(848,1288079525166833686),(850,12323244749702583337014),(851,1008911882129981473),(852,1139514620849135674),(853,1558304301049856026),(854,1139514622124294256),(855,534855084408654759800486330503),(856,103366643826860),(857,968379483471134753),(859,981903480452620403),(860,12323433926726932758602),(861,123153691811936),(863,3383659),(867,986407080079966322),(872,102816283836554),(878,120960708640849),(883,981902930294153331),(895,29319698112929939274809369),(897,14161502355),(907,123709488234656),(912,11807051193449410158624),(913,842259452384034928),(915,819735405792378934),(917,118211594018951),(919,864771402066083904),(920,34156139261156903793066016),(926,1008886590141939808),(928,981884784526180375),(930,238048629981216),(931,968374535333167216),(934,1135006073687965820),(936,14362239088),(939,4169450606599229603872),(940,5111642633226190853694257642201120),(941,119859250593819),(943,6863013045421294633075),(945,9298140883637804326944),(946,1504255607963172878),(947,123156644954145),(948,1013428126947156118),(953,1139534963089530994),(965,66499000721085074328666226),(982,14698373267),(987,707150362641645626),(990,105563586428961),(995,65289410557456870878118033),(996,124257364779122),(999,13577312604387119996975),(1005,12323560071504010903566),(1012,1360192650246217770),(1018,123158188458017),(1023,111225787599529898595065903),(1027,117660630016064),(1029,1135034664279015539),(1032,121510196109427),(1033,1008923974476628057),(1034,1135012667535532079),(1035,4612208486017445355549),(1036,139103388975218),(1040,2629919),(1041,1139513522344116371),(1042,986407080079450226),(1043,4169401058205087686688),(1044,1288079525166710806),(1045,238048629882912),(1046,157784281055264),(1048,1008908577555570715),(1050,3383599),(1051,1585320401054597185),(1053,508942495175147542),(1054,990912328974811250),(1055,14020088509750865256508),(1056,990912328974688403),(1058,3547423),(1059,309519165923712734181814820878),(1060,1441214007527989280),(1062,2482463),(1064,67707963330605608711839777),(1065,1288079525166710798),(1066,10551974509357860085774),(1067,11142315338119512449038),(1068,123158188392481),(1070,1855551770315939888),(1071,1771099123350495248398),(1072,1288082823433101326),(1074,846779546565165170),(1075,139104060145778),(1076,8154325639884241059904),(1077,2398346971950310670350),(1080,15938423776683032313870),(1081,3514721),(1082,4169401060404110942240),(1084,2951812344557387202574),(1086,3948013103322547568654),(1087,123158188490785),(1088,3383643),(1089,2892123),(1090,1558304301117038618),(1091,67707889111224917988425742),(1092,1134987379708313724),(1094,8302007727250063229073),(1095,4169256920475211399182),(1096,14765744323),(1097,65289927079803932852248712),(1098,117660630564928),(1099,138552827887740),(1100,238051851247648),(1101,3416445),(1104,1139516821147631770),(1107,14430003350),(1108,123157516910679),(1109,986406527370879090),(1110,67706561197861988341252110),(1111,3383631),(1113,3579064711052024610830),(1114,3416411),(1115,139103791939698),(1116,1504264402646474766),(1117,360326455244308497),(1118,1288077325338148889),(1120,981884781506158646),(1121,292760366205812750),(1122,972895730502393991),(1123,986406529921523826),(1124,9335151504415446753448),(1125,1013430876934512797),(1126,981868287690989591),(1127,3481969),(1128,94905289007684416478355482),(1130,2398292928205429145614),(1131,6494024117452704669832),(1134,138553498378336),(1135,7969930299079226892424),(1136,9298028296396704841743),(1137,226503757889568),(1140,11142315338119445266446),(1141,19647258394225192691040270),(1143,100062068351030),(1145,14698438810),(1146,1139544860908855483),(1148,123155772538913),(1150,139102986403954),(1153,5111711971772808855189187672096916),(1155,118211594215559),(1156,623987673119747960288714285088),(1158,7084401006900703273116),(1161,7084387452663326171179),(1162,1558304301049856059),(1164,1441220604597805088),(1165,10552519497145680920590),(1166,67706967134359789363265632),(1169,120960977641586),(1170,123709555318944),(1171,842273747041992818),(1173,71334740861516985543000203),(1174,15237492522483032907790),(1175,76170370253875481286017038),(1176,107214867447922),(1178,118211594494102),(1179,8154384215269987958920),(1180,138553095848011),(1181,120410617782426),(1182,1288077324331466777),(1183,139102986281074),(1184,1135026965348057115),(1185,2213875024315052933134),(1187,333304857480085518),(1189,139104597278893),(1190,120960977617100),(1191,1441220604597633053),(1194,3579064711051689295904),(1195,13356005721448725102666),(1200,3579064711049474424846),(1201,846779546565181554),(1202,85772108693537),(1203,12765709902292852490266),(1206,117269494144196338226946082),(1208,1585329197751697440),(1210,9335061411529963667552),(1212,3579064711049474424854),(1213,1657386792527921249),(1215,118211594346631),(1217,122105197422654854925770786),(1220,3579064711051689295897),(1222,123709823836368),(1223,1562802403186180128),(1225,67707963330606158870315041),(1226,1139531665762648237),(1228,11585037213481465954351),(1229,8264573726323389055008),(1230,819754099772031030),(1231,7084198268492151259162),(1232,8265118743802991411383),(1233,2141111125762285635662218743189426230608003098),(1239,869297544366366874),(1241,157232310468625),(1246,554655170651310261786093240345),(1247,139104597278924),(1248,106114483200145),(1249,309519165813032273038830600224),(1252,1914091971287580689),(1257,972895730301067417),(1258,123708816728209),(1260,4612194984013112664081),(1261,292766963275612182),(1262,9298140903431966556219),(1263,1657386792527601681),(1266,360328654267564049),(1268,1139540462862344379),(1270,972895729294188627),(1277,534827880072593335069107159072),(1279,102261091606586),(1281,1878069771875745852),(1282,13577366650333239771216),(1284,120960977551387),(1300,837748699420827695),(1301,981886985562406939),(1303,1950164201432285231),(1304,100957481266341228285886534),(1311,4169450593402942357552),(1315,118761685434503),(1316,3579082725447983906838),(1317,2398346971401226027025),(1321,120960977158219),(1326,194068164870176),(1330,118761685704839),(1331,1657386792259026961),(1332,1008885488952279121),(1333,1441220604597854240),(1334,11806479192865622065184),(1338,102265051283483),(1339,12987070831177165439005),(1341,119861130215514),(1342,1504264404458881038),(1345,37783101309053011197304846),(1346,864790096045736000),(1347,1585329197751664672),(1349,995415378779332754),(1351,1139527816330961034),(1354,1504261105521393734),(1355,1504261105521393678),(1362,7969961829223346929810),(1364,990912328102027403),(1366,226503757791264),(1369,990912328639144093),(1370,66196547657538609962229900),(1371,14295900304),(1375,941344690761965702),(1380,157233317150742),(1390,990912328102273181),(1395,15200680128819680116784),(1396,15235293356),(1401,1288077326948761614),(1402,105559626489920),(1403,119857236893723),(1406,1008926170479853643),(1409,837769589873303595),(1410,1008905284121591904),(1412,117659959230487),(1413,12323244746403310125070),(1414,123155504037921),(1420,4169401060402902859798),(1421,183623408468015),(1422,11806425149670160719904),(1424,197919140020263),(1430,12765709907790813421594),(1443,105560230600737),(1444,11584821020907001929754),(1455,1950094375933706257),(1456,3948017612969488916494),(1459,4612167953617443332110),(1461,1292568831142920221),(1462,846779545893945483),(1463,76472675437228434505547921),(1464,119857237680263),(1465,11807051200046479826976),(1468,66498483964537087903039633),(1469,292766413519822862),(1470,2398324453953180532750),(1471,166029410197518),(1473,62870046285209169762017416),(1476,14362214455),(1479,98967590600816),(1482,71637008782007446792429600),(1484,1558304301452582941),(1487,1288061931168702478),(1488,481938492549734414),(1492,139104597057717),(1494,102262097961003),(1496,12987070831177367224352),(1501,1134992875521319005),(1514,5718927560397696532502),(1515,10552519497142728130574),(1531,8043618171438351753274),(1534,85772108431393),(1538,114852565058373787260248124),(1543,12766128789284396204058),(1545,3948017612972710477883),(1546,9298023790046486437952),(1550,120960977617035),(1551,14497276099),(1553,990912328303599755),(1554,13577312604388730609711),(1557,15101255875),(1559,7969961829224621981831),(1560,114852565058373786924490781),(1562,777482566437148365988521435162),(1566,954879131560116373),(1570,1558296054712647739),(1571,123158188081185),(1581,1008926176184057889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc155801106e9 0x82e1b6850483ef 0x16c23083f509e5 0x45c0f5405b8206) (w 0x1f1433085650112 0x19c1f982e88113 0x26bc0e08445088e 0x82c044801105fa)) (q (w 0x23d43b1406783ee 0x2f45c78039068e 0x19c10a82d7041e 0x2240e084470ac2) (w 0x140a044c1f70416 0xfa404482ff08ce 0xaac0e08445088e 0x22603381f70416))) (q (q (w 0x2e845fe805b0fe5 0x228405e80990ec6 0x2014033871b0112 0x7dc10587e70f8a) (w 0x2260af87f280cf 0x1f140af83830fe5 0x2220afc71b0fce 0x19c391815f00b6)) (q (w 0x1f140fb820b0fce 0x2092033c34900b7 0x57e02d808988be 0x1fcc53b83971019) (w 0x5c42eb866302be 0x604224806701c2 0x1f1438d8147104a 0x45c02d800b0012)))) (q (q (q (w 0x19c09f834c80cf 0xd3402d406780b6 0x57e07b838c828f 0x51c1fc85051276) (w 0xaac02d800b00ce 0x3f40af405b8f8a 0xfe43e285051276 0x54c270406781ba)) (q (w 0x175c2e78663020a 0x39c34782810bb6 0x3f414f4147831a 0x3dc244415384da) (w 0x4fc38d81470dfa 0x16c3d58067022e 0x1dfc41284490fe6 0x19e1fc890702a6))) (q (q (w 0x51e21e835d0b01 0x249c1cf80ff083e 0x24ec07088ab0722 0xdb410586610926) (w 0x16c3d587c500ce 0x51a033c0dd07f2 0x124c24783910342 0xd5438d817f0f8a)) (q (w 0x16c3d583f900ce 0x51c044836c828f 0x82a033c0e100ce 0x19e1fc80670912) (w 0x1b6c32386270329 0x26341e583e10786 0xd6c01c8395017a 0x1f1437e8365100a))))) (q (q (q (q (w 0x19c3f3805b0f56 0x11041f9844506ba 0x67c3b1408988be 0x4bc49280bd028f) (w 0xd941ad80670f8a 0x11041f984450f8a 0x8ca044c08908be 0x5e43e284f509e2)) (q (w 0x11041f980890072 0x226033805b08be 0x54e3f9818d0f55 0x203424c85e508b9) (w 0xe5401c87f30246 0x19c3f38089100a 0x57c224812682bf 0x54c3f980670fce))) (q (q (w 0xb62044c05b0112 0x3fa0afc06708be 0x13bc0bc81470076 0x11f201dc0390246) (w 0xf441718409090e 0x22d4331862f09c6 0x40c56485d90bae 0x126407084290ff6)) (q (w 0x51c01e81d4828f 0x49c01c8123101a 0xd3401d87f302a6 0x16c04480bd02be) (w 0x32201dc0670fce 0x6fc05e86fd0132 0x22401d80fd01f2 0x2a2a01dc05b0f56)))) (q (q (q (w 0x61c227403d85d2 0x19e0f3875e80b7 0xef2044c3f9091d 0x110444484610272) (w 0x60c380806b0e56 0xec2064c3f90a0a 0x1b7c41e88890092 0xef40c584cd0272)) (q (w 0x24d420f84610fee 0xfe406485050d36 0x60c38081790f9a 0x2a412982b28193) (w 0x1b7c3d7804900fe 0x1fdc1de818b031a 0x1184492412782f2 0x14e41ad8127028f))) (q (q (w 0x4a40bc87cd1112 0xc2a093c1830e02 0xe406a816b0572 0x63436f87af00fe) (w 0x11843fb83bd0316 0xff449a844106b6 0x5e43e6812702bf 0x3240c187010252)) (q (w 0x5e43e6815e824f 0x4a60c187010252 0x4a444484670065 0x60c38080c9024e) (w 0x60c0a387008193 0xaf4380412782f2 0x1fdc0c681870f5e 0xd9c4444127824e)))))) (q (q (q (q (q (w 0x1f3406d80c306b6 0xc42b988888187 0x30c3e3811506b6 0x5e41de84450882) (w 0x30e3e68127083e 0x1f34061850b0d01 0x1fda061c12702f2 0x1ebc18c818d076e)) (q (w 0x60c380841f0186 0x10fa061c7cd024e 0xe1c1bd8893080a 0x1a0425a85510986) (w 0x1c7c3d787f71196 0x1b7c0be81890316 0x60c380841f0186 0x5e43e680c9024e))) (q (q (w 0x24e44a089468187 0x49e07e875e8193 0x3d2094c2af0e99 0x14dc2e4813f09a6) (w 0xa8c156874d0446 0x614003870100e2 0x1c615587af0f9a 0x38c134808d0bd5)) (q (w 0x1c0440a85d7127a 0xc944ed82b10c3e 0xaac3d782910e96 0x74c18282a7022e) (w 0xb6c05e82ab04da 0x2341458128811b 0x1ebc186880c811b 0x219410080bd0556)))) (q (q (q (w 0x21aa038c071011a 0x16dc375408d81c2 0x7c09880b481c7 0x5c443084e109ca) (w 0x17442de8873020e 0x1ea200fc0e7030e 0x6343d740b59226 0x41e1ea848a81eb)) (q (w 0x229c60f846101fd 0x4c624c81f08253 0x66a0a3c14b11e5 0xbd20a5c891097e) (w 0xfbc205861b038a 0x57e0728499092e 0xd8c1c9862d04dd 0x198c45783c7078a))) (q (q (w 0xc94126815f09c6 0x214c0ba80e50652 0x11443138845011e 0x23e1ea865308a6) (w 0x93428f83a912f5 0x5cc2eb8aad049e 0xcac24c847b0cf6 0xf1454b862f09c6)) (q (w 0x23c323866d0d3a 0x23e1ea845308a2 0xbb40e5821d10d5 0x226c2eb861f1232) (w 0xf1a0afc1750bb2 0x1e120b5c76507d6 0x78a0bec7a10266 0x124146417f8b0a))))) (q (q (q (q (w 0xac40bf418181ee 0x136c13987f48307 0xae01586f6830f 0x24720c5c58506c1) (w 0x1d9c0c381791382 0x3c00c8128832b 0x4a61558195064e 0x3c00c80ff114d)) (q (w 0x2c120cac2ab064e 0x94c12a8195056a 0x13ba094c1870252 0x161413d41958686) (w 0x1c3c0ca845f09e6 0x5e40bd82ab03c6 0x61c015812911f2 0xaac0c581e28253))) (q (q (w 0x69c0948b0d12ca 0x4a60bc8129161a 0x5ee2a886e706c1 0x1102094c2bd0251) (w 0x13206fc0df0836 0xd6a026c46501ee 0xe6c295418786ca 0x21fc29c84cc8317)) (q (w 0x65600781290fea 0x5e40ca81a109e5 0x8dc2564195801e 0xb140cdc335001e) (w 0x5e40ca84f508c2 0x119c3fa41958252 0x69e09481950343 0xd6c006836711bd)))) (q (q (q (w 0x36007807f00fa 0x34019c0330155 0x69c0c0811501b6 0x21fc42c80f70092) (w 0x4a40bc81950fea 0x69e0bc86ae832b 0x216427a85390aa1 0x3c0948179034e)) (q (w 0x15440258032834f 0x69c3fa833509ea 0xce007812902f2 0x12c1c783810539) (w 0x130c2a888c506ce 0x5e43fa833509ea 0x654007800b0252 0x15440ae804c8097))) (q (q (w 0x32026c00f09ea 0x1240c0811501b6 0x12c07b804d10b2 0x3609481790066) (w 0x1ef407b804901bd 0x4a40bc800d058a 0xce233800d8016 0xb143fa819b0019)) (q (w 0x13ba006c1290066 0x21643de84610aa2 0x3c0948179066a 0x1112019c00d070e) (w 0x1243fa84f108ae 0x4a4018802f0066 0xcd2006c00d001e 0x5e4018c2c507c6))))))) (q (q (q (q (q (q (w 0x12e00781290067 0x12d42a8803d185d 0x3c00580db09de 0x12c23080f7022a) (w 0x118406f800d02f2 0x2c0bc804b01ee 0xd3c3fa400b801a 0x1fd4233800b0252)) (q (w 0x1232005c1290016 0x75a006c3fb0272 0x21fc005800d1552 0x3e42fb400d8252) (w 0x4f4116858503c6 0x2c12881d7099a 0x34094887f0fea 0x133420f87c68097))) (q (q (w 0x12c00c80f301aa 0x21fc3fa800d097a 0x30a006c12910b2 0x3cc1fd81390196) (w 0x4a443f87f50022 0x13607a87f68097 0x4c02881f50151 0x36406d8b6f06b6)) (q (w 0x1a409e806f0736 0x1340eb84bf00f2 0x1fd400581790096 0xcf4094885910fe) (w 0x36418d404b801a 0x1a603c807302ce 0xdec03484850879 0xd6c02880ab0152)))) (q (q (q (w 0x1bc1cd8ab5083e 0x21fc3fa817900f2 0x165419e812910b2 0x133402882c080e7) (w 0xa1448140c3897a 0xfec06880c302ca 0x5e403981d701aa 0x216443f87f50016)) (q (w 0x1ce2ca833d0252 0x1cc09e813903ad 0x4a443f800d0096 0x11840e8400d8016) (w 0x6240c2801b0042 0x12e00581290e5e 0x3425a81790845 0x1cc193833480e7))) (q (q (w 0x34094804b002a 0x1ef400a81fc8097 0x12c3388129058a 0x12e006800b0252) (w 0x4a416284610431 0x118419a407387f6 0x1cc25a832709de 0x5e4006804b0032)) (q (w 0x5ec277400d8252 0x5fa039c4ad0097 0x4a4061c00706ee 0xcdc2308c1e8197) (w 0x32c068c12906be 0x224c0fd8abe8197 0x37e230800b02f2 0x6e00d81890e5d))))) (q (q (q (q (w 0x118400681790095 0x2c06f801b002a 0x4a406583350f7a 0x190445a89148097) (w 0xf2c62380cb952a 0xd740068c5b0d4e 0x3d61f481290096 0x3de18b83150025)) (q (w 0x3e407a84670881 0x3d6094804b0fea 0x97a08ac1290341 0x8140bb8a3f049e) (w 0xb343f688dd0fe6 0xe5417089670596 0x3cc0eb80570266 0x16fc45a844101c2))) (q (q (w 0x191c32083e9108a 0x4546238a950196 0x1a9c3fa83cb009a 0x4a4025800d18b6) (w 0x3d40f1800b06ba 0x45623381228197 0x4e609487f50b0a 0x3d40f180cb09b2)) (q (w 0x12c43f833b06f6 0x12c0d040cb8252 0xfcc21e40f58252 0x92442e415d8b0a) (w 0x1fcc05e86a10bae 0xf409c804d031a 0x274c0f1800d18b6 0x111407086a70fea)))) (q (q (q (w 0x4a402580f5087a 0x274c0f1815d0196 0x12c3fa80cb01ea 0x3cc222403d8252) (w 0x1fd406580f5007a 0x58a01ec1290096 0x29c1ad83b30b62 0x3cc0bc88930f8e)) (q (w 0x21fc3fa80f501aa 0x4a4025833910b2 0x110407c814e814f 0x32e094800d080a) (w 0x13460789ed0325 0x304c3208499116a 0xed40658c47152a 0xf2c1ae837b06b6))) (q (q (w 0x1e8c62d86a70fea 0xce401e800d02fa 0x3d4094804b014e 0x211435080bc814f) (w 0x13424c8c450cba 0x1e8c62d86a70272 0x1fd44e981e3007a 0x3401c81290096)) (q (w 0x10f41f4844501c2 0x29c2f180a701ea 0x1fd201ec00d01ea 0x109a053c1290306) (w 0x29c01c83f30aea 0x1fd443f803d08b6 0xf600681290096 0x12e3fa83370065)))))) (q (q (q (q (q (w 0x11041ad80cd16f1 0x29e07980d50ae6 0x2c4055814d00d1 0x27c057406980f2) (w 0x3340b0828b0636 0xf400581790882 0x4a406a80f30022 0x13641ad807f08ce)) (q (w 0x1f1a008c5730032 0x119c05340cb88ca 0x640bc80cb0022 0x224a008c0d501e6) (w 0x11840fd876900a6 0x4a40bc801110b2 0x3cc35980f30016 0x5e438b40118252))) (q (q (w 0x60c01c4053807a 0xa2c00940a7801a 0x2ac057804f0452 0x5e40b18149029a) (w 0x75c03c800d007a 0x216443f800b0022 0x32e053812900a6 0x42c0f1813900d1)) (q (w 0x3401e817901f2 0x2164005801103ae 0x14c43f80cb014e 0x7d405840698252) (w 0x24ac05740f5809e 0x3dc009831b045e 0x11141b2835b01ea 0x173401e817900d2)))) (q (q (q (w 0x440eb80790852 0x36405388590016 0x14c43f80cb01b6 0x8ac06040698252) (w 0x13c028801306b6 0x264c0a680ab015e 0x32c06c80db00d2 0x21640eb8079014e)) (q (w 0x10a42e6805310fe 0x34005812902f2 0x362338011007a 0xf400687170fe9) (w 0x2e0a006c12902f2 0x75c02888c700de 0x15dc49d837d099a 0x5e409f83f90112))) (q (q (w 0x216443f87f50016 0x4600681290672 0x2ca01ec03902cd 0x75c2b2813701aa) (w 0x21fc3fa800d0016 0x18fa028c1290672 0x7e420f835b06ca 0xce40bc80b1077e)) (q (w 0x4c027885101b6 0xe44c983050602 0x14403c813b0022 0x21643fa800d10fe) (w 0x30143d140538252 0x185c32082491136 0x150c02983cb152e 0x2f46238c5b02a6))))) (q (q (q (q (w 0x13418282db0106 0x1dc01c89930612 0x14403c813b0022 0x4a443f800d10b2) (w 0x3641808160809b 0xe5404c887880a7 0x235c055823d0796 0x1b405e8013009e)) (q (w 0x4462d8201041e 0x216403c8053188e 0x1fd443f80510276 0x1a60bc800d0252) (w 0x1b6027839d0155 0x1b400983050079 0x14c034804d00de 0x44028813b00f2))) (q (q (w 0x21fc3fa800d02f2 0x2db2008c12910b2 0xc1430c81d70276 0x34005817900fa) (w 0x4a442c887f0fea 0x44156817e807b 0x21fc09d80530026 0x5e400681290fea)) (q (w 0x7d40314011807a 0x14c0b18017009e 0x75c09b80f301aa 0x3400581790022) (w 0xce442c887f0fea 0x35a008c03d0252 0x13c1ad801704ce 0x4dc07980d50f8e)))) (q (q (q (w 0x1fc0eb841f0582 0xce401e801100f2 0x5e43fa887f10b2 0x46006800b0252) (w 0x17340bc85731119 0x19c2009c4610852 0x10a42e6801307c6 0x1184005812902f2)) (q (w 0x37c27940138022 0x118400987bd0036 0x44005812902f2 0xc2005c1290096) (w 0x5400881790206 0x42009c1290016 0x5e09480c301a2 0x13cc492860f00e5))) (q (q (w 0x8400b87bd08c2 0x2c00a80110026 0x2e0948179001a 0x221a006c0730b55) (w 0xaac15440118132 0x5e0058b470027 0x307200dc0990915 0xd4c2a04031892a)) (q (w 0x6a01ec459061e 0x16141fc880507aa 0xaac3be80170026 0x112417c4013817a) (w 0x2f400b840f0542 0xaac3be80e70026 0x161440282bd0df6 0x14f2009c2ab0efa)))))))) (q (q (q (q (q (q (q (w 0x148423f40178286 0xffa00dc123116e 0x187c33182dd0b72 0x21ac2eb823f0486) (w 0xb840748099117a 0x24bc21880c88097 0x1d0c3fd804a809b 0x12e07482a10f2e)) (q (w 0x1fc2027c7590179 0x20c43ef40138026 0x14e06e866080a3 0x18e21784351165) (w 0x1a63c78b2d0f29 0x1b62e3815913b5 0xa44037c4fd0179 0x13fc280854880e7))) (q (q (w 0xf3425384e280ef 0x20e1f783fe80f3 0x21cc03c840b07fd 0x39408d8a6b0c4a) (w 0x123c0c58322814f 0x10ec06740b3827a 0x13fc280897a8183 0xfdc131815e8187)) (q (w 0x326217844b09ba 0x122c1ea8b7b0e35 0x3ac0ba40cb8132 0x6d411a8742819f) (w 0xe8c3f085b281a3 0x12e419240d58266 0x45c248817c81af 0x1ebc43485a681b3)))) (q (q (q (w 0x1dd4355877c81b7 0x3ae4108b1c81bf 0x5ca079ca030bb1 0x28ac45d40f596d6) (w 0x156c4cc40f78d92 0xe542ec86130c22 0x1e5c4028099012e 0x3e61f580bd07aa)) (q (w 0x264085c24904d1 0x3e43f98051017a 0x14408587f281f3 0x23c413410b8132) (w 0x2643c887970dd6 0x190c26883aa811f 0x10a404780970bba 0x1f9a047c0990562))) (q (q (w 0x2f5a047c08f09a2 0x191c31388451092 0x178c1ae80990c56 0x23c28e85930afa) (w 0x460288010811f 0x2582047c0bd011e 0x19b41b9875b0132 0x44094c449106e)) (q (w 0x46188808f017a 0x16143ba818f0ed5 0xbcc05e82490132 0x1552008c0f90022) (w 0x20343cb82e10bca 0xc92047c3eb07aa 0x1f7c3fb82e10176 0x93c19440bb8f1e))))) (q (q (q (q (w 0x4de44c866c81f3 0x1e643cb849909c6 0x179409841398f1a 0x4ee3f3880d0263) (w 0x2f4124882d012d 0x270c1b8834a812f 0x2f412480f10c56 0x1894457887309c6)) (q (w 0x1fac17083250c3e 0x4ec04b87370fc2 0x4405d808f0272 0x2f427e88048023) (w 0x27fc1ea808f8522 0x125447e409787d6 0x1c2433686a909c6 0x26412486531056))) (q (q (w 0x1f9a09cc78d0f2e 0x4a4091408f811e 0x18c56441298072 0x24455680990bae) (w 0x4e404782490252 0xabc05e810b012e 0x119c06386fc811f 0x2e2401c81230892)) (q (w 0x31e2c38090812f 0x27fc09983d5012d 0x45204bc8ef07d6 0x1bdc063810b8072) (w 0x1ddc08682db0d1e 0x7c343410d80a2 0x1bac22484f70a52 0x42c09185670a62)))) (q (q (q (w 0x1ca43c8803906fe 0x31c3c683950ed6 0x255200fc76b0f2a 0x48c47e844905b6) (w 0x22bc35241158072 0x25e42c38663086a 0x12540918449106e 0x4cc08a80910856)) (q (w 0xb6c4c4401f803e 0x48c47e86f50892 0x7c53d80390216 0x7e047810d012e) (w 0x203405e809904f9 0x23e1f589ff07aa 0x13e435f84e70f29 0x17a427186350cc6))) (q (q (w 0x1e643cb849902de 0x4c440440978522 0x28c2039c09700e6 0xcac1b78379140a) (w 0xe8c0b840978c76 0x1134217809504de 0x128c04b85e9063e 0x21cc41b84e300f2)) (q (w 0x189c2eb88af119e 0xc9430f86230c4a 0x1f843f587e705c2 0x23c039878d0e6e) (w 0x4400f82910176 0xf0432a896680e7 0xf54406835910aa 0x23e1f589ff0266)))))) (q (q (q (q (q (w 0x19f40e5821f0649 0x33a04bc919025a 0x25c0344095812a 0x220446780f9012a) (w 0x198c3338627108a 0x1dac24c84e30cda 0x1e4439487990f2e 0x126414c877c80d3)) (q (w 0x4cc3c1877f05c2 0x25e16880bc812b 0x1a404a83c9101a 0x2f2034c01f011e) (w 0x1e343f387e505ee 0x4400f80690fd6 0xa543bb406980e6 0x1e3c3ef80510fee))) (q (q (w 0x4400f807300d2 0x19b442284ce8023 0x7a200fc663115e 0x15341ae84490a3a) (w 0x19b434e862b106e 0x2f4124882b0c8e 0x92430687fe80a3 0x1e5c27d805080d3)) (q (w 0x2a1a028c31113fe 0x1e2400d8449026e 0x1e6403480bc80e7 0x27fc028879500e6) (w 0x7fa028c0110f2e 0x2cc03d823d0366 0x1d7c07087470426 0xf5406e8bad0a26)))) (q (q (q (w 0x26415883cb0ca2 0x148423f8477017a 0x1944d140698296 0x124453a81b300d6) (w 0x2eb4330839b0166 0x21244a58b8e80cb 0xa942eb861f0b1a 0x144c3af80e11592)) (q (w 0x11fc034848b07f6 0x2f404c814b0a42 0x1c6a034c2af0022 0x12fc039ca7501ea) (w 0xc5c0d9802c80f7 0x11dc040853f0b4e 0x206231828e805b 0x19441ea802d171d))) (q (q (w 0x3f41f2402d8796 0xc5c4868a7500ca 0x2eb45c7853f0b4e 0x11dc15282af017a) (w 0x1960a5808108fe 0x6f2047c5190181 0x23c28d81db0952 0x122c1fd80650492)) (q (w 0x20423f8477005a 0x13ec1578069054a 0x52c05e82b10132 0x2972016c0510022) (w 0x1254266897102b2 0x191c2f0844080cb 0xf5408483c70892 0x23e266807280d3))))) (q (q (q (q (w 0x374029874700cd 0x23c03980b300cf 0x14405e80990a42 0xf5426840958022) (w 0x25628e80bd012a 0x15c05383591591 0x1fec40680670dfa 0x11240f440678e86)) (q (w 0x19b43158a8706ba 0xf54124882b0c8e 0x13ec05e82b100ce 0x5400c804e80cf) (w 0x19c04a800f014f 0xc440288011005a 0x19e1cb801a805b 0x32c05e40958296))) (q (q (w 0x150205dc3f9028a 0x3061a8835308c6 0x14c065c5e5020d 0xfe44bf80bb183a) (w 0xfe44bf8095014e 0x11fc49189a0814f 0x21d403d40bb8036 0x2ec1a889bf092a)) (q (w 0x1ee2b480bd0132 0x62a032c065011d 0x2bc024809f027a 0x12c37e819d0162) (w 0xc7c1e583d10192 0x90c03f87450cda 0x292c47586db047a 0x20345d6807305c2)))) (q (q (q (w 0x2f404c87430ff6 0x20ac43840498742 0x124025c3d50492 0x264032892306b6) (w 0x29c03d8091017a 0x1260088051005a 0xc7c03c80c909c1 0x23ac12187450cda)) (q (w 0x1fec4068bad05c2 0x2c62032c0990e86 0x26403283d500c6 0x13e431c88e280c7) (w 0x2eb417083330cea 0x12543fd8805101a 0x2f404c804b00c6 0x24403d804906d6))) (q (q (w 0x44028802d014e 0x640a5804e805b 0x144016800f002a 0x81c4cd402d8022) (w 0x1e3c05e80498fe2 0x119c07f402d805a 0x3c00c88a7183e 0x13e01681988097)) (q (w 0x92404c892d1559 0x16143bf877d017a 0x1e2a028c02d009e 0x1edc0628a49092a) (w 0x15d42a0893b022e 0x1a6c41280e10172 0x2f52031c3f908f2 0x1164375893b01ce))))))) (q (q (q (q (q (q (w 0x27fc031844908ce 0x18e11083f91262 0x2e424a856d08d1 0x1a6c41281c3183a) (w 0x203417080dd07f2 0x45c3474065812a 0x119c22c86fd1276 0xfe440682e100ca)) (q (w 0xc40e14065812a 0x24ec08b80c51492 0x38405c85750a82 0xc641283f90d36) (w 0x35a032c09700c9 0xfe434d80b90ada 0x194031407385c2 0x4449882210226))) (q (q (w 0x10b2032c051005a 0x23bc048807b8bca 0xb403280910b0e 0x3420b84d680cb) (w 0x6ac22084ef124a 0x1fe21485cd01c2 0xadc0d283af0019 0x3621485cd00fe)) (q (w 0x1dd43b5806f0ef9 0x13bc0cb854480df 0x154c2a7408f835a 0x3da04bc8170942) (w 0x1e0c0e783ed0dba 0x11141f4835d012e 0x1dd43b8821b0882 0x160c048849b0e0e)))) (q (q (q (w 0x178a04bc2ab0ed6 0x263407b8ab706ba 0x1e0c0e783ed0dba 0x184445a889b02aa) (w 0x25c07082b70bb2 0x1c1c2c180910d6e 0x86c3b887750ed6 0x25e15585850936)) (q (w 0x117c025812f0019 0xff407f400d8556 0x238204fc445087a 0x1b0c36a86d9004a) (w 0x1c62012c3c71176 0xa4c2a382cf040e 0x2f404c8597125e 0x941ae843d07d2))) (q (q (w 0x12c097807f09b6 0x171c4c683cb0556 0xe427781ad1196 0x18042ec861108be) (w 0x24400685dd0c86 0x22d430380970b0e 0x3409788cb0bb2 0x24422f80390096)) (q (w 0x1bc04b82ab0b0e 0xf2006c2ab012e 0x30d2012c3f9086e 0x2e7c2ec8611023a) (w 0xf63b587070132 0x2c0c58481b10dd1 0x73c23986c90efe 0x4ac01e8783025e))))) (q (q (q (q (w 0x2f401280910b0e 0xf600682ab028e 0x2c0c1d6407f8b0a 0x1774300877f017a) (w 0x86c04786c91366 0x126c383811d0ee2 0xf403f82ab0ed6 0xb9c06a400d801a)) (q (w 0x1f6c167845504b6 0x6d414981df03ba 0x177418e86110c86 0x2b2404c82070bb2) (w 0x13945d883ea807b 0x4c01e80bc80ff 0x24fc574403d801a 0x14d204bc2ab0ace))) (q (q (w 0x180c2de864502d6 0xd7405e809911d2 0x29e00980e1088a 0x12644428883150d) (w 0x1bdc38086fd0266 0x29c22484670e82 0x39c14b80130556 0xe404b800d007a)) (q (w 0x27fc4fd8796807b 0x112402e8bb0814f 0x1e3424c8013014e 0x1e3c01c80970f32) (w 0x119c053405d801a 0x17407380130dd6 0x1e3c3c687990932 0xf401c8097001a)))) (q (q (q (w 0xaac037403d818e 0x1762c2803d807a 0x1dd406f86990d49 0x110422283e906ba) (w 0x23ba037c2ab0222 0x26458540978556 0x17743218097017a 0x24403780e11052)) (q (w 0x1dd4515876b0b06 0xaac01e805d0eee 0x11fc529403d801a 0x1761ae83651636) (w 0x110422283f1030d 0x1bdc03486fc80df 0x1a6c223846706ba 0x3bc073809107f2))) (q (q (w 0x2f404c800d01c2 0x162034c585007a 0x29e3c787f70d76 0x18c5d68b4911d1) (w 0x4c08b80a7020e 0x30418784f71276 0x18041fc8113012a 0x177404886110d06)) (q (w 0x1a40ba85870bb2 0xaac498800d0132 0x18e2c2803d017a 0x211424a8a0902e5) (w 0x18ac00f864709c6 0x1c9c1cd80bd0132 0x1114220835d07f6 0xaac3b88a4700de)))))) (q (q (q (q (q (w 0x3841888069812e 0x343bb8111007a 0x3fa053c0630556 0x18dc0818363003a) (w 0x10f419582e307f6 0xf141ae836f074a 0x1394321840d0c56 0x2b2400f85dd09c6)) (q (w 0x10a403480bd0132 0x25c0888779007a 0x18c155800d0eee 0x1ea034c311014e) (w 0x1a41108091012e 0x3401e80630eee 0x11bc2a2400d8556 0x49201ec08f0cd2))) (q (q (w 0x76c28e806386ba 0x1b2c11c8a671172 0xe2a034c7971452 0x25e0f1807b8016) (w 0x212006c2ab001a 0x482049c8190126 0x263c44240a78016 0x30ac2c387b2815f)) (q (w 0x13bc05f80068163 0xb12003c1790be2 0x11cc257833513aa 0x11cc19b40b9800e) (w 0x1e12003c0b9000e 0xf8a027c00d009e 0x76c03140b98346 0x1e14032878e80c7)))) (q (q (q (w 0xb443f940bb801a 0x3161a98344817f 0x15fa063c1b701a1 0xa4440c8093050a) (w 0x117c1c440938b0a 0x1e242c28291025e 0x2fdc14c40c98176 0x341c281590b8e)) (q (w 0x13bc3c687990f2a 0x2ec22f80250072 0xa4406485870142 0x2ee3cb87890b0a) (w 0x14c443985e70b95 0x32658e85bb0c4a 0xb6c47e8b9510cd 0x149c1e240c98192))) (q (q (w 0x7244ef808b07b2 0x2ee03d80ba8117 0x5f2067c00d00c9 0x26444a8961012a) (w 0x22dc22480cf15ea 0xa4400680bd0a1a 0x1e8a049c5850126 0x2ec00680930092)) (q (w 0x1bb2024c07b017a 0x112423381170dfe 0x44c0a280310112 0xc6006879d0522) (w 0x1e840be8499015d 0x225457a82870062 0x1ebc3d485850522 0xc600687a30092))))) (q (q (q (q (w 0xa44018800b1129 0x24e0678031801a 0x1bdc49d81171379 0xfe4039846708b2) (w 0x1fdc45480a10022 0x3404987bb11ba 0x12405d85850522 0x4ba008c07b0062)) (q (w 0x24e44f2403188be 0x246a024c9410dbe 0x26402489dd06b2 0x2f4006846b033e) (w 0xf2c22f84ef025e 0x2ec0128039131a 0x28400885851856 0x195a024c2910b0e))) (q (q (w 0x1e840be80738132 0x1c82049c00d0f52 0x1b42eb81a30c3e 0x4bc00680a31592) (w 0x117c049803909de 0x161461580bb004a 0x2840088049017a 0x1b7a008c2910b0e)) (q (w 0x42024c8090116 0xd5c062401180f6 0x5d442988cc80db 0x2565cf86e080f7) (w 0x1cf2051c00d0169 0x1443b640af8eb2 0x1dda028c011001a 0x44006876d00ca)))) (q (q (q (w 0x8e403183c680cb 0x2d61fc810680c7 0xb1a040c5210101 0x124442f899f00d6) (w 0x2cc1cd81b301b2 0x41c1fd80a30e5e 0x11fc3d180990f56 0x343ce806d06b6)) (q (w 0x1ac0f3812680d7 0xabc04c810707f6 0x1eac40380810562 0x3402887a30b82) (w 0x21f43d0406b89f6 0x3ca059c00d02fa 0x16e40ba857105ca 0x7c03c40bb8236))) (q (q (w 0x1d5a062c44907de 0x2ec062406180c2 0x299405786ed00ae 0x184224868d0562) (w 0x14cc42382450482 0x201c059806b0f5e 0x2bd42e08099085a 0x1e943d587a30f52)) (q (w 0x13c028800d0e5a 0x13e0068051005a 0x10b405980b50121 0x1e8c3d48af50132) (w 0x194006802d0f56 0x8a016c0bd009e 0x2e7c38540238492 0x13e00687850132))))))))) (q (q (q (q (q (q (q (q (w 0x92401181b50bf9 0xf844c64023840e 0x1462fb806f0a8a 0x1c1c16f80eb173d) (w 0x1db43b5803f0132 0x36a02bc011001a 0x156416d80590a62 0xb3c166865711a2)) (q (w 0x184434180a30f52 0x13c38585d9023a 0x136c00687850132 0x2e42c1809108be) (w 0xf841f8894c809f 0xb42a2898d09e2 0x1e542e3865680b3 0xda032c0990f1a))) (q (q (w 0x1a5430f82070bae 0x1c4a01bc249163a 0xdc16f871900e6 0x20402c806515ee) (w 0x2f405c804f09f6 0xb42c1809108be 0xe8c1b188ba809f 0x10c28f86790c5a)) (q (w 0x2940208a67008a 0xf6423885c50d26 0x343c2872d0d9a 0x213403440418122) (w 0xf64323869d0506 0x160c04886cb1056 0x10e04c800d0c16 0x117c38b826109dd)))) (q (q (q (w 0x215c23886d8808b 0x26c36e861d106a 0x1040218045035e 0x84027860b0132) (w 0x160c048845f0562 0xb405e8057001a 0x20d406380f08083 0x162404982490c3a)) (q (w 0x44214845f004a 0x10e020802d017a 0x1bb405186910e15 0x252022c00d0f0a) (w 0x175c07188bd0132 0x1160228b1d0c3e 0x244006812f02b2 0xb405e80410086))) (q (q (w 0xb6c47e8158809f 0x15140228059801a 0x2e40fe804f08de 0xb405e80430122) (w 0x21a452940458082 0x267c4ec8879022e 0x1b3405187a907b2 0x11e401684db0f0a)) (q (w 0x19604c800d0c16 0x24430e85d70871 0x11403280990086 0xac40d74069817a) (w 0xf2c27984ed096a 0x2f402b800d00d2 0x22a034c045005a 0x1774323869d0c02))))) (q (q (q (q (w 0x38c36587951056 0x20ac32388b880d7 0x1ce57988bd0d82 0x29b416d88fd0091) (w 0x1804321861f064a 0x1cc2ee85d7119e 0x1514024c09900d6 0x194034846f08e6)) (q (w 0x24400680450c16 0xb405e80410086 0x1e840dc87a8808b 0x4400687850132) (w 0x5641f6805880cb 0x2bdc01b4059801a 0x2c7430f85d701c6 0xac4027846f00b2))) (q (q (w 0x19402180910172 0x1040168057008a 0xe6403d4037817a 0x13e04c824900d6) (w 0x4409789090562 0x11403280430122 0xdc020802d00ae 0xfb40264057817a)) (q (w 0x11bc2398049009e 0x92401b809900ae 0x10c048804500ca 0xde01680bd0082) (w 0x14453a81ed03b1 0x1e5c016800d0172 0x2eb42c180910132 0xa0a020c0bd006e)))) (q (q (q (w 0x1fa432386030b7a 0xf2c02086db145e 0x13ec0408545131a 0x342c18091175a) (w 0x10601b80bd005a 0x250c36d80b914e9 0x2eb440682e11496 0x1eac0168041025e)) (q (w 0x2f404c8797001a 0x7b422a4041806e 0x8fc12180b90006 0x84c18e87e905ba) (w 0x201430886010c3e 0x17642ee85d7175a 0x1bf42c180e90b6e 0xb422f84730122))) (q (q (w 0x343d587fb0022 0xdc05e80990f2e 0x1d6c32b88048007 0x26400180410fce) (w 0xe0168037017a 0x8c04282e10f99 0x30ac04887c10b06 0x1e743c487c5017a)) (q (w 0xb40018341067e 0x29a001c011001a 0xf8c1eb40238b06 0x341588334805b) (w 0xde008800303c6 0x78c00682b10fe9 0xdc01680110006 0xc0f18179001a)))))) (q (q (q (q (q (w 0xac419b402d8022 0x4400181e3001a 0xf2c4c64003805a 0x4603c8082801b) (w 0xa016c2c30005 0xc0400140378606 0x10e0a180028083 0xa022c13f0005)) (q (w 0xb4c001404985fa 0x13e16b8002809b 0x4d2028c02d0419 0x9b40014057805a) (w 0x19617f800280b3 0xa034c2fb0005 0xc1c001406b841e 0x1ee182800280e7))) (q (q (w 0xa041c5a90005 0x1c0c00140858ba6 0x2463b980028117 0xa049c9e90005) (w 0x2acc00140958f92 0x29612e80028147 0xa053c2650005 0x25d400140af90ca)) (q (w 0x2ee29e80028167 0xa062cc230005 0x2b7400140c78da2 0x34634f8002819f) (w 0xa06ac58f0005 0x104c00140d98a4a 0x3762cf800281b7 0xa071c8230005)))) (q (q (q (w 0x1eb400140e98d62 0xb6016816e81d7 0xa079c8410005 0xd400140f583e6) (w 0x3de2f68002806b 0xa07cc4030005 0x232400140fd92c6 0x40e112800281ff)) (q (w 0xa02ac0550005 0x1ab4001410982ae 0x43613580028217 0xa038c0710005) (w 0x5c001403b8076 0xe4424a80ce8007 0x10403d8508802f 0xfc2e1404181ba))) (q (q (w 0x2c2422f869a80f7 0x2d9c383411381c2 0xb453d41158eea 0x27208ec0a1112e) (w 0x2ea204ec2bb1382 0x4260e981090512 0xd7402e88c11635 0x11da02ec0bd088a)) (q (w 0x45c06f8727018a 0x1741f480cd1022 0x1df40888a470882 0x197432384fb0102) (w 0x17407088c280bb 0x28405e82491056 0x1c1a02ec77f0b06 0x12ec26c877516c2))))) (q (q (q (q (w 0x2a3c049835b092a 0x267406c806b044e 0x1db403281090576 0x160c050808100ba) (w 0x2642c2877d09f6 0x22bc031405d817a 0x134430f851d106a 0x142031c2491092)) (q (w 0x17cc2fc81e1038e 0x223c134805f0406 0x8ea028c249061a 0x33c383405f83ca) (w 0x25c42558391092a 0x24e336864714fa 0x1c9c27184950189 0xfec523806f003e))) (q (q (w 0x2b2407085830142 0x23bc0838093108a 0x1be3bf80bd0222 0x24e12482ef0e61) (w 0x1b24125847115cd 0xf2c049876d011e 0x2840408545131a 0x1ddc01f87070b06)) (q (w 0x13ec05e811100de 0x1be3be877f0a66 0x23bc047c01f0995 0x284383803f0eee) (w 0x1bc3ba858316ce 0x1df43c181110efe 0x1742c280bd0132 0x3ec13f80a480bb)))) (q (q (q (w 0x2dc013805080df 0x92404c826911aa 0xc532872e804f 0x2a1c3d0844901ee) (w 0x1ea4323866d152e 0x164409240518556 0x1cbc0f3836914ca 0x5cc08b80e30176)) (q (w 0xabc1558051108a 0x2643d18af5100e 0xf5403140518556 0x24e4ca85ae80c7) (w 0xc036847f0e7a 0x296059857f160a 0x178c20c84170b49 0x1ac02640bb887a))) (q (q (w 0x25fc22381cd0536 0x2c6c1ae80bb082a 0x15fc58280a515fa 0x191c03187f10166) (w 0x1bc27d8081055e 0x20ac05e80990492 0x111a035c0bd0492 0x3ec04580d10a32)) (q (w 0x17403580508117 0x18c3e8406b817a 0x1ac052c0990b06 0x14605e805d00a2) (w 0x1b423f809300a5 0x42c2bf8b8f0006 0x13644ca84588007 0x2e641ae871b0176))))))) (q (q (q (q (q (q (w 0x2014323865d02d6 0x89c02740538fce 0x5cc26c81170b4e 0x14c5d088450e36) (w 0x22c04080030fce 0x42c2bf8b8f100a 0x1743a884fb055e 0x1443f980bd0132)) (q (w 0x37403a872e8007 0x30543d080f3019e 0x7c4b884cb092a 0x14cc030844914ca) (w 0x1cb43d487a315ea 0x10a404c82ab0f5e 0x14e04c806280a3 0x15bc33f82ed01ad))) (q (q (w 0x223c0028b2103de 0x1f3c61283d3079e 0x23743fb882b0d3a 0x924029873b0fda) (w 0x264157829100a2 0x144052880680a3 0xc05e805d0556 0xffc1f7810e80a3)) (q (w 0x30f2031c7f30ff6 0x1f41f881690562 0x12545dd80a30082 0x9e42b88b8f0b36) (w 0x5cc08b80630b72 0x1fec192861f0bae 0x8fc30582af0e86 0x2f415587ab0486)))) (q (q (q (w 0x1fcc33680790d7a 0x1e40314041901a 0x20fc3f340638fe6 0xbb42dc80410ae2) (w 0x1fec33686bd00c6 0x8fc3f9880d0e86 0x2f415587ab0486 0x80400080468083)) (q (w 0xa4423c80dd00ae 0x5ac014812c8003 0x198c45780010fce 0x25b403185d50bde) (w 0xbac17680b71306 0xc945b9817502e6 0x189c3028845129e 0x20343a187fb0082))) (q (q (w 0x1eac12182af0fe6 0x2ab2000c0bd0556 0x20ac336806301e2 0x20343a180bd0002) (w 0x2643a882ab0f56 0x2f402e800300a2 0x264046829e8003 0xdc54281bd0492)) (q (w 0x3e405380e905b6 0xcc460e40038556 0x3ac2a2872f131a 0x2e43858b670f42) (w 0xa63d480bd0132 0x1b3434983d908e1 0x20453280290aae 0xabc00187af08be))))) (q (q (q (q (w 0xa615587a9017a 0x427d82ab100e 0x314191404180ba 0x1c7a023c545183a) (w 0x195c1e5811f0592 0x11c49c87eb078a 0x2024444882b0c8e 0x1ffa028c0bd0132)) (q (w 0x11c4c686730796 0x20ea02bc0bd0a8a 0x202c4c64027804e 0x1ffc61283cb0a3a) (w 0x20ac34e80270a66 0x2f4124845f00a2 0x9c0dd8736804f 0x1bc532805100ae))) (q (q (w 0x13ec148845f0102 0x264415869d0d12 0x1662013c0bd0492 0x1433f856f05da) (w 0xf4c1e78b2103de 0x14cc3ff888f184a 0x9c3eb87dd0e66 0x20ac34e86bd00ee)) (q (w 0x26402082490b06 0x415780030522 0x2e3a002c0bd00ba 0x9e07c810b0afe) (w 0x28bc36e8647152d 0x2d9c38d80b90136 0x299433080470fce 0x160c3ec845f0102)))) (q (q (q (w 0xaac1578027101a 0x20140c884fb017a 0x17400080050132 0xdc2bf4001817a) (w 0xb6c100804c800b 0x38414d886b0426 0x4412183a68083 0x8ea023c61f0cc6)) (q (w 0x17d408d81e10412 0x78402f405181ca 0x2464121896d0bde 0x144008866d0c4e) (w 0x2b2405b80e50486 0x26402385d702e6 0x2008c047106a 0x12ac19040018046))) (q (q (w 0x38408b80f48047 0x405e8ac902e6 0x16a028c0bd0132 0x15e3d186ed15ea) (w 0x1e0c01f894f0e0d 0x112436387a080bb 0x18ac2728a9706ba 0x1ea40008af500bf)) (q (w 0x198c2ee86430132 0x1bb43b6815b0bae 0x15c0504063817a 0x1fd405e87a300c6) (w 0x402f80bc80c7 0x324456405f95ea 0x264000803b0492 0x3fc304406b817a)))))) (q (q (q (q (q (w 0x19e000806680db 0x10b2037c49501fd 0x161c04c877711de 0x1fd405e806b0142) (w 0x185c3ba406b80c6 0x1e0c3bb822111de 0xec12482d10efa 0x1d605e80990002)) (q (w 0x141421280db0961 0x18c3fa807480ef 0x44461407580d6 0x1de404c86e90eee) (w 0x225c15485870e4a 0x1ac03a80a11612 0x4603187f5017a 0xc600880010061))) (q (q (w 0xe43d0800d152d 0x56c2ee80250c86 0x2f43b687a90132 0xb4401d400d8002) (w 0x452031c001017a 0x1df43c18221007e 0x405e809900c6 0x440108031001a)) (q (w 0x1dfc16d8b1c801b 0x4bc25784c511fa 0x187c02e8001017a 0x161c04c81750bae) (w 0x340508b09112a 0x3604b8011017a 0x190c05e809900bd 0x1442eb86630bba)))) (q (q (q (w 0x4402b879e8023 0x3405e87a30f52 0x401d40118fea 0xabc03781408043) (w 0x10cc01080910ad2 0x175c30f86630022 0x1fd4000800d00a2 0x1e8c02f87a88043)) (q (w 0x177432180bd0132 0x1fd402885d70cc6 0x10cc01d4031801a 0x402885d70c3e) (w 0x3401887f500af 0x10402280f48063 0x50403f80471776 0x1bf440987f30ff6))) (q (q (w 0x2dfc331802100e2 0x187c00884330062 0x1442ee86010bae 0x343fa80010132) (w 0xabc5424011817a 0x407c80fd006e 0x13dc27387a08043 0x1a0c3d58029004a)) (q (w 0x1ea400580510bb2 0x401080710002 0x10ca010c00d0022 0xa602885d70c3e) (w 0x34010800b00ad 0xe00380028017 0x404397804301e9 0x8649184f0800f))))) (q (q (q (q (w 0x8a42ce80ad092a 0x82018c00105b6 0x16b416a80a909d6 0x40c0178031015e) (w 0x79c12b82a5010a 0x155c0038009006a 0xb444d88cf0f42 0x1e7c02885d90bba)) (q (w 0x1c4299810d0016 0x2f400882af0006 0x1ea43d58001001a 0x31a001c0110066) (w 0x402c80f50d16 0x1f9c0228b72800f 0xabc0138071005a 0x187c00080bd0fb2))) (q (q (w 0xcc02880290bae 0xc00580070022 0x135441b4003801a 0x19c01c40078ffe) (w 0x154032800111fa 0xcb4055400b8006 0xf2c41e83bb126e 0x44a3862b0722)) (q (w 0x412006c0bd0132 0xd8c31b832b01a6 0x345344011880e 0x111c01780110c56) (w 0x112400e83690e56 0x1cf41d087ed11ba 0xc3c0838aa50e2a 0xfe408b80450086)))) (q (q (q (w 0xaac03b80eb0182 0x190c46785db0b9e 0xec2148ac90bba 0xc00580bd0132) (w 0x91428f400d8002 0xf74199854b0cfa 0x103c06183d502da 0x175c33185dd119e)) (q (w 0x4629980e71592 0x254024809d0099 0x2d9c27b82010e2a 0x1f7c35c89570a5a) (w 0x1f6c299801115fa 0x4005803b001a 0x190c2ec86830132 0x39c05e8ac90bba))) (q (q (w 0xaac1c480030026 0x281436c400d8006 0x7a4100851d0362 0x2dc4063804f0ac6) (w 0x24e421e809f0012 0x18ac1e2806906ba 0x13bc1e580d5035a 0xaec01c898d1196)) (q (w 0x117c012803b056a 0x26400080030556 0x6b401e4009817a 0x3400483888023) (w 0x2b242ee88cf0c86 0xc00582ab017a 0x2d437a400981ce 0x184224801f0996)))))))) (q (q (q (q (q (w 0x26437180010852 0xaac1c483d5017a 0xac1c4400d8006 0x1bec37e8533001a) (w 0x2c15580090e02 0x23c3ba40098006 0x28403082210892 0x405e83d500b6)) (q (w 0x92c4e4400d8e4a 0x4456486c90bba 0x1c1c5b387750226 0x14cc0068777007e) (w 0x1ba43c1877d0efe 0x2c15580090132 0x25c0008003017a 0x2c62001c0030556))) (q (q (w 0x12ec0364009982a 0x6c2b4846d057e 0x2e0018001000a 0x26407782310915) (w 0x2f4000800915ea 0x222004c00b0f56 0x22540228001028a 0xea004c7a30012)) (q (w 0xe2400083f90196 0x18f2006c0bd017e 0x4604c8b19002e 0x1c1a004c00d0011) (w 0x3605e80230022 0x3421788ef000d 0x1df43bf800b0f06 0x411080a1017a)))) (q (q (q (w 0x1e00487770eda 0x197c20b850f0711 0x11b445b852106b6 0x24fc03988670772) (w 0x142b482bf02a2 0x138a002c0010006 0x119c57a8099003e 0x126408e80bd0006)) (q (w 0x1c3d187a10f5e 0x14031811c8013 0x1600380050012 0x2f43bf80010191) (w 0x2413a87828013 0x1df43ba876d0efe 0x1c0028777017a 0x1e1588002800b))) (q (q (w 0x160038097000a 0xc0008473025d 0x10441894009800a 0x4642cc83df07b6) (w 0x3b429987ff1862 0x1af42ff82470efe 0x1e0c5af82ef0d3a 0xfc3be86c90e0e)) (q (w 0x22542c387250ef2 0x2f401281fd0142 0x1400180010012 0x6a41f3811c8017) (w 0x1400180090002 0x182c0438a828003 0x1e843d580010d9a 0x2405e87a90f5e))))) (q (q (q (w 0x1ec3ba40098016 0x2f404c860b16fa 0x2c0048001000a 0xa000c007012e) (w 0xd04000c001057a 0x1600780008007 0x2003c33f0001 0x640004009802a)) (q (w 0x161c02587b28017 0x1e72006c0010522 0xaac041825100a6 0x19843dd800d0ee2) (w 0x1c001800b0002 0x2002c0050012 0x30ac3d940098162 0x1dc404185830002))) (q (w 0xc00080050012 0xbd000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h115 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574888 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4148,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,Z2112,Z3540⟩,⟨Z289,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3801⟩,⟨(R Z560 u79 79),Z1532,(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨(R u15 Z781 15),(R u98 Z1829 98),Z3016,Z4047⟩⟩,⟨⟨(R u1 Z99 1),(R u82 Z1103 82),(R u98 Z2158 98),Z3615⟩,⟨Z362,(R u92 Z1421 92),Z2339,Z3847⟩,⟨Z624,Z1620,(R u124 (R u115 Z2681 115) 124),(R Z3981 u87 87)⟩,⟨Z817,Z1905,(R (R Z3224 u125 125) u128 128),Z4069⟩⟩,⟨⟨Z146,Z1186,(R (R Z2219 u111 111) u123 123),Z3682⟩,⟨(R u65 Z437 65),(R u92 Z1441 92),Z2367,Z3895⟩,⟨Z663,(R u98 (R u65 Z1695 65) 98),(R (R Z2800 u117 117) u120 120),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1962 39),Z3341,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1254,Z2256,Z3756⟩,⟨Z512,Z1504,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z718,(R u39 Z1764 39),Z2948,(R Z4027 u87 87)⟩,⟨(R Z941 u51 51),Z2052,Z3467,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4161 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R u34 Z2119 34),Z3560⟩,⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1323 82),Z2320,Z3809⟩,⟨(R Z591 u28 28),Z1536,(R u98 (R u82 Z2586 82) 98),Z3945⟩,⟨(R u15 Z785 15),(R u98 Z1839 98),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4052⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1113 82),Z2170,Z3620⟩,⟨Z400,(R u92 Z1426 92),Z2344,Z3856⟩,⟨Z628,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3985⟩,⟨Z821,(R u34 Z1922 34),(R Z3228 u125 125),(R Z4074 u117 117)⟩⟩,⟨⟨Z172,Z1191,Z2223,Z3697⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),Z2371,Z3901⟩,⟨(R Z667 u79 79),(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),Z4012⟩,⟨(R u18 Z891 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3399,Z4098⟩⟩,⟨⟨(R u65 Z227 65),Z1268,(R u124 Z2261 124),Z3762⟩,⟨(R u15 Z519 15),Z1510,Z2474,Z3923⟩,⟨Z722,(R u115 Z1792 115),(R (R Z2961 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨(R Z964 u87 87),Z2064,Z3493,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1072 u87 87) u117 117),(R u34 Z2134 34),Z3591⟩,⟨(R u39 Z316 39),Z1341,(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z604,Z1541,(R u119 (R u115 Z2626 115) 119),Z3950⟩,⟨Z792,Z1852,(R u124 (R u92 Z3117 92) 124),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1121 82),(R u59 Z2184 59),Z3639⟩,⟨Z405,(R u124 (R u92 Z1430 92) 124),Z2357,Z3868⟩,⟨(R u15 Z633 15),Z1659,Z2753,Z3992⟩,⟨(R Z825 u79 79),(R u98 Z1938 98),Z3319,Z4081⟩⟩,⟨⟨Z185,Z1202,Z2236,Z3719⟩,⟨Z455,Z1478,Z2377,Z3905⟩,⟨Z679,(R u98 Z1735 98),(R u59 Z2914 59),(R Z4018 u87 87)⟩,⟨(R u82 Z909 82),(R u39 Z2016 39),Z3437,Z4115⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2267,Z3767⟩,⟨Z536,Z1519,(R (R Z2485 u111 111) u128 128),Z3927⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1802 34),Z2972,Z4037⟩,⟨(R u18 Z983 18),Z2091,Z3500,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1083 18),(R u98 Z2151 98),Z3602⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1362 u28 28) u31 31),Z2332,Z3830⟩,⟨(R u15 Z619 15),Z1547,(R u119 (R u115 Z2639 115) 119),(R Z3956 u117 117)⟩,⟨Z796,Z1877,(R (R Z3199 u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),Z2198,Z3651⟩,⟨(R u1 Z420 1),(R u92 Z1437 92),Z2362,Z3877⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),Z2761,Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3328,Z4085⟩⟩,⟨⟨(R u1 Z205 1),Z1235,(R u124 Z2252 124),Z3738⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),Z2381,(R Z3913 u117 117)⟩,⟨Z707,(R u98 Z1740 98),(R u59 Z2927 59),(R Z4023 u87 87)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2021 39),Z3462,(R Z4120 u120 120)⟩⟩,⟨⟨Z275,Z1288,Z2276,Z3793⟩,⟨Z548,Z1527,(R Z2512 u51 51),Z3933⟩,⟨Z777,(R u34 Z1813 34),(R u124 Z2995 124),Z4042⟩,⟨(R u82 Z1009 82),Z2102,Z3524,(R Z4144 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4152,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,Z2114,Z3542⟩,⟨Z300,(R u92 (R u82 Z1316 82) 92),(R (R Z2302 u47 47) u61 61),Z3803⟩,⟨Z565,Z1533,(R u34 (R u18 Z2561 18) 34),Z3942⟩,⟨(R u15 Z782 15),(R u98 Z1836 98),(R u63 (R u59 Z3030 59) 63),Z4049⟩⟩,⟨⟨(R u1 Z100 1),(R u82 Z1107 82),(R u98 Z2160 98),Z3617⟩,⟨Z377,(R u92 Z1423 92),Z2341,Z3849⟩,⟨Z625,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u124 (R u115 Z2682 115) 124),(R Z3982 u87 87)⟩,⟨Z818,(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),Z4070⟩⟩,⟨⟨Z158,Z1187,(R Z2220 u123 123),Z3684⟩,⟨(R u65 Z441 65),Z1447,Z2368,Z3896⟩,⟨Z664,(R u34 Z1714 34),(R (R Z2801 u117 117) u120 120),(R Z4009 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3351,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R u124 Z2257 124),Z3758⟩,⟨(R u15 Z513 15),Z1506,(R (R Z2459 u47 47) u64 64),Z3920⟩,⟨Z719,(R Z1770 u51 51),Z2958,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u115 Z952 115),Z2055,Z3488,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,(R u34 Z2125 34),Z3561⟩,⟨(R u39 Z310 39),(R u92 (R u82 Z1325 82) 92),(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨Z593,Z1538,(R u98 (R u82 Z2587 82) 98),Z3946⟩,⟨(R u15 Z786 15),(R u98 Z1840 98),(R u124 Z3111 124),Z4054⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1115 82),(R u59 Z2173 59),Z3632⟩,⟨Z401,(R u124 (R u92 Z1427 92) 124),Z2345,Z3857⟩,⟨(R u15 Z630 15),(R u92 Z1644 92),(R (R Z2722 u55 55) u61 61),Z3986⟩,⟨Z822,(R u98 Z1932 98),(R Z3229 u128 128),(R Z4075 u120 120)⟩⟩,⟨⟨Z174,Z1192,Z2224,Z3703⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),Z2374,Z3902⟩,⟨(R Z668 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3424,Z4101⟩⟩,⟨⟨(R u65 Z231 65),Z1273,Z2262,Z3763⟩,⟨(R u15 Z529 15),Z1513,Z2476,Z3924⟩,⟨Z723,Z1799,(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨Z970,Z2070,Z3495,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1076,(R u34 Z2135 34),Z3594⟩,⟨(R u15 Z317 15),(R u59 Z1356 59),(R (R Z2328 u111 111) u125 125),Z3826⟩,⟨(R u92 Z607 92),Z1542,(R u119 (R u115 Z2627 115) 119),Z3951⟩,⟨Z793,(R u39 Z1854 39),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z125 65),Z1132,(R u59 Z2186 59),Z3641⟩,⟨Z406,(R u92 Z1432 92),Z2358,Z3873⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1663 1) 34),Z2755,Z3995⟩,⟨(R Z826 u79 79),(R u98 Z1942 98),Z3323,Z4082⟩⟩,⟨⟨(R Z190 u66 66),Z1222,Z2241,Z3726⟩,⟨Z472,(R (R Z1495 u95 95) u125 125),Z2378,Z3907⟩,⟨Z690,(R u98 Z1736 98),(R u59 Z2916 59),(R Z4019 u87 87)⟩,⟨(R u82 Z910 82),(R u39 Z2017 39),Z3439,Z4116⟩⟩,⟨⟨(R u65 Z238 65),Z1282,(R u124 Z2268 124),Z3771⟩,⟨Z542,Z1520,(R (R Z2486 u111 111) u128 128),Z3929⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1803 34),(R Z2989 u60 60),Z4039⟩,⟨(R u92 (R u82 Z998 82) 92),Z2093,Z3505,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1087 18),(R u98 Z2152 98),Z3604⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u92 Z1370 92),Z2333,Z3831⟩,⟨(R u15 Z620 15),Z1548,(R (R u115 Z2644 115) u123 123),(R Z3957 u120 120)⟩,⟨Z797,Z1887,(R (R Z3200 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),Z2211,Z3663⟩,⟨(R u1 Z423 1),(R u124 (R u92 Z1438 92) 124),Z2363,Z3878⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),Z2778,Z3999⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),Z3335,Z4086⟩⟩,⟨⟨(R u1 Z206 1),Z1236,Z2253,Z3739⟩,⟨Z498,Z1500,Z2435,(R Z3914 u120 120)⟩,⟨Z713,(R u98 (R Z1745 u66 66) 98),(R u59 Z2928 59),(R Z4024 u87 87)⟩,⟨Z917,Z2027,Z3463,Z4121⟩⟩,⟨⟨Z277,(R u18 Z1293 18),Z2285,Z3794⟩,⟨Z554,Z1528,(R Z2539 u117 117),(R Z3935 u117 117)⟩,⟨(R u15 Z778 15),(R u98 Z1826 98),Z2997,Z4043⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2103,Z3525,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4158 u117 117) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1032,Z2115,Z3543⟩,⟨(R u39 Z307 39),(R u82 Z1319 82),Z2307,Z3806⟩,⟨(R Z588 u28 28),Z1534,(R u98 (R u82 Z2577 82) 98),(R Z3943 u87 87)⟩,⟨(R u15 Z783 15),(R u98 Z1837 98),(R u63 (R u59 Z3031 59) 63),Z4050⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1108 82),(R u98 Z2161 98),Z3618⟩,⟨Z378,(R u124 (R u92 Z1424 92) 124),Z2342,Z3852⟩,⟨Z626,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2706,Z3983⟩,⟨Z819,(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128),Z4071⟩⟩,⟨⟨Z159,Z1189,(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨(R u65 Z443 65),Z1453,Z2369,Z3899⟩,⟨(R Z665 u79 79),(R u34 Z1715 34),(R (R Z2802 u117 117) u120 120),(R Z4010 u120 120)⟩,⟨(R u18 Z887 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3392,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z1262,Z2258,Z3759⟩,⟨(R u15 Z517 15),Z1507,(R (R Z2460 u47 47) u64 64),Z3921⟩,⟨Z720,(R u115 Z1780 115),(R (R Z2959 u123 123) u125 125),(R (R Z4030 u87 87) u120 120)⟩,⟨(R u115 Z953 115),(R (R Z2058 u103 103) u120 120),Z3489,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u34 Z2128 34),Z3579⟩,⟨(R u15 Z314 15),(R u92 (R u82 Z1328 82) 92),(R Z2324 u111 111),Z3814⟩,⟨(R u92 Z597 92),Z1539,(R u119 (R u115 Z2621 115) 119),Z3947⟩,⟨(R u15 Z787 15),(R u98 Z1841 98),(R u124 (R u92 Z3112 92) 124),Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1119 82),(R u59 Z2178 59),Z3633⟩,⟨Z402,(R u92 Z1428 92),Z2351,Z3861⟩,⟨(R u15 Z631 15),(R u92 Z1649 92),(R (R Z2724 u55 55) u61 61),Z3987⟩,⟨Z823,(R u98 Z1936 98),Z3317,Z4076⟩⟩,⟨⟨Z176,Z1197,Z2228,Z3704⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),Z2375,Z3903⟩,⟨(R Z670 u79 79),(R u98 Z1731 98),(R (R Z2884 u55 55) u64 64),Z4016⟩,⟨(R u82 Z902 82),(R u39 Z2013 39),Z3427,Z4102⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R u124 Z2265 124),Z3764⟩,⟨(R u15 Z530 15),Z1515,(R (R Z2482 u111 111) u128 128),Z3925⟩,⟨(R u15 Z726 15),(R u34 Z1800 34),Z2965,Z4035⟩,⟨(R u18 Z971 18),Z2083,Z3496,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1077 18),(R u98 Z2145 98),Z3595⟩,⟨(R u39 (R u15 Z318 15) 39),(R u59 Z1357 59),Z2329,Z3827⟩,⟨Z613,Z1545,(R u119 (R u115 Z2632 115) 119),Z3952⟩,⟨Z794,(R u39 Z1866 39),Z3177,(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),(R u59 Z2190 59),Z3642⟩,⟨(R u1 Z411 1),(R u124 (R u92 Z1433 92) 124),Z2359,Z3874⟩,⟨Z643,(R u34 (R u1 Z1666 1) 34),Z2756,Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3325,Z4083⟩⟩,⟨⟨(R Z191 u66 66),Z1225,(R Z2247 u60 60),Z3733⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),Z2379,Z3908⟩,⟨Z700,(R u98 Z1737 98),Z2922,(R Z4020 u87 87)⟩,⟨(R u82 Z912 82),(R u39 Z2019 39),Z3447,Z4117⟩⟩,⟨⟨(R u65 Z239 65),Z1285,(R u124 Z2269 124),Z3773⟩,⟨Z546,Z1525,(R Z2487 u128 128),Z3930⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1811 34),(R u124 Z2992 124),Z4040⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2094,Z3506,Z4138⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1089 18),(R u98 Z2154 98),Z3613⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u92 Z1375 92),Z2336,Z3832⟩,⟨(R u15 Z621 15),Z1552,Z2647,Z3958⟩,⟨Z814,(R (R Z1899 u103 103) u117 117),(R (R Z3201 u61 61) u64 64),Z4066⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R (R Z2217 u111 111) u123 123),Z3665⟩,⟨(R u1 Z424 1),(R u124 (R u92 Z1439 92) 124),Z2364,Z3879⟩,⟨Z653,(R u98 (R u65 Z1692 65) 98),Z2779,Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z3337,Z4090⟩⟩,⟨⟨(R u1 Z207 1),Z1242,Z2254,Z3741⟩,⟨(R Z509 u66 66),Z1501,Z2446,Z3915⟩,⟨Z715,Z1746,(R Z2937 u61 61),(R Z4025 u87 87)⟩,⟨Z922,Z2028,Z3464,Z4123⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3799⟩,⟨Z558,Z1529,(R u34 (R u18 Z2551 18) 34),(R Z3936 u120 120)⟩,⟨(R u15 Z779 15),(R u98 Z1827 98),(R u124 Z3003 124),(R Z4045 u117 117)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2106,Z3536,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4159 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,Z2117,Z3553⟩,⟨(R u15 Z308 15),(R u82 Z1322 82),Z2309,Z3808⟩,⟨(R Z590 u28 28),Z1535,(R u98 (R u82 Z2583 82) 98),Z3944⟩,⟨(R u15 Z784 15),(R u98 Z1838 98),(R u63 (R u59 Z3037 59) 63),Z4051⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1109 82),Z2166,Z3619⟩,⟨Z392,(R u92 Z1425 92),Z2343,Z3854⟩,⟨Z627,(R (R Z1630 u31 31) u64 64),Z2710,Z3984⟩,⟨Z820,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),Z4072⟩⟩,⟨⟨(R Z164 u2 2),Z1190,(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨(R u65 Z446 65),Z1455,Z2370,(R Z3900 u87 87)⟩,⟨(R Z666 u79 79),(R u34 Z1716 34),(R (R Z2880 u55 55) u64 64),Z4011⟩,⟨(R u18 Z890 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3395,Z4097⟩⟩,⟨⟨(R u65 Z226 65),Z1267,(R u124 Z2259 124),Z3761⟩,⟨(R u15 Z518 15),Z1509,(R Z2461 u64 64),(R Z3922 u87 87)⟩,⟨Z721,Z1781,(R (R Z2960 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨(R u115 Z963 115),(R (R Z2060 u103 103) u120 120),Z3491,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u34 Z2131 34),Z3589⟩,⟨(R u39 (R u15 Z315 15) 39),(R u92 (R u82 Z1329 82) 92),(R (R Z2325 u111 111) u125 125),Z3816⟩,⟨(R u92 Z599 92),Z1540,(R u115 Z2623 115),Z3948⟩,⟨Z790,Z1850,(R u124 (R u92 Z3113 92) 124),Z4056⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1120 82),(R u59 Z2180 59),Z3635⟩,⟨Z403,(R u124 (R u92 Z1429 92) 124),Z2356,Z3866⟩,⟨(R u15 Z632 15),(R (R Z1656 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3988⟩,⟨(R Z824 u79 79),(R u98 Z1937 98),Z3318,Z4078⟩⟩,⟨⟨Z184,Z1200,Z2230,Z3706⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),Z2376,Z3904⟩,⟨Z671,(R u98 Z1732 98),Z2912,(R Z4017 u87 87)⟩,⟨(R u82 Z906 82),(R u39 Z2014 39),Z3434,Z4114⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R u124 Z2266 124),Z3765⟩,⟨(R u15 Z531 15),Z1516,(R (R Z2484 u111 111) u128 128),Z3926⟩,⟨(R u15 Z735 15),(R u34 Z1801 34),Z2971,Z4036⟩,⟨(R u18 Z974 18),Z2088,Z3498,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1081 18),(R u98 Z2148 98),Z3596⟩,⟨(R u39 Z319 39),(R u59 Z1361 59),Z2331,Z3829⟩,⟨Z618,Z1546,(R u119 (R u115 Z2633 115) 119),Z3954⟩,⟨Z795,(R u39 Z1868 39),(R (R Z3198 u61 61) u64 64),(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),(R Z2192 u47 47),Z3644⟩,⟨(R u1 Z417 1),(R u124 (R u92 Z1436 92) 124),Z2361,Z3875⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),Z2757,Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z3327,Z4084⟩⟩,⟨⟨Z194,(R (R Z1230 u87 87) u120 120),Z2250,Z3735⟩,⟨Z489,(R (R Z1497 u95 95) u125 125),Z2380,Z3909⟩,⟨Z701,(R u98 Z1739 98),(R u59 Z2926 59),(R Z4021 u87 87)⟩,⟨(R u82 Z914 82),(R u39 Z2020 39),Z3460,(R Z4119 u117 117)⟩⟩,⟨⟨Z244,Z1286,Z2271,Z3774⟩,⟨Z547,Z1526,Z2488,Z3931⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1812 34),(R u124 Z2994 124),Z4041⟩,⟨(R u82 Z1008 82),Z2096,Z3521,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1094 18),(R u98 Z2157 98),Z3614⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z1393 u95 95) u123 123),Z2338,Z3841⟩,⟨(R u15 Z622 15),Z1606,(R (R Z2671 u51 51) u60 60),Z3960⟩,⟨Z816,(R (R Z1901 u103 103) u117 117),Z3221,Z4068⟩⟩,⟨⟨Z141,Z1184,(R Z2218 u111 111),Z3680⟩,⟨(R u1 Z426 1),(R u124 (R u92 Z1440 92) 124),Z2365,Z3881⟩,⟨Z654,(R u98 (R u65 Z1694 65) 98),Z2799,(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,Z3339,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R u124 Z2255 124),Z3745⟩,⟨(R Z510 u66 66),Z1503,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z717,(R u39 Z1751 39),Z2946,(R Z4026 u87 87)⟩,⟨Z934,Z2030,Z3465,Z4124⟩⟩,⟨⟨Z288,(R u18 Z1305 18),(R (R Z2299 u47 47) u61 61),Z3800⟩,⟨(R Z559 u79 79),Z1530,(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨(R u15 Z780 15),(R u98 Z1828 98),(R u124 Z3004 124),(R Z4046 u120 120)⟩,⟨(R u82 Z1012 82),Z2109,Z3538,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
