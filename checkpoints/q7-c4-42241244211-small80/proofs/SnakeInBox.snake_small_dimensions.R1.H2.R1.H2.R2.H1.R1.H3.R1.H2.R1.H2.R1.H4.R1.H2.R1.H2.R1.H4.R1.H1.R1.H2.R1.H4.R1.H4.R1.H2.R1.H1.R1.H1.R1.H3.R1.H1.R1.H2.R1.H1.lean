import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2088304 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 10201096216) (lf 548875) (lf 548875)) (lf 98967590600866) (lf 8486466157489704943750) (lf 15839543466)) (node (node (lf 2080514055) (lf 15033720928) (lf 2080514055) (lf 2080514055)) (lf 1062946280693907596) (lf 132505178595533) (lf 1135043461982617780)) (node (node (lf 47830836371463) (lf 13826023502) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 972895731106496662) (lf 3195173)) (node (lf 88521223397525) (lf 4094124059) (lf 15034138830) (lf 3260771))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 127005338427527) (lf 14564270217) (lf 139104396091565)) (node (node (lf 97317584773257) (lf 11677679662) (lf 97317584773257) (lf 97317584773257)) (lf 35737416605713) (lf 8265082710607389065360) (lf 1024091)) (node (node (lf 48930482233367) (lf 16913031292) (lf 48930482233367) (lf 48930482233367)) (lf 1396146674501828630) (lf 119311441764505) (lf 3277107)) (node (lf 18144022470673) (lf 68723839311917) (lf 1859683) (lf 3441009))) (node (node (node (lf 110511187370119) (lf 12214255646) (lf 110511187370119) (lf 110511187370119)) (lf 15637749927) (lf 14027432139) (lf 132506990739632)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 963886882651390098) (lf 16980541660)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 51133398278171) (lf 3522881)) (node (lf 53330676293657) (lf 614467) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 12550791339) (lf 13893198023) (lf 68727597867123)) (node (node (lf 99516339626131) (lf 133053390143546) (lf 99516339626131) (lf 99516339626131)) (lf 102816619602099) (lf 16443416725) (lf 3244303)) (node (node (lf 50029859659787) (lf 16643981413) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297241) (lf 68725987057693) (lf 3359063)) (node (lf 319523) (lf 1630279) (lf 136904835915977) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 10201284632) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 4899528713) (lf 1941613)) (node (node (lf 3154370571) (lf 16241680498) (lf 3154370571) (lf 3154370571)) (lf 97318524510375) (lf 114912858284177) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 1597530) (lf 118207768879251) (lf 118207768879251)) (lf 7852171285) (lf 53332287348809) (lf 3326245)) (node (lf 121506572230797) (lf 12550815898) (lf 53332287299617) (lf 3424615))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 50033081278475) (lf 1974385)) (node (node (lf 936836693155217544) (lf 131953073193006) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446929) (lf 8855446076609772716176) (lf 745531)) (node (node (lf 119307280507029) (lf 13825253454) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957911) (lf 136903762043033) (lf 3424567)) (node (lf 35736342749209) (lf 35738222010417) (lf 827491) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 1597470) (lf 110512261177481) (lf 110512261177481)) (lf 12416524425) (lf 14832771277) (lf 7852679219)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 6241820755) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 15435874394) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 6107586587) (lf 3293509)) (node (lf 123705863938201) (lf 1663171) (lf 127558852591782) (lf 83572547584016))) (node (node (node (lf 909820593553113227) (lf 12483584058) (lf 909820593553113227) (lf 909820593553113227)) (lf 1417261) (lf 62127843434573) (lf 136905641320661)) (node (node (lf 954862087250813074) (lf 13087801408) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 1540279456911474710) (lf 3522841)) (node (node (lf 102814874558603) (lf 138553901154406) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 139103322218701) (lf 3539287)) (node (lf 1368227) (lf 56630687883271) (lf 136905372803241) (lf 126453501706256)))) (node (node (node (node (lf 1597579) (lf 131951596797976) (lf 1597579) (lf 1597579)) (lf 100617059377319) (lf 14027399367) (lf 13429788191944442740780)) (node (node (lf 5301985311) (lf 16912769148) (lf 5301985311) (lf 5301985311)) (lf 11812593830) (lf 132506252353741) (lf 136905641107641)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 66526426882073) (lf 3244331)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 1585320401054597152) (lf 3211625))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 13893197963) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 47834460741651) (lf 8389500989)) (node (node (lf 101715094462601) (lf 136353267253326) (lf 101715094462601) (lf 101715094462601)) (lf 101167352135830) (lf 136904298930377) (lf 3277117)) (node (lf 53330676293663) (lf 1441187618644951072) (lf 1892455) (lf 3252619))) (node (node (node (lf 900812294652559497) (lf 15033171998) (lf 900812294652559497) (lf 900812294652559497)) (lf 1400875) (lf 14832738445) (lf 134706483716275)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 14832804051) (lf 3293443)) (node (node (lf 17044376608787) (lf 16912449626) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719541) (lf 53332555817037) (lf 3342667)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 66527500755017) (lf 10939924496))) (node (node (node (lf 95118293049483) (lf 1597603) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 62127843434513) (lf 134706483601589)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 133602945163411) (lf 119311441748167) (lf 3522845)) (node (node (lf 102264984453258) (lf 136355683172466) (lf 102264984453258) (lf 102264984453258)) (lf 7084382990303170461848) (lf 139103053652125) (lf 3318163)) (node (lf 368681) (lf 127008023060679) (lf 1080992019110232232) (lf 138548129792016)))) (node (node (node (node (lf 1105927) (lf 10469228572) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 14564335817) (lf 16980484301)) (node (node (lf 5436088337) (lf 11677491246) (lf 5436088337) (lf 5436088337)) (lf 35737416622121) (lf 123709085524113) (lf 136905573990584)) (node (node (lf 963870386017198226) (lf 16241942642) (lf 963870386017198226) (lf 963870386017198226)) (lf 1499191) (lf 53332287234073) (lf 3440943)) (node (lf 990879889489035404) (lf 68723570860061) (lf 15101272273) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 6241787981) (lf 132507057856689)) (node (node (lf 3422724115) (lf 113261912113206) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 14020088509751603462204)) (node (node (lf 101715094446217) (lf 14362124374) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558581) (lf 9150593986187843240136) (lf 3408193)) (node (lf 53328528777233) (lf 12953452704) (lf 1612345848116068390) (lf 3473785))) (node (node (node (lf 352267) (lf 16241279006) (lf 352267) (lf 352267)) (lf 102815948431499) (lf 5302214727) (lf 134156727894194)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 30240126951443) (lf 16443449557) (lf 3482023)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 68725987057749) (lf 3490127)) (node (lf 1008894837687255184) (lf 1679561) (lf 108807751488355205353373736) (lf 105562780467216))) (node (node (node (lf 112711552966797) (lf 14362632278) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 53331750363153) (lf 139104664330421)) (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 8929061900174174208146) (lf 14430134471) (lf 3473695)) (node (lf 51131384569883) (lf 9150449853405433495704) (lf 1135030266232406172) (lf 3490145)) (node (lf 1482915) (lf 127008023044231) (lf 15906660523) (lf 95667712540696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087473688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 1646665) (lf 15839346858)) (node (node (lf 3154370577) (lf 15435874339) (lf 3154370577) (lf 3154370577)) (lf 1433647) (lf 114912858316945) (lf 2039929)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 1777753) (lf 3227941)) (node (lf 121506840682651) (lf 3959840795) (lf 1843297) (lf 3309923))) (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 15638012041) (lf 132507057627309)) (node (node (lf 114910844559497) (lf 123156980039726) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446957) (lf 8855378520966094717072) (lf 1024059)) (node (node (lf 84628054252200188107210772) (lf 117661569302606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501730326) (lf 123709622509769) (lf 3309875)) (node (lf 35736342749213) (lf 68723839311901) (lf 13060808269526108487714) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 12482723870) (lf 110512261111943) (lf 110512261111943)) (lf 12416589993) (lf 14832738507) (lf 132506990543024)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 1089988771729391762) (lf 16980476124)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 6241869899) (lf 3547567)) (node (lf 53330676293649) (lf 680003) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 11476885643) (lf 12214255651) (lf 11476885643) (lf 11476885643)) (lf 11745452171) (lf 114363102478534) (lf 112434528969722038816768052)) (node (node (lf 99516339658901) (lf 136351925076026) (lf 99516339658901) (lf 99516339658901)) (lf 100617462112403) (lf 9003002018649834406036) (lf 3211543)) (node (node (lf 50031738740763) (lf 16912449637) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 352291) (lf 47834058006599) (lf 136904835915945) (lf 9664413712)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 5973352521) (lf 68727060930637)) (node (node (lf 5301854219) (lf 16643981347) (lf 5301854219) (lf 5301854219)) (lf 96768768688294) (lf 132506252353743) (lf 1693419987324829752)) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (lf 12416622771) (lf 66526963769431) (lf 3309863)) (node (lf 121506840682645) (lf 12550750362) (lf 1585320401323098192) (lf 3457383))) (node (node (node (lf 13355786375) (lf 113260167282716) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 12175256454401242972170) (lf 62129722499121)) (node (node (lf 936845489248239752) (lf 133052584837166) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783085) (lf 1728595) (lf 2072701)) (node (node (lf 88520954929289) (lf 126457662455886) (lf 88520954929289) (lf 88520954929289)) (lf 101717107859607) (lf 136904298930389) (lf 3473719)) (node (lf 53328528793625) (lf 1441187618913452080) (lf 860261) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 13825064990) (lf 110512261243017) (lf 110512261243017)) (lf 15637881001) (lf 15906513101) (lf 64329148424243)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 7852499029) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 16107044954) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 12765561280206010400794) (lf 3342661)) (node (lf 106113677893777) (lf 1728707) (lf 127008761233574) (lf 85771570872336))) (node (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 62127843434569) (lf 136905641320629)) (node (node (lf 954862087519248530) (lf 113262583201856) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602810945683) (lf 1540279456911376406) (lf 3244315)) (node (node (lf 85772310036618) (lf 133057014022256) (lf 85772310036618) (lf 85772310036618)) (lf 136902151184553) (lf 123709890863261) (lf 3277145)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 132506789159081) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 14564270279) (lf 16980517101)) (node (node (lf 9961593105863934033926) (lf 100067235512366) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 11745444006) (lf 123709085556881) (lf 136904835801273)) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (lf 16443187381) (lf 66526963769429) (lf 3309867)) (node (lf 990879889489084564) (lf 35738222026797) (lf 15101305049) (lf 3309929))) (node (node (node (lf 891803995751907463) (lf 126454307012636) (lf 891803995751907463) (lf 891803995751907463)) (lf 3825606697) (lf 927853687049044106) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 63228026216531) (lf 8389369917)) (node (node (lf 119307280507017) (lf 138552290541646) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 123709622395033) (lf 3309885)) (node (lf 35736342732825) (lf 106115288670369) (lf 57731273252903) (lf 3375481))) (node (node (node (lf 1138699) (lf 827422) (lf 1138699) (lf 1138699)) (lf 10994520700901422022666) (lf 15906480269) (lf 134706483585203)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497287824) (lf 16443416787) (lf 3326211)) (node (node (lf 17044376608779) (lf 15033213024) (lf 17044376608779) (lf 17044376608779)) (lf 101717107974297) (lf 68725987057755) (lf 3359055)) (node (lf 123705863905425) (lf 1646787) (lf 66528037642313) (lf 95667175669776))) (node (node (node (lf 112710479093899) (lf 13825064995) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 62128917192781) (lf 139104933028053)) (node (node (lf 30238650343447) (lf 12885729344) (lf 30238650343447) (lf 30238650343447)) (lf 133603213598867) (lf 119311441748119) (lf 3359007)) (node (node (lf 1286173) (lf 138554706460786) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 1135030266232471756) (lf 3375457)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 1117020816129196200) (lf 85772107743256)))) (node (node (node (node (lf 73735) (lf 10469269532) (lf 73735) (lf 73735)) (lf 127004935774343) (lf 15638077641) (lf 16980484269)) (node (node (lf 97316510998665) (lf 13087653934) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622097) (lf 132505178546321) (lf 136904768684216)) (node (node (lf 963870386017198214) (lf 16643981379) (lf 963870386017198214) (lf 963870386017198214)) (lf 31339772698647) (lf 66526963769369) (lf 3457327)) (node (lf 1288047087694594070) (lf 35738221977629) (lf 15101272225) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 11879653543) (lf 7315529805) (lf 132507057660081)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558569) (lf 8265118743802991411352) (lf 3440961)) (node (lf 53330676293661) (lf 106115221553312) (lf 1612345298024710182) (lf 3506553))) (node (node (node (lf 614411) (lf 16643981342) (lf 614411) (lf 614411)) (lf 12550774955) (lf 1504246261309063238) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 12483076154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610018867) (lf 14564368533) (lf 3514795)) (node (node (lf 32437673615379) (lf 136354475212896) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184567) (lf 53332555767837) (lf 3244369)) (node (lf 1008911880453062808) (lf 1745097) (lf 136905372803303) (lf 9664225296))) (node (node (node (lf 918828891648401546) (lf 737315) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 62128917192721) (lf 1135043461982863540)) (node (node (lf 30238650327059) (lf 136352327729216) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 14430134423) (lf 3490079)) (node (lf 85835946946058649289785356) (lf 9150449853405299277976) (lf 1843415) (lf 3514795)) (node (lf 1417385) (lf 7896134315035445444742) (lf 15906463915) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 5436416071) (lf 129757540335786)) (node (node (lf 5301854225) (lf 16107462768) (lf 5301854225) (lf 5301854225)) (lf 3288719399) (lf 123709085573321) (lf 1693419988130267224)) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7852204085) (lf 53332287348821) (lf 3260709)) (node (lf 86322065875085) (lf 102816351084699) (lf 53332555800657) (lf 3342691))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 114910844690577) (lf 11677769774) (lf 114910844690577) (lf 114910844690577)) (lf 35737416572945) (lf 8855446076609906966672) (lf 942171)) (node (node (lf 84628054252200188107210760) (lf 13825163342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146124410372118) (lf 136904298930391) (lf 3326259)) (node (lf 53328528793629) (lf 95509714816837451367415836) (lf 16309346531) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 12885426206) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 15906480331) (lf 132506722107568)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (lf 132504104607913) (lf 1744981) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 15033172058) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 6241869851) (lf 3178821)) (node (lf 88521223381137) (lf 811075) (lf 127558852821190) (lf 3416479))) (node (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (lf 12550758539) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 133602945179827) (lf 1761367) (lf 3424537)) (node (node (lf 85232590957988797898440714) (lf 133056342933606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136902151184565) (lf 139103322218709) (lf 3473751)) (node (lf 417827) (lf 56630687899719) (lf 128108608430249) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 88858040197222780681601030) (lf 7047094345) (lf 68727060930605)) (node (node (lf 3154370567) (lf 16644333688) (lf 3154370567) (lf 3154370567)) (lf 96768768688294) (lf 123709085573265) (lf 136905641238745)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 53332287348761) (lf 3326247)) (node (lf 121506572181645) (lf 102816283967642) (lf 1585320401323098144) (lf 3506535))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 13893214411) (lf 62129454063665)) (node (node (lf 936845490254913676) (lf 136351119769646) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524526737) (lf 50033618231379) (lf 8389566557)) (node (node (lf 101715631349911) (lf 131955220676686) (lf 101715631349911) (lf 101715631349911)) (lf 100617327796375) (lf 123709622493337) (lf 3506487)) (node (lf 35736342749201) (lf 1441187618913452064) (lf 893029) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 14362001438) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 14027432077) (lf 7718199347)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 7852433429) (lf 3260675)) (node (node (lf 7969822190145161560200) (lf 16241279066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 1810525) (lf 3342663)) (node (lf 123705863938193) (lf 1859779) (lf 1908841) (lf 9663922192))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 62128917192783) (lf 139104664576213)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 1540278906820018198) (lf 3326235)) (node (node (lf 102265051635858) (lf 136355548954736) (lf 102265051635858) (lf 102265051635858)) (lf 136902151184537) (lf 139103322218653) (lf 3359067)) (node (lf 1466531) (lf 127007486189767) (lf 136904835670185) (lf 133050571571216)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 15638012103) (lf 16175177933)) (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 132505178579089) (lf 136905574121688)) (node (node (lf 819738705199775878) (lf 16107724912) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443154581) (lf 53332287332377) (lf 3326251)) (node (lf 990879889489084556) (lf 35738222026781) (lf 15101305041) (lf 3342697))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 3288670217) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 50033618214931) (lf 68727329366077)) (node (node (lf 119309428007063) (lf 14362034262) (lf 119309428007063) (lf 119309428007063)) (lf 100617260679318) (lf 136904298930329) (lf 3350935)) (node (lf 53328528777241) (lf 12953518256) (lf 1612345848116297798) (lf 3424633))) (node (node (node (lf 106507) (lf 15435874334) (lf 106507) (lf 106507)) (lf 102816082665643) (lf 8707854109071898132620) (lf 133605898215603)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 8855301943827363070096) (lf 14295916693) (lf 3350935)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 53332555816989) (lf 3440975)) (node (lf 123708011454617) (lf 1679555) (lf 108807456308923179341512744) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 53331750395921) (lf 139104933028021)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 14564384967) (lf 3408159)) (node (node (lf 33537051025429) (lf 138555109113976) (lf 33537051025429) (lf 33537051025429)) (lf 9150449853405433594008) (lf 1008927826794610844) (lf 3440993)) (node (lf 1384611) (lf 127007083520135) (lf 1117024664621220008) (lf 10200793112)))) (node (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 14027399305) (lf 15906480301)) (node (node (lf 114908697043081) (lf 113261375242286) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446959) (lf 132506252353681) (lf 1121530463204868280)) (node (node (lf 963870385950048390) (lf 16644595832) (lf 963870385950048390) (lf 963870385950048390)) (lf 30239992635415) (lf 103972048137830297449857048) (lf 3522863)) (node (lf 1318945) (lf 68723839311925) (lf 15101206689) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 1335326) (lf 110510650499207) (lf 110510650499207)) (lf 12416524455) (lf 5436448781) (lf 132506789224625)) (node (node (lf 3422740499) (lf 12214550582) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 133604958691475) (lf 139104597410012)) (node (node (lf 101715631349897) (lf 131955757547606) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558553) (lf 9150593986187708924056) (lf 3473729)) (node (lf 35736342700049) (lf 1597507) (lf 128108608643271) (lf 3539321))) (node (node (node (lf 10403029131) (lf 16912449566) (lf 10403029131) (lf 10403029131)) (lf 11611234443) (lf 14027448523) (lf 133605831098546)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 63225878470707) (lf 16443482325) (lf 3547567)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 101717107875993) (lf 68725987057741) (lf 3162451)) (node (lf 1008911880453062800) (lf 1745101) (lf 132506789404873) (lf 13087408144))) (node (node (node (lf 918828892453707914) (lf 1335386) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 101553310987325458780586000) (lf 1117027414004367540)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 3825639475) (lf 118211661586583) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 1843407) (lf 3539297)) (node (lf 1482921) (lf 8486430125394151096454) (lf 15235375275) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 5973286983) (lf 15168258218)) (node (node (lf 5301985297) (lf 16241279011) (lf 5301985297) (lf 5301985297)) (lf 1360113478899417126) (lf 132505178595529) (lf 1693419988130267192)) (node (node (lf 100615582834835) (lf 737347) (lf 100615582834835) (lf 100615582834835)) (lf 7852236853) (lf 66526426882133) (lf 3309861)) (node (lf 121506572230805) (lf 12550815914) (lf 53332555800609) (lf 3359079))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 8486322024707362447522) (lf 50033081294923) (lf 1135039063399170220)) (node (node (lf 792721505079361672) (lf 126455514972206) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446953) (lf 8855446076609906933904) (lf 942139)) (node (node (lf 88520954929301) (lf 123159127523406) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957927) (lf 136903762043081) (lf 3359031)) (node (lf 18144022437905) (lf 1581121) (lf 1089997568896155810) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 548894) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 13758980237) (lf 1990771)) (node (node (lf 10134659219) (lf 133053121708086) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 5973385299) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 827482) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 6107586635) (lf 3227973)) (node (lf 106113677893785) (lf 1630403) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 13624500363) (lf 12482723875) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 53331750412365) (lf 139104933028083)) (node (node (lf 117110136316053) (lf 12885450816) (lf 117110136316053) (lf 117110136316053)) (lf 102816485367955) (lf 1540279456911474758) (lf 3490073)) (node (node (lf 102814874558611) (lf 136354877866086) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 123709890928797) (lf 3490135)) (node (lf 811043) (lf 56630687948871) (lf 136905372803273) (lf 9664503824)))) (node (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 7047159881) (lf 13429734148748914294828)) (node (node (lf 5301854215) (lf 16912449571) (lf 5301854215) (lf 5301854215)) (lf 11812593834) (lf 132505178595473) (lf 136905641238713)) (node (node (lf 118209782161559) (lf 827459) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 66526426882121) (lf 3162411)) (node (lf 720662262378037388) (lf 102816283967642) (lf 1585320401323032608) (lf 3539303))) (node (node (node (lf 13355901063) (lf 10469720092) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 13758980235) (lf 1657386792527921232)) (node (node (lf 936845490254913672) (lf 138550143057966) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030849709) (lf 63227757764691) (lf 8389566525)) (node (node (lf 119307817394327) (lf 133054732320846) (lf 119307817394327) (lf 119307817394327)) (lf 101167352135846) (lf 136903762026649) (lf 3522871)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 958565) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 737310) (lf 900812294652502150) (lf 900812294652502150)) (lf 8560118009301034123400) (lf 15906611405) (lf 134706483716307)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 14564368595) (lf 3285391)) (node (node (lf 1269787) (lf 16643981402) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 53332555817045) (lf 3162443)) (node (lf 123708011454621) (lf 696397) (lf 66528037642343) (lf 9663963152))) (node (node (node (lf 95117487743115) (lf 548899) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 53331750412305) (lf 139104664576181)) (node (node (lf 17044108140563) (lf 12885639232) (lf 17044108140563) (lf 17044108140563)) (lf 133603213631667) (lf 14564384979) (lf 3391773)) (node (node (lf 102265051635850) (lf 138554572243056) (lf 102265051635850) (lf 102265051635850)) (lf 136901614182553) (lf 139103053717661) (lf 3244381)) (node (lf 1859747) (lf 113812943986823) (lf 1117024664621465768) (lf 136349106503696)))) (node (node (node (node (lf 873787397950750854) (lf 138548666662936) (lf 873787397950750854) (lf 873787397950750854)) (lf 100616656707719) (lf 13490512009) (lf 16175177901)) (node (node (lf 5435957257) (lf 105564793733166) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 132506252353737) (lf 136905574121656)) (node (node (lf 963853893275631750) (lf 16241279043) (lf 963853893275631750) (lf 963853893275631750)) (lf 1098979476296319124) (lf 66526963769417) (lf 3359023)) (node (lf 990878240020267148) (lf 68723839311931) (lf 15101304993) (lf 3244397))) (node (node (node (lf 9740205152083120300038) (lf 133051376877596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046832169) (lf 7315497035) (lf 132507057856721)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 106114751783057) (lf 63227757748243) (lf 68727329235005)) (node (node (lf 119307817394325) (lf 123159664394326) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 136903761928345) (lf 3375425)) (node (lf 35736342732817) (lf 12953518240) (lf 1612345848116297766) (lf 3449251))) (node (node (node (lf 221195) (lf 16107044894) (lf 221195) (lf 221195)) (lf 11745468587) (lf 1695823) (lf 134156727894226)) (node (node (lf 14161240211) (lf 12482986042) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 14832836821) (lf 3449251)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719529) (lf 68725718605853) (lf 3457359)) (node (lf 123708011454609) (lf 1745091) (lf 108807751456828358694338600) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 62128917192777) (lf 136905641074869)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 8929043885775664726162) (lf 14564384919) (lf 3440927)) (node (lf 51129237069845) (lf 9150418326558640242840) (lf 1135030266232471708) (lf 3473761)) (node (lf 1417379) (lf 127007486173319) (lf 15906660555) (lf 10939990040)))) (node (node (node (node (lf 188423) (lf 95667980976156) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 15638143177) (lf 139104396091597)) (node (node (lf 114910844559501) (lf 117659421818926) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 8855446076609906966728) (lf 1024115)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 1396146674501828646) (lf 136903762043093) (lf 3195187)) (node (lf 18144022470681) (lf 35738221912093) (lf 1013430876934635680) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 11677319198) (lf 92919001325703) (lf 92919001325703)) (lf 11342766217) (lf 7315628109) (lf 132506990739664)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 133605092909203) (lf 16980541676)) (node (node (lf 119307817394313) (lf 133055269191766) (lf 119307817394313) (lf 119307817394313)) (lf 66524816023607) (lf 6241869907) (lf 3506497)) (node (lf 53328528744465) (lf 581699) (lf 128108608643239) (lf 3187075))) (node (node (node (lf 11476770955) (lf 11677319203) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 14027448519) (lf 2007157)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3211529)) (node (node (lf 32437673615371) (lf 16241279077) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297257) (lf 53332555702301) (lf 3342675)) (node (lf 1008911880453030032) (lf 116561924391106) (lf 132506789404841) (lf 113259361976336))) (node (node (node (lf 2080514059) (lf 15033172003) (lf 2080514059) (lf 2080514059)) (lf 15906218125) (lf 123709085573325) (lf 1135041812513849524)) (node (node (lf 30238650327047) (lf 13825065027) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 14430036119) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 4094124083) (lf 1761487) (lf 3162467)) (node (lf 1482925) (lf 8486466154191170060422) (lf 15839543498) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225a4bbc5ad0c21 0x1f624bcc29f0552 0x25e64bc87d3053a 0xf7a4bdc46d08b5) (w 0x25e431a497d8832 0x260604187e892ff 0x1bca4c1c7c70f0d 0x261e39b89858f8e)) (q (w 0x173c4ad49898336 0x1f1c39b498b92aa 0x255c28d8810931b 0x58c0cd498f92da) (w 0x216c47181b11323 0x1b743a04993929e 0x1bda4cac3b10e83 0x1cfa4cbc7890f6e))) (q (q (w 0x266637d83b10db6 0x1ed24cdc14f0711 0x267e39d899d8f6e 0x1e824d0c3b10d0e) (w 0x14f24d1c7b50f6e 0x16942e249a58832 0x26a63e38716934f 0x1ed44d5c7b70ee9)) (q (w 0x1a244d7c591135b 0x26ce0d885909363 0x1dca4dac5cf0d09 0x1f1c3d949b7930a) (w 0x26ee3e387729373 0x1c1a4dec9830f65 0xf440f987490ee2 0x270636c878a937f)))) (q (q (q (w 0xcd44e1c23d0661 0x26064c08854938b 0x1c9a38bc98d0e2d 0xf342ff498d9372) (w 0x9042fa49b98792 0x27263e3879e938f 0x272e241848907bd 0x1bf24e6c41d0065)) (q (w 0x1ec43cb49cf8dba 0x7cc30887030f2f 0x18443cb874693a3 0x984149461187a2) (w 0x274e10482868f2f 0xcca4eac2ef0661 0xec24ebc10b043a 0x155441a49d9853a))) (q (q (w 0x1e9437c49db9296 0xe5441749dd8e36 0x41c19849df875a 0x25fe2e7897e93c3) (w 0x278e0d881ad0fc9 0x27960f682f3002d 0x1a024f3c33f063d 0x27243c349e98626)) (q (w 0x18c24f6c62f13d7 0xf7a4f7c68b1346 0x27c620883fd0902 0x95c4f9c2af051d) (w 0x27de18582f493eb 0x18fa4fcc2790d7d 0x1ec43a349fb8c26 0x27fe10f85c693fb))))) (q (q (q (q (w 0x196a500c5290d35 0xd8c1004a038cce 0x241443c8016940b 0x28261ae8142940f) (w 0x1cfc505c77b0ef1 0x1d5a507c58f141b 0xb141dd47578f4a 0x28463bd87588f4b)) (q (w 0x163a36bc6d70e51 0x1f1c3b64a13936e 0x285635088e48edb 0x1a844844a1791ae) (w 0x21f400b4a199242 0x59c0b4887d9212 0x283c1d74a1b91ae 0x22444908016943b))) (q (q (w 0x23a44368016943f 0x2204486801690db 0x234443480169103 0x15a42b283de90d3) (w 0x288e13e83b89443 0xda45024a258d86 0x289e2be8924940b 0x5b238dc6d90e35)) (q (w 0xf7a0b6c16f001a 0x1f1c393416f88fe 0x28a64cf868888ff 0xc8c515c47f0e6d) (w 0x28be36d872c945b 0x1d8a518c6fb0646 0x28d637b8a338f6e 0x1f1c3b04a3789d6)))) (q (q (q (w 0x1bda51dc7b31473 0x28bc1924a3d8dae 0x33c08e4a3f8df6 0x22dc43280169483) (w 0x1b7636e871c90cb 0x250238ec2ab0771 0x290e47688bb067e 0x2322522c21f0669)) (q (w 0x291e45f88bb0a16 0x1f0a524ca390ee5 0x1b6c37d47c38f8a 0x293629486989497) (w 0x256a527c2410401 0x294645f88f1067e 0x1b6e36d87790b1d 0x1c1416f86cf0e41))) (q (q (w 0x1c8643c82008d9f 0xe1a43cc74507a1 0x294e50281eb03da 0x1c22448c8910401) (w 0xa4a36ac1f30daa 0xc9c149470984be 0x1a6252ac255070e 0x9d41c34a578cce)) (q (w 0x19ac5274a59876a 0x293e0f486990d36 0x296e1c48063070d 0xa2a52eca0d075d) (w 0x9843014a5f84c2 0x298e15c83b494c3 0x1802532c6670cb1 0x87c1484a678b4a)))))) (q (q (q (q (q (w 0x29ae3e3875294d3 0x29b64b485db12dd 0x24ea537c6670d29 0xee2538c93d0bb6) (w 0x7541db4a73857e 0x29de1e383fe94eb 0x210a53cc21f0525 0x1a7c351885905de)) (q (w 0xe5441d4a7b90ba 0xe544704a7d872e 0xf342e54a7f906e 0x226c00b4a81878e) (w 0x61c0754a8390c2 0x5a542c0c909be 0x3aa43ac90110ea 0x55c4a24a87861a))) (q (q (w 0x97c1474a899062 0x27c64f886449517 0x1912114c1e90451 0x106c2f94a8d8482) (w 0xa42547c6430c82 0xe1a548c2110562 0xbb41984a9385c2 0x107c3224a95820e)) (q (w 0x1b643d14a978832 0x2a6e03286029533 0x2a7644f850b1159 0x20c44ae85571289) (w 0x2a7e22586268aaf 0x2a861ed83dd0951 0xdd2551c2430771 0xdda1bac37903fa)))) (q (q (q (w 0xec21bcc1fb03fe 0x17c0534aa58536 0x7ec0ff8372954f 0x2aae12182ca9553) (w 0x2ab645e82091291 0x944557c2d7070d 0x2ace18583889563 0x1b1255ac255051d)) (q (w 0xc37f8ab78f7e 0x17343434ab983e6 0x1b1c36280029577 0xc8c4c6868a8d8b) (w 0x2af601482908d8f 0x2afe19e833f1029 0xed2113c1e9044d 0xcfc44b4ac1858a))) (q (q (w 0x121c1ef4ac39126 0x2b1e1a08688958b 0x169a564c2090b75 0x1b6439545a783de) (w 0x18c03286069597 0x2b3e19f83b0959b 0x1d4a568c6130c01 0x1b6439e47539392)) (q (w 0x272632f86bc8db3 0xa3a569c4dd0ae9 0x1b643d14ad584c2 0x1b023d1c3b10db3) (w 0x184c35e4ad78cbe 0x2b6e19f884495b3 0xc8256ec4d90cf9 0x2b861d68adf9456))))) (q (q (q (q (w 0x2144571c0830fc9 0x2b9e2a68ad695cb 0xa3a574c27d051d 0x2b2c3c54aeb8476) (w 0x2b2e32f86be8f17 0xd5c1da4aed8c12 0x2bc630486c295df 0x1d72579c4dd0d85)) (q (w 0x197c344475d8f7e 0x1d3e3df874e95eb 0x1faa57bc6730d81 0xa7457cc8a90536) (w 0x25e457c4afb8506 0x2bf61a088fa95f3 0x20923c4c7b70f11 0x135c1ef43998732))) (q (q (w 0x190c12385f295ff 0x14c41ef4b018c7e 0x2c160fd837a9607 0x19fa583c4d107bd) (w 0x2c2634a869b0626 0xb42585c5110d11 0xe3a168c2d303f6 0x1e2c19142d385ae)) (q (w 0x92c2f84b0d8b72 0x1a6a587c6950d32 0x197c3434b11848e 0x5be242816e9627) (w 0x8a2242ca23153d 0x2c5e1988b15847a 0x1fdc00b4b19866a 0x1b5c19047f79006)))) (q (q (q (w 0x2c763d086349637 0xf440018ab70e89 0x7d60fa8016956f 0xee41db824306ed) (w 0x2c8624b83de963f 0xcd2591c5a10cb1 0xbbc1c74b2585de 0x2ca626c86bc964f)) (q (w 0xfea024c04907bd 0x29742c64b2b8826 0x15dc1ee857894bb 0x15e623d85908aef) (w 0x2cb644a86a91141 0xe22597c77b0f4d 0x137432b4b3185de 0x2cd6132838a9667))) (q (q (w 0x1a5259bc50d0b19 0x1a6259cc5ed0a4e 0xec259dc6950496 0x2b0c1908b3d9456) (w 0x2cfe4498897115a 0x2d0644980830fa9 0x7ca5a1c6c1115d 0xc0432486cf8d9e)) (q (w 0x2d1e354894a968b 0x2d2622484510155 0x2d2e0cd8a3509d1 0x66c5a6c9b70b19) (w 0x2d4607a819a969f 0xcc25a9c2ef0cb9 0x10a455b4b5585c6 0x169432b4429884e))))))) (q (q (q (q (q (q (w 0x2d661d183ac96af 0x1a12514ca290759 0x171432b85cd0cbe 0x2d76162864096b7) (w 0x2d7e0158417009d 0x16425b0c5db0c89 0x2d962758b639492 0x1d6a5b3c1c7076d)) (q (w 0x27f623e83d113fa 0x2da625a84ad156d 0x2dae299852d07bd 0x2c82581c52b1605) (w 0xc3c1c34b218922 0x2dbe4db859096db 0x1a2a5b8c1550335 0x26be2e7851b135e))) (q (q (w 0x2d4407a850d146d 0x2bae575829296e7 0x1962597cb2f0ef1 0x1a844504b7585de) (w 0x2de61c582f496ef 0x186c3404b7b861e 0x86419382010d36 0x195c32e830f16f6)) (q (w 0xf6c20a84c10b8e 0x169430083fb1656 0x80430b85f49657 0x22525bdc6710cd2) (w 0x22845988b7d8d52 0x172c120822516ff 0x2e062d288610b8a 0x19b45c1c6a1115d)))) (q (q (q (w 0xfc432b83df170b 0x22845c08b2b09f2 0x181c218842f00ca 0x342d2889b10c2) (w 0x99433882f49657 0x169459586570cba 0x1fe2595c00d10c2 0x3b407985010a42)) (q (w 0xb5c39683209703 0x1364373865b0ef6 0x146c1a08501024a 0x20fc5c087f9022a) (w 0xb5c32d4b879126 0xb243388b3f1713 0x185c3228201052a 0x2184232846d1152))) (q (q (w 0x1bc1004b3f8d06 0x196c2fc867100d2 0x15140cd406f8cba 0x1edc3b986f70b1e) (w 0xc8439387290f8e 0xedc561806f05ae 0x1f4c02285f3167e 0x224c3418861010a)) (q (w 0x2e1c29085010256 0x2e0401a889d001a 0x226c59583fd107e 0xedc44b40359126) (w 0xd40ce81b100df 0x228c450883f0b02 0xc845178766806b 0x27412e80688257))))) (q (q (q (q (w 0x137c073859f0402 0x14b402281d3028e 0x28be04287d28e53 0x196a511ca231409) (w 0x288c1b983130616 0x16342aa881e967f 0x1a43e9877300da 0xc8439380850f8e)) (q (w 0x195c32d85f905ae 0x228c28184d90356 0x2e1e079857b0a02 0x1a24190865f1711) (w 0x1f1c3bd87b30e5a 0x144427587610ece 0x3cc5c3889f07ce 0x229c006883f022a))) (q (q (w 0x224c3fc83411656 0x196c2fc8b78970f 0x218407384e10cae 0x534072881e96f3) (w 0x22525c4c19d034a 0xc841bf82d70712 0x1dec39b872d075a 0x66c37986fb0f8e)) (q (w 0x2b0c5c5c81f02ae 0x5340e881c5112e 0x2de64498b8916f2 0x29c054863b093d) (w 0x6c45c583dd00da 0xcdc0968a23112e 0x224c006886116f2 0x28ba5bcca2f1146)))) (q (q (q (w 0x4c401a4b8b83a6 0x2e1c29085010af6 0x2cac1fe889d1142 0x14045c08b791136) (w 0x224c2bd8521107e 0x2cac1fe88a1170e 0x1ca201ac89d1136 0x28bc02281d3167e)) (q (w 0x4c641f889d10c2 0x66c394ca3d0641 0x55c0d182d7147b 0x138444b881f0cb6) (w 0x51419b8a2301ca 0x22ba59fc8610296 0x2e2c59f4b798c26 0x474081852d0262))) (q (q (w 0x1a0c006883f0b02 0xff44508b871126 0x227401a889f1136 0x288c1db40359656) (w 0x802296c8970263 0x2cec587830b0c2e 0xcdc1904b3f8d32 0x1e342da85cd0d2e)) (q (w 0x13ac3b3877b0e5a 0x2e3616b8893170f 0x2e3429780f90ff1 0x140c28f889f07ce) (w 0x195c32d85a1167e 0x229c44988610cd2 0x2de65bc88a8971b 0x1d8e3b189ab0b19)))))) (q (q (q (q (q (w 0x22745c680351159 0x119423140359656 0x1df44e78b509357 0x119440f859102ae) (w 0x227c034846300da 0x228c0d588a10afe 0x13a25c6c83f0afa 0x1bf43b0819b0a92)) (q (w 0x1df43b987430f8e 0x2de23b0c1030dfb 0x1d842c685790aa6 0x1fe40d58b8d0fa6) (w 0x17e459f85030a5e 0x218433486570cb6 0x20fc2be88a31142 0x16425c6c57f113e))) (q (q (w 0x2e464d58b8f8ec2 0x15f445188a10356 0x2e4e2bf889f107e 0x15f44518b911141) (w 0x2e462bf889f107e 0x39423180a30285 0x225c40f8a230776 0x6bc0d881a50fa6)) (q (w 0x2e4c3fc8b91033a 0x15fc4308b8d153a 0x4742be88a3107e 0x226c01a857f07fe) (w 0xd65958893001a 0x14bc3fc81ab171d 0x19a432d8b3f0a06 0x2dbc0cd40a390c2)))) (q (q (q (w 0x6740d8852c96df 0x2a745c987f916de 0x228c45088610146 0x227c41f81030afa) (w 0xffc23184650afe 0x2cac449889b0afe 0x196a051c035029e 0x14b6334851f167e)) (q (w 0x173c5c6c46d0c5d 0x1a8445786131152 0x182437987c70f3e 0x225c09887f88de7) (w 0x4c60ce81b10356 0x14b445686f30336 0x20fc45088a31702 0x227445388610af6))) (q (q (w 0x1fe407c8b868de7 0xb5c59f85030a5e 0x229c43086690cb6 0x28dc0cd4b819126) (w 0x16025c3c103146f 0x173c5bc4b8f8b06 0x2de63c685b50d42 0x11942cf85651705)) (q (w 0x143c25a842908b6 0x13b4047819d0a06 0x1d643b3819b09d6 0x40c5bc877b0df6) (w 0x2e3c45188a1107e 0x227c1f38b81115a 0x229442f88990de6 0x16840a78893098a))))) (q (q (q (q (w 0xff401a80630c0e 0x229c051889d1136 0x2d5c29640359656 0x99459340a38cd2) (w 0x1bce5bf80348a5b 0x86437dc5df0b8d 0x2cae11d8228964f 0xe1a5bfc1a5103d)) (q (w 0x22845be8b8185de 0xd601a86f300c6 0x2284379cb850cad 0xd601a85f71723) (w 0x279432e85f9071d 0x22ba596c89b165a 0x196c3368b9396ee 0xd400b8b2d01aa))) (q (q (w 0x2d0a01ac8611136 0x1d842c68b2d8aa6 0x6ac5be82ef1126 0x228c3fc88a1107e) (w 0x140c581852f09ae 0x28c32d889f167e 0xf7444d88610cd2 0x2cfe2fc83868147)) (q (w 0xcca5cacb5305de 0x2df25cbc21706ba 0x2cb25cac8a1172a 0x1d842c64b2d8a9a) (w 0x2e1459681310ec3 0x228c54e8b951126 0x15f444f88a1107e 0x18ba098c8610afe)))) (q (q (q (w 0x173c236858d165e 0x184c33688a9165a 0x2e6630486a1115e 0x148401c8a231711) (w 0x6c43fc87d3112e 0x21840ce81ab035e 0x14862bd88a3107e 0x2ac05781c500f9)) (q (w 0x1f4c30b8201058e 0x1194236846f1152 0x218459682e90b1e 0x27dc07381489447) (w 0x1dec3bc8a2305ea 0x195c32d85a116f2 0x14041f0802b170a 0x140c28d87f9021a))) (q (q (w 0x228c5ca85211732 0xf74430857b1142 0x227401a8007000a 0x1d2e3a583d08a43) (w 0x802511cb951125 0x185c01c80af058e 0x11bc3fc88a90fa6 0x162c07c846508da)) (q (w 0x1dec3b3877909d6 0x21845cc8b79033a 0x2e1459682e907ce 0x1fe401c81428ef3) (w 0x70c0e080ed0fa6 0xedc3b3889709d6 0x2e645bc819d0ef6 0x1de417a89f7061a)))))))) (q (q (q (q (q (q (q (w 0x2e1432b865b0b42 0xf9c00388611142 0x1de618c889d113e 0x288a5bfcb7f0b19) (w 0x1de64568a9d0ef2 0x2df41778b850cb5 0x16843794a239142 0x159c03e46f396f2)) (q (w 0xe4054859f04fe 0x119404287d303a6 0x12d43fc842908b6 0x13b4281850f0a22) (w 0x1dec3ac876709d6 0x288c44981030de6 0x1de445188a1107e 0x2274290889f07ce))) (q (q (w 0x226405188ad0262 0x13141ee88a510be 0x229c01a8019000a 0x189c10d86fa8147) (w 0xc42e341318402 0x7ec5bd85c50853 0x195c338866d0262 0xd405183dd0b4a)) (q (w 0x43c3fc403590c2 0x16d44de868a8147 0x148645388a90b9e 0x1bce2c689bb0e4d) (w 0x1a5237dc9ed0b69 0x11b437d47278c6e 0x1dec3b347598b9e 0x1de613289e48ecf)))) (q (q (q (w 0xeea4ddc085107d 0x26dc0cd49bd940a 0x1df43a08b58936f 0x1cbe3a1872e93db) (w 0x28163178b2f0b15 0xcca511c72f0649 0x1a6a5bcc031005e 0x11b43194b7b86be)) (q (w 0x15fc1ff84629713 0xf7c30c8b8287ff 0x8a201ac89b006a 0xcbc1988b95805a) (w 0x2e6e17788929733 0xcbc19881fd1729 0xd601a88a0972b 0x2e4a5cec1030335))) (q (q (w 0x1efc3a24b9f8c32 0x225a3a2c3d10efe 0x1dfe0ce81b10772 0x19943a487710f59) (w 0x1a845a14ba187a2 0xf7c26984d11142 0xd601a889b173e 0xcca5a1c5cf0b69)) (q (w 0xb244de4b9f8486 0x6ac44b87d30ff2 0x21840ce81b1035e 0x2e8e51984e8937b) (w 0xd5c1974ba58eea 0x2ea60698330974f 0x2eae2e5802f0669 0x178c2e3823d0d35))))) (q (q (q (q (w 0x19ac1728658975b 0x1d1e3a383d0975f 0x17142e3803107f5 0x86c1fb85ca9763) (w 0x17144e385ca9767 0x2ed62ed8694938f 0x22bc5dbc6670d7d 0x1af25dcc0350d42)) (q (w 0x2ee44504bbb8cce 0x2efe12085f0977b 0x2f0633582e50cb5 0x2f0e27580f50ff1) (w 0x29262758a490b15 0x22825e2c74907a1 0xc3c3404bc78aa6 0x2c725e4c6570cba))) (q (q (w 0x15344e44b1d84e2 0x1dcc3d9858b136a 0x1afc32883869393 0x2f3651086c29797) (w 0x144c308c2710c21 0x272431786350a2e 0x173c45288990f3e 0x26b434249c9915e)) (q (w 0x153432f858b179f 0x22bc2e786c30d7e 0x2f4645488a708da 0x5c21782650c05) (w 0xf84280810d0212 0x1dc43c185a30b6a 0x144c3fc83d10e92 0x2f44281851b0a2e)))) (q (q (q (w 0x217c44c86a9112a 0x191c44d88a510c2 0x27243e387870b9e 0x229c21a88a908da) (w 0x228c44e88a10d42 0xf46456857b0afe 0x1b0c2a6857116fd 0x1a143da87b70eea)) (q (w 0x173c41f86bf0cbe 0x229c54e86a1115e 0xf461e888ad1152 0x228c3508bcd115d) (w 0x226c1ef8bbd07a2 0x27521e8c8a1006a 0x26ec3e9474986c2 0x2c042408495113a))) (q (q (w 0x226c1ef80351772 0x1f4a1e8c8a107a2 0x6c40d788970592 0x1a8435f88ae8f0f) (w 0x1f1e08183208f6b 0x10ca430c9ed0b19 0x26ee30085ff00ce 0x27b64538b431151)) (q (w 0x225c561834d0145 0x19b42b286bc8147 0x1e1c0fd8a8e96ff 0x2e143da4787937a) (w 0xf4601a83d11142 0x1af23dac5691705 0x1b0c5c149bd9442 0x2e1623285909707)))))) (q (q (q (q (q (w 0x2e461e885a51721 0xf7c45084431705 0x16942ff889b1722 0x18fa1e8c3d1006a) (w 0x80c2db4b918bb6 0x35c1c48b7c9773 0x26f426986530982 0xd444d8b77115e)) (q (w 0xe3a5bbc8a107a2 0xd345144b7d829e 0xf7c3da88a0977b 0x226c1e88b770976) (w 0x2dde19e83b08f6b 0xd43da8b831141 0xcc4016832e8f6b 0x2f361ad86989707))) (q (q (w 0x2a1a2d3c3cd0b4d 0x7b417c4a878196 0x8960f4822485f3 0x1002260c3cb0981) (w 0xf1c1fd4401878e 0xbde0f682f687f7 0x10ca133c1eb04cd 0xf2c26144338792)) (q (w 0x8ae0f4822a8987 0xbd21fec3c707f9 0x7b44fb42f583da 0x2be61d38af893ef) (w 0x19922eac5ab0ba9 0xf0421546658b5e 0x78e0f182528857 0x1762129c5ab0bad)))) (q (q (q (w 0x16bc33145d78b56 0xb7e0f282de8bb3 0x183a106c1e10419 0xf0c25c460f8b5a) (w 0x7860f0820e8973 0x168a107c3bf07d5 0x42c5cb41e783ce 0x168e1f789cc87d7)) (q (w 0x2da2331c5af1689 0xf1c4f849cd8786 0x4c6004813093e3 0xa368c6d10005) (w 0x1b2400146d38da6 0x1b2e36580028d93 0x7ca001c6cd0005 0x1c040f946cd8dfe))) (q (q (w 0x1c0638181f28dff 0x7ca381c70503e5 0x1f1437741f38e0e 0x1b963db86e48ddf) (w 0x1ba2373c77b0dcd 0x1d0c37846e98e86 0x1c163df870e8de3 0x1b22383c7c10e3d)) (q (w 0x1f0437f46c98f82 0x1b2e3d886ca8dff 0x1d1a380c7b10e01 0x1e743c0470f8f62) (w 0xe3ce80028e3f 0x1b42381c79d0e05 0x1dc45e246d18ee2 0x1bb639a86ec8e87))))) (q (q (q (q (w 0x1c52386c7350e19 0x1cd439247158e6a 0x1b4e39a86d28e4b 0x5a0f4c1e9002d) (w 0x7bc00b41f983f2 0x7ae0f5801683df 0x5a0f6c1ed002d 0x20f400b41f783ee)) (q (w 0x1d1e44480168e6b 0x5a3b8c885002d 0x223400b477b903a 0x5e3e880168f03) (w 0x802004c0090401 0x4c100400f801e 0x80643882008027 0x79e2d483c503cd))) (q (q (w 0x1cd20f7c3cd03dd 0x24643a345a99092 0x1d1e48a87708e6b 0x1e023b8c8290ef5) (w 0x1f7400b477b923a 0x198e0f28662802f 0x2dca3c0c0631535 0xfe4260479d8356)) (q (w 0x27da3d8c0d903da 0x240f647b78652 0xe541d647bf801e 0x1f1622786428f83) (w 0x2c623e8c34d0761 0xe223eec00701a6 0x35c1c4481d82d6 0x1c8e36887229053)))) (q (q (q (w 0x20f63448a3b09d1 0xc82438c99d0d15 0x55c5ce48858e5e 0x22362688b329113) (w 0x245632c84d30cb9 0x130251dc6691769 0x3642604b3381a6 0x2da61118332968b)) (q (w 0x1a2a5b9c6d30f09 0x2f161d88b97933e 0x190c31f82950b9a 0x2f4e369875e97a3) (w 0x3c00980091505 0x2f5e255865a97ab 0x2c8a5ecc15716a1 0x16fc1974b2385ae))) (q (q (w 0x1bdc2888ba297b7 0x2f761fc8a829747 0x28ea5efc0f51695 0x3e441e4a3b8a56) (w 0x22ac35288a0907b 0x2f525f1c7b517c3 0x116a5f2c36506d6 0xee23a9c62f0ea6)) (q (w 0x20fa5f3c195013e 0x9e43134be98336 0xed25f6c60717d7 0x207a5f7c295066e) (w 0x3d45d14bf182ae 0x2fce07c84e89747 0x1a2241ec3411079 0x2fd651c87b315ae))))))) (q (q (q (q (q (q (w 0x183e30787430f31 0x175637f87910ba9 0x26fa37fc1a716a1 0x66a3c8c60d0c16) (w 0x53c5ce49bf829e 0xec436c863497ef 0x1f7606c87dc97f3 0x225c4bc87d10ff1)) (q (w 0x7340ce81cf0392 0x2fee16b83888fa3 0x3240744bfd829e 0x2a25ffc199032a) (w 0x6ec52e4c01848a 0x2c042248ad89807 0x1b0a602c5a50c9e 0x2f744e34c078a9a))) (q (q (w 0xd453385a504ca 0x2f525eec3d1097e 0x2b642ef8c098cde 0x110c12d8b010c7e) (w 0x26ec2ff86010882 0x171a605c0351136 0xf7a606c5cd0406 0x1b0c607c56f0ae2)) (q (w 0x304644d8157103e 0x116622c876d0a95 0x9c4182823313a1 0x173c502868b0c6a) (w 0x135c594454b936a 0x27460e087f88edb 0x1712594c1c10759 0xee2609c3f10bba)))) (q (q (q (w 0xfc42e24c158592 0x30661ec89ba982f 0x2f5260dc5a51825 0x307e1b48c1d86c6) (w 0x308620a84110c7d 0x308e321841b0c81 0x2f22612c2c90c89 0xb941984c278b4a)) (q (w 0x30ae2d285fe9853 0x30b634583050cc9 0x30be33684bb0cad 0x1962616cc2d0d09) (w 0x7c3694c318cde 0x12e200fc45b00b6 0x30ce27384eb017e 0x2fc25c801f0ebd))) (q (q (w 0xee205fc4e709d6 0xf844d34c358396 0x6740dd806e986f 0x1c3c3b7856280df) (w 0x1dbe16483ba8ac7 0x16e22d805b0855 0x1bc44b8c1f0ff1 0x2fa2037c1bb036a)) (q (w 0x10fc308442b81da 0x10fe2e7862f0c6a 0x1632308c6d50f29 0x2fa61d68795941a) (w 0x1d4260fc06d0329 0x196200fc05b003e 0x10542e347518cbe 0x2e942c64c398b96))))) (q (q (q (q (w 0x30ee30986c2974b 0x2e5634089e91729 0x18fa601c3951805 0x150c2c54c3d88ca) (w 0x28cc3ab877508b6 0x26ea2a1c4e70eca 0x30fe2d28c2b0886 0x31062c184570b01)) (q (w 0x30b2621c3f307bd 0x1e6c3d78977079e 0x9c411983050daa 0x267431a89b50d16) (w 0x28143bb87751532 0x66a119c5cf0b16 0x107c4fd43059426 0xd04190479b8832))) (q (q (w 0x284e16b82ef1126 0x11b442f88a50465 0x30b2622c8a9114e 0x1d0c3d087ad133a) (w 0x8cc2a8854f087e 0x109c3a2443f8b9e 0x173c3ac875303ce 0xf84578842788da)) (q (w 0x25dc3c48b1c8ea7 0xd4361475993da 0xba432c4977915e 0x186c5ea89ed8cde) (w 0xfc44d389bb0bca 0x2c761ec889b0b4a 0x10ae2a285870855 0x207c3e98169183d)))) (q (q (q (w 0x163c0ce806f035e 0x273c505842b00df 0x186c31787a90f4e 0x22bc35488950c12) (w 0x2a0c361883f0d42 0x1a844578109021a 0xca215c51b0ff2 0x1d0c3c181e71772)) (q (w 0x161e4c186a50aa2 0x6c40a58a53112d 0x1042c3858f033a 0x1aa444a8899114a) (w 0x194c1c345878806 0x2a0c132806f165a 0x1e7c3d38a0b0b0e 0x2254304861b0c5e))) (q (q (w 0x22bc35288ab0d52 0x26ea037c46d0d42 0x12fc03786bd0c9e 0xf6441f889b0a02) (w 0x1a844578b1d114e 0x1aa444a86a51156 0x2f52037c4571142 0x307e5928331047a)) (q (w 0x1fe4215875300dd 0x10fc28185130a36 0x100c58e88a70b9e 0x30ec454846d12ee) (w 0x115c42f8899114a 0x22bc3548895115a 0x228435288ab0d42 0x30141ef406f9882)))))) (q (q (q (q (q (w 0x226c1e88c0b0976 0x193c35f442b8c26 0x5a41c5443f9376 0x1d623a9c2650c9f) (w 0x1d0c3c1879903ce 0x145c2898435084e 0x229c62283df0b9e 0x226c1e88bdd0976)) (q (w 0x1a844568899114a 0x1a9445586a9112a 0x2722213c8a908da 0x229c236843508b2) (w 0x12ec61f88a907be 0x10ac2138c110956 0x115c44d83d1006a 0x22ac3548895115a))) (q (q (w 0x228435088af0d4a 0x310441f806f0a9a 0x28c39b83b0884f 0x17ac5ae8985112e) (w 0x96c0a78bd50336 0x194407686030712 0x140414a84330cde 0x1e1c4dd87530d7e)) (q (w 0x184c610879b1846 0x2c741ec88ad1136 0x4340848a828147 0x59c06e80da8857) (w 0x14041f98a8313ca 0x140c28d87f90856 0x28c454846d0466 0x22b442f88a51136)))) (q (q (q (w 0x2c74453883f0a9a 0x115c62086a51156 0x15d435088af0ea6 0x109c1ed858307b2) (w 0x2284354889500de 0x1fe450585868147 0x144c28d879f0f4e 0x11b42e782330c5e)) (q (w 0x1824309861b1152 0x13ec2778a83087e 0x1d4c05184bf09f2 0xf6c58e8575114e) (w 0x153441f842707b2 0x225445588af00de 0x228435486a50d42 0x229444d85831882))) (q (q (w 0x1be456845710be 0x28e28185331785 0x36e219800d0981 0x13aa119c0d91051) (w 0x96c313442787ce 0x116624c8a2e8857 0x10ae303842b0bfd 0x18ba2c3c25b0715)) (q (w 0xbbc197460b8c16 0xcdc56182030eb3 0x1d044c183b10b72 0x25e40db87a90f3e) (w 0x173c3e9889712fe 0x267458986be8f0f 0x18d416787a10c36 0xedc14a83370486))))) (q (q (q (q (w 0x3dc10647998772 0x16e438682a701f2 0x260c3c283b109d6 0x1ecc0f387411472) (w 0xd3434585210f7a 0x22a445385cf0366 0x83619b89d481ef 0x66c1d8889301da)) (q (w 0x14860ab81a31112 0x225c5398c090d7d 0x1e3c3a089cf0a42 0x229c40f83e70b6a) (w 0x17ac2b682950b42 0x190c4dd8c3f0b9a 0x1e6c30989fb0b3e 0x226c24b86a9112a))) (q (q (w 0x1ed41ec8b9308ae 0x20fc2bd889f17c2 0x125e03788a31142 0x1d4222cc4590f69) (w 0x284c2da89b50b42 0x28e439789c10f66 0xf9c05187690eca 0x269c07a88a70b9e)) (q (w 0x14cc209841f0ff2 0x167a051c7b50a06 0xbcc260445988b2 0x169435d86570cb2) (w 0x31c0754521987e 0x3da386c14b029a 0x1c3407bc7f90a22 0x92c12383bb112e)))) (q (q (q (w 0x22b42f7842303fa 0x1e1a3a8c81f07b6 0xe223c2c7d308e2 0xbc0b58145150e) (w 0x10942008005000e 0x3dc3c3c3db008e 0x207c2ca88970f0a 0x148445383e70ea2)) (q (w 0x15b444d845707b6 0x1aa444a80a308b2 0x22a445088ad107e 0x1ed42bd889f092e) (w 0x228c5c98be10c8e 0x11c43cc40f780de 0x2f7a3c2c8a90fa6 0xba4288819f17ae))) (q (q (w 0x1e1c5ea87f90cde 0xee41218785057a 0xf9c3a880f7076e 0x55c29088a70b9e) (w 0x11642b68595103e 0x22a435488950146 0x227c41f88a1092e 0x22b422b889b0af6)) (q (w 0x1ed41ed8b930c8e 0x28e03788a317c2 0x228a07bcc3b1725 0x1166051806f1716) (w 0x1bdc2d2899d16b5 0xf841f38b51114e 0x13a427584ab0a92 0x1444051819d17c2))))))))) (q (q (q (q (q (q (q (q (w 0x66a24bc0f5115a 0x1d044e787d117e2 0x1fe407a84970ed2 0x22b4450883f08b2) (w 0x28c0ce806f1146 0x227a07bc0f71152 0x1bc45180f70af6 0x3dc2cb80a281ef)) (q (w 0x2faa037c06f1146 0x28e2ff8607089e 0x16e02d874f10f1 0x89207bc35b0769) (w 0x11662e385c50062 0x125e25b80fd09d9 0xf7a290c5e707bd 0x17123a7c5270a3e))) (q (q (w 0x178460b47518bc2 0x17142098bb08f0b 0x14dc29783de8f33 0x207e1b683ba8fa3) (w 0x217e26b844912f9 0x1a6a452c61907bd 0xe5c1d6497786da 0x25fe1cb83ae92fb)) (q (w 0x26ee33a83550d2d 0x1b024e4c61b0d85 0x35417b49d58cea 0x28be1c38a138716) (w 0x1a62561c2ed0669 0xb841c44b1386aa 0x2d6e2f18b7a963b 0x17a432082430d35)))) (q (q (q (w 0x1140a54b8b8c26 0x27464e888969787 0x19fa5ebc3db17c5 0x224a5eec5f103fa) (w 0x17b45ea4beb81f2 0x27ea5f1c61b17c6 0x6740544bf19642 0x30262a689c8980b)) (q (w 0x119423689fb1151 0x304627a85c49817 0x104c3cc84f107a1 0x305e44d89a70b4a) (w 0xe1a589c66b1625 0x2eb422c4c4184b6 0xd461f8bba988b 0x1b0201ac89b0bc2))) (q (q (w 0x2cbc2c74c478a9a 0x312e079819a9893 0x196a5b4c10b16d1 0x1afa626c66b05d2) (w 0x226c3a78c4f8c32 0x2f845c9806f0cce 0x16844e085b49137 0x36427386590eca)) (q (w 0x12ac26784c107ce 0x107c01a83d1114e 0x199c28184570b9a 0xbbc5f54035913e) (w 0xf4432d85370ff2 0x225429f8a490956 0xf9c28186a90a86 0xd460b8c0b114e))))) (q (q (q (q (w 0x1bc33388a308ae 0x226c44f8be11726 0xd9c4e840359142 0x79a1e8cbd517ca) (w 0x1d405345438e8a 0x18bc1e88c488e8b 0x228c5db86090c36 0x1a542e686991676)) (q (w 0xd4451846d0cce 0xd60378b9317c2 0x1afa1e8c6210d7d 0x229e333889b8c26) (w 0x22a40378b9317c2 0x2e4c3338c47006a 0x196201ac06f17c2 0x2e62454c657168a))) (q (q (w 0xc2c1c349d185de 0x1afc5f185f9168b 0x228445486a9112a 0x1a5434c8bd70af6) (w 0x1ed42988b930cce 0xd60378be1006a 0xf7a037c2470be1 0x10b41ef45318c2a)) (q (w 0x2f5e13c82668f6b 0x2f8e1ed8673161d 0x1afa5f2c67307bd 0xb043214beb8c36) (w 0x14345f94c0b8c2e 0x1a6c1b08c4497e7 0x2bde57b83de982f 0x522622c30f0711)))) (q (q (q (w 0x314653b802f0056 0x163c629cb2f0c65 0x315e30c86c298ab 0x9be13780551571) (w 0x15d24d6c9ad0b19 0xa9c36a4c5987b6 0x72c1db4c5b8546 0x317e1ad83b698bb)) (q (w 0x31863a187ad0bb1 0x1722631c44315fd 0x19a432b4c658b9a 0x2b12634c4bb18cf) (w 0x1db41ef44818902 0x26423b6c6130f36 0x110c583479b8206 0x2c1e1f084ea958b))) (q (q (w 0x1fe260bc5db182d 0x305a3a4c8930e92 0xaf460e4c178b4a 0x6743bf83b70586) (w 0x6bc3e981ab0ff2 0x1eb23bfc1b1112e 0x2e745cd47ad8e86 0x225425585490cb6)) (q (w 0x3d43a44b9b8d52 0x2e6c27480ed0206 0x273c33386a9112a 0x16343b98a390efa) (w 0x3b410686888e93 0x2e740cd865f1126 0x15fc44f85491736 0x22843548895107e)))))) (q (q (q (q (q (w 0x2f52106c035113a 0xcc411e83531882 0x224c3fc82ef164a 0x13a4076810301ea) (w 0x22b43548895041a 0x273c51c899d0e92 0x16343be87730eea 0x2f84450883f113e)) (q (w 0x83601a889d0afe 0x2cec1b38beb17a9 0x143433387f90d32 0x227c1068503153a) (w 0x2f8401a889d0afe 0x20fc3bf88a31726 0x2cbc2c8420d9146 0xfdc2e447498c5e))) (q (q (w 0x2f1c45747f98446 0x271a456c20d1146 0x16425c9c5c5083e 0xdbc34d4b9b979e) (w 0xfb43a84bc78bc6 0x19bc1778c1e8ea3 0x3b40818b2d1126 0x15143548b4b112a)) (q (w 0x15fc44f883f0a7e 0x22b45f088a11812 0xd444e88a3041a 0x2cb63338c46912b) (w 0x2f84596857f1539 0x228c44a820d115a 0x1a1a106c035113a 0x11945b74895860e)))) (q (q (q (w 0x2a765978634915b 0x13a2596c47b0af2 0x1dfc41f4bcf8966 0x28a2106c8a3041a) (w 0x15f444e477f8cc2 0x1a6201ac20d006a 0x19bc360420d8cea 0x302633786be97c3)) (q (w 0x19fa60ec36b0d35 0x311e34b8c1f89b2 0x31ae23d8c530af1 0x1ea636c5a50cb1) (w 0x16944e34c6f888e 0xb406981e898e3 0x31d635088bc98e7 0x218263bc2630c05))) (q (q (w 0x158452e48618ac2 0xd344644c798746 0x31f6130838e98f7 0x25fa63fc06303d5) (w 0x181a4bfc553141e 0x2b544494c818b4a 0x320e50585789127 0x321628d834d17d1)) (q (w 0x5860ae81610da1 0x321e2b5856707bd 0x32261c883430759 0xa6614b829903e5) (w 0x2196009800f10c9 0x2192645c5f9051d 0x133c32b48658012 0x322c3204c8d89b2))))) (q (q (q (q (w 0x324615d828e991f 0x3232649c2610715 0x133c2604c958b4a 0x2bac1158292992f) (w 0x326e10a85c69933 0xe1a64ec4cf1665 0x11142194c9f85d2 0x30b2650c6070c02)) (q (w 0xda41dd47ad8f5a 0xd8c1db4c2d8586 0x329615e83b89947 0x329e45e86a91161) (w 0x64a654c2f30711 0x2f12070c0e102ce 0x6625e2c29d0b9e 0x8aa655c1950192))) (q (q (w 0x16945f64cad8482 0x107c1ef4bed9856 0x32be2d28c950f32 0x32c6174866b0cb1) (w 0xe1a659c2150515 0x219265ac38b01aa 0x18ba65bc36306d2 0x2844234845b086e)) (q (w 0x10de4c1879f0f1a 0xa320dcc1b91031 0x2f745874cb9852a 0xc3c17b4bdd9612) (w 0x27ae4f585b69977 0x172c2e682030d8d 0x9e41474cbd8b8a 0x7ec1578a8e997f)))) (q (q (q (w 0x28b651683b09983 0xbd2661c0d103d9 0x331632e8657061e 0x331e3d0899d0d0d) (w 0xa4a664c26b1571 0x28b2665c1eb03d2 0x9041124a2d867a 0x1f8a112c5c50b96)) (q (w 0xa7414d894b091e 0x333e0e08808999b 0xa6c4ab848f0fc9 0xfc41124cd1853a) (w 0x181c5eb85fe99a7 0x3356015814a97af 0x1afc66bc44f0ae9 0x9441694cd98d82))) (q (q (w 0x26a423f8287064a 0x336e14e8a2c85a7 0xa1a5bbc29d16ed 0xafc1da47178e2e) (w 0x1cdc23f831e99bb 0x3386104895499bf 0x1b0a671c5db0b8d 0x2a5c2984ce58c4a)) (q (w 0x339e3338b748a63 0x22a2674c5e70c7d 0x195c62783cb0e9e 0x1efa627cc8d0cce) (w 0x1a6459d830b17d6 0x195c1e580d9189e 0x181a627c6670cb2 0x22a2222c601088a))))))) (q (q (q (q (q (q (w 0x2443e64ceb89de 0x20c3ef4087810e 0x2ac676c0871096 0x195c6468cea99df) (w 0x24cc350892499d7 0x1d26236874899e3 0x33ce4b786a11295 0x22fa67ac09110a1)) (q (w 0x40c2744ce199c2 0x21140d787d899ef 0x1a844a24cf991e2 0x1a844994cfb92ba) (w 0x33fe35088ca99fb 0x1a844b44d01917a 0x2a643184d039292 0x341e2b0858c9a0b))) (q (q (w 0x215a684c6170c01 0x18c44628a71173a 0x1cdc39e89851532 0x29c62e68af90762) (w 0x23f457cc6a111dd 0x67419b8a711a17 0x34362868bde94e3 0x1a84404884f126a)) (q (w 0x205c686885c9a1f 0xdb467d8d0f1286 0x664055819d14e2 0xa3c2e5816b0052) (w 0x10cc2be845d07ee 0xe2c0a7806503da 0x182430384ab189e 0x16c4300827d04fe)))) (q (q (q (w 0x22346348d09161e 0x96c22283df09aa 0x27dc59d830b0f7e 0xf2c32c80d90d32) (w 0x29c632b8ceb0d2a 0xe2c2bf80650865 0x181c53883db1152 0x1efc4fb825b088a)) (q (w 0x33ac59d86990616 0x196432b83cb01b2 0x33ae676803494e3 0x18c4236829d11d5) (w 0x2444224d0d8c5e 0xadc47c4d0f91d6 0x2439a4d118fda 0x18246034d13801e))) (q (q (w 0xac41558008980f 0xac41558d129a2b 0xac415587be9a2f 0x3c00488689a33) (w 0x7ac0f4828a9a37 0x3476100800f0012 0x347268dc0131a35 0x3c2d44d1d8026)) (q (w 0x19f268fc0130012 0x21b2690c6bf09ba 0x348e004800f0026 0x349632c891513d1) (w 0xdca693c9ad0d11 0x34a611e830b064e 0xfea695c3f70065 0x16942e54d2d9872))))) (q (q (q (q (w 0x23d41f388ec9a5f 0x34ce2d285c69a63 0x34d6121823d0515 0x348630d8d211391) (w 0x130269bc9830b6d 0x34ee32d8d3989a2 0x512579caf30cf9 0x95c1494d3d8082)) (q (w 0x35063108cc09a7f 0x95c6a1c61b0c01 0x351e12a838a9a8b 0x19ea6a4c23d0521) (w 0x11ec496467b95e6 0x155441d4af388de 0x146c4044d4b8aa6 0x2c843224d4d929e))) (q (q (w 0x6fc23d89ae9a9f 0x23642aa88229aa3 0x355630986409aa7 0x352c417856112a1) (w 0x35663b18bce9aaf 0xa426adc2611689 0x1140574d5d8426 0x35861308ca09abf)) (q (w 0x1e5a6b1c2610c0d 0x14345244d65805a 0x155e6ab85569493 0xeea6b3c2611a69) (w 0x35c32d4d6986d6 0x356c1db4ca99952 0x35ae2bd84c09ab7 0x35b628d81bf18d5)))) (q (q (q (w 0xeaa6b7c2210521 0x12641ef4d7199be 0x18dc24f4d738926 0xa426bac44b0836) (w 0x28842ba4d77805a 0x35e626e8c0f0892 0x35ee351825b1085 0x2efa6bec2571a11)) (q (w 0x2efe34b8699083e 0x129625283d9094d 0x1282253cced107d 0x18c1c444a187ba) (w 0xa2a6bfc30f16da 0x163a6c0c27904fa 0x1a844274d8388da 0x28846c3c85d1b0b))) (q (q (w 0x173c3184d899092 0x347a6c6c29d1b17 0x169a6c7c2c1058e 0x11c0a24d918ca2) (w 0x2bc657886329b27 0x36562c887771532 0x365e42c86a5109d 0x35e635f8d790d85)) (q (w 0x129a6ccc5db0c81 0x308c24d8487055e 0x16fc14644a78c42 0x366e354884e851b) (w 0x129c6bc4d9d9086 0x1afa253c8490c42 0x36863098d9f8cea 0x21245c5885f13f5)))))) (q (q (q (q (q (w 0xdac1da4da38bd2 0x368e6d18c3a9b4b 0x1b0a6d3c4f70665 0x368c68f4da98c3e) (w 0x1a9c42c4da39b42 0x36b624d83de9b57 0x213a4cac2951329 0x104c4d34daf8aa6)) (q (w 0x18646c34db1883e 0x171a6d9c42d1856 0x1aa44214db58bc6 0x10c430387791b6f) (w 0x212425e884f0b52 0x2f5a6dcc5a5122a 0x86410a82f5001a 0x1de468f85df0b8e))) (q (q (w 0x30ac3038bed04f2 0x21726ddc5a51092 0x91c1484dbd8d42 0x361a6dfc2150b8e) (w 0xf7c6dc86570cda 0x21241fb83ed1b66 0x1b0c5e44db38b4a 0x30fc21983dd0f62)) (q (w 0x17ec6d985a51092 0x1c2604db980ce 0x12fc2d44dc187f6 0x30646e04dc387f2) (w 0x36e432e89151b86 0x169442485fb00ce 0x2ac0434c199b66 0x20fc21980611b73)))) (q (q (q (w 0x186c68f823b042a 0x195c32e8bc9061e 0xfc420b8c3901b6 0x36cc42583db0822) (w 0x169460c84450c02 0xfec6178dbc81b7 0xf7c4278433000a 0x212460c844501b6)) (q (w 0x36ea06dcdb30b4a 0x12ec61786570ce2 0x30662d283dd122a 0x11641728d250661) (w 0x36e26ddc1fd0bea 0x8642e38247049a 0x1a0468f865905ea 0x18645e484fd1b76))) (q (q (w 0x30641ef86150896 0x99402f83fb107e 0x2124002800d04c6 0x30ac13c8db31096) (w 0x36ee2d280db0c0e 0x370c60c88a51791 0x30ac2d2884907f2 0x18645e44c1981b6)) (q (w 0x370e2d283df1b82 0x18e4174829104cd 0x30ac13c8bed0262 0x169448a83dd0c0e) (w 0x11ac23487ac9b8b 0x28e454c87b30c5e 0x1fd428884e70eca 0x92c25584d50292))))) (q (q (q (q (w 0x19b442b85f50cae 0x32546e286ab0c26 0xac0178dc3098a 0x2ec41fd85cd0b82) (w 0x21246dd8c19109a 0x16943238853108e 0x216c6d9884b07c2 0x11a606d8c2b0c12)) (q (w 0x196433786a310b9 0x8ec68f845905ca 0x17c41f88431b72 0x9e4425826304ca) (w 0x104406d86071856 0x30e46d98417082a 0x20f2235c5a508d2 0x5243fa883f8a22))) (q (q (w 0x19742558c73019a 0x8544208bd705e6 0x19bc68f823d0432 0x181c61582791092) (w 0x2102429c65f0b4a 0x1fd4288883d0662 0x36463980cd0292 0x214c5e489e90956)) (q (w 0x11ac2d488a90cbe 0xfd420b8c39109a 0x11a41ed841307e2 0x1694424885b01b6) (w 0xfd619982f481b7 0x361c20bc5a5189d 0x17741ef40db81b6 0xf645f644698c2a)))) (q (q (q (w 0x19ac33784690bea 0x347c1728659122a 0x98c12e8c2b044a 0x904424800500ce) (w 0x36c4d385a50b96 0x16a4110826688d7 0x195c32c80d905d2 0x17743378d868bbb)) (q (w 0x36c2e5846b03fe 0x96c6ce446b8b4a 0x172c120846b1a3e 0x11ae06d89a70b4a) (w 0x3672253c4a70c85 0x347c337865905d2 0x269c2e582410c36 0x1694235860101b6))) (q (q (w 0x17841ef40db9b0e 0x1776032817088d7 0x140c285869b10b5 0x214e155828e907b) (w 0x27a647185110ff9 0x202a60cc35b0d35 0x256a639c50b0a22 0x36ce63988150a1a)) (q (w 0x36e649b851b100d 0xac46ddc3570775 0xf6c1ee84a29b87 0x36cc6dc89409b8b) (w 0x371e15583b49b67 0xccc19780d105f1 0x372e12b828e9b93 0x1ea6e6c263051d)))))))) (q (q (q (q (q (q (q (w 0x1b0c02e8dcf88a6 0x347a6e8c1930332 0x33b26e9c2c5057e 0x347a6eac48b093a) (w 0x21626ebc36b06ca 0x13642984dd981b6 0xa42298c69b0d2e 0x312a6edc2470482)) (q (w 0xdb453a4c4b833e 0x377e17383889bbb 0xe241c5825f1985 0x378e1b683b69bc3) (w 0x278c3e681c310a1 0x37961308b6c93c7 0xf7a6f3c06100f9 0xb0c4324de98cee))) (q (q (w 0x9c0264deb857a 0x37be071814c9bdb 0x37c63a580890da5 0x28761ca81bb1439) (w 0x37ce3e883671bdd 0x17cc20f84230299 0xf641ee853a9beb 0x13ce2798c9c9bef)) (q (w 0x32da637c06118dd 0x278c67c4c9d86b2 0x33e60e38ca2996f 0x36e2616c1d11859) (w 0xf246314c7398e6 0x2b161e58ac498c7 0x1efa6dcc1c71bc5 0xf2c3d847bf8026)))) (q (q (q (w 0x2f660cf8bd88f63 0x3182690c1ff1a41 0x6ec63c4c618b5e 0x16b62d6879098f3) (w 0x46608c80070235 0x17fc30080670865 0x1e4610087be8237 0x2f9a3dfc2f31951)) (q (w 0x7046424be78396 0x10fe1e5843e990b 0x24e36586e10125 0x1962370c3790769) (w 0x1d0a654c9150d02 0x10a41fd4df98962 0x32b2214c9a70b4a 0xed2656c0310b82))) (q (q (w 0x11bc3f84dfb86a2 0xd541984dfd9266 0x38061f385b89bff 0x10ca701c2030521) (w 0xd445ea4e058882 0x1c1144bd586ae 0xf9c4b4422985f2 0x8445474e079266)) (q (w 0x87c5df4e09843e 0x30e42fa4e0b8666 0x75c3e64e0d8b8e 0x383e236847110a2) (w 0x38464b485cf12e9 0x2b2709c88d1151 0x19c1334e1580ea 0x99a70bc6010bfe))))) (q (q (q (q (w 0x299c615806704ea 0x94e30882529c33 0xcca308c4e101d1 0x11c44934e1b9772) (w 0x11143134e1d8fca 0x173c4b84e1f8c02 0x4c6654e2192ca 0x80468a8e23801e)) (q (w 0x1dea68ac2ab0562 0x3896004800f0026 0x24da696cd2d0b95 0x389e4ac8945179e) (w 0x1a2a714c25513e5 0x188425349ad935a 0x38ae067816a894f 0x1f2716c423009d))) (q (q (w 0x33c1c44e2f88a6 0x38ce08783309c63 0x5aa71ac59d1519 0xe241c3823304b2) (w 0x34961778d248467 0x8ce17782330cb5 0xe1a71bc6210d85 0x8ec3ac4e3984f2)) (q (w 0x198468949d193a2 0x3c009877b143e 0x4c0f74e3b8012 0x1e4271ec009001e) (w 0x4c0f44e3f85c2 0x1c0e38187309c83 0xdac398c2b10769 0xe2c032816a9c87)))) (q (q (q (w 0x173c3434e45996a 0x392668c828e9c8f 0x10aa629c47b18a5 0x10ae1e683c907aa) (w 0x392e0a981510da5 0x393654a89d70b51 0x38fa727ca790b4d 0xb0c71f4e518566)) (q (w 0xb41984e53857a 0xcc272ac2ef0eb2 0x395e01682171c7e 0xa4272ccc5b0e95) (w 0x19ec35f4e5b843a 0x96c5c08d209cbb 0x19cc26b86989cbf 0x106c20c869a9cc3))) (q (q (w 0x398e1f784628833 0x399617782e10cfd 0xcc2733c57d19d9 0x9f43004e69819e) (w 0x1f32736ce1f1cd7 0x8441484e6f853e 0x39ce08883309ce3 0x38fa73ac21f065d)) (q (w 0x39de19883330432 0x306273cc2191a59 0xf9c4254e7b988e 0x2fe1f380be9cfb) (w 0xda473fc1d50775 0x144407c86c69d03 0x34d471e46c78682 0xd7c71e4e83968a)))))) (q (q (q (q (q (w 0xdc434c4e8586aa 0x3c00987f69d0f 0x84419947f78012 0x95465a4e8986ba) (w 0x4c00481ea9d17 0x3a3e71e8ca89d1b 0x21d2748c57f1249 0x3a4e009800f0012)) (q (w 0x3a5649582091171 0x3a5e35f86390d2d 0xed274cc155105d 0x176c22c4e979d2e) (w 0x3a760f58ad09d37 0x804009800f0012 0x3a5c33a8e9f9c7a 0x3a5e1da82bf1582))) (q (q (w 0x3a62750c6670d2d 0x1a9c4344e9982c6 0x38f474e4ea38e6a 0x3a5c1b2836b0402) (w 0x3a5c1b583650012 0x3a5c1b2836b001e 0x3a5c1b583650026 0x8ae11582909d3b)) (q (w 0x1902752c1cb19d9 0xafc74b86bf0d1e 0x201a74bc6131d3a 0x2c3274ec10301e6) (w 0x155443e4b0d8412 0x2202753c7711102 0x3aa600780130012 0x6640c9805d00f5)))) (q (q (q (w 0x5640b188189d57 0x3ab6042892482b3 0x55c4114eaf909e 0x210c07a88d49d63) (w 0x3d445d4eb38ffa 0x1f9274ece9d0ff6 0x5a75ac1a70356 0x4c6894eb7801e)) (q (w 0x3aee04188429d73 0x259a75ec083109d 0x1f8a75fc8c90412 0x20c42d4ebd9d7a) (w 0x1912761c7ef1d83 0x540b84ec5891e 0x40c1914ec78022 0xa1c02c8cc89d93))) (q (q (w 0xa743d18d8c9993 0x3b2e11d82928f47 0x2c8a766c26115d5 0x1a1c4f385b70cbe) (w 0x2c8e4ce86d70f12 0x350a767c21d0f2d 0x2444934d4384b6 0x3b4e12d8b809da3)) (q (w 0x16da4c3c9871739 0x261c1d7478b8f16 0x3b5667a8926930f 0xeb276bc29d075d) (w 0xcca76cc33d0352 0x39b41474edb9cae 0x3b7e22986269dbb 0x3b864ae866f12b1))))) (q (q (q (q (w 0xb46bf8e3103d1 0xc3c189832f0662 0x3b962bf8ed09dc7 0x3b82773c6a91289) (w 0x15ca770c6a50d42 0x3ba60c9818f00ee 0x2512775c72f1d91 0x7145714ee19dc2)) (q (w 0x1c9639287ae9ddb 0x2bee57d897911ed 0xbd2777c2430599 0x9141664ef1801a) (w 0xee2779c0ad0152 0xc9c1454ef5856e 0xf5c5e44ef7870e 0x3a4a77cc3cd0796))) (q (q (w 0x196a77dc36706de 0x2b7c5bb4efd85de 0x9844714adf867a 0x7fc5824eff8d52) (w 0x3c063548934960b 0x3602781c9850335 0x9f40564d81843e 0xa3c01a4f0584fe)) (q (w 0x1f84041884c9e0f 0x1d0a785c89f1e13 0x11cc2a14f0d8ab2 0x3c3e35289348a87) (w 0x78a305c4730c15 0x316c3d7405980b2 0x16602c828698b7 0x3c4615682b30e41)))) (q (q (q (w 0x3c4e2ae85590e95 0x1e5a786c55d1e19 0x3c5e4f38f158406 0x3c662e38ddb1c19) (w 0x3c6e49180911099 0xe2278ec167140d 0x1ad43184f1f82ce 0x30e41ef46b58d0e)) (q (w 0x8ec11f80ae9e43 0x8242db4f2388b2 0x3c9e076819a9e4b 0x16da794c21f0f2d) (w 0x35745034f2b9c06 0x3cbe2ed86969e5b 0x36d2798c5350d31 0x190a6dac5a5042a))) (q (q (w 0xabc3904f3388d2 0x10b43014f35856a 0xa3a79cc6151e6f 0x24542604f3b852a) (w 0x80c1924f3d8cba 0x3d060e383b89e7f 0xa2a7a1c2150521 0xaac3904f458406)) (q (w 0x3d1e7a08cf90562 0x3d2633583650d31 0x30d27a5c0ff0d89 0xc2c5314c35856e) (w 0x18cc603858e9e9b 0x1cf439f8a991416 0x2aee32f8aba980f 0x24ea780cf0111a9))))))) (q (q (q (q (q (q (w 0x472636c5cf18da 0x3d3e0a5814d01ba 0x66a7a8c5a51871 0x2c6a7a9c9850706) (w 0xe040cd86f706fe 0x3d567a987369637 0x167a7abc5e71a9d 0x3d6629a86731ae6)) (q (w 0x1c827adc6670d81 0xd8c53a4f5d86de 0x3d7e18986c094eb 0x2eda7b0c46d135d) (w 0x17347624f638c36 0x2a5c22783de9ecb 0x20c3f04f678c86 0x3dae1648ec49ed3))) (q (q (w 0x16da7a5c0fb1e95 0xc927b6c78303ce 0xd941db4f6f8412 0x79c0118b729ee3) (w 0x1992011c5b70b72 0x79c289871f0f56 0x16e62db86870d16 0x1c7e04680890da1)) (q (w 0x118a3d5c0d905e9 0x1b025b9c42d0b7a 0x22542dc4f738cda 0x1cac23f89c10f66) (w 0x184c32145b9863e 0x16943368f20912b 0x3dd674e884c9e43 0x3d9a7bbcc090e41)))) (q (q (q (w 0x1c7c0f94f6789ae 0x1a2c32f8c6c9ef3 0x34b2636c93f0d12 0xd7c3904d2d8b4a) (w 0x9f43014f7b86aa 0x188c2904f7d84ea 0x36b2290c6430c8a 0x36b62908623892a)) (q (w 0x3dfe16382c10e41 0x2cca7c0c3130d7d 0x19bc32d833109a2 0x107c0374b3385ca) (w 0x303a037ca571d42 0x295c7508f5b083e 0x17c420f86989f07 0x30c24ddc9bb0cea))) (q (q (w 0x3e162d28c3185ca 0x2eea790c6191e41 0x2974318854d0c12 0x295c75085030b9a) (w 0xb1c33787209f0f 0x14dc34d4f898582 0x227a7c5c3610bc2 0x1c7c14c4f8d8122)) (q (w 0x3e462f583de9f1f 0x4ee054813b0331 0x19027c9c0750331 0xae45cc45318a62) (w 0x253a7cac35b0bb6 0x142c7cbc9750d42 0x1a8434f894c9f33 0x3e7635289729f37))))) (q (q (q (q (w 0x3e867cd8f9f92a2 0x1c8c16f4fa385de 0x25d42a9894e8e47 0x3e9e04288ea9f4b) (w 0x1a22514c6ad1451 0x3ea63d983ad0d6e 0x2b3a6e7cdcf032d 0x20c4204acf8536)) (q (w 0x154c3ca8ace9f57 0x3eac041884f108a 0x3eae041885c8f2b 0x3b023cacec10f2a) (w 0x2b5401a87950a16 0x30c0b24795833a 0x1fc5ce8cf70dda 0x11e4483884f0e96))) (q (q (w 0x16ac265855d0aa6 0x1a2c344858d0b22 0x261451c899d1416 0xec439b873b0e7e) (w 0xdf463a8af9067e 0x254223cc29502e6 0x2e7467b858d0a82 0x1cfc4c28a391416)) (q (w 0x217419f83b10e6e 0xa5423c88fd1196 0xcec0b081f288f3 0x1d044e783b1173a) (w 0x29743be83a1073a 0x2044a785530b1a 0x23ec4ba88c910b6 0x11e448d89611116)))) (q (q (q (w 0x6743ca8f99052a 0x2a2c726408183ba 0x11e6350887c82c3 0x287c3cac25f0c9d) (w 0x393604180349517 0x275c54a879508f1 0x11e654a89d71516 0x3eac23c8e4d1b09)) (q (w 0x23e223cc479006a 0x11e40404a8b8d3e 0x1adc2c6447983ba 0x1dcc35bc689075a) (w 0x1bdc4c2899d0e6e 0x1cdc3d986b69d83 0x1ade396847f1416 0x2e745fecbfd0641))) (q (q (w 0x1adc3e681031f33 0x6743ea833f1d82 0x3eae28587d90fe2 0x3eb63f886a10fc5) (w 0x3eac3f7447988f2 0xc9c1c440818102 0x8046654fab8522 0xa44147821d04aa)) (q (w 0x332e7d5816902ce 0x2c9468982af12d5 0x286c1c74fab9586 0x3eac193821d0512) (w 0x16342bc86610aa6 0x1cfc4ce8a0b0d12 0xdf414a83b10e76 0x19860ce8ccb066e)))))) (q (q (q (q (q (w 0x282c34486ad0b19 0xec439d873f133a 0x67433080350536 0x3bda330c1dd066e) (w 0x3bde68e8ccb84aa 0x2400781e90669 0x3eae71f82010026 0xec44b78c830e7d)) (q (w 0xcdc77b8295055e 0x198442e8fab1c9a 0x65a330c19d0a16 0x3932641c38b04ee) (w 0x216c7128ef794aa 0x3bdc69146618cc2 0xd740968661108a 0x3eb423c808106a6))) (q (q (w 0x11e62ef8ec48103 0xeb2330c2b315a9 0x1cdc5ce858d02f2 0x1cb423f8a4b1416) (w 0x3b0435b8f989d8b 0x347c4328103067e 0xab455a4ef78a16 0x3ebe1748c7c9f33)) (q (w 0x5fc08080fd04dd 0x231c7d7814f0336 0x1df44e786f10d3e 0x15841d18c790b1a) (w 0x218c45a88211082 0x142c19f834b1182 0x1dfc463426f85f6 0x1dfe41083a31f5e)))) (q (q (q (w 0x1adc3bf8f151d91 0x20644108bf70a16 0x3bdc1378ec110c2 0x25ba137c50b1f32) (w 0x173431682950c8a 0x267439b868b0762 0x2dbc37b898508ca 0x55c4a8477f8336)) (q (w 0xcfc081877f17ef 0x3bde465883b10ba 0x9be285866104de 0x31e4330c29515a9) (w 0x11cc6304f1592ea 0x282c35c858f0d3e 0x1ce439f85ad0f86 0xa5415d83af12da))) (q (q (w 0xce456a888b1236 0xe8c2b088c90676 0x3c54282850912ea 0x2040e2826f1072) (w 0x22244a745ad833a 0x2d6439b898518c3 0x20e4464885b0b5a 0x7140ce826f12ea)) (q (w 0x2224477426f8102 0x15842c6877d139e 0x23ec41288b30a16 0x2aa2d6c84511fa) (w 0x38be24786431c5e 0x1b2e36586eb02c9 0x81c04480c10d42 0xc840cd88271036))))) (q (q (q (q (w 0x3b0435b88611d92 0x142c63a833f0206 0x206419f88608d6f 0x1ade28586b71082) (w 0x3bda375c0911265 0x1ade1be850b0d6e 0x273c5ce81510e3d 0x163419c877d0532)) (q (w 0x206e2b08c7910c2 0x10ec35c869f0bb1 0xa6436a87430f5e 0x2d6414b833b0672) (w 0x1cdc3b983af0b1e 0x318437a89850f86 0xe8c40d85090a0a 0x20e4464885b0ac2))) (q (q (w 0x246c4b0888b12ea 0x16b413780350d6e 0x9be04081c5033a 0x344a14bc6a1105d) (w 0x2c741c482ef1a8e 0xcc41c2828e8b5b 0x5840a7819b01da 0x1a7c14882110b5a)) (q (w 0x163414a877d139e 0x2a5414b856118f2 0x16b671f838682c3 0xa4c1478211055a) (w 0x142c0b08a1f04be 0x26fa0b0c9d7152a 0xe3c4c285d981da 0xebc71f87370662)))) (q (q (q (w 0xa3c1088295055a 0x1dec1d1825f0526 0x5844ba883910b6 0x1cd20b0ca9513ae) (w 0x16023d7c3eb166a 0x96c301864308ba 0x25ac3d78e3f0c2e 0x13941c48a9505de)) (q (w 0x245c36882988f5f 0xcc4177888712be 0x22404680ed01fa 0x1ebc0a78d850336) (w 0xd143be89cf0d3e 0x21842c68295053a 0xd414b856118f2 0x3bf20b0c50b02c2))) (q (q (w 0x9e41c547af8956 0xfac2c38e3e937f 0x2a541c48b35143e 0xbbc7cf4c7982c2) (w 0x66c07683311a27 0x155c2c6877d139e 0x58442e8c79029e 0x1a7c4b841618a16)) (q (w 0x6740b08f9698f3 0xbbc5454161838a 0xcc42ec83889517 0x16343be89cf1516) (w 0x23f441285610a16 0x9bc0b0884511f6 0x58604081c5033a 0x26741d686af0d11)))))))))) (q (q (q (q (w 0xcdc3be87750e82 0x17662ab858c84df 0x9be57c850b04de 0x40c7628bfd0efd) (w 0x20ec47e850b066e 0x1c7c55a88ae9517 0xe6c14a823703e6 0x26741d683b10d16)) (q (w 0x247c3be87750e82 0x1764134888f12c6 0x161c0a7877f01fa 0x232c1ae83531f56) (w 0x23f441d885d1516 0x9be19b850b04de 0x2ada2eccc611191 0x40407e843d00aa))) (q (q (w 0xe240a7819b02fe 0x163c2ec8c7905de 0x14144c286ef1416 0x1cdc39c873f0a12) (w 0x2d642b083a310c2 0x23ec4ba883910b6 0x9bc48d89611116 0x7140b08337025a)) (q (w 0x249a02ac19d0102 0x15467d4081810a 0x594376875e80ab 0x13b20b0c0c30972) (w 0xd20b2c3bf0786 0xa4401a417f84c2 0x9be14a8203050a 0x7960f280c10e45)))) (w 0x5fc142c0830fc5 0x183a21ec6a102ff 0x163c138862b0876 0x5d98d72)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(15,55497094438978851718890720393313837074),(17,59485265263592462049229243023200763914),(26,1425454),(36,7822338328240803946633),(42,623996741465653904523467628631),(44,91284893901607603404111910),(45,55497297287835200326191574136708972610),(55,76473745663680668939780273),(64,1008919572671356945),(67,9664323631),(73,193138595101796551330933850118),(81,1135039062661112010),(95,3813882065134531181969828853543102339344777250),(109,16309346334),(112,8117409665079062012051),(123,136902151168176),(140,117659959230615),(141,129757540368588),(149,1544765462205054998),(152,623993417178057513059625566343),(157,544759209185847611513826844812),(172,85768014356507),(176,282277532887434866873424109578),(178,188022327369750),(182,12483526811),(183,1013426478418354370),(191,842267148226871327),(220,702614870398582801),(240,10847144912192706764806),(241,1342104577746755594),(242,282270278373146871828672757766),(243,23757471843),(244,873790146729820294),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(256,107214464712872),(262,1139547609419415733),(263,12027736546106405347334),(274,8523413684433464967302),(275,1035927981531660455),(276,599232499111751435999570624679),(277,8486322025807343845510),(281,9003105585496331755676),(297,2434149150677748454006948261855266),(307,837765199746654346),(311,401447),(322,79170877382687),(326,8597223194668955984042),(331,10470006812),(332,122105197422654854925770786),(360,1080969475564880016),(361,1022594995413635990054074892310),(367,11289920815357093109778),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(386,29319845686869884500394006),(442,1116998273120780440),(444,1116994424628682904),(460,7084252354570109820987),(488,139104597450925),(501,100616656593031),(506,56221839824645732097507474),(509,963883583378350214),(510,1035941177416278150),(511,69520909405732027682537606),(512,1035945575865442438),(523,139104933011687),(524,136903225057464),(531,12618036865563303206934),(532,8966162581944348033224),(533,138554572824763),(537,113263389532298),(539,13245271208861257801798),(542,842267148227158047),(543,9335147005763017883852),(546,15168282794),(556,8560329705972183711912),(564,8892398124748299206850),(565,9187528014428355788994),(572,8892371088853192482961),(575,3383607),(576,1085484072456282306),(578,9298240007366338158752),(587,12618090908207934595091),(592,8265100726655300206736),(594,1080987069898670224),(595,1139543208688459806),(604,12470512453668838203410),(608,117661972979858),(609,133055269986450),(633,14564352151),(656,75264524556531677361733805),(662,1094477526070411403),(664,9187564043773922443440),(673,2312474499491967306859786487267394),(677,34349391983192909070833691958862412966622522867746),(683,138553498763357),(689,2515266406971510306941989988876316),(699,138553499295900),(700,12987016787981636993041),(707,12550774938),(721,7711671378445518160007),(723,16242229475),(724,80273610948638),(726,842273747176341672),(732,168800160878673942208292060972477625810982),(746,2271889873848535090615370251567138),(747,13282196226605859799080),(748,34714588987924344991899686616453751351082484113440),(750,111612913737874),(773,13577366650333038387277),(776,1103480874954039442),(785,1085484072456175761),(807,102815746990219),(816,12550791217),(817,4316799350066922192914),(818,13724936101522781667380),(829,1117027414004564148),(858,7627097172625338603273428251639856),(859,41874475128478059730231553970600796192),(866,14351864145614343323654),(867,4464580488031405129753),(868,14499438098204019736582),(869,1825580289944514897476308764278790),(870,14315123789751604543522),(871,2312442300355490579888528234397714),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,3449143),(876,3023169),(877,1932097572630560800),(878,3547439),(880,9150454355355390812312),(882,3449113),(883,3514649),(884,3547417),(885,1135020364116910111),(887,3416349),(888,3547421),(889,1400672816600907808),(893,34156139369264188121284678),(894,106691061284777037918363670),(895,10551929440373620023313),(896,14647165183078376472610),(897,11695686131284848214050),(898,3186987),(899,3219763),(900,102816082608267),(902,534854176828936409132123234440),(903,14647165200672710262850),(906,3350827),(907,1445681871819456550),(909,3481903),(910,106114617548960),(911,14942159963120948469778),(912,963869287847886934),(914,3055923),(915,9187577559523492823249),(916,1292563883072307222),(919,3547447),(920,106115221545129),(922,1089951383434608754),(928,3547457),(929,14942313105852063088706),(930,6494033124652764766344),(931,1080944184179867760),(932,34156139369260888915304480),(933,15052993570294320398402),(935,1121515618656944322),(936,1121523315976560841),(937,12550643851),(939,3481935),(940,1094477526137757862),(942,3187027),(944,240188176272918695816242397215),(945,1544788004676763680),(947,3514711),(950,1139543211440177346),(951,1085473625417711761),(952,702641815480746012),(956,8965991420966903046278),(957,1116972981198831736),(960,15838961803),(962,1121523315976626377),(963,2587199538700616384697763089001288994284314769),(964,3449191),(965,1400676665629884454),(968,98968060395688),(970,102816082534539),(971,12550791334),(972,70126220951343373106135234),(973,86441553801713007995387935),(974,3579060201952221806617),(977,299615645646426766220542205984),(978,1085473625417785504),(981,950361788171845811),(982,511805285337479959051515661745160391819330),(983,1099011912292032595),(984,8523350641186648252554),(986,954876934080757954),(987,837771247530205330),(991,134156727574675),(992,11806208973589243494429),(993,3416445),(994,1085489020191482032),(995,11437373169657520209951),(1000,1121515617918664857),(1006,1035943925054292115),(1019,810742502202212376),(1020,1044962121035997319),(1037,11419096710951787217634185689855802423732439605277),(1038,842270997323333770),(1039,1121502421899804825),(1044,116011027546259),(1054,8560117965864955469854),(1055,4464634531228745654297),(1065,106114617548970),(1071,121510599205058),(1072,37782510927659966457446429),(1074,819754099772031030),(1076,837749804301860922),(1078,864771402066083904),(1080,1896081970556502072),(1082,927821796849270862),(1084,14315123807345938333762),(1086,80273610948698),(1088,1008886590141939808),(1090,1950089428668399638),(1092,86441553801710807428620317),(1094,133605831188693),(1096,1135006073687965820),(1097,842273197688012846),(1098,139104395854000),(1101,16980541681),(1106,1139541012081344706),(1107,139104933011697),(1108,1099011914909532372),(1110,63169953139549035506647062),(1162,133605831123122),(1211,1121523865061171353),(1212,864786795631353905),(1213,12322934001327489499206),(1214,11806479192865622130720),(1215,309514329630138468605683433504),(1216,126453501706287),(1217,3383655),(1218,3383583),(1219,215421214094081918771614965786),(1220,1445673074652561430),(1221,9150621011627119288416),(1222,3088695),(1223,9150666047626010296409),(1224,10551947470165694996502),(1225,86447346525242053827764246),(1226,1950155949793017888),(1227,2941215),(1228,1292568830941724704),(1229,12550815771),(1230,3449209),(1231,3088705),(1232,36574286156377732283760672),(1233,3088753),(1234,9150593986187708997784),(1235,133606233923782),(1236,3383599),(1237,113813011087441),(1238,36573843403009611417452576),(1239,299615645461932312132019552281),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,13872496542763753201752),(1243,1589788262728417302),(1244,1933507),(1245,626472924366146514227314466984),(1246,9335151509363584729282),(1247,130304678666394),(1248,3481959),(1249,824256599686439062),(1250,100617260703894),(1251,9150666051479267770566),(1252,16980345005),(1253,954878033860771985),(1254,2028466291749516060052333485178886),(1255,3547423),(1256,73450729886136926427553966),(1257,11142297321521979711530),(1258,139104932823221),(1259,828762948495417479),(1260,11806425149669892284448),(1261,1080949679992873053),(1262,2482463),(1263,96719821358681035907727392),(1264,828762948696744083),(1265,123154966519841),(1266,8965991420966902775942),(1267,11437526296992653131814),(1268,9150422813659485626426),(1269,1661885444017373222),(1270,1139544311555645621),(1271,36574175493949131160223792),(1272,72846340956976084891861126),(1273,132502896615594),(1274,16174669997),(1275,837771247731761298),(1276,139104596893867),(1277,139104396050640),(1278,2028478670243140771177216585777168),(1279,1044962122311065775),(1280,1121523864993988761),(1281,1139547611231568050),(1282,34156139369260889183813712),(1283,963850593868234838),(1284,55314591967526261657600136),(1285,3514721),(1286,2892097),(1287,1445708812874547232),(1288,3514703),(1289,8929066404873380454570),(1290,138550948094010),(1291,16912957498),(1292,2064579),(1293,707150362641645626),(1294,29319845686888028321480733),(1295,1134987379708313724),(1296,1139534415615557826),(1297,1950088878576943126),(1298,1139531664957218976),(1299,15100231758),(1300,309521583258879161472656015392),(1301,2629943),(1302,19647073926779507122053142),(1303,1089973926376145066),(1304,1292563883072208918),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,9187573055923462873301),(1310,16926990841650492131721238),(1311,1292563332980850710),(1312,963870386218524806),(1313,9150548936445525671993),(1314,1040432131183337622),(1315,9150593984536427307062),(1316,29319845718421472788291606),(1317,3514655),(1318,1121530462063755417),(1319,9187573042176412975271),(1320,9150593972441799458873),(1321,869297544836251801),(1322,842274847426207917),(1323,1139547611231617208),(1324,869297544769192109),(1325,12550815883),(1326,29319845722916825407553568),(1327,102816149790886),(1328,129755929600175),(1329,132504104665263),(1330,1139547611231699122),(1331,133606502359210),(1332,127005875372207),(1333,3383631),(1334,9298280537558256320614),(1335,1139547611231748312),(1336,1121530463943147702),(1337,132504104575136),(1338,123708011618457),(1339,1035945575462789254),(1340,127005875364010),(1341,138550747488286),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,15503745190),(1345,783706608773414958),(1346,121508115734677),(1347,116560246309013),(1348,1008892084880662555),(1350,1085481871218122919),(1351,9150670557827942449320),(1352,106115154436265),(1353,102816619602090),(1354,842274297670213779),(1355,132505715417264),(1356,3481969),(1357,129753781854347),(1358,1589832797848731696),(1359,1135039063399211180),(1360,1080987070167130256),(1361,106115288604832),(1362,11806208971939372072977),(1363,6494024117452704669832),(1364,1116998273120780461),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,12550750259),(1368,12549775403),(1369,102816753819802),(1370,102816149790893),(1371,2028448957264014187361744988487686),(1372,2028404384168011861222355525255174),(1373,1693488165703065656),(1374,96768768417927),(1375,1116976274834137143),(1376,132504104665257),(1377,842273746773524627),(1378,121510196502728),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,16980476021),(1382,15167873163),(1383,96718529974000387191210001),(1384,139104396001450),(1385,1103505068840812700),(1386,12550799535),(1387,16980344949),(1388,139104597450972),(1389,864757652734271518),(1390,1117027414004408500),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,1008885487811026975),(1394,123154966773807),(1395,16979501149),(1396,130303873360042),(1397,11745444009),(1398,16979501165),(1399,106115154444457),(1400,13577943169909817737264),(1401,1080977166776803345),(1402,1693488158186602552),(1403,9335174018564219273410),(1405,8855301942176215605295),(1406,9150449786876590481433),(1407,995414828352340162),(1408,9150670557827942711496),(1409,1121520016837673154),(1410,1116998273120706712),(1411,1540340479873966102),(1412,9298280542513307254996),(1413,13872496542762007986201),(1414,31435871654542306642878486),(1415,9187577558973267247304),(1416,1121515066820534441),(1417,1121529912375042229),(1418,1035929630799093894),(1419,69519986937908557633470598),(1420,8486326530506415587462),(1421,18438295717155610491609110),(1422,102816619602074),(1423,9150454355355659141272),(1424,1085491219483205826),(1425,8539496118570289373311757392994342),(1426,1094477526070509718),(1427,1085494518957400233),(1428,11806353092076122865689),(1429,1035925232752582790),(1430,34155991763778151360233489),(1431,3023201),(1432,133603213631642),(1433,76473524203658295884832949),(1434,12550619275),(1435,12986944727638752886809),(1436,1121530462063894697),(1437,136905573990569),(1438,1400655221998616608),(1439,130307363135666),(1440,819750799357165599),(1441,13208413754460270772294),(1442,102816753819818),(1443,16107044923),(1444,995408229403074696),(1445,26599578134303431016529942),(1446,1292586425544015904),(1447,29319845722898681519357974),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,828762948898046099),(1451,134156727935186),(1452,11806479192865420607517),(1453,1121523315305275561),(1454,1085497268139204777),(1455,109412682498185),(1456,1121528813870252208),(1457,1544788004408262688),(1458,29319698144468883111936022),(1459,106115221397657),(1460,1040432681274515591),(1461,1013429226861772953),(1462,134702725243050),(1463,29319698112917294823981078),(1464,10551803340134145040406),(1465,8597223194671103729869),(1466,1099011914909311159),(1467,96718234826095207838384153),(1468,109413756493959),(1469,1121523865061089449),(1470,102816283967515),(1471,1139544312227045589),(1472,133603213631658),(1473,101167352135815),(1474,1585381974309797920),(1475,26599578080272879938953242),(1476,13577312604388260962352),(1477,1139547611097399465),(1478,13577312604388730871887),(1479,14362984545),(1480,1121528814205984976),(1481,9150666051479267909830),(1482,623996742240588306150480822446),(1483,1445722007819452472),(1484,8486331036855090659496),(1485,36574286156395326617550880),(1486,10551929453568162258970),(1487,824256049930616982),(1488,2515308503280075497729613917339700),(1489,10588976081698453446681),(1490,29319845722928921511723030),(1491,869295345343209638),(1492,950360688727310483),(1493,8523413676186859257991),(1494,1121523315976634537),(1495,1121529913046130869),(1496,70126220951341723301773506),(1497,1040455772629442695),(1498,1121530463808970968),(1499,139104933011692),(1500,1612380482799722594),(1501,1139547611231781084),(1502,36574286084320138514137113),(1503,9187577558973266985127),(1504,1121529911972389045),(1505,65288783422205408773849233),(1506,299615645461891771489036132384),(1507,1121523315305160857),(1508,9298276039463033012434),(1509,9335147005764091469994),(1510,1121530462130938039),(1511,12618090910408166268950),(1512,596758433233301074223644999712),(1513,12507189738243388162054),(1514,7121276478999942758446),(1515,1017924578943811722),(1516,10551947485558790660121),(1517,8597223194669492920498),(1518,623997044361407791259610415304),(1519,26599578134303431016529945),(1520,139104530170037),(1521,9335174029561080512725),(1522,9335174032308114620610),(1523,8117508750867732578449),(1524,29319845722916825407619104),(1525,16980541613),(1526,9298253519815964197066),(1527,12952477745),(1528,9335137996365679460546),(1529,12618009843415447429145),(1530,12655605966224877092920),(1531,1134975277898899483),(1532,34155991687204313848217632),(1533,12550619187),(1535,66498742309027761852973196),(1536,7674642764716689203340),(1537,29319845722916825340444701),(1538,936828446482432033),(1539,97025631585535377879203872),(1540,139104530301109),(1541,132505111208081),(1542,127008760471591),(1543,1139532215182966941),(1544,1044962122311344343),(1545,1085494518957662409),(1546,132504104468625),(1547,75264598474125007253782681),(1548,1121523865061171383),(1549,1094507216106086601),(1550,1121523865061171369),(1551,1135041812513890484),(1552,132506990485703),(1553,132506990485680),(1554,1085495067505336465),(1555,9298276039463368556754),(1556,1094475876803190934),(1557,133606502359242),(1558,106114214731921),(1559,1139544311555875029),(1560,1139544311555612853),(1561,846853145309220565352855535686),(1562,106114617417873),(1563,133606233923655),(1564,127008761258150),(1565,16980517084),(1566,132506990739537),(1567,8966180596343327277250),(1568,12550815917),(1569,7933054826979652026503),(1570,134702725243034),(1571,76171514204269013099806900),(1572,1661881594988331040),(1573,10551785325185745502233),(1574,1121529911972421813),(1575,139104933011682),(1576,569517707961641409315949715604),(1577,13023910282176974159889),(1578,34156139337732942207516704),(1579,16980345037),(1580,1008927826257715356),(1581,112736502093620529255030818),(1582,106115221397649),(1583,136902151168160),(1584,708176660299664045347721961501),(1585,121510599155912),(1586,127006881923177),(1587,1121529913046376658),(1588,1121529913046393045),(1589,34156139337730741036646417),(1590,7626715903111505820551145128116280),(1591,111611974123661),(1592,9150679567226287751366),(1593,1008923974476701785),(1594,12214837302),(1595,129755929501835),(1597,9150404751430072582169),(1598,102816284008602),(1599,873792346357121158),(1600,133606166577322),(1601,8117409660680814149780),(1602,4464548965583463874585),(1603,1013431425616593053),(1604,11806208973589042167833),(1605,130307363045551),(1606,133605831155925),(1607,1085495068780265647),(1608,132502896590993),(1609,12550791322),(1610,133606166700245),(1611,119311374639250),(1612,1035927981598785670),(1613,1044962122311000233),(1614,869296444452053046),(1615,133603213615274),(1616,124258639757450),(1617,106115020095641),(1618,106114483224721),(1619,12483739702),(1620,9298276039463032750258),(1621,990879889489027212),(1622,128106460790951),(1623,73450766914749556885913794),(1624,1121529913046163637),(1625,1040428282691272873),(1626,12550750355),(1627,123158188392481),(1628,96218677297201),(1629,1103514961828012178),(1630,571996609764109550677930729494),(1631,130303940485293),(1632,9150670557827942441133),(1633,873796744135131270),(1634,8966135548799832473746),(1635,1661894790738673720),(1636,3367548648892260790728930442054176270729756678),(1637,6899915550115562381485),(1638,7711671317415843995695),(1639,684600475714592801),(1640,67707557569739948162424879),(1641,69823804979450584575099014),(1642,65289336892081614470955143),(1643,1067476271821914268),(1644,1139544861177446556),(1645,279794095952418218034696757270),(1646,132504104665261),(1647,1445686270402904102),(1648,8486511180284925698087),(1649,1121528813870399654),(1650,139102986543277),(1651,9335174031210079281335),(1652,1121528814205796553),(1653,13825851536),(1654,13825605679),(1655,7674773372952831393839),(1656,16913121358),(1657,16913399920),(1658,123151745409071),(1659,12617969311018801094687),(1660,106115020071065),(1661,16913268832),(1662,138552290271310),(1663,138550679658550),(1664,16912924726),(1665,16913317990),(1666,1914091971288039472),(1667,12987070831177165439005),(1668,132506319167658),(1669,16913006656),(1670,911186135677808726171221499951),(1671,113262583087151),(1672,8929021365024385925136),(1673,1135009922716950652),(1674,106114953126063),(1675,73147133340642768407642226),(1676,58640023505268317957251218),(1677,837768498281513018),(1678,810744701695393960),(1679,98967590600734),(1680,139104865894573),(1681,864790096045736000),(1682,76171477315281164759933111),(1683,36574286124867380446691360),(1684,1116998273120755879),(1685,8523328098446211088519),(1686,8966158068998334627974),(1687,133606166544550),(1688,8486466149785069477952),(1689,133606233923750),(1690,101716571013289),(1691,1860043827621675046),(1692,121510397894802),(1693,9003105604190109843602),(1694,65289410570967669760229511),(1695,11745468582),(1696,9335169526511208620205),(1697,139103389049005),(1698,139103388950701),(1700,101716638163113),(1701,1134992874514653275),(1702,1116976276981891161),(1703,8892375602350840627376),(1704,36574175471427282584936465),(1705,8264979100320718872634),(1706,139104396050608),(1707,138548934877277),(1708,284755528881373903497283764246),(1709,869297544567840928),(1710,96768768680071),(1711,7674638261117061898385),(1712,1017926778034184330),(1713,124258371461295),(1714,102816082485383),(1715,102816753770665),(1716,1121502421899878560),(1717,123709286932626),(1718,36574175493945280184918033),(1719,127005405601927),(1720,19647258430258388293517350),(1721,1013426478418247825),(1722,1067481219825541326),(1723,96768768532615),(1724,1139540462124204226),(1725,95119232442398),(1726,132506319184045),(1727,134702725243019),(1728,1067480117562171565),(1729,12987016787981905813536),(1730,1024030),(1731,2064414),(1732,123709890822174),(1733,13577348635934797389872),(1734,111225640025577860217970735),(1735,1085466478122246174),(1736,134705611301043),(1737,65289410570967669760229521),(1738,626464154967882281909660024864),(1739,1982494),(1740,1121528814205984944),(1741,483358),(1742,1523742),(1743,139104932954293),(1744,139104932995253),(1745,1139547611097038878),(1746,136902151110825),(1747,977399328988913830),(1748,139104395952333),(1749,16240828446),(1750,75264524556523979572355217),(1751,68725987057694),(1752,133606166700233),(1753,1117015867252736089),(1754,1121529913381609641),(1755,12482994206),(1756,136902150955161),(1757,869295345208991904),(1758,16912179230),(1759,127008761045161),(1760,7896161342680993431751),(1761,869295345141883040),(1762,1080981022584717456),(1763,106115221545133),(1764,8929061902373466046630),(1765,11812593837),(1766,11812593803),(1767,586850075887736166076705276042),(1768,76472675432724834878128272),(1769,1085473625149415454),(1770,132506252353583),(1771,1121502422503882782),(1772,15503081502),(1773,15637799081),(1774,136904298733721),(1775,102816485163155),(1776,7158178969947227742342),(1777,136902150979737),(1778,134702725243055),(1779,918845935957803149),(1780,9187582042779671871669),(1781,7121262966551994310710),(1782,900812294585450633),(1783,65288783476248604570755208),(1784,16617053857906804222925970538349346822),(1785,616555801939071663091001532552),(1786,614088687900872197106937569428),(1787,1008925627905581208),(1788,1002761658176755697778466242579),(1789,106115154485424),(1790,9298086833846011830353),(1791,1121496924677357718),(1792,13208337187767973437478),(1793,11812593703),(1794,114912791191690),(1795,9298194954321929101383),(1796,74962293209700666021634215),(1797,75264635363083714307678358),(1798,9150666051479267508390),(1799,7121168354119737008158),(1800,9298276032309361516649),(1801,1099011914909589718),(1802,7674638263316085186705),(1803,1062973769357050028),(1804,8966180596340978229422),(1805,108205650081569638412247138),(1806,8265069165717538734161),(1807,1135039062660710570),(1808,9150675058121249792105),(1809,7158147444751044247686),(1810,1116991675178483832),(1811,103372086810106440578695190),(1812,132503701938349),(1813,85772310077578),(1814,1049431082355728518),(1815,596749667340746968414477697160),(1816,102816283811987),(1817,968375087236792473),(1818,8892344050212528251041),(1819,139104395952301),(1820,130304678707373),(1821,76171477310752275358351477),(1822,124806650757288),(1823,842273747646120104),(1824,58639543853887556504600710),(1825,136902151102633),(1826,111612980969628),(1827,13872496542763753201720),(1828,58640023505268317822992530),(1829,123615100178952994481725446),(1830,11677196305),(1831,1089995916675768490),(1832,56524034381556543437242513),(1833,7121285486199533084817),(1834,1094477526137757831),(1835,6899911046515666509959),(1836,18777373889419200718953653516160606242),(1837,100617126535303),(1838,1139547061408858292),(1839,1139547057717436589),(1840,1139547609755197624),(1841,936862535504175239),(1842,9298262511619103187123),(1843,15100674095),(1844,828762948696760467),(1845,124256693625002),(1846,1135039062660751530),(1847,648580472037040158),(1848,100617126535337),(1849,968375087236792467),(1850,1040432681274720431),(1851,8523238036351483216022),(1852,69823804974949733793865862),(1853,623997044361371742119478616244),(1854,927798153926205470),(1855,1013416031379914905),(1856,1013416030842986649),(1857,8375664084311025746090),(1858,1121521114201645228),(1859,616567892008974100318041473176),(1860,824254950418882710),(1861,102816082665619),(1862,7158147443101709697162),(1863,76171477315255875388407976),(1864,14429143118),(1865,927840490828922958),(1866,8486430115490425069607),(1867,139104932995265),(1868,85765866643483),(1869,75264524642109965081100456),(1870,963870386016215063),(1871,1139543208956887208),(1872,1139547611231748280),(1873,1089973374204067974),(1874,927847636916215855),(1875,8264843986837359870045),(1876,1008905284121591904),(1877,66498447125093785481150608),(1878,113255737712657),(1879,13825163281),(1880,6862891406993494630427),(1881,963872585039691799),(1882,1008885483583037465),(1883,54408008319304680359378960),(1884,1089970077414260850),(1885,102258474082321),(1886,9664413743),(1887,9150620988537844391975),(1889,136349106503727),(1890,51675705947773902220299130318660821021),(1891,13087752347),(1892,11437373169657520111647),(1893,97318524502185),(1894,12550791337),(1895,102816619552903),(1896,1008919572671488031),(1897,133603213631661),(1898,123159127523375),(1899,11806425149670160719904),(1900,11806208974138932191257),(1901,6899911046515666370695),(1902,1135039062660735146),(1903,1135039063398908045),(1904,134705208270944),(1905,1103488573884522677),(1906,1008924520473813023),(1907,15033172027),(1908,623989487467870227298170077329),(1909,15975272211790069809183),(1910,67705786457160228838694943),(1911,8855301948225745174700),(1912,837769598330101899),(1913,594274090083935937877033230476),(1914,106114617442449),(1916,138555110088899),(1917,9187406391946964574286),(1918,1099011913835569335),(1919,1116988926331912283),(1920,14362820694),(1921,1860004240370647062),(1922,1067467472507240593),(1923,11812552750),(1924,117657408553007),(1925,117659422294102),(1926,122408351372412926619615298),(1927,14362239062),(1928,7896017208799139078230),(1929,123315045737123898500644930),(1931,93698650890613788017877042),(1932,9150666051479267565734),(1933,117661569302575),(1934,64684431138816591129526358),(1935,102816283861139),(1936,76473598089726430063116454),(1937,4706091024657320857554778139656337),(1938,13208337187768711438383),(1939,1288112508703596570),(1940,127006143865007),(1941,13208661486524703760482),(1942,64684025391519459930357846),(1943,1121530463808970936),(1944,1121530462734844057),(1945,72846377854967832542462128),(1946,8892294512816187367510),(1947,129756265291946),(1948,132505044361386),(1949,11745443889),(1950,1094498968627724434),(1951,1396207697397170198),(1952,106114684526745),(1953,127005405601961),(1954,96768768688167),(1955,7896075754493575372886),(1956,1121529912375124149),(1957,117570471175457090184601610),(1958,1085473625216540847),(1959,4381530368342877992108297727049862),(1960,133606166569126),(1961,15237276345301798739990),(1962,11843075435739241242646),(1963,75264524615080672010715312),(1964,5132066197918445213763341976281233),(1965,139104933011676),(1966,75263528310739112467570774),(1967,139102986379445),(1968,299615645461932311582263738393),(1969,139104933011629),(1970,1085481321462112361),(1971,8892326058356624605360),(1972,963849490866233375),(1973,1085495067438227601),(1974,14906581562903059292198),(1975,11437445226701466755094),(1976,136902151151776),(1977,139104530170069),(1978,963870386016665623),(1979,76473524271212289489961046),(1980,2028404384168122559704495900844050),(1981,9187442420744721891414),(1982,13557440685),(1983,8892294512816187121750),(1984,139104060121269),(1985,9335174031207931773085),(1986,1139544311891157173),(1987,500937685993909801965683738732813122666528),(1988,626471715551056920128569614422),(1989,1121523314298642585),(1990,963865983540912159),(1991,2028404388097315963414624241704978),(1992,8892380098803105546409),(1993,8117346603139205333137),(1994,616566985941803192001534238888),(1995,16913465464),(1996,102816082665617),(1997,1982589),(1998,138554706460763),(1999,16913416316),(2000,2064626),(2001,138551015956659),(2002,1135043453593067613),(2003,927847080649809937),(2004,8357145076113027251948350610014240),(2005,6899906541266771706006),(2006,16912613392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088304,get4 s2088304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2307c5e90c89 0x1e4421e828515d6 0xa1401a462b8d42 0x1a840bf838a8d73) (w 0x28e458384628ddb 0x1bb2391c3af0e6e 0x5fc1c346ed838a 0xa5414d8f068e73)) (q (w 0x141423a874a8eff 0x1acc2c6858f0a12 0x9a436a877f075e 0xc8431582310672) (w 0x1ce416b8385064a 0x1a843f1894710f6 0x26143b987370dae 0x2e7437b8a3302ca))) (q (q (w 0xec2118c103029e 0x1ce2152c33b054a 0x1a8434f894d05d2 0x31d40e2819d0462) (w 0x2e72118cd850dda 0xe9223ac1030e52 0x17a470f462b8e06 0x1bb634c869b0ca2)) (q (w 0x1634381c53f1695 0xba43c886ed0a06 0x18ac13486a512e6 0x11d43bf8339075e) (w 0x258c1be82d7070a 0xa943b98103111e 0x53c5ce89850e6e 0x98472646ed9196)))) (q (q (q (w 0x1bb637683870e53 0xeb415082ff0c55 0x1bb419b84750762 0x25444c28737054a) (w 0x6741be814f173a 0x1fc4447896302e6 0xa86465885d038a 0x7143f887290715)) (q (w 0x15411882a110ba 0xa8604289328463 0x2a5443e89d70d71 0x7140b483610d42) (w 0x9046418e3e854b 0x1a5c09781370666 0x2209bc3610d32 0x65a376c3eb1906))) (q (q (w 0xa123bfc38b00be 0x1dfc0f64a8b8d42 0x39941eb80e50dda 0xd8454a82e1026e) (w 0x8c402a82a50712 0x39547ce42a59b0a 0x2a540b48a1f12a2 0x1dfc50f4af986c2)) (q (w 0x4dc73280e50dda 0xe241b08a9505c2 0x15411882a515f2 0x5243348a86826f) (w 0x169422242318d32 0x1bb630e8602854b 0x5aa3bfc2ad051d 0x3dbc01a4af981aa))))) (q (q (q (q (w 0x1bdc64c89490dae 0x22f40818b9d1902 0x1416b819d0d42 0x16f47364b0785ee) (w 0xffc23180ab1e5e 0x14dc09f87d10906 0x2c1c18786990d2e 0x44032805d0b02)) (q (w 0xe1406a8af9000a 0x4dc0ee814f09ca 0x140c0a4413f80aa 0xd4009881b008a) (w 0x21ec483826104b6 0x1a8441788bd128e 0x18c0b580cf0192 0x2c1e048803495f3))) (q (q (w 0x14c25fec3e71591 0x2be41c34c798bd2 0x313406b8c9695f3 0x13945b686991f36) (w 0x35c6268f9a9907 0x2be4641806302d6 0x77402a819d027e 0x10d44e6413f826e)) (q (w 0x105410384ed07be 0x1c24231803507c2 0x80c00880530cd2 0xc94722816b05ee) (w 0xb5c1c280d5061e 0x324022814880a7 0x96c0b58891019e 0x1a64335838700c6)))) (q (q (q (w 0x1a6434d80531f3a 0x163423285030a12 0x155c2c08951060a 0x40c447896309ca) (w 0x1dcc37b8a330dae 0x53c4658b9d130a 0x1a34017823080a7 0x81e32885c70b96)) (q (w 0x1540ce813f00a5 0xa5a09fc13703ba 0x2e744c2873716b2 0x25a2118c14f18ea) (w 0xa74104896f1b32 0xe1c12a8279006a 0x1cdc76483b1052a 0x1bdc4c282d70dae))) (q (q (w 0x232c4488b9d08ea 0xcdc1b3836f0462 0x53c02a819d027e 0xeba09fcd87026e) (w 0x20bc4a383a30bb2 0x141434c865f0d42 0x5942c685030a12 0x1f0c51987370ee6)) (q (w 0x2e7437a86f7130a 0x2e92118c5570206 0x313434c84ab0a06 0x10d41ef45d98cd6) (w 0x1a6c43c86690bda 0x140c28485050d32 0xe2c13080351036 0x1b440f982690f22)))))) (q (q (q (q (q (w 0x6419d83390d8a 0x54443e8ae10016 0x241c59a83a302a6 0x1a84417894710f6) (w 0x17641c482d705e6 0x3e6c11885570206 0x4dc09f819d0463 0x195453847c380aa)) (q (w 0x1f0c63a4af98ca6 0x2d662c387908f87 0xd9c1b78ba58712 0x1f0e09f80550f86) (w 0x361263ac7d10d31 0x158441747c38f86 0x2fdc23a4c839a96 0xd4104896897ef))) (q (q (w 0x80c01c8261040e 0x1a641928a1f0716 0x2cd428182d705e6 0x1b5c3b9858d0712) (w 0x1a9437b898512e6 0x2544081883b1112 0xb5c5fb42078aae 0x77410383370712)) (q (w 0x1f0c465883b033a 0x217402a8137027e 0x18c5c0413f8f86 0x2a540b5894d0f87) (w 0x2fde34f86a106c2 0x1a7c5fb8b311299 0x18c50f4bf78d42 0x2a5419883870216)))) (q (q (q (w 0x2fdc6898bf706c2 0x351e12d86ec9a27 0x2fdc6898b311f3d 0x15602a8137027e) (w 0x342a09bc3670bb1 0x1b5c79f405580aa 0x2060408850827f 0x324202ac05519f5)) (q (w 0x20c3f54bf784c2 0x1c2409f86f69923 0x53c06a816b0336 0x390c3c8413f85ae) (w 0x19442e34d1385d2 0x25bc4b48a6d1e5e 0x142c5a688889b0b 0x3bde4b688351d83))) (q (q (w 0x3c1e44480830f95 0x3c563e580851055 0x31e2150c2a10fe1 0x3b044a84c79858a) (w 0x3b064ba883b1196 0x25347268dc71a25 0xdb4350869f0fc6 0xd46be87909a27)) (q (w 0x1a6410485e90ca2 0x80c2818d8512ee 0x11ec192858d12de 0xc1417486d70ee6) (w 0x55c4b986f7130a 0x254408186a51112 0x344c41d88cb0fe2 0x344e16b836d0aae))))) (q (q (q (q (w 0x2bcc3ef846d0fd5 0x3616130838695e7 0x1ce60e886a10e71 0x22444b782c50c1d) (w 0xc142ec846508f6 0x40c352815712e6 0x20ec46587f112a2 0x344c52c85570e72)) (q (w 0xdb40ce81c703a2 0x2e740bf8b7c8e73 0x1ce639c8d8682ff 0xd4130813f0715) (w 0x1a8445e82850206 0x142c5a6413f833a 0x4fc4a788bd02fe 0x6742ab8ec10d42))) (q (q (w 0x7440e387391b0e 0x5fe13a838a827f 0x35fc0074739876a 0x24bc04287ec96fb) (w 0x1547d1813e9a27 0x287c34f87349aff 0x2f34527824116fa 0x2964097810b12ee)) (q (w 0x2a546bf8331065e 0x2df602a813f06b2 0x14b42c6814f136d 0x1a844a7887d0a16) (w 0xcc407685571f42 0x55c5a749b79f46 0x25d44a8850b1aff 0x42c2ab89b71076)))) (q (q (q (w 0x2df47d1833101da 0xd6454a81c7033a 0x31fa4dbc055027e 0xcc41c483870216) (w 0x2a544db884914f6 0x33ec02a813f06b2 0x10f439487f080ab 0x1540ee81830716)) (q (w 0x10f6048892e827f 0x15da394c0911261 0x361c02a813f038a 0x26de0c18388827f) (w 0x15da5bec0830fdd 0x15602a813f038e 0x17fa09fc7371549 0xcc3bc4c7f88a6))) (q (q (w 0x3dbe35088089e7f 0x135c7cec41f0a75 0x1a6a7cfc6990d2e 0x3cbc4a44fa38a76) (w 0xb1c3224faf9296 0x1fd27d8c48f0bd2 0x127c0554fb38122 0x2afc63d87fa9f6b)) (q (w 0x2afc57e87fe98f7 0x2bf643d86ca957f 0x139474e80f90fe9 0x202435088169f6f) (w 0x3eee12d8d089f73 0x20127dec0c30d95 0x24442e4fbf8122 0x39c27e1c9331f83))))))) (q (q (q (q (q (q (w 0x2e7c1484fc58566 0x3c7464b9f8422 0x3d6c17b4e8d8402 0x3f1e0b3818313aa) (w 0x1fb27e4cebd0069 0x1e441b78a570106 0x3f2e01a86a504b6 0x3f3633a83670d31)) (q (w 0x2764462847510ad 0x11942c7877d0e82 0x1e441e8827d0156 0x2cec2a68337027a) (w 0x3d6c52b8bb700ba 0xbdc0ee816b0cce 0x6740a780d51f8e 0x3f3e02a8fcd05ae))) (q (q (w 0x1ea7e5cfcd1f95 0x3406e81970c32 0x3d6c36182f704f2 0xdbc2f6883c9fa3) (w 0x3f4e12d8790907b 0x3f2c4248c0f107a 0x7141c58fc91fa2 0x52241ec5031f9a)) (q (w 0x19cc17b8a8701a2 0x1141b78b3b14ae 0x20c3ec4fc99f9a 0x20f67e3883c9fab) (w 0x22cc52b833708e9 0x3547e782f7108a 0x7747e48b59029e 0xb5c01a819d107a)))) (q (q (q (w 0x20f628180551f9a 0x1a945acc417118d 0x199c66c4fd7917a 0x3f6e35288591fb3) (w 0xf847eb8b87109e 0x1f4424183ff08c6 0x14dc29780050022 0x3f3c0b581dd1c8a)) (q (w 0x53c1c280d51f8e 0xe2a7e3c055033a 0x199c4544fcb9f96 0xf3400a82f71f9f) (w 0x3f5e2bf8fd1181e 0xf1c11286130be1 0x303c34b83cd0016 0x7f44ea8d9f0cea))) (q (q (w 0x14dc29781411fae 0x7141c582851f96 0x3f243c84fcb806a 0xe6c7bc4fc99f9a) (w 0x120c2168723073e 0xbdc00a80b30fa2 0x8b47d8894b053a 0x21ec4a380350f22)) (q (w 0x1c8e45e8103120e 0x3f764ea8cd71b3d 0x3f242978fd90e46 0x1c8e417838b04b6) (w 0x231a7efc25b1f91 0x273c35288371112 0x1b0c2a6858d0efa 0xbdc00a87d10c32))))) (q (q (q (q (w 0x3f7c2978fd91fba 0x3f7602a819d0716 0xf343e886191e6d 0x14bc2bf86671152) (w 0x7747ee87229e6f 0x3f1c02a819d1f96 0x3f4a7e5c035107a 0x2a9419b869b0bda)) (q (w 0x303c2c6877d0e82 0xd47e68fd10a9a 0x27547eb4fd18716 0x3f4429b852f181e) (w 0x6740e2838b0f9a 0x1a9442c4fd19092 0x3f5e2978fda9fa7 0x774427838b1fbe))) (q (q (w 0xd47e38fcb1fa2 0x3f527e3c83d00aa 0x15545a64fcb838a 0x3f2c4128b4d9112) (w 0x67442288b311de 0x20f601a883d1f8e 0xbdc13480b31ef1 0x254c7e68fc914ae)) (q (w 0x389a4a9c90b10fe 0x254c281852f1fb2 0xcdc19c833b1466 0x2a2444484750dee) (w 0x40c77681dd1062 0x21444788945117e 0x15fc0ce82d7107a 0x290241ec055006a)))) (q (q (q (w 0x9341ef81490016 0xdbc2bf869b0bda 0x12a41e3846292a7 0x17ec4a985370fa2) (w 0x19cc74686130c32 0x1b0c360818104f2 0x26dc1c4838713aa 0xdbc0a44a89838a)) (q (w 0x96c7464e27808a 0x5ac06780c91c4e 0x3f341c4838714b6 0x38f27e3c5031ef3) (w 0x199c5328fcb9676 0x4c007816a9fa3 0x17fc1e487b49fb7 0x3f7e35288f89fbb))) (q (q (w 0x22f47f0c6a5118d 0x16343be89cf173a 0x3f8e30c86c30a9a 0x40c5ce8a35179d) (w 0x3f8c4a288bf12b2 0x3de429787d11fb2 0x296c0b58015029e 0x3f5c7bc4fe38712)) (q (w 0x25627bccfe3109e 0x3f1c7bc4fd78d4a 0x15441e8a8903ba 0x60c4e4483d833a) (w 0x1cd27bcc25b0716 0xfac7f1c6a50ea6 0x2a5435c8f791c7e 0x365c1b082ef038a)))))) (q (q (q (q (q (w 0x3de641e805505de 0x1a6c13c82410401 0x4bc4ea86c303d6 0x2e0c4db838714b6) (w 0x1547bc8331065e 0x3de641e8361152a 0x96c30d8e450c05 0x99430c86029fcb)) (q (w 0x21f400883df085a 0x3f9471f83eb0bda 0x1a6c34c8673152a 0x444524fe786c2) (w 0x1a9439a8fe99fba 0xfac5ad85ed0b4e 0x2a547f38fe51c7e 0x1a64339869b05de))) (q (q (w 0x21f27f5c3610a06 0x39dc72b85a71fd2 0x14bc19982ef1fca 0x2a547f3812f0a6e) (w 0x3a9c6ac4fe986c2 0x18641ef80110e6a 0x17b42d380ed1fba 0x2a541f58b5b1c4e)) (q (w 0x19cc543869b05de 0x38fa753c3610d32 0x1cd2753cea71fca 0x1f440088fed8d4a) (w 0x395c2d38fdd0c32 0x14dc1778a951cee 0xd841998ea70a5e 0x674753812f1fca)))) (q (q (q (w 0x3fac7f48fd700aa 0xbbc7bc81dd00aa 0x296c40e4ea7907a 0x2a547bc8ea7103b) (w 0x3da241ec83d06c2 0x250a753c035038a 0x3fa649a8f798d42 0x3d2c43c4fef8afe)) (q (w 0x3fce2978fd89fe3 0x1a9449f8ff594ae 0x18c27fbc57f126a 0x3f947e44ff98db2) (w 0x24fa0a0cff70282 0x5041778ff78d4a 0x24d475381dd1fde 0x5062bf883d109a))) (q (q (w 0x3a9e2bf883d1fd1 0x16341048d370ee5 0x168428185cd1276 0x299452b8ea1082e) (w 0x22ec01a86a5127e 0x3fbe2bf89350aaa 0xd9c1b78c410e41 0x674544882d1fde)) (q (w 0x281a544c57f126e 0x2a545c18fef94b6 0x5047538a8906c2 0x20ba0a0c57f107a) (w 0xc841428ec5038a 0x23bc285833f0206 0x674427894f117a 0xc842a286f2907b))))) (q (q (q (q (w 0x40c285833f08ea 0x6745a08b7d0de7 0xd47ea82d7006a 0x1a24573858c9513) (w 0x1cec39f899d1416 0x142c19f8acf15cf 0x2114420885b0f9a 0x1540ce81c51512)) (q (w 0xd40a082d7107a 0xfdc3bc8c809513 0x3afc2d285cb08c2 0x1bdc36b83250406) (w 0x25c448e883918c2 0xb5c08186a50de6 0x3a9e1cf81f296fb 0x3f561d7834b068a))) (q (q (w 0x1e427fdc29d13b2 0x123c44a82c1058e 0x231c1748ffb118a 0x66c07e871f0d4a) (w 0x16343be8741139e 0x2324410855502ae 0x230443188b5148e 0x2d325bec57f16fa)) (q (w 0x20944598ffd8a16 0x2df65be8fff91f6 0x1a2c14a8f6510ad 0x1d044ce83b113b2) (w 0x15542c6877d0eea 0x216c40c850b067e 0x7745be88451082 0xd40ce883d1512)))) (q (q (q (w 0x20f616b80550282 0x1faa544c61312d9 0xfac00450018c26 0x365c35c8fe31a42) (w 0x1d0c7fd5003838a 0x11cc23b84af0e6e 0x66c5b78b4b130a 0x53c2d38e7701da)) (q (w 0x994218838b0c0e 0x252c1ae83eb10fa 0xbb469086131c7e 0x2534483887b128e) (w 0x6744a7850b05de 0x10c43015005806a 0x20bc8028e5ca00f 0x25c2802c2ef05c2))) (q (q (w 0x3c9c73b50098d4a 0x181c3be85a7139e 0x55c13284310b1a 0x3c9e41b87350aaa) (w 0x38fc1ae83eb0d4a 0x402428582ed1a42 0x1540ce900505de 0x3f7e7ef88eea00b)) (q (w 0xbb41709003200a 0x50402a883d05de 0x20f641e82ef1b2e 0x1f8c4a5850b18d5) (w 0x25aa801c609129e 0x142c35287ed18d6 0x400c304900918d7 0x184c2fc8afb1e7a)))))))) (q (q (q (q (q (q (q (w 0x1b0c1c4838702ce 0x15fc0ce81c5136e 0x123c5e85003806a 0x23142aa8ef6a00b) (w 0x1c1124ef7906a 0x16946158f3d08c2 0x3bdc42b500b8afe 0x1a2418081e4a01b)) (q (w 0x2244c2899d173a 0xcfc4ec87370e76 0x1d0413783b0a01f 0x1a2c1f08c64a023) (w 0x40443b487bd09d6 0x3b2410182091292 0x40c285833f1d8a 0x253c45e88ef105e))) (q (q (w 0xe7c36a4c65909e 0xebc19d83390e96 0x3b1614e89d908e6 0x38942db85a113d9) (w 0xb0416389671d7e 0x27ec44a900b0b9a 0x1414762900d1512 0x1dcc232858d0a12)) (q (w 0x261418287890e6e 0x31842aa81570dee 0x216c41c90090206 0x246c4b0888b1192) (w 0x5948074967806a 0x1cdc379808d1472 0x40c19f850b13b2 0x1bcc309900c8de7)))) (q (q (q (w 0x1c7c7fd4c618d4a 0x184c0cd88c501fa 0x16343be8741139e 0x22d4410855502ae) (w 0x142c63088c110c6 0x1a94379883498c3 0x142c19f8b4d200a 0x3a9e75383aea01f)) (q (w 0x225480282951fa9 0x1c7c7fd900d091e 0x1d044e7819b01fa 0x15540ab858d0efa) (w 0x230443188b51042 0x31862858c61201e 0x1a2c14a8f652019 0x1d044ce83b113b2))) (q (q (w 0x15542c6877d0eea 0x31844208819067e 0xd41be89670a16 0x259c7ff884492cf) (w 0x67480181dd18ca 0x20f402a8141006a 0x213c0e286b898c3 0x2e0c52d887c8d73)) (q (w 0xd4c7d54f65952a 0x3d940968fd586ba 0x9948034fff9c72 0x9444d48286a007) (w 0xa744ec83870e6e 0x401419a894b0406 0x3ffc7b28337025a 0x23bc28586b903ba))))) (q (q (q (q (w 0x50401a819d129e 0x3b0a35ccc61107a 0x2bec79e860918d6 0x1b0c0b386130bf2) (w 0x7144db8389070e 0x197257dc035033a 0x296c0b580d70bf2 0x4024635c389070e)) (q (w 0x3b8e77186be9d87 0x5ac746835d1529 0x400c1c483871da6 0x24747618ee32012) (w 0x3d967ea83309d87 0x1dc26bfc5551afd 0x16a27eacd7f14b6 0x42c0838fd514b6))) (q (q (w 0x142c71c8f6501da 0x42c08387709fab 0x153469347719eca 0x3ffe35f86c30cbe) (w 0x1dc46bf80ed1ec9 0x1dc628590031fca 0x401e085810703e9 0x400c7f28f651a3e)) (q (w 0x3f543b888491dc6 0x1ae457d819d1d86 0x5042bf883d18c2 0x334444a46b980aa) (w 0x27641d88957052a 0x20c444489850e6e 0x294404187e5038a 0x1dc6478819d117e)))) (q (q (q (w 0x3f5a41eceed0069 0x220257dc94505de 0x3d94085810714b6 0x401c7544c619c72) (w 0x3b8c8018fe51eca 0x1dc441e8afb18c2 0x1ae44868851128a 0x1ae60a0803500aa)) (q (w 0x2a644f38c0d0c61 0x1cdc39e85a508fe 0xa743d189d91276 0x1dc63048613127a) (w 0x144c28b8473156d 0x16342c7808901f6 0x1cfc4c28a0b0336 0x55c2aa89d90e6e))) (q (q (w 0x24f47bf8e2e907b 0x400c4f28019107a 0xba43c880450ee2 0x21dc49c890305ae) (w 0x20b44268935120a 0x3c0a57dcfe50afe 0x276441e873701fe 0x15d461d40ff82ae)) (q (w 0x123c58083d907b6 0x31ac80580ff127a 0x20b4352893f15f6 0x22ec5218f09038a) (w 0x21dc49c8903033a 0x21347bc894111da 0x50435c8937126a 0x3c220a0c57f006a)))))) (q (q (q (q (q (w 0x20f62bf80350d72 0x15fc08581071fdd 0x9d45a4857495f7 0x4f43618b810cda) (w 0xcc471c813d8466 0x24fc1778afb1eca 0x50441e81c50d4a 0x15fc35c89351ef2)) (q (w 0x7fc13c8a128283 0x17a416386408467 0x20f60488e928d73 0x284e71e8e8d0c01) (w 0x139457dc1410b01 0xf3430c87d09693 0x1e4459d852f1152 0x252a606c66705d2))) (q (q (w 0x24ba630c96b0d4a 0x38be4928c6b8d4a 0x2762761c6a50fd9 0x3bb614e846d180e) (w 0x216a7eac09110ad 0xa745c44fd78122 0x3fbe0f4832e9713 0x3b6a803c009001e)) (q (w 0x160276dc3610216 0x26fc72e500b89ca 0x40361c4879105de 0x403e2d4809110e9) (w 0x360a809c1fb2019 0x2e325c4cb89165e 0x3aa597cd83165e 0x360a80ac0c909c2)))) (q (q (q (w 0x3a4280bc46d153a 0x1944303501999fa 0xe1c65a8e4505ee 0x25bc2a9894aa037) (w 0x1fc42a987e2a03b 0x408614e9016a03f 0x2172811c4e1150d 0x2446c34daf9b5e)) (q (w 0x20d40ab894aa04b 0x360c50689d8a04f 0x40a68129018941b 0xff4280502b9e36) (w 0x3d761b38f5c87fb 0xd45a481412055 0xd40a08ceca057 0x40be4a38562a05b))) (q (q (w 0x3a42818c2331c71 0x16f4587503398d6 0x223425d850107a2 0x1a547ec8f5b07b6) (w 0x295c0968efb0cce 0x40d629481c52066 0x186c12d901b0d7d 0x4240648e26a037)) (q (w 0xe1c1c4816b1d1a 0x14a47e68fc914b6 0x153481886c28213 0x280452b85cd2042) (w 0x28062948eed066e 0x389e32184950ae9 0xf4431082c10ce6 0x280468750319c6e))))) (q (q (q (q (w 0x42608490311faa 0x28067468fdb071d 0x67478d81092069 0x1d2a084ced5038a) (w 0xd281ac55f0ab6 0x125444a4f1b9e36 0x406c5098575058e 0x1b0c35f866f09ba)) (q (w 0x24b40e290330c26 0x24a4415833f01fe 0x23ac49888ff10e6 0x3a44493884b1172) (w 0x389a80dc1c5033a 0xf443108e3709ba 0x1afc24a8ad29c4f 0x40ce30988950d86))) (q (q (w 0x2192713c2c11c4d 0x40de35f82c70cde 0x40cc35f866f1b1d 0x213c35288590c26) (w 0x1d2c1cd86d4a067 0x40cc42b5039875a 0x210442d833f1dda 0xd46878035160e)) (q (w 0x42478d901b19ea 0xd4815902d038a 0x4265a48141033a 0x3d925a4c54d0b1d) (w 0x4f47b24cf59c72 0x24bc1778e3319ea 0x7140878e910d4a 0x3bb47138fd4827b)))) (q (q (q (w 0xbbc7198f65066e 0x2a341994cf5821e 0x3d92546c35d058e 0x33d47e94e279c7e) (w 0x4f45838851109e 0xd40a0819d2052 0x40b40e2810915f6 0x4260a080351a1e)) (q (w 0x1f5a09ec6a91429 0xd40a0c0830d52 0x42457dc035050a 0x254267ac1091b3a) (w 0x285c776c6a90d46 0x123c3098b90942f 0x406e24789fa9e37 0x3c962d085cd1e49))) (q (q (w 0x313c3c4869511ba 0x1bdc2818667082e 0x1a944448b4d11c2 0x40a645888d71046) (w 0xa7466688951295 0x1cdc1d78ccd852a 0x40c1ca8b71130a 0x40a435488bd105e)) (q (w 0x1aa446c5029806a 0x285c814902b928a 0x7146ce90299e02 0x40b6084819d19ea) (w 0x1602819c6a90fc5 0x244421502da05a 0x24ca81ec8d32077 0x3c94495503f8d46))))))) (q (q (q (q (q (q (w 0x105c62783370d2e 0x1cdc49783ad0cce 0x1bdc4c286a70f12 0x244415839516e2) (w 0x129c6d14f258206 0x410614a829d10ae 0x313c42a85a117f9 0x1cdc42c8983082e)) (q (w 0xe5482083af0d4e 0x2ff679288191096 0x208a792c0830fad 0x410635488e31ffa) (w 0x410e815803518ca 0x329a822c6a91179 0x2fa2821cf012086 0x15545f4c50b067e))) (q (q (w 0x2104421884f072a 0x410c40c885b10a2 0x31433150439e02 0x411e04888d28cc7) (w 0x40b467a81c52085 0x23ba67ac109033a 0x33d4816c8cd0d52 0x3aec3eb4cf58212)) (q (w 0x238275dc109006a 0x2854821c6a51fea 0xd250ac36111ae 0x71450a503ba076) (w 0x285667a81091d76 0xd475dc6a90509 0x14bc1e688a8a093 0x412e52b86671f06)))) (q (q (q (w 0x8a824d0491429 0x3a847c38faf0b9a 0x80c353894d0cce 0x2dc407680fd0666) (w 0x1cf44c289831532 0x241c43d83af0e6e 0x333401a4023872a 0x3ebc04480229f5f)) (q (w 0x8e3548035105e 0x67482481c51dda 0x33d41b081091e02 0x28546cd8581142a) (w 0x190a50ac1092056 0x30ac70c8faf88ba 0x91c16550498c26 0x3c9679280348597))) (q (q (w 0x23742e683371c35 0x412430989fb17a2 0x3fec0f388df091e 0x1d044c1871f0f06) (w 0x3b407e877d0ee6 0x1a946bf858d11c2 0x3c940e288231aa6 0x235c28586a111ca)) (q (w 0x238c43388cf11b6 0x4247808035033a 0x372267aca1519ea 0x10146194e1b8432) (w 0x224369875f206a 0x2dc44d9810101fa 0x1cfc4c28a391416 0xebc2ad86a70e6e))))) (q (q (q (q (w 0x241c28583951806 0x253c417894710f6 0x1aa4666455b8d52 0x3aec0e2855b0ebf) (w 0xd40ce8cf51dda 0x40ac50a81091e02 0x22544964a158212 0x30ce44a88349807)) (q (w 0x16be2d785ab0d09 0x367250aca150b01 0x4248168a150212 0x33d63c88fd0942b) (w 0x3a42792c3370665 0x411c7e8c0910d52 0x15fc08480351ff7 0x4260848d9d142a))) (q (q (w 0x7ba50ac5db0d35 0x395479e904994b6 0x40c45e504d85de 0x412c3f6504f926a) (w 0x1f8c35086a50fe2 0x313c30d8e3ca0a3 0x1fb41b3836f176e 0x1a8435290510fe2)) (q (w 0x414601a80830fc6 0x4002829c15d156d 0x1fc47ff86a50de6 0x1fbc285833f0d42) (w 0xa1404187e10faa 0x2282ac37d0362 0x1fb400b90579da6 0x4034352816902ce)))) (q (q (q (w 0x1a843f8835d06a6 0x2a548268ec2a0b3 0x415472687e320b2 0x284a761c03520a2) (w 0x40047e68fe51716 0x3b143f586a10fe2 0x140c28485050e6e 0x15545a68985060a)) (q (w 0x1f2c0818f0702ae 0x1f6c3e787e70faa 0x6c401a8e4d0fc6 0x1f3e01a8f691d86) (w 0x1f843f78ffd0f95 0x1f3c1428b410106 0x1f3e76181b1006a 0x199c52b8c971df9))) (q (q (w 0x1a843f687f10fcf 0x1f8c1b08a950d4a 0xbbc7f28f648fd7 0x1a9435087ed0fe2) (w 0x1fbc2858d7f01da 0x1f843f187cb0fd6 0x3b0c3e781b11c9a 0xe1c71c8e8c8f9f)) (q (w 0x1f445a2869a8fd7 0x18541e685f91122 0x3ec474d863f0c2e 0x25bc5368969091e) (w 0x1fac11987908fe3 0xf341e385c48467 0xebc1d0805894db 0x16dc3c787410dba)))))) (q (q (q (q (q (w 0x1c4e3c1871303ce 0x1d0c30584731891 0x1414284829d0e26 0x27645158ec88c17) (w 0x1ac46824c498362 0x182c2c68a5d0eee 0x312419b869b0b9a 0xdf40d8829d0d3e)) (q (w 0x4443e460b8412 0x2cc21a83df0016 0x21ec4a3871f0e86 0x3bac3c746b1920e) (w 0x79c14c85b70672 0x19a435887830e26 0x251c0d88f9b0d3e 0x1414284820910f6))) (q (q (w 0x2e747de8cf683cf 0x1df43b989cf1472 0x179c0f346b18b1a 0x252c34d86990b9a) (w 0x2e740a78ba483cf 0x1e0e764872d1496 0x3ec40f3833706ce 0x6c4104860b1296)) (q (w 0x79e483894706fa 0x120c03b861d1de5 0x1d4433483df1fba 0x182e21585a514e2) (w 0x2544314861d9f36 0xd9c71e4ba59292 0x176c5b0869b0582 0x2e944a5848f1d36)))) (q (q (q (w 0x1ac40f38949178e 0x22f401a808d0112 0xdf40b9887b120e 0x254a682c9510362) (w 0x1dc1c48009030a 0x2cc77982f710fa 0x21e40f986c504d2 0x251c23284730e86)) (q (w 0x1d0e314890710f6 0x1d4c3a18a9d0b1d 0xcec34d8a570b9a 0x31245f183370672) (w 0x14142848629053a 0x1ac42818d051f9a 0x21ec483808d0112 0x16c40d8837d02e6))) (q (q (w 0x1d0e01a88bd0412 0x184c44a82c11425 0x123c54ecfb112a7 0x34147e687431296) (w 0x23404486b10a06 0x21ec48388bd006a 0x1d0e0d8837d02e6 0x8cc509825b145d)) (q (w 0x25245e38be3882e 0x140c6828fcd0e86 0xd404680890d62 0x21ec0b9837d0362) (w 0x33223a1c8bd120e 0xebc5ce83250182 0x1d0436e89cf0e5e 0xcec19c829d0362))))) (q (q (q (q (w 0x173431a4d059892 0x161628185850d36 0x1a7c3598161130d 0x13241f28439205e) (w 0x161467b84eb1366 0x34143b4877d0f52 0x6c414e8c49066e 0x824483887b128e)) (q (w 0x26a40f88058930f 0xebc38987370bae 0xb6457041f18f26 0x1b4c0f882990672) (w 0x3c4c3598f0d0e2a 0x8ca0f8c2090d3e 0x3f3416cc6c31eb6 0x140c28481f112a2))) (q (q (w 0x21ec4a3868306fa 0x175e2a688bd120e 0x1b2c0608a230ed1 0xb62060cb8709d6) (w 0xf940f8895113aa 0x252c7d885d70182 0x6c40468089130e 0x251c0b9868306fa)) (q (w 0x8242a6890710f6 0x2f1c16c40c1917a 0x25242818ba51f9a 0xb6630e895083e3) (w 0x2bc3e8823b1501 0x3bcc0228bc700ee 0x1b0c2328f050466 0xb644ea8d951eb6)))) (q (q (q (w 0x18a44a481b103e2 0x3042a68035053a 0x1dc3e841f1806a 0xd9c071869b0332) (w 0x2d841e682c11c7a 0x123c7d88e9b0bb6 0x3044a481f11296 0xd482787430a9a)) (q (w 0x163c2a185b68183 0x6c4682877d0f1e 0x412c4af41f18412 0x412c48b42d992c6) (w 0x412c4434543923e 0x17340f845d7911e 0x140c28485050d36 0x175c682877d0b1a))) (q (q (w 0x1a8435282d90a86 0x6c41048c49066e 0xdbc30d886483e3 0x231c7e6904b176e) (w 0x140c35086a51196 0x412c19b89d88c3b 0x1df446588c70e82 0x16343508d590e27)) (q (w 0x2340d881f10c3a 0x34143d4858483e3 0xb642a185d71696 0xcdc352853f0a8a) (w 0xa740d882091892 0x3d6c7f042d98aa6 0x15342a982d91196 0x1c4a0f8c08d03e2))))))))) (q (q (q (q (q (q (q (q (w 0x18742c686a10d4a 0x11dc6ca42d98362 0x154c3a588cb0a12 0xb642a685510a9e) (w 0xa740d880890da6 0x218c460810101fa 0x7c416cc103116a 0x150e1608e1483e3)) (q (w 0x3ec42a181371121 0x4de4b78fa1091e 0x179c33986131fb9 0x1a6c34c85a712d6) (w 0xdbc3c14585a096 0x1a947e68585066e 0x161428187608b0b 0x4de0d886a1026e))) (q (q (w 0x150c34c866b1121 0x3e8419b848f1f62 0x1b5c2c28ec912de 0x2e745a586f70a06) (w 0x4dc2a985450a7e 0x4de2d881b10412 0x232a2c2c5d91fc1 0x16142a6855313aa)) (q (w 0x150c432858586ce 0x4dc462848f1f62 0x275209bc1f10362 0x29dc465846318c6) (w 0x50c29b80390d42 0x21941b380e3028e 0x23147d8848f0a86 0x7c409b80ed0206)))) (q (q (q (w 0x182c7d041378b62 0x3f345f141f192d2 0x17664b285d7978e 0x18244ec85cd1ff1) (w 0x199c5db83370d2a 0x182e14e85d92096 0x1d8430ec5450e05 0x182c38ac5030e27)) (q (w 0x6c435086a503e2 0x7c63148035026e 0x1a843528b591195 0xd409b81f11186) (w 0x1fac30d879083e3 0x17648258bb706de 0x1a943f887151f9a 0xd409b81b10d42))) (q (q (w 0x150c2c28e3c8c17 0x230c2478fb11d36 0x6c40f8860b118a 0x7c601a80c1026e) (w 0xd9c79785f916d9 0x3a6c5c885431c7a 0xb64462848f1f62 0xd409b81031186)) (q (w 0x3d72060c0c103e2 0x24fc8258bb70c36 0x24d435086a51286 0x7c603b80a8826f) (w 0xa1a060c0c1026d 0x1b5c38d83251562 0x1cda09bc6f70df2 0x7cc1cf83af05a6))))) (q (q (q (q (w 0x2e740a781510e3e 0x312419c833b026e 0xb4e14e81030362 0x125c5a58407041d) (w 0x1c7c7fa894d096e 0x254436a81f30e9a 0xcdc19c83a3073e 0x28cc39b89d9075e)) (q (w 0x6c45ce86f7130a 0x21ec4a38103011a 0x83e14e882f120e 0x2a647c3823112a1) (w 0x7cc1cf83af0e7a 0x251c0d883370672 0xc82118c82f10f6 0x276439b847f17f6))) (q (q (w 0xa7408181b10462 0x53c4a382d3040a 0x21ec41781510e3e 0x1c8a118c035120e) (w 0x6c41c485d70a06 0x140c7e48fc685b3 0x8c416c8fa0880f 0x8144a4820f029e)) (q (w 0x241c41782d30412 0x83e01a894710f6 0x1c7c03580b902f5 0xea414a8299015a) (w 0x3b2409b83250672 0x1b5c37a86ef0206 0x1ae0d88b9d0dee 0xe8c2ed89fb12a1)))) (q (q (q (w 0x9bc10483af1292 0x2e744c2873700d6 0x21ec4a381b1006a 0x79a035c82f120e) (w 0x355c4a8881b0a06 0x241c43d89470362 0x1c8c1c4417b905e 0x79e0d89031080e)) (q (w 0x206c4a48503182d 0x79c4a88fa102f6 0x252c247806b029e 0x21ec483882f041e) (w 0x4240d88035128e 0x161c203876080d7 0x2e7441d814f0a8a 0xd409b86a11112))) (q (q (w 0x81a0bdc1030362 0x2d32029c1b100a6 0x3fd42ec88370a06 0x1cdc4ec833700a6) (w 0x2e744c286a10d4a 0x105c41b41e78362 0x20cc35086a51076 0x5ec10481e702ae)) (q (w 0x1d820f3c035053a 0xb5c0298fc70e06 0x1b5c7648325066e 0x6c45ce86f70d42) (w 0x30cc41d40538206 0x55c813848f0d42 0x79c0bd829500a6 0x318478d896480a7)))))) (q (q (q (q (q (w 0x1fc41d883371fea 0x261435086a50e6e 0x20ea0bdc1b1173a 0xd9c79786750d42) (w 0x3a6c5c88f051c7a 0x409c419848f1f62 0x9bc104817b02ae 0x42403581e700a6)) (q (w 0xcdc7fa4053806a 0x16343be874113b2 0x184c6cf895280d7 0x1ac462848f1f62) (w 0x1a844658fe5080e 0x20842aa86a5118e 0x6c401a8053117a 0x14e08487cf0182))) (q (q (w 0x3fcc7e68b3b0e41 0x1a9449f86671fca 0x24d43508943126a 0x1f3c08480c100a6) (w 0x1324325816080a7 0x33dc3448b9d0642 0x1da43de898508fe 0x31244ec90110e6e)) (q (w 0xcfc28581030362 0x3063598a2880d7 0x4014060861312a1 0xcfc358806b1296) (w 0x21ec483894f0a16 0x5cc1be81b1006a 0x163c239887880d7 0x2e740ae85450d8a)))) (q (q (q (w 0x6c468281370efa 0x1414284829d0206 0x5ee12380ae82bb 0x172c2e3804508be) (w 0x80c75f85a51c1a 0x2e742a2876083cf 0x222c0f3813702ba 0x1bcc4b8891b12c2)) (q (w 0x6c4314829d0d4a 0x224046810306fa 0xb1c3378e24826f 0x25c454488950d7e) (w 0x150c35086a512ea 0x4dc285896d091e 0x234044806b0e26 0x1ae08181b1006a))) (q (q (w 0x4de37e861d0b19 0x33241398d8d03c1 0x29741a58345074a 0x1b743a0829d13b2) (w 0x16343bb8a990efa 0x184c81b889482bb 0x21e20f0c48f0a86 0x15442a78d9508ee)) (q (w 0x231414e815d0a9a 0x1b14385873303c2 0x231c09b80fd0e3e 0x22435088cb0d4a) (w 0xdf40d88035011a 0x22d443188c102e6 0x1ac52388c9117a 0x1ae02987cf0212))))) (q (q (q (q (w 0x261423990530335 0xa744ec8737180e 0x3e2435f415d8362 0x24f42478613112a) (w 0x1a9449f815d03c3 0x24d443b89391206 0x301a0f3c5130a2e 0x81e14e89d908e6)) (q (w 0x21e4352893f03c2 0x145c28981e71e96 0x250c044808d0362 0x24e443b89350d42) (w 0x267c4ec41e19206 0x184c16b893d18da 0x3ffc352893f0ee2 0x6c4350894303c2))) (q (q (w 0x123c44a41e7926a 0x250452181e6841f 0x1f3c01a806b1176 0x2df44b3406b80a6) (w 0x79e0d8803518ca 0x79c35b86a112e9 0x79e0d8803518ca 0x250c30981e12009)) (q (w 0x20b407f893d0d42 0x24d445d89411486 0x79c481893910ee 0x6c401a805300d6) (w 0x3cf2029c5810f9e 0x1ae1778e5503de 0x1b4022823b014d 0x78654a904c81ff)))) (q (q (q (w 0x1d43e884830151 0xe40858edb0296 0x7847d041e786c2 0x2c0f3423186c2) (w 0xdf47f18a1a83cf 0x3f8c3a9887c8533 0xd8454a81e705a7 0x79e1b082312096)) (q (w 0x3e8216ccfeb071d 0x8c402943a59662 0x2d6c7e68fda8463 0x181c30c85a70fa2) (w 0x440328fe52006 0xd8454a816b00c6 0xe3c3e88fe68753 0x4480182650c32))) (q (q (w 0x3b6c1b08a9510fa 0x99416c44079fca 0x101c35287351e4e 0x6c41d48fe51db6) (w 0x24fa16cc361152a 0x1f9c16c43a99e1e 0xd8454a81e70462 0x79e02987cf0212)) (q (w 0x415a118c1691e39 0x1ac0f7835d06a6 0x59c0b482ef1e7a 0x101e23280a885b3) (w 0x389a24bc2d91f41 0xa6408583eb1a42 0xa6616c849702ce 0xe9216cc0750329))))))) (q (q (q (q (q (q (w 0xbb416944978532 0x40341c483eb05de 0xa6614c8b1d092e 0xb4e002800702d5) (w 0x2c5224bce3f14b5 0x5ac0838ac30b4a 0x3e840f08d250f86 0x3f9424b450585a6)) (q (w 0x17242d38606892f 0x29c22f823b048e 0x413424b80450152 0x5ac031805d00ca) (w 0x3f6a24bc505152a 0x125c1ae83531fca 0x14c0f382990a0a 0x2a1a24bc1090f9e))) (q (q (w 0x2e0c0a5814309b6 0x14a26dc0390216 0x21f21d2c497074a 0x2cd4282c06b1fda) (w 0x136e14c8a9509b6 0x404c284c7911401 0xe9426d835d06a6 0x4240f38299092e)) (q (w 0x14e2c080530f9e 0x79e1c58277031d 0x279214cc11d028d 0x14a1d2c3890ea6) (w 0x4c75b4053960e 0xc3c3c844978012 0x14003817089b7 0x4c00781708a87)))) (q (q (q (w 0x4ec6318f7c8b0b 0x14dc3e88483015a 0x3c1422a413b80ea 0x2a141ef85dd0906) (w 0x51c02380e501ba 0x3b1c03a813b0296 0x3bca22ac5431482 0x52c0c287d10906)) (q (w 0x16147d880450286 0x150c5208ec708aa 0x5c40318f3888ab 0x341338f388baf) (w 0x120c0ff8ef30bae 0x38c0a387d100ee 0x150c5208ec708aa 0x196c7d045d795f6))) (q (q (w 0x6642ecc4d109ba 0x4e4305c3df00ea 0x2b405384890906 0x3b1c4fb85dd1efa) (w 0x110c0cc461d80ea 0x182c24180ad1efa 0x37406a8145008e 0x161403a813b0c3a)) (q (w 0x2bec2a18a411d8e 0x16042eb836f06ce 0x234a09dc0530212 0x37a434c45d7a07e) (w 0x182e6f987d1008e 0xf54221806903ed 0x63c0ca80e50ae6 0x2a4056803904ea))))) (q (q (q (q (w 0x1aa4434406980ea 0x3740c7461d90fa 0x287a034c07500d2 0x1ade43e86b18d42) (w 0xf7c005801101ba 0x1224241818f01ca 0x64a034c07500d2 0x21f22eccee90bb2)) (q (w 0x346c004800f0d52 0x307c1e68f3c8d8b 0x5ec34d86970fa2 0x114779807706de) (w 0x5ee57d82f50d8a 0xdbc0228cc30285 0x3406e80130bb2 0x1ada36ac007002a))) (q (q (w 0x120c1ef800b0022 0x3ec40bd46b78912 0x1b142ec80e50d6e 0x2bec03486d505ea) (w 0x182a0bdc0530212 0x63c774807707ae 0x5ec2ecc0e306ce 0x175c029810915f6)) (q (w 0x2b209dc0530276 0x364a0bdc5dd1efa 0x32ac2b88c0f0fa2 0x2bda35bc07501ba) (w 0x5ec2448483181e 0x2bec35b80751d8e 0x5ee2a18a411d8e 0x115622a836f0b09)))) (q (q (q (w 0x19d430585710d81 0x5ec22a46b786ce 0x5ee57d8ec70d6e 0x115660780470151) (w 0x1b1600580110c39 0x1b14607848908a9 0x1d40c7819501ba 0x1b1600a86c488ab)) (q (w 0x17b40a580090239 0x1a6433983df008e 0x3bca36ac7d10d36 0x64236ac6d500ee) (w 0x1f4460786ef80ee 0x4c022814d0a6e 0x2f5a36ac6d501ba 0x1bce1e680110792))) (q (q (w 0xf7c3e886730d31 0x1b5237ac4890906 0x1bcc35b86f5153a 0x299435387348dab) (w 0x4c3c8800f0012 0x1b541b78d1b1c7a 0x2bec0bd84550d6e 0x42409d85810de6)) (q (w 0x17a434d413b80a6 0x1dc3e8814c82f7 0x3740098191008a 0xd4048813a88ab) (w 0x1b56026814c8277 0xf7a37ac0d513c1 0x118c20a819901ca 0xf7c3348fa08dfb)))))) (q (q (q (q (q (w 0x13742b947038912 0x1a6c34c87030dfa 0x1bf637683610fa2 0x3bcc241870318e9) (w 0x161479c860a8e07 0x2bec37e87031f62 0x5c42ee806300ba 0x14c0848ec70dea)) (q (w 0x18fa37ec13b06c2 0x2e62165c6430596 0xd847c585ed0f22 0x39426e81928e07) (w 0x1a6c34c870307be 0x182e1b0860b0fa2 0x2e445cc85d90f21 0x6542278ef31f62))) (q (q (w 0x1a4305848300ee 0x42437e86c515f6 0x1a609d836100a6 0x50a241c0e50321) (w 0x1a42eb45d981c6 0xcb40a5406980a6 0xf7c7c584231732 0x1f4434d86990ce6)) (q (w 0x15c467245d786c2 0x5404180168c17 0x372237ec00b0022 0x7ec305904b0bae) (w 0x2f922ebc36103fe 0x3f3434d86990e06 0x3722381c3610fa2 0x1c2e34d8a570482)))) (q (q (q (w 0xcc41ff80ed1159 0x3cdc6e482f90432 0x53c2c2870b0a06 0x5c403185dd0a86) (w 0x37421ffc3610dea 0x240f4458581c6 0x295c3858dc9001e 0x1bd63c890068bbb)) (q (w 0xccc17c82411d41 0x1cc0c881290662 0x177437a83eb03ea 0x50a039c57106c2) (w 0x41c0098333047e 0x16141ff807301ba 0x175c38183d90ae2 0x4a61b081b10dfa))) (q (q (w 0x2c00880151d45 0xbe61b085d72096 0x15c41ff845500e5 0xd8435b870307b2) (w 0xffe071819280e7 0x4a417c86c500e5 0x1a42c081b1006a 0x1a609d80530212)) (q (w 0xccc00480290bb1 0x3fba039c10b07d6 0x8fc199412983da 0xd404880688277) (w 0x1a40d8902880d3 0x2ff445c42f980a6 0xbe404881b111a6 0x14c7808035142e))))) (q (q (q (q (w 0x410c46b42f980d2 0x16041b081b10046 0x3c0403482f9142e 0x142c09b402380a6) (w 0x238c17cc10300d3 0x11560d888b111ae 0x2c6c1d88f5515c1 0x6c4354894f067e)) (q (w 0x115482281030ebe 0x160450b8f01006a 0x161657383b088ab 0x7d22ebc6a9129d) (w 0xb941788d1b01fe 0x238407683310666 0x1cc28586a5026e 0x5cc31582690d8a))) (q (q (w 0x236c43386ab0362 0x80c02c407391ae 0x1df419987050dba 0xe7c2c680ed0d9a) (w 0x1cc4118d531afe 0x161419b83450696 0x20c3eb850b0362 0xd443388db11ae)) (q (w 0x365423b8df080e7 0x153c2a8810101fa 0x1cc52e81370a9a 0x233c43381b1006a) (w 0x1ce28588d711b6 0x254a07fc1b1026d 0xcc435288e105ca 0x2a3446b8585066e)))) (q (q (q (w 0x1f5c03988df091e 0x3b40d880350106 0x1ce46b850b01fe 0x188468d82fb1f1d) (w 0x1f5c2478a8d0c86 0xa5414e829b11be 0x3fc07680fd00e6 0x236c46b88e30a16)) (q (w 0xd450b8867119e 0x11dc6fc871e80e7 0x6c45a58b6f08e6 0x3f438f40ff8702) (w 0x16141a581f301fe 0x142c0d883930722 0x173461b894881fb 0x132434289b509ce))) (q (q (w 0x11cc23b902f0996 0x153451c899d1b2a 0xebc52e87370e76 0x6c4353894d01fa) (w 0x21ec4a3850b0d56 0x38c6fa40fd920e 0xb1c70c83371426 0x27ec4a690050582)) (q (w 0x123c3538613112a 0x156c0b980fd1296 0x142c0d880351d76 0x175c3548035199a) (w 0x3c040848a1700e6 0x1604029802308aa 0x295c7b18efa8047 0x1a843528933125e)))))))) (q (q (q (q (q (w 0x8c2bf85291d22 0xd439480350122 0x572029c0230afe 0x2340d882071fe2) (w 0x173461e40738112 0x197c2a686870b1e 0x24b430986bf0d86 0x161428b851300e6)) (q (w 0x24cc494887311fe 0x282c39d899d0d42 0x6c419f83b10e7e 0x126c3098d7880e7) (w 0x300c49687df01fb 0x1cc14a829d0536 0x1ce48086a11266 0x3fe1778ed31ec9))) (q (q (w 0x15fc74886a5125e 0xd745e14101821e 0x1cc08088b882bb 0x3d92039c57f1d22) (w 0x244039410185de 0x14e011803500a6 0x1ce1a982e51c65 0x14c7e8857f208d)) (q (w 0x11e2011c0350046 0xbb478f4053858e 0x7aa103c7531102 0x9a61c38a5b1706) (w 0x182432f86bf12b9 0x262c6c586870d6a 0x220217dc68312aa 0x2e621a5c16902ce)))) (q (q (q (w 0xe460fe82e106a6 0xd9c1b7861b1d51 0xe4e4868f83176e 0x2e7419082ff03c9) (w 0x234044898508fe 0x40c1be89d90e6e 0xb1c7708ea888ab 0x184c60588950d7e)) (q (w 0x266c5ce4479891e 0x1cdc570898505ae 0x11e44ab89d908aa 0x294408180830fca) (w 0x1a944858035117e 0x11564a286a112ba 0x81c769810b1ec9 0x25741c9845505de))) (q (q (w 0x251435289590d42 0xdbc3f542078046 0x3fd45db8c0d06ce 0x3f94352895908aa) (w 0x1a844ae8937040e 0x255a22ac023128a 0xa54668829d112a 0x296c083816a8ab7)) (q (w 0xbbc2eecf650712 0x3f94352895908aa 0x1a844ae8937040e 0xd47688023128a) (w 0xb40a542078046 0xfdc5c985cb1a52 0x2a643d982fb0b4a 0xc8401c872b08fe))))) (q (q (q (q (w 0x256c48682d713ca 0x122473142fb92ae 0x17e42fe86c3181e 0xe1c0b3834b1e7a) (w 0xeaa1a5c90d0712 0x40c17d83211456 0xbbc16b88bf14a2 0x1d4c1c984790696)) (q (w 0x1a944ae89590ab6 0x3b4449b89450d42 0x81c4f181a31062 0x81e01a80230212) (w 0x40aa17dc5a51cf1 0xa02103c023040e 0xd2e03a825b0c2e 0x180a1c9ce650d31))) (q (q (w 0x182c12d861b0866 0x2cfc35f44558afe 0x11e677089ed05d2 0x1226125823d0b8d) (w 0xd40118ee5040d 0x36f2103c84f0047 0xe1a2adc2070046 0x313c30d85f9181a)) (q (w 0x1bf67e986b7976e 0x173c42b8d8f1aa9 0xba46b885b90b9a 0x191c19f86ab05ae) (w 0x1afa2dcc0db10aa 0x1c642fc899d15ea 0x9440b382871e7a 0x8242dc83870712)))) (w 0x213428580db10aa 0x278c40c8fd3067e 0x142c19f85850376 0x161642686fd10b6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(15,55497094438978851718890720393313837074),(17,8265006131818114064415),(26,1425454),(36,7822338328240803946633),(41,1085494517682217105),(42,9298167922281287983191),(44,91284893901607603404111910),(45,55497297287835200326191574136708972610),(52,36573585121568229182136342),(53,73450139590326567721648266),(55,76473745663680668939780273),(57,1094492919233421465),(64,123159127523345),(67,9664323631),(73,193138595101796551330933850118),(81,1135039062661112010),(95,3813882065134531181969828853543102339344777250),(96,37783396393906147640672288),(109,16309346334),(112,8117409665079062012051),(123,136902151168176),(126,1139543210903224465),(127,1094477526070403222),(128,8965959893570018287766),(132,1008911881325519001),(140,117659959230615),(141,129757540368588),(148,7158165463545855164550),(149,1544765462205054998),(152,623993417178057513059625566343),(155,29319808829440770737168406),(157,828762948092739721),(158,16912957531),(159,15200409881501929570321),(160,837748701635403807),(172,85768014356507),(174,65288746528717261354746001),(176,282277532887434866873424109578),(178,188022327369750),(182,12483526811),(183,1013426478418354370),(189,1121528812863422633),(191,102816216883354),(220,702614870398582801),(240,8966081492959786098841),(241,1342104577746755594),(242,282270278373146871828672757766),(243,6899861494274374975636),(244,873790146729820294),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(248,7674768860558251925640),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(256,107214464712872),(259,8265006131818114269249),(262,1139547609419415733),(263,1139543210768859281),(274,8523413684433464967302),(275,1035927981531660455),(276,599232499111751435999570624679),(277,8486322025807343845510),(280,7896048723000072126550),(281,8929291587603662274728),(297,2434149150677748454006948261855266),(307,837765199746654346),(308,7158178974896976445586),(311,401447),(322,79170877382687),(326,8597223194668955984042),(331,10470006812),(332,4381530368342877992106098368331910),(336,1135020365459718175),(338,133606166601898),(357,72846488431838485972091024),(360,1080969475564880016),(361,10470252679),(364,8117346603139205382289),(367,11289920815357093109778),(378,837769598330101906),(379,1089971177462849682),(380,36573585121568230725648415),(381,73450766901234358413500550),(386,29319845686869884500394006),(421,8892172913426956525713),(442,1116998273120780440),(444,1116994424628682904),(456,8486344547654174097561),(457,623997043402050974995499638963),(460,7084252354570109820987),(466,8965991420965426512006),(468,16242098262),(488,139104597450925),(501,100616656593031),(506,56221839824645732097507474),(509,963883583378350214),(510,569517707998579937309006938246),(511,8117382631936224346265),(512,1035945575865442438),(515,720655664368648273),(523,139104933011687),(524,136903225057464),(531,12618036865563303206934),(532,8966162581944348033224),(533,138554572824763),(537,113263389532298),(539,13245271208861257801798),(542,1089984367172116511),(543,9335147005763017883852),(546,15168282794),(554,9335020878032866091146),(556,8560329705972183711912),(564,8892398124748299206850),(565,9187528014428355788994),(570,26296202859679909463449626),(572,9335146999164337299552),(575,3383607),(576,1085484072456282306),(577,66498779112442267255906444),(578,9298240007366338158752),(580,127008761127081),(587,810742502202146832),(592,8265100726655300206736),(594,1080987069898670224),(595,1139543208688459806),(604,12470512453668838203410),(608,117661972979858),(609,133055269986450),(621,134702188298408),(633,14564352151),(642,64684431260429174768222342),(644,842272097908883612),(656,75264524556531677361733805),(662,1094477526070411403),(664,9187564043773922443440),(673,12483518599),(677,34349391983192909070833691958862412966622522867746),(683,138553498763357),(685,9298167925030939467841),(689,2515266406971510306941989988876316),(699,138553499295900),(700,12987016787981636993041),(706,2821349196175527064948885837736598100641177630),(707,12550774938),(721,7711671378445518160007),(723,16242229475),(724,80273610948638),(726,842273747176341672),(727,206716307021912),(732,2821375053149106291421401917505554769745592350),(746,2271889873848535090615370251567138),(747,16643981371),(748,55617266144289887205113992),(750,6899906540167259979929),(773,139101979648157),(775,1121528812326486185),(776,1103480874954039442),(782,102264380407942),(785,1085484072456175761),(789,2515266397298923014271456770277404),(807,102815746990219),(816,12550791217),(817,4316911943906366947368),(818,13724936101522781667380),(829,1117027414004564148),(856,1134987379708313691),(858,7627097172625338603273428251639856),(859,9335174031209273974937),(860,1121528814205477009),(866,1597626),(867,4464580488031405129753),(868,14499438098204019736582),(869,1825580289944514897476308764278790),(870,14315123789751604543522),(871,2312442300355490579888528234397714),(872,14942159955973048975366),(873,15089733908562725388294),(874,4381495706021261492624337325392006),(875,3449143),(876,3023169),(877,1932097572630560800),(878,3547439),(880,9150454355355390812312),(882,3449113),(883,3514649),(884,3547417),(885,1135020364116910111),(886,112713499254954),(887,66498483964537087903039633),(888,3547421),(889,13087752366),(890,58639691477386339487645842),(893,34156139369264188121284678),(895,10551929440373620023313),(896,14647165183078376472610),(898,3186987),(899,3219763),(900,102816082608267),(902,534854176828936409132123234440),(903,14647165200672710262850),(907,1445681871819456550),(909,3481903),(910,106114617548960),(911,14942159963120948469778),(912,963869287847886934),(914,3055923),(915,9187577559523492823249),(919,3547447),(920,106115221545129),(922,1089951383434608754),(924,869297544769151130),(928,3547457),(930,6494033124652764766344),(931,1080944184179867760),(932,34156139369260888915304480),(933,15052993570294320398402),(935,1121515618656944322),(936,1121523315976560841),(937,12550643851),(939,3481935),(940,1094477526137757862),(942,3187027),(945,1544788004676763680),(947,3514711),(950,1139543211440177346),(951,1085473625417711761),(956,8965991420966903046278),(957,1116972981198831736),(959,96218878656657),(960,15838961803),(962,1121523315976626377),(963,2587199538700616384697763089001288994284314769),(964,3449191),(965,1400676665629884454),(968,98968060395688),(970,102816082534539),(971,12550791334),(972,70126220951343373106135234),(973,86441553801713007995387935),(974,3579060201952221806617),(977,299615645646426766220542205984),(978,1085473625417785504),(981,950361788171845811),(982,511805285337479959051515661745160391819330),(983,1099011912292032595),(984,8523350641186648252554),(986,954876934080757954),(987,837771247530205330),(991,134156727574675),(992,11806208973589243494429),(994,1085489020191482032),(995,11437373169657520209951),(1000,1121515617918664857),(1006,1035943925054292115),(1019,810742502202212376),(1020,1044962121035997319),(1038,102816283852946),(1039,1121502421899804825),(1044,116011027546259),(1054,7600869300870536618015),(1055,4464634531228745654297),(1065,106114617548970),(1071,121510599205058),(1072,37782510927659966457446429),(1078,864771402066083904),(1080,1896081970556502072),(1082,927821796849270862),(1084,14315123807345938333762),(1086,80273610948698),(1088,1008886590141939808),(1090,1950089428668399638),(1092,86441553801710807428620317),(1094,133605831188693),(1096,1135006073687965820),(1097,842273197688012846),(1098,139104395854000),(1101,16980541681),(1106,1139541012081344706),(1107,139104933011697),(1108,1099011914909532372),(1162,133605831123122),(1211,1121523865061171353),(1212,864786795631353905),(1213,12322934001327489499206),(1214,11806479192865622130720),(1215,309514329630138468605683433504),(1216,126453501706287),(1217,3383655),(1218,3383583),(1220,1445673074652561430),(1221,9150621011627119288416),(1222,3088695),(1223,9150666047626010296409),(1224,10551947470165694996502),(1225,86447346525242053827764246),(1226,1950155949793017888),(1227,2941215),(1228,1292568830941724704),(1229,12550815771),(1230,3449209),(1232,36574286156377732283760672),(1233,3088753),(1234,9150593986187708997784),(1235,133606233923782),(1236,3383599),(1237,113813011087441),(1238,36573843403009611417452576),(1239,299615645461932312132019552281),(1240,36574286124865180886564896),(1242,13872496542763753201752),(1243,995398333932773533),(1244,1933507),(1245,626472924366146514227314466984),(1246,9335151509363584729282),(1247,130304678666394),(1248,3481959),(1249,824256599686439062),(1250,100617260703894),(1251,9150666051479267770566),(1252,16980345005),(1253,954878033860771985),(1254,2028466291749516060052333485178886),(1255,3547423),(1256,73450729886136926427553966),(1257,11142297321521979711530),(1258,139104932823221),(1259,828762948495417479),(1260,11806425149669892284448),(1261,1080949679992873053),(1262,2482463),(1263,96719821358681035907727392),(1265,123154966519841),(1266,8965991420966902775942),(1267,11437526296992653131814),(1268,9150422813659485626426),(1269,1661885444017373222),(1270,1139544311555645621),(1271,36574175493949131160223792),(1272,72846340956976084891861126),(1273,132502896615594),(1274,16174669997),(1275,837771247731761298),(1276,139104596893867),(1277,139104396050640),(1278,2028478670243140771177216585777168),(1279,1044962122311065775),(1281,1139547611231568050),(1282,34156139369260889183813712),(1283,963850593868234838),(1284,55314591967526261657600136),(1285,3514721),(1286,279803768724178326555694850080),(1287,1445708812874547232),(1288,3514703),(1289,129754453082280),(1290,1121528813870317752),(1291,2064570),(1292,2064579),(1293,707150362641645626),(1294,29319845686888028321480733),(1296,1139534415615557826),(1297,1950088878576943126),(1298,1139531664957218976),(1299,15100231758),(1301,2629943),(1302,19647073926779507122053142),(1303,1089973926376145066),(1304,1292563883072208918),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,9187573055923462873301),(1310,16926990841650492131721238),(1311,1292563332980850710),(1313,9150548936445525671993),(1314,1040432131183337622),(1316,29319845718421472788291606),(1317,3514655),(1318,1121530462063755417),(1319,9187573042176412975271),(1321,869297544836251801),(1322,842274847426207917),(1323,1139547611231617208),(1324,869297544769192109),(1325,12550815883),(1326,29319845722916825407553568),(1327,102816149790886),(1328,129755929600175),(1329,132504104665263),(1330,1139547611231699122),(1331,133606502359210),(1332,127005875372207),(1333,3383631),(1334,15571148995),(1335,1139547611231748312),(1336,1121530463943147702),(1337,132504104575136),(1338,123708011618457),(1340,127005875364010),(1341,138550747488286),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,15503745190),(1345,783706608773414958),(1346,121508115734677),(1347,116560246309013),(1349,79173226192927),(1351,9150670557827942449320),(1352,106115154436265),(1353,102816619602090),(1354,842274297670213779),(1355,132505715417264),(1356,3481969),(1357,129753781854347),(1359,1135039063399211180),(1360,1080987070167130256),(1361,106115288604832),(1362,11806208971939372072977),(1363,6494024117452704669832),(1364,1116998273120780461),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,12550750259),(1368,12549775403),(1369,102816753819802),(1370,102816149790893),(1371,2028448957264014187361744988487686),(1372,2028404384168011861222355525255174),(1373,1693488165703065656),(1374,96768768417927),(1375,1116998270905163831),(1376,132504104665257),(1377,842273746773524627),(1378,121510196502728),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,16980476021),(1382,15167873163),(1383,96718529974000387191210001),(1384,139104396001450),(1385,1103505068840812700),(1386,12550799535),(1387,16980344949),(1388,139104597450972),(1389,864757652734271518),(1390,1117027414004408500),(1391,279794095952431733781381193750),(1392,19647258430258388293386262),(1393,1008885487811026975),(1394,123154966773807),(1396,130303873360042),(1397,11745444009),(1398,16979501165),(1399,106115154444457),(1400,13577943169909817737264),(1401,1080977169931051089),(1404,1121529912039489715),(1405,102266259505183),(1406,222849156487340519047714390022),(1407,995414828352340162),(1408,9150670557827942711496),(1409,1121520016837673154),(1410,1116998273120706712),(1411,11677589535),(1412,9298280542513307254996),(1413,13872496542762007986201),(1414,31435871654542306642878486),(1415,9187577558973267247304),(1416,1121515066820534441),(1417,1121529912375042229),(1419,69519986937908557633470598),(1420,8486326530506415587462),(1422,102816619602074),(1423,9150454355355659141272),(1424,1085491219483205826),(1425,8539496118570289373311757392994342),(1426,1094477526070509718),(1427,1085494518957400233),(1428,11806353092076122865689),(1429,1035925232752582790),(1430,34155991763778151360233489),(1431,34156139369260889183739936),(1432,133603213631642),(1433,76473524203658295884832949),(1435,12986944727638752886809),(1436,1121530462063894697),(1437,136905573990569),(1438,1400655221998616608),(1439,130307363135666),(1440,819750799357165599),(1441,13208413754460270772294),(1442,102816753819818),(1443,16107044923),(1444,1585388571379499040),(1445,26599578134303431016529942),(1446,240187873930778806523334483997),(1447,29319845722898681519357974),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,828762948898046099),(1451,134156727935186),(1454,1085497268139204777),(1455,109412682498185),(1456,1121528813870252208),(1457,1544788004408262688),(1458,29319698144468883111936022),(1459,106115221397657),(1460,1040432681274515591),(1461,1013429226861772953),(1462,134702725243050),(1463,29319698112917294823981078),(1464,10551803340134145040406),(1465,8597223194671103729869),(1466,1099011914909311159),(1467,96718234826095207838384153),(1468,109413756493959),(1469,1121523865061089449),(1471,1139544312227045589),(1472,133603213631658),(1473,101167352135815),(1474,1585381974309797920),(1475,26599578080272879938953242),(1476,279807093454708262015361998880),(1477,1139547611097399465),(1478,13577312604388730871887),(1479,14362984545),(1480,1121528814205984976),(1481,9150666051479267909830),(1482,623996742240588306150480822446),(1483,1445722007819452472),(1484,8486331036855090659496),(1485,36574286156395326617550880),(1486,10551929453568162258970),(1487,100617059377302),(1488,2515308503280075497729613917339700),(1489,10588976081698453446681),(1491,869295345343209638),(1492,950360688727310483),(1493,8523413676186859257991),(1494,1121523315976634537),(1495,1121529913046130869),(1496,70126220951341723301773506),(1497,1040455772629442695),(1498,1121530463808970968),(1499,139104933011692),(1500,1612380482799722594),(1501,1139547611231781084),(1502,36574286084320138514137113),(1503,9187577558973266985127),(1504,1121529911972389045),(1506,299615645461891771489036132384),(1507,1121523315305160857),(1508,9298276039463033012434),(1509,9335147005764091469994),(1510,1121530462130938039),(1511,12618090910408166268950),(1512,596758433233301074223644999712),(1513,12507189738243388162054),(1514,7121276478999942758446),(1515,1017924578943811722),(1516,10551947485558790660121),(1517,8597223194669492920498),(1518,623997044361407791259610415304),(1519,26599578134303431016529945),(1520,139104530170037),(1523,8117508750867732578449),(1524,299610809352780439751368302624),(1525,16980541613),(1526,9298253519815964197066),(1527,12952477745),(1528,9335137996365679460546),(1529,12618009843415447429145),(1530,12655605966224877092920),(1531,132503701938321),(1532,34155991687204313848217632),(1535,66498742309027761852973196),(1536,7674642764716689203340),(1538,936828446482432033),(1539,97025631585535377879203872),(1540,139104530301109),(1541,132505111208081),(1543,1139532215182966941),(1544,1044962122311344343),(1545,1085494518957662409),(1546,132504104468625),(1548,1121523865061171383),(1549,1094507216106086601),(1550,1121523865061171369),(1552,132506990485703),(1553,132506990485680),(1554,1085495067505336465),(1555,9298276039463368556754),(1556,1094475876803190934),(1557,133606502359242),(1558,106114214731921),(1559,1139544311555875029),(1560,1139544311555612853),(1562,106114617417873),(1564,127008761258150),(1565,16980517084),(1567,8966180596343327277250),(1568,12550815917),(1569,7933054826979652026503),(1570,134702725243034),(1571,76171514204269013099806900),(1573,10551785325185745502233),(1574,1121529911972421813),(1575,139104933011682),(1576,569517707961641409315949715604),(1577,13023910282176974159889),(1578,34156139337732942207516704),(1579,16980345037),(1580,1008927826257715356),(1581,112736502093620529255030818),(1582,106115221397649),(1583,136902151168160),(1585,121510599155912),(1587,1121529913046376658),(1588,1121529913046393045),(1589,133054732132430),(1591,111611974123661),(1592,9150679567226287751366),(1593,1008923974476701785),(1595,129755929501835),(1596,9187564022883134406825),(1597,1116992773347090489),(1598,102816284008602),(1599,124258572910733),(1600,133606166577322),(1601,1134992876393734237),(1602,4464548965583463874585),(1603,1013431425616593053),(1604,11806208973589042167833),(1605,130307363045551),(1606,133605831155925),(1607,1085495068780265647),(1608,1080943082922696735),(1609,12550791322),(1610,133606166700245),(1611,119311374639250),(1612,1035927981598785670),(1613,1044962122311000233),(1614,869296444452053046),(1615,133603213615274),(1616,124258639757450),(1617,106115020095641),(1618,106114483224721),(1619,12483739702),(1620,9298276039463032750258),(1622,128106460790951),(1623,73450766914749556885913794),(1624,1121529913046163637),(1625,1040428282691272873),(1626,12550750355),(1627,123158188392481),(1628,96218677297201),(1629,1103514961828012178),(1630,571996609764109550677930729494),(1631,130303940485293),(1632,9150670557827942441133),(1633,873796744135131270),(1634,8966135548799832473746),(1635,1661894790738673720),(1637,6899915550115562381485),(1639,684600475714592801),(1641,69823804979450584575099014),(1642,65289336892081614470955143),(1643,1067476271821914268),(1644,1139544861177446556),(1645,279794095952418218034696757270),(1646,132504104665261),(1647,1445686270402904102),(1648,8486511180284925698087),(1649,1121528813870399654),(1650,139102986543277),(1651,9335174031210079281335),(1652,1121528814205796553),(1653,13825851536),(1654,13825605679),(1655,7674773372952831393839),(1656,16913121358),(1657,16913399920),(1658,76473745663667471444705448),(1659,12617969311018801094687),(1660,106115020071065),(1661,16913268832),(1662,138552290271310),(1663,138550679658550),(1664,16912924726),(1665,16913317990),(1667,12987070831177165439005),(1668,132506319167658),(1669,16913006656),(1670,911186135677808726171221499951),(1671,113262583087151),(1672,8929021365024385925136),(1673,1089984369185931295),(1674,106114953126063),(1675,73147133340642768407642226),(1676,58640023505268317957251218),(1677,837768498281513018),(1678,810744701695393960),(1679,98967590600734),(1680,139104865894573),(1681,864790096045736000),(1682,76171477315281164759933111),(1683,36574286124867380446691360),(1684,1116998273120755879),(1685,8523328098446211088519),(1686,8966158068998334627974),(1687,133606166544550),(1688,8486466149785069477952),(1689,133606233923750),(1690,101716571013289),(1691,1860043827621675046),(1692,121510397894802),(1693,9003105604190109843602),(1694,65289410570967669760229511),(1695,11745468582),(1696,9335169526511208620205),(1697,139103389049005),(1698,139103388950701),(1699,112713499369645),(1700,101716638163113),(1701,1134992874514653275),(1702,1116976276981891161),(1703,8892375602350840627376),(1704,36574175471427282584936465),(1706,139104396050608),(1708,284755528881373903497283764246),(1709,869297544567840928),(1710,96768768680071),(1711,7674638261117061898385),(1712,1017926778034184330),(1713,124258371461295),(1714,102816082485383),(1715,102816753770665),(1716,1121502421899878560),(1717,123709286932626),(1718,36574175493945280184918033),(1719,127005405601927),(1721,1013426478418247825),(1722,1067481219825541326),(1723,96768768532615),(1724,1139540462124204226),(1725,95119232442398),(1726,132506319184045),(1727,29319808829410534100279318),(1728,1067480117562171565),(1729,12987016787981905813536),(1730,12550815919),(1731,2064414),(1732,123709890822174),(1733,13577348635934797389872),(1736,134705611301043),(1739,1982494),(1740,1121528814205984944),(1741,483358),(1742,1523742),(1743,139104932954293),(1744,139104932995253),(1745,1139547611097038878),(1746,136902151110825),(1747,977399328988913830),(1748,139104395952333),(1749,16240828446),(1750,75264524556523979572355217),(1751,138544975421470),(1752,133606166700233),(1753,1117015867252736089),(1754,1121529913381609641),(1755,12482994206),(1756,136902150955161),(1757,869295345208991904),(1758,16912179230),(1759,127008761045161),(1760,7896161342680993431751),(1761,869295345141883040),(1762,1080981022584717456),(1763,106115221545133),(1764,8929061902373466046630),(1765,11812593837),(1766,11812593803),(1767,586850075887736166076705276042),(1768,76472675432724834878128272),(1769,1085473625149415454),(1770,132506252353583),(1771,1121502422503882782),(1772,15503081502),(1773,15637799081),(1774,136904298733721),(1775,102816485163155),(1776,7158178969947227742342),(1777,136902150979737),(1778,134702725243055),(1779,918845935957803149),(1781,7121262966551994310710),(1782,900812294585450633),(1783,65288783476248604570755208),(1787,1008925627905581208),(1789,106115154485424),(1790,9298086833846011830353),(1791,1121496924677357718),(1792,13208337187767973437478),(1793,11812593703),(1794,114912791191690),(1795,9298194954321929101383),(1796,74962293209700666021634215),(1797,75264635363083714307678358),(1798,9150666051479267508390),(1799,7121168354119737008158),(1800,9298276032309361516649),(1801,1099011914909589718),(1803,1062973769357050028),(1804,8966180596340978229422),(1805,73148535320217816925634729),(1806,8265069165717538734161),(1807,1135039062660710570),(1808,9150675058121249792105),(1809,7158147444751044247686),(1810,1116991675178483832),(1811,6899906536868456636566),(1812,132503701938349),(1813,85772310077578),(1814,1049431082355728518),(1815,16242032718),(1816,102816283811987),(1817,968375087236792473),(1818,8892344050212528251041),(1819,139104395952301),(1820,130304678707373),(1821,76171477310752275358351477),(1822,124806650757288),(1823,842273747646120104),(1824,58639543853887556504600710),(1825,136902151102633),(1826,111612980969628),(1827,13872496542763753201720),(1828,58640023505268317822992530),(1829,123615100178952994481725446),(1830,11677196305),(1831,1089995916675768490),(1832,56524034381556543437242513),(1833,7121285486199533084817),(1834,1094477526137757831),(1835,6899911046515666509959),(1836,18777373889419200718953653516160606242),(1837,100617126535303),(1838,1139547061408858292),(1839,1139547057717436589),(1840,1139547609755197624),(1841,936862535504175239),(1843,15100674095),(1844,828762948696760467),(1845,124256693625002),(1846,1135039062660751530),(1847,648580472037040158),(1848,100617126535337),(1849,968375087236792467),(1850,1040432681274720431),(1851,8523238036351483216022),(1853,623997044361371742119478616244),(1854,927798153926205470),(1855,1013416031379914905),(1856,1013416030842986649),(1857,8375664084311025746090),(1858,1121521114201645228),(1859,616567892008974100318041473176),(1860,824254950418882710),(1861,102816082665619),(1862,98967590625448),(1863,76171477315255875388407976),(1864,14429143118),(1865,927840490828922958),(1866,8486430115490425069607),(1867,139104932995265),(1868,85765866643483),(1870,963870386016215063),(1871,1139543208956887208),(1872,1139547611231748280),(1874,927847636916215855),(1875,67132504405819074936500290808904417309),(1876,1008905284121591904),(1877,66498447125093785481150608),(1878,113255737712657),(1879,13825163281),(1880,6862891406993494630427),(1881,963872585039691799),(1882,1008885483583037465),(1884,1089970077414260850),(1886,9664413743),(1888,41875712355463882592807881945441894431),(1891,13087752347),(1892,11437373169657520111647),(1893,97318524502185),(1894,12550791337),(1895,102816619552903),(1897,133603213631661),(1898,123159127523375),(1899,11806425149670160719904),(1900,11806208974138932191257),(1902,1135039062660735146),(1903,1135039063398908045),(1905,9335115457474271305909),(1907,15033172027),(1910,2064443),(1911,8855301948225745174700),(1912,837769598330101899),(1913,594274090083935937877033230476),(1914,106114617442449),(1915,41210936098294595000270728518506381343),(1916,138555110088899),(1918,1099011913835569335),(1919,1116988926331912283),(1920,14362820694),(1921,1860004240370647062),(1923,5801155427461321985286155127750687),(1924,117657408553007),(1925,117659422294102),(1927,14362239062),(1928,7896017208799139078230),(1930,927827294809219100),(1931,93698650890613788017877042),(1932,9150666051479267565734),(1936,76473598089726430063116454),(1937,4706091024657320857554778139656337),(1938,100616455241785),(1940,127006143865007),(1941,13208661486524703760482),(1942,64684025391519459930357846),(1944,1121530462734844057),(1945,72846377854967832542462128),(1946,8892294512816187367510),(1948,132505044361386),(1949,11745443889),(1950,1094498968627724434),(1951,4929115816582715063439477146042504),(1952,106114684526745),(1953,127005405601961),(1954,96768768688167),(1955,7896075754493575372886),(1956,1121529912375124149),(1958,1085473625216540847),(1959,4381530368342877992108297727049862),(1960,133606166569126),(1961,15237276345301798739990),(1963,75264524615080672010715312),(1964,5132066197918445213763341976281233),(1965,139104933011676),(1967,139102986379445),(1968,299615645461932311582263738393),(1969,139104933011629),(1970,6899906540167259955350),(1971,8892326058356624605360),(1972,963849490866233375),(1973,1085495067438227601),(1974,14906581562903059292198),(1975,10201571352),(1976,136902151151776),(1977,139104530170069),(1978,963870386016665623),(1979,76473524271212289489961046),(1980,138552827142230),(1981,9187442420744721891414),(1982,13557440685),(1983,8892294512816187121750),(1984,139104060121269),(1985,9335174031207931773085),(1986,1139544311891157173),(1989,1121523314298642585),(1990,963865983540912159),(1992,8892380098803105546409),(1993,8117346603139205333137),(1994,616566985941803192001534238888),(1995,16913465464),(1996,102816082665617),(1997,1982589),(1998,8597191663976556691608),(1999,75264635291046463315312792),(2000,2064626),(2001,616564265526762257295689056408),(2002,1135043453593067613),(2003,927847080649809937),(2004,8357145076113027251948350610014240),(2005,6899906541266771706006),(2006,16912613392),(2007,1085497266461565104),(2009,83568185696280),(2010,4868332964281207634662663339999368),(2011,819738700904062999),(2012,16912678936),(2013,132506319282349),(2015,927825089276403736),(2016,138546787246127),(2017,138552290541615),(2018,100617059377297),(2021,9187577551825501847724),(2022,1139547609419391129),(2023,9335174031210079502548),(2025,16241090590),(2026,131948912173103),(2027,136347495555119),(2028,9335174031209945268380),(2029,810742502202245275),(2031,16241918016),(2034,139100771688604),(2036,16913186902),(2038,1089951383434608731),(2042,76473745663671869759520921),(2043,133055269003350),(2045,968387182064951327),(2052,136355683172443),(2053,15034073175),(2055,927821796849270831),(2058,1103480875222524053),(2059,34155991763780352463994912),(2060,138552895193166),(2061,1139543212446834833),(2062,1135039055009685597),(2063,1134986277444886544),(2064,279805884528888647386187292704),(2065,134702188167317),(2066,16912080943),(2069,15033909344),(2070,12886425664),(2073,9664159760),(2074,123314123386407213708361757),(2076,29231147898225489307122973059942490050185186770973),(2077,102266258972730),(2078,113262180384815),(2080,5030498142551914469797416797470751),(2084,1022419931696873606),(2086,8966081492959786098834),(2087,963870381855465495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc36085f91c25 0x8c2c280348dfb 0x81e0118841040e 0x18643e88fcd1f95) (w 0x199c5db8c4f0c36 0x1c0e1f38b428b0b 0x8c2ad82071085 0x42c08385a8840f)) (q (w 0x3b4c17782651eca 0x8c6cb870b9702 0x81e01182071086 0x213c42485851fa5) (w 0x1c4e55889e68b0b 0x1c564d4847f050e 0x41416f87070dc5 0x279c19180bd05fe))) (q (q (w 0x16a438c80190dae 0xe241288167050e 0x20642dc8753070e 0xec41d581bb13c6) (w 0x215410487150e6e 0xcfc352885901b6 0x21046c3858510b6 0x213c42184e5023e)) (q (w 0x643858fd28033 0xd41038843109e 0xdbc0bd40198046 0x4163358698817b) (w 0x28e405f417b86ce 0x3f444a420794d6 0x212442b87cd0ab6 0x6414d829d052a)))) (q (q (q (w 0x380200cc023006a 0x142c34540fd8412 0x1e441c3455b867e 0x6ec43045859d1a) (w 0x184c20d8d788b73 0x2152371cd55112a 0xcfc4a7470781b6 0x22e419f89308e17)) (q (w 0x1c8e2858a5c8e2b 0x6600c80231b35 0x1d1a394c0770159 0x1cce00780090026) (w 0x195c32c80d913ed 0x195c3d586588e87 0xbee1f582fa8e8f 0x52a1f5c6a112b9))) (q (q (w 0x3fc690413b8276 0x8c00c88508e9b 0x8e11f814a8033 0x343a3afc6a91199) (w 0x23da3b0c8ed0afe 0x2bc4e682c708e6 0x14fc2c584650112 0x13ac67b83e507d2)) (q (w 0x21ac47987671416 0x20a479e47718206 0xc9416b87838cba 0x32dc02287710e5a) (w 0x23ec691850b026e 0x23c46278d4313da 0x211408184e50412 0x23e435488cd1166))))) (q (q (q (q (w 0x1ada3b8c8ef0d4a 0x2f2a272c8cd09ca 0x162a35bc5fd0bee 0x33dc1f0853f1356) (w 0x40c3b38a0b09d6 0x173c80d88f68f27 0x1e4c3c685b70b9a 0x142c09b8cb70d6e)) (q (w 0x1dc42d084e511f6 0x1aa435288cd11f2 0x23c40818d0f11de 0x22cc47a8209108a) (w 0x225c0848d0b0ec2 0x343c44b41098032 0xb5c19244e58032 0x1dc633586968ec3))) (q (q (w 0x11123c9c761070d 0xf6463847ab8ef2 0xe940b3886c8f87 0x69441287531766) (w 0x23ec691850b026e 0x169420b8d4313da 0x1aa447c88fd119a 0x23bc47486a50d42)) (q (w 0x22cc2bf88ed0206 0x6442288f109ca 0x12bc55b41098212 0x1f3e00c8fde895f) (w 0x23323f3c6510d2d 0x1fae47786a903c2 0x1fac1ae8ed31a45 0x23bc35488cd0722)))) (q (q (q (w 0x424272857f1fbe 0x69441243918032 0x206e35088fc8fe3 0x1d7a3f5c57f0fd5) (w 0x1fac1ae8d231a86 0x206c2d288ef1f0a 0xe4427288ef0f9e 0x33b200cc0190212)) (q (w 0x9d4746410983a2 0x33b2272c2470723 0x20f468f475f8586 0x8ce1198e5c8f9f) (w 0x213a3f5c09110a9 0x2043f2481b8122 0x1e440098f3c8103 0x20ce40d89249053))) (q (q (w 0x237446f8e4711c5 0x91c11d85c690c3 0x6940d787ca90c7 0x21a67ea892c90cb) (w 0xee243bce6f10ad 0x1e4479e48ad83a2 0x13ec27781469183 0x238c351897491e7)) (q (w 0x258e81d88d292a7 0x3a3a4b2c085002d 0x4c37a49678f22 0x2ccc36046f58402) (w 0x2d2436149878cde 0x26ae0e8876e933f 0x6e643281b90f99 0x62432d0330fad)))))) (q (q (q (q (q (w 0x6945b849b3876e 0x153457889da939b 0x261454c87730b1e 0x4244d949db8df2) (w 0x25ca084c019006a 0x23824b9c6a70d46 0x25ce4b988e50d3e 0x624d9c1d11829)) (q (w 0x3282456cceb115a 0x278671e8e8d001e 0xd8c4568ced057a 0x6401a810906d2) (w 0x38f47468ca08213 0x278e0d08830915b 0xcbc5c1810703d1 0x142c59649f78662))) (q (q (w 0x215c3e6884d10b6 0x2dcc2d3487790ee 0x284c67c866f0aea 0x22544fd82bf1c2e) (w 0x1b0c35f84dd0902 0x2d32379c6f30c26 0x1bcc50b4a01834a 0x2532379c1090032)) (q (w 0x38f435486a71052 0xa1250fc57f1a36 0x287c15e81418282 0x71c50fc3b91b3a) (w 0x6401a810919f2 0x1afc2168ad29453 0xb3c13e8f7d0d86 0x29061db83b503a2)))) (q (q (q (w 0x367414290411681 0x7440ce857f1e02 0xd41b1836d143e 0x4243798a291482) (w 0x1bce50b902b0032 0x71c5b38a7314a5 0x1afc3378d1e943f 0x1a9442c86131fca)) (q (w 0x4022514ca1f109e 0xa145a0866f05f2 0x3f940dc86bf1426 0xd451489b30c26) (w 0x643798a1f1d2e 0x184c7f28f7685f3 0x4242bf82f90752 0xbe600c86f3143e))) (q (q (w 0x25647f284791d51 0x287c17c89450d4a 0x350a17cc0190de6 0x8cc5298f7d0d6e) (w 0x33e46dc8b671e82 0x3f945298a408467 0x6408482f90466 0x15478442338de6)) (q (w 0x259c7d0405583a2 0x361c5458ec085f3 0x340223cc1b90aae 0x3eb416b81af08ea) (w 0x96c15e814f070e 0x8cc6c382f90b0e 0xcdc6dc8f4119f2 0x3fa400c86f316ce))))) (q (q (q (q (w 0x1ade11981090afe 0x328c23c8ca505f1 0xd411980551bc6 0x42437986b70afe) (w 0x4242bf8fe90032 0x8ce1198cfb0466 0x231a17cc3691581 0xa1435281370206)) (q (w 0x140c1d481b91b2e 0x2d9c2bf8ff512ee 0x1ade3838d9688f3 0x215c42d88770b9e) (w 0x1fba379c1b90afe 0x4dc4ed850b08f6 0x2d0477b81031e0e 0x3da401a86f30372))) (q (q (w 0x91c23c86f3050a 0x15fc1da8295058a 0x30b41b48b67006a 0x2b9408480190466) (w 0x641198c2d006a 0x361c0418fac88f3 0x641198035185a 0x324442b423388f2)) (q (w 0x36740f08d9688f3 0x2bea0f0c3590afe 0x8cc0f083591356 0x1412379c0190212) (w 0x389c71f810b14b6 0xafc2bf86f3152a 0x8cc1ac8109076a 0x4245b38a410032)))) (q (q (q (w 0x141600c823306b2 0x8ec60c812f0665 0xd641da83b7048e 0x402407680688de7) (w 0x413411d82850666 0x1bcc0a08a95076a 0x30b40dc857f03c2 0x8cc282835916ce)) (q (w 0x3c2c01a81090032 0x4242bf8505185a 0x30b457140698032 0x228c00c88510a0a) (w 0x50650b806980d2 0x15fc0a08055076d 0x1a400c823306b2 0x1b0200cc0350212))) (q (q (w 0x1a633a80559f3e 0x42635286a911c1 0x5060d881ab0ffd 0x78640486a90ff9) (w 0x42446b86a71299 0x6c40e087f48213 0x199c7cf8f5a8467 0x202435288128a0b)) (q (w 0x228e6088bac8de7 0x4de07a850d026d 0x21143ff814111da 0x160c141801911de) (w 0x20c3e448e18afe 0xb0c1a88e2492cf 0x72c1dc83b7057a 0x4c71e88c09357))))))) (q (q (q (q (q (q (w 0xaf416183511183 0x26ce0e583b9076e 0x4c007800910f9 0xb0c50fc35113b7) (w 0x72c1dc83b7057a 0x3da2514c137050a 0x28a449a8ff71366 0x644d989669453)) (q (w 0x28a437985830506 0x15fc2c182830032 0xd6c2828d9692cf 0x1c1a282c5830afe) (w 0x215c43b87078b9e 0x374a43bc85b0afe 0x347a4c3c3b5130e 0xd441ab8dd3094e))) (q (q (w 0x15fc4d98877130e 0xa0c00c89670a0a 0x129e4b38d970b06 0x6ac3e482bd0fed) (w 0x397c6ce4505835e 0xd6c28288779a3e 0xee41db824306a2 0xa0c00c84a7033a)) (q (w 0x1aa44a444a78b06 0x1a437a496791ba 0xedc0ec82c3057a 0x35fc41c498781ee) (w 0x173c4b349b3929e 0x17344fd89a71296 0x1634264855f0f5a 0x101423281090d4e)))) (q (q (q (w 0x2f7c4ce877307c2 0x1bdc4c2879d16de 0x20bc46b89cd02aa 0x26cc09b8907128e) (w 0x7822afc6ab03c2 0x36cc780855f01ea 0x38ac198455f8b06 0x764729838914b6)) (q (w 0x14223cec3b5076e 0x1eb61a883571cbe 0x157e2c1855f0f3a 0x642af835b130d) (w 0x160c253857f0506 0xd441ab8fda8abf 0x3b4c177879d0712 0x642af8d9d1b2e))) (q (q (w 0x157e2c184a70506 0x261e0d581a50fe5 0x261c3fa81b51031 0x64253855f036b) (w 0x762253c5830506 0x157e1db83b50592 0x24c2253c4a711c1 0x244470c8050a36)) (q (w 0x2e3c3d68ffa930f 0x24bc0768c288f5b 0x20ac74886a51afe 0xb0c37a89870122) (w 0xedc1da81d9057a 0x160c5c782830032 0x147c66b47ad8f5a 0x19d45e686c10d7e))))) (q (q (q (q (w 0x76415e82c30dea 0x261e1ad83b7076a 0xa0c00c8b8f0f5a 0xd5c43b47ad8b06) (w 0x210a43bc35106b6 0x1afc771866f1b56 0x1ddc54c86330c12 0x643fa851b0b22)) (q (w 0x1a24d9c8490b06 0x347c4d9885b130e 0xa5470782bd0586 0xedc1da885703b2) (w 0x21dc2c180190abe 0x6d414187ad1096 0x1a62c182830032 0x33b42afc1cb1949))) (q (q (w 0x21de0488e930f5b 0x21da4c3c51b11c5 0x21de034835106ae 0x11bc3f7851b0f91) (w 0x26ce2c6858f11c2 0x21dc4e6cea5076d 0x1eb468f487780d2 0x21dc034835106ae)) (q (w 0x832034c069139a 0x1a468747ad86aa 0x3a341c34069894e 0x276c3548d1a894f) (w 0x320413c8c2a90ef 0x347c2af87cc939b 0x154c2af88909453 0x16442c6846f203e)))) (q (q (q (w 0x3a4c2bf87209483 0x205c28d8974948f 0x26ac28d87f694a3 0x26ae1ad83510abe) (w 0x248a4c3c9870ff9 0x157c3f14a779d22 0x3f02544c08313b6 0x15844994a8b9906)) (q (w 0x1f222b0ca8b1056 0x37f2545c08316a2 0x2a362c8858d0aa6 0xafc7ca830f0de9) (w 0x1f8a54acbcd1832 0x407254eca7708de 0x2b062c6901f0af2 0x33b4569c1cb0f39))) (q (q (w 0x285c2c182830032 0x154c5284ae3876e 0x59c13449b39366 0x276c528ce3f163a) (w 0x14340e58ac1057e 0x242440489350f3a 0x2b961da83b70b06 0x29464908a511121)) (q (w 0x16342818a951b65 0x160c15f8a510aa6 0x14344a14a51876a 0x2b9e3508a95902e) (w 0xedc0ec8a511582 0x285c571857f15ca 0x2b4c2c182830032 0x160c1418019076e)))))) (q (q (q (q (q (w 0x402c54e4a51942e 0x1cca54ec5910b06 0x20f45144ac18592 0x2b0241ec0950abe) (w 0x20f42b04a29857a 0x646a6858d153a 0xd6c1a885830506 0x26cc546456194a2)) (q (w 0x154c5208932907b 0x2aa4d9c58d1a96 0x26fc13f82d31c5a 0x119461286430a12) (w 0x360c2c7898f1452 0x26cc4d588e11a96 0xa0c00c8561107a 0xd6c1a88a170b06))) (q (q (w 0x2a242ab456194a2 0xa0c00c8db30b1a 0x4dc4a1483d8b06 0x163441e8553102e) (w 0x15842bf8d871b66 0x64528835106b6 0x1e722b0c5830506 0xa0c1db81cb0032)) (q (w 0x2e0c08b479d99da 0x2c7417081670662 0x26ae15f86f4907b 0x53c7848a8b14f5) (w 0x26ac1678a590e72 0xa0c00c81d9107a 0x1e742bf8ad30b06 0xa0c00c83b7076a)))) (q (q (q (w 0x29da39cc9cf0b06 0x66c048880501ea 0x21646bd8b808f3b 0x53c3ce885d0d3e) (w 0xa0c00c87cf0b0e 0x1ce41a889cf0b06 0x1a7e50b85610efa 0x16046de80912031)) (q (w 0x2c2a34fc5830d3e 0x38945238d251c76 0x1e7619b87f71c7a 0x115c3ce8ed31f41) (w 0x1ce41a8835b0d3e 0x15843be8775133a 0x285c2c182830032 0x8ec3ac8fa08ac3))) (q (q (w 0x285c2b08357076a 0x6fc15e87cc8ac3 0xd5c28287f51a3e 0x6741db83b906a2) (w 0x160c14180190ac2 0xb0c0e58d688a0b 0x1a7e0e583ba8ac3 0x24449247398586)) (q (w 0x1e7435086ea8f3b 0x2384236898e8dd7 0x1e762c1858d0b1e 0x1f3e0d781bf0fe9) (w 0x1f3c3e681ab0f91 0x1e961ab87a48f9f 0x20f64ed86a11121 0x1a603485051a15))))) (q (q (q (q (w 0x2992282c1cb1829 0xe9c03449ab8f22 0x26fe35489249367 0x446088811303dd) (w 0x181a514c1fd1c35 0x2458c4a4184ca 0x247204a478f22 0x234a528c00f0402)) (q (w 0x2d1c46f49bf937e 0x29ee354883294ef 0x237446f8d510fad 0x8ec1da4a8991c6) (w 0x38fa545c32f1732 0xed419883330476 0x291e1ab8a46951b 0x235a54ec27d059d))) (q (q (w 0x41c5aa4ac182ae 0x2e641148dc895a7 0xa7e14f8b2c8453 0x2b8e5b88991105d) (w 0x171a327c2590c9d 0x2bc610c8ae5848e 0x13257ac2650251 0x1ff209dc14b0276)) (q (w 0x10740274a899512 0x38b2053c0a7015a 0x9fc76f441d849a 0x2bee18a901495ef) (w 0x406258ac3191f6d 0x178c4514b1b8afe 0x2c760688e309147 0xd2a22ac64f08a9)))) (q (q (q (w 0x16ac129434b8582 0x16ae1ed8f5684a7 0x39ea57ec90715f9 0xf4c2d54b3386b6) (w 0x2cd61608dac8b57 0x12825a0c1a51afd 0x10ac57a44a187b6 0x2d2613c8e8c95eb)) (q (w 0x1ff2596c5cf1659 0x36ea5a6c7d7037e 0xd441db4b558586 0x291e5238a8c96b3) (w 0x2dc2546ce7d10a9 0x20c42a4b5b81ea 0x2dce1e5865696e3 0x276a5bec9e911a9))) (q (q (w 0x5bc6764b8f8d4a 0x1f8c0d3880882df 0x91c5994ba5909e 0x2e3c75c4b3383fa) (w 0x2ece0b28902971f 0x268e6c589a31369 0x38325e1c21114bd 0x142c46c4bcb843e)) (q (w 0x278c42848d591aa 0x23620dcc1b90fca 0x20c24d6c8e3135a 0x260c5dc49e3833e) (w 0x2f8e1558dca9773 0x29a2043c1d7010d 0xd5c5144af195e2 0x2f961588a689453)))))))) (q (q (q (q (q (q (q (w 0x19625fdc5cf0e91 0x2ff65f58e3d0f22 0x238c46f8b2d11b9 0x1fe03f86d29807) (w 0x216c4288b2d0f99 0x1b0c30489a28da7 0x23544714b2d8cbe 0x304604287d6981b)) (q (w 0xac41dd4c1791a6 0x3c4077807e9833 0x307e6e3879080ff 0x39ca612cca519d5) (w 0xa241c34c2985da 0x9547464c33865e 0x30ce71f8c32986f 0x1f5c4c38b4d1805))) (q (q (w 0x300e1788e72969b 0x211261ec34d1789 0x76a624c1410466 0x318605780ab00da) (w 0x1ff2632c1bf0fb1 0x2c92636c8cd0382 0x297263ac2ef162e 0x2b2356c6af0d5a)) (q (w 0x2c5c5614c8380da 0xbb43a981ec962f 0x9240574c918712 0xe2417681ea9957) (w 0x1c5c1d74cc98716 0x333604889be8e2f 0x334681681b11b39 0x50a632cc650ffd)))) (q (q (q (w 0x211266bc0dd038a 0x12ec32d47f18fe2 0x6ec0d888189a0b 0x6c42d447f18fe2) (w 0x175c4714d2590da 0x354e15a828e9a97 0x330258bc2ed162d 0x3645d44cc18c2e)) (q (w 0x355e18786c09753 0x33b26b8cd3111d5 0x10926bdc1db015a 0x3aaa6bfc5eb0092) (w 0x35c32e4d8d83be 0x7043e440d581aa 0x6c46914d8f8386 0x233435388f89b27))) (q (q (w 0x3656446857291f3 0x1b02257c4b7095d 0x30f43fa4b2d965a 0x6a44024d9b90ae) (w 0xa4c1218c369b57 0x18644de4c378522 0x17b45bd4dad87b2 0x34163368d049b73)) (q (w 0xbc46ddc4bf0cb9 0xf4c1e389c69bc7 0x37c658a8f749bd3 0x22345e48ac50145) (w 0x2b1613d807c8147 0x32626f9c2031ea1 0x546624c9984be 0x3aa6fac3cd0796))))) (q (q (q (q (w 0x37e60a2814b0622 0x22ca6fec6130235 0xa446754e01957e 0x6b40d187ca9c1f) (w 0x385604287e28f97 0x3ad44284e1b909e 0x33aa3e7c7cf1016 0x6c44774e2d8572)) (q (w 0x38ee0d4880a9c63 0x70c3ef4e4191e2 0x23ba72fc92711d6 0x213a0e1c7e30386) (w 0x68c4174e319c62 0x67c4224e65909e 0x1fca737c8250ffe 0x333c4774e738352))) (q (q (w 0x39e61a08cbc999f 0x262273dc1a911d1 0x1f6273eced901e6 0x3a6e4228e8f810a) (w 0x3a8e1ec83db0ae5 0x1f9275ac66b1769 0x363e6c7880b037a 0x251274dce9b11d5)) (q (w 0x113c6ca4eb79c62 0x276a6cacc3f0b4a 0x1f1275dc2c70582 0x113c58047c58892) (w 0x3df43e24ebf8892 0x41471e4ec18886 0x17fc16282bf0766 0x3aa2082c44f0f8a)))) (q (q (q (w 0x3441fe43b39ee2 0x17a45bd4ec3800e 0x3b4625f82f49d8b 0x38ca3dbc0d10f6d) (w 0xd947684ed986c2 0x2f3434c86570cb2 0xdac5888d68979b 0x39ce0d18e729da3)) (q (w 0x30626b4c2b11ad1 0x1c7471e8c1986d2 0x1f7a76dc1c719f2 0x3b7e475884b035a) (w 0x23c441881a310a1 0x34432e47f18fe2 0x360435f4831998a 0x2f2c71e83350ca2))) (q (q (w 0x1cc0878e89043e 0x66a6c0c57b0032 0xaec6114a319462 0x308e3098c229dc3) (w 0x16942278c2f0ae9 0x15ec4a24ee5987e 0xf6462c4ee98d52 0x212c236885698b3)) (q (w 0x184c6bc8b009dd7 0x22c05a8ab89def 0xeb40be8345011e 0xa9c15187410de2) (w 0x360c50e83050efa 0x3a6477b894b08da 0x23bc417884f072a 0x251c43d8925129e)))))) (q (q (q (q (q (w 0x3b942a686a9120e 0x2d62c18c591dda 0x1aa44928b8d1295 0x5243ce87771532) (w 0x108c27d8791061a 0x19641208d290b9a 0x1aec61c89a716ae 0x306c1f886090c36)) (q (w 0xf7c2a68c3f0b4a 0x3ba405a85710ade 0x19bc71e417d9dda 0x646a6858c868b) (w 0x21944c282bb0ee6 0x160c1be80850336 0x6477088648de3 0xe0452e8d4d010a))) (q (q (w 0xa542c1837d0de2 0x3b421f85008de3 0x184c6118c210de2 0x16da378c84f124a) (w 0x182408d85a104de 0x405c4c18a99171a 0x360c2e787730eee 0x23bc4a486f11296)) (q (w 0x5f43548925129e 0x2d42b8856f07be 0x2d6776854d1dd2 0x3ba20bec6131dc1) (w 0x2d61be80b519a2 0x1bc66c78c6511e1 0x1ede27d87b71405 0x1b664ec86d91a19)))) (q (q (q (w 0x3b94453c8a7161d 0x28762bd866718b2 0x2a645c68609087d 0x24944a58d830eee) (w 0x1a542e68ee70d52 0x3124773443f8cce 0x3d8c67a8fcd087e 0x303c2f384150a02)) (q (w 0x15ec3db8a1d0ae2 0x199c52b86951676 0x3bb41be854d016a 0x10fe53d8034816b) (w 0x31647768ee51ded 0x1c7450947b78af6 0x74461686091946 0x3cc54c8809171a))) (q (q (w 0x360c18287e30eee 0x6942368e99010a 0x213c45e89490b9e 0x253c4a2882f1296) (w 0x153477286a9124a 0x1edc21f8eed0af6 0x3bd43e7443f816a 0x1e763ce8a5d833a)) (q (w 0xd1253dcea5163d 0x46c35f82c5057e 0x22121a2c6131846 0x1df43b988859ea6) (w 0x29743ce80f30682 0x213c4a2894f1012 0x1c741b489da8f3b 0x1e740e38b6719f2))))) (q (q (q (q (w 0x249442788bd160e 0x15c460783450d52 0x2d4776854d087e 0x307c198443f8af6) (w 0x43c1ac80731d12 0xd1c1a78ab880e7 0x3c44d7808b04e2 0x2a640f0862f01de)) (q (w 0xc143bb901700e6 0x360c74c85cf006a 0x25244d981a508da 0x2514417894b109e) (w 0x251c43d8925129e 0x1edc77286a9120e 0x2d4776837d0a9a 0x303a078c43f0af6))) (q (q (w 0x2f2a138c571068a 0x38521a2c5a517ca 0x213c4d98035186a 0x3c43548925128a) (w 0x3c605a857b087e 0x2f341b28beb1c79 0x3c43338a571676 0x2d6776837d016a)) (q (w 0x3afa078c5231441 0xec21a3cc591dca 0x15c41a3434f98f6 0x10d42a5443f8eda) (w 0x1aac77285751292 0x1ddc54c887b128e 0x11b42c58775133a 0x148e4a2854d124a)))) (q (q (q (w 0x173c4da8aed1409 0x148c6078db11292 0x11b42c58775133a 0x3c44a2843f1296) (w 0x15343548925129e 0x2d426b85031dda 0x148e26b8cd881e3 0x3c477686670a4a)) (q (w 0x3c42938c0f016a 0x15ca05aceed016a 0x3c61ea83d70af6 0x2d61be86c50169) (w 0x39cc3fa81b31031 0x15ec2bb41b39cde 0x15de7798cec8a97 0x68c47e458b9a8e))) (q (q (w 0x55c625462f9076 0x1fa410487d48f3b 0xba412a87908f6f 0x2bb604888ae9573) (w 0x2ae61c58ab90711 0x2f3611181131649 0x2cc4031816703d5 0x2471140639702)) (q (w 0xfe411085ca97cb 0x59c0f58386983f 0x2f340314c6593ca 0x31960b48c64979b) (w 0x2282686c64f001d 0x110c5304d8f8122 0x354c3c84e23889e 0x3cec80b4d539982))))))) (q (q (q (q (q (q (w 0x2574708885d0362 0x2c6c3508cf311fa 0xba41798d531c92 0x15cc26884dd0cb6) (w 0x9842bd8d951c46 0x3f0a724ca170a9a 0xcfc5914e6f8d42 0x2c6c3508fc09647)) (q (w 0x392473780349ce7 0x134426e8efc9c93 0xd475f858a9cdf 0x1124751854b136e) (w 0x39bc2b9844308a2 0x38f2224c2ef1b2a 0x22346268b3b13e6 0x15cc3a784d109ba))) (q (q (w 0x3a1a228c2611c46 0x134426e8c4d1676 0x180c35c8e8c8b17 0x351c2278c4d0596) (w 0x318c3a7885f09de 0x8240798a2c8597 0x217440b82950466 0x23f44b4895d1196)) (q (w 0x162c2b986a10f8a 0x114400c80350596 0x15ec6ca8a171d46 0x137458742cb9c92) (w 0x162e75185730e9e 0x162c7118e730069 0x392450b82cb0d73 0x38f2165c57b1b2a)))) (q (q (q (w 0x351c08282c51ee2 0x113c22187c50bfe 0x161c0c18a72820b 0x22346268fca93e7) (w 0x4142b984d109ba 0x31341628a12820b 0x217c2778f67089e 0x1ae44f981050e9e)) (q (w 0x39242a582cb142e 0x258a082c57b1b2a 0x1a6432d83271a7e 0x3b042b984d109ba) (w 0x2d45898ec51a36 0x17fc2f48e3c8597 0x113c760863f1782 0x318c3a7885f09de))) (q (q (w 0x4147518e490596 0x87409442cb8af6 0x3a140888c030666 0x40f401a825704c6) (w 0x113c22185ff0c06 0x392405a82cb0b16 0xb2e2bd81051b2a 0x3b042ff8e8513a1)) (q (w 0x388c221844f0f8a 0x39546148af48d73 0x17fc3018d471d0a 0x15cc22784430d72) (w 0x365472482cb1cde 0x354a082c1050af6 0x196c1748d8f04c2 0x3afc2b984d109ba))))) (q (q (q (q (w 0xb2e6ca8ea3124a 0xa5459182611e89 0x28345fc87751142 0x252c23685cf1b06) (w 0x25244278e310596 0xcfc2bd8d95128a 0x235c492854d11de 0x4144a788bd016a)) (q (w 0x2b5414a90168f8b 0x173c6c78edb14ba 0x2524165894b0146 0x15ec7518d95128a) (w 0x152c2a687c5109e 0x253c05a88d7124a 0x206c45040a3820a 0x388c228858a8597))) (q (q (w 0x213c2bd8d951b1e 0x41446b89250146 0x1c4402c40a3816a 0x1d6438086dd0406) (w 0xd241a1877d0c1a 0x28346c18b89066e 0x1ae44a54059853a 0x3b644048ccf00b2)) (q (w 0x251c2a688ef0892 0x2514177895110f6 0x388c45089251b2a 0x28c737857b0ae6) (w 0x26cc08280b511ae 0x25142b98e231142 0x235c0518e6f0af6 0x2c1a02cc0b5020a)))) (q (q (q (w 0x210c04287d7186a 0x145c3a090388147 0x1df415182a70a26 0x173c6c19017135a) (w 0x153421a834711be 0x233c46d88d310ce 0x236441181bb11c6 0x2d402c8ee511ba)) (q (w 0x237c2e78b2e820b 0x137435f86090c26 0x6ec46e81050aea 0x1642a688231dca) (w 0xcfc2bd88d911a6 0x2d447188b1119a 0x1f5c0be8018820b 0x163c2c6846f130e))) (q (q (w 0xa541d8873f1416 0x21820bec8d91846 0xbfc183831f1be6 0xeb415182a70c56) (w 0x1d04397899d0762 0x237c6c1877d0eea 0x303c42181b102fa 0x233419f810502e6)) (q (w 0x219c02c86ab0a9a 0x238c45888db11a6 0x41605a857b11b2 0x3b940ddcc591ded) (w 0x3db2153c57b00b2 0x9bc07d89830da2 0x405c3b9808b011e 0x11b42e78d83060a)))))) (q (q (q (q (q (w 0x55c0d282a711be 0x208c77288dd1086 0x219c02c86470a9a 0x22c446788d311ae) (w 0x2d42bd88d911c6 0x2d446981050146 0x316429188a68147 0x2cbc46f40fb8cce)) (q (w 0x17342f3860918da 0x295c34a8f8106ce 0x3d8c3a78b391c7a 0x153407d8571181e) (w 0x105c627866711b2 0x4162918b0e81f7 0xa9e74b866718b2 0x2ce47c1836517f9))) (q (q (w 0x105c07d82a7181e 0x234c2bd80a30cce 0x1cea051c059016a 0x3cc5a040fb8dca) (w 0xd1e40288e1054f 0x112602c857b1dc9 0x3a544ec8b230e75 0x114649585cf1172)) (q (w 0x1f2c40c81b70f99 0x1c54228892c836f 0x82459144519262 0x27644aa898b0e76) (w 0x3732289c33f141a 0x298425084330576 0x279a250c6131602 0x173c3cb82030f16)))) (q (q (q (w 0x168416b84a1125a 0x388c2ba888d1a0a 0x24ac42583470032 0x2494498882b1172) (w 0x1621a3cc59124e 0x3cec1d841bb8376 0x1cdc23f8f168943 0x145e130833f0942)) (q (w 0x3e6414782b30a11 0x145c42d80850fde 0x15d468282d705d2 0x145e02c82611c46) (w 0x215c4c782a71021 0xa9e4a5883512ae 0xa9c2898a0d12b5 0x145c01a8019157e))) (q (q (w 0xa5444942a78a9a 0x21042e790170122 0x232445f88c3118a 0x15341a381bb054e) (w 0x15ec22480a300b2 0x225a153c57b0fe2 0x405c14a809115aa 0x6ec42288f70b9e)) (q (w 0x23ec47a88eb0a9a 0x28c15387f111e2 0x3f520ddc57b0892 0x6c442042a78a26) (w 0x38ec4284347917e 0x3b2c3c845138466 0x984147838705d2 0x27b42f288ac8a2f))))) (q (q (q (q (w 0x152e1f885a5134e 0x308c07982951459 0x114474a884b100a 0xb1c67644519172) (w 0x1afc33788ad0ae7 0x3f5a2c5c6131846 0x283446242a7854e 0x11442c582a7117e)) (q (w 0x642a5851318f6 0x1d4c22a8517006a 0x28c607856d0a9a 0x3a3a153c0590376) (w 0xe1c17487910566 0x11545838261051e 0x6ec15388eb108a 0x294a0ddc0590146))) (q (q (w 0xa9e53182b9156a 0xba415582b10a11 0x11461308387051e 0xb4c25f8b1d07f9) (w 0x34141c4881d0a7a 0xb0c15e850887fb 0x180c2278fb48a27 0xe2c722816b00ba)) (q (w 0x17e435f451798b2 0x17fa2c5c6510a97 0x30bc2ba8443089e 0xed412485168bcb) (w 0x162c0ec8bfd0a26 0xba41798b1f0ca2 0x15ec2f28c5907fa 0x112477b84510032)))) (q (q (q (w 0x16405181bb18b2 0xac43c843fd8af6 0x9841c3828f05d2 0x27b42fc8f8088a3) (w 0x26dc1db8b1f0a27 0x9040194517870e 0x195c27784fb084a 0x12942c5811b0d76)) (q (w 0x10c0c181cb0716 0x27943c88b1f07e6 0x15c42bd851705d2 0x11543a98271181e) (w 0x16405181bb07fa 0xff422a84510032 0x6ec05180590af6 0x6ee121806e8087))) (q (q (w 0x3f621fece3d1355 0xf4428444558af6 0x135c6268b3b161e 0x15ec62c845509a2) (w 0x10c33380a30892 0xa3c00c444980b2 0x17e45a28e3c88ab 0x3e0c59c8c4f0c36)) (q (w 0x11245db8c0f0cce 0x10e02c80a30086 0x405c051c26f1a6d 0x237c6c185cf0ee6) (w 0x3b942d088dd1dee 0x1642a685e518b2 0x210c0d888e311a6 0x2d4466857b11b2))))))))) (q (q (q (q (q (q (q (q (w 0x261c2e6874884df 0x36044d3860911be 0x1641f88c3f1836 0x15ec46c88d30086) (w 0x19542804449816a 0xd343fe810f1c66 0x10fc610811b066e 0x1642a6861302fa)) (q (w 0x6c447188d30086 0x2d42bd88d91086 0x46c2d08f2a82fb 0xa745c680350c12) (w 0x405c4c18a99052a 0x360c2e787730eee 0x112446e817d11be 0x6c41378571181e))) (q (q (w 0x23342bd88d91086 0x2d42a688d311c6 0x85c63a417d80b2 0x9942848111164a) (w 0x110c71186031dc6 0x17947728575089e 0x1640218ed31cde 0x144c1bd426f8af6)) (q (w 0x395459280ff042e 0x9bc0318b810226 0x3fe021805902fa 0x184c15c8e090521) (w 0x16dc14a8e0282fb 0x237c23685cf0c6a 0x3b942d088dd02fa 0x1dcc4c188d30bca)))) (q (q (q (w 0x261c2c687771532 0xd403987fd0356 0x210c1d388e300d2 0x3fc02c857b11b2) (w 0x5f62a680b50086 0x30d45a68bef1511 0x1cc0be8271068a 0x15ec46c8069006a)) (q (w 0x3fc02c83a7016a 0x14f428040738086 0x2d640898a4682fb 0x9bc4db8bcd00c6) (w 0xbbc1c38ed304c2 0x1ce02180ff00e6 0x1d3c59c8b131a35 0x199c2b88f63181e))) (q (q (w 0x225442f8a1c81ff 0x258c02c80730576 0x164021807301fe 0x2143eb8105016a) (w 0x15ec62c8ee51086 0x10c05a88d301fe 0x2d602c80730cce 0x3a1452b84f30661)) (q (w 0x339c1778efd1da6 0x10c03980b50cce 0x1aec4dc404380b2 0xf341e580f10cae) (w 0x2d1419840438086 0xa4a02ccfab1c7e 0x30dc01a4073865a 0x3c62f48c1c816b))))) (q (q (q (q (w 0x2dca07fc0911155 0x37c44204105879a 0xf3459041139d3a 0x22a4335882884df) (w 0x19ac12188c084e3 0x179c13e86950d36 0x2cea1a2c5ab19d2 0x2c0c1a2443f8cd2)) (q (w 0x15a4454826f1442 0xd1633381050aca 0x149434a85e71441 0xd163338105068a) (w 0x112624886370235 0x22f2227c59b0d31 0x3f64a4893501fa 0x13ce0cd89911d61))) (q (q (w 0x181a289cead0fc5 0x94a28bc2611c8a 0x94e31a863304e6 0x146628a85190e95) (w 0x2fe2292c08f17a5 0x15c62e685c11e4a 0x162e055807503b5 0x119e23385510b1d)) (q (w 0x3b0a2d5ce3303b1 0x301c1d845e58afe 0x1400681168c1b 0x13240618ab6822f) (w 0x276407d81228187 0x162e2c580ae81f7 0x2d8235cc6731769 0x66a368cb9104fa)))) (q (q (q (w 0x3be0778123016e 0x3ae2380c1b110b1 0x2162388c36906c6 0x1dd6409874b8356) (w 0x6623c5c1890151 0x3b3401a47c5813e 0x267456b8b0a8f97 0x2e8240cc34d0dee)) (q (w 0x1ab4265830908e6 0x1a242c8858d0ba6 0x1cfc4ce8a0b0d16 0xd344ec80fb0e76) (w 0x1c9416f4309853a 0x2dac2cf42df8cca 0x1b8c4b544cb83a6 0x3e8448c8295053a))) (q (q (w 0x24fc09b88588ba7 0x1f44409874b0e9e 0x1ab648c8b0312b2 0x14ec0848e230031) (w 0xf7430c86c30afe 0x2534356858307b2 0x1ab42be89588d5b 0x24fc09b88128d5b)) (q (w 0x1c964ac857f0032 0x84419780730665 0x1e04219474b84c2 0x27242c38a611c46) (w 0x34d43a548298c36 0x350a3a5c2610b5a 0x3e843a582611c9e 0x1c9421e474b8212)))))) (q (q (q (q (q (w 0x204c0e088ab087b 0x3fa449c5830032 0x21642be892f0e96 0x164c6dc8a2081ff) (w 0x22b67c585a6914f 0xcc417680cf071d 0x914019438f85da 0x1ebe32f87ae9187)) (q (w 0x23c2462c35f0661 0xd4c198406980d2 0x46c2b486c292c7 0x1e5428b498b8afa) (w 0x26ae2be85179ac2 0x2eaa1d2cc650749 0x169c22449ad8446 0x15f46cc86410c86))) (q (q (w 0x27ce00c8fa2936f 0x11d205ac0910169 0x2f216ec2dd02aa 0x3e445f84a0d8fa2) (w 0x19d47c08698943b 0x29866d1885a948f 0x4400a89651201 0x110c21949658016)) (q (w 0x2ade4fa8be49513 0x1a741218f811d19 0x18f431d84810ce6 0x2d14517469d84ea) (w 0x2cbe63d8e0095eb 0x2d3635c8b211721 0x2a9439f8a0b133d 0x249c72f82af113a)))) (q (q (q (w 0x2d346cc84650fbe 0x3a4c31086d1166a 0x176c53686b911d6 0xcdc5da86751716) (w 0x1d441ef499f942a 0x1b445c88e3d0c3e 0x2e2c33a899f0902 0x2ed435c85db14da)) (q (w 0x27ec2f48e9e8d73 0x9d42d38ad0933f 0x184c4cf8bb70c86 0x26e24cfc6b91b42) (w 0x1c9c6bc4a158c26 0x120624384810ce6 0x1c9e57184f311ad 0x12064cf8a150901))) (q (q (w 0x267e30989b91af1 0x28562ff84410235 0x169a552cc4f1c5d 0x12043098aa5176e) (w 0x6a451644818d72 0x3a5469b46b981e6 0x186c3188e850f3e 0x2edc2d0892b0c12)) (q (w 0x17342d388eb053a 0x17e474189be95c7 0x2b8c44e8bb70c36 0x2a942d38a5714de) (w 0x1a62240c481125a 0x2b8e33a8aa5968a 0x120624084171c5d 0x24ba59ac1a91cf9))))) (q (q (q (q (w 0x2d3667886a51ee6 0x2d862be89250b2a 0x24925b9c34d1009 0x10442e24b4d969a) (w 0x16946354b899762 0x2fe25c8c57d124a 0x3b7c47585710e2a 0xeec6b7802f12f2)) (q (w 0x91c24483fb1ae6 0x106c2fa89c716c2 0x15ec5c88b890b9a 0x11942be892d1202) (w 0x26ac67545718b3a 0x24044df8b611ae6 0x16741dc49798afa 0x1e7c5dc829096c3))) (q (q (w 0x2d8447582a90c6a 0x15c449585cf08ca 0x25e42d08931125a 0xec25b0c57d0fbe) (w 0x1d644758edf0e2a 0x24cc4e48e8308a2 0x26fc350820304c2 0x1e7c3a089830b6e)) (q (w 0x2d8414a86350f52 0x173c2ca8465124a 0x15f4498892d1256 0x15c44bc85a70b42) (w 0x35ca2b8c57d19d6 0x24042ca8571169a 0x75c1dc45718afa 0xa7456a889c92f3)))) (q (q (q (w 0x26fc44ec97911d6 0x3b225a6c2950afa 0x32aa5b0c8b90e2a 0x1bf44974b918ae2) (w 0x1a843528b451266 0x2eae4928313137e 0x20ac39b898517b1 0x74c0e683b1100a)) (q (w 0x2eac7494bb1833a 0x25e44758bb11722 0x212c4968b4d066e 0x15f4492857b1246) (w 0x1a94769892e9723 0x2e445548925137e 0x350a5c8c57d12f2 0x1a94499892f0b4a))) (q (q (w 0x2eae49289bf0d42 0x22a25dcc1d70775 0x15f461f85650d76 0x262a5e6c5a50af6) (w 0x2f342cf8caf0c32 0x1a94499892f0b4a 0x2494480857b0d42 0x262e2be892b0ae2)) (q (w 0x74c5b9cb731761 0x2e445dc88eb1316 0x212c2bd8923124a 0x15f44968b4d1262) (w 0x74c5b988ea9317 0x91c3cc4b7383ae 0x27b45e68e930b3e 0x26fc35085a51266))))))) (q (q (q (q (q (q (w 0x15f449289010af6 0x15b44994b918ae2 0x24945c88c6a9763 0x2dcc2be892b0afa) (w 0x212c498892d169a 0x15f4492857b1246 0x11c386498b9316 0x2eac4c54b919442)) (q (w 0x2a224c5c57d1256 0x3df44e4858700ca 0x1e1c5ec88049757 0x164c2b68a211056) (w 0x15ec49189251202 0x2cb23c3c57d1096 0x20125dcc59f0a06 0x2f640fe824b0e1a))) (q (q (w 0x1e1c41585ef049a 0x2ee42c9856d0aca 0x273c4df86a11266 0x16c42e786350f52) (w 0x24b45a68b731316 0x24c44258923124a 0x1ea62b8857d0af6 0x9340fe824b0e19)) (q (w 0x2f643c388050bde 0x212c2bd8923124a 0x15942cb85930ae2 0x1e1e2be856d1056) (w 0x1c3c2838acb1369 0x182421d847d0eb6 0x11f647f89291b16 0x2a6423e82951139)))) (q (q (q (w 0x1e1c37b86f9133a 0x24042c18a210806 0x15ec4988923125a 0x16c43d480950afa) (w 0x11f62be892519fa 0x33c43528bcd125d 0x2494480847d1256 0x11f62be89bf0afa)) (q (w 0x40c40281011171 0x1a12080c0ed01ea 0x13ac51c87b315ae 0x1a8449989c90202) (w 0x102c2068405137e 0x12cc49789311096 0x15f4492857b1246 0x268c05187b28a0f))) (q (q (w 0x169449585cf136a 0x3bf45a9865f0b42 0x6a458f88ea8147 0x1ef44e7819b033a) (w 0x3d432f866f1616 0x24c440288b90682 0x24cc05186c10b63 0x14444df86a10a92)) (q (w 0x10d421d84cb100a 0x12b4497850713fa 0x24042c184ab0966 0x248c49288ff1252) (w 0x15f42bd89311096 0x2fd467b4435812a 0x132a21dc5110682 0x22e421d880518ae))))) (q (q (q (q (w 0x24c442589231202 0x249435089330af6 0x10bc301443b8afa 0x27dc749823b154e) (w 0x4cc09a866f0eb2 0x3d942cf8dad0c32 0x15f448081d30996 0x3cf2099c2ef1392)) (q (w 0x2cc436185f902ce 0x273c5ec882b1702 0x201428884e90ed2 0x40421d82ef0266) (w 0x1a94499892f1392 0x248c49289bf0d42 0x15f42bd89311096 0x144407a84e88267))) (q (q (w 0x11f421a8132826b 0x15c42be892d0f52 0x24bc3a681008267 0x26fc35086a51266) (w 0x22e4080c0ed124a 0x23aa217ccf709d2 0x754101821916c2 0x2dac495859f1e42)) (q (w 0x19bc30c89b51d26 0x272436086c30cbe 0x1a9449786a11266 0x1da451c872f0f66) (w 0x212c49189251202 0x10bc2be857b1262 0x15f42bd884b1246 0x41c096904c885f)))) (q (q (q (w 0x272449782ef1eca 0x15ec096c9250d4a 0x266444444358afa 0x33f221dc8b90e2a) (w 0xaa421d89bf086a 0x7240ea882b11d6 0x10bc281859f033a 0x15ec4258923124a)) (q (w 0x4132217c57d0fbe 0x1cdc08383b1066e 0x66c17789851eca 0x1a94080892f1da6) (w 0x33f42b6882b02ae 0x15ec4258923124a 0x1a845d841018afa 0x40421d84359056))) (q (q (w 0x26fc49189250552 0x4062be884b0af6 0xedc1dc8bab14a5 0x4044758cfd08fb) (w 0x26fc2cb87df124a 0x68421a41018afa 0x212c492842f0202 0x33c2080c57d0fbe)) (q (w 0x165c23e442f8afa 0x3b4c2ee44358afa 0x23ac154843b05de 0x15b441581a1086a) (w 0x24bc3ef884b085e 0x15c409981010966 0x24942bd8923125a 0x15f440289bf0afa)))))) (q (q (q (q (q (w 0x10be2be89be8203 0x15f44808c5716d5 0x24940e4859f19fa 0x4b421d44358afa) (w 0x167c0ea88eb0552 0x24cc361861916d6 0x10d441581a10d42 0x24044028101085e)) (q (w 0x212c4918925125a 0x4cc3ef85710af6 0x26d449541018afa 0x3bf45a9865f0b4a) (w 0x196c16b8474825b 0x4b445c85b10682 0x1a844ce892f1266 0x2f7c37b84ab0966))) (q (q (w 0x47c492815717b2 0x4b64df89310a22 0x65c0a780a30b61 0x1c03d80e90982) (w 0x19bc33686090c32 0x1b043618753074a 0x24cc497856d1392 0x249448086a10d4a)) (q (w 0x15ec498884b1246 0x26fc096882b0afa 0x40408f81a70a22 0x248c49681330fbe) (w 0x15f42bd89311096 0x4062d289aa8147 0x2d4208fc2570efd 0x36b4581412d8352)))) (q (q (q (w 0x24cc3338a6f0267 0x15f449289010d42 0x15f44928c6b0146 0x10ee2be8e2e886b) (w 0x11f64e7899b0259 0x24cc333813314ad 0x15f449289010d42 0x141e2be8e2f0146)) (q (w 0x1202099c1330d31 0x33f45f58e9306ca 0x1a4c125857d124a 0x10d405185070d1e) (w 0xbbc734806a886b 0x15b40e78a2480d7 0x141e1478b068903 0x9845b68451145d))) (q (q (w 0xed22b8c6c11392 0x16c66e38a911866 0xa322eec48f0c85 0xe4057428d8c7a) (w 0x281c1188dde8d0b 0x1a4e15d87950d0a 0x3a34022824b19ad 0x1a4c7148de1140e)) (q (w 0x19144828795051e 0x67415d86850462 0x1a4e0d1884c8d0b 0x3bd44768685105a) (w 0x6c44264685833a 0x24dc60a88ed0e1f 0x6747808685093a 0x1c560d4884c8d0b))))) (q (q (q (q (w 0x67438a8c1511d9 0x1a1634288070e2b 0x23b23a6c19d1829 0x1d4e3a686938d26) (w 0x114c0238c870995 0x127432180ad015e 0x201c3a9882d0032 0x1a140ce89050e2a)) (q (w 0x37bc0c48ab28d0b 0x1c5603b8b6b0996 0x1c523adc0390152 0x1d6c118818f0136) (w 0x21340d4880701c6 0x1d34476819d120a 0x127478086851efe 0x1a1638789368137))) (q (q (w 0x26e3a688ed0136 0x26e04d87531059 0x2134387c0910869 0x26c1dc82b7113e) (w 0x6ac4264715833a 0xd8c4038715126e 0xee238ac19d076e 0x329438a87210586)) (q (w 0x1a4e3498715833a 0x1d362c986ef16d5 0x512377c56b0ddd 0x1d4e64380471bc2) (w 0x274148823d0299 0x38426587211e22 0x3c040f3818f0ea6 0x37437789050e9a)))) (q (q (q (w 0x21340d48807140e 0x1a4c416871511da 0x213421a8f8d033a 0x6740c741e78136) (w 0x63e349882d00da 0x35cc3908c011905 0x193c0c780e501c6 0x67448281e700da)) (q (w 0x201c349882d1e02 0x1c54476884d0352 0x63c01c8c04831f 0x6a440380e51ae6) (w 0x20b438a88ed109a 0x132a0f3c9050d26 0x35cc0f38077031a 0x1a4c416890501ca))) (q (q (w 0x23b442681a9100e 0xb405a41e78e2a 0x1d340a681451566 0x201c0c7803903ce) (w 0x241442681a9086a 0x23b4780809b033a 0x63e349882d0e2a 0x24401a87c51aed)) (q (w 0x10d40ce8599028a 0x6a440380390136 0x63c11888ed109a 0x1c547808693105a) (w 0x26c0f884ca8137 0x201c01c819d120a 0x8c4476884d0352 0x3c04349882d031e)))))))) (q (q (q (q (q (q (w 0x16543c5409b8e2a 0x201c01c819d0136 0x8c4476884d0352 0x3c04349882d031e) (w 0x35cc054409b8e2a 0xe404d80e5030a 0x8c442681a9100e 0x3c040ce8905031e)) (q (w 0x1a4c416871511da 0x26e38a88ed0d0a 0x6b44768f471e15 0x61604d87e1109a) (w 0x61441681a11099 0x21320c2c09b0fc2 0x1f840c28807034e 0x42c504409b8136))) (q (q (w 0x154c2c64185807e 0x79e1b48b66831f 0x101e07684070609 0x2c22a9c5df0c89) (w 0x164224ac077092a 0x1dcc34583b10c5a 0x1bdc4c2899d0e6e 0x137e26f80ea8d0b)) (q (w 0x1a4e0fe81ff0599 0x1dc2377c25510a5 0x6429d471586ca 0x1e64209857d0e9b) (w 0x178c4828bad0b8a 0x3c042d28cb08827 0x2eb464684128ea7 0xd2209c2830b4a)))) (q (q (q (w 0x11aa209c4131b6a 0x29c422c82a50cd2 0x241478085a504b6 0xa963a984130e42) (w 0xa3c235c27d14cd 0x104c39082a504aa 0x62152cf010ea6 0x218c1da441383aa)) (q (w 0x350c4f687210912 0x35c26047538b4a 0x1dc617487828eb7 0xc223a9c7531fd1) (w 0x646d988070226 0x25044818939126e 0x28a184c09b113e 0x1d4c47683090122))) (q (q (w 0xa943148647109a 0x2b52051c89f1e02 0x2b9465942a584fa 0xa943908309842a) (w 0x1dc4051826114ce 0x362a051cf010b4a 0x2c8c54c82031972 0x173c250873b0e7a)) (q (w 0x11444a088ed1486 0x180470f8609189e 0x3c0445d809b04c2 0x7ec051893b0c52) (w 0x954735828e854b 0x1dc4152872108a3 0x2fac7bc42a59e02 0x9841c38d91126a))))) (q (q (q (q (w 0x98464f473d9e02 0x1c823bfcf010ea7 0x8ec3cb473d8e7a 0x28c152877f0e7a) (w 0x3c04130828f1e02 0x1cf614e86b8854b 0x201c39e83b511d9 0x213404884350032)) (q (w 0x1dfe44f86291176 0x9440cd89dd050d 0xba41c48387029e 0x23b416182bd0e42) (w 0x1dfc04d82950d72 0x10d400c88070226 0x3c044268f090122 0x227c45d82090c52))) (q (q (w 0x1f4452b477f8752 0x24ec05183a88f07 0x163a3bfc77f0f0f 0x2ac418f47a988f6) (w 0x22ec3c38209050e 0x1cdc23f89a9053a 0x227c3bf833713b2 0x2a8a3c3cf010136)) (q (w 0x161c4168e8d0396 0x53c0ab838b1566 0x294c0e88ca490a7 0x8244298a3090c7) (w 0x22ec04d80a31276 0x218c0898337113e 0x3c043bf878711da 0x24d444f8f091fee)))) (q (q (q (w 0x9f45db8af48147 0x28c426477f84ea 0x1e1e13084a08147 0x3c3c05182a5127d) (w 0x19cc5c88f588147 0xa960e98fcd0d32 0x1afa429c2210525 0x3e0472e486396da)) (q (w 0x8de11b85d4913b 0x26822eac639051d 0x190c31f82950b9a 0x397442f8b8a9247) (w 0x27ec0fe86130d86 0x3e0249cc5a70bbe 0x92c6aa498b8c26 0x1c844ccc2c5076a))) (q (q (w 0xde24cdc0a3127a 0x38a45398cdd0826 0x28c49e8e971e02 0x196c3df8d3886f3) (w 0xba433784138d82 0xea41bc899b1343 0xba469d43799e02 0x97c796499b8f7e)) (q (w 0x266c3908f35051e 0x2b52390c6c10f7e 0xea4390866f1e6a 0x1c86051893d1e02) (w 0x1f8449b8a0f159d 0x153423286231642 0x26c48286c31246 0x250452186130f7f)))))) (q (q (q (q (q (w 0x22ec32f86670cda 0x23b41d480a3127a 0x1c86390889f06f2 0x1c84051889b1279) (w 0x250452187be8e43 0x2edc32f866d113e 0x1c8431083d11c52 0xea4051893d1176)) (q (w 0x28e1bc88ed1e02 0x3fa21bcc4d10eb5 0xd8c53140a38146 0xf464ef88ee8753) (w 0x1642268c2430721 0x12c400f47218a1a 0x28e410384e7079e 0x16443b986a914d6))) (q (q (w 0xd24753401f87ce 0xd262d28ca0840f 0xeb21e7c1a30f81 0x311c34d44b19312) (w 0x1d6e73288ee89cf 0x1efe471833f1199 0xf4646b875b07a1 0x23c244fca750a11)) (q (w 0x188454741418282 0x192c27448bb83f6 0x1bdc4ce8a330d12 0x144407984751896) (w 0xde11a80368c97 0x332a11ac3510b61 0x125a4c4cdc70556 0x268e11a89891522)))) (q (q (q (w 0x142c4d5c57f127d 0x24be4b8846d125e 0x13ac27684c70971 0x10c41318606898f) (w 0xe0c1c08ae093bb 0x277e079833d1462 0xedc12183131d71 0x2d8c27449f78772)) (q (w 0x281e26a819693fb 0x282644a824713f5 0x38ba01dc03b0161 0x24442c4a0f8122) (w 0x365a521c57d1c5e 0x3b340844a6b8106 0x2e3c6ab83869547 0x2ac613089c91546))) (q (q (w 0xcdc19f82a512e1 0x4241308d130942 0x1cdc2be89190b26 0x3fc4638889130a) (w 0x3e842b688370346 0x15ec49f894d1b2e 0xa9419e86f2854b 0x24445582610942)) (q (w 0x231c44489850e6e 0x253408480ff0346 0x15ec49f8d971c5e 0x3e842be856d106e) (w 0x356c5078034854b 0xedc5d58243171e 0x165c1528fdf0772 0x365c2be8fa10212))))) (q (q (q (q (w 0x1b045b68a2e854b 0x290c45582610943 0x3e8408482a501fe 0xcfc59e89e681ff) (w 0x3e845588108854b 0x184c319896a9233 0x253249fcfa10c12 0x256442c89191126)) (q (w 0x1fc28c489381fe 0x365c37987ed0336 0x155441b81c70396 0x163c2c885450aa2) (w 0x221c49f87a71416 0x25644a6895f122e 0x27dc0ce86c301fe 0x224c7ef89c90d82))) (q (q (w 0x4dc4d5407f9f42 0x38bc0e88d970de6 0x146623d846d0fda 0x3fc4ac894d00fe) (w 0x27dc0ce8c3b12d6 0x224c7ef89c90d82 0x1464319407f9f42 0x253403f86f91532)) (q (w 0x1b0c30480ff12b2 0x27dc0ce8c3b12d6 0x224c7ef89c90d82 0x72c3f6407f9f42) (w 0x26c42aa847b106e 0x36944b8851b1a4e 0x1c4418986f31d72 0x1fc14a83b5066e)))) (w 0x25ac32f89f7033a 0x3f7c61d86c11392 0x25644a68fa11126 0x7f81fe))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,15033811097),(15,1271282688770091462077457424766480533688680471),(17,65288783422209257534333078),(26,1425454),(27,9740205157030922625030),(29,62870636635070970534658183),(33,133605495595214),(36,7822338328240803946633),(41,1085494517682217105),(42,76473745668175471400386712),(44,6899906536868590977174),(45,55497297287835200326191574136708972610),(49,8965991420967171367046),(52,1008911881928704047),(53,73450139590326567721721994),(55,76473745663680668939780273),(57,824257149844930711),(63,16242147442),(64,123159127916640),(67,1013416029835616303),(73,193138595101796551330933850118),(77,14362001441),(81,14362787926),(83,53198934889711963091337350),(90,6899915548465623064607),(94,1121528812863299737),(95,3813882065134531181969828853543102339344777250),(96,37783396393906147640672288),(97,16617236416925606785221221818539524102),(106,133605830647955),(109,16309346334),(112,8117409665079062012051),(119,708186330525489717430808944659),(120,1121528812863496361),(123,136902151168176),(125,2292130182306663800595177550299156),(126,886434589258986293865833160751),(127,16242188402),(128,1094501718145065135),(130,16376553667),(132,1982650),(136,1022435325195247754),(137,117659959230487),(139,117657945956491),(140,117659959230615),(141,129757540368588),(143,11745468561),(148,7158165463545855164550),(149,1544765462205054998),(150,10551929459065653248025),(152,623993417178057513059625566343),(153,9335174031759768043704),(154,12618117929806504124441),(155,3579078225696647274521),(157,4381495706021814894946548746158214),(158,16912957531),(159,15200409881501929570321),(160,8265006119717513207839),(172,85768014356507),(174,65288746528717261354746001),(176,282277532887434866873424109578),(178,188022327369750),(182,12483526811),(183,8301989711202286174255),(189,1121529912375025817),(190,5030592243830799285141530316308630),(191,102816216883354),(194,6752269527285920596103),(199,12987070831177367224352),(217,105563586494497),(218,85772108308513),(219,85771571175457),(220,123155772473377),(221,76473745663680668939722921),(225,864770299802632225),(240,12483493912),(241,1342104577746755594),(242,282270278373146871828672757766),(243,106114214764697),(244,873790146729820294),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(248,7674768860558251925640),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(256,107214464712872),(259,549949476092469863391115266806218150354969),(262,1139547609419415733),(263,1139543210768859281),(274,8523413684433464967302),(275,1035927981531660455),(276,599232499111769452597506064552),(277,8486322025807343845510),(280,7896048723000072126550),(281,83569393803297),(282,869297544702107823),(283,2271889873848535090615370587144226),(297,500915584819723041118006952914951292125218),(307,837765199746654346),(308,7158178974896976445586),(311,1085492319867273425),(312,75264598406561666725937320),(322,79170877382687),(326,72846377854976078946623658),(331,10470006812),(332,4381530368342877992106098368331910),(335,34155991763778151293124625),(336,1135020365459718175),(338,36572404367797585294180384),(339,1085473625619161241),(357,11677679695),(360,1080969475564880016),(361,10470252679),(364,8117346603139205382289),(366,284752505349182113926925770781),(367,307044495029234019142147137554),(378,837769598330101906),(379,1089971177462849682),(380,132504104542361),(381,73450766901234358413500569),(386,29319845686869884500394006),(388,1040455770481967273),(418,9335174031211086225629),(419,1008906376451637281),(420,1094501716869857418),(421,1085470326144606353),(423,96723215973969593341706272),(442,1116998273120780440),(444,121510397894811),(455,842274297670353043),(456,98967926169768),(457,623997043402050974995499638963),(460,7084252354570109820987),(466,1094481374629568646),(468,1085473625216508057),(473,75263897281644985362677856),(487,11806208973589243486237),(488,11806781000567619272760),(501,138553498271835),(506,56221839824645732097507474),(509,963883583378350214),(510,9335174031206992150696),(511,8117382631936224346265),(512,1035945575865442438),(515,26587622918593397674708236774947414042),(521,9335151513211137122482),(523,139104933011687),(524,136903225057464),(526,128103306305670),(531,12618036865563303206934),(532,8966162581944348033224),(533,138554572824763),(535,15101018190),(537,113263389532298),(538,16107970638),(539,13245271208861257801798),(541,16242188366),(542,599230685280002870324337311775),(543,1121529912375287977),(546,15168282794),(548,8892380106501096349902),(551,1121530462734844065),(552,124257364730029),(554,123157114863769),(556,8560329705972183711912),(563,12986944727088460570656),(564,8892398124748299206850),(565,1094501714923724970),(570,26296202859679909463449626),(572,131951059927087),(574,130873119857255742324334617),(575,3383607),(576,1139534413736288413),(577,66498779112442267255906444),(578,9298240007366338158752),(580,127008761127081),(586,72845344589573134576918664),(587,810742502202146832),(592,9335142493365686681770),(594,1080987069898670224),(595,842272098311569576),(599,19109680895795185690677187267669344262),(600,19647258430245742634549270),(604,12470512453668838203410),(608,117661972979858),(609,133055269986450),(611,846853145309220564801958363154),(613,68010194857576208979402897),(616,101716906614955),(621,134702188298408),(623,995394484165582994),(626,128105185681579),(627,9298280542513306992820),(633,86445058993852977741291542),(642,132504104444049),(643,96768432398367),(644,842272097908883612),(649,113259362074655),(651,124258639896751),(656,75264524556531677361733805),(657,9335151502766246666396),(658,102459378095159737850150922),(662,1094477526070411403),(664,9187564043773922443440),(673,12483518599),(677,139104597336235),(681,1085494517749383337),(683,138553498763357),(685,113643491624268673533354039),(687,106114483200145),(688,1121502421430018193),(689,2515266406971510306941989988876316),(696,9335043399330477555887),(697,1085480771773603887),(699,4868293350199507663540309210529839),(700,12987016787981636993041),(706,102816418201768),(707,12550774938),(709,554660008826812776828734939272),(721,7711671378445518160007),(723,16242229475),(724,80273610948638),(725,554662124151880725197212582032),(726,842273747176341672),(727,206716307021912),(728,869297544769233071),(732,4612122915974116999197),(745,1089933786348920879),(746,1085497817961980074),(747,16643981371),(748,55617266144289887205113992),(750,1085497266461343889),(754,69521204589670402100715667),(773,139101979648157),(774,626431815611835206380871352352),(775,1121528812326486185),(776,1103480874954039442),(782,102264380407942),(785,1085484072456175761),(789,2515266397298923014271456770277404),(791,9298023790048297885727),(805,20106906128769766346185588702034739225),(807,102815948316811),(816,12550791217),(817,4316911943906366947368),(818,13724936101522781667380),(829,1117027414004564148),(834,710614156725252678529719926816),(841,1080969475833340078),(846,5132066196709187303222939236049067),(847,869295894964707473),(854,9335174030659719651442),(856,1134987379708313691),(858,7627097172625338603273428251639856),(859,835614),(860,2398324453952576544793),(866,1597626),(867,4464580488031405129753),(868,14499438098204019736582),(869,1825580289944514897476308764278790),(870,14315123789751604543522),(871,2312442300355490579888528234397714),(872,1121528813870252205),(873,5030592222368713049708525126942750),(874,4381495706021261492624337325392006),(875,3449143),(876,34231515393912578560979619022712987680),(877,1932097572630560800),(878,3547439),(880,9150454355355390812312),(881,139104395739312),(882,3449113),(883,3514649),(884,3547417),(885,138552289910815),(886,112713499254954),(887,106115422871725),(888,1008911879848984609),(889,16241590296),(890,828762948831117480),(893,34156139369264188121284678),(894,1139544862452531371),(895,10551929440373620023313),(896,1089933788496535585),(897,108203325476538538166771791),(898,3186987),(899,1094441237488672798),(900,102816082608267),(901,1116942189973676087),(902,534854176828936409132123234440),(903,131956495212575),(904,8929093428119875035250),(905,93698650647388621143105574),(906,1121529913448865973),(907,19647258394225192691089440),(909,3481903),(910,106114617548960),(911,14942159963120948469778),(912,12986944724889504055321),(913,299610809352780439751368245280),(914,599230686497758207814146457631),(915,10552375365456609140758),(916,7674768869354546372753),(919,3547447),(920,106115221545129),(921,1080962878159519856),(922,1089951383434608754),(924,869295894494945425),(926,34154552728566677006180377),(928,3547457),(929,9003105606937009922230),(930,6494033124652764766344),(931,9003105606937009897652),(932,34156139369260888915304480),(933,16241844399),(934,8265118743802991411374),(935,1121515618656944322),(936,1121523315976560841),(937,133603213615279),(939,3481935),(940,1094477526137757862),(941,105563585986593),(942,3187027),(943,927847637990055983),(944,1396214294466838550),(945,1544788004676763680),(947,3514711),(950,1139543211440177346),(951,1085473625417711761),(952,1094498968627798197),(954,1089954680358576161),(956,8965991420966903046278),(957,1116972981198831736),(959,76473745411448850015985837),(960,15838961803),(961,76473745663660875314561177),(962,1121523315976626377),(963,11806758476516061282336),(964,3449191),(965,66800826099905187521110152),(968,98968060395688),(969,11437823592292419944470),(970,102816082534539),(971,12550791334),(972,70126220951343373106135234),(973,86441553801713007995387935),(974,10551947467966604615705),(977,299615645646426766220542205984),(978,1085473625350676640),(980,12987016787981905428497),(981,73450582393254627870400646),(982,1139547609419407541),(983,1094477526070108243),(984,8523350641186648252554),(986,954876934080757954),(987,8486322008206566809616),(991,9150449853946866901047),(992,11806208973589243494429),(993,9150679567226287792326),(994,66498631615052520713519249),(995,11437373169657520209951),(997,12550742062),(999,123155504037921),(1000,1121515617918664857),(1006,1035943925054292115),(1011,9187573050975391776947),(1013,126450682945583),(1016,123158188490785),(1019,810742502202212376),(1020,1044962121035997319),(1036,86749762600709384632279065),(1037,6040444975),(1038,102816283852946),(1039,1121502421899804825),(1044,1139523967973187757),(1048,8966135548799832473751),(1049,13825163311),(1054,138550546104488),(1055,4464634531228745654297),(1065,127005338452103),(1071,121510599205058),(1072,931005871798895159290219675704),(1073,1139540460647653546),(1074,12483428368),(1076,131955220676655),(1078,864771402066083904),(1080,1896081970556502072),(1082,927821796849270862),(1083,102266662387880),(1084,14315123807345938333762),(1086,80273610948698),(1088,1008886590141939808),(1090,1072180897788982561040507330582),(1092,86441553801710807428620317),(1094,133605831188693),(1096,1135006073687965820),(1098,139104395854000),(1101,16980541681),(1102,1139547061408858297),(1103,68009198638803042557984921),(1105,1121523315976626345),(1106,1139541012081344706),(1107,76473745582605427870720169),(1108,1099011914909532372),(1110,9187568544625240498329),(1117,9335169526511208628397),(1120,1094492369276207272),(1121,7305707883242900865159),(1122,1121496924475957398),(1130,8265105217604838694970),(1136,9150512885652569923662),(1145,7933050312382290796692),(1148,133053793386560),(1162,133605831123122),(1169,596758433233301089616807788576),(1175,74962329553711170692259921),(1180,9335142504913243226281),(1183,13577893639659832606768),(1193,138555109621880),(1201,824258249557745814),(1202,113262785069087),(1203,15436562534),(1209,16913416378),(1211,1121523865061171353),(1212,123708011577489),(1213,12322934001327489499206),(1214,11806479192865622130720),(1215,309514329630138468605683433504),(1216,126453501706287),(1217,3383655),(1218,3383583),(1219,9150422813660022513722),(1220,869297544702058669),(1221,139104395665589),(1222,3088695),(1223,9150666047626010296409),(1224,10551947470165694996502),(1225,86447346525242053827764246),(1226,1950155949793017888),(1227,2941215),(1228,139104395731113),(1229,9003105604190109917365),(1230,3449209),(1231,139104395862216),(1232,1139544310750339253),(1233,7121285486199264378896),(1234,9150593986187708997784),(1235,133606233923782),(1236,3383599),(1238,1040455771018903687),(1239,299615645461932312132019552281),(1240,36574286124865180886564896),(1241,106115153797167),(1242,13872496542763753201752),(1243,9187568552324171047088),(1244,1933507),(1245,626472924366146514227314466984),(1246,9335151509363584729282),(1247,13825949774),(1248,3481959),(1249,824256599686439062),(1250,100617260703894),(1251,9150666051479267770566),(1252,16980345005),(1253,954878033860771985),(1254,133606166577325),(1255,3547423),(1256,73450729886136926427553966),(1257,11142297321521979711530),(1258,139104932823221),(1259,828762948495417479),(1260,11806425149669892284448),(1261,98967590600794),(1262,124258706907275),(1263,19647221532257294190108697),(1264,113261778665640),(1265,8264843959342521901081),(1266,8965991420966902775942),(1267,11437526296992653131814),(1268,9150422813659485626426),(1269,1661885444017373222),(1270,1139544311555645621),(1271,36574175493949131160223792),(1272,72846340956976084891861126),(1273,616564265526762257295689056430),(1274,16174669997),(1276,139104596893867),(1277,139104396050640),(1278,29319698144469983294652438),(1279,1044962122311065775),(1280,29319808829440772280672285),(1281,1139547611231568050),(1282,34156139369260889183813712),(1283,8117526775161846710412),(1284,139104395853993),(1285,3514721),(1286,9187564028380759531673),(1287,133054731771935),(1288,3514703),(1289,129754453082280),(1290,129757540393166),(1291,2064570),(1292,2064579),(1293,707150362641645626),(1294,76473450434695301386748073),(1295,7121276478999808507994),(1296,1139534415615557826),(1297,1950088878576943126),(1298,1139531664957218976),(1299,15100231758),(1300,8929264569304701395113),(1301,2629943),(1302,19647073926779507122053142),(1303,1089973926376145066),(1304,16926990787607296603275286),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,9187573055923462873301),(1310,16926990841650492131721238),(1311,1292563332980850710),(1312,124258371461259),(1314,1040432131183337622),(1315,1139547610761855157),(1316,29319845718421472788291606),(1317,3514655),(1318,1121530462063755417),(1319,9187573042176412975271),(1320,98967590600871),(1321,869297544836251801),(1322,842274847426207917),(1323,1139547611231617208),(1324,869297544769192109),(1325,12550815883),(1326,1008912431148367905),(1327,102816149790886),(1328,1139543208419590174),(1329,132504104665263),(1330,1139547611231699122),(1331,133606502359210),(1332,127005875372207),(1333,16240730129),(1334,15571148995),(1335,1139547611231748312),(1336,1121530463943147702),(1337,132504104575136),(1338,123708011618457),(1339,16107651184),(1340,127005875364010),(1341,614080526286521736303115173935),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,15503745190),(1345,783706608773414958),(1346,121508115734677),(1347,116560246309013),(1348,121509860958346),(1349,8486371569801828384942),(1350,1035941169831927838),(1351,9150670557827942449320),(1352,106115154436265),(1353,102816619602090),(1354,9298122867041077305433),(1355,132505715417264),(1356,3481969),(1357,129753781854347),(1358,8855504605810728960144),(1359,1135039063399211180),(1360,1080987070167130256),(1361,16241778857),(1362,9187577545776241746090),(1363,6494024117452704669832),(1364,1116998273120780461),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,12550750259),(1369,102816753819802),(1370,102816149790893),(1371,1085474174905213096),(1372,1094477525533655194),(1373,1693488165703065656),(1374,96768768417927),(1375,1116998270905163831),(1376,837701418608730139),(1377,842273746773524627),(1378,918831641232777354),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,16980476021),(1382,15167873163),(1384,139104396001450),(1385,828762948898070675),(1386,12550799535),(1387,16980344949),(1388,139104597450972),(1389,864757652734271518),(1390,1117027414004408500),(1391,279794095952431733781381193750),(1393,9335174016364055011498),(1395,9298122867039265316953),(1396,130303873360042),(1397,11745444009),(1398,1135002771931127839),(1399,106115154444457),(1400,1040455771018879145),(1401,1080977169931051089),(1402,1089973926577488042),(1403,138554573168781),(1404,1121529912039489715),(1405,134700644655253),(1406,27202970889757340920266758),(1407,995414828352340162),(1408,9150670557827942711496),(1409,1121520016837673154),(1410,1116998273120706712),(1411,11677589535),(1412,9298280542513307254996),(1413,13872496542762007986201),(1414,31435871654542306642878486),(1415,9187577558973267247304),(1416,1121515066820534441),(1417,1121529912375042229),(1418,83568722632727),(1419,69520134534379144305860742),(1420,8486326530506415587462),(1421,16913195086),(1422,12550594707),(1423,9150454355355659141272),(1424,1085491219483205826),(1426,1094477526070509718),(1427,1085494518957400233),(1428,11806353092076122865689),(1429,1035925232752582790),(1430,76472675203015411734609968),(1431,1116998272919207993),(1432,133603213631642),(1433,76171514204247570341306537),(1434,2398346975798534291481),(1435,12986944727638752886809),(1436,1121530462063894697),(1437,136905573990569),(1439,130307363135666),(1440,3579078226246335963158),(1441,13208413754460270772294),(1442,102816753819818),(1443,16107044923),(1444,130304208887976),(1445,26599578134303431016529942),(1447,29319845722898681519357974),(1448,10551929440923711389721),(1449,1094498968359362743),(1450,869295344739156113),(1451,134156727935186),(1452,106115154485408),(1453,86441406101644783734988825),(1454,1085497268139204777),(1455,109412682498185),(1458,29319698144468883111936022),(1460,1040432681274515591),(1461,1013429226861772953),(1462,134702725243050),(1463,29319698112917294823981078),(1464,126450682683409),(1466,1099011914909311159),(1467,96718234826095207838384153),(1468,109413756493959),(1469,1121523865061089449),(1470,9150548933144977547322),(1471,1139544312227045589),(1472,133603213631658),(1473,101167352135815),(1474,1585381974309797920),(1475,26599578080272879938953242),(1476,70126220951341723503149250),(1478,13577312604388730871887),(1479,133052987965608),(1481,9150666051479267909830),(1482,623996742240588306150480822446),(1483,1445722007819452472),(1484,8486331036855090659496),(1485,36574286156395326617550880),(1486,10551929453568162258970),(1487,100617059377302),(1488,2515308503280075497729613917339700),(1489,10588976081698453446681),(1490,83572548124705),(1491,869295345343209638),(1492,116010826260627),(1493,1139523967973204141),(1494,1121523315976634537),(1495,1121529913046130869),(1497,188030850195478),(1498,1121530463808970968),(1499,139104933011692),(1500,5132006769240145683364095380480048),(1501,1139547611231781084),(1502,36574286084320138514137113),(1503,9187577558973266985127),(1504,1121529911972389045),(1505,842273747444818089),(1506,299615645461891771489036132384),(1507,1121523315305160857),(1508,9298276039463033012434),(1509,74962256293718160435437736),(1510,9335147003015178461378),(1511,12618090910408166268950),(1512,596758433233301074223644999712),(1514,7121276478999942758446),(1515,1017924578943811722),(1517,8597223194669492920498),(1518,623997044361407791259610415304),(1519,26599578134303431016529945),(1520,139104530170037),(1521,12953444525),(1522,873797295501836456),(1523,8117508750867732578449),(1524,299610809352780439751368302624),(1526,9298253519815964197066),(1529,12618009843415447429145),(1530,12655605966224877092920),(1531,132503701938321),(1532,34155991687204313848217632),(1533,299615645646426783814875996192),(1535,66498742309027761852973196),(1539,97025631585535377879203872),(1540,139104530301109),(1541,132505111208081),(1542,9150593984536695742522),(1543,1139532215182966941),(1544,837748700830187551),(1545,1085494518957662409),(1547,927843787483856927),(1548,869290946692645017),(1551,1040455773166362759),(1553,139104395796656),(1554,927847637788762272),(1555,9298276039463368556754),(1557,133606502359242),(1558,106114214731921),(1559,1139544311555875029),(1560,1139544311555612853),(1562,106114617417873),(1563,842274847224881318),(1564,127008761258150),(1565,16980517084),(1566,299615645461891771488432029721),(1568,12550815917),(1569,7933054826979652026503),(1570,134702725243034),(1572,105563317608481),(1574,1121529911972421813),(1575,139104933011682),(1576,569517707961641409315949715604),(1577,13023910282176974159889),(1578,34156139337732942207516704),(1579,16980345037),(1580,123160135016604),(1581,112736502093620529255030818),(1582,106115221397649),(1583,136902151168160),(1584,554660008826812765283393036424),(1587,1121529913046376658),(1588,1121529913046393045),(1591,111611974123661),(1592,9150679567226287751366),(1593,1008923974476701785),(1595,129755929501835),(1596,9187564022883134406825),(1597,1116992773347090489),(1598,102816284008602),(1599,124258572910733),(1600,133606166577322),(1602,4464548965583463874585),(1603,1013431425616593053),(1604,11806208973589042167833),(1605,130307363045551),(1606,133605831155925),(1607,1085495068780265647),(1608,7158178974345475604614),(1609,12550791322),(1610,133606166700245),(1611,119311374639250),(1612,8486344547104015343750),(1613,1044962122311000233),(1614,869296444452053046),(1615,133603213615274),(1616,124258639757450),(1617,106115020095641),(1618,106114483224721),(1619,12483739702),(1620,9298276039463032750258),(1622,128106460790951),(1626,12550750355),(1627,123158188392481),(1629,1103514961828012178),(1630,571996609764109550677930729494),(1631,130303940485293),(1632,1117025214175502509),(1633,873796744135131270),(1634,8966135548799832473746),(1635,1661894790738673720),(1636,7158178974345274146950),(1638,113262180294687),(1639,864774697849143329),(1640,105565599309857),(1641,69823804979450584575099014),(1642,65289336892081614470955143),(1643,55616380669045303061651592),(1644,1139544861177446556),(1645,279794095952418218034696757270),(1646,132504104665261),(1647,1445686270402904102),(1648,8486511180284925698087),(1649,1121528813870399654),(1650,139102986543277),(1653,13825851536),(1654,13825605679),(1655,7674773372952831393839),(1656,16913121358),(1657,16913399920),(1658,76473745663667471444705448),(1659,12617969311018801094687),(1660,106115020071065),(1661,16913268832),(1662,138552290271310),(1663,138550679658550),(1664,16912924726),(1665,16913317990),(1667,12987070831177165439005),(1668,132506319167658),(1669,16913006656),(1670,842272097640358027),(1671,113262583087151),(1672,8929021365024385925136),(1674,106114953126063),(1675,73147133340642768407642226),(1676,58640023505268317957251218),(1678,810744701695393960),(1679,98967590600734),(1680,139104865894573),(1681,864790096045736000),(1682,7084207325725359611937),(1683,36574286124867380446691360),(1684,1116998273120755879),(1685,8523328098446211088519),(1686,8966158068998334627974),(1687,133606166544550),(1688,8486466149785069477952),(1689,133606233923750),(1690,101716571013289),(1692,121510397894802),(1694,65289410570967669760229511),(1695,11745468582),(1696,9335169526511208620205),(1697,139103389049005),(1698,139103388950701),(1699,112713499369645),(1700,101716638163113),(1701,16644522104),(1702,1116976276981891161),(1703,8892375602350840627376),(1704,36574175471427282584936465),(1706,139104396050608),(1707,139102986346675),(1708,284755528881373903497283764246),(1709,869297544567840928),(1710,96768768680071),(1711,7674638261117061898385),(1713,124258371461295),(1714,102816082485383),(1715,102816753770665),(1716,1121502421832769696),(1717,123709286932626),(1718,36574175493945280184918033),(1719,127005405601927),(1720,8486466157489234174016),(1721,1013426478418247825),(1722,1067481219825541326),(1723,96768768532615),(1725,4543774796541080945755555814801455),(1726,132506319184045),(1727,40047374898444427758836872034806734993),(1730,12550815919),(1731,2064414),(1732,123709890822174),(1733,13577348635934797389872),(1734,4543804506497560867060990052827280),(1736,134705611301043),(1737,58035080944080237218766879),(1739,1982494),(1741,4868154675222150126325130835787806),(1742,1523742),(1743,139104932954293),(1746,136902151110825),(1747,977399328988913830),(1748,139104395952333),(1749,7600743148397011410975),(1751,138544975421470),(1752,133606166700233),(1753,1117015867252736089),(1754,1121529913381609641),(1755,12482994206),(1757,1094498968694833299),(1758,16912179230),(1759,127008761045161),(1760,7896161342680993431751),(1761,869295345141883040),(1762,1080981022584717456),(1763,106115221545133),(1764,8929061902373466046630),(1765,11812593837),(1766,11812593803),(1767,586850075887736166076705276042),(1768,76472675432724834878128272),(1769,1085473625149415454),(1770,132506252353583),(1771,1121502422503882782),(1772,15503081502),(1773,15637799081),(1774,136904298733721),(1775,102816485163155),(1777,1094498968694874259),(1778,134702725243055),(1779,918845935957803149),(1780,1117024664487215299),(1781,7121262966551994310710),(1782,900812294585450633),(1783,65288783476248604570755208),(1786,133603750527158),(1787,1008925627905581208),(1788,534854175943384603354314457224),(1789,106115154485424),(1790,1139543212044173516),(1791,1121496924677357718),(1794,114912791191690),(1795,9298194954321929101383),(1797,75264635363083714307678358),(1798,9150666051479267508390),(1799,113261510181008),(1800,9298276032309361516649),(1801,1099011914909589718),(1802,79170877644831),(1803,1062973769357050028),(1804,8966180596340978229422),(1805,9664413775),(1806,8265069165717538734161),(1807,1135039062660710570),(1808,9150675058121249792105),(1809,121509793718447),(1810,1116991675178483832),(1811,6899906536868456636566),(1812,132503701938349),(1813,85772310077578),(1814,1085480772847411344),(1815,16242032718),(1816,105559626563617),(1818,8892344050212528251041),(1819,139104395952301),(1820,130304678707373),(1822,124806650757288),(1823,842273747646120104),(1824,8265006119719660691487),(1825,136902151102633),(1826,111612980969628),(1827,13872496542763753201720),(1829,123615100178952994481725446),(1830,11677196305),(1832,56524034381556543437242513),(1833,7121285486199533084817),(1834,1094477526137757831),(1835,6899911046515666509959),(1836,18777373889419200718953653516160606242),(1837,100617126535303),(1838,1139547061408858292),(1840,1139547609755197624),(1841,936862535504175239),(1842,85767947296801),(1843,15100674095),(1846,1135039062660751530),(1848,100617126535337),(1850,1040432681274720431),(1851,8523238036351483216022),(1852,571996609764109550677863374870),(1853,878307482668359705),(1855,1013416031379914905),(1856,1013416030842986649),(1858,1121521114201645228),(1860,824254950418882710),(1861,102816082665619),(1862,98967590625448),(1864,14429143118),(1865,927840490828922958),(1866,8486430115490425069607),(1867,139104932995265),(1868,85765866643483),(1869,113262583742528),(1872,1139547611231748280),(1874,927847636916215855),(1876,1008905284121591904),(1877,66498447125093785481150608),(1879,13825163281),(1881,963872585039691799),(1882,9187573055923462799541),(1883,123158187950113),(1884,1089970077414260850),(1885,1085466478122246234),(1886,9664413743),(1891,13087752347),(1892,11437373169657520111647),(1894,12550791337),(1895,102816619552903),(1896,1121515067424448672),(1897,133603213631661),(1898,123159127523375),(1899,11806425149670160719904),(1902,1135039062660735146),(1903,927847086018904097),(1905,9335115457474271305909),(1909,1080977166776803358),(1911,8855301948225745174700),(1912,837769598330101899),(1914,106114617442449),(1915,9335169526511208825026),(1916,138555110088899),(1919,1116988926331912283),(1920,14362820694),(1921,1860004240370647062),(1930,927827294809219100),(1932,9150666051479267565734),(1936,76473598089726430063116454),(1937,4706091024657320857554778139656337),(1940,127006143865007),(1944,1121530462734844057),(1945,72846377854967832542462128),(1948,132505044361386),(1950,1094498968627724434),(1951,4929115816582715063439477146042504),(1953,127005405601961),(1956,1121529912375124149),(1958,1085473625216540847),(1959,4381530368342877992108297727049862),(1965,139104933011676),(1967,139102986379445),(1968,299615645461932311582263738393),(1969,139104933011629),(1973,1085495067438227601),(1975,10201571352),(1976,136902151151776),(1981,9187442420744721891414),(1982,13557440685),(1984,139104060121269),(1986,1139544311891157173),(1992,8892380098803105546409),(1993,8117346603139205333137),(1995,16913465464),(1996,102816082665617),(1997,1982589),(1998,8597191663976556691608),(1999,75264635291046463315312792),(2000,2064626),(2002,1135043453593067613),(2003,927847080649809937),(2004,8357145076113027251948350610014240),(2005,6899906541266771706006),(2006,16912613392),(2007,1085497266461565104),(2009,83568185696280),(2012,16912678936),(2013,132506319282349),(2015,927825089276403736),(2017,138552290541615),(2018,100617059377297),(2022,1139547609419391129),(2023,9335174031210079502548),(2031,16241918016),(2034,139100771688604),(2036,16913186902),(2038,1089951383434608731),(2055,927821796849270831),(2064,279805884528888647386187292704),(2065,134702188167317),(2066,16912080943),(2069,15033909344),(2070,12886425664),(2074,123314123386407213708361757),(2084,1022419931696873606),(2087,963870381855465495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5428cc7251b2d 0x11b4717894d0212 0x3e84232889512d6 0x155614a80ff12b2) (w 0x25ac50285c71c41 0x355428d86090bf2 0x92c11e89711cba 0x15542a681fd1b4a)) (q (w 0x2bd412d87110de6 0xed407f89591366 0x2b5401a85d31fbe 0x42414a8fa100fe) (w 0x20dc3ce88588e4b 0xee41da8ab30306 0x1c9475c47a7852a 0x96c38886f30f4e))) (q (q (w 0xed44d988c715ea 0x2b5401a85d31fbe 0x15542c7877d139e 0x25644a68109052a) (w 0x155603f854d01fe 0x163c3bb8a99127d 0x1fc2a680ff12b2 0x146471745d38aaa)) (q (w 0x3fc21e894c8a33 0x2b5421ec859006a 0x24bc2c647118212 0x267a392c73f1416) (w 0x14623d3c8951846 0x25ac23d846d1a22 0x28bc43186130ba6 0x1c4407f8959129a)))) (q (q (q (w 0x22aa28cc1091f42 0x14644d98a931a2e 0x1c4407f8959196a 0x10f228cc1091fbe) (w 0x1466084851904c2 0x1b6e39f87250db5 0xcfc4638aa30b59 0x3fc4ac86db0762)) (q (w 0x14642aa807f0a9a 0x9847d08d2112e2 0x397203fc109087a 0x1fc4b5861310c6) (w 0x42421e82611f42 0xabc4318b8e80ff 0x9847d08613056a 0x214c39a45198212))) (q (q (w 0x98430087810b4e 0x2e3c3568ae28aab 0x11b43f68e2f0566 0x155430d85d308f6) (w 0x324c65a851912d6 0x42421e826100fe 0x1c4407f89591f42 0x256400c877480ff)) (q (w 0x344221ec07f01fe 0x28ba0dfc1c1037e 0x1c047ef45559946 0x1d2c0df88130aaa) (w 0x67421e826115aa 0x42407f895900fe 0x3fe1d38e3080ff 0x2b541c38e510941))))) (q (q (q (q (w 0x39940d6856d0fc6 0x25142be88291b2e 0x1fc3528fa101fe 0x2bd207fc10904c2) (w 0x3fc7ef83b706b2 0x3fe0848261033a 0x18244a28c530f51 0x355c4318a750a9a)) (q (w 0xa5415b8d190fc6 0xa9c56a8cb51296 0x6fe1308909070e 0x18ac26e81730ae9) (w 0x182413982390d7e 0x1ddc54c86330c6a 0xdf42a68e230f52 0x8e6181847b0b06))) (q (q (w 0x2724139cecd05a9 0x18341d78239054f 0x251c7cd847b180e 0x3fc0df8fdf10f6) (w 0x14644a582951f42 0x1fc352810915aa 0xa9c56a4239812a 0x19f44568600854f)) (q (w 0xe1c35d8b6d1976 0x522181c261196a 0x34d41228a2f00e6 0x1afc30d82d503fa) (w 0x28845b58a870606 0xa9c2b685690aca 0x6fc04a8239128a 0x9841c38fa101fe)))) (q (q (q (w 0x1a944848ad50a32 0x532039c10900fe 0x74c5108b6b008e 0x50c2038d968473) (w 0x316402381c50312 0x1a944a2854d029e 0x11b474842a780fe 0x365c1698305023a)) (q (w 0x53c65a814901da 0x153471f85191296 0xf7c26b8c0f128a 0x2d141868239054e) (w 0x355c71180ff1926 0x1f8c15982ad171e 0x1a944848ad500e6 0x9841c38fa100fe))) (q (q (w 0x1c2c51843038212 0x80c0768d97149a 0xe43cb8147023a 0xf7c26b83030142) (w 0x22f47118239054e 0x355c5a28b6d061a 0xacc1568b8f1c7e 0x32d40a780730fc6)) (q (w 0x242456a8c93070e 0x3fc0df8fdf04c2 0x4247d0807f0d4a 0x286330810880e7) (w 0x38fc10f85a71a89 0x22f435c884e81ff 0xe1c3cb820301fe 0x1fc3528fa11546)))))) (q (q (q (q (q (w 0x1cc379810904c2 0x165c0ec40a18142 0xe2c6ab8183056e 0xe1c65a8d191ab6) (w 0x3f7c130890915aa 0x3e8408480730142 0x162039c07f0d4a 0x2bd41ad83571a42)) (q (w 0x1bca050cfa10212 0x3fe0ce81a90286 0x50c0a3842115fd 0xd741a989da837f) (w 0xa9e32f8d268473 0xc0e324864d107d 0x1cdc3268a3917e5 0x282182cb7715be))) (q (q (w 0x2861c38af50652 0xd760d58d4d169d 0x15341ae870f1289 0x2acc1b286c1029e) (w 0xd4352898b0626 0x3a4449a440781e6 0x173c10480910d8e 0x252c2fc84891292)) (q (w 0x90c6aa894f113a 0x101c5c7824b06d6 0x1cc01a807f0d4a 0x3e8452986f31b2e) (w 0x287a203c10904b6 0x173c586443d86ae 0x10f420388bc8943 0x42412d807f0d4a)))) (q (q (q (w 0x355c2a68b36880f 0x53c39683891416 0x24d4181864b0642 0x20bc4ed89451d22) (w 0x24462e82c303ae 0x3cc1a080830fc6 0x1cc01a807f0d4a 0x6741da825b1b2e)) (q (w 0x3e840848407076e 0x1bcc0e88ebc8607 0xedc03980350606 0x1fc35288bd080e) (w 0x10f61618ebc8607 0x101c1da8073006a 0x336228cc07f0d4a 0x275462e81d71cc2))) (q (q (w 0x14644ed82cf0cea 0x1a94181894f1d2e 0xed412d807300fe 0x3e840848407076e) (w 0x25140eb8284859f 0x101c1db82cf1366 0x1cc01a807f0d4a 0x29ac01a42cf9b2e)) (q (w 0x1fc35287e300e6 0x42416780a08607 0x135c106835c8143 0x3cc6ab8cd90a9a) (w 0x1bcc45e8a2f1976 0x75c0e88e53128a 0xed41db830318ba 0xe2c65a814f0142))))) (q (q (q (q (w 0x3e8408482cf070e 0x2866cb807f0d4a 0x32ec106c89b0d25 0xb3e1c38cb5145e) (w 0x83665d820d05ed 0x148a17bc0f315bd 0x52466b814303a6 0x252c16882f70de6)) (q (w 0x1a947d0889b0d82 0x3fc039803500fe 0xc0e0508fdf1b2e 0x1bcc0a181d30031) (w 0xd44a582d105ee 0x1fc35288bd00e6 0x2847ef8d9701fe 0x285442f869c81ff))) (q (q (w 0x1b0c50489391cba 0xe4412280ff0c26 0x83458e82e70196 0x1fc352890905ae) (w 0x3e8403980a1059e 0xcfc491420d8212 0x3aec2478d9f129e 0x20c04887e31c5e)) (q (w 0x1cc01a807f0d4a 0x184c0508fdf1b2e 0xd767d0889b0cbe 0x1d6c718856d1289) (w 0x184c361835d080f 0x28403f86a51f42 0x14660c1878a86bb 0x10d462c8e9113e5)))) (q (q (q (w 0x24471789cb0a32 0x1afc3618e5d09ba 0xe246cb80351212 0x91412382d10d26) (w 0x22f4106835d059a 0xb3c12d807f0d4a 0x2840848fa100e6 0x1cdc18e8f0289bb)) (q (w 0x7cc1cf83af0e2e 0xc0c0f9c71f05b6 0x20bc0b58e2b0166 0x1a9443d8907128e) (w 0x365c039803500fe 0x94414a80a11fbe 0xb6e0a7810904ca 0xb6c2b789cb0a31))) (q (q (w 0x2a1420380911c5e 0x1a944848fa10d76 0xe246cb803500fe 0x91411682d10d26) (w 0x96c039835d059a 0x1f1216dc0a10212 0x19cc6a64303814a 0xf7c4a28019170e)) (q (w 0x398c2be83e1126a 0xc7648484630afe 0xe7e4e584e10605 0xe7c18e857d1d6d) (w 0xdf450d8a0f1212 0x365c03980350212 0x1fc35288bd0142 0xc767d086c1029e))))))) (q (q (q (q (q (q (w 0x2bec05981f301fd 0x20bc732816b1c56 0x17ec16d86c1063a 0x8b412284dd0c32) (w 0x53c1ae82d1059a 0x241c4a3820d0712 0x3f7c6cb803510f6 0xa5403f86a5117a)) (q (w 0xb3c12d826504a2 0x4247d080730142 0x2aac4c58eba8167 0x1fc35280b31dde) (w 0x1cc05082cf04b6 0x2c1a059c1091f42 0x6207fcd9700e6 0x1cc00c41f38afa))) (q (q (w 0x8340488a26841b 0x1a9403980351b2e 0x83c717420d80fe 0x1bcc39e80911296) (w 0x3e8404187e3041a 0x2cc0508fdf1b2e 0x22f403980350412 0x1832107c07f0d4a)) (q (w 0x27545c742cd853a 0xcfc379894f178e 0x15344e482cd067a 0x3f7c03980351f42) (w 0x1fc35280a11c62 0x103c12942cd8a06 0x18d419c833f0676 0x1d0454c83b11dae)))) (q (q (q (w 0xb342c7877d0eee 0x3f7c14e894910f6 0x2847188073006a 0xc12129c07f0d4a) (w 0x3a443798935209e 0x1cc01a846d0032 0x160c45e8fdf1b2e 0x1fc35280a11c62)) (q (w 0x2ddc00c86f2859b 0x94c2c8877d0e82 0x3f7c2c18e31059a 0x83c03980350142) (w 0x83e03f86a5117a 0xd46cb86290e1d 0x1a94107894500e6 0x1c3c01a420f80fe))) (q (q (w 0x83c371894a84a7 0x1fc35289091f42 0x117c63040b38166 0x92412585c9050a) (w 0x16473b82190486 0x29042be861b0b4e 0x3e8413284310c06 0x1cc01a807f0d4a)) (q (w 0x365c10681090166 0x34ac43e420f8142 0x86473b8ac30492 0xf405442cd83f6) (w 0x303c0c182230b46 0x27247f2818910fa 0xb3402c838b196a 0x1fc35289091f42))))) (q (q (q (q (w 0xf608480b3041e 0xe3c0c4c21710f9 0x1644a7835f0666 0x169c4a48d43187a) (w 0x1cc01a8fa1007a 0x2847ef8d970352 0x3a4449a850d041e 0x3fc717857d128a)) (q (w 0x1fc35281090166 0x62201ec20d0de6 0xd7c462833305da 0x38fc6ff8faa80b3) (w 0x2acc7d5405980b2 0x66c1668e77029e 0xd3461e86851292 0x1660d48059129e))) (q (q (w 0x16412d803d0509 0x251449a80f50a1a 0x1fc352857d1d22 0x83437981090166) (w 0xd40508fdf1b2e 0x3fc717820f00e6 0x282c0bb8b36807b 0x3ec39f80b715fa)) (q (w 0x166286829d0762 0x1b0c01785fb08c5 0x1534232838b1992 0x2de2868b370b22) (w 0x12dc38f820715f9 0x1dcc3a08a3909d2 0x1641a180b70efa 0x251c484837d029e)))) (q (q (q (w 0x3b414e887b120e 0x6a42be89450a1a 0x16604680890d4a 0x2d2c23b8473095d) (w 0x224046805916de 0x3b443d8907128e 0x6a42be89450a1a 0x3a4449a81170d4a)) (q (w 0x3e8407f8e2f007a 0x1cc01a807f0d4a 0x83437981090166 0xf60508fdf1b2e) (w 0x38bc2ee8ee31d75 0x42404180910fc6 0x365c03980351212 0xf44a586130166))) (q (q (w 0xf67d0807f0d4a 0xe4a02cc74910a1 0x139c2f883db083e 0xf2039c2e105de) (w 0xf9c51b407f85de 0x2ce54f8a148143 0x21544aa81ab101d 0x21440d48140816f)) (q (w 0x203a07dcc491016 0x215449d8955026e 0x111c6f340ff9292 0x5062c58cec8213) (w 0x211202cc05910ad 0x215c42588512042 0x20d45a0894a82ef 0x36bc0bb418992ae)))))) (q (q (q (q (q (w 0x38744ab417790a2 0x2b341c5420795e6 0x1802107c265041b 0x84437a428584c2) (w 0x26cc5414235846a 0x8d452d8b1d1102 0xcbc52c83311706 0x2624253423580fe)) (q (w 0x2f52166c35706a2 0xd5c1a88ea91366 0x8d403f82cd1882 0xa242d38600846b) (w 0x37ec187832f1cea 0xb3635f866f1f02 0x10a167cdc70de9 0xcdc15340438afe))) (q (q (w 0x10c6d98a5d059e 0xb3433d82cf06b2 0x2a4435f86c30a9a 0x125c6b687f6854f) (w 0xae415b83590e66 0xb3668e86f5052a 0xd4419782e50079 0xf341e48606859f)) (q (w 0xc5c35d8dce85b7 0xcc40ec80cf018e 0xb8609482e315a6 0x160403081970b55) (w 0x169c3038acd13ba 0xb8e360866f062a 0xc5c0c5812703b1 0x49e19882e30d76)))) (q (q (q (w 0x15344ee8af318a9 0x49c1728d570b4e 0xb8410f8295033a 0x874531828905b6) (w 0xd446fd82b7059e 0x182454882cd16b2 0x1a9c4b5418b854e 0x62c46f812705ca)) (q (w 0x87c14482db05c2 0x298c15b82cf043a 0xb345ac83511bf6 0x8d41538a910c12) (w 0x49c1558cbe824f 0x8d46a54127854e 0x66c42d4127824e 0x76617289628317))) (q (q (w 0x8d401a81270279 0x8764d787fc827b 0x25ca153c2352055 0xc3c1728e0b024e) (w 0xa9c11a83311e9a 0x49c50b42cd86a2 0x285a093c2a7046a 0x4bc02a42cf846a)) (q (w 0xb3c3d6867509ee 0xedc1668351024e 0x2a4437a412786a2 0x2a444ed412f86b6) (w 0x2f8c141812f027a 0x3722093c127054e 0xa9a097c23b0376 0x49c09ec0351366))))) (q (q (q (q (w 0xa9e7d387d88507 0x1f52166c2ad0069 0x24404280351f32 0x8f45598e8c859f) (w 0xd8429a869a85b7 0xb8e10f8d3e85c3 0x1434176c0f909d5 0xc5e581869a860b)) (q (w 0xe2c6ab81831c89 0x73c62f431d870e 0xcee21782828673 0xa0c5ac85971875) (w 0xd5e11a833a8687 0x2a2c4e88b3300e5 0x16c2039c35b01ee 0x10d41ab435986b6))) (q (q (w 0xcc458e826886af 0x24047498e3f06a2 0x9a619d82350afa 0xd4619d843b0469) (w 0xb143d28e35174d 0x2e0413c864286bb 0x9a453982bf0b3a 0xbbc1ab823506ba)) (q (w 0x2c9211ac33b06a2 0x212a134c031005e 0xf2c5a9433b9b56 0x28ba1a8c1eb03de) (w 0x3e446a7435783fe 0xe3e3118cec86bb 0x156a1c9c50b1369 0x27621cfc73b133a)))) (q (q (q (w 0x142c2c6440799be 0x10be03f832e881f 0x10ee37b899d1615 0x11de10b835f085d) (w 0x213c477875b0961 0x199462d8236895f 0x48c1368307099a 0x1b2a11bc3ad0762)) (q (w 0x6c0ba8867119e 0x494091838100ae 0x273c37483ad01de 0x2d2c27487690e82) (w 0xd20bac0f50352 0x6843ec44b793b2 0x6860db8825108a 0x384a0dbc6670cad))) (q (q (w 0x67c5ad44dd8086 0x14660038b1689cf 0x31e22aaca6d0f31 0x29b45c4455b86d6) (w 0x8061008be48adf 0x4da06cc0d90bc9 0xf6c6bf41378356 0xe9e1d386d88b17)) (q (w 0x3fa061c3c30185 0xd544dd40b7816e 0xf0e24d858a81ff 0x1a22224c48b0891) (w 0x22245c4e90cc6 0x1b2a24dc36906c6 0x2e416f458b80ae 0x48c1908301099a)))))))) (q (q (q (q (q (q (q (w 0x144407c8341158e 0x1ecc3b4872f0dd2 0x2fd427442df9472 0x168e2e786c6899b) (w 0x142c69345ab8412 0x16c628881748b5b 0x210201fc03f0065 0x2b5c4d845c995b6)) (q (w 0x840f245d388da 0x3b243e3839b00ae 0x273c39783ad173a 0x8bc31540218e82) (w 0x8be1d882ff04da 0xc8205cc0b90d9d 0x261436b8737045e 0x2cd40cd8a310dee))) (q (q (w 0x374c44a422f81e6 0x16744278dbd0686 0x2bbc68f426d8506 0x165c3618dfb0c36) (w 0x2cb435b42ff8506 0x165c42b82ff052a 0x9b42bd884d0a22 0xa0c0ea87f510b6)) (q (w 0x3eb2136c84f1b7a 0x372c01a42ff810a 0x268c43243438122 0x8d404280910fa6) (w 0x9b614181d704da 0xe6e24b80851a3d 0x33b401a8dc316b2 0x1c74136823508ae)))) (q (q (q (w 0x8d422b8ced006a 0x9b477a85e584da 0x18ae1368b588c47 0x2d543158ca51a3d) (w 0xd4048826d0bca 0x2b02136c2350c46 0xd6c09745e59d32 0x28a2097c1fd04da)) (q (w 0x9b41ad85e31d42 0x9b41ad86f48c47 0x4be311812e8c57 0xd6c1dd8b590c56) (w 0x317c136462384da 0x10bc10f8cea8c93 0x75c136835b142e 0x192611a84570c92))) (q (q (w 0x1ca326c0f704d9 0x192450b826d06b2 0x18ac6e3822880e7 0xd6c037812f01fe) (w 0xb4c595422984da 0x18ac1c88dc70716 0x10bc5df823b0cea 0xce41ad864d0452)) (q (w 0x1b0a114c26d00e6 0x87c0eb8a9d0b2e 0xd6c2178c5f0476 0x8a6114807304da) (w 0xedc11a80870069 0x113a043c26d06b6 0x371c311862b0cea 0xd6c114812f010e))))) (q (q (q (q (w 0x9b407b807304da 0x1cc09e812700e7 0x21e0eb876e80e7 0x21c11a84571c59) (w 0x1cc141826d06b6 0x202a039c26d01ee 0x162043c1b513c6 0x215c42d884b0e0e)) (q (w 0x146c36186090c26 0x36f44288f5b10b6 0x21442bf81b50086 0x1663fa884f0af6) (w 0x39b407bcd570f21 0x299c147846904fa 0x172c0f6821504c6 0x12ec32c8c1f134e))) (q (q (w 0x2d5c2d284bf09f2 0x326a093c1050086 0x4be6be89e10bbe 0x35141a48ef11951) (w 0x27845e5825708a2 0x3d0a09ec5a5025e 0x189c08d41d7856a 0x190c272863e83db)) (q (w 0x8a62228615142a 0xd411ac0911635 0x36c2bf8c2f025e 0x1cc5af814084db) (w 0x4f417a8019006a 0x7ec13e800d041e 0x2fb4313849f0866 0x24541ed826d138e)))) (q (q (q (w 0x46c2bd8c2f18d2 0x285a0a0c3dd0afe 0x189c13c8ca1041e 0xf742bf811b185e) (w 0x30bc1778a1684db 0x64c0d94283922a 0x3cc45e4339833a 0x83465043599012)) (q (w 0xd6e8128034841b 0x46c30b89e11d9a 0x9b41418b1b198a 0xf6c2bf814101b2) (w 0x24546178c8d07ba 0x30dc0a440d98976 0x434280802b0062 0x5b402e81988057))) (q (q (w 0xd34471414182e2 0x71c38e416d8ffa 0x67458f8c4884db 0x13e409382248507) (w 0xbbc06c8bc90d02 0x95457486c2824f 0x11a628d85d2889f 0x27841ef8ecd19a5)) (q (w 0x3642bf8d430f56 0x2e4c280449f85de 0x1b041ef865307e2 0x127c093451b8086) (w 0xf2c1e3817c824f 0x3642bd812707a6 0x49e17982ef022a 0x4140bec68d0a01)))))) (q (q (q (q (q (w 0x127e1e583c714da 0xf7a0bec17d0cad 0x49c3c2849f0f56 0xbcc17780d9022a) (w 0x228c2288790824f 0x127e2bd81270032 0x34a4479844f1791 0x3e643778a8703ba)) (q (w 0x3640218d0d0e12 0x7763c8857b0032 0xf1c77c8e37138d 0x1e440ee89e507a6) (w 0x36fc24f81270086 0x49e2bd81270032 0x20ac0a78075032d 0x292c3ce819b19da))) (q (q (w 0x24449287610e5a 0x80c021857f01e6 0x22e20eec1ab0b96 0xbbc2bf81dd059e) (w 0xbcc06c80e91f7e 0x172c10d87911daa 0x307c00c803507f2 0x36c2bf857b024e)) (q (w 0x77671c86c2824f 0xe24566825b0691 0x17142e5824114a2 0x15fc093865d09f2) (w 0x21744bf8844824f 0x234a10dc84f1086 0xb3e425892502c6 0x113e0938a65142d)))) (q (q (q (w 0x2914198801906f5 0x2724654449f80e6 0x172c1208a51089e 0x10c32e84f90b8a) (w 0x174e6ba8cee889f 0x9740308a6704fa 0xc9c094841d139a 0x8643c883cb0446)) (q (w 0x172c10f8019006a 0x13e42e284bf05ea 0x15fc2bd8127089e 0xcb46f4851a8253) (w 0x7ec31086251c1a 0x107602186670d86 0x172c34784ff0665 0x170434d46218b8e))) (q (q (w 0x5f42e245c189ea 0x188419683270b82 0x13fc2e5417d8cae 0x1e4424482190666) (w 0x3640be8681083a 0x5f60948657089e 0x1e447908ddb1c2d 0xf7c67285c71bea)) (q (w 0x3640218df51872 0x195c227812702fa 0x36a41ef43338252 0x99c1a4441d9826) (w 0x146a2e0c1fb042a 0x10742e0879119ca 0x10c2bf86670666 0x346fa865701b2))))) (q (q (q (q (w 0x4a40be8cc501a2 0xd22094c44f024e 0x4a450b417d84ae 0x31846764127824e) (w 0x9f45a483b51942 0xf6420c84230236 0xd400c81fb0be2 0x42463f807c8253)) (q (w 0x76c67680ad154e 0x641da8247049a 0x91c70f80b3006a 0x29c4347812913c2) (w 0x2b62bf857b024e 0x2ac03b8af70235 0x93412380ad19da 0xd409480b313c2))) (q (q (w 0x1a3c2bd81270afe 0x372c4f040ad94e2 0x4a62728e6c8213 0x3ae8118dbb01d5) (w 0x2b40948ddb0211 0x111c2ff40ad8afe 0x145c50b412988a6 0x134473643338afe)) (q (w 0x113e2368a76883b 0x2cc124841d19dd 0x15fc0fd81ed0252 0x13467788266883b) (w 0xed40ed803b19d9 0x139611d88c28077 0xe1407481970076 0x197426882f30ef2)))) (q (q (q (w 0x1a6c27784f709ea 0x7b41ea8129083a 0x15fc0fd8e1f0166 0x15ec00c80d90086) (w 0x16201dc333006a 0x3a40cb83d5999a 0x15fc0038543083b 0x15ec00c80d90086)) (q (w 0x13c67744d1806a 0x285408d83d909a2 0x96c13a827704f2 0x278401a857b0032) (w 0x18420e404f8afe 0x181c006820f159a 0xd401d804f1942 0x10c05683330032))) (q (q (w 0xee2bd857f01b2 0xd4027c2351b0d 0x1a043a38517015b 0xee06c857f0076) (w 0x96c11ac4771d19 0x2dd465081eb172a 0x83e107842b05de 0x2b340cb81db0aed)) (q (w 0x2cc0f682670252 0x3a403980350086 0x378c107857b0032 0x15fc06c81270076) (w 0x65c50a8d7a883b 0x97413b827902e2 0xd4021841d04ea 0x15ec00c80e900e6))))))) (q (q (q (q (q (q (w 0x49c01d8de3041e 0x33b2107c57f01b2 0x1840cb81db014e 0x39b40fd8005159a) (w 0x83c70f8ca10c0e 0x15fc00c803501d2 0x378c2bd80d90086 0xee199803b00e6)) (q (w 0x33b20edcacd02e1 0x1d3c1f9820f8786 0x36401a800b07be 0x8a408d861713c2) (w 0x197212ec57f0076 0x83a199c4bf05e6 0xf7c5e483f309de 0xccc807800b04ba))) (q (q (w 0x278406c8ca104ce 0x15fc114811b0c2e 0x83a12ec03b006a 0x2dea107c4ef09f2) (w 0x83c5e4441d8e9e 0xf7c2f58035083a 0x185c4f080d90022 0xec2bf82290236)) (q (w 0x83c01a441d84ba 0x278406c801107be 0x15fc114811b0c2e 0x27c2107c25d0076) (w 0x1d3c34d85010486 0x107408a820f1792 0x4400683df0bd6 0x15ec00c825d000a)))) (q (q (q (w 0x185c4f0812701b2 0x15fc01d82290236 0x9766a4869a841f 0xf7c34085eb152e) (w 0xad406c8df50e8e 0x185c4f0820f1d9a 0x15fc01d82290236 0x278410782b51ce2)) (q (w 0xec114811b0c2e 0xa4400c403b8afe 0x3a40658dba841f 0xee41558cea8197) (w 0x79617e81e4883b 0x3a2217ec0190f9d 0x43e2bd8019021e 0x216a215c4fb1061))) (q (q (w 0x1efc45844d18b92 0x30b43548e1a8a2f 0x146e00c8d4513c2 0x1aa41ac8d4d16dd) (w 0x6d402c844f1d32 0x15ec01d89bf0a36 0x7440a343598afe 0x2e6c3eb8503130e)) (q (w 0x173c2368085034a 0x210c46e88df1046 0x10ac06c80eb06b2 0x49c3a3865f137e) (w 0xac467540eb8afe 0x272462e89e1076a 0xd6407588e28857 0xec021857f0856))))) (q (q (q (q (w 0xda46a289e081d7 0x26bc6a543598032 0x29dc22781e112ce 0xcdc1ac8b1f033a) (w 0x49c01d89bf01d6 0x253a075c57f0af6 0x2e3465085cf1dfe 0xd436186091b9a)) (q (w 0x40b41d889d9052a 0x1ee43a08a9912ce 0x391c4a743598f7a 0xd6443089670d52) (w 0x329a215ca77137e 0x145c2eb902d067e 0x33443a3865f0856 0xec021857f01d6))) (q (q (w 0x3ae2bd902b024e 0x2e7a114c2291bf9 0x113e01a842b81da 0x24944a58d4d17f5) (w 0x173c1ac868a8a37 0x237c466816d130e 0x1cc28d86a911a6 0x150e1a689ae86b3)) (q (w 0x40ac624835912cd 0x244227435980e6 0x3962227c46d16de 0x1dcc3198c8908ce) (w 0x1be44c28a990e6e 0x10ac4c9446788da 0x1454048803508ce 0xf7c0b18403089e)))) (q (q (q (w 0x253c47d896d102a 0x24c4471891b12c2 0xd6448e888b10b6 0x2784087902b1892) (w 0x8a408d86090c36 0x315c039857b0afe 0x49c06c804301d6 0x313c2bf803b0452)) (q (w 0x10c7ad40eb8076 0xbdc40a43598076 0xbde464896d11f6 0x100e01d80430d81) (w 0x97c0fa8213007d 0xf2c075833315d6 0x15ec00c84f909f6 0x3ac199881c807f))) (q (q (w 0x1ffc7b088f68427 0x23c447588f511f6 0x22e411788048857 0x10ac048892910e6) (w 0x3902117cb2f0d56 0x8bc3e5444f8506 0xf0c6c6446786fa 0xf0e0fd861f07be)) (q (w 0x216c3fa846910ad 0x2cbc233884b10a2 0xa0c227885088cf 0x1b0c0b983c308ce) (w 0x3542141c389029e 0x1fd442b87cd0682 0x214442a884110b6 0x8f412480328787)))))) (q (q (q (q (q (w 0x7d414184e5076a 0xfc065821314b6 0x49c06c80430af6 0x3ac199857f0076) (w 0x13e427d83cb06b2 0x2c9201fc4030ca6 0x100c329803f1386 0x1b0a01fc0eb09f6)) (q (w 0xf1c20883df0896 0xa0e132820c8427 0x364021821319dd 0x15fc01d8c37006a) (w 0xfcc1ef845301d6 0x3641e3828313ca 0x84e075865d0afe 0x249a141cea51c55))) (q (q (w 0x26bc40243cb816a 0x2d4495892d1262 0x12945f380590796 0x18641ef842508ca) (w 0x364021857b0506 0x49c075857f0076 0x2c7c0ce8035066e 0x1912141c35906ea)) (q (w 0xd41418375871e 0x364005810d1aee 0x14040758b530afe 0x2d443a42838426) (w 0xccc2bf82830b52 0x6408a40b581d6 0x140405a80050e12 0x92c12486c30426)))) (q (q (q (w 0x10c2bd8243047a 0xfc5a983330076 0x3b3400c40b581d6 0x21a2109c0eb0af6) (w 0xce42158ed5074e 0x1824114820d070a 0x2cbc01a85cd0d86 0x15ec1da8291049e)) (q (w 0x19742bf803b0086 0x32c05a812706b2 0x454013802d01b2 0xccc01f8b530426) (w 0x263c0c440b581d6 0xc0c76a860d00b2 0xce4212842b08ca 0x1864168838507be))) (q (q (w 0x49c2bd8229041a 0x36406580eb0afe 0xec3618035052a 0x1d7c1ac8b2f0086) (w 0x2c27f80ed0afe 0x2d4c1098115004e 0x2d412380eb0666 0x3b3401f865d006a)) (q (w 0x3b34075405981d6 0x18646218778816b 0x3ac2bf80d9041a 0x10c01d86c3078e) (w 0xfc02c85010cba 0x5ac1698c98807f 0x151428d894880b3 0x2cbc17b822f1a4e))))) (q (q (q (q (w 0x6266cd885a822b 0x1f40b9811510aa 0x10ac76a8ced0156 0x18240fd8b2f0672) (w 0x1f601a80190d86 0x1f41da823d0065 0x8343bc838504ca 0x140c1be857f152e)) (q (w 0x197c16b84f509ee 0x49c0758b530cae 0x13bc32e80430076 0xf641e989a50196) (w 0x2d400c853d0842 0xfc2bd835901b2 0x8ec79f820c80fb 0x14f41e9842100fa))) (q (q (w 0x13d432e80b50032 0x15ec01f84ef09ee 0xd64075857f01b2 0x1f64e48790807f) (w 0xfc03e81dd13c1 0x10c2bf803b01d6 0x3a40ef81988077 0x3eb404286d2807f)) (q (w 0x15ec6798d031636 0x14040c08cd480fb 0x43403e85030056 0x32dc21983dd007e) (w 0x3df41b9864f074a 0x16414a82ad04f6 0x15fc4fa8ab50dde 0x195471e83cd0af6)))) (q (q (q (w 0x10c32886c105e6 0x1b0405682ef0076 0xe2c021803b0ca2 0xfa015c03b0b4a) (w 0xf641ee8b0f0a52 0x3df402c80650866 0x38a4156827b0b4a 0x15ec2bf8ab50dde)) (q (w 0x194417782f31c7a 0xac1c580430076 0x3914605803e80b3 0x1bb422085f1088e) (w 0x1a5c3a7851f0a4e 0xfe2bd83710d32 0x190c301805d1c09 0x1f615f86170502))) (q (q (w 0x17430184470865 0x13d4019405d84fe 0x157c587805109ee 0x10cc72281ef07b2) (w 0x641c5857f00ca 0x108c2e940518af6 0x180c3a78695161e 0x1740288d471efa)) (q (w 0x1694113803f00fa 0xbcc71e83cd0afe 0x64015838b05de 0x194402c80350af6) (w 0x38f412d80430076 0xec71e8c410076 0xfe26c86808057 0xbf2015c02b142d))))))))) (q (q (q (q (q (q (q (q (w 0x1460ce855f0e3a 0x285a02cc33f12f9 0x10c4e4407d8d86 0xae015803b1c7a) (w 0x2441a182cd0fc5 0xacc6ae40ab810a 0x10c64586c2816b 0x32e01582b30076)) (q (w 0xac1598ad5142d 0x322c32140cb8196 0x3ae28f843e81b3 0x216c086c5cf17f1) (w 0x229208ac84509a2 0x199c5dd80eb1672 0xaa46c38115024f 0x21543e68eeb10ae))) (q (q (w 0x10c2bf8851108a 0xec2d2802b079a 0x49a0c0c57b196e 0xac01d83cd0086) (w 0x145c154860c824f 0x4320eec8d911be 0x252c4a782a9067e 0x77435488bd1292)) (q (w 0x17e41c38865054e 0x1b0436186510b4a 0xec021857f024e 0x32c0c0857b196e) (w 0x32c35082a0821b 0x15fc08685130afe 0x1d62086c0cb0302 0x6061088bc30486)))) (q (q (q (w 0x39c419782470fcd 0x77610881fb1d0a 0x25244048543129d 0x32dc01d85a50d52) (w 0x15ec1038b470af6 0x87446f41df8afe 0x77c471816d11ba 0x60404081dd1d36)) (q (w 0x15fc103810d021e 0x32dc01d85a50056 0x39c2040c57b0196 0x90464740cb856a) (w 0xac04082b50522 0x355405640818076 0x17ac77b80ac821b 0x169401583cd021a))) (q (q (w 0x15fc2b980810076 0x2b604080350056 0xdd4015857f0ae5 0xd401d83cd0afe) (w 0xac07585e90102 0x238461e40ad815a 0x24ac49688051262 0x215c14e811481d7)) (q (w 0x3ac04888551dd6 0x3ec597842b1daa 0x16942bf804f024e 0x20400c80350076) (w 0x3aa027c0ad0af6 0x3ec2bf80eb8122 0x15fc76a857b00d2 0x2b400c803b0b4a))))) (q (q (q (q (w 0x20401a857b009e 0x150c42d410d824e 0x215477588570fea 0x15fc093810d10a2) (w 0x6407d803b0b4a 0x15ec0278069015a 0x2312086c081006a 0x86c5bd82ef09ee)) (q (w 0x17342e7829d10b6 0x21540bb8eeb10ae 0x15ec034857f10a2 0x2cec5df8da6821f) (w 0xcbc27b8a4e822b 0x3a1408a8651118a 0x45601581fb0076 0x1a407d80eb2055))) (q (q (w 0x14b41328a9a81d7 0x1a041ee862701d6 0x15fc27d81110cb6 0x3ec086810f03f6) (w 0x20401a857b0032 0x2b402781150056 0xac4e2803b0b4a 0xbbc0754111809e)) (q (w 0x43408781150222 0xd407d80ad009e 0x15fc2d280810032 0x13e015803b0af6) (w 0x13c01589991b0d 0x2b604887ca8103 0x17e414586eb0069 0xed411e824b16ba)))) (q (q (q (w 0xec01582c50afe 0xac4cc8081009e 0xda41da4081809e 0x64015804f0562) (w 0x1cc402740eb8af6 0xac1588d490056 0x15fc1ea410d809e 0x3ac2bf8a7b01d6)) (q (w 0x13c0398035024e 0x194459f410d821a 0x10c08686c10d86 0x43e6c3810d8076) (w 0x24401a82b115a9 0xd047b04111942e 0x4460888924822b 0x25d40488e430069))) (q (q (w 0x24cc4b481ab022a 0x1a84465896f102e 0x3ac040857f0222 0xac086804f00e6) (w 0x33ec087803b0b4a 0x3bd2015c57b021a 0x1a8c46b403b83a2 0x208c1d188e4809f)) (q (w 0x33fc556408194fa 0xd6a075cd030412 0x285c58d838704c2 0xac5f08a1705d2) (w 0x5040c9402b8086 0x1f3c67c81b88087 0x17fc5a48606821b 0x17fc221811a821f)))))) (q (q (q (q (q (w 0x3e452441118b3e 0x49e025870c822b 0x6dc501830b1c79 0x3f341b783fc8283) (w 0x11b447541778a6e 0x169426e41b791ee 0x77e01e8a170cce 0xf643c18f6302ed)) (q (w 0x140c5008ca682ef 0xac7808b3b03ba 0x148c7e641dd807a 0x208c7b181dd1182) (w 0x78400c8177181e 0x235c46c8d9d026e 0x23741f388d30afa 0x23440158f0103be))) (q (q (w 0xf450b866709ba 0x3f34607852283bb 0x367409b81e102ee 0xac780857d11b2) (w 0xf450b866711a2 0x303c66c41df91ae 0x135c29b8535040f 0x285c33388d11f9a)) (q (w 0x11b446f4213807a 0x3a14653889b022a 0x3c042a688d91f3e 0x285c33384dd0056) (w 0x7840ef89bf007a 0x1e3c2da41158426 0x173446681b30042 0x3d244118337194e)))) (q (q (q (w 0x4cc6ce80ff14de 0x4541a285930ada 0x3c0432381fd0426 0x168446788d10056) (w 0x199c26e85a511ba 0x367207fc03d142e 0xac78081e1026e 0x14dc1034115807a)) (q (w 0x135c2c988d9022a 0x3d8c07f83fd1676 0x285c33388d111ae 0x213a07fc1dd007a) (w 0x40b46678aad13be 0x1aa469a836b006a 0x329c0f085a501fe 0x199c26e8bb70bf2))) (q (q (w 0x1d8c5f94115807a 0x50438a84ab199e 0x3a1465381151182 0x5dc20f81e11f3e) (w 0x3c042a68c0f1ec6 0x3fc35489450056 0x199c08284dd0a06 0x199c26b8cd9007a)) (q (w 0x5d44274115807a 0x12ac0f0902d0a1a 0x33d40a0817706ca 0x2edc44d861b161e) (w 0x45452b8b3b066e 0x1aa40158f01128a 0x13742d2810501fe 0x78208ac03d0cce))))) (q (q (q (q (w 0x273c1e884e706da 0x17342da878f0e82 0x29bc417833707ce 0x15b409989bf1b3a) (w 0x259c08a857d0b26 0x1aa40158f010b4a 0x13742d0810501fe 0x50207fc03d0cce)) (q (w 0x4563338a571676 0x5062d28bad021d 0x32da07fc0ff142d 0x183a0bac19d1832) (w 0x2ebc5384177856a 0x77e08781dd8cd6 0xf407f8f5b142d 0x5ba103cd4b01ff))) (q (q (w 0x1f3a0b7c8491ae6 0xacc68f417582ea 0x86e56a8213855a 0x1d1210ec2e90079) (w 0x159c1ae42278072 0x11424e84950996 0x8be1b08f308453 0xde457c838d040d)) (q (w 0x295c08a85f91d0a 0x1594341861b1f9e 0xa0e1598d5e822b 0xda45b581271441) (w 0x15a42b2856d03fa 0x9f45db803c824f 0x22f416e884e8517 0xafe0ea8a248553)))) (q (q (q (w 0x2072166c2e90825 0x1c340a68a8701be 0xb762be8eae85a7 0xcdc1ca82d311ad) (w 0x23bc41783b1075e 0x279c65342e98eb6 0x196c16682d705ca 0x80c23f803d0cde)) (q (w 0x13041498737129e 0x3402f82e91f9a 0x2b1414a82b313b6 0x2a405788a104f6) (w 0xb743f180470122 0x249448488ef1442 0x15b42bd857d109e 0x165c2ca85690aca))) (q (q (w 0xc440a242cd8b26 0x2e0455442dd8296 0x7fc14582750e1a 0xbce58e881c85d3) (w 0x208c55983910715 0x90c0a7815702b2 0x68e0d183b085ef 0x3c6fc83530239)) (q (w 0x9ec5628005001a 0x15ec05480af0486 0x16542b485650ada 0xf217ec5930b2e) (w 0x37c26083338cb6 0x5343868315150e 0x15b42bd82fd0673 0xbf62c985970aca))))))) (q (q (q (q (q (q (w 0xb4443282e904e5 0x159404286a50fda 0xb342b685930b2e 0xa9a139c43505fa) (w 0xb4c60b42a78afa 0x68c1d78337072a 0x3b40cd89850e6e 0xad4157820105ba)) (q (w 0x9cc1538ced006a 0x165c2b2857d02ae 0x15b40d082cd0b26 0x15f478a82fd052a) (w 0xdca0d1c2fd0ada 0xc2c1948d1f0efe 0x32d2139c2f30486 0x9cc16e8df90722))) (q (q (w 0x68c6ce82d30486 0x164c2cb85650ada 0x2a1c54283888347 0x4fa139c14505ba) (w 0x35dc190803508fe 0xb5c194811d1082 0x9cc0768b1d05e6 0x6841698337108a)) (q (w 0x15942bd8d9d0f9a 0x15b417e85930b2e 0x159419c413f8346 0x15ec2b685930b2e) (w 0x8f412b8a50854f 0xd41888291051e 0x1f0445842d19cce 0xcac76488211166)))) (q (q (q (w 0x1cdc70783370406 0x13cc37b89850dae 0xa9c168814501da 0x165c2bd857d1e02) (w 0xbf40d082cd0b26 0x4fe09f81a30ada 0x3a4a0d0c57d19d5 0x38ac16d42a78736)) (q (w 0x95412f82d304e6 0x4fc0d08291051e 0x164c2cb85650346 0x208a09fc56d05fa) (w 0x28820acc15702b2 0x11c60841a391a2 0x15f446988430346 0x1aa416641a3827e))) (q (q (w 0xdcc14c41a38346 0x3fb41a88fcf0ee2 0x5ac1c58389150e 0x28841e68011002a) (w 0x15b42bd80450072 0x68c2c985970aca 0x259212fc2cd027e 0x97c5108d890afa)) (q (w 0x7e40fb850884bf 0x142474581a083ef 0x12c02081f7008e 0x4fc0d1825f07a6) (w 0xde419942738ada 0x2c740a383890626 0x7dc13980df05ce 0x164c2cb856d0af6))))) (q (q (q (q (w 0x10402583d30346 0x6fa06fc13f04be 0x2a1c71f830b023a 0xf20fbc1ff103a) (w 0x6fc08e82739702 0x7dc284825909be 0x165c1e98041001a 0x12c2bd85650ad2)) (q (w 0x4fc0d1825f0ada 0x11c52a81a0837f 0x97c2b6804b0a12 0xdca0d0c13f0346) (w 0x6fc0d0835714de 0x340fb850904b2 0x15942b6857b01be 0x68c2c985970ad2))) (q (q (w 0x104211804b07a6 0x1072020c13f04be 0xa9c04a85970afa 0x2540208a750afa) (w 0x126c08e8df88097 0x12a04ac0730026 0x12e2cb8041024e 0x25406fc71d1849)) (q (w 0x1c745834095876e 0x25402387df092e 0x15942b6857d0096 0x49c2bd8a750b26) (w 0x12e51085970082 0x25674c815911ad 0x137c0a38369021d 0x2c00a83c9023a)))) (q (q (q (w 0x165c2b6804b079a 0x1040398a750b26 0x37c68f404b8af6 0x29d40258849024e) (w 0x1062cb857d0082 0x7fc1dc828b163d 0x3b4458f404b80e6 0x49e0398d1f01bf)) (q (w 0xc4c01e84131b6d 0x213c09383b70616 0x2df40cf8bde824f 0x12ac35481e11046) (w 0xbdc01e865b0826 0x10402581270146 0xc2c1dc856d0b26 0x165c1db83650626))) (q (q (w 0x1c9a09fc0730af6 0x196c20984ab1746 0x192a0acc0730146 0xaa446b8389029e) (w 0x20240cf8159129a 0x4fc41788bd129e 0xcdc1b2830b0626 0x1cc08980a3076e)) (q (w 0x164c020804b024e 0x49e2bd856d0b2e 0x230209fc049015d 0x12c093807301be) (w 0x15ec2cb85930082 0x366c42a404b807a 0x28740c08bcd006a 0x367428885690aca)))))) (q (q (q (q (q (w 0x211442488a710b6 0x213402081b30fea 0x37e2b6804b0af6 0x213428882df09d5) (w 0x49e42081130fea 0x49a0acc5ed14dd 0x36741be8bcd151a 0x1aac0ac885b01be)) (q (w 0x10402581b30b26 0x213442486470ada 0x37e6c4857d0af6 0x96c5d5805d0501) (w 0x1762be861b0b0e 0xf406f88c11b3a 0x17446040df8af6 0x288202ec03d0af6))) (q (q (w 0x2a2430141278bc2 0xcc45cc811704ae 0x2edc35f837b0ca2 0x78208bc5a50c36) (w 0x44c0cd82070876 0x44435f81170cbe 0x165c2ca857d0c36 0x10402581b30b26)) (q (w 0x15ec780803d1182 0x15b406f805d012a 0x186c08b811080bb 0x23042cb85950afa) (w 0xcdc52b8b2f0af6 0x12c020803d0b26 0x199c59d405d80ba 0x1f7469a8ba8822f)))) (q (q (q (w 0x1afc5e684c10bf2 0x15ec08288a90cb6 0x56602e803d0aca 0x92c6bb84010849) (w 0xcbc19a82490486 0x16945108b070422 0x56435d81111372 0x37c2bd85970afa)) (q (w 0x282421a8593007a 0x2a02088c59500ba 0x17401e8bcd0432 0x144407a80a082b3) (w 0x56410381e112ce 0x4441778f01012a 0x10402581b30af6 0x10d401e80df0ada))) (q (q (w 0x2862ca805d1412 0x11d428882a30915 0x81c0f086a9069e 0x1cdc1e8902d194e) (w 0x261453b899d1466 0x6cc04a87270dee 0x282411680df0ada 0x2cbc08980a30b2a)) (q (w 0x15ec050804b0082 0x164c01e805d022e 0xf8c44182368143 0x28dc34583e71a62) (w 0x1cfc28885af1616 0x1e1c25b41118f76 0x2820acc7ff1022 0x1745048435015a))))) (q (q (q (q (w 0xf202ec59501be 0x19bc4cd40a19342 0x37e02e857b007a 0x81c0f086e50221) (w 0x25439386f71496 0x1aac0898b2f1b3a 0x2f7a088cf010366 0x25410381e10a22)) (q (w 0xb9432d84ab1b3a 0x6863378f010366 0x191c0d08111137d 0x44408a8a468223) (w 0x15f43378105179a 0x1042c9856d0af6 0xf406f805d0096 0x12e1a682068083))) (q (q (w 0x2c2c41c83cf11c5 0x29fc3608f5b0cbe 0x2674020804b075a 0x2d444c287370dee) (w 0x6cc04a857b1e02 0x176323803c8097 0x12e0f0902d0096 0x37e4a48703129d)) (q (w 0x315a088cd730995 0x3f146fa41158082 0x21408a88650222 0x19b421a8091006a) (w 0x12c01e80410d82 0x2d2413e85068097 0x19bc02581a19182 0x15ec21a86c30d82)))) (q (q (q (w 0x1b0c309803d0082 0x1b82025cd9d0082 0x1b0c03982bf04fa 0xa4458341a38082) (w 0x8f41258645086a 0x36741dc83b50b3a 0x15ec33381a31182 0x6ce020804b17c2)) (q (w 0x6cc15882c504a5 0x2f846ce81a31182 0x12c2bd86670082 0x385c10a8f188097) (w 0x2c0c08b41a38b4a 0x10402586c08367 0xc540c9404b807a 0x3f1416c89db0d82))) (q (q (w 0x21401a87e3039a 0xb3c0b188bd0122 0x12c020857d029e 0x1f647e2803482c7) (w 0x2c7a0dfc8b31a1e 0x68436141cd80e6 0x199c0e688eb037e 0x2d4437f819d0d82)) (q (w 0x3c042be8163025a 0x10401e8be10af6 0x3d6c0e641639b3a 0x6860208be1039e) (w 0x81c0f0881902c5 0x15ec7808041205a 0x58e025803d0342 0x6ca0dfc0411391)))))))) (q (q (q (q (q (w 0x6ce0208bbb0c32 0x1ecc51c842712cd 0x175c0f08b0b0a22 0x7de2bd8f01086a) (w 0x8de3098b7f1439 0x8dc55f8ad703ed 0xc646fa81b3022a 0x1045f081bf1182)) (q (w 0x58c58a804b0342 0x2c1a0d0c57b1e02 0x68c3a38f21042a 0x10d40d080db0b4a) (w 0x23040d98115046e 0x1045f08df5037e 0x4562bd81630632 0xedc121836513c1))) (q (q (w 0x15f424081cf0772 0x202419e88ee82c7 0x45608a803c8343 0x133440c85490259) (w 0x3fc4f488e302da 0x1ff47808041119a 0x45475988d71086 0xc4c0e641158af6)) (q (w 0x73c1db81630d82 0x4560258041022a 0x1ec0a280450025 0x66400680cf04fe) (w 0xf7407280430326 0x442021c67d15ba 0x1040cc8dd100ee 0x1de02581150392)))) (q (q (q (w 0x3b1c147811119d5 0x9f413f8279032a 0x4540e4857d0c16 0x1b0433686c30096) (w 0xbec662412d8082 0x35ac2bd857d0b4a 0x4540e48dd101ba 0x104360866d0096)) (q (w 0x1ec02f860682c7 0x17e0ed819518de 0x173c23885a10df5 0x18641f38a7700be) (w 0x81c4b388650c26 0x374406e8163137e 0x23043048f010afa 0x1b04021857b025a))) (q (q (w 0x12c08a81c90d86 0x1b14088405f8082 0x17c08a80410c32 0x1b0c36080430cda) (w 0x12c08a81c90082 0x23bc0d687e28087 0x3b1c33c807680bf 0x7fc1ff80e30d82)) (q (w 0x12c08a81c90082 0x12c07f80428097 0x12e08b83fc8087 0xf203bc0f7094d) (w 0x1044ea80e38096 0x10434886c081ef 0x199c08281328223 0x3de07b8111007a))))) (w 0x1f2a088c7eb0069 0x1b0433780771a1e 0x10401e857d0086 0x4b61618978822b))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,15033811097),(15,1271282688770091462077457424766480533688680471),(16,589388002770738417019819339684221330645021),(17,65288783422209257534333078),(21,1990871),(26,1425454),(27,9740205157030922625030),(29,106114617385105),(30,242),(31,1135043461982658740),(32,16980386013),(33,16980385978),(36,7822338328240803946633),(37,9335174031209408135340),(39,12483272794),(40,1008912431014191137),(41,1085494517682217105),(42,76473745668175471400386712),(44,96718677800160054364004384),(45,55497297287835200326191574136708972610),(46,115),(47,864770299332403231),(49,8965991420967171367046),(52,1008911881928704047),(53,73450139590326567721721994),(55,76473745663680668939780273),(57,1581239),(59,9335043396031472828584),(62,15839494330),(63,12550856883),(64,1135009371148263485),(67,1008892088638775327),(73,193138595101796551330933850118),(74,102265050619931),(77,14362001441),(80,139102583742645),(81,14362787926),(83,53198934889711963091337350),(85,95113796247583),(86,102815679242271),(89,9298240001319024312492),(90,96218610016391),(91,1035951073960067174),(92,2312442300355490579888528234397717),(94,1121528812863299737),(95,3813882065134531181969828853543102339344777250),(96,37783396393906147640672288),(97,2028471242300489109506482273075206),(101,132503433502889),(106,133605830647955),(108,1085492318726127791),(109,16309346334),(111,886440030015159618383001608271),(112,8117409665079062012051),(113,1139547609419382956),(117,1135033562148757543),(119,708186330525489717430808944659),(120,1121528812863496361),(123,139104932864172),(125,123158188458017),(126,886434589258986293865833160751),(127,2039994),(128,1094501718145065135),(130,16376553667),(132,927840491097415848),(134,1008912431550955553),(135,124258371403944),(136,126455514972239),(137,117659959230487),(138,1139534413669171264),(139,1139547611231617193),(140,117659959230615),(141,129757540368588),(143,11745468561),(147,76473745618639724528509122),(148,15168282765),(149,1544765462205054998),(150,123708011520145),(151,8892371099300566302895),(152,623993417178057513059625566343),(154,12618117929806504124441),(155,436899197472727065),(157,4381495706021814894946548746158214),(158,74962366974171607375143080),(159,524949448326766574443886280849),(160,9187573050424897913012),(172,792354167776212234687350046744),(174,65288746528717261354746001),(176,282277532887434866873424109578),(178,188022327369750),(183,1013426478417043486),(186,1008902535140999201),(187,1121528812326477993),(189,1121529912375025817),(190,8966158064598207799434),(191,102816216883354),(192,1094477526070583465),(194,6752269527285920596103),(196,5030631838867452818658467195912222),(197,10552654568842296770582),(199,12987070831177367224352),(208,864774697379110967),(218,85772108308513),(219,8855365002463449587776),(220,123155772473377),(221,76473745663680668939722921),(223,16980385965),(225,864770299802632225),(235,132506654728361),(236,1094475326912929942),(237,124257297457298),(238,136905506963637),(239,1121529913046286504),(240,12483493912),(241,1342104577746755594),(242,282270278373169389826809610246),(243,106114214764697),(244,873790146729820294),(245,873792345753075846),(246,9298240001318822969516),(247,124804368777350),(248,7674768860558251925640),(249,13892960409),(250,873791246241448070),(252,873797843311214726),(256,98967791960232),(259,1523832),(262,124258639896746),(263,123157114831001),(265,810745251450986526),(269,842272098110021662),(270,12550840499),(274,8523413684433464967302),(275,53199119357155449502834823),(276,4888617846137127259714761394430097),(277,8486322025807343845510),(279,1121530462734835865),(280,7896048723000072126550),(281,83569393803297),(282,75262532177551932897190023),(284,833266547921461338),(297,131956496252959),(302,9187523502579975053481),(307,837765199746654346),(308,1094484123408851079),(310,869290946961055897),(311,1085492319867273425),(312,75264598406561666725937320),(313,12550856874),(321,7674633757517434527889),(322,129757540212911),(326,72846377854976078946623658),(331,10470006812),(335,34155991763778151293124625),(336,1135020365459718175),(338,36572404367797585294180384),(357,11677679695),(367,6957173539756478022558477596229657),(368,1121523865665069209),(369,127005875364013),(374,12617969311017995788313),(378,837769598330101906),(380,132504104542361),(383,138548129423391),(385,8117508742071639507089),(386,12618009843414642122777),(388,1040455770481967273),(395,9187523507529656582328),(398,9334966834837874622625),(409,16376283314),(413,927825091357057057),(419,1008906376451637281),(420,1094501716869857418),(421,1085470326144606353),(424,73449143448125039587704966),(427,1089973926376087722),(444,121510397894811),(456,98967926169768),(457,113643491678320666228826199),(460,7084252354570109820987),(463,97020761604567522381144119),(468,1085473625216508057),(473,75263897281644985362677856),(481,614090803521236674389132574750),(501,138553498271835),(506,56221839824645732097507474),(509,963883583378350214),(512,1035945575865442438),(515,279794095989347741577211330592),(519,12987052816778924843040),(521,9335151513211137122482),(523,139104933011687),(524,136903225057464),(526,927847637721546896),(532,8966162581944348033224),(535,102816686727334),(537,113263389532298),(538,16107970638),(539,13245271208861257801798),(542,869292046203699247),(546,15168282794),(548,1085495618469372113),(552,124257364730029),(554,123157114863769),(556,8560329705972183711912),(565,1094501714923724970),(570,26296202859679909463449626),(571,1121499123834757255),(572,131951059927087),(574,130873119857255742324334617),(575,3383607),(577,66498779112442267255906444),(578,9298240007366338158752),(580,127008761127081),(591,614088083216596963906486075542),(592,299615645461810701747874029590),(599,58034195131010153336487958),(600,19647258430245742634549270),(604,12470512453668838203410),(608,117661972979858),(609,133055269986450),(611,846853145309220564801958363154),(614,626464155262989654142744985622),(616,1116998272918429726),(621,134702188298408),(622,134156727894237),(642,132504104444049),(651,9150449853955188408377),(652,8486344547653704138899),(656,75264524556531677361733805),(658,102459378095159737850150922),(664,9187564043773922443440),(677,139104597336235),(681,1085494517749383337),(682,8560329705974532849870),(683,138553498763357),(685,1121528811387101353),(687,106114483200145),(688,1121502421430018193),(689,2515266406971510306941989988876316),(695,8560329705974331482318),(696,9335043399330477555887),(700,12987016787981636993041),(706,102816418201768),(707,12550774938),(709,222849156487367541195838472198),(721,36574175471421784959795225),(723,16242229475),(724,80273610948638),(725,36574175471421784959868953),(726,36574286124867380379582496),(728,3772827794972758805009603550765081),(732,4612122915974116999197),(746,1085497817961980074),(748,55617266144289887205113992),(750,1085497266461343889),(754,837755294678491163),(776,1103480874954039442),(782,102264380407942),(791,9298023790048297885727),(807,102815948316811),(834,710614156725252678529719926816),(847,869295894964707473),(856,1134987379708313691),(858,7627097172625338603273428251639856),(867,4464580488031405129753),(868,14499438098204019736582),(869,1825580289944514897476308764278790),(870,14315123789751604543522),(872,1121528813870252205),(874,4381495706021261492624337325392006),(875,3449143),(878,3547439),(880,9150454355355390812312),(883,3514649),(884,3547417),(885,138552289910815),(887,106115422871725),(888,1008911879848984609),(894,1139544862452531371),(898,3186987),(902,534854176828936409132123234440),(903,131956495212575),(905,93698650647388621143105574),(909,3481903),(912,12986944724889504055321),(913,299610809352780439751368245280),(916,7674768869354546372753),(919,3547447),(924,869295894494945425),(928,3547457),(929,9003105606937009922230),(930,6494033124652764766344),(934,8265118743802991411374),(936,1121523315976560841),(937,133603213615279),(939,3481935),(940,1094477526137757862),(941,105563585986593),(942,3187027),(947,3514711),(950,1139543211440177346),(952,1094498968627798197),(957,1116972981198831736),(959,76473745411448850015985837),(961,76473745663660875314561177),(963,11806758476516061282336),(964,3449191),(968,98968060395688),(969,11437823592292419944470),(970,102816082534539),(971,12550791334),(973,86441553801713007995387935),(974,10551947467966604615705),(977,299615645646426766220542205984),(979,16980517040),(983,1094477526070108243),(984,8523350641186648252554),(986,954876934080757954),(987,8486322008206566809616),(993,9150679567226287792326),(995,11437373169657520209951),(999,123155504037921),(1000,1121515617918664857),(1016,123158188490785),(1019,810742502202212376),(1020,1044962121035997319),(1036,86749762600709384632279065),(1037,6040444975),(1039,1121502421899804825),(1049,13825163311),(1054,138550546104488),(1078,864771402066083904),(1080,1896081970556502072),(1083,102266662387880),(1084,14315123807345938333762),(1088,1008886590141939808),(1090,1072180897788982561040507330582),(1092,86441553801710807428620317),(1094,133605831188693),(1096,1135006073687965820),(1098,139104395854000),(1101,16980541681),(1103,68009198638803042557984921),(1108,1099011914909532372),(1117,9335169526511208628397),(1120,1094492369276207272),(1130,8265105217604838694970),(1148,133053793386560),(1162,133605831123122),(1193,138555109621880),(1203,15436562534),(1211,1121523865061171353),(1213,12322934001327489499206),(1216,126453501706287),(1217,3383655),(1218,3383583),(1221,139104395665589),(1222,3088695),(1224,10551947470165694996502),(1225,86447346525242053827764246),(1226,1950155949793017888),(1227,2941215),(1230,3449209),(1231,139104395862216),(1232,1139544310750339253),(1235,133606233923782),(1236,3383599),(1238,1040455771018903687),(1243,9187568552324171047088),(1244,1933507),(1246,9335151509363584729282),(1248,3481959),(1250,100617260703894),(1251,9150666051479267770566),(1253,954878033860771985),(1254,133606166577325),(1255,3547423),(1256,73450729886136926427553966),(1257,11142297321521979711530),(1259,828762948495417479),(1260,11806425149669892284448),(1261,98967590600794),(1262,124258706907275),(1264,113261778665640),(1266,8965991420966902775942),(1267,11437526296992653131814),(1269,1661885444017373222),(1270,1139544311555645621),(1271,36574175493949131160223792),(1274,16174669997),(1276,139104596893867),(1277,139104396050640),(1278,29319698144469983294652438),(1279,1044962122311065775),(1280,29319808829440772280672285),(1281,1139547611231568050),(1283,8117526775161846710412),(1284,139104395853993),(1285,3514721),(1286,9187564028380759531673),(1288,3514703),(1289,129754453082280),(1290,129757540393166),(1291,2064570),(1292,2064579),(1293,707150362641645626),(1297,1950088878576943126),(1301,2629943),(1302,19647073926779507122053142),(1303,1089973926376145066),(1304,16926990787607296603275286),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,9187573055923462873301),(1310,16926990841650492131721238),(1311,1292563332980850710),(1312,124258371461259),(1314,1040432131183337622),(1317,3514655),(1319,9187573042176412975271),(1320,98967590600871),(1323,1139547611231617208),(1327,102816149790886),(1328,1139543208419590174),(1331,133606502359210),(1332,127005875372207),(1335,1139547611231748312),(1336,1121530463943147702),(1337,132504104575136),(1339,16107651184),(1340,127005875364010),(1348,121509860958346),(1351,9150670557827942449320),(1354,9298122867041077305433),(1355,132505715417264),(1356,3481969),(1358,8855504605810728960144),(1359,1135039063399211180),(1360,1080987070167130256),(1362,9187577545776241746090),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,12550750259),(1369,102816753819802),(1370,102816149790893),(1371,1085474174905213096),(1372,1094477525533655194),(1373,1693488165703065656),(1374,96768768417927),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,16980476021),(1382,15167873163),(1384,139104396001450),(1386,12550799535),(1388,139104597450972),(1395,9298122867039265316953),(1397,11745444009),(1398,1135002771931127839),(1400,1040455771018879145),(1402,1089973926577488042),(1403,138554573168781),(1404,1121529912039489715),(1408,9150670557827942711496),(1409,1121520016837673154),(1410,1116998273120706712),(1411,11677589535),(1412,9298280542513307254996),(1413,13872496542762007986201),(1415,9187577558973267247304),(1416,1121515066820534441),(1417,1121529912375042229),(1420,8486326530506415587462),(1423,9150454355355659141272),(1424,1085491219483205826),(1427,1085494518957400233),(1428,11806353092076122865689),(1431,1116998272919207993),(1432,133603213631642),(1434,2398346975798534291481),(1437,136905573990569),(1440,3579078226246335963158),(1441,13208413754460270772294),(1444,130304208887976),(1445,26599578134303431016529942),(1448,10551929440923711389721),(1449,1094498968359362743),(1451,134156727935186),(1458,29319698144468883111936022),(1460,1040432681274515591),(1461,1013429226861772953),(1462,134702725243050),(1463,29319698112917294823981078),(1464,126450682683409),(1466,1099011914909311159),(1468,109413756493959),(1469,1121523865061089449),(1472,133603213631658),(1473,101167352135815),(1474,1585381974309797920),(1475,26599578080272879938953242),(1482,623996742240588306150480822446),(1483,1445722007819452472),(1486,10551929453568162258970),(1487,100617059377302),(1488,2515308503280075497729613917339700),(1490,83572548124705),(1492,116010826260627),(1494,1121523315976634537),(1497,188030850195478),(1498,1121530463808970968),(1499,139104933011692),(1500,5132006769240145683364095380480048),(1502,36574286084320138514137113),(1503,9187577558973266985127),(1504,1121529911972389045),(1506,299615645461891771489036132384),(1507,1121523315305160857),(1511,12618090910408166268950),(1512,596758433233301074223644999712),(1515,1017924578943811722),(1517,8597223194669492920498),(1518,623997044361407791259610415304),(1519,26599578134303431016529945),(1520,139104530170037),(1524,299610809352780439751368302624),(1526,9298253519815964197066),(1531,132503701938321),(1532,34155991687204313848217632),(1535,66498742309027761852973196),(1540,139104530301109),(1541,132505111208081),(1542,9150593984536695742522),(1543,1139532215182966941),(1548,869290946692645017),(1555,9298276039463368556754),(1557,133606502359242),(1560,1139544311555612853),(1562,106114617417873),(1564,127008761258150),(1566,299615645461891771488432029721),(1570,134702725243034),(1574,1121529911972421813),(1575,139104933011682),(1576,569517707961641409315949715604),(1580,123160135016604),(1587,1121529913046376658),(1592,9150679567226287751366),(1593,1008923974476701785),(1595,129755929501835),(1597,1116992773347090489),(1598,102816284008602),(1600,133606166577322),(1602,4464548965583463874585),(1603,1013431425616593053),(1606,133605831155925),(1608,7158178974345475604614),(1609,12550791322),(1610,133606166700245),(1611,119311374639250),(1612,8486344547104015343750),(1614,869296444452053046),(1615,133603213615274),(1616,124258639757450),(1617,106115020095641),(1618,106114483224721),(1619,12483739702),(1620,9298276039463032750258),(1622,128106460790951),(1626,12550750355),(1627,123158188392481),(1630,571996609764109550677930729494),(1632,1117025214175502509),(1633,873796744135131270),(1634,8966135548799832473746),(1635,1661894790738673720),(1638,113262180294687),(1640,105565599309857),(1644,1139544861177446556),(1645,279794095952418218034696757270),(1646,132504104665261),(1648,8486511180284925698087),(1649,1121528813870399654),(1653,13825851536),(1656,16913121358),(1657,16913399920),(1659,12617969311018801094687),(1660,106115020071065),(1662,138552290271310),(1664,16912924726),(1665,16913317990),(1667,12987070831177165439005),(1668,132506319167658),(1669,16913006656),(1670,842272097640358027),(1674,106114953126063),(1678,810744701695393960),(1681,864790096045736000),(1682,7084207325725359611937),(1683,36574286124867380446691360),(1686,8966158068998334627974),(1687,133606166544550),(1689,133606233923750),(1692,121510397894802),(1694,65289410570967669760229511),(1696,9335169526511208620205),(1697,139103389049005),(1698,139103388950701),(1703,8892375602350840627376),(1704,36574175471427282584936465),(1707,139102986346675),(1708,284755528881373903497283764246),(1709,869297544567840928),(1710,96768768680071),(1713,124258371461295),(1714,102816082485383),(1715,102816753770665),(1716,1121502421832769696),(1717,123709286932626),(1719,127005405601927),(1720,8486466157489234174016),(1721,1013426478418247825),(1723,96768768532615),(1730,12550815919),(1731,2064414),(1732,123709890822174),(1733,13577348635934797389872),(1736,134705611301043),(1737,58035080944080237218766879),(1742,1523742),(1746,136902151110825),(1752,133606166700233),(1753,1117015867252736089),(1754,1121529913381609641),(1759,127008761045161),(1760,7896161342680993431751),(1762,1080981022584717456),(1763,106115221545133),(1770,132506252353583),(1771,1121502422503882782),(1772,15503081502),(1773,15637799081),(1774,136904298733721),(1775,102816485163155),(1778,134702725243055),(1781,7121262966551994310710),(1782,900812294585450633),(1783,65288783476248604570755208),(1786,133603750527158),(1787,1008925627905581208),(1794,114912791191690),(1795,9298194954321929101383),(1798,9150666051479267508390),(1800,9298276032309361516649),(1802,79170877644831),(1804,8966180596340978229422),(1807,1135039062660710570),(1810,1116991675178483832),(1811,6899906536868456636566),(1812,132503701938349),(1813,85772310077578),(1816,105559626563617),(1822,124806650757288),(1823,842273747646120104),(1829,123615100178952994481725446),(1830,11677196305),(1834,1094477526137757831),(1835,6899911046515666509959),(1837,100617126535303),(1841,936862535504175239),(1843,15100674095),(1846,1135039062660751530),(1848,100617126535337),(1850,1040432681274720431),(1852,571996609764109550677863374870),(1853,878307482668359705),(1855,1013416031379914905),(1856,1013416030842986649),(1861,102816082665619),(1862,98967590625448),(1866,8486430115490425069607),(1867,139104932995265),(1872,1139547611231748280),(1876,1008905284121591904),(1877,66498447125093785481150608),(1882,9187573055923462799541),(1886,9664413743),(1892,11437373169657520111647),(1894,12550791337),(1895,102816619552903),(1896,1121515067424448672),(1897,133603213631661),(1902,1135039062660735146),(1903,927847086018904097),(1914,106114617442449),(1916,138555110088899),(1920,14362820694),(1932,9150666051479267565734),(1937,4706091024657320857554778139656337),(1940,127006143865007),(1944,1121530462734844057),(1945,72846377854967832542462128),(1948,132505044361386),(1950,1094498968627724434),(1959,4381530368342877992108297727049862),(1965,139104933011676),(1967,139102986379445),(1969,139104933011629),(1973,1085495067438227601),(1975,10201571352),(1976,136902151151776),(1981,9187442420744721891414),(1982,13557440685),(1984,139104060121269),(1986,1139544311891157173),(1993,8117346603139205333137),(1995,16913465464),(1998,8597191663976556691608),(1999,75264635291046463315312792),(2002,1135043453593067613),(2004,8357145076113027251948350610014240),(2006,16912613392),(2007,1085497266461565104),(2009,83568185696280),(2012,16912678936),(2013,132506319282349),(2017,138552290541615),(2023,9335174031210079502548),(2034,139100771688604),(2036,16913186902),(2069,15033909344),(2070,12886425664),(2074,123314123386407213708361757),(2084,1022419931696873606),(2087,963870381855465495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088304 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc096857119d5 0x1b0433780770afa 0x1de0208043007a 0xcdc268806b1661) (w 0x36c42b88550f46 0x5bc5dc406b90b6 0x1ac42a829d033a 0x1c3c42d80db10ae)) (q (w 0x99413080350af6 0x19b403b81150c26 0xf436186090d82 0x1ae020804301ee) (w 0x1de1c386510419 0x1b04021857d00d6 0x1060df803d0082 0x1802021c33b11d5))) (q (q (w 0x1ae3208643051a 0x369206dc02b0079 0x104c64f87910376 0x2c0c7cf40f78cce) (w 0x456333878314ae 0x4b664a8db107bd 0x1a2099c07301f5 0x40b20b1c0730afa)) (q (w 0x58c01a416d80e6 0x1cc0b6886d1d9e 0x5b60398cb682c7 0x1f9202fc05f109d) (w 0x1f8c3e687c9026e 0x34bc01e416f8fc2 0x6ce11183f70347 0x240ddced30079)))) (q (q (q (w 0x6fe23b842f06aa 0x39541aa8ed314a1 0x6fe0df803d08ee 0x26040b780830311) (w 0x36cc01a85f90c82 0x1c1778f3d1702 0x640df8b051556 0x3b3c0d98e5500e6)) (q (w 0x1c0b1857d02da 0x17dc7314189800a 0x17cc2f78a8f090e 0x2c141258aab1e7a) (w 0xf472a82ef0312 0x3b3c00c81b3037e 0x62600380730afa 0x9a423185fd1701))) (q (q (w 0x256c5e28956839b 0x24f409b894a839f 0x1d044ec815910ae 0x2dc0e785910efa) (w 0x36cc0e68465091e 0x6419b8f3d0266 0x1cc72a82ef0afa 0x624002800702c6)) (q (w 0x6a442d4159806a 0x56401e4189902a 0x6fc0accecf0366 0x6fe5ba803c8367) (w 0xf7a0e6c1b301fd 0x73e20c869909c2 0x17620e6c57f0399 0x135c18141f786a6))))) (q (q (q (q (w 0x2a44e580e5028a 0x14e2054c74500ea 0x57401980e507de 0x2a40048217030a) (w 0xe42bf87f103ee 0x1cc005819d02da 0x6201cc10b039a 0xcdc1a681e113ae)) (q (w 0x121c4cf40a9840e 0x42e5bc846301cb 0x51613380cb1425 0x3e040a282751175) (w 0x184c3018c2b0216 0x1401581b3142e 0x2f42085c03d039a 0x302c00c816d1b66))) (q (q (w 0x58c2be81cd1982 0x2e0a0a2c005000e 0x5120aecf8105ca 0x57443b8ab71c32) (w 0x42c22e8a09112a 0x285c10380a90c26 0x15f401581b302c6 0x2c0038005007a)) (q (w 0x173c3fc89668217 0x81c0858a770b9a 0xe601c8132828b 0xd342888b9713b1) (w 0x58e4ca829082bb 0xec401a82951cb5 0x1a2c3de874113b2 0xe48158f010a16)))) (q (q (q (w 0x5142be802b0152 0xf453b8207205a 0x56201cc10b00e6 0xe60e680390afe) (w 0x2d4c79e80d71661 0x361428c40a985de 0x2a42d282ef019e 0x4dc42d40cf8056)) (q (w 0x256c40a810b929e 0x31cc5de41459282 0x41240678b3082b3 0xe4177802b0152) (w 0x19bc2a540cf807a 0xcd410880131862 0x33c50b82f104ae 0x2c642be849e82db))) (q (q (w 0x7fc06780ff0072 0xbc40b6826703f6 0xe430e803d019e 0x2714009416d819e) (w 0x285c30d866f030b 0x4a0fbc2f1019e 0xcd4198823d1ebe 0xbc450b86030c36)) (q (w 0xe4067816d0c3a 0x1e34505840e841b 0x80c81585b719a2 0x81c03983350afa) (w 0x8342a680cf12ce 0x7dc32d84bf1e02 0x180c3098a770b9e 0x259c2d08a17040e)))))) (q (q (q (q (q (w 0x5b430e82f10b4a 0x16b20fbc0cf0072 0xac6688f011596 0xcc42be83372056) (w 0x285c10380730a9a 0x83617885f7019e 0x17dc10680cf00f9 0x33c01c861d03ee)) (q (w 0x30c430d818480fb 0xbc450b807d0c02 0xe4067816d0c3a 0x864699407d807a) (w 0x30f40ae89670b9a 0x3c0407d81e11b66 0x3fc2be802b0032 0x33c8168207007a))) (q (q (w 0x29dc0aec03500e6 0x27742ff810f0c26 0xf40678a171862 0x2f420b6c07d0862) (w 0x29dc75e848f0c26 0x7841a68c3d026e 0x367450b80350032 0x3c042be902b0a16)) (q (w 0x616103803d0056 0x173c198833713dd 0x184c0078a7705ca 0x180c14a827d0c12) (w 0x6145cf8263051e 0x40ac7808cd10a16 0x16944b3857d0056 0x40b450b843102da)))) (q (q (q (w 0x1cc03e803d040e 0x27ac6c5407d819e 0xa4c2d082950406 0x173c13189dd051e) (w 0x235c1c08b5082db 0x4dc0ac881903ef 0x196c0f0865f0d76 0x187406880d3020e)) (q (w 0x1f401c860902da 0x3c046ce8a17040e 0x33440c2803d0056 0x33c816857d2056) (w 0x1a140fb40d180e6 0x197c1a6813702b2 0x34c083865b03c2 0x1cc816861d1986))) (q (q (w 0x3c04815850b007a 0x10c463b416d840e 0x3444dc816d03ef 0xf4015807d0072) (w 0x40ac66881851b3a 0x1cc067902d0afa 0x32c337801281a3 0x187466180d30cb6)) (q (w 0x350430989b903ee 0x259c0c280d114ee 0x40b403e80ff0072 0x40ac668803d142e) (w 0x32e03980cf0afa 0x2c9c61583911f5d 0x3e142d2861315a2 0x30ac218816c81a3))))) (q (q (q (q (w 0xac03e80391372 0x15f48158cd11b3a 0x32c0688a7700e6 0xe6067803d142e) (w 0x186c4608af102b9 0x3e140688a770072 0x285c01580cb0b4a 0x326201cc03d019e)) (q (w 0x88478c407d800a 0x171c1258e0c8197 0x108c12685f4819f 0x28e43a08fa881a3) (w 0x114470f415d8ed2 0x294471e8ce282db 0x7de1728f3c830b 0x345476e8c9f0b4d))) (q (q (w 0x8361308ad50572 0x22fc40586c712b5 0x85e51583248423 0x341a0b6c26102d9) (w 0xc746ad42378a16 0x1cc1308d63145e 0x9661a083228493 0x58212fc51105d9)) (q (w 0x185c035416180ae 0xc4c5ab88f880d7 0x34c14882431d1a 0x29e412b826310da) (w 0x29140398f29043e 0x34bc47c42659cea 0x1cc5228265005e 0x23e2132cf29043e)))) (q (q (q (w 0x1cc44b80731e52 0xe442358d2284d3 0x34cc1728a69048e 0x9a4132821f00e6) (w 0x66a132c073112e 0x49c53742698b16 0x8cc40541279eb6 0x157c7b887f68467)) (q (w 0x1d4c2c242818ac2 0xa2e56a82b10556 0x118c2be8c590951 0x169c13082930b86) (w 0xa660208580851b 0x60c12485f7051a 0x1afc36086191926 0x16146ad82b70516))) (q (q (w 0x16146f282b90562 0x98457a42498562 0xa2c12483b500e6 0x92412a83568493) (w 0xd5a124c0730516 0x1b82145c07304b6 0x1cc4fc82750cce 0xee43bf8b1e84eb)) (q (w 0xa360ff8073076e 0x1b0c7ad8a9d0dc1 0x62151c1fb00e6 0x1812153c0410492) (w 0x19b432885750886 0x9f415186bf0306 0x9241da8cdd057a 0xe1c1c5828d0082))))))) (q (q (q (q (q (q (w 0x60e14582a704ea 0xa9c0c18f6306ed 0x1cc0ff81fb0516 0x313c2fc80f68307) (w 0x3a5c0c18bb7082e 0x1fa213ac03d01ef 0x1f243f787b70b46 0x2152145c4790106)) (q (w 0x210442b885b0b56 0x1cc145828d8fea 0xc2c209803c8517 0x1cc1db8b1f0626) (w 0x173c10842a384ea 0x256c670895512ae 0x2ab419288bc8423 0x28e40cd84e90a92))) (q (q (w 0x1df43b989cf0e5e 0xaa614682110b1a 0x15143d98689129d 0xcdc3e3847508fe) (w 0xa3414582c3076a 0x4dc45e428b80e6 0x197c14587fb057b 0xb5c154854d0d82)) (q (w 0x1614151819d1b66 0x10410881830142 0x92401a828d0226 0xa2e03980a304ea) (w 0x2dc0a283931295 0x153429f86c10cbe 0x26144ce87730b1a 0x53c0cd8b4b0dee)))) (q (q (q (w 0x44c146828b0712 0x844151819d1b66 0x9d40208249006a 0x44a0a2c0730146) (w 0xdc4e9421180e6 0xe2c36482510dbe 0x28c40a780570106 0x2ec204801d10a2)) (q (w 0x48c09284eb09d2 0x1cb438d86e70ece 0x202c1a083230e56 0x255443f890b117e) (w 0xd40ce895b19c2 0x10413a8db30546 0x84412480730146 0x17347b5816e806f))) (q (q (w 0x51401a82090d8e 0x92403980a30082 0x92c4c585848177 0x5be1648f6b076a) (w 0x5bc3f780bb0fd1 0x2ee0a282750306 0x392c50590350b19 0x17441918a310e5a)) (q (w 0x1b1c1a0808d1056 0x23fc43989290396 0x3a543ef892b1262 0xd40ce80bb1096) (w 0x10413a8db30546 0x84412480730146 0x25c2c840bb806e 0x1cb43738a0b024a))))) (q (q (q (q (w 0x20c53083410646 0x60c05d8b710412 0xa8c0a28035033a 0x92402082751b66) (w 0x298204bc0370422 0x1cbc04883230682 0x8241f384eb0ed2 0xd40c180970222)) (q (w 0x10413a8db3028a 0x84412480730146 0x20140b787c8812f 0x25c3fa80910106) (w 0x9240a280350306 0x25e15e88408107 0x1cc01b80a30ff6 0x34cc01e40378106))) (q (q (w 0x8ec1238d328107 0x16142d28489076a 0xdc0c1803d1342 0x197401e4037854e) (w 0x4462d28e6c8177 0x3a020a2c5a50be1 0x280c01e416f858a 0x1e3c16b8a228307)) (q (w 0x1be20b806e8397 0x20e40d2857d12b5 0x1bdc36b87928423 0xe446482030316) (w 0x62e149838b029e 0x62c081857f1281 0x23ec15b87ee8317 0x50c40a8189034e)))) (q (q (q (w 0x1e543bd802d0052 0x23240c5819d0422 0x389471f830b061a 0xe1c149828f15d6) (w 0x9cc4644029996a 0x23ec3f781ad0316 0xa3c01486ef055a 0x3ad40c2402990b6)) (q (w 0x1a843ad41438da2 0x6163f880410c5e 0x1fc40c4c0411b0d 0x1046854185830a) (w 0x6dc00f88cc8317 0x76455b8d231da6 0x3b407a8b9f0ffe 0x23a4473886b0c8e))) (q (q (w 0x7e475802b11da 0x1f640db8bf71199 0x28dc0428b6502aa 0xe44758d71003e) (w 0xac47888ed104a 0x23d401a8185108a 0x23ba00fc06904ca 0x209400f88b31402)) (q (w 0x211401588f111da 0x23f47b1804a803f 0x1ffc0bd88ef0d42 0x140c285850d11f6) (w 0xac47688f1003e 0x265c2dd401f8316 0x1d6407682030336 0x2022025c2ef0662)))))) (q (q (q (q (q (w 0x12bc05580f50472 0x2a42d0804b066e 0x24d41f38189030a 0x12e2be89250056) (w 0x22f4827833f095d 0x12e0258a1680d3 0x10400f802b00d2 0x149426340698312)) (q (w 0x413c19f80210ed2 0x54c0a88b31117a 0x1a40a781550bca 0x24944a4894f07ce) (w 0x1a84483887b126a 0xac0c286470746 0xa5c0c4857d003e 0x1a8402589488043))) (q (q (w 0x10400f82970746 0xd476681088097 0xebc2e6829501fa 0x1e2439b869b02f6) (w 0x26142818a17066e 0x2e1c25788090dee 0x7c0c28b35173a 0x413c45e80410afa)) (q (w 0x28c4a483e70312 0x324c58340698056 0x1a84034814f0bca 0x840c4801f0746) (w 0xcf428e4021852e 0x102c3c3876b067e 0x23c22d80350006 0x12d425680910116)))) (q (q (q (w 0x1d5c39b84ed0a8e 0x1be44c28a171466 0x40c4448b870dee 0x25444658e0702ae) (w 0x84447891f1076 0x15f42c1801f030a 0xac05181890082 0xe2be804119e2)) (q (w 0x249441581570095 0x624020857d1266 0x9845c040218006 0x840c48b070006) (w 0x26b2001c041142e 0x34b46ed88c105ca 0xd410f89ff05c6 0x15f401580a9199a))) (q (q (w 0x8600185a50312 0x32c1ee86390235 0x33146998af90982 0x1c6b782211e7a) (w 0x46a025c5a50056 0xf7413189c70baa 0xbac45481f907b6 0x8542d2813d061e)) (q (w 0x1a60158d2d195a 0x136c045c2571db9 0x16940348a710bb6 0x23e0158d2d042a) (w 0xc3c0978b491db9 0xf641ed811b1152 0x8542d2808f0852 0x7b2047c02b1a5a))))) (q (q (q (q (w 0xac2148d4f07b2 0x2ae2d2857d0082 0x32e2d287c303d9 0x32b406584491e65) (w 0x5f414482710156 0x245479e800d0692 0x12c6968215011e 0xac6fa8ccd006a)) (q (w 0x12e2d2857d0082 0x1dc47dd85df1181 0x94a047c5a50056 0x8ec2a940ab8202) (w 0x23c4608d330ade 0x12c3b880ab1f76 0x842d2857d0056 0xdc2001c1890006))) (q (q (w 0x189455a81150032 0x38f436086bf04fa 0x10401580f7079a 0x6ac6eb83b68043) (w 0x6d43e780510502 0x84a015c583033a 0x12e15682b31b26 0xf340ef81fb0165)) (q (w 0x50458786691ae6 0x126424e80410afa 0x35cc03284828157 0x124c1e4843300c2) (w 0xd9c33b8f3081eb 0xacc156820081ef 0xa3c13b819881fb 0x27d467541159a3a)))) (q (q (q (w 0x2f407b89e1025f 0x2f62cc857d1b8a 0x15f4137863b1429 0x3df40328e0481ef) (w 0xdbc460827b032a 0x25dc34d817b0006 0x15ec020857d1612 0x2f42cc859d0b2a)) (q (w 0x91c7be82d4827b 0x15f420d84a30882 0x4f405e80f71bba 0x4f63288bda81ef) (w 0x4f432e832d0b95 0xfec09d81071ad6 0x16642bd857d16d2 0x33aa083c41b0b3a))) (q (q (w 0x19fc08385f11ce2 0x8bc07b80bd0082 0x15f4170841b06c2 0xc545c186d4820f) (w 0x26e209dc1fd061e 0x41c09ecb210c6e 0x8bc1b0841b0276 0x2f42cc859d05c2)) (q (w 0x4ee6bb8cea820f 0x5340a580dd023a 0x2f742f88003049a 0x3dc40f80410afa) (w 0x1a6c09e84190b3a 0x2f42bd81070b32 0x4ee2be813a81bb 0x4ec0a58abd19d5)))))))) (q (q (q (q (q (q (q (w 0x15f42cc859d01ee 0x4ec0268f4e8277 0x167407b881f0006 0x2f1c20c857b020e) (w 0x532026c59901ba 0x19fc18a81471bda 0x106406e8bc7009a 0x16742cc80411e62)) (q (w 0x424675404d817a 0x1341b3836f0afa 0x1a84490404d81ee 0x19a450c8d72817b) (w 0xf402680411e62 0xc07a80aa81bb 0xf40bd80dd06da 0x16742ca857d009a))) (q (q (w 0x444053404d8b32 0x19c3348b3b161e 0x381403083df000a 0x126424980ab0792) (w 0x1674020857d093a 0x3712053c04d0b32 0x2304053857d025e 0x2ae2cc857b1676)) (q (w 0x2ac4548b210289 0x41434a8b3b0836 0xa055c5990af6 0x3762ce857d083a) (w 0x381403280710329 0x9dc13f860280cb 0x15f406e806517fe 0x1da032c59d0b2a)))) (q (q (q (w 0x192038c57d04b6 0x3a2032c669009a 0x1134755807b001a 0xc2ca804d17fe) (w 0x15ec460859d1da2 0x2ac33480a700ca 0x10441e40658b32 0x196032803c80ef)) (q (w 0x27406b803303dd 0x64c2df85bd00da 0xc32c865b0332 0x2c3c01e859d0b2a) (w 0xc441858365093a 0x1342bd83550232 0x19418986950836 0xc01e40338b32))) (q (q (w 0x128c226819900db 0xd942ce85950afa 0xc4c34a841b0622 0x1ee019859900ca) (w 0x399c003822b0069 0x3aac27180030986 0x12445da813d0c7a 0xd5434a803300f6)) (q (w 0x7fc1b283130622 0x16542bd806503fa 0xd2019c59d0b32 0x16742ca8dd5022a) (w 0x73c00a80e880cb 0x1a64026806509c2 0x1a6c2f4863d0922 0x3aaa032c5990066))))) (q (q (q (q (w 0x165403281ff062a 0x166401986990b3a 0x26da032c491093a 0xeec31b80650006) (w 0xcc2ce869b0c7a 0x16741db40658b32 0x1d4251407b8066 0x15f44608bff00f2)) (q (w 0x1342ce85950af6 0x19a433580650832 0xc2cc80330d32 0x361a026c03d00f6) (w 0x104032843505fe 0x19a44dc8d7280eb 0x16640198699007a 0x19402681fb153e))) (q (q (w 0x1f22019c0750082 0x1fd2026c7cd0352 0x13602681bd035a 0x3eb2032c041142d) (w 0x1046c380850082 0x24940208cfc80eb 0x2c2a03ac0750afa 0x1da43de81350f5e)) (q (w 0x1ee01e82ef08fa 0xc650864f142d 0x2854059848504f2 0x12742ce80410afa) (w 0x3fa2001c03d00ea 0x24d204ec0410af6 0x381c5a140a781be 0x29c350894312ea)))) (q (q (q (w 0x2b5401a40a79a06 0x384431a8091052a 0x10dc287805a8157 0x21ec1f380bf0b9e) (w 0x24d44a78947120e 0x1d9c3cf80ab0d42 0x29c3c689831422 0x33cc32385a51a06)) (q (w 0x13142d0803d142e 0x62400183cd1ae6 0xcc03a849d086a 0x1042bd857d08ca) (w 0x309c3388b568007 0x16e533803c8067 0xf2055c5a503b9 0x19ac01e40b385d6))) (q (q (w 0x376337803c817f 0xf206fc6590079 0x169401e40e98cae 0x3de4f2803c81eb) (w 0xf2083c6510079 0x12ec01e41118cce 0x4be25e803c822b 0xf209ac4bf0079)) (q (w 0xbc401e413b8cd2 0x506527803c827b 0xf20a2cbc10079 0x28ec01e4147984e) (w 0x54e4d3803c82a3 0xf20aac88d0079 0x30ac01e4157922a 0x62e454803c8313)))))) (q (q (q (q (q (w 0xf20c9cb130079 0x323401e419998e2 0x6f6538803c836f 0xf20e7cbed0079) (w 0x32a401e41d99b62 0x7b6214803c83bf 0xf20f7c9d10079 0x3a8401e42019df2)) (q (w 0x84e626803c8423 0xf210accc50079 0x3d6c01e422b93da 0x8e652b803c845f) (w 0xf2124cf3d0079 0x320401e424b882e 0x98e6da803c84a7 0xf2132c7430079))) (q (q (w 0x273401e426f8dfa 0x9d65ab803c84e3 0xf206ac0d50079 0x2ae401e406380c6) (w 0x9ee6fa803c84ef 0xf213fcaf90079 0x3f3c01e42819182 0x416082803c8517)) (q (w 0xf214bca6f0079 0x40401e42a38ee2 0xa9e598803c8203 0xf2154c4dd0079) (w 0x319c01e42bd86a2 0x5f60be803c857f 0xf2166cbe10079 0x45c01e41dd83ba)))) (q (q (q (w 0x6060c0803c822f 0xf20fbc1f70079 0x2a401e412d825a 0x49e093803c8153) (w 0xf2167cc090079 0x50c01e406f80de 0x5ee0bd803c8287 0xf200fc01f0079)) (q (w 0x32c01e406980d2 0x23e047803c8197 0xf2010c0210079 0xcc01e407180e2) (w 0xf6055803c8067 0x2ae653833f040d 0xb464a2850b129d 0x2102169cf931939))) (q (q (w 0x67c42042d58356 0xb5445f856d1042 0x10445f42d58ff6 0xb6e42081a505b3) (w 0x15b445f81af1081 0x1d1216ec2db1042 0xedc1b18c9d1bd6 0x1f5402383471166)) (q (w 0x2084607856d05ba 0x67445b82d505b6 0x37ac09c874485ab 0xedc1b182d3193a) (w 0xb540ce83471166 0xb6c41041398082 0x6ac16c41398272 0x4e609c87fb1082))))) (q (q (q (q (w 0x21040d78075117d 0x2c4203ac1390faa 0x3d415441398486 0x1d603a8d008487) (w 0x1162169c0411a01 0x3d40b642d582da 0x2354500884285b3 0x28c41188d711b2)) (q (w 0x43465b42db8632 0x44692890c821b 0x6bc00b42dd8016 0xdc6ce42e19102) (w 0x6d60da885085c7 0x23f2066c0cd0175 0x167a172c0810732 0x23320e9c48d03a6))) (q (q (w 0x27f2040c2e50102 0x15f455042e58a16 0x359472642e788c6 0x285a174ca171f5a) (w 0xa4c6b285fb0d7a 0x464173857d0032 0xe408e802f005a 0x34c26084d31a72)) (q (w 0x163c2858fa485d7 0x2614519877309d2 0x264c47d42ed8dee 0xba2172c2ed05ca) (w 0x134c01c811d15b2 0x34c69c82eb0982 0x34e41758ad91b0e 0xba606984c109a6)))) (q (q (q (w 0x7c040872312a5 0x5340ce81c50aae 0x5ec0ab82651aae 0xb940c881848103) (w 0x1af4232809f014a 0x2042fe85f908c6 0x3f40bd82b7052a 0x5c481581d30032)) (q (w 0x646bb82931aca 0x135426982e903a6 0x9c64b8d390982 0x464002802d005e) (w 0x12ac076811d0146 0x9e2bf803901a6 0x28a016c2e10b51 0x3b41f084fd09da))) (q (q (w 0x9b468e40818956 0x29607c8258813f 0x10ba069c2e31b0d 0x3f60ff83551cae) (w 0x46648181031765 0x324c0f981371001 0x1e6c5ce88cf029e 0x5943b489cf120e)) (q (w 0x4762bf89030206 0xb24029809f03e5 0x1f6c413880119f2 0x6bc0d281ab11ce) (w 0x241a029c11d0362 0x36c2c0409f8d52 0x14e4858053023b 0x247c0b2c6a1120d))))))) (q (q (q (q (q (q (w 0x14e029804102e3 0x1e9a0c2c89502e1 0xcfc1d88191852a 0x14e0298846834b) (w 0x1e5c04fc09f119d 0x1da43978ec90406 0x240c42381031766 0x233c351891e835f)) (q (w 0x11942e6879713f6 0x116c2dd85b50406 0xefc3b287571382 0x6ba0d8c3c50782) (w 0xe1c04f41af81b6 0x1e3c397831f05ae 0x8241df83c50b76 0x14c48881af1132))) (q (q (w 0x9440c88286838b 0x241c350891f038a 0x8242dd878f0dba 0xf141df81af1132) (w 0x1f6a0c8c0531222 0xed42ee88e70536 0x274c0b882950c26 0x8242dd878f0dba)) (q (w 0x14c48883c5077e 0x1a6a0d7c191066e 0x3ce41de81c58fa2 0x4ec34c41d384c2) (w 0x1f440e985e707be 0xcfc19e891b1002 0x3ce456a82b911ce 0x6bc44c826103a7)))) (q (q (q (w 0x6be0c88337077a 0xcf448d81c51001 0xae430a88e7067e 0xcdc1de86450c7e) (w 0x11bc48541c58322 0x116c48d88011e62 0x284419f833d16da 0x1e3447387db1c7a)) (q (w 0xae415a82bb050a 0xa3c2ea85b5055e 0xf141e083bf0b9a 0x9840298911066e) (w 0xc6c06d8bb284b3 0x116c3aa87890b76 0x6c412c81c508ca 0x6441e283c1077e))) (q (q (w 0x6120d8c0531222 0x274c22d829508ca 0x1e3c3c686dd1422 0x6c444c82090b76) (w 0xf041df81af11fe 0x6160298911078a 0x6be44c8091108d 0x36c0f981131765)) (q (w 0x7ce09d83de838b 0x1d9c0d781c511fd 0x226410485bb0f1a 0x244418c83c5077e) (w 0x74c47f405380a6 0x61412880530362 0x27c0c88337077a 0xf141df8ac880a7))))) (q (q (q (q (w 0x64655789e6830b 0x24408c857f11fd 0x92c0b841af9472 0x1d9c06d81188363) (w 0x6c448881850f1a 0x274a0c2c899108e 0x1e3c36e872f0e26 0xf141df82091686)) (q (w 0x6c60298913053a 0x17341838cc70c61 0x80c10280830d9a 0x14c489886f121e) (w 0x1f6c7918082838b 0x18c423280990b9a 0x6443958a990c66 0x14c489829d0632))) (q (q (w 0x16c304819d01ea 0x71444c81b11222 0x16c0f186090e0a 0xdf4000825104d6) (w 0xcfc0298913053a 0x644c81b11222 0x1164400823d0045 0x173428181210106)) (q (w 0x37c32f86870d12 0xc8c18f80ed05ae 0x26740ce80f50632 0x26f448540238dae) (w 0x182448f85890cbe 0x1ad431a86870d16 0x20c61c85cd0c62 0x26743cf80230406)))) (q (q (q (w 0x244c1de87191352 0x20020c8c0f500a6 0xb5c0a583210242 0x140c13a80df0102) (w 0x28cc343868b0cbe 0x3d418c899d0dae 0x2bc3ed4081833a 0x1e8431a84650132)) (q (w 0x173406882470102 0x68c0418e0d019e 0x40c882870406 0xcfc0298913053a) (w 0x246c0d8891101ea 0x202000c19d1132 0x20c06785cd01a2 0x1cec01182030346))) (q (q (w 0x244c14e80010756 0x244407a833f00a6 0x644c891b0362 0xec439b81af108d) (w 0x61448d833f0002 0x14c48988e7053a 0x36c01b40019132 0x604f800102e2)) (q (w 0x246c101879701fd 0x1d944e08b430b76 0xefc2bf88470232 0x244c4888001078a) (w 0x464423402380a6 0x2663cb80008103 0x1d543c485bb0406 0xefc2bd890b12f6)))))) (q (q (q (q (q (w 0x244c48883c50782 0x27c01188ff00a6 0x8c3b380808047 0x80c04c809e8047) (w 0xf14011878d0b76 0x3832011c911077e 0x8ac6a1830914a2 0x3d416c82610496)) (q (w 0x4029809f0103 0x1db414b40018046 0x59414c891e8047 0x23fa029c0db08ae) (w 0x445a80530072 0x14e07e82348003 0xc3c26d807105e9 0x10cc0478bd68133))) (q (q (w 0x62c1ed83dd0332 0x15f406d82490132 0x88c0a9824101ea 0x1400381a30442) (w 0x15ec04c8248813f 0x90407a809f037a 0x68c111800702a6 0x92413f80688133)) (q (w 0x1a613d80f5042a 0xf40ab8f330195 0x32844f082890166 0x9ec034800d02fa) (w 0xc2be80410202 0x90407a822501b6 0x1a604c81a302a6 0x4f406a80cd032d)))) (q (q (q (w 0x10cc54481eb0252 0x2a45eb8ca10792 0x34e4503409f81b6 0x72430840b39ad6) (w 0x1a02065c195032e 0x32c0aa8c870bc2 0x43c03080b301d2 0x440068acd03ee)) (q (w 0x15f4020806d013e 0x54c12080f501b6 0x1a410f80730132 0x186c0a340618346) (w 0x86419384db062e 0x11141ef8c3900b6 0x50c16a406981ea 0x8540208147175a))) (q (q (w 0x3412484c100d2 0x10541f884330316 0x94c1ef83ed0822 0xf1c07a8445025a) (w 0x65c036406980c2 0x6fc57b807303b6 0x49c097827f09aa 0x16c0a882bf0276)) (q (w 0x1841e38445025a 0x3d4034815502ae 0x7a421881ec8133 0x7ec70685f50062) (w 0x27e1e380f50c4e 0x15f4219800507f5 0x1842228253022a 0x2ce07a806907b6))))) (q (q (q (q (w 0x15f409880db07f5 0x184222805b1a12 0xcc07a806907b6 0x27a019c0990166) (w 0x94c02d803301b6 0x1a41ed8061088a 0x10ca019c09901ea 0x94c019800d0afa)) (q (w 0xce02080f5088a 0x1ed202dc4f11b81 0x7b2034c3c707da 0x3a40a3857b0d1a) (w 0x10403080f500b6 0xbc34783f480b7 0x1c405d80070062 0x62c6e083fb03da))) (q (q (w 0x7745d6857b0502 0x1e02d806101ea 0x77c1fc813503f1 0x1c0a387b11b82) (w 0x3d4034811b07b2 0x19c0208061078e 0x46a017c0330312 0x3d401783dd0afa)) (q (w 0x23c1488bd6805f 0x7b400280310c72 0xf6c03080db07f6 0x1041ee81cf0afa) (w 0x3d4019802f0bf6 0x51c06d8dc0800b 0x140208061000e 0x2a40068266800f)))) (q (q (q (w 0xa2426d84590492 0x73c6a7818b0476 0xf6461c841507e2 0x10403083c701ea) (w 0xcc01782790bf6 0x15f40034005800a 0x1ac450d4005800a 0x1e0b4816706fa)) (q (w 0xcca006c0390239 0x2c041ed84c1172a 0x1040018d870e1e 0x1406d80a90bf2) (w 0xaf4029807f001a 0x9cc130803504b6 0x2492017c16902ce 0x3fc01c81810596))) (q (q (w 0x22404681e48063 0x1cbc01a83251d92 0x13ac0a7876918fa 0xce000837d170e) (w 0xc94764805703c9 0x44e7872f173a 0x31410b83ae80a7 0x1d742db84b90c5a)) (q (w 0x1ce443c85a111de 0x3eb42ac86b30176 0x1634255882f08e6 0x13a468385910af2) (w 0x14c3b4877d0f1e 0x251401983e507d2 0x213c82780ad086a 0x18a406d8935128e))))))))) (q (q (q (q (q (q (q (q (w 0x254410180ff06fa 0x90434d85030422 0x411e8031117a 0x68429a80188067) (w 0xd41da88ef080e 0xcc16b8d9102da 0x80c07f86291292 0x1a5c34d82110476)) (q (w 0x8f401888bd0482 0x140ec874c8067 0x1a5c09d803305b2 0x90411e82110d36) (w 0xce07f862901b6 0x342a02dc5e30105 0x93c14a8a2d087a 0x2ab4404842101f2))) (q (q (w 0x24d401a80190e9a 0x41c1c34061917a 0x36c030826102da 0x2b442740618c52) (w 0x4ec0304067886a 0xc4108869700ce 0xcc02d80ff0c52 0x22f45568cda80c3)) (q (w 0x3e46b3803500d3 0xdbc47788bd1012 0x1a6a038c36b06be 0xcc02d807100c2) (w 0x18606d893501fe 0x16dc07c81cb0665 0x1d345568809099e 0x36c49a80350032)))) (q (q (q (w 0x6f42d088bd1292 0xc431480670d1a 0x297c2f685cd00b6 0x3fc0198061048e) (w 0x1df4046805280cf 0x1a7c427882f1a0e 0x1a414f88ef0fc6 0x6440480f90a1a)) (q (w 0xdf406d8935128a 0x14e01a8aad117a 0x2544029881b0869 0x297c01a806701c6) (w 0xc403085cd048e 0x3fc019805b00e2 0x24d40fd81fd0c52 0x2e14322403181b6))) (q (q (w 0x28b439682951416 0x2ab40d080f90646 0x202428688ef117a 0x14c40f7804e8067) (w 0xcc1af821112a2 0x156c2f480db126a 0x228448480311296 0x155422f85528067)) (q (w 0x3d40a9823b175a 0x13e2f480db0106 0xce4a280190065 0x2284019857d1065) (w 0xce018894b009e 0xe5c1ce83a10171 0x2ca4091832112a2 0x1d04374872f0046))))) (q (q (q (q (w 0x143407c85910efa 0x251450688090342 0x22f423280030896 0xad473881770c82) (w 0x156c2f488ef0066 0x21ec11680311296 0x36c49a89471212 0x67460c8e308047)) (q (w 0x213a018c003128a 0xce47788090352 0x1a6c2cf85ed190d 0x13e1b7806d0a6a) (w 0x13c4a282830385 0x24246b480330062 0x13a018c023033a 0x6400185351da2))) (q (q (w 0xeec1618ba480a7 0xc4029803306d6 0x8e4848023033a 0xc60ce836b076d) (w 0x1ffc3ec81a71089 0x7c4581404d809a 0x14e001819d11d2 0x13402981a91b0d)) (q (w 0x3ecc0208139048a 0x4fa029c57d0086 0x2cec2cf813b0ad6 0x1ca4581405b8006) (w 0x23a402dc05b00c3 0x1b4001819d0352 0x212402d4067809a 0x1340298fb300ce)))) (q (q (q (w 0x15f403680350086 0x10e018819d0006 0x1a844ae81c111f9 0xc402180fa80a7) (w 0x106409d853a8087 0x8fc11e80af0d2e 0x1bc41598ddb0522 0x200a02dc19d01b6)) (q (w 0x184033c8491cf6 0xc036804d0566 0x10c018819d00b6 0x1094131840080b7) (w 0x321c05a80490bda 0x167c02680670ad6 0x36c001857d00da 0x12659d813b033a))) (q (q (w 0x1bc41598ddb04b9 0xc4021805b0092 0x2c40d680168063 0x634005801111d2) (w 0xc2cf804f1b12 0x1c340a580c7041e 0x17b41268247029a 0x3b440a0869b0276)) (q (w 0x6740fd81fd1676 0xb72005c03106de 0x11405789cb002a 0x67408e81750566) (w 0x14d400c8d690032 0x674018800b0a5e 0x6476680fe8017 0x72405e804e8023)))))) (q (q (q (q (q (w 0x1a6c1238e7f00da 0x4402080030a6a 0x24ca008c02306de 0x3fc3508d87015a) (w 0x562be80410046 0x2a5c2ad83d70a75 0x257200bc2c501e2 0xc63508fb9026e)) (q (w 0x1cc051802301a6 0x10e06d8011002a 0xdac021806f0769 0x36c0088015002e) (w 0x36c0db828a802f 0x45c26b822e8087 0x255c09b8856808b 0xb5c0c140499022))) (q (q (w 0x11fc27483210956 0x36c05181131472 0x1fec09b8840809b 0x276439b804d117e) (w 0x2112026c0db0146 0x13447887ff026e 0x12606d80a30092 0x12401a8d6701fd)) (q (w 0x107c108833706be 0x4143b680450a76 0x45c08885031bee 0x44005802301b6) (w 0x2172005c017002a 0x25740118017826e 0x250c0088817002a 0x8c350800b01b6)))) (q (q (q (w 0xcfc1cf87868017 0x257447e88cb1c22 0x2e82008c6a119e6 0x8e00085510a9e) (w 0x2542022c0f503bd 0x58a024c943002e 0x30d447e833d0352 0x16ec41d8fad0406)) (q (w 0x273c4e0879d010a 0x1364a887690eca 0x224408482ad0541 0x12ac4ba82130016) (w 0x17402684ed04be 0x24cc4b480f9142e 0x21744998aed1c0e 0x3d4024895d0afa))) (q (q (w 0x13606d89430b42 0x1144027cecd0501 0x3f0a02dc0db0546 0x22bc024895d0afa) (w 0x285c06d804d00b6 0x20c55d80de8093 0xc8c16b820301ea 0x13636b899d0642)) (q (w 0xd7c5bd8241085d 0x2e740a78c9280c3 0x1be4c6868880cf 0x8a038c2090149) (w 0x1a242c6818f0602 0x2614202899d0ee6 0x2e1c5b784750dee 0x8a041c103173a))))) (q (q (q (q (w 0x16340c78301081a 0x26743b986890d16 0x2dbc51e86f7130a 0x42b140238336) (w 0x22600086ca810b 0x9a2046c0010125 0x8c478040018002 0x24e06d82a2811f)) (q (w 0x9ba043c0870369 0x115c053409981b6 0x1da44e78066813f 0x325a052c10309d6) (w 0x64c0a283551752 0xa9c017806c814f 0x2017c06500e6 0x49407784eb003a))) (q (q (w 0x1cb43738a4b0ece 0x222000c0f30f8e 0x15c09280ef0036 0x766a2808a8037) (w 0x15e15682ab196d 0x12c05a82270011 0x6743f88cb71a4a 0xc2c199404b8032)) (q (w 0x3c01640898626 0x334481540098012 0xb6105808c801f 0x22e2328a0b0e41) (w 0x36c16082c70501 0x36c0888db2811b 0x2a606d880b152a 0x2b606d80ff1b65)))) (q (q (q (w 0x2be1aa8b4904e5 0x8455983790425 0xaa406d86bf015e 0x2cec36080ad015f) (w 0x2a5405485030d32 0x3dbc06d8db31016 0x161c0478fe48153 0x2ba058c0db1e02)) (q (w 0x2ce11782390222 0x36c0518f0100c2 0x24d42818db315ce 0x186054850d01b6) (w 0x2c05680b307d5 0x1746d98503128a 0x1a62030c0db00c2 0x2a92054cab3188a))) (q (q (w 0x182056c2611bca 0x14447cb40b5813a 0x2d60308041016a 0x12446540b981fe) (w 0x2f602080bb8d42 0xab470a40c5805e 0x984056828f0502 0x3144928091006a)) (q (w 0x2b600a857d01b6 0x140c05a80b91b0e 0x3ee402e80610082 0x212030c0610082) (w 0x153426640858872 0x1cfa05ac4b31ab2 0x184c0d28bd10116 0x184c0728bd08117))))))) (q (q (q (q (q (q (w 0xd3403d40b9869a 0xe040bc816080f7 0x1ef426489cf16a2 0x197c34481591a4e) (w 0xd342d884ab04ea 0x321435785ac818b 0x312060c34d0182 0x18406d8dd9026e)) (q (w 0x57c0ad802c818b 0x173c6a88b9d0d8e 0x21ec46b868500d2 0x367404581371296) (w 0x31405b8a17194e 0x17408e811308ae 0x36c0518c7b040e 0x4aa016c061001a))) (q (q (w 0xf845ce83050706 0x3d40268e790dee 0x1eca026c34101f2 0x29da034c7bd110a) (w 0x1a2c32f889b0b9e 0x13405b8069158e 0x36c069813711ae 0xd0407c8a1700c2)) (q (w 0x1a607a8cbc809b 0x81c816804d194d 0x36c00680a3005a 0xf0c10d8034805b) (w 0x19c01a404d851a 0x4dc4a58685178a 0xf8403480b7009a 0xb7c05c83050142)))) (q (q (q (w 0x42c06080970092 0x174030811d0226 0xb41be80db0146 0x361a024c00d18f6) (w 0x3da026c845006e 0xfdc23080451482 0x11607a80690126 0x22e06d80370419)) (q (w 0x292c50582370035 0x1c4518872d0dce 0x2dc045803501d6 0x23bc01b8951008a) (w 0x13409b887b1212 0x44c08580970682 0x340518061023a 0x124016837d01b6))) (q (q (w 0x1bdc2d988708037 0x25544288b9d1462 0x13a41f0854900d2 0x1aa435082df04be) (w 0x22fc07c8341128a 0x174030801b12b6 0x6e06d800d0146 0x3ea016c067160d)) (q (w 0x6c0d580db01a6 0x257401b80fa808b 0x251406d902b0d42 0x22f200dc01b008a) (w 0x1ec6c34045817a 0x1040398d0b00ca 0x2740208f97008a 0x28d412f40498036))))) (q (q (q (q (w 0x340c49283e7005a 0x10403280bd1b0e 0x147cb83190afa 0x6c020809d0092) (w 0x23f40d4885c805b 0x1cc01980498d42 0x13600d8041005a 0xd2034c0bd0065)) (q (w 0x141461a8cf30942 0x24940cf83e7105e 0x2f46c38d03174a 0x44c04d857d0082) (w 0x1a403a834101b6 0xb40028f97009a 0x324200dc01b0082 0x26440a787fd0366))) (q (q (w 0x31ec3b489cf0336 0x205440180b5179e 0x2d043f980db100e 0x18a016c01b00c2) (w 0x197c037404d8366 0xe2c16b80990642 0x2cbc011814f0712 0x1aa43fe804d0ff6)) (q (w 0x2054401880d005a 0x2d043f987ff01b6 0x3ee400d80611012 0xe408940238036) (w 0x202c11985810046 0x6c3fa87ff01b6 0xb60208fb88047 0x782011c01b0046)))) (q (q (q (w 0x6c06d8023006e 0x20b200dc01b1f72 0xcc404783370b72 0x73449b807f0712) (w 0x28c00d80610afa 0x8e06d89431e02 0x20b2026c0ff0035 0x16045a081cd00c6)) (q (w 0x18449a809d126e 0x241478080a30036 0x2c4011406381b6 0x3dec04e8581039a) (w 0x1fc03180ed0662 0x36c051801b1e02 0x29a011c0db11da 0xbc006406381b6))) (q (q (w 0x133c7ce8696805f 0x2f7c0a780a91566 0x36c07f82130956 0x1a600d80bf00c2) (w 0x164c2cd80e1192d 0x1b407f80ad0426 0x17400d80db00d2 0x44402a406f8046)) (q (w 0x202ac01b01b6 0x25440d085b9155e 0x21ec4778945117a 0xdf402a803104b6) (w 0xa04011806101fe 0xbc037837101b6 0x600d805d0016 0x2ffc03c8a191605)))))) (q (q (q (q (q (w 0x2b42c9859b0a56 0x4020806d009a 0x36c005806f0502 0x292000c05d0036) (w 0xc8a011c03507ce 0x7ca026c1630406 0x6a037c751085a 0x2bc07f403d807a)) (q (w 0x444038c22f1f3e 0x3fa03ac01b01b6 0x36c03182810376 0x18e02e801b0016) (w 0x36c42780bd0b01 0x2fc06d807080f3 0x403c40718036 0x1d442e406380c6))) (q (q (w 0x2c2be884f0d42 0x4031801b00ba 0xdc402a80528003 0x156099800080a7) (w 0x2c01980710175 0x402a801b00ba 0x174005805500a6 0x14e00080330036)) (q (w 0xcc02980410091 0xdc07f40018002 0x5e35080168067 0x12606d80730146) (w 0x3d4138806f0379 0xa0401980491212 0x160402e800b007a 0x36c00d800100e6)))) (q (q (q (w 0x25140188850807b 0x6c019803d0063 0x403980db0146 0x36c019801a807b) (w 0xb5c5568a3e8067 0x53c1c3803516a2 0x3fc2c3825b0dde 0x5c427806913b6)) (q (w 0x36c08980a3012e 0x6c02e800b00e6 0xc4000803d0066 0x1cc06d80a30066) (w 0xc600280178002 0x340c49280910045 0x11403c80ff017a 0x5c020857d0062))) (q (q (w 0x1cc051801b00c2 0xeca00bc0db0002 0x21c3e780510ac2 0x674000801b0056) (w 0x3dc400d4023802e 0xae00b819d0002 0xac1408ca51f59 0x15f400a8079034e)) (q (w 0x67402e80230082 0x36c0008073002e 0x1d440b40018036 0x6c404800b0d42) (w 0x4016805d0002 0xabc12b806a8003 0x5e0b38dde802b 0x6e413680130011))))) (q (q (q (q (w 0x40ce8c19021a 0x4e377889e8013 0x2d24547836d1b8d 0x6415c84551a3a) (w 0x3bd4004401b8002 0x260008019033a 0x7540b78a7300ed 0xb6c47140238002)) (q (w 0xdfc258402b9162 0x329c23a810305b6 0x25410380390156 0x47406d8f01003e) (w 0xb6397804c803f 0x3d400e8dbf0501 0x94061401d81b6 0x33dc1918591080a))) (q (q (w 0x57c23f8a0b09d6 0x1cdc39f815d0aba 0xe5c02c8be90962 0x15042074025867e) (w 0xb43b4877d19ee 0x145c60681030106 0x22c446688db11c6 0x400c805d11b2)) (q (w 0x3435480db1e02 0x101426480848063 0x13ac67b8591081e 0x9401687690efa) (w 0x235c4a782d1067e 0x251c4a288bd209e 0x6401888ef10f6 0x5cc06d8f010002)))) (q (q (q (w 0x3c07f800d003e 0x374121400d9b3a 0x3472007ca17059a 0x6415c81d7002a) (w 0x74007800d0002 0x3e0008019001e 0x9b40e38c190501 0x41d48018802b)) (q (w 0x135c62882e6803b 0xb3c66c85f701ce 0x37462c82a903a2 0x33e406d82cd1946) (w 0x7450b800106c6 0x76006800f023a 0x3c00082f90035 0x1f8a007c01d001a))) (q (q (w 0x252c5b7847b0076 0x64354904f05a2 0x3c0048f010002 0x34039802b012a) (w 0x7400a902b01b6 0x34000801901b6 0x2600680db01a6 0x36c67c826d0501)) (q (w 0x3fc004400d8002 0x2407a80928013 0x3c7148280801f 0x400c800903ae) (w 0x400c808101b6 0x84021400f8012 0x17400580b30222 0x5c64b817a802b)))))))) (q (q (q (q (q (w 0x6e00080db0426 0x9c0b58e2700f9 0x379463e833301ae 0x40fe81ff043a) (w 0x7e12a8272803b 0xa3c0bf8e8b02d5 0xa0412a801f00fa 0x3b34010c01d01b6)) (q (w 0x240008019023a 0x8746c24025801e 0x64010811c804f 0x22f2010c0090002) (w 0x80c68582a50022 0x38a408382930d7e 0x954014838705ae 0x24007801f0146))) (q (q (w 0x16c06d80010032 0xa546868e8b0096 0x95408e828f04fa 0x9401380db0502) (w 0x4600080190012 0x3eb423d8bf91a15 0xa54686804b19e6 0x2efc19b8015055a)) (q (w 0x17347148e8b0526 0x3df421687d10d2a 0xf3408e801f051e 0xa0412a8387020e) (w 0x3c012802701b6 0x4400480010032 0x400c800900b6 0x400c80091d9a)))) (q (q (q (w 0x40c51f8b9c8023 0x22fc02b820305ae 0x7c1478293070e 0x9dc754814f04aa) (w 0x9c06d893710a2 0x3b3400080190012 0x4400480010032 0x40f3800c8023)) (q (w 0xccc01f8148801b 0x38ac06b80c9047e 0x7d407b8c7d14be 0xda415882011aba) (w 0x1f4010801d0016 0x1cc02e811d001e 0x4400680db006e 0x2600080190012))) (q (q (w 0x14004400f80ca 0x36415a8280800b 0x2400180db1c52 0x10d404f8cf28023) (w 0x168437b87890022 0x28c020805b00ce 0x9c01782d301b6 0x46002800f0012)) (q (w 0x61c1ef8d651a79 0x159c2b58a19000e 0x14d4005859f04ee 0x72402080030022) (w 0x174004806d0002 0x1043754007801e 0x1c01a80090afa 0x30640068012800f))))) (q (q (q (w 0x36004800103aa 0xd438780230011 0x754006cca3001a 0x3c0048001000e) (w 0x1e00480411b0e 0x2dac00186151601 0x2429980410402 0x6b447e40118002)) (q (w 0x10402f8fad0d42 0x13a009c0070012 0x9c06d8013023e 0x8a41404013801e) (w 0x2400080db011a 0x22200ac007033a 0x5400b8def1a72 0xd2c2cf8c87008e))) (q (q (w 0xc00080db0022 0x1041008007033a 0x4c58340118012 0x10d40088ede8027) (w 0x1c2be80050026 0x16007800900da 0x10d476f808d0a41 0xa042b380131202)) (q (w 0x14d4005801b0b3e 0xc00080db000a 0x1b4003819d0afa 0x361c007805d0012) (w 0x1c0090082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,192),(3,32),(4,224),(6,8301904130712456601631),(7,186),(32,2072801),(1731,2064414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2088304 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x674000800d001d 0x361c0048003000e 0x90082 0x0) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h79 h94 h95 h109 h114 h117 h119 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088304 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3926,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1798,(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨(R u7 Z305 7),Z4000,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1126 u94 94),Z2040,(R Z3017 u114 114)⟩,⟨⟨Z530,Z4080,Z530,Z530⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3489⟩,⟨Z698,(R u61 Z1457 61),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z962,(R u98 Z1840 98),Z2794⟩,⟨⟨Z396,(R Z4024 u109 109),Z396,Z396⟩,Z1196,Z2059,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z572,Z4102,Z572,Z572⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3559⟩,⟨Z779,Z1515,Z2488,Z3828⟩⟩,⟨⟨⟨Z176,(R Z3964 u79 79),Z176,Z176⟩,(R u82 Z1000 82),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R Z2112 u109 109),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1404,Z2283,Z3619⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),Z2630,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1064 117),(R u111 Z1995 111),Z2966⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,Z1262,(R u98 Z2163 98),Z3385⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,Z1430,Z2345,Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2681,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3930 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u34 Z1803 34),Z2753⟩,⟨⟨(R u7 Z314 7),Z4012,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1156,Z2044,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,(R Z4084 u109 109),Z542,Z542⟩,(R u18 Z1308 18),Z2228,Z3496⟩,⟨Z706,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2453,Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,Z1867,Z2859⟩,⟨⟨(R Z401 u71 71),Z4030,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1202,Z2063,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z595,Z4106,Z595,Z595⟩,Z1370,Z2259,Z3575⟩,⟨Z783,Z1617,(R u34 (R u18 Z2551 18) 34),Z3832⟩⟩,⟨⟨⟨Z186,(R Z3968 u79 79),Z186,Z186⟩,(R u82 Z1010 82),(R u98 Z1942 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R u34 Z2122 34),Z3319⟩,⟨⟨Z615,(R Z4127 u109 109),Z615,Z615⟩,Z1411,(R u61 Z2295 61),Z3639⟩,⟨Z816,(R u98 (R u65 Z1692 65) 98),(R (R Z2645 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3986,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1076,Z2014,Z2994⟩,⟨⟨(R Z509 u66 66),Z4066,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨⟨Z652,Z4157,Z652,Z652⟩,Z1437,Z2369,Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,Z2691,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3936,(R u65 Z30 65),(R u65 Z30 65)⟩,Z948,(R u98 Z1826 98),(R Z2778 u53 53)⟩,⟨⟨(R u7 Z320 7),Z4016,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2051,Z3113⟩,⟨⟨Z554,Z4091,Z554,Z554⟩,(R u82 Z1328 82),Z2233,Z3521⟩,⟨Z719,Z1501,(R (R Z2460 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3952,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u117 Z1894 117),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,Z1213,Z2068,(R u61 Z3186 61)⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,(R (R Z1390 u95 95) u123 123),Z2266,Z3602⟩,⟨Z787,(R (R Z1631 u31 31) u64 64),Z2594,Z3854⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3972 u79 79),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1023,(R u98 Z1949 98),Z2947⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1232,(R u98 Z2148 98),Z3325⟩,⟨⟨Z619,(R Z4132 u109 109),Z619,Z619⟩,Z1421,Z2331,Z3670⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),Z2655,Z3899⟩⟩,⟨⟨⟨Z281,Z3992,Z281,Z281⟩,(R u18 Z1089 18),Z2021,Z3001⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,Z1277,Z2198,Z3458⟩,⟨⟨(R (R Z670 u79 79) u109 109),Z4165,(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,Z1441,Z2375,Z3756⟩,⟨(R u18 Z890 18),Z1780,(R Z2696 u114 114),Z3917⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3940 u79 79),Z88,Z88⟩,Z952,(R u98 Z1836 98),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z362 7),Z4020,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1187,Z2055,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4098,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1341,Z2241,Z3539⟩,⟨(R Z723 u94 94),Z1510,(R u111 Z2466 111),Z3816⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R u18 Z985 18),(R u34 Z1916 34),Z2898⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,Z2089,(R Z3203 u64 64)⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,Z1395,Z2270,Z3615⟩,⟨Z792,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u79 79),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1057,(R u7 Z1971 7),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1238,(R u98 Z2157 98),Z3335⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1426,Z2341,Z3686⟩,⟨(R Z825 u79 79),(R u98 Z1735 98),Z2673,Z3903⟩⟩,⟨⟨⟨Z293,Z3996,Z293,Z293⟩,(R u82 Z1109 82),Z2029,Z3010⟩,⟨⟨Z522,Z4076,Z522,Z522⟩,Z1286,(R u111 Z2207 111),Z3464⟩,⟨Z681,Z1445,(R Z2379 u109 109),Z3762⟩,⟨(R u82 Z903 82),Z1792,(R u117 Z2733 117),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3927,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z1799,(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨(R u7 Z308 7),Z4005,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1129,Z2041,Z3071⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,(R u18 Z1299 18),Z2223,Z3491⟩,⟨Z701,(R u61 Z1466 61),Z2435,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z963,(R u98 Z1841 98),Z2795⟩,⟨⟨Z398,Z4025,Z398,Z398⟩,Z1197,Z2060,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z588,Z4103,Z588,Z588⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3560⟩,⟨Z780,Z1516,(R Z2513 u53 53),Z3829⟩⟩,⟨⟨⟨Z177,(R Z3965 u79 79),Z177,Z177⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1225,(R Z2116 u109 109),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1406,(R u61 Z2284 61),Z3620⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),Z2636,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3983,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1065 117),(R (R Z2007 u71 71) u119 119),Z2989⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,Z1264,Z2166,Z3424⟩,⟨⟨Z634,Z4151,Z634,Z634⟩,Z1432,Z2354,Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,Z2682,(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,(R u34 Z1810 34),Z2767⟩,⟨⟨(R u7 Z315 7),Z4013,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1177 u95 95) u119 119),Z2045,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R u82 Z1316 82),Z2229,Z3505⟩,⟨Z710,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,(R Z1877 u53 53),Z2875⟩,⟨⟨(R Z402 u71 71),Z4031,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1210,Z2064,Z3177⟩,⟨⟨Z596,Z4108,Z596,Z596⟩,Z1375,Z2261,Z3577⟩,⟨Z784,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3847⟩⟩,⟨⟨⟨Z187,(R Z3969 u79 79),Z187,Z187⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z2922⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1229,(R u34 Z2134 34),Z3321⟩,⟨⟨Z616,(R Z4129 u109 109),Z616,Z616⟩,Z1412,(R Z2298 u47 47),Z3641⟩,⟨Z817,(R u98 (R u65 Z1694 65) 98),(R (R Z2646 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,(R u18 Z1081 18),Z2017,Z2995⟩,⟨⟨(R Z510 u66 66),Z4067,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1271,(R (R Z2195 u47 47) u59 59),Z3445⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z4162,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,Z1438,Z2370,Z3729⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2692,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R u98 Z1827 98),(R u117 Z2781 117)⟩,⟨⟨(R u7 Z323 7),Z4017,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2052,Z3117⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,(R u82 Z1329 82),Z2235,Z3524⟩,⟨(R Z720 u94 94),Z1502,(R u111 Z2462 111),Z3799⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3955,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z981 18),(R Z1900 u109 109),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,Z1214,Z2076,(R u61 Z3187 61)⟩,⟨⟨Z600,Z4113,Z600,Z600⟩,(R (R Z1392 u95 95) u123 123),Z2267,Z3603⟩,⟨Z789,Z1649,Z2604,Z3858⟩⟩,⟨⟨⟨Z194,(R Z3973 u79 79),Z194,Z194⟩,(R Z1048 u53 53),(R u98 Z1950 98),Z2948⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1233,(R u98 Z2151 98),Z3327⟩,⟨⟨Z620,Z4133,Z620,Z620⟩,Z1423,Z2332,Z3680⟩,⟨Z821,(R u98 Z1730 98),Z2664,Z3900⟩⟩,⟨⟨⟨Z282,Z3993,Z282,Z282⟩,(R u18 Z1094 18),Z2025,Z3003⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,Z1280,Z2200,Z3460⟩,⟨⟨Z671,Z4166,Z671,Z671⟩,Z1442,(R Z2376 u109 109),Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R Z2697 u114 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z953,(R u98 Z1837 98),(R u117 Z2788 117)⟩,⟨⟨Z391,Z4021,Z391,Z391⟩,Z1190,Z2056,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z563 u79 79),Z4099,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1349,Z2242,Z3540⟩,⟨(R (R Z747 u31 31) u47 47),Z1512,(R u111 Z2468 111),Z3817⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R u82 Z997 82),(R u34 Z1917 34),Z2901⟩,⟨⟨(R u1 Z415 1),Z4039,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,Z2093,Z3220⟩,⟨⟨Z606,Z4118,Z606,Z606⟩,Z1399,Z2271,Z3616⟩,⟨Z793,(R (R Z1657 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3979 u79 79),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u117 Z1058 117),(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,Z1239,(R u98 Z2158 98),Z3337⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,Z1427,Z2342,Z3691⟩,⟨(R Z826 u79 79),(R u98 Z1736 98),Z2678,Z3904⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3997 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2031,(R Z3013 u114 114)⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,Z1288,(R u111 Z2209 111),Z3465⟩,⟨Z692,Z1446,(R u127 (R u111 Z2414 111) 127),Z3763⟩,⟨(R u82 Z906 82),Z1794,(R u117 Z2736 117),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3928,(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,(R u34 Z1800 34),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u7 Z309 7),Z4010,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u7 Z1135 7),Z2042,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z534,Z4082,Z534,Z534⟩,(R u18 Z1303 18),Z2224,Z3493⟩,⟨Z702,Z1490,Z2446,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3946,(R u1 Z104 1),(R u1 Z104 1)⟩,Z964,Z1850,Z2799⟩,⟨⟨Z399,Z4026,Z399,Z399⟩,Z1199,Z2061,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z590,(R Z4104 u109 109),Z590,Z590⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3561⟩,⟨Z781,Z1525,(R u117 Z2525 117),Z3830⟩⟩,⟨⟨⟨Z184,(R Z3966 u79 79),Z184,Z184⟩,(R u82 Z1008 82),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4046,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1226,Z2117,Z3317⟩,⟨⟨Z613,(R Z4124 u109 109),Z613,Z613⟩,Z1407,(R u61 Z2286 61),Z3632⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3984,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1069 117),Z2011,Z2990⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,Z1265,Z2170,Z3434⟩,⟨⟨Z643,Z4155,Z643,Z643⟩,Z1433,Z2367,Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,Z2683,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,Z938,(R u34 Z1811 34),Z2768⟩,⟨⟨(R u7 Z317 7),Z4014,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1178 u71 71) u119 119),Z2046,Z3111⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,(R u82 Z1322 82),Z2230,Z3506⟩,⟨Z715,(R (R Z1498 u94 94) u125 125),(R (R Z2458 u47 47) u64 64),Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u117 Z1881 117),Z2878⟩,⟨⟨(R Z403 u71 71),Z4032,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1211,Z2065,(R u61 Z3183 61)⟩,⟨⟨Z597,Z4110,Z597,Z597⟩,Z1381,Z2262,Z3578⟩,⟨Z785,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3970 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1944 98),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,(R u34 Z2137 34),Z3323⟩,⟨⟨Z617,(R Z4130 u109 109),Z617,Z617⟩,Z1413,Z2329,Z3651⟩,⟨Z818,(R u98 (R u65 Z1695 65) 98),Z2647,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,(R u18 Z1087 18),Z2019,Z2997⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1273,(R (R Z2196 u47 47) u59 59),Z3449⟩,⟨⟨(R (R Z667 u79 79) u109 109),Z4163,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,Z1439,Z2371,Z3733⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,Z2693,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u98 Z1828 98),(R u117 Z2782 117)⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,Z1182,Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4096,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1334 82),Z2236,Z3525⟩,⟨(R Z721 u94 94),Z1503,(R u111 Z2463 111),Z3800⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,(R u18 Z982 18),Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2077,Z3195⟩,⟨⟨Z601,(R Z4114 u109 109),Z601,Z601⟩,(R (R Z1393 u95 95) u123 123),Z2268,Z3613⟩,⟨Z790,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3975 u79 79),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1051,Z1955,Z2958⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1234,(R u98 Z2152 98),Z3328⟩,⟨⟨Z621,Z4135,Z621,Z621⟩,Z1424,Z2333,Z3683⟩,⟨Z822,(R u98 Z1731 98),Z2670,Z3901⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,(R u82 Z1103 82),Z2026,Z3004⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,Z1282,(R u111 Z2201 111),Z3462⟩,⟨⟨Z677,Z4167,Z677,Z677⟩,Z1443,(R Z2377 u109 109),Z3760⟩,⟨(R u82 Z901 82),Z1782,(R Z2699 u114 114),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,Z960,(R u98 Z1838 98),(R u117 Z2789 117)⟩,⟨⟨Z392,Z4022,Z392,Z392⟩,Z1191,Z2057,(R Z3123 u128 128)⟩,⟨⟨(R Z564 u79 79),Z4100,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1355,Z2249,Z3543⟩,⟨Z777,Z1513,(R u111 Z2470 111),Z3823⟩⟩,⟨⟨⟨Z174,(R Z3962 u79 79),Z174,Z174⟩,(R u82 Z998 82),(R u34 Z1918 34),Z2904⟩,⟨⟨(R u1 Z420 1),(R Z4040 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,Z2100,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z608,Z4120,Z608,Z608⟩,Z1400,Z2275,Z3617⟩,⟨Z794,Z1659,Z2623,Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3980 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1059 117),(R u111 Z1986 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,Z1248,(R u98 Z2160 98),Z3339⟩,⟨⟨Z631,Z4140,Z631,Z631⟩,Z1428,Z2343,Z3697⟩,⟨(R Z827 u79 79),(R u98 Z1739 98),Z2679,Z3905⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3998 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2033,(R Z3015 u114 114)⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,(R u18 Z1290 18),Z2211,Z3467⟩,⟨Z694,Z1447,(R u127 (R u111 Z2416 111) 127),Z3764⟩,⟨(R u82 Z907 82),Z1795,(R u117 Z2745 117),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u34 Z1801 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨(R u7 Z310 7),Z4011,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1151 u31 31) u55 55),Z2043,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z541,(R Z4083 u109 109),Z541,Z541⟩,(R u18 Z1306 18),Z2226,Z3495⟩,⟨Z704,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2448,Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,Z965,Z1854,(R Z2805 u114 114)⟩,⟨⟨(R Z400 u71 71),Z4028,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1200,Z2062,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z592,Z4105,Z592,Z592⟩,Z1369,Z2257,Z3572⟩,⟨Z782,Z1606,(R Z2538 u114 114),Z3831⟩⟩,⟨⟨⟨Z185,(R Z3967 u79 79),Z185,Z185⟩,(R u82 Z1009 82),(R u98 Z1938 98),Z2912⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R u34 Z2119 34),Z3318⟩,⟨⟨Z614,(R Z4125 u109 109),Z614,Z614⟩,Z1410,(R u61 Z2293 61),Z3635⟩,⟨Z815,(R u98 (R u65 Z1689 65) 98),(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3985,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z2013,Z2992⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,Z1267,(R (R Z2191 u47 47) u59 59),Z3437⟩,⟨⟨Z650,Z4156,Z650,Z650⟩,Z1436,Z2368,Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,Z2690,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3934,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R u34 Z1813 34),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z318 7),Z4015,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2047,Z3112⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R u82 Z1323 82),Z2231,Z3517⟩,⟨(R Z718 u94 94),(R (R Z1499 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3951 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u117 Z1888 117),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z404 u71 71),Z4033,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1212,Z2067,(R u61 Z3184 61)⟩,⟨⟨Z598,Z4111,Z598,Z598⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3579⟩,⟨Z786,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3971 u79 79) u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1021,(R u98 Z1948 98),Z2946⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,(R u98 Z2145 98),Z3324⟩,⟨⟨Z618,(R Z4131 u109 109),Z618,Z618⟩,Z1414,Z2330,Z3661⟩,⟨Z819,(R u34 Z1723 34),Z2652,Z3898⟩⟩,⟨⟨⟨Z276,Z3989,Z276,Z276⟩,(R u18 Z1088 18),Z2020,Z2998⟩,⟨⟨Z513,(R Z4069 u109 109),Z513,Z513⟩,Z1274,(R u111 Z2197 111),Z3452⟩,⟨⟨(R (R Z668 u79 79) u109 109),Z4164,(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,Z1440,Z2374,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R Z2695 u114 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3939,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z951,(R u98 Z1829 98),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z360 7),Z4019,(R u7 Z360 7),(R u7 Z360 7)⟩,Z1184,Z2054,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4097,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1337 u94 94),Z2240,Z3536⟩,⟨(R Z722 u94 94),Z1504,(R u111 Z2465 111),Z3813⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3958,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z983 18),(R u34 Z1911 34),Z2897⟩,⟨⟨(R u1 Z411 1),Z4037,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1216,Z2080,Z3196⟩,⟨⟨Z604,Z4115,Z604,Z604⟩,Z1394,Z2269,Z3614⟩,⟨Z791,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3977 u79 79),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u117 Z1053 117),Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z4055 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R u98 Z2154 98),Z3333⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1425,Z2339,Z3684⟩,⟨Z823,(R u98 Z1732 98),Z2671,Z3902⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,(R u82 Z1108 82),Z2028,Z3007⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,Z1285,(R u111 Z2203 111),Z3463⟩,⟨Z678,Z1444,(R Z2378 u109 109),Z3761⟩,⟨(R u82 Z902 82),Z1791,(R u117 Z2732 117),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u98 Z1839 98),Z2793⟩,⟨⟨Z395,Z4023,Z395,Z395⟩,Z1192,Z2058,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3555⟩,⟨Z778,Z1514,(R Z2487 u128 128),Z3826⟩⟩,⟨⟨⟨Z175,(R Z3963 u79 79),Z175,Z175⟩,(R u82 Z999 82),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1223,Z2106,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1401,(R u61 Z2282 61),Z3618⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),Z2624,Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3981,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,(R u111 Z1989 111),Z2965⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,Z1260,(R u98 Z2161 98),Z3352⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,Z1429,Z2344,Z3706⟩,⟨(R Z828 u79 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2680,Z3906⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3999,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1121 82),Z2039,(R Z3016 u114 114)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R u18 Z1293 18),(R u111 Z2214 111),Z3488⟩,⟨Z695,(R u61 Z1454 61),(R u127 (R u111 Z2425 111) 127),Z3765⟩,⟨(R u82 Z910 82),Z1796,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
