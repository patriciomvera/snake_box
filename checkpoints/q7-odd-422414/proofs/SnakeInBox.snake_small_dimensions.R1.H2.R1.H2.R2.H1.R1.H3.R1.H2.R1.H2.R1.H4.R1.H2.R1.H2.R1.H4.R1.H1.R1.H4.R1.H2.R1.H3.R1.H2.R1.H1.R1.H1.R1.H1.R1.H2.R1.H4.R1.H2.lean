import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2048910 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677646894) (lf 90119) (lf 90119)) (lf 96768768688294) (lf 50033618231379) (lf 1056881)) (node (node (lf 9961448974183116652550) (lf 827478) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3211577)) (node (lf 84628054252200188107210772) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3514795)) (node (lf 1368103) (lf 14564270279) (lf 1666395090623021106) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 6241820755) (lf 3383707)) (node (node (lf 114910844559497) (lf 16107044965) (lf 114910844559497) (lf 114910844559497)) (lf 66524279136297) (lf 138553297895628) (lf 3440961)) (node (lf 102814874558603) (lf 35738221944865) (lf 130307900334251) (lf 3457387)) (node (lf 126455515504774) (lf 58829174300683) (lf 139104933028083) (lf 12214255640))) (node (node (node (lf 1138699) (lf 136351925076026) (lf 1138699) (lf 1138699)) (lf 63225878437907) (lf 14832803989) (lf 3490077)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3391821)) (node (lf 8117414157133615890572) (lf 811075) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 90067113590792198824411146) (lf 15906480331) (lf 136905641238745) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 2007219) (lf 66526426882073) (lf 3359023)) (node (lf 30238247673875) (lf 35738222026797) (lf 127558852821190) (lf 3490135)) (node (lf 4362346525) (lf 98531217785703672605851654) (lf 132507057856721) (lf 3416479)) (node (lf 7315365933) (lf 62127843434573) (lf 139104664527069) (lf 12482723875)))) (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 63227623530515) (lf 3187075)) (node (node (lf 9731956871) (lf 16241279062) (lf 9731956871) (lf 9731956871)) (lf 101717107859607) (lf 6241869901) (lf 3440955)) (node (lf 32437539397651) (lf 16980091037) (lf 136904835915977) (lf 3342691)) (node (lf 56628540153895) (lf 15638077641) (lf 134156727894194) (lf 9664380944))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 5973385237) (lf 3326223)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023577) (lf 6241787937) (lf 3547567)) (node (lf 33537319477275) (lf 96718788228421268019740704) (lf 129207784521898) (lf 3244397)) (node (lf 7046766631) (lf 1679437) (lf 16980549875) (lf 639000))) (node (node (node (lf 2885902347) (lf 12885606464) (lf 2885902347) (lf 2885902347)) (lf 12550856883) (lf 1540279456911474758) (lf 3227941)) (node (lf 14161207443) (lf 11584834534455803985946) (lf 16242262243) (lf 3408207)) (node (lf 10805764239) (lf 1745097) (lf 139104127639757) (lf 3309941)) (node (lf 129204361715851) (lf 15906611405) (lf 136905574121688) (lf 10469621788))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 1548437) (lf 5973286937) (lf 3506479)) (node (lf 47832447000599) (lf 68723570860077) (lf 127008761233574) (lf 3391835)) (node (lf 4362346513) (lf 1646665) (lf 132506990739664) (lf 3359103)) (node (lf 26941189316623) (lf 5436465169) (lf 139104597278908) (lf 737315)))) (node (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 11745222791) (lf 15435874394) (lf 11745222791) (lf 11745222791)) (lf 101167352135830) (lf 8389369941) (lf 3277117)) (node (lf 50031738724379) (lf 4228341815) (lf 136355549880520) (lf 3457383)) (node (lf 56628540137479) (lf 15638012041) (lf 2007157) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 12482887738) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 131954281685166) (lf 14564368595) (lf 3162391)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 12953526455) (lf 1585337443753328672) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 106115490054320) (lf 62129722712109) (lf 3375473)) (node (lf 7046766601) (lf 6241787981) (lf 16712114389) (lf 15435874328))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 16308986035) (lf 1540278906820018198) (lf 3162407)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 958565) (lf 3162451)) (node (lf 1269903) (lf 47834058006599) (lf 138554573168844) (lf 3408249)) (node (lf 128654538793098) (lf 44535523106831) (lf 1121530463204868280) (lf 126454307012636))) (node (node (node (lf 112160656171146) (lf 827470) (lf 112160656171146) (lf 112160656171146)) (lf 1499191) (lf 14564360392) (lf 3162419)) (node (lf 10256777027746147745798) (lf 68723570745373) (lf 62129454243881) (lf 3539291)) (node (lf 106113677893777) (lf 4899528713) (lf 1085497268139327664) (lf 3473791)) (node (lf 11142049619144025096206) (lf 7583965257) (lf 25636634686) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 12214452278) (lf 4764852231) (lf 4764852231)) (lf 62125695672337) (lf 16242082003) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 16643981402) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737953558569) (lf 8389369885) (lf 3309887)) (node (lf 10537361555) (lf 1581121) (lf 1630362445917470762) (lf 3309929)) (node (lf 127005875364007) (lf 43435877294091) (lf 68727597867093) (lf 138548129792016))) (node (node (node (lf 9740205152083657170950) (lf 126456320278586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466419) (lf 14832836821) (lf 3244315)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 136352328261814) (lf 1859683) (lf 3211591)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 68727060930637) (lf 3482023)) (node (lf 32438747488267) (lf 7315496973) (lf 13872528070710125199448) (lf 16643981336))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 5973401673) (lf 3162411)) (node (lf 10537312403) (lf 103366643826842) (lf 1612345848116297766) (lf 3359063)) (node (lf 18143888220177) (lf 47834057990151) (lf 13577380161132188991568) (lf 3187075)) (node (lf 7315234859) (lf 1504246261309030414) (lf 14020102025498824900700) (lf 136349911810076))) (node (node (node (lf 43431850270727) (lf 16241279054) (lf 43431850270727) (lf 43431850270727)) (lf 34638441930775) (lf 51133398278171) (lf 3359031)) (node (lf 48929945346069) (lf 106115557187741) (lf 66528037642313) (lf 3408225)) (node (lf 417827) (lf 5973286921) (lf 64329148424243) (lf 85771570872336)) (node (lf 97318524510375) (lf 132505178546321) (lf 8658067521) (lf 102266258800686))))) (node (node (node (node (node (lf 286727) (lf 11677679662) (lf 286727) (lf 286727)) (lf 96768768688270) (lf 63227757764691) (lf 8657969217)) (node (node (lf 9961593089371192508422) (lf 15435874390) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11437260579666835849238) (lf 1558295504352788506) (lf 3277113)) (node (lf 84628054252200188107210760) (lf 12953559197) (lf 108807751488355205353373736) (lf 3539297)) (node (lf 30239724216359) (lf 15638012103) (lf 134706483716307) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 91880723694654925561987088) (lf 7852433491) (lf 3326217)) (node (node (lf 114910844690577) (lf 16241279077) (lf 114910844690577) (lf 114910844690577)) (lf 66524279136281) (lf 121510263619740) (lf 3473729)) (node (lf 12550627475) (lf 96718788228421268288241712) (lf 129758144512202) (lf 3506539)) (node (lf 126456052375686) (lf 58829979607051) (lf 136905641320661) (lf 12482723864))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 11289668611578869858322) (lf 48934106587207) (lf 3522845)) (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 32439015923739) (lf 133606435250403) (lf 3440973)) (node (lf 10805797015) (lf 827469) (lf 110016824881924623227781164) (lf 3424627)) (node (lf 90068884532267570048622626) (lf 14832771277) (lf 136905641238713) (lf 102265050841116))) (node (node (node (lf 15944059559947) (lf 15704342595) (lf 15944059559947) (lf 15944059559947)) (lf 1548473) (lf 8120901717) (lf 3408175)) (node (lf 47830433718291) (lf 35738222026781) (lf 127558852821158) (lf 3539287)) (node (lf 35736342700049) (lf 98531217821732469624815622) (lf 132507057856689) (lf 3441021)) (node (lf 1433647) (lf 5436465225) (lf 139104664527037) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 63228026216531) (lf 3195139)) (node (node (lf 96216999387271) (lf 16643981398) (lf 96216999387271) (lf 96216999387271)) (lf 100617327796375) (lf 8389369947) (lf 3473723)) (node (lf 50029725442067) (lf 4362592315) (lf 136905372803273) (lf 3359079)) (node (lf 30239724199943) (lf 14027399305) (lf 134156727763122) (lf 9664413712))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 7852499029) (lf 3375377)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 66524279021593) (lf 5973352481) (lf 3178821)) (node (lf 33537051025429) (lf 96718788228420168508112928) (lf 1941613) (lf 3309933)) (node (lf 3825606697) (lf 5436448843) (lf 16443662549) (lf 704536))) (node (node (node (lf 5033385995) (lf 12885639232) (lf 5033385995) (lf 5033385995)) (lf 12282388627) (lf 12617969311018801217558) (lf 3260709)) (node (lf 12013756563) (lf 11584834533905444192282) (lf 827491) (lf 3440975)) (node (lf 1319063) (lf 1745101) (lf 139104396091597) (lf 3342709)) (node (lf 129205167022219) (lf 15906480269) (lf 136905574121656) (lf 10469687324))) (node (node (node (lf 86321394720907) (lf 16912449603) (lf 86321394720907) (lf 86321394720907)) (lf 2007229) (lf 8120901657) (lf 3522863)) (node (lf 47832446984211) (lf 68723570860061) (lf 1908841) (lf 3440987)) (node (lf 10805813393) (lf 5436416071) (lf 132506990739632) (lf 3383707)) (node (lf 25841409253391) (lf 62127843434513) (lf 139104060407996) (lf 15435874339)))) (node (node (node (node (lf 4764803079) (lf 102266795671606) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 26939175854093) (lf 15704342618) (lf 26939175854093) (lf 26939175854093)) (lf 101167352037526) (lf 6241820701) (lf 3162431)) (node (lf 50031738707987) (lf 4228341807) (lf 1925227) (lf 3506535)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 68727597867123) (lf 131951059927056))) (node (node (node (lf 13745036271623) (lf 12482953274) (lf 13745036271623) (lf 13745036271623)) (lf 131953275027600) (lf 14832804051) (lf 3211543)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 16711622839) (lf 1585337443753263136) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 106115490054304) (lf 68726792478797) (lf 3408241)) (node (lf 1400875) (lf 7315529805) (lf 16980549845) (lf 15704342552))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 1777753) (lf 3211559)) (node (lf 1220629) (lf 102816351084699) (lf 1892455) (lf 3293523)) (node (lf 1237135) (lf 56630151028807) (lf 1974385) (lf 3424633)) (node (lf 128655344099466) (lf 43435743043599) (lf 2072701) (lf 128653330300956))) (node (node (node (lf 1171471) (lf 15435874382) (lf 1171471) (lf 1171471)) (lf 34638441930803) (lf 16644776148) (lf 3277107)) (node (lf 12282159251) (lf 11658900734477227884572) (lf 66527500755017) (lf 3244381)) (node (lf 105563922071696) (lf 5973352521) (lf 1990771) (lf 3506559)) (node (lf 11142112670088899674126) (lf 5436416017) (lf 8658067577) (lf 16643981347)))) (node (node (node (node (lf 2617434119) (lf 12214517814) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 14228807826) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 16912449626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 10537361547) (lf 35738356162593) (lf 1630362445917274154) (lf 3342697)) (node (lf 127005338427527) (lf 58829040082955) (lf 13724918087124272316500) (lf 10469212184))) (node (node (node (lf 110510650499207) (lf 128655343566906) (lf 110510650499207) (lf 110510650499207)) (lf 32439284424723) (lf 16443449557) (lf 3326235)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 1531963) (lf 63229100089443) (lf 3342663)) (node (lf 8117288054694580748428) (lf 581699) (lf 68727060930605) (lf 3506545)) (node (lf 58827831894059) (lf 100344827939109294114947084) (lf 13872528070710125199416) (lf 16912449560))) (node (node (node (lf 13624369291) (lf 639043) (lf 13624369291) (lf 13624369291)) (lf 1515699) (lf 8120901719) (lf 3244331)) (node (lf 14295474325) (lf 103366643761306) (lf 1612345848116068390) (lf 3408215)) (node (lf 35736342732825) (lf 56630151012359) (lf 13577380161132188991536) (lf 3219847)) (node (lf 4094042157) (lf 1504245711217672206) (lf 14020102025498824900668) (lf 138548935098396))) (node (node (node (lf 43433863553039) (lf 16643981390) (lf 43433863553039) (lf 43433863553039)) (lf 34638307581975) (lf 50033349713947) (lf 3424567)) (node (lf 31338296188951) (lf 139101174472891) (lf 66528037642281) (lf 3440993)) (node (lf 811043) (lf 7047028745) (lf 1666395641519816786) (lf 9663963152)) (node (lf 97318524510351) (lf 131955422757064) (lf 8658034801) (lf 105564793733166))))) (node (node (node (node (node (lf 548871) (lf 11677769774) (lf 548871) (lf 548871)) (lf 96768768655502) (lf 63228026200147) (lf 1056833)) (node (node (lf 9731956875) (lf 15704342614) (lf 9731956875) (lf 9731956875)) (lf 11437260579116744491030) (lf 1810525) (lf 3359035)) (node (lf 84628054252200188107194376) (lf 16980123837) (lf 136905372803303) (lf 3162467)) (node (lf 56628003282983) (lf 13490512009) (lf 134706483716275) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 91882494649641645356941328) (lf 6241853525) (lf 3358987)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737953443865) (lf 6241853521) (lf 3506497)) (node (lf 12550627467) (lf 96718788228421268288241696) (lf 129758144512170) (lf 3539307)) (node (lf 3288670247) (lf 99740291179273090748661770) (lf 16712114419) (lf 12885426200))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 11289920813158002606098) (lf 48934106587159) (lf 3178789)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 11584834534455804051498) (lf 15705358563) (lf 3457357)) (node (lf 10805797007) (lf 11953940565911115726914) (lf 139104396091627) (lf 3506547)) (node (lf 102816082649227) (lf 15906513101) (lf 136905641107641) (lf 105563585773596))) (node (node (node (lf 24740957888523) (lf 16107044931) (lf 24740957888523) (lf 24740957888523)) (lf 1515669) (lf 5973385241) (lf 3440943)) (node (lf 30238247673863) (lf 68723839311931) (lf 1044962122311188646) (lf 3211609)) (node (lf 2214797329) (lf 15436677319) (lf 132507057660081) (lf 3473789)) (node (lf 26941189349415) (lf 62127843434569) (lf 139104597410012) (lf 639011)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 26941189365777) (lf 50033618214931) (lf 3227907)) (node (node (lf 11745239183) (lf 16912449622) (lf 11745239183) (lf 11745239183)) (lf 828762948696850582) (lf 6241869853) (lf 3506491)) (node (lf 32437539397643) (lf 4362592311) (lf 131957033582792) (lf 3408231)) (node (lf 56628540203047) (lf 15638143177) (lf 1099011914909499570) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 105565599039546) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 7852433429) (lf 3490065)) (node (node (lf 7674638256168252850312) (lf 133056342933606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11511056563710617518104) (lf 1585337443753328720) (lf 3195205)) (node (lf 85835946946058649289785356) (lf 106115557171377) (lf 68727060930667) (lf 3342701)) (node (lf 7046832169) (lf 6241755211) (lf 139104933028053) (lf 737304))) (node (node (node (lf 80396297311661228071944203) (lf 12885729344) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 16308953267) (lf 1540279456911474710) (lf 3309861)) (node (lf 14161240211) (lf 103916399648939) (lf 860261) (lf 3457359)) (node (lf 1319055) (lf 14228750536) (lf 131957302051020) (lf 3252619)) (node (lf 102266259726474) (lf 44535523139655) (lf 136905573990584) (lf 10469720092))) (node (node (node (lf 112710479126669) (lf 704590) (lf 112710479126669) (lf 112710479126669)) (lf 2007189) (lf 103972048106303450790821912) (lf 3211569)) (node (lf 47832446984199) (lf 68723839311917) (lf 66528037642343) (lf 3473755)) (node (lf 12953329821) (lf 5973286983) (lf 132506990543024) (lf 3408255)) (node (lf 34637770711055) (lf 7583965261) (lf 1139544861982818492) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 26940249612303) (lf 16107044954) (lf 26940249612303) (lf 26940249612303)) (lf 100617260679318) (lf 8389369933) (lf 3211583)) (node (lf 50031738707979) (lf 4228309039) (lf 59930565173323) (lf 3539303)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 66528306159701) (lf 133050571571216))) (node (node (node (lf 22541666230281) (lf 12482986042) (lf 22541666230281) (lf 22541666230281)) (lf 1080969475564880016) (lf 16443416787) (lf 3293463)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 136902151184567) (lf 1585337443484827680) (lf 3342661)) (node (lf 121506840682651) (lf 106115489988768) (lf 68726792478765) (lf 3441009)) (node (lf 32438747504683) (lf 5436448781) (lf 2039929) (lf 16107044888))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 5973401685) (lf 3309863)) (node (lf 15944596496403) (lf 846779546229620890) (lf 57731273482279) (lf 3391829)) (node (lf 87971266216078) (lf 56630687899719) (lf 62129722695729) (lf 3449251)) (node (lf 3288703019) (lf 1504246261309063238) (lf 68727329366109) (lf 131951865233436))) (node (node (node (lf 25839664226315) (lf 15704342606) (lf 25839664226315) (lf 25839664226315)) (lf 31339772796967) (lf 16644776136) (lf 3309875)) (node (lf 12282159239) (lf 11658900736126696652828) (lf 66527500754985) (lf 3318163)) (node (lf 319523) (lf 7047094345) (lf 64329148555347) (lf 3539327)) (node (lf 11142112670088899641358) (lf 7583965201) (lf 8658067569) (lf 16912449571)))) (node (node (node (node (lf 4764917767) (lf 12214550582) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 1744981) (lf 3514795)) (node (node (lf 97316510998665) (lf 15435874405) (lf 97316510998665) (lf 97316510998665)) (lf 66524816023607) (lf 139103053717661) (lf 3375425)) (node (lf 12550643867) (lf 35738222010417) (lf 1630361895557480490) (lf 3359083)) (node (lf 127005875298439) (lf 58829979639883) (lf 13724936101522781798484) (lf 286744))) (node (node (node (lf 13422895238) (lf 131953878499386) (lf 13422895238) (lf 13422895238)) (lf 63225878470707) (lf 14564368533) (lf 3375389)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 8117414157133615939732) (lf 614467) (lf 68726792233005) (lf 3539313)) (node (lf 58827026554891) (lf 14027432139) (lf 13872528070710125068344) (lf 10469269532))) (node (node (node (lf 13624500363) (lf 704579) (lf 13624500363) (lf 13624500363)) (lf 1548467) (lf 5973401625) (lf 3309867)) (node (lf 116558702747794) (lf 102816283967642) (lf 1612345298024710182) (lf 3424599)) (node (lf 2214830105) (lf 56630687883271) (lf 13577380161132188794928) (lf 3375485)) (node (lf 3288702989) (lf 1712209) (lf 14020102025498824769596) (lf 11677319203))) (node (node (node (lf 43433863536651) (lf 16912449614) (lf 43433863536651) (lf 43433863536651)) (lf 11437260579666835947558) (lf 1558296054712647754) (lf 3506487)) (node (lf 48932092846089) (lf 12685107357) (lf 62129453998121) (lf 3473761)) (node (lf 335907) (lf 99135754527527676485877768) (lf 1666395641519816754) (lf 95667175669776)) (node (lf 97318524477583) (lf 114912656949392) (lf 1056889) (lf 11677491246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 50033483997203) (lf 3162371)) (node (node (lf 96216999387275) (lf 16107044950) (lf 96216999387275) (lf 96216999387275)) (lf 101717107957927) (lf 6241869909) (lf 3391803)) (node (lf 1269787) (lf 139101174472861) (lf 132506789404873) (lf 3309923)) (node (lf 30239321546759) (lf 14564335817) (lf 134156727894226) (lf 9664315408))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 7852466261) (lf 3211535)) (node (node (lf 7674566190327676371080) (lf 16912449637) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524816023593) (lf 6241853473) (lf 3522881)) (node (lf 1286173) (lf 96718788228421268288176160) (lf 129758144315562) (lf 3178861)) (node (lf 3825541159) (lf 13691871370) (lf 139104664576213) (lf 548888))) (node (node (node (lf 5033287691) (lf 12885540928) (lf 5033287691) (lf 5033287691)) (lf 11289920815357025861650) (lf 47834326425623) (lf 3195173)) (node (lf 12013723795) (lf 11584834534455804051482) (lf 16242229475) (lf 3359055)) (node (lf 1319067) (lf 1679561) (lf 132507057873101) (lf 3277173)) (node (lf 129205167055019) (lf 14027432077) (lf 136904835801273) (lf 10469531676))) (node (node (node (lf 24740957921293) (lf 16241279043) (lf 24740957921293) (lf 24740957921293)) (lf 2007225) (lf 8120901705) (lf 3457327)) (node (lf 47830433718279) (lf 33539064438813) (lf 127558852591782) (lf 3359067)) (node (lf 4362346521) (lf 13423403142) (lf 132506789224625) (lf 3506557)) (node (lf 26941189349391) (lf 7583965263) (lf 139104597409980) (lf 704547)))) (node (node (node (node (lf 9799024774) (lf 136351119769646) (lf 9799024774) (lf 9799024774)) (lf 35737416622121) (lf 63228026183699) (lf 3260675)) (node (node (lf 11745222795) (lf 827482) (lf 11745222795) (lf 11745222795)) (lf 101167352135846) (lf 68725718605853) (lf 3522875)) (node (lf 50029725442059) (lf 4362592303) (lf 136355080093896) (lf 3424615)) (node (lf 56628003266567) (lf 14564270217) (lf 133605831098546) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 105564995960976) (lf 102762974726248130400632852) (lf 3522833)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 11511308769138242289688) (lf 1585317652275527712) (lf 3227973)) (node (lf 85837127537679366701088780) (lf 106115557105825) (lf 62129722712141) (lf 3285391)) (node (lf 7046897705) (lf 7315497035) (lf 16980582645) (lf 827416))) (node (node (node (lf 10403029131) (lf 126456722931776) (lf 10403029131) (lf 10403029131)) (lf 12550824083) (lf 1540279456911376406) (lf 3326245)) (node (lf 14161436819) (lf 103916399648923) (lf 893029) (lf 3490127)) (node (lf 1269911) (lf 1630279) (lf 138554371817676) (lf 3375481)) (node (lf 128655344124075) (lf 44535523139599) (lf 136904768684216) (lf 10469810204))) (node (node (node (lf 112159850864778) (lf 737358) (lf 112159850864778) (lf 112159850864778)) (lf 1098981675520901268) (lf 136354006204616) (lf 3244337)) (node (lf 10256632912558071889926) (lf 68723839311901) (lf 62129454243913) (lf 3490139)) (node (lf 12953329809) (lf 7047028807) (lf 132506722107568) (lf 3441023)) (node (lf 11142112670088899674150) (lf 5436448785) (lf 1056831) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 62126769446957) (lf 133604958691475) (lf 3350935)) (node (node (lf 44532435656719) (lf 16241279066) (lf 44532435656719) (lf 44532435656719)) (lf 1515577) (lf 6241755165) (lf 3277119)) (node (lf 10404224881745549475850) (lf 11732417495893935570990) (lf 1630362445917470794) (lf 3211625)) (node (lf 100617059360903) (lf 58829174317131) (lf 68727329415253) (lf 136349106503696))) (node (node (node (lf 40133852274697) (lf 12483076154) (lf 40133852274697) (lf 40133852274697)) (lf 131954281685136) (lf 14295916693) (lf 3522841)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 16711688377) (lf 12987084339227268874272) (lf 3162439)) (node (lf 121506572230797) (lf 106115221553312) (lf 59930564993069) (lf 3457393)) (node (lf 58827026571307) (lf 7315628109) (lf 66527500640313) (lf 16241279000))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 48934106603545) (lf 3326247)) (node (lf 46731190542357) (lf 103366643826858) (lf 1612345848116297798) (lf 3424597)) (node (lf 1318945) (lf 56630687948871) (lf 62129454063665) (lf 3506553)) (node (lf 4094009387) (lf 1504246261309063182) (lf 68727329235005) (lf 133051376877596))) (node (node (node (lf 43431850270731) (lf 16107044942) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796951) (lf 51133398278219) (lf 3326259)) (node (lf 100065692762246) (lf 12953559227) (lf 57731273269289) (lf 3375457)) (node (lf 352291) (lf 7047159881) (lf 64329148555315) (lf 9663873040)) (node (lf 11142112669538808283150) (lf 132505178579089) (lf 1056893) (lf 100067235512366)))) (node (node (node (node (lf 4765048839) (lf 12214640694) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 5973385299) (lf 3547567)) (node (node (lf 114910844559501) (lf 15704342629) (lf 114910844559501) (lf 114910844559501)) (lf 31339772715033) (lf 139103053652125) (lf 3408193)) (node (lf 102814874558611) (lf 35738222010401) (lf 130307900334283) (lf 3391851)) (node (lf 100067236438150) (lf 50033081278475) (lf 13724936103172250566740) (lf 11677319192))) (node (node (node (lf 13422952585) (lf 133053390143546) (lf 13422952585) (lf 13422952585)) (lf 63225610002451) (lf 16443482325) (lf 3391773)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 8117414157133615939724) (lf 680003) (lf 110016382146554406048989228) (lf 3359091)) (node (lf 58827831861259) (lf 14832738507) (lf 13872528070709319761976) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 737347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466517) (lf 48934106505241) (lf 3326251)) (node (lf 1237015) (lf 1548349) (lf 128108608643239) (lf 3473751)) (node (lf 2214830097) (lf 98530627489893313900199942) (lf 13577380161131920359472) (lf 3391869)) (node (lf 7315267629) (lf 5436465229) (lf 14020102025498287898684) (lf 12214255651))) (node (node (node (lf 43433863536647) (lf 737366) (lf 43433863536647) (lf 43433863536647)) (lf 11437260579666835947542) (lf 1558296054712647706) (lf 3522871)) (node (lf 84628054144109948558278664) (lf 16980091067) (lf 108807456308923179341512744) (lf 3490145)) (node (lf 1315106069726691362) (lf 14027399367) (lf 1666395641519685682) (lf 100065222246416)) (node (lf 96218744414351) (lf 1728595) (lf 8658034753) (lf 11677581358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea463c4cf0a81 0x1e0a464c2150442 0x2326464877d0426 0x135a465c3e707a9) (w 0x1362466c33b0682 0xd32467c17502f6 0x1dac38548d1870e 0x23563aa866491a7)) (q (w 0x1dac34e48d78e1e 0x1a9e30f86a691b3 0x1a8446dc7550ea5 0x237619485bb0d43) (w 0x237e3a987550e69 0x130c27048e18abe 0x23963b5866091c7 0x239e187830d0fed))) (q (q (w 0x1d4c474c7550df5 0x16f4476c4b511d7 0x23c627685b891df 0x23ce31087690be1) (w 0x1bda47ac2a90b79 0x1dac3b448f78ed6 0x23ee2f886f711f3 0x234c3a748fd896a)) (q (w 0x13b447884d711ff 0x1a163b586849203 0x240e45583f50f1d 0x1c42482c1690969) (w 0x242626e89078c36 0x17c447cc8f90e9d 0x16ea486c8f11217 0x2364330490f8e9e)))) (q (q (q (w 0x244623587aa8cc3 0x1da4489c76b0e61 0x245e2f8855f122b 0x1ca248cc61d0ead) (w 0x1504324891b8e9a 0x246c357491d82fe 0x18b248dc3450a82 0x71c103462d8e02)) (q (w 0x24860c681ee923f 0xb5a470c8e111e1 0x84c194492384aa 0x225424687d4924b) (w 0x24a63b985f0924f 0x12d2495c0df0521 0x1fea496c3f502ca 0xc34409492f8626))) (q (q (w 0x6ec0f949318616 0xc3c18587f89267 0x24de22d8910926b 0x157a49cc157096a) (w 0xca425a893b8b6e 0x24f634e86f70e62 0x19c249fc259001d 0xa7413e46718eb2)) (q (w 0x250e010803c9283 0x25162ac89130e15 0x251e10180570a4d 0xb144a4c6850d39) (w 0x15142b4494b864a 0x253e2d0858a929b 0x254642c82f91085 0x254418383011059))))) (q (q (q (q (w 0x1d7c3b086f892a3 0x255618082d892a7 0x255e3fb808f001d 0x1bfa4acc30b064d) (w 0x2576352895b8e02 0x1ce4366495f8966 0x1b3e38086ce92c3 0x1a7a4b1c6190cf5)) (q (w 0x1b9a4b2c75f0ec2 0x25a637b89678ed6 0x1a1a4b5c61d0d19 0x25ac377496d8ec2) (w 0x25be4b3875c92d7 0x3a4b8c95f064d 0x1ad24b9c1190236 0x25d632783450c2e))) (q (q (w 0x199a4bbc76f0be1 0x1a8c0fa89798c36 0x19e63b5867892f7 0x16f248cc9190b79) (w 0x19e434e497d8d42 0x187630e867c92ff 0x1b624c0c7550db9 0x26163a789838ed6)) (q (w 0x17c433387390ee1 0x19aa4c3c1f50ccf 0x2464370466b8c3e 0x26264c086ca9233) (w 0x212440d829d1115 0x26360cc82949317 0x206c4c7c45b1051 0x264e4c186f69323)))) (q (q (q (w 0x212a4cac7610ebd 0x1b624cbc3ff08fe 0xbdc419499991b2 0x91c30886729337) (w 0x1aac1a246118c96 0x5fc30b864e933b 0x193e36c844e8c2f 0xb624cfc5a10b99)) (q (w 0x16416b49a185f6 0x257419349a385b2 0x269e04787fe934b 0x26a60928123001d) (w 0x20624d5c3150ff5 0x149a4d6c847061a 0x8a419849af838e 0x26ce11487b49363))) (q (q (w 0x14924dac5a10b11 0x25ec19349b78986 0x26e63b586c692f7 0x26f61ec89bb8dee) (w 0x1b6c374c7610dd1 0x22fa4e0c47f137f 0x136a4e1c8b10a0a 0x8a445f49c58e1e)) (q (w 0x16842e449c79022 0x271630c89c49393 0x272e44385051105 0x273630285fd10ad) (w 0x1b7a4e7c5fd1051 0x274622784db120e 0xa3a46ac8d50cf5 0x1d5436549d384ba)))))) (q (q (q (q (q (w 0x274e0cc89d293ab 0x81a4ebc19909cd 0x102c44849d98332 0xb8c3ed49db915a) (w 0x23643b449dd85ca 0x204246cc5f1064e 0x136a4efc7bf05de 0x17f445749e189da)) (q (w 0x27960e2820293c7 0x15b42b583890a1d 0x27a6380877293cf 0x27ae30085fd1179) (w 0x15ba4f6c2530521 0x1cda4f7c387071a 0x116c407461b8c36 0xf142a847379002))) (q (q (w 0x1c763b5871c93e3 0xca24f9c8df0b7d 0x1d543a149f58422 0x14402a80a48e87) (w 0x27e63b5873e93ef 0x25962ee89650649 0x1d8a4fdc74f0b7d 0x27f63a985dd0c32)) (q (w 0x27fe12d826305b1 0x1eaa500c9950ea1 0x74416e4a0382ce 0x281e3ac8606940b) (w 0x28260bf80070c8a 0x16ea0dbc1b7037a 0x16542de4a0b89d6 0x283e23585bc941b)))) (q (q (q (w 0x15f2508c7610e81 0x1cfe11c86210e7e 0x13743a087610e19 0xa6c3d54a138b02) (w 0x18243038006942b 0x1826079800e8c0f 0x26543994a1781ea 0x286e2c9857e9433)) (q (w 0x1a1c50ec7610cc5 0xa6c14e87b8943f 0x25264a482c89443 0x288e42081bb101d) (w 0x28963fb829d0ff5 0x1a3a513c16d0665 0x164c2ee461f8c3e 0x283e1518a0e8d1f))) (q (q (w 0x14a2514c18d09b9 0x14a202dc05900b6 0x16fa02bc05500ae 0x13b44fd4a2b91d6) (w 0x28be2a28524945b 0x17a2489c9130d8d 0x157a518c59105be 0x27cc2af4a3387ea)) (q (w 0x28d62a285e493e7 0x9fa51bc2a30f55 0x28743a04a3992fe 0x12142c885e88e83) (w 0x28f639c87209477 0x28fe2f5826b0bc9 0x146a520c23d058d 0x1d8438f4a438376))))) (q (q (q (q (w 0x291e29585ea948b 0x187c1624a4985be 0x293628385689497 0x1c7a272c18109c9) (w 0x19ec13e471f943a 0x14ac2b446198c32 0x1b463ac86d08cf7 0x13ac26b4a1d8d56)) (q (w 0x29462c9887c949f 0x16fa529c2090409 0xbec2f44a5589d6 0x29662d685e894af) (w 0x232440582110f25 0x296e29685de9193 0x215a52ec9830e61 0x14b42ae4a5f8546))) (q (q (w 0x298e3aa870e94c3 0x15a2532c4390699 0x23540f74a678a1e 0x29a61c0834c91ab) (w 0x29ae2e482670b9d 0x16f2536c52d10a5 0x173a537c59308c2 0x14342e44a7189d6)) (q (w 0x29d60e4820694e7 0xcd253bca3d0a35 0x157a53cc33704c6 0x1d742ef4a7b8e6a) (w 0x281c35546218c42 0xcc355c345000e 0x40c06b80d5006e 0x2822503c1590202)))) (q (q (q (w 0x95414a4a7d8476 0x2a0612a82dc94ff 0x17924bac97502fd 0x16842f24a838876) (w 0x21fc08887ca950b 0x235646a8284950f 0x2a262fb860510b1 0x12c2545c38106cd)) (q (w 0xfd425a49a5934a 0x2a3e380873a951b 0x2042548c43f0b0d 0x18440bf4a938bd2) (w 0x2a5612a858e8c23 0x16f254bc24b0521 0x164c47cc5f111f2 0x2a6e47d84b09533))) (q (q (w 0x11f454ec6e90ed9 0x17dc2458a9f8be2 0xd415581029543 0xe541cf86aa9547) (w 0xe241bf84e6954b 0x2aa613185cc954f 0x2aae2fc82ef0649 0x25f62ff897d0649)) (q (w 0x188623e86210dcd 0x2ab640e840b1035 0xf5c557c9bb0959 0xe1401e4ab187ce) (w 0x14142b740238046 0x113c4c984b4870b 0x103420086aa9567 0x2ade275856e956b))))))) (q (q (q (q (q (q (w 0xaa419485bf0412 0x1c8439c86ec9573 0xe74390c51d08fa 0x98413582d69577) (w 0x11ac47685be957b 0x120255fc4ed11db 0x25a42584ac18916 0x1c043a24ac388fe)) (q (w 0x1afa562c6ef0af6 0x1c1d286150d36 0x1afe54786fe874b 0x2a3e27783f10ab1) (w 0x161c563c2610b1d 0x2b2e12685889593 0x130c566c5ab0b0d 0x2b4611c858a959f))) (q (q (w 0xcdc11683050aa1 0x26ec1ea4ad38666 0x1b8256bc4b515ab 0xfea30ec27f0c3a) (w 0x2b6605280a70aca 0x177c3fc82df05b5 0x9fc40883110916 0x202c29082390a8a)) (q (w 0x164427685870b16 0x1d7433e8a0f0b7e 0x1b843b587010e9e 0x1184074844f0db2) (w 0x1e7c151880106ae 0x1fdc56788070a56 0x2b762a2881095b7 0x1ffa56fc48b1021)))) (q (q (q (w 0x173256dc80315b6 0x96c2e54ae184b6 0x135c572c4eb15c7 0x113c37087010e26) (w 0x2ba6074879e95cf 0x20041ab8ae795ce 0x162c25c8ae108a6 0x201c3fb85a30b0e)) (q (w 0x2b7656e880a95d7 0x12c2576c5fb0be6 0x2b6a474c6dd11d2 0x1ffc575880f15da) (w 0x17dc56e4adb959e 0xf9c2ac4aef8c02 0x2b842298ae695e3 0x1fdc40385a30b16))) (q (q (w 0x2bce2468a9a95cf 0x2bd60ae811b0f7d 0x26a43fc83110be1 0x113c37087010ee6) (w 0x2b9c400873715d2 0x12e43fb880106ae 0x1ffc56d80590a52 0x2b9a3b9cacf100e)) (q (w 0x2bb4407880106ae 0x14a425c87ff0ee6 0x2b3c4038adb00b2 0x2b6e0e58a808ee7) (w 0x12c2573c3e30969 0x2bd43cf4af788d6 0x12d41f3880a95f3 0x1dac40886f70a8a))))) (q (q (q (q (w 0x17c454d87690916 0xf8c0738ab495f7 0x12d422784490912 0x1ce437b86df0962) (w 0x135c38587110ed6 0x1fec15a85cb09d6 0x1f743fe8afb126a 0x2b62388c357100a)) (q (w 0x1df43df808500d6 0x1c440ab816502ba 0x114c3cf803d1006 0x161c2c584b915c2) (w 0x201c020834b0b46 0x2b3c3ff8adb1002 0x5bc0aa4afd8ee6 0x13cc26b4aff810a))) (q (q (w 0x1bd438384c1154a 0x39c07180070c26 0x1c04389879f06ae 0xfa425a8ad70dfe) (w 0x1ff406f8aff0efa 0xd5c02088050fba 0x151456f84b09603 0xf9c3b5880b0dee)) (q (w 0x2c042278ab30db2 0x144c57d89350ff6 0x2b7e40087ff06ae 0x200a580c4851535) (w 0x203c20e873715be 0xfa43be4adf8ae6 0x554039808507b2 0x1b74366844f01be)))) (q (q (q (w 0x1dbc3b887550e72 0x1df40b2879e9607 0xf456c4aff95fe 0x5743be87bf00d6) (w 0x2bfc0a9879f02ca 0x2c0c2f889350ff6 0x201c40087ff06ae 0x54e1a5873702ae)) (q (w 0x2b6638384c109ad 0x2b6c57e815315bd 0x54e3b98acf100e 0x1e7c57a87111005) (w 0x162c570825508a6 0x2b3c40380410b46 0x6c2798aa495b7 0x137426b844f0902))) (q (q (w 0x1dac38986d90dce 0x1bfc37b840d0e02 0x1efc24684b11586 0x1ff439b811b1006) (w 0xd5c08388050fba 0x1b9e40788010ffe 0x64c30986f50ca9 0x137426b80070352)) (q (w 0x12e420e86e68cab 0x2b3c40380590a52 0x12e43ff8adb15f2 0x20040a980590a52) (w 0x2b320a9caef0ee6 0x1b820a9c1530a3e 0x113c28fc5f113d2 0x3a43ff86e786ae)))))) (q (q (q (q (q (w 0x1fe422983110f3e 0x130c49f8ae1100e 0x168c2c3858b1002 0x148416e477382a6) (w 0x200a4f4c93f0b1e 0xf8c5524acd95f6 0x55403983d907b6 0x1b3422780df01da)) (q (w 0x1dc43aa87390dba 0x200c18885f10ede 0x1ff439b8acd02ae 0x200420e88050fba) (w 0x1ffc1ab87ff0622 0x3c05789e90ff2 0x17c24f4c801100e 0x1d841888acd8eda))) (q (q (w 0x17644d4875f0ff2 0x126454d4adb8916 0x204456d880295bf 0x32c2c585910b4e) (w 0x54c007852b13d2 0x24fc0e647738ee6 0xa3a4f4c58f0a52 0x1d442de82970342)) (q (w 0x122c2ec875f0ec2 0x204440787371006 0x162c2c885a30b4e 0x2bbc3b987f704ae) (w 0x3c29589e90986 0x54c1a583a702a6 0x204418087be82a7 0x193a3b9c48b091a)))) (q (q (q (w 0x1dcc549464f8ed6 0x5bc05649e98916 0x1df401380210ac6 0xfa414985cb1016) (w 0x2b5c15a83dd07ce 0x1c4449a839f0ff6 0x2450b835715f6 0x1fec15a8ad28e23)) (q (w 0x55c0b281670efa 0x1ffc38888009527 0x162c12a8a931006 0x1ffc57585870972) (w 0x162c57084530f3e 0x201c0a9834b0b46 0x1c462458a9a82a7 0x1e7a4f4c48513d1))) (q (q (w 0x1d843b64a9388d6 0x17643b6c5f10ebe 0x1ad635a834495a7 0x12c422780fb0f3d) (w 0x1d4437c86db0b7a 0x122c2ec875f0ec2 0x169e2c885a71022 0x12d424583e715b9)) (q (w 0x12a424047518962 0x9342c54adb87aa 0x14ac40185a715bb 0x1fdc3ff880106ae) (w 0x137413d844e95d7 0x1c043b587130db2 0x1e7a57ac6ff0dee 0x55c19987fb02ce))))) (q (q (q (q (w 0x96c188825d15f6 0x169c2c582510ff2 0x20041ab852b1006 0x203c39b8aeb0ffe) (w 0x2b3c577880702a6 0x169e4a284d682a7 0x25163b488f70959 0x169a567c45d0f3d)) (q (w 0x1b822d3c4ed07ce 0xf741ea46e18e02 0xb2c30f877495d7 0x237c2ac4aef8be2) (w 0x201c40584ed11e2 0x19fe354867e91bf 0x2be62f8827f0eea 0x24d457dc1671535))) (q (q (w 0x2bfe567880095fb 0x237e40583e711bd 0x1564581c6bf0959 0x2c1e14b8336960b) (w 0x1ce43b8c7710be1 0x1c043b385de9613 0x19fc1424b0b8dfe 0x2c3e2fb8810961b)) (q (w 0x55c10480ab0ef9 0xa4a04ac073012a 0x161a588c02f005a 0x2b945824b1384c2) (w 0x2b964058a7308a6 0x203c27687371609 0x16143ff83e715ca 0x201c40585f51626)))) (q (q (q (w 0x151c29588110916 0x2b960a9834d0a92 0x156427685a5101d 0x1d8439987ff07ce) (w 0x162c2c885d90ebe 0x17d4295848b15ca 0x20442a388071016 0x54e0a9834d0a92)) (q (w 0xa3c148802b0341 0x54e0a988028e67 0x54c3afc4c31591 0x2b9622984ac82a7) (w 0x1122589c9690965 0xf9c1ab855914ba 0x4f43df4a5d8c02 0x55c16f81070252))) (q (q (w 0x1bac3a885df08fe 0x1dac3aa86f70eba 0xd5c22486d90dba 0x2541ec41298ffe) (w 0x1cc436584b50aba 0x1b743b587550dee 0x2b3c1f384490db2 0x17c204ac7ff06ae)) (q (w 0xf2c04a4751922a 0x54c1ff852b078a 0x20044058601100e 0x1acc37a8748812b) (w 0x1ffa48ac3450b3a 0x203c39b84ed14ba 0xd34218843514e6 0xffc2958801012a)))))))) (q (q (q (q (q (q (q (w 0x256405880702a6 0x2bf252ec4ed09ad 0x1fec290845d05ae 0x98c15b85890f3e) (w 0x10d421885cd15c2 0x1514408848b1002 0x2542a3834d1006 0x26042264afd82a6)) (q (w 0x1cdc0944b158df6 0xffc295848b15fa 0x20444018433086e 0x151c1a688010a8a) (w 0x4a64038153012a 0x1fec21bc2b70b99 0x4a457685f9101e 0x20441a68431086a))) (q (q (w 0x54c04a85450a8e 0x4a60648290812b 0x2b2a57ec1cd0a51 0x2aa42f44acb8b4a) (w 0xd342188433162f 0xd1258cc5490b42 0xf9c3ff46af8d5e 0x154258ec4ad1637)) (q (w 0x1624067841b0696 0x2c6404a84c30b4a 0x1bdc2564b1f82a6 0x138c01783669643) (w 0x1382592c4e11647 0x13ac2ac4b278a22 0x1cc43ff8b2507ce 0x1cdc22486d90ed6)))) (q (q (q (w 0x54c1ff852b1002 0x2c7c593834f1016 0x2b3258fc0950986 0xb24343c6870ec2) (w 0x2ca628285c8964f 0x13a2595c3a715f9 0x2cac0048367033e 0x1624261824d04a2)) (q (w 0x2c7c2a3834d086a 0x25604a84c302a6 0x2bb44078b19161d 0x149a04ac153012a) (w 0x1df20a9c1b30726 0x1bdc2594aed82d2 0x2b6637a8ad8961f 0x1c55a861309de))) (q (q (w 0x113c1cf840d002a 0x1b6446583d90892 0x1c043b587130d8e 0xd5c25686ff0dee) (w 0x2c7e5678b1987ce 0x2b72595c5910bb9 0x2c643ff4add8b4a 0x1ff42458b1e965b)) (q (w 0x202c40388050fba 0x15cc58fc7ff1002 0x18041a683a90a26 0x264c2564b2f9016) (w 0x2cbc4014b31889e 0x114c5968802965f 0x16845428a73090a 0x18044008b2f1022))))) (q (q (q (q (w 0x15cc40287dd0ffa 0xea440380950a26 0xd12596c80b069a 0x1bd41a98b2f8d66) (w 0x5fc25c864d09ae 0x16442cc81ab0b0e 0x1cec47885bf0abe 0x1bfc38087570e26)) (q (w 0x17ec58284ad0a76 0x161a599c3e709da 0x77c53d4b358972 0x1c9c3a985410eaa) (w 0x16443ac85b911be 0x12e426085870e0a 0x15cc40287dd0ffa 0x201c27685fb0a26))) (q (q (w 0x17922a0c80b07ce 0x1dac37b84ad090a 0x135c480870b0b22 0xf9c40384ed0bf6) (w 0xd5c2a087539016 0x77c48d45418ffe 0x246e47585b891bf 0x1ff42458b330ffd)) (q (w 0xea440388050fba 0x15044084a7b901e 0xea4403873714f6 0x2cb4400880f1016) (w 0x15064018095069a 0x140a53dc3f70ad9 0x6a626b84dd0352 0x179a4a2c9450be1)))) (q (q (q (w 0x16842c58b2d84ba 0xf5c4dd84b2966f 0x13ac56c86b29673 0xf8c2008569068a) (w 0x1c3c256844907ba 0x1dac3aa86f70dba 0x1ace1ab87690ede 0x161c3fb85c30525)) (q (w 0x12e40c080df04f6 0x1b6426b84db089e 0x1bdc380876b0e26 0x239a13dc4eb0dfe) (w 0x1df411687fb15ba 0x15b413d84ad07d2 0x29aa36ec3570ad2 0xf74256827b08e2))) (q (q (w 0x1ff435985f10dba 0x144c2b988050fba 0x204424585f70752 0xd5c04a834d166e) (w 0x1ffc4008acf1002 0x2a92359c541100e 0x13cc00d840d0802 0x135c26e83d50892)) (q (w 0x1dac38986c70db2 0x2cc437f86f70e02 0x1b1e1ab85fd095a 0x2acc14b892b1449) (w 0x1fec49a816912fa 0xc1c2c8858505be 0x1efc2f285eb0602 0x1b1c245848d1022)))))) (q (q (q (q (q (w 0x17f4400873706ae 0x1ffc291877d0972 0xf741de83c307ee 0x1ff4359880f14ce) (w 0x201c04a88050fba 0xd122a0c541069a 0x26f425a46b3943a 0x15062a088028db3)) (q (w 0x232a377c7010ddd 0xd5c1f38395155e 0x29cc22987ff163e 0x168c40385731016) (w 0x2b9237fc48b1002 0x13ac2b485c907ba 0x1d5437b870f09ae 0x1da63b4876f0ed6))) (q (q (w 0xf74256827b15c5 0x1ffc1ab858b0dba 0xd5c3b485f1159e 0x201c2c384b90ffe) (w 0x2b54256427b8916 0x144c13d86fe8dbb 0x20042a085a3012a 0x1bfe596881084f7)) (q (w 0x168c2c5809504f6 0x17dc37f427b8a82 0x200a2d1c5a30b16 0x150404a85a304f6) (w 0x168e29c8b0484f7 0x239a37fc3110ff1 0xe9a3b4c93504aa 0x1dbe292852300ba)))) (q (q (q (w 0x168a343c687058d 0x168e2768b3307ce 0x168c2d385d51201 0x275438745a386ae) (w 0x168c3a988108b4f 0x20143ee87fd1016 0xd5c2c384b90bfa 0x179440845a3900e)) (q (w 0x1b1c2eac4850916 0x1b1e40287dd0ffa 0x200a385c8f70e15 0x168c53383dd0d8e) (w 0x203c40387ff0e6e 0x9ec2c384b91002 0x9ee2a085ab012a 0x1b322a0c8fb0965))) (q (q (w 0x2a7423f45a39612 0xbe416c45ab8be2 0x2ba43fb46c7823a 0x1c3e1ab83d48d9b) (w 0x16e23a9c3571195 0x203c592873709d6 0x9ee3af827a91ef 0xca247dc5050ad1)) (q (w 0xb243fc49018536 0x26f615a85cc92fb 0x70a464c3191191 0x17ec47841c382ee) (w 0x13fe26684fe91e3 0xd8a2cec4d10b39 0x133428043638676 0x140e26685028a03))))) (q (q (q (q (w 0x166a2cfc4d10b3d 0x5e4123459b89a2 0x9160bc8244848f 0x64a121c1790485) (w 0x133c2a1419382ea 0x14fe267853e8a87 0x104220ac33f0829 0xcfc2094411867e)) (q (w 0x7060bb81c08827 0xd820cac1750329 0xcec1af43618676 0x12fe0bd84be86bf) (w 0x130225ec17b0979 0x17f450744c182f6 0x283e0478a7493ab 0x2502496c6011259))) (q (q (w 0x28dc4454941861a 0x28963008a8c943b 0x2ac24e9c32d13a5 0xcf41d24a738c02) (w 0x6de0bb81b6874b 0x269253ac33d1549 0xcfc55a49a58c0a 0x2a763008b04951b)) (q (w 0x24f2552c5fd157d 0x184c003493d8bfe 0x185630a80068c27 0x1a305c60b000d) (w 0x183c003460d8c1a 0x136312804c800f 0x5fa307c64502fd 0x19240bf46258c8e)))) (q (q (q (w 0x191e325817e8c8b 0xc5a0bfc64d02fd 0x1a5418b46498d2e 0x193634c83168c97) (w 0xd1218bc693062d 0x1ac41a246938d5a 0xdf635e837c868b 0xeea34ac6c50775)) (q (w 0x1b0c1dd46978d82 0x1a6636a842e8777 0x17c2217c6d7085d 0x1d8431f45f18eea) (w 0x1a5e3b086968c7f 0xdf234cc7610d31 0x1d54217437d8eaa 0x1a5639c8694885f))) (q (q (w 0x1902026c76b0099 0x1aa431746418e02 0x18de35486368c5f 0x1c12321c6a90c85) (w 0x1d6435b46a98eb2 0x18c63ac86308d5b 0x1962328c7590ca1 0x1d6418b46598eb2)) (q (w 0x182e3ad860a862f 0x1a4a312c75b0c49 0x1d3430646938eb6 0x19163a686448c1b) (w 0x1a357c74d0d5d 0x1cbc32340078e5e 0xd1639783448c8f 0x1b4a31ac6f50c69))))))) (q (q (q (q (q (q (w 0x1bd430946b18dea 0x1ade37a8b2e8c27 0x18a2311c69b0c45 0x1a6c31d46298d36) (w 0x195e34d86568c77 0x19da32fc69b0cbd 0x1a6c30a46778d36 0x12fe1a084be8c2b)) (q (w 0x130225ec3410979 0x132c25f44c18682 0x12f626584bc897f 0x24e2260c4cb0981) (w 0x17dc388469b8bfa 0x1b0608389968d7b 0x1b22361c39d0e1d 0x153c53346c58dd2))) (q (q (w 0x106c06785888da7 0xb8c19246d58b0e 0x1bd63748acc8daf 0x25d2380c39d153d) (w 0x13d44ba470586e6 0x1640e8470f89e6 0x1cbe479869c8e23 0x19d239cc7510ab9)) (q (w 0x2614226474d8c26 0x10c54647518b7a 0x1d662198a908eab 0x10d62c484350b1d) (w 0x15a23adc1130381 0x28f43b847618a9e 0x19743ad86068ed7 0x7641db86b7133a)))) (q (q (q (w 0x120c022835906a2 0xf5428b851d08fa 0x258451e86ef07ae 0x1ff440287711252) (w 0xb623adc39d0fba 0xbb430b4775823a 0x177c4b7848085db 0x24e6175848f0222)) (q (w 0x265e1ac83510d55 0x106a533c72f0651 0x12e42c74a918192 0x2ac630a8708955f) (w 0x1a842df4ab5897e 0x15a410484eb0652 0xffc2c546a18ada 0x2abe1ff8aae957f))) (q (q (w 0xa4256ac6f50901 0x2b8e12b8ad981e6 0x2b962e584df051d 0x1ce2574c2fb0bd5) (w 0xd6c1ec4b058a5a 0x1b1423e435b80f2 0x2c7e35383249613 0x2cb623f89bf0899)) (q (w 0xcca3a8c0e90ea1 0xe743104b2f852e 0x1bbc38946218a5a 0xe741ab84d708fa) (w 0x2cce39783248e27 0xcc2583c209160d 0x3a42264b37852e 0x2cf6013800e9677))))) (q (q (q (q (w 0x1d42495c2391255 0x27f42de47518546 0x164c24782ef13fb 0x2d061a88a74967f) (w 0x1c625a1c5910af5 0x15143b74b458d6e 0xc9451885bc968f 0x1b8c4c186a70e9e)) (q (w 0x14fc35b872a9693 0x189438b84fe8a7f 0x2ac655884bc9697 0x112428b8a3d0dbd) (w 0x102c1ce83570976 0x14ec29c8974969b 0x2d462968558969f 0x17925a9c40b1001))) (q (q (w 0x2c925aac5ad0a9a 0x16442e64b578a0a 0x17aa5acc5dd052e 0x2b1423e4b5b84d6) (w 0xd640228a8c958b 0x1d6c28e88cb07ae 0xf9c3ee8805073a 0x24a43678acd148a)) (q (w 0x2d761df85228eb7 0x8241fb8aed12b1 0x265a576c56b0ad2 0xffc16384490226) (w 0x12e421a85870472 0x146c28b834d037e 0x14ac2a587f905be 0x10ac2ea89e90bd2)))) (q (q (q (w 0x1ff440284850912 0x17561ce85910fba 0x147428b81d90a85 0x1abc25c872913d3) (w 0x10041f183df0b0e 0x175423e84ad07fe 0x26043748a4512b6 0x25dc56689290c3e)) (q (w 0x1ff4402839d0be2 0x17562c885531022 0x1a943be895b1209 0x24162b48aed07ee) (w 0x104a576c1611349 0x1dcc2f546b38d66 0x2cc30a4773890a 0xe7428d84830092))) (q (q (w 0x11f41e684ac96bf 0x2604374895b0892 0x2d864bb8acd1252 0x232c1b1c01906c5) (w 0x25125b1c3e707ae 0x6bc27f4b6587ce 0x12ec2ba88f90b72 0x1ca44f4897711b6)) (q (w 0x101434986af0e2e 0x2b34522839d0e02 0x1ca62058b6089ff 0x10c00c86150d75) (w 0x232c1eb8b63081e 0x1aee1f3847d0902 0x27a624e849f0699 0x11f25b1c3ff08f9)))))) (q (q (q (q (q (w 0xffc5b3c5230726 0x1cb25b4c27b0986 0xe7456b4b6b8c2e 0x2dbe5a9870096db) (w 0x16443df83090bcd 0x13ac3fd85b902c2 0x1df42b68569045a 0x236c25683dd07d2)) (q (w 0x24a44bb8a9b12b6 0x10e45414b719022 0x291459a85169507 0x13fa59ac39d159a) (w 0x13fe25683e307be 0x16ea5b9c1670649 0x5fc27d855f0356 0x176429d85390d6e))) (q (q (w 0x265430d846708c6 0x2b343b88b6511b6 0x2dd61f3859312ee 0x2dd25bbc52d0bb1) (w 0x2a4c5b24b758916 0x85c4ba4b79901e 0x15642ae84fb09f2 0x12243b8861b07ce)) (q (w 0x2a4c25a4b7b890e 0xc1c19a4a9382ae 0x2dec10487fb16fb 0x186c51f852b0aba) (w 0x24a44ad8a930ee2 0x12343df848507ce 0x203c5ba881116f2 0x2a4e40287fd0fba)))) (q (q (q (w 0x2dc25bac1a502fd 0x19ea5b8c8110a8a 0x16e42ec8b7989d6 0x25dc46d8b710b26) (w 0x12b41ee8acd132a 0x5fa5b8c92912b6 0x16e42ec81af0a6a 0x10142c98a990d6e)) (q (w 0x2dc4404870109fe 0x1cdc25683e307be 0x2b344ad88db132a 0x1ff4402892912ee) (w 0x2a4c405880f0fba 0x13fe1168334880b 0x14ac2a28b5f1011 0x1ad451f87dd0ffa))) (q (q (w 0x1134224835906a2 0x1bbc52288010816 0x20144948acd0dc2 0x121c24484850ffa) (w 0x202c202848b1022 0x1dba202c7371526 0xe242b54a93868e 0xd8c1ea4b5f8ada)) (q (w 0x2a4c5b4436387ae 0x8b42b74a938986 0x120402183da96d3 0x137400d8a750c0e) (w 0x267438384c1089e 0x256c25683df0d6e 0x260453186e90d9e 0x10344bb8acd1252))))) (q (q (q (q (w 0x2dc61ab8b610802 0xda43af8b7b900e 0x1ff44028513012a 0xffc202880d0fba) (w 0x2dfe39b880116c2 0xd64227801507b5 0xf8c1ef8a8d1703 0x120428d84ad0092)) (q (w 0x1ba452286cf12b6 0x25dc56689291302 0x14ac5bf8809073a 0x20045b087dd100a) (w 0x130c4034b7f8e6e 0xd1c1b4876f16e2 0x1ff4402851304f6 0x2d841ff880d0fba))) (q (q (w 0x14741ab84be96e3 0x10c0248b8387b6 0x26743838b810c0e 0x12b41f183df0d6e) (w 0x2914367895b0902 0x2b3449489810dd2 0x2dc4404839d12ee 0x2d84206840116fe)) (q (w 0x1f743fe88051002 0x20225b8c737080a 0x130c2914b7f91c6 0x2e1e2ce85b8970b) (w 0x2e2622484771195 0x201c25f875b16fd 0x201435b8707101a 0x2e1c27583570ffa)))) (q (q (q (w 0xd3c1a883450e8e 0x260446d86cf1712 0x1ff440289771252 0x1d6e243848b0912) (w 0x1adc1b485d511ed 0x145c25c84bf0e0e 0x14ac2a28809073a 0x121c24487fd100a)) (q (w 0x201c406848b1022 0x1cdc400875b1016 0x236c407840516e2 0x17565668a4512ee) (w 0x175447bc3090bd5 0x204424687bf090a 0x20222eacb710916 0x2dfe29585450a36))) (q (q (w 0x17ac3b982df12f9 0xf8c546804516fe 0x11e45c083d507b6 0x2914367844908ee) (w 0x2b34494861f1302 0x17541ab85f112ee 0x2014400875b1016 0x1224242880f0fba)) (q (w 0x10145b8848b1022 0x16a42c444058e6e 0xec41d683d48bab 0x25f60c984dc8eb7) (w 0xf5402380150c29 0x2dc20a4b7187b2 0x90a20ac449089e 0x5743cf4b7f84ee))))))))) (q (q (q (q (q (q (q (q (w 0x1abc379849a970f 0x1abe1ff85868937 0xcda379c307144d 0x237a513c171045a) (w 0x237e2ac855f076e 0x10144014b8b89da 0x17744a984b0880b 0xc944ae84b0971b)) (q (w 0x2c7e58f8702971f 0x1efa5bbc59316ed 0xd1c2a84b87970e 0x138a5c8cb85012a) (w 0xb6a1c1c4e90706 0x2c542584b9385f6 0x2bb61718aec962b 0x1dba527ca4f1299))) (q (q (w 0x2e562618b85077e 0xb745cbc25d05b5 0xe1c1c6894c9733 0x48609082da9737) (w 0x2d8a5cec5550b75 0x2d8e5c8875f0726 0x11225cfc3570891 0x1c4416c4ba187fe)) (q (w 0x2e9635484be9747 0x2e9e1f085390ab1 0x25343b78507098d 0x9541474ba98a8a) (w 0x23e451883249757 0x2eb656784b49463 0x15025d7c2970649 0x2d142804bb187ce)))) (q (q (q (w 0x244e489855c9767 0x67a5dac2b50661 0x152c2f2402f805e 0x138c01784e0976f) (w 0xa5412d8292805f 0x2eee07a819d1773 0x2a6c14b84530b99 0xa5c2e54bbd864a)) (q (w 0x13841c08b24977f 0x10e41e188d09783 0x2f0e2858a6a91a3 0x25625e2c2e50649) (w 0xacc2e54bc785ca 0xbfc2f44bc98b5e 0xe245354bcb8b5e 0x183c32c81c0979b))) (q (q (w 0x25dc3a1857a979f 0x2034567872897a3 0x2b3e40188110916 0x11425e9c2530529) (w 0x202c1ac83e716e2 0x164405c8b2914ea 0x134c25e857b0b02 0x1c1c35a840b0fba)) (q (w 0x1ff440283950d6e 0x2f5e15985cc97ab 0xbf45ecc24905b1 0x2b3e567880097b7) (w 0x2d0a5eec5af1651 0x13ac38385c9097a 0x2e241a888df0d6e 0x12242438bad094e))))) (q (q (q (q (w 0x174c28987fd100a 0x202c1f3840b09a6 0x11545ea48df97ba 0x1ca423f847d08b2) (w 0x1b84377874311be 0x25dc37b87310d9e 0x101420588f31252 0x2b3c289880d1006)) (q (w 0x2d0e18485e891bf 0x2d0a46fc8df1001 0x2dc405a857f0b22 0x114425284590d6a) (w 0x201420583570892 0x122424287dd0ffa 0x200424687bf090e 0x24a437086cf159e))) (q (q (w 0x203440189770e86 0x25325d6c8df100e 0xf9c26d880b09d6 0x29d45b8801b07ba) (w 0x115405983950d6a 0x11fc23e845108b2 0x201420583570e52 0x1b8436787dd0ffa)) (q (w 0x25dc53189290dde 0x2eb4400880d1006 0x237e56788df100e 0x122c4048b6f1019) (w 0x2b3e46f88111006 0x121424688f70f7d 0x102c1b686ba91ef 0x14ac47b870116ca)))) (q (q (q (w 0x202c1f388cb0ab2 0x1f743fe84d30a0a 0x13ac567839d080a 0x1bbc36788f30e62) (w 0x200c46f88091252 0xd5c40046bb901a 0x1aec40384bb09ae 0x2024406897714c6)) (q (w 0x172235dc4eb11be 0x1aec2028acf0b5e 0x203439488008d77 0x200c24586bb08a6) (w 0x23de129800e91bf 0x2b3e25889690901 0x14ac3df83090bd9 0x2d942ac8485091a))) (q (q (w 0x23cc405873107ce 0x200c27585c10a0a 0x237c40886bb08a6 0x25344054b6f880a) (w 0x15ba5d6c3dd07ce 0xb45454bd587ba 0x20445b78bc89517 0x2f025eec40511be)) (q (w 0x41c0aa4bdf8992 0x55c03980df17c3 0x12d41eb844d0906 0x1bdc36786e10dde) (w 0x1fea5f1c8f31252 0xc1c1a687f9120a 0x17ac541877305be 0x12142298b9b0a8a)))))) (q (q (q (q (q (w 0x29d23b9c48d0f7e 0xd641a8890581d6 0x1b3c3708b89089a 0x1dcc405892917c6) (w 0x20042058729090e 0x200c3ee8805175a 0x204435d8453101a 0x2f743fb8b6f11be)) (q (w 0x1ca635d8b6f17be 0x20043b9c40b173d 0x1ca440389290dc2 0x1aec406880308a6) (w 0x147e28f87728d77 0x2f5a394c4c31781 0x2e5454248df8b4a 0x1efa04ac509012a))) (q (q (w 0x121424685e90612 0x2e5635f84b296df 0x11c25d6c52b0bcd 0x256c3914bdd8862) (w 0x2f8e1a5847097bf 0x95416c4be5868e 0xf8c1ef875497cf 0x12b45c08ac107b6)) (q (w 0x1b843778357073a 0x201c40486f70d9e 0x141413d88f31252 0x10143ee8805071a) (w 0xffc5b2880b0d76 0x114c245880116c2 0x1ca41b48b7a8eab 0x1ff4402851304f6)))) (q (q (q (w 0xffc35d85730fba 0x2e0a5bdc45316c2 0x1adc02480430e0e 0x2b041f183df151a) (w 0x1bbc52284ad1702 0x2b3437b86cf0dc2 0x20241ce88f31252 0x2d84200875516f6)) (q (w 0x1ff4402848b1002 0x114c35d85730fba 0x2d461f38b508eab 0x13141ab8ba10b0d) (w 0x9442c54b61900e 0x1d544014b838b4a 0x57454d47559022 0x12e448384d69743))) (q (q (w 0x33c22485890dbe 0xffc218841b06ae 0xe3404a827b100e 0x20042d0845309d6) (w 0x1b3c3708b88812b 0xd5c229892916f6 0x1d5404a8729100e 0x2e2640086bb080a)) (q (w 0x2e242428a351015 0x10142d0809516f6 0x200c40086bb0eaa 0x202c5b78b64812b) (w 0x10142d084530a0a 0x2cd25bdc6bb0eaa 0xffc1ee880b0cf6 0x114c38084ad16ca))))) (q (q (q (q (w 0x1aec3aa84050b42 0x25440488f30dee 0x10142d08b6f16f6 0x20045b086bb0eaa) (w 0x168422989290dc2 0x25435d8755080a 0x14ac54940959006 0xf9c5a885591012)) (q (w 0x24a440587310dde 0x1014275850511e6 0x1c0233dc48b0d76 0x1abe40484c50d5e) (w 0xc840ab83390ff5 0xf9c2af84b30412 0x160c5b3433985be 0x10122c1c27b07fe))) (q (q (w 0x1ada3aac6bb0b4a 0x11f422c8455072a 0x161c38383ff0892 0x12e42b985130982) (w 0x10c00b86aa966b 0x100420683e307be 0x1c043618ac107b6 0x1bbc367848b073a)) (q (w 0x160a5b0c3571252 0xce440545838a16 0x17642ee852b0b06 0x202459a85910b86) (w 0xd5c26b84db16c2 0x1d7437086ef14c6 0x25dc40386f70e62 0x13ac33d88f31252)))) (q (q (q (w 0x1aec3ee87fd100a 0x101219cc48b080a 0xce43aa80950b92 0xce640188111002) (w 0x1cc42ac82631759 0x13ac2e683e711e6 0x1aec04a85a10b92 0x1aba2c1c4050672)) (q (w 0x17242c1880b0a0a 0xce435d80950b42 0x98c2f3467b880a 0x200a3aac5450d5f) (w 0x160c40587550cf6 0x25419c85a10b9a 0x17a22c1c4050d76 0x160c242867b84c6))) (q (q (w 0x25419c85a10b9a 0x184a04ac4050d76 0x5b43df43398166 0x160e2a3834c880b) (w 0x15ea35dc5b10b99 0x16b41a647558b3e 0x1d5625e8754966b 0xd3259dc45d1675)) (q (w 0x57c2594b5596aa 0x1afc2ae4b6187ea 0x2dbe0af877c96cf 0x1134224801d06c1) (w 0x23ae47584b086c3 0x128a35cc6930d71 0x87430b4b7b8692 0x62426c4b89842e))))))) (q (q (q (q (q (q (w 0x15e413f4be989ea 0x2fb615a833297d7 0x2fbe35b87490b35 0xd325f8c29704f9) (w 0x2a0e2a28b9b1506 0xb725cdc16d0669 0x242c2df4bf384b2 0x25604a87fe9217)) (q (w 0x12d2339c6730485 0x14725fac5590d7e 0x246c25a41bf837e 0x2fde1f884f91237) (w 0x3fa5fcc6e10e89 0xf7447e4bfb8066 0x16fc2ab832897fb 0x256c46d869d096a))) (q (q (w 0x2ffe494897711e6 0x2894600c6bf0abd 0x102c2264c0387ea 0x301e2058448980b) (w 0x1d42604c93f05b1 0x28b2605c5930816 0x25ac1644a2d91e6 0x3036182833292d7)) (q (w 0x17a2607c5af0b99 0x304e1828c118b5e 0xd3418283c90bcd 0x305621c838d0b82) (w 0x178460bc2b70b95 0x1fec6098c150ad2 0x202c2fe880f0c0a 0x30562fb88110c02)))) (q (q (q (w 0x17ac2f4854b1669 0x174259ac50b060a 0x179a60cc2b70b5e 0x30761828c1b8b5e) (w 0x30742b182b70661 0x1fec60a8c19060a 0x202c2fe880f0c0a 0x30562fb88110c02)) (q (w 0x172a60cc3050bd5 0x152c1a682b70876 0xe1c4688b351832 0x17f440786050ff6) (w 0x17dc40886011016 0x10fc1a64c19982a 0x2cd418283c30bce 0xcc259ac3890ac2))) (q (q (w 0x159415b85d10bc6 0x305460c8b35183a 0x17f440786050ff6 0x17dc40886011016) (w 0xe7458486c28acb 0x2c262d485e88bc7 0x179259ac5a90bcd 0x1b3c3914c158ac2)) (q (w 0xd341e485689833 0x2562b28094983b 0x12c22b2c2090661 0x157a585c4991616) (w 0x12643ff83e71606 0xccc10483030f7e 0x13ac04a85ef066e 0x4445a98ac29607))))) (q (q (q (q (w 0x126417b85ef0ff2 0x824198816d0f7e 0x12d437e861b0abe 0x17bc1f38b0302ae) (w 0x20025a9c09509d6 0x2a4c4038c1f9632 0x1ff44028b53101a 0x2e9c37b89670fba)) (q (w 0x15642958b511012 0x186c0b687bf0932 0xf9c0ab84b50dfa 0x2c0c27585ef0ffe) (w 0x200c04a84530b8e 0x14422e3c8111016 0x28922e3c5c7071a 0x8ca549c3f516ce))) (q (q (w 0x9ac2e54b0382de 0x2e9e24c8b8c96a7 0x17bc0ab816d0f7e 0x2e32610c2df012a) (w 0x184a611c49902be 0x2b5c06a80e50742 0xdec1b781050206 0x1a434b4c258bde)) (q (w 0xe5e61286b5072e 0x1ca44038c1f1005 0x2c0c1994c1f8ffe 0x30965a983311607) (w 0x102c1408ad11019 0x139c59d818107fe 0x1bdc403867f1306 0x12b41a783570e06)))) (q (q (q (w 0x122c07483e71662 0x1e7c40188010ffe 0xa5c2e282b50fee 0x202c04a85ef184a) (w 0xa062e384531022 0x13ec2cc82f112e9 0x17642ef83ed07e2 0x186c4ca855d0ab6)) (q (w 0x126425886fd0df2 0x2a4c3be81710f7e 0x17bc3ee87fd100a 0x2b460ab8209012a) (w 0x90a470c4ed11c1 0x15ec2be840904e6 0x183c3848671097a 0x13ec204cb4f0c2e))) (q (q (w 0x16e447885bd05d6 0x27e44ca88db0bba 0x12c437b86f90df6 0x2fdc0b687bf0932) (w 0x1f743fe88050b26 0x14b40ab80950bde 0xaac3cf46718a76 0x16645fbc3f1169e)) (q (w 0x13b447885bf0abe 0x186c46d8729100e 0x126425886fd0df6 0x19c4406816d0f7e) (w 0x55c568852d1012 0x201419883330412 0x2542f787dd0ffa 0x2c72394c4531016)))))) (q (q (q (q (q (w 0x12642ee876712b6 0x203418185930f7e 0x2b4616f80950bde 0x9ac40384c30b11) (w 0x1d8c46d88f104ba 0xb7c04a85ef0bba 0x2b8c3fb47638932 0x162c18884310836)) (q (w 0x164417b825d0ff2 0x203c56880950ec6 0x2c6c2ae476388a6 0x177c3b2861b15a3) (w 0x12643b188090a5a 0x17bc10483030f7e 0x20223b1c2df012a 0x177c2968539183e))) (q (q (w 0x203425886f9132a 0x30843df85930932 0x1d8c19b815702da 0x1ff4402872905be) (w 0x202c04a85ef0fba 0x1fe2394c80f08a6 0x96c3fb83110d8e 0x14623b1c0950562)) (q (w 0xe6c0e047658366 0x2d3c568439b8a32 0x16f427d84f90b32 0x1bec30d88db0b7e) (w 0x1f743fe88050dfa 0x2c72568c0950bde 0x2b4458dc0950bde 0x8243b187bf0932)))) (q (q (q (w 0x202c14b8453066a 0x177c2aa85be8ec7 0x1bec4ca88db15a2 0xe5c4044c1f8df2) (w 0xe4c5c8864b0ffe 0x1ad411180690d2a 0x189430b817f0cda 0x177c2ab81db05d6)) (q (w 0x201c4068b4f15a2 0x13ec27c85930b32 0x236c2df85bd09da 0x1be437d8637132a) (w 0x126458d87030dfa 0x55c3cf816d0f7e 0x1ca414b82630ec6 0x20142e38281101e))) (q (q (w 0x2542f787dd0ffa 0x114c18c88111016 0xe5e2cc8b4e8503 0xbac27d84f90811) (w 0x16f42dc88f105e2 0x164c2ee8b770bb2 0x265437b89f90bde 0x102637d88db0df2)) (q (w 0x157c2ad8bf70b7d 0x17bc3ee87fd100a 0x17bc27d85bf0356 0x164c33885d88b8f) (w 0x16fa325c0950bde 0x19c62f784fb0556 0xe4c5c8839b1011 0xe6e11180690d2a))))) (q (q (q (q (w 0x17bc1f884f90abd 0x1ca42e383968e53 0x16442e6880f0b32 0x265446d85dd0bbe) (w 0x1bf437c86fb0c36 0x17bc3ee87fd100a 0xccc16f83370412 0xc0c5c345c7812a)) (q (w 0xccc2f785c70962 0x122c40145c7812a 0x1d8e13585cc8e53 0x171c39b8b1b8666) (w 0x157a2e3c80b0e52 0x1df41fa873794e2 0x12c437e861b02de 0xcc410485ef02ae))) (q (q (w 0x2d8c4014a71812a 0x192c276880d100e 0x14b44048a71101e 0x1df41fa8a930abe) (w 0x202c198820902de 0x1bf430d86f712ce 0x17bc25886f9132a 0xa042e38157012a)) (q (w 0x44423f4a719022 0xa8c18b880316c7 0x13e413d85bf07fe 0x19c41cb860f06d2) (w 0x203c325880d0f3e 0x14b429d88090b9a 0x30842ef87bf0b22 0x236c53882df02da)))) (q (q (q (w 0x1be437d8967132a 0x1ff440284b10dee 0x202c04a85ef0fba 0xa042e381570632) (w 0x1174400464b9022 0x192e57f864a94e3 0x192c202c4990809 0xa0614088110b8e)) (q (w 0xadc4078ad11639 0x2542f783350412 0x17bc60f45c7852e 0x98c2e3464b812a) (w 0x171e57f880b0e52 0x19b432c84bf0735 0x183c40387090d6a 0x155c2cc86170c4a))) (q (q (w 0x6b42aa84ed09f2 0x10242df85bd101a 0x1c7446d81db05d6 0x1bf437d8ad10f7e) (w 0x12c4325816d0dee 0x17bc3ee87fd100a 0xc64408880b012a 0xadc4078157052e)) (q (w 0x101440882810b8e 0xe6e40882810b8e 0xe6c23582b7101d 0x1e82140c2810f3e) (w 0xc043e0439b88ba 0x1016245848d1056 0x20a22abc1c505b5 0x71c16e45c78552)))))))) (q (q (q (q (q (q (q (w 0x1ca60ae87a08c97 0x163a568c4c30a51 0x13ec5a74aff85a6 0x72c16e4b1d89f2) (w 0x2fde22e881a9723 0x2e3a60fc46b1535 0x183a5c7c46b0552 0x2f1a610c20b041e)) (q (w 0x150a4a4c2e51292 0x83c0bf4bc78766 0x97416e4c258416 0x30a62c9857a984f) (w 0x2b0a615c2a70c2d 0x10c42c34c2d891a 0x22c1024c2f8876 0x30ce11582029863))) (q (q (w 0x81261ac1c705b5 0x106a61bc4df0ace 0x9742f44c398862 0x301c20589c09877) (w 0x30f60e982069383 0x16e261fc22b0409 0x260c4fd4c4191b6 0x310e03b8a8c93f7)) (q (w 0x11f2622c3e915ad 0x1122623c4b112d2 0xb5a624c483137e 0xf041d34c4b84a2) (w 0xf5a626c5290a4a 0xd2423a4c4f9376 0xdf437d447388e6 0x11d601b8165096a)))) (q (q (q (w 0xcca628c25905b1 0x8c0534c538606 0x16fc47f84da8047 0x315615484ed11ff) (w 0x94462bc5a50b11 0x316e0b7833698b3 0x317616d80cb05ad 0x3da62fc3e90efd)) (q (w 0x26fc23e4c61801a 0x319635e882a98c7 0x319e41283eb0efd 0x15f2634c18103e9) (w 0x14ac2ae4c6b847a 0x31be293873118db 0xb72638c66b03e5 0x31c0074c738516))) (q (q (w 0x31de114817298eb 0x2e6263cc1d71411 0x6641494c7b838a 0x31fe0b387ac98fb) (w 0xb12640c1bb03dd 0xfd43c44a1f943e 0x298435f84b69907 0x179c1e484a2896f)) (q (w 0x8f42bf4c858bd2 0x322622985c8990f 0x7ba645ca110afd 0x8f413e4c8d8cd6) (w 0x324613085e6991f 0x7ba480c2131201 0x132c50446618cc2 0x29143864c938682))))) (q (q (q (q (w 0x7da64ac4dd0a3a 0xa42744a1f943e 0x13ac2ad4c97804e 0x31860048c609933) (w 0x31d247ac46111e9 0x326e149828f01ea 0x27f2500ca010bb5 0x2ada4fec59308d6)) (q (w 0x27bc2c14ab787ba 0x18c0338a088b07 0x42c06a813080c7 0x327625d857c80cf) (w 0x2b8461785a10da9 0x14a264fc5a10b12 0x1b521e0c5250782 0xd5c1ec4ca1985e))) (q (q (w 0x32961f5855e9947 0x2052333c66703ed 0x2fd2473c8e71356 0x261a4d5c60107ce) (w 0x1af44254987831a 0x329e24c84b097eb 0x2b866508ae10b11 0xf5a650c5f50ab1)) (q (w 0x18045784ca987ce 0x1d4c4e286ca95e3 0x292c2f849c586ae 0x14ac48988ca9497) (w 0x180429485250726 0x2c4c240491387ce 0x1972655c5ef091a 0x215232ec1c10c26)))) (q (q (q (w 0x2072656c795044e 0x1bfa657c8350622 0x1b141eb46ff862a 0x32c622d8ac28d8b) (w 0x80c10080531679 0x2cf62058ac280a7 0x32ce16d8c5d00a5 0x3a500ca010b75)) (q (w 0xf142a74cb58122 0x212a65bc56b0ade 0xfa46554cb9873a 0x23c65a4cbb873a) (w 0x32fe22d8848997b 0x16f2660c1111975 0x57c65d48eb91d6 0x26a4189882c9987))) (q (q (w 0x33160cc819d0ff6 0x66c18889a91059 0x331666288e7102a 0x17bc1f4839d1671) (w 0x24be497882c9673 0x13a414a82570991 0xc4c40a87fb197a 0xe0c1b34cc78622)) (q (w 0x332e26184e89993 0x333642783571091 0x2124667c357108d 0x334e13182d699a3) (w 0x215266ac34f09d1 0x102c6584cd78b1e 0x24243764cb18bde 0x3366219841a9213)))))) (q (q (q (q (q (w 0x123459c4cdb8b16 0xfa40b486d899bb 0x17bc419845b06ae 0x96c6694cdf8616) (w 0xfa41fa887699a7 0x122c24687da99c3 0x1f0c65d883499c7 0x339641d88310f02)) (q (w 0x3392673c107024a 0x339c00781070246 0x339e2f78c2c99cb 0x33a63ec846b0f35) (w 0x33ae44c846b0f59 0x24ba676ccbb1011 0xfa436c492f926a 0xfd45524cef8bde))) (q (q (w 0x33ce12d829499e3 0x33c267ac92f032e 0xc4440a4cf782ca 0x1dfa67cc931105a) (w 0x33ee41188191672 0x20c441d8b390f01 0x1f0a67eccfb0622 0x26e41eb4cff891a)) (q (w 0x340e2a2856a9a03 0x12fa682c0e5140d 0x342630b8d078e12 0xf5a685c39d07a9) (w 0x7fc16e4d0d873a 0x12c45ef851c9a1f 0x2f7e2f7848d073a 0x208a688ca7507ad)))) (q (q (q (w 0x1f62689c851061a 0x34563e8879b19e2 0x225415b8cf11131 0x345e14b87ad1122) (w 0x21dc15b8cf110f5 0x33c614b87a910e6 0x346637b88d309b9 0xfa465d8ce915ad)) (q (w 0x2ce2674c39d0bde 0x346e42588590916 0x1efa68ec48b1055 0x1df440187ff19da) (w 0x200c18a881c99db 0x1f3424c889a9a3f 0x32ec3cb4d2199c6 0x348e43d87d9116e))) (q (q (w 0x23aa528ca5110f1 0x17bc6054d258bde 0x2bd42584c0b88c2 0x206c18a880095eb) (w 0x34a62d085e69a4f 0x2082474c8e91809 0xf1c0384d2b8976 0x14a21e3c0a5015a)) (q (w 0x137441084c315fe 0x1c241ec84c103da 0x208c30a83e306a2 0xe4c1ce839f14ea) (w 0x26e44b388d30902 0x100420586f7104e 0x339c25883ff081a 0x443e0815d091a))))) (q (q (q (q (w 0x27fc08389a9023a 0x207c40e881908ba 0x1e843fb88170fbe 0x1ffa0f6cd270bde) (w 0x113c240837114ea 0x18dc4c189670206 0x103420087030dee 0x11745c38b2d0962)) (q (w 0x1f7440282970bde 0x41c693879f01d2 0x3c0088d1f023a 0x48c0f68315024a) (w 0x47468f87bf091a 0x7b64ff81ed062a 0x239a1b8c5ef1629 0xdbc2af4aff85ee))) (q (q (w 0x18b44dc873b07b2 0x17bc01b809b0c56 0xc543bf4b1587d6 0x2bfc1994b878efa) (w 0x1eca0f6c8e703da 0x57c1fa81c7096e 0x94417b877705ae 0xcca25bc209044e)) (q (w 0x26cc3d24aff85ee 0xe5454649b383da 0x10242564d2d873e 0x1ea425b83e70f6e) (w 0x1e943d7879d0f4e 0x1e6c0f685ef1366 0xb4419a87a4896f 0x80c102802b02aa)))) (q (q (q (w 0x12dc3dc49b38122 0x2bfa25bc1ed1366 0x12dc3d289b3856e 0x1eaa25bc30d1a42) (w 0xcda697c7b908b6 0x26cc6974d31856e 0xc343dd84b70f4a 0x34be1e4854c896f)) (q (w 0x34ce2f485e7038e 0x1eca69ac26719a6 0x1eb43cd87a91986 0x1e9419a82270eee) (w 0x34de08381c705a2 0x34e6199825b05ad 0x34dc3d28d3b85f6 0x34de0f6830d096e))) (q (q (w 0x34f6199825b05b1 0x12dc69b87a505f6 0x31ea25bc7a1061a 0x34fe0f68d37824a) (w 0x7ec17b824f05a9 0x35060af8b3885ab 0x1eb466ec15f19b9 0x1cc16e81c70f66)) (q (w 0x2343bb81230f52 0x48c16a833704b6 0x1e940f6808f001e 0x12dc3d0830d0f36) (w 0x31c17b82d89a87 0x3a6a2c12302aa 0x350c6a284b71a7e 0x12de3d0830d0f4a))))))) (q (q (q (q (q (q (w 0x23c00782d50669 0xbe469e42d58122 0x1e946a1c11d1a7f 0x12de25b87a1061a) (w 0x3014631c40b18c5 0x94409e8855090a 0xe7417e82d904be 0x2124425884708ba)) (q (w 0x2ab41b84d47823a 0x4f441384851a93 0xbf416c825f04a2 0x206c25b845d023a) (w 0x344c6a3830d02ce 0x3dc0158207038e 0x7b465e815501be 0x47469f811d096e))) (q (q (w 0x351e0e38c4c9a7f 0x208269ec2f71a79 0x335a6a5c84f061a 0x2f7c1ff840b0972) (w 0x212c423845d06e2 0x163c4134cd79092 0x2f7c1ff8aad0972 0x207440c845d06e2)) (q (w 0x335e66b830d1036 0x206c413845d1a91 0x117420583709a93 0xc34424884b10aa) (w 0xc343e24d499a92 0x94466b4d4d8f82 0x212c6a4c48d1a92 0xc346a4881c9a9f)))) (q (q (q (w 0x344c6a6815d1a9e 0xac10381b3038e 0x32f40aa80df01ee 0x34fc25b81ed1a7a) (w 0x60426e8d4a9a7b 0x14a410384b90986 0x29d46898351038e 0x234c2408393073a)) (q (w 0x100437b882712ce 0x2b0c2588aad081a 0x17bc40c845d091a 0x20540ad881f0fbe) (w 0x26a440d881d0022 0x35260f68107096e 0x1174246839d159d 0x12dc2f7884702ba))) (q (q (w 0xc344258849020e 0x123457a4d4f9a92 0x334425c815d08ba 0x247c0cd8d4b189a) (w 0x3c6a78d13038e 0x352418688491096 0x7b42f78cbd1a9a 0x34f40928d3f096e)) (q (w 0x34e617b8d3895eb 0x34e416881f90669 0x353e133858a9a93 0x22d416882d30666) (w 0x35266a4891f040e 0x35226a8c1c70a51 0x117456183ff0816 0x34e26a4c10702ba))))) (q (q (q (q (w 0x35563e98d53838e 0x35226abcd531109 0x354c4494d49891a 0x5446aa8d571a92) (w 0x354e2c88abe9a93 0x12dc0f685ef1a91 0x352657a8d3d1a7e 0x226a6aac15d1975)) (q (w 0x355e295852d0bce 0x2c403183d30131 0x2a8c227844d0a36 0x18dc4c1871d0202) (w 0x157439e87310c5e 0x5641f584611aae 0x225444c887f10de 0x1fa442f888f0f16))) (q (q (w 0x11ac69140b18f9a 0x1f546aa88768e7b 0x32b40ae8cb09a47 0x32c63bc87970f12) (w 0x59468a8cbb19e1 0x8a411383191962 0x56468b4cbb852e 0x32c2678c7cd0f16)) (q (w 0x33c46908cbb1a46 0x106c27385e70b16 0xd1c1a483910a9a 0x144c18c8031007e) (w 0x2aca01fc229044e 0x20644368cb181d2 0x33840b28ce90e7a 0x32c239ec5130bde)))) (q (q (q (w 0x1e240ae846107ce 0x1dfc3cb87870f26 0x3a40584cb18ef2 0x32c2058c81d10fe) (w 0xd3c05885ef0e7a 0x34e40d981f9007e 0xadc12d8267029e 0x17bc17b8333052e)) (q (w 0x34f40838d3f096e 0x82404880111a92 0x7b457a8229044e 0x14c1688334807f) (w 0x7b457a8d3d007e 0xfe69e8125001e 0x2c640e830d1095 0x344c0ae8cd7091a))) (q (q (w 0x2bd66a2803e8e7b 0x12dc57a873d1a99 0xb740e381b301be 0xfc0918155018e) (w 0xc34415473d83da 0xc343c14af590b2 0xbf439e4cb18efe 0x48c0aa80c705b2)) (q (w 0x101467d473d807e 0x59468d830d103a 0x215265dcd131962 0x71c65d4cd78b16) (w 0x48c25b82d905ba 0x2344d68073007e 0x12de2e981ed0e7a 0x48c25b895515e9)))))) (q (q (w 0x12346a644b7807e 0x71c68980b11a82 0x1cc01f812305ba 0x1cf40468cb1135a) (w 0x93c25b8d4d03da 0x48c16a44b7807e 0x1cf401f81ed05ee 0x2c74600403f896e)) (q (w 0x308c549892d0b32 0x162a0f6c15907ea 0x17a216acc51019a 0xcca25bc5e71a5e) (w 0x2a4a39ec2f71a6a 0x8124aac46b02ca 0xfea65dcc970336 0x15861e283890ac2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(17,7674741838959682371724),(23,1044962122311057582),(31,102816552321087),(38,124824321182498850242396171),(41,792729753094414482),(43,129207784038539),(45,129207784136843),(49,2028404380540865417948601748922374),(51,703177750965524787600633831443),(74,11677450286),(88,105565330817087),(144,846779545692643467),(148,950360688727310483),(169,129758143275051),(191,1819509227992186914),(201,10846928735012546469894),(202,10847144912192706764806),(212,7302553858654636807934968194465862),(219,264949393987743655112111964166),(223,13355924648406880313355),(224,10994520702001000833034),(225,10994736881380318609451),(246,11693407059937574473209360658671499396353519460369),(289,1378133375436873746),(290,1378164161762451474),(291,1378164162030886930),(317,8966176081197418266670),(320,1135039060446134318),(362,9003105586046356045971),(374,123617277192009961460531234),(395,14351855154360691900462),(412,122406174359336165880971270),(418,14794739153262386675778),(429,12322888955985366491143),(431,12027664488512367419398),(432,846849518089030855946956030024),(433,827042477460455760500823244872),(440,27808540869951695685419030),(446,127243279833567804797796360),(449,127008761258150),(450,1121528813870252208),(459,20771641895413477735266988153133924386),(461,100061531529270),(466,262466865186225991416331452422),(477,126941195970631135958482956),(480,129207784546474),(483,53198639723788536736989320),(514,6973711533054328791094),(516,3936251688831021646868733900778557884997058589),(520,12470404365078758055954),(521,12470512451469814947858),(522,846853145309220565352855535686),(535,127243722573444371188432916),(538,133605831123122),(539,136905573990593),(569,2031833),(570,316944085375354615812661125137),(589,2515266406971510306941989988876316),(603,1139544862251368636),(606,194620672491619),(607,194621209362531),(608,194621209395299),(626,1044962122311188519),(639,1085473625686147217),(640,13282196222757367775272),(641,13282196226605859799080),(655,316947410474810426097557692478),(671,2271899778577775247328590166507564),(672,576511335207518240),(673,13429788193594314162220),(683,846779546028163211),(688,15906709713),(690,106115490054193),(705,8892398125846871310512),(717,1675405039932162132),(718,1675407238955417684),(719,1675407239156768852),(721,22482518078),(723,2941263),(725,4722780864068645797914),(739,9150404751430072582169),(746,139104530219186),(753,264950301641537240492568870991),(760,28992077886),(771,14351864145614343323654),(772,100615448510598),(773,14499438098204019736582),(774,14647012050793696149510),(775,1747451633954258978),(776,282280554242609088729612304402),(777,14942159955973048975366),(778,15089733908562725388294),(779,1842027226129039394),(780,15532437764030356406310),(781,3481969),(782,12654745688531666354198),(783,3547451),(784,2596457948433337581060219975884860),(785,3350793),(786,1769969632091111458),(788,3350799),(790,3514641),(791,3547409),(792,3186967),(794,3318039),(795,3547417),(797,3350811),(799,3416349),(800,3514653),(801,3547421),(802,1787984030600593442),(803,1805998429110075426),(804,14757683523982302036014),(805,1058448728716075162),(806,14905257476571978448942),(807,1860035030454681622),(808,3186983),(810,487301465229079083184048208329127470645254),(811,3350823),(812,3186987),(814,1338782648789837784812605715595270),(815,3350827),(816,11843088944889862635558),(819,4722645731887884320782),(821,3547439),(824,113643491664796120766554137),(825,1801471740409700370),(827,3350835),(828,3383607),(829,139104597278905),(831,3547447),(834,3383611),(835,4722645739035850850330),(839,114852675792889122835365948),(841,14499591248083033849922),(842,128452353245149422426865676),(843,126034501605920164077453324),(844,126034796753829742013726740),(845,193524852006992),(848,40047780536708798898901520077084360736),(851,3547457),(852,3187043),(853,2028448957264014187361744988487686),(854,3187015),(855,139104597409977),(856,3318099),(857,2312442308819152052944432278290450),(858,15052993570294320398402),(859,14942313105852063088706),(860,12064621030353373036610),(861,136903694917816),(862,562999987106463776),(863,3023201),(864,12766097264091903787072),(865,100949254004974105169363023),(866,1562793056464879630),(867,106115422896285),(870,819750795531894807),(871,3514703),(872,3187027),(873,623996742093032377856596476104),(874,134156727894228),(875,792320313167227029267520159773),(876,38688873214956512068501518),(878,38689020824938449124016198),(880,3514711),(883,38689426653311919024750614),(884,3416411),(887,3514715),(889,139101174431901),(890,23287824446),(895,102266258841655),(896,38689574245281106435366974),(898,2028461339082590766840669305896994),(901,2941281),(903,2454431560583631633390943951224866),(904,128654538793115),(905,2170475350252355925755882562535503),(910,3383659),(911,2973999),(912,32342381650910976496189482),(916,100059182276637),(919,21542993982),(921,1035929081647349934),(923,911199132516133065542171492400),(924,4722875449006535196720),(926,9335133471323024908448),(927,1860085060180271202),(928,3039535),(929,3449203),(934,11326598117525976858630),(936,316949224343141682608794427417),(937,12322934004626561294410),(938,61816607172050968150277726847409750098),(940,133605831188693),(941,1504253408134668358),(943,133606435250386),(944,9298244509318241714380),(945,136903694721208),(946,1630397080600928354),(948,1094473127419191359),(949,24361566270),(950,25569525822),(951,129758144512204),(952,28455206974),(953,103367400792108542938767439),(954,103366643826845),(1123,13429788191944845393964),(1124,1080959577744744497),(1125,1504264403250921542),(1126,196819561537603),(1127,196819561537571),(1128,14832836817),(1129,3383655),(1130,153521189446297461233054695446),(1131,2941231),(1132,4722659250934311682080),(1133,3449209),(1134,2596448045819606860651415803920416),(1135,136905506881719),(1136,316949224343254281395974570032),(1137,1094503917638443206),(1138,3383599),(1139,105565331505215),(1140,316947410068982056475947171862),(1141,38690090862202111517982752),(1142,38690090808152316772089881),(1143,38690090862199911957856288),(1144,13872496542763753201752),(1145,27717009470),(1146,113643749955257344492838937),(1147,842273747645841542),(1148,4722911482202137542712),(1149,1121528814205984976),(1150,576509136184262688),(1151,316949223900487379383126261798),(1152,6490688019973144353109767635599385),(1153,1080990364070625361),(1154,136128068501605072126751667837006543773702),(1155,3481959),(1156,1562805702123634726),(1157,4722911475605067776056),(1158,38690090862213657396969534),(1159,15200693644017212915768),(1160,8120901718),(1161,71032730596354845093445680),(1162,307044495029306091031447011394),(1163,4722875446807511941168),(1164,12655042961845294661688),(1165,38690090862208708587946016),(1166,307042076882518952193550516258),(1167,1058448728514674830),(1168,91277699689437103546294314),(1169,1094478076094898346),(1170,792320314938127972791786790944),(1171,131951865233501),(1172,28723642430),(1173,101167351095319),(1174,1585329197147168785),(1175,105565599940671),(1176,102266795728959),(1177,91277847263391892245962766),(1178,102266258858047),(1179,991321),(1180,38690238400125353480118301),(1181,911162559004888571988586995760),(1182,1020099166546521173416250572832),(1183,1094477525801844870),(1184,11437526296992653131814),(1185,13423141001),(1186,576511335744536638),(1187,8707921645472109117579),(1188,2596457933924567390075606131802138),(1189,2596309380213084992759750101123104),(1190,1139543212648366288),(1191,1139547611231568050),(1192,851266649557827642),(1193,3121505),(1194,38690090848700106044284945),(1195,6715272446999947296814),(1196,96718788228420168709439520),(1197,3514721),(1198,2892097),(1199,1445725855304777760),(1200,3481935),(1201,3449143),(1202,2596457949339478421835846236176416),(1203,3383643),(1204,2892123),(1205,12802319643320634392602),(1206,3416379),(1207,3121499),(1208,316940458302680306703388770336),(1209,10537361542),(1210,247613398103517356856353030178),(1211,28186771518),(1212,3481903),(1213,2596309380213084943215205592334350),(1214,7261830577983853547571568783458310),(1215,2629943),(1216,3449175),(1217,3383639),(1218,3088727),(1219,38689426536200734446575630),(1220,2810191),(1221,1116998272918667321),(1222,1040432131183337622),(1223,1116992769119412278),(1224,136351656386614),(1225,2892119),(1226,3416445),(1227,16617114724944771795730637837180223498),(1228,2810177),(1229,106115556360250),(1230,14315123807345938333762),(1231,1139547611231617208),(1232,1139516821147631770),(1233,103366643826827),(1234,27808540770861508565794848),(1235,78624410157102),(1236,12550627462),(1237,4169450606598625550368),(1238,105565330718783),(1239,1062978718233223343),(1240,1085473625686343855),(1241,136902151200928),(1242,1139547611231699122),(1243,1094504467595583658),(1244,3383631),(1245,2892111),(1246,1121530462130938039),(1247,2842967),(1248,34760011924706101771681818),(1249,9298280537558256320614),(1250,34155991790799201449361446),(1251,9298028305192797995054),(1252,1139547611231748312),(1253,1121524407836917846),(1254,16644571265),(1255,136351656714294),(1256,31435871735624143372337174),(1257,8523265060698026549423),(1258,1693419988129865753),(1259,1044962120432017583),(1260,1040432130981970062),(1261,1089997560506671187),(1262,1134992872366907451),(1263,9297942725251046023214),(1264,13208413754460270542886),(1265,136354877939814),(1266,842269899086741643),(1267,1117025214578606256),(1268,139103053611165),(1269,16644964481),(1270,842274297670189203),(1271,132505715417264),(1272,138554573168849),(1273,316949224232533276310196650032),(1274,792320313167227027617648738321),(1275,6494024117452704669832),(1276,3383667),(1277,12655042961844489355320),(1278,316950433453550337912306335769),(1279,12550873242),(1280,316950433453554850310979551288),(1281,5771894817),(1282,8633918497494601515146),(1283,3122240455364105195389349438561857214248787978),(1284,247607956756593337525648572422),(1285,13873000952519625441336),(1286,113643749955256794804297784),(1287,129204361674891),(1288,3416435),(1289,34760417784597621097512998),(1290,47283362537527),(1291,12282159242),(1292,3121521),(1293,13651153631026661179442),(1294,136345213673527),(1295,153522700935622380045549748238),(1296,136343804387383),(1297,9150422825756194070571),(1298,1585329197147226129),(1299,1085473625417687185),(1300,13208332681418425950255),(1301,13023977843318680387640),(1302,38690090848697359949873208),(1303,1139543212648317098),(1304,53174251825758666165072948498203607072),(1305,13577380161131920097297),(1306,1139544862318485724),(1307,66526225309751),(1308,11843088949288446083094),(1309,139100838338653),(1310,3481963),(1311,16980476124),(1312,94904919870141509616984090),(1313,13355929156954310008879),(1314,3416427),(1315,139102986403949),(1316,139102985756733),(1317,4722645739035850850346),(1318,1085497268072218825),(1319,886441541578812005919631360070),(1320,1135040155125456974),(1321,96218408665137),(1322,13873000952519625211960),(1323,1139544860908855483),(1324,1139547609688088764),(1325,114852675792884724251983932),(1326,13208413754460270772294),(1327,9150449786876590481433),(1328,111225898334040836727767088),(1329,3449191),(1330,121510599164104),(1331,4722659250934043246624),(1332,119311240364231),(1333,16712007896),(1334,8855301915235832389696),(1335,930969599781064652067789275161),(1336,95663484682265),(1337,4169378540207890579470),(1338,2028466290842674116885172300431366),(1339,1914089222441615402),(1340,12953452704),(1341,1085497266327126161),(1342,16616688732438838669006218255830958086),(1343,1094477526070509718),(1344,1094477526070542490),(1345,1139543212648243404),(1346,1139547611231781084),(1347,85767678812187),(1348,16913006721),(1349,14564253847),(1350,2028466291749516060052333485178886),(1351,13577380161132188983369),(1352,14228807831),(1353,38689795678265933438386193),(1354,1094498968359362743),(1355,101167351906451),(1356,38690238458685343715016760),(1357,576511335744389152),(1358,4169450606598894059600),(1359,4722780864068645896254),(1360,562999986703908926),(1361,693282995252667918627511648273),(1362,36574175471417936736157721),(1363,127007620407462),(1364,136905573990589),(1365,96718677547956825762299933),(1366,100063276326966),(1367,133602608963667),(1368,262474119589653374185372729350),(1369,38688873246482259215908886),(1370,282281160218219458583758716934),(1371,132502963167313),(1372,511837853857498581910317588311912999026713),(1373,32342381650910976496230442),(1374,16443203754),(1375,134156727500883),(1376,1558314196654440474),(1377,38689020838453646253621274),(1378,35063091961364546388115530),(1379,134706483708114),(1380,16309305554),(1381,136905506963639),(1382,27918336062),(1383,38689020838453645716750362),(1384,1094503917571096746),(1385,4722929496601989447742),(1386,4722780864068108927002),(1387,38688873214956512337248288),(1388,101167352135827),(1389,856755455849084218238610710554),(1390,136905506832567),(1391,4722929481205739159581),(1392,136905574211810),(1393,133603012305043),(1394,75264635322574957228515506),(1395,12987084337027641581600),(1396,1139540462862344379),(1397,1504317179809054790),(1398,27808540770861508498685981),(1399,4722645738485490991130),(1400,1657386792527921231),(1401,4722776358818408562717),(1402,1135012671428460607),(1403,12987084355170455519257),(1404,4722645736836559159318),(1405,4722780862418237505561),(1406,8670987639222433071242),(1407,106115422945440),(1408,995365892299145248),(1409,8855306453475109773486),(1410,38690238422652148112670768),(1411,106113609965617),(1412,139104530170044),(1413,38690238400123703272931357),(1414,15975159621249294188566),(1415,1855553421395492896),(1416,109413756493959),(1417,1562819445616410656),(1418,2292107901804066561900119276527630),(1419,1139547611298758872),(1420,95791385763420436887082490356234549334797336139284514),(1421,1121515067424571552),(1422,2535600816102142132274216959492130),(1423,106692426240241958979567648),(1424,1855553421395558480),(1425,1044962122311205063),(1426,127558852821192),(1427,4722645739035850784794),(1428,1121530463808970968),(1429,14020628948305098539068),(1430,27808651554922487624187926),(1431,106115489857593),(1432,38689020824942297481789462),(1433,4722659250934311747616),(1434,139104530301116),(1435,106115489988665),(1436,264946977058585755721895387150),(1437,1540278906819895321),(1438,316947410068982056475947171866),(1439,2596457950851484363689407642271773),(1440,16617195862012337906097615151594356742),(1441,139104597278877),(1442,13318999627365622546498),(1443,1139543212648317132),(1444,56995782313640299299671393796509597728),(1445,277330306866276256178097160226),(1446,284758853980834210783664201807),(1447,2535581007852255610590876081127458),(1448,111225898334040836727963727),(1449,136904768463032),(1450,76473745650166570851860680),(1451,1121528813870399688),(1452,940909693458729988909940834361),(1453,139104664518876),(1454,1062978719844114637),(1455,132506990485680),(1456,12987084350772408983569),(1457,12765561280206010277917),(1458,4722875440210979184702),(1459,13023977838920902246448),(1460,1085495067505336465),(1461,1643868842524737570),(1462,316944992180435823872713474080),(1463,783705503086944285),(1464,8296332496021207130562548075782162),(1465,96718788228421268288241689),(1466,14905419598461042745378),(1467,940873120095347694268727517276),(1468,132505110683753),(1469,121509726724252),(1470,1139516820409286813),(1471,11289668613228137209874),(1472,103375480398456633684475911),(1473,136905506832571),(1474,1094504467595583690),(1475,819750799357239312),(1476,15089945614032249954338),(1477,33615965075103633936962293803352315611877976113218),(1478,38690238436154701194428448),(1479,316949223457594370533934497817),(1480,1058448728715903115),(1481,1139516821147566234),(1482,1661898637418561568),(1483,102816351076506),(1484,12550750362),(1485,106115489988765),(1486,930969599633468180381940777009),(1487,12618036865563303231567),(1488,4722780862418035908633),(1489,8633923006042299809963),(1490,213862662848611),(1491,38690238436152500291895325),(1492,76473487400253687496016073),(1493,1094477526137757862),(1494,139104597016685),(1495,96720891440974097103159328),(1496,4722875440210375065632),(1497,2434149150677748508063339809095720),(1498,1121502422705299632),(1499,1139544862318362829),(1500,12282282134),(1501,15503646855),(1502,6490987641057296432382173484908576),(1503,136905574121529),(1504,127558852821209),(1505,136905372664009),(1506,792320315380849830561017430048),(1507,13429788193594314203180),(1508,139104932921527),(1509,139104932823227),(1510,136903694885065),(1511,247605538978759103909925765130),(1512,4722888963654916128830),(1513,842273746773524627),(1514,132506721845329),(1515,136905573990583),(1516,103366643867802),(1517,102816619405466),(1518,14564352200),(1519,2170460491344738048905030718980125),(1520,87970997714971),(1521,14564303048),(1522,1777869),(1523,1094478076094898330),(1524,13208413748962376736809),(1525,767558189680284468151704805398),(1526,1121502422705299616),(1527,297140974715023048832254017602),(1528,11437814525719537401894),(1529,1094477525197996179),(1530,7084112722640696229920),(1531,100061531258905),(1532,3039575),(1533,693273019548548698589418889223),(1534,941322696770699296),(1535,316949224232461206070567043104),(1536,13023977838920633810992),(1537,38689795660251534928904209),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,8965964399367460831366),(1541,309521584070549423609587621913),(1542,139101174431904),(1543,139104932790456),(1544,139104932823228),(1545,139104932823233),(1546,9335151512112900833489),(1547,136905574121665),(1548,2974031),(1549,139104932954300),(1550,8892375600151817486536),(1551,4722911469006252933145),(1552,14315123796898765725730),(1553,38690238436152500291870737),(1554,14905419607257471377442),(1555,103916399575194),(1556,13651153631026661310546),(1557,123617129618057371515715618),(1558,38688983931451398062055450),(1559,133605831155925),(1560,792729752825897095),(1561,1085463728873414798),(1562,1058449279075868826),(1563,72846377854976078946623630),(1564,14564352146),(1565,139104597278899),(1566,8633913992245169733770),(1567,1085463728604979342),(1568,15532735037343984844888),(1569,136128068501602596246709990553058151620614),(1570,38688873210450163662061585),(1571,38689020838453646253965344),(1572,27506309415048039130251290),(1573,133603280773290),(1574,129207784259722),(1575,1589814654229102606),(1576,1094478076094660755),(1577,106115221422237),(1578,2596448044912875706039486583717913),(1579,136905506963634),(1580,136905506963643),(1581,106115221553297),(1582,103366643761299),(1583,819734302455095350),(1584,12215050379),(1585,12654984399105542512714),(1586,76169041660440417046806560),(1587,8855256889683039871030),(1588,11142585555746422120462),(1589,13651113095330338922551),(1590,13577871061738244931632),(1591,1020133624216305994072532320304),(1592,15975159617400802197518),(1593,6899906535768877908119),(1594,98416425255046),(1595,8892127876880121692304),(1596,2028404386888058061867123749240838),(1597,102816082509963),(1598,1040432681274695830),(1599,6040330273),(1600,91277847263391892245962790),(1601,79172421206097),(1602,1139544860371943580),(1603,13651113095329265180727),(1604,136905574121561),(1605,1878064824006098994),(1606,15975159617400802197542),(1607,93695994050526330485137446),(1608,139104060145843),(1609,29922537529103236515053574),(1610,32342566145363964701524006),(1611,127008760782983),(1612,13577853047339735679024),(1613,101167352037514),(1614,13651113095330943262770),(1615,139104933011682),(1616,13577366650333306880080),(1617,12322888959833724805134),(1618,111225898279992691517685777),(1619,12987084357369210339357),(1620,1504264403250921486),(1621,27506014208585616442236954),(1622,8929021365024385925136),(1623,102266795933759),(1624,864791193677455376),(1625,846779546095444138),(1626,96217066496138),(1627,1135039612953886896),(1628,864749957629435968),(1629,1040455770549117063),(1630,11745247375),(1631,105561237168192),(1632,264946674384336934502511386641),(1633,32342123337931752686698513),(1634,8523260545001891299391),(1635,38884604603609522939651030423739818043),(1636,1040455772092547206),(1637,1094503917571063974),(1638,1035933472713662528),(1639,864747759143018560),(1640,105560029061184),(1641,12550873258),(1642,127008760971335),(1643,9002956969457071571008),(1644,14832787602),(1645,1099011914573693074),(1646,32342123337931752686624782),(1647,460550268420589904088094875662),(1648,16106790929),(1649,138548934844507),(1650,579403092211662194058413424672),(1651,27506309392519592814026778),(1653,16643735641),(1654,579408532414743909003314855962),(1655,26599282932372098632523790),(1657,101717107851414),(1658,58035302363564166784016447),(1659,4464621029224211488785),(1660,105565600006207),(1662,4746544415960542909805972800405518),(1663,837755298839748666),(1664,1860030631871332366),(1665,1139543212648366256),(1666,25577393810342749760629556947743772732714110763015),(1667,224308023312483),(1668,34458149445222359743397922),(1669,12322906976431257542726),(1670,12322906976431257542670),(1671,6899884020519520125071),(1672,454633859402228370675813027716574434410502),(1673,1053947878135644223),(1676,1589827299887857702),(1678,1135007167897362486),(1679,100067235807295),(1680,16912711773),(1682,36574286102347181608861728),(1683,100067235774527),(1684,1139547611231781052),(1685,8486321992267675230262),(1686,2028466291749516073564784185065478),(1687,131957302051037),(1688,136902151110816),(1689,76473561182700542774075563),(1691,12550791307),(1693,1139516821147566240),(1697,106115422748829),(1699,1058470169796796554),(1701,1035933479626129471),(1702,864791194482761756),(1703,133604757151922),(1704,1058470170803527855),(1705,133602609111123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048910,get4 s2048910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a6012802b0409 0xa4c1478cf198ea 0x27a41e184a299f7 0xe342864d15887e) (w 0x172c68dc5cd1a2f 0x34d61a583fc9a47 0x9ac55e805905b1 0xf9c2594d3984c2)) (q (w 0x34fe276855a9a7b 0x2626224898907a9 0xcc25bfc0b516fd 0x4c01c4d4185f6) (w 0x26c25a83d906f2 0x2d6c51a401387d2 0x34542f540398a8a 0x14142b543798bce))) (q (q (w 0x3456039820296b7 0x35162d782ff0bcd 0x179a6a4c71113fd 0xe742404d558a8a) (w 0x35661fc834c9aaf 0x1d426adc1bb0a31 0x12142f5475188c2 0xdc01a89749abb)) (q (w 0x17dc2fe88c49abf 0x181414d8a669ac3 0x44456a4d6382ce 0xc445fb4ad58626) (w 0x173a5fbc3110f42 0xad458d4d65856a 0x116c22e87b89637 0x359c488888a9acf)))) (q (q (q (w 0x2fdc2298b1b1223 0x1e9422e88489ad3 0x35a61858d691ad7 0xe2428685670405) (w 0x35ae1858d6a9adb 0x2d8a6b7c2b51221 0x1f6424683f51626 0xe7445c4b138bde)) (q (w 0x1ea422e886c9ae3 0x35d6130828e9ae7 0x1eda6bbc45d0f65 0x9841484d7988ba) (w 0x26f46bec14b1af7 0x2fdc2298d6f1222 0x8025fbcd6b1ad2 0x7244a3405580aa))) (q (q (w 0x15602a8204928f 0x32dc2e5843b0b05 0x2fe42c045838b9e 0x2bb26b4c40b180a) (w 0x3cc4f64aed8616 0x35ae04789e493db 0x35be091824f05b1 0x3c6bfc1250aad)) (q (w 0x2aca6c0c2f71ade 0x173c4884d8386ae 0x51c4ff4d8588a6 0x36264d481549b0f) (w 0x215a6c5c24f001d 0x259c2e6875d0d1e 0xffc20c847d0862 0x16240688d2110aa))))) (q (q (q (q (w 0x9ac13482fd10b2 0x17bc423839d05fe 0x344c16c82df0162 0x36364f682dd038e) (w 0x173437b89910961 0x106423e843112ce 0x9a42c480d107fe 0x20641ce85ef04d6)) (q (w 0x2c46c6830d080a 0xb740e38d1305b2 0x2aec4d640d193da 0xbf42c58d2107fe) (w 0x12e426482ff04d6 0x6cc0e38d1301a2 0x2c46c582d905ba 0x55c6c0800f13da))) (q (q (w 0x51c63d8d89028e 0x242424140d19b12 0x342134c39d0976 0x31d2068c9a913fe) (w 0x106616c82db038a 0x242640d830d1091 0x133419d83511765 0x1214523855c935b)) (q (w 0xf9c4798b650e62 0x8e42c8826e948f 0x4c416385dd01a6 0xbac31f896d132a) (w 0x18fe2d9834c81a7 0x25c6171816112e1 0x1a3a530c5f514c1 0x17d452d468f8be6)))) (q (q (q (w 0x2ece65e88e694b7 0x34f263ac17b1925 0x18145b94c938c02 0x2cfe2f98b3e96e7) (w 0x2fba359c33f0d65 0x18045a84bef89a2 0x2526185894896a3 0x240232ec1770cb9)) (q (w 0x57c6604901861a 0x26b61ab89ac9983 0x2a62486c5fb1219 0x18045b24a998be6) (w 0x25962fc896496cb 0x2e3a5a7c4cf169d 0x18045494b8f8bfa 0x2c762668b1c9527))) (q (q (w 0xe5a611c5f71845 0xfcc23a4397899e 0x133e266870e88eb 0x246a387c5ff18a9) (w 0x17f44aa491b8bfa 0x31561868d6292ab 0x1a8257dc60515f5 0x17fc5a446a18bfe)) (q (w 0x2ae62ff8ab89693 0xb52547c601151d 0x17ec5bb42d584b2 0x25262fc894896ef) (w 0x2ea2480c6031201 0x59c5c74ba9868e 0x11d62348474971f 0x2e2a4fec5f313f9)))))) (q (q (q (q (q (w 0x18045234b8b8bf6 0x2c663008b18948f 0xf6269ec2e311b1 0x358e1ab83e900f6) (w 0x24626c0c2670661 0x12d248ccc070b26 0x2fdc2f78d8982ae 0x2eb65d6855c9b1b)) (q (w 0xcd440e83071a39 0x5743bf87c1044e 0x12b425a87a102ca 0x2fdc2f786f71b1a) (w 0xaec18987f719f2 0x172c4144d1d8622 0xc143e0882b03da 0xb7c196830304d6))) (q (q (w 0x207c3ef88170bde 0x1dfc5fb82090f42 0x1fdc1148825044e 0xc4415d8cf90626) (w 0xe5c2f3882a83db 0x20a427c84fb0b7a 0xccc14b8267056e 0x236c2af84eb03da)) (q (w 0x1bf437d852b0c36 0x1e840b2892d1526 0x89c114877f104a 0x33e45fb85ef0412) (w 0x1f7c40b83130fee 0x33e453c83110576 0x102c67341ed8576 0x13ee2008a74865b)))) (q (q (q (w 0x1e46c7c35907b1 0x208427b897c9b23 0x25f6696848089ef 0x207424681111586) (w 0x207c3ef8bf70bde 0x5b43e0815712ce 0x7b40b7877f1b22 0x26e418882bb19f2)) (q (w 0x130c5914d939a3a 0x130427b8b2391c6 0x33046038823104e 0x1f0446989830626) (w 0xdf4275836902da 0x1c2401b8d8d0df6 0x1dc305865316e2 0x5bc3bf8d9119de))) (q (q (w 0x1f7c40b8d1d1372 0x364c1a88ab301c6 0x1e840ab85ef17ee 0xc4415d8cf903da) (w 0x25d201bc2bb195e 0x124c24b81ed83c2 0x42406a812f025a 0xc4401b881a825b)) (q (w 0x17bc0888b3c806f 0x12ec26c412f97ee 0xc4401b881886fb 0x89c1148c66806f) (w 0x29e40b78c5e89ef 0xc4c3fb8cf909ee 0x206401b83110576 0xfa43ff40378622))))) (q (q (q (q (w 0x317e4ad84b089ef 0x64a585c5ef1615 0x13dc3be4c67803e 0xc4c53c816f1a3b) (w 0xac418283309b1b 0x21f41f487989b27 0x1de41f487c89b2b 0x36661758b0a9b2f)) (q (w 0xd2c28784711379 0x3a6cdc54f068e 0x9746cd81c915b2 0x65c158833104d6) (w 0xdc10282030332 0x15b46c68d93029a 0x29e41ee80370ade 0x36365fb8d9895b3))) (q (q (w 0x3666100805503a5 0x153a6cdc2b10661 0xe444a14d9d868e 0x74c02880a91b3f) (w 0xfa43c1808d0406 0xc2c2b78d99108e 0xaec56c892f07ba 0x368e1a389429b43)) (q (w 0x136a6d2c3e90f05 0x5ac0384da786ae 0x143c1c880ad0152 0x81410181990392) (w 0x151c1f48783011a 0xdc185856d108e 0xaec56c892f07ba 0x3cc54b40a99b42)))) (q (q (q (w 0x65c0e4800e9b53 0x36ae65e82050406 0x2f5405482b31b51 0x2b644978da11b56) (w 0x812054c0370576 0x326a56cc0730302 0x2f56079800d19e6 0x1c242604da1806e)) (q (w 0x2dc43b984dd1b5b 0x1bdc4dc898311a6 0x2dc62f784ad1662 0x28d468185c313cd) (w 0x121424588590a8a 0x3344423884b16e2 0x21143f180a917ee 0x66442781810a26))) (q (q (w 0x212415d892f006e 0xef41d345c38616 0x36842e18a96946b 0x170e01b80f3015e) (w 0xaec49781d30405 0x366254bc5c3001a 0x12ec26e8da18302 0x1b2c53185c310a2)) (q (w 0xd5c054807307b2 0xaec4978a97108e 0x95c2c74daf8616 0x11241ff8daf10aa) (w 0xd5c1ec86cb1302 0xdc5fb884f098a 0x211c03985c30152 0xe0a6d7c30b152e))))))) (q (q (q (q (q (q (w 0xa541b382570992 0x2a5c6d78199198e 0x2c15d892f0616 0x21242e1803701e6) (w 0x2db442545c38616 0x2fdc2f7815502ae 0x1b0c4254a978616 0x37c22786df12c2)) (q (w 0x2a45fb8357152e 0x6644278dab10a2 0x65c00780591092 0x32f401b8203040a) (w 0xc2c15d892f0b86 0xff22e1c30b108e 0xcda5b6c5cd17c6 0x8142e182890296))) (q (q (w 0x9741484be3806e 0x2f8c1588331198f 0x9ea5f1c5c3006e 0xffc546880d06d2) (w 0x4bc6c88395073e 0x259c67684811586 0x1bdc088848d1372 0x12d4401877d0f7e)) (q (w 0x5540ab816f02da 0x20143ee8bf70bde 0x29e213dc3131002 0x25f26d5c5c30296) (w 0x9ea4bec111091a 0x170c0548be31b56 0x15b45af8b6c8153 0x1f246c6852b13ce)))) (q (q (q (w 0x55c0b7816d10fa 0xcdc198830504d6 0x1ffc10281990562 0x170c01b83130152) (w 0x2db615883368153 0x51c2e18be3806e 0x52466340a98152 0xdc1588a790662)) (q (w 0x22c2054c5c30152 0xa4a2e1c87d06ae 0x6644f341498292 0x143e6ce850e9b1b) (w 0xda5d3c5ef174d 0xe7458c4d9d9792 0x12342408a9d075e 0x2a761f38bf70222))) (q (q (w 0x2a746d5c3090f89 0x1f8c2b98d9d09d6 0x21340548853108a 0xc2c42588471092) (w 0x1541598c9a953b 0x11dc2564d9d8332 0x260437b88cb0892 0x1bb4375896712c2)) (q (w 0x212c1f38cd1153a 0x2fdc2f78849108e 0x367442780a910a6 0xc2c01b82bb125e) (w 0x177c1d78b18953b 0x26e44ca88cb0d86 0x122c25686f70df2 0x212c1ab83e70bde))))) (q (q (q (q (w 0x21143f1857317ee 0x2124423830b109a 0x36744278a9d10b2 0xc2c15d8853125e) (w 0x2a7616f80370152 0x81258cc1991a45 0xa020a4cb190292 0xad419b8149060a)) (q (w 0x2a4189826b153a 0x169458c4149806e 0x2a765718cbd040a 0x367607982570529) (w 0xacc54e4daf997a 0x2ed415d892f0152 0x212a0a4c0370292 0xf6436589810ee6))) (q (q (w 0x664427884906ae 0x3cc0398bf7052a 0x1e0c1f58037197a 0xaec4978847011a) (w 0x52442a824b0616 0x24bc65e80a910a6 0x2a7618580370576 0x13ac2458bc910b1)) (q (w 0x241c37b84db095a 0x301c1f386df1306 0x334442488471096 0x8140c08199109e) (w 0x214c4978855153a 0xc2c5fb82bb0bde 0x5260a480a9006e 0x2a763ff83eb04f5)))) (q (q (q (w 0x2ed401b814b198d 0x52401b82b5066e 0x4be246812e8293 0x1efc40688011006) (w 0x33843c94db18626 0x36d658c82929b67 0x80c0cb8059001d 0x32e0658cbd040a)) (q (w 0x4646dbc15d0f89 0x213c3d2800f154a 0x65c14b805907ce 0xa441018847198a) (w 0x32c42b8151052a 0x24bc0a480a910a6 0x32e18580370576 0x3cc007805900a5))) (q (q (w 0x24bc01b80cb01ea 0x333c4e840cb8576 0x6040cc884f09da 0x3cc4248cbd040a) (w 0x24bc01b8bf701be 0xc2c42988570576 0x136a667c1490152 0x13b41ab84b50e16)) (q (w 0x6040cc884f07ce 0x554102884902ae 0x215c01b8bf70bde 0x211c0a480a910a6) (w 0xaec49780cb199e 0x169c1ec40cb8616 0x213c276835709b6 0xdc18581810332)))))) (q (q (q (q (q (w 0x33ea2d3c2bb125e 0xdc42485a719e6 0x23c039814910ae 0x32c046878307d6) (w 0xaec4978ccf108e 0x32e054830b10a6 0x169e27183830a21 0xdc06582b10525)) (q (w 0x1c2c01286088e17 0x1c2e01b820500aa 0xd5c27689fb089d 0x17bc6c149fb8bde) (w 0x231267dc3e7199f 0x32a6c1c8b109da 0xfd43c34be397c6 0x2f8c065816f07ce))) (q (q (w 0x32c0b780a91b66 0xd5c5b84db397c6 0x2fdc660848d110e 0x22ac43287ef0302) (w 0x221a5b8c0370332 0x4446738b71081a 0x55c5fb8877112a 0x1c2c05487d50f26)) (q (w 0x2f8c065816f02da 0x27844ed4db99b66 0x1bdc46989830892 0x22426ddc5ef096a) (w 0x36fe4568dbd825e 0xd5c43c812f10dd 0x36ee5fb8dbb1b7e 0x21ec46087731131)))) (q (q (q (w 0x1bdc4c18dbb115e 0xdc0cc8db9096a 0x2fdc0a4870b0302 0x36cc5f181570bde) (w 0x112455784dc9b77 0x2fdc457887b06ae 0x4444be8ce6955f 0x21cc3c78d911122)) (q (w 0x133427684f90fd6 0x95c14b8aaf0b7e 0x26e40b78dbb15c6 0x1bdc46989671306) (w 0x36e425a86fb11b6 0x60401b81990196 0x17bc5fb81490e16 0x36ee6d98be302ae))) (q (q (w 0x12ec1eb8399118d 0x185c44480770e5a 0x77c1cb8ae318ea 0x13642af8559052e) (w 0x2784552835306b6 0x1e2433888f109da 0x1eac441886d1116 0x36ec3f3885d1102)) (q (w 0x26e4469861b11b6 0x12d437b86fd0df6 0x5245fb85ef015e 0xdc38581990302) (w 0x2f8c065816f02ae 0x4b21cccdb91b66 0x165430986b50772 0x134400788890082))))) (q (q (q (q (w 0xab4436835306b6 0x189433686810446 0x77c0d5817f0c2e 0x233c2af85590b7e) (w 0x186c46d89e1119a 0x134432189b911a6 0x1c0c37b86fd0df6 0xc4c2f784b51236)) (q (w 0x604188830b17ee 0x88e2768037032e 0xdc38581991105 0xab4111888a855b) (w 0x2f8c0ab870b0292 0x88e1cc8db91b66 0x4be460812f1131 0x10430980e30899))) (q (q (w 0x21e4007817f0aea 0x13440ef81ab0f52 0x2334467835706ba 0x13642af85590b7e) (w 0x17bc27689e111e2 0x186c37b88d31306 0x36fc37d88db0dfa 0x6045fb85ef096a)) (q (w 0x4bc01b8199032e 0x1c2c0ab81490446 0xe645f18db91b66 0x88e3ac86d4825f) (w 0x14ac1cb887d0bca 0xd5c2c884b90356 0x157c2ac85bf06aa 0x23c446688cf09b2)))) (q (q (q (w 0xc462f784ed13c2 0xd56246897d16c5 0xd763f5889d1122 0xd7427c835108e9) (w 0x1ec4439878f1b22 0x234c30d88db0622 0x1bf437d89b912ce 0x2fdc2f784b50dee)) (q (w 0x36e46d981570302 0x32c5f1816f025e 0xc4601b870b0332 0x260c469824d155d) (w 0x17bc18884b50dee 0x6640c0814917ee 0x2f8c0ab80370e16 0xf5a188c12f1b66))) (q (q (w 0x4b426080930a2a 0x77c30b8c750e12 0x278426c855f06a6 0x26e4469861b06b6) (w 0x1bdc37e82ab0c86 0x12d44d58aa50e06 0x22043d5886d0f12 0x17bc02087e710ba)) (q (w 0x15cc6d9818117ee 0x5bc097888b09da 0x1c2c5f181570196 0x36e418882ad0292) (w 0x1c2c0cb8399001e 0xd5c3e54093806e 0x12d437b88d313c2 0x24c3ec87d10f92)))))))) (q (q (q (q (q (q (q (w 0x17bc0b68db31b72 0x604065814917ee 0x55c01b870b0332 0x19c4684409397c6) (w 0x1bec38e88db0a32 0x53454e412d8dee 0x2a440581470296 0xc4c065816f0efa)) (q (w 0x32c01b8b6d0126 0x2a603b86128127 0x148c02ec05d0399 0x2e12097c5250197) (w 0x26a02ec9b700ba 0x13ac5e4414980f2 0xaae158833283bf 0xc460b782ad860a))) (q (q (w 0xfd43be835d8502 0x154c11943978aa6 0x1fec01b835d0126 0xe662a983130616) (w 0x36c467683691645 0x1efc0af811106aa 0x200c27588050fba 0x20044dc8d9112ce)) (q (w 0x8b43be87ff07d2 0xc2c3fd83991016 0x314a1aac3130126 0x123458743b982da) (w 0xee43df835502be 0xac43ff880307d2 0xe64405822d0efa 0x1fec04980370bde)))) (q (q (q (w 0x157a1aac3130616 0x82401b85ef072e 0xc4c18587fb0126 0xd745b7435586aa) (w 0xd5439d895b096a 0x2fdc2f7880b072e 0xc4c18587fb006e 0x51c13d87fe86ab)) (q (w 0x1fec606814b029a 0x33b213dc3130616 0x9342c481110986 0x57c01b8db11006) (w 0x1fec1aa822d0efa 0xc4c3df80930616 0x1df41758c230b22 0x1fec3df8355045a))) (q (q (w 0x2fdc18980930616 0x271c27b827a86bb 0x154c116877d06ba 0xc2c3fd809306aa) (w 0x1fec15883130f7e 0x9ee18980370616 0x9ec1aac2b10771 0xc4c18587fb006e)) (q (w 0xd7612e873284f7 0xac413d83978666 0xc4c18587fb006e 0x11d6125828c8733) (w 0x52c148824d1b61 0xee43df815f0732 0xdc116877d0562 0xc4c18587fb0126))))) (q (q (q (q (w 0x8cc0b783968733 0x1fec13d83990562 0xc4c01b80930616 0x326c0cb800e84f7) (w 0xe5e2468ace8627 0xdc15d80f519e9 0x13de18588468733 0xf9c27b82270f0d)) (q (w 0x145613d809307ea 0x31222f2cda90625 0x35ec2e5466d8816 0x1a0612684c88ce3) (w 0xa3a385c24d051d 0x227612685a51632 0x154239acc410e69 0x2302466c5250782))) (q (q (w 0x2382456c8ad09da 0x24c1048bf70bde 0x1cd42af48cf8a2a 0x24c1048bf70bde) (w 0x3d414647358a2a 0x17bc4f9428d832e 0x1454049820917ee 0x246e158884e91c3)) (q (w 0x215a4beccc909d1 0xdc18582b10566 0x21642d08db4938f 0x21542278a6101be) (w 0x26e420589810e62 0xd5c36189890d96 0x82401b830b17ee 0x14542a9827b0126)))) (q (q (q (w 0x72464d46cb873a 0x227426349f383f2 0xd5c2a982091226 0x2124365885113e6) (w 0xdc049827b09a6 0x186c63646cb8616 0x212c36584f6913b 0x1a044be46cb8616)) (q (w 0x9ec01b81990d03 0xa3c64d80f5141e 0x1b2c427819918fa 0x215c13d80370616) (w 0xda365c9c70616 0x244e13d89c70bca 0x35942e5843b08e1 0xccc4ad8d8893e7))) (q (q (w 0x14342af89d30e76 0x2fdc2f789f309d6 0x271c04985150412 0xdc13d85530d96) (w 0xccc1c68b5293e7 0xdc4f9814b1636 0x23024f9c6cb138e 0x2cb41ff840b0b16)) (q (w 0xc1408888c5091e 0xccc3ec826b04ba 0x37c4e38bf70772 0x1b2c4f9888b1132) (w 0x21ec0d789ac953b 0x18dc30d8a070abe 0x32ac38186fd075e 0x24b45598a930222)))))) (q (q (q (q (q (w 0x5b458987d90802 0x1ee44458a9d02ae 0x21a445287971132 0x17bc06f89f30fe6) (w 0x89c28a820917ee 0x10413d80930d96 0x102c44549139226 0x1e5c0ab816d1626)) (q (w 0x9344608899044e 0xa44049827b0d96 0xccc4e380371226 0x244c14886cb04ba) (w 0x2c62365c9c7006e 0xa4c14886cb04c2 0x9ec01b89c71226 0x36f43e846cb8aa6))) (q (q (w 0x157c27688ad1106 0x17bc34d86fd0c36 0x16d428a80930412 0x97419981570d96) (w 0xee463e8291049a 0x22b613d80370562 0x120a489c2b10bc9 0x33444f049ad873a)) (q (w 0x13b42af873111a6 0x31f4149884f0302 0x82401b830b0bde 0x22b428a827b0126) (w 0x66442749c78d96 0x238412d84ed052a 0xc2c45689c7052e 0x22b6365827b006e)))) (q (q (q (w 0x55c0ae81390f89 0x213c4eb834f1566 0x13ac276805900a2 0x23841318265040e) (w 0x2fdc2f782970512 0x1e9436580df0a2a 0x3d4007827b197a 0xdc456884901e6)) (q (w 0x13242d349c78616 0x271c1478553049a 0x3c50786cb0b6a 0xdc45680f301ea) (w 0x193c39849c784f6 0x13b4423855f06ae 0x2fdc2f789c7109e 0x37c28a80930412))) (q (q (w 0xc2c45688490d96 0x12e42c688548c9f 0x113426c83ff0aea 0x157c398898311a6) (w 0x213c46784ed0b22 0x193c0c081990516 0xc2c5fb85ef1092 0x145413d80930412)) (q (w 0xdc45680df0d96 0x15d42c688788c9f 0x6041ab84d90972 0xffc46980370516) (w 0x1cc44c1844f089a 0x16445fb88ad01be 0x1ec239ac6cb0e6a 0x1cd4467c78f125a))))) (q (q (q (q (w 0x24c0cc864f044e 0x1cec4ad803704f6 0x13b4467473597ee 0x2fdc39d895b0e6a) (w 0x66432782270d96 0x1cd601b827b0126 0xc14467c14b0665 0x2c742008890938f)) (q (w 0x278627687eb10c2 0x16d44f089c71b05 0x260c37b892c938f 0x1e3c3d889c7089a) (w 0x1cd42af855d09da 0x14541048bf70bde 0x193c11380df0d96 0xa2413d80930332))) (q (q (w 0x24b239ac8ad006e 0x13b42af873b12b6 0x1cd43c487ab1106 0x8245fb85ef0332) (w 0x89c01b86cb0a2a 0x1456049827b0c9e 0x1cd644485931119 0x22b4467c25d119d)) (q (w 0x238414b828f0c9e 0x238628a80370d96 0x246c14788cf0c9d 0xdc45685150616) (w 0x233e36588e109da 0x283c158870b0991 0x145446785a7001e 0x22b407980f50c9e)))) (q (q (q (w 0xdc2a986cb0b6a 0x1a04147451584f6 0x6640048a0f0562 0x1a061588c9a8c9f) (w 0x1822327c1990c9e 0x326c12d82950732 0xd9c4eb4399806e 0x159e0cc8567154e)) (q (w 0x28f428c852b1499 0xd3c1b3844f0dbe 0x212428a885317ee 0xe7428e46098616) (w 0x1d3c425871d0d97 0x18244eb84eb0b7e 0x283c4288bf70bde 0xa5c4be84b90366))) (q (q (w 0x211c06f82b310ae 0x81c12d82950ace 0x6641cc8009011e 0x1454185864f10a6) (w 0xa3c01b809304f6 0x283c4be84c9049a 0x66432783990012 0x1d822b3c27b006e)) (q (w 0x1b0a304c5690796 0x14a4428860907ba 0x137425c85d51096 0x13ac36f8961120e) (w 0x37c4e8805f089e 0xa3c148818103f2 0x2fdc571824d001e 0x9ec42383570126))))))) (q (q (q (q (q (q (w 0x159c427851510a6 0x182618580371092 0x7240078a1708e9 0xdc049852903f2) (w 0x159c30484c704f6 0x6cc65c851c88eb 0x28f426e8181040e 0x2fdc22786df120e)) (q (w 0x12ec424835704f6 0x193e1858567109e 0x37c385c3e9152d 0x215423a88510c9e) (w 0x24c11587830c12 0x214c13d884706ae 0x21242b3884f0a2a 0x1c2c3c144758616))) (q (q (w 0x9ec28a88530456 0x1b4a304c30b0126 0xd241a586c307ba 0x16342ea841b1096) (w 0x193c36f885512c2 0x182406f80f3089e 0xd5c5fb8851098a 0x21242b3884f108e)) (q (w 0x11d4159826704b6 0xc2c28a8853006e 0x285c1448a0e8c13 0x1a6c25c8d188c9f) (w 0x6040fc83e90a52 0x18243278155052a 0x11d412d82b310ae 0x159c427884706ae)))) (q (q (q (w 0x1454429822b0f06 0xdc424809304f6 0x55c62244758616 0x17bc0aa884719a2) (w 0x214c115878317ee 0xc2c049827b0a2a 0x25841f483d48c13 0x211c1ab844f0dbe)) (q (w 0x214c115878317ee 0x2124049827b0a2a 0x213c1c9860901be 0x11d623a830b0ace) (w 0x21621cbc5ef072d 0x121424788510072 0x2fdc33689c1073a 0x1826185851510a6))) (q (q (w 0x182442a8d4f15c5 0x212442587c506ae 0x3c12580cd0232 0xc2c2b3884f006e) (w 0x92e27b8475020e 0x2fdc2c583ff19cd 0x1e940ac8037049a 0xdc126829104ce)) (q (w 0x1454429822b0f06 0xc2c3e2809304f6 0x21241ab86088c9f 0x212c3e2864f10aa) (w 0x159c427824b0236 0x13dc23a81070616 0x1b042c8858c8497 0x2164175848f0bba))))) (q (q (q (q (w 0x265426e84b90baa 0xa2c42a89070dd2 0x182436f86db0302 0x113c103884b0f8a) (w 0x212402c811b06ae 0x13dc12580df142e 0x2fdc2f78475020e 0x9ec2b3884f006e)) (q (w 0x7f45ea424b8616 0x9ec01b824b197a 0x65c1cc41fd8126 0x9ec01b81fd0012) (w 0x2dc5b88a0e83fb 0x57c5618b311166 0x44424683e91982 0xd5c1dc88950faa))) (q (q (w 0x2fdc2f782b1110e 0x22ac1138793006e 0x7f411488770ace 0x24e28a809304f6) (w 0x9ec0fe8913006d 0x71c65940378126 0x7f62358d248127 0x23b2125c3910079)) (q (w 0xb6213dc5ef07d2 0x151457440c5818a 0xe46290856a8617 0xa421ccc40b0af5) (w 0x6cc16b447591ee 0x22fc2c988ba89ef 0x159e0eb8bce8a2b 0x20a2304c6470d21)))) (q (q (q (w 0x2d82327c8270b26 0x286453046c18bde 0x22c10346d394b6 0x2eac01582908117) (w 0x924148470b84aa 0x1ad2467c02b115b 0x103c30348e19712 0x244e2f78af691db)) (q (w 0x176c11c82df05ad 0x246e2308c048bb7 0x11ac496c3f511dd 0x10e42e649c78bde) (w 0xfac36949d18b5a 0x1c4e20587128da7 0xa3a287c50f196d 0x1db434749d78332))) (q (q (w 0x354c2ee49e18be6 0x1d7450cc47f13e7 0x2a5e49488f30dde 0x254e25889530d1d) (w 0xb6254ec23d04fd 0x1b3c1ed4aaf85fe 0xfc3d14acf9252 0x98c1484ae9806e)) (q (w 0xe7462784ae95ef 0xdc3fc4b0f80f6 0x12ec3894b13812a 0x179c2b185ca8e27) (w 0x14140174b198662 0x15f43a081ee9637 0xc142d78b188e83 0x2c762d085ca9633)))))) (q (q (q (q (q (w 0x2c3a591cb450a05 0x20d43c08831091a 0x204a587c83b0f86 0xb5a596c037062a) (w 0xadc58c4b4585f6 0x2d8617d85e69633 0x11746028993095d 0x1ec43c44af81d2)) (q (w 0x2dbe2fe854096db 0x1edc5b8c5fd183d 0x57c0ae87769757 0x4f4027806e97ab) (w 0x17f447e404f8282 0x2f8e01b8c8e80df 0x20625fbc67f0be1 0x17c260fc8231a1a))) (q (q (w 0xfa45874c41991a 0x1f0c3c0815f1062 0xdc2fa8770961f 0x7bc0228c78988b) (w 0x5bc19a4c4f83ea 0x1a1e01b868698db 0x175263cc091040d 0x8ec1424c8d84a2)) (q (w 0x330601b80b3191f 0x332654485af1399 0x9ac69c80c5001d 0x99c14782910056) (w 0x1b42504cd184c2 0x160a676c13d0272 0x16bc67acb5b0a0a 0x346648888f89a13)))) (q (q (q (w 0x2f8a643c40b190d 0x1d3c33f85bb09aa 0x135601b88f30be2 0x9142cd86770e95) (w 0x19de14e8a66848b 0x20c2692c2270669 0x162a69cc037007e 0x27b41894d4f84aa)) (q (w 0x30ca6a9cd6b13db 0x25ac2404c33811a 0x1eac1548b7292d7 0x7b26c1c5f10d4e) (w 0x7b62af855b07da 0x362623184670d6d 0x1d2a6d8c9110b7d 0x16ec231859d1712))) (q (q (w 0x14bc6c44db38b7e 0x1dc430d855900de 0x125424886b48ab3 0x2b9e2338ae69b13) (w 0x169a6dcc98b0649 0x5c0ca4dbb8332 0x231a00bc1ef03e6 0x157c2ad83ed03b2)) (q (w 0x24941708c2a832b 0x185a463c213064e 0x1cd42dd4c2b8542 0x36fe62a87aa9b7b) (w 0x370627184eb1b61 0x2a6c00b842b11e1 0x183c33584630ca2 0x231c17085f10d6a))))) (q (q (q (q (w 0x249415383270376 0x222439a8c6a802f 0x297463384d891e3 0x21c4f24a5d89da) (w 0x27964ea87aa810f 0x1f2a633c91116c9 0xb7c17c8a5b0932 0x2e3e5c787aa98d7)) (q (w 0x2c2a6e1c9111535 0xdc4794dc582ba 0x372628285ca9b8f 0x1eaa6e5c2211949) (w 0x17e4599416382c6 0x163c21a841a9b9b 0x2a843ae89f29b9f 0x37324f9c48b11e6))) (q (q (w 0x285417280371406 0x20cc424881b1b9b 0x26543748a189ba3 0xdcc2168bee9433) (w 0x12cc09885dd0766 0xdce24c84b10bbe 0x1ba216c1810401 0x2f725f7c88b1222)) (q (w 0x169421b4bdd871a 0x374e0c08a0e886f 0x1502496c9111259 0x17d41fa8dd58932) (w 0x376615b83b89baf 0x375c1fa87cb17de 0x221c1138789006e 0x376e4198dd10452)))) (q (q (q (w 0x2fba6eec48f10fd 0xfa44364ddf87d2 0x1f2c2fb84990a82 0xdc0b7816d0f12) (w 0x37446ed8a791066 0x37860b287aa9bb7 0x374411387891bb6 0x37866f087889bc7)) (q (w 0x376c0ab8de314f1 0x96c1994dd19ba2 0x377e6ef87889bb7 0x378e12e825b1361) (w 0x35724afc95f0651 0x256c2ae84b30a56 0x1a8e35186a50c36 0x2382505c5911415))) (q (q (w 0x9c0d148e187da 0x2afe2d08abe9bcb 0x379e01b82bf15f1 0x16ea216c1b30859) (w 0x371c34e4de9835a 0x37b62468b629bd7 0x183a6f7c4230b3d 0x37ac19246518ca2)) (q (w 0x20cc01b87ab0536 0x5526f5c8491036 0x280c6f54df181be 0x299a6f5c8490c0a) (w 0x181401b8df38412 0x222a6fac7ab0536 0x17a42c885a11a32 0x37444468833006e))))))))) (q (q (q (q (q (q (q (q (w 0x37de08a8aee9a33 0x181c100887f0366 0x2f8c0c081a50c1e 0x315433f80e101ca) (w 0x220442e85f115f2 0x8f414d80370fce 0xa6c6fa8d191112 0xb7c302881b0f56)) (q (w 0x20cc4248deb05c2 0x236268cc8491406 0xdc5204df5806e 0x1ace1ca86b29483) (w 0x1a145f1842d0589 0x10b611e80370cf2 0x1aca6fcc5a10bd1 0x12c4573823b083e))) (q (q (w 0x256c1638ded0902 0x1a943428967085a 0x222c4c583250d3a 0xb8c40d80371102) (w 0x21240b08605091a 0x181401b8bb0883f 0x58c1f4895e885b 0x319c44341638c0a)) (q (w 0x58c3c4822b0d67 0xb0c28d495f8412 0x1bbc51e89410902 0x25dc494877112c6) (w 0x36644428181073a 0xdc5af852b0a8a 0x27a44af86b31066 0x18144198485006e)))) (q (q (q (w 0x58c3c446b39116 0x221c20f82090456 0x1f2c5438161085a 0x206c01b898b0d66) (w 0x12144248dd1111a 0x20cc43f886d1a32 0x16bc5df8162883f 0x824285822b0f12)) (q (w 0x179c295873882c7 0x221c10483090b5e 0x27a40b1888707ce 0x1e220b1c605090a) (w 0x10b41f488870456 0x58c3e5816112e2 0x181424280370412 0x2d7c2f085c882c7))) (q (q (w 0x1502216c50b13de 0x10b444383e71406 0x1814242803713d2 0x222411c8abe885b) (w 0x259c52082c71bda 0x1c12359c0370d0a 0xa6421483b503ba 0x4c409984b30962)) (q (w 0x18f437b8325064e 0xb8c0b086b30d3a 0x58c21687cb150e 0x21b443f8605083e) (w 0x21744248d19090a 0x20cc01b87e71102 0x4ce6e8888d1036 0x17b402783cb0281))))) (q (q (q (q (w 0x1bcc0b6826704ca 0x2874496404f860a 0x1f2c0af85e90b22 0xc1444585fb009e) (w 0x99c2f4404f8f12 0x57e18283310283 0x8a44438227009d 0x2234099815f1036)) (q (w 0x2444523404f9ba2 0x221c104803710da 0x2e820afc3050452 0xc1c3e587ab1222) (w 0x58e44585fd090a 0xcd463681571bbd 0x57c01b886d02c6 0x37444468133009e))) (q (q (w 0xfd42a0404f9066 0x58e246854082bf 0x22340998c13009d 0x55c5ca41dd9ba2) (w 0x16bc15b8333175a 0x824113878907ea 0x99658c88870c02 0x31b40ab815f0f11)) (q (w 0x18041828265066a 0x121458c8887006e 0x2234099804f03ba 0x1302027c8331ba2) (w 0x740fb84dd0376 0x1aa431880f1002a 0xa0c5f1823b1842 0x4ce01b818d04fa)))) (q (q (q (w 0x57e2f886a71779 0x19fc11d8cc10d0d 0x20ca0eec0370be2 0x2124446881b1b9a) (w 0x1742b1802e84cb 0x8b43c4405d8986 0xa840c1827c876b 0x13621e5c60f0543)) (q (w 0x60c53e441f8982 0x10a60da81b90316 0xa40b6802d02a9 0xe0c2748a8706ce) (w 0x177a014c1070986 0xcd430782df0a6a 0x454089816d0c0e 0x217443f8a870916))) (q (q (w 0x22142fb87e71102 0x1f2a1b3c2090052 0xb7c175833502da 0x60c44183670592) (w 0x8240c0818d0316 0xd9e01b81f303ee 0x10b63e5891115bd 0x18f62fb815702da)) (q (w 0x29d4359c4670959 0x8e42cc89f3079e 0x24a44ad82c50bba 0x17dc566899512da) (w 0xf2a382c48b006e 0x181c38282e9057e 0x21b443f807f0226 0x1f9c440885d0086)))))) (q (q (q (q (q (w 0xdc2fb85f10cfe 0x2b040238a7c8797 0x7bc43f818b0306 0xb7c17483350412) (w 0xd9c1e582cb0592 0x1bbc3f3888110ba 0x2b344ca896d1252 0xdc2fb85f10cd6)) (q (w 0x1b44209847c86cf 0x1664293860f0726 0x44c2ef85dd0a56 0xb04150887f0916) (w 0x15cc3f388810586 0x2b344ca89290dde 0xdc2fb85f10cfe 0x6ec44281b50366))) (q (q (w 0x17dc2458a968587 0x1a1c11c887f0797 0x2332209c0370bee 0x63444184c300ba) (w 0xb7c19a820903ea 0x17c4335881b0826 0xdc44685f704ca 0x20cc0dd88850366)) (q (w 0xa0a02ec04f1002 0x8e41e54413946e 0xf2e2fb80370d0e 0xb7c15e8bf10665) (w 0x1740f5887f0796 0x18f41b382c300bb 0x206c01b85f10cfe 0x994419804f1002)))) (q (q (q (w 0x7ae445888d0bee 0x1f2c48882eb1845 0xb0e0b7816d0f12 0x7bc57c818b01e1) (w 0x183c10482970c62 0xb7c17483350666 0x19ac566896d058a 0x21fa174c0370be2)) (q (w 0xb044f083678916 0x1f9c44080bb05d2 0x17dc2f8867f0542 0x12f2174c037047a) (w 0x183c14b86a909aa 0x6ec0da82df0666 0x27541748aef1482 0x1d3c478857f0542))) (q (q (w 0x23cc4b68a110cfe 0x8f41618acd0be2 0x222c0f588890e6a 0x206c01b87e71102) (w 0x994419804f1002 0x2a1a0f5c88d0bee 0xadc19942c382da 0xf2e543830305d3)) (q (w 0x5b417444d58586 0x166616f82eb0f96 0xdc566896d0592 0x1f2c17583728c63) (w 0x190442e815702da 0x2b344ca892912b6 0x18c402e80370bee 0xdc2f8867f09aa))))) (q (q (q (q (w 0x22342fb88331036 0x9942b981eb0b6a 0x14fa02ec04f1002 0xfbc2ef82c5036a) (w 0x1d744b6846908ca 0x2b346eb8a9b0a82 0x220442e851311e6 0xdce24c85f7006e)) (q (w 0x135601b81bb1495 0x1e243e583730f55 0x22140ab816f02da 0x37c21b9c5f709aa) (w 0xdcc1e5453f80e6 0x17dc3438889047a 0x1742cc8889047a 0x200440d883303d6))) (q (q (w 0x176132888d009e 0x2fa20f5c4c109b9 0x8ec53e86151b5a 0x136425c8c9e84cb) (w 0x6342d085cb09d6 0xdc40d897714c6 0xf2e681888686e7 0x16022ccc11510fd)) (q (w 0x12f4318c57d1bde 0x185c354863d8e96 0x1c1614c86418c1e 0x167239cc4c3193d) (w 0x11ac4ea8afb0856 0x83c30b874b0266 0x25045f182bd03de 0x19ac33f88db14c6)))) (q (q (q (w 0xdc0c685f112ee 0x21b2099c2e10c0a 0x541078a7d00fa 0xa0c15e81f703de) (w 0x1f9c440885d1282 0x138a478c2e1006e 0x24b626185891416 0x11c2a182131265)) (q (w 0x221428e8519075e 0x8e415e8a7d125a 0x185c396803710ba 0x25063f382e11102) (w 0x212430284c31b81 0xce24afc98b1116 0x6ec28e8aef0096 0x250457c895f110a))) (q (q (w 0x5fc30786a9097e 0x23c40c0818b0306 0x2914335867f11b6 0x15cc56685f112ee) (w 0x220c1708605006e 0x37ac445898b0266 0x200402e85d31092 0x1f9c419881b009e)) (q (w 0x37da19cc85d1102 0x2dc20886130372 0x28442be85810b2a 0x10463588037159a) (w 0x2fbc4808bc70a35 0x3c430981670096 0x12f40dd8aef0166 0x18d4354872d0822))))))) (q (q (q (q (q (q (w 0x62c0bf860f0c2e 0x1a9c33f8be30542 0x2b342f88af9148a 0x4cc19c8889047a) (w 0xdc3f3888110ba 0x174c02788011036 0x37ac170860500ba 0x262c44588491066)) (q (w 0x221c1098dbe8267 0x127436a84c50a8a 0x134c2d08d291bf2 0x109c2158ac28673) (w 0x2dc2bf859f10fe 0x6e416080150c26 0x185c0f781f50e96 0xa6418f831d02fe))) (q (q (w 0x222411e8be3050a 0x2844335867f0672 0x21740c68acd0be2 0x174c01b87e71102) (w 0x1f2c17082df0c0a 0x1c8a05bc5b505c6 0x1eac6ad816718be 0x12e42618453110a)) (q (w 0x27a428486d50b92 0x37e42958485093a 0x220c30285a11a52 0xc7464087048673) (w 0x8f4170803704fa 0x184c089887e884f 0x12f40dd8aef0b32 0x185c354874b0c62)))) (q (q (q (w 0x62c0c1817f0c1e 0x2844335867f084e 0x222411e8acd0be2 0x220442e80b70672) (w 0x18142e980370fce 0xb8c3e582e105be 0x21246f581330b6a 0x13c400881b1066)) (q (w 0x5bc3c440b780ba 0x54132820d02aa 0x1f9c440885d01be 0x104c0218073020e) (w 0xdc16481ef03ee 0x13b41e54133831a 0x7d426d820909d6 0x340a106c015003a))) (q (q (w 0x6444381f50412 0x136426e84eb09da 0xa0c61587090982 0x6e40da8265041a) (w 0x220442e88850266 0x4ce0c680370fce 0x41c06f82c302a9 0x7dc209826580e6)) (q (w 0xb0e01b81bb0592 0x6e40da820d1411 0x217416282a1050a 0x63401b87e71102) (w 0x83411e8132841b 0x19fc53182c3110a 0x25dc0ee896d0cd6 0xdc0c68acd0be2))))) (q (q (q (q (w 0x16242c889e48267 0x130c4bb88db0472 0x25b433582c3110a 0xdc2f8867f159a) (w 0x7762fe81331106 0x19fc0ee8a3704f9 0x77601b85fd0be2 0x27a4106caa71499)) (q (w 0x14ac29885eb110e 0x29f438384bf1ab6 0x2a1c18385990c26 0x10a449682c9110a) (w 0x217411c823b04ea 0x15cc01b87e71102 0x60c0c581811106 0x13ac2ad88868587))) (q (q (w 0x26dc2718a2f0a56 0x6cc0f283398986 0xb0c26a82c5110a 0x4cc44181dd0302) (w 0x236c5668a4512da 0xdc479873112ee 0x28dc5f141338bfa 0xb0e14b86f283bb)) (q (w 0x42405987cb15f2 0x7740c5817f0c26 0xb1415081b9036a 0x4cc444823d1482) (w 0x2b342f8896d0cfe 0xdc3f3888110ba 0x13c400881b1066 0x222c2fe80b700ba)))) (q (q (q (w 0xc142a28b348267 0x1e220eec4ed110e 0xadc1b942a198da 0x2a1c1838c6c86e7) (w 0x7d410482150f12 0x29041e5c28504ca 0x19fc1b98889047a 0x2b342f8896d0cd6)) (q (w 0x180440d8037031a 0x34a21b9cb19110e 0x12e41828d5b0a56 0xd2c3ac8b548827) (w 0x28f420986d50692 0xdc11c82c50d16 0x22140dd85a11632 0x2004419805d0e72))) (q (q (w 0x1dac2094427809e 0x1ce44428427136a 0x2c644438601006e 0x17405b83731106) (w 0x4cc419804f1002 0x19ac1e58686884f 0xdc30085f10cfe 0x13ac60b43cb847a)) (q (w 0x2ec309872b032a 0x12e42be85810b22 0x18042e987e710ba 0x3262298cb19110e) (w 0x14c429284e30a56 0xf2c0c0818b03ca 0x221416281b30372 0x1a1c4b68a110e62)))))) (q (q (q (q (q (w 0x8f456688f309aa 0xdcc44184271112 0x200440d8833006e 0x2c644438601009e) (w 0x4ce05b805d0266 0x76c1b9c1b503dd 0x17f46d843cb806e 0x1d411244279116)) (q (w 0x13d43228a7d0cde 0xa0c00a842709da 0xdc3f3888110ba 0x2cdc445818d0632) (w 0xaf40fb81ef0412 0xf2c46d82df006e 0x77420f4075831a 0x7da0eec5730a26))) (q (q (w 0x6ec112caef04ca 0x30ac38481dd110a 0xf2c03a827d050a 0x25dc335867f14c6) (w 0x220444585fd0be2 0x1d60c680370fce 0x136427582b71639 0x25dc5318c9f0972)) (q (w 0x1d458c88870c02 0x2dc02e8833006e 0x200440d818d0266 0x19ac1124075809e) (w 0x2f8a0eec0370be2 0x17f42f8867f143a 0xd7a112c0371116 0xf9c1f887270d5a)))) (q (q (q (w 0x180426d855f032a 0x1a0c07082ae832b 0x6542788647189e 0x15940c681f5002a) (w 0xa1414b81dd0376 0x298c39883cb17c6 0x25dc479866b0cfe 0x2c6444386010be2)) (q (w 0x222411e82250b6a 0x220442e818d00ea 0x206c41980370fce 0x1742e9804f1002) (w 0x4cc16f80b70632 0x21fc023848280eb 0xffc2dd81ad14fa 0x130c2c4858f0b22))) (q (q (w 0x1bbc3f3888110ba 0x8e44bb88db1252 0x19fc141801503de 0x13c40081f71036) (w 0x20cc01b85f10cd6 0x29f42c88de8832b 0x147429580470bce 0x275407842af9ab6)) (q (w 0x162438385910c6a 0x221415784b9097e 0x2cdc1418015032a 0xaf40fb81ef0412) (w 0x217411c823b057e 0x291416f87e71102 0x25dc46d867f159a 0x17f42f8866b0796))))) (q (q (q (q (w 0x89444480371116 0x2dc09980751106 0x20cc40d804f1002 0x287413e40f180ba) (w 0x17c433f881b01e2 0x20cc01b888b0bfa 0x356c0238ab481e3 0x76c0f089330a36)) (q (w 0x16445ce4195806e 0x11c2f385431266 0x356c28e852b075e 0x185c354872d097e) (w 0x22140ca8a7d0c1e 0x8ec15e8275125a 0x1f9c440885d0472 0x220c16f85d3006e))) (q (q (w 0x15cc0c1818b0302 0x16ec2aa8542844b 0x179c30a85910e5a 0x147429583af0096) (w 0x185468385d31ab6 0x9940598933032a 0xdc3f3885d04fe 0xbd20cac2df0b32)) (q (w 0x65211dc6910212 0x2bbc0148885146e 0x19ac5668a451106 0x25dc46d85f10cfe) (w 0x2212014c573006e 0x6cc0dd81e50672 0x291444182250052 0x236c2f8866b159a)))) (q (q (q (w 0xdc479873112ee 0x1c22014c18b0302 0x5fc20884bd0c2e 0x9940f981db032b) (w 0x19ac3f3888110ba 0xdc11e8aef0be2 0x28dc6f341e58bfa 0x8f4577851303ca)) (q (w 0x183a0f2c5fd006e 0x2cc499860703b6 0x220442e8a9d04ca 0x17c433f866b0fce) (w 0x166451b80370bfa 0x17f457781e5110a 0x796444823d006e 0x6d40ca8a1d15f1))) (q (q (w 0x222411e81e50376 0x3c40c581830052 0x220442e888b0bfa 0x206c41980370fce) (w 0x2dc02e804f1002 0x2212014c0750266 0x222439c89b50826 0x3c640d8239047a)) (q (w 0x1ce46948d2f1bf1 0x17458c813305be 0x1d44418029016e 0x796384863c832b) (w 0xf9c1fa80150105 0x6ac0d781f50abe 0x6e40f286290c2e 0x9f414281dd0376)))))))) (q (q (q (q (q (w 0x28443f388810796 0x17c433f866b159a 0x180401b88f30e62 0x82410a82a08107) (w 0x6ae01b826503e6 0x185c17386f30f95 0x14020eec7e71102 0x7842ae855b06ea)) (q (w 0x8ec63a41e183b6 0x18c42cc81e10c8e 0xa5c0ee871b0e96 0x220457781ab1bce) (w 0xc642e9881b0fce 0x2c6444385b505be 0x1cc42f8866b1422 0x2b3452280f111e6))) (q (q (w 0x19020d5c883006e 0x60c0d581bb036a 0x65444480830316 0x2b345228a1101e2) (w 0x20cc01b87e71102 0x220c09985d31036 0x13c40080750b6a 0xa458c88870c02)) (q (w 0x15b2014c0b700ba 0x285440d404f8a8a 0xdc6c1405d9092 0x222c41982e50c0a) (w 0x130c4be4075911a 0x2de2758c888107 0x3c634986e508d9 0xa4a099c3f71ab1)))) (q (q (q (w 0x6ec162419598d2 0x1814595815e8357 0xa3c02a8cf082bf 0x57a0dac19918fa) (w 0x181401b88f30eba 0x223443f848b05ca 0x1d6424883300ea 0x1d20afc2611a45)) (q (w 0x1aba03ac8491406 0x2ff455c41dd84ce 0x1a7444587ab1222 0xdc30288f30e9e) (w 0x10cc54841e19066 0x9342d4858b0522 0x85625d858083cb 0xde2112c1e1110d))) (q (q (w 0x212211dc56d16be 0xacc0144225844a 0x114c57687ca84cb 0x142c2e6848513d2) (w 0x8245e485af0072 0x236213ac0291066 0xb7c2f642a185be 0x114c54d88d9090a)) (q (w 0x2f242d785630b9a 0x221c30280370412 0x1362157c8330052 0x12ec4bb8a631b42) (w 0x2f2456584eb1112 0x220c2628833006e 0xaf64428029036a 0x161c61782570835))))) (q (q (q (q (w 0x95e2d08589133e 0x1792157c2af0579 0xa42a28275128e 0x221c1128265055e) (w 0x89603a88490c0a 0x20cc01b82971be5 0x244458042758c0a 0x36cc19442af8bd2)) (q (w 0xaf6302869d0e9e 0x121c39884671715 0x220c5b788f300de 0xbd6445888110ba) (w 0x1e2411088f31279 0xbd40cc8205011a 0xdc436887f07ce 0xa42e986051066))) (q (q (w 0xce644582750a26 0xd7e01481991b31 0x87410b865114b9 0xaf453183290976) (w 0x13b447989770d3a 0xdc3f388811106 0x222c302802904e2 0x9d41af42bd9066)) (q (w 0xa5c19c8885057a 0x89403a85d31092 0xa9c48e42759002 0xb841948d3f07da) (w 0x236434e8731127a 0xce6302803711e6 0x21b443f83e705e9 0x20cc2898605006e)))) (q (q (w 0xd7e1f3886c85eb 0x181401b88f3127a 0x20cc17a81b50412 0x174c44580291002) (w 0x118c2c8890c85eb 0xfc429581ed0bce 0x236449e8d3f05be 0x1814479873109da)) (w 0x3db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(9,3925385817382702776456505317245334546639101966),(11,1267249140149159756276875935756908418350896809122681723580180106330144),(17,7674741838959682371724),(20,12483739734),(23,1044962122311057582),(27,516155),(28,139104396075228),(31,102816552321087),(38,124824321182498850242396171),(39,1139543212648169648),(41,792729753094414482),(42,96768768655499),(43,129207784038539),(45,129207784136843),(46,105565330784313),(49,2028404380540865417948601748922374),(51,703177750965524787600633831443),(55,544983938792669216),(58,138551351525462),(65,1094503917570801798),(67,842269899086766219),(69,788223404419457159),(73,1058449279075877039),(74,11677450286),(84,1002755310541218761608228102150),(88,105565330817087),(91,136905573081177),(98,846779546229465235),(101,8707921672960638042283),(104,6899870495975064780863),(105,567622228614306620084212843141113282011162),(120,2434136767347830231678982132613144),(144,846779545692643467),(148,950360688727310483),(150,264157013802066686670622294039328351149793957090967577),(151,1062978719843827886),(153,132505379938449),(160,139102986404025),(164,673463562802440916150167601159),(169,129758143275051),(175,1121528264047132851),(177,4722776354420362051613),(191,1819509227992186914),(201,10846928735012546469894),(202,747771401068255863990991052814),(212,7302553858654636807934968194465862),(213,94904624722236330264117295),(218,1040432681274704047),(219,264949393987743655112111964166),(223,13355924648406880313355),(224,10994520702001000833034),(225,10994736881380318609451),(238,16980476089),(239,139104932520041),(240,9150670530330487169056),(242,1139544311220076727),(245,108211921663782136048042022),(246,2821208983057148337879654993075631510973071392),(254,36574286102333437243555865),(262,1085497268072161446),(266,13651108587333000773682),(273,134156727894237),(274,7084387490049943060512),(285,1139543212715114672),(289,1378133375436873746),(290,36272091640008663909163026),(291,1378164162030886930),(293,15637487750),(299,9335174031210079256759),(306,136901681422422),(308,2332742054721546701969483549163546),(314,74960485203602554587824160),(317,299612924493241328095237185553),(320,1135039060446134318),(326,828762948696924295),(336,6973445756352802979872),(341,106115490046112),(342,139101174423712),(343,76473708774667526999621664),(350,337598327063285001652069462878014717411360),(353,139101174210617),(362,1099011912359174291),(372,136902151209120),(374,123617277192009961460531234),(378,42041865986167710398499619825267359776),(389,9335137998014611202235),(392,139101174423697),(393,828762948495360138),(395,14351855154360691900462),(406,284753715345052500817749450778),(412,168800160858396484364908230550119535362080),(418,14794739153262386675778),(426,12953510045),(429,12322888955985366491143),(430,1035931830493569198),(431,7584006225),(432,846849518089030855946956030024),(433,827042477460455760500823244872),(435,8389369942),(440,27808540869951695685419030),(441,91276187042908412123127846),(444,1139540462124204220),(446,13208386729564038815782),(449,127008761258150),(450,1121528813870252208),(456,8892389116999019921579),(459,27506309356490795795062810),(460,13651113095330339184727),(461,100061531529270),(466,262466865186225991416331452422),(474,1085473624947343376),(476,12953518237),(477,126941195970631135958482956),(480,129207784546474),(483,53198639723788536736989320),(514,6973711533054328791094),(516,3936251688831021646868733900778557884997058589),(522,846853145309220565352855535686),(524,6936818041062713122950),(532,2028404386284037923464322595741730),(534,74959156776787483763916832),(535,127243722573444371188432916),(538,133605831123122),(539,136905506881729),(569,2031833),(570,6899911046514189877382),(589,2515266406971510306941989988876316),(599,284754017687187878264692801561),(603,1139544862251368636),(606,194620672491619),(607,194621209362531),(608,194621209395299),(615,299613227610234533880162254882),(626,1044962122311188519),(635,103366643826731),(637,16617195862012035674642712044056494086),(639,1085473625686147217),(641,13282196226605859799080),(647,76171477306280015973630128),(650,9298249016208954138736),(655,316947410474810426097557692478),(671,87971265175567),(672,576511335207518240),(673,13429788193594314162220),(683,846779546028163211),(684,551278704514304238297966990054783237734432),(688,15906709713),(691,247606446115854679850090774538),(705,76171514199768163258138800),(717,1675405039932162132),(718,1675407238955417684),(721,22482518078),(723,1117024664487215270),(725,4722780864068645797914),(737,1135033558256771143),(739,9150404751430072582169),(746,139104530219186),(749,940890953411425507378065145907),(753,264950301641537240492568870991),(760,28992077886),(771,14351864145614343323654),(772,1427696060410953762),(773,14499438098204019736582),(774,14647012050793696149510),(775,1747451633954258978),(776,282280554242609088729612304402),(777,14942159955973048975366),(778,15089733908562725388294),(779,1842027226129039394),(780,15532437764030356406310),(781,3481969),(782,12654745688531666354198),(783,3547451),(784,2596457948433337581060219975884860),(785,3350793),(786,1769969632091111458),(790,3514641),(791,3547409),(795,3547417),(797,3350811),(799,139104664256712),(801,3547421),(802,1787984030600593442),(803,1805998429110075426),(804,14757683523982302036014),(805,1058448728716075162),(806,14905257476571978448942),(807,9150675031733708955702),(810,487301465229079083184048208329127470645254),(811,3350823),(812,3186987),(814,163425616307353245215308726278),(815,3350827),(816,11843088944889862635558),(819,4722645731887884320782),(821,3547439),(822,34759975017706604842237978),(824,1121523862913605782),(825,1801471740409700370),(827,38690090632502035633012768),(828,3383607),(829,139104597278905),(831,3547447),(832,106115154362506),(834,3383611),(835,576493741612089370),(839,14020088512500852293692),(841,14499591248083033849922),(842,128452353245149422426865676),(843,126034501605920164077453324),(844,126034796753829742013726740),(845,193524852006992),(848,4888645085047202400040100240490528),(849,794833976715857056375408820256),(851,3547457),(852,3187043),(853,2028448957264014187361744988487686),(854,3187015),(857,12987084355170455912521),(858,15052993570294320398402),(859,14942313105852063088706),(860,12064621030353373036610),(861,136903694917816),(862,562999987106463776),(863,3023201),(864,12987016785231180177425),(865,100949254004974105169363023),(866,1562793056464879630),(867,106115422896285),(869,13355924648408021327914),(870,819750795531894807),(871,3514703),(872,3187027),(873,309519165923766788373264859153),(874,134156727894228),(875,792320313167227029267520159773),(876,38688873214956512068501518),(878,38689020824938449124016198),(880,3514711),(883,38689426653311919024750614),(884,3416411),(887,3514715),(889,139101174431901),(890,23287824446),(895,102266258841655),(896,38689574245281106435366974),(901,1094477526137757831),(903,299615645461891774238419107865),(904,128654538793115),(905,284758551638698843234070356047),(910,3383659),(911,2973999),(912,32342381650910976496189482),(916,100059182276637),(919,21542993982),(921,1035929081647349934),(922,1135040155125456982),(923,911199132516133065542171492400),(924,1139547611231772903),(926,9335133471323024908448),(927,1860085060180271202),(928,2353044269853599608671035514503206),(929,3449203),(934,11326598117525976858630),(936,38690090862199362336251929),(937,12322934004626561294410),(938,61816607172050968150277726847409750098),(941,1504253408134668358),(943,133606435250386),(944,9298244509318241714380),(945,136903694721208),(946,1630397080600928354),(948,1094473127419191359),(949,24361566270),(950,25569525822),(951,129758144512204),(952,28455206974),(953,103367400792108542938767439),(954,103366643826845),(1102,15680799886141133815856),(1110,102816686727318),(1123,4560937975799273617602657747178606227630604320),(1124,1080959577744744497),(1125,1504264403250921542),(1126,1135039063265132714),(1127,842274297670328455),(1128,14832836817),(1129,3383655),(1130,153521189446297461233054695446),(1131,2941231),(1132,4722659250934311682080),(1133,3449209),(1134,2596448045819606860651415803920416),(1135,136905506881719),(1136,2292159898610926742703634253226018),(1137,1094503917638443206),(1138,3383599),(1139,105565331505215),(1140,316947410068982056475947171862),(1141,38690090862202111517982752),(1142,963152110539021030930667094022),(1143,38690090862199911957856288),(1145,27717009470),(1146,113643749955257344492838937),(1147,842273747645841542),(1148,4722911482202137542712),(1149,1121528814205984976),(1150,576509136184262688),(1151,316949223900487379383126261798),(1152,96718234826095207838384153),(1153,1080990364070625361),(1154,136128068501605072126751667837006543773702),(1155,3481959),(1156,105565330784319),(1157,4722911475605067776056),(1159,15200693644017212915768),(1160,2031705),(1161,12987052814028199165977),(1162,307044495029306091031447011394),(1163,4722875446807511941168),(1164,2596457950851484363689409118781496),(1165,103367622207080622914215958),(1167,1058448728514674830),(1168,91277699689437103546294314),(1169,1094478076094898346),(1170,792320314938127972791786790944),(1171,131951865233501),(1172,28723642430),(1173,101167351095319),(1175,105565599940671),(1176,102266795728959),(1177,91277847263391892245962766),(1178,102266258858047),(1179,991321),(1180,38690238400125353480118301),(1181,911162559004888571988586995760),(1182,1020099166546521173416250572832),(1183,1094477525801844870),(1185,13423141001),(1186,576511335744536638),(1188,37781330205425513064038426),(1189,2596309380213084992759750101123104),(1190,1139543212648366288),(1191,1139547611231568050),(1192,851266649557827642),(1193,316950433453550337914185416736),(1194,4464621031972453687313),(1195,6715272446999947296814),(1196,96718788228420168709439520),(1197,3514721),(1198,2892097),(1200,3481935),(1201,3449143),(1202,309520072064607570598071566368),(1203,3383643),(1204,2892123),(1205,227808473021303582470382632986),(1206,3416379),(1207,3121499),(1209,10537361542),(1210,247613398103517356856353030178),(1211,28186771518),(1212,3481903),(1213,2596309380213084943215205592334350),(1214,127008760971398),(1215,2629943),(1216,3449175),(1217,3383639),(1218,3088727),(1219,38689426536200734446575630),(1220,26599578134329822517215302),(1221,1116998272918667321),(1222,1040432131183337622),(1223,1116992769119412278),(1224,136351656386614),(1225,2892119),(1226,3416445),(1227,16617114724944771795730637837180223498),(1228,2810177),(1229,106115556360250),(1230,14315123807345938333762),(1231,1139547611231617208),(1232,1139516821147631770),(1233,103366643826827),(1234,27808540770861508565794848),(1235,78624410157102),(1236,12550627462),(1237,4169450606598625550368),(1238,12765628834200420999194),(1239,1062978718233223343),(1240,1085473625686343855),(1241,136902151200928),(1242,1139547611231699122),(1244,3383631),(1245,2892111),(1246,1121530462130938039),(1247,2842967),(1248,34760011924706101771681818),(1249,9298280537558256320614),(1250,34155991790799201449361446),(1251,299616552525078768995010813969),(1252,1139547611231748312),(1253,1121524407836917846),(1254,16644571265),(1255,136351656714294),(1256,1139547609755197624),(1257,8523265060698026549423),(1258,1693419988129865753),(1259,1040432681274720431),(1260,1040432130981970062),(1261,1089997560506671187),(1262,1134992872366907451),(1263,9297942725251046023214),(1265,136354877939814),(1267,1117025214578606256),(1268,139103053611165),(1269,16644964481),(1270,842274297670393994),(1271,132505715417264),(1272,138554573168849),(1274,792320313167227027617648738321),(1275,6494024117452704669832),(1276,3383667),(1277,2454451367623817491130021256298518),(1278,37783396492987538130534425),(1279,12550873242),(1280,316950433453554850310979551288),(1281,5771894817),(1282,8633918497494601515146),(1283,3122240455364105195389349438561857214248787978),(1284,247607956756593337525648572422),(1286,113643749955256794804297784),(1287,129204361674891),(1288,3416435),(1289,34760417784597621097512998),(1290,47283362537527),(1291,12282159242),(1292,8458366497383761163934009743867930),(1293,13651153631026661179442),(1294,136345213673527),(1295,153522700935622380045549748238),(1296,136343804387383),(1297,9150422825756194070571),(1298,1585329197147226129),(1299,1085473625417687185),(1300,13208332681418425950255),(1301,13023977843318680387640),(1302,38690090848697359949873208),(1303,1139543212648317098),(1304,53174251825758666165072948498203607072),(1305,13577380161131920097297),(1306,14027415690),(1308,11843088949288446083094),(1309,139100838338653),(1310,3481963),(1311,16980476124),(1312,11585073225236054728730),(1313,13355929156954310008879),(1314,3416427),(1316,139102985756733),(1318,1085497268072218825),(1319,886441541578812005919631360070),(1320,1135040155125456974),(1321,96218408665137),(1322,13873000952519625211960),(1323,1139544860908855483),(1324,1139547609688088764),(1325,14020088508102268911676),(1327,9150449786876590481433),(1328,13577366650333239574576),(1329,3449191),(1330,121510599164104),(1331,4722659250934043246624),(1332,119311240364231),(1333,16712007896),(1334,8855301915235832389696),(1335,930969599781064652067789275161),(1336,95663484682265),(1337,4169378540207890579470),(1338,2028466290842674116885172300431366),(1339,1914089222441615402),(1340,12953452704),(1341,1085497266327126161),(1343,1094477526070509718),(1344,1094477526070542490),(1345,1139543212648243404),(1346,1139547611231781084),(1347,85767678812187),(1348,16913006721),(1349,14564253847),(1350,2028466291749516060052333485178886),(1351,1657386792527913033),(1353,4169450597799847788561),(1354,1094498968359362743),(1356,4612231017210124419128),(1357,576511335744389152),(1358,93695994050526330485137430),(1359,4722780864068645896254),(1360,562999986703908926),(1361,693282995252667918627511648273),(1362,36574175471417936736157721),(1363,127007620407462),(1364,136905573990589),(1365,96718677547956825762299933),(1366,100063276326966),(1367,139100771729562),(1368,262474119589653374185372729350),(1369,38688873246482259215908886),(1371,132502963167313),(1372,62480206769714182103696266515259326489),(1373,32342381650910976496230442),(1374,16443203754),(1376,1558314196654440474),(1377,38689020838453646253621274),(1378,35063091961364546388115530),(1379,134706483708114),(1380,16309305554),(1381,136905506963639),(1382,27918336062),(1383,4722722307926835838990),(1384,1094503917571096746),(1385,4722929496601989447742),(1386,38689020838445948128845853),(1387,38688873214956512337248288),(1388,96768767614991),(1389,856755455849084218238610710554),(1390,136905506832567),(1391,4722929481205739159581),(1392,136905574211810),(1393,133603012305043),(1394,75264635322574957228515506),(1395,12987084355169583439904),(1396,100066296061976),(1397,1504317179809054790),(1399,4722645738485490991130),(1400,1657386792527921231),(1401,4722776358818408562717),(1402,1135012671428460607),(1403,103916131205270),(1404,4722645736836559159318),(1405,414379548592291865),(1406,8670987639222433071242),(1407,106115422945440),(1408,995365892299145248),(1409,8855306453475109773486),(1410,38690238422652148112670768),(1411,106113609965617),(1412,139104530170044),(1413,37782916756028488824389661),(1414,15975159621249294188566),(1415,70729023338891939286564911),(1416,109413756493959),(1417,12483674158),(1418,2292107901804066561900119276527630),(1419,1139547611298758872),(1420,139104932995265),(1421,9187564043226314096814),(1422,1139547611231748280),(1423,106692426240241958979567648),(1424,1855553421395558480),(1425,2434166482744992868098160277864488),(1426,127558852821192),(1427,4722645739035850784794),(1428,1121530463808970968),(1430,102266795712559),(1431,106115489857593),(1432,38689020824942297481789462),(1433,4722659250934311747616),(1434,139104530301116),(1436,264946977058585755721895387150),(1437,1540278906819895321),(1438,316947410068982056475947171866),(1439,309521584070549424159477661725),(1440,16617195862012337906097615151594356742),(1441,139104597278877),(1442,1139516821147631786),(1443,1139543212648317132),(1444,6957492958207785945055953966006304),(1445,277330306866276256178097160226),(1446,284758853980834210783664201807),(1447,309519165997517732023195992098),(1448,13577366650333239771215),(1449,136904768463032),(1451,1121528813870399688),(1452,940909693458729988909940834361),(1453,1121528814205984944),(1454,1062978719844114637),(1455,132506990485680),(1456,1139544861982597307),(1457,12765561280206010277917),(1458,508957341333971006),(1459,13023977838920902246448),(1460,1085495067505336465),(1461,1643868842524737570),(1462,1089933785140699151),(1463,544986137815924768),(1464,544986136607719449),(1465,11806208975238779568153),(1466,14905419598461042745378),(1467,114852565094406983399596124),(1468,132505110683753),(1469,121509726724252),(1470,1139516820409286813),(1471,1378133375638200343),(1472,103375480398456633684475911),(1473,136905506832571),(1474,1094504467595583690),(1475,819750799357239312),(1476,15089945614032249954338),(1478,38690238436154701194428448),(1479,4464526444286792155196),(1480,1058448728715903115),(1481,1139516821147566234),(1482,1661898637418561568),(1483,102816351076506),(1484,12550750362),(1485,106115489988765),(1487,12618036865563303231567),(1489,8633923006042299809963),(1490,213862662848611),(1491,37783211903933668177215517),(1492,9335142504913780211913),(1493,8928769129908672118816),(1495,96720891440974097103159328),(1497,864791193812328511),(1498,1121502422705299632),(1499,1139544862318362829),(1500,12282282134),(1501,15503646855),(1504,127558852821209),(1505,136905372664009),(1506,792320315380849830561017430048),(1508,139104932921527),(1509,139104932823227),(1510,136903694885065),(1511,247605538978759103909925765130),(1512,4722888963654916128830),(1513,842273746773524627),(1514,9663946781),(1515,136905573990583),(1516,103366643867802),(1517,102816619405466),(1518,15638143187),(1519,2170460491344738048905030718980125),(1520,87970997714971),(1521,11437499272096421175334),(1522,1777869),(1523,1094478076094898330),(1525,767558189680284468151704805398),(1526,1121502422705299616),(1529,1094477525197996179),(1530,7084112722640696229920),(1531,20871905342),(1532,3039575),(1533,693273019548548698589418889223),(1535,316949224232461206070567043104),(1536,13023977838920633810992),(1537,38689795660251534928904209),(1538,12618090910408166268950),(1539,12618090910408166268998),(1540,8965964399367460831366),(1541,309521584070549423609587621913),(1542,139101174431904),(1543,139104932790456),(1544,139104932823228),(1546,9335151512112900833489),(1547,136905574121665),(1548,2974031),(1549,139104932954300),(1550,8892375600151817486536),(1551,100953939833753197487767566),(1552,14315123796898765725730),(1554,14905419607257471377442),(1555,103916399575194),(1556,13651153631026661310546),(1558,38688983931451398062055450),(1559,133605831155925),(1560,792729752825897095),(1561,132502896590993),(1562,1058449279075868826),(1563,72846377854976078946623630),(1564,14564352146),(1565,139104597278899),(1566,8633913992245169733770),(1567,1085463728604979342),(1568,4722645732437975711782),(1569,136128068501602596246709990553058151620614),(1570,233104854622267),(1571,38689020838453646253965344),(1572,27506309415048039130251290),(1573,133603280773290),(1574,129207784259722),(1576,1094478076094660755),(1577,106115221422237),(1578,35737819283481),(1579,136905506963634),(1580,136905506963643),(1581,106115221553297),(1582,103366643761299),(1584,12215050379),(1585,12654984399105542512714),(1586,76169041660440417046806560),(1589,940892767501396916500603691094),(1590,106115489988753),(1591,1020133624216305994072532320304),(1592,15975159617400802197518),(1593,6899906535768877908119),(1594,3652653506969536118790),(1595,8892127876880121692304),(1596,96218677297287),(1597,102816082509963),(1598,1040432681274695830),(1599,6040330273),(1601,79172421206097),(1602,1139544860371943580),(1603,111829918476942290041921591),(1605,1878064824006098994),(1606,139104530219195),(1607,93694038682141518159069203),(1608,139104060145843),(1609,1585329197416046624),(1610,32342566145363964701524006),(1611,127008760782983),(1613,101167352037514),(1614,13651113095330943262770),(1616,13577366650333306880080),(1617,12322888959833724805134),(1618,111225898279992691517685777),(1619,12987084357369210339357),(1620,1504264403250921486),(1621,27506014208585616442236954),(1622,8929021365024385925136),(1623,102266795933759),(1624,864791193677455376),(1625,846779546095444138),(1626,96217066496138),(1627,1135039612953886896),(1628,864749957629435968),(1629,1040455770549117063),(1630,11745247375),(1631,105561237168192),(1633,32342123337931752686698513),(1634,8523260545001891299391),(1635,103916198355094),(1636,16443244673),(1637,1094503917571063974),(1638,1035933472713662528),(1639,255042247670913658701652164630),(1640,16443203767),(1641,12550873258),(1642,127008760971335),(1643,9002956969457071571008),(1644,14832787602),(1645,1099011914573693074),(1646,32342123337931752686624782),(1647,460550268420589904088094875662),(1648,16106790929),(1649,138548934844507),(1650,579403092211662194058413424672),(1651,27506309392519592814026778),(1652,96768768532615),(1653,16643735641),(1654,623985859804967667872587481233),(1655,26599282932372098632523790),(1657,101717107851414),(1658,9298280541963484070064),(1659,4464621029224211488785),(1660,105565600006207),(1661,279805581965369832403850493974),(1662,4746544415960542909805972800405518),(1663,837755298839748666),(1664,1860030631871332366),(1666,25577393810342749760629556947743772732714110763015),(1668,9187582063122717278384),(1669,12322906976431257542726),(1670,12322906976431257542670),(1671,6899884020519520125071),(1672,454633859402228370675813027716574434410502),(1673,1053947878135644223),(1674,96768768688143),(1675,131957033582809),(1677,9187577558973468688568),(1678,95667175956526),(1679,100067235807295),(1680,16912711773),(1681,1121530463741853880),(1682,869298093920878737),(1683,100067235774527),(1684,1139547611231781052),(1685,8486321992267675230262),(1686,2028466291749516073564784185065478),(1688,136902151110816),(1689,76473561182700542774075563),(1690,117112015749264),(1691,12550791307),(1692,100066296184895),(1693,1139516821147566240),(1694,38688024583653331543785501),(1695,111225898316026438285582384),(1696,1139516821147680944),(1697,106115422748829),(1698,139104932954299),(1699,1058470169796796554),(1700,1053945129558458539),(1701,1035933479626129471),(1702,864791194482761756),(1703,1099011913835569335),(1704,1058470170803527855),(1705,842274297670402223),(1706,1139544862318485692),(1707,12765628834750780792858),(1709,13355929156955920621615),(1710,139104060145757),(1711,2028448957263792727353669141536777),(1712,16913465473),(1713,12322888959833657434129),(1714,1121523865061171383),(1715,16643727447),(1716,34760233285634986286137366),(1717,102816149790859),(1718,8597218681173656813710),(1719,12617998483),(1720,9298212923638247186507),(1721,729166),(1722,134702523932838),(1723,128649974718551),(1724,133048558100567),(1725,134702523932822),(1726,134702523932833),(1727,103366643802251),(1728,134703127953584),(1730,15570763865),(1731,12550873249),(1732,15053106169082238533698),(1733,102816350814342),(1734,74962293209700666021634215),(1735,12322816898391328538631),(1736,12322816898391328563207),(1737,139101174423728),(1738,138548129792081),(1739,85771571306524),(1741,106115490046128),(1742,133602945056915),(1743,15637733513),(1745,13758685321),(1746,864770298728800320),(1747,13208337187767973437478),(1748,12349530259),(1749,1139516271525101596),(1751,1094475326510383247),(1754,75264635363083714307678358),(1755,864776894657339417),(1756,53174150344402326463549740694133768224),(1757,9150666051479267631279),(1758,931007080798042347317307818040),(1759,47283362521136),(1761,1116963082506584096),(1762,37782916756028488824365081),(1763,27717009467),(1764,1121530463808970936),(1765,111225898279992691517825041),(1767,133605830836370),(1769,129204361453607),(1770,4722929476807692648477),(1772,16711688349),(1773,106115490013344),(1774,68725718564893),(1776,9664380961),(1777,132504104624303),(1778,126456052375695),(1782,1558295504352665629),(1786,4722659249834732945440),(1788,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c0bf835f0ab1 0x13b43f3888110ba 0x18144198037054e 0x220c15e82a703da) (w 0xdc3f3888110ba 0x7b6419888b0ba6 0x17a42f3849f0a99 0x34f446c87cb05be)) (q (w 0x13242c28209006e 0x20cc0da828f1b76 0xa40cc85530c0a 0x9d417a888503da) (w 0x200411280751092 0x37e41c689e883db 0x348a13ac99f163a 0xa9e13285530b5e))) (q (q (w 0x274415ec9e90945 0x14242f385e90a92 0x275c5e485af04ba 0xa9e0148265054e) (w 0xbd65e485af1a35 0x12da1e5c0290aa6 0x66414785af04ba 0x7b415382650796)) (q (w 0xa440082250aa6 0x1cbc49241ed80ea 0x179c16f8b8e844b 0x121441980370b52) (w 0x131c0658a2e84cb 0x78c01c82650197 0x1d42a288491116 0x1ec1eb426583da)))) (q (q (q (w 0x20cc01b82a0854f 0x9342ea43cb8c0a 0x1202209c4c30823 0x1a144b382c902a6) (w 0x1f2c17189590d3a 0xdc4f4887f150e 0xfe45264153890a 0x2124104822f02a6)) (q (w 0xf745b741538a8a 0xe42428153009e 0x21243028833006e 0x99403a81ed03c6) (w 0xce444141539116 0x174c41987e71102 0x84c03a85131116 0x7b44248153110e))) (q (q (w 0xce6209802884cb 0x118c5e884210961 0x1c2435a84bd0b2a 0x24f446383ed07e2) (w 0x2224479869d0dee 0x84c13284d30672 0x21742898153110e 0x20cc01b87e71102)) (q (w 0x7b403a88490c0a 0x2dac2a141539116 0xfb41f8801684cb 0x7844438213127a) (w 0x2174479869d0e9e 0x9c401b87e71102 0x20cc44586050052 0xebc2a14017910a))))) (q (q (q (q (w 0x7865228d5b0a3a 0xce628383f90add 0x7b44248153002d 0x114c159899e802f) (w 0x2a1416f8485134a 0xa441980371a52 0x32e2a280cb0a8a 0x17342598297163d)) (q (w 0x21fc2d687cb091a 0x2a0c1a6830905be 0x1e241ee83f706f2 0x824108804f16be) (w 0x20cc01b85450196 0x9d2065c1e30c0a 0x61413241538566 0x356c28e81ef075e))) (q (q (w 0x2b343b88a4512f2 0x1f2c0a988890976 0x37d416f82e105c6 0xa401b87e71102) (w 0x20cc0dd85530ba6 0x8e414b894a830b 0x20cc01b89b504ae 0x1cb42a142578052)) (q (w 0x356c28e8617075e 0x222425d8acd148a 0xdc3f3888104ae 0x20cc0dd85530ba6) (w 0x95e0c2820b041e 0x222425d81e11599 0x1f2c30b81530e5a 0x82c12b82df05c6)))) (q (q (q (w 0x13140dd8185041e 0x220444180cb110a 0xa441980370fce 0x32e2a985d30c0a) (w 0xa406585051791 0x54e10983ca8197 0x212400b80cb110e 0x37d20c2c07503da)) (q (w 0x121c43f41e18c0a 0x185c22986b51536 0x13ac27883ed0b9e 0x14ac2ad8a8f0aba) (w 0x131c4798731025e 0xb8417187cb04ea 0x220442e82b303c2 0x181441980370fce))) (q (q (w 0x84c0f188830052 0x1a8a0f0c0cb110e 0x27a452c425786be 0x15245e48509069a) (w 0xc9c17187cb1836 0xa4419803704ae 0x84c0c281e10c0a 0x1d400b80cb110e)) (q (w 0x12da0c2c1ed1092 0x221c0a981e18b5e 0x7b400b81850196 0x147200bc0751092) (w 0x12ec065cacd148a 0x2124501801682a7 0x974131828e802f 0x7b61ce8a42830b)))))) (q (q (q (q (q (w 0x5a12bc5830ad5 0x5c62980290562 0x1414114873284cb 0x2fd442c4275856a) (w 0xf2e35e881c875f 0x2262123c74d048d 0x482209c8c50916 0x130c6e74121838a)) (q (w 0x10861ff8d4e883f 0xa4406f8cd1089a 0x81404a442784aa 0x824039818103d2) (w 0xa6410d832888c7 0xbce30482f28437 0x22a233c3571451 0x12643e6408b838e))) (q (q (w 0xf8c559446d99c6 0x7da26ac35108b2 0x141441244f58092 0xf9c3c945019042) (w 0x1b02298cce10f0e 0x1e92204c4990812 0xfa4437454388ba 0x12c425a848b0ab3)) (q (w 0x160e24585408acb 0x172c21c838d08e1 0x122c47445858b9a 0x28842e387a08b33) (w 0x288452f87a48b3f 0x1e94187879e8b43 0x165c0738b408b8f 0x23a4603847d0bcb)))) (q (q (q (w 0x203420580670bba 0x277c3ff88050fba 0x190c40187fb0f7e 0x1bdc4b389830e06) (w 0x17b625886f9132a 0x15fc23e810b0bc9 0x102c19688e9180e 0x1f14423884b10aa)) (q (w 0x17b4187884d0fc6 0x1bdc4fc89671306 0x21522f2ca9b0962 0x23622ccc84b0b32) (w 0x2e8c16b45ed8426 0x23e451d8a9a8c13 0x211c03d87828c53 0x324c35f8af08c63))) (q (q (w 0xf9c6008c928c6b 0x1e64245878a8c7b 0x125c24986b48c83 0x200418788488927) (w 0x11f405d8606892f 0x1fc03e83cf0902 0x134426685b88ca3 0x60414b82928cdf)) (q (w 0x173a341c1f50652 0x268c00746858a0a 0x7da348c2550e16 0x94430446a38366) (w 0x1ac624687d68d5f 0x22da372c249155d 0x180c2f647059446 0x189e30586268bdb))))) (q (q (q (q (w 0x18363068639022d 0xf3c27d84590959 0x122c23f8ac1081a 0x18e605d860c89f7) (w 0x1c6e0b081690ef1 0x179c2f485210445 0x1c9e25c84dc8447 0x29ea359c3e30d65)) (q (w 0x6346d3472b8a8e 0xa7422d85be8e5b 0xd5c26e47598c0a 0x130c1288434918f) (w 0x1cae3958339069a 0x23c643a852d10ed 0x243640c829d10f5 0x2d9439884530e6d))) (q (q (w 0x25ea39bc3e711e6 0x102c2c0491d861e 0x21944ba492d847a 0x224a3f7c7ef1142) (w 0x162249ec8b90916 0x10fc15e494184b6 0xaf62f385eb16be 0x1dba4a3c1150c25)) (q (w 0x12ec509494b8986 0x604393495986ae 0x251e08989468e4f 0x12b44afc3df1519) (w 0x1f12359c6b30e02 0x16942e5497192a2 0x26d60c08cd492f7 0x1aca4dbc48d0f89)))) (q (q (q (w 0x122c5c0851d037a 0x23cc37b845b073a 0x2b3452289771302 0x16020dec77112c2) (w 0x26043a18c051256 0x6341be46b38816 0x22cc58c88b686fb 0x358c3c0492b9172)) (q (w 0x157c3c949d19072 0x279618284b693c3 0x9742c4c26b0b11 0x18042fb88be93e7) (w 0x20f40dd88b29417 0xff61fe87609427 0x7962d481e50bd1 0x32dc0c284df13e5))) (q (q (w 0x287e0dd8a1e8ec3 0x231444c811109f5 0x116c2e687f3114a 0x1bbc4ad84ad08a6) (w 0xf9c56a889489f7 0x282c03f84fb079e 0x288603d878889f7 0x3242511c4991925)) (q (w 0x16a425b4a298a8a 0x290e2c285e8946f 0x292e1848a478b5e 0x29363da816710a5) (w 0xaf45d483f9045d 0x179c24f89e90b52 0x27fa15ec5450072 0x11ac43d4a59823a))))))) (q (q (q (q (q (q (w 0xf9c47e4a5d8f52 0x29ee235884094bf 0xfa43cb846b0eed 0x29f625884b314ba) (w 0x652542c2b3181d 0xccc198814b0412 0x98458c82ae832b 0x52c0b782910466)) (q (w 0xac41828d9b0666 0x244458742af83c6 0x8cc1248a291632 0xccc0a5816f0522) (w 0xac41828d9b0de6 0xabe15781e3006e 0x2f543cd81650ef1 0xabc0ab82ac9453))) (q (q (w 0xacc3148856855f 0xa5c42487a508ba 0x1f12314c309055e 0x11743148a8f95e6) (w 0xabc42588490f4a 0x7b415e88508c53 0x1dc45b28a3d10a6 0x20b42f4852b090a)) (q (w 0x211c52c826703ba 0x1f14424845d1096 0x78c3d2862902ba 0x5743e28309055e) (w 0x7b615787a50c52 0x30142f480df1af5 0x25dc54d8981090a 0x117442581e510aa)))) (q (q (q (w 0x138215ec8490f4a 0x12e41a780fb14aa 0x1b843598c07180a 0x24a43a7884f12ee) (w 0x215447988570a3e 0x5743e281e51496 0x11744258847057a 0x2a3a0f2c8490f4a)) (q (w 0x5746d542bd8612 0x212c0f681e5057a 0xabc42487a508ba 0x88c196885483cb) (w 0x334c30487c5020e 0x9241338a5913fe 0x21243d2845d1096 0x29643e241ed925e))) (q (q (w 0x24bc3d281ed02ba 0x4745ed41ed84c6 0x1a4215ec92f0447 0x37c456462995c6) (w 0xaf43e2848d11d2 0x21243d2845d1096 0x24bc0f6862910aa 0x57411187c483db)) (q (w 0xbfc49787a503da 0x78c15781e5125e 0x1eec23588c483cb 0xabe6908a9a83db) (w 0x21f215eca7b0f45 0x3652314c7c90932 0x1a4625a84b10916 0x26f46b2826104e9))))) (q (q (q (q (w 0x934261873284eb 0x122c0f646b39596 0x11744464a4b94fa 0x292c3484a558f76) (w 0x1e6c51187b48d23 0x221c6908c929447 0x288e52a8a2308ba 0xd72525c2b50771)) (q (w 0xad42ee85911b92 0xd541574a7b85be 0x2a3e22e87b0855f 0x9d45da876d14f5) (w 0x78c157845314aa 0xff213ac3551a42 0x106c11683490696 0x130c2c584df0ec2))) (q (q (w 0x6144f9826b0e66 0x370a1fecae304ba 0x9d61aa8d2104ea 0x2b723b0c14705b1) (w 0x21f23b6c8df1872 0x14c44f04a9191e2 0x6540b7820900f6 0x177416f8333176a)) (q (w 0x1be4335861b132a 0x288c2c887030dfa 0x35cc52a89bd09d6 0x348415784531b0a) (w 0x65615a827506aa 0x370a13ac14b1159 0x6561aa8d21032a 0x284c39b8a910ab5)))) (q (q (q (w 0x4bc3b88c410c36 0x13ac26f834b0aa2 0x26f42e5838d08e2 0x61413587330302) (w 0x3484104822d04ba 0x292c19983371452 0x6540ab81e3056a 0x1f3427d887e855f)) (q (w 0xd2e690883510de 0x13ee3d4815d0f91 0xf3c41e8ad50fa9 0x12b41a584fb16ca) (w 0x24a44bc86f703ea 0x9ac0c0877111e6 0x28a4690822d030a 0xccc19b82090772))) (q (q (w 0xabc488819502ae 0x1ed40ae87d4855f 0xf3e27d8b650697 0x2bfa157c2b1055d) (w 0x47416d4737856a 0xbdc0ab82aa93c3 0x3a0cac195055e 0x18402f82af9b52)) (q (w 0x7c404c83930366 0x6741f4807b07ae 0xa4c3c089d10302 0x5340a3816f0412) (w 0xccc5da80618296 0x2664198831056a 0x4bc28684df0309 0x26f42e5883b071a)))))) (q (q (q (q (q (w 0x20f42c8852b0a5a 0xb7c53d8ba71b8a 0x18bc4dc89950132 0x1c0c37b86f90cd6) (w 0x20cc3e1845d0962 0xdc0f188430f46 0x6545258d21056a 0xad413a87368133)) (q (w 0x1f0c0ae809883e3 0xdc52581f10f46 0x1841984099832a 0x18641988310666) (w 0x20f42618a5b1075 0x9741fe89f30e66 0x1a3c41f82df1086 0x18bc335806105be))) (q (q (w 0x265437b89b90e06 0x210c24589130df2 0x21040f187a3106a 0xac404c8195006e) (w 0x26613a833280c3 0x1e1c43b8cf710e5 0x2620f8c7a910f6 0xbdc03080998562)) (q (w 0xc0c155406180c2 0x1e8c0ae87c304eb 0xbdc04c430382ae 0xdc03083030133) (w 0xf345504061832a 0x21420cac40b180e 0x215c25c84c3037a 0x36a4399876d1b9e)))) (q (q (q (w 0x2154126884d0fc6 0x23cc37b84ad032a 0x11744bb89810916 0x212c03a88470f4a) (w 0x18442c81e3125e 0xf3422441bd83ca 0x99c2c583ff1542 0x65442a824d037a)) (q (w 0x23cc4c086f7095a 0x122c423892f12ee 0x1d422e88591096 0x78c0f280610f4a) (w 0x41c4ff842680eb 0x6566a783ff19ce 0x39c121810f0e99 0x16642f2832d0166))) (q (q (w 0x1bdc4c1819510aa 0x1f140ae8bf50962 0x1f8c1388cd10446 0x212c24582bb108a) (w 0x1e94424845d10b2 0x78c0f2806100ea 0x1d62d8847080c3 0x15920cac17104c9)) (q (w 0x1a44320889b19d6 0xfa43ca41bd94fa 0x6ec45c41e590f2 0x119435a42439086) (w 0x3402132c3ed07e2 0x20d2181c6f707d2 0xf9c3d443fd99fe 0x1e4c2968d3e884f))))) (q (q (q (q (w 0x3272286c7990f22 0x145645d88b30a2a 0x221a2b2c90314c1 0x22122ccc7b508ba) (w 0x117441945b19aee 0x11743e545e58f46 0x67464d46918f36 0xf3c54d4737801e)) (q (w 0x2ac1c5803c879f 0xc6403040a5814a 0x1e5c03d887a8717 0x1db65b687948e9b) (w 0xb1a0cac195002d 0xdc16442c7806e 0xb2e01b82ca8593 0x1932162c0370589))) (q (q (w 0xdc324464d806e 0xc5e01b83168c93 0x372a499c0371265 0x174c23649bd8c06) (w 0x19c6159867088db 0x2492062c0c70189 0xc3c4fa46038c06 0x86e186821a924b)) (q (w 0x2f3a4e8c263198d 0x5dc2b349f582ee 0x9ee0b2827a8acf 0x271a4b5c03712d5) (w 0x5e421449c782ca 0x261e18a89868853 0x23ba511c03715dd 0x180460148ef8bfa)))) (q (q (q (w 0x28062f98a009497 0x2c9a33bc30d0ced 0xdc6724a7b806e 0x34e01b80d29523) (w 0x2a722c3c4c30b0d 0xc3c3014a97806e 0x2a762fe8ae68c07 0x2f320d5c0370355)) (q (w 0x180431e4387870e 0x24662f989188c7b 0x2c1233bc5ff0ced 0xfa41eb4ab58bea) (w 0x2b561a48d34957f 0x145645e85151155 0xcec4338c0710b9 0x1e2c24687789157))) (q (q (w 0x2b9e0888c2c95c7 0x1e8a576c4ed1495 0x366a577c78102ca 0xb1a578c3050466) (w 0x4443ed42c78c3e 0x20d424787c295e7 0x149e29388b495ff 0x113c60283571121)) (q (w 0x20e45768780960b 0x19ca576c037107a 0xbdc5894673800e 0x143e28789e6961f) (w 0x29e2155cb0f0555 0xaae15589e78452 0x2bb6104822715d9 0x123464989691aad)))))))) (q (q (q (q (q (q (q (w 0x7e416b49698222 0x13b4519850c961f 0x22c42b288a88a1b 0x144052450d8a1a) (w 0x28ce0b287828acb 0x2c7e41681670f45 0x202a593c43f0b15 0x2d3a595c853061e)) (q (w 0x2f4a59bc7ed10c6 0x12344744b558342 0x2db647b82d896d7 0x1e92193c661064d) (w 0x123464946619466 0x71c12982dc9717 0x26de4db884a971f 0x214442589ad108d))) (q (q (w 0x26ee4dd8ca2935b 0x24925cec2df175d 0x16025d0c30f0e5e 0x8525d1c17902f6) (w 0x1a7451842158816 0x155c5b64a3191e6 0x33e06781288aaf 0x211a094c2611875)) (q (w 0x15643c54b6d999a 0x5a40b387768ab3 0x211c25d86ca975b 0x2ebe42a884b10a2) (w 0x24a25d8c4310699 0x71416e4bbd806e 0x2cfe1548b3e977f 0x2f1e08280d70d69)))) (q (q (q (w 0x341259bc52d166d 0xbbc52d40018002 0x2f3e0c88a08979b 0x2f025eacd5f0205) (w 0x56c3e14bdb8a0a 0x168440a4be98f46 0x21f46ab889a97df 0x2bcc44d4bf19172)) (q (w 0x1bd637a8d5695e7 0x2f125dec95b1779 0x5943d94bc5806e 0x56c3e64bf58f22) (w 0xbac4b54bfd8f5a 0x296a600c39d0222 0x1d7428d8d570582 0x24a44798a3d0dde))) (q (q (w 0x14b42fa8037188a 0x31fc42542c1873a 0x21440b387b29807 0xd1c1a484a09827) (w 0xc0e18184b28693 0x2ca2611c3e900f6 0xa9c3cc4c2b8b4a 0x199a153c87d1b2a)) (q (w 0x33ac54d4667831a 0x296c4b78d56985b 0x21bc1f3889492df 0x311611583389877) (w 0x2dea5afc54516bd 0xb1c3814b7b868e 0x313e1098322858f 0x314e300860510a5))))) (q (q (q (q (w 0x2aea330cbad0cc1 0x17f443d4c5f8376 0x1c162fe870498cf 0x1762634c5fd1131) (w 0x23c647888770bea 0x2c9a604c1211811 0x1e431c4b278866 0xf5c23e8d570086)) (q (w 0x12cc37b89b912ce 0xb6263fc39d07d2 0x66c6184c8184a2 0x322649f8a049863) (w 0x21f208fc11f001d 0xf9c4594c998bee 0x48408f8c08993b 0xf641ce8c9c823f))) (q (q (w 0xb7c659412187b6 0x26ba604c3250412 0x1b2a1e4c3c9077e 0x302419449af8366) (w 0x327617d84b69813 0x1b161ce86c508f9 0x327e5f380591245 0xa42528ca5110f5)) (q (w 0x81a660c24919a6 0x94c145800f004a 0x22ec58c88c2804b 0x1aea663c6010bee) (w 0x187422646bb856e 0x4444b5461d8bde 0x8046f2820292d7 0x33861ce8822999b)))) (q (q (q (w 0x2234671c2b71a81 0x119423486b499cb 0x25764ae84b499d7 0x33c61598d750b99) (w 0x157267fcd791111 0x1bdc39884b3076e 0x122425943b787da 0x35d46e443ed87be)) (q (w 0x9b42c24d018566 0x340e09f81390566 0x2492682c6171b11 0x19ac341495d92ba) (w 0x256c25646838d4e 0x17f422d89449a0f 0x34660b287b6928b 0x20fa09bc137014d))) (q (q (w 0x2e4268dc037007e 0x46c09d4b91824a 0xc3c2f64d2980d6 0xe3e1c7803c8bdb) (w 0x1b62697c1bb1445 0x17fc51846d987ce 0x17f466388c08bff 0xc940d282ec9463)) (q (w 0x2df442a41a58652 0x7640e04b7d8fae 0x26b45d78b4d0092 0x28f4205803710a2) (w 0x1dcc36d86e90dbe 0x126423884b10aa 0xe741ab85431311 0x18402441c1908e)))))) (q (q (q (q (q (w 0x5ac16c803f04aa 0x1f1408386590602 0x1234624899d10b2 0x17bc25284870916) (w 0xdc4168845109a 0xf7c1ce851306ae 0x1122024c1c107c6 0x11f437589810a86)) (q (w 0x1261ce83570092 0x37e45d741c19b4a 0xb6c42b8a450366 0xc0408e845b0d92) (w 0x21643e289890d86 0x20b4245848d07d2 0xd5c289839d006e 0x1243c14659890a))) (q (q (w 0x7042f140498cb2 0x71c66040498092 0xcb20e0c0610ff6 0x65c48f45e38a86) (w 0x17bc03081510ff6 0xfa425941519352 0x55c2f188548cb3 0x178e4258849020e)) (q (w 0x214407481511029 0xe5c696839d09aa 0x2134425845d1586 0x20b42f781570fc6) (w 0x1e940088107006e 0x2ebe602884a935b 0xa4c148819711ed 0x1246a388509983)))) (q (q (q (w 0x211c01b882d0816 0x37141158a6c8093 0x1f143d2817308ba 0x331e0a5803e94db) (w 0x34d601b882d01e6 0x20b252dc2df14b5 0x214a663c037198e 0xb7269ec7830456)) (q (w 0x1843fd81c50492 0x20b407a89a90bde 0x34d407a800f006e 0x264c2274cc7998e) (w 0x17bc1f483029a6b 0x9c4030864c8607 0x121c244803f0d6e 0x1ba437b847d0d36))) (q (q (w 0x262436489b906a2 0x213465f83e9157e 0xdc41685ef108a 0x1a6e425840b1096) (w 0x15fa364c145123d 0x28342ca867516fe 0x17bc01b8a750c26 0x17bc0e04675873e)) (q (w 0x2e620e0c037105a 0xfc0e38b7f828e 0x214466381c111ce 0x20b4425869b073a) (w 0x3a448d469b806e 0x664274491b8f4a 0x35661a78b6d1a7f 0x3564336808d17c1))))) (q (q (q (q (w 0x1324030839d0ff6 0x17bc65f81c110a2 0x7062b9884b198e 0x236c60383510ce9) (w 0x1bdc37d898313f2 0x42c0738c470962 0x1f145b5832d091a 0x55c0b587a508b6)) (q (w 0x17bc42287e3109a 0xfa336c84b0816 0xdc416866d0382 0x12400480d08383) (w 0xdc416884f098e 0x19b62b9884b198e 0x262233ac19b01a1 0x13a41a78cbf07d2))) (q (q (w 0x247c42884c9073a 0x18c43fd866d0cea 0x7043c1869b00e6 0x15cc6638037105a) (w 0x706423884b0816 0x17bc3fd806111cd 0xa5416982068c63 0x178c33a803f0d37)) (q (w 0x1f142b98cc70cda 0x20b40918cbd023a 0x1222f1c631006e 0x213c263866d011e) (w 0x3172024c5731096 0x1b143e2848b12a2 0x351c0ff885119ba 0x212c01b882d12fa)))) (q (q (q (w 0x23c0488cbd00e6 0x211c046878307d2 0x1b160a6803e8cdb 0x32f433684c9171e) (w 0x102c2b98037105a 0x18c42f180491096 0x18f40b5846c8cdb 0x2f2c429823710b2)) (q (w 0x82427184eb0a0a 0x55c48f82050992 0x12433681550cea 0x20b431885e3108e) (w 0x215c2b98cc7006e 0x65c06841c18382 0x26b2336ca7f08db 0x254608e87c5091a))) (q (q (w 0x26b64258037105a 0x9444f9864b0989 0x3444d68be19902 0x331c336803f0cea) (w 0x31624d6c037105a 0x30e42e64d59898a 0x21545c185a513fe 0x356e01b882d0382)) (q (w 0xfc425800b12a2 0x21543188cc70cda 0x254601b882d0382 0x1c1c36184bf0d95) (w 0x1bdc30989b90e3a 0x12cc66180790086 0x17bc01b8c7f1672 0x12344b84d5f87d2))))))) (q (q (q (q (q (q (w 0x21624b8c0370916 0x1e0c0b58a6d155e 0x6cc16f89711abe 0x9645f98c51040a) (w 0x25444d48d5b015e 0x55c4d6891f10a2 0x21143f1866d007e 0x212c6638037105a)) (q (w 0x25460e088550c62 0xfc0ab89711abd 0x6cc0ff885114fe 0x9645f98c510c96) (w 0x32f43c180af0246 0x21143f18951011a 0x212c6638037105a 0x9660e088550c62))) (q (q (w 0x4944d4819703a1 0x29fc14889ff19a6 0x18c601b882d04aa 0xdc41689ad123d) (w 0x2ecc0a28bf292a3 0x20b447381c712a2 0x5444ff4951806e 0xdc41682550522)) (q (w 0x29b44a8803e94db 0x29b66638037105a 0x26b45d981ff17e5 0x7fe4738037105a) (w 0x1e0c62889711671 0x20b4039808d1766 0x26b64738157006e 0x1c7436584b91591)))) (q (q (q (w 0x12c462386f707fe 0x212c1ce88550bde 0x2ce44b88c809673 0x7fc4d682070366) (w 0x116c01b882d1096 0x964536885110ae 0x239c0ab81c110aa 0x4741cb87c492e3)) (q (w 0x55c01b882d020e 0xe74318803f12e2 0x215c22d8a6d10a2 0x331c01b882d04b2) (w 0x211c0e088551096 0x96657b82d88383 0x20b2318c037105a 0x331c31880370492))) (q (q (w 0x21441ce8c468c63 0x2440cd891f197e 0x55c0e084850bde 0x211c01b882d007e) (w 0x239c024884b0816 0x34441649718c62 0x18c44738cc7006e 0x1bac4c0891a935b)) (q (w 0x704242839d08fa 0x211c425840b102a 0x31ec6c5491b8c62 0x25c448d88510c96) (w 0x239c42a8037105a 0x97461a491b8c62 0xdc41689718c96 0x214a536c63111ce))))) (q (q (q (q (w 0x138c1a785051196 0x2ece423819b09d2 0x25845d9814d1359 0x13241ce847d0dda) (w 0x246c42b8a6d10a2 0x212c42a840b0092 0x20b401f81c1090a 0x18c44738847006e)) (q (w 0x20b431886c48093 0x150c59c491b806e 0x246c0ff82070366 0xfc0ab81c1090a) (w 0x15cc31888e7108e 0x70601b882d0092 0x1240e0895110a1 0x20b4318803f108e))) (q (q (w 0x25444234049806e 0x331c65e866d007e 0xdc41680490246 0x7040a888e68383) (w 0x5460248037105a 0x29fc6e78cc50989 0x1240918cc704aa 0x5460a88037105a)) (q (w 0x5440e0c147007d 0x54601b882d0092 0x54442a85e30091 0x102c2d540499092) (w 0x314c6e489cc82a3 0xa144da845083ff 0x27322a1c9631302 0x28fa2f1ca891836)))) (q (q (q (w 0x178c13582630b0a 0x28fa2f1ca89139a 0x175442a4631890a 0x260428b8c050972) (w 0x19b637686eb147a 0x11f41ff840b19ad 0x1174074839d0cda 0x1214424884b108e)) (q (w 0xacc3d285e9102a 0x14ac4e6826304b6 0x178c629854510a2 0x19b666486051512) (w 0x21544258b4d108d 0x1314424834d185e 0x7fc229850b109e 0x332433685cd0b96))) (q (q (w 0x21442a5852b139a 0x2a242f18c530a8a 0x102c24141ff8c0a 0x19b62d78b168bc7) (w 0x246e2d781dd0b99 0xe9a4a8cbcb002d 0x1bbc6ab43bf877e 0x8f43a049ad8e46)) (q (w 0x20523a0c5ef031a 0x2fba4dac7a501d2 0x8f430e49cd8b3e 0x29b615987368c3b) (w 0x1742544c23d0509 0x49437245d1982a 0x2c5e20584508dcb 0x25259cc54506f1)))))) (q (q (q (q (q (w 0xef43b74bb391ce 0xdfc27043bd8a46 0x24344234bef964a 0x28662478a18921b) (w 0x2b325f9c6e108a1 0x9742c54c159916 0xbdc6594c2f84d6 0x1eaa629c1c70452)) (q (w 0x6560ca87cb02ba 0x1f2a501ca031091 0xccc3d5815d14b2 0x6560ca815705ee) (w 0x280a52cca770ee1 0x12c20cacde1032a 0x6542a04a038916 0x2d4e1318b5294ef))) (q (q (w 0x31ee0ca8a150651 0x14ac2968d451119 0x32fe15b897a9917 0x2e0c21b80cd1871) (w 0x1daa662c2f71902 0x17d466285191212 0xb5c25b81b3111a 0x12e412885a50aa6)) (q (w 0x316426188851916 0x1d94100476b8052 0x236404a8a3d0412 0x212426f85ed0ee2) (w 0xbdc5a981ff1212 0x2214645876b05be 0xa462c84b90986 0x28545334765832a)))) (q (q (q (w 0x22141af8ab48ed7 0x2ad66dc884886bf 0x1e243e58c31023d 0x84c1108aab012a) (w 0xa40ca88491316 0x289208fc2090eca 0x23cc37b81951222 0x10b2645c88b0bf6)) (q (w 0xcd4645878902e2 0x17c43538195023e 0x8243b2888b0bf6 0xb7c6358ab4823f) (w 0x1a9c3ae835f023e 0xa40ca85f111e6 0x22143b2888b0bf6 0x255433a8a52823f))) (q (q (w 0x1eac3c4814b029a 0x242401f8d2702de 0xa4446852d023e 0x47e44287651116) (w 0xa448482fb146d 0x21b44888a5e82e3 0x5c444585fb032a 0x47e3b28553023e)) (q (w 0x10d40b8c0cd0835 0x9444f982d90b1e 0x47c20dc4c306bf 0x6543b5411f8052) (w 0xd7c014442d9036 0x242446c8848886b 0xb5c16f82f703fe 0xa40e3819504a2))))) (q (q (q (q (w 0x47c21a84c50412 0x136448387708ecb 0x71c3b28ccc93e7 0x47c0148435098a) (w 0x2444336888c823f 0x23f4242848b08a6 0x21b443f83e714ee 0x10d669381950c02)) (q (w 0x324a132c2650965 0x654436887f0916 0x28de693842c8ecb 0x222a529c3f50965) (w 0x2fdc1414a77856e 0xa0c05a8610956b 0x87410b867f04fa 0x3022308ca670be2))) (q (q (w 0x22043084bf7838e 0x184615d81950fce 0x1842645c3e70969 0x7fc014881b142a) (w 0xbca308c8491212 0xca4179c1db043a 0x49c479869d064a 0xaec0ca87e71102)) (q (w 0x12342404cc58ba6 0x394309887f0746 0x206c42e87e70f56 0x8e411f82d9020e) (w 0x258c374827d0506 0x22140bf8977159a 0x2fdc16f81db043a 0x220434e83250652)))) (q (q (q (w 0x33143e581950fce 0x2424424861100ba 0xa440d843503fe 0xe8e48481ff11e6) (w 0x223447986f70ec9 0xe8e0ff89090746 0x21fa308c6c70051 0x1d960ca886d1716)) (q (w 0x1f2a5c5c48d10fd 0x9f411c86110eca 0x25dc4b183a31036 0x222a308c92912b6) (w 0x16bc1fa8a251276 0x12dc10482270f12 0x154c0ca82fb1a82 0x320c530493b852e))) (q (q (w 0x31ac1988209044e 0xa5c442893b111a 0x186c4ad875d0c22 0x10d43b8892911e6) (w 0x7f2308c3a30052 0x16bc5c5888b143a 0x1f2c0ca84b70b22 0x294a0fec7ab02da)) (q (w 0x223424c8a610d7e 0x654104899b03fa 0x1f2c44285530576 0x5bc3c483f502da) (w 0x26545bb8a7683fb 0x65424c8a530df2 0x271a35fc3310c02 0x33944458c9d0b22))))))))) (q (q (q (q (q (q (q (q (w 0xcc414b86bf111a 0x5b43e588850aa6 0x7f40b787890f56 0xa440d8601007e) (w 0x1d9c4ad8a5283fb 0xbec4468c6b0932 0x1f2c3c481fd0d7f 0x184401f816d02de)) (q (w 0xe8c0ca80290c02 0x65435f4611910a 0x1d9e08f88888d7f 0x2e2c2a0493b886a) (w 0x1d9a4e3c601032a 0x30d2308c4350c22 0xb5c6ed8767828e 0x19d41034a1d838e))) (q (q (w 0x184417b8a1c94ef 0xe8e1d18029086a 0x247c4cd8c5d1979 0xa421a82bb038e) (w 0x1d92308c3a30302 0x18040fe892912b6 0x184408e87cb1112 0x47e21a811f0052)) (q (w 0xfd40b689c70f95 0xb646ed816f0f12 0x24ea08fc029023e 0x47e308811f03fa) (w 0x1e220fec261096d 0x221401f816f0d7e 0x17d417c87cb0c22 0xa408f82fb111a)))) (q (q (q (w 0x23cc3ae8c6a85f3 0xbec44685f505f2 0xa43088885023e 0x9961328afa823f) (w 0xbe61f884690969 0x85c30b82650926 0x22043d58c55043a 0x206c0ca885d0fce)) (q (w 0x47c424890903fe 0xbcc19243f58dee 0xfd43d5829b18aa 0x206c0ca87e71102) (w 0x24240ff80290576 0x174c34e811f1092 0x99417c8d0485e7 0x31540d2821d042e))) (q (q (w 0xbcc44687ab0536 0x65442e87e71102 0x24240ff83a31036 0x1bdc34e811f1092) (w 0x47c0ff890911e6 0x6960ca8676823f 0x85e17f8abd0bcd 0x28ba10ec1a51035)) (q (w 0x2f7c43f4265838e 0x5b449b87cb10da 0x12ec28c8a45159a 0x221444481951106) (w 0x13ac5f7856e85e7 0xcd40b7878904f6 0xcc443682970f56 0x21fa17cc22905f6))))) (q (q (q (q (w 0x1dc451e851b073a 0x994442886d05f2 0x7742958cb30366 0xbcc17d82290662) (w 0x32cc0d981dd0a56 0xbce17d83350662 0x99410e88490452 0x876014811f110e)) (q (w 0x47c443826505e5 0x17f410e82090052 0xbe617f8d6e85e7 0x3a1d1c1ad1695) (w 0x71465d83f59ade 0x1a741928c0905be 0x824014819511e6 0x212448485fd043a))) (q (q (w 0x10d62da82f31316 0x6cc28c852b0475 0x28f41928c0905be 0x12ec47987710d3a) (w 0x21244c584351106 0x87410482f31212 0x22240ca85b50bfa 0x47c4438265110a)) (q (w 0x14ac6a2421d8052 0x302211dc1b30a32 0x206c0ca823b142a 0x23cc34e88490052) (w 0x7fc4848771147a 0x12ec08f88871632 0x11c211dc8851106 0x16bc59483810872)))) (q (q (q (w 0x8ec28284e112a2 0x99410e888b1632 0x47c44380291112 0x14145e08b28843b) (w 0x2f0c5ab423b9116 0x95a132c88b0b8a 0x9941358261161e 0x138c10e80290476)) (q (w 0x47c443888b0a0a 0x26542ed827c8477 0xca434e869f0cf2 0x8a448488491316) (w 0x138c2b781810412 0x1494295881b032a 0x47c4438029038e 0xbdc4c58a0084cb))) (q (q (w 0x13ac2b18cb305be 0x16d408f88870052 0x2fbc13242f38a56 0xa40e3852505e6) (w 0x2122132c5f30b6a 0x65410482290cee 0xbce08f88871036 0x24244c588f3121d)) (q (w 0x19d410243818b6a 0x23cc0a28143086b 0xb6414b85bb0e9e 0x29e417b8de31362) (w 0xbcc65b84eb0702 0x8ec2f9873504ca 0x223408f88870052 0x71c287423b843a)))))) (q (q (q (q (q (w 0x3332132c2290b6a 0x221c01482650452 0x13ac1c04265823e 0xa40e38cb70927) (w 0x22342f9811f110e 0x8240d245bb999a 0x206c13288490b76 0x36fa0d2c23b043a)) (q (w 0xe8443642658412 0x14d411f817f0c26 0x14642be801f0312 0x28f43a184d709b2) (w 0x1dc44bb84eb120e 0x221465b84bb02a6 0x99466681b3038e 0x22040ff89091092))) (q (q (w 0x222440d885d0fce 0x223408f88870052 0x7e11d8883043a 0xadc0a9c2f70661) (w 0x7c2ddc2290afb 0x221c01481a51116 0x16ec014401f823e 0x21b20d2c11f110e)) (q (w 0x14cc30b86b506a6 0x136428c81890a6a 0x13ac4838a3d09ae 0x221465b84bb0ee2) (w 0xa466681b3038e 0x206c42e87e71102 0x165c441811f110e 0x222c0d2890903fe)))) (q (q (q (w 0x2124132888d0b26 0x7c2c9888b034a 0x206c10e888d0476 0xbcc445401f9112) (w 0x1f2c6ee89648313 0xbf448488491316 0x62465982df05ee 0x222c0ca888d0e6a)) (q (w 0x131c6698abd1b92 0x13240e3811f110e 0x85a0c4c029003e 0x13240e381890a8a) (w 0x47c4438029003e 0x4cc1178b5e803f 0x13ac46e418986f2 0x6242b685690412))) (q (q (w 0x6542d7888b1316 0x164442481ff1a4e 0x15142f385eb087e 0xa417f811f110e) (w 0x696264801f0313 0xccc1308147155d 0x69417d8b6103ba 0x221c26480290a8a)) (q (w 0x1cfc3ae41a5823e 0x14ac29085d905ae 0xa8c47c42178972 0x17cc3d58911043b) (w 0x206c47d888b0e6a 0x47c443801f1a4e 0x8ee0d2888d098e 0x85c132c3b91a41))))) (q (q (q (q (w 0x372444587350be6 0x221c2908cd3157a 0x13242638889023e 0x85e01481a5111a) (w 0x1eac48882a311dd 0xf7439a85b5032a 0x305c03a868485e7 0x222c2828387056e)) (q (w 0x206c10b823b05e6 0x694263811f110e 0x23ba03ac02905ee 0x206c14e8195126e) (w 0x69439a80751092 0x7fc249421787ba 0xbce104842c8477 0x85c11d83878ade))) (q (q (w 0x7c693888b0e6a 0x7fc0d2811f110e 0x206a10bc0751092 0x7c51b423b98f6) (w 0x1d442481ff087f 0x2ca422988fc8927 0x15bc12b83dd04ce 0x85c28284930412)) (q (w 0x131c0d2807503fe 0x349c08f8887032a 0xbb45b94075803e 0x12543d5829b19d6) (w 0x206c42e87e71102 0x17a45ce85d0834b 0x69444689110b5a 0x20046938195041e)))) (q (q (q (w 0x121408f88870266 0x23cc34e842d08a6 0xf740ca88fd0a82 0x24420d2c01f1a4e) (w 0xd9c44642179632 0x23f40d28849042e 0x47c44381950a82 0x69600f83dd1a4e)) (q (w 0x654176c3670a81 0x221c10b888d07ba 0xd9e2728882842f 0x84410d8c550025) (w 0x85c35a88490c46 0x23f421283ad06da 0x1ec1eb83d90a82 0x1bdc36781a50f12))) (q (q (w 0x23cc494869d0c56 0x65442e888110da 0x2004693811f1036 0xed2009c3dd003e) (w 0x8240f9818900f6 0x221c517804f0366 0x200403a8d27023e 0x28840f94189803e)) (q (w 0x222a0d2c209045a 0xcc414b82b71b7a 0x15bc10bc4eb05ee 0x23cc3a781a50437) (w 0xe021b6c5f10cd6 0x285413e43ad8e6a 0x83c1058c75047e 0x7bc26c807d00fe))))))) (q (q (q (q (q (q (w 0x222c4e5818d0cce 0x47c40d84eb075a 0x17c433f866b1112 0x21b46938771120e) (w 0xed6424801f1002 0x6cc1b68849070e 0x62408f88870052 0x200469385f10cd6)) (q (w 0xdb6009886d003e 0x10fc10483b50add 0x349c2f8866b0312 0x221c009886d003e) (w 0x9f21c3c849023e 0x2b4c2ef8577063a 0x30941eb86b70762 0x19fc479875d03ce))) (q (q (w 0x10b449486cf0be2 0x136c26c841d06a6 0x272c285818d069a 0x220427583ad1116) (w 0x221c40d885d0fce 0x1dc44838889023e 0x223400f88011a4e 0x8243b5431d9092)) (q (w 0xe1c18e856f06a7 0x62440d81951092 0x7c69385f10cd6 0x47c443801310da) (w 0x14ac29483930782 0xc7603a836d0a4a 0xd9a10bc563042d 0xf6c1a781f5130e)))) (q (q (q (w 0xd9c5b48a2086cf 0xc7410b856f0412 0xdb429485250726 0x1d3c33586cf0312) (w 0xa447985f11252 0x349c08f88871036 0x2004436801300ea 0x103c43f4189803e)) (q (w 0x2c6c11f888b1436 0x60c0c58883036e 0x1e2403d81f5130e 0x2204104822d034a) (w 0x47c443881b10ba 0x17c433580751112 0x200469389770e86 0x221c446821b003e))) (q (q (w 0x1d3c4428013023e 0x21b4693818911e6 0x334a03ac029003e 0x21fa0dbcd411a92) (w 0x295c08384851aae 0x6940d98abd1726 0x221c0148075036e 0x17c43358885023e)) (q (w 0x349c0c489290dde 0x1d600f880110da 0x145a0d2c19506a5 0x12141ce87010aea) (w 0xbfc2d985e910fe 0x141c445834d0702 0x152c1be88831396 0x15bc2b684eb0a56))))) (q (q (q (q (w 0x221c40d8029034a 0x22140098889023e 0x6243b88a3d120e 0x7c400886d1a4e) (w 0x222a0d2c0751092 0x13ac1d6837d1396 0x2004444811f1036 0x7c6938771120e)) (q (w 0x15bc104843e803f 0x1d442481a5003e 0x47c4438189110a 0x151438840138026) (w 0x7e0ee8cd313fe 0x223458c85fd1115 0x7fc08f88870bee 0xb5466c40138026))) (q (q (w 0x16a403aca570b16 0x336a0c4c2fb04a2 0x29620d2c2d504a2 0x6942f441b7873a) (w 0xbfc01480130b52 0x10cc0b841a58052 0x6543978aaa82e3 0x1f2c424888d0bee)) (q (w 0x206c4248a1505fa 0xa417b8029034a 0x85c17b8908842f 0x51c64042178052) (w 0x85c0148013007e 0xc765158ca68437 0x6540b689110f96 0xcd419882971116)))) (q (q (q (w 0x13ac0d2888d0bee 0x24444854353842e 0x13ac0d2888d0bee 0xd4c4c5888b0436) (w 0xd9e25c89f286a7 0x17dc00985a515c2 0x86c27581a5111a 0xd4c4e5881b031a)) (q (w 0x24c6ac436d823e 0xd4c282836d012a 0xa4009811f110e 0x13121a9c21b042e) (w 0x94462c82d7038e 0x6341b38c5886db 0x14144e5836d1002 0x22342fb80131036))) (q (q (w 0x85c2758029034a 0xd9e08f88870436 0x220a1c0c18d1881 0x18240d983810836) (w 0x206c0f1825105ae 0x69444685f70026 0x82410d82170052 0x262c533421786a6)) (q (w 0x85c04a82291092 0x86c1a9820906ce 0x69444685f7032a 0x222a10bc11f110e) (w 0x206c0ca821b8cee 0xb5461c43539092 0xd4c61585a51706 0x47c44382290412)))))) (q (q (q (q (q (w 0x65415080290026 0x8240d2888d0bee 0x221c11488491212 0x242415042d5823e) (w 0x22342fb88490412 0x221c1148195034a 0xdb410d42a1823e 0x8a442482d50542)) (q (w 0x47c443881b032a 0x86e10480290026 0x17dc10d8d2705e5 0x1aba150c1a5111a) (w 0x4c150884905ee 0xba150c21b0052 0xe0416ac8830986 0xbdc12882d70366))) (q (q (w 0x22342fb80131036 0x82410b8029034a 0xa8410d88011a4e 0x85c16a801285af) (w 0x2482150c2a10436 0x1a7447282a109ee 0x22342fb881b0476 0x349c1048029034a)) (q (w 0xb5c424821b1002 0x5405a824685ab 0x19e402e828304fa 0xc9c48e869d008a) (w 0x1f9c16a82df0476 0x15cc15d819510ba 0x69444685f70026 0x212469382090052)))) (q (q (q (w 0x206c150818d05ae 0x4c128821b1002 0xf7417640158052 0x22342fb81950ade) (w 0x85c08f8887034a 0x17640d8315002a 0x24fa029c12300a5 0x9c029864b1ad6)) (q (w 0x32dc0e382010406 0x221c00981a5042e 0x1744008015023e 0xfc40940138052) (w 0x116435a4015806e 0x168c361402788aa 0x1a743a78ab88053 0xf941f086b480a7))) (q (q (w 0x47e30086d880bb 0x117425a89931809 0x8062fb8dd4834b 0x23f210bc1a3040d) (w 0x2a34224421b806e 0x13040c784dc8477 0x91e2618c4c831f 0x2bda150c2f10c1d)) (q (w 0x65c2ab42d58492 0xb5e0cb89a905aa 0xbb66bf82630526 0xb5c179c2490529) (w 0x3c4d48bbe85af 0xc9e16b80f301ea 0xa2c103808f0049 0x285a012c2d7064e))))) (q (q (q (q (w 0xb5c012c025038a 0xc9e6318c0685af 0x7ba1a9c23d1445 0xa8c3cb43678426) (w 0x1cf4119436d8eee 0x25fc5e2438194f2 0x3a40d24387952e 0xeb641a87a3107e)) (q (w 0xcf41a0851710c5 0xf0617285de876b 0x1bca1f0c2130abd 0x27821f2c11d13fe) (w 0x594656441b8602 0xc043ba442582ce 0x10fe5b384b2885b 0x4da249c3e71549))) (q (q (w 0x32a443e4135826a 0xef64f883bc826f 0x1dda24acc710be1 0xd5c58b44e588ba) (w 0x14965d7884889ef 0x29c42abc30f0091 0x155c49445698b8e 0x2c14437457783fe)) (q (w 0x109e0b384268b5b 0x2bb22ddc0c5001d 0xdc04c89d7057a 0x55c4d882610ba3) (w 0x179c15681dd1b26 0x89c2988b6e8bb7 0x7746c981571362 0x18462f58485055a)))) (q (q (q (w 0x1842311c5fd11d5 0x10fa2edc3050bb6 0x23a444a443f8a62 0x18ae0a582908c23) (w 0x18ac0948485087d 0x26c410481570bfa 0xab41588d93044e 0x10fe2ed83050a56)) (q (w 0x4a424285310a81 0x20f401b81570c56 0x364c4d88227087e 0xc142fe82ad0562) (w 0x534101443f8132 0x1e5c5de8a528bb7 0x26c411389eb117a 0xab41588d9302ae))) (q (q (w 0x10fe04c843f1082 0x10fc24281290c55 0x10fe18282b1055a 0x2f421185790489) (w 0xbac2458ae7171a 0x9c44888ca7058e 0x44446282eb1ac2 0x2f604c88410fb2)) (q (w 0x1f6405e815d0f71 0x2f621f889906aa 0x89c692826318b5 0x9d4122c1571452) (w 0x2a6a163cb1302ae 0x22220f6c03703da 0xffc4a980d3185e 0x12c456182eb0df2)))))))) (q (q (q (q (q (q (w 0xee449b8a870f96 0xac421f80bd1ac2 0x34c22d8a9a81a7 0x358405e82c703da) (w 0xdc04c8b13087e 0x2c4c21f82b104ca 0x6bc63a40d38132 0x2b0c2bd80b301ce)) (q (w 0x301453785b905e2 0x260c2c989530816 0x1bec46d86f713f2 0x20e20f6c48b0962) (w 0x275c25c8181118e 0x20fc1268dcf051e 0x1f0c3d1804103da 0x36a418988331062))) (q (q (w 0x12c437b88d30772 0x358405e82c70562 0x10fc06988430916 0x34c15e80991626) (w 0x34d425840d38132 0x16641f38d7283db 0x1d0c286851484cb 0xb1e3b889770c36)) (q (w 0x233416380371069 0x27ac104822703f2 0x131c21f80bd01a6 0x9741268db51b36) (w 0x31f411c8de304c2 0x78c04c82930522 0x226a163c14b0562 0x17443e6891115be)))) (q (q (q (w 0x274c69180bd01a6 0x914505825d04d6 0x9d415583370666 0x78c15882c7055a) (w 0x2c4c6b0838a817b 0xa9a069c099017a 0xb7c4b08d9b045a 0xe745f8896b0dda)) (q (w 0x22e41218af30fb6 0x17dc64c88431136 0xac41dc8d210716 0x91604c80bd1626) (w 0x22dc445840b12b1 0x28c463389e31132 0x158c592838b0bfa 0x4a42f384c916f6))) (q (q (w 0x60411c8261049a 0x52c0b682930522 0xab41828d931632 0x2f404c8b13048a) (w 0x35f46aa42458562 0x9d615882ad060a 0xd7409785631b35 0x1acc6e485cb098e)) (q (w 0x52c5f642938562 0xa4c130826b0522 0x264122827501a6 0x3262069c2b1017a) (w 0x291a122cc671632 0x27ac5058275860a 0x3722149c0d30562 0x3722153c2b30b4a))))) (q (q (q (q (w 0x3a422742ab9a12 0x20c2158c45d055b 0x2982163c0370afa 0xd5643e8629172a) (w 0x55c104832f03c2 0x1221aec87510ee 0x166a21fc30d19c6 0x2cec211886f095e)) (q (w 0x23c432387470026 0x1bdc37c8983132a 0xd54259821f0432 0xd7421f887d0c52) (w 0x20c443885ef10ea 0x1e1c0ab87e5006e 0x14c443b87a902da 0x16d41388d3902de))) (q (q (w 0x1d9a1aec30d0092 0x1241ae82c7065e 0x20c41388d39061a 0x19d448f42c7806e) (w 0x30d40a28143065f 0xdc418814385ee 0x32cc0d9812c86bb 0x14b420482090432)) (q (w 0x12464e887d06aa 0xdc4188871061a 0x12d43e487e510b6 0x164443b8cf70bde) (w 0x21ec3d482a311de 0x29741388d3902ae 0x18a452d435590ea 0x21d464e835510fa)))) (q (q (q (w 0x1be42c8899506ba 0xa8c25a88ef03e2 0x14c4163887b14ba 0xdc41885ef10ee) (w 0x5bc3c3816d02ae 0x1241388d390f52 0x13ac18e41f1861a 0xbec163c87d196e)) (q (w 0xd5601b88310bde 0x244a163c5ef058d 0x99c4ad85e9090a 0x17bc27585bf0eae) (w 0x23bc2c88c8486bb 0xd742b783dd15aa 0xa8c1aa89b1058e 0x5bc0ab887b14ba))) (q (q (w 0x34e43d4816d0f92 0xc34024822904e2 0x124114857d03e2 0x7c401b8831061a) (w 0xb1c0e385da858f 0x34e441881f10452 0xc340248271006e 0x1e7c22e8d2683e3)) (q (w 0xc540f887fe858f 0x47419687be83e3 0xd5601b87f9020e 0x20642ab85ef0715) (w 0x20621aec1f10ffe 0x11b448f41f183e2 0x10fe2a2883c8813 0x48c00781970d35)))))) (q (q (q (q (q (w 0xd740f880371062 0x11b44ff8cc088db 0xdc41881f106ba 0x20c4687835c88db) (w 0x48c1298295006e 0x20c42368091001e 0xbb40f8835d006e 0xdc41881f106ba)) (q (w 0x20c40e2820684a7 0x3cc00789a7006e 0x78c0f8825301ea 0x4940e28c7306ba) (w 0x94c07a80f3001e 0xdc1ae81f11062 0x5bc0c28bec83e3 0x10dc68b8cbe84a7))) (q (q (w 0xd762fe879685db 0x2f4149838b0129 0x98c5f3446d83e2 0x12c2286c2550522) (w 0x8ac2b7451588b6 0x1746124828e8b73 0x2522edc4850961 0x5743d946038c06)) (q (w 0x18ae51881fe8c53 0x7fa149c29303fd 0x36440f84245848a 0x1a6e2fc8bc48c8f) (w 0x248234fc16b1a51 0x180452946af862a 0x1afe2fb8a028d67 0x16ea030c29300c1)))) (q (q (q (w 0x180464545bb993e 0x1b6666181f08d87 0x7c2388ccdd03e1 0x9ec0f8472f99de) (w 0x1cd601b8a1e84f7 0x300239fc00b16a9 0x17cc5374765891e 0xede30083b68ecf)) (q (w 0x1b5a181c30303e1 0xc3c1b346d7806e 0x1dae58a81f086cf 0x7c23bacccf03e1) (w 0x33ec0f847db93f6 0x17d62fa86208fcb 0xe1a1d1c4cd0745 0x337c0f843878bf2))) (q (q (w 0x9a613481f08bf3 0x2ffa18ec5fd0639 0xc00046218c0a 0xe18786828003) (w 0x2f52341c1c703f9 0x71c101415982b2 0xb1e16380948fcf 0x199a3fcc5fb1459)) (q (w 0xacc17a4667862a 0x1ffe3008a5e85eb 0x176a000c0050001 0x2d2422640058dee) (w 0x1d617d80748bb7 0x7da40dc59114ad 0x2c4a0fbc51b0e3e 0x1c7e04c80bd0716))))) (q (q (q (w 0x1c7e38f80d313d5 0xc4605e831115e1 0x1e5a419c2391b9d 0x2c222f9c7990be6) (w 0x6042e84871860a 0x1f563ff87d490ef 0x1c7c15a815f0e65 0x1a040ce82ae82bf)) (q (w 0x2f438f82b502be 0x103c085847e82bf 0x26e44b3835b0c26 0x20bc3c0883f106a) (w 0x193437b87c30fc2 0x14c42a084b3006e 0x11b418c82710716 0x34840af80410526))) (q (q (w 0xdc10042af8622 0x1f4445888391206 0x1c7c6ec8311055e 0x1a42157c71f05da) (w 0x80647e8a550402 0x316a04cc099055d 0x26438f82b5044e 0x94e129871e855f)) (w 0x2404c82af0342 0x9ac691409982be 0xad404c815717da 0x998e3e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,8782736489774992637541603795533838),(2,1855604551102169120),(3,14794586003383372562438),(9,1491030),(10,100066296062006),(11,12886425686),(15,1139543209426755758),(17,7674741838959682371724),(18,102816619552919),(19,15052993573043837698114),(20,316944992623171196288982704190),(23,1044962122311057582),(27,516155),(28,139104396075228),(31,102816552321087),(36,12885426239),(38,124824321182498850242396171),(39,1139543212648169648),(41,8356949506672030896337829201444889),(42,96768768655499),(43,129207784038539),(45,129207784136843),(46,123314603015258981840576578),(48,12281446447),(49,2028404380540865417948601748922374),(51,703177750965524787600633831443),(55,544983938792669216),(58,9335151513209727836338),(65,1094503917570801798),(67,842269899086766219),(69,8670811983992216232071),(73,1058449279075877039),(74,11677450286),(76,131956831953079),(82,6493974569610265067654),(84,1002755310541218761608228102150),(88,105565330817087),(91,136905573081177),(94,12953510063),(98,103366643605651),(101,4722848421910810181674),(103,116010826260627),(104,6899870495975064780863),(105,16174817463),(120,2434136767347830231678982132613144),(143,4169360520860974448654),(144,100954161428869262558674958),(148,16980345011),(150,264157013802066686670622294039328351149793957090967577),(151,1062978719843827886),(153,132505379938449),(154,66800826086393288456257672),(155,12323560016521382674446),(160,139102986404025),(161,71032915167419061991907391),(164,673463562802440916150167601159),(168,38689869393186286123597850),(169,106115422945456),(172,25577393810344079191474197003519500690074068238353),(177,4722776354420362051613),(184,14832787611),(191,1819509227992186914),(194,12685074598),(196,139104529948859),(199,886472062269703258505560317959),(201,10846928735012546469894),(202,704545),(210,316947410032070549528281030678),(212,7302553858654636807934968194465862),(213,11585037196439035723823),(218,1040432681274704047),(219,38689611206323248063561770),(222,12987642871346728271904),(223,13355924648406880313355),(224,102816552280127),(225,10994736881380318609451),(238,16980476089),(239,139104932520041),(240,1139547611030438076),(242,133050571571281),(245,108211921663782136048042022),(246,38689020824942296810389526),(248,639039),(251,267427389981714202635886968846),(254,1139542662825083059),(255,1572993),(256,9297861645065597206560),(262,1085497268072161446),(266,111829881547431942942285874),(267,8486322025257252274310),(269,576509136184238112),(270,38690090862199910749888537),(273,12550856861),(274,38689795484596856347287584),(285,465522895143708307142464802077541291606022),(289,9298212957725321977899),(290,16174293070),(291,1094503917570834570),(293,15637487750),(297,106115154362513),(299,9298280541963551178928),(300,842273747578863766),(306,16106856529),(308,2332742054721546701964535277076506),(314,139104932602040),(317,4464580474837332598801),(320,1135039060446134318),(326,828762948696924295),(329,1499265),(336,117270416639030957860732957),(339,1121529914053157047),(341,1121528813870055600),(342,12617969311017995788313),(344,1540278906014588953),(350,136351924822074),(352,37783101309053563839307835),(353,139101174210617),(354,1414163272303001642),(355,100067235799086),(356,1414163272302936090),(357,1414162721943142426),(362,103916399681686),(363,12550856879),(372,136902151209120),(377,102816619479190),(378,1139547611030405303),(380,16980074643),(385,3394534210571746811918),(389,9335137998014611202235),(392,139104328622263),(393,828762948495360138),(395,1751935443647512622),(398,37783396443445742937571357),(403,34760011924706101771714630),(406,284753715345052500817749450778),(407,71032915140390865480040511),(412,1085494517279621265),(418,14794739153262386675778),(420,16913244361),(421,131951865233441),(425,4722884429266077171738),(426,3529523067207544139358644556120096),(430,136349106577424),(431,16309305531),(432,846849518089030855946956030024),(433,827042477460455760500823244872),(435,11142342363015744405542),(438,1116971876250738704),(440,27808540869951695685419030),(441,91276187042908412123127846),(444,1139540462124204220),(446,108203104088588605979025455),(448,9335133471323024785552),(449,127008761258150),(450,1121528813870252208),(451,309519768837001462063827255318),(453,106115154051119),(455,14563745926),(456,8892389116999019921579),(459,27506309356490795795062810),(460,13651113095330339184727),(461,100061531529270),(465,33853797224871843596697634),(466,262466865186225991416331452422),(470,599219198787494473329384284192),(471,9298023752660876247072),(474,199027308986435),(475,1855545174051389472),(476,12953518237),(477,126941195970631135958482956),(478,1135039063265132753),(479,14832722058),(480,114852675792881974466060347),(483,53198639723788536736989320),(484,1058467422225785007),(485,6715177841166370914336),(487,8855139787297373487166),(496,111225898279992691584933935),(498,139101174456477),(502,12987084338676909056032),(506,103366643499142),(510,102265051127866),(514,6973711533054328791094),(516,71031291808897980530016319),(520,139104530219191),(521,138555109081181),(522,846853145309220565352855535686),(524,6936818041062713122950),(525,139100771664029),(527,1094503917570900114),(528,1099011912292032595),(530,8929021365024385671193),(531,62127843319841),(532,247607957310063223079140941863),(534,139100771729565),(535,127243722573444371188432916),(538,69822365957758153963716671),(539,136905506881729),(543,9335119983613819355194),(561,34088149114895),(563,108202661326189092844003375),(569,2031833),(570,6899911046514189877382),(585,36574175471417386980343833),(586,4722645732437975711758),(587,105564793913407),(589,2515266406971510306941989988876316),(599,284754017687187878264692801561),(603,1139544862251368636),(606,194620672491619),(607,194621209362531),(608,194621209395299),(615,299613227610234533880162254882),(618,4722758339472834953238),(626,79170810601488),(634,91276186988859717694111755),(635,103367400792108542871592982),(637,10469621793),(639,1085473625686147217),(640,9187527987483609186358),(641,13282196226605859799080),(646,1094477526070411414),(647,9298276038364058402992),(650,12987084355170455969824),(655,316947410474810426097557692478),(658,12618437700773613142038),(659,8929287092249566265450),(664,16107307089),(671,87971265175567),(672,576511335207518240),(673,8539466439743022005193428015923222),(683,12885418031),(684,9664413777),(688,15906709713),(690,53199045570172556856615046),(691,30225396254376791973888010),(692,105564793937983),(699,28724166703),(702,136902151200944),(705,4722929482856214806560),(706,136905574031544),(707,1099011915513651410),(708,133605830926514),(716,16107044953),(717,1675405039932162132),(718,1675407238955417684),(719,136351656190009),(720,136352327213111),(721,22482518078),(723,1117024664487215270),(725,4722780864068645797914),(726,103371643597288141908271126),(728,15704342617),(732,1085495067505189009),(733,8965964399369407094918),(737,1135033558256771143),(739,105564793724952),(744,102816686727334),(746,139104530219186),(749,344402311548263275997368441055444105166870),(753,12765664862997775466522),(754,12482977850),(758,508942496047685664),(760,28992077886),(761,1135043455203942416),(762,309519165923766794971811274812),(764,56219515188052594310389774),(767,626464155262989642046774902816),(769,96720485545050481082433568),(771,14351864145614343323654),(772,1053945679448522926),(773,14499438098204019736582),(774,163425615864559321056148537350),(775,1747451633954258978),(776,4868095252287207758070364265250838),(777,14942159955973048975366),(778,15089733908562725388294),(779,1842027226129039394),(780,15532437764030356406310),(781,3481969),(782,2616715591679679256470698315931670),(783,3547451),(784,36574175403855696391241760),(785,4464634533977927385120),(786,1769969632091111458),(787,9998432544218889142278),(788,128649974259741),(789,16241401970),(790,3514641),(791,3547409),(792,16980475997),(794,4169450606598893985824),(795,3547417),(796,205517995937372217347250667526),(797,3350811),(798,4169432585602442068000),(799,139104664256712),(800,138548129538064),(801,3547421),(802,1787984030600593442),(803,12322816898390254821383),(804,1801475039548588078),(805,1058448728716075162),(807,9150675031733708955702),(808,64640729236572871077548868048787881999),(810,487301465229079083184048208329127470645254),(811,3350823),(812,12987084339226664501265),(814,163425616307353245215308726278),(815,3350827),(816,12886081569),(819,4722830383870988599310),(821,3547439),(822,139104932823256),(823,1693423836756484184),(824,136904768413846),(825,163425616602532670644250820614),(826,69822365953250156289835071),(827,544971292731113504),(828,3383607),(829,139104597278905),(831,3547447),(833,76473413374560222181712043),(834,1121528813870317752),(835,576493741612089370),(839,14020088512500852293692),(840,10469711900),(841,14499591248083033849922),(842,128452353245149422426865676),(843,126034501605920164077453324),(844,126034796753829742013726740),(845,11806479192865622130720),(847,990878239617589387),(848,4888645085047202400040100240490528),(849,11142603570144864419854),(851,3547457),(852,3187043),(853,2028448957264014187361744988487686),(854,3187015),(855,11142297321521979711530),(856,1089956879381799003),(857,1585329197415661585),(858,15052993570294320398402),(859,14942313105852063088706),(860,12064621030353373036610),(861,136903694917825),(862,562999987106463776),(863,1585335794418778144),(864,12987016785231180177425),(865,1585329197147611168),(866,102816552181823),(867,106115422896285),(868,8670811983992216363163),(869,13355924648408021327914),(870,819750795531894807),(871,3514703),(872,3187027),(873,309519165923766788373264859153),(874,134156727894228),(875,96718788228419618752167965),(876,3948013093976497405969),(878,38689020824938449124016198),(880,3514711),(882,139100771770507),(883,38689426653311919024750614),(884,3416411),(887,3514715),(889,139101174431901),(890,38689574245281106233901082),(895,102266258841655),(896,38689574245281106435366974),(898,9150639005139001679915),(901,1094477526137757831),(903,299615645461891774238419107865),(904,3948013093976497332238),(905,284758551638698843234070356047),(909,85771571175457),(910,3383659),(911,16644579511),(912,32342381650910976496189482),(915,1612413472376414278),(916,100059182276637),(917,73451135930705168943153297),(918,108202698242195238399959087),(919,3246942243583560917006),(921,1035929081647349934),(922,32340979549720044529565710),(923,1040432681274458250),(924,1139547611231772903),(926,9335133471323024908448),(927,8486344547653704138899),(928,21436154476303134535663187721095340074),(929,3449203),(934,1116971880478531599),(936,38690090862199362336251929),(937,12322934004626561294410),(938,61816607172050968150277726847409750098),(940,13872496536164938293303),(941,1504253408134668358),(943,133606435250386),(944,103366643826849),(945,136903694721208),(946,37782879876059936313393181),(947,113643639274792352479641625),(948,1094473127419191359),(949,279796514099209852773021655054),(950,1089950282311655439),(951,129758144512204),(952,28455206974),(953,103367400792108542938767439),(954,31133086873890826404233238),(1002,72541304957388949941387292),(1005,299615645461891783584133873686),(1010,34155954829757058545614870),(1011,1058448728581857422),(1015,72539681625894416395108392),(1020,4464621029226359275576),(1023,508955141706596384),(1037,1139531664957333621),(1049,133605830574131),(1080,139104530170049),(1083,102816686727207),(1102,15680799886141133815856),(1109,1540364119575298115),(1110,102816686727318),(1123,13208332681419566997542),(1124,1080959577744744497),(1125,1504264403250921542),(1126,1135039063265132714),(1127,842274297670328455),(1128,14832836817),(1129,3383655),(1130,153521189446297461233054695446),(1131,2941231),(1132,4722659250934311682080),(1133,3449209),(1135,136905506881719),(1136,2292159898610926742703634253226018),(1137,1094503917638443206),(1139,105565331505215),(1140,316947410068982056475947171862),(1142,963152110539021030930667094022),(1143,4464634531778367258656),(1145,27717009470),(1146,113643749955257344492838937),(1147,842273747645841542),(1148,4722911482202137542712),(1149,1121528814205984976),(1150,576509136184262688),(1151,316949223900487379383126261798),(1152,96718234826095207838384153),(1154,136128068501605072126751667837006543773702),(1155,3481959),(1157,4722911475605067776056),(1158,1116998272918601785),(1160,2031705),(1161,12987052814028199165977),(1162,307044495029306091031447011394),(1163,4722875446807511941168),(1164,309521584070549424160954171448),(1165,139104932954328),(1167,1058448728514674830),(1169,1094478076094898346),(1170,96718788228417968880746513),(1171,131951865233501),(1172,28723642430),(1173,8633945489401927565418),(1174,111829881506892948957519927),(1175,105565599940671),(1176,102266795728959),(1177,11142315338119512449038),(1178,102266258858047),(1179,991321),(1180,38690238400125353480118301),(1182,138554169442397),(1183,1094477525801844870),(1184,134156727894201),(1185,13423141001),(1186,544986138285834302),(1187,122407096840672632358789126),(1188,37781330205425513064038426),(1189,1094504467595583692),(1190,1139543212648366288),(1191,1139547611231568050),(1194,4464621031972453687313),(1195,6715272446999947296814),(1197,3514721),(1198,316939249376860688774806634513),(1199,16617195862012035748447702737404116998),(1200,3481935),(1201,3449143),(1203,3383643),(1204,34156102417216048789192733),(1206,3416379),(1207,309519165923766794971609792538),(1208,129205167055002),(1209,10537361542),(1210,247613398103517356856353030178),(1211,28186771518),(1212,3481903),(1213,136905507012792),(1214,127008760971398),(1216,3449175),(1217,3383639),(1218,3088727),(1220,26599578134329822517215302),(1222,1040432131183337622),(1223,1116992769119412278),(1224,136351656386614),(1225,2892119),(1226,3416445),(1227,16617114724944771795730637837180223498),(1228,2810177),(1230,14315123807345938333762),(1231,1139547611231617208),(1232,1139516821147631770),(1233,103366643826827),(1234,27808540770861508565794848),(1236,12550627462),(1237,4169450606598625550368),(1238,13392818133256905547802),(1239,13356212883732445225039),(1240,1085473625686343855),(1241,136902151200928),(1242,864791189852258327),(1243,105563586011200),(1244,3383631),(1245,13023865234634687766542),(1246,13577312602188029632529),(1247,2842967),(1248,34760011924706101771681818),(1249,9298280537558256320614),(1250,34155991790799201449361446),(1252,1139547611231748312),(1254,136352328237113),(1255,136351656714294),(1256,12685074582),(1258,1693419988129865753),(1259,1040432681274720431),(1260,1040432130981970062),(1261,1089997560506671187),(1262,1134992872366907451),(1263,9297942725251046023214),(1265,136354877939814),(1266,1139544862251368641),(1267,132504104591520),(1268,139103053611165),(1269,16644964481),(1270,842274297670393994),(1271,132505715417264),(1274,30225285519868054676504586),(1275,6494024117452704669832),(1276,3383667),(1278,37783396492987538130534425),(1279,12550873242),(1282,8633918497494601515146),(1283,3122240455364105195389349438561857214248787978),(1284,247607956756593337525648572422),(1285,16913399937),(1286,113643749955256794804297784),(1287,129204361674891),(1288,3416435),(1289,8855491099955487432747),(1291,12282159242),(1292,8458366497383761163933457907425306),(1293,13651153631026661179442),(1297,576493191252230170),(1298,1585329197147226129),(1299,1085473625417687185),(1300,10470162465),(1305,864770297587572761),(1306,14027415690),(1308,11843088949288446083094),(1309,139100838338653),(1310,3481963),(1311,16980476124),(1312,11585073225236054728730),(1313,1139547611298496696),(1314,3416427),(1315,139104932561080),(1316,139102985756733),(1317,4169432583401338306577),(1318,131954281152545),(1319,886441541578812005919631360070),(1320,1135043461780512846),(1322,16912449625),(1323,1139544860908855483),(1326,16643727438),(1328,13577366650333239574576),(1329,3449191),(1330,121510599164104),(1331,4722659250934043246624),(1332,119311240364231),(1333,16712007896),(1334,1121523313090379914),(1337,4169378540207890579470),(1338,2028466290842674116885172300431366),(1339,69822365953251805557276735),(1340,12953452704),(1341,576493741612023834),(1342,12987624799772540108832),(1343,1094477526070509718),(1344,1094477526070542490),(1345,1139543212648243404),(1346,139104932790455),(1348,93695994050526330417889302),(1349,14564253847),(1350,2028466291749516060052333485178886),(1351,126450683027543),(1352,70727916529743920173146144),(1353,4169450597799847788561),(1354,1094498968359362743),(1355,11437499272096421175318),(1356,4612231017210124419128),(1357,576511335744389152),(1358,1585333594590093344),(1359,4722780864068645896254),(1360,562999986703908926),(1361,693282995252667918627511648273),(1363,127007620407462),(1364,136905573990589),(1366,100063276326966),(1367,139100771729562),(1368,262474119589653374185372729350),(1369,38688873246482259215908886),(1370,4722645736836559061014),(1371,132502963167313),(1373,32342381650910976496230442),(1375,1504245711217238030),(1376,1558314196654440474),(1377,38689020838453646253621274),(1378,35063091961364546388115530),(1379,134706483708114),(1380,16309305554),(1381,136905506963639),(1382,27918336062),(1383,4722722307926835838990),(1384,1094503917571096746),(1386,14295900304),(1387,38688873214956512337248288),(1388,96768767614991),(1389,856755455849084218238610710554),(1390,136905506832567),(1392,136905574211810),(1393,85771571404816),(1394,75264635322574957228515506),(1395,38688983931451399874019357),(1396,100066296061976),(1397,1504317179809054790),(1399,102264245534753),(1402,1135012671428460607),(1404,4722645736836559159318),(1405,414379548592291865),(1406,8670987639222433071242),(1407,837755300987248698),(1408,995365892299145248),(1409,8855306453475109773486),(1410,103371643597287042329468950),(1411,106113609965617),(1413,37782916756028488824389661),(1414,15975159621249294188566),(1416,109413756493959),(1417,12483674158),(1420,139104932995265),(1421,9187564043226314096814),(1422,1139547611231748280),(1423,105565598990369),(1424,1855553421395558480),(1425,2434166482744992868098160277864488),(1426,127558852821192),(1427,133605495578802),(1428,1121530463808970968),(1429,1080969475363045439),(1430,102266795712559),(1431,106115489857593),(1432,38689020824942297481789462),(1433,4722659250934311747616),(1434,139104530301116),(1435,70726772642440921022529576),(1436,9335137998013873062076),(1437,1540278906819895321),(1438,316947410068982056475947171866),(1439,309521584070549424159477440537),(1440,16617195862012337906097615151594356742),(1441,139104597278877),(1442,1139516821147631786),(1443,1139543212648317132),(1446,284758853980834210783664201807),(1447,309519165997517732023195992098),(1448,13577366650333239771215),(1449,16712007869),(1452,940909693458729988909940834361),(1453,1121528814205984944),(1454,1062978719844114637),(1455,1139543212648112304),(1457,12765561280206010277917),(1458,508957341333971006),(1460,1085495067505336465),(1461,316947410032075056976199131158),(1462,126456722677824),(1464,544986136607719449),(1465,11806208975238779568153),(1466,14905419598461042745378),(1468,132505110683753),(1469,14832705692),(1470,76473487107478473721511964),(1471,12550750369),(1472,103375480398456633684475911),(1473,136905506832571),(1474,1094504467595583690),(1475,819750799357239312),(1476,15089945614032249954338),(1479,8670811988390866796691),(1480,129205167079563),(1483,102816351076506),(1484,12550750362),(1485,106115489988765),(1487,12618036865563303231567),(1488,4722659247634904252433),(1489,203417369329699),(1490,213862662848611),(1491,37783211903933668177215517),(1492,9335142504913780211913),(1493,8928769129908672118816),(1494,9664208929),(1496,119311173255368),(1497,105565331505198),(1498,1121502422705299632),(1499,1139544862318362829),(1500,12282282134),(1501,15503646855),(1504,127558852821209),(1505,136905372664009),(1507,4549733153368333559497584336828786951971872776),(1508,139104932921527),(1509,139104932823227),(1510,114852565058373786924490781),(1511,17115838850115866569862451978368598026),(1512,4722888963654916128830),(1513,842273746773524627),(1515,136905573990583),(1516,103366643867802),(1517,1121528813870399705),(1518,15638143187),(1520,1094501165839016090),(1521,11437499272096421175334),(1522,1777869),(1524,837755296960430113),(1525,767558189680284468151704805398),(1527,127558852821201),(1529,1932092074401251350),(1530,128652524994593),(1531,6490952961510737668298525853024288),(1532,3039575),(1533,693273019548548698589418889223),(1534,85767947296801),(1537,12885639201),(1538,12618090910408166268950),(1539,12618090910408166268998),(1541,309521584070549423609587621913),(1542,139101174431904),(1543,139104932790456),(1544,139104932823228),(1545,128655746220065),(1546,4722888963653842223154),(1548,2974031),(1549,139104932954300),(1550,8892375600151817486536),(1551,100953939833753197487767566),(1552,14315123796898765725730),(1553,38689020784402751794970641),(1554,14905419607257471377442),(1555,103916399575194),(1556,13651153631026661310546),(1557,1121529914053157080),(1558,9150161571895816208416),(1559,16309174461),(1560,1040428282691068039),(1561,132502896590993),(1562,1058449279075868826),(1563,72846377854976078946623630),(1564,14564352146),(1565,16106864721),(1566,8633913992245169733770),(1567,1085463728604979342),(1568,4722645732437975711782),(1569,136128068501602596246709990553058151620614),(1570,1085494517279613073),(1571,38689020838453646253965344),(1572,27506309415048039130251290),(1573,133603280773290),(1574,129207784259722),(1575,792320314938127972792055300143),(1576,1094478076094660755),(1577,1085496715766096047),(1578,35737819283481),(1579,136905506963634),(1581,106115221553297),(1582,103366643761299),(1583,264948790484262719457119920175),(1584,12215050379),(1586,76169041660440417046806560),(1587,16644055118),(1588,16644055130),(1590,106115489988753),(1591,1020133624216305994072532320304),(1594,3652653506969536118790),(1595,8892127876880121692304),(1596,96218677297287),(1598,1040432681274695830),(1599,174242352154171129044871674471803426930705),(1600,133603280773274),(1603,111829918476942290041921591),(1604,73450877460084016599351430),(1606,139104530219195),(1607,93694038682141518159069203),(1608,139104060145843),(1609,1585329197416046624),(1610,32342566145363964701524006),(1611,127008760782983),(1612,16912490574),(1613,101167352037514),(1615,1094478076094898315),(1616,13577366650333306880080),(1617,12322888959833724805134),(1618,111225898279992691517685777),(1621,27506014208585616442236954),(1623,102266795933759),(1624,864791193677455376),(1625,846779546095444138),(1626,96217066496138),(1627,1135039612953886896),(1628,864749957629435968),(1630,11745247375),(1631,136905507012801),(1632,6899911046515867697290),(1637,1094503917571063974),(1638,1035927981665935530),(1640,16443203767),(1641,12550873258),(1642,127008760971335),(1644,14832787602),(1648,8633895931661332865078),(1651,27506309392519592814026778),(1652,96768768532615),(1653,15052993573043099418649),(1654,623985859804967667872587481233),(1656,136903694672038),(1657,101717107851414),(1658,9298280541963484070064),(1660,105565600006207),(1662,4746544415960542909805972800405518),(1663,16241279065),(1664,1121528813870047398),(1665,75262569071029084193243276),(1667,1932114615060856912),(1669,12322906976431257542726),(1670,12322906976431257542670),(1672,454633859402228370675813027716574434410502),(1673,1053947878135644223),(1674,96768768688143),(1676,133048557641745),(1677,1089971176120139839),(1678,95667175956526),(1679,100067235807295),(1680,16912711773),(1681,1121530463741853880),(1682,869298093920878737),(1685,8486321992267675230262),(1686,2028466291749516073564784185065478),(1687,4722848400468722704410),(1688,136902151110816),(1689,76473561182700542774075563),(1691,12550791307),(1693,1139516821147566240),(1694,7084346957653296545808),(1695,1040455772025577647),(1696,1139516821147680944),(1697,106115422748829),(1699,1058470169796796554),(1701,1035933479626129471),(1702,864791194482761756),(1703,1099011913835569335),(1704,1058470170803527855),(1705,842274297670402223),(1706,1139544862318485692),(1707,12765628834750780792858),(1710,139104060145757),(1712,16913465473),(1713,12322888959833657434129),(1715,16643727447),(1716,34760233285634986286137366),(1718,8597218681173656813710),(1719,12617998483),(1720,9298212923638247186507),(1721,729166),(1722,134702523932838),(1724,133048558100567),(1728,134703127953584),(1730,15570763865),(1731,12550873249),(1734,74962293209700666021634215),(1735,12322816898391328538631),(1738,138548129792081),(1739,85771571306524),(1742,133602945056915),(1743,15637733513),(1745,13758685321),(1748,12349530259),(1751,1094475326510383247),(1755,864776894657339417),(1762,37782916756028488824365081),(1763,27717009467),(1764,1121530463808970936),(1767,133605830836370),(1769,129204361453607),(1772,16711688349),(1773,106115490013344),(1777,132504104624303),(1782,1558295504352665629),(1788,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed20afc2530465 0x2f438f815f030a 0x6641c58280817b 0xa4c1888099017a) (w 0x122c3d6409981a6 0x12d4259845d14aa 0x34e2a8876e817b 0x57e3d182a91081)) (q (w 0x22fc09b8d711135 0x64303413790fa 0x1e9424988528467 0x94e423884f10ae) (w 0xf5a140c7ff1179 0x6ec36542939832 0x21f452e86bc855f 0x122c43e42b590de))) (q (q (w 0xc46151849285db 0x27743e182ef1085 0xe2e2d48b4286b7 0x103e3dd8053117d) (w 0xe8a176c2ed10dd 0xa94194446d899e 0x1adc35a817f1712 0xf341d240f181e2)) (q (w 0x2d400e83ab0096 0x113423e847f1436 0x102c4c1896713f2 0x23f200ec45b0916) (w 0x8e44c6404b82ca 0x15cc25c84c70b02 0x154607487b0874b 0x193621c88d11839)))) (q (q (q (w 0x5c340c0990025 0x11342a88820802f 0xf9c4234551973e 0x5ac3c0471f90a6) (w 0x23462d28ae0917b 0x16a40948bb10b15 0x1b0c4c98b9e91bb 0x213c373884691cb)) (q (w 0x74449148eb83fe 0x16446e448f1993e 0x1d4620587509207 0x149e1c9839d0a4d) (w 0x180a484c52d1941 0x7fc3d287b517ee 0x243e23080528c07 0x24763d6829b1095))) (q (q (w 0x1eb43db851f0f61 0x226447a87ac9243 0x23d60ff887f1096 0xaa43e080990f89) (w 0x99c33d49238546 0xa06140887a8cf7 0x102c60289bf16c5 0x365c24685589277)) (q (w 0x365a2acca9b11fa 0x19724a8c16d02de 0x43c08581d503ce 0x355c28d8a610032) (w 0x259c38e861b1a16 0x324c37b86fd1372 0x1e143c985310a5a 0x1e220eac39d0932))))) (q (q (q (q (w 0x17dc54d895388ba 0x34324acc7770932 0x25a437b81d51372 0x12643c985311926) (w 0x25960ab895883ab 0x342c00c86270101 0x42c37b89b907ae 0xe7465584b3021e)) (q (w 0x1e546288cbc8103 0x6cc2ba82df0406 0x146c2ec85df020e 0x265423e8d570a2e) (w 0x1bdc37c89670e3a 0x254c2584627873a 0xf742b6852b0c4e 0x1e0411487770102))) (q (q (w 0x259401b8315170e 0x1dec3c280990efe 0x55c0ea84990bee 0x1e2427284b08103) (w 0x16446a7879483ab 0x11f42ee83ff0816 0x1bdc37c8967132a 0x49c38d81d48c4f)) (q (w 0xdc3c087890c4e 0x7fc3c182ef1962 0x25620eac39d091e 0x20401f81271452) (w 0x14142f940818132 0x15bc2958ccd1272 0x1cc68683dd0ada 0x1bb411489610406)))) (q (q (q (w 0x25bc6ab80950f26 0xbac08881b30376 0x2043c080370eca 0x123c1ce85d30132) (w 0x123c08886f48103 0xbae04081d503fe 0x197414c81870c31 0x15e42ba86cb13ea)) (q (w 0x42c29a8b830f2a 0x355c2ef85dd021e 0x1ba4522899507fe 0x78c56689770e02) (w 0x7fc247878d0f0a 0x2043c182ef03aa 0x61e3bf82eb0f02 0xa6461083730c1d))) (q (q (w 0x6e403e866683ab 0xbae0758c8e8533 0x260c33c8beb0899 0xeac1d9851686e7) (w 0x2d6c1e283848757 0x37e4131899e8767 0x1e6c0b087a48aeb 0x20ec25d88388be7)) (q (w 0x189e69588228c33 0x73232ec45b11f9 0x24fc32541cd83f6 0x15145ae8b4683f7) (w 0x199e17b8c4a8c97 0x1a1e343842914f5 0x12a37ac4851289 0xe64440404b87d2)))))) (q (q (q (q (q (w 0x1344265888f1146 0x2d605a86728733 0x27e051809f0271 0x1432051c6e10899) (w 0x2a546e780cd0192 0x14842f340c984aa 0x17f42fb892a819b 0x68c02a44d183fe)) (q (w 0x8a466681d30012 0xb7c64f835a8ce7 0x1d960cd85a68e37 0x309a30ec40b0c39) (w 0x11f23bdc419038a 0x18e62458ac10c72 0x1efc3cf8b3f101d 0x1d74347880e8f1b))) (q (q (w 0x11f440589670a0a 0x277c1ce848f0bea 0x1a3e2e988090f7e 0x30bc25c83ff0e41) (w 0x6cc1ce8c8106be 0x19d44b882071046 0x123c0a3814d0296 0x209c01f88e71a9a)) (q (w 0x12418681f119f2 0x57c481883c8f27 0xcac5e685dd052e 0x1c9438e86a70eba) (w 0x1f0c57f8be90d96 0x27640d981c51076 0x154047871b0412 0x17bc01b80f5001e)))) (q (q (q (w 0x13246ce84b903e2 0x26322eec5d30332 0x13242ee871b849a 0x71c66945dd8092) (w 0x130c507883f1936 0x1e4c01b81990bba 0x3d40c285ba8bbb 0x1c82481c92f14fe)) (q (w 0x2a040d9826b0842 0x7c41ce8c9f024a 0x3c0918c888843 0x2024481819d0842) (w 0x24bc406848f0986 0x155c25c85dd0f7e 0x32440644218f26 0x1c6a064c557125e))) (q (q (w 0x34fc0cc897d005a 0xb412d898c8bbb 0x66469f897d1622 0x1e4c21080c90e37) (w 0x25f401682f28843 0x1e4e38d892f09d2 0x202c5e189110f19 0x1a3c2fa8bc1164a)) (q (w 0x123c400840b1012 0x1a3e2e989df0f7e 0x2e44007812313fd 0x674143868f0f1b) (w 0x1c6c024892f0f26 0x1e4e0f885570842 0x2e4223aca1708e9 0x67423a89038492))))) (q (q (q (q (w 0x13a4588897c88eb 0x24ac23a868e9257 0x24bc02481f10f26 0x11d62ab84210e36) (w 0x24bc0ce82870f19 0x1d9c159880e850f 0x8e42c089f90e9e 0xa5c3cf8287052a)) (q (w 0x102c26484b9115a 0x15cc23a892f1002 0x285a143c4210aae 0x132449782871206) (w 0xa1e210857308ea 0x1d3c3b382b31081 0x1e8c20583a513f2 0x285c14b8037002e))) (q (q (w 0x1a3e2b984c9141e 0x1a3c48f8bd31969 0x6645078c9b142e 0x15cc23a84c9050e) (w 0x52c53b42878842 0x33e223ac1c7029a 0xc9a347c2870d8a 0x17d400985011322)) (q (w 0x13a4271834f155a 0x123c269868f0cea 0x15cc2648d4d05de 0x11d4411839d0842) (w 0xc3467c803f11ce 0xbbe0f882870092 0x13a4210c02d12f9 0x13845458a6a8a03)))) (q (q (q (w 0xfc0a582ee8beb 0x208a143c28719f2 0x32c423a848b18fe 0x1f7c40b815702d6) (w 0xdc67c803f11ce 0x12418681f10bde 0x1c6a177c287024e 0x32d448f468f8992)) (q (w 0x285a362cb8f141e 0x1a3c53f80f50ef6 0x1b160cc811d0d8a 0x1e3600780911879) (w 0x1e441e8c3f0f01 0xd641ea83db00ba 0x355c08b860d0c76 0x103439186cf0dde))) (q (q (w 0x6cc55d86cb0802 0x1e34020808f13b2 0xe746ce85dd0972 0x6640f8883b0d1e) (w 0xdc41788370fc2 0x130c2ee405d802e 0xd6407384508bbb 0x11f423f839f0c1a)) (q (w 0x2bc3a286e10dde 0x102c50b800f074a 0x177441f871b1776 0x5c02e8a0f0f46) (w 0x66436287e1105e 0x17609381f1006e 0x38c073839f0c19 0x102c4748c471586))))))) (q (q (q (q (q (q (w 0x203426180c8874b 0x125c2b48167074a 0x1240f885ef006e 0x155c3cf87dd0ffa) (w 0x256c0b384b08d8b 0x12e436587230ad2 0x15cc54080c90366 0x1e7c02481f10bde)) (q (w 0x155c404892f023a 0x17bc2b48c468e37 0x124400840b02ce 0x7c41ce85570f3e) (w 0x1b14404871b101a 0x17602e81270aae 0x17bc01b85690749 0x1e7c3ee87fd03e2))) (q (q (w 0xa1a362c5571002 0x17624582ef00ba 0x3d4143ccf30625 0x464177c00f032e) (w 0x6040f5471b8236 0x234c30a8d9d0e12 0x1bdc1cf80e7107e 0x12cc56b8b31074a)) (q (w 0x122c63f83e90bca 0x5540ab816b0f02 0xbbc05780f30f46 0x7c42f7801706ae) (w 0xdc41787e1024e 0x26ec25941eb8e36 0x17bc24583e902d2 0x2343c0801703e2)))) (q (q (q (w 0x17441c81eb00e6 0x7ae0248931006e 0x72429488d30e4d 0x20ec37b8393141e) (w 0xfa463f84b115ae 0x55c0b587810bca 0xd5c41787e1024e 0x17940f642ef802e)) (q (w 0xbbc0aa80df163e 0x23c00b83570916 0x20e4498871b03d6 0x1240f885ef006e) (w 0xa2c06841eb80ba 0x23c00482dd040e 0x11741d241c5838a 0xbbe11181ea83db))) (q (q (w 0x31fc68982fd1869 0x55c0b58cb10916 0xdc01f87df102e 0x12418681f10bde) (w 0xbbc0f5811d024e 0xbbe22e8c4683d7 0xe9614a81971351 0xe9212cc8f704b1)) (q (w 0x966012825911ee 0x9412c819705e5 0x96609281c4804b 0x9205ac0450169) (w 0x7060e0802584b2 0x1c4c2c880b70c9d 0x2ab40098ac5188e 0x209c02e88210bde))))) (q (q (q (q (w 0x7c41ce8049061a 0x131c6a388230c4e 0x1740e08be1104e 0xfc0ab8049061a) (w 0x7ac0128d4d091e 0x2404780d0816f 0x9401f814b016e 0x2de1ee8b78804b)) (q (w 0x24c2068c1f9050d 0x2e7c1ff804915ba 0x1bdc4c18773107e 0x7ac57f8be90962) (w 0x17441c80170bde 0x9401b85e503e2 0x29d457541c18092 0x13cc41e82090ae2))) (q (q (w 0xc74249832b09d6 0x39c0e0884102be 0x19c5cf844f0846 0x1a9c32189b91306) (w 0x2c2c38186f70a56 0x17bc2f284b1174e 0x2bfc3e188370fc2 0x174c00b835706b6)) (q (w 0x2fa40f8805d1072 0x943d181eb0092 0x3e42284025806e 0x1bac32189810262) (w 0x102c4e0847f0de2 0x13140e58a1681f3 0x20340648a810a1a 0x4c649785571766)))) (q (q (q (w 0x15a425889930ee5 0x7c42f78131092e 0x56c247805d100e 0x155c3df80490f3e) (w 0x1c3446341c1804a 0x12e450c81811002 0x2034064876914fe 0x17440381f10bde)) (q (w 0x41c02489df0f7e 0x24bc0e08125142e 0x155c0128bb30ba6 0x7c41ab80f88193) (w 0x70408380c91002 0x277c247879f02b6 0x201c02485d30f7e 0x326012805d0aae))) (q (q (w 0x1e7c24581670d89 0x324093811d0262 0x155c02e8025125e 0x1bfc00a40258092) (w 0x2cb4589405d807e 0x209c26186d48193 0x35c34c85910b2e 0x339c0858a75083a)) (q (w 0x191c1a88821151a 0x207c37c835708ba 0xe543e087a10fbe 0x307c1ec8c23073e) (w 0x1bdc4dc831500f6 0x17bc0b68d210966 0x5bc5c383e902ae 0x2642e9805d03e2)))))) (q (q (q (q (q (w 0x9404c8013004a 0x18c299869481f3 0x4c61518aa3140e 0x20220e0c6810049) (w 0x1a5429585331296 0x43c54683a900d2 0x20344038d2d1956 0x2cec257835706a2)) (q (w 0x1efc0e086470562 0x1fdc40287dd0f3e 0x1bf44dc898301f2 0x2e1c1f484b30dee) (w 0x55c0b6816f1a42 0x7c42e985ef00ba 0x161a07cc0250132 0x3a41b883ff158e))) (q (q (w 0x706261815d08ba 0xfa0e5c0370f45 0x7040e541eb88ea 0x26401b81eb1026) (w 0x70624580f9004a 0x57422e80e906e1 0xbce20587a30397 0x26401b8813107e)) (q (w 0x7aa195c48b004a 0x50c01f448f8132 0x9404c81c10656 0x199c4ed414381f2) (w 0x20e40e387b10396 0x26401b81431042 0x4c24580f9004a 0x1f420a1c0250132)))) (q (q (q (w 0x26401f816d03d6 0x30145fc8a1a8383 0x7ae205827904e6 0x1d3c3ab801d1a0d) (w 0x164c0f585bd1232 0x122c2f78841057a 0x26440987e10026 0x20fc6ec8037004a)) (q (w 0x250200ec025006e 0x7426183b904ce 0xdc0e087c31072 0x50c07c8513004a) (w 0x17940748b30803b 0xfa42f780370f46 0xd5c01b88130916 0x2640f8801d0026))) (q (q (w 0x5bc53c4143804a 0x50c3c082270383 0x50e07c8025006e 0x8a44668667098d) (w 0x7ea0f5c1c70fce 0x2446a384c7028a 0x50c01f81eb011e 0x2642e9801d09a6)) (q (w 0x9200ec0f9004a 0x2d4c1984143856e 0x1cec4ad86c083d7 0x8241138a61030e) (w 0x2640f883e703d6 0x37643e1801d1076 0xdc01280f90286 0x9401b8dd915fe))))) (q (q (q (q (w 0x7ae1148cb6830f 0xdc2e98187107a 0x61e012801d01f2 0x7ee04c85050ce5) (w 0x1e02139c1570c69 0x82411382df0da6 0x2bfc13983370666 0x7ec41e852d1bb2)) (q (w 0x7c40a1818709d6 0x7441d80f9004a 0xaf45854143806e 0x55c0b682df0f86) (w 0x61e01b83370662 0x20ec2968143004a 0x1b020fdc037003a 0x256c1dc87c315fe))) (q (q (w 0x1e041f58a610e76 0x940fd8209044e 0xdc00e883b01f2 0x13ac13d41fb83e2) (w 0x14ac3d1856b0546 0x8a462d81870f02 0x204c07c81fb107a 0x50c42080250132)) (q (w 0x256c32c4187806e 0x5bc3ab8aff0f02 0x29e42df815702da 0x174c1148cb709d6) (w 0x10c2b341fb852e 0x2c2c10c821f025a 0x2a4c36086d919fa 0x55c3e18aff0f02)))) (q (q (q (w 0x78c53c8b9b18da 0x20ec29688370fc2 0x20f43ed82631816 0xa5c2f781f103f6) (w 0x204c3d180e9057a 0x7401b88410026 0x50c012809901f2 0x25543c04043830e)) (q (w 0x14b40218209044e 0xaf43d181fb107a 0x20ec0a18841030e 0x940f885ef006e) (w 0x2f1a021c01d01f2 0x33ac14f803509fa 0x133432d865f0c8a 0x38406b86aa825b))) (q (q (w 0x26c081810500ee 0x1334000803509fa 0x1dac07080a8820b 0x40f88b3702b2) (w 0x2a629d817f0a72 0xe7c08780770099 0x404070861300c6 0x4140bf80a901ae)) (q (w 0x18bc37b84cd0002 0x1e443d9812d0386 0x208c3f688630fa6 0x1c0c31b8539003a) (w 0x78c2ae853b0c7a 0x186c530803701f2 0x5b469084b30dfa 0x14c410481570bde)))))))) (q (q (q (q (q (q (q (w 0xfc0f8816f0aa6 0x942e980990086 0x22d42578012809b 0x13ac15188b7197e) (w 0x29843d988230c7a 0x348425986fd0c36 0x8240ab85ef02da 0x7c40b785530a62)) (q (w 0x174c04c8043007e 0x132031c025003a 0x186c53080630b62 0x17bc10484b30dfa) (w 0x5b46908157003a 0xfc0b785530a62 0x942e980990086 0x1140d68566809b))) (q (q (w 0x343428d855d0bbe 0x26e438e861b132a 0xdc37b86fd0df2 0x348407c81e30bde) (w 0x5bc2a9853102da 0x174c04c8043007e 0x7c41ce84cd004a 0x18e64980458a5a)) (q (w 0x55c00e81f10b62 0x10c01f816d1a42 0x1de01285d30132 0x34840ab852d0c69) (w 0x10c01f81f102da 0x2a601285d30132 0x1de03b801d0b62 0x1ecc25980450151)))) (q (q (q (w 0x34840ab801d0bde 0x5bc2a9853102da 0x174c04c8043007e 0x3945fd4045804a) (w 0x18c0f840e58c0e 0xfc0b68d2102ae 0x942e980990086 0x2ec087823280c7)) (q (w 0x32ac56b8a73188e 0x23b205dc1f10bde 0x13e4090859b00f2 0x154c21186b506de) (w 0x392090c74b099a 0x484673810b0256 0x185c05d8395073e 0x176417881ad0c1e))) (q (q (w 0x55c2f78b0b1526 0x1dc0f885530a62 0x1fb441184cd008a 0x26e4381863710c6) (w 0x1b0437c89950dee 0x18c0b787910fa6 0xfc0b68d21003a 0x942e980990086)) (q (w 0xce01981488177 0x2d3a072c4cd1411 0x11fc07f840706f6 0x55c08580d501c2) (w 0x1fb4411804500ee 0x259c381863710c6 0x1e443e986c10dee 0x348400e806302de))))) (q (q (q (q (w 0x264021803f02da 0x3fe05d80250ba6 0x7c41cf810f1955 0x1fb407f80e48243) (w 0x1554019853b10c6 0x1b04381862f0176 0x48402287911a42 0x740b680630fa6)) (q (w 0x7c40b785530a62 0x10c01f81570ba6 0x412019c0250132 0x14e42aa8033053e) (w 0x1c0c31786370176 0x218c3e987910d82 0x7403188230fda 0x14c40b68d2102ae))) (q (q (w 0xfc0f8816f0aa6 0x942e980990086 0x2822019c04500ee 0x60008a0701c2) (w 0x18dc000829702a5 0x1c0c29d8539043e 0x1b044d581210c7a 0x218c44f87d30f22)) (q (w 0xcc05488230fda 0x14c4026804500ee 0x55c00e81f10aa6 0xfc0b68d2102de) (w 0x942e980990086 0xa5c17b89b08003 0x11607480128067 0x1e444598033140e)))) (q (q (q (w 0x26401f816f113e 0x1b2c29a8c74809b 0x8a410181b30a36 0x7c41ce80f9004a) (w 0x371429a860e80c7 0x181c03188a10542 0x355c03980190216 0x4840268d0b1a1a)) (q (w 0x348400e80f903e2 0x18dc00085d302da 0x1c744b389b90e06 0xfc0ab86bf0dee) (w 0x13601280990086 0x740f880810f21 0x264021803f02de 0x19c0314077804a))) (q (q (w 0xa8468580730032 0x207c4128823183e 0x26e438e804d062e 0x1afc38186f70c86) (w 0x7407c81e30632 0x42e9816d1a42 0x7c403b83e90242 0x264021803f02ae)) (q (w 0x1174009404d804a 0x14f450440638132 0xc0c34a810b0032 0xe540348cab15ae) (w 0x1bf4090804d0686 0x18c0ab85ef0966 0x34840f8807707d2 0x10c04c803f02da)))))) (q (q (q (q (q (w 0x1fb2026c5d3004a 0x19e0bb817b0d96 0x20619d8d0b10c5 0x26e438e8067009a) (w 0x1dc1f484b30dee 0x55c00e81f10bde 0x10c01f816d1a42 0x13601285d30132)) (q (w 0x1f1c3bc8c7f0fa5 0xa7c08140a98f7a 0x42c0038649008a 0x342c6868d570032) (w 0x22da003c17d03e2 0xcc114827b0afa 0x78c18c80071166 0x5bc0548121006a))) (q (q (w 0x26e43818637006e 0xfa425986f712ce 0x17bc0b68d2103e2 0x20404c803f02ae) (w 0x12cc03186f71372 0x2a403b804d07d2 0x3e40f885ef006e 0x34840b78157003a)) (q (w 0x264021803f02da 0x6600080250ba6 0x1ee414b89370639 0x8a417b857d1362) (w 0x3e400c87b50f36 0x10c01f816d02ae 0x6600080250132 0x1a019c5d3196d)))) (q (q (q (w 0x1c5c0988503006a 0x42c1b7860b008a 0x1b64685806300f2 0x20943da839d0e22) (w 0x78c18c88651166 0x64266800101f2 0x1c0c31b86fd0242 0x1c7403389671372)) (q (w 0x1dc1f484b30dee 0x348401b816f0152 0x55c2f785d302da 0x9404c8043007e) (w 0xca003c1f1003a 0x7407c80070452 0x1e00c84eb004a 0x1c2e985f70401))) (q (q (w 0x762fb85828033 0x2332012c76d0929 0x66c63c4033838e 0xc345ec8826806b) (w 0x444b404d90aa 0x285c14a40019186 0x20fc557800080c7 0x13441f4077806e)) (q (w 0xc54406404d806e 0x13404c88270d06 0xdc41f8553059a 0xdc41f8b9700ee) (w 0x1bf2000c00100ee 0x1acc2938209113a 0x225c2468cab0662 0x5bc29887d70f2a))))) (q (q (q (q (w 0x346c669815702da 0x154c0f885ef0132 0x20fc16782d3020e 0x209a026c001006e) (w 0x13442a830d0492 0xe92026c037107e 0x2034413800f01ea 0x155c18681250246)) (q (w 0x401b883f10aa 0x71c5a24077809a 0x1b6400388b51186 0x20343eb8795112e) (w 0x346c18a816d02de 0x13403b8099104e 0xdc41f8001020e 0x1f9c36c88b48003))) (q (q (w 0x20fc0838145112e 0x1e540b687d7006e 0x20341148d1b02de 0x22ec04c8827062a) (w 0x1c44b404d8002 0x1344d080779186 0x1da026c037107e 0x1de01b883f155e)) (q (w 0x146c03cc4851359 0x7741ce85e90a56 0x22d40d982d104ce 0xa344618409040e) (w 0x3c0038a17032e 0x4940918897197a 0x20344138077020e 0x13442a8557061a)))) (q (q (q (w 0x13601b883f03e2 0x13401b8249107d 0x21546f1804c80ef 0x22ec03b8827061a) (w 0x26441340018002 0x440683150aae 0x1360ae87d68003 0x96c199814705b5)) (q (w 0xb4c4ff407785ee 0x4012408180ee 0x5bc04083310412 0x6cc166862b1bb6) (w 0x21e2012c80d00ee 0x4494895b1926 0x225c36386b080ef 0x18ac45d802500ee))) (q (q (w 0x136363804c80ef 0x1de3db802500ee 0x230a026c04d0f6d 0x121424588b50616) (w 0x1db40f284b31a1a 0xbdc636408190f2 0x256c0268081045a 0x444b89290d9e)) (q (w 0x18ac03b8025101a 0x2be416f8b2e804b 0x7cc0fa84290d0e 0xa0a026c5f10cd6) (w 0xcdc16f82970d0e 0x19fc0268209066a 0x4544af404d8be2 0x24a4367804d07ae))))))) (q (q (q (q (q (q (w 0x1224256404d9a5a 0x13403e83d1151a 0xac459d835106b2 0x55c3db8d7901d2) (w 0x209c45188670fe2 0x24a44ad86e10132 0x18ac43c88890002 0x2034012883f112e)) (q (w 0xf444a8804c80ef 0x23f426a8359091a 0x3a41588b3b1536 0x219c3f887b71af2) (w 0x1b8404c88271146 0x1dc44480011252 0x203444b862b10f2 0x11b2012c025107e))) (q (q (w 0x76c215837507be 0x299c47c890b11fa 0x219c3f88b331756 0xaa40b381ff0002) (w 0x1363db846b10aa 0x1adc67583e311f9 0x82c1078c250c2e 0x122443c816718aa)) (q (w 0x228c43387f1090e 0x7fc42a8001101a 0x83c4ba4077804a 0x119423483df0416) (w 0x1fc454d854118aa 0x440688a310ce 0x7fc42a87b702ce 0x225c03b8879004a)))) (q (q (q (w 0x21dc1b340778f6e 0x3c417081d7107e 0xa5c4bc869d076e 0x8942f6877111e6) (w 0x228c43387f10426 0x59c0ff880d0002 0x11a4232802510aa 0x21dc0f7408188d6)) (q (w 0x417081d7107e 0x2a60128855101a 0x23f424383e30d69 0x256c1f68ceb1536) (w 0x2a446c40bb9252 0x25e442a880d0416 0x940ff80010ee2 0x2ec3f886168153))) (q (q (w 0xacc05488671146 0x230444b81ff0002 0x209c43c8553009a 0x21543db816700ee) (w 0xa94533404d804a 0x35e404040a9841e 0x2a402688bb0ffe 0x403b882710f2)) (q (w 0x1edc0b381ff101a 0x2572012c02510aa 0x1360b382a908d6 0x24a407e862d0135) (w 0x8440b3804b1742 0x2c8a03bc07b07d2 0x2060d783770b6e 0x31da04dc4851491))))) (q (q (q (q (w 0xab2070c205187e 0x5b453c40e588c2 0x3e65af8b3881e3 0xf5207ec3790ad9) (w 0x4a414840ff88ee 0x42e24285fe820b 0xb6c26481f909c5 0x33fc47e412b986a)) (q (w 0x21e41f4862b0002 0x2df4461412d9a32 0x12340ab8167084a 0x45b287ff0916) (w 0x1edc44b8879004a 0x702098c8891af2 0x4b43ca81438456 0x6dc45a4145804a))) (q (q (w 0x230c2b6804f0a56 0x447e86bd07ba 0x35e4315889710f2 0x30cc0d9822b1112) (w 0x59c0968795004a 0x4c445d814510aa 0x5840b140018f6e 0x13e07c804e804b)) (q (w 0x3e617e811d1869 0x22a096c3dd0709 0x11842ff408b8336 0x32f44ec41318552) (w 0x285a0a2c98d01e6 0x5164c681450392 0x664507825b1935 0x2643fd8145828a)))) (q (q (q (w 0x1fec0cc897c8293 0x5242648c970132 0x30f4004897c82a7 0x524264819902a6) (w 0x54e12480990ff6 0x34fc0a984211319 0x1fec0cc81490992 0x6646d781538132)) (q (w 0x32a0acc0990ff6 0x211c4be84b91972 0x214402481ff0012 0x5644ec81490366) (w 0x285c04c87fb0332 0x54c3fd824d131a 0x117436141498132 0x526030814882a7))) (q (q (w 0x5663dd80070f59 0x58e1728b590d35 0x2534099849d0071 0x158461b876e82ef) (w 0x5f41c88b2482fb 0x5fe4a180ad02fb 0x5f40e982fd0831 0x30c4007811902aa)) (q (w 0xfe44a189f707ee 0x30cc115808d187e 0x27fc6a98ae8830f 0x1ecc0e98029023a) (w 0x14ac24583c0835f 0x13ac0bb856b0f76 0x1dc43ae890709b6 0x71c58f803711e6)))))) (q (q (q (q (q (w 0x61c3d88357035e 0xf741fc894313ee 0x300c0ab85f30c0a 0x30cc3d487ab0632) (w 0x23461f81810456 0x367c0564177975a 0x8ac61f81770ade 0x5de5d6808d02ae)) (q (w 0x2ba453585a11569 0x55406f80f30f42 0x3c1c7824b0232 0x2ac0c0802100d6) (w 0x17cc3028205015a 0x2eb4046831902ae 0x4ec18483488157 0x2b608c80d90272))) (q (q (w 0x1ec43dc84ed1389 0x31844ec82890b9e 0x46c02f81550726 0xe3c12580ad001e) (w 0x1eac04e80211286 0x7e40c0808d0f52 0x13ac4bd80008043 0x157c11e8297139a)) (q (w 0x19fc39882850506 0x1e8457485f111e6 0x2e6406f80f3163e 0x1814007811902aa) (w 0x2340ab83190be6 0x8240bb87b5084e 0x2760fc8181175a 0xa43d988f318dd)))) (q (q (q (w 0x65c0cd8ae90f62 0x1b403583a7013a 0x18140fc8021014e 0xc6460181570be6) (w 0x2eb404687a90f56 0x8240bb87b5084e 0x16a406640218156 0xb9411c87bb0baa)) (q (w 0x453d8a2305be 0x2c7c0e987a106a6 0x41c0a7811d01a2 0x2ac18c85f30c0a) (w 0x23401082070366 0xa60058009175a 0x1d4c2778d2d08a1 0x13ac27387b106ae))) (q (q (w 0x1cc436786e10abe 0x1ebc3ce88f31252 0x285c0168ae9014f 0x44014815501be) (w 0x300c0ab86050012 0x2343d487ab0632 0x5dc3da8427175a 0xa601080ab0412)) (q (w 0x359a056c2fd0189 0x2062c45314d6 0x30143d8834f1996 0x13ac06286e7089e) (w 0x24a439886e10abe 0x3dc05681d311e6 0x17cc30280df18c2 0x109c3d483191806))))) (q (q (q (q (w 0x1eac0ab8ae90412 0xdc37a87b8819b 0x14458f8d03027e 0x33450b8223030a) (w 0x81c014897302aa 0xc642f980ab0042 0x2eb404687ab02ae 0x860bb87b5084e)) (q (w 0x9b41e184b70941 0x61404f813f01b6 0x1b9a014c06b141e 0xa246b687b11b0a) (w 0xdc01481f90332 0x1ac3bd80a5163e 0x17cc302800f01ee 0x5dc3d487ab0632))) (q (q (w 0x2eb404681570042 0x2014c14f01be 0x1b8447180c5180a 0xfec494837f0712) (w 0x294056806d03a6 0x300c2f986050346 0x37c01081770632 0x1eac079815715d2)) (q (w 0xa4006809d0406 0x812028cbad011a 0x3cc0288207019a 0x2340bb87b50052) (w 0x25cc0aa4029975a 0x17cc0ab802900a3 0xa65d6808d0632 0xd9400083c51709)))) (q (q (q (w 0x1e841bf835307f6 0x6cc05080d10062 0x2341038205187a 0xc60048a350016) (w 0x13bc30a80270475 0x1d4c26d8047072a 0x1b8448382eb1946 0x24a43b8867f0d9e)) (q (w 0x1e843d883570be2 0xc40c081970336 0x41c08e8b1f006e 0x1ebc3d3879d02aa) (w 0x300c0ab85f30c0a 0x2343d487ab0632 0x5dc3da8427175a 0x8601480110042))) (q (q (w 0xb45748209014d 0x37c07a8ce90056 0x109c01480110042 0x55c30281770f6a) (w 0x1ea43d583191806 0x12ac69683d48043 0xd5c373845108b2 0xa649486e10d9e)) (q (w 0x14143da842707c1 0x139c27587590f72 0x1cc43a787b10063 0xb43d088f30052) (w 0x1e7406f80f50056 0x1eac60186050f5e 0x842e3879f0f52 0xc2015c0110632))))))))) (q (q (q (q (q (q (q (q (w 0x20cc490402d8c0a 0x13ac0ea80c504fa 0x136c17586070972 0xd5c0c6829908ce) (w 0x1d3c483802d0f62 0x1dc4335867f0e62 0x1e9c3ce85f111e6 0x1ea43d586050f5e)) (q (w 0x2c01085c70f3e 0x55408e8b1f0022 0x22418c85f302ae 0x1e82018cbad0056) (w 0xc601580311772 0x288c3d981b3048d 0xabc3d940479a5e 0x373c25c84c3013b))) (q (q (w 0x11e3d480470472 0x301c04fc4a702a1 0x1b8451e80470002 0x18143d889290ee2) (w 0x41c3d583191806 0x2482050c15702aa 0x11fa04fc001013e 0x2b6a053c4a7088a)) (q (w 0x1bbc0538b9f1a5a 0x24a41b486cf0dc2 0x284269802906ca 0x1ebc3ce8031069e) (w 0x1ea43d58c030c0a 0x2401085c70f3e 0x2c7c08380110016 0x55c0158155023a)))) (q (q (q (w 0xc642f98bad0112 0x12e41ff8ac88063 0x241c05384dd173e 0x24a43b886e10dde) (w 0x134c1ab8029013e 0x27e3d587af0f3a 0x45f1831f1481 0x19fc30f8a3d008e)) (q (w 0x6743d085f10ee2 0xc40c0809f0f62 0x554083811d163e 0x2c00880890056) (w 0x2eb42f986050012 0x1e7c3d48c0302ae 0x2e18c80210b8e 0xe4c2f1841f0001))) (q (q (w 0x6cc0dd805f0f66 0xa2c05282091882 0x214035815501ee 0x1bbc3d5800f0236) (w 0x1eca015c1811252 0xc60d981bb048e 0x11e53d83211881 0x129c49680ef1809)) (q (w 0x313431981510972 0xc43d9860b0002 0x11c0d981bb0372 0x1e74015800d015e) (w 0xc6460181570f4e 0x1d0c49486e10f56 0xae0c0860512ee 0x1eec1e986a30835))))) (q (q (q (q (w 0x544253848b180e 0x2140aa40318bc6 0xb74540893f18c2 0x250c4fb8c88808f) (w 0x1ed410483390e56 0x11c0d983671882 0x2c7c08e80310002 0x300c0ab81810056)) (q (w 0x19ac3cf87a90f56 0x24a437786e10be2 0xae30283190b8e 0x20c02389af0f65) (w 0x10b43dd40318f52 0x5442c0848b0472 0x47401880010816 0x1d0c3b88a3d0f56))) (q (q (w 0x2d04603404792ee 0x160425384870482 0x1b8420585e302a2 0x25dc3a189290dde) (w 0x4041809c80bf 0x12e40238b1f00be 0x1ebc3ce802b12fa 0x1e7c3d487ab1806)) (q (w 0x171c3b88a3d0016 0x2eb418c85f30042 0x2b42015c60502ae 0x113c000801b0d46) (w 0x12a425587b302a2 0xf6c1ec8393073a 0x1b84015807f06b2 0x17c4494866b0d9e)))) (q (q (q (w 0x1ea43d58c030c0a 0xc6401085c70f3e 0x25f425c80308057 0x88c3b88a3d033e) (w 0x41c30283190b8e 0x183403984f48063 0xd6406f80b302aa 0x11e0838c07180a)) (q (w 0x45c25e80b90b01 0x9c4ce863b0d52 0x1c0423e8395073e 0x181422c8455094e) (w 0x3a02fc40b02c2 0xb404287a117a6 0xd3c06f818102aa 0x17c6038c05008e))) (q (q (w 0x1d3c37086ef0e86 0x24a44bb866b0e62 0xc400085f111e6 0x1ebc3d3879d0576) (w 0x2eb42f981610c0a 0x1ea43d58c0302ae 0x2c01085c70f3e 0x1ec401581070632)) (q (w 0xd640f48d10805b 0xc8c22c84ab08aa 0x37c14b8c0508a2 0xafc3d08295051e) (w 0x12e42c0892d0472 0x1ebc3ce818112fa 0x1a7420581130f52 0x1b8436780011b8e)))))) (q (q (q (q (q (w 0x1eac4bb87431252 0x1fc6c740318c0a 0x1154253847d14ea 0x2f8a023c4590956) (w 0x182c31980ef03aa 0x301c60283590c0e 0x1b843778031008e 0x24a4335867f0d9e)) (q (w 0x1e74000840b0be2 0x1eac30287af0f4e 0xc608a81130f52 0x1ae24384891339) (w 0xf3446889450f71 0x317c3d984c3153e 0x171c3cf87a90f56 0x23cc1ef8b208113))) (q (q (w 0x12fc0358089151a 0xd644a386070e0e 0x1ebc3d3879d06a2 0x1ec42e387a90f56) (w 0x1ae2b981150226 0xf7c546807f159d 0x11ec23c86dd07c6 0x300c30287af0f3a)) (q (w 0x2263d487ab0632 0x26041ed853f0895 0x11f437686eb12c2 0x5541458c60813b) (w 0x2bf400680851b9e 0xe743d980830986 0x2622006c7a90726 0x1ac044809d0952)))) (q (q (q (w 0x4543d487ab0c0a 0x1e7c2e38031001a 0xc6460187b1020e 0x110c54f406b82ae) (w 0x12ac25385a307aa 0x2c7c018800d00d6 0x1ec40158107005a 0x300c0ab8bad0c0a)) (q (w 0x171c3cf87a90f56 0x2e18c800b0042 0x11c22880b3014d 0xa2006c357173e) (w 0x12ac2228ca300fe 0x1b3c37086ef001a 0x3fc256402b9252 0xe740c78d2c805b))) (q (q (w 0x2674354865107b6 0xb41f183df0952 0x3420584010056 0x1b3c37086ef120e) (w 0x23cc49487710dee 0x1e7c2e3800b06ae 0x300c3d587a90042 0x18143d787a70f3a)) (q (w 0xf7c256400b8632 0x2c643da400d8912 0x862fe86010f72 0x1d2015c5f70f76) (w 0x32cc4ff82d30b52 0x34ca016c2fb0662 0xb411486670b52 0xefc6a8402d85f6))))) (q (q (q (q (w 0x295c17d8c3500b6 0xbec0928c348063 0x3c0cd86c8808f 0x317401884c7008e) (w 0xbec25b8c35038e 0xb6114873d005a 0x98416c81470e79 0xb6016822905f6)) (q (w 0xb41988d870669 0x30406e402d85f6 0xadc13740318882 0xf9416c8031008f) (w 0x2c0c6a0403185f6 0x2c6417d803104b6 0x252018c02d0b5e 0x26440182c706aa))) (q (q (w 0x225449384ae80b7 0xc45e5406b904a 0x22543fc88988063 0x121400081511122) (w 0x27ac52b8075020e 0x7c133825b13fe 0x4c01f8333052e 0x244401682fb0132)) (q (w 0x3a441240758062 0xc54410407f8f6a 0x1b343ba4083900e 0x2e1c39783e900f6) (w 0x7c4041816f06ae 0x23f2041c1570132 0x1d4041802102ae 0x26400980311222)))) (q (q (q (w 0xfa43d44085805a 0x1d40b78777010a 0x2641f48818810b 0x3a44e7877f11fa) (w 0x24440418157010a 0x5bc01680130062 0xdb2042c0750132 0x19fc4b082831ac6)) (q (w 0xd5c22786e30dbe 0xa8c43d4089831a 0x27e242881a813b 0x319c43d84b10b7a) (w 0x19f433c895b0e9e 0x634044809d0506 0x2444041809502ae 0xb404c80130062))) (q (q (w 0x27603a816f010a 0x278c3c7804b10e5 0x1d4041816f013a 0x26400980311222) (w 0x2243d4409d805a 0x2743d8808502de 0x244403a8083012a 0xb404c80130062)) (q (w 0xd5c1f48ab28107 0x5bc3bf88190113 0x21404189cf1042 0x4c488807502ae) (w 0x182203ac0990062 0x7c1c0408383fa 0x26440c40858666 0x35c2ca842e813b))))))) (q (q (q (q (q (q (w 0xd44071844714ea 0x62400040a186b2 0x34b4246844d0142 0xf641a88359103a) (w 0x1bec4dc8983157e 0x273c1f484b50dee 0x207c3ef83e50f82 0xc44148013131e)) (q (w 0x2643fb807b0f42 0x2760ab809d005a 0x212053c5fd0969 0xbec04c877f013a) (w 0x54440e4085805a 0x41c52b85fb090a 0x27fc13388250002 0xfc19984ff0312))) (q (q (w 0xc4414801305f6 0x2140b780850132 0x2765808128810b 0x17f43a8809f11d1) (w 0x295a04fc7d90f9a 0x8742c88373000a 0x165b588990546 0x123425783e918cd)) (q (w 0x27c2fe87971132 0x347c00240ab87ca 0x26404f80ab16d6 0x2dac3d6400587ca) (w 0xf9400280210f36 0x21404c802d0026 0xc4488816f02ae 0x1822002c1890002)))) (q (q (q (w 0x2cf43d6409d813a 0x121413082d9020e 0x404e830b1aaa 0x1e7c01083150312) (w 0x4c488800501d2 0x264018802d05f6 0x12c2002c157010a 0x249c010ca2515c6)) (q (w 0x24a204ec95b0962 0xbec16c805b062a 0x249c308405b82ae 0x347c616409f80fe) (w 0x1e6c0878ab08157 0x160407680eb0f3a 0x30144558b3b1586 0x244400980ab0816))) (q (q (w 0x275444c40ab8002 0x16442bf840b0f5a 0x260c055848514ae 0x1d426980210dee) (w 0xbec01680830a26 0x5bc04e87450eae 0x27ac000809f010a 0x55c00280311222)) (q (w 0x16c11c80990026 0xb400983e5013a 0x5bc0ab80850132 0x1401889eb1222) (w 0xba010c1890002 0x7c1f28b7b0a22 0x1640e8852114ae 0x774669826713fe))))) (q (q (q (q (w 0x1d417d83330132 0x860108031005a 0x1c1458c86011425 0x1804268402d9626) (w 0xb42fb824280b3 0x7fa016c1e303fe 0x34ec6b0405b9366 0x6cc01681ff00b6)) (q (w 0x1d62fb88b080b7 0x2dfa041c5f70f31 0xb602d802d0366 0x7fa02dc2f703fd) (w 0x235c1be402b8056 0x17dc41540858d5e 0xaa04ec1ff0132 0x4c04e80ab81d2))) (q (q (w 0x6343328963050a 0x372403a809d0d5e 0x17bc6b082b704c2 0x7fc10482390132) (w 0x26405589ce815f 0x2c6404c801303fe 0x2ae0ff802d015e 0xb9c08681091411)) (q (w 0x198c4b681ab0596 0x60c0c5874d03e6 0x229443482390bde 0x7fc58c88410fe6) (w 0x2e62f788d48167 0x1641dc80b30fb1 0x2c644e780b904b6 0xb411c81ff0132)))) (q (q (q (w 0x8b410480210bfa 0x2ac0ff802d015e 0x27aa057ca0b0157 0x2ae05780ab03c2) (w 0x2be1a3854b01f9 0xcc2059c3570489 0x2ae05581ff04b6 0x210205cc07b1931)) (q (w 0x17dc42140c18bfa 0x346022802a819b 0x315c055c25d0155 0x3666b084d3098a) (w 0x411e80b90e69 0x7fc0b7808301b2 0x2740c682df00b2 0x2f8a05cc05b019a))) (q (q (w 0x25e44b186af160e 0x8f4162868b0d12 0x206cc18d03fe 0xb405c80d90b12) (w 0x131416f809d0156 0x2e602d80cd09a6 0x2e403a850516a5 0x32fc26440b99ac2)) (q (w 0x36604c85051636 0x16443a086090199 0x425d80ab0b96 0x36403a8059197e) (w 0xadc198820903c6 0x2740ff80b91ac2 0x30c06e40db805a 0x10dc023858d0862)))))) (q (q (q (q (q (w 0x13ac04280010b4a 0x364262807501b6 0xadc1dc83310412 0x164055802d03c6) (w 0x2e40ff809d1ac2 0x2e62c78000810b 0xd3418285b30bd1 0x1872061c1ff0a96)) (q (w 0xac48880e90546 0x7fc04c8013139e 0x37618281fe81b7 0x24ec30e82c30fb1) (w 0x4c074891101b6 0x7fc04c89cf0056 0x3be1ce8c6881b7 0x7fc03d8c6d06b9))) (q (q (w 0x3fe07781f681fb 0xf7407782930a35 0x2c6402c8245005a 0x3fa077c08503fe) (w 0xb42f789e3031a 0x2644e78059048a 0x3fe04281ff1632 0x291428c84b9005d)) (q (w 0x15bc10481f30cc6 0xb40f185ef0a0e 0x3bc0ff809900b2 0x33541ed402f81fe) (w 0x7dc39181810d9e 0x31a42f7839d0a36 0x91401685730992 0x7fc0428b1900b2)))) (q (q (q (w 0x2c9c1a640ff81fe 0x8242b680af0186 0x1464392866b03e6 0x3fc00085d50972) (w 0xb42f780ef005e 0x21406e80590156 0x3f4116835c805f 0x2afa055c1ff00f6)) (q (w 0xd7402c8c69073a 0x1b3c0ff8b19045a 0x17bc10481f30cd2 0x37412280ab005a) (w 0xb604281ff1632 0x7fc06e8d810bcd 0x2ac017852b005a 0x7fc0428b1901ba))) (q (q (w 0x16bc25b802d848a 0x2792017c1ff060a 0xbc4f540598b52 0xb60168a0b005a) (w 0xd32017c3ff0145 0x2992042c6bb1786 0x179c2f4838d0a92 0xadc18285af0b96)) (q (w 0x253c00040ab83fe 0x1a1453484e6815f 0x2740c0818d00ea 0x332061c1ff1632) (w 0x258c142823d0ec2 0x458c809d0bde 0xadc13583330b4a 0x17dc44d40ef83fe))))) (q (q (q (q (w 0x7d403d824481fb 0x1ee2f780ef0cca 0x226a042c08503fd 0xadc0ff40ef895e) (w 0x984061807a81ff 0x82411680e90106 0x10ec2e082570056 0x26400980850b8a)) (q (w 0x1ee0ff8b19013a 0x78c097408397ca 0x1d84016807b0a8e 0x131c0ff80ff0666) (w 0x9ac2d280830d0a 0x172a03dc26101fe 0x11c2041c07b01fe 0x33402d8047087a))) (q (q (w 0x19fc1428239047a 0x6342f78c050dc6 0x1ec07f8dc900ea 0x7fc58c850b013a) (w 0x2c32023c08308a6 0x13642c587150472 0x2b8423884b90862 0x372403a818d0bde)) (q (w 0x2c6404e807b01fe 0x20c28584eb03fe 0x402380fc8107 0x4c0ff8b190106) (w 0x26406881ff0132 0x17340ff8b19013a 0x282a023c07b01fe 0xb405580ff181e)))) (q (q (q (w 0x302023c0471416 0x1214634802101b6 0x1ee59a80010bd6 0xb44f580dd0a8a) (w 0xb60238d6103fe 0x2023c07b03fd 0x162c07480c10c3a 0x273c00980211222)) (q (w 0x31a401581ff0132 0x152c14b834d0866 0x7fc4d882671bc6 0x27ac2f7802d012a) (w 0x2e6c5bd4047808e 0xb404a81ff0452 0x17a402389eb0bde 0x2540ff89b104ce))) (q (q (w 0x11e4f585ef005a 0x11a03dcb1903c1 0x290c023408381fe 0xc1404180470b5e) (w 0x20e6b0804783fe 0x254042c2291415 0x11c0ff85ef005a 0x3060238a0a8157)) (q (w 0x2ac0418d3103fd 0x2540558203029a 0xcc2061c5ef005a 0x8a404180ff0ec6) (w 0x17bc01680950182 0x30bc19840c183fe 0x27bc238843101fe 0x282c04180c103fe)))))))) (q (q (q (w 0x113a055c0ab008e 0xaac07480750166 0x1a3437080130056 0x16c066823d058a) (w 0x3fc04e833105be 0x20c02381ff0132 0x30422980c30366 0x11c50580ab0002)) (q (w 0xb404a8047010a 0x17c4015c5ef03fe 0x26d2023c67f005b 0x1e9202dc0e90016) (w 0x89c2be40758016 0xb62041c6c71452 0x5743e2811d05fa 0x944041807502ce))) (w 0x107 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1982578),(1,8782736489774992637541603795533838),(2,1139543209829425313),(3,8389353535),(5,4362346520),(6,12987084338677513052237),(9,1491030),(10,100066296062006),(11,1523798),(12,702630267454095392),(14,562999986569592864),(15,1139543209426755758),(16,16980123835),(17,7674741838959682371724),(18,4722776354420563623965),(19,15052993573043837698114),(20,174241687702432515834479858549424671342598),(21,129),(22,3539006),(23,1932160244524965910),(24,139104932602043),(25,9298240006267967332527),(26,127005338452103),(27,516155),(28,139104396075228),(31,102816552321087),(33,102262970736703),(34,100059249319959),(35,2547774),(36,12885426239),(37,4722762843071724068881),(38,38690090700057678773952529),(39,1139543212648005808),(40,720662262109552774),(41,8356949506672030896337829201444889),(42,96768768655499),(43,129207784038539),(44,1139544312495554753),(45,7084369427269096316951),(46,100067236380735),(47,2268352318925252446933177547904464977464069310683583619099),(48,12281446447),(49,100617260679306),(51,1630431714076123171),(53,4868228962203051000725886990549017),(55,544983938792669216),(58,12885172248),(59,38688541105999843493617681),(60,13393331551860762992666),(61,1139547610627449020),(63,1080963973643952151),(64,277330306792439746886575341625),(65,1121529910428819489),(67,842269899086766219),(68,316943783143931240648743763985),(69,8671010148973494280327),(73,1058449279075877039),(74,11677450286),(76,1581239),(77,139095536541757),(79,4868228962203530629596346753671200),(80,2580813044273250942387868984574817165252565617584174735383),(81,1932092624492707862),(82,6493974569610265067654),(83,1585333595194130464),(84,38688024583646734004256793),(86,102814874525843),(87,1139547609016713330),(88,105565330817087),(90,1338782651207947678458896334315526),(91,132498466873425),(92,124258908258418),(93,8275540061166441743928655813541913),(94,12987642805372205006880),(98,15569985623),(100,102266796621887),(101,4722848421910810181674),(103,116010826260627),(105,1135039063265132748),(108,9187564044875917172910),(112,8892118864733064626318),(114,12618117929805699014681),(119,5111474264009975627830185374777369),(120,12953452701),(124,129205167055005),(130,1139531664353321110),(133,626434233315936511846966034464),(143,4169360520860974448654),(144,3357667744022092029963),(148,16980345011),(149,599233105234904243143284482202),(150,1121528813869989969),(152,626464155262985138447147335705),(153,132505379938449),(154,66800826086393288456257672),(155,12323560080301177667598),(160,139102986404025),(161,132504104591505),(162,129208119910575),(164,15503646784),(168,38689869393186286123597850),(169,12987016782483474874393),(172,16911949848),(175,1116994966531817529),(177,63144820787416098778774548763889852448),(184,14832787611),(190,40047760311268920864869765440511238286),(191,2687559700233442255788515302194814326366412942),(194,12685074598),(201,10846928735012546469894),(202,704545),(210,316947410032070549528281030678),(212,7302553858654636807934968194465862),(218,1040432681274704047),(219,38689611206323248063561770),(222,12987642871346728271904),(223,13355924648406880313355),(226,6899906538516784439359),(229,27808503953935104232103961),(230,837766848946757770),(238,16980476089),(239,139104932520041),(240,1139547611030438076),(245,9298244509318241591471),(246,1427404237882711378977389517996276103392755737),(248,639039),(262,1085497268072161446),(266,111829881547431942942285874),(267,8486322025257252274310),(269,576509136184238112),(270,38690090862199910749888537),(273,12550856861),(274,38689795484596856347287584),(285,465522895143708307142464802077541291606022),(297,74962256289195861123465248),(300,842273747377414207),(306,16106856529),(308,2332742054721546701964535277076506),(314,139104932602040),(320,9150665990447110275104),(323,6752296552182018359434),(339,1121529914053157047),(341,1121528813870055600),(344,1540278906014588953),(346,1135043450774208544),(350,136351924822074),(352,37783101309053563839307835),(353,139101174210617),(354,1414163272303001642),(356,1414163272302936090),(362,103916399681686),(363,12550856879),(372,136902151209120),(374,16912195662),(375,316940458708607766512856727577),(377,3772812940296897886723107784679453),(378,1139547611030405303),(380,16980074643),(392,36574175471417386913234969),(393,828762948495360138),(403,34760011924706101771714630),(406,284753715345052500817749450778),(407,71032915140390865480040511),(412,1085494517279621265),(418,14794739153262386675778),(421,131951865233441),(425,4722884429266077171738),(426,3529523067207544139358644556120096),(429,1135009371148263485),(431,16309305531),(432,846849518089030855946956030024),(433,827042477460455760500823244872),(440,27808540869951695685419030),(449,127008761258150),(450,1121528813870252208),(451,309519768837001462063827255318),(453,139104530170013),(459,27506309356490795795062810),(460,24832262245),(461,100061531529270),(465,33853797224871843596697634),(466,6899906540167461298326),(469,1630361895557537869),(470,599219198787494473329384284192),(471,9298023752660876247072),(473,1121528813870227632),(474,199027308986435),(477,126941195970631135958482956),(478,1135039063265132753),(483,53198639723788536736989320),(484,1058467422225785007),(485,6715177841166370914336),(487,8855139787297373487166),(498,139101174456477),(502,12987084338676909056032),(506,103366643499142),(510,102265051127866),(514,6973711533054328791094),(516,71031291808897980530016319),(519,68460353465163825183235663553064583200),(520,139104530219191),(521,138555109081181),(522,846853145309220565352855535686),(525,139100771664029),(534,139100771729565),(538,69822365957758153963716671),(539,136905506881729),(543,9335119983613819355194),(561,34088149114895),(563,108202661326189092844003375),(569,2031833),(570,8671010148973494411327),(583,8671010152272834715711),(587,105564793913407),(589,2515266406971510306941989988876316),(603,1139544862251368636),(608,194621209395299),(615,299613227610234533880162254882),(618,4722758339472834953238),(626,79170810601488),(635,103367400792108542871592982),(637,10469621793),(639,1085473625686147217),(640,127008760971415),(646,1094477526070411414),(647,9298276038364058402992),(650,12987084355170455969824),(655,316947410474810426097557692478),(658,12618437700773613142038),(664,16107307089),(672,576511335207518240),(673,8539466439743022005193428015923222),(680,103371643899028217363316815),(683,12885418031),(684,5756032739718371721248),(690,53199045570172556856615046),(692,105564793937983),(698,1139547611231650008),(699,28724166703),(702,136902151200944),(706,136905574031544),(716,16107044953),(718,1675407238955417684),(719,136351656190009),(721,22482518078),(723,1117024664487215270),(725,4722780864068645797914),(726,103371643597288141908271126),(728,15704342617),(732,1085495067505189009),(733,8965964399369407094918),(737,1135033558256771143),(739,105564793724952),(744,102816686727334),(749,344402311548263275997368441055444105166870),(750,1094503917570941103),(753,12765664862997775466522),(754,12482977850),(762,1121523866068074647),(764,56219515188052594310389774),(767,626464155262989642046774902816),(769,6490965355418867812486059410063384),(772,1053945679448522926),(773,14499438098204019736582),(778,15089733908562725388294),(779,1842027226129039394),(780,8634112156672665083962),(781,3481969),(783,3547451),(784,36574175403855696391241760),(785,4464634533977927385120),(786,1769969632091111458),(787,8634112154473641828406),(788,128649974259741),(792,16980475997),(795,3547417),(796,57491646344225522674726174636533432326),(798,4169432585602442068000),(799,139104664256712),(800,138548129538064),(805,1139543212648317149),(806,1085495068377948360),(810,487301465229079083184048208329127470645254),(811,3350823),(814,4722911466258682069024),(816,12886081569),(819,133603616317610),(821,3547439),(822,139104932823256),(823,1693423836756484184),(824,136904768413846),(826,69822365953250156289835071),(827,544971292731113504),(829,16980345017),(831,3547447),(834,1121528813870317752),(839,1089999768187756719),(840,10469711900),(841,14499591248083033849922),(843,126034501605920164077453324),(847,990878239617589387),(848,4888645085047202400040100240490528),(851,3547457),(852,3187043),(854,3187015),(858,15052993570294320398402),(859,14942313105852063088706),(860,12064621030353373036610),(862,562999987106463776),(866,475421567601904780081285562396),(869,13355924648408021327914),(871,3514703),(872,3187027),(875,96718788228419618752167965),(880,3514711),(882,139100771770507),(883,38689426653311919024750614),(884,3416411),(887,3514715),(889,139101174431901),(896,38689574245281106435366974),(901,1094477526137757831),(903,299615645461891774238419107865),(911,131954280898624),(912,32342381650910976496189482),(916,100059182276637),(918,108202698242195238399959087),(921,1035929081647349934),(923,1040432681274458250),(924,1139547611231772903),(927,8486344547653704138899),(929,3449203),(938,61816607172050968150277726847409750098),(941,1504253408134668358),(943,133606435250386),(946,9150666051479267565703),(947,113643639274792352479641625),(951,129758144512204),(952,28455206974),(953,103367400792108542938767439),(954,31133086873890826404233238),(1002,72541304957388949941387292),(1010,34155954829757058545614870),(1015,72539681625894416395108392),(1023,508955141706596384),(1080,139104530170049),(1109,1540364119575298115),(1110,102816686727318),(1118,837758051913515024),(1123,13208332681419566997542),(1124,1080959577744744497),(1125,1504264403250921542),(1126,1135039063265132714),(1127,842274297670328455),(1128,16712098018),(1129,3383655),(1132,4722659250934311682080),(1133,3449209),(1134,9335146996967327498440),(1135,136905506881719),(1136,2292159898610926742703634253226018),(1138,34155954829757059821068320),(1139,105565331505215),(1140,316947410068982056475947171862),(1141,69520318573930082273312790),(1143,4464634531778367258656),(1144,8966171565502290649262),(1145,27717009470),(1146,1693489812219002970),(1148,4722911482202137542712),(1149,1121528814205984976),(1150,576509136184262688),(1151,316949223900487379383126261798),(1152,96718234826095207838384153),(1154,136128068501605072126751667837006543773702),(1155,3481959),(1156,13577366650333239771216),(1157,4722911475605067776056),(1158,1116998272918601785),(1159,8356949506672030891834229574074393),(1160,2031705),(1161,12987052814028199165977),(1162,307044495029306091031447011394),(1163,4722875446807511941168),(1165,139104932954328),(1166,105559156531255),(1169,702628066148712473),(1170,96718788228417968880746513),(1171,131951865233501),(1172,28723642430),(1174,111829881506892948957519927),(1175,105565599940671),(1177,11142315338119512449038),(1178,102266258858047),(1182,138554169442397),(1184,134156727894201),(1186,544986138285834302),(1188,37781330205425513064038426),(1195,6715272446999947296814),(1197,3514721),(1200,3481935),(1201,3449143),(1203,3383643),(1206,3416379),(1208,129205167055002),(1209,10537361542),(1211,28186771518),(1214,127008760971398),(1216,3449175),(1217,3383639),(1218,3088727),(1220,26599578134329822517215302),(1222,1040432131183337622),(1225,2892119),(1227,16617114724944771795730637837180223498),(1228,2810177),(1230,14315123807345938333762),(1231,1139547611231617208),(1233,103366643826827),(1234,27808540770861508565794848),(1236,12550627462),(1237,4169450606598625550368),(1240,1085473625686343855),(1241,136902151200928),(1242,864791189852258327),(1243,105563586011200),(1244,3383631),(1246,13577312602188029632529),(1249,9298280537558256320614),(1252,1139547611231748312),(1254,136352328237113),(1256,12685074582),(1259,1040432681274720431),(1260,1040432130981970062),(1267,132504104591520),(1268,139103053611165),(1270,842274297670393994),(1271,132505715417264),(1278,37783396492987538130534425),(1279,12550873242),(1282,8633918497494601515146),(1286,113643749955256794804297784),(1288,3416435),(1291,12282159242),(1293,13651153631026661179442),(1297,576493191252230170),(1299,1085473625417687185),(1300,10470162465),(1305,864770297587572761),(1308,11843088949288446083094),(1309,139100838338653),(1310,3481963),(1311,16980476124),(1313,1139547611298496696),(1314,3416427),(1315,139104932561080),(1317,4169432583401338306577),(1318,131954281152545),(1319,886441541578812005919631360070),(1320,1135043461780512846),(1322,16912449625),(1329,3449191),(1331,4722659250934043246624),(1333,16712007896),(1334,1121523313090379914),(1338,2028466290842674116885172300431366),(1340,12953452704),(1342,12987624799772540108832),(1343,1094477526070509718),(1345,1139543212648243404),(1346,139104932790455),(1348,93695994050526330417889302),(1350,2028466291749516060052333485178886),(1351,126450683027543),(1352,70727916529743920173146144),(1355,11437499272096421175318),(1356,4612231017210124419128),(1357,576511335744389152),(1358,1585333594590093344),(1360,562999986703908926),(1363,127007620407462),(1364,136905573990589),(1366,100063276326966),(1367,139100771729562),(1369,38688873246482259215908886),(1371,132502963167313),(1377,38689020838453646253621274),(1380,16309305554),(1381,136905506963639),(1382,27918336062),(1386,14295900304),(1387,38688873214956512337248288),(1388,96768767614991),(1390,136905506832567),(1392,136905574211810),(1394,75264635322574957228515506),(1395,38688983931451399874019357),(1396,100066296061976),(1399,102264245534753),(1402,1135012671428460607),(1404,4722645736836559159318),(1405,414379548592291865),(1410,103371643597287042329468950),(1417,12483674158),(1420,139104932995265),(1421,9187564043226314096814),(1422,1139547611231748280),(1423,105565598990369),(1428,1121530463808970968),(1429,1080969475363045439),(1432,38689020824942297481789462),(1433,4722659250934311747616),(1437,1540278906819895321),(1440,16617195862012337906097615151594356742),(1446,284758853980834210783664201807),(1448,13577366650333239771215),(1449,16712007869),(1453,1121528814205984944),(1458,508957341333971006),(1460,1085495067505336465),(1462,126456722677824),(1464,544986136607719449),(1465,11806208975238779568153),(1466,14905419598461042745378),(1472,103375480398456633684475911),(1476,15089945614032249954338),(1480,129205167079563),(1484,12550750362),(1487,12618036865563303231567),(1489,203417369329699),(1490,213862662848611),(1492,9335142504913780211913),(1497,105565331505198),(1499,1139544862318362829),(1500,12282282134),(1501,15503646855),(1508,139104932921527),(1509,139104932823227),(1511,17115838850115866569862451978368598026),(1512,4722888963654916128830),(1515,136905573990583),(1517,1121528813870399705),(1518,15638143187),(1521,11437499272096421175334),(1522,1777869),(1524,837755296960430113),(1527,127558852821201),(1529,1932092074401251350),(1530,128652524994593),(1534,85767947296801),(1537,12885639201),(1538,12618090910408166268950),(1539,12618090910408166268998),(1542,139101174431904),(1543,139104932790456),(1544,139104932823228),(1545,128655746220065),(1546,4722888963653842223154),(1549,139104932954300),(1554,14905419607257471377442),(1556,13651153631026661310546),(1557,1121529914053157080),(1559,16309174461),(1560,1040428282691068039),(1561,132502896590993),(1562,1058449279075868826),(1564,14564352146),(1565,16106864721),(1567,1085463728604979342),(1569,136128068501602596246709990553058151620614),(1570,1085494517279613073),(1571,38689020838453646253965344),(1572,27506309415048039130251290),(1574,129207784259722),(1575,792320314938127972792055300143),(1577,1085496715766096047),(1578,35737819283481),(1584,12215050379),(1586,76169041660440417046806560),(1598,1040432681274695830),(1600,133603280773274),(1603,111829918476942290041921591),(1606,139104530219195),(1608,139104060145843),(1610,32342566145363964701524006),(1613,101167352037514),(1618,111225898279992691517685777),(1623,102266795933759),(1627,1135039612953886896),(1631,136905507012801),(1632,6899911046515867697290),(1640,16443203767),(1644,14832787602),(1648,8633895931661332865078),(1654,623985859804967667872587481233),(1656,136903694672038),(1658,9298280541963484070064),(1660,105565600006207),(1664,1121528813870047398),(1673,1053947878135644223),(1674,96768768688143),(1678,95667175956526),(1680,16912711773),(1681,1121530463741853880),(1682,869298093920878737),(1686,2028466291749516073564784185065478),(1691,12550791307),(1694,7084346957653296545808),(1697,106115422748829),(1699,1058470169796796554),(1701,1035933479626129471),(1703,1099011913835569335),(1704,1058470170803527855),(1706,1139544862318485692),(1707,12765628834750780792858),(1710,139104060145757),(1715,16643727447),(1716,34760233285634986286137366),(1719,12617998483),(1721,729166),(1722,134702523932838),(1730,15570763865),(1734,74962293209700666021634215),(1738,138548129792081),(1739,85771571306524),(1742,133602945056915),(1745,13758685321),(1748,12349530259),(1755,864776894657339417),(1763,27717009467),(1764,1121530463808970936),(1769,129204361453607),(1772,16711688349),(1777,132504104624303),(1782,1558295504352665629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28145c080410c71 0x4744c086cf0dde 0x1f141ce89771252 0x1243f18859108a) (w 0x11740ae88471096 0x654609807502ce 0x1822020c02b0576 0x944041804105ee)) (q (w 0x2d4c5ee84368083 0x55c1748083985e 0x23ac25c8b1a810b 0xb044da80cb149a) (w 0x2164030848b073a 0x11740dd88471096 0x1d44978b1f02ce 0x65458980851826))) (q (q (w 0x2a32042c02b0082 0x2e046ab83e3022a 0x1b3c37784ad001a 0x25dc49486f71302) (w 0x122c380839d11e6 0x212c3f1884d10b2 0x59c22e8037108e 0x6546098075163e)) (q (w 0x20c692409d8056 0x2140ab8dd91452 0x210a020c041013a 0xdc65780438086) (w 0x2160158c4e8107 0x245a04ec02b1251 0x114c3ff40ab8056 0x21b407487a88167)))) (q (q (q (w 0x30e26188d08183 0x33652882ed0c45 0x2068c5911aa9 0x169400040db849a) (w 0x3f62d4800081bb 0x207fc58b0001 0x15cc26441098986 0x43e0158328821b)) (q (w 0x12c208bc02b0969 0xac2de412f8056 0x4ee01585be8273 0x157209fc4170001) (w 0xac2ad41778056 0x61e01584b28307 0x20c4c02b0959 0xac192418f84aa))) (q (q (w 0x68e015855e833f 0x28320d5c573098d 0xac55941af8056 0x7060158a9a8373) (w 0x2be20e1c02b15ad 0x29fc00041d18056 0x75e0158b3083ab 0x2b0a0f2cadd0001)) (q (w 0xac47941e98056 0x7ce01588f883df 0x2b320fac02b12ed 0xac3b841f78056) (w 0x7f6015870083f7 0x20ffc02b1445 0x15cc5d4420191be 0x846015851e841f))))) (q (q (q (q (w 0x210cc02b1b8d 0xac47e421f95c2 0x9060158bd08467 0x1502121c02b1949) (w 0x1c2c00042458056 0x92e6a78000848f 0x2126cb1d0001 0x323400042519592)) (q (w 0x95e01588d884ab 0x2139c99f0001 0x2b2c00042798822 0x9f639c800084f7) (w 0x2492144c02b0cdd 0xac474428b8056 0xa3e01584d4851b 0x23fa149c02b14f9))) (q (q (w 0x250400042958056 0xa7e0158ae68533 0x22aa0dec02b0379 0xac48542a18ae6) (w 0xab601583ce854b 0x2157c02b188d 0x30ac00042bf9902 0xb1e01585aa8583)) (q (w 0x542165c02b07d9 0xac53341518056 0xe0158002859b 0x2167c9c90001) (w 0xd7c00042d1886e 0xb76015835285b7 0xb9e01585730759 0x692175c02b0dad)))) (q (q (q (w 0xac37341a58056 0xbee65f800085e3 0x6da065c02b0195 0x30bc00041b78056) (w 0x86e015821a85fb 0x2f2181c02b0a29 0xa9c00040bd8056 0xc2e2868000854f)) (q (w 0x305218bc5bb0001 0xac2ac43198056 0xc7e4388000863b 0x2190c38b0001) (w 0x23c4000432391a2 0xca60158b32864b 0x210ec02b0439 0xac054432b91ba))) (q (q (w 0xcde33380008153 0x1a3a1a1c5dd0001 0xac02643478ae6 0x8960158224809b) (w 0xe6203bc02b00ed 0xac0f643498ae6 0x2ee01580ba83db 0xbba1a9c5750001)) (q (w 0xac02542ef8056 0xd766ce80008097 0x92095c5730255 0xac32e40258056) (w 0x58e015816286bf 0x168a014c02b0051 0xac00643658056 0x2260158088801b)))))) (q (q (q (q (q (w 0x2015c02b013d 0x104000405980b2 0x27e3af80008083 0x332000c0c30001) (w 0x99c6ba40c38ae6 0xd9e0b38a32819b 0xda658c822919e9 0xdb6058800715e9)) (q (w 0x133a186c30d0091 0x1c41541d983b2 0x1c45c436f903a 0x1af43dd43739126) (w 0x215c4e689fc86ef 0x72410b43798f4a 0x2f8a10bc009011e 0xf9c0554047808e))) (q (q (w 0xdf611e81d08157 0x7241bfc10d12f9 0x23c00489d90332 0x7f404d8256811f) (w 0x205440c8169036e 0x82411582290efe 0x208c009840b0366 0x255c17c81d28137)) (q (w 0x26c10280550122 0xb7c068409b83c6 0x187c3a182c90af6 0x4446f686f10dd6) (w 0x6ac10689e90f82 0xe4409864b0972 0x3460d981c70a8a 0x158c390812b0c4d)))) (q (q (q (w 0x98409485e7090a 0x51c0a682d9040a 0x54409839d05fe 0x208c04d803703e2) (w 0x4c20581b301a2 0x20841ab8c948137 0x26c0c086750c4e 0x52c0a68823073a)) (q (w 0x5440981c70026 0x26e0d9803703e2 0x6dc0fe852b0c61 0x26c0d98aad1032) (w 0x152c31f40d19046 0x200a095c5eb0bd2 0x5a64088095000e 0x10e01b80431069))) (q (q (w 0x6de15384c504f5 0x116c1818993180d 0x1b843b941c9891a 0x9042bd81f10e8a) (w 0x83620588390c32 0x8cc24383f111c1 0x9060b38afb18aa 0x2a12bc4850381)) (q (w 0xff40e042a782ce 0x1f3c3e382408593 0x249c3cd87bd0f82 0xf9c0e14241891a) (w 0x20f43ff883085f3 0x209414d837c8607 0x7ca1bec8530f6a 0x1ca40e043818b22))))) (q (q (q (q (w 0xe2e08881508713 0x102c1e48ce108f9 0x204c0f8881d0946 0x844738485006e) (w 0x4bc37b89670026 0x55c22984850872 0x2f2c01b8813002a 0x11cc1b780371026)) (q (w 0xe3e3ff8824871b 0xe463e0848d1039 0xe343e084530711 0x26040fa43898722) (w 0x1f021c8cc05071b 0x2d9440c439982ba 0x3764414846b073f 0x1f0418384ff104a))) (q (q (w 0x5940ae88150efe 0x12140ab801502ce 0xe643d043ad8f42 0xc1c0a086f28733) (w 0x5040b388148283 0xeb61cc87a1075a 0x20521dbc23901fd 0x1e841cc816701e2)) (q (w 0x2074245839e81e3 0x8b46ec88251222 0x59407888150efe 0x20ac0ab801502ce) (w 0x3c63d08399075a 0xca20b2c2970599 0x42401942e585ca 0x7bc39881828067)))) (q (q (q (w 0x60e41588230a5a 0x7ea1cccbe91059 0x12140c3439f920e 0xefe114804e8773) (w 0xf0601b80211071 0xf0e3d6892d0f45 0x12dc29480570399 0xf0c0aa83930972)) (q (w 0x41c06f859108fa 0x74418c86ef0e86 0x102c04e81f502a2 0x26457483350f5a) (w 0x15e14b87a3047a 0x251433580971265 0x99c6aa87b3005a 0x8a43dc8777012a))) (q (q (w 0x82402b8b19045a 0xcd43d183ad15d2 0xf9404c83070de6 0x20d202bc15700ea) (w 0x7360e88391047a 0xdc02e8d2515dd 0x7321e1c09902ae 0xf0c16183c588ba)) (q (w 0xc1c01083ad01d2 0x12140ca80570132 0xf260b385248587 0x29344288133041d) (w 0x300c4238b6503fa 0x1241a6845d06ce 0xb0c601840b054e 0x1274242819500ae))))))) (q (q (q (q (q (q (w 0x59c6db4057893e 0x83e02b813380ea 0x7420e6c0e90399 0x55c1828333052e) (w 0xdc11e8099075a 0x65401080e90f86 0x15c04c83ad02ba 0x2ba41c542c3841e)) (q (w 0x843d187ad0132 0x55c161879b032a 0x15e1078057090a 0x8ca107c591076d) (w 0x3c41e542c387ba 0x100c24d436788a6 0x207c41085510ee6 0x2a0c0868bdb102e))) (q (q (w 0x114c1f383e3104a 0x4c1d88389024e 0x7041b388191056 0x260422980f10466) (w 0x102c1b0436783ea 0x26c2a68d5c86c3 0x47420d81ed186a 0xc400987a111ce)) (q (w 0xdbc409830108e6 0x205c3ef803703e2 0x20741c4812701e2 0xc41b384728063) (w 0x13ac484403197ca 0x7b611583b28137 0xfc04183070785 0x4f2183c157061a)))) (q (q (q (w 0x2aa21b3c2d904be 0x624174845304d6 0x7bc12286f702ae 0x18f42cc802a8717) (w 0xfc2be81570412 0x34841c581f10106 0x2aa422982ac8057 0x9ac0418d211b92)) (q (w 0xadc4d98dd9060a 0x9121c5c09905d2 0x14c40b68d2102ae 0x13ac01543ad82de) (w 0xbdc16c82610b96 0x4c29883ad0086 0x51c0b7816d0132 0xc540e0402b856e))) (q (q (w 0x1a140b48d850712 0x348401583690a0a 0xadc0b681570132 0xc72015c2b704ea) (w 0x24440b6816f02ae 0xff4179881284eb 0x9d401b8caf0f86 0x26400980210056)) (q (w 0xa7c3e0427582da 0xc72179c81d155a 0x5b40ab80990106 0x3842d3436982de) (w 0x5341978675021a 0xda418e80e18296 0x9d40b7816d02ae 0xac48843698056))))) (q (q (q (q (w 0xc541b7436986d2 0xeb6488831c8713 0xda40b483890056 0x55c0b6816f04ea) (w 0xe2c1d6402b8132 0x29e213aca290056 0x2d941a58369845a 0xe2e27d8d211222)) (q (w 0x2d4c1a584eb0155 0x29e41998209045a 0xac27d838b056e 0x9940e0434b84ea) (w 0xac53c438b848a 0xede48881c0875b 0x34841c5822d0759 0x10a116c34b04ea))) (q (q (w 0xac1168275807e 0xe3c40c422d8132 0xa8c54c434b81e2 0x3a41c8889b1132) (w 0x2a6413b8318871f 0x1ee420583910b26 0xeb63d087ad0f76 0xe3c0788c651039)) (q (w 0xeb60098911075a 0x26413a822d1bb2 0x7341a5422d8056 0x121402b81c0839b) (w 0xadc33d891104eb 0x8b401583050666 0xf0c24282928797 0x29e4182867b044e)))) (q (q (q (w 0x260c37b809900ba 0x102c01580151676 0xf2c04c8013195e 0x1e8c15b822d0042) (w 0x841e58037181a 0x17a015c02b045a 0x7dc0a887430dd2 0xf9c5b2801d03ea)) (q (w 0x3b453a405f8916 0x1d0c0fa422d81d6 0x301c5a0847c8527 0x1ba408980ed0b2a) (w 0x5440e883191302 0x102c01b81f503ee 0xb943dd43c3847a 0xa5c01580750f4a))) (q (q (w 0x2fba172c7a3006e 0x14140278385021a 0x1ffc5c480268797 0x82416583cb0f6a) (w 0xca416686f705be 0x1e9c3ce87af03de 0xa5c03a87a50f5a 0x1e8c0158037002e)) (q (w 0x95c2ff402785ca 0x1d43d289110f72 0xdc14b802b004e 0x702013c2e50f46) (w 0x1ea2172c45b006e 0x12340f44027804e 0x121433d8d208797 0x263416989d8879f)))))) (q (q (q (q (q (w 0x2ca401f838a85a7 0x7a422989110566 0x41c0a3811d079e 0x1eac205826713fe) (w 0xac01380750f5a 0x114c3428910804f 0x1eec02f87b50d7a 0x1e9c3d684d302b2)) (q (w 0x303a02fc7ab0f5e 0xf2c3cd41e988a6 0xb6616c842d020e 0x27342a2830d0c05) (w 0x22b435387b30f42 0xabc06f8703073a 0xf2e205828d025e 0x32441e584850251))) (q (q (w 0x102c523891105b2 0x1ea402f87ab0f5a 0xaec01580750f4a 0x1ea402f82ff004e) (w 0x9c01580750f4a 0x16e445f405f8576 0x4a61ee8d951386 0x7c417f82570bd1)) (q (w 0x21ec22d80c30702 0x4c01581f1121a 0x33e41cc82c88577 0xa7c3ea87c88593) (w 0xecc1a642d999f2 0x12341c5438188de 0x102c67c82d90d22 0x179418142d98026)))) (q (q (q (w 0x247407483c48607 0xc0c16c881d0f5a 0x2dca16cccf90026 0x8f407482e31472) (w 0x212c3d6891d0f9a 0x3a40d242e3903a 0xa7c3cd87c11b2e 0x4c33082e30816)) (q (w 0x244428280c4853f 0xfa417342e38026 0xa7c41888130f02 0x198467c82d905c6) (w 0x198418e429f8026 0x11740b9803f05cf 0xac009829f00be 0xa7e159868482e7))) (q (q (w 0xb3427582971b09 0x7bc3988221137a 0x15a40cc8cf08443 0x16646b984e50442) (w 0x5243308911053e 0xacc0da8168863b 0xac2ab83b3950a 0x15412d8062878b)) (q (w 0x2aba02ac199036a 0x5a4401824906aa 0x1bec05082ee80c7 0x69424681c90816) (w 0x200c3ee8805022e 0xfa43cf87bf101e 0xac2ab81f100aa 0x28402a877c8143))))) (q (q (q (q (w 0xc743308557078a 0xb9a050c02b02e6 0x2840158173063a 0x6d62758a6a8143) (w 0x1e2414f8887137a 0x13440041c990da 0x186c0e480551116 0x12341f481870dfa)) (q (w 0x21fc3d5878910da 0x5cc0a480a10f96 0x5a026c02b0cc2 0x8ca050c04d0446) (w 0x141c09541738a62 0x12140de856f0612 0x8cc0e086f707ba 0x155c0b9829f03de))) (q (q (w 0x34720e4c31d0cc2 0x28ec47742e780aa 0x203c36283010552 0x24d42e381691006) (w 0xac0a4812700aa 0x49c02a8094824f 0xecc015866105ce 0xac050831d0392)) (q (w 0x52c21a404d809a 0x28667c803f029a 0x1984535850502e5 0x49e015804d0142) (w 0x11742cc82210f49 0x19841718d7309ca 0xfa411941c98026 0x12142ed42218eee)))) (q (q (q (w 0x3a43cc828d05c7 0x1dfc3c1840b0d7a 0x884025878b0f2e 0x30a110c9cd0026) (w 0x102c07482e505c6 0x206415d887b1062 0x88443788470f52 0x19840e48127139a)) (q (w 0xac02680a10026 0x1e5c0988782824f 0x121432083850eee 0x7041ee853107d2) (w 0xa2a110c6610466 0x30414d8c051332 0x211c3d488190f0e 0x239c0e4822110de))) (q (q (w 0x13400981271766 0x14c2026c02b0cc2 0x8ca093c3dd070a 0x198401881c9861a) (w 0x11cc09384530056 0x2b541c04127809a 0x292a110c9ef070a 0x5a43be880b03be)) (q (w 0x15446481730aae 0x198409381490442 0x13423984530056 0xd2435c8360809b) (w 0xfcc1f784870542 0x704370874307d2 0x1562bb81f50466 0x1e1c60383d10005)))))))) (q (q (q (q (q (q (q (w 0xe4402a86e101be 0x134c2bb802d0466 0x1dc3c541278292 0x524093886f0f5a) (w 0x31543d641278cc2 0x1dfa0b9c81d1096 0x15437087771676 0x49c0b9840b0aee)) (q (w 0x21b202ac66109a6 0x21243d5878900ee 0x141453540778056 0x1542298911024f) (w 0xac0f1823500ee 0x8da02ac04d0412 0xac2298911024e 0x1ffc4434077809a))) (q (q (w 0xac03b866110da 0x77e33087fe824f 0x1a9c63e8297021d 0x1c0c06f807f0443) (w 0x1ed44298117034a 0x88440c4235912a 0x6940e4870301be 0x21bc42387a9022e)) (q (w 0x14c4093823503be 0x134104802b0cc2 0x49e03b8055012a 0x30c6aa8bbb06fd) (w 0x614066887b0552 0xac42381991a02 0x266408740c38f52 0x30c40c829b1676)))) (q (q (q (w 0x21bc42387a90816 0x1dc104802b0cc2 0x13402a8095024e 0x16bc14d83768187) (w 0x1a146e48031123a 0x3361668297139a 0x1e0c4da83e90349 0x1984066884b0f4a)) (q (w 0x6640478c9a819b 0x30c066814902ca 0x1dc104802b0cc2 0x13402a8095024e) (w 0x26344d18a1680ef 0x5c0cc8249030a 0x15404a80770026 0x1de0a2834680ab))) (q (q (w 0x23e015804d045e 0x19d410380d1046d 0x540a6814b08ea 0x2ecc67c836d0162) (w 0x1541868557011e 0x382026c02b009a 0x5ac11582ff03c2 0xdb400a80a1065e)) (q (w 0x234015830d19f2 0x22c0074055809a 0x7843b2800e8117 0xbfc6b7808b021a) (w 0x22e026822b1a6e 0x6044b18be30f45 0x4342d381f5039a 0x23e00989110696))))) (q (q (q (q (w 0x2860ab816b05b1 0x4d2058c13305b1 0x28fc4f48aa70076 0x66c01a87650a42) (w 0x2344e6808f001e 0x8ac05881190236 0xd201dc02b009a 0x27a2061c00f0a42)) (q (w 0x30c62681f90706 0x7842d78c110bce 0xc2408d81190076 0x22c05081550162) (w 0x8ac04680550056 0x8c274403b809a 0xef406981f900da 0xc0a011c22b119a))) (q (q (w 0x3c44a4408b963e 0x6cc16e88151056 0x22c015800f006a 0x41c08e811b0232) (w 0x234015816b02aa 0x134115820900aa 0x34841c540358076 0xec01a81330143)) (q (w 0x154026802b0456 0x28417f83f4806b 0xee09980b1010e 0x146046816b00a1) (w 0xb22050c95b025d 0x11e48889cd008e 0x153c33d864d14d5 0x2d6c155850502fa)))) (q (q (q (w 0x311410181ed070a 0x11c17982c88187 0x23410281811222 0xd461880510266) (w 0x11e015804d00aa 0x34840cf837910b1 0x93c6b78aaf05be 0x1a9c00789cd0266)) (q (w 0x21c1e38147005a 0x311401e80c3008e 0xd461880510076 0x134046802b00aa) (w 0xf1c6d18070806b 0xee6188205014a 0x71c01ec10d0a01 0x8ac0588b9903f2))) (q (q (w 0x134046802b0076 0xd4630814f0296 0xf607c803c8077 0x21bc60187ff1129) (w 0x114c018823d1ad2 0x30ec08b40478026 0x19f46b4895b1806 0x27341a58a97047a)) (q (w 0x33e404580131222 0x24741c3889a80a3 0x24b202ac84b1806 0xd2a02ac0550526) (w 0x154038c7a108ba 0x148402380511236 0x33e404580130972 0x21e4f48c1080ab)))))) (q (q (q (q (q (w 0x169c01183830612 0x81c01e81d300aa 0x31840a580df0056 0x8ac046803b006a) (w 0x11c535403d809a 0x313428484b9008f 0x16bc2f481e113d2 0x137c02340b18612)) (q (w 0x2a240c140478972 0x13ac0fa837d12c6 0x2c402380230bea 0x8ac1048c6101be) (w 0x3132011c1f90302 0x2734028808f0972 0x2e6467c808b0046 0xac115803d03f2))) (q (q (w 0x52c06f804d011a 0xec01a8c61029e 0x4f42f0826e8047 0x15406985230612) (w 0x31c05f814f01be 0x74c052806d074e 0x30c407b803b015a 0x23401182030296)) (q (w 0xae401a8c61009a 0x31140bf403d8056 0x21a023c2050406 0x34c2fa83090a12) (w 0x74c0238055007a 0x3dc052806d015a 0xec0118c310406 0xd406f814b18c2)))) (q (q (q (w 0x8e026802b011a 0x16c06080b300fd 0x12e42c885430b9a 0x2474205892d190e) (w 0x8f40fa8743052e 0x239c045801300e2 0x1fa01ac02b0046 0x74402d89b5044a)) (q (w 0x2ecc045823d006a 0xac01188e700e2 0x102c59d40358026 0x212a01ec91d0077) (w 0x12141b3403b8076 0x55c09982df020e 0x240404285e308fa 0x117c22b859914ea))) (q (q (w 0x1bbc20583911ae6 0x5e401686a70aee 0xa0c0c581d1047e 0x1c40fa896301d2) (w 0x54c44a40478026 0xec023886f1806 0x1c401a805f007a 0x1b844ad87430692)) (q (w 0x2ecc009857703ea 0xd6015802311ce 0x1174104812d0465 0xee0098c0302e6) (w 0xec00980c50721 0x1414473801301d2 0x8f42c883188077 0x1eb43d18dc90816))))) (q (q (q (q (w 0x4c01d802700be 0xd4015802311ce 0xec0188a6a8077 0x4c2018c0350a0a) (w 0x3c4414803584ae 0x15e459d403b902a 0x74437088db11ea 0x24442bb81f50722)) (q (w 0xf0a01dc03b01d2 0x1e843d187b90216 0x1ea43d6879d0f5e 0x4c02f80750f4a) (w 0xc41d689cd1222 0xec015802311ce 0xc448889cd075a 0x4c0118bb311ce))) (q (q (w 0x59c01a40238056 0xce4095403190f6 0xca416682df0412 0xa0201ac27502ce) (w 0xd413a81670262 0xe6128002806b 0x37c1a883d10d6e 0x2bec119800d090e)) (q (w 0x21a41c88c0702ce 0xd415488990fe6 0x256c3a183490062 0x15dc0fa802d0dc2) (w 0xb0c20740359222 0x1d9c0b381ef044a 0xee0fa88db0552 0xd401d841315f5)))) (q (q (q (w 0xf7402940359222 0x1ffc44381ef0466 0xd40ca886d1116 0x2f2c44640359222) (w 0x6540e086bd090a 0xa7c132403b802e 0xe743aa403d88a6 0x91400e836308ee)) (q (w 0x1d1c35486ad007a 0x11a42328345133a 0x256c3a182cb0076 0x134c2bb81f50d9e) (w 0x654440885d0b6a 0x52401a887f10da 0x76015804d0046 0x33b41ad8d211349))) (q (q (w 0x53c21d8cd104da 0x2d4c3428dc90296 0x59c1598bc90ce2 0x824118850508ba) (w 0x8c0a4803503c6 0xee00e802b009a 0x30ea023c2b30555 0x1461e482330722)) (q (w 0x29b434f8d210559 0x98412f85851486 0x14406f829113a2 0x15dc3708da908ba) (w 0xacc00e803b008e 0xac0268149006a 0x1dc011401d8046 0x1eec06f8104806b))))))) (q (q (q (q (q (q (w 0x4bc35e8391090a 0xf40f480bc8077 0x86437b803b1222 0x1d43d687ab0f46) (w 0x25400e802700be 0x7601a80230056 0x171c2ab816700c5 0x742b48497126a)) (q (w 0xac0118149006a 0x8e14e819e803b 0x45a013cbf30139 0x1e040f88aef07d2) (w 0x261409d4035806e 0xffc057403b889a 0x7443708239089a 0x113a01ec0e9013a))) (q (q (w 0x120469683cd01da 0x1b8425483e3058e 0x30a2023c09d0dde 0x20bc19b833f0682) (w 0x32c3a181b30376 0xc541a0833d03ea 0x3a4230803a809b 0x26c43d384eb052e)) (q (w 0x1ff411482f7196e 0x8442e886b009a 0x36201dc513067e 0x21a458c850503d6) (w 0x32a01dc5130076 0xd0419e8b130376 0x216a026c82f006e 0x6cc101807307b6)))) (q (q (q (w 0xcec04e80cb0d9e 0x8a401b8341067a 0xee01d882f009a 0xf6a026c45d0f4d) (w 0x32c36781b31a2a 0xd0419e833b013a 0x14e01d830d00a3 0x14ac33b88fb10d1)) (q (w 0xf541da83dd012e 0x7dc3678a4507b6 0x144c19e833b013a 0x1e1401d830d108a) (w 0x14e02982090456 0xf6c0f38c550f4d 0xcec2bb80cb0d9e 0xc344228341067a))) (q (q (w 0xec02982711766 0x3a43d3403b90b6 0x82416f804e80a7 0x8e14e810f0046) (w 0xec431810905b5 0x122c190886a809f 0x1ba43e3847d090a 0x112462486db0222)) (q (w 0xcec191886908b6 0x217442f833f067a 0x218c084804f105e 0x9a01dc01d0076) (w 0x14c42e833f0676 0xe7c26e404f90ba 0x2b641ed4053831a 0x7ec531896109ba))))) (q (q (q (q (w 0xd0419e833b03ea 0x20bc62987fc80ab 0x13c01b8315061a 0x1f1c24c81ca809f) (w 0x5b442e886b0f4e 0x154031c33f0042 0x8a401d886113ce 0x20bc01b805080ab)) (q (w 0x13c431822900aa 0xf5405b851680a3 0x298c4b08a3d09ae 0xcf419d81f503f6) (w 0x2184028830d0682 0x216c02788630076 0x1ff418a8052809f 0xcec01d8861009e))) (q (q (w 0xe34224403b8682 0xc34031803e809f 0x954019405184e2 0x14441740338212) (w 0x216a028c09d006e 0x219419e833b1196 0xee02886cf0076 0x13e19f833b009d)) (q (w 0x26340e782d50649 0x13c42e405181b6 0x20ba029c85d009a 0x205c02980370446) (w 0x147443140538076 0x28f461981b3038e 0xfa436f88650f0a 0x1344c4844905f2)))) (q (q (q (w 0xc3c41787fd10ba 0xcf419d803703e2 0x264422833f0682 0x584027803b102e) (w 0xec40b8099108a 0x14c3e3885d009a 0x13616b883c8077 0x2bea027c3a30275)) (q (w 0xa9c1db40539222 0xe3c0ca4055890a 0x26441483b71222 0x12143dc805510ae) (w 0x2a6413b8a1a80ab 0x1eb43dd840b0722 0x2a6442c4063871e 0x1d41e4805301f6))) (q (q (w 0x15403180f10132 0x15c0ca86e11422 0x24440e0809d03ee 0xc4441e4053890a) (w 0x204c3d188411072 0xd3202ac03703e2 0x17342858c39027e 0x3741318b5305fa)) (q (w 0x1224243891480af 0x82c30b40638076 0x59c62a80bb0152 0x56c175406d8076) (w 0x2640268b2a80e3 0x6444a404d806e 0x5bc0b688bf0a62 0x20f401f802102ae)))))) (q (q (q (q (q (w 0x30146574019806e 0x204c3d1801301d2 0x1de01b8b19057a 0x378c07e83ff01fd) (w 0x1e8c03b80131676 0xd203bc0371026 0x2c6415e80771326 0x10c04c80370286)) (q (w 0x740a382be80ef 0xbdc2be80930a1e 0x8a403b803f0042 0xe240b440778132) (w 0x32402e800500ff 0x1e02002c09900ee 0x7c410482270486 0x1760028037107a))) (q (q (w 0xee202ac15700a9 0x16bc17485e902ae 0x3943d14077860a 0x260c4ad80771082) (w 0xfac40987310e76 0xf041ab82270f02 0x20f400e81f10026 0x840648005006e)) (q (w 0x306c42040778132 0x1740bb84ed0a56 0x89c3c083eb00ee 0xdc41e81f10412) (w 0x741e08305000a 0x17604c80210192 0xcc419a82b700a9 0x14182801d00ba)))) (q (q (q (w 0x20a02ac0990042 0x138202ec0550132 0x123c08683730136 0x75c448873b069e) (w 0x1ac05080ef0eea 0x3484074845d034a 0x14c403f836f02b2 0xfc0ab816f02da)) (q (w 0x264009805500ba 0x2a4415f4055800a 0x310a02ec19b05ee 0x4dc44d87990a5e) (w 0x2d444d587f5114e 0x5bc0ab805c80d7 0x1402a803302da 0x75a02ec099007e))) (q (q (w 0x56469080e908ba 0x139c1a7807786de 0x5bc298802102da 0x26401f80050026) (w 0x1ac00c405d80ba 0xd641b889b90c36 0x3a437b86fd06a2 0xdcc05e807708ba)) (q (w 0x13ac1b781591a42 0x55c02a803300ba 0x7c4298802102da 0x4c01f816f000a) (w 0x1c44840198132 0x840f883570b86 0x1dc00c80990026 0x14298802102da))))) (q (q (q (q (w 0x264009803f02de 0x264010807e8033 0x179401a40198032 0xce00c803702de) (w 0xd604c80190105 0x14bc41d81090edd 0xea403486970a56 0xf041ac8d2d151a)) (q (w 0x6e41b88121051e 0xff402286f90112 0x4c01985e5195e 0x5b43c085310f86) (w 0x20f40f8815702de 0x20dc3f08813000a 0x26401a87a300aa 0xa62019c0370032))) (q (q (w 0xff201fc10901fa 0xd5c3f281d7060e 0x1e8c409801301d2 0x7c4002883d07ce) (w 0x6404c80370bca 0xf0401f80588033 0x303402a80050032 0x1f92002c0350066)) (q (w 0x660028037163e 0x135c26d8dd30c31 0x2e7c1ab86df120e 0x79400e840b1072) (w 0x114c18988351872 0x2a141598da909d6 0x12449a81f11792 0xc3401b8813002e)))) (q (q (q (w 0x8ac6c64033800a 0x20f441d8545187e 0xe641cb811f073a 0xc3440981f10f86) (w 0x12449a808d006e 0x65c1434035800a 0xfe4b9811b0232 0x24d4083814f006a)) (q (w 0xcc15e88350092 0x1418688130086 0x8ac2b24035806e 0x285c00c883d1866) (w 0xd40aa80df01ea 0x24d42fc8781011a 0xcc15e88410092 0x204c00b83570086))) (q (q (w 0x7c4002830d006e 0x244c03181388033 0x260c14786f70e9e 0x113c3d1815f163e) (w 0x1c41b804901be 0xcc15e8841106a 0x5c41c83570086 0xd60f88005006e)) (q (w 0xa4407f81710cf5 0x554022c0fd01b6 0x20e400c8073006a 0x1418688130086) (w 0x336407f4019806e 0x3f406d81850bd2 0x24d400c819906ba 0xc3401b88130092))))))))) (q (q (q (q (q (q (q (q (w 0x76200cc043000a 0x2d3426b86cb0b2a 0x1f8441d8619041a 0x1b7c51e890706ae) (w 0x20e40f8840b173e 0xe201ac03b006e 0xc6c47240398c96 0x1241f384ed0346)) (q (w 0x2e7c36f861b000a 0xe401a405583e2 0x1bdc0068055107a 0x6ac41c8b9f1306) (w 0xaf400c801d0816 0x20d402180331082 0x6601b81f1002e 0x4bc1f488bd07f9))) (q (q (w 0x1dcc4c186f7022e 0x20e400c815703e2 0x179401b8835006e 0x204a019c037002e) (w 0x141868037150a 0x2a0c0db40358086 0x1418680371026 0x204c5f2804305ea)) (q (w 0xcc01a8005061a 0x36c1484035806e 0x13b421f84c480ab 0xa5c14a827903ba) (w 0x20e4002830d1026 0x15401b88410066 0x5c15e804306ae 0x640f881810296)))) (q (q (q (w 0xc3440980331072 0xce01b8035000a 0x64019814b1771 0x1418680371026) (w 0x52c02889d88067 0xdc4098343029a 0x24d40198019061a 0xcc00e80050092)) (q (w 0x275c37281688033 0x33c39b8557031e 0xce00e80050032 0x91c148826b062d) (w 0xcc00e824b031e 0x240d040338032 0x233c00740098066 0x642e880190012))) (q (q (w 0x24079873e8013 0x3302004c0330032 0xce00c800904b2 0xd600c89ed0011) (w 0xcc021c0f51351 0x71401a40338032 0x2600480190066 0x62019c0430031)) (q (w 0x2d41ed40359352 0xe7425d86cb042a 0xd5c002830d006e 0x28f43a1803b03e2) (w 0x5d437686eb12c2 0xd5c1ce82690bc6 0xcb201bc40b03e2 0x1f4c2d8804382b6))))) (q (q (q (q (w 0x41c02480370f66 0x351c01a8011023a 0x1409284d30356 0x12343e940378032) (w 0x1ba4241847f073a 0x102c01b84f70db6 0x6ac6a3811d020e 0x7c400c812509a6)) (q (w 0xeac29b83ba806f 0x189403283a10eb6 0x64c329860b0d26 0x6c406b80d506f6) (w 0x40c08084dd09ae 0x18dc4b08907147a 0x2c1437186df1302 0x134c0028557061a))) (q (q (w 0xec25d81f106ae 0x15622e87ac80a3 0x1bdc1d088d30ca9 0xc340f881170386) (w 0x1fa400880050aae 0x16601d88930976 0xfa461d8c3f0f15 0x65c048805903e2)) (q (w 0x224c02a805101c6 0x223c3e687ad17fa 0xd400880370fd2 0xa5c02481ab1a8e) (w 0x6408e81250012 0x7c41ab84d3000a 0x440c783a48023 0x1c3a008c0190066)))) (q (q (q (w 0x7c407804d08c2 0x1240ea81810566 0x242e381f106ae 0x64002855702d2) (w 0x12402185c6803f 0x142b44033800a 0x200c3df801f0066 0x41c2ab8011142e)) (q (w 0x1400c811d024a 0x155c00e88068023 0xe5a00fc011000a 0x22443e8839d02b6) (w 0x102416988a90f62 0x1240f880f50122 0x1400c811d020e 0xcc1698a8e8067))) (q (q (w 0x7c01a80f50122 0x201a00fc0110032 0x285c0ea83a5033a 0x4400f818f001e) (w 0x6409181250aae 0x1e43654011800a 0xbfc13381b30bd2 0x12ec00c81f1040e)) (q (w 0x75444688851106 0x65c003840905a6 0x3c50b887f0122 0x49409180111002) (w 0x1400c8557020e 0x27fc00c40078012 0xafa003c0070012 0x641b7814705fe)))))) (q (q (q (q (q (w 0x141868007002a 0x121420285ea8013 0x2d341ab83270a56 0x746898d4b073a) (w 0x7c40a3800912e2 0x20744738013002a 0x14186800706de 0x1c009839b0032)) (q (w 0x1ec2002c005061a 0x12941ea4007803a 0x2e8c53a400988fa 0x28444b083490012) (w 0x7ec07580ed0dd2 0x1c1ab802703ee 0x102c22a845d08b2 0x11743d080050026))) (q (q (w 0x24140c9400f8026 0x6a427881750036 0x1c6426084d709ba 0x1ad435b86570e0e) (w 0xec1ca839d06ae 0x133426584d68023 0x298c4b080090022 0x7d40fd80270dd2)) (q (w 0x115422c845b03ee 0x4c0f1800506ae 0x6d426b4009801e 0x4600983570972) (w 0x4410f82610171 0x5626282508023 0x140fa8a630021 0x5626980148023)))) (q (q (q (w 0xb8408a81a7179d 0xb140ff827f050a 0x313415e82390366 0x7dc4b682db0172) (w 0x1401d81f512c6 0x20423182cc8033 0xa446583db0596 0x135c26e819114ea)) (q (w 0x5410b80190972 0x20a442b88a50fe6 0x298c4b086f70022 0x11140fa81fb03de) (w 0xd5c00483ff081a 0x116422d845309a6 0x14007801308aa 0x359c00940098076))) (q (q (w 0x232c16085988023 0x56009844308a6 0x661f382c11165 0xb3c1a9850913d1) (w 0x9402087d3003f 0xe7423b8019048a 0x25842298015000a 0xd92013c00503f6)) (q (w 0xd4c05e4029800a 0x7f424284a7094a 0x140f786f708a6 0x12141a9893c8067) (w 0x61c00f8040806b 0x6401287d3006a 0x9c0f786f70066 0x66002801308a6))))) (q (q (q (q (w 0xa41ce80150065 0x44009801910a2 0x4c22e87b1001e 0x43d840158012) (w 0x3c0048011002a 0x2aa004c01308ba 0x1cb2007c0050426 0x16642828a8f073e)) (q (w 0x1e8448884eb001e 0x29ac002801308ba 0x2ecc488845d0f4a 0x35cc00984530012) (w 0x1faa004c01300aa 0x3e0ba817b118e 0x4648884530401 0x27200aca8f1105))) (q (q (w 0x140164019800a 0x960028232803f 0x7ba013c03b132d 0x140e84029800a) (w 0xce002810e805b 0x67a01ac0050505 0x140e04037800a 0x1260028aa08087)) (q (w 0x1af2026c0051531 0x140f94051800a 0x1660028b6480ab 0x7da02ec00503e9) (w 0x140fd4063800a 0x1a600281fc80cb 0x1852035c0050d41 0xec24d40738076)))) (q (q (q (w 0x1e601d86b680ef 0x1ad203fc03b1339 0x14108403b8076 0x20e00280948103) (w 0x1ba042c0050489 0x14152406f800a 0x22600287fe810f 0x17fa045c0050c41)) (q (w 0x141d7408f800a 0x24e00281508123 0xb3204ac0051289 0x141784097800a) (w 0x27600283288137 0xad2050c0050439 0x1402540a5800a 0x2a600281308097))) (q (q (w 0x243a055c00506bd 0x141c840ad800a 0x2c60028240815f 0xe3a018c0050061) (w 0x1401e40b3800a 0x11e0028046807b 0x14a011c0050045 0x145b84053800a)) (q (w 0x16002806c816b 0xb2036c4850085 0x1ea05bc055041e 0x33c61c407b860a) (w 0x2e610081e50566 0x28a05dc90700c9 0x28401680190af2 0x62016c2a301d2))))))) (q (q (q (q (q (q (w 0xe840df40a18dc2 0xfa41b487768147 0x1ed400c895b0312 0x122c03a815700b2) (w 0x23a05ec7bb0f5a 0xf7c03b408f890a 0x1bc54e804d035e 0x226448882a9016a)) (q (w 0x223c014874f0dee 0x99c12d80fe809b 0x1de31487d280df 0x289c459893d00b1) (w 0x304c43a85b10de6 0x2dc15b88b6816b 0x208c14b88a90056 0x21d404d80b50132))) (q (q (w 0x2cec1ff80e90b62 0x208c0ca80190dc2 0x2fd43d98c130132 0x2adc043402b80ee) (w 0x1e45ba4077804a 0xacc66885cc816b 0x244205fc013002e 0x13da060ca550b5e)) (q (w 0x29d41ab84db0036 0x44c00e87a9002a 0x116422a879d0f5e 0x179200dc7ab0126) (w 0x298c23e801b13fe 0x17408386e10dde 0x13ac2e680930032 0x114c48880c10b92)))) (q (q (q (w 0x12143d587ad0816 0x114c4888a550cda 0x24440608bd68037 0x2c64132409388a6) (w 0x19b424280850012 0x24c488845314aa 0x2141688074810b 0x6e48884530036)) (q (w 0x354412482b30e65 0x1ea40d580690b62 0x1e940b185e500be 0x2444229809900ea) (w 0x122c20580490726 0xa43ae869d0f5a 0x13da02fc7ab0036 0x743d48015045a))) (q (q (w 0x116422a879d0f5e 0x1b8402f87a10f56 0x102c00d80490032 0x4400ac7ad0f56) (w 0x4416880088023 0x26488801508a6 0x117422980bf1221 0x76c02740098012)) (q (w 0xaa40458033006e 0x2041a88b6d115e 0x1c40264011980e 0x226441a884b0552) (w 0x1a7400c86e10022 0x7400780290e9e 0x5600b805d14c6 0x5404c8aad0aa1))))) (q (q (q (q (w 0x2400e8b0501d2 0x5600b80190dc2 0x211c00dc0310149 0x5400b80090132) (w 0x21ec01688188063 0x5c00480150062 0x301c0b38b6c802b 0xc60048c03003a)) (q (w 0x3a40168c051131 0x54018809901e2 0x643708009002e 0xaa4047888c802b) (w 0x21fc42480510086 0x30142d6402d9116 0x4201bc0090067 0x1a7400c86e1001e))) (q (q (w 0x17453180290e9e 0x1b846038b6d0036 0x264016801d0032 0x2a444d40118012) (w 0x2264425859300a6 0x264016801111ea 0x46014874f0012 0x206440e80811041)) (q (w 0x6c07480368037 0x44009801d005b 0x4600c86e10012 0x26401080b301e1) (w 0x5400881950062 0x4600480190dc2 0x2b200ac08f0085 0xc843ec403787ba)))) (q (q (q (w 0x10c4628485091a 0x26da024c89900a2 0xaa402184850642 0x1da026c0490132) (w 0x94c044804b1a7a 0x1840a488470106 0x12404c804d002a 0x1fba026c0090022)) (q (w 0x10ac1f181ad00ee 0x15410481db0762 0x22c0218025010e 0x2941548097013a) (w 0x24024804d0122 0xc2a024c0990022 0x63c5c88a17008a 0x2ac0148036808b))) (q (q (w 0x1542eb809c806f 0x552026c2a90086 0x2404d80df007e 0x211c099819502ae) (w 0x20c0468149109e 0x59c04c866100c2 0x22c45f403f8092 0x560268015006e)) (q (w 0x10c4628485063d 0x2444c885700a2 0x1bcc49140378022 0x2074028848d1056) (w 0x12614b82a3139a 0x2440de8b691875 0x1d242ce85d300a2 0x13ac1ba842b00f2)))))) (q (q (q (q (q (w 0xa24024808700aa 0xec41ee895b0e9e 0x10c01280190052 0xdc01f80110012) (w 0xd41b580b48053 0x20a424380e90562 0x76c44c88a50fe6 0x167c04b809d002a)) (q (w 0xa41d886e10cfe 0x10c0128019003e 0x5601f80130012 0x2da014c305077d) (w 0xbe1518019005e 0x22bc59d83ff013d 0x21ec00c809b0dc2 0x3c407480110012))) (q (q (w 0xbc00a803f0026 0x3c407480110012 0xd600a803f0026 0x2a3403f8ba50145) (w 0x345c083510802 0xe7404d82b11676 0x1b844ad8a451082 0x18c6a1887b0d9e)) (q (w 0x1fcc3ec88570032 0x440048899114a 0x4c07880e902ae 0xac0b3815d007e) (w 0x240178015006a 0x5407880e90022 0x213a006c03f0026 0x1eea008c8470136)))) (q (q (q (w 0x204003401580a2 0x1eb43d487ab0012 0xf745318a4e800f 0x1ec41ab821b00ba) (w 0x1ed401c84b90212 0x2402287a30112 0x1ea43d2800b0f56 0x2400a800d000e)) (q (w 0x343d687a50016 0xf744ad80a68057 0x1514011806b0d4a 0x1ee400480890f6a) (w 0x1e843d487a50016 0x5401589cd001a 0x243d2800b0f5a 0x2ec2334015801a))) (q (q (w 0x12e408480830f62 0x8e3da80390052 0x121424681410f35 0xa402c80228053) (w 0x1eac00487ad000e 0x3400a80990f42 0x14200ac00d0f52 0x1eec00487ad017a)) (q (w 0x343d4800d002a 0x8e0068006802b 0x121424683210f35 0x8c00487ad0086) (w 0x2e00687a50016 0x1eec00480510f59 0x3403a800d0016 0x10c01487ba8017))))) (q (q (q (q (w 0x2c00487ad00a2 0x9c11d4023801a 0xf7c1f181151702 0x1b84200840d008e) (w 0x1a404a87a30d9e 0xe7401480210032 0x8c3d487ad017a 0x1ecc00580990f42)) (q (w 0x1e743d587b9002a 0x2e004800d0f5e 0x36c572400d8172 0x5615980dd04f6) (w 0x88c021848d0f95 0xa00bc01710fe 0xc4c039808300fa 0xf8c34f80790076))) (q (q (w 0x943208d2107be 0x107400f804b0086 0x1614521850b08e2 0x97412f8d230b9a) (w 0x39c338829104c2 0x2c1400780df01c6 0x17453180190dc2 0x36a40318a110692)) (q (w 0x2400b800b0566 0x21f424281048007 0x2bc028804301be 0x2db4603400f90de) (w 0x5c00780031096 0x64370800b0566 0x4a001c009003a 0x643708003005a)))) (q (q (q (w 0x4a001c01d0012 0xaba007c00b002a 0x1bc33d83ff090a 0x14245f2832a802b) (w 0x5412682730b0a 0x5600580dd0012 0x12341ce83210fa5 0x240218015090a)) (q (w 0xf200ac00b0002 0xc00a40178536 0x20ac0028082802b 0x14404888a70252) (w 0x2c0048089004a 0x29142698067002a 0x2c006800100c6 0x5c17640058006))) (q (q (w 0x10c00288471032 0xc006800f0012 0x8241c240058016 0x9462a889507ba) (w 0x21bc425881d0112 0x2c004800d000a 0x1b4403f40058006 0x1d6c24883e3082a)) (q (w 0x10c012898112c2 0x3e1ab805d00ca 0x15a00ac0030019 0x5e60880dd176e) (w 0x5c38f80b11875 0x10c01284850642 0x26a00bc00b0012 0x22c4415887d01d2)))))))) (q (q (q (q (w 0x3c448401f8026 0x7c028886f111e 0x540098009002e 0x1612001c003000a) (w 0x104190803d052e 0x2c00480dd0002 0x7400680f10266 0xc2000c003032a)) (q (w 0x2e400181950142 0x59c00840058016 0x2400280f100b6 0x60008003032a) (w 0x2c00e827d00f5 0x166ec8d208007 0xc00580090086 0x260401940038002))) (q (q (w 0x3e00d805d01d2 0x10c242831f0009 0x2640098003001e 0xe00580090002) (w 0x4c004801d001d 0xbea002c0010132 0xbf4199400f8a0a 0xbec5ee8011856e)) (q (w 0x55c000800b05a2 0x1c000c0050006 0x1eec00680168007 0x1d400487ad00a2) (w 0xc7a002c0030002 0x2402887bb00da 0x43d68003000a 0x122c18f87ba800f)))) (q (q (w 0x1eb40018005090a 0x1643da400d8002 0xc0028009001e 0x34000800b0f52) (w 0x15441ff8010801b 0x1ea400680190dc2 0x2c004800702ae 0x43d580050132)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h48 h55 h59 h61 h76 h79 h90 h95 h97 h111 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2048910 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4023 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z321 u15 15),(R Z4116 u107 107),(R Z321 u15 15),(R Z321 u15 15)⟩,(R Z1365 u59 59),(R (R Z2300 u47 47) u61 61),Z3582⟩,⟨Z588,Z1536,Z2671,Z3763⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,(R u34 Z2122 34),Z3341⟩,⟨⟨Z398,Z4145,Z398,Z398⟩,Z1403,(R (R Z2376 u109 109) u112 112),Z3616⟩,⟨Z652,Z1620,Z2733,Z3806⟩,⟨(R (R Z966 u81 81) u84 84),Z1868,Z2992,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,Z1254,(R u98 Z2161 98),Z3456⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1455,Z2513,Z3672⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2778,Z3835⟩,⟨Z1044,(R u98 Z1937 98),Z3111,Z3944⟩⟩,⟨⟨⟨Z247,Z4091,Z247,Z247⟩,(R u90 (R u82 Z1323 82) 90),Z2233,Z3536⟩,⟨Z515,Z1502,(R (R Z2641 u119 119) u123 123),Z3722⟩,⟨(R u48 Z793 48),Z1769,Z2897,Z3875⟩,⟨(R u18 Z1094 18),Z2014,Z3220,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2074,Z3318⟩,⟨⟨(R u79 Z331 79),(R Z4121 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1375,(R u48 Z2331 48),Z3593⟩,⟨Z624,(R u90 Z1545 90),Z2681,Z3774⟩,⟨Z926,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,(R u34 Z2132 34),Z3390⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,Z1413,(R u48 Z2450 48),Z3620⟩,⟨Z674,Z1631,(R (R Z2752 u119 119) u125 125),Z3813⟩,⟨(R u18 Z974 18),Z1905,(R u90 Z2998 90),(R (R Z3928 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4068 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u90 Z1262 90),(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨(R u65 Z447 65),(R Z1471 u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3682⟩,⟨(R u79 Z755 79),(R u98 Z1736 98),Z2787,Z3848⟩,⟨Z1065,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,(R u90 (R u82 Z1331 82) 90),(R u48 Z2241 48),Z3542⟩,⟨Z522,Z1509,(R (R Z2646 u119 119) u123 123),Z3735⟩,⟨(R u48 Z797 48),Z1799,(R (R Z2906 u119 119) u128 128),Z3880⟩,⟨Z1135,(R u48 Z2020 48),(R (R Z3226 u125 125) u128 128),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1190,Z2086,Z3324⟩,⟨⟨(R u79 Z343 79),(R Z4127 u109 109),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2341 48),Z3602⟩,⟨Z628,(R u63 Z1566 63),(R (R Z2699 u84 84) u114 114),Z3789⟩,⟨Z937,(R u98 Z1841 98),Z2965,Z3913⟩⟩,⟨⟨⟨Z139,(R Z4053 u103 103),Z139,Z139⟩,(R (R Z1230 u84 84) u86 86),(R u98 Z2145 98),Z3422⟩,⟨⟨(R u1 Z415 1),Z4157,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u90 Z1421 90),(R u48 (R Z2458 u47 47) 48),Z3637⟩,⟨Z694,(R (R Z1654 u95 95) u128 128),Z2757,Z3826⟩,⟨(R u18 Z986 18),(R u34 Z1916 34),(R u90 Z3007 90),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1268 90),(R (R Z2196 u47 47) u59 59),Z3498⟩,⟨Z455,Z1481,(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R u111 (R u79 Z765 79) 111),Z1751,(R (R Z2805 u86 86) u114 114),Z3859⟩,⟨(R (R Z1072 u81 81) u86 86),Z1965,(R Z3123 u128 128),Z3955⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4106 u103 103),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1341,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3553⟩,⟨(R Z534 u15 15),Z1520,Z2654,Z3741⟩,⟨Z817,(R u34 Z1803 34),(R Z2911 u128 128),Z3884⟩,⟨(R Z1152 u55 55),(R u48 Z2028 48),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4038 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1198,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3333⟩,⟨⟨Z377,(R Z4131 u109 109),Z377,Z377⟩,Z1399,(R u48 Z2345 48),Z3611⟩,⟨(R u79 Z645 79),Z1606,(R (R Z2722 u55 55) u61 61),Z3799⟩,⟨Z961,Z1856,Z2977,Z3917⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4059,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1235,(R u98 Z2154 98),Z3445⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1445 u76 76) u84 84),Z2488,Z3644⟩,⟨Z718,(R Z1658 u128 128),Z2767,Z3830⟩,⟨Z1037,(R u34 Z1924 34),(R Z3092 u59 59),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,(R u48 Z2228 48),Z3517⟩,⟨(R u90 Z491 90),(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨Z788,Z1764,(R Z2880 u55 55),Z3866⟩,⟨(R u18 Z1083 18),(R (R Z1983 u47 47) u55 55),(R Z3198 u61 61),Z3959⟩⟩,⟨⟨⟨Z307,(R Z4111 u103 103),Z307,Z307⟩,Z1347,Z2283,Z3572⟩,⟨Z569,Z1529,Z2664,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),Z2922,Z3896⟩,⟨Z1156,Z2056,(R u63 Z3268 63),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4024 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1179 u95 95) u119 119),Z2067,(R u63 Z3273 63)⟩,⟨⟨(R Z322 u15 15),(R Z4118 u107 107),(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1366 u59 59),(R (R Z2302 u47 47) u61 61),Z3585⟩,⟨Z590,(R u90 Z1538 90),Z2673,Z3764⟩,⟨Z922,(R u98 Z1828 98),Z2946,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1203,(R u34 Z2125 34),Z3359⟩,⟨⟨Z399,Z4147,Z399,Z399⟩,Z1404,(R (R Z2377 u109 109) u112 112),Z3617⟩,⟨(R u79 Z656 79),Z1628,(R (R Z2747 u119 119) u125 125),Z3808⟩,⟨(R (R Z967 u81 81) u84 84),Z1872,Z2994,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1256 u26 26),Z2172,Z3458⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1464,Z2525,Z3674⟩,⟨(R u79 Z751 79),(R u34 Z1724 34),Z2779,Z3837⟩,⟨Z1045,(R u98 Z1942 98),Z3112,Z3945⟩⟩,⟨⟨⟨Z249,Z4093,Z249,Z249⟩,(R u90 (R u82 Z1325 82) 90),(R u48 Z2235 48),Z3538⟩,⟨Z516,Z1503,(R (R Z2642 u119 119) u123 123),Z3724⟩,⟨Z794,Z1770,Z2898,Z3876⟩,⟨Z1129,(R u48 Z2016 48),Z3221,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,Z2076,Z3319⟩,⟨⟨Z332,(R Z4122 u107 107),Z332,Z332⟩,Z1381,(R u48 Z2332 48),Z3594⟩,⟨Z625,(R u63 Z1557 63),Z2690,Z3784⟩,⟨Z934,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u34 Z2134 34),Z3392⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,Z1414,(R u48 Z2453 48),Z3632⟩,⟨Z677,Z1632,Z2753,Z3816⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R u90 Z3001 90),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4069 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u90 Z1264 90),(R Z2192 u47 47),Z3493⟩,⟨(R u65 Z449 65),(R Z1473 u61 61),(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1739 98),Z2793,Z3849⟩,⟨Z1069,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z275,Z4101,Z275,Z275⟩,(R u90 (R u82 Z1332 82) 90),(R u48 Z2242 48),Z3543⟩,⟨Z528,Z1510,Z2647,Z3737⟩,⟨(R u79 Z805 79),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z3881⟩,⟨Z1141,Z2021,(R (R Z3227 u125 125) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,Z2088,Z3325⟩,⟨⟨Z356,(R Z4128 u109 109),Z356,Z356⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2342 48),Z3606⟩,⟨Z637,(R u63 Z1568 63),Z2700,Z3791⟩,⟨Z938,Z1852,Z2966,Z3914⟩⟩,⟨⟨⟨Z146,(R Z4054 u107 107),Z146,Z146⟩,(R (R Z1231 u84 84) u86 86),(R u98 Z2148 98),Z3424⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u90 Z1424 90),(R u48 (R Z2459 u47 47) 48),Z3639⟩,⟨Z695,(R (R Z1655 u95 95) u128 128),Z2761,Z3827⟩,⟨Z1023,(R u34 Z1917 34),(R u90 Z3010 90),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2223,Z3500⟩,⟨Z459,Z1490,Z2594,Z3704⟩,⟨(R u111 (R u79 Z768 79) 111),Z1752,Z2859,Z3860⟩,⟨(R (R Z1074 u81 81) u86 86),Z1971,Z3177,Z3956⟩⟩,⟨⟨⟨Z300,(R Z4108 u103 103),Z300,Z300⟩,Z1342,(R (R (R Z2272 u76 76) u107 107) u112 112),Z3559⟩,⟨(R u79 Z550 79),(R Z1525 u26 26),Z2655,Z3745⟩,⟨(R (R Z829 u76 76) u112 112),(R u34 Z1810 34),Z2912,Z3885⟩,⟨(R Z1153 u55 55),(R u48 Z2029 48),(R u63 Z3265 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4039 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3335⟩,⟨⟨Z378,(R Z4132 u109 109),Z378,Z378⟩,Z1400,Z2354,Z3613⟩,⟨(R u79 Z646 79),Z1614,(R (R Z2724 u55 55) u61 61),Z3800⟩,⟨Z962,Z1862,(R Z2989 u26 26),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,Z1247,(R u98 Z2157 98),Z3449⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1447,Z2499,Z3651⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2768,Z3831⟩,⟨Z1038,Z1929,(R Z3093 u59 59),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4079 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1316 82) 90),(R u48 Z2229 48),Z3521⟩,⟨(R u90 Z504 90),(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3718⟩,⟨Z789,Z1765,(R Z2881 u55 55),Z3868⟩,⟨(R u18 Z1087 18),(R (R Z1984 u47 47) u55 55),(R Z3199 u61 61),Z3960⟩⟩,⟨⟨⟨Z310,(R Z4112 u103 103),Z310,Z310⟩,Z1358,Z2294,Z3575⟩,⟨Z571,Z1530,Z2665,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),Z3898⟩,⟨Z1158,(R (R Z2058 u103 103) u112 112),(R u63 Z3269 63),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1180 u95 95) u119 119),Z2070,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z328 79),(R Z4119 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1367 u59 59),Z2329,Z3589⟩,⟨Z591,(R u90 Z1539 90),Z2678,Z3765⟩,⟨Z924,(R u98 Z1829 98),Z2947,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1208,(R u34 Z2128 34),Z3361⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1411,(R u48 Z2446 48),Z3618⟩,⟨(R u79 Z658 79),Z1629,(R (R Z2748 u119 119) u125 125),Z3809⟩,⟨(R u18 Z971 18),Z1875,(R u90 Z2995 90),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1259 u26 26),Z2174,Z3488⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1469 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3675⟩,⟨(R u79 Z752 79),(R u34 (R Z1729 u2 2) 34),Z2781,Z3840⟩,⟨Z1063,(R u98 Z1943 98),Z3113,Z3946⟩⟩,⟨⟨⟨Z255,Z4095,Z255,Z255⟩,(R u90 (R u82 Z1328 82) 90),(R u48 Z2236 48),Z3539⟩,⟨Z520,Z1504,(R Z2643 u119 119),Z3726⟩,⟨(R u48 Z795 48),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2901,Z3877⟩,⟨Z1130,Z2017,(R (R Z3224 u125 125) u128 128),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1185,Z2077,Z3321⟩,⟨⟨(R u79 Z334 79),(R Z4123 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1388 u95 95),(R u48 Z2333 48),Z3595⟩,⟨Z626,(R u63 Z1560 63),(R (R Z2696 u84 84) u114 114),Z3786⟩,⟨Z935,(R u98 Z1839 98),(R Z2962 u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R u34 Z2137 34),Z3397⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,(R Z1415 u26 26),(R u48 (R Z2456 u47 47) 48),Z3633⟩,⟨Z692,Z1643,Z2755,Z3817⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z3003,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨Z218,Z4071,Z218,Z218⟩,(R u90 Z1265 90),(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨(R u65 Z450 65),Z1478,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2802 u86 86) u114 114),Z3854⟩,⟨(R (R Z1070 u81 81) u86 86),Z1959,(R (R Z3120 u123 123) u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z288,(R (R Z4103 u103 103) u107 107),Z288,Z288⟩,(R u90 (R u82 Z1334 82) 90),Z2247,Z3546⟩,⟨Z532,Z1515,Z2652,Z3738⟩,⟨(R u79 Z806 79),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z3882⟩,⟨Z1146,(R u48 Z2025 48),(R Z3229 u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4035,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,Z2089,Z3327⟩,⟨⟨Z361,(R Z4129 u109 109),Z361,Z361⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2343 48),Z3608⟩,⟨Z638,(R u63 Z1571 63),Z2706,Z3792⟩,⟨Z941,Z1854,Z2968,Z3915⟩⟩,⟨⟨⟨Z158,(R Z4055 u109 109),Z158,Z158⟩,(R Z1233 u84 84),(R u98 Z2151 98),Z3428⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1427,(R u48 (R Z2460 u47 47) 48),Z3641⟩,⟨Z701,(R (R Z1656 u95 95) u128 128),Z2762,Z3828⟩,⟨Z1025,(R u34 Z1918 34),Z3071,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,(R u48 Z2224 48),Z3505⟩,⟨Z460,(R Z1494 u95 95),Z2598,Z3708⟩,⟨(R (R u79 Z771 79) u95 95),Z1754,Z2872,Z3861⟩,⟨(R u18 Z1077 18),(R (R Z1979 u47 47) u55 55),Z3194,Z3957⟩⟩,⟨⟨⟨Z303,(R Z4109 u103 103),Z303,Z303⟩,Z1343,(R (R (R Z2274 u76 76) u107 107) u112 112),Z3560⟩,⟨(R u79 Z555 79),(R Z1526 u26 26),Z2656,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2920,Z3886⟩,⟨(R Z1154 u55 55),(R u48 Z2031 48),(R u63 Z3266 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4040 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2117,Z3337⟩,⟨⟨Z391,Z4141,Z391,Z391⟩,Z1401,Z2374,Z3614⟩,⟨(R u79 Z647 79),Z1617,(R (R Z2726 u55 55) u61 61),Z3801⟩,⟨Z963,Z1866,(R Z2990 u26 26),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4061,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1248,(R u98 Z2158 98),Z3451⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1452,Z2511,Z3654⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2773,Z3832⟩,⟨Z1039,(R u98 Z1932 98),(R Z3094 u59 59),Z3941⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4081 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 (R u82 Z1319 82) 90),(R u48 Z2230 48),Z3524⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R u48 Z790 48),Z1766,(R Z2883 u55 55),Z3873⟩,⟨(R u18 Z1088 18),Z2011,(R Z3200 u61 61),Z3981⟩⟩,⟨⟨⟨Z316,(R Z4113 u103 103),Z316,Z316⟩,(R Z1363 u59 59),(R (R Z2297 u47 47) u61 61),Z3578⟩,⟨Z585,(R u90 Z1532 90),Z2666,Z3761⟩,⟨(R u18 Z885 18),Z1824,(R (R Z2934 u59 59) u61 61),Z3900⟩,⟨Z1161,(R (R Z2059 u103 103) u112 112),(R u63 (R u48 Z3270 48) 63),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2071,Z3317⟩,⟨⟨Z329,(R Z4120 u107 107),Z329,Z329⟩,Z1369,(R u48 Z2330 48),Z3591⟩,⟨Z618,Z1542,Z2679,Z3773⟩,⟨Z925,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,(R u34 Z2131 34),Z3384⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,Z1412,(R u48 Z2448 48),Z3619⟩,⟨Z671,Z1630,(R (R Z2750 u119 119) u125 125),Z3810⟩,⟨(R u18 Z972 18),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2997,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4067 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1260 u26 26),Z2185,Z3489⟩,⟨(R u65 Z446 65),(R Z1470 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3680⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1735 98),Z2782,Z3847⟩,⟨Z1064,(R u98 Z1944 98),Z3117,Z3947⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,(R u90 (R u82 Z1329 82) 90),(R u48 Z2240 48),Z3540⟩,⟨Z521,Z1508,(R (R Z2645 u119 119) u123 123),Z3733⟩,⟨(R u48 Z796 48),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2904,Z3878⟩,⟨Z1132,(R u48 Z2019 48),(R (R Z3225 u125 125) u128 128),(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4032,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1187,Z2083,Z3323⟩,⟨⟨(R u79 Z340 79),(R Z4125 u109 109),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3596⟩,⟨Z627,(R u63 Z1562 63),(R (R Z2697 u84 84) u114 114),Z3787⟩,⟨Z936,(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1229 u84 84) u86 86),Z2140,Z3399⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R Z1420 u26 26),(R u48 (R Z2457 u47 47) 48),Z3635⟩,⟨Z693,Z1646,Z2756,Z3823⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R u90 Z3004 90),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4073,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1267 90),(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨(R u65 Z452 65),Z1479,(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨(R u111 (R u79 Z763 79) 111),Z1746,(R (R Z2804 u86 86) u114 114),Z3858⟩,⟨(R (R Z1071 u81 81) u86 86),Z1962,(R (R Z3122 u123 123) u128 128),Z3953⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z4104 u103 103) u109 109),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 Z1337 90),(R (R Z2270 u107 107) u112 112),Z3547⟩,⟨(R Z533 u15 15),Z1516,Z2653,Z3739⟩,⟨(R u79 Z811 79),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z3883⟩,⟨(R Z1151 u55 55),(R u48 Z2026 48),(R u63 Z3236 63),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1197,Z2100,Z3328⟩,⟨⟨Z362,(R Z4130 u109 109),Z362,Z362⟩,Z1394,(R u48 Z2344 48),Z3610⟩,⟨(R Z639 u15 15),(R Z1574 u15 15),(R (R Z2721 u55 55) u61 61),Z3794⟩,⟨Z960,Z1855,Z2971,Z3916⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R (R Z1234 u84 84) u86 86),(R u98 Z2152 98),Z3439⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u90 Z1433 90),(R u48 Z2461 48),Z3642⟩,⟨Z706,(R (R Z1657 u95 95) u128 128),Z2763,Z3829⟩,⟨Z1027,(R u34 Z1922 34),Z3091,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2227,Z3506⟩,⟨Z472,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3710⟩,⟨Z777,Z1763,Z2878,Z3863⟩,⟨(R u18 Z1081 18),(R (R Z1982 u47 47) u55 55),Z3196,Z3958⟩⟩,⟨⟨⟨Z304,(R Z4110 u103 103),Z304,Z304⟩,Z1344,Z2281,Z3561⟩,⟨(R (R Z562 u76 76) u107 107),(R u90 Z1527 90),Z2657,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z2921,(R Z3895 u76 76)⟩,⟨(R Z1155 u55 55),Z2053,(R u63 (R u48 Z3267 48) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R u34 Z2119 34),Z3339⟩,⟨⟨Z395,Z4143,Z395,Z395⟩,Z1402,Z2375,Z3615⟩,⟨Z650,Z1618,Z2732,Z3803⟩,⟨(R (R Z964 u81 81) u84 84),Z1867,(R Z2991 u26 26),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4062,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z1251,(R u98 Z2160 98),Z3452⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1453,Z2512,Z3670⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2776,Z3833⟩,⟨Z1043,(R u98 Z1936 98),(R Z3096 u59 59),Z3943⟩⟩,⟨⟨⟨Z244,(R Z4083 u109 109),Z244,Z244⟩,(R u90 (R u82 Z1322 82) 90),Z2232,Z3525⟩,⟨Z512,Z1500,Z2624,Z3721⟩,⟨(R u48 Z792 48),Z1768,(R Z2884 u55 55),Z3874⟩,⟨(R u18 Z1089 18),(R u48 Z2013 48),(R Z3201 u61 61),Z3983⟩⟩,⟨⟨⟨Z319,(R (R Z4114 u107 107) u109 109),Z319,Z319⟩,(R Z1364 u59 59),(R (R Z2299 u47 47) u61 61),Z3579⟩,⟨Z587,(R u90 Z1533 90),Z2670,Z3762⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3901⟩,⟨Z1167,Z2064,(R u63 Z3271 63),(R Z4022 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
