import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2455981 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15033303136) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3490073)) (node (lf 47832446984211) (lf 1116994424494424216) (lf 1843423) (lf 3293529)) (node (lf 122606218076311) (lf 15503909063) (lf 7181459531) (lf 10200834072)) (node (lf 15503646887) (lf 63228026200147) (lf 2039929) (lf 12214640694))) (node (node (node (lf 5033271307) (lf 15435956326) (lf 5033271307) (lf 5033271307)) (lf 7852171285) (lf 1558296054712647706) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 141302345441489) (lf 3539297)) (node (lf 53328528793617) (lf 1663051) (lf 139104127639757) (lf 86871887822876)) (node (lf 15637881001) (lf 7852466261) (lf 1121530463204868280) (lf 128655343566906))) (node (node (lf 82208726765350394861289480) (lf 101717107957927) (lf 53332555817045) (lf 3359035)) (node (lf 50031738707979) (lf 139100905906333) (lf 860261) (lf 3309941)) (node (lf 123705863954585) (lf 15906480331) (lf 1990771) (lf 102265185058846)) (node (lf 7315267629) (lf 1540279456911474758) (lf 1139544861982818492) (lf 16912449600))) (node (node (lf 1812127763) (lf 66524816023605) (lf 139103053766869) (lf 3227973)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 127558852821158) (lf 3383707)) (node (lf 1417385) (lf 62128917192781) (lf 66528306159701) (lf 524323)) (node (lf 1392806) (lf 66526963769431) (lf 3350935) (lf 133055269191766)))) (node (node (node (node (lf 1368215) (lf 15435874405) (lf 1368215) (lf 1368215)) (lf 133603213631667) (lf 136903762026649) (lf 3490077)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 14967070879) (lf 3440987)) (node (lf 122056529404058) (lf 7047094345) (lf 129207851638955) (lf 10201096216)) (node (lf 3288670247) (lf 120410953392339) (lf 1693419988130267192) (lf 12214730806))) (node (node (node (lf 2885902347) (lf 15704391786) (lf 2885902347) (lf 2885902347)) (lf 16443154611) (lf 122610379350219) (lf 3244331)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 8302034753247350751392) (lf 3309929)) (node (lf 53328528777241) (lf 129207314784459) (lf 1067481769849749676) (lf 117658213859356)) (node (lf 12550774955) (lf 7852433429) (lf 68727329235005) (lf 138550948364346))) (node (node (lf 114909770817673) (lf 828762948696850582) (lf 68725718605901) (lf 3522875)) (node (lf 120409073885339) (lf 35738222010417) (lf 1908965) (lf 3408249)) (node (lf 123705863938193) (lf 14027432077) (lf 1666395641519685682) (lf 119857371365406)) (node (lf 11611234445) (lf 122610110882003) (lf 17249050873) (lf 15435874371))) (node (node (lf 10182981059645553156114) (lf 66524279021593) (lf 139103053766813) (lf 3162439)) (node (lf 121508719730829) (lf 1745101) (lf 66528037642343) (lf 100065222246416)) (node (lf 1876141) (lf 12396716465226405969936) (lf 139104933028083) (lf 15435874339)) (node (lf 35737416572945) (lf 66526963769429) (lf 3547567) (lf 14630559834)))) (node (node (node (node (lf 1188989886728896521) (lf 1876080) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 133053390700723) (lf 136903761928345) (lf 3440927)) (node (lf 14429708439) (lf 102816351084699) (lf 1843297) (lf 3277149)) (node (lf 18144022470681) (lf 14027399367) (lf 1062978719843958954) (lf 10201374744)) (node (lf 7046832169) (lf 119861130461395) (lf 141303956283577) (lf 12482773050))) (node (node (node (lf 95118293082253) (lf 16241279088) (lf 95118293082253) (lf 95118293082253)) (lf 16443220149) (lf 122610245066907) (lf 3162419)) (node (lf 1269787) (lf 68723839311901) (lf 9445746396616225063072) (lf 3457393)) (node (lf 35736342700049) (lf 5436448843) (lf 876647) (lf 126454307012636)) (node (lf 128655344107691) (lf 14295916693) (lf 1711436585126035516) (lf 15033172032))) (node (node (lf 936836693155217544) (lf 100617260679318) (lf 68725987057693) (lf 3408193)) (node (lf 119859250954395) (lf 1441187618913386528) (lf 7047274567) (lf 3539321)) (node (lf 1008894837687255184) (lf 14966989003) (lf 134706483585203) (lf 126454441230366)) (node (lf 15906250925) (lf 999917878962176198) (lf 3162371) (lf 16643981379))) (node (node (lf 1237015) (lf 136901614297257) (lf 123709890863261) (lf 3342667)) (node (lf 8117414157133615939724) (lf 1630279) (lf 136904835915977) (lf 123154966773776)) (node (lf 56628540153895) (lf 14027399313) (lf 139104664576181) (lf 16643981347)) (node (lf 11879686289) (lf 103972048106303450790821912) (lf 3211535) (lf 14630649946)))) (node (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 3825639445) (lf 1794139) (lf 3178789)) (node (lf 1253401) (lf 102816283967642) (lf 1585320401323098144) (lf 3408225)) (node (lf 18144022437905) (lf 15638077641) (lf 68727060930637) (lf 10201464856)) (node (lf 12416524455) (lf 5973385299) (lf 136904835801273) (lf 123157785346106))) (node (node (node (lf 17043571204107) (lf 138554706460786) (lf 17043571204107) (lf 17043571204107)) (lf 1396146674501828646) (lf 999920078253801626) (lf 3408183)) (node (lf 32437673615379) (lf 103916399599773) (lf 128658297356515) (lf 3424627)) (node (lf 88521357631641) (lf 5436448781) (lf 7584161873) (lf 136349911810076)) (node (lf 3020251149) (lf 14832803989) (lf 1153060609204256988) (lf 15704342592))) (node (node (lf 1543675923) (lf 35737953558553) (lf 123709890978005) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 614467) (lf 6912794663) (lf 3391869)) (node (lf 811043) (lf 14899871946) (lf 1099011914909499570) (lf 136350046027806)) (node (lf 11812552870) (lf 1777753) (lf 3285391) (lf 15369683030))) (node (node (lf 47830836387863) (lf 833265998702641304) (lf 8265136760400524181660) (lf 3408215)) (node (lf 1288047087694594070) (lf 1646791) (lf 1117020815994978472) (lf 133050571571216)) (node (lf 15503532199) (lf 1008921229187940496) (lf 139104664330421) (lf 12214362166)) (node (lf 63225610018867) (lf 123709622509769) (lf 3277077) (lf 15033213024))))) (node (node (node (node (node (lf 1237129) (lf 133055940280416) (lf 1237129) (lf 1237129)) (lf 102816619602099) (lf 136903762043033) (lf 3522841)) (node (lf 47832447049751) (lf 1531963) (lf 15101321375) (lf 3342681)) (node (lf 87971601793174) (lf 1646665) (lf 130307900334283) (lf 100065759117336)) (node (lf 1892519) (lf 63228026216531) (lf 66528306077785) (lf 15369420854))) (node (node (node (lf 1812062219) (lf 133056342933606) (lf 1812062219) (lf 1812062219)) (lf 12416622771) (lf 1558296054712582170) (lf 3326245)) (node (lf 84628054252200188107194376) (lf 68723839311931) (lf 123709622460577) (lf 3162467)) (node (lf 53330676293663) (lf 12175328511995280900106) (lf 139104127639725) (lf 100066027552796)) (node (lf 15637749897) (lf 5973385237) (lf 1153058409375531192) (lf 12483166266))) (node (node (lf 82209907429036952849072140) (lf 101717107957911) (lf 53332555817037) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 851282596235411612) (lf 893029) (lf 3342709)) (node (lf 123705863954577) (lf 13758980237) (lf 64329148424243) (lf 10603724830)) (node (lf 7315365933) (lf 1540279456911474710) (lf 9445872510601273245884) (lf 14362001475))) (node (node (lf 5570224147) (lf 35737953443865) (lf 121510733455517) (lf 3260741)) (node (lf 121506572230797) (lf 1679561) (lf 127558852591782) (lf 83572547584016)) (node (lf 1482921) (lf 53331750395921) (lf 112434528969722038816768052) (lf 14362001443)) (node (lf 1450033) (lf 53332287348761) (lf 3449251) (lf 136353804124246)))) (node (node (node (node (lf 1630359) (lf 15436914790) (lf 1630359) (lf 1630359)) (lf 102266796671155) (lf 136904298930377) (lf 3522845)) (node (lf 12282175639) (lf 1414163272302936090) (lf 1827031) (lf 3490139)) (node (lf 122056529404054) (lf 5436416009) (lf 129758144512202) (lf 117657945423896)) (node (lf 7046766631) (lf 133605092925651) (lf 1693419988130136120) (lf 133053121708086))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 12685090997) (lf 121510733439179) (lf 3309867)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 9445746397716005191840) (lf 3244397)) (node (lf 35736342732817) (lf 15772377291) (lf 1135037413527748780) (lf 119857237147676)) (node (lf 15772000427) (lf 14564368595) (lf 1711436585663037532) (lf 548928))) (node (node (lf 114910844559497) (lf 101167352135846) (lf 68725718605853) (lf 3277117)) (node (lf 120409073901723) (lf 11806208974138999439392) (lf 1941733) (lf 3424633)) (node (lf 123705863905425) (lf 15906611405) (lf 1666395090623021106) (lf 123155906297886)) (node (lf 15906218155) (lf 119311441748167) (lf 17249050849) (lf 15704342595))) (node (node (lf 99516339658901) (lf 101717107974297) (lf 139103322218709) (lf 3293511)) (node (lf 6936696433977169445004) (lf 1876173) (lf 66528037642313) (lf 9664200720)) (node (lf 1876149) (lf 15101206733) (lf 136905641320661) (lf 15704342563)) (node (lf 62126769446953) (lf 66526963769417) (lf 3383707) (lf 15369715802)))) (node (node (node (node (lf 1188989886728962057) (lf 16241279077) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1482805) (lf 9150593986187843240136) (lf 3473695)) (node (lf 118209782210711) (lf 103366643826858) (lf 53332555800657) (lf 3342685)) (node (lf 18144022470673) (lf 14564270279) (lf 129207784521898) (lf 15369175064)) (node (lf 7046897705) (lf 133055269994707) (lf 136905641238745) (lf 12482797626))) (node (node (node (lf 112710479126669) (lf 16643981424) (lf 112710479126669) (lf 112710479126669)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3277107)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 1859683) (lf 3482023)) (node (lf 53328528744465) (lf 6241755211) (lf 7584194665) (lf 128653330300956)) (node (lf 1417261) (lf 14832836821) (lf 141304224719085) (lf 827456))) (node (node (lf 936845490254913676) (lf 1515577) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 119859250970779) (lf 1441187618644951072) (lf 7047274535) (lf 3187075)) (node (lf 319523) (lf 122059750981830) (lf 134156727894226) (lf 128653464518686)) (node (lf 12684992653) (lf 999917878962176150) (lf 3187075) (lf 119861129461846))) (node (node (lf 17044108140563) (lf 136901614297241) (lf 139103322218653) (lf 3211601)) (node (lf 8117414155484147122316) (lf 1468229558448218178) (lf 136904835915945) (lf 126453501706256)) (node (lf 1324114368224616482) (lf 15101206673) (lf 139104933028053) (lf 16912449571)) (node (lf 11879653521) (lf 123709622509781) (lf 3244303) (lf 133055537627226)))) (node (node (node (node (lf 110511187435657) (lf 16912449637) (lf 110511187435657) (lf 110511187435657)) (lf 7852204085) (lf 51133398278171) (lf 3195173)) (node (lf 48930482233367) (lf 1548349) (lf 1585320401323032608) (lf 3440993)) (node (lf 35736342749209) (lf 15638143177) (lf 68727060930605) (lf 133051108442136)) (node (lf 15637749927) (lf 6241820755) (lf 1153058410180968664) (lf 12483076154))) (node (node (node (lf 148435143614474) (lf 138555109113976) (lf 148435143614474) (lf 148435143614474)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3424567)) (node (lf 32437673615371) (lf 139100906021037) (lf 133056343867619) (lf 3506547)) (node (lf 88521357631633) (lf 7315628109) (lf 7584161841) (lf 138548935098396)) (node (lf 7315234859) (lf 16443416725) (lf 1153060609204256956) (lf 917568))) (node (node (lf 1812111379) (lf 66524816023607) (lf 123709890977997) (lf 3547567)) (node (lf 103914654638235) (lf 680003) (lf 128108608643239) (lf 3416479)) (node (lf 368681) (lf 14899871942) (lf 133605831098546) (lf 138549069316126)) (node (lf 11812552870) (lf 53332287348821) (lf 3293443) (lf 126458199326806))) (node (node (lf 47832447000599) (lf 1116994424628740264) (lf 9298154428528259072156) (lf 3424599)) (node (lf 1288047087694594062) (lf 15503909063) (lf 1925227) (lf 136349106503696)) (node (lf 12282306727) (lf 1728595) (lf 9150688575524852891828) (lf 117659958689846)) (node (lf 63225878470707) (lf 136904298930391) (lf 3326231) (lf 15369764960))))) (node (node (node (node (node (lf 1368201) (lf 136354475212896) (lf 1368201) (lf 1368201)) (lf 133602945179827) (lf 136904298930389) (lf 3244315)) (node (lf 10256777031044749778962) (lf 33539064487963) (lf 14967070935) (lf 3359067)) (node (lf 999887088878043286) (lf 5436416071) (lf 130307900334251) (lf 102264782405656)) (node (lf 15503646887) (lf 50033618214931) (lf 66528305946681) (lf 126456051843126))) (node (node (node (lf 2885804043) (lf 136354877866086) (lf 2885804043) (lf 2885804043)) (lf 12685058227) (lf 1558295504352788506) (lf 3162407)) (node (lf 101715094462613) (lf 68723570860085) (lf 141302345375905) (lf 3309923)) (node (lf 18143888220177) (lf 14698520779) (lf 130307900154029) (lf 102265050841116)) (node (lf 1400875) (lf 7852499029) (lf 2072701) (lf 133053390143546))) (node (node (lf 114908697043081) (lf 101717107859607) (lf 68725987057755) (lf 3440955)) (node (lf 102815008792731) (lf 1135011022429913260) (lf 958565) (lf 3252619)) (node (lf 88521223381137) (lf 14832771277) (lf 1666395641519816786) (lf 10603749406)) (node (lf 11879686315) (lf 1540279456911376406) (lf 2105567) (lf 14630469699))) (node (node (lf 3422773267) (lf 66524816023593) (lf 139103053766861) (lf 3293509)) (node (lf 121508719763613) (lf 1745097) (lf 127008761233574) (lf 85771570872336)) (node (lf 1876137) (lf 62128917192777) (lf 112434676543674628493180980) (lf 14630469667)) (node (lf 35737416605713) (lf 48934106505241) (lf 3482023) (lf 138552827412566)))) (node (node (node (node (lf 1630375) (lf 15704342629) (lf 1630375) (lf 1630375)) (lf 133053122248883) (lf 123709622395033) (lf 3359007)) (node (lf 14429659287) (lf 1414162721943142426) (lf 14967038111) (lf 3539291)) (node (lf 122056462254230) (lf 7047159881) (lf 129758144512170) (lf 119856968712216)) (node (lf 3825606697) (lf 133605361361107) (lf 1693419987324829752) (lf 136351656640566))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 12416622741) (lf 121510733439131) (lf 3326251)) (node (lf 7969822190145161576584) (lf 35738221912093) (lf 9445746397716005126304) (lf 3309933)) (node (lf 53328528777233) (lf 128657491853515) (lf 925803) (lf 123155772080156)) (node (lf 129205167038635) (lf 14832804051) (lf 1711436585663037500) (lf 14362001472))) (node (node (lf 114910844690577) (lf 101167352135830) (lf 68725987057749) (lf 3350935)) (node (lf 102265185861787) (lf 1441187618913452080) (lf 2007269) (lf 3449251)) (node (lf 725166411895472272) (lf 15906480269) (lf 134706483716307) (lf 10604027934)) (node (lf 12685025453) (lf 119311441748119) (lf 17249018081) (lf 917571))) (node (node (lf 117108525703317) (lf 136901614297269) (lf 123709890928797) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1876181) (lf 66528037642281) (lf 117657408552976)) (node (lf 125356406571176) (lf 14027432081) (lf 136905641320629) (lf 917539)) (node (lf 62126769446929) (lf 66526963769369) (lf 3211529) (lf 126458467762266)))) (node (node (node (node (lf 10268844169) (lf 16242221170) (lf 10268844169) (lf 10268844169)) (lf 4094074931) (lf 8265118743802991411352) (lf 3490079)) (node (lf 14429905047) (lf 103366643826842) (lf 53332555800609) (lf 3318163)) (node (lf 35736342749213) (lf 15638012103) (lf 1941613) (lf 126454038577176)) (node (lf 7046766601) (lf 133055538430163) (lf 136905641107641) (lf 117660227125306))) (node (node (node (lf 112161729937549) (lf 16912449648) (lf 112161729937549) (lf 112161729937549)) (lf 1499191) (lf 999920078253867210) (lf 3309875)) (node (lf 50029859676187) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 53330676293657) (lf 6241787981) (lf 7584194641) (lf 10469900316)) (node (lf 3288703019) (lf 16443449557) (lf 141304224719069) (lf 1876032))) (node (node (lf 936845490254913672) (lf 35737953558581) (lf 105181121517887267174711324) (lf 3473729)) (node (lf 1286173) (lf 11806208974138999439392) (lf 6913024071) (lf 3219847)) (node (lf 352291) (lf 122059750981830) (lf 134156727894194) (lf 10604118046)) (node (lf 15906349229) (lf 999917878962077846) (lf 3195139) (lf 123159664394326))) (node (node (lf 30238247673875) (lf 136901614280857) (lf 139103053717661) (lf 3342675)) (node (lf 8117414157133615890572) (lf 14430052551) (lf 136904835670185) (lf 128652524994576)) (node (lf 12282306727) (lf 123709085556881) (lf 139104933028021) (lf 102266795671606)) (node (lf 97318323159184) (lf 136903762043093) (lf 3457297) (lf 136354072559706)))) (node (node (node (node (lf 1006739467) (lf 16913309820) (lf 1006739467) (lf 1006739467)) (lf 4094074901) (lf 51133398212635) (lf 3227941)) (node (lf 48932092911641) (lf 35738222026805) (lf 1585320401054597152) (lf 3490145)) (node (lf 53328528793625) (lf 14564270217) (lf 110016382146554406048989228) (lf 136349643374616)) (node (lf 12416589993) (lf 7852433491) (lf 1153058410180968632) (lf 15369453626))) (node (node (lf 1187857) (lf 1396146674501730326) (lf 999919527894007962) (lf 3506487)) (node (lf 50029859659787) (lf 139100906021021) (lf 133056612303075) (lf 3539315)) (node (lf 123705863954589) (lf 14027432139) (lf 7583965233) (lf 10603487262)) (node (lf 4094042157) (lf 1761367) (lf 1153060609204125884) (lf 16241279040))) (node (node (lf 3422724115) (lf 66524279136281) (lf 139103322218715) (lf 3178821)) (node (lf 121506840682651) (lf 811075) (lf 127008828350631) (lf 3506557)) (node (lf 434221) (lf 14899822790) (lf 2007157) (lf 12214255651)) (node (lf 1441962) (lf 48934106603545) (lf 3318163) (lf 128657222615126))) (node (node (lf 30238650327059) (lf 1116994424628740248) (lf 15101321435) (lf 3490135)) (node (lf 1288047087694561294) (lf 1761479) (lf 7315742795) (lf 85772107743256)) (node (lf 127005875314855) (lf 50033618231379) (lf 9298262528114529304756) (lf 119858981978166)) (node (lf 63225610002451) (lf 123709622509721) (lf 3375385) (lf 126458870415456))))) (node (node (node (node (node (lf 1630345) (lf 138553498501216) (lf 1630345) (lf 1630345)) (lf 133603213615283) (lf 123709622493337) (lf 3391773)) (node (lf 10671562903) (lf 1414163272303001642) (lf 1827035) (lf 3391835)) (node (lf 999887088878043286) (lf 5973352521) (lf 130307900137643) (lf 10201071640)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 1693419988130267224) (lf 128655075131446))) (node (node (node (lf 5033287691) (lf 138553901154406) (lf 5033287691) (lf 5033287691)) (lf 12148170901) (lf 122610379350227) (lf 3309863)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 9445746397716005191888) (lf 3342691)) (node (lf 35736342732825) (lf 15772262603) (lf 139104127393965) (lf 10469507100)) (node (lf 10994736873683535806474) (lf 6241820693) (lf 68727329366109) (lf 136351925076026))) (node (node (lf 114910844559501) (lf 100617327796375) (lf 53332555816989) (lf 3506491)) (node (lf 120407194837147) (lf 1135011022027194524) (lf 1876195) (lf 3375481)) (node (lf 123705863938201) (lf 15906513101) (lf 1666395641519816754) (lf 117658348077086)) (node (lf 12684992683) (lf 1540278906820018198) (lf 2097374) (lf 15033172035))) (node (node (lf 5570256915) (lf 66524816023577) (lf 121510733389981) (lf 3342661)) (node (lf 121506572181645) (lf 1876169) (lf 1908841) (lf 86871082516496)) (node (lf 1482925) (lf 62128917192721) (lf 112434676557187076642734132) (lf 15033172003)) (node (lf 62126769446957) (lf 66526426882073) (lf 3514795) (lf 123159932829786)))) (node (node (node (node (lf 108862792450184) (lf 917605) (lf 108862792450184) (lf 108862792450184)) (lf 133053390684339) (lf 136904298930329) (lf 3408159)) (node (lf 12282224791) (lf 103916399648939) (lf 1826975) (lf 3244381)) (node (lf 1318945) (lf 7047028745) (lf 129758144315562) (lf 123155503644696)) (node (lf 3288670217) (lf 133605361377491) (lf 13872496542763149099064) (lf 138550679928886))) (node (node (node (lf 42333143965709) (lf 138554169589866) (lf 42333143965709) (lf 42333143965709)) (lf 16443187381) (lf 122610245066955) (lf 3211569)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 9445746397715736690848) (lf 3285391)) (node (lf 53330676293661) (lf 1679437) (lf 925799) (lf 15369207836)) (node (lf 15772115115) (lf 16443416787) (lf 1711436585662906428) (lf 14630469696))) (node (node (lf 792721505079361672) (lf 101167352037526) (lf 68725987057741) (lf 3375425)) (node (lf 119857371906203) (lf 1441187618913452064) (lf 1892455) (lf 3506553)) (node (lf 1008894837821472912) (lf 8707854109071898132620) (lf 134706483716275) (lf 15369224222)) (node (lf 11879686285) (lf 118211661586583) (lf 141304157634784) (lf 16241279043))) (node (node (lf 116560313385109) (lf 101717107875993) (lf 139103322218701) (lf 3162443)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 1368103) (lf 15101206729) (lf 139104664576213) (lf 16241279011)) (node (lf 11216124826914660876304) (lf 103971162662587912732344344) (lf 3260681) (lf 128657491050586)))) (node (node (node (node (lf 11342651529) (lf 16643981413) (lf 11342651529) (lf 11342651529)) (lf 7852171315) (lf 9150593986187708924056) (lf 3522847)) (node (lf 963870386419859607) (lf 103366643761306) (lf 1585320401323098192) (lf 3375457)) (node (lf 53328528793629) (lf 14564335817) (lf 68727060930667) (lf 128653061865496)) (node (lf 11879653543) (lf 133055538446547) (lf 141303956185273) (lf 119859250413626))) (node (node (node (lf 112161730035853) (lf 136355683172466) (lf 112161730035853) (lf 112161730035853)) (lf 11437233557518980268054) (lf 999920078253867162) (lf 3359031)) (node (lf 50031738724379) (lf 139100906021045) (lf 133606435250403) (lf 3391859)) (node (lf 53330676293649) (lf 7315529805) (lf 7584194609) (lf 133051376877596)) (node (lf 4094009387) (lf 16443482325) (lf 141304224719037) (lf 15435874368))) (node (node (lf 7674638256168252833928) (lf 35737953558569) (lf 105181121531399715324264476) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 581699) (lf 6913024039) (lf 3375485)) (node (lf 417827) (lf 13960298694) (lf 134156727763122) (lf 133051511095326)) (node (lf 11879669927) (lf 999917328870719638) (lf 3227907) (lf 14362124374))) (node (node (lf 30238650343447) (lf 136901614182553) (lf 139103053652125) (lf 3359063)) (node (lf 1302559) (lf 15503794375) (lf 1049465172316979368) (lf 9664593936)) (node (lf 1384615) (lf 123709085524113) (lf 136905641074869) (lf 12214337590)) (node (lf 1466419) (lf 119311441764505) (lf 3178773) (lf 138553095848026)))) (node (node (node (node (lf 2885787659) (lf 128658296356966) (lf 2885787659) (lf 2885787659)) (lf 7852236853) (lf 1558296054712647754) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 141302345474257) (lf 3514795)) (node (lf 35736342749201) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 138548666662936)) (node (lf 15637815465) (lf 6241853525) (lf 1153058410180837560) (lf 126456320278586))) (node (node (lf 44531361898509) (lf 1396146124410372118) (lf 1810525) (lf 3522871)) (node (lf 50031738740763) (lf 139100905971869) (lf 827491) (lf 3277173)) (node (lf 88521357598865) (lf 14832738507) (lf 13577312604388730732592) (lf 100066161770526)) (node (lf 3288702989) (lf 48934106587159) (lf 1153060608667254972) (lf 16643981376))) (node (node (lf 5570207763) (lf 35737953542169) (lf 123709890977949) (lf 3195205)) (node (lf 86322065875085) (lf 630857) (lf 127558852821190) (lf 3539325)) (node (lf 10773348927599370633250) (lf 1712209) (lf 68727597867123) (lf 12482723875)) (node (lf 1441958) (lf 53332287348809) (lf 3326211) (lf 14362214486))) (node (node (lf 47830836371475) (lf 1116994424628641944) (lf 15101321431) (lf 3539287)) (node (lf 88521357615255) (lf 1892551) (lf 7315742763) (lf 86871619387416)) (node (lf 1499303) (lf 63227757764691) (lf 9298276040562678857908) (lf 123157516910646)) (node (lf 92487031301390908245950482) (lf 136903762043081) (lf 3424537) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbba28fc4c30a3d 0xd6c193883d862e 0xd6241fc5c506ba 0xf52420c35d0622) (w 0xbbc17a8843811a 0x1832422c5c5064e 0x212632788478dc2 0x13a4402484b81f2)) (q (w 0xfb438a484d8ffa 0x2146370864e909f 0x20cc40083ed0e31 0x215605f80f890a7) (w 0x1fd43ac87a70246 0x21661b6835890af 0xb4c32cc5e90cb1 0x209442787fc90b7))) (q (q (w 0xb4c2f38656909f 0x14bc427485d8c2a 0x2186058829490bf 0x17ac30680f910ae) (w 0x9640f682d30c9e 0x1d6438e86fb0246 0x1b3436546fb8f1a 0x217a432c65310c7)) (q (w 0x2114429800909ca 0xf441ea854d0a16 0x13342e283d905fa 0x15bc2d985cb0b92) (w 0x219e0f682d290bf 0x1d2c1b8811b0de2 0xbbc2e2809106b6 0xc5c20b4869864e)))) (q (q (q (w 0x142c1a9854d07a2 0x16cc2e585c90b8a 0x12dc26f44178ade 0x1724273884d10d7) (w 0xd6a426c5cb1002 0x21be2e2886d8632 0x137c438c52f0ff9 0xbbc43785cb1002)) (q (w 0x105c266856f064e 0x153443483d690e7 0x1b2c2f1865310e6 0x1c3c13384170b1e) (w 0x15bc2ae84cd0b8a 0x172c402880110be 0xf5a426c84d0b92 0xbba434c5c5011a))) (q (q (w 0xc9c42284018802 0x1334434854d0a16 0x20fa422c56f0b66 0x1b3434d4869899a) (w 0x127443ac6cb10e7 0x96c09188778b16 0x21e641987890eaa 0x1d4243dc1230939)) (q (w 0x1a6c43d887d8a5e 0x13a4133858e90ff 0x161a440c7510dfe 0x2fc3cf44e989d2) (w 0xa5427488838fda 0x17ac30680f90162 0x2204091887b0d2e 0x1bec43f85e30d96))))) (q (q (q (q (w 0xc7c1af837110f2 0x1c400180950122 0x17142a8886907aa 0x217c2db85c90aba) (w 0x21bc26f832b109a 0x13342b7832705de 0xf4218fc845082e 0x171418f8417907e)) (q (w 0x1a5a18fc56f099a 0x1b84363460d908e 0xc7c2a684168df7 0xc7e2b784cd0b8a) (w 0x1a5c20bc6e10c81 0x20841b386f28c83 0x1d541b386e6907f 0x199434a8620908b))) (q (q (w 0x217e170884d82be 0xc7a434c8711001 0x21b426f431f85fa 0x6ac0b6486d85ee) (w 0xbdc27284df0336 0x1f6a43cc4cd10df 0x15c443c887f8a5e 0xc9c177850d0fbe)) (q (w 0xc7c28584cd0ade 0x171443648798b66 0x1bee37d863690db 0x21fa440c32b0869) (w 0x1f7c43c887f896e 0x94c126431f863e 0x22160cd84f890f3 0x139426f83530632)))) (q (q (q (w 0x221e2e485c505f6 0x221c444c52f103d 0xc7c41484cd0fba 0x222e19e883c910f) (w 0x17141e8888d86b6 0x223c17d8888911f 0x1f74414856f099a 0xd6a444c887063e)) (q (w 0xcb42e28891867a 0x221c444838f05fa 0xcb2443c31f0fba 0x223c1ae488985c6) (w 0x221c25c854d05f6 0x13342e2831f0fba 0x604271431f8ade 0x96c273854d8f0e))) (q (q (w 0x13a42c58587103e 0x127434d85e30d96 0xdc41774887826e 0x1bd4449c36d111f) (w 0x17141a9835f110e 0x57a443c55d099a 0x5f4310816d0366 0x1e1c332824f0bba)) (q (w 0x96c13084eb05c2 0x1c440f819304a6 0x13a42c5858706fa 0x19dc36583c1078a) (w 0x1a5c34d85eb0bc6 0xdb437a8137093a 0xd7c18882ef065e 0x1f2c3b5855d099a)))))) (q (q (q (q (q (w 0xd6417883e1101a 0x171421a87ef110e 0x20a42b8856f0b6a 0x1ffc2e4882d07c2) (w 0x207a0c9c31f0b96 0x16d6414852f05fe 0x15322eec00b0215 0x13a42c5881f04b6)) (q (w 0x127434d85e30d96 0xdc418c86f5026e 0xd6c1af833d05de 0x15362ae84cd0b8a) (w 0x20a42b781930b6a 0x1ffc2e4882d07c2 0x221a0c9c31f0b96 0x179c367454d8a9a))) (q (q (w 0xf0440f867d09d2 0x15742a682f105fe 0x1ffc0c9837b07c2 0x172c2e48829105a) (w 0x21da0c9c31f0ade 0x1e14274c13704b6 0x13a437b454d8de6 0xf842a6852f0f12)) (q (w 0x16d6297882489d3 0x21a427486f59066 0x153c1af836d04a2 0xbbc193850b06b2) (w 0xbfc17c800d0016 0x17242ae84cd0b8a 0x21de2d9856f0b96 0x223a30bc5e90c2d)))) (q (q (q (w 0x17141ae835b064e 0x223e0d781e0910f 0xd6a44ac5c90de9 0x5fc12748978b8a) (w 0x1c6444dc08b1133 0x162c129826709d2 0x127434d85e30d96 0x1574297889706be)) (q (w 0x1c52274c13707c2 0x162c12982671136 0x127434d85e30d96 0x1574274883f0a9a) (w 0x21dc443813707c2 0x172c43484cd0ade 0x1bdc29786f289d3 0x21dc443889509d2))) (q (q (w 0x13342b78193063e 0x66c43684f889d3 0x13a425b84df09ca 0x64c2e484cd10ee) (w 0x111c39a4193863e 0x20c42a431f8fe2 0x1536150873489d3 0x1d02365c52f1001)) (q (w 0x14bc3d1483f835e 0x21c085486d8f3e 0x221e29787b690ef 0x21bc0c988958f76) (w 0xc9c177850d0ae2 0x64c3dc85b30a16 0x221a2d9c4cd0ade 0x1ee43dd85b3096e))))) (q (q (q (q (w 0x14c441041938326 0x2fc07d45b38a5a 0x221e446835c90df 0x684125488d8b8a) (w 0x1bc244ec17d09c6 0x1e8a44fc123023e 0x4e439448a18a5a 0xfb43e9870b088e)) (q (w 0x43c24e849b07c2 0x22960c184e29147 0x1714453c37306b5 0x17140a1810a9153) (w 0x18c636986309157 0x22b60af81ff0c32 0xb32457c25b0471 0x8bc2bf48b18546))) (q (q (w 0x218614d88609167 0x16ea45ac2230415 0x193a45bc1c70396 0xb3c14388b9882e) (w 0x1cca45dc1230546 0x222a45ec72b0656 0x15a42ab48bf8756 0x230e20684ae9183)) (q (w 0x231636c86db0d31 0x42a463c2bd0529 0x9bc05348c98112 0x233634f869c9197) (w 0x234624d88cf8cae 0x126a2f1c5e30c75 0x1b6c328463b8c1a 0x235616888d38db2)))) (q (q (q (w 0x1a5c46bc6e10d09 0x236e2f3864691b3 0x183c321c6db0c85 0x236e46d868a91bb) (w 0xbba46fc8d105a1 0x12bc237846b06de 0xd4a470c5cb0956 0xdac25648e385f6)) (q (w 0x103420382ef08de 0x23962e5848111c2 0x239e237846b05dd 0x76a200c3f70801) (w 0x233c16848e98302 0x23b61b582ee91d7 0x162a31bc6e10c6d 0x196416848ef90ca))) (q (q (w 0x23ce31b864e91e3 0x18f247ac1f70511 0x185411e88f78bce 0x23ee366867a91f3) (w 0x23fe1e288fd8c22 0x1b1c33bc6e10ced 0x240e2f186109203 0x241630a88f7047d)) (q (w 0x1eb43bd825b0fc5 0x24260c08250920f 0x1e32232c46505dd 0x242e3bf877b07c2) (w 0x1b62486c6770d2d 0x179c30a46d98db6 0x18560cd816c8bcf 0x243e3d8825b1009))))))) (q (q (q (q (q (q (w 0x176431949118efe 0x5b22ecc61f0402 0x197417046338fb2 0x207640e816c9227) (w 0x17860af85e10c45 0x86617082191099 0x1852311c5690b3d 0x167c2d184cd0ada)) (q (w 0x213626685548c2b 0x143a48ac1af03b5 0x123c0864917835e 0x246e32186389233) (w 0x171a48ec4b70a19 0x1b6c343491f8902 0x248e1c184209243 0x12b2492c5690b35))) (q (q (w 0x249e1b58359067e 0x24a63aa852d0ea5 0x1cea495c18103c1 0x1cc2496c2a30542) (w 0x1e92497c79f0542 0x20a2498c7370542 0x1672414c5310a5e 0xde2499c4c9099a)) (q (w 0xd6c1ae8317067a 0x17962f286b0926b 0x1cb4403844b0fcd 0x71c0ea850e8d63) (w 0x132c1a3852a926f 0xb9417483789273 0x24f617f835a9277 0x9f613f816304f9)))) (q (q (q (w 0xcb213fc6cd0d71 0x1b8435a46b9867a 0x5840b3827a8dc3 0x24fe46982ce84f7) (w 0x1b6c31c49418b5e 0xbf41ae49438d6e 0x251e1af835a928b 0x2526111822b0529)) (q (w 0xa22364c6d90d91 0x2536167894b9172 0x18644a7c6d30ba1 0x162a4a8c15f0002) (w 0xfb42c549538ac2 0x1ade36d86b692ab 0x17ae2f586b50a8d 0x17462e985d10001))) (q (q (w 0x6c22e9c00b06b5 0x1ad60f081df038a 0x255e12c825b0e39 0x1dd24acc8b90515) (w 0x17a4324495b84b2 0x19262af85ae8bd3 0x12ea4aac25d12a9 0x105c36b44bb898e)) (q (w 0x257e15887b092bb 0x7824b0c32b06b9 0x25960b78963834a 0x16f24b3c1af03b9) (w 0x1d0a4b4c55d0536 0x7ec2a5496b84b6 0x1186230846492db 0x23cc11d4465886a))))) (q (q (q (q (w 0xa1a4b7c2cf11e7 0x8c42dc49719236 0x7340ee49738b7e 0x65c0ee4975838e) (w 0x25e600481e092ef 0x19ba4bdc1fb0511 0x139c2c6466f8da6 0x25fe0b7823c92fb)) (q (w 0x1efa4c0c4a506b5 0xfcc177498384ba 0x26161eb83d305ea 0xfe44c3c2f507a9) (w 0x262e1c7843c9313 0xbba4c6c2fb06b9 0xaa4393498f88b6 0x264e1d982ee9323))) (q (q (w 0xf524cac16703e9 0xfe417748bf917e 0x73416143f987e6 0x266617e83d6932f) (w 0xbba4cdc13d0959 0xeb4177440b8816 0x168c117857c933b 0x11644c7499f8b36)) (q (w 0x26861f3858a931f 0x68427b49a38abe 0x23b24d2c59b0b3e 0x253c32e48ed86de) (w 0x267a32ec2e10002 0x9424a7c59b099a 0x82414c49a78412 0x12b418b84aa9353)))) (q (q (q (w 0x26b61da85b89357 0x126225cc4c70971 0xd9c24e48eb91d6 0x210e2008842935f) (w 0xd4a4d8c3b70aa5 0x11742de49b38656 0x166c0d0859e936b 0x17662ec815e936f)) (q (w 0x12624dcc8fd0785 0x26f607c89bb8c1a 0x156a4dfc07901f1 0x137425d49c18412) (w 0x270e36d860e89bb 0x271618c831109c5 0x26fc4e3c8dd0515 0xfec1e949c98166))) (q (q (w 0x8ec48180fc9397 0x273e15882ce939b 0x1272477c8ef059d 0x274e1e289d1921a) (w 0x2154343c9c30d0d 0x19724e1c0bf0846 0xbba4eac38506fa 0x102a4ebc40d080e)) (q (w 0x8c41494405880a 0x183424e440b8452 0x3e24edc0fb13b3 0xf8c47f49dd8166) (w 0xf5a4efc9bf00f2 0x108a4f0c48b05f6 0x25dc0f049e3888a 0x108446c849892ef)))))) (q (q (q (q (q (w 0x151434f86ba93cb 0x193433849e78d16 0x27a600083230bbe 0xc9c4f5c5210a15) (w 0x27be09f810a93db 0x4224f8c2090aa9 0x23dc33e49f3818e 0x27d60fb823a91ef)) (q (w 0x3e4481c9030475 0x19ec439849893ef 0x21ce4ec80f88cf7 0x20c47fc8ff01f1) (w 0x5ec137824e93b3 0x199e33382e093f3 0x27ee26f800d09c1 0x126a4fec8d30b61))) (q (q (w 0x23142d549ff86be 0x19f634f867c9403 0x273a320c6410935 0x18fa4e7c6a10cb2) (w 0x2c1e9463f8cb6 0x1b742d84a0387a2 0xa2234ec69d0d3e 0xbec1e846dd8552)) (q (w 0x17341fd89a4940b 0x2826004824c940f 0x236424d4a0b8496 0x283e04180f8941b) (w 0x159433286950d81 0x6741274a1185c2 0x13840cc85a29427 0x8142aa4a1589e6)))) (q (q (q (w 0x17342e34a178ada 0x198633082e09433 0x139250dc5cf0b8d 0x22142724a1d85fe) (w 0x8c414a488589be 0x28862e585c6943f 0x288e2e485690b71 0xbbc476832706b1)) (q (w 0x289e0588422944b 0x116e194845b0869 0x108a514c19b09ed 0x19941704a2b817e) (w 0x10d619484348ccb 0x171a516c0910215 0x1a7c3454a2f890e 0x1a1642886848d17))) (q (q (w 0x1262428c0830475 0x219416749cf939e 0x16e2519c58d1463 0x172c2df4a3591ce) (w 0x25764ae85ae946f 0x15ea51ac5cb1469 0x13342be457b899a 0x22ce26688b28afb)) (q (w 0x14a22bfc4cd0afd 0x132427b45298996 0x13e626484f889ef 0x262a295c4cb0a55) (w 0x123c1ac498b890a 0x238e24588e29473 0x69a51dc48f06b9 0x130427741a782aa))))) (q (q (q (q (w 0x1596262856489df 0x159a191c2d90645 0x13142b14567898a 0x8060ab82008ac7) (w 0x14720ffc15703fd 0xb6c1c3451d8986 0x54e0a98172870f 0x12d20b9c2d705e5)) (q (w 0x122c4cc42f382b2 0x262623f8988896b 0x22024ccc08b13f1 0x12044704881890e) (w 0x22b60ab88ac91c3 0x27524f4c2d913d1 0x176c00049d585b6 0x177e2ef80008bb7))) (q (q (w 0x22eac5d50001 0x18640af40018bae 0x186630d815e8baf 0x57a30dc61d02bd) (w 0x18840af461d8c3e 0x187e32f82e082bf 0x181a170c66305c1 0x1b342ff46078db6)) (q (w 0x17d635985f48bff 0x1822300c69f0c01 0x196c30146098d3e 0x182e32d860a8c07) (w 0x19a2310c6d30d45 0x1b4c312465b8da6 0x175636a85d48c4b 0x187a30cc6d50c31)))) (q (q (q (w 0x1b14000461f8daa 0x186e362861a8003 0x17ba32fc6c50cc1 0x1abc30e45ef8d5e) (w 0xb8635782e08c3b 0x1a02330c6950cd5 0x1a542ed46638d2a 0x199634a86648bb7)) (q (w 0x18b22fdc64d0bf5 0x19342ef462d8c9a 0x12fc16e82f28bbf 0x12f626384bc85e7) (w 0x26d2326c3470a51 0x11fc4c246698b96 0x1a0608889c88cd7 0xa2234ac11d13bd))) (q (q (w 0x2dc36e469f8c86 0x1abe15082ce8d47 0xb1a359c26705a5 0x176c31a42c7838e) (w 0x162c48083c28c6b 0xc9619283588d8b 0x163234fc69f0c1d 0x2d450746cd90c6)) (q (w 0x1b561d689b08da7 0x1b6e2aa83af0ab5 0x14a236ec6870849 0xb3a4c2c5bd03aa) (w 0x12b24d8c2a304ce 0x11c41ba89b58292 0x277e0f182d09393 0x219616988650b19)))))))) (q (q (q (q (q (q (q (w 0x23c251ec37b0aad 0x7dc43c4a3f83c6 0x290613188ac90f3 0x1b12521c5330b11) (w 0x120450c46c580f6 0x291634384209433 0x422523c849059d 0x7ec4fb4a49818a)) (q (w 0xac446a85ae9497 0x16f246ac55f0896 0x4ac46a4a4d857a 0x29460e5852a949f) (w 0xf0a529c50b0a26 0x9743624a5580f6 0x295e03c83c28d8b 0x1b1c16789690b15))) (q (q (w 0x296633f86770cb2 0x296e28e86650d59 0x13542a24a5d8386 0x2986195843894bf) (w 0x217a531c119137d 0x5b228dc51b0a32 0x26142dc4a658456 0xcac52949858ae6)) (q (w 0x94c2ae859e94a7 0x2d4225842094cf 0x15ee118857a94d3 0x16fa4f3c9e7083d) (w 0x23aa2bdc5b90af6 0x11dc1774a6b825e 0xecc4d64a6d88ea 0x29be09a82ce935b)))) (q (q (q (w 0xf42538c6d90b55 0x1aac28e4a73872a 0x29d611482948d57 0x29de058837b0841) (w 0x159253cc4b70a15 0x86e2c3858d0436 0x115253dc5710aa9 0x14253ec65f0d1e)) (q (w 0xe3c5014a7f8686 0x231424c4485890a 0xb3c4678498918b 0x2a0e137824c9503) (w 0xc56272831509c1 0xf52535c2a114d5 0x18ec07c4a858602 0x2a1e1bd83c08c77))) (q (q (w 0x2a1a544c29b0b5d 0xdec2a44a8b8cee 0x2a3e104824a951b 0x118e233846305dd) (w 0x142c289834b14a1 0x186c31481a688cf 0x29460488a848c53 0x171a548c09107a9)) (q (w 0x4ec0844a938b92 0x1a7634e849a952b 0x9441278223041d 0x2a661ec859e952f) (w 0xfd61ff83f505dd 0x2a1254dc4f109bd 0x10241774a9d812a 0xd1441e4a9f8822))))) (q (q (q (q (w 0x299c167483d8766 0x16fa533c2a30b5e 0xbba550c523126e 0xb3a551c5bf0a42) (w 0xa8c1684aa58546 0xca619489ea954f 0x15d44f5c2b70b79 0x8341494aa98b92)) (q (w 0x2ab6136859e9557 0x2abe29182c10b7d 0x2b2558c2710b45 0x58c2be4ab38032) (w 0x136c1274ab589ee 0x2ae615188ea956f 0x2ada55dc8d90845 0x15b455645998b32))) (q (q (w 0x2ade09a8ab8955b 0x3e255ec1d50b79 0xd141774abf80ee 0x2b061048294868b) (w 0x2b0e2b682070aad 0x11e2562c031009d 0x172451185bb057a 0xe442a944798ad2)) (q (w 0x2b261958358958f 0x2202565c19f09ed 0xb7c0b94acd8756 0x1842ef89e90cda) (w 0xf0420f84210056 0x62442f40618786 0x7bc30c862e85bf 0x18be17e835a83df)))) (q (q (q (w 0x19b617285731349 0x19be489866f0645 0x159a567c4bb0a15 0xbcc2a2854b042e) (w 0x199435f86a515a3 0xebc4404ad385c2 0xf8c52a4ad5876e 0x26164c282ee94ab)) (q (w 0x287a56bc2ff06b9 0x118c21c4a1f8452 0x2b6e0b983c095b3 0x157c2c385330b55) (w 0x1861c1806095bb 0x2b7e17282f514e5 0x2b8619084cf159d 0x2b72566c3b31599))) (q (q (w 0x1a6434d86d910c6 0x14ec1694add892e 0xc6c4424ae38b1a 0x21d643a849895cb) (w 0x79e0f381eb0bc1 0x14e42d586c90b0d 0x1b262af8add0a6a 0x3f256ec5430475)) (q (w 0x2b8420f4ae78106 0x19dc27d838300c2 0xc841ac4ae191ae 0x1994360856295d3) (w 0x264e19f899295d7 0x2baa576c4e709c5 0x16c42d5821f0742 0x21661938858843f)))))) (q (q (q (q (q (w 0x1a82544c55d1511 0x894105485b90b6 0x2bc6190835c95df 0x1824cec33f1339) (w 0x126434b867711ae 0xa54544855680c3 0x2bce29780609513 0x2b8624c8ae10d2d)) (q (w 0x127257ac6650d81 0xbc44a34af787c2 0xa8c0fd896e95f3 0x2bee0c28a1c92df) (w 0x2bf60c282ff09c5 0x137a57fc19709c5 0x196c56d4ae595ca 0x19f435d4b019226))) (q (q (w 0x2b4e5698b011607 0x2c0627982770b45 0xbba54dc2f71535 0xbe41ad4b05868e) (w 0x2c261c183c2960f 0x23ba585c3830781 0x236c1454b0d8abe 0xe3c17a83d0961f)) (q (w 0x2c4e2e5891e9623 0x273258ac5750b79 0x15c42de4b1780ee 0x2c6e0e885ba9633) (w 0x2c762ce83b50af9 0x108258fc3430069 0x12dc4424b21816e 0x454084873e910b)))) (q (q (q (w 0x14d42d84b23821e 0x2c963bf84510936 0x1df421f8a610f0d 0x157c46a85af0a5a) (w 0x233459285cd0f1a 0xb4432886570db2 0xac42e28b230f12 0x1e141958ad691ab)) (q (w 0x1cfa591c5c50a5e 0x49c08a870310ee 0xbf41ea4b25821e 0x14b45918786964f) (w 0x126c223877d1647 0x1dfc32b88cd06ce 0x50409f87890dd2 0x14bc3c24b2985a2))) (q (q (w 0x17141ad82ff1657 0x223c3ba4b2d8f12 0x1e143c382a10306 0x2c94297852d05a2) (w 0x60c5954b2f8b8a 0x196459781e303be 0x1714592849d0d42 0x2cbe0f181de964b)) (q (w 0x111c3c782bd0e45 0x111455c4b31888a 0x1e1c29687889573 0x2cd629787889667) (w 0x216c24e4b378f0a 0xe8c10c4b3984ce 0x35c0c681bf0672 0x171443b421981b2))))) (q (q (q (q (w 0x48c09a873f0e06 0x143c3c343a3821e 0x273a59dc5150a2e 0x172c48549cf88a2) (w 0x6bc3c34b3d8b92 0x2d06133878c967f 0x1e225a1c1af0531 0x17243c74b4583da)) (q (w 0x23445534b478f1a 0x240ef48d1888a 0x144a5a5c1e31693 0x17b40084b4d896e) (w 0xe740ca83350c3e 0x28424e84990612 0x23341e1858d0b16 0x195c33b88630bfe))) (q (q (w 0x99c169864f0ca6 0x4d43c087790f1a 0x13920cac77b07c6 0x1e143c3835d0a12) (w 0x7843c4852f0a5a 0x2d3e00580090b8a 0xd6c1ae836d0659 0x172c3c74b518b8a)) (q (w 0x2d4e223844b0efe 0x7725aac2a90b61 0x17a45abc28b034a 0xa840f180b116b3) (w 0x1ddc09d87230eea 0x1ba42e28b4f0216 0xfb42288b4696b7 0x2cb25a3c49d0936)))) (q (q (q (w 0x1c0c596cb4706be 0x43c455877f027e 0x2d3c085813b0e46 0x2d6c35086e90b8a) (w 0xeac4434b478196 0x12d417e83d516b7 0x2d425afc5c516bb 0x2cba4b3c1e312ce)) (q (w 0x4ec0688967001a 0x17145a7810b168e 0x2d7c3bd49678dd2 0x4fc381878307c6) (w 0x2d3c08588ab0efe 0x2cea5a3c6e90b8a 0xac42d88517167e 0x1e342e487890f1e))) (q (q (w 0x1b6421183210d66 0x1a5c34c865911ae 0x3445a384990d42 0x1c0c058841916a6) (w 0x259c09d8723027e 0x1ba4455877f0eee 0x17145a7810b021e 0x195c4668b2c8a2f)) (q (w 0x32c3ba82a105a2 0x4fc38185170efa 0x1ddc4b3813b0e46 0x43c37488ab0efe) (w 0x4fe2e28b4f0216 0x126c28bc3670f11 0x22ae3c18b5e8d67 0x364010851913a9))))))) (q (q (q (q (q (q (w 0xac44f185b10842 0x1a6430588d70db2 0x1d7435986a10d2e 0x3143ba45198f02) (w 0x7b428c88d10e46 0x2cf41ef878f0f12 0x2c428b88ab0ef6 0x22b228bc0ff027e)) (q (w 0xa240f281e9042e 0x14661518ab70b5e 0x1e343c4826710cd 0xe0c28c878f0b92) (w 0x1dd438189e5070a 0x2c43c080c50272 0x1a842f48659027e 0x145c24c86990db2))) (q (q (w 0x1e241b38b248a33 0x1dec28c8723027e 0x3fc3c18b5f0a2e 0x146642d89ae8a2f) (w 0x1e241f6826703da 0x4e42e487030f1a 0x111c22287230f1e 0x2ca228bc13f0a2e)) (q (w 0x1c8c0a882a1168a 0x1df406580c70eea 0x124409f803d0a2e 0x1c8c535877482a3) (w 0x42c5a589f30196 0x2bc421145178b8a 0x1a5c46b85170efa 0xf8c00580b10932)))) (q (q (q (w 0x21c38180910ef6 0x145e2e281510216 0x1e343c482670a31 0x2d2c222878f0b92) (w 0x2443bd83e3027e 0x54408580870e06 0x26ba28bc5170b8a 0xb4432b8789119a)) (q (w 0x32c39187750542 0xf8c28b877d13e6 0x244043877b0e06 0x17140a8810b1696) (w 0x13b428d4151827e 0x5443bb451789d6 0x1466591878882a3 0x157459d82910aad))) (q (q (w 0x16bc2d8832106f6 0x235c36c84230842 0x293c32786510f16 0x2d4c0f680b105a2) (w 0x1e3406a80d10562 0x1e242e5878f0b9a 0x5443bf8777027e 0xa2a28cc5190efa)) (q (w 0xa8c327841712c6 0x42c3ba8009154e 0x1464391813d018a 0x172c3c780b10b8a) (w 0x1ddc09f878903da 0x2a9a0a8c1510efe 0x4c43bb451993fa 0x1c8c09587768a37))))) (q (q (q (q (w 0x146c04387028c17 0x4fc0a8810f0216 0x138c595413f8b8a 0x77c0e281f5033e) (w 0x434005800903c2 0x1e2401e85c5027e 0x4340058946807b 0x5b20a8c5c5027e)) (q (w 0x7cc1bd8a89040e 0x7840ef83c30352 0x1144553878b0eea 0x1ddc038878311aa) (w 0x4ec3918009165e 0x1a8432c803d0dd2 0x1a6436c86970cee 0x1c0c1f18151093a))) (q (q (w 0x1dec084810f010e 0x171409f810d0122 0x1e3c2e4819482a3 0x1c401e8b2f02a2) (w 0x1c0c04880090eee 0x171409f810d010e 0xf44c0877e807b 0x4fc084810d0016)) (q (w 0x99c540403d8b8a 0x2ec2ef413f87da 0xaac16741518172 0x2564553419584c2) (w 0x78c0ee42618546 0xa5c14d82d10d67 0x1ddc3508659035e 0x235c5158775144e)))) (q (q (q (w 0xc84195877d0d2e 0x78242dc03d0e7e 0x219e0c184e50a12 0xbba455c1230eed) (w 0xb3a456c47108da 0xa6212fc29d04be 0x1e1246ac297044a 0x221a4b1c7870a62)) (q (w 0x1e0c222877d090e 0x2b4a4b3c31305ca 0xe0c22084430b02 0x140c3bd877d0af6) (w 0xd6c1ab848b090e 0x14bc21f87810ef2 0x1e2c3c7852d0f0e 0x1e1c43584df111a))) (q (q (w 0x1e24297852d0f0a 0xb941ec878312ce 0xc5c189831b0606 0x1df44558ae08af7) (w 0x121c281873f0ef6 0xd6c1ab848f0916 0x1d743bc886b0f16 0x137c2bd831707b2)) (q (w 0x2ccc3c283130636 0x120444344df966a 0xb9418984df0efe 0x111c4f244df8f06) (w 0x259e09a87768af7 0x154a4eac0b10515 0x26ca4f9c3b50756 0x121c1c849b3890e)))))) (q (q (q (q (q (w 0x154c193835311c6 0x22144f9859305de 0xd5a1a9c86b096e 0x25dc0b64593864e) (w 0x16f45578507057e 0x111c3c78723135a 0xed41d98783088a 0x2bca442cacd0efa)) (q (w 0x1dec1ab88851156 0x1204245873f0efe 0x13ec3ae8779091e 0x164c1778acd0efa) (w 0x14bc3c283530f16 0x2ccc3c184df07b2 0xd4e44b85c70f12 0x171a442c1af052d))) (q (q (w 0x27f601e8897891e 0x289e1a984a1123d 0x1392527c4b713e5 0x23c43bb4a6b8306) (w 0x77424e81e30d42 0x16f4282829b1156 0x20f41af83d9135a 0x1082455c3b50f06)) (q (w 0x1e3a544c49711b2 0x29ac54484451156 0x1e2c1c1835f017e 0x1dfc59a8785149e) (w 0xd4c4fe873f144e 0x171c245877b07b2 0x7c4455852a9513 0x245c0ee851306f2)))) (q (q (q (w 0x137c5448775035e 0x289c3bf89fd0e7e 0xd4c2e3835105d2 0xe0c4f484249157) (w 0x29e43bd878b00fe 0x2fc01c88870916 0x235c3ba886f10aa 0x1a8434b89170c2e)) (q (w 0x14bc09089af0f0a 0xd1c1b687890dd2 0x1e0c177888b065e 0xd4c26f83d90eba) (w 0xdb64fe873f09f6 0x1c0a26fc5c506b9 0x216c3c6811d0812 0xf6422284970d92))) (q (q (w 0x14bc3c28a4f0f16 0x1a8414d8a3e892f 0xe8c43d85c103ba 0x2b943bb85030a12) (w 0x1e1424b878f0b92 0x22ac26f87890a5e 0x289c3bf836d076a 0xd4c41e835f07b2)) (q (w 0xd4e4fe873f0f06 0x1e0c2438acd110d 0xe0c4dc885486db 0x1df21dac7750747) (w 0xd4e599836d06a6 0x16f21b6c3ab0721 0x4dc3bb4497844a 0x1c0c4d8877689bf))))) (q (q (q (q (w 0xbfc1a946c98f1a 0x243443d4353966e 0x216e24585c6907b 0x16b2445c00d03c1) (w 0xafc2de44ff89fe 0x245e0bc84e09157 0x107a4d8c2a31619 0x2bd410d48d991b2)) (q (w 0x289e3c1816c8437 0x275a51fc3730959 0x1c02849c99392 0x81c2b685549513) (w 0x2b4e0bc81da956f 0x3b407781d30069 0x74e05a80fa81df 0x151a1aac2fd06a9))) (q (q (w 0x53c0774ae183f6 0x267c55a89a495cb 0x15144a1823c933f 0x166c2d1855d04a6) (w 0x2bc64ac82d0956b 0x10f421c83ad0689 0x154c114820a868b 0x1ae41ad4af38ab6)) (q (w 0xd6a57aca3b0d73 0x12d451d88bf917e 0xe3c2ad4b2385fa 0x2ca60c0824e964b) (w 0x1c32591c0911645 0x4ac1684b2b826a 0xeac1ea4b2d8542 0x138a25ac2fd096a)))) (q (q (q (w 0xbec2724b3b8636 0xd641888344967b 0xcac289431186ba 0x2d161bd854a967f) (w 0x20625a3c1fb0a91 0x7ec11c48199266 0x263445f89e08473 0xf2c44348bf85f6)) (q (w 0x12fc4a843cb8756 0xbec271488785ba 0x27861af8ae8931b 0xe4a574c08f049d) (w 0x155c4014393875a 0x2d3e23688ec9697 0x12b25a8c2590f5d 0xbdc59d4b539326))) (q (q (w 0x1444147820a9677 0x16e42dd833f044a 0xa3c2884b5f8a42 0x14462dc85bb0856) (w 0x16f2217c42f0b8d 0x144c14785c7084e 0x2b1c2ce88b5085e 0x2d7c17783f50636)) (q (w 0x17242b485550aa6 0xff413c428f93e6 0x82c2888ac708f2 0x5ac0b284cb1032) (w 0x2d7c2c089f3051e 0x17242b485550aa6 0x148c15d85ba82cb 0x22d411184c902da))))))))) (q (q (q (q (q (q (q (q (w 0x17242cf89b70b36 0x5962b4855502ca 0xa3e28683410a25 0x1baa217c0830785) (w 0x11e63d887430242 0x171c1e48487158d 0x772288c9f30aa6 0x6b440cc50d03a2)) (q (w 0x26dc111816d16bf 0x13242aa859f116a 0x2732288c5110b36 0x37423d49cd8106) (w 0x5b25b0c4a7095e 0x1e740b64b63902a 0x2d96247810a8f3b 0x5b25b3c1a903b9))) (q (q (w 0x6a40b64b698e9e 0x2db63da816c96d7 0x2dbe0bf808b04a1 0x22ce2aa86db1165) (w 0x3a43ac8750b15 0x12dc2724b7185fe 0x2dd625b84e096e7 0x76a5bbc22b0525)) (q (w 0x13925bcc19d0332 0xeb41c84b7b85e2 0x7840d586b496fb 0x2e06291850c96ff) (w 0x25d414b4b838356 0x88c5bb4b858352 0x1114223873a96ef 0x2e26048810c970f)))) (q (q (q (w 0x1fda5c5c17f04a1 0x2e1e5c3872b08a2 0x2c225c6c5690b75 0xd2c294467b8cf6) (w 0x2e3e0d785128697 0x11ea51ec55d1479 0x1ac223dc2e305ca 0x11ec4d546b1970e)) (q (w 0x26ae0d78b7888f7 0xd2e2dd834b0b79 0x77a216c42d16f9 0x5dc0ef4b878306) (w 0x7cc0bb81d89723 0xdd41bb82ee82ef 0xdd65a4824e83b3 0x16742cf831b1451))) (q (q (w 0x72c0e881da9453 0x2e5600d80a89727 0x1d225cbc5310ea5 0xc4c4354b99888a) (w 0x13cc2704b9b8636 0x1b161f386c4973b 0x12dc5cfc2ff14d5 0x2e8e21f85be9743)) (q (w 0x2e96240837306b1 0x170e53682c10b85 0x3a5d3c31909f1 0x1c3a5d4c08f02fe) (w 0x20125d5c3e107ce 0x2eb65d5871d07c6 0x2ebe3ea83ed0e15 0x15461148551041d))))) (q (q (q (q (w 0x2eb65d68baf0fc5 0x1c5a5d8c2290495 0x200a5d9c7ff07c6 0x92a5dac71b07c6) (w 0x2c0c2a54bb7841e 0x77a581c3831612 0x2afa5dcc19f0336 0x10542cd4abf8222)) (q (w 0xb9c26682ed0992 0x18b6316867085cf 0x227c37381370e95 0xa8409788de8ce3) (w 0xb8c1748414913f 0x19360e8864c91bf 0x24f223cc67108f1 0x2eac5d74671891e))) (q (q (w 0x2e362e48b8c9757 0x2a52502c48b1409 0x122c3174a95891e 0xd5624583548c5f) (w 0x27ba25ac48b0969 0x2545c549ef810e 0x2b7e2458ade975f 0x2c8a588c48b1621)) (q (w 0x5644434b238916 0x19b6176866c82b3 0x19ba443c4c515d5 0x122c45f466f85b2) (w 0x28a64998a28917f 0x28920b4c1690b85 0x130428b45c38902 0x28962478af48a2f)))) (q (q (q (w 0x2612188c4870621 0x11f422d49858b92 0xffe1ff8ade88b7 0xf2a336c5c90cd9) (w 0x121c19243c98792 0x4fe09a813e864b 0xea1e5c48b16b9 0x15522f9c0010be6)) (q (w 0x2a5a2bfc6db0afe 0xcac5d24adf82fe 0xc46195831095d7 0x2bd628381cb0361) (w 0x13e2094c1290e4d 0x171a18ac4e1062a 0x1b5456344898912 0x2ba60bf8ae896bb))) (q (q (w 0x14ae286828f0a55 0x1f525ddc5cd0f61 0x200c5dec7e71612 0x1f842af87e4977f) (w 0x2f0e23e84389783 0x1512459c2091165 0x131c0b64bc58706 0x2f26101816c978f)) (q (w 0x2f2e39b844b0fe5 0xa5a325c61d0c95 0x1e45844bcd819e 0x2f46243843c979f) (w 0xa4a5e9c3670935 0x2c1274bd58412 0x8245048a8e97af 0x2a3e0f386669413)))))) (q (q (q (q (q (w 0xd5a5ecc3e71611 0x5fc0f04bdb85f2 0x14ac0e8850c97bb 0x2f860c0824a97bf) (w 0x28f62108a3d0b5d 0x2f1a5f1c1fb0475 0x5b25f2c26d04e2 0x2cc3954be78e26)) (q (w 0x2fae2b4859c97d3 0x76a5f4c0bf17d1 0x1c2a5f6c16f034a 0x3d25f7c08300ee) (w 0x2fc3904bf1806a 0x2d43924bf3816e 0x1c0c03c877a97eb 0x4743784bf797de))) (q (q (w 0x1fec0b64bf98232 0x2ff6041823c97f7 0x29ea5ffc0b3157d 0x6b45c04a7b840e) (w 0x22cc2c889f0835b 0x96408d82ce8b23 0xa2401481a69167 0x14b440049f1850e)) (q (w 0x1a1c5344b818ffe 0x3006247874a94d3 0x2a625a3c383168d 0x13242cd4a998aba) (w 0x11c44eb44cd899a 0x1c5408d87509807 0x301e1048556980b 0x108a461c1411185)))) (q (q (q (w 0x121c5644b0f961e 0x16340c889509593 0x1a6c32c886305a6 0x4fc24c829f0d42) (w 0x12742ff869a9813 0x11540348335013e 0x5442e886930bee 0x2cc05d80b9017e)) (q (w 0x1fdc52c83c30736 0x1e4604843f0b8a 0x2fc3f487c50eca 0x1a4e08d80b90176) (w 0xf0c1c381510ce9 0x2c34167864f0cee 0x3024349844d0546 0x1fa405d80b90236))) (q (q (w 0x1e405f87650f8a 0x8842ff809e870f 0xa7412f88ef0ca6 0x1f4c3f38079070e) (w 0x2645d5811b017e 0x1c447a8250870f 0x664423841701f2 0xa7412f82810c9e)) (q (w 0x26413e811b0426 0xc2c03480a284fb 0x177c2e886670bee 0x3ec145849d004a) (w 0x211c20b85ff119a 0x195c22384430882 0xb3c09f864f0ca6 0x217a051c0730236))))) (q (q (q (q (w 0x163c1408309030e 0x11042de855d045e 0x126424e843f0886 0x194c32b8863119a) (w 0x4fe2c082530b8a 0x175c2f881e90075 0x1cc01385d10baa 0x235c07c80fb1456)) (q (w 0x126435086970c2e 0x6640ef403b8236 0x10fc2de822f0502 0x4fc16981e30076) (w 0xa6c151829f0fca 0x2642c082530b8a 0x1d8c3eb87c30236 0x4fe42380f88077))) (q (q (w 0xec16780a31095 0x1f5c3b187d50fa6 0x2645d5811b0f86 0x1604129838704fa) (w 0x1d9c1b188728077 0x17bc30e82e10022 0xa8414f80690bf2 0xea4187805f05b6)) (q (w 0xb3c16984c10322 0x162c050809f0786 0x17fc47d864f0b1a 0x26fc308884710c6) (w 0xe1c13e803b00f2 0x2642c082531756 0x2fdc52540118236 0x14b43ef403b8ef6)))) (q (q (q (w 0x28e55787dd00bf 0x1f543f18bad1671 0x21c08141918e16 0x9f624781088207) (w 0x6bc140cbdf03b9 0x48c43b874686c7 0x4d438585c5021e 0x163e29787de870f)) (q (w 0x199a2eaca490e51 0x14aa226c44f089a 0x17543a345ef834a 0x17560878123025e) (w 0x6142f8c08b049d 0x19d62a08bb68c3b 0xfba349cb491651 0xcec332409b8136))) (q (q (w 0x127424d83e907d6 0x56c0a943ef8a6a 0x18dc0fd823913e2 0x12cc5cf415b882e) (w 0xc524f8c58f0fb6 0x2a5218ac4e11772 0x2e7c3ed4b0d818a 0x14b43ee4b398a5e)) (q (w 0x2f7e0d586329773 0xa6c0ae815b0ac9 0x10fc19d85c10a3e 0x1ab4360855d074a) (w 0x162424d86270c56 0x14bc299853507de 0xc8451543a58a2a 0x29860648a609813))))))) (q (q (q (q (q (q (w 0x169c440837b0a89 0x234424d87d3087e 0x195c46689f10a6a 0x1c407c45a7954e) (w 0x2c40638a970e8e 0x1f4c394832b0872 0x16c421f844508a2 0x2a9c32886d90b4e)) (q (w 0x211c2e287950546 0x6041c387e10dc2 0x16b2605c52f0fb6 0x194c36c88631486) (w 0x92c12982cd0ca2 0x1f8c5e0854703ee 0xa8c60587d50b9a 0x60437089f10fca))) (q (q (w 0x1e543f0852f0fb6 0x9ac1378bc69487 0x6ec14381f70496 0x147a605c1b3053e) (w 0xfbc24d86ad0676 0x94c30e43ef8a6a 0x1964606c2d30a3f 0x64460583ef0d42)) (q (w 0x1e543eb87c30a6a 0x1f541c387e3111e 0x1f7429787db0302 0x14fc2738afc87df) (w 0xd62605c6550bca 0x17141af892b0a12 0x6446058c0c981f 0x1f541c383ef181e)))) (q (q (q (w 0x290c2d285cb0b92 0x1f6c25b8181111e 0x6463ee84170a5e 0x16b42c4839b0a2d) (w 0x111444087d287df 0x194436c85b1087e 0x1f541c385a7154e 0xdec5e087e30b9a)) (q (w 0xa8c0fd854b0a8e 0x145e3f287e113e2 0x11443e98a610e51 0x169e2e2843f088a) (w 0x223a521c5c5128d 0x14bc3ed8a618306 0x1eb428b87951817 0x1f6c25b877b0dc2))) (q (q (w 0x14fa28bcb390a5e 0xa3229fc49d0b06 0x30360f08583834a 0x177c1f680850176) (w 0x14e4333858d0bf6 0x158429f836106ca 0x152c2a3816f00c6 0x7ec5f18239074a)) (q (w 0x27c43b187d70f86 0x169437084170c6e 0x17243f185cb0faa 0xaec15b8632810b) (w 0x5e445781f70526 0x1e540d7888f02de 0x218c2f288cd010a 0xb4c32986550cae))))) (q (q (q (q (w 0x1f543f18907070e 0x1f8428b85cb0b92 0x18dc29787db096e 0x2ce40c8877b0fba) (w 0x2f0457040858f5a 0xfbc2d741918fc2 0x194432986d910c6 0x7e4149829b059a)) (q (w 0x2f042a2854703ee 0x27c43b187c30fc2 0x14b404241f98fca 0x14bc30e87da810b) (w 0xe9648382670e16 0x22c412985cd0fc6 0x1f94042864f0f5a 0xfbc1c387d487df))) (q (q (w 0x21432787ad154e 0xbfc52143ef8fca 0x17142ea85a70936 0x223a28bc52f0fb6) (w 0x26c11d453f8302 0x16ac0fb8683073e 0x13ac31f82930bc2 0xaac15784ed0a66)) (q (w 0x16242c586bd0536 0x241c0fc82cd05a6 0x1f8c5e0853f0ef6 0x6bc28b87d50b9a) (w 0x1f5c29787db096e 0x193c59c87ad0ec6 0x21436b86c70d2e 0x1f741f787950fca)))) (q (q (q (w 0xb4c12983a48137 0x21432787ad070e 0x17243f185cb0faa 0x1f6a042c52d0136) (w 0x2140f1852f170e 0x175c3128152810b 0x54e0d5891c8137 0x15fa0fcc4450935)) (q (w 0x60c35a42cd82ce 0xe960bf81de870f 0x1f7a1b4c1e906d1 0x70452d4085810a) (w 0x16c41cc8331060e 0x1b5c210849b0932 0x191c20b868b119a 0x2fc130828b161e))) (q (q (w 0xfbe09182a3088a 0x1f54276c085123d 0x15860428a2e8a2f 0x1f4a2d3c87f0aa9) (w 0x169c1f785618ac2 0x6943d687d70f86 0x14f43ef45a78fba 0x167c2eac3d910f6)) (q (w 0x48c45d82d1120e 0x193c32388cd010a 0x1eb41518287082e 0x17ee48f87d48bcb) (w 0x1f4a312c40f0b3d 0x5441454655945e 0xfac327844d082e 0x241c47782cf1282)))))) (q (q (q (q (q (w 0x1d8c3eb87c30fc6 0x1a0e3d681230546 0x12dc477c1791739 0x195429783ee93e3) (w 0x69404287d70f86 0x15b431989f10fb6 0x1eb42d3855d0d06 0xfbe3ee81ab034a)) (q (w 0x14dc227861b0d55 0x15742d685af0382 0x193c36b85e505a2 0x105c129825704aa) (w 0x1f840fd82871176 0x1d8c3eb812307de 0x6943d682a30ef6 0x1f6a1f7c7470a2e))) (q (q (w 0x17c1f745a78b1e 0x2fc4f143ef8f2a 0x1796190832b0fa6 0x1f7c43f82cd0a55) (w 0xc9c28742cd8b4a 0x1b6c54d82ee8c37 0xb342d384b7051e 0x1a9a147c7dd0fb2)) (q (w 0xa240c882f302a2 0x1d8c3e184170dc2 0x1f840fd82a30b4a 0xcec29b8a5a8323) (w 0x16b40e0839f061a 0x22c42c585890c92 0x64432786c70dae 0x1f0c3f189071782)))) (q (q (q (w 0x1eb415185a50fae 0x56a0c8c77b0fc2 0xa42ed86270c56 0x105c5f1828900fa) (w 0x22ec167864f0c6e 0x17ec0fd82a30246 0x1f8404287630f86 0x2f420adc5a7099e)) (q (w 0x144c3e984b3168a 0xa242f280b1017e 0x70620b88d70dc2 0x14dc43d8a990b59) (w 0x1a5c36b82d10a7a 0x48c3ef81c10c9e 0x94c2fd82a3010a 0x169c267819102b6))) (q (q (w 0x7ec3ee87ad010a 0x12ba0adc77b0fc2 0x1d1a0c8c48106e6 0x6420adc28f02b6) (w 0x11b40ec41c19392 0x1ca2147c4af0956 0x56a166c6ed0382 0x17e3ca83ef00be)) (q (w 0x47c08a82cd0fa9 0x2143ec810f0246 0x225a0adc11b0e16 0x2c448c42cd810a) (w 0x176e04285c687df 0x17962ad86db0721 0x28f202fc2cd00bd 0xc922fdc6d91242))))) (q (q (q (q (w 0x13f44f4432586d6 0x16c403e80270662 0x215443789e30936 0x179c34588cd0dae) (w 0x2fc1448647082e 0xd9c0fc4627888a 0x18ae05f856083f3 0xb4432784170512)) (q (w 0x195612c823a8c93 0x48c0ad84810fa9 0x1d8c31385608d07 0xa8c02f81f70ef6) (w 0x17e28b87950f5a 0x2fdc12c88f31165 0x22ba28bc77b0e16 0x1a0c3d6456182de))) (q (q (w 0x275a02fc74700be 0xb3402f462786d6 0x164183865c80bf 0x16bc19c801d0752) (w 0x3ec07c84990936 0x233436b80d901ae 0x191c20b86090bce 0xaa405984510512)) (q (w 0x2fc222863a80b3 0x1f745ba87da81af 0x65c3ef852d0a5e 0xb0431946ab833e) (w 0x105c5ab487f857e 0x28e04280a29163 0x1f743ed852302a5 0x54e3ef852d0a5e)))) (q (q (q (w 0x14bc3ed817903bd 0x12dc2f248f38fbe 0x14bc3ee87db145e 0x272604287df0a5a) (w 0x1f944f4c6ab10fd 0x15a44aa87e2947b 0x11a451e85bd0aba 0x211c43188550fa6)) (q (w 0x1f54169864f0ca6 0x78c12c87e5010a 0x15c43558632947b 0x27a451b85bd03a2) (w 0x1f940428a3d08e6 0x211c55f49e98ef6 0xa8405982cb0c9e 0x1d1c0f189e90e52))) (q (q (w 0x169a165c77b04b2 0x2c6431945a782f2 0x1aac4f4c08510fe 0x129e47684a68d57) (w 0x1f840fd86490f59 0x19263a381e30ef6 0x16f21cec39d0acd 0xa6c3f28567810a)) (q (w 0x134c0c5809a946f 0x1f8c4838589115e 0x1f840fd87630fae 0x1eb414e829f0ef6) (w 0x14b455787dc8137 0x13840cf87df0c66 0x2140b784d70fb6 0x9407d418b8966)))))))) (q (q (q (q (q (q (q (w 0x1f40ac80bb051a 0x8e411f825702b3 0x151c04d85750316 0x1b844318a370aba) (w 0x194c4238637082e 0x1f840fd87e50c9e 0x1eb414e829f0ef6 0x62c0ac823e89a7)) (q (w 0x18dc20b86e10a8e 0x5663f081fb108e 0x168c37683d9135d 0x2140cf81f30fbe) (w 0x1a5c05186330faa 0x159c2ae857502b2 0xb4c129890704ae 0x78c3f2877b09a6))) (q (q (w 0x1eb414e829f0536 0x62e0a388e482b3 0x1d1c3f287d902b2 0x18ac45844d38c92) (w 0x16f4479887e8c57 0x2c043194649810a 0x21ec55783d910ff 0x14bc29e87dd0fb6)) (q (w 0x15d43ef80850a5a 0xb3c16889070c92 0x1e54315864f0d2e 0x18ae3d6805f0fca) (w 0x1f64315818b0fa9 0x2a8a0c5c05f0fca 0x14bc3ee87db1536 0x12cc2b987df0a5a)))) (q (q (q (w 0x159c2ae85470136 0x194c31b86e110c6 0x1f9404287d90c9e 0x1dec3f081fb00be) (w 0x17aa04dc29b0f2a 0x162435386c705e6 0x241c169853b03ce 0x1eb43b187d70fc6)) (q (w 0x21fa2b9c52f0a5a 0x14842b98a9f0aea 0x14b429787dd0fb6 0x2143ec80a30fbe) (w 0x1f840fd805f0fca 0x16fc2ae87950ef6 0x1f94042809b0ace 0x62c14e829b00be))) (q (q (w 0x1e5426987950f5a 0x26e4e4874700be 0x1f522b3c9df0f59 0x214312859f0baa) (w 0x71c0e585be8ae7 0x2142b985750c66 0x1f940ef85a703ba 0xb44129890700be)) (q (w 0x193c2b388cd059e 0x7ec1448647082e 0xa84059877b0fc2 0x159e3ca87ad0e52) (w 0x26e4e487470136 0x1ca426980a30d55 0x193c20b82890166 0x1eb43f281e305a2))))) (q (q (q (q (w 0x15a42b944d38e8e 0xb3c1688253120e 0x191c20b88cd0c9e 0x1ca42b380b30512) (w 0x1f943ca84d30316 0x7dc3a387ad00be 0x23cc4f4418b8136 0x1544579415382a6)) (q (w 0xa6c10885bd0a9e 0x1f94042809b0316 0x27243f0409b80be 0x1dec3ca81f703f6) (w 0x84628b87468317 0x134e059869f17fd 0x19a421b855d1519 0x2fc35b87d308fa))) (q (q (w 0x2f8c01d86390162 0x1f9416587e102b2 0x1c2c12c874717ee 0xa84394829b0ef6) (w 0x1f920acc7ad0422 0x844150872902a6 0x62c04d81590f5a 0x14a20a9c79500be)) (q (w 0x10ec1a081dd0a0e 0x1f4c051803b0162 0x1f9431e85e710aa 0x15742a4837b00be) (w 0x2fdc5f186390d6e 0x10da01dc7950ef6 0xec2df40a388fa 0x5640a987e10b7a)))) (q (q (q (w 0x84414d82a10e52 0x21404d870b04b2 0x17c3f2877b0f2a 0xee0c587470f5a) (w 0x26e1cc83310cb9 0x126424d807d004e 0x21544378a2b0842 0x191c2f3868b119a)) (q (w 0xc0c3ea80bf0512 0x11a453684730fa6 0x1d8c3ec87d70f86 0x252a0a9c43f0e8e) (w 0x742e841598166 0x2cc4ee80fb00fa 0x179c06c81bf0bae 0x95414486470c12))) (q (q (w 0x1f0c16882cf04ae 0x1eb43bd87630fae 0x1ca40ac80b3087e 0x763a3877b02a6) (w 0x126c03e80250135 0xa3451584210932 0x235c46680f901f6 0x193c32b8847082e)) (q (w 0x236c515409b817e 0x17440128027051a 0x2fc07c80fb00fa 0x12641c083f082a7) (w 0x211c49086970842 0x188c3f081530c1e 0x10442eb815f0cc6 0x94c483825b04ae)))))) (q (q (q (q (q (w 0x2143b187d70f86 0x2fc18180990ef6 0x7ac3ef41598f5a 0x1f5c3e181530bae) (w 0x19cc1b441538ec6 0x199c30f815f03ce 0x126c1cc83310cca 0x1a5c51584210932)) (q (w 0x54c30788471242 0x2fc04d815905a6 0x11cc3e983030faa 0xa74394846914da) (w 0x1f0c00e829f0542 0x1dec3b187d90fae 0x7621f87470f5a 0x126414f839905bd))) (q (q (w 0xb4c1988421046e 0x178c34b88b304be 0x211c04d863b1242 0x21544e1860f0c22) (w 0x1f4c18187d5017e 0x1f0c2348a6d08e6 0x10fc3b187d90fae 0xa84269409b84b2)) (q (w 0x1c2c5fb809b0e52 0x1e540c5803b003a 0x1eb402f87e50ef6 0x1eb43a386830e8e) (w 0xee0438b64803b 0x7202fc0b10b05 0x101c0ec401d859a 0x16f204dc4ab095a)))) (q (q (q (w 0x105c4bd41538ad2 0x27bc37641598c9e 0x123c09a81370e16 0x1f603e85d082bf) (w 0x11c44768405095d 0x11c4202418b88da 0x152a0dfc4ad095e 0x1b0c1798547073a)) (q (w 0x7ae2eb85e10c42 0x12aa108cbf70e8d 0x2fc2fd423791ce 0x69413042cb888a) (w 0x60449581df03c6 0x23d416542cd8fb6 0x163c16642cb817e 0x1e5424387d3017e))) (q (q (w 0x1f542ed8123003a 0xb3444b8746859b 0x18ca166c7e5010a 0x143a16fc26d04e2) (w 0x21521b4c1c503a2 0x28bc59487d300e2 0x1e54042852f0fb6 0xb343d64381803a)) (q (w 0x9ac5ef81e0859b 0x28bc0c080110e16 0x1e540ce852f0fb6 0xe66042801d0b8e) (w 0xe641cec48f0e8d 0x18ca1ccc0850b8e 0x1c2c0d5826b04de 0x28bc0c0801103b6))))) (q (q (q (q (w 0x1e54042852f0fb6 0x171c3f18399003a 0x2142e3839d010a 0x463ef87ad1772) (w 0x190c14681a51255 0x7dc1c080bf0c1e 0x28bc5f087470fa6 0x21429787db091e)) (q (w 0x2142e3801d0f2a 0x463ef8011010b 0xe0629189751719 0x14341c0892b0975) (w 0x7416f85230356 0x2fac18d8aca85bf 0xb7c04243818c46 0xb343ef80111772))) (q (q (w 0x16341d085648023 0x57c3a340858b12 0x1eb43ea80110246 0x8ac125401189da) (w 0x117c4da415f844a 0xb7e0ba8bb6859b 0x207a04dc14b0135 0xb3a1ccc5b31052)) (q (w 0x96c391439d84b6 0xfc631a82008743 0x101e41d84450fe9 0x1b1c16785a90b15) (w 0xad415c8a26886f 0x134e1c185488877 0x1cd20bbc1af02ed 0xa62276c7330a5a)))) (q (q (q (w 0x1eba163c295058e 0x18140614517890e 0x14bc39a40018002 0x301a294c7310187) (w 0x14c4416454786f6 0x10c18580128a93 0xb6c1e340138082 0x5bc0ef404185ae)) (q (w 0x1941f8404383c6 0x14b43f8406582ae 0x95c0f482d287e3 0x1d545d0887c83d3) (w 0x240c50745519252 0x192c15945658106 0x159e22285ae8567 0x126a292c5250a1d))) (q (q (w 0x5bc44745738a7a 0x163e29687ba8b07 0x14b43ff45a78f72 0x175605a89bc8b53) (w 0x10522edc4f309c5 0x167c2ce83b30636 0x1816222867a8bd7 0x6a430fc1f103b9)) (q (w 0x255c5a087028c4b 0x255c4c187068c57 0x2fdc03d86fe8c67 0x5d40ef4635877a) (w 0x9d42cf464983e6 0x198e2e2864b8aea 0x186a339c569158d 0x111c4dd461b8a42))))))) (q (q (q (q (q (q (w 0x33c14a46838da6 0xaec15b8bfa8d3f 0x1aae12d88328d4f 0x5b2369c2f115d9) (w 0x1d8e126826f04d6 0x1d6a2eac4470ba9 0xad453a477b9732 0x1d8e5e487628fb3)) (q (w 0x2a0240fc2530b45 0x161a43fc3e104b6 0x1eea2c3c4c50982 0x22c634b8897935e) (w 0x23963e980830ef9 0x16ac2d7833714b9 0x22c0c28b70866f 0x2fc3ba48f3802a))) (q (q (w 0x240e03580a691eb 0x171423b85270b7d 0x66c5db45278582 0x241e2e285a30c46) (w 0x2e324a5c26f1565 0x2aa160c5230582 0x123c3a4495780d6 0x4dc3724983890e)) (q (w 0x14145ae49b5825e 0x26ee2e285bb0b7a 0x26f613a856d0b3d 0x272612d83e10b19) (w 0x2ba1d0c3a10e71 0xf8447549df80da 0x102403680aa93d3 0x7ec1c1854a945f)))) (q (q (q (w 0x1d943e2885e946f 0x1f3442f4a3d8fd2 0x1fba42fc76d101e 0x1552521c82f088a) (w 0x82c2aa48b5916a 0x29d60b78b7a94bb 0x1c9a540c4290b7d 0x7140b64a8d822e)) (q (w 0x89411885549533 0x2a8e08b89dc8463 0xd2a341c1170d05 0x2ace2e281670ae2) (w 0x1c1a565c5eb0b79 0x1bfa570c123023a 0x2eda576c123026a 0x17140be84f317d6))) (q (q (w 0x2c3e408816c95e7 0x134a3f5c7eb02d9 0x72c53c44d38aba 0xcb45ed4a79969a) (w 0x1c7c1f187e49633 0x48409986fe8fcb 0x1b9c08e86e28243 0xf8c38a41218242)) (q (w 0x3c41dc806e9673 0x13d420a406f81d6 0x3c65f5862313e6 0x1fda1dcc3211385) (w 0x1ce227ac7a9017e 0x1dc440b883b00b2 0xd6a5a0c7a70fa2 0x2c6c1a54b45974e))))) (q (q (q (q (w 0x2c6e2b48a288697 0x2d364ee88550e55 0x5f45abc19f09c1 0x1c641f187de96bb) (w 0x2e665d987dc96e3 0x2e7638283e30f29 0x2e8637e83e30e51 0x42a5dbc4f10829)) (q (w 0x17245f54bc1811e 0x54e2e481529793 0x18d2311c5c90c45 0x121c4b04635846a) (w 0x2f6e247835a92c3 0xe02461c4831185 0x130c52d43818b92 0x6fe2e681be94b7))) (q (q (w 0x241a0e0c1450381 0x9c4579490784e2 0x16608b805895e7 0x86a0c5c4810315) (w 0x1234464421b8b0e 0x241e0b189069193 0x2c6a579c16315e5 0x17340c54b1b8b92)) (q (w 0x45e08b85d48317 0x5b22eac12f139d 0x2dc2bd41cb8396 0x273e03c89dc8af7) (w 0x1f0a5efc08f16c9 0x2dc3f640418082 0xf843cc4beb8e62 0x14c441347958f2a)))) (q (q (q (w 0x14c44114c0f905e 0x14c43cf4c119056 0x14c43994c138f42 0x14c43f74c158e62) (w 0x2d044024c178fda 0xb7e0b182de9683 0xaa460cc0b30511 0x6c60d881da9837)) (q (w 0x20cc3ef83e11001 0x307e3ca87a6983b 0x30865f98be90e91 0x1b3630884d10d99) (w 0x308e5708aed0e85 0x1c12099c1330dd5 0x159a612c791026a 0x19ea462c445118a))) (q (q (w 0x4cc3834c27888e 0x2a3654687428267 0x2b8a614c38b0aad 0x1a8434d865910c6) (w 0x14f429c886495c7 0x94c432cae3093a 0x4bc091872095c7 0x48c3a84a8d951a)) (q (w 0xda40fa4c2b8f6e 0x3ca617c977185b 0x14c43dc4c31844e 0xa8c4624c338f6e) (w 0x125e1148496986b 0x11443934c37841e 0x2e5c3a84c398f82 0x30ee0a78bf0972f)))))) (q (q (q (q (q (w 0x30f609b81350dc5 0x1baa61fc12316d9 0x4b64da8727025a 0x26d63a781230f69) (w 0x191c16788790511 0x256459648798cae 0x19a606d866892b3 0x2daa620c17f0d69)) (q (w 0x310e0ef81e1033a 0x19aa2b7c56f1851 0xdae1b588ed0716 0x16b21c4c38911d9) (w 0x2c44bd45ad927e 0x84631a82108cd7 0x1b9231ac12b0dc5 0x1bf249fc1270262))) (q (q (w 0x73c01b46358c6a 0x2a420e7c05100aa 0x20441774a9185fa 0x31161a3850a9853) (w 0x18d21f8c3f10fdd 0x18cc3bb4635927e 0x1c5c29687188c67 0x47c08a86e48fdf)) (q (w 0x311e05f8420927f 0x1d2a343c8550d0e 0x486090870f17f2 0x2fe63ff81230f71) (w 0x31263a481230f5d 0x2a9a625cbf90ea5 0x4443a14c4d8cb2 0x1bf2627c7270e0e)))) (q (q (q (w 0x2cac3d74c518236 0x22cc03b884a9657 0x1c3c09886f098a7 0x31243f34c3d987a) (w 0x31560f686f29893 0x29424d2c4cd1349 0x190c1654a51891a 0x48c5068a2a8597)) (q (w 0x314608a8c50941b 0x315e1bb814b095d 0x131e26384c913f5 0x1ec439681150e95) (w 0x23e407c49fb951a 0x216361808491f3 0x1b0e1508a4713b9 0x4ce61e81330f61))) (q (q (w 0x1eea523cbf30511 0x18ac169454d8a9a 0x1bfc0938720951b 0x1e8261ecc4f18a2) (w 0x81c5b547a19142 0x176a450c297052a 0xc0453545db82f2 0x29ae0cf81da8603)) (q (w 0xdde1bb8143095d 0x2dae390812b0dcd 0x1d62359c6b305a5 0x1cfa627c8050246) (w 0xe02628c77f0246 0x24fc5b54381833a 0x2d065a08758927f 0x94412981f71299))))) (q (q (q (q (w 0x3e24a6c1811652 0x84439f4b6b8c2e 0x4f4393421197ee 0x2f5e0068bd698b3) (w 0x1cc262dc8fd078d 0x1c543cf87510d02 0x2c8646d8b208d03 0x2fd607c885517e9)) (q (w 0x192a5e6c1af1799 0x78c349464b8b92 0xb441678c5d84a6 0x318613185e098bf) (w 0x318e1368bb10b3d 0x2c9a632c1230f79 0xb7a593c48b012a 0x19c32e4c67833a))) (q (q (w 0x16c32e40678736 0x122c54243a7874e 0x2a1624387f28cbb 0x1cc04f805b01f1) (w 0x4dc4f786f880b7 0x48c3ab81350e36 0x38c0284c698f7a 0x31ae02380f481c7)) (q (w 0x1d5a461c36f1185 0x31b637c811f0076 0x21da637c7bd021e 0x14bc4114c71821e) (w 0x2054456835b05ee 0x70424f8c691006 0x31c43ab81150e6e 0x200c40a8c6f0f7a)))) (q (q (q (w 0x20aa24fc83118d2 0x275c418852d064e 0x1d5a1a7c34f102a 0xcc39b811513de) (w 0x200c40a89d70f7a 0x12a44eb834f18d2 0x200c40a849f021e 0xd041ac434f98d2)) (q (w 0x127c25489d7069e 0x31a44018815021e 0x31b4634880306e6 0x19c21a0c7bd021e) (w 0x20c4297882306e6 0x46c3ab81310df2 0x200c3de83410e36 0xddc456434198d2))) (q (q (w 0x9ac5b1434f8956 0x19c62e5899a893f 0x266e18b83131365 0x2ed41f08663106d) (w 0x1ef24d9c80307b2 0x3e4423869710f6 0xda40e68a8090f7 0x2f02540c5c50a46)) (q (w 0x5fc4474c69821e 0x26064c0891e98db 0x1eba637c6770785 0x1ae41ae4c719612) (w 0x157c48089a08d73 0x112c62c4bd997b2 0x1efa62cc4450f62 0x2eee1f383e31776)))))))))) (q (q (q (w 0x1ae22a3c55d0a8d 0x29d41e34c73801a 0x29d62f188fb047e 0x2d2e1bd83831695) (w 0x16f263ac3830849 0x15d42cf8c778456 0x1c1c03d877698f3 0x70c0dd828a98f7)) (q (w 0x18ce31586328377 0x31f623981490955 0x8de0a18377046d 0x31fe239813d0955) (w 0x32063fe85310ffd 0x1ec43cc86af0e59 0x2d345fa87969907 0x123c2ee835c969b))) (w 0x2fd65bb859e8bbb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367541195838472202),(8,14362820694),(9,5517469059042582755128629304344588),(14,117660227911766),(29,10738720921),(30,141299459285046),(32,188030850195478),(33,401447),(44,2535548817783202240660741470543901),(45,708186330525489717430808944659),(47,1414224301640867890),(48,156547503123621811077211596800598703620128),(50,34456821090472030252523530),(51,2028471242300489109524074929020938),(55,56826155070416369027842188),(62,117570471175457090184601610),(66,1010272715659251607974130942004),(77,77379665184065855450980497),(81,1013430877135978650),(97,10469826588),(107,309514329630138465305336471574),(113,66800826099905187521110152),(119,66498447071048940483936400),(120,42540427931314621952137295499015561368),(129,87971601793177),(139,3579078226246335963158),(144,1008893188151312417),(148,702614872478982169),(150,85771571437601),(153,123155504037921),(159,1860004240370647062),(168,15089733922307694649371),(169,1139547611231649980),(172,11843327642267988451354),(173,8191318186330660544543),(175,103916131229862),(178,9335174031210683580598),(180,77380587606845629087981725),(185,179227241021511),(187,129205167005841),(197,9187505493132287672477),(200,1153045214161797265),(201,1157564208898793578),(202,11806479223652350337056),(211,1342130966025822218),(214,1139539913509134509),(216,1053944579198648486),(221,1414190210337841178),(223,75264044999740253589995677),(224,77379665184065851223122065),(229,1067478468093370536),(231,7674764356958557446280),(233,10551947455322220896270),(236,1026944424327389329),(243,123616834470152191827386402),(244,11806208971389213605905),(245,4125806661722910743014263376384913609589063714),(247,277328793864097631546246447120),(252,106390084321065885076029457),(255,11289920813158069854226),(256,11289920815357093109778),(264,963870386419859479),(268,212523165492200682788326650029407069528578917757329434),(269,62476231120297846563851675032787419202),(271,517249969341432039186687935647780430217282),(280,133605830926517),(283,633901773084934055631653167249),(284,11437499272096421175334),(303,11806208973589042167833),(304,37781330205425513064038426),(317,136351858475181),(318,10738720922),(319,3449203),(320,138554237534378),(327,633894217187867485655878836369),(345,2515266397298923014271456770277404),(352,9335174031210683146397),(355,9298001285247925452954),(357,1032515439619671655611281924127),(358,77379554490088964238844049),(367,1089973376754573481),(368,14794739153262386675778),(371,9445854487955621200024),(377,194620672491619),(384,15503999191),(392,129207918878874),(394,136354945843366),(399,981870488190722141),(401,1486246156249423882),(402,15101288653),(404,1139539913509396685),(411,517249969260297448407461202620828797698114),(416,133055806062625),(418,68916963058805820916039834),(421,9445872510601138766001),(423,5192861427203010442492959561851025),(425,14564114486),(426,14430109898),(433,138554237534395),(436,129206173704365),(437,8966144564247370801302),(438,119861331804371),(442,101167352119462),(443,77379554490087314501656721),(448,9335174031210347634857),(451,15705366714),(452,8412728727938667274449),(457,133055739773139),(460,1917158),(462,11806461178467179749408),(464,9150404801458388541468),(465,284753715345052498618726211606),(466,1499312),(467,2028471240184721324206693776793610),(474,30908242585300873994083168421199208470),(476,61356379956211997005307926),(484,125358889951443),(485,15302582422),(503,10671538203),(504,15705260122),(506,1121521666105204940),(508,1026944424662982860),(511,1121529362753708233),(512,1026940026482163865),(514,1121521666642092236),(515,9298276025712023183453),(517,134702725243050),(523,3383611),(534,121510397894811),(535,12617969311018801094687),(538,8670969634721743126733),(539,8357145076113027251948350610014240),(541,6973711533059362496566),(550,123315045737123898500644930),(557,1058469622188753101),(560,1139536064883155144),(561,1026942225773822109),(562,76472970805842434749710536),(563,1135036313882042570),(572,123155906691105),(573,633901470742785174533190189212),(578,133605361385687),(580,17181663391),(587,1153060607593193651),(591,73146838206245638688153714),(595,77379665184065855451496660),(602,14430150806),(604,15705358563),(605,16242229475),(606,16242262243),(611,1892581),(614,140754200338648),(617,13651694059681800183858),(622,133056142303399),(623,819708462119526417),(628,86441553801713007995387935),(630,15704752156),(631,13282160193960348811304),(634,9298140900131283918875),(635,128108541313192),(636,136355079848104),(639,14020088509751536091179),(648,77380440032896890051510454),(651,14966014016),(652,309517654212968340240143351840),(653,819684821210177553),(654,13429734148749316948012),(655,127005875183673),(658,1058458625931321514),(659,1139533315029967005),(660,15436316700),(661,1135036313881641130),(671,129208119943351),(675,1094477526070108243),(676,136355146301543),(678,85769423659067),(680,16308748318),(688,11437733493362508881970),(689,13724918087124272185396),(690,26296202859679909463449626),(691,14020088509750865256508),(695,1139544310817661106),(697,12987016787981905567776),(701,29319808829438023770046493),(702,1135041812513849524),(703,9298276039463032750258),(705,15772114983),(707,206716307021912),(711,876608),(712,77682782163752040904728759),(713,129206576586950),(716,75264229494205337832972438),(723,1916992),(724,128657893761120),(726,37783211994006760236449824),(729,1884267),(730,136354877866097),(737,1058471271858864328),(744,1751936541212688394),(745,14899871895),(746,4612122915974116999197),(747,14315123789751604543522),(748,2312442300355490579888528234397714),(749,136904701427881),(750,13557301407),(751,1842008533760098314),(752,15089887040847405711394),(753,3449143),(754,1094498968896454834),(755,3514655),(756,3547451),(757,633900564749405747211666915480),(759,1135036313881641003),(760,101167352037529),(761,2435123350013669924874),(762,3481873),(765,1032515441575152628765896966170),(767,3449113),(768,3514649),(769,3547417),(770,309519770017737215563647942678),(771,3416349),(772,3514653),(773,819740897712545809),(774,2892063),(778,77380440028378443594170535),(779,3547423),(780,14499591230488700059682),(781,139103993176234),(782,127005942538393),(783,11611226257),(784,3187043),(785,1139547611231617208),(786,12550774929),(787,1026944424662933657),(788,262473513392650549699564290058),(789,1116992773347090489),(790,2711851),(791,1761488),(792,3186995),(793,136351656902713),(794,702645114417717281),(795,3383607),(797,29319845686869884500394006),(799,3547447),(800,1418687215110324256),(801,3416379),(804,12282306705),(805,1139547609419391129),(806,130307833077937),(810,11437274089915626496022),(812,3547457),(813,3187015),(814,127008090284182),(815,14647165200672710262850),(816,3318087),(817,9335174020214291865753),(818,14942313105852063088706),(819,15052993570294320398402),(820,76473561115163589048770715),(821,11585253399457786454071),(822,1139547610359202005),(823,32040223946946570214768650),(824,76472860125378542113644701),(825,76473745663672971553325268),(826,6863017558368784269427),(827,3383639),(829,284755528881373903497283764246),(830,3514711),(832,4665414770292824302502204343287850),(833,29319808829440772280672285),(834,2842945),(835,27808651527885493341773846),(837,3514715),(841,127005942538416),(842,3579060201952221806617),(846,37782916796576829731733536),(847,8043627195683594027164),(849,11585118278274758623261),(851,9335061411529963667552),(853,1116954284601581623),(855,11806208973589243494429),(856,1135030266030686301),(857,1441245343609454624),(858,15704998054),(859,3416435),(860,128657760403654),(865,19647221536757595215470614),(866,4464634531228745654297),(868,792356585258758941641344991264),(869,15033229408),(870,10588976090494949449784),(873,127004733939783),(874,133605831188693),(876,3416445),(877,133605831123122),(878,1292583126337929242),(880,3383667),(890,16644882552),(893,3088695),(945,68915671624570731414888598),(957,9298140884736309698590),(970,8265105217604838694970),(974,837768498281513018),(976,15704997946),(1004,1103484725190959258),(1010,9298122867041077305433),(1013,981883686357368922),(1015,15704719384),(1036,129207784284330),(1038,1135006073687965820),(1039,1153058409375531065),(1044,1917031),(1054,12654903332112488210463),(1055,1058439931279917086),(1056,14899822793),(1057,8412715214940023603353),(1058,711647912471961630),(1059,3383583),(1060,2629919),(1061,1445673074652561430),(1062,133606032556210),(1063,9150621011629736509529),(1064,11437373169657520209951),(1065,1117015863091658841),(1066,10551947470165694996502),(1067,5801383230797183359292692140400662),(1068,129207516110993),(1069,2097367),(1070,1292568830941724704),(1071,33853022344527157685223464),(1072,102816283074587),(1073,3449209),(1074,36574175444400737622622240),(1075,129208120074438),(1076,15436873824),(1077,1094503917638443206),(1078,15436562490),(1079,10551947470165694996494),(1080,126458870505568),(1081,29319698112917294823981078),(1082,36574286124867380446691360),(1083,122056529404057),(1084,1059731987518848873676346228762),(1085,4908625403732359422215206635520022),(1086,126454441320478),(1087,299610809352780439751368302624),(1088,129207382008018),(1089,8486484160886587252763),(1090,129205234262170),(1091,297140974714950986839901093940),(1092,128657491845321),(1093,1630378),(1094,1157550463124144326),(1095,15772115110),(1096,122059549663430),(1097,125358554357905),(1098,1884224),(1099,12986944725438186127377),(1100,12349530262),(1101,12349530265),(1102,1040440377856114857),(1103,29319845686888028321480733),(1104,8966144543904526303386),(1105,871575682010008341325995057232),(1106,15571148998),(1107,123709957914769),(1108,141302345285777),(1109,9445872510600199184541),(1110,1026944424931295389),(1111,11437526296992653131814),(1112,15200554014283332321297),(1113,11806208974138932191257),(1114,9003105606937009922230),(1115,1153060609203740843),(1116,2629947),(1117,309514328670813196232205615135),(1118,914316493377454108),(1119,127008895590550),(1120,1139547611231568050),(1121,1153045213155156121),(1122,37783211944481459865616416),(1123,1139513522008596634),(1124,118208238706841),(1125,55314591967526261657600136),(1126,3514721),(1127,2892097),(1128,309514329630138468605683433504),(1129,3121473),(1130,102816485294234),(1131,3383643),(1132,1589821252104241226),(1133,2842939),(1134,2580767),(1135,1008925627905581208),(1136,1139536065151565984),(1137,127008023118026),(1138,8043744286519219970071),(1139,1139536065151606984),(1140,127005875372202),(1141,29319845722916825407553568),(1142,125359426797777),(1143,136904701657257),(1144,1950094376806252576),(1145,127005875183761),(1146,6863008500583537827867),(1147,2810167),(1148,16926990787607296603275286),(1149,3449175),(1150,2810143),(1151,26599578080260235488083990),(1152,3088727),(1153,55617266144289887205113992),(1154,1292563332980850710),(1155,76473745573595479300038825),(1156,127005875388566),(1157,9150593984536427307062),(1158,2892119),(1159,1117015859333111863),(1160,1117015865104793657),(1161,14315123807345938333762),(1162,129205167063206),(1163,127558852821161),(1164,10671571094),(1165,2580791),(1166,1094504467595583658),(1167,2097377),(1168,3416411),(1169,12765664863547799822362),(1170,9445872513350522175704),(1171,1153045214564819104),(1172,15704768542),(1173,15503646890),(1174,1134992872366907451),(1175,8486340029205837258813),(1176,8929061886975671803965),(1177,140754200338616),(1178,1008928376885919888),(1179,129206173802669),(1180,138554371612844),(1181,123159598211216),(1182,15503966416),(1183,711654512695713825),(1184,37783211921949166198521888),(1185,3039543),(1186,14899929290),(1187,14899789905),(1188,102816753819802),(1189,65288746528717261354746001),(1190,571983612040409045366091284506),(1191,77380550735878780488450260),(1192,247607957051759260403119570954),(1193,13872496542212319518776),(1194,13872496542762679066649),(1195,65288783476248604570755222),(1196,160950341171325651746038169617),(1197,6863008486290155315225),(1198,1418702609883824188),(1199,1008875042450677789),(1200,15772377286),(1201,128658296979510),(1202,352295),(1203,819708462119526425),(1204,1153060607592669245),(1205,711635265403674654),(1206,13651108582383788974135),(1207,309519768837001462063827255318),(1208,1400652473420890154),(1209,1153060608667254965),(1210,1548461),(1211,1392809),(1212,1392791),(1213,11585073225236054728730),(1214,1693481561116835896),(1215,1396207697464320022),(1216,123709957914785),(1217,14966013982),(1218,76473745623141674552754376),(1219,999917878962102422),(1220,123709488177302),(1221,1094495120404332698),(1222,127558852731046),(1223,1026944424931451080),(1224,702630265642000443),(1225,1026942225639629000),(1226,99517681959056),(1227,851282596235452572),(1228,12282306713),(1229,129207314882761),(1230,1026942225236975816),(1231,5192920855579188991284660154302664),(1232,13872496542762007986201),(1233,113643639274792352479641625),(1234,9445854496202361077960),(1235,1094477526070509718),(1236,1094477526070542490),(1237,129205167136937),(1238,1153060608667230421),(1239,12987016787981636993041),(1240,309521584070535900715809177632),(1241,626470808155634851416262778967),(1242,125904685375521),(1243,1153058410180837545),(1244,1292581477406097430),(1245,5132053817913958398558749234528427),(1246,9445854495651665453209),(1247,10551929440923711389721),(1248,1094498968359362743),(1249,27808651491856696322809878),(1250,127007620407462),(1251,1292566082363932698),(1252,113643491624268673533354039),(1253,9187491980683735875734),(1254,26296202859679909463449614),(1255,86441406101644783734988825),(1256,1544788004408262688),(1257,29319698144468883111936022),(1258,1414215499172503594),(1259,1026944424662892697),(1260,26599578080272879938953242),(1261,29319698112917294823981070),(1262,10551803340134145040406),(1263,65289853400915678606860424),(1264,14898831435),(1265,12765709902292852490266),(1266,29319845736440270149648410),(1267,35063091961364546388115530),(1268,299610809352780439751368245280),(1269,9445872510600199233717),(1270,139103993348301),(1271,122056462246033),(1272,1121529913650503849),(1273,133605831155925),(1274,1396214294534086678),(1275,16926990841650492131721238),(1276,100616656593046),(1277,123155906789409),(1278,12215115830),(1279,1585381974309830688),(1280,1589839395724034140),(1281,122060287959250),(1282,127008090284242),(1283,75264635318071910108684488),(1284,133603213639863),(1285,12349530290),(1286,240188176272882659873069162527),(1287,10551929453568162258970),(1288,2515308503280075497729613917339700),(1289,824256049930616982),(1290,9445854489055267061929),(1291,1121529913046130869),(1292,2040033),(1293,138555109933278),(1294,15503999142),(1295,134702725243034),(1296,16980386014),(1297,1139547611231781084),(1298,128657491804319),(1299,819754099772031030),(1300,9445854496202360815783),(1301,12765561280205473407007),(1302,122060220399775),(1303,75263491412736369298186390),(1304,1697892797673570336),(1305,36573843362462369485094944),(1306,9335151509363786260680),(1307,111829881506892948957519927),(1308,13960298655),(1309,13557612703),(1310,539769061058762446553242501160),(1311,9445746397716004733073),(1312,18943527341844850648433164718503567378),(1313,9298212975316300472413),(1314,1292583676697788442),(1315,94906506713487256108621874),(1316,999901932352168093),(1317,284744042757759830836367278102),(1318,9445872510600199233693),(1319,1094503917571219669),(1320,127008090284191),(1321,1135036313882026188),(1322,12618009843415447429145),(1323,12617969311018800898073),(1324,6957500395825312273116320831569952),(1325,277331515939597768003812868140),(1326,9003105606937009897652),(1327,13651113095330674655303),(1328,15772475579),(1329,10551929440373620023313),(1330,1026924631305846952),(1331,63144820804757236213408650276050001952),(1332,10588994098295986184221),(1333,128104514527398),(1334,1139536064882999453),(1335,11806353092076122865689),(1336,1878069771875745884),(1337,73148203422957272563351750),(1338,1042415336882693115867868577814),(1339,1558361479949549659),(1340,1094503917571096749),(1341,1139544311555645621),(1342,2515266406971510306941989988876316),(1343,7674768884197953249416),(1344,9335110969819709972653),(1345,824256599686324374),(1346,133055873171546),(1347,1540347076943732806),(1348,936858134638633100),(1349,1860102650487038022),(1350,96723215973969593341706272),(1351,18777373889419200718953653516160606242),(1352,122060287959199),(1353,16980582622),(1354,87421711761553),(1355,1089973376687325334),(1356,1026919682966642856),(1357,136904701657289),(1358,1040453574210543799),(1359,1121521666105114777),(1360,9445872505652397031597),(1361,10551974491763392094230),(1362,11806479192865622130720),(1363,11806479192865622065184),(1364,1139547609687875765),(1365,8929070911221921120426),(1366,9445854495651665469621),(1367,9445872505652396794013),(1368,9445854489604351516841),(1369,9335147004664311414965),(1370,42540346759578081664725561123516235798),(1371,1121529913046163637),(1372,309514329630174497402702397472),(1373,1589821252104175642),(1374,9445872510601340354733),(1375,10551785325185745502233),(1376,1094478076094898330),(1377,1121529911972421813),(1378,6494033124652764766344),(1379,9003105606939157643476),(1380,15772377296),(1381,5192923331459341321992208565862552),(1382,129207314882773),(1383,1090000867968205002),(1384,61816607172050968150277726847409750098),(1385,127005405561001),(1386,134705946779861),(1387,15503966410),(1388,68916963058801972490772634),(1389,103375185313602399407587400),(1390,93696068076206599713513494),(1391,133053390708886),(1392,83569393541151),(1393,55917283778202527154577440),(1394,4543804506496306420908334125318288),(1395,10551929453568162258958),(1396,12349530271),(1397,129207717552273),(1398,711652310518341665),(1399,103916332564659),(1400,19647258443765338347929626),(1401,76473745609628124609700009),(1402,130305752514731),(1403,12987052816778589241376),(1404,14898831431),(1405,15503999159),(1406,15571148983),(1407,1044962120431968425),(1408,9445854489054595588249),(1409,34760233285634986286137366),(1410,1067478470241165512),(1411,14899871945),(1412,12618090910408166268950),(1413,12618090910408166268998),(1414,102815008792721),(1415,98967590600816),(1416,1094495120471548105),(1417,2072801),(1418,9445872513348978311349),(1419,16926990841650492131713038),(1420,1053962173532438729),(1421,9335174031210347692199),(1422,633901471628318969761451409588),(1423,111611974123661),(1424,11621863147636018077725),(1425,15302582431),(1426,1094498968963571890),(1427,14497276087),(1428,127005942538390),(1429,981868288160776225),(1430,11806208973588706598929),(1431,1359921),(1432,57128644878783260614418486),(1433,15704965174),(1434,12214657078),(1435,15436529718),(1436,8486186877131357364311),(1437,127008157278374),(1438,127008761372838),(1439,129207784661162),(1440,5111781306086415294320222111416352),(1441,129205167079578),(1442,1117020815592308904),(1443,111829918476942290041921591),(1444,1441943),(1445,73752739939530917873901651),(1446,86446239720617418101612566),(1447,1026944424931369117),(1448,981834200615673881),(1449,5192861427203010447022950421430432),(1450,14020088505352482938909),(1451,1040455770616176806),(1452,1950155399701684250),(1453,1026942775395508422),(1454,1040455771018895529),(1455,129207784399021),(1456,42540407589477549259031706479166587035),(1457,1089970077414260850),(1458,10738720918),(1459,12550799533),(1460,810742502202261534),(1461,1950076232918056982),(1462,98967590600768),(1463,12282380441),(1464,963853890657984601),(1465,1094503917571063974),(1466,1094503917638443174),(1467,102816753819818),(1468,12416532649),(1469,127008760971335),(1470,121510666354899),(1471,12483666086),(1472,15705309280),(1473,139103993348269),(1474,12550774938),(1475,1892528),(1476,122060220391578),(1477,12282380438),(1478,1139547611231781052),(1479,129207784521915),(1480,1441961),(1481,15906218150),(1482,65289410570967669760229521),(1483,128658296782878),(1484,8634085150470546735193),(1485,1094503917571219657),(1486,7896044216647773003834),(1487,1892578),(1488,7895909108658951888924),(1489,1153060608666992733),(1490,15101149329),(1491,136355079921832),(1492,108863933374600),(1493,1008923974476701785),(1494,1117015867252736089),(1495,14429905074),(1496,1103483076057931942),(1497,8634085116382599127127),(1498,8929233021562488823895),(1499,616564568016516616730908983448),(1500,128657222672470),(1501,1157474038340648985),(1502,846818694760842776950768074774),(1503,846824135148410040490903928854),(1504,122058072916127),(1505,1013430877135913114),(1506,13651113095330339184727),(1507,124806650757288),(1508,1139547611231748280),(1509,8929206002164486258781),(1510,8670951602728899690652),(1511,103367400738063698075312153),(1512,120410617757850),(1513,12987016787981905428497),(1514,1094478076094898346),(1515,13356171447),(1516,309521584070549423609117614102),(1517,13960265887),(1518,1499306),(1519,12282232991),(1520,127005942538418),(1521,11437499272096421175318),(1522,1121521114201645228),(1523,810742502202212376),(1524,981870484633411611),(1525,8486484144393913065499),(1526,11811512359),(1527,963853886832238615),(1528,544755279439118145865691332752),(1529,711654509138894875),(1530,77380440032882043422941354),(1531,963870386016215063),(1532,1053965465220816927),(1533,1008905284121591904),(1534,11437373169657520111647),(1535,10551803352778528759833),(1536,123160268374046),(1537,8412728729038312677529),(1538,8486213926217247629345),(1539,1099011913835569335),(1540,12766061180315008196639),(1541,1058463572726521942),(1542,1414221546419273754),(1543,138554170458236),(1544,133056612319346),(1545,128658297012282),(1546,128658296766492),(1547,128658297274458),(1548,11584825526706189361181),(1549,11585118260681968443421),(1550,1117015867252408409),(1551,9150593984536695742522),(1552,981871590654828571),(1553,86871619936289),(1554,837753100084658209),(1555,284755528844466903997535723542),(1556,116561924391024),(1557,1035914782559707169),(1558,1058456974986117264),(1559,1058456974986133648),(1560,66497856869826268782346380),(1561,15705358400),(1562,309520072249192119219465445408),(1563,9445872509500687597747),(1564,1134992874514653248),(1565,37222846517226809697148522232261279888),(1566,86871888822305),(1567,6641602578036832870431),(1568,15704998071),(1569,1026923531794284710),(1570,1058470171273437386),(1571,12765561280206010277919),(1572,1008926173902356513),(1573,1053965468711075873),(1574,15975443353523980730400),(1575,9150593953745940783137),(1576,8264961087019841667105),(1577,19647258425742143007178777),(1578,8486150854381987700785),(1579,77379554490087314501607569),(1580,5940567732800946135104),(1581,1292580927314640918),(1582,127005874397233),(1583,11806956639297712128032),(1584,1012665177679264893948108488729),(1585,9445854480806043885734),(1586,1089933788496273439),(1587,1089973376687415465),(1588,122058072907809),(1589,544756790596415182150296567953),(1590,15772115127),(1591,1860035030454779926),(1592,103371200875429273300107286),(1593,128657760403623),(1594,12765664862997775466522),(1595,9445872510600199217333),(1596,9445872513348978540725),(1597,819738700904136727),(1598,77380587521269540660158609),(1599,77380587521269540660175005),(1600,128658297323616),(1601,96722330548270654896406560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455981,get4 s2455981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314a11bc483046d 0x5d41ba4c538236 0x6bc359417584e2 0x295e1f38a5686eb) (w 0x69a642c1f70ac9 0xccc0d3c3230c5a 0x311c21281b7005a 0x17a4345828d0512)) (q (w 0x2fc2a586bd0d76 0xc8e0d5861e836f 0x218430fc11b137d 0x46c32c8617059e) (w 0x218605a8abe8c5b 0x27ba55fc32b17a1 0x4543ea87470906 0x49c38587ad025e))) (q (q (w 0x2a543944bd18f5a 0x12040ad4a9597a2 0x1eb454a815b8e8e 0x1eb4062815a952b) (w 0x445e88729152a 0x1d1c062810282b7 0x1f5409a81230e16 0x1eb45e8872902b6)) (q (w 0x1eb20adc10f0022 0x56c37687d5026e 0x41c0628010952b 0x1eb2083c10f010e) (w 0x41c5e8c747023e 0x2f42083c15b0dda 0x56c37681070906 0x4ac3d64107952a)))) (q (q (q (w 0x56c37681070e52 0x1c2c09887ac820f 0x41e0ad86ed020e 0x56e2578b4f0955) (w 0x5e00b808b1195 0x2334376c4450931 0x217642e80fa9197 0x1bb254ac89300a1)) (q (w 0x10c41c84a019402 0x8c414a855b0db6 0x2d5c5694231840e 0x2a7c311429582f2) (w 0x2d3e2068c568863 0x25225abc09b11ce 0x111c2114bd18162 0x321e0c181e098af))) (q (q (w 0x1f7c00e8c0b1771 0xa4c0d784b8803b 0x2f8c2c28b469773 0x1a3431f8083085e) (w 0xe0c344827f11f6 0x302e04789a68b0b 0xc8419584230f5d 0x322e00689a69913)) (q (w 0x43408580d11302 0x3236247832b011e 0x171c1ac84a50bb9 0x4322eecc8d091e) (w 0x323e2478c8d811e 0xa2c28a81a50a1d 0x1e4228ac2a916aa 0x17a436c85151916))))) (q (q (q (q (w 0x43c24d86a10d32 0xd741af808f0216 0x1456058848f06b2 0x3463489ff06b5) (w 0x235c34b848f1816 0x2c439385151912 0x17743d88c39191e 0x145419580d10f82)) (q (w 0x17743d88c39191e 0x303228ac7c10e4e 0xd74006825103ee 0x1a5c2f488d71912) (w 0x1c1c1f184990d42 0x4f409c8c590f62 0xf2c08587ad021e 0x31c3c887af011e))) (q (q (w 0x123c3da80b1018a 0x1f042478515191a 0xf6c1ef86668a2b 0x27fe1f1849c8bbb) (w 0xf8c24e890d1611 0x25661508958921b 0x1e1a5aac0b718ad 0x8744a847878a62)) (q (w 0x16c04f818f037a 0x1eea605c0a105a6 0x315e4008c398246 0x76c5bc81cd161d) (w 0x223c1cc4c598456 0x310a634c17f1652 0x5fc63482031022 0x2c3a101c17f04a2)))) (q (q (q (w 0xb3a634c26b04de 0x1b4c1cc4c0b9816 0x218c44783c50b1a 0xb4c32786530cee) (w 0x1f7c1f38b4903c6 0x1d5408d883300e2 0x94c0478baf0e32 0x31a41018243048a)) (q (w 0x9c45874c698f76 0xb3a634cc6904da 0x3164149484b9096 0x9141218c690352) (w 0x168a101ca090406 0x2bec1cc4243963a 0x80c58ec4bd048b 0xbe4456420398da))) (q (q (w 0x31a629787ec98b3 0x1cca003c00706b5 0xd0c5444c898a5a 0x23943a44a8993ae) (w 0x1e42645cb0b078a 0x2e92646c7a704b6 0x12041b9835b1512 0xdc00380509513)) (q (w 0x14bc4184007867e 0x3164003433f9046 0xd6c5d28a890952 0x1e0f8848106e6) (w 0x1c843958a2b0e49 0x1fc405f87a29513 0x2b8657087b098b3 0x190c36c84ff050d)))))) (q (q (q (q (q (w 0x257e4af872c89ff 0x306a430ca6910c1 0x7ec5ff8a6991ba 0x23de47b8be297ff) (w 0xc6c27b4c1b878a 0x324e45f87e09923 0x14b44154c9580e2 0x1c40418c92992f)) (q (w 0xcf453f4c93902a 0x29fe0a28b94867b 0x223a5cac32b1081 0x32660d781dd032e) (w 0x326e2de840b1555 0x29525abc5cb16ad 0x3740714c9d8cee 0x31ae0268c6a81c7))) (q (q (w 0x1d2c570c11b15c1 0x159a611cc230e1e 0xe62469c2d111a6 0x82444784bd09ca) (w 0x2432123c00b048e 0xd0c01b4c9f86be 0x31c663887ac806f 0x128e1ad84a31269)) (q (w 0xe52650cb711001 0x1dec3a54395875e 0x26d64da87fa9947 0xb9a1a4c34906ad) (w 0x1432173c93304e6 0x171442d4933835e 0x154c2138ac6994b 0x1e407e46d58daa)))) (q (q (q (w 0x122c4c187d30e1a 0x237452347d3890e 0x1cb43a587e7139e 0x291e3cc870f0faa) (w 0x329e0cc894902d9 0xf12654c373037d 0x32b61f18cab80f6 0x170e4768b070b85)) (q (w 0xd2a448c89106b9 0x29a44ee434b8ad2 0x2c1e05880ec94d3 0x159e62385430acd) (w 0x190c49086d90512 0x111443780bf0c1e 0x91e123824e995f 0x269e006800b134d))) (q (q (w 0x138c4e2859709f1 0x16dc5604597913a 0x27042aa85910866 0x2824104832d0972) (w 0xae45f285ce8aab 0x2f5414c80cf057a 0x15544b085e50a12 0xd6c448835d0b2e)) (q (w 0x8240048095011e 0x2e2a2dbc9a71412 0x2f722dbc5b70412 0x6142cb489d8a12) (w 0x22441ae889d0aaa 0x16444d3820906b6 0x155650485b70b96 0x21322c8c52d0f71))))) (q (q (q (q (w 0x26a40e38ca7178e 0x2b0411581990412 0x71e104824d04a2 0x1262126c5550b8d) (w 0x91c125459787c2 0x16de0458a82848f 0x193a0e5c4cb0395 0x44c37544cb98de)) (q (w 0x44e49f87270e86 0x2b82426c5c91249 0x329436a40998132 0x15562e285548dab) (w 0xdda088c111139d 0x172c63f43778906 0x24962e58c7c913b 0x31e2338c4730ce1))) (q (q (w 0x52c003493f8b92 0xd2e2e4834a800f 0x19a0aac1550c51 0x4ec1a7406785b6) (w 0x18a62408980869f 0x322a4c0c5c51935 0x13344cf49a7877a 0x26a61b98a38933f)) (q (w 0x19c244ec4831139 0x172c11b46718906 0xd3e241834e846f 0x170a078c5c901e1) (w 0x21c08645c38902 0x273e27984b89383 0x21d252cca590785 0xadc5e3487587c2)))) (q (q (q (w 0x67c5a24a838576 0x229617f88a5170e 0x25ac39f4ae18b8a 0x6f40c482b292d7) (w 0x224c31742b3842a 0x21045828358968b 0x2e2e43e8754960b 0x1c32637c9ff0e0d)) (q (w 0x126c1f187e5088a 0x1e6263cc3bd093a 0x30ac3fe4c25984a 0x1c1413387a698fb) (w 0x1d6c468874298ff 0x16e2645c7490e82 0x6ac0ee4abd957a 0xd341a1850a9937))) (q (q (w 0xd360cb8a128687 0x1efa509cc570ea9 0x25ac3ac4c4f989e 0x3236646877498af) (w 0x1aae3c486ab0f75 0x7560a981d51445 0x314a511c25b1549 0x7b43734c538546)) (q (w 0x322e64587430eaa 0x1ec2652c1f31721 0x8ac34f4ca798a6 0xac43d4469f840e) (w 0x22aa496c92d0e4a 0x4ec5e048ab8ae2 0x9b45d885a09963 0x10e41c9843c9763))))))) (q (q (q (q (q (q (w 0x10f615185188727 0x144a258c5c50961 0x6420e5c50b0396 0x11ec1b989a916a6) (w 0xbfc44a447b891e 0x109446d828c8a33 0x226a4d4c38303f6 0x34447489b84d6)) (q (w 0x6ac1a681f496a7 0x123c085804d185e 0xa2c49787b6985f 0x32d600681de9967) (w 0x1343798b2d0f6d 0x3444b08cb503c6 0x1cc41cc81af10da 0x193c20b8cb2965b))) (q (q (w 0x2d9443680b1165a 0x2d4c00681e1034a 0xe42596c3990016 0x32ce063813d1276) (w 0x1cd437b89590f75 0x1346598b2d0a5e 0x21b465a81e30162 0x2d9417e839916a6)) (q (w 0x340f081a50016 0x2cb6297882692b3 0x17041308cb7906a 0x2bd406d83af112a) (w 0x2b241ac80d10722 0x10b40f081a512b2 0x2d9417e800d021e 0xe645a9886d0016)))) (q (q (q (w 0x32d40f180b1091e 0x128c1ea8cb292b3 0x4ee247810b0276 0x128e5f88aef0bc9) (w 0x31ac0b682250bc9 0xec428484a303e6 0xe440f08b7f05da 0x2d2407f842d072e)) (q (w 0x4ec0488009011e 0x2f6c51d889101a2 0x123c1cc895912c2 0xbb65e588388277) (w 0x128e3c280830ea1 0x1cb43d8812b0de1 0x24b43c8412d825a 0x148c49b8b8c8de3))) (q (q (w 0x15b450b8510926f 0x2f2e0f884788a23 0x2fc61e188fd1699 0xa1c01481b502a9) (w 0x99c3ac40298512 0xc1c10c4cb38dfe 0x7c40f98b688433 0x223c0c1887c9973)) (q (w 0x264a43ec9290eaa 0x2e940c8809b169e 0x5456241918902 0x15462a887569977) (w 0x3152362c3830d89 0x30c4974c558a5e 0x1a1421140c38542 0x1cbc08a87b4925f))))) (q (q (q (q (w 0x8b4054474f8e9e 0x2fcc392422d815a 0x1ed44734bf3816a 0x2fa45f98796997b) (w 0x23f647e8a5697d3 0x26da522ca4501f1 0x25a45a34bf38ad2 0x25a635b864312f6)) (q (w 0x1ba25a8cb510e19 0x1df265fc777023e 0x5f412348f591ea 0x3306297873082fb) (w 0x330e3ac83e70dfd 0x31da662c2730c39 0x126263bc5c5045e 0xb44167849b0432))) (q (q (w 0x211c303864f0d2e 0x17ca663c2a10c1e 0x126c010803f00c6 0x233406c84211456) (w 0x1c443c86090d16 0x10646638b4d03a6 0x247a010c2a1016e 0x111c010403f8b8a)) (q (w 0x1f443fa803f100a 0x1e9c3df88170ee2 0x42010c4870e72 0x843c68a0f0916) (w 0x8639c87a70166 0xf0a01fc9f90ec5 0x18e33b863715ba 0x188c5f984cd14c9)))) (q (q (q (w 0xf4a0e9c5c902a6 0xfde245838b07ee 0x1bf4387812f0e0d 0x1336093872c8833) (w 0x18262478c7303c1 0x1d8e566899b05dd 0x8f42c1c5830f21 0x27e630b863f10aa)) (q (w 0x1b4424e85390b19 0x1ddc31989f90d42 0x1efc1f687bb0f7e 0x1ddc03b84910132) (w 0x2f8c2c149f98e0e 0x160e03b863f047a 0x1274515c35f1591 0x27e43d785830d42))) (q (q (w 0x18cc3bb87bf07da 0x26638384910132 0xa2a2c1c30b074d 0x2d3c4c7495d92ba) (w 0x74e0ea81d2931f 0x10c431184050bd5 0x1d52218c5690b92 0x27e63dd86f7023e)) (q (w 0x1cfa2f8c2730be1 0xc443d74a65997e 0x293c5cd82ee959b 0x4160438104949f) (w 0x14243de8c9f06ad 0x1ee417f84e516e6 0x308c03c852d112a 0x2a643dd889b0e0e)))))) (q (q (q (q (q (w 0x5fc0f081df0c92 0x121c3a187b10f5e 0x2d3e3da848f0902 0x1ebc05883110b21) (w 0x308c1f1890d10e6 0x1ed4038808b0e0e 0x2a5a2c8c7b101ee 0x22543dc8185111e)) (q (w 0xdcc3dd85910a5a 0x1ef45a7835b06be 0x2ea20c2c7ad0a32 0x2f7c28c835b0092) (w 0x1eb45a781850e86 0x92c2f58c368093 0x2f7c6114185848e 0x24f444a4519821e))) (q (q (w 0x2d3c3d883730b23 0x43c6374b9b8f5a 0x16825d4cbdf13de 0xf843df82730ad6) (w 0x23cc44a45a187b2 0x31be2488c23186f 0x23cc4cc84f70b41 0x12722d0cbbb0e0e)) (q (w 0x171c2d08ba918de 0x146401d8c6e8b43 0x11925d4c491021e 0x2464068832b071a) (w 0x1ed40478cb10a2a 0x30dc3834515849a 0x1e4439381111777 0x26fc5dd41118e86)))) (q (q (q (w 0x2eee3c887af017e 0xe34440c4631101 0x14543a181111776 0x168435086171752) (w 0xdc4449858f0f72 0x2d3c12687b506be 0x2d3c0248b9b0b22 0x220406640498f5a)) (q (w 0x4461728311071a 0x1d0a1b8c0bf0849 0x145605880bf191e 0x1ef42df81930b81) (w 0x10944f183830f82 0x64c46b88b08327 0x37438387b107c6 0x34409c80db027a))) (q (q (w 0x23c5ef8919021e 0x141c19084fb0dd6 0x1ebc28a817f03c2 0x2a6206dc7910656) (w 0x22c2db824904d6 0x298c146870703ee 0x6943da86170bd2 0x5b45ae889481bb)) (q (w 0xe0c3de855b040a 0x374346842506f6 0x1ebc28a80db0e86 0x1ed4190832b0a12) (w 0x6ac0ef87910dd6 0x36e620817f03c2 0x67c1078b751129 0x226c54c40dd82c6))))) (q (q (q (q (w 0x179c531870701ba 0x1ed40fb828d0c8e 0x6940ef87910dd6 0x225206ec17f03c2) (w 0x3740fa819d17c2 0x5fc0f081ab03be 0x30bc51c40dd9882 0x64e0bf81df011e)) (q (w 0x31040c980dd0e85 0x145456640db81b6 0x1e4406d87b50162 0x12463680db9882) (w 0x2bec61940dd8f5a 0xba461d4193897a 0xeb41d8869f02be 0x247c2478c430722))) (q (q (w 0x28241048c0716de 0x7840d4824d0aaa 0x8bc621420f82fe 0x83e0bf8a09041e) (w 0x64a124c7b50326 0x3741248487049a 0x1263d6804901b6 0x121c1268c6d1639)) (q (w 0x64e17f896081b7 0x1f743a9861f0e2d 0xb8c18c8b188493 0x204c5e287d6849b) (w 0xb8e26284bf0fd2 0x11e218cc3e10781 0x12f225fc10f17be 0x2bf457d84c9041e)))) (q (q (q (w 0x200a107c0db0732 0x83a262c75710f6 0x2f3c3ac420f98da 0x1f8c41b87f50e3a) (w 0x93612684f88993 0x19241268afd0731 0x83c06d817f111e 0x91c5f2824481b7)) (q (w 0x36c0bf888f0c4a 0x2ae43f540db841e 0xf8c2e48a53103a 0x1e745e382eb05ce) (w 0x1240b68bfb17ce 0x36c35a8b7f0022 0x14640bf81df03c6 0x24b44758a46841f))) (q (q (w 0x14bc65042458d62 0x4449682450d02 0x2c7c1a48034849b 0xb14069824d00de) (w 0x2f240a781f712c2 0x2bf4574824b17ae 0x67c0ce8c670c92 0x1ad45bf8049041e)) (q (w 0x78c0f081a501b6 0x83e28c817f03be 0xecc49a8c6b0ba5 0xf6444685c5048a) (w 0x78c0248bb10b3a 0x57c0b5851903be 0x8a40fb824f15d2 0x2f5c4b0824b044e)))))))) (q (q (q (q (q (q (q (w 0x36c35a820f04da 0x11c075416b82fe 0x2bec64840eb809a 0xd5c2e2850918c6) (w 0x7840fa80eb0ba6 0x93c0af816303be 0x9b4125822717ae 0x25840698b7f02fe)) (q (w 0x2ba40bf86b517ae 0x3ae06d820f04da 0xf8c5ce8a690dfd 0x91452387e51742) (w 0x1240b580eb125a 0x14640ef81e30022 0x7dc127807115d2 0x9b45eb89610496))) (q (q (w 0x5fc06d86b5041e 0x3ac2e4818481d7 0x9b412582050452 0x5fc2f8817f041e) (w 0x2a94424885481d7 0x1d6c27a89be82bf 0x12c1ad416b8e3e 0x25417e8935001e)) (q (w 0x77c075848b164e 0xd52075ca1902fe 0x122c4218893067a 0x2f044da801505fa) (w 0x22c25a848b021e 0x83e1358902830b 0x1b405483b318d5 0xc40e680511126)))) (q (q (q (w 0xbe42094031958a 0x5c4a5800f00da 0x83c018816d02f6 0x6145ef89fb136a) (w 0x3ac08784bf002a 0x225c37540178116 0x5c28c40318f62 0x540038054802f)) (q (w 0x616087817b86e6 0x10e2107c48116ad 0x126c395843f117a 0x173439685c511a2) (w 0x1cec5538657119a 0xa0c06687270b92 0x2a22113c4fb01ee 0xd6456483210d62))) (q (q (w 0x17342e2822706be 0x193c46b80f70506 0x1c9c2e4873b154e 0x3302113c7351912) (w 0x89c114c1e3170e 0x8a439a42278e6a 0x1cb40fc88bc8453 0x195c46687350b9a)) (q (w 0x1c9c2e4873b154e 0x2c8c5d08ab883f3 0x7e437289ef117a 0x173439685c50e5e) (w 0x7e639385c90e76 0x28ec39482f11959 0x19dc37e872f1646 0x91639d8aa70c9e))))) (q (q (q (q (w 0x6944bb8c2d03b9 0x27044f780b104c2 0x171439981f9048a 0x172439d85cd0e5a) (w 0x8a439a852d0e4e 0x3ac39182270e42 0x4b44f7841883f3 0x17140fc89fb026a)) (q (w 0x4b639385cd0e5a 0x1cd42968a610e65 0x1cd4660812d0e4a 0x7e60b18994825b) (w 0x89e2978ae10e61 0x19fc33b8659086d 0x4b411387348453 0x89e0458ade825b))) (q (q (w 0xa02122c08d0cb9 0x189c255424d896e 0x14f434e426d895a 0x233c55242818a6e) (w 0x82c5778c3085cf 0xbf659c87fc85d7 0x9441a682231531 0x120c084433d95d2)) (q (w 0x8142f24349827a 0xcf60eb833c869b 0x20ca1aac52d1059 0x324c3c544138a5a) (w 0x12b65da849c886f 0x2ba25aca191005 0xfb443240e781ce 0x208c54988a4897f)))) (q (q (q (w 0x1f8227ac8310a5e 0x9161ec83e1048a 0x21da28ac25b10c9 0x14b441845198272) (w 0xb443de45559056 0x163e004888e8ab7 0x97411e45918aaa 0x16de0d785548b43)) (q (w 0x191c2f38c9313b9 0x6940c0828b0f16 0xaa408781dd03be 0x1e9441c833f0166) (w 0x27722e0c7570e6e 0x694423892b086e 0xaa416882610c9e 0xcfc3de81e30166))) (q (q (w 0x1d5c41c810f0b82 0x1fca21bc7a50e6e 0x2c405b85c18622 0xbc0d340b7902a) (w 0xa2c21181b9003e 0x181c321892101b2 0x43c328855a805f 0xa2c0d28c86834f)) (q (w 0x20ac05b81a70c86 0x78c297852d1046 0x6e641c87370552 0x2de29680b71055) (w 0x1ef437c81ed04c2 0x69a211c10f0286 0x43c14582810c86 0x108c4018451016e)))))) (q (q (q (q (q (w 0x20c40dc81dd034a 0x20e43d287370552 0xf9c65540b7886e 0xcac17f8ace834f) (w 0x8ca0dcc0d312c2 0x6bc205423384ea 0x12a44eb86328553 0x10fc1768c5f037e)) (q (w 0x208c575837310b2 0x14bc41586f90b62 0x205429681ed0a6e 0x12043de85a5059e) (w 0x1cc4a841bf9062 0x3e412f81e50072 0x1d5c38d86f901f6 0x2dc09e81470292))) (q (q (w 0xa0c40987cf0ede 0x1b5c167818d037e 0x191c20b85e70c9e 0x1ef413082a30516) (w 0x24e40dc40738b4a 0x121c21c8ac9018e 0x10fc22287f30656 0x1cdc0d580b78b4a)) (q (w 0xa0429684511056 0xa8c0f181dd1062 0x1cc40187bd04c2 0x2f843c540738506) (w 0x15d403582328373 0x96c12c88370e36 0x1c6c479878a837f 0x6e2119c0790106)))) (q (q (q (w 0xb4c0fb8253037e 0x211c321864f051a 0x208c11980f90c1e 0x122c3ab87e10a5e) (w 0xa6c49884f5091e 0x1cc41c828315e2 0x2d8c0dcc7bd1062 0x2f4a0dfc1e303ea)) (q (w 0x1fcc401843f1576 0x17145408481155e 0xa0c578893109ea 0x1be43de81e31062) (w 0x714287832103e2 0x74403988390aaa 0x14142df41bf837e 0x138c17b8a6d03c2))) (q (q (w 0x17142978823122e 0x2bc414d893109ea 0x1cc41c8283102a 0x67c3de81e31062) (w 0x20c464b81bf032e 0xfb4122871a832f 0x77c0c0833e837f 0x8ce0cb8a0f0f16)) (q (w 0x2c52122c26f093d 0x2fc54242618b8a 0x7140e682970f4a 0x2d9c3d242ed8162) (w 0xbb424387f3017e 0x1e942db81dc85db 0x2ca217bca85017e 0x20c38d878b048a))))) (q (q (q (q (w 0x2872122c07100f2 0xa5c44281d7097a 0x2fc39b87a5056a 0x75e17b80b1016a) (w 0x1e9417bcc9916c5 0x121c3f980bf03ae 0xbb4418852d1056 0x6e437c41d7867e)) (q (w 0x26cc43989af0a7a 0x6ac122817916c6 0x1cc41c8831067e 0x1f8411988470d2e) (w 0x12044018c650916 0x6940eb81af0f4a 0x1ce2aa81dd03be 0x167c55382a90f49))) (q (q (w 0x6fc4d988371072 0x94c296882b07b2 0x211c32787bd05a6 0xcfc0b3824501f2) (w 0x31940eb848b0fc2 0x171441884811006 0x20da0dcc07303c6 0x20e410d843f04c2)) (q (w 0xc1429c836106fa 0x21cc1e186ed0932 0xb4414d81b911fe 0x23ec32786970f7a) (w 0x3e4308884710c6 0x75c3e78167048a 0x1fcc03981e3067e 0x319424587e1090e)))) (q (q (q (w 0x6e641884811006 0x8ce0f881f316c5 0x9143c581ab1255 0x3dc26282ed8106) (w 0x20c40f88f887cf 0x7843c5816f09b6 0x2a640e8850d1256 0x2ed441b8b0116c6)) (q (w 0xd9c1f383d9037e 0x31940dc82330df2 0x20ac24588030fc2 0x1cc418852d0902) (w 0x171440a81d7067e 0x6e6111890880e7 0x1ce039848f0ead 0x1c6c1f68a93106d))) (q (q (w 0x1cc1ad41d780e6 0xcac4a2423386be 0x28ec26e85128847 0x1ef449882d0886f) (w 0x1fcc5aa868d0cb2 0x78421b83210656 0xa0c0f180730682 0x278a24fc55501aa)) (q (w 0x219226ecaa70d0a 0x2a4c41888370c56 0x20e419f81d71256 0x1ef4039834109ba) (w 0x10dc190832b0fe6 0x14642aa81e303c2 0x65c0d2849f0e6e 0x208a0cbc0730682))))))) (q (q (q (q (q (q (w 0x6bc418852f190e 0x32c17f86b883af 0x16440eb8c111232 0x1cc4e041d780e6) (w 0x75c3d281970162 0xd7c25687e0886f 0x195c46685d31712 0x1e2c3de825905a6)) (q (w 0x43421b871b011e 0x75c3d281970162 0x1244039834103c6 0x65e5c3833e821b) (w 0x21c48c410d821a 0x10de40a831083af 0x205426283e71929 0x1d5c24880730682))) (q (q (w 0x20c42978823021a 0x7c412288fe87cf 0xbc417d86f90fc2 0xd041f3823306ce) (w 0x65c086875700e6 0x8ce418852f1046 0x1b7c0f8824516d5 0x18bc10f86f90fc2)) (q (w 0xd841b283670926 0x204c3e7835f0a6a 0x65c08687570682 0x6fc41b8a931072) (w 0x14bc41180730466 0xda405b42459062 0x1cdc21b832b0192 0x18ec22284510fe6)))) (q (q (q (w 0x65c08687570682 0x6fc41b8a931072 0x14bc41180730466 0x1f8205bc2451062) (w 0x2dc038865d05da 0x14bc411823307b2 0x2de08687571062 0x2fc3f9832b06d1)) (q (w 0x1d5c0e688850f4a 0x2dc0588197021a 0xa6411282f68193 0x2dc05881af110a) (w 0x2fc2e040c98192 0x1d5c40a80c90f4a 0x2de05b80b1021a 0x1a5c1e28af90939))) (q (q (w 0x326308884711f6 0x2bfa05bc0b70aa9 0x2dc25a410d833e 0x2dc03988a4816f) (w 0x2ebc06e4073867e 0x2db40e8891c816f 0x8145c3819f1532 0x2dc0c087b516ea)) (q (w 0x60404a8a96816f 0x169c06e80b70a7e 0x1c6206ec895016f 0x238c0cbc7150a5e) (w 0xfe447687ef064e 0x1c5a0dfc3f30e26 0x11fc5c442258a5a 0xf4c52889588467))))) (q (q (q (q (w 0x11fc0df809107aa 0x7ec0db42338466 0xdec38184b30e1a 0x280c54e83010846) (w 0x14b429787170e2a 0x1bfc38c81bf08fe 0x6fe38280730466 0x1c5c38a84b70601)) (q (w 0x1c640df852d0a5e 0x1c5c2c783ca837f 0x91a119c7130a5a 0x8cc0df42458302) (w 0x219c1ae41bf8e32 0x1ad438c852f0e2a 0x42c06280090016 0x1ca084c48f0212))) (q (q (w 0x110c489423396e6 0x42420c42998882 0x426087870f15da 0x1c1a176cb2500e5) (w 0xb2c03942f78212 0x1c3c03d8bbe8597 0xcfe31b85fc8603 0x1ca1a0c077037d)) (q (w 0x10fc343434b8696 0x2304039436192d2 0xd061a08bee87a7 0x20b21f3c5491049) (w 0x321c37a43f38826 0x10661f981af0827 0x14c0ee81c9006d 0x44c5d28373000e)))) (q (q (q (w 0x27ec61e810f0e9e 0x2db40d5824c806f 0x1c1c2888b0102ca 0x17141f083e30f7e) (w 0x59625b848b0f5a 0x72639386830a2d 0x7241ec81651129 0x122c3d887ad0eee)) (q (w 0x1d0c24085a701ba 0x16ec0e88b6682cb 0x7262e28bc71506 0x93603d810918f5) (w 0x32e221bc48f1845 0x127e0f881f3187e 0x7c60f981f102d9 0x12b6379811f0f6d))) (q (q (w 0x1fc43c488610e69 0x12d63aa88350e32 0x1316373811b0dc5 0x1314098811f0dfd) (w 0x4c62598a74823f 0x1b4452b85471341 0x1cc104862d0cfe 0x2fc1518288898b)) (q (w 0x7ec12a802889eb 0x24740394029831a 0x143625b8510831b 0x1ca288c91b0519) (w 0x814039438f871e 0x81e1038072840b 0x1ca28bc56d00e5 0x154c039453f8ae2)))))) (q (q (q (q (q (w 0x15262ab80728a8f 0x1ca2a9c55900e5 0x15042be44b7896e 0x12f62a084bc8aab) (w 0x8322a7c54f00e5 0x15a4039420d8a82 0xe2e1c580728aaf 0xe5a1c6c38d00e5)) (q (w 0x82403943978a82 0x15662b580728413 0x1ca2adc61500e5 0x150425d45699316) (w 0x15ae2a0894e8977 0x1ca2b6c54114e5 0x1b6c039457190d6 0x164656380728afb))) (q (q (w 0x1ca2d3caad00e5 0x2c4403945b793e6 0xffe2a083fe8b83 0x1ca2f8c541133d) (w 0x15fc0394615956e 0x121624280728aff 0x1ca312ca0900e5 0x2e34039462797aa)) (q (w 0x1a1660380728d03 0x1ca34ecbc900e5 0x29ec039469f9586 0x54e0a980728db7) (w 0x1ca311c62300e5 0x179403946df942e 0x17ee2fd80728bcb 0x2aaa372c9f100e5)))) (q (q (q (w 0x22d403946e78a82 0x1c6e52e80728df3 0x1ca390c9bb00e5 0x2acc039472994f2) (w 0x3c607880728e6f 0xb7a3a7cb1b00e5 0x15bc03942df8a82 0xdae1b580728adf)) (q (w 0x1ca3a9c8a100e5 0xe0403942c18582 0x19ce33980728703 0x1ca3abc84d00e5) (w 0x15044c042318462 0x1e2e56080728edf 0x90a36ac6d500e5 0x71c03942438a82))) (q (q (w 0xe562a08394838f 0x1ca1c9c5410725 0x24dc03941d583aa 0x1ef645580728f4b) (w 0x1ca3e7cbf300e5 0xd3403944318862 0x1f5e5278072869b 0x1322171c54105c5)) (q (w 0x150456f44c98a82 0x89e2a082268fbb 0x1ca0e9c1d300e5 0x44403943f787ee) (w 0xc062a083008223 0x1ca2a0c9bd00e5 0x1434039416582ca 0x26e4c7809a80e7))))) (q (q (q (q (w 0x12a2286c4810955 0x6d416844a98962 0x15362a687a28963 0x1a82351cb210d45) (w 0x23ac24c81e316b2 0x1f9c1f087f48fc3 0x200e09a81088fe7 0x204e4df838311f9)) (q (w 0x1ba240ac1270eed 0x2054391481d841e 0x259c3bf8473102b 0x20743bf481f8e06) (w 0x1ddc3c1812f0256 0x1dfa411c81f103b 0x208c391847309be 0x21c0708a7e89bf))) (q (q (w 0xd4c3c18a6d020a 0x31443bb40e1891e 0x137c37480e11057 0x207c411872308e6) (w 0x83c41540e1821e 0x1b4449420f8f06 0x7c45628a2689bf 0x31dc481481f8f06)) (q (w 0x40c0808ca5103e 0x43c107801510ee 0x207439140e181c2 0x205438140e181c2) (w 0xd4c492410181c2 0x1ddc09a877f0902 0x38608080e10e06 0x2992080c11b0eed)))) (q (q (q (w 0xd4c44e420f81c2 0x83c3bb81370efe 0x1ba430580e10dd2 0x26c23d40e181c2) (w 0xf409387030906 0x43c07081150e7e 0x4bc3bf812b0dd2 0x26e3c187230eee)) (q (w 0x3864eb80e70951 0x20aa073c1051055 0x29e08780a7010e 0x38405380df01cd) (w 0x43c3c180510066 0x12844ef40e18136 0x3142073c1c103b2 0x137c053412b810e))) (q (q (w 0x43c3c180e101ce 0x37c08240a78136 0xd4c08780870152 0x1e0c0c240df8136) (w 0x37e3bb80df18a2 0x8ac513819d009d 0x32a4236827b01ea 0x4ac04d810f0f06)) (q (w 0x13e05380a501be 0x13c02881d90255 0x37c08787830eee 0x37c3c18a94809f) (w 0x43c02780a900da 0x13e00a809b06a6 0xcc02289d70951 0x1dfa00dc01b115a))))))))) (q (q (q (q (q (q (q (q (w 0x299409b803d04da 0x1ba408787830eee 0x230c4564033809e 0x299409b803d0efe) (w 0x1ba404d87830eee 0x20aa019c033009e 0xce019848f0902 0x1c0a022c51b0dd1)) (q (w 0x112027c0330202 0x13c39f803d069e 0xcc381809b0f06 0x12dc36a404586a6) (w 0x1144b3877e809f 0xa3a022c0330e06 0x12041a980518292 0x10ec442406d8f06))) (q (q (w 0x114364409b9932 0x22141968358814b 0x235c6048840814f 0x29c3ba80a50c9e) (w 0x12bc09e80e50e7e 0x1e3c1b78b610efa 0x22b4238845f08da 0x12043c1843f08e6)) (q (w 0x197410840a586a6 0xc4447a40a780e2 0x29c07c80b10136 0x2a343c2864f108e) (w 0x2ccc39f81ed0a5e 0x12ac3bb813d0f12 0x1b437480450f06 0x1b605283530902)))) (q (q (q (w 0x51c1368c0302b5 0x1b6240878300da 0x14bc1b184b70f09 0xd8a04dc7891666) (w 0x1a0c3a040a5896e 0x1c943cb87990f2a 0x1622053c235003a 0x982054c25b1462)) (q (w 0x13c43ab40df857e 0x1edc27884e081c3 0x2c0c17784b309ae 0x18cc04e816f0f6a) (w 0x2f8c11f825916a2 0x2ef204ec1fb046a 0x1ff2073cc71026a 0xf1c25984d51536))) (q (q (w 0x1f9c1778383146e 0x39c1f18bad0ff6 0x18f431c867d0d6e 0x41c11a824d013a) (w 0x5e00b8044813b 0x11dc17b8c25013a 0x116239847508d2 0x308c022848f1491)) (q (w 0x28b2022c473021e 0x11cc0878c23091a 0x4d42664045808a 0x27409487b0813b) (w 0xc4c5ed409d85ee 0x494375837703b2 0x1ed43938707197a 0x27423585cb187a))))) (q (q (q (q (w 0x49c39740e7808a 0x43c0e741018e26 0x40411b831d03b2 0x239c31a809d187a) (w 0x11ac23780e70202 0x28da022c045013a 0x12f2073c2391286 0xa7c0f54101835e)) (q (w 0xb4455383e1020b 0x1adc327849d03d2 0x18f431c8637119a 0x10fc52c412583f6) (w 0x126418041298cf6 0x1fda095c67d119a 0x1ebc5958b5112de 0xe0c52a87b0825f))) (q (q (w 0x201209acb5104b2 0x14b46504137880e 0x4045cf41499732 0x13c42b54101990e) (w 0x26443e0418585ca 0x112c49141c1925a 0x196436b8a66839f 0x7ae297881083b3)) (q (w 0x7ae0f584c71015 0x7b612d83e110c9 0xb32107c0950fb9 0x3ac661422b88fa) (w 0x24042c642378116 0x32cc273824d8786 0x8dc0758afd0eb2 0x1d1c3a1837b00e2)))) (q (q (q (w 0x2c9a11bc08b1716 0x8de11b8261879a 0xa3e3ac8cb3097d 0x44a166c8d90935) (w 0x1b721a7c10f01da 0x31021bbc855017e 0x10ee13080db12c2 0x53c5d680ed17e1)) (q (w 0x2bc4436414f8022 0x2c4c076892d17d2 0x53e01a814f0c52 0x2e941698bad0995) (w 0xd34125850904a6 0x53c324816d040a 0x2f745bf81e3034a 0x34c00881df1882))) (q (q (w 0xdec03880eb01b6 0x2df40248009046e 0xe5c1c883b105d2 0x22c0f582610876) (w 0xe5c1198c40829f 0xe34177423781b6 0x174c44884bd138a 0x7ac272848712c2)) (q (w 0x9840a78237069b 0x8ac1b6414f8012 0x1204454805106e6 0x7ac6118c3d023e) (w 0x984024814f0116 0x1f9c1bb879880a3 0xdcc0a584a8829f 0x14600580508297)))))) (q (q (q (q (q (w 0xd3400589610731 0x1bc2115c00b0012 0x27441e141c18382 0xeb4077423787c2) (w 0x120449d40ef85d2 0x2d32130c35706ba 0x6741a780af028e 0x7140fa80d3006a)) (q (w 0x1c45a481e10b1e 0x1fda21dc0030012 0x28d41a78aa706ee 0x78c57a80350c9e) (w 0x2d240f08b7f108e 0x15441d8837b0876 0x34c44a82e50642 0xcb4119858f10da))) (q (q (w 0xdb45be83af04c2 0xe441748071012e 0x2c11583970012 0x1fc21a7c1eb00a2) (w 0x11a61bb843b98d2 0x2d340a783e11371 0x7dc1758b8b1682 0xd42be85b908f2)) (q (w 0x7142848af501a6 0x26945a481e10b1e 0xd3c1bc85d30b8a 0x984190832d0466) (w 0x2400e837b00e2 0x2df41b680510016 0xebc17482e5072e 0x101a175c22b0722)))) (q (q (q (w 0x1a5c1e1849b07c2 0xd3e308884711f6 0x8dc203c8570f7d 0x12e41184237869e) (w 0xd7c19082cc869f 0xb3600585d306ba 0xf84235c83d0785 0x11ac1bb8c1e88df)) (q (w 0x1c444a858f0246 0xcb400482330aa2 0xd74190839105d2 0x52c2e9835f0016) (w 0x14400e809705d6 0x2df41cb81d306f6 0x1eba238c22b06da 0x11be3fa87e708de))) (q (q (w 0x74c237847110d1 0x24119855100e2 0xd741c882e9065a 0x52c2e9835f0016) (w 0x2df41cb809705d6 0x14400e822b06da 0x48c166446f86f6 0x1fc441a87bb088a)) (q (w 0x28342c7879e88e3 0x2cb4222852f112a 0x174c1af847118d2 0x21a4005835d0642) (w 0xcb4119855108de 0x2c004837b06ba 0x52c1c882e9072e 0x8ac175836d16fa))))) (q (q (q (q (w 0x1ad2237c051012e 0x27a45a0434f869e 0x51435881650382 0x7dc24b80af021e) (w 0x17142a0857d0df2 0x8dc0768036815f 0x16e41af8047009a 0x2bc284850506ae)) (q (w 0x52c0f8854103c6 0x34c43481eb0b8a 0x13e4271834f0b1e 0x32940f081f10a82) (w 0x52c23785c51692 0xb941d883af05d6 0xdb45be8391072e 0x2400580030456))) (q (q (w 0xdec038801d012e 0x2d12001c1eb00a2 0x11e0f580030716 0xb3204bc08d0005) (w 0x11a443640af888a 0xd74190858f0aa2 0x25c09080090466 0x122c1bd8071008e)) (q (w 0xb32023c003079e 0x3b63a587490ef6 0xddc057858f0f51 0x163c0a7412180e2) (w 0x48603881210297 0x1f9c2c7812f0f2d 0x1c407681210efa 0xd74190804706f6)))) (q (q (q (w 0x122c1e78051012e 0x140c2dc40ed8006 0x14bc43387ec8243 0x2cf2097c48b06ba) (w 0x48633685c90242 0x1d0a097c12f0fe1 0x18cc20388650132 0x1eea04cc0710b1e)) (q (w 0x20cc05e825d1816 0x203c3e6876d0e32 0x109404c87550f12 0x196430b860311ae) (w 0x1c424e86a10d2e 0x14bc433884e8133 0x264429848b06ba 0x4bc245835d0642))) (q (q (w 0x2640a5874a8133 0xd7419080ed0242 0x1c404b862f06be 0xeb41ca805106f6) (w 0xf341e780470ada 0x11e00480030916 0x258402380971845 0xe62023c003079e)) (q (w 0xe3c25e8009167a 0x1dd204bc003008e 0x1ae204cc77d06ee 0x25c02383cf0916) (w 0xe241ad40478006 0xc1e7848b0d72 0x2f8a04bc1eb008e 0xa6c43681fb12e2))))))) (q (q (q (q (q (q (w 0x534319806d01e6 0x2ffc413406d8a1a 0x14bc43687510f0a 0x129407784b5025a) (w 0x6ac01a806d0b96 0xdec50381e1034a 0xec41b7899d06e6 0x6fc476838b075e)) (q (w 0x34c43381eb111e 0x22441ae8961111e 0x25c046848b06b6 0xf3402880710012) (w 0xe0238003079e 0x83416340478122 0x1ad432681f90b72 0x3fc188800903be))) (q (q (w 0xebc1b9850d027a 0xc47683ad0756 0x1460f58047072e 0x9f4219800b04c1) (w 0x11c1cb8051094a 0x7ac00188ed06e6 0x6bc105857e80a3 0x28ec35c81f90a12)) (q (w 0x2400581df03c2 0x172c2e68003091e 0x23b4028838d06e6 0xc24785c703d6) (w 0x1b6252891e80a3 0x144001848f0ba5 0xa028c003011e 0x10ac5be408d811e)))) (q (q (q (w 0x1441958b80812f 0xcb4119886881db 0x3b41cb839105d2 0x1441de80090016) (w 0x3b4048801c81db 0x2742076c08d0006 0x2eb42e983c306be 0x123c1bd8071003a)) (q (w 0x3be04680510006 0x123c448834d0659 0x3ce00580030012 0xe6207fc1eb16b5) (w 0x2bc38640f381e6 0x19dc1e18a550fca 0x269463c803d0d2e 0xb941d780ef03a6))) (q (q (w 0xe5c1c8835f0466 0x3cc195835b01fe 0x7404b80090016 0xdec03880ed008e) (w 0x21c0468003091e 0x28ec00140478006 0xcb2023c00b008e 0xd342728397096e)) (q (w 0x22441ae80910012 0x25e001848f0016 0x274586813b04f9 0x21c028810f0266) (w 0xe04b8003008e 0x2382023c1eb05dd 0x7ac200405183d6 0x25e0f58460810f))))) (q (q (q (q (w 0xfe204ec1eb11d9 0x7ac50340af83d6 0x3be0f5840481db 0xfd2079c1eb02d9) (w 0x7ac4c240ff83d6 0x4be0f584628243 0x2c8a099c1eb153d 0x7ac536413b83d6)) (q (w 0x5360f583ca8297 0xd120a7c1eb117d 0x7ac232416d83d6 0x7c60f583c8837f) (w 0x62a106c1eb1325 0x7ac56c418b83d6 0x8de0f5836a8457 0x22b2130c1eb0ea5))) (q (q (w 0x7ac00342c783d6 0xb360f58a98800f 0x170a172c1eb1125 0x7ac58242eb83d6) (w 0xfe0f5803e85df 0xc420c8c1eb0321 0x7ac218431183d6 0xd160f587d6865b)) (q (w 0xcf21a6c1eb094d 0x7ac136433d83d6 0x5ee0f5817a84db 0x1d8a088c1eb0221) (w 0x7ac00d434f83d6 0x56e0f5815a8037 0x1b0a0f5c07b0b41 0x2821b5c1150106)))) (q (q (q (w 0xdbe19a809f0b06 0x1d0c4b582271965 0x84448643898b02 0x328a1c5c6ff0e8e) (w 0x19721c8c43f1552 0x3fc1caca050006 0x187c142885081ff 0x25b2142c2591166)) (q (w 0xdc21cbc2db05ba 0x1d121b8c2db05b2 0xdc61b8842507de 0xcac0b6805f0a25) (w 0xb6c16c837080bf 0xdc62ac804682db 0xc6616d82d70631 0x17021d6cb95037d))) (q (q (w 0xe3c19581bf1336 0xf2e2c7814c8793 0xf363e6852f0f91 0x1b6c0d6829501e5) (w 0x6b625b80a5035e 0xf3414ac4b7173d 0xf3e3e6852d0f96 0x1e4a1cbc6bb072e)) (q (w 0x14b43e5839714c2 0x1f2a1cbc3cd0f9a 0x1f3453083ef8a5a 0x24402043f5879a) (w 0x6dc0b6874500e2 0xb7417f89610f8a 0x7ec29687cb05b6 0xf343e683f50f26)))))) (q (q (q (q (q (w 0xa541cb868b0cfa 0x5b63e683ef079a 0x16421cbc52f0f99 0x122c06d43ef8b6e) (w 0x1b7c5bf80f287eb 0xfe625b86e50302 0x5b43bc8093029d 0x1de404789088127)) (q (w 0xe5e1cb87c902da 0x1f4438482731651 0xf0418c807107c6 0xb6c16b87c30082) (w 0x24c020c16d0ef2 0x2b2402f87928127 0x10943e280cb172a 0x23c24789190162))) (q (q (w 0x1f2425d85310f96 0x17a433e868b0126 0x7dc2a586bd0d76 0xb6c16e82d9072e) (w 0x1f1c1e7816d0ef2 0xb5e1508c188127 0x23407c80b1157d 0x94c594408d80e2)) (q (w 0xf6427380950b1a 0xb660c08395131a 0xb643e880950b31 0x10459e8395131a) (w 0x1aec370867d0d8e 0xb6c16e81f70a96 0xf340c087c7079e 0xb4a16cc16d0ef2)))) (q (q (q (w 0x10216dc659165e 0x94c16d867f175e 0x1d1409182d917c2 0x6043e387ab0126) (w 0x1061e6816d0ef2 0x2b843e44093923e 0x24c2e687cd0a5e 0x9c412140418082)) (q (w 0x80c3d1409389e6 0x80e2bb804682db 0x294c1958c451591 0xb6609187c08487) (w 0x3ca16ec0cd0871 0x6bc64c8b8511aa 0xe5e19585688633 0x3ca1e0c0911231))) (q (q (w 0x1b9403981dd0356 0x30844e38b4c879b 0x271c07c43cf8506 0xfc437287ec8803) (w 0x1d0a202c7f10a5e 0x47c38386eb0232 0x47e24084368233 0x68c0cf8b490159)) (q (w 0x9dc08785c50b46 0xb9402a41a3823e 0x43c23c81f30032 0x68c204840f091e) (w 0xbfc2ed4019823e 0x322a0d1c399023f 0x2ae465b41f3908a 0x1026434889510da))))) (q (q (q (q (w 0xe042d183d91932 0x1b945c881e3033e 0x6420285c50346 0x8420d1c48104ee) (w 0x100213bc071049e 0x273c34e440f817e 0xecc09040f181e2 0x1f3c46f8b3b082a)) (q (w 0x120407881990b8a 0x19ca078c48b0346 0x12e2090c48b0b6e 0x17143e7812101e2) (w 0x26b42828b7881e3 0x17143e7812101e2 0xecc3a781da8767 0xe0409089ad0a0a))) (q (q (w 0x120446f80f1068a 0x17143e7848b0346 0x1a5c167803083b7 0x21542a840318c9e) (w 0x211c247886d0422 0x3a407280570062 0x16ec2dc829b0586 0x9c45bc89ab0a0a)) (q (w 0xc6c18e869d04a6 0xe040ed8415062e 0x237c09080f1068a 0x17143e7855707b2) (w 0x10140b081630916 0xc624081a30032 0xd4c24784e90aa1 0x122c423801d10da)))) (q (q (q (w 0x6420289ab00af 0x68c24088df068a 0x122c1f740e58916 0xf14247821081d3) (w 0x138c1788677003a 0xf640d180e50972 0x3a40cc81a10916 0x14b441a40e58b2a)) (q (w 0x2e0424c86ed1486 0xc41ec80e50d2e 0x3c620280190902 0xc2c10e8a8f1069) (w 0x110c22080a1013e 0x127403d8a6f05a6 0x201c38f87c10932 0x68602087731036))) (q (q (w 0x1ec455289ab0f31 0x6420281a10dda 0x122c00e84810346 0x1e3a0d0c2530062) (w 0x6843bf81db8dda 0x193c2fe869701e2 0xc400c840501ca 0xe62072c48107b2)) (q (w 0x326402b40f18bb6 0x105418980f1068a 0x68624588df0ab2 0x66c25c891500ad) (w 0x3a42ce84f3033e 0x171437686970342 0x68c24080e507b2 0x176a02bc4050032)))))))) (q (q (q (q (q (q (q (w 0x16742ac84150626 0x15c43481a189e6 0x68c24080e50b8a 0x17140d040578916) (w 0x68c24080e50916 0x3ac0188057196e 0x168c0cf817480af 0x3962e2805704e2)) (q (w 0x14b441386e5105d 0x1c120bac8350a5e 0x196455c82d312b6 0x1ee20d0c6ed0d42) (w 0x14dc0d087b70dca 0x1a6429786d90b56 0xb0e22286ed0a5a 0x14bc3ff86e50ff9))) (q (q (w 0x5d416183138a5a 0xa8c14088d28587 0x2e741f18707062f 0xb0c189801d088a) (w 0x1e8a161c48b02ea 0x328440087bb186a 0x5d624581750586 0x5d2161c4451401)) (q (w 0x5d62e289b70aba 0x14b441380a5105d 0x2852189c8350a5e 0xc4c0ba431d896e) (w 0x1204018805701ca 0xc4e20280190346 0x8ec1c281570bb1 0xaac03d825914aa)))) (q (q (q (w 0xaac18e88948557 0x26c65682f101e2 0x1a8434b863f0cee 0x1bb446284c30386) (w 0x15740c383e30586 0x122c00e85c5136e 0x29438a40f18506 0x1c5c052c7190a5e)) (q (w 0x5d407887190a5a 0x1204018805701ca 0x101418980190346 0x156c53585a281e3) (w 0x5842e289ab035e 0x3940ba80f11702 0x68c240803100ae 0x21c200cc4050032))) (q (q (w 0x3074465403183da 0xc432b88351002 0x7444a825b06ea 0x110c2208a108063) (w 0x326407940578082 0x122c1188b5f01cb 0x121422d80ae81e3 0x49c35740af871e)) (q (w 0x20cc51187a2824f 0x5d641a87bb0f12 0xc1c1ed8563066d 0x1b6434b849b0dda) (w 0x104222860f108e 0xc6c1068524830f 0x188c45b832d0972 0x155c0ea86d50d3a))))) (q (q (q (q (w 0x7440c641a38b92 0x6362e283cd0356 0xac439980c50491 0x2c44f185fb09fa) (w 0x185c34c84450916 0x70e34b88d70d42 0x1e843c58a770d09 0x16ac14d82a30aba)) (q (w 0x1b6434b88d70b62 0xc342420d8d32 0x71c14d85af0aba 0x1b6410481c30f16) (w 0x111405b820d0d32 0x2a9462e8aa68387 0x2dc40181c30f42 0x70e35086590922))) (q (q (w 0x200c0e181490931 0x1114248848b016e 0x71e2978b708387 0x71c104c2fd0fb5) (w 0x1cc20e3c4910916 0x20243b4875100b2 0x16602087fd104e 0x91a106c2531905)) (q (w 0x66e1388ab10336 0x91e50780b10631 0x162a124c60d0b2d 0x30e43aa42ab8df6) (w 0x27424d88008587 0x46c4b742fd86be 0xb5a189c25900ee 0x61216bcaa311ba)))) (q (q (q (w 0x103416341858b8a 0x12644668878858f 0x53c19383988637 0x6c029431d86b2) (w 0x1e1b9800700aa 0x6e0ad82c704d9 0x14e3d18c5918a5 0x28fa00dc1470035)) (q (w 0x316452540558902 0x12f427241478f46 0xdd41cc816f05e2 0x23ec3278bfd078e) (w 0x9b630888470bc6 0x10bc0fb837b07a5 0xa6c1ec87a30512 0x155c0a981d3149a))) (q (q (w 0xc7c22288350b92 0x183c32187f1087e 0x17620a9c61111f6 0x8540c4837b0d0e) (w 0x7dc16782d307a6 0x2ff42b287bb0366 0x188c3258253161e 0x203c3b685c90f9e)) (q (w 0x193c30885e30106 0x61a0c4ca0f108e 0x1ab4360851d02ba 0xcc410f866509fa) (w 0xf6c0c4883513c6 0x18ec1ec8ca107be 0x1b6434b81530932 0x283c30788471242)))))) (q (q (q (q (q (w 0x20c40087f1101e 0x57602085810fbe 0x1264376821700ad 0xc1443186970b16) (w 0x21cc2b28611108e 0x61e0418a0f13b2 0x203c3dd86ab0246 0x15a0c4c8330f12)) (q (w 0x126437682170612 0x218c34b858b0b1a 0x21cc4fb8611108e 0x1042ef421581f2) (w 0xc7e0208a7c858f 0xb82196c0410cbd 0x10433242e18082 0xd160208912866f))) (q (q (w 0x17421b9c0410ccd 0x10410f43818082 0xe3e0208886843f 0x542030c04100c1) (w 0x10410d41518082 0xece0208a5a8437 0x1f21e6c0410899 0x104000407d8082)) (q (w 0x19602080648003 0x302a1d3c041074d 0x1042ee43ef8082 0x103602085f2880b) (w 0xa6210cc0410431 0x1041b742998082 0xdbe23f89ca8083 0x8c220ac2830021)))) (q (q (q (w 0x121c5ca42318916 0x10ae07b8be8884b 0x108a218c4911005 0x12041a644238916) (w 0x10ce2458720869b 0x4aa180c3010fa9 0x1724565412b877a 0x17e243805e877b)) (q (w 0x27ec08981911879 0x316c5074113821e 0x20c59941918106 0xb643ad44399252) (w 0xe041a242d9900e 0x7f611d895303fa 0x113612d8add0b15 0x9d42cf81850405))) (q (q (w 0x3ca0c2c5c50266 0x80e0ef824f033a 0x80c44c822304a1 0x80e0bf888f16fe) (w 0x1e9c16d86d11345 0x1c143d480eb18fe 0x1fd2127c01102fe 0x117c051445b811a)) (q (w 0x295c0b5873b06f6 0x234386416b9346 0x2c422d816b08bf 0x1c442a80f913ba) (w 0x268c3ad416b8022 0x440b586ff0eb2 0x211c33b886301d6 0x93c169864f0ca6))))) (q (q (q (q (w 0x25404581df03c6 0x5fc4478203011e 0x116c133845e82d7 0x2a9c207864f108e) (w 0x116e03881a50546 0x116c38f82671075 0x93c0b580eb1966 0x23c04a808b03c2)) (q (w 0x223c0ef81e30406 0x80c04a804902fe 0x12445381188093 0x22c005808f0902) (w 0x1262408a210406 0x7e401a82c500dd 0x22a4448862901a6 0x2dfc0ef85cb12c2))) (q (q (w 0x171c447808b011e 0x80c0bf800b0902 0x15441e7886c806b 0xd401b81c112c2) (w 0x1242e382330b96 0x80c038808f0016 0x5fc44781e1034a 0x2540a640358902)) (q (w 0x1c6424685188093 0x1d5404080750022 0xa742eb807d0702 0x1db440787a30a9a) (w 0x51400a80ac80df 0x2060ac82d080eb 0x25612c8077028d 0x1d2069c02502a9)))) (q (q (q (w 0x69430d813312f2 0x1c42018074828f 0x179c50780f90022 0x20d40a3828d0c8e) (w 0x1e8c0fd82a30a9a 0x94c04a871918b2 0x5320acc2350d56 0x3e4008816b80e2)) (q (w 0x25ec32385e7141e 0x20a462c87a302b2 0x79437b814f1042 0x3e40388a0f0022) (w 0x179c20b864f059e 0x1e8c040897b0c8e 0xe403e414f98b2 0x9540a785d703de))) (q (q (w 0x3ec07c82cf04ae 0x191c20b85e70c9e 0x1db4407897b0102 0x1bda0a7cc590f46) (w 0x1f4201803900ea 0x283c07c801100e2 0x1bda03ac76d01f6 0x51c012801f0026)) (q (w 0x17b427d871902aa 0xa343b6880f0c32 0x183c30986430bea 0x1aac16485d700ea) (w 0x1db4407825304ae 0x1c6462c81fb046a 0x153414f829d012a 0x1e8c0a782a3106a))))))) (q (q (q (w 0xa9c0dd85b08027 0x8c02d8000803f 0xc2c22183a68003 0x28404f8499093a) (w 0x8c31e8601119a 0x47458b823b13ee 0x2f4020405b80ee 0x233407c8499093a)) (q (w 0x1dc08e86010bce 0x110c2a189e48083 0xe041708201017a 0x1a42fb85f90c62) (w 0x27c187805d0752 0x17610b811d0142 0x110c18481fd00c9 0x3e424c849d017a))) (w 0x17f430188470d42 0x25542c6821700ba 0x16c02086cf0c7a 0x1761f6811d00ee)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26127463994133958726140578880025575451838367604751),(1,1728663),(3,1013397887625928849),(8,14362820694),(9,39050494402023955194540573574253772831),(11,15032827937),(12,1121518917392867442),(13,1153045214564425881),(14,14362787926),(15,114859537981668596111482906),(16,708176664100139236426242064415),(20,52174531574135881825911143057186021425),(23,69288159443515199456957103638206169105),(24,2810231494173581971841821851812857169119207456),(25,100065826226209),(26,15772426423),(27,10604478497),(29,10738720921),(30,141299459285046),(31,842273747176202390),(32,71281879755114352782148243267682295833),(33,401447),(34,1139532211961094177),(35,14228750536),(36,1761463),(39,9003069580891253350514),(40,139103322177696),(41,539798076791228337436114542617),(42,1153045214430232721),(43,2515308503280075556285756197109812),(44,623991301299312499258460430386),(45,16617317566374688207582504735411003417),(46,164713282907300581937537245383196120678425),(47,777497377402035896648162828338),(48,19109802627395240610011181250072821792),(49,1022573837773095336522956595222),(51,247616118444883924500303011850),(54,15101206689),(55,3772805504495305943272654243029002),(57,9445854491254625575026),(64,284745856294081232413839851546),(66,1010272715659251607974130942004),(67,119311441690777),(70,86446867058549563322531871),(73,633901471628269403225032302707),(75,139103053766856),(76,4422025862299828705672540457263126),(77,1135009922649309238),(78,15101231313),(81,1013430877135978650),(82,9298217461876584759320),(83,4543799557759496850596632258363447),(84,36574286156377732552253472),(87,1058469622188793970),(91,15503646784),(97,8486340029203354198075),(100,86748618348615918531379222),(105,32040223802813787805122575),(107,309514329630138465305336471574),(109,14362828983),(110,1499200),(111,9335174020214560301213),(112,9335174024612338540658),(113,8154397715624180719752),(114,129205167095980),(115,284755831075917288663650066470),(116,9003029044096224927858),(117,2039991),(118,9187577553475373555912),(119,136904298930380),(120,1058470172212813938),(121,12081004712),(127,136904701567180),(128,15503679603),(129,87971601793177),(130,276878198151856822737083150989925393887339331652485154),(131,14362001441),(132,1008889883777048600),(134,127006882013353),(136,8670956120072355299442),(137,140748092833825),(139,3579078226246335963158),(140,86871620321313),(143,16711999657),(144,76473745587110128620609650),(146,15618134144918795098628340549300783997374550070572158332174353),(147,11806208973589243469849),(148,23386847406277836024879049314708425210182423019542),(149,71284395073505132211378290059744043040),(150,17248256028),(151,121510733349021),(152,1042415332197220121145642467350),(153,136903761952921),(154,6937138747478536632510602201718809),(155,9298276029017134923869),(157,1761439),(159,1860004240370647062),(164,1053965472469549145),(165,139103053611165),(166,1761430),(167,4422025842051427991242827786092575),(168,1842004685469507611),(169,390685533868453739341021435892113250443290),(170,32040223802813787805122570),(173,9445746397715736297629),(174,338958460259231853645358888182902784475154),(175,309512515282083774287235506198),(178,1004389588792131648),(180,77380587606845629087981725),(181,1761303),(182,12281839674),(185,179227241021511),(186,96723363845178457974505504),(187,129205167005841),(189,123705796796561),(190,1040434330609311913),(194,623997043955502846148334526579),(195,1349350269887736214376939605601358411091664922),(196,41209759550164439123129315812410908698),(197,1121520017105748125),(198,9187537021628348473458),(200,26297162157928485549760538),(201,15772475611),(202,11806479223652350337056),(203,15436283928),(205,9445854480806312337577),(208,30908242676918713102727459530913218592),(209,626472923997180124048473301106),(211,12618117929805699014681),(214,129208119943282),(216,1053944579198648486),(219,284758249185828961997027688479),(220,1040433231030558870),(221,1414190210337841178),(223,9335052420824927125704),(224,138550948626493),(225,4746655842957007361353084870336603),(227,1035950520043053145),(228,76473561124172989071786152),(229,1058470170803470504),(231,104576695600647841765367834),(233,1139547609688113266),(234,1139547609687761010),(235,10671571097),(236,71952822258515839825075375197525598240),(237,871585956698595177194806755360),(243,123616834470152191827386402),(244,11806208971389213605905),(245,11437526309087280939033),(246,36574175444400187866800160),(248,14564384979),(249,623987673119901099171604856862),(252,12148154512),(255,11289920813158069854226),(258,100617462112370),(259,102816485367922),(260,8486511197880870289497),(262,96722330548286601841868832),(263,118209983733875),(264,963870386419859479),(266,1349350269887736214376938461898709597021224982),(268,3166841946426044148029137236295895989476368410),(269,7626493056676983223126425174900808),(271,63140865398124028221031242144504447048),(274,128653061922840),(275,102266863558771),(276,849264650346164774728439889952),(277,8191340768109532520602),(278,7969808679346279465096),(280,1017936123883069554),(281,1058472919313989746),(283,1013428127685329010),(284,11437499272096421175334),(289,138554237534427),(290,127006143873207),(291,86446866914381592246091807),(292,10588976087196683132960),(294,36573843362474465589395478),(303,11806208973589042167833),(304,846779545558401138),(310,390675230262331359236638561804768478748694),(315,7896035217149193814039),(317,136351858475181),(318,10738720922),(319,3449203),(320,37783101264017565484982304),(322,6491138682434297600114784385359897),(327,5030428816701378991707253570256921),(330,15772475506),(332,14315123814493904920648),(340,134705946517685),(341,1400686012351053880),(345,2515266397298923009770605854867484),(352,9335174026808475754610),(353,86868935581729),(355,224852409729034),(357,1032479775902164654429017956383),(358,98967926169768),(363,29318849468124207614500886),(364,1135030262003892257),(365,1950149902479065120),(366,67103500542403732950991004),(367,837770698042974323),(368,1805998431794724936),(369,1666451723256750181),(370,14228791441),(371,13023964301730452537376),(373,15772426452),(374,1017933926738837618),(375,130307027796170),(377,194620672491619),(379,123155503128600),(382,12987462705919008931872),(384,6937138747480824195424324179132471),(392,15772377242),(393,37783174906860529969782809),(394,136354945843366),(395,2535588436701306498061954705743904),(396,15772115098),(397,30409133005208674505372812331022811162),(398,999917328736559254),(399,307039356319764441765379637276),(401,15772000401),(402,15101288653),(404,1139539913509396685),(406,1787984033285242952),(411,1824012830304206920),(414,824256050064777366),(415,2547993),(416,1013393482733314071),(417,129207784546445),(418,1747451636638908488),(420,123705729720474),(421,9335174026259726737522),(422,1153045214430691540),(423,129207314882764),(425,14564114486),(426,136355146301553),(432,38093241262706934047789485999509050500698362560534),(433,138554237534395),(436,129206173704365),(437,26296534919090934823247901),(438,119861331804371),(439,1121520016703504534),(440,1121531011081502834),(441,1837523629186318408),(442,11806974655895244832800),(443,27506087995559712257204246),(448,213857293451274),(451,15705366714),(452,6862900430689249206302),(453,35560540677029360042707556189195206686),(454,120410819158130),(455,36272091640008665385730100),(456,616561847453640484917636472862),(457,8191340774706736480371),(458,15503917271),(459,1058466323384975474),(460,1917158),(462,11806461178467179749408),(464,9150404801458388541468),(465,284753715345052498618726211606),(466,1499312),(470,9335110969269954429130),(473,33853944816845430664527916),(474,30908242585300873994083168421199208470),(476,61356379956211997005307926),(478,626472924513693461712236642456),(480,14429708442),(484,9335110969269954470002),(485,15772344507),(486,15053106169082507141192),(487,4421956529798799172582221770121238),(489,1139547609016713330),(499,136355147202680),(503,29233222134314316329594321042099601097795785900042),(504,15705260122),(505,16644915320),(506,14966808759),(507,968391028141899890),(508,9187537021625865527410),(511,1121516168412733555),(512,18136064199188913963876374),(514,15052993577442018517068),(515,708176663915671796788658708502),(516,623991301299438564312959287328),(517,134702725243050),(518,153132284009111562),(519,27505276271257128777539606),(521,16644391032),(522,14362001467),(523,3383611),(524,16644530296),(529,15772377303),(530,15772377289),(533,981886983817388059),(534,121510397894811),(535,12617969311018801094687),(536,83569393803297),(537,626471413024373048698392109170),(538,8670969634721743126733),(539,123160268832801),(540,1053942378966736919),(541,15436824666),(542,37782916774043986778521632),(550,7626953570371634206016490975977494),(563,1135036313882042570),(565,240186967199498103152007438358),(572,123155906691105),(580,17181663391),(591,6641625090540633333793),(593,8486322015906839584791),(598,1035907085977788447),(600,11806208974138261200928),(603,129208120270962),(604,15705358563),(605,15436898419),(606,15705333875),(610,3793263718511453111298992850067481),(612,6937198168602709920719459677266008),(617,13651694059681800183858),(622,2535541388329872973888874172645402),(628,86441553801713007995387935),(630,15704752156),(631,13282160193960348811304),(634,94905288935630121780789279),(635,128108541313192),(636,136355079848104),(639,126035128903319903525101618),(648,1400651923061030938),(650,36574175444400737622614048),(651,136905640812658),(655,127005875183673),(659,1139533315029967005),(660,15436316700),(661,1135036313881641130),(671,139104664068210),(672,9445854480805909438578),(675,134155586912370),(676,134154512908402),(679,134705409581170),(680,10604134430),(681,1099002567986659442),(682,1135041810500321395),(683,139104933027954),(688,11437733493362508881970),(690,26296202859679909463449626),(691,517286689366230118061172669833153459150879),(695,1139528917520367730),(696,1058473471284658290),(697,12987016787981905567776),(701,29319808829438023770046493),(706,859166961513258265664530341919),(707,206716307021912),(711,15772115095),(713,129206576586950),(715,12987052816778924843040),(723,9445854480806043885682),(724,128657893761120),(726,37783211994006760236449824),(729,1884267),(730,136354877866097),(746,4612122915974116999197),(749,136904701427881),(752,15089887040847405711394),(753,3449143),(754,1017933376915914866),(755,3514655),(756,3547451),(757,633900564749405747211666915480),(759,1135036313881641003),(760,633901471628264917769494528115),(767,3449113),(768,3514649),(769,3547417),(770,309519770017737215563647942678),(771,3416349),(772,128657491574943),(778,1121520564580032626),(779,3547423),(781,139103993176234),(782,127005942538393),(784,3187043),(785,1139547609419415666),(786,102816686727282),(787,846779546565165170),(789,1116992773347090489),(790,1072112597870639041122626953241),(792,3186995),(793,136351656902713),(794,702645114417717281),(795,3383607),(797,29319845686869884500394006),(799,3547447),(800,1418687215110324256),(801,3416379),(810,11437274089915626496022),(812,3547457),(813,3187015),(816,3318087),(817,9335174020214291865753),(820,76473561115163589048770715),(821,11585253399457786454071),(823,32040223946946570214768650),(824,1139534414742806685),(826,6863017558368784269427),(827,3383639),(829,284755528881373903497283764246),(830,3514711),(832,1139547610761625714),(833,29319808829440772280672285),(835,27808651527885493341773846),(837,3514715),(841,127005942538416),(842,3579060201952221806617),(847,1121511768487010418),(849,37782326473739374294351901),(851,9335061411529963667552),(856,1135030266030686301),(857,1441245343609454624),(858,15704998054),(859,3416435),(860,128657760403654),(866,36574286205931623916429337),(869,15033229408),(870,10588976090494949449784),(873,127004733939783),(874,1099002568859426930),(876,3416445),(880,3383667),(883,6936818044912748806259),(886,12987070831177367224352),(890,16644882552),(892,9003029023753044934770),(909,9003029023752843591794),(916,1058472919582482546),(923,9335106466218002260082),(951,626465065610260106654147494003),(963,128655075106870),(974,837768498281513018),(976,15704997946),(978,9335174026810422042738),(990,9445872497403442208882),(1001,10552541996447690915854),(1004,1103484725190959258),(1006,102266863534195),(1008,240188176162134633739417026586),(1010,9298122867041077305433),(1013,981883686357368922),(1015,15704719384),(1017,9150593986729276547159),(1033,299616249482075199291347124249),(1036,129207784284330),(1055,1058439931279917086),(1059,3383583),(1060,2629919),(1061,19647258430245742634549270),(1063,9150621011629736509529),(1064,11437373169657520209951),(1065,1117015863091658841),(1066,10551947470165694996502),(1069,2097367),(1070,19647110820264355939172366),(1071,33853022344527157685223464),(1073,3449209),(1074,36574175444400737622622240),(1076,15436873824),(1078,15436562490),(1079,10551947470165694996494),(1081,29319698112917294823981078),(1082,36574286124867380379582496),(1084,1059731987518848873676346228762),(1086,12550651934),(1087,299610809352780439751368302624),(1089,8486484160886587252763),(1090,129205234262170),(1092,128657491845321),(1093,1630378),(1095,15772115110),(1096,14899847366),(1098,1884224),(1100,12349530262),(1101,12282405017),(1102,1139534415279677597),(1103,29319845686888028321480733),(1105,871575682010008341325995057232),(1106,16644890846),(1107,123709957914769),(1111,11437526296992653131814),(1115,1153060609203740843),(1116,2629947),(1117,309514328670813196232205615135),(1122,37783211944481459865616416),(1123,1139513522008596634),(1124,118208238706841),(1126,3514721),(1128,309514329630138468605683433504),(1129,309520072249192106574746091552),(1130,102816485294234),(1131,3383643),(1133,2842939),(1138,8043744286519219970071),(1140,127005875372202),(1143,136904701657257),(1144,1950094376806252576),(1145,127005875183761),(1146,8043618185727237677083),(1147,12654984380961251581974),(1148,16926990787607296603275286),(1149,3449175),(1151,26599578080260235488083990),(1154,1292563332980850710),(1155,76473745573595479300038825),(1157,9150593984536427307062),(1159,1117015859333111863),(1160,1117015865104793657),(1163,127558852821161),(1164,10671571094),(1168,3416411),(1169,12765664863547799822362),(1171,1153045214564819104),(1172,15704768542),(1174,1135009371148263485),(1175,1445706064028319770),(1177,129758144512187),(1182,15503966416),(1183,1139547609688113333),(1184,37783211921949166198521888),(1186,14899929290),(1187,14899789905),(1188,102816753819802),(1190,571983612040409045366091284506),(1195,65288783476248604570755222),(1198,37783211921946417352228890),(1199,1008892086827352125),(1200,15772377286),(1201,128658296979510),(1202,352295),(1205,819742001720664094),(1207,309519768837001462063827255318),(1209,1153060608667254965),(1210,1548461),(1211,1392809),(1212,1392791),(1213,11585073225236054728730),(1214,1693481561116835896),(1215,1396207697464320022),(1217,14966013982),(1219,999917878962102422),(1220,123709488177302),(1227,851282596235452572),(1228,12282306713),(1232,13872496542762007986201),(1233,113643639274792352479641625),(1235,846816880043695580120248672326),(1236,284753715308100463677694885914),(1238,1153060608667230421),(1239,12987016787981636993041),(1240,309521584070535900715809177632),(1243,1153058410180837545),(1247,10551929440923711389721),(1249,27808651491856696322809878),(1252,113643491624268673533354039),(1254,26296202859679909463449614),(1257,29319698144468883111936022),(1258,1414215499172503594),(1260,26599578080272879938953242),(1261,29319698112917294823981070),(1264,14898831435),(1265,12765709902292852490266),(1267,35063091961364546388115530),(1269,9445872510600199233717),(1270,139103993348301),(1274,1396214294534086678),(1275,16926990841650492131721238),(1276,86871083188257),(1277,123155906789409),(1278,12215115830),(1279,12986944724889504055321),(1285,12349530290),(1287,10551929453568162258970),(1289,123155906428961),(1292,2040033),(1293,138555109933278),(1295,134702725243034),(1297,96718677800160054364004384),(1298,128657491804319),(1299,819754099772031030),(1300,9445854496202360815783),(1301,15772377169),(1303,75263491412736369298186390),(1305,36573843362462369485094944),(1307,111829881506892948957519927),(1308,13960298655),(1309,13557612703),(1310,539769061058762446553242501160),(1312,18943527341844850648433164718503567378),(1314,27808651527870649867649046),(1318,9445872510600199233693),(1321,1135036313882026188),(1322,12618009843415447429145),(1324,348491185024837405443428870524907521572886),(1327,13651113095330674655303),(1328,15772475579),(1336,1878069771875745884),(1338,1042415336882693115867868577814),(1347,1540347076943732806),(1349,1860102650487038022),(1352,122060287959199),(1353,16980582622),(1357,136904701657289),(1360,9445872505652397031597),(1362,11806479192865622130720),(1363,11806479192865622065184),(1364,1139547609687875765),(1367,9445872505652396794013),(1370,42540346759578081664725561123516235798),(1373,1589821252104175642),(1374,1153060609204125869),(1380,15772377296),(1384,61816607172050968150277726847409750098),(1385,127005405561001),(1386,134705946779861),(1387,15503966410),(1389,103375185313602399407587400),(1393,55917283778202527154577440),(1394,4543804506496306420908334125318288),(1395,10551929453568162258958),(1397,129207717552273),(1400,19647258443765338347929626),(1401,76473745609628124609700009),(1403,12987052816778589241376),(1408,9445854489054595588249),(1409,34760233285634986286137366),(1411,8117288054694178029595),(1412,12618090910408166268950),(1413,12618090910408166268998),(1417,2072801),(1423,111611974123661),(1427,14497276087),(1428,127005942538390),(1430,138553901154417),(1432,57128644878783260614418486),(1433,15704965174),(1434,12214657078),(1435,15436529718),(1439,129207784661162),(1441,129205167079578),(1443,111829918476942290041921591),(1444,1441943),(1445,73752739939530917873901651),(1448,981868287690743863),(1449,15772213435),(1458,10738720918),(1460,810742502202261534),(1467,102816753819818),(1469,127008760971335),(1471,12483666086),(1472,15705309280),(1473,139103993348269),(1474,12550774938),(1477,15436333086),(1479,129207784521915),(1480,1441961),(1481,15906218150),(1483,128658296782878),(1484,8634085150470546735193),(1486,7896044216647773003834),(1487,1892578),(1488,7895909108658951888924),(1489,1153060608666992733),(1491,136355079921832),(1493,1008923974476701785),(1494,1117015867252736089),(1497,8634085116382599127127),(1499,616564568016516616730908983448),(1500,1035952721482965170),(1505,1013430877135913114),(1509,1008903634921177121),(1510,8670951602728899690652),(1512,102816753819675),(1516,309521584070549423609117614102),(1517,13960265887),(1518,1499306),(1521,11437499272096421175318),(1522,1121521114201645228),(1523,810742502202212376),(1525,8486484144393913065499),(1526,11811512359),(1530,77380440032882043422941354),(1531,963870386016215063),(1532,1053965465220816927),(1533,1008905284121591904),(1536,123160268374046),(1538,8486213926217247629345),(1542,1414221546419273754),(1543,138554170458236),(1545,128658297012282),(1546,128658296766492),(1547,128658297274458),(1549,284752808613717738307371589654),(1550,1117015867252408409),(1551,9150593984536695742522),(1553,123155906756641),(1555,284755528844466903997535723542),(1556,116561924391024),(1557,1035914782559707169),(1561,15705358400),(1568,15704998071),(1571,12765561280206010277919),(1572,1008926173902356513),(1573,1053965468711075873),(1574,15975443353523980730400),(1575,1117015863494377505),(1578,1035907086716248113),(1579,1116992773749678110),(1580,981886980864598043),(1583,11806956639297712128032),(1584,1012665177679264893948108488729),(1589,66498631664601462463430801),(1592,103371201321300479883870230),(1594,12765664862997775466522),(1598,1035951070201561121),(1600,128658297323616),(1602,54102640413455298880331802),(1603,1892522),(1606,1116994974383554617),(1612,15772115113),(1613,15772025005),(1614,15237447501882203758617),(1616,1008923974476628057),(1617,9298167939323516395550),(1618,1384593),(1619,554634920073753925085416341529),(1622,12618009843414642122777),(1623,2535585955985303143781221217329166),(1625,9150296712868308394014),(1626,1630384),(1627,16913318012),(1629,6494033124652764831889),(1634,136904701304985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f4423885502d9 0x2fc0b64065823a 0x110442f40758eaa 0x12640de818f0886) (w 0x874327869705a6 0x3e4425830b108e 0x28404f807510e6 0xfb43aa811d00ca)) (q (w 0x48c3a040658f76 0x236c49140758f22 0x4f408540778516 0x16fc651407d8906) (w 0x73414b4095887e 0x6e4594411d838a 0x22bc4b2828c828f 0x25ec45c839c82b3))) (q (q (w 0x22bc5f6828c831f 0x8e20dcc63d0c8e 0x265a0dec1a50a22 0x5a42dd88e90576) (w 0x6045c985c5116e 0x9e013840c82d3 0x24c579827102f9 0x66c48340938b8a)) (q (w 0x32ec079417d8b8a 0x27ec23c849f194a 0x88c2a4419b821e 0x1d43cc41e5845e) (w 0x7840ce82cc80eb 0x14bc161419d83be 0xf420fecc7d03df 0x262417a82018006)))) (q (q (q (w 0xbd402342038916 0xf540f883d6842f 0xc08541f18916 0x14d4538410b891e) (w 0x20c27480d70c1e 0x12741828066843b 0x20c60d8067885e 0x19f42b289cd0046)) (q (w 0x7ec428863d119a 0x18fc4fa8548845f 0x126443a86a10aba 0x14b41918b988473) (w 0x1c3c24583670dc6 0x12cc0e58b98849f 0x107c2a283210a02 0x122c385870d0706))) (q (q (w 0x126c34b86e111ae 0x11424381cb8e1e 0x93c0b08575087e 0x15742458bad0aae) (w 0x2abc2968bb2808b 0x1c340e584470dfa 0x1c2c2ba870f0b8a 0x2eb42ab824f02c2)) (q (w 0x11417b855d0916 0x122c38787e5090e 0x1bfa022c48b1942 0x1af430b84e9091e) (w 0x586245870b168e 0x328429688851731 0x1bfc1088a450162 0xe0c0b08b9d091e))))) (q (q (q (q (w 0x1c3c245870b0e1a 0xbdc0b042718e06 0x2d45d041618e1a 0x1bfc10882bd148a) (w 0x2e7417b848f04e2 0x5f4381870f02c2 0x1c341c183d9175a 0xe2a0b0c48b0e16)) (q (w 0x1af430b84e9091e 0x2e62138c48b168e 0x1b9c650852d035e 0x1bf41388b9d057a) (w 0x58422384950926 0x1c0c385870f0e1a 0xf642458bad02fa 0x15d40228be7090e))) (q (q (w 0x1f945d6855d0aae 0xb4a022c70f0916 0x196434b8ca10ae6 0x1bfc623868d11ae) (w 0x1142cf82530e1e 0xf642458bad0b8a 0x58638382f70e1a 0x2ddc13c816917cd)) (q (w 0x2e6410481af09e2 0x2e74650852d0a5e 0x1c3c3f2848f02c2 0x1144db859f0b36) (w 0xe0c1ec85c5175a 0x5a6245870b0e1a 0x26dc49f8abd17cd 0x121c0b4417d8b8a)))) (q (q (q (w 0x1f94022817d087e 0xf642458bad0e1e 0x2524216869e82d3 0x9c636a848b0392) (w 0xa6c1208b930b75 0xdec1df884b07a6 0x1c2c37f8161017e 0x9c4382843f04a6)) (q (w 0x2f9438682f7136e 0x1f940be81690daa 0x1714022859f0e1e 0x1c1c1ec848b175a) (w 0x7dc1e94241891e 0x58405f837b13ee 0x10fc12986ff0422 0x26dc0be82710e0a))) (q (q (w 0x5a417b85c50b3e 0x2eb438787e5008a 0x1c0c38683d90916 0x12e20b0c48f0482) (w 0x79427880f30f4a 0x5842138429012e 0x26dc0be81690daa 0x1f94022859b0b3e)) (q (w 0x122c5d683d90b8a 0x3ac5d640458e1e 0x252413c41618916 0xf642e2859f136e) (w 0x32820b4c48b175a 0x15740e58be7049e 0x2e7405881690fb2 0x291405a86fd0d0e)))))) (q (q (q (q (q (w 0x1c3c222870b0706 0x122c0b08211008a 0x5f624786ff0e1a 0xba40a4817715c9) (w 0x1f642aa83b70776 0x2c405a86fd02d2 0x1a1c5ce85a5148a 0xe0c02284450422)) (q (w 0x123c37f870d0e16 0x5f40b0848b0e1e 0x6340e140b585ee 0x17142d381c701e6) (w 0x114387870d07b2 0x122c5d680b50032 0x13f429a83b282d3 0x190c36c821f003e))) (q (q (w 0x270c06b860f0662 0x1bfc10880bf09d2 0x1c2c1ef83db0e22 0x5a42478703088a) (w 0x114386870f1756 0x291200fc48b016a 0x145c1bd859f17a2 0x5220b4c5c50d3e)) (q (w 0x1c3c00f8b9d014a 0x2d424580450b4a 0x1d2a00fc48705ee 0x1ec412c848f0c5a) (w 0x188c2ab8270808b 0x2eb4075801c814b 0x2d600f83e30916 0x112052c0a503a5)))) (q (q (q (w 0x1dfc24587d5040e 0x5261608b80808b 0x98c552812708ad 0xcb412f85e10d1e) (w 0x211c199864f06e6 0x1e41bb88550d0e 0x193c258840e824f 0x21540938847053e)) (q (w 0x1fe43b387b11846 0xf94093c74b00f2 0x123c3f3838307ba 0x122c05a87d5003e) (w 0x2e64136824682ef 0x9643ea88010a5a 0x1d2c03c87e70706 0x122c3ea801f091e))) (q (q (w 0x5dc3cc81610efe 0x308c05a87b1016a 0x88c5a54161891e 0x171428b81270b3e) (w 0x8320bbc48b0faa 0x13d20a4c6230292 0x5244038aa51482 0x1ec4093825f070a)) (q (w 0x3cc0d987f9046a 0x183c321801902ee 0x1e442a88470c9e 0x1e643f3848b0faa) (w 0x329c40341278e96 0x211c32780bf0292 0x122c3ea807910aa 0x49c3bf87990fce))))) (q (q (q (q (w 0x1e640bb80f30e96 0x1f9c3ea83e507ba 0xf6400f848f016a 0x5842458bad0032) (w 0x49e2478c23090e 0x196c5d9853102e5 0xf1c5bb8345035e 0xdec2cf867f0892)) (q (w 0x169c28b804502d2 0x1f9c3fc85c50d3e 0x1d2c03c83dd07ca 0x201c3ea801f091e) (w 0x2eb400c8127014a 0x58405a83d90916 0x634104401f890e 0x2eb4296852f1732))) (q (q (w 0x328424381610916 0x2eb400c801f01e6 0x308c245848702c2 0x287c2cf401f891e) (w 0x6da022c5c51292 0x2fd205ac19109aa 0x49e2e281af0552 0xc7a00fc481003d)) (q (w 0x21943ef4149866a 0x122c3ea87ad04ce 0x134a0b0c48b0fc6 0x1ce44638a4d03ee) (w 0x101c058843f026e 0x26fc35b867b184e 0x19fc33c80790c2e 0x1fd424784c90eb2)))) (q (q (q (w 0x58424585c5100a 0xe0c0944169803e 0x180c1f741298b8a 0x1fc20b9c6590c2e) (w 0x99c43281778252 0x22520e1c0b702fb 0x20d20e1c1c302fa 0x1fda0e3c26717b2)) (q (w 0x21940e387971362 0x3740e5c01f04ce 0x1d520e1c01f0386 0x74e03c8743051e) (w 0x7c0b081690386 0x7c0be41c3891e 0x5a400f816101ba 0x1f4c00089be82fb))) (q (q (w 0x175436886170c06 0x1d943a487f71346 0x7c1338865038e 0x1ebc30287c08003) (w 0x7c0b0817d0002 0x74c0e1828302d2 0x5f6247801f02c2 0xf0c05e81730cfd)) (q (w 0xe0c03c881304ce 0x1f9c247874b0f62 0x5a40be87670ff2 0x586243801f02c2) (w 0x231c0fb863300b5 0x283c42a80b10f4e 0x19ec30b8739026e 0x1d6403d867f0d06))))))) (q (q (q (q (q (q (w 0x1dc43c6848f0992 0x7400f87f5102e 0x7202dc48b02c2 0x5a6432848b02ee) (w 0x5a40e582830001 0x84400e801f0c56 0x1d7c02e40018916 0x107405f84c10132)) (q (w 0x19ec6138813049a 0xcd411740998706 0x18f4466812b13fe 0x1fa43be879717c6) (w 0x2c2204cc0990eca 0x1cfc3a4874111ee 0x309c02e40998132 0x1ebc3b087770f66))) (q (q (w 0x206c02e412b8e86 0xa0c09541698ee6 0x84400086330132 0x122c0b0801d003e) (w 0x1ec2000c48f00b6 0x193c2fe861707de 0xc0405e80630cfe 0x204c362821104ba)) (q (w 0x123c3a588050efe 0x43b387f90fce 0x122c0b0801d003e 0x1bb2000c437090e) (w 0x318404f405b85ce 0x17e41448069053e 0x18c4170837303fe 0xa641be8385066a)))) (q (q (q (w 0xc141e1825f0932 0x17fc47d864f0d2e 0x211c34a88730c86 0x101c05f860f0c22) (w 0x1dc440b82350f4e 0x1fd403c81170f7e 0x122c3f180db0eb2 0x1e40324063891e)) (q (w 0x99c43280110eaa 0x7c000806301ba 0x99c43287f10916 0x400f806301ba) (w 0x19613384c480c7 0x121c24783f500c5 0x218c4be857080c7 0x215447f861105e2))) (q (q (w 0x1a66008079017e 0x2014133848b0faa 0x23fa04cc7e70f62 0x1e405f88550d9a) (w 0x1f543fe848f0e96 0x2645c040dd8916 0x400f879901ba 0x1f9c3d8880504ce)) (q (w 0x194600409980c6 0x122c3ea80010132 0x121c03187b1100a 0x8cc4124063886e) (w 0x23e4178816f09b2 0x1d62032c0bf13b2 0xfcc3fa8065091e 0x7c3c687a700f6))))) (q (q (q (q (w 0x18ac245801d0002 0x35402e406580c6 0x1e6c053874100bb 0x62204cc7750ebe) (w 0x74095c75518b2 0x219400087f10916 0x18c315801f00ca 0xdec64e4065891e)) (q (w 0x58624c82390d2e 0x1aa429c84d109dd 0xdf422183370436 0xc141e184990dda) (w 0x21cc43188fb0d2e 0x2fc30888470d2a 0x1df43ba873f10aa 0x5ce12e82690f02))) (q (q (w 0x184410a88630b0d 0x15a0bbc855017e 0x161c4d082210616 0x27c05084990dda) (w 0x19dc30186970d8e 0x1ec65689d30cfe 0x2640bb874280af 0x122c00e81730eee)) (q (w 0x7c10887bf0f5e 0x19424580630002 0x195c1ba4065891e 0x1dc43c687590082) (w 0x10631587f5102e 0x154203dc8650f11 0xdd43278847048e 0x10403d848b003a)))) (q (q (q (w 0x18ac0328001003e 0x2ccc020c48f00c6 0x6242a8407b80c6 0x171452c841b0133) (w 0x122c00e843f10ca 0x27c0b4875a813f 0x5841418445088e 0x1ec1f8848b003a)) (q (w 0x400f82110832 0x18c31580650916 0x1dda020c48f0082 0x1d0a03dc04100c6) (w 0x1d843d9816500ba 0x1ec247828304ba 0x10403280010f7e 0x372020c0410f5e))) (q (q (w 0x743f3879900d2 0x2e043bf825d0916 0xdd4424824680bb 0x122c00e874b00cb) (w 0x2e0424787b10efe 0x20143bf825d00ba 0x18c000801f0082 0x10615c82608003)) (q (w 0x123c61184870001 0x36c38240018902 0x18ac33f861710aa 0x1c2c38e81291612) (w 0x176000801f0916 0x110c10d85390e31 0xc141e1849906fa 0x21cc43188fb0d2e)))))) (q (q (q (q (q (w 0x2fc308884711fe 0xaaa031c5a510aa 0x7dc219823b0aba 0x85405888c7052e) (w 0xaf406d87030c66 0x1c4402e80630e0a 0x1c1c245870b0e3a 0x7c38681170dfa)) (q (w 0x1894315405d8002 0x2154382837504a6 0x19ec35086590c2e 0x17438f84450dda) (w 0x1c1c245870b003e 0x1c6202ec0010e1a 0xa8418d406390ca 0x5fc13b4069888e))) (q (q (w 0x18c245821104a6 0x4383871d003e 0x18452f8b0a80c7 0x19dc22283830abe) (w 0x1ee37686970dc2 0x1c3c084806300b9 0x120400086ff0e0e 0x23ec22683c280bb)) (q (w 0x18e30888630bc6 0x1fbc247848700b9 0x196435940018002 0x2e0202ec5c5116e) (w 0x1a8424c87fd096e 0x17ac36a825300ba 0x17142ab81d5087e 0x176000801f0916)))) (q (q (q (w 0x27e34981c517b9 0x122c2ab82bb0779 0x18143d440a18002 0x111434340dd8f2e) (w 0x3ac00041098706 0x26fc05e83ee82c3 0x196430b860304b2 0x1dd43c8875f0f36)) (q (w 0x1e458483a30cfe 0x179c32783ee82d3 0x18f431b80bb0c02 0x9640fd8be313ee) (w 0x1fa43d7877d0f2e 0x5a603c81690eca 0x40b9c0730f41 0x136c606417d8b8a))) (q (q (w 0x151c2a4859d03ee 0x23ec1e1837b03ca 0x215430786110c86 0x7c2e2817d017e) (w 0x145c245801100f2 0x5a403983f10002 0x7c245801102c2 0xb6a0bec5c50002)) (q (w 0x19541a941c392fe 0x7942a4859f03ee 0x178c47d83c306f6 0x428b801f0b8a) (w 0x1e442a886c838b 0xfba0e3c48b0022 0x1e5c5a88285067e 0x8c3b287e90efa))))) (q (q (q (q (w 0x71c03c80fd137e 0x22540e286530c22 0x5840b4807902fa 0x8e00f848b0022) (w 0x20ba07ec18d0f41 0x1ee43ff805d0dda 0xf0c1c2815d0a5a 0x184442388fb0d2e)) (q (w 0xfc45998855017e 0x122c0088001003e 0x2a6c193837080bb 0x17425b87290e36) (w 0x6407984cf01fa 0x78c64d405d8002 0x304c3cb87a90342 0x78c204415d8f32))) (q (q (w 0x32043768c0e82fb 0x211c34b817d1936 0x57400f843b10aa 0x1e402e88950346) (w 0x64011827901e6 0x122c008816102d2 0x8e2408001003e 0x193c638813506e9)) (q (w 0x91c308884711f6 0x400f812706a6 0x5845fb801d0046 0x404011405d8916) (w 0x4d64bb80f280f3 0x10fc2228aa9181d 0x17460b8c810cf6 0x740118001003e)))) (q (q (q (w 0x176245816117ee 0x8c02e80e50731 0x25d4373405d80f2 0x1740b381a900f3) (w 0x17624081610046 0x25241d58bb70b39 0x185c4df80b1008a 0x1a7c1bd83c30cfe)) (q (w 0x400f85c50a2e 0x1162458bf7003a 0x57607981a9190d 0x640118161008a) (w 0x49a022c00100ba 0x1a7c30a84b906da 0x96464241698916 0x225404d80b10526))) (q (q (w 0x2840ee811d039a 0x5a407982790352 0x8c2458161003a 0x114000805d0032) (w 0x1d02011c4870902 0x19fc31f839117c6 0x84412c8a550cf6 0xe0c3a580eb0e7e)) (q (w 0x67404f40458e8e 0x40498b690302 0xacc11e405d891e 0xb3c1698be30476) (w 0x19fc22286590c7e 0x96452a867b184e 0x11402e873f0422 0x121c4c1874b0706)))))))) (q (q (q (q (q (q (q (w 0x1d3439e87430902 0x7c245848f0e8e 0x2e2a022c0230002 0x15440118045091e) (w 0x120421b8023091e 0x1161da873e8047 0xfc202ec0dd0f31 0x37c37e409f831a)) (q (w 0x10fc22284470e3e 0x438c852d00c2 0x122c38584cf0e02 0x28600f80230e1a) (w 0x84407283a30e09 0x1bf45578be70126 0x10fc22284470e3e 0x1c64296871700c2))) (q (q (w 0x7c2e2870d0142 0xbdc38787010002 0x123c37f848b0e16 0x65c24384cf0046) (w 0x1cc112401f8046 0x1c6400f80010b8a 0x63438b40938046 0x640498be70a5a)) (q (w 0x8c38c8001003e 0x12042438023032e 0x7e03182468003 0x8e5f182c90051) (w 0x2014c27512ad 0x14844b9406391e6 0x54404040938b8a 0xfa050c2a303ce)))) (q (q (q (w 0x424580110116 0x1e9c5718674807f 0x5b4080848b183e 0x40c080b71136) (w 0x20c09487a8816f 0x1d7c646877500f6 0x1e5c60f87a70f22 0x7a06ec48b003a)) (q (w 0x23ec638401f8106 0x20c123801f0c22 0x2cc43b7878e803f 0x1d74030807b087e) (w 0x104c1f0801f0efa 0x133c27d80dd035e 0x122c05b801d090e 0x20c094805c803f))) (q (q (w 0x1e9c3c88c8d0eea 0x122c00e8797183e 0x30741f0835480bb 0x37625e8b9e816f) (w 0x89c000401f803e 0x29d430841298506 0x20c0fd838309d2 0x122c20a890b0fe6)) (q (w 0xe0c25981b682a3 0x242c3f9815103f6 0xe020a8c48b082a 0xd9c14c89db0072) (w 0x51402386e90606 0x24c2de80ab0af2 0x42e282bf00d6 0xe621f875d0f02))))) (q (q (q (q (w 0x4342dc850515a5 0x269c2a282f10aba 0x123c2e288fb04fe 0x9c63a40ab8966) (w 0x1a6c34480fb135e 0x2dec4d340278c22 0x5e401388fb0156 0x94c5578039144e)) (q (w 0x1fc391843f0f1e 0x18403d886500e2 0x1e241c180450af6 0x1ddc1a9875d11ea) (w 0x133c2e2877d0f1a 0x122c20a8283091e 0x7b43f8402789f6 0xe8c3fa87af0073))) (q (q (w 0x13ec0a880270106 0x4a42458415090e 0xe8c1f84027803e 0x4a401380b70872) (w 0x123c245801f082a 0x4043cc401f890e 0x9c1418226804f 0x5441d140278002)) (q (w 0x1f9c27d80650f32 0x122c3ea877f0106 0x1ec401389111702 0x200fc487003e) (w 0xbcc4f34027998a 0xd1405e86210cde 0x1574222832f148a 0x198c2cf87a9030a)))) (q (q (q (w 0x133c00085c504ea 0x136c55a40458f36 0x1ee25985c502de 0x206203fc1ab03c1) (w 0x1e740d5807f00f6 0x1dd41c18083008a 0xf6c27d84870f2e 0x2c04245801d07be)) (q (w 0x11600085c507b2 0x49c373897501c9 0xf6402281af00f7 0x188435f8ad0808b) (w 0xd9435b829905c2 0x1104222846b0cf2 0x184041842f0886 0x1d7c3ba87a30706))) (q (q (w 0x2f63c887970f36 0x49c0308b310dcd 0x743be83530eba 0x3ee0d784fb0916) (w 0x1a4415682af08a9 0x14f41708a3d05a2 0x1fc412a8257066a 0x126424e837f060a)) (q (w 0x269c5848c7106ea 0x193c34b82e3085e 0x184442386b711f6 0x3ec04182470c1e) (w 0x123c2678045017a 0x9c00e8581090e 0x1ea022c4fb0916 0x184447d842f07b2)))))) (q (q (q (q (q (w 0x1dfc1c181af048e 0x121c02287e70f32 0x122c00f8027003a 0x15742228316808b) (w 0x9d4331859f0f1e 0x2e8a03dc0010b8a 0xc842ae89e712ea 0x12cc26d850f0b36)) (q (w 0x6ac2e28b830a46 0x313434640bd80fe 0x11141518c470502 0x1ec51380bd0f1e) (w 0x1df43bb87890706 0x122c013801d090e 0x1ee00085c51602 0x13a40db81310c21))) (q (q (w 0x3ee0fd80830706 0x1fdc19780a10809 0x41098663030a 0x2863f4876507b2) (w 0xd9c168829d0249 0xc8c0ee86ef03c6 0x5bc11f86370c9e 0x2843f581ab00fe)) (q (w 0x1ebc3b287e90fe2 0x1ec04181fb01f6 0x42e283d91602 0x9c00e8487099e) (w 0x1ea050c4fb0916 0x37a03dc02706a6 0x2ec20640df8296 0x3e457389af0172)))) (q (q (q (w 0x49604185e7119a 0x95c553810505a1 0x1aec5f1802304aa 0x49432b863d0c8e) (w 0x1ebc3b287e90fe2 0x1ec04181fb01f6 0x160424384cf0142 0x13ec2458027003a)) (q (w 0x1f9c07d877e8047 0x121c27d80450046 0x122c00f8027003a 0x4043a0401f81ba) (w 0x21943aa4023891e 0x8c1418389008b 0x122c3a383e10e86 0x1d64247801f0e96))) (q (q (w 0x912011c48f003e 0x1e45b4407b84e6 0x20fc2e28b01024e 0x4247874100f6) (w 0x18430d8ca280f3 0x20fc03c83d90266 0x1cf424384cf0002 0x123c24587470e96)) (q (w 0xc5a03cc4fb1306 0x167c651875b0aba 0x42e282750cc6 0xc8c0f9407b8e96) (w 0x2c0403d8b69017a 0x1d2c3a184870b8a 0x122c3a389830706 0xa0c24780010eaa))))) (q (q (q (q (w 0x1ee00f802300f2 0xa6c0558645050d 0x6945b480950a16 0x2a8430d80930a42) (w 0x184193843f1946 0x7ec03d83d90266 0x13ec03c80270e7e 0x121c26780010b8a)) (q (w 0x260c1c1874b0e7a 0x123c245801f0e8e 0x123c00f89290046 0x694322828c803f) (w 0xc84259851314ea 0x16140fd8c75036e 0xcc1c180bf0106 0x1d424380631892))) (q (q (w 0x41c00084fb14c2 0x123c62784790916 0x14b45094023803e 0x8c03dcc4b00f3) (w 0xa32011c48f003e 0x3cc32280df0bde 0x12cc54d88ef14ea 0x2fc04181fb036e)) (q (w 0x312419180330706 0x298403a8487004e 0x122c083800109f6 0x123c00f847913f6) (w 0x123c00f807b0046 0x269c36989c88047 0x1b840b7867d0d8e 0x123c51b80e70d76)))) (q (q (q (w 0x13ac4e4407b87c2 0x18dc33e86c715b6 0x5bc33088af0c7a 0x12cc17983150d4a) (w 0xcc0fd875500f6 0x313c03183e112d6 0x21f403a874b099e 0x424384fb0e86)) (q (w 0x260c1c1848f08f2 0x122c00f81070046 0x19bc197818480c7 0x1084079802b0cc6) (w 0xf6c1ef8b01083e 0x42e283d9092a 0xae24581070706 0x28bc09982e50b25))) (q (q (w 0x176c07982750052 0x2c0c4d3807105e2 0x1aec33e868b0056 0x41c087848f146e) (w 0xc8c24384fb0916 0x4013803303f6 0x119c5838076804f 0xa8c1938343034a)) (q (w 0xb6465181850a56 0x2a6c07980df00d6 0x18c01384b311de 0x43c24389830646) (w 0x11e44fd848b020e 0x21f403a874b0e9a 0x7c00080230e86 0x123c0118929091e))))))) (q (q (q (q (q (q (w 0x122c01f801c803f 0x121c02e87408047 0x7ec05a4027891e 0x2fc1c188270f1e) (w 0x235c0ec87768053 0x42462380830d1a 0x7c2e28029088a 0xb7a014c38309f6)) (q (w 0x2062015c00104de 0xac07940338356 0xae000889b01ca 0xfe1f085b51839) (w 0x1d0c3ac8c570089 0x128c0418b34808b 0x11601f80450746 0x1fd43f885150ef9))) (q (q (w 0x9c02287af0fe6 0x8c243848f0916 0x7c25d80330056 0x20c1b0860e804f) (w 0x2fc0148b3709d2 0x8c1c1802b0b8a 0x2e2c00f84bb0066 0xe8a014c01f091e)) (q (w 0xf641a98b8b0106 0x8c247886d0052 0x7c25d80330056 0x7c243843b004e) (w 0x38a011c01f10d2 0x7d44f58bcd002a 0x58c46a840b056e 0x3941b181dd06a2)))) (q (q (q (w 0xcc01181af171e 0x42e28487091e 0x1e1a00ac01f0976 0x8e5cb84a30106) (w 0x5600f80150731 0x123c013c1ef1855 0x7c4348015003e 0x1e3c27487a8802b)) (q (w 0x120400a401f8fee 0x9ac102824a802b 0xa600a80010302 0x1e9c34183d90a81) (w 0x1e5c3ba80a70e4a 0x5400085c50f32 0x1f82015c48b0022 0x1c8c48582a1088e))) (q (q (w 0x5da022c42b0916 0x20c1d0873907c2 0x55c40b821880bb 0xb5c12d82d10c76) (w 0xdac15084470d06 0x211c303864f00ba 0x1140418a0f0c1e 0x10ac2458011002a)) (q (w 0x1fd412d836a808b 0x1cb202ec77d0e56 0x1143bf891106d6 0x116245801100ba) (w 0xb4414d834b0381 0x211c0d8864f03c6 0x3a42ce8a0f09b6 0x150428b807306a6))))) (q (q (q (q (w 0xa4015804504ea 0x4400085c502ce 0x5421581650916 0x18e0ce8b2880bb) (w 0x122c60f811700e2 0x1e82035c7990302 0x1e5c392806b07f2 0x147c432406b802a)) (q (w 0x4439a873907c2 0x400a81650916 0x1de40b866e80eb 0x25343278071027d) (w 0x1ee39682a118be 0x1d4150808b1299 0x10ac02e806b00f6 0x1ae000801502ca))) (q (q (w 0x6434982cd03c1 0x40c0806b04e6 0x1e9a035c05d002a 0x1d60228775014e) (w 0x1ac00a81650916 0x22e00a80fc80f7 0xf7c19c853d10bd 0x1a0c06c863b07b6)) (q (w 0x283c3078607088e 0x95412b82d11702 0x193c276836b0542 0x27c21c8a0f108e) (w 0x6cc0c6808b1666 0x1ac03d801901e6 0x594245801100ba 0x202ec42b002a)))) (q (q (q (w 0xb403b406b9136 0xc1c198837d07c2 0x291408b89c30802 0x82016c4470c76) (w 0x21e403485e707c2 0x122c008802d00e2 0x14a42d9843b0542 0x8643688690856)) (q (w 0x1fc514854f1415 0x542e283990066 0x64079800104e6 0x8600a806b0042) (w 0x145c20884f70b39 0x114016c2750a82 0x42e281630056 0x540b2805d0042))) (q (q (w 0x17401080748057 0x116245801502ca 0x8c60a82a1079d 0x8e0ee8c9b034a) (w 0x143c04186b10771 0x74459b83990d02 0x21b40118997059a 0x11400c80f30876)) (q (w 0x4402e80210056 0x8600a81650916 0xa4079807f1881 0x8e00089990302) (w 0x1fa014c9990001 0xa4079839902fe 0x70a011c02300d6 0x7b409540298c7e)))))) (q (q (q (q (q (w 0x1dd43c887a7183e 0x8c24580110f32 0xa8c165402b802a 0x4dc15187e0808b) (w 0x7a02ec0bf1076 0x1a8434c8617008a 0x7e2458011002a 0x542458295016d)) (q (w 0x14fc0278736808b 0x542e287bd057e 0x7c0f681da809f 0x44022818900ba) (w 0x7e05f80150916 0x1efc222824909d1 0x13c00f87c10eee 0x201a00fc48b0022))) (q (q (w 0x2444041815f009e 0x4400f87b10efe 0x67c0ef401f8916 0x289c022c179122e) (w 0x5459984b70066 0xcc02280f2809f 0x1ee2019c015096e 0x624296882d03da)) (q (w 0x440278033016e 0x7c05f80150916 0x200401985a8808b 0x8c015801f008a) (w 0x19c1e2401f8042 0x8a422780bb119a 0x288c43f884b0cae 0x1fd2015c25b0546)))) (q (q (q (w 0x1ebc3f3877d0072 0x8c2458011003e 0x10bc20d8596803f 0x61c014867f0d42) (w 0x1e9c6468c1f0106 0x1e643ba87910f36 0xe62458011002a 0x225429781ed1049)) (q (w 0x5401f8189166e 0x2fc00f848b0022 0x7c43480230072 0xc141cd8148803f) (w 0xf14217849d0b2e 0xac014867f0d42 0x1e5c3fa87f304b6 0x1fa43f3877d11ca))) (q (q (w 0x4400f87af0eca 0x8c01080d50916 0x542e28172803f 0xa407e80f28053) (w 0xa643680150032 0x3a42ce84db0d69 0x150428b827500e6 0xae00080150b8a)) (q (w 0x149c0a5813301c1 0xe600a800103aa 0x11641a852d105d 0xa941c7821d0f75) (w 0xc1c1ed83310546 0x35c37689e30596 0x248434b8045088a 0x20c274860f108e))))) (q (q (q (q (w 0x2fc2c080151666 0xe45c083f1008b 0x4401580f30066 0x7c01480190916) (w 0xae00a80210046 0x6400085c50059 0x12e437c402d802a 0x122c0d185570582)) (q (w 0x13743c74033802a 0x111459640398eee 0x20c27489c302a6 0x78c1b483210072) (w 0x2fc00a80451936 0x3cc01988690876 0x64014802b005a 0x440108023003e))) (q (q (w 0xa5200fc0150916 0x1e45fc4021802a 0x2252010c01f0042 0x8463e86cb0246) (w 0x542a8401f803e 0xd5a00fc48f003e 0x138c5d384f91112 0x6b40b182ff0306)) (q (w 0x2e42010c15d002a 0x7c01082ff021a 0x1a7c1b685408043 0x5400f848b0b8a) (w 0x482011c0010042 0x6405285570392 0x8c0ae4029802a 0x540108019003e)))) (q (q (q (w 0x12e40678b428033 0x8600a8231040e 0x6a400a89750c4d 0x774067811c8047) (w 0x8601080f30352 0x84015cc990971 0xb607883988043 0x6400f80150042)) (q (w 0x2ee2019c48f0043 0x541188207056a 0x26c018843a8073 0x16ec00f80150916) (w 0x542e284b90a9e 0x104c01982b90526 0x7c00c80230352 0x7740e8819b005a))) (q (q (w 0xcc01c80f30352 0x54000801f0032 0x15442b2809a8063 0x153c0f08a2904a6) (w 0x984058801d0b8a 0xae414981f70336 0x8c01880290352 0xcc01c848b01e6)) (q (w 0x7c0008019002a 0x5400f8019005a 0xa4015802c8053 0xa600a801f0032) (w 0xb600a804101e5 0x4e406281030001 0x7c00080330052 0xa60788c808003))))))))) (q (q (q (q (q (q (q (w 0x7dc0418905141d 0xa4c3bf8bcb02de 0xae401181dd03c2 0xb45fd80b10352) (w 0xe424587d50e96 0xac0144023803e 0x5400c80210046 0x121c2478001003e)) (q (w 0x51c03140018902 0xa8c0c740158302 0x7e00088a48033 0x42010c0c910a9) (w 0x21941ec83e1072a 0x27e40bd87188047 0xae16383cc8053 0x19a2016c00115ad))) (q (q (w 0xd345e182dd15aa 0xcac22e85cb00a2 0x1dac01540318002 0x42e3402b901a) (w 0x6c02a81188067 0x6e200dc001021e 0x21742f3803983c6 0x5c4069404190de)) (q (w 0x18dc20b88af051a 0x13e00f886c808b 0xf841d180710fb9 0x102028c20f0022) (w 0x1060fd80bf04b6 0x78c02181bd03b9 0x104022864f05a6 0xa7427d880f1042)))) (q (q (q (w 0x2fc12d818f053e 0x562020c1fb0876 0xdca021c637082e 0x14f40f3849b0886) (w 0x10c327869705a6 0x20243b483e907d6 0xa74020852f10ca 0x2cdc0fd825b031e)) (q (w 0x21a421d80bf00a2 0x10600f804f0dea 0xbc40088c1d150d 0x10944b08945037e) (w 0x31aa022c0010656 0xde41d88af10536 0x2c40668097037e 0xe4c21282ef03c6))) (q (q (w 0xd3c5938ac9074a 0x144c0d2850b0652 0x14600084bb0656 0x2b2433f85e900bd) (w 0x4202ac045084a 0x7ec02a81ed0846 0x1bd44368051166e 0x3dc02088690976)) (q (w 0x10600f8399003e 0x235c36c856709e9 0xa8c3278651082e 0x654132815480a3) (w 0x25043c08025036a 0x234c00c895d00a2 0x157c05f8445195e 0x231421d40258546))))) (q (q (q (q (w 0x83c012843a80ab 0xa8c02a83e10022 0x90c00f86f50abe 0x7c25d886d196e) (w 0x7c43484fb0082 0x7c0208c0f004b 0x7c01283e68083 0xc3427f802a80ab)) (q (w 0x250432880bb0172 0x288c00c80a91362 0x31044b181fb04b6 0x10415180550abe) (w 0x320400f80251826 0xc200cc01f004a 0x2c4c65b4025869e 0x42015c019003e))) (q (q (w 0xd459b403187fa 0x1061cc86f504b6 0x1a3c05f80b308a5 0xc341d9832d0376) (w 0x105c43185890a66 0x193c32984c30676 0x2a944a085ad073e 0xa8c2d980411362)) (q (w 0xac37a855f10da 0x225400f80190922 0x5fc0ce4019803e 0x814128402b9132) (w 0xf22015c17f0056 0x28ac57b40418002 0x96192802480ab 0x7dc17680af0971)))) (q (q (q (w 0x8202ec6430512 0xac008807107c2 0x421d88690092 0x186c10b40219626) (w 0x7dc0d281f10ade 0x1c420b82890516 0xae167884b0c9e 0x20840f3853b0109)) (q (w 0x30a202fc8090ed2 0xd641ad832705ea 0x7a442f40638002 0x110422186f707d6) (w 0xd7c17e82e5093a 0xb4c02f852f00c6 0x211c431864f0d2e 0x17e12d83990c22))) (q (q (w 0x15bc16981f70071 0x211c2f3805f0c9e 0x5ac07c403984b6 0xac14e829f0072) (w 0x2cdc12d80bf0732 0xfc0f680988057 0x3dc434802b0022 0x7c59b80190dea)) (q (w 0x10ec589804f017e 0x6402786f50042 0x8600f8cb7003e 0x2cdc129808d1131) (w 0x19dc02281ed10ca 0xf8435086970c2e 0x44012886900aa 0x1bd407b83990082)))))) (q (q (q (q (q (w 0x32dc00c8021003e 0x261c0234021803e 0x169450d4025810e 0xe62015c0010042) (w 0xc740234039806a 0xff411b820307ee 0x1c404183410022 0xe459b825b02be)) (q (w 0x7c21d86f50056 0x4010804f0032 0xfe05883108073 0x1061cb80b100b9) (w 0x104008803f141d 0x288c3278651108e 0x1bd40158035166e 0x8415180390732))) (q (q (w 0x6600c801f009e 0x111406b89e11385 0x7c44a40218002 0x7c43440198032) (w 0x3012015c0190246 0x3dc2568731000e 0xa2003c115021e 0x3dc01580070a5e)) (q (w 0x6408d810f003e 0x2a4a003c01f112a 0x421a40198002 0xae22586a28053) (w 0xe6000888b06b9 0xfe2128111008d 0x21c10080010049 0x96000804705ea)))) (q (q (q (w 0x1c640f584d9034d 0x20c01840418a5e 0x42c1d640318682 0xde2022c0010656) (w 0x28e2027ca39084a 0xcac2858a53068e 0x13e195804e80bb 0x190202fc0011521)) (q (w 0x41ea406386be 0x1a6000835a80cf 0xd62035c00106b9 0x40df40738002) (w 0x1de000893c80eb 0x251a03cc0010455 0x435c407b8002 0x216000889080ff))) (q (q (w 0x56a043c0010639 0x4453408b8002 0x60008926811b 0x2d92049c0d104f9) (w 0xe5400e40958016 0x2e2a04bc3d907c6 0x13465a4099800e 0x13c51c8a3b008a)) (q (w 0x13e25d89ed0656 0x18dc33b80410039 0x2c432783c103ae 0x96c11a818f059e) (w 0x1ec429849c8137 0x77c5b2800d0272 0x1a5c16981e31692 0x5c4037407b8c9e))))) (q (q (q (q (w 0x10c4578be30182 0x30c14f807b0c6e 0x7ec12d852f0136 0x30c0c7404390d2) (w 0x232448c81390162 0x219400e884f0112 0x10ec021882103da 0x26411a886d10d2)) (q (w 0xec218404384b6 0x10c037c10f10d2 0x10e04c804f112a 0x1bd2027c1390075) (w 0x17c00e40438086 0x8d443281ed07b2 0xbc4545407b84b6 0x10944b0869700ea))) (q (q (w 0x1d61f0832b00aa 0x18fc33b804f0081 0x28cc36886c70186 0x75a044c25b1392) (w 0x1c6404dc04f01a2 0x2242688057013f 0x7460e80750fe2 0x21a403d88210276)) (q (w 0x225412d886d0086 0x2640378099046a 0x152021c6f5112a 0x16c32b843b119a) (w 0x7b41f08175106a 0x74436889504b6 0x8d402185cf10b6 0x1bc44a404390d2)))) (q (q (q (w 0x1bd404c804300ab 0x961fb80248087 0x275202bc0c70621 0xcac1888039034a) (w 0x18e564806300eb 0x25e44d685071475 0x19c403e809d0016 0x10a03dc5cb113a)) (q (w 0xeec2a940899626 0xb1410589a901ea 0x6941908b1f0a12 0x1ac046846d03f2) (w 0x2d2400e81e116fe 0x244004800b05d6 0x1f4085843b0162 0x21b409e80570692))) (q (q (w 0x112c0174009846a 0x209c379873117d6 0x10409d801c805f 0x24c0a08143005e) (w 0x105c33b80750876 0xe7432786510c6e 0x21b444a8009125a 0x26404484fb046a)) (q (w 0x1ec049402f8086 0x264021810f008a 0x240494041805e 0x104017810f0086) (w 0x2bac31a40418132 0x43c021803b00ae 0x10444a8099005e 0xc44441402f8dea))))))) (q (q (q (q (q (q (w 0xba01dc5650162 0x2fac04040418032 0x2c419580788087 0x13d44bd82f50876) (w 0x1c4201841700ce 0x25bc00e87150c9e 0xec1518313154a 0xbc11a8059104e)) (q (w 0x2e2c44a81fb0082 0x53c0d28b3e8077 0x14bc41a82a31176 0x7ec25d80410076) (w 0x2e2c44a886910da 0x111414080808077 0xa8c297843b1106 0x90c0098b2d112a))) (q (q (w 0x21a444a8b8b0076 0xee43684bb0082 0xa0421e853511a1 0x14bc41382a3088a) (w 0x105c3358918808b 0x2a944b7864f00e2 0x96404f40598546 0x10ec022883500b2)) (q (w 0xec434889500ba 0xee25d804110da 0x15401d802710d1 0x13d4413403b8076) (w 0x183c00986430a5e 0x7ec02080f913ee 0x17c2009c43b017e 0xffc1b780ed075e)))) (q (q (q (w 0x1c40418031003a 0x8d41218b8b0026 0xec2e684bb0082 0x4e4368895005e) (w 0x10a018c3fb00bd 0x1cd2021c52f18aa 0x50c02188350056 0x10ec0e080930706)) (q (w 0x174018801d0012 0xbc01d84bb0082 0x7ec0098235112a 0x62c00d400990da) (w 0xbc01d85cd0226 0x22a009c009021e 0x174000809301de 0x2408780130b9a))) (q (q (w 0xec25d8041005e 0xa41bd81908003 0x2c4066812f05e2 0x10944b0803f003a) (w 0x154411a84230622 0x21c01240098002 0x126c038801d06be 0x1a6438c8021141e)) (q (w 0x2fc16580530c1e 0x2421d8045088a 0x21a42a88cb70546 0x8d4020886d112a) (w 0x286401740018002 0x114409640018002 0x16a004c05700c6 0x26c650871904b2))))) (q (q (q (q (w 0x2421d80450276 0x21b444a8cb70546 0x4020803310d2 0x2e2a000c02f1432) (w 0x21a444a812300de 0x60178a190002 0x8b413d819901e5 0x2e7c0004009815a)) (q (w 0x4c2848c868027 0x6000802d0002 0x41c340138732 0x21407f40018026) (w 0x14d444f401385f6 0xa8c2288281087a 0x960008b368043 0x5fc1d2833d03c1))) (q (q (w 0x404c89fd011e 0x94c30e8cb28053 0x1d643a1874b0046 0x1c000873f0eaa) (w 0x44fe40078052 0x8c04780148047 0x3ac003c029000e 0x2cca011c025002b)) (q (w 0x6400340298326 0xa040288aa68057 0xac3c782a3088a 0x1dfc39f80290efa) (w 0x43bb87750f12 0xa600380eb0046 0x1c8c04b804f0e05 0x1e3c222802100c2)))) (q (q (q (w 0x13ec24480190efa 0x2ccc01e875d099e 0x1ddc3ba87890efe 0xa400980110002) (w 0x1c0758023000e 0x1c14a8b32800f 0x5c00a80010046 0xd401240018002)) (q (w 0x286400f83990002 0xcac01c40018002 0x2003c001035e 0x32c0004011835e) (w 0x5614880008027 0x200bc0c50001 0x6a400040218526 0x9644780008047))) (q (q (w 0x2014cb850001 0x1a9c000402b8d3e 0xbe4998000805b 0x2018cc990001) (w 0x2d4c000403386ea 0xf606d80008077 0x201fc58f0001 0xc64000404191aa)) (q (w 0x1161e580008087 0x4d2000c0650001 0x1c1cc40298052 0xf6024803c800f) (w 0x1260ef800d00fd 0xa2027c0110731 0x11400e40298082 0x2cdc44a825b0002)))))) (q (q (q (q (q (w 0xe6402784131716 0x6443481fd0003 0x278c19080728083 0x183c31d892106be) (w 0x53400e8a0f0106 0x2cdc65b843b088a 0xa401f80b11716 0xe6402080070022)) (q (w 0x1582013c869004e 0x193c0fb81e10c6e 0x8612d86b30042 0x2d92013c03d004d) (w 0x2f6c01f81f5009a 0x7740e8803b0062 0xe6425d8011005e 0x2892017c0270053))) (q (q (w 0x10c1cc4031812a 0xca020c0270026 0x1a8432c889504b6 0x27f4020813b1146) (w 0x4401f8b650826 0x9c01d8bdb06be 0xb401087b08067 0x1ec449782d48043)) (q (w 0x8440386b112be 0xc8401987e7121e 0x104209803912ee 0x78c00b80b113fa) (w 0x44013804303ba 0xb600a85e48043 0x4ec00589190972 0x1040108609144a)))) (q (q (q (w 0xc2010c027005e 0x43c017cb65007e 0xf401380410042 0x10c0058a248043) (w 0x1c013800b9232 0x126c55d843a8063 0xc841af80190d62 0x4401d803917b6)) (q (w 0x6600c80208067 0x30cc34682b111e1 0x305c6078c15039e 0x17940f1813b003a) (w 0x182402480150032 0x8409d80330972 0xc400b80b1000e 0xba00ac869004e))) (q (q (w 0x9c00a810f000e 0x1a2003c02101d6 0x5604e804705f2 0x5e22c838d0145) (w 0x1c00b83250029 0x160028024802b 0x6c25080090231 0x342368069011a)) (q (w 0xdc0f0800505d6 0x40878007007e 0x1c50c83990022 0x52002c0290003) (w 0x2600280010026 0x3601d806d17b5 0x3425c802d0c11 0x4ec003802f0016))))) (q (q (w 0x600480050002 0xe640008035000d 0x2002c01f0003 0x1e00884bd173e) (w 0x321a004cc870001 0x3ca003c001000e 0x40028023023e 0x12c0fc40098012)) (w 0x77c03b8003001e 0xac000818305fe 0x380050012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h61 h67 h87 h95 h96 h97 h103 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u103 (R u87 (R u67 Z345 67) 87) 103)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2455981 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4137 u120 120),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1260,Z2258,Z3437⟩,⟨Z528,(R Z1446 u96 96),(R u127 (R u103 Z2416 103) 127),Z3730⟩,⟨Z763,(R u67 Z1792 67),(R u55 Z2712 55),Z3920⟩,⟨(R u87 Z961 87),Z2070,Z3071,Z4042⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4154 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3495⟩,⟨Z590,Z1503,Z2478,Z3764⟩,⟨Z786,Z1852,Z2787,Z3940⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),(R Z3121 u123 123),Z4060⟩⟩,⟨⟨Z374,Z1369,Z2330,Z3589⟩,⟨Z638,Z1546,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z810,(R u98 Z1937 98),Z2912,Z3965⟩,⟨(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),(R Z3228 u125 125),(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z417 1),Z1407,Z2361,Z3635⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R u82 Z906 82),Z2025,Z2968,(R Z3987 u96 96)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2229,Z3328,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4141,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1274,Z2265,Z3456⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),(R u127 Z2424 127),Z3737⟩,⟨(R (R Z774 u71 71) u95 95),(R u34 Z1811 34),Z2745,Z3926⟩,⟨(R u18 Z971 18),Z2091,(R (R Z3093 u59 59) u64 64),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4158 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1323 82),Z2304,Z3521⟩,⟨Z613,Z1510,Z2483,Z3799⟩,⟨Z790,Z1886,(R Z2802 u120 120),Z3950⟩,⟨(R u87 Z1051 87),(R u34 Z2137 34),Z3196,Z4064⟩⟩,⟨⟨Z397,(R Z1388 u95 95),Z2337,Z3596⟩,⟨Z654,Z1617,(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨Z818,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3971⟩,⟨(R u82 Z1108 82),Z2197,(R u127 Z3291 127),Z4091⟩⟩,⟨⟨(R Z484 u2 2),Z1414,Z2365,Z3642⟩,⟨Z717,(R u98 Z1739 98),Z2652,Z3901⟩,⟨(R u82 Z912 82),(R Z2034 u39 39),Z2992,Z4005⟩,⟨Z1199,Z2235,Z3339,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4146 u120 120),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1287 u73 73) u81 81),Z2269,Z3463⟩,⟨(R u67 Z556 67),Z1490,Z2435,Z3746⟩,⟨Z778,(R u98 Z1826 98),(R Z2751 u125 125),Z3932⟩,⟨(R u18 Z983 18),(R (R Z2112 u73 73) u97 97),Z3110,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4162 u120 120),Z287,Z287⟩,(R u82 Z1332 82),Z2315,Z3553⟩,⟨Z618,Z1516,Z2487,Z3829⟩,⟨Z794,(R u34 Z1906 34),(R u63 (R u55 Z2817 55) 63),Z3955⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1393 u95 95) u123 123),Z2345,Z3615⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1630 u31 31) u64 64),(R u55 Z2600 55),Z3864⟩,⟨(R Z829 u96 96),(R u103 Z1986 103),Z2948,Z3975⟩,⟨(R u82 Z1115 82),(R Z2217 u123 123),Z3317,Z4099⟩⟩,⟨⟨Z512,Z1429,Z2370,Z3670⟩,⟨Z721,Z1746,Z2681,Z3909⟩,⟨Z926,(R u103 Z2044 103),Z2998,Z4013⟩,⟨(R u87 Z1211 87),Z2247,Z3384,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4150,Z184,Z184⟩,(R u18 Z1302 18),Z2276,Z3488⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨Z782,(R u98 Z1837 98),Z2767,(R Z3936 u120 120)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3117,Z4056⟩⟩,⟨⟨⟨Z302,Z4166,Z302,Z302⟩,(R (R Z1363 u31 31) u59 59),(R Z2326 u125 125),Z3574⟩,⟨Z630,Z1534,(R (R Z2537 u81 81) u97 97),Z3837⟩,⟨Z804,(R u34 Z1918 34),(R u55 Z2865 55),Z3959⟩,⟨(R u18 Z1082 18),(R u98 Z2161 98),(R Z3224 u125 125),(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z408 1),Z1400,Z2356,Z3619⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R u55 Z2613 55),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u103 (R Z2008 u71 71) 103) u119 119),(R Z2963 u125 125),Z3979⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),Z2223,Z3324,Z4117⟩⟩,⟨⟨Z519,(R Z1441 u96 96),Z2377,Z3718⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 (R u67 Z1779 67) 103),(R Z2699 u120 120),Z3915⟩,⟨(R u87 Z950 87),(R Z2063 u120 120),Z3010,Z4036⟩,⟨Z1239,Z2254,Z3417,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4138,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1262,Z2259,Z3439⟩,⟨Z531,Z1447,(R u127 Z2418 127),Z3732⟩,⟨(R (R Z771 u71 71) u95 95),Z1799,Z2732,Z3923⟩,⟨(R u87 (R u67 Z962 67) 87),Z2076,Z3085,Z4043⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4155,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3496⟩,⟨Z591,Z1504,Z2479,Z3765⟩,⟨Z787,(R Z1875 u39 39),Z2788,Z3944⟩,⟨(R u82 Z1012 82),(R u34 Z2132 34),(R Z3122 u123 123),(R Z4061 u120 120)⟩⟩,⟨⟨Z377,Z1370,Z2331,Z3591⟩,⟨Z643,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z812,(R u98 Z1938 98),Z2922,(R Z3966 u96 96)⟩,⟨(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),Z3229,Z4081⟩⟩,⟨⟨(R u1 Z421 1),Z1411,Z2362,Z3637⟩,⟨Z706,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u82 Z907 82),Z2026,Z2989,Z3995⟩,⟨Z1182,Z2230,Z3333,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4142,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1282 u73 73) u81 81),Z2266,Z3458⟩,⟨(R u67 Z546 67),(R (R Z1471 u31 31) u61 61),(R u127 (R u103 Z2425 103) 127),Z3739⟩,⟨(R (R Z775 u71 71) u95 95),(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R u18 Z974 18),Z2093,(R (R Z3094 u59 59) u64 64),Z4047⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1325 82),Z2307,Z3524⟩,⟨Z614,Z1513,Z2484,Z3813⟩,⟨Z791,(R u103 Z1892 103),(R Z2805 u120 120),Z3951⟩,⟨(R u87 Z1053 87),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64),(R Z4065 u96 96)⟩⟩,⟨⟨Z398,(R (R Z1389 u95 95) u123 123),Z2339,Z3602⟩,⟨Z660,(R Z1627 u31 31),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨Z821,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3972⟩,⟨(R u82 Z1109 82),Z2198,(R u127 Z3293 127),Z4093⟩⟩,⟨⟨Z497,Z1423,Z2367,Z3649⟩,⟨Z718,(R u98 Z1740 98),Z2664,(R Z3903 u96 96)⟩,⟨(R u82 Z914 82),(R u103 Z2039 103),Z2994,Z4007⟩,⟨Z1200,Z2240,Z3341,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4147,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1288,Z2270,Z3464⟩,⟨Z557,(R (R Z1495 u95 95) u125 125),Z2446,Z3749⟩,⟨Z779,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R u18 Z985 18),(R (R Z2114 u73 73) u97 97),Z3111,Z4051⟩⟩,⟨⟨⟨Z288,(R Z4163 u120 120),Z288,Z288⟩,Z1337,Z2320,Z3559⟩,⟨Z621,Z1525,Z2488,Z3830⟩,⟨Z795,(R u34 Z1910 34),(R u55 Z2860 55),Z3956⟩,⟨Z1076,(R u98 Z2154 98),Z3214,(R Z4071 u96 96)⟩⟩,⟨⟨(R Z403 u71 71),Z1394,Z2351,Z3616⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1631 u31 31) u64 64),(R u55 Z2601 55),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u103 Z2005 103) u119 119),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨(R u82 Z1119 82),(R Z2219 u123 123),Z3318,Z4114⟩⟩,⟨⟨Z513,Z1430,Z2371,Z3690⟩,⟨Z722,(R (R Z1769 u3 3) u39 39),Z2682,Z3912⟩,⟨(R (R Z940 u3 3) u23 23),(R u103 Z2046 103),Z3003,Z4015⟩,⟨(R u87 Z1214 87),Z2250,Z3385,Z4130⟩⟩⟩,⟨⟨⟨⟨Z185,Z4151,Z185,Z185⟩,(R u18 Z1303 18),Z2283,Z3489⟩,⟨Z572,Z1500,(R (R Z2459 u47 47) u64 64),Z3760⟩,⟨Z783,(R u98 Z1839 98),Z2768,Z3937⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),(R Z3118 u123 123),Z4057⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u23 23) u39 39),Z4167,(R (R (R Z323 u3 3) u23 23) u39 39),(R (R (R Z323 u3 3) u23 23) u39 39)⟩,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3575⟩,⟨Z632,Z1535,(R (R Z2538 u81 81) u97 97),Z3840⟩,⟨Z805,(R u34 Z1922 34),(R u55 Z2866 55),Z3960⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),(R Z3225 u125 125),(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1401,Z2357,Z3620⟩,⟨Z700,(R u34 (R u1 Z1668 1) 34),Z2624,Z3875⟩,⟨(R u18 Z890 18),(R (R u103 (R Z2009 u71 71) 103) u119 119),(R (R Z2964 u123 123) u125 125),Z3980⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2224,Z3325,Z4118⟩⟩,⟨⟨Z522,(R Z1442 u96 96),Z2380,Z3719⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1789 103),Z2700,Z3916⟩,⟨(R u67 Z951 67),Z2064,Z3015,Z4039⟩,⟨Z1248,Z2255,Z3430,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4139,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1265,Z2261,Z3445⟩,⟨(R Z534 u3 3),Z1453,(R u127 Z2420 127),Z3733⟩,⟨(R Z772 u71 71),(R u34 Z1800 34),Z2733,Z3924⟩,⟨(R u67 Z963 67),Z2077,Z3087,Z4044⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4156,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3498⟩,⟨Z594,Z1507,Z2481,Z3773⟩,⟨Z788,(R u103 Z1880 103),Z2789,Z3945⟩,⟨Z1023,(R u34 Z2134 34),Z3177,Z4062⟩⟩,⟨⟨Z392,Z1375,Z2332,Z3593⟩,⟨Z647,(R Z1548 u96 96),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z814,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3967⟩,⟨(R u82 Z1103 82),(R (R Z2195 u47 47) u59 59),(R u127 Z3251 127),Z4083⟩⟩,⟨⟨(R u1 Z423 1),Z1412,Z2363,Z3639⟩,⟨Z713,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u82 Z909 82),Z2028,Z2990,Z3997⟩,⟨Z1196,Z2232,Z3335,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4143,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1285 u73 73) u81 81),Z2267,Z3460⟩,⟨(R u67 Z547 67),(R (R Z1473 u31 31) u61 61),(R u127 Z2427 127),Z3741⟩,⟨(R (R Z776 u71 71) u95 95),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨(R u18 Z981 18),Z2096,(R (R Z3096 u59 59) u64 64),Z4048⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1328 82),Z2309,Z3525⟩,⟨Z616,Z1514,Z2485,Z3816⟩,⟨Z792,(R (R Z1903 u69 69) u97 97),(R u63 (R u55 Z2808 55) 63),Z3952⟩,⟨Z1058,(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64),(R Z4068 u96 96)⟩⟩,⟨⟨Z399,(R (R Z1390 u95 95) u123 123),Z2341,Z3613⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R Z824 u96 96),(R u98 Z1950 98),Z2946,Z3973⟩,⟨(R u82 Z1113 82),Z2200,(R u127 Z3296 127),(R Z4095 u120 120)⟩⟩,⟨⟨Z498,Z1424,Z2368,Z3651⟩,⟨Z719,(R u98 Z1742 98),Z2665,Z3907⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u103 Z2041 103),Z2995,(R Z4009 u120 120)⟩,⟨Z1202,Z2242,Z3352,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4148,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1293 18),Z2271,Z3465⟩,⟨(R u67 Z558 67),(R (R Z1496 u95 95) u125 125),Z2448,Z3756⟩,⟨Z780,(R u98 Z1828 98),Z2753,Z3934⟩,⟨(R u18 Z986 18),(R (R Z2115 u73 73) u97 97),Z3113,Z4054⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4164 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1341,(R Z2323 u125 125),Z3560⟩,⟨Z622,Z1532,Z2511,Z3833⟩,⟨Z796,(R u34 Z1916 34),(R u55 Z2862 55),(R Z3957 u120 120)⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3215,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z404 u71 71),Z1395,Z2354,Z3617⟩,⟨Z671,(R Z1632 u64 64),(R u55 Z2606 55),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 (R Z2006 u71 71) 103),(R (R Z2960 u123 123) u125 125),(R Z3977 u120 120)⟩,⟨(R u82 Z1120 82),(R Z2221 u123 123),Z3319,Z4115⟩⟩,⟨⟨Z515,Z1436,Z2374,Z3706⟩,⟨Z723,(R u103 Z1777 103),Z2693,Z3913⟩,⟨(R u87 Z948 87),Z2052,Z3004,Z4034⟩,⟨(R (R Z1234 u96 96) u120 120),Z2252,Z3395,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4152,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1305 18),Z2285,Z3491⟩,⟨Z584,Z1501,(R (R Z2460 u47 47) u64 64),Z3762⟩,⟨Z784,(R u98 Z1840 98),Z2776,Z3938⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),(R Z3119 u123 123),Z4058⟩⟩,⟨⟨Z353,(R (R Z1366 u31 31) u59 59),(R Z2328 u125 125),Z3578⟩,⟨Z633,Z1536,(R (R Z2539 u81 81) u97 97),Z3841⟩,⟨Z807,(R u98 Z1932 98),(R u55 Z2869 55),Z3961⟩,⟨(R u18 Z1087 18),Z2170,(R Z3226 u125 125),(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z414 1),Z1404,Z2358,Z3632⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z2636,Z3878⟩,⟨(R u18 Z894 18),(R (R u103 (R Z2010 u71 71) 103) u119 119),Z2965,Z3983⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z2227,Z3326,Z4119⟩⟩,⟨⟨Z524,(R Z1443 u96 96),(R u127 Z2411 127),Z3722⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 (R u67 Z1790 67) 103),(R u55 Z2703 55),Z3918⟩,⟨Z952,Z2065,Z3016,Z4040⟩,⟨Z1251,Z2256,Z3432,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4140,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1268,Z2262,Z3452⟩,⟨(R u67 Z543 67),(R (R Z1469 u31 31) u61 61),(R u127 (R u103 Z2422 103) 127),Z3735⟩,⟨(R Z773 u95 95),(R u34 Z1810 34),Z2736,(R Z3925 u96 96)⟩,⟨Z970,Z2089,(R (R Z3092 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4157,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1322 82),Z2303,Z3505⟩,⟨Z612,Z1509,Z2482,Z3774⟩,⟨Z789,(R u103 Z1881 103),Z2799,(R Z3946 u96 96)⟩,⟨(R Z1046 u23 23),(R u34 Z2135 34),Z3194,Z4063⟩⟩,⟨⟨Z395,Z1381,Z2333,Z3595⟩,⟨Z648,(R Z1552 u96 96),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z816,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3970⟩,⟨(R u82 Z1107 82),(R (R Z2196 u47 47) u59 59),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4085⟩⟩,⟨⟨(R u1 Z424 1),Z1413,Z2364,Z3641⟩,⟨Z715,(R u98 Z1737 98),Z2647,Z3897⟩,⟨(R u82 Z910 82),Z2031,Z2991,Z3999⟩,⟨Z1197,Z2233,Z3337,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),(R Z4145 u120 120),(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R (R Z1286 u73 73) u81 81),Z2268,Z3462⟩,⟨(R u67 Z555 67),Z1478,(R u127 (R u103 Z2428 103) 127),Z3745⟩,⟨Z777,(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨(R u18 Z982 18),Z2102,(R Z3097 u64 64),Z4049⟩⟩,⟨⟨⟨Z262,Z4161,Z262,Z262⟩,(R u82 Z1329 82),Z2313,Z3546⟩,⟨Z617,Z1515,Z2486,Z3823⟩,⟨Z793,Z1905,(R u63 (R u55 Z2811 55) 63),Z3954⟩,⟨(R u87 Z1064 87),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64),(R Z4069 u96 96)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1392 u95 95) u123 123),Z2343,Z3614⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1629 u31 31) u64 64),Z2594,Z3863⟩,⟨(R Z828 u96 96),Z1955,Z2947,Z3974⟩,⟨(R u82 Z1114 82),Z2211,(R (R Z3316 u96 96) u120 120),Z4097⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1428,Z2369,Z3661⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3908⟩,⟨Z917,(R u103 Z2042 103),Z2997,Z4011⟩,⟨(R Z1205 u23 23),Z2245,Z3355,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4149,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1297 18),Z2275,Z3467⟩,⟨(R Z561 u73 73),(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3758⟩,⟨Z781,(R u98 Z1836 98),Z2755,Z3935⟩,⟨(R u82 Z997 82),(R (R Z2116 u73 73) u97 97),Z3115,Z4055⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4165,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1362 u31 31),(R Z2325 u125 125),Z3572⟩,⟨Z628,Z1533,Z2525,Z3835⟩,⟨Z797,(R u34 Z1917 34),(R u55 Z2863 55),Z3958⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3216,(R Z4073 u96 96)⟩⟩,⟨⟨Z405,Z1399,Z2355,Z3618⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R u55 Z2607 55),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u87 Z1156 87),(R Z2222 u123 123),Z3321,Z4116⟩⟩,⟨⟨Z518,Z1440,Z2375,Z3716⟩,⟨Z724,(R u103 Z1778 103),(R Z2696 u120 120),(R Z3914 u120 120)⟩,⟨(R u87 (R u67 Z949 67) 87),Z2055,Z3007,(R Z4035 u96 96)⟩,⟨Z1235,Z2253,Z3412,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4153,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨Z588,Z1502,Z2475,Z3763⟩,⟨Z785,Z1850,Z2778,Z3939⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),(R Z3120 u123 123),Z4059⟩⟩,⟨⟨Z357,(R (R Z1367 u31 31) u59 59),Z2329,Z3579⟩,⟨Z634,Z1545,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z808,(R u98 Z1936 98),(R Z2885 u64 64),Z3964⟩,⟨(R u18 Z1088 18),Z2174,(R Z3227 u125 125),(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z415 1),Z1406,Z2359,Z3633⟩,⟨Z702,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2966,Z3985⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2228,Z3327,(R Z4120 u120 120)⟩⟩,⟨⟨Z525,(R Z1445 u96 96),(R u127 Z2414 127),Z3724⟩,⟨Z751,(R u103 (R u67 Z1791 67) 103),(R u55 Z2704 55),Z3919⟩,⟨(R u87 (R u67 Z960 67) 87),Z2067,Z3017,Z4041⟩,⟨Z1259,Z2257,Z3434,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
