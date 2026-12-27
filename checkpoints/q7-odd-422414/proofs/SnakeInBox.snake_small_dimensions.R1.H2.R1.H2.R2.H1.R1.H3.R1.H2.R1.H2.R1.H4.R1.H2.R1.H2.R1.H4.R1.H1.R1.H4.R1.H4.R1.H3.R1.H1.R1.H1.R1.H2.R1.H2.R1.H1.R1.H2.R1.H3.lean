import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 116561924391106) (lf 3252619) (lf 9518817198302440800262)) (node (lf 47832447000599) (lf 66526963769431) (lf 11677491246) (lf 47832447000599)) (node (lf 1368201) (lf 129207851638955) (lf 827478) (lf 1368201)) (node (lf 100617327796375) (lf 7986798647) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13356032135) (lf 12175328511995280900106) (lf 133050571571216) (lf 13356032135)) (node (lf 10537361555) (lf 68725987057749) (lf 12214517814) (lf 10537361555)) (node (lf 128654538793098) (lf 7584211051) (lf 136354877866086) (lf 128654538793098)) (node (lf 16711688377) (lf 8389615675) (lf 16711688377) (lf 16711688377))) (node (node (lf 1171471) (lf 62127843434573) (lf 136349643374616) (lf 1171471)) (node (lf 4362330141) (lf 133606435250403) (lf 133053390143546) (lf 4362330141)) (node (lf 62126769446959) (lf 132507057856721) (lf 62126769446959) (lf 62126769446959)) (node (lf 102816283967642) (lf 1056887) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638247921714299016) (lf 1744981) (lf 12885426206) (lf 7674638247921714299016)) (node (lf 1315106070263595042) (lf 1908841) (lf 1597536) (lf 1315106070263595042)) (node (lf 102816619585683) (lf 2007157) (lf 102816619585683) (lf 102816619585683)) (node (lf 12953551024) (lf 3162371) (lf 12953551024) (lf 12953551024)))) (node (node (node (lf 1204363) (lf 126457260597442) (lf 9663922192) (lf 1204363)) (node (lf 83573018345606) (lf 136903762026649) (lf 11677728814) (lf 83573018345606)) (node (lf 1908913) (lf 129207784521898) (lf 16241279062) (lf 1908913)) (node (lf 100617260679318) (lf 4722911483303528431672) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5033287691) (lf 1053954476615417994) (lf 10200793112) (lf 5033287691)) (node (lf 12550627475) (lf 16980353229) (lf 131953610063926) (lf 12550627475)) (node (lf 495422350444281870) (lf 7449960551) (lf 136355146301546) (lf 495422350444281870)) (node (lf 67624059232283) (lf 2072701) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 25840603750411) (lf 62128917192721) (lf 102265050841116) (lf 25840603750411)) (node (lf 6509813785) (lf 827491) (lf 12885540928) (lf 6509813785)) (node (lf 16174686383) (lf 132506722107568) (lf 16174686383) (lf 16174686383)) (node (lf 68723570860077) (lf 974959) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 5570224147) (lf 16443449557) (lf 704542) (lf 5570224147)) (node (lf 12282355879) (lf 16175145191) (lf 16241942642) (lf 12282355879)) (node (lf 102266796662930) (lf 139104933028053) (lf 102266796662930) (lf 102266796662930)) (node (lf 680003) (lf 3178789) (lf 680003) (lf 680003)))) (node (node (node (lf 1543626759) (lf 14564270279) (lf 105562780467216) (lf 1543626759)) (node (lf 828746454143238280) (lf 1810635) (lf 131953073193006) (lf 828746454143238280)) (node (lf 32438747504683) (lf 139104396091627) (lf 15704342624) (lf 32438747504683)) (node (lf 66524816023607) (lf 136905641107641) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11476787339) (lf 14027432077) (lf 105563317338136) (lf 11476787339)) (node (lf 121508719730837) (lf 1135028616360984732) (lf 105565599039546) (lf 121508719730837)) (node (lf 96768768688294) (lf 7449927727) (lf 138554572243056) (lf 96768768688294)) (node (lf 549472143847866394) (lf 4722929499900524331068) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 96216999387271) (lf 114912656949392) (lf 128653330300956) (lf 96216999387271)) (node (lf 4362313753) (lf 4353927054535982596134) (lf 128655746220096) (lf 4362313753)) (node (lf 12953460881) (lf 134706483716275) (lf 12953460881) (lf 12953460881)) (node (lf 139101174472861) (lf 8658067553) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013756563) (lf 16443416725) (lf 16107044894) (lf 12013756563)) (node (lf 15503646887) (lf 16712081641) (lf 786510) (lf 15503646887)) (node (lf 1499191) (lf 8121147507) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 3227973) (lf 1728707) (lf 1728707)))) (node (node (node (lf 11208351879) (lf 15638077641) (lf 9664462864) (lf 11208351879)) (node (lf 32437673631771) (lf 1728667) (lf 102266795671606) (lf 32437673631771)) (node (lf 129204361715851) (lf 138554573168874) (lf 16912449632) (lf 129204361715851)) (node (lf 12416639129) (lf 136905573990584) (lf 12416639129) (lf 12416639129))) (node (node (lf 7453250302387237781643) (lf 495439944778072134) (lf 126454038577176) (lf 7453250302387237781643)) (node (lf 990895282651873420) (lf 576514084792107088) (lf 12483035194) (lf 990895282651873420)) (node (lf 1450033) (lf 4722875450107926216784) (lf 1450033) (lf 1450033)) (node (lf 102816351084699) (lf 139104597409980) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 95667109314694) (lf 12470512450370236071954) (lf 286750) (lf 95667109314694)) (node (lf 6509764625) (lf 127558852821158) (lf 138551351017536) (lf 6509764625)) (node (lf 1466419) (lf 134156727894194) (lf 1466419) (lf 1466419)) (node (lf 1581121) (lf 8658034753) (lf 1581121) (lf 1581121))) (node (node (lf 116558702747794) (lf 531472590289027094) (lf 704547) (lf 116558702747794)) (node (lf 127005338427527) (lf 4501501009324950700074) (lf 16241279054) (lf 127005338427527)) (node (lf 531455546046595094) (lf 7986896999) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 1745091) (lf 3277139) (lf 1745091) (lf 1745091))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 3187075) (lf 1138823)) (node (lf 47832447049751) (lf 53332287348761) (lf 13087653934) (lf 47832447049751)) (node (lf 1908903) (lf 129758144512202) (lf 15435874390) (lf 1908903)) (node (lf 101167352135846) (lf 7986667575) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7305658333200028598407) (lf 15772262603) (lf 136349106503696) (lf 7305658333200028598407)) (node (lf 102814874558603) (lf 68725987057741) (lf 12214599734) (lf 102814874558603)) (node (lf 128655344099466) (lf 7584211047) (lf 138553901154406) (lf 128655344099466)) (node (lf 136902151184537) (lf 8255332459) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 25840603766799) (lf 62128917192783) (lf 138548666662936) (lf 25840603766799)) (node (lf 6509813789) (lf 128658297348290) (lf 136351925076026) (lf 6509813789)) (node (lf 62125695688721) (lf 132506990739664) (lf 62125695688721) (lf 62125695688721)) (node (lf 1548349) (lf 1056879) (lf 1548349) (lf 1548349))) (node (node (lf 936845489248256140) (lf 14564368595) (lf 548894) (lf 936845489248256140)) (node (lf 1368103) (lf 66528037642343) (lf 15436636262) (lf 1368103)) (node (lf 133603213631667) (lf 139104933028083) (lf 133603213631667) (lf 133603213631667)) (node (lf 12953518256) (lf 3187075) (lf 12953518256) (lf 12953518256)))) (node (node (node (lf 1597579) (lf 109964519030918) (lf 95667175669776) (lf 1597579)) (node (lf 100065692762246) (lf 136903761928345) (lf 11677769774) (lf 100065692762246)) (node (lf 1908921) (lf 1941613) (lf 16643981398) (lf 1908921)) (node (lf 1515577) (lf 4722911483302723125304) (lf 1515577) (lf 1515577))) (node (node (lf 11476770955) (lf 15906480331) (lf 95667712540696) (lf 11476770955)) (node (lf 12550627467) (lf 14832738461) (lf 133053121708086) (lf 12550627467)) (node (lf 495422350444249102) (lf 7449960527) (lf 138554169589866) (lf 495422350444249102)) (node (lf 67623924949035) (lf 68727732019293) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 25840603750407) (lf 132505178579089) (lf 105563585773596) (lf 25840603750407)) (node (lf 4362330129) (lf 1892455) (lf 12885606464) (lf 4362330129)) (node (lf 106114751783057) (lf 1990771) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187741) (lf 70376932425838) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013707411) (lf 14564368533) (lf 786462) (lf 12013707411)) (node (lf 11745419399) (lf 136904835915977) (lf 16644595832) (lf 11745419399)) (node (lf 133053390700723) (lf 136355885498580) (lf 133053390700723) (lf 133053390700723)) (node (lf 811075) (lf 3326245) (lf 811075) (lf 811075)))) (node (node (node (lf 11208302727) (lf 15638012103) (lf 13087408144) (lf 11208302727)) (node (lf 7969822186296669536392) (lf 1810587) (lf 133052584837166) (lf 7969822186296669536392)) (node (lf 58827831894059) (lf 132507057873101) (lf 16107044960) (lf 58827831894059)) (node (lf 12953526455) (lf 136904835801273) (lf 12953526455) (lf 12953526455))) (node (node (lf 13624270987) (lf 15906611405) (lf 10201186328) (lf 13624270987)) (node (lf 846763051944411276) (lf 53332555800657) (lf 13087752250) (lf 846763051944411276)) (node (lf 96768768688270) (lf 7449731119) (lf 136355683172466) (lf 96768768688270)) (node (lf 549472143847800858) (lf 139104664527069) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 783705509597364358) (lf 131955422757008) (lf 131951865233436) (lf 783705509597364358)) (node (lf 6509797401) (lf 4353927054535982366758) (lf 131954281152576) (lf 6509797401)) (node (lf 16174817457) (lf 134706483585203) (lf 16174817457) (lf 16174817457)) (node (lf 105565801365660) (lf 8658067521) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 14161436819) (lf 531473140380483654) (lf 16241279006) (lf 14161436819)) (node (lf 15503515783) (lf 16175145161) (lf 15435874382) (lf 15503515783)) (node (lf 65424633258023) (lf 8121147495) (lf 65424633258023) (lf 65424633258023)) (node (lf 1859779) (lf 3260741) (lf 1859779) (lf 1859779)))) (node (node (node (lf 13355835527) (lf 14027399305) (lf 126453501706256) (lf 13355835527)) (node (lf 32437673615379) (lf 1663131) (lf 105565330604086) (lf 32437673615379)) (node (lf 129205167022219) (lf 131957302051020) (lf 128658296356966) (lf 129205167022219)) (node (lf 16711622839) (lf 136904768684216) (lf 16711622839) (lf 16711622839))) (node (node (lf 86321394720907) (lf 495439944778072078) (lf 128653061865496) (lf 86321394720907)) (node (lf 17044175241230) (lf 1859683) (lf 126456320278586) (lf 17044175241230)) (node (lf 26941189365777) (lf 4722875450107926216752) (lf 26941189365777) (lf 26941189365777)) (node (lf 103366643826858) (lf 139104597278908) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 114908697059469) (lf 16309199059) (lf 11677319198) (lf 114908697059469)) (node (lf 6510092313) (lf 1044962122311188646) (lf 1597518) (lf 6510092313)) (node (lf 32439284441139) (lf 134156727763122) (lf 32439284441139) (lf 32439284441139)) (node (lf 576496490458316848) (lf 8657969249) (lf 576496490458316848) (lf 576496490458316848))) (node (node (lf 1237015) (lf 1777753) (lf 100067235512366) (lf 1237015)) (node (lf 127005875298439) (lf 130307900334283) (lf 16643981390) (lf 127005875298439)) (node (lf 531454995955236886) (lf 7986896983) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1679561) (lf 3342675) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 83572547584016) (lf 1204359)) (node (lf 100615582834835) (lf 66526426882073) (lf 11677581358) (lf 100615582834835)) (node (lf 1515697) (lf 129758144512170) (lf 15704342614) (lf 1515697)) (node (lf 101167352135830) (lf 4722911483303528562776) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 84122371432583) (lf 13758980235) (lf 138548129792016) (lf 84122371432583)) (node (lf 10537361547) (lf 16980353237) (lf 126456051843126) (lf 10537361547)) (node (lf 1433647) (lf 7584211023) (lf 131957099724906) (lf 1433647)) (node (lf 16711622809) (lf 8255332411) (lf 16711622809) (lf 16711622809))) (node (node (lf 43432789811215) (lf 53331750412305) (lf 10469228572) (lf 43432789811215)) (node (lf 2080579601) (lf 133056343859394) (lf 138550948364346) (lf 2080579601)) (node (lf 12953460911) (lf 132506990739632) (lf 12953460911) (lf 12953460911)) (node (lf 68723839311931) (lf 1007735) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 936845489248256136) (lf 16443416787) (lf 1597470) (lf 936845489248256136)) (node (lf 30239724199943) (lf 136905372803303) (lf 15705071722) (lf 30239724199943)) (node (lf 133602945163411) (lf 136905641320661) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115490054320) (lf 3326211) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1597587) (lf 1646665) (lf 100065222246416) (lf 1597587)) (node (lf 1253401) (lf 119311240331416) (lf 126455514972206) (lf 1253401)) (node (lf 1908873) (lf 68727060930667) (lf 16912449622) (lf 1908873)) (node (lf 66524279136309) (lf 136905641238745) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 13624254603) (lf 14832771277) (lf 100065759117336) (lf 13624254603)) (node (lf 103914386186389) (lf 16980353181) (lf 136351656640566) (lf 103914386186389)) (node (lf 495421800352890894) (lf 7449960495) (lf 133057014022256) (lf 495421800352890894)) (node (lf 67623924949019) (lf 68727329366109) (lf 67623924949019) (lf 67623924949019))) (node (node (lf 43433863667727) (lf 132505178546321) (lf 10469687324) (lf 43433863667727)) (node (lf 6509813777) (lf 61029808136231) (lf 12885688384) (lf 6509813777)) (node (lf 132504104607919) (lf 4501537042520553046066) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472891) (lf 8658067577) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403111059) (lf 16443482325) (lf 15435874334) (lf 10403111059)) (node (lf 15503581351) (lf 16712016103) (lf 16913031292) (lf 15503581351)) (node (lf 133053122240658) (lf 138554908754132) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630403) (lf 3350935) (lf 1630403) (lf 1630403)))) (node (node (node (lf 13355786375) (lf 13490512009) (lf 9664315408) (lf 13355786375)) (node (lf 972878684850667656) (lf 14832787659) (lf 136351119769646) (lf 972878684850667656)) (node (lf 102816082649227) (lf 139104127639757) (lf 16241279072) (lf 102816082649227)) (node (lf 106115288719513) (lf 136905574121688) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476885643) (lf 15906480269) (lf 10201251864) (lf 11476885643)) (node (lf 990878240020267148) (lf 6510321745) (lf 12482887738) (lf 990878240020267148)) (node (lf 96768768655502) (lf 1974385) (lf 138554706460786) (lf 96768768655502)) (node (lf 549471593488007194) (lf 139104664527037) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 95667176464522) (lf 131955422724240) (lf 133051376877596) (lf 95667176464522)) (node (lf 6509797393) (lf 4353927053985891008550) (lf 133053792796736) (lf 6509797393)) (node (lf 16174686353) (lf 133605898215603) (lf 16174686353) (lf 16174686353)) (node (lf 138551351550138) (lf 8658034801) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 86321931657363) (lf 531473140380483606) (lf 16643981342) (lf 86321931657363)) (node (lf 100617059360903) (lf 16712016073) (lf 15704342606) (lf 100617059360903)) (node (lf 531455546046693414) (lf 8121147479) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 11953940565911115726914) (lf 3162443) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 11208417415) (lf 15638143177) (lf 128652524994576) (lf 11208417415)) (node (lf 32437673615371) (lf 120960373571738) (lf 13087719478) (lf 32437673615371)) (node (lf 102266259726474) (lf 138554371817676) (lf 131956831289446) (lf 102266259726474)) (node (lf 136901614297241) (lf 8389615731) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112710479093899) (lf 495439944778039310) (lf 131951596797976) (lf 112710479093899)) (node (lf 2080612377) (lf 63229100089443) (lf 128655343566906) (lf 2080612377)) (node (lf 62125695688749) (lf 4722875450107926020144) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366643826842) (lf 139104060407996) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 792713258540826760) (lf 16309182611) (lf 12214255646) (lf 792713258540826760)) (node (lf 6510092305) (lf 127558852591782) (lf 704579) (lf 6510092305)) (node (lf 32439284424723) (lf 1099011914909499570) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115490054320) (lf 8657969217) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 30238650343447) (lf 53332287348821) (lf 102266258800686) (lf 30238650343447)) (node (lf 1450151) (lf 130307900334251) (lf 16912449614) (lf 1450151)) (node (lf 101717107957927) (lf 7986896951) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 3342691) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1597575) (lf 127007083520135) (lf 85771570872336) (lf 1597575)) (node (lf 100615582834823) (lf 66526963769369) (lf 11677646894) (lf 100615582834823)) (node (lf 1450121) (lf 129758144315562) (lf 16107044950) (lf 1450121)) (node (lf 101167352037526) (lf 4722911483303528562744) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10268844169) (lf 15772246155) (lf 85772107743256) (lf 10268844169)) (node (lf 12550643867) (lf 14832803997) (lf 128655075131446) (lf 12550643867)) (node (lf 495422350444281894) (lf 7584210991) (lf 133056611369066) (lf 495422350444281894)) (node (lf 1531963) (lf 8255266875) (lf 1531963) (lf 1531963))) (node (node (lf 43433863553039) (lf 62127843434513) (lf 95667980976156) (lf 43433863553039)) (node (lf 4362330137) (lf 133056612294850) (lf 13087801408) (lf 4362330137)) (node (lf 11879702673) (lf 132506990543024) (lf 11879702673) (lf 11879702673)) (node (lf 68723570860085) (lf 1007727) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 936845489248239752) (lf 14832836821) (lf 639006) (lf 936845489248239752)) (node (lf 56628540203047) (lf 132506789404873) (lf 16107724912) (lf 56628540203047)) (node (lf 133603213598867) (lf 139104664576213) (lf 133603213598867) (lf 133603213598867)) (node (lf 614467) (lf 3350935) (lf 614467) (lf 614467)))) (node (node (node (lf 106662426919046) (lf 14027399367) (lf 102264245534736) (lf 106662426919046)) (node (lf 119307280507029) (lf 1810643) (lf 128654538260526) (lf 119307280507029)) (node (lf 1400875) (lf 68727060930637) (lf 15435874400) (lf 1400875)) (node (lf 35737953558553) (lf 136905641238713) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403045515) (lf 15906513101) (lf 102264782405656) (lf 10403045515)) (node (lf 103914386137229) (lf 139103053652125) (lf 138550679928886) (lf 103914386137229)) (node (lf 792729753094504590) (lf 7449927759) (lf 136355548954736) (lf 792729753094504590)) (node (lf 549472143847866410) (lf 4722929499901061333052) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 96216999387275) (lf 131955422757064) (lf 10469769244) (lf 96216999387275)) (node (lf 6510092319) (lf 4353927054535982596166) (lf 126456722931776) (lf 6510092319)) (node (lf 132503030849681) (lf 134706483716307) (lf 132503030849681) (lf 132503030849681)) (node (lf 139100906021021) (lf 8658067569) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013723795) (lf 14832803989) (lf 15704342558) (lf 12013723795)) (node (lf 12282290311) (lf 136905372803273) (lf 704590) (lf 12282290311)) (node (lf 133053390676114) (lf 138555110105300) (lf 133053390676114) (lf 133053390676114)) (node (lf 1663171) (lf 3178821) (lf 1663171) (lf 1663171)))) (node (node (node (lf 10134610055) (lf 14564335817) (lf 9664380944) (lf 10134610055)) (node (lf 972878684850651272) (lf 1728715) (lf 138550143057966) (lf 972878684850651272)) (node (lf 129205167055019) (lf 139104396091597) (lf 16643981408) (lf 129205167055019)) (node (lf 136902151184567) (lf 136905574121656) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624500363) (lf 8707854109071898132620) (lf 10201333784) (lf 13624500363)) (node (lf 990895282651873428) (lf 70925010280529) (lf 12482953274) (lf 990895282651873428)) (node (lf 96218677297294) (lf 70926084186161) (lf 138555109113976) (lf 96218677297294)) (node (lf 103916399648939) (lf 139104597410012) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 95667176464518) (lf 1728595) (lf 138548935098396) (lf 95667176464518)) (node (lf 6510092317) (lf 127558852821190) (lf 136352327729216) (lf 6510092317)) (node (lf 132504104607889) (lf 134156727894226) (lf 132504104607889) (lf 132504104607889)) (node (lf 138551150198940) (lf 8658034785) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 117108525703317) (lf 531473140380385302) (lf 16912449566) (lf 117108525703317)) (node (lf 127005875364007) (lf 1925227) (lf 16107044942) (lf 127005875364007)) (node (lf 531455546046693398) (lf 8121147447) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 1679555) (lf 3244363) (lf 1679555) (lf 1679555)))) (node (node (node (lf 13355901063) (lf 1663051) (lf 131951059927056) (lf 13355901063)) (node (lf 102814874558611) (lf 1810525) (lf 12214452278) (lf 102814874558611)) (node (lf 128655344124075) (lf 138554573168844) (lf 133056342933606) (lf 128655344124075)) (node (lf 12953526425) (lf 8389615723) (lf 12953526425) (lf 12953526425))) (node (node (lf 112710479126669) (lf 1712209) (lf 133051108442136) (lf 112710479126669)) (node (lf 2080612369) (lf 106994141370980030466244642) (lf 131953878499386) (lf 2080612369)) (node (lf 35737416622097) (lf 4722875450107657584688) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366643761306) (lf 1056891) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936828446616682632) (lf 1089987672217763986) (lf 12482723870) (lf 936828446616682632)) (node (lf 811043) (lf 127008761233574) (lf 1597526) (lf 811043)) (node (lf 63225878470707) (lf 133605831098546) (lf 63225878470707) (lf 63225878470707)) (node (lf 12953551032) (lf 8657838145) (lf 12953551032) (lf 12953551032))) (node (node (lf 47830836387863) (lf 53332287348809) (lf 105564793733166) (lf 47830836387863)) (node (lf 1515687) (lf 130307900137643) (lf 786518) (lf 1515687)) (node (lf 101717107957911) (lf 7986798679) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745101) (lf 3285391) (lf 1745101) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e20c81430911 0x14e612183250471 0xb3a29dc2170401 0xc9c246453d86e6) (w 0xcc4248453f8a3a 0xb5229fc53f0646 0xb8c28b454181ce 0xc402945438a1e)) (q (w 0x151e16082d68a8b 0x152617183730709 0xf2a2a5c0ff0309 0x7cc18143238646) (w 0x45c09b454d83de 0x154607381268a9f 0x154e22d811708bd 0xe122aac18b0711))) (q (q (w 0xdd4281455785c2 0xdfc285455986e6 0x121a2acc5590a42 0x12b22adc49506ea) (w 0x12822aec3750706 0x157e2ae850b06ee 0x15861b983770949 0x158425683810a41)) (q (w 0x158e08981288ac3 0x159606780cb0831 0xd0a2b3c167001d 0x74405c45698622) (w 0x15b61b1835a8ad7 0x13122b7c3110605 0x12c22b8c4d90396 0x15c62b881d1039e)))) (q (q (q (w 0x78a2b9c4df001d 0x294007457582a6 0x73c28c40a58142 0xf4c28c45778972) (w 0x15e6276800e87a7 0x3a2bdc4c7001d 0x12cc007457d89c2 0x1b6036808a8aff)) (q (w 0x22e26583830935 0x160622e838308d1 0x80224ec49d001d 0x64428b45838552) (w 0x145a2c2c4a3099a 0x7d22c3c4ff06ea 0xdd426143ef87de 0xdd423a4589896e))) (q (q (w 0xddc23a458b88d2 0xc94233458d88ba 0xf9c1f5458f88e2 0xd8c1cc43e781c2) (w 0x164605581be87d7 0x6ea2c9c1030735 0x4c22cac1bd006a 0xdc426a4597822e)) (q (w 0xddc26b459989ae 0x5340ee459b8936 0x16761b18358829b 0x145a2cfc2c10609) (w 0x11d22d0c3d1079a 0x145a2d1c46b07ae 0x135a2d2c3d507b6 0x145a2d3c4cd07ae))))) (q (q (q (q (w 0x169e2d383df07b2 0x16a607682e905b9 0x16ae25183d70959 0x16b624682e50921) (w 0x2c613780b100f1 0x9be236832f08cd 0x16be233832b08dd 0xe84239816308bd)) (q (w 0xf2a2d8c477073a 0xccc26445b3873a 0x7cc16f45b588fe 0x120c00745b783da) (w 0x16ee13b84ca8b73 0x11ba2dec4db001d 0x2d22dfc473057a 0xf5c29045c18556))) (q (q (w 0x45409945c38a1e 0x171e0a281348b8b 0x17261bf83790a11 0x169428983d70a5d) (w 0x2140b081848a5f 0x85c10e83488b4b 0x121c14084948b97 0x6c60af81b08b9b)) (q (w 0x173e015803100b9 0xd241a2822f0639 0x1746087812c863b 0xf822e9c1210381) (w 0x38400083e90806 0xb5607182d48bab 0xf861f183e10001 0xec21f1c15902f5)))) (q (q (q (w 0x57c0d743b1861a 0x130c08984948baf 0x11ec0c8847e8bb3 0x1776073812c8bb7) (w 0xce01880330611 0xeda2efc3110609 0x64427545e18622 0xa942c145e3898e)) (q (w 0x179603e81768b07 0x97a2f3c15f02ed 0x100c1fa45e984ca 0x100e089812687eb) (w 0xd1a2f5c30d0679 0x8022f6c3430212 0x39c16845ef8422 0x42c1cc45f185c2))) (q (q (w 0x5742ea45f3872a 0x4140ef415b82b6 0x58c0c4415d83c2 0x17d60b181c08bab) (w 0xeda2fbc269076d 0xf7c26c45f986c6 0x84410545fb87a2 0x12542ed81768bfb)) (q (w 0xbec18d45db88f6 0x17fe1db83570456 0xf2a300c16306bd 0xf441e5460386e2) (w 0x86410782dc8c0b 0xd4e1a9836a8c0f 0xd12304c3dd0795 0x90c11d460b82a6)))))) (q (q (q (q (q (w 0xccc1e5423b864a 0x183e1b983ca8c1b 0xd62308c3150605 0x90c19c461382c6) (w 0x185e11383088c2b 0x20413b46198582 0x187618884968c37 0x187e23d838104ed)) (q (w 0x187c14480810855 0x17cc13d8487040a 0x187e246847b06ca 0xf541e6861d0921) (w 0x188604182768c3b 0x111a311c0c90855 0x189624180c3014a 0xb622fac11b0be9))) (q (q (w 0x5440f1462785d2 0x18ae17082ce8c53 0xa9c316c0c3088d 0x18be244829d08b6) (w 0x18bc244862508b5 0x9da317c2270c4b 0x30c22d4631840a 0xcbc1e54633888e)) (q (w 0x11ec1bb848d0c6b 0x12141d0800f02ca 0x11f41b284950c3a 0xd9c24b835f0ace) (w 0x189424182fb06ae 0x40c16f462f8c5e 0x82c31cc2d70c6f 0x120c31282fb0c5e)))) (q (q (q (w 0x11fc0cb86288c4b 0x122406c80db0816 0xa2421584850c3e 0x61a30fc3650be6) (w 0x3be04380ef0332 0x77a317c0c90856 0xe841e5463b8396 0x11ec317845a8c7b)) (q (w 0x18b6053862c8c5f 0x116a31fc1d103bd 0xdcc2e6862f0c42 0x12142438205092a) (w 0x1234312861f0912 0x18be310847a8c3f 0x3ce18f80f30c4d 0x3ca320c02105b1))) (q (q (w 0xb04321c35706ce 0x187e312861f03fe 0x124429f82e30a79 0xb8c30a4625891a) (w 0x46c2b34645865e 0x5a4004811c8c8f 0x189615d86248c93 0x11f2325c19f03c5)) (q (w 0x6e408e464d8c7a 0x19461ed84888c9f 0x194e24b83d10911 0xf2a32ac2430679) (w 0xb8419c465786fe 0x196e03f82768cb3 0xb540c1465d8856 0x193a32fc37f0336))))) (q (q (q (q (w 0x193e1af8309006a 0x188423d81630c99 0xf3c1a885f304f6 0xdfc22d853f0922) (w 0xe6a330c48d090e 0xa0c21581a50cb2 0x11ec310827b0cc7 0x191424a86610cbe)) (q (w 0x814121864f0576 0x1224242845b06fe 0x8ac185829d090e 0x125c24883cf0466) (w 0xc4c29f848d062a 0x193e241861f0402 0x8407886470c91 0xdbc17682d705b2))) (q (q (w 0xb041ab835f0612 0x80411583150c9e 0x185230fc4830c3e 0x814139461587b6) (w 0x193e12383388c93 0x1986246837f090d 0x199606180b5088d 0x9cc13d86630b99)) (q (w 0xc2c2428243040a 0x14fc246861f04ae 0x121c24883db0cc2 0x198e12d82008cc3) (w 0x192a330c6610911 0x11fc205842b02ae 0x199e06780cd0192 0x1984334c3130cc5)))) (q (q (q (w 0xae2330c61f0906 0x3fc1cd466b8486 0xb04336c2ed05b2 0x19c606d842a8cdf) (w 0x19ce0cb819d08fe 0x19d617680f105b1 0xb04243838308f6 0x98c2f946778cc2)) (q (w 0x19e618a83630402 0xb5a1f8c3f103e9 0xc2c13982030cb2 0x187c33082c104ae) (w 0x19ba32cc243064a 0x1224242865904f6 0x12443308677090e 0xb64010820a8cb3))) (q (q (w 0x1734139467785ae 0x187c12b84870ab6 0xb0432c86390406 0x120c33484890cc2) (w 0x19e432946598c3e 0x120c32c861d092a 0x160c2fc461d8c3e 0x694315839a8c3f)) (q (w 0x9dc13d82830856 0x20c246837f0a7e 0x197a329c48d040a 0x194c23d864d02c6) (w 0x121422d82bb040a 0x80411184890606 0x121c1bf853f0906 0x123430e84910ca2))))))) (q (q (q (q (q (q (w 0x122433584848c9b 0x17e42f9829f04f6 0x1944326849706c6 0xae2326c4910c3a) (w 0xd5a328c24307aa 0x81429e465386de 0xdcc1ea83848a7b 0xaec29e465985c6)) (q (w 0x121c1118303090a 0x14fc326849505c6 0x804246861d0922 0x92c1a3453d8906) (w 0x197e31583428c9b 0x92c20580450479 0x814197865f047e 0x121c242845b06fe))) (q (q (w 0x14f411183030576 0x123430e84830402 0x197e31583948a7b 0xdfc13d82890cb9) (w 0xdfc19782050cbe 0xaec243848508b6 0x14f4246836506ae 0xc3e18783388cbb)) (q (w 0x1522152c2a5076d 0xeb63288645075a 0xd5a2a4c3d70911 0x189624682050c4a) (w 0x12541b9862b0689 0x17b41288155091a 0x121419782050c4a 0x121c24a848d03fe)))) (q (q (q (w 0x14f432e83570576 0x199c22d45ed8c3a 0x12141d684910c4b 0x125c24485cd091a) (w 0x12542a485ed06ce 0x8021d6c65d0a7a 0x17342ab453d8446 0x1254241855b0cee)) (q (w 0xd5c1b0848906ca 0x120c29e83ad0582 0xeb430e82c10606 0x155e17283428a93) (w 0xf4424a8363092d 0xd5c2a4848907ae 0xf2a1d6c3ad0582 0x740c14549879e))) (q (q (w 0x7cc16245ed830a 0x18ae0358078858b 0x82a104c1ed0411 0x7c412f420b83da) (w 0x8a60f7822884bf 0x17f22f4c1f10bd1 0x79c11045fd83da 0x7a60f4825883cf)) (q (w 0x191206fc0df057d 0xf6c19c422187b6 0xafe1c1862084b3 0xf2a30dc2830c35) (w 0xf9400046458706 0x3861f480e08003 0xfc20fac3f303e9 0xffc0fa43e58802))))) (q (q (q (q (w 0x61f6800083eb 0x37e16481eb01bd 0xd4a0f5c1f30585 0x7cc00742c984ca) (w 0xfa6232800e86a7 0x3a1f6c4e3001d 0x139c00743f189d2 0xffe272800e87e7)) (q (w 0x198a200c3830c35 0xc0a271c3ad0906 0xca41e544e58446 0x194601a81208c37) (w 0xd7a32ec08304e9 0x5da132c35904ca 0xcac1e5465f8106 0x198e07d81868cc3))) (q (q (w 0x2ac0c180fb0b71 0x7341de466982c6 0x19ee1d383ca8cf3 0xf2a33ec39f0795) (w 0xc2c19c467f86fa 0x1a0e19283ca8d03 0x3a340c681076d 0x192424646858032)) (q (w 0x1a1e12b82728c93 0x2da344c3a30795 0x1242345c44703a2 0xda42f946838d06) (w 0x7440ca81de8d1b 0x33c064847f0856 0x17de13385f68d1f 0x111a348c1d103c1)))) (q (q (q (w 0xd0a347c0c30d1e 0xd12349c213041e 0x194a34ac3470432 0xb0418146978582) (w 0xa400880008d33 0x7a2000c23d0472 0x46139827700d2 0x1a40f4800107f5)) (q (w 0x151a000c27304ee 0x8a2034c61d05ce 0x1a4c2a341e98456 0xd9c111820105d2) (w 0x120c18883b70d32 0xeb410681f487f7 0x9cc008825707f2 0x4624984810916))) (q (q (w 0x1a0a0fac2070b71 0x1392106c55b0c4a 0xa40f343f98626 0x138a014c23d0472) (w 0xb9c34c81e78446 0x1a1a11cc54700d2 0x7f41d644e58406 0x67c0ef455b8d2e)) (q (w 0x11fc34bc1cd0d27 0x116c064842b019e 0x11f41ce84970d37 0x1a761068493074a) (w 0xc2430e811b03e9 0x138a34fc2c10d32 0x1a7c111822703ea 0x156c1d0825d08fa)))))) (q (q (q (q (q (w 0x7d611c83fb092e 0x1a6430e81fb063d 0x7d42ad829707f7 0xb7a0fac20d0d3a) (w 0x33c23f469f840e 0x16e407d869e8d43 0x11fa07dc2c102ca 0x1ac06780c30d16)) (q (w 0x596160835f00e2 0x186411380350539 0xd7c0b2816901f6 0xd622d82c1075a) (w 0x30c23f856b088d 0xc2408e802b019e 0x116c01a82970532 0x1a740fa869b0582))) (q (q (w 0x1a6403483fa806b 0x121c2ad829509ca 0x84c16c40698b9a 0xa4434c40fb85be) (w 0x59616083570766 0xc2c17086150921 0x139434c85470472 0xd40348165052a)) (q (w 0x121c10683c5078e 0x174a01ac69d0b9a 0x155433440698536 0xd84034829d0152) (w 0x176a0b2c16306b6 0x1a41de8159039a 0xa72034c2290456 0x11ec04180690c5a)))) (q (q (q (w 0xe7c24b83c502ca 0x116c24783a708fa 0x121c2e6869d006a 0x1992034c495041a) (w 0x6fc1b381cf00f2 0xa7401b802d0bfe 0x189403480090156 0xe7c24b869d08b6)) (q (w 0xd424783a708fa 0x7340df402d841a 0x60c0cc808880d3 0x48400180f10baa) (w 0x11ea03cc1630382 0xa6422d80790cba 0xf14016825704ba 0x11f434e85cd090e))) (q (q (w 0x83401a848f074e 0xb41568632805b 0xd4247839f092e 0x1a3c317402d841a) (w 0x11f41d0849708b6 0xd62468205078a 0xeb40fe868f06dd 0x58c300835b0586)) (q (w 0x1a7401680350906 0x116c10684870b9a 0x8341e2845b0c5e 0xb424682050b9a) (w 0x29c0de4035890e 0x814343803480f3 0x8341e2802d091a 0x15a2016c5cd090e))))) (q (q (q (q (w 0x14e201ac217043a 0x28c0df4165843e 0x6f2106c11b03eb 0x151c24642138ca2) (w 0xa5618f83028473 0x60a120c241061d 0xb4244429982c6 0xaac1538200805b)) (q (w 0xc3e0ab81e28537 0x111e1818233063d 0xfbe01483f507dd 0x90c24882ef0ad1) (w 0x4141a243f5847e 0xb5c108867689cb 0xa2c14482008a73 0x156e14486228aab))) (q (q (w 0xdec34186670911 0x15ae22d8493090e 0x14ea2dcc1a303c5 0xe6a29dc267045a) (w 0xe6a2e6c345020a 0xe3434045d38346 0x88c30845db85c2 0x80c20084868bff)) (q (w 0x3fc215847b05ba 0xbb41cd81a50336 0x100423d4611805a 0x18660d2819b0856) (w 0xe6c17a85ff0401 0x186424784830d1a 0x12341628487040a 0x125c01684890c22)))) (q (q (q (w 0x6fc038816c8c23 0xe8c30846258376 0x18462b58493073a 0x156c100828b0c45) (w 0x1a822adc483062a 0xb42ad83bd039a 0x160c1fa82b88ab7 0x184413d855b053e)) (q (w 0xe8c24b847d091e 0x116c2b5839d074a 0x124c01684830912 0x11f60cd839a87eb) (w 0xbc42e6449385da 0xc942d6455b8622 0x7c2fe456b865e 0x120c16085388b5b))) (q (q (w 0xbac0f383fa8b9b 0x1234160867483cf 0x121c1c1837f08f6 0x187a1fdc3f5005a) (w 0x9622fec4830c3a 0xe5a308c243061a 0x184424846238ce6 0xb2308c2e105ca)) (q (w 0x3c40c1462d8ce6 0x14e4316839706a2 0xe0c23d83f50906 0xdfc24684970c22) (w 0xf241fd848f090e 0x9621fdc02d0912 0x12442fc82430616 0xb8410e82e50b06)))))))) (q (q (q (q (q (q (q (w 0xd8c31182598906 0xdfc23d848d07f6 0x122401684870706 0x198a1fdc3f50792) (w 0x90c2ed4611810e 0x12322edc2e50922 0xe0c1bf847b0926 0xfee1fd802d090e)) (q (w 0x11ee247839f0cc1 0x95c11186990c91 0x124e1d6861d09c6 0x15ac249867d091d) (w 0x9ec1fd802d043a 0x116a249c48707ea 0xeb4145842b0cb6 0x9ec1fd868704f6))) (q (q (w 0x124c2e6848d040a 0x11ec24383f5005a 0xf2a1d6c3fb092e 0x81430c447b87f6) (w 0x8741cb85cd091a 0xd8c24484870bfa 0x124e1fa83ad005a 0x124420581550691)) (q (w 0xae411f8243048a 0xeb413d848904b2 0x123c195802d07ea 0x69433842598926) (w 0x176c1cb81a108fe 0xd8c2448259053e 0xeb4249848f0656 0xd5a12cc02d07ea)))) (q (q (q (w 0x123416182050d0e 0xd8c249848704b2 0xfd4241827b075a 0x8e212cc3fb005a) (w 0x123a11cc203040a 0xcbc195848d0cde 0xfdc13f83e4853f 0xbdc11c80290022)) (q (w 0xa61a584810916 0x8e401482b30021 0xa7c23d40118696 0xa601683f504b2) (w 0x9fc13e824107dd 0x79c24682050cd6 0x120424583350486 0x121c170829f092e))) (q (q (w 0xeac19c41e7891e 0xbc4248824303ce 0x125c1cf829f05c2 0x11fc067845a83cf) (w 0x19ac141842b0ba6 0x122401481e7090e 0x8e601683f504b2 0x10aa120c1050691)) (q (w 0x8fc15c8283034a 0x8e4248839b0482 0x96401481e7090e 0x8e601683f50912) (w 0xa8c150829f0021 0xe7c2478239090e 0x96401481e7092e 0xfd4016848907f6))))) (q (q (q (q (w 0xa61b185f28023 0xb400883f504b2 0x80418b85f88023 0xf2a016c25b0b06) (w 0xc4c10041e78702 0x9061b482008473 0x17d212cc3a30c35 0x96c1ab427d8156)) (q (w 0xd42fb820084ff 0xba4305429f8622 0xa8e0b381c08543 0xe6a159c20304ed) (w 0xc6a161c2ed034a 0x159c0de42f783fe 0x460088484866b 0x6841cb83b503b9))) (q (q (w 0x14ec1ca433982a6 0x8cc1a143ad876e 0x6841cd43e58402 0xbc419c860a87df) (w 0x125424884970673 0xf5c1ed83d108fe 0x46008848907be 0xe5c1fac26906d9)) (q (w 0xfee160863887ef 0x6fa1c3c585070d 0x43c094440b822a 0x11ee08b81c08857) (w 0x17aa240c2c10611 0xe8424c44858642 0xec61cf83b08913 0xd5a245c0a7037d)))) (q (q (q (w 0x4d2246c26904c6 0xb04246448f80a2 0x124e07682d88923 0x2da24ac1510c95) (w 0xf2a24bc1cf013e 0x87410044e387be 0x15ae16084910a72 0x6ea2e6c0ed0261)) (q (w 0x14522edc1bf00e2 0xe841ce84b902c6 0x17f606a84448bef 0x3a30cc11305f1) (w 0x5a41af461b80de 0x12e408985108c47 0xcee170833a8c5b 0xb7a317c0e705a5))) (q (q (w 0x4a200cc0190036 0x172c10046338282 0x8e62e582388c73 0xeea309c3630c25) (w 0xa5c18481b7051e 0xd641ab807302d2 0x8ac184464986c6 0xf3c31e4651860a)) (q (w 0x133430a84c88cbb 0x177428e46158c66 0x18402086150952 0x114c06184708c67) (w 0x13420446618a26 0x10c20a4663808e 0x1854021c66308ce 0x8c04780b30cc2)))))) (q (q (q (q (q (w 0xa34104863300aa 0xc0c18582350c3a 0x7c4246820105c2 0x424086810306ae) (w 0x774111853f043a 0x46c0dc8647036e 0x8041c9810f022e 0x5a408481f1091a)) (q (w 0xd641ab8073043a 0x20c1c182748047 0x118406684108167 0x8c3284209899a) (w 0xd5c0f8821d0402 0x6941464023891a 0xa5c14a441183f6 0xe5c24686490822))) (q (q (w 0x114a011c3570046 0x104625f84710132 0xd5c0f882ed0a71 0xc0c117824e8a7f) (w 0x8c10b8357052e 0x4141cb40238a7e 0xfe410082f50b96 0xd5c0f8848d0046)) (q (w 0x35c22240238be6 0x132402684608a7f 0x5960b283088b97 0x1856210814b09a9) (w 0x4cc098802f0d09 0x18ce0df85db0c3b 0xef41dc826d06d5 0x3d404381888c8f)))) (q (q (q (w 0xd64132836e8cc3 0x1876054861c8cc7 0x132a332c0fb0415 0x4c2333c4cf040a) (w 0x13da334c10501fe 0xd12124c2450492 0xd8c1dc466b8622 0x127e102849e8ce3)) (q (w 0xc22339c2330635 0x6840f14675822e 0xbe615d82f88d03 0xee61dc86730775) (w 0x1a0e09881170639 0x3e600c80f90269 0x3c075c0eb091d 0x3a247c465022a))) (q (q (w 0x123c0998051009e 0xd04127448f88ca 0x4d2127c22f0432 0x60c30d8017003a) (w 0x160c1de4341830e 0x1a2e08183968d0b 0x1a2c1b682690b25 0xcfe193833e8d17)) (q (w 0x94e12981fb04a9 0x1172128c1ff04a1 0x11a42c58383033a 0x4d4018812284ab) (w 0x41407f86690d1b 0x1a6e1a882c48d1f 0x772245c1cf0915 0x3f41a4469d839a))))) (q (q (q (q (w 0x3fc07e81e48d3f 0x1a8606d846083cb 0xecc27246a38852 0x139617885f30736) (w 0x1a960d081a50d45 0xecc1a146a788d6 0x139429d86a7072e 0x1a72272c2f108ca)) (q (w 0x100421446a78342 0x1aae06d84288d53 0x1a9617886a5072d 0xb3407182d908d9) (w 0x2041e5817904ee 0xe8c2348429031e 0xc5c23782c70aaa 0x11cc13d84650622))) (q (q (w 0x14fa0bcc45d07be 0xb361de818f839e 0x119431c417982f2 0xd362df834c8c73) (w 0xb640c1846d02b2 0xb1c1d1863901fa 0x1194188831708de 0xd84166847305e2)) (q (w 0xd8c1b481790722 0x5e617884e50d4a 0x1a72166c37b08d1 0x5e4230863982a6) (w 0xd8c1c88473059a 0xf2a0bcc46b0d4a 0x11ac1ef82d904de 0x118422e83a306fa)))) (q (q (q (w 0x6840cd8473058e 0xe6c237836301fe 0xbc40bc855b0be6 0x57c1a6417988ca) (w 0x66c16c845d08da 0x156c1cd82c701fe 0xe941b082f108ca 0x5e422f836308e6)) (q (w 0xe6c0cd845c859b 0xd8c23982cd06fa 0x1a82166c5f305e2 0x11ac1a6c3970342) (w 0xedc18b85550852 0x16fc30c455b88ca 0x524236845b0652 0xd2434f82d90616))) (q (q (w 0x156c1b182c70686 0x11942b4846f074e 0x374235455b88be 0x54c204846101bb) (w 0x6841cb45bf82aa 0x11ac1b4834c8d3f 0xc5c2aa82010852 0x85c23285bf068a)) (q (w 0xbc416681790ab6 0x934100417989ca 0xdfc172846c859b 0x151a1a6c4690b16) (w 0xb62272c21d0422 0x3b4332455b85da 0x1401b82c1023a 0x5a408581868b7f))))))) (q (q (q (q (q (q (w 0x81c010801f0cee 0xb0423285bf07d2 0x24c3544021806e 0x96c1ab827108d6) (w 0x119411182010ad6 0x42c23482030582 0x81c00a801f0cee 0x840b1856708ba)) (q (w 0x7e01b82c108ca 0x14f4103825d07d1 0xdc00f835f04ca 0xfa200fc2c108ca) (w 0x24e12e8021844e 0xc44238816508d5 0x7f410380930ca6 0x7c18284670406))) (q (q (w 0x1410540938582 0x1407983e8800b 0x89c12d835706ce 0x19440498201060a) (w 0x161608465003e 0x190a00fc1350239 0x1022049c1ff04b6 0xf5408480610c9e)) (q (w 0x8d411784710b1e 0x54049820107f2 0x19dc10582e10032 0xc2c23a846708ca) (w 0x5616080050d32 0x49c021813900c1 0xac22d8333025a 0x43c23380330232)))) (q (q (q (w 0x85410780050612 0xb0400a80fb01c6 0x1c41d9829c8057 0x9741ab835f0ca6) (w 0x7f4103802b07d2 0xb040028699002a 0xb04108866c800b 0xbb433b4015800a)) (q (w 0x141608465002a 0xe8423b400587f6 0xe6c23a401588be 0x14da015c27b0502) (w 0xce2d0851907ae 0x1862fd83d30999 0x10da049c1970735 0x145a0b2c281050a))) (q (q (w 0x5960b284410506 0x85627f82870869 0x514132c19303c5 0x59410a850a850b) (w 0x85607182d282cb 0xa1e21f82830a29 0x5ba1d9c0310261 0xf4e0c3818300de)) (q (w 0x11ca1d9c3b30269 0x8e21fcc46d000a 0xe6c18e839704d2 0x42408181348473) (w 0x14f607681ea8a6f 0xcf415c83ab0795 0x102215cc24307b6 0x5a206ec56501ba))))) (q (q (q (q (w 0xcf6035862b0396 0xf2a15cc3270571 0xf2a1d5c3a10abe 0xcb42b14565865a) (w 0xb1e0f982c68ac7 0xa92104c0dd0411 0xf3c24242a586ce 0xec61e783b0890b)) (q (w 0x196a2b5c3a70c31 0x7c401645a18506 0xf361e68602805b 0x15602a800300ad) (w 0xf3202bc32d0ad5 0xde412c43cd873a 0x15ae1bd868884b3 0x16fe28c80c308ad))) (q (q (w 0x151c16086410415 0x17ee34681308a8f 0x148a301c2e105a1 0x47230cc4fd040a) (w 0x4761828303006e 0xc0e23682e308e9 0xc1a16fc66505bd 0xab41dd4305844e)) (q (w 0x24a320c38906c2 0xbf41a2409387ee 0xcee19d839685fb 0x190e210824709f1) (w 0x772327c0e90261 0x18ca332c1a1028a 0x7dc14a4633822e 0x7020fbc1f303de)))) (q (q (q (w 0x18a420442958156 0x19de06b846101aa 0x6ea346c1490c9d 0x740c2469982c6) (w 0xdaa00ec1630532 0xbde1dc864705ee 0x85e10c82170735 0x4ba07ac0f5026d)) (q (w 0x3c40c341378212 0xdae0db81dc8433 0x119a350c0f105bd 0x1aa622d86a58666) (w 0x34c33b819f0851 0x119a33bc1cb088a 0x81400046ad840a 0x19de33b846a8003))) (q (q (w 0xe7c239800508dd 0xfd41cd46af873a 0x3a40c343f5872e 0xaf402b46b18332) (w 0x1ad61b183968d67 0x8020d8c3a50361 0xe8c25e46b78496 0xe0428f46b9874a)) (q (w 0x20c03e84348d77 0x10b403f84a080fb 0x32420c407d80fa 0x39c290407f818a) (w 0x89c28840c5895a 0x43c0934521873e 0xff406f82d08d7b 0xb4611a831e81bf)))))) (q (q (q (q (q (w 0x13c218fc2ed07dd 0xcc41e543ef8666 0x1afe30684f087fb 0x1b06235808309fd) (w 0x1b0e1be83830a11 0x1b16199832d09e9 0x17a02bc30d00ad 0x78202fc063020e)) (q (w 0x7e4329430d8296 0x8f2329c1f303e2 0x17aa363c205065e 0x122a123c3cf048e) (w 0x6341f345eb822e 0xf9e08d8590831b 0xe0436182c10a05 0x46608c81328b23))) (q (q (w 0x171232ec3210cb9 0x6416f45c5809e 0x27604e83e08033 0x132a1f0c2e5072d) (w 0x3b42ad46c9819e 0x13fa366c2c10d97 0x138a364c4690d92 0x51432546cf8742)) (q (w 0x13fc06484350da3 0xb62369c6c908d2 0x1b0c1e546d58212 0xbc42aa839a8daf) (w 0x2da36cc1a5062e 0xd8c1dd46db80ea 0x42c335868e8dbb 0x1b7e1d285088d1f)))) (q (q (q (w 0xff2370c2ed0d69 0xccc27746e38702 0x1b9e0b981ae8dcb 0x1b9636986e5090d) (w 0x143427f83d10755 0x12da1d5c6e5096e 0x1ba628683d10c7a 0x14341d086e70259)) (q (w 0x1bae02684ee8dcf 0x12dc36984870dce 0x272373c4a10dd2 0x5cc07081b50136) (w 0x140426e812d01ca 0x12841d0848708f2 0x1b9c37581c70392 0x143436984870dd2))) (q (q (w 0xf4431e409b896e 0x27625b84ff0a1a 0x194410084e50cd9 0x1644281802306ca) (w 0x44c282809d0702 0x12dc26f809b021e 0x13fc36984870942 0xf4437283ab0dae)) (q (w 0x14341d084a109fe 0x4b204dc469096e 0xc5430f409d809a 0xf2a070c28b0aaa) (w 0xd9c13f40e58dca 0x5ce07180fb0402 0x3920e3c2c10c91 0x13fc28583d70abe))))) (q (q (q (q (w 0x1a5415286b681cb 0x9fe18881c9868e 0x4f409d8507082e 0x11a209dc13909be) (w 0x54c33540498092 0x4f617082e30a0e 0x4ec0ad804b08d1 0x137409681270092)) (q (w 0x6ac07384790a02 0xe9c1d285050a12 0x1b4c243809b078e 0x5d2024c4a1096e) (w 0x121c25080e70abe 0x12607280490da6 0x4ec025c18d01bd 0x141423c8501024e))) (q (q (w 0x12a06fc0e70a12 0x4f402480df0222 0x128423c850101ce 0x1b2404d86d3090e) (w 0x14141e3855f0a16 0x12dc07283a5074e 0x12e37584868093 0x87c283823b09dd)) (q (w 0x4b408784810bbe 0x141416083c709fe 0x121c1d28509074e 0x140c234804b0136) (w 0x1b4c07284b70092 0x140c16085ff02e6 0xe9428285090092 0x12dc26f80e5074e)))) (q (q (q (w 0x79c25040498136 0xce428383db064e 0x37e176869e8097 0x1b2402583630a06) (w 0x1b4c243809b09fe 0xc9c25086d70092 0x141c1ed86d3090e 0x1b2404d80490672)) (q (w 0x180c35a404b89fe 0xaec28180e70342 0x14142848649038e 0x12c1e283a7074a) (w 0x12419c8507064e 0x1b4c24384a1096e 0x5a2024c6c90136 0x19cc36e404b80e6))) (q (q (w 0xc441a3409b8ce2 0x44603e846881cb 0xe6a093c2c105bd 0x92c166413b85e2) (w 0x56e1d98340827b 0x52434740f781ee 0x5d634a868482e7 0x1ad20c6c3710a11)) (q (w 0x9341a441ab8212 0x84416e41e785ce 0x8ee171833e843f 0x674175828b0735) (w 0xb7e07483d2859b 0x1b2211cc2390689 0x1b2431480490326 0xdd41bd853285cf))))))))) (q (q (q (q (q (q (q (q (w 0xd0603d86b0867f 0x11ba0fac11503e9 0xcb42b543ab8236 0x11e6196867c8767) (w 0x2ca12fc25f0539 0xdec255448784f6 0xe7429344dd8706 0x8142a044df873e)) (q (w 0x1406178823889df 0x3aa283c3830cbd 0x6dc098450d828e 0xcac19084f68a83) (w 0x1054121841e8ad7 0x5142a042498492 0xe7c28844158cca 0x156e160855a8a83))) (q (q (w 0x8c2c9838d0a71 0x8e27082c10ab6 0x12ba2c8c2ed05b9 0xf3c2894593873e) (w 0xe0c1bf84a48cbf 0x1a3e19984e28ce7 0xbc417a81f70401 0xccc19384f68d3f)) (q (w 0x1f4040842889ef 0x1b4e36283ca8d6f 0x10ac0df46d78022 0x11c4188846e8857) (w 0x612372c327065a 0xc2c19d46e78332 0x176a19dc14106c6 0x176e0b680090242)))) (q (q (q (w 0x13e2374c0730539 0x6ea375c4f50746 0x5541a241bb8426 0x50432a421385e2) (w 0xc2c0bc84710cab 0x1bbe18a85548ddb 0x144c109c6d90425 0xbfc09046d987ba)) (q (w 0xef4164829d006e 0x73c05383bb037a 0xd22090c48b055a 0xbfc0f442c985e6) (w 0xef42f4829d006e 0x73c05383bb0dba 0x11ca01bc48b055a 0xbd412041e98d12))) (q (q (w 0x1554120c39b0732 0x7bc113800e85e7 0xeee140863085ff 0xb1412c86170a21) (w 0x86628a82190a1e 0xc9c0bcc17908e1 0x122e199864484b3 0x5e22f4c2050c5d)) (q (w 0x40c1e941798282 0x38607083ea8c5f 0xb5a378c2e50735 0x1552379c1f303da) (w 0x42403246f5807e 0x174118869e8def 0xe64084836500ca 0x1b6c01b469f8736))))) (q (q (q (q (w 0x8bc02f46db855a 0xa2c2aa861f046a 0x3f402e405f87d6 0x9ac3154235804e) (w 0x8d2135c0950122 0x58c14c81c10062 0x4c13540318076 0x4e04385ed030e)) (q (w 0x173c08483f708f9 0x12fa11ac19d004e 0x13e2135c5310742 0x75405c447d874a) (w 0x173e2aa80968173 0x80403b826d016d 0x7541cd839905ea 0x2d2136c19d0aaa))) (q (q (w 0x3a153c2a700ee 0x674179462b81de 0xe6c1f5862e85e7 0x40e08186b48c5f) (w 0x23c0c2818702de 0x3bc007803d016a 0xf6157819d0c5e 0x2140c381010121)) (q (w 0x18f201ec03d00ea 0x67401e410186fe 0xf617980ef014a 0xd220b7c5d90a51) (w 0x1afc00842af85d2 0x1afe27f83830c5f 0x128c35f86d900c1 0x33c06e851709c2)))) (q (q (q (w 0x18404782188d7f 0xdb41cc85550b82 0xec01882a7046a 0xdc05380ef0afa) (w 0x113c35f819d0b4a 0x138428b80c101ba 0x17b40074031819e 0xf64317408f8b2a)) (q (w 0x33c27f803106ea 0x146401b81208063 0x144210cc5f702c2 0xe741cf85150ab6) (w 0x8d436d8518846b 0x16140bb4235814e 0x38c073850f046a 0x440de815902f6))) (q (q (w 0x5de25180a7078a 0x39c1f185d10381 0x8a11ac083009a 0x3cc2b34023834a) (w 0x12042cf86510a42 0xb040118663036e 0x145428882350a1e 0x15dc0e7839d073e)) (q (w 0x1384251808302ee 0xf141e381a709fe 0x30422784f1014e 0x8e00880cf0062) (w 0x21c04285f50af9 0xe7c37385150a22 0x8640de8577073a 0x30422780a70046)))))) (q (q (q (q (q (w 0x8e06781a70062 0xf2a018c6090a25 0x169c1e540f380c2 0x3ce1c180f282ef) (w 0x866251838302ed 0x3cc10c82130061 0x1384251838301ba 0x18430640318666)) (q (w 0x674172823881e7 0x4407984f08433 0xf40bb40f3819e 0xc419984e101e6) (w 0x4427f802309e2 0x3ce06780c1089e 0x29405c803f04d9 0x143c16686110536))) (q (q (w 0x161c1bf819d007a 0x30406e844f01e6 0x138400884f10062 0xc6067802309fe) (w 0x76a05cc1a90175 0x1bbc2fc40f3877e 0x13840c5858507d6 0x50413f85128353)) (q (w 0x2e40d480f30272 0x30406e844f055a 0x144427084a30106 0x14641d28515074e) (w 0x2e6278804d0742 0x4fc289827f0831 0x3ce27081390282 0xa720d4c2c10d41)))) (q (q (q (w 0x186c113830906aa 0x43c10a81870306 0x143c27085430252 0xc440aa81c88253) (w 0x143c10281290a26 0x66407780a50352 0x374227803d055a 0x13405c80f30182)) (q (w 0x144428a851909e2 0xf141d383a50742 0x8c25c8031078e 0x33c270801109fe) (w 0x42c07f82d88047 0x2e629c866c8063 0x117423383df0915 0x1af40df40dd88d2))) (q (q (w 0xccc06b8445014e 0x69411c40f388ce 0x11b407380f28253 0x117423b80dd0d5e) (w 0x376011845b08be 0xf7c14986ed0779 0x48429f40f38666 0x7261d18472837f)) (q (w 0x5b4035806f0121 0x6f40d2802700be 0x119402181bf01e6 0x8c020846708b6) (w 0x6fc079842a80bf 0x116c02f84670666 0x15542f9405f8046 0x3ce1b18671062a))))) (q (q (q (q (w 0x8c06e805f08bd 0x37623c846e80bf 0x11ca10ac3df08ee 0x11941bd808f02c6) (w 0x89e0ce85a508d2 0x16c411ac68f08cd 0x6742d28465011e 0xf7c06e408f844e)) (q (w 0x23e23b808f0b16 0x29c0de81610c55 0x35c222808f041a 0x63428540dd88ca) (w 0x58c0f4418d867e 0x8360b181ba83d3 0x11bc10683b308e5 0xfa2106c46907be))) (q (q (w 0x169401b801307ce 0x2141f44227833a 0x46c373826d810e 0x119a149c69902c6) (w 0x1b9418884710caa 0x89c14986470616 0x116c06e83df041a 0x8c02f845f0046)) (q (w 0xf7c33e847680bf 0xcb422e84690706 0x5e40df40dd88de 0x8c35441bf81ba) (w 0xb4c1708128841b 0x1423680e7040a 0x4a6233838308ca 0x193209dc1a50275)))) (q (q (q (w 0x155409d42278626 0x8c1138465054f 0x804130800085a7 0xb841a4823f049a) (w 0x1abc233846d0716 0xa0411a83c7073a 0xb4c000c4750322 0x116423283df08ee)) (q (w 0x1174234838308c6 0x4fc20481bf044e 0x8c22d814108e2 0x93434242618272) (w 0x6fc13080e50622 0x117c23284710812 0x17c09f81410272 0x1492072c02308b6))) (q (q (w 0x13ba0dfc531073e 0xe7411a424d8706 0x23c149847306f6 0x116c234845f08ee) (w 0x7a2047c0e50046 0x7a623781bb065a 0x7a414983110c8d 0x117c23881790b16)) (q (w 0xf7c072808f0282 0x17e02f802308b6 0x23e19383df0cf9 0x3961c1832709c5) (w 0x9c02e86f50d3d 0x1b1c0208043034a 0x1abc222847308da 0x90c07280d7073a))))))) (q (q (q (q (q (q (w 0x23c237846508ce 0xfe2072c4770706 0xa041c583cd05c6 0x7a61c183df0322) (w 0x414084802b0571 0x7a423a80e508ce 0x11c4193808f08de 0xae1c1847708b6)) (q (w 0x102402182450d8d 0xe740948472811f 0x85423b80e589c6 0x23a094c4690706) (w 0x138c357846d02aa 0x116c106812908ce 0x1174015838308ee 0x76a015c02308d2))) (q (q (w 0xf7c01584750322 0xae011845d0386 0xe0c23b820d01c9 0x11c406e846908ba) (w 0x4e4011845b0282 0x102411380010056 0x50409f80dd08e2 0x11dc1c1802b0272)) (q (w 0x119422c846308ba 0x8c22d83df08d2 0x14ec05a400180be 0x140c1c084a08057) (w 0x8c0c7408f8ce6 0x402f802308be 0xe7c1d581c08003 0xccc1e584770b62)))) (q (q (q (w 0x169405383e908ce 0x35c222819901de 0x4011845b07be 0x117c02f8023031e) (w 0x3c414c405f8046 0xdec2368473016b 0x376234825506fe 0x1724281837b0a3d)) (q (w 0x401180dc81cb 0x6011845f00be 0x17e35286cf08ed 0x11bc1d280f308e5) (w 0xf7c12c867b0796 0xf7c32040dd88ca 0x3ce22e82810322 0x1b22094c31102e9))) (q (q (w 0x37429f847501e6 0x4011845b00be 0x8c02f845a81bb 0x119401e405f8002) (w 0x8ea079c1a70a7e 0xab429f41558486 0x5542388311077a 0x14236846707be)) (q (w 0x11c20bac46f08e6 0x5d409c81410252 0x138c1d383a508de 0x119435280f308ea) (w 0x374000802308b6 0xaec12640dd80be 0x14324846d01e7 0xe94237846708e6))))) (q (q (q (q (w 0x1a9422e84e3074e 0x116c02f80010d92 0x38423941298046 0x138c1d383a508de) (w 0x1a942328129033a 0x8c22d800100be 0x19ac09c81da8253 0xe2c17082e308e2)) (q (w 0x11bc239800508da 0x64427183a7074a 0x11d414083df08ba 0xa74042802082eb) (w 0x1a6c1a780a5030a 0x4742f0819901de 0xc440028465055a 0xf7c0aa847103a6))) (q (q (w 0x142368467034e 0x1022010c46f08e6 0x50409f847104fe 0x11bc23980210272) (w 0x5d427183a7074a 0x1194352812908ea 0x4364802308b6 0x8602f80dd0386)) (q (w 0x12e1ab804b06b1 0x11c202fc1790b15 0x16042c5846d0432 0x4e40a0805f08ca) (w 0x1b241bf802308b6 0xcec30f405f8042 0xf7c1b183e108e2 0xb3412a84650792)))) (q (q (q (w 0x822052c5810b16 0xebc18585570496 0xf841cd83610aaa 0x162c23283c5069a) (w 0x3761bf846d04aa 0x11c41d882b50909 0x29423b81c501ba 0x11b4239800508de)) (q (w 0x1b241bf837b00be 0x4011845b07be 0xccc20140018042 0xb9405c402189e2) (w 0x8c000846a80bf 0x8e04583ca8003 0x1672052c6e308fd 0xa0413b40dd87c6))) (q (q (w 0x20c33380dd09ae 0x136426a84cb0992 0x7ac052839f0746 0x39c1c0846109a2) (w 0x133a052c47f099e 0x90206ec49b0dc6 0x17fc2638555034a 0x9dc14084d701e6)) (q (w 0xcc426684c90cce 0x118404184cf0702 0x5ea094c4cb0936 0x20c09fc0e70702) (w 0x564079835e8283 0x199c13c82570282 0x135426584c90106 0x37409484d9073a)))))) (q (q (q (q (q (w 0xcc423084cd014a 0x126c267838108fe 0xadc36340a58002 0x132c333808304ee) (w 0xe0423084c90b96 0x294266849b099e 0x8a052c00108fe 0xc437040dd8002)) (q (w 0x3741d184d501e7 0x423f832d014a 0x4a62b2847e81bb 0xee20a0c1a507c1) (w 0xea4061844b0ae2 0xe9c0a082c706c6 0x37416383630252 0x29423084cd0116))) (q (q (w 0x112a045c00109a2 0x48609080dd8186 0xf2c1d381418962 0x11842cd847f065a) (w 0x4268808b099a 0x11fc19680228117 0x22c26c839f0002 0xf2a011c00109a2)) (q (w 0xbb405c408b8b6a 0x405284c70173 0x13541be808a82ab 0x8c05281550582) (w 0x8220bac0010936 0x15c406e41798426 0x15542c18315077a 0xe7426c82c30516)))) (q (q (q (w 0xb0426a8175074a 0x118426384cd02aa 0x5560008023014a 0x502045c59b0115) (w 0x43437b4175874a 0xb6400c811d049e 0x8240d6817b01c6 0x20c23f85cb0176)) (q (w 0xb040d384610996 0x11842cd817509aa 0x504266808b0936 0x79a00cc461099a) (w 0x151a05dc0fb01fa 0xb0410480bb05d2 0x8f410183fa8177 0x135405d84d30486))) (q (q (w 0x22c00c84d9073a 0x13242da85cb02aa 0x294000847f099a 0x5e426940198046) (w 0x6403085a707b6 0x6600084c7099a 0x11fc19883790d11 0xff426740238002)) (q (w 0x184c26c408b88fe 0x22c1d3839f0962 0x8c26a84cb06fe 0x7ac26884cf0032) (w 0xcc430740238002 0x12c409084d8814b 0x2941d3839f0177 0x8c26b84cd08c2))))) (q (q (q (q (w 0x4267847f09a2 0xde41fe847e8047 0x15ec08d8616814b 0x12c40cc80ef0b4a) (w 0x135426780a5074a 0x40118019058a 0x169413e857a814b 0x13641d084b1003a)) (q (w 0xdfc1e580e1003b 0x132c0ce8331098e 0x3ee00c800108fe 0x252086c07b0b75) (w 0xb8401a85690436 0x19641c2820109a6 0x95c1ab836106ce 0x131c2ff810d04e6))) (q (q (w 0x1324267820506e6 0x18c426740358502 0xb540c340958992 0xd415d809500f6) (w 0x133c10283730662 0x66400e82810992 0x135c1b984cd0116 0x133c01180a501f6)) (q (w 0x132c000847f0032 0xf406e401d8002 0x97a011c4c7034e 0x7fc15482250156) (w 0xdc00982f30af6 0x118401184b10b4a 0x169c0ce8061098e 0x4266801d0032)))) (q (q (q (w 0xa2c01683568027 0x18400983eb06c6 0x134c00c85a7033a 0x4266801d07b6) (w 0x17fc179401383d6 0x4c0ce80e1058a 0x169c0008061098e 0x1642009c019003a)) (q (w 0x1844166820b01e2 0x7600c8013033a 0xcb42d3868909a9 0x132c1ba847f09a2) (w 0x8e000801d09ae 0x4a41d380b50961 0x169c00980190046 0x135c265837509a2))) (q (q (w 0x640cc8001003a 0x16642da81768047 0x2ea016c001003a 0x135401683a5073a) (w 0x423084cd003a 0x6430886a08003 0x8c00980010582 0x15ea000c0190332)) (q (w 0xde425240138146 0x1aec255401986fa 0x7636b80198032 0x1ae426083a70a4d) (w 0xb60e681de8047 0xd6000801d0046 0xde28483a30a09 0x11c401ec08302f5)))))))) (q (q (q (q (q (q (q (w 0x39c25f815f0092 0x147401683db0952 0xf6c00c83390a5a 0x12401e84748117) (w 0xf5c2d584c302be 0x55c021812a812b 0x254052c69d0272 0x22c29780c50a66)) (q (w 0x44362800107ae 0x1aca045c0350032 0x128c0738021066e 0x5ea010c3390a26) (w 0xb425c40958d82 0x57c04a40218042 0x12e2016c4a301ce 0x84297802d014a))) (q (q (w 0x128c28a850f01ce 0x401a808b0a22 0x67c00c80110d8a 0xfdc2e940218002) (w 0xd61d1852a805b 0x19f429a408b873a 0x22c00e40958a4e 0x81415f401d8042)) (q (w 0x7404a408b8502 0x8400c80110d8a 0xaf4301802c803b 0x14d4295802d81ce) (w 0x1b141e884af0a46 0x25601981a30032 0x128c28a802d0a1d 0xcc0d180950a22)))) (q (q (q (w 0x400c8021003a 0x1b5a00cc0110d8a 0x1374024401d8046 0xdf42504021803a) (w 0x1a5c000402d89ba 0xdf42d940218042 0x1a2436284a70a56 0x8600886c50042)) (q (w 0x8204ac1cb0d25 0x1b0c00e4021805a 0x11ca00ec0210956 0x7404a84550186) (w 0x19fa00ec0010042 0x144425185150746 0x7600886c5003a 0x14ac29283390a51))) (q (q (w 0x18fc20881b48043 0x12a425f811302be 0x189a016c1a30672 0x20c052c17b01c6) (w 0x130c297815f0092 0x4401685a3095a 0xf4401083c1077e 0x6400e83db07ae)) (q (w 0x14c2016c001058e 0xf6c276803300be 0xce429940b587a2 0xf5c05a802d0a5a) (w 0x64163800107b6 0x2640da402d803a 0x68c31f844f08d6 0x2ee0af8113077e))))) (q (q (q (q (w 0x2ec29786c10149 0x29628a815f0782 0xcc1e7805f0a25 0x12e4052805f8a32) (w 0xb427085110946 0x6416380110002 0x67c34e402d803a 0x7434b80b4814b)) (q (w 0x41638019005a 0x2e627080b8816b 0x2e4297819f0c71 0x2d4270805f058e) (w 0xb1c00c801d005a 0xd8c02540198002 0xb62b086d2803b 0x17e25a83a709e9))) (q (q (w 0x640f5801d0059 0x67c31f402d8022 0x2e60618450816b 0x20c1dd40bb88de) (w 0x126425d84c308be 0x17c2b080bb074e 0x740168049016a 0xb6000801903d6)) (q (w 0x13ec2ec809d0b45 0xf5c2d580e70a52 0x7ac00e802d0b86 0x7600c80110d8a) (w 0x15d2016c55f0da5 0x68c370409d833e 0x44000802d0177 0xb62016c01d0032)))) (q (q (q (w 0x78c08480c581fa 0xe9c29440e1833e 0xe9c22f40fb8986 0x334203410d88de) (w 0x4a608681218186 0x401680b5092a 0x27405d852e805b 0x64000801d005a)) (q (w 0x141402386c6803b 0xb627a851b083a 0x7600086970039 0x67c05ac5750001) (w 0xe8425e40bb8002 0xe9c1cf85708283 0x544124802d0dae 0xb600881d9011e))) (q (q (w 0x103c20e80570849 0xf2c0df810d019a 0x103202bc0110d8a 0x23e2c08383019a) (w 0x125407082bb00ae 0x77c2dc8049005a 0x400e80bb0346 0xe9c1cf84c4805b)) (q (w 0x77c01681d680af 0xb600e80010346 0x3861ed83d10a61 0xdbc1388269012d) (w 0x25c2d6809082ab 0x804103800e82eb 0xd6c14b82370072 0x2b405880af067a)))))) (q (q (q (q (q (w 0xb740ba807700ea 0x5540ef804b03d6 0x42407e825300aa 0x47c18c8151020e) (w 0x67c000864b0ca6 0x16fc23b40ad8002 0x12641d384a6815f 0x125409486d68163)) (q (w 0x64000855f015a 0x7405d80e1005a 0x12fc0898524803b 0x1094242841e805b) (w 0x48433b40ad883a 0x2540cf815103be 0x400e80958c96 0x2ee07083ca803b))) (q (q (w 0x41e237839f08ed 0x47e20c80470ac5 0x145c29783770da5 0xe9c0cf81090d6a) (w 0x55628884b90c96 0x146432e838309fd 0x12e404e851302aa 0x144400c80110002)) (q (w 0x91a00cc01d0946 0x13c424a84190286 0x144c00086970a32 0x443628001013a) (w 0x6600c801d0a22 0x107200ec1950ae9 0x162204ec46f019a 0x27409486d30ac6)))) (q (q (q (w 0xf4c35a80430a5e 0x7424a810901fa 0x65431f81e30272 0x10e00880010032) (w 0x6404ec19503c5 0x17f420441298002 0x54c09441218242 0x125400041298002)) (q (w 0x556066846e8287 0x33423b848508e1 0x78c09c80ad02aa 0x400c8249032a) (w 0x10e02181290286 0x65431d84950241 0x10e00080190086 0x27409c8495023d))) (q (q (w 0x13c428880010972 0x27602180110032 0x1254056c0bf0831 0x18ec05fc44f08d6) (w 0x10c04e8001032a 0xe9423940198032 0x18fc0a181208087 0x431f80bf0002)) (q (w 0x10940668476813b 0x2ee1d080ba817f 0x47e20780cd08bd 0x2fc08f808f0175) (w 0x4427b8049092a 0x23e04e80b50002 0xf3c27b86450091 0x12e41d084a30a26))))) (q (q (q (q (w 0x2d404e808f0a32 0xe8429a40498022 0xe74260408f874a 0x113a047c08f098a) (w 0x2b6235809d815a 0x126000819f0091 0x18ec33b80950139 0x424a8049033e)) (q (w 0x126000819f03be 0x11a42d8865708d9 0x2ea04ac0e109ee 0x105c212841b06fe) (w 0x13dc04a80cd081e 0x143c1e78100812b 0x12e428984ff0a32 0x60c1e981a9012a))) (q (q (w 0x78c0a980fd09ee 0x1254077819503a2 0x27609080ac812b 0x4424a8019012a) (w 0x6540ef80010092 0xe204ac0010092 0x2ac08d830505a2 0x73400e81f7001e)) (q (w 0x3bc0ca85a505fe 0x125402a809503be 0x400c8049032a 0x33c06484308003) (w 0x7606786aa8033 0xe606480c3084d 0xe421480d30889 0x12618882a08073)))) (q (q (q (w 0x77a02ac1c908dd 0x54434040958326 0x42414c8092815b 0x10a2049c19301fa) (w 0x101205ac0cd01b2 0x2d605a84090192 0x49400081930c52 0x2fe0c985748177)) (q (w 0xa3206cc0570281 0x1ad41f5848d05ea 0x46e188811c8203 0xd626f80350a69) (w 0x15e02b80d90a55 0x36625d83a70a35 0x47626281130a55 0x47e0a982e90639))) (q (q (w 0x1b52090c6df096d 0x5c435b40f181e2 0x50619785e88253 0x5020a1c3d70711) (w 0x7f4128414186fe 0x5c61b4828c82ab 0x11b20bac15104c9 0x81425a41778d5a)) (q (w 0xe9420741798976 0xe94217417b8842 0xe9c2174185887e 0x7c41ab418f8876) (w 0x11dc05e84568323 0x6760748596832b 0x13c20d4c161001d 0x19620d6c50f065e))))))) (q (q (q (q (q (q (w 0x2f422741b58502 0x70619584f2837f 0x1452021c04308bd 0x14420e2c4b9074a) (w 0x3da0e4c4b9074e 0x13c08c40f7828a 0x74e00c86a28233 0x75e0b1854b0ba9)) (q (w 0x4a0ecc1150529 0x1184061844b013e 0x6a60d481bc8027 0x2420edc47d0969) (w 0x37423041e780ea 0x13441d184d481bb 0x35c067844483d3 0x33c23340d781ba))) (q (q (w 0x33c23640dd8992 0x73c0d441f7899e 0x83606783e8840f 0x4e06b8013013e) (w 0xffa106c20d0af5 0x6a2109c3ed0652 0x70428d41a98816 0x10ec1d1843e8383)) (q (w 0x147c1d1851a842b 0x18641d081788433 0xca419784f48437 0xe9c2bf41c18382) (w 0xe8427e422587fe 0x35c0518012844f 0x28e08281348027 0x188a088c1290221)))) (q (q (q (w 0x4a60f981f1001a 0x8d62b583250a49 0x2d421b807f08d5 0x2d606e84f080ff) (w 0x37628880cf09a1 0x2f4230423788de 0x109a11dc44b0862 0x54c3404241818e)) (q (w 0x15ac11a84f4848b 0x9060608240846b 0x11aa116c22d0685 0x35c266844f0182) (w 0x13c419585108183 0x9261888694848f 0x134a126c04f0419 0x13ea127c3db07be))) (q (q (w 0x1442128c4f107ae 0x44089816f07ae 0xc3403f4253834e 0x37e06f81ea84ab) (w 0x90421480d10889 0x7d419a40d18476 0x13c41e884fc8477 0x96607685908483)) (q (w 0x7d411d809f001d 0x38432f851883eb 0x145c067847481c3 0x128c067845c8477) (w 0x7340cf814c84bf 0x6ae08281aa84c3 0x9960748669030d 0x64207ac01701e9))))) (q (q (q (q (w 0x44422e419183e6 0x44613a807d80fa 0x1b1a138c3c10c61 0x13e428f8643008a) (w 0x11cc21085090a5a 0x9f6101823c84f3 0x4427480f701c9 0x13540cb85150176)) (q (w 0x3960c686c30956 0x11ca07bc10505bd 0x421f418d819e 0x14540c680e484ff) (w 0x506170814081cb 0x11ca0c6c53b012d 0x51421084d50196 0x9e2065c19d028e))) (q (q (w 0x1a34350815b028e 0x99407a80e90cd2 0x3d606582c709d2 0x5240a380f104f1) (w 0x196a078c0cb058e 0x147c21f8287040a 0x58400780f901de 0x13e408a80e509d2)) (q (w 0x81c01c40f988e6 0x5c1f880a9010a 0x145427481350312 0x142407880f901d2) (w 0x32c07a82c7022a 0x2a406580348153 0x115434884d48153 0x11cc28a80c3019e)))) (q (q (q (w 0x2a407b80a9011e 0x32e17883428153 0x41cd82170519 0xeb40a4810506d2) (w 0x169c078c2f1068a 0x133412784c700c2 0x3de000828c81eb 0x133412780f50195)) (q (w 0x32c2d340f58b4e 0x3d41ef83dd0a26 0x144c27080f08197 0x3d406583df07ba) (w 0xa9a065c0610b4e 0x31c23540f189c2 0x144c18b80f1086e 0x18406584cd07ba))) (q (q (w 0x2340e940f18b4e 0x131c153843101e2 0x3c412783df062e 0x1862d380610196) (w 0x1a12065c2e50de5 0x19aa078c3110a9a 0x5242e640f58292 0x144012806481f3)) (q (w 0x10d406984fe804b 0x78c0e5844d033e 0x1b24173815103c2 0x13fc066846882b7) (w 0xaa0adc15b082e 0x92c033402b80b6 0x6c105403f807e 0x19e10880a300b7)))))) (q (q (w 0x4c2051c39f0a91 0x15541f541038206 0x28e19080a28313 0x16a0cec66505ed) (w 0xabc09a82db041e 0x1542103c2e901da 0x181c02d420f8662 0x16e29e85a9026a)) (q (w 0x78a00cc0190999 0x1a2049c1970126 0x5442a28053005e 0x105400b80930d4e) (w 0x178302 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(2,133606435250206),(8,1425454),(9,864793943195304033),(10,138550948356126),(11,75262753556496865658331279),(12,105563317338143),(14,10201342017),(15,6862981522973755818122),(16,8633945489401927565418),(17,133056611958907),(18,7674638264415126954119),(20,139104933011672),(21,537329150581973754093730144399),(22,8855491099955487432747),(24,15503999161),(25,16913465473),(26,138554707361915),(27,133056611442774),(28,10470228065),(30,4353823444802960932895),(31,8892253978219175354504),(33,133053390217246),(36,1139543212648358081),(37,1099011914909302966),(42,133056611442718),(43,138554170097787),(45,72846414748464226365735087),(47,128655343706190),(48,1572993),(51,977390532962934950),(54,100065961238662),(60,103366643826845),(62,12215058455),(63,1245328),(69,36573806509518714615291935),(71,138554706968699),(74,12953551031),(77,9335174031211019190460),(78,1278096),(81,68727396507755),(82,1139516821147615385),(84,1089971726882660466),(86,16711688337),(87,16912711804),(88,1053944579600900150),(89,396364601467789343),(90,1572942),(92,1053928081825996831),(93,106115153797167),(95,16174817463),(96,1573020),(98,127558852821169),(101,136905372786883),(104,12886179992),(107,12886179937),(108,1053968769125146726),(110,128655746220063),(111,1121530463339176129),(112,16913399937),(114,16241320050),(117,96768768483463),(119,12282175623),(120,1139543212648104124),(121,1139547611231740130),(122,1139543212648366255),(123,119311240331438),(124,132506654728362),(125,1117021362931589240),(128,9335174031210079256728),(129,76473745663649878990250154),(131,138554169581598),(134,128655343706142),(136,6715299454850729435218),(140,1058442681200550027),(141,9335137998015013798062),(142,9298212957725321977899),(143,1135039612953878721),(144,133053390217302),(147,1094503917570801798),(148,133603750527158),(155,1049434931854622862),(157,136905372663961),(158,1085484072456175761),(159,463901001544753174),(160,8596646656944328073263),(161,4464643554371925901368),(166,1085473625686343855),(170,14295900304),(173,86),(174,1581244),(178,16644243545),(183,9150639005139001606187),(184,9335174032308987035800),(185,1139543209359646895),(186,12953510033),(187,126449676247070),(188,1035930174715650106),(189,1089973374069727248),(194,1089973374606598168),(196,76473745663660875314561177),(198,66800863146530565543592072),(199,1053944577587634200),(200,16376553667),(202,138548935098393),(206,76473487395749537106067631),(212,58639839069354977142194310),(213,139104933011633),(214,15435948128),(216,517946946456313882),(218,4464634545523806445655),(221,1053945679448522926),(223,85768349671449),(224,15705358447),(226,133053390217312),(227,9335174031210683621558),(228,128655343706208),(233,12886147169),(235,133603213631638),(236,102816284008587),(237,133053390217294),(242,12953551015),(243,6789108968389319221384),(244,1089999765570019392),(245,15705358563),(250,73449401725068867697614982),(251,126456722931809),(259,1085494518957342895),(260,1573008),(261,13423403142),(262,864771402066083937),(263,463901001410535466),(265,8634112134683976319087),(266,1089999762885664792),(268,1089999768120156262),(269,9298194943326745714759),(271,1044962121707233446),(272,4464621031976145264719),(274,8633913976300372017275),(275,138546720129083),(276,128656552321162),(278,1085497268139434189),(282,16108044399),(283,15705047146),(284,76171514199765411928932528),(285,16643981377),(288,16912490574),(290,16712081601),(291,15704383584),(292,1139543212648112304),(294,58034896359533268515733601),(296,16644055118),(297,9150638998538911440939),(298,106115489980568),(300,136904701427887),(303,12214345782),(304,9335137974922652278937),(309,1135039059975954544),(310,824242854582894622),(311,15435948062),(312,4759723890163034218518),(318,896276804355612686),(319,133052584837144),(322,12953510063),(333,121509458231453),(335,9335137998014409965762),(336,132506990731457),(337,1094477525197996179),(338,139104530301141),(339,1121528812058198169),(343,132506654998704),(345,896281202939060246),(354,16242229475),(355,16242262243),(356,132505111437488),(380,8375371309099063795754),(382,8892389116999019921579),(385,1117019159009239070),(390,106115489980561),(391,132504104665233),(398,1135039612953886896),(399,136904701575361),(401,576527830432489575),(412,139104932995265),(416,100617059246103),(425,124804368777350),(437,7121285486749288890539),(451,5030513005691547555113410560327776),(476,1139544862251368636),(477,36574359938868021761269782),(486,68727597850734),(496,1121530463808970936),(498,72846340916443688849703106),(500,80273610948638),(502,1035908187906162790),(503,7449870383),(504,1089951383434608754),(505,1080944184179867760),(506,1135044011537268920),(511,1053922586415644778),(512,436896997308817433),(547,9298240006267967611082),(573,1058448728716075162),(579,977328953398583327),(580,837769594638655542),(583,6899875013318856024094),(584,1094503917571219669),(585,127558852821167),(586,12953264273),(587,9335043396029929128083),(590,819735405792378934),(591,819711762869313590),(626,1094503917571219657),(640,9298280541961001042096),(643,391843957598208031),(646,11745239175),(663,16644964481),(667,15637799054),(668,1044962122311344322),(669,121510599205058),(672,128651250065504),(673,1117019159009239136),(678,15839617219),(679,1058448728514674830),(681,1058439924568932382),(682,1121515617918664857),(684,16644882551),(686,136351656632407),(688,136354878374007),(691,8965991420966902775942),(694,1139547611231568050),(695,1139543212648317130),(697,80273610948694),(700,1134987379708313724),(702,80273610948704),(704,12214788126),(710,136351656632350),(711,16107036702),(713,1135007169910759478),(715,1058448728581857446),(718,1139547611231699122),(720,4353868498392762802201),(721,16644055070),(725,136351656714294),(727,15704383518),(731,15503745190),(734,80273610948686),(737,136354877939814),(738,842269899086766219),(739,106114617491598),(740,16241320039),(743,75263159416392232671019144),(747,4501523500931586908202),(749,73148646009691107638010030),(750,4058747597217444741134),(751,1139543212648317098),(753,1116999922856960055),(754,4353683833214512390169),(755,4353949547791953354774),(757,1139539910891790493),(759,977397681063780546),(760,70424282919606135317520431),(761,16712106200),(763,824257146489102432),(764,1139547611231781084),(765,1053944579198673062),(767,139103993348301),(768,1094498968359362743),(769,8596714223584733315110),(770,563017031550353505),(771,127007620407462),(773,132506990739649),(778,8929021365024385925136),(780,1135033558256771143),(782,7158178970498392998043),(784,4353827965996116664351),(786,1089974476467519658),(788,12953518225),(790,1053944573828915243),(792,4353895520541424082966),(793,8670843516337842946223),(794,576527830432407631),(795,128108608635078),(798,576529479699906619),(804,9335174031210683580598),(805,12953452697),(807,100617126535338),(816,824256600088977543),(818,136902151209135),(820,12416573610),(821,1139543212648366256),(822,136904701657304),(823,1121529913650503896),(824,1139547611231781052),(826,1058470170803527855),(828,1139540462862344379),(832,16711688368),(833,76171219011303095710113958),(835,950324398467506246),(836,576525631207882859),(837,1135044011536875687),(846,1139516821147680944),(852,11677851678),(856,100617059246230),(858,1139547611231748280),(866,15704383535),(867,463918595744325646),(869,136904701657263),(870,1121529913650503855),(872,12953444505),(878,1139547611231649980),(884,990902980709662867),(885,133056611442766),(888,1121528813870317752),(889,15571148995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbe00b804f0411 0x120a029c0610d11 0x14c1ff40698cea 0xd4c02c867500a7) (w 0x1661f685c907e2 0x164109833100d1 0x58c00b85b707da 0x3c0f783530302)) (q (w 0x153c241405982c2 0x1a61f682130662 0x2260b080010111 0x22433a85c700a5) (w 0x16dc1f685c900d2 0x58c1f883530302 0x1640b0800f03de 0x11c41ed846a80a7))) (q (q (w 0x11ac063801880b3 0x1a60e98019886e 0x5fc043807f0c52 0xe7421f405380a6) (w 0xdec07240878886 0xdac09740938796 0x7fc07b40c7828a 0x5c063801081cb)) (q (w 0x6a200bc17f0302 0x14c00580030156 0xbc09b40ab8022 0x6040bf816307ea) (w 0x302017c053022a 0x4401780ab039e 0xc0444017802e 0x5e00b812500a6)))) (q (q (q (w 0x5e00b819b030d 0x58c00b817d0d15 0xbe0e68094802f 0xf2a029c1450c9d) (w 0x144c2fb8371064e 0x2ec28b85150a32 0x6dc05f80530022 0xbc019816303be)) (q (w 0x5e01780170326 0x5c0c180fd03c5 0xa3c1ab40178326 0x14e1b98322805f) (w 0x22625d83a10a45 0xa14000817500fd 0x94c1eb84b8812b 0xce412040ab82de))) (q (q (w 0xf4423b40bb84a2 0x10641eb8422817f 0xd4c0f88600818f 0x32410a40fd801e) (w 0x14540008055022b 0xa9c2008214825f 0xd1410c822f040a 0x52436582f10692)) (q (w 0x2a401b85150956 0x4de27482c70dd6 0xa0410c80830c61 0xdc10380550956) (w 0xb1c1e286eb0152 0x14540a481370a66 0x7340ce4037825e 0xde0118035006e))))) (q (q (q (q (w 0x15401b80010229 0x33c0f440378a2a 0xde28a8055006e 0x4560e781cd0181) (w 0x2e2097c023006a 0xd433c8137855a 0xe8c28880550046 0x6e43744161806e)) (q (w 0x29c05c416f82da 0x8ac312816f037a 0x8c01a831b0552 0xdc1d18511025e) (w 0x98412a40b980aa 0xd409780230376 0x5bc004822882eb 0x5d409b862502da))) (q (q (w 0xd40b080b9062e 0xe8c288812f0046 0x15406e8055006e 0x37201ac0370746) (w 0xe8c0118035002e 0x50a00bc055006e 0xe9c26840238502 0x96c1ad40358962)) (q (w 0xe9c25c403786ce 0xd601a80dd019e 0x15620783a70839 0x2e622483a708a1) (w 0x15400081d10619 0x30c066818f0172 0x72408680350192 0x73c03c403580ae)))) (q (q (q (w 0x3040a881e080ab 0x15406081cd013a 0x2f40834055806a 0x1e6228819f0876) (w 0x72c0cf81950885 0x2741cf8078813b 0x1e601a81cb00aa 0x54420e80d50a21)) (q (w 0x35428c409d88a2 0xe7c22b8151084a 0x72c03c81e3013a 0x6ea03cc03500aa) (w 0xd403c81e1028a 0x276067851880f3 0x1e402a84d9020e 0x15406e81068173))) (q (q (w 0x15603c80b9073e 0x1e61ff839f0af1 0x3741cf809d09b1 0x2e61b18356813b) (w 0x14e205dc0bb00c1 0xcc42ee40bd8de6 0x3561bf86348187 0xf2a06ec149040d)) (q (w 0x45c099412f87b2 0x14e1ea80528267 0x146209bc593094d 0xd8c06f41438a82) (w 0x7340ae41518b3a 0x5b6023812c82c3 0x5be28c83a10971 0x5d601c81bf086d)))))) (q (q (q (q (q (w 0x7d20bec1d5016d 0x1a040e9417f839e 0x60434080188303 0x2fe05f846a8033) (w 0x144c28b8543070d 0x135a0c0c5610a5e 0x20c23641838476 0x18840214187894a)) (q (w 0x3da0c9c27b078a 0x6560fd81ff04b2 0x65e2aa80c90309 0x147c02181c5032a) (w 0x13a40c98203040a 0xa3405480008327 0x612054c1fb03fe 0x2a42aa81c501b6))) (q (q (w 0x64c255809509aa 0x65a054c4e90242 0x2a41d2845f0966 0x3340bd40db838a) (w 0xb140ca820b0a1a 0x7ec0ff85ff01ee 0xe9422f81c501b6 0x76c04780170152)) (q (w 0xc00d801e8153 0x3fc08282dd0416 0x17fc16282ed0736 0x7ec1118315060e) (w 0xe054808f002e 0x6e25983a509d1 0xe6c0d281a100d1 0x17cc1b4820105ea)))) (q (q (q (w 0x6c00180a9011e 0x6e24484ae8007 0x7e133853b07c9 0xd9415882330459) (w 0xc00f83950536 0xaec2f8401f85e2 0x110c1d0842e811f 0xb0416780888153)) (q (w 0x15c1e283c70576 0x36e11384b48113 0x41627683a10965 0x103c05680cf0961) (w 0x48600a816f019a 0xd2044c089088d 0x4841b1802f0582 0xbe0ad81790006))) (q (q (w 0x168421781a50311 0xbc15484b908be 0x484259815b078a 0x6ac00c402f8006) (w 0xd8c0c880290aaa 0x2a200cc0030552 0x54090c3c50b42 0x2a20bcc21b02de)) (q (w 0x640b780150192 0x414177801e82f7 0xe6c17080890032 0x56c337821b034a) (w 0xc00c829100ae 0xaac057401f82f6 0x4140bd801f0aaa 0x6601783a10032))))) (q (q (q (q (w 0x1ec04186b10035 0x9dc000801502b6 0x56c2d080a904f6 0x86c00a83c502de) (w 0x3dc366801b82b6 0x15c144828b0006 0xa342488178803f 0x7e0018057003e)) (q (w 0xc02b84e50035 0x56a00dc15b003e 0x7e0b780150242 0x7c017c66f0435) (w 0xc02b801b02b6 0x6c017815a803f 0x8f2017c00300ae 0x9ac29b82430082))) (q (q (w 0xf1c0d2813b0736 0x7c000802f0036 0xa7200dc16f01b6 0x1a200fc16900e2) (w 0x15b400f802f812a 0xa34080826305f6 0xc542aa821d0726 0x64400c85f30bf2)) (q (w 0x15e001801b06c6 0x192417d801f0ad9 0x15c35a85f90336 0x7e001801b0032) (w 0x66c00f82570221 0xc542aa80570d6a 0x56c0c885f9078a 0xd8c00c85f304f6)))) (q (q (q (w 0xe01a80030036 0x9cc059849f030d 0x66139817704ea 0x10c00180050605) (w 0xa040ad4005821a 0x1407a84708037 0x1600a810d05c2 0xf141df801b0709)) (q (w 0x141b0800308ea 0x79c037835b000b 0xd5a00dc04304ba 0xa7433480050602) (w 0xfa412e80a10036 0x434021811901d6 0x30400a82ad004e 0x16235814700d2))) (q (q (w 0xc3436881d10071 0x1600a846b000a 0x6e0e681cf01a1 0x11cc247861d0545) (w 0x11dc083839d0aa6 0x69c0a38465024a 0x119408a8632803f 0x7e002801f028e)) (q (w 0x5c02a8167091d 0x160028147003e 0x6e00d830d00d1 0x1ac0db86690121) (w 0xab424b401f80de 0x51c060848f00ea 0x51c00d80a50036 0x11c4051846e8037))))))) (q (q (q (q (q (q (w 0x10c2a981308087 0x3fc085858d0d06 0x69c09281a50332 0x7c23d405788ee) (w 0x4cc028848f0026 0x4e0a386d1004e 0x35423682af0085 0x9b423485810056)) (q (w 0x119402b81e7012e 0x24030802708ee 0x1b440608075013e 0x14c23a400988ce) (w 0xc742aa846d08e2 0x4d429b823101da 0x2404b806500ba 0x9c232848f00ea))) (q (q (w 0x11ac02b80130182 0x51c002801b0da2 0x13c00483e88027 0x26232863300a2) (w 0x1d407f818d016d 0x11942478135013e 0x240a3802700ca 0x6c00280c10026)) (q (w 0xe2002c1470da2 0x2623580690396 0x2600481e100d1 0x14004814b00d1) (w 0x52402d8348800b 0x70400882e90926 0x7440ae40098d8a 0x2600482348027)))) (q (q (q (w 0x45c0f981ef0611 0x7e0a083488037 0x82015c56708f5 0x8603083d707a2) (w 0x145423980c904fd 0x13e12480f08087 0x10fc26a86150c95 0x10c06480cf019a)) (q (w 0x3e417482fc8087 0x10c28a405381ba 0x15e0a480528087 0x10da021c04308e5) (w 0xce421e401d803a 0x110c1eb83db0882 0xf6c251405b87a2 0x16c21b405d8952))) (q (q (w 0x1960c5850680b7 0xce401683db0c59 0x82016c0110156 0x472010c51107b6) (w 0x18401684b907a2 0xb60108113024a 0xca035c24500c1 0x1ae030806b02c2)) (q (w 0x14bc0e6809b0c49 0x254016806b01c2 0x382016c10f00c2 0x148a035c06102c2) (w 0x1062038c50f07a2 0x56a03dc42507a2 0x16c03040898106 0x128c1e884ae80b7))))) (q (q (q (q (w 0x182048c061012a 0x28e070809f82a6 0x26c03080950bb5 0x254297809b02d6) (w 0x28c04f812500c2 0x56c28385a2813f 0x56404a83390b56 0x27c03081dd0316)) (q (w 0x1cc17c80b88147 0x19c4185806b02d2 0x25401083c3077e 0x5aa035c0610a5e) (w 0x254051806b02c2 0x1792035c061005a 0x16c05f80910782 0x7740c580330346))) (q (q (w 0x1ac04f815900c2 0x2fc026824080d7 0x12e41eb84c2813f 0x70c01681ae8147) (w 0x28c1df815900d6 0x1ac03081cd0672 0x1c4044813e8147 0x2440ac8061023e)) (q (w 0x2e2044c0a3017e 0x5ac039836301be 0x14bc07081cd02d2 0x1ac0448061012a) (w 0x1ce2eb804280d7 0x182044c139041d 0x27c09640a3823e 0x244051807101ce)))) (q (q (q (w 0x177204fc02d0786 0xd7c02140a38786 0x13841eb84ea814b 0x2be0b080608157) (w 0xf0c09e816d018d 0x2542d580e70156 0x1342d140b380c2 0x8fc0ad86c7017f)) (q (w 0xa842e18153068e 0x18404f83390176 0x25400f85aa818f 0x7e03081530672) (w 0x12541ae81650d0d 0x7c059815506ce 0xb41e0815b040a 0x2ec030833900d6))) (q (q (w 0x7e16581eb013e 0xefc1da82f906b1 0x84035802d0786 0x8604f80c70616) (w 0xdc10081e50c0d 0x31c18b80ab00d6 0xce400f85c3055e 0x840308153013e)) (q (w 0x8fc1e1827c803f 0x170c17482af05ae 0x7c16380bf0146 0x16ac05d802d02a6) (w 0x18404a809f0672 0x12fc1ed84b8803f 0x114c1ed844e8043 0x143c1ed851c806f)))))) (q (q (q (q (q (w 0x26604c8058813f 0xee4030838f03bd 0x83c04f80c5003e 0x26c1638139005a) (w 0xa3c36e409b803e 0x179c02140a38ada 0x840ad80810146 0x62c0d1805b015e)) (q (w 0x1841e0809b03ba 0x25402e801f00d6 0x17204dc01f00c2 0x28e030801f012a) (w 0xefc010815100e5 0x70c00f806b005a 0x28c030809b039a 0x7c070801f0a5e))) (q (q (w 0xb61388240803f 0x32c37885ef05b9 0x24407180e700e2 0x2ea035c0610672) (w 0x11e1e1812b008e 0x1ce27083d109d9 0xe6c04dc1a100c1 0x1ac02340a385e2)) (q (w 0x8e409c815700f6 0x28c1c88269071a 0x11e030833900e6 0x11c18982f10c15) (w 0xe5a023c061003e 0x1c2035c0470136 0x11c04d83e1005a 0x56c13d80610672)))) (q (q (q (w 0xbbc09280e4805b 0x20402d406b80d6 0xb4035855502b6 0x18419c80730122) (w 0xb6023809b0732 0x192435a808f013d 0x7c1e183c1038e 0x184070809500ba)) (q (w 0x162023c02d0136 0x57c0ad83c1007a 0x58401080470086 0x254016805d01c2) (w 0x27c073803d80c2 0x18404a802d00ba 0x166175821e808f 0xbb402c8171072d))) (q (q (w 0x401e80e3063e 0xb4070809b008e 0x182016c12500c2 0x14bc00f80330092) (w 0x224027403d805a 0x170c03080950b56 0x14bc2ef810f007a 0x11e00f802d0066)) (q (w 0x18402381cd0235 0xcc297801f024a 0x180c3054047805a 0xcc18883c30782) (w 0x170c073852f003e 0x18404a802d0b56 0x7e01e80470576 0x14bc0a680af02e5))))) (q (q (q (q (w 0x1994030801f0022 0xb600f801100c2 0x734297817303c5 0x184016801f0022) (w 0x10c0878102807b 0xdc04c81b10366 0xce40d0805d0042 0x70c04a83bf007a)) (q (w 0x18401681cd03a2 0x440a2801f0022 0x42010c061003e 0x7e030801f028a) (w 0xca016c04b0085 0x8407040338042 0x1cc04d8500806f 0x7c01b80330042))) (q (q (w 0x25a010c3cb003f 0xe7c22140338216 0x1941cc40378876 0x5641ab8257090e) (w 0x3cc09b815b020e 0xf602a800302c6 0xf4336838d0179 0x3fc15982dc807b)) (q (w 0x9ec0ad800100fa 0x19c12c4047872e 0xf141cb804701da 0xf41a8800302c6) (w 0xe7c27a404780aa 0xbb4023404989fa 0x15401e83510be6 0xa413d8018807b)))) (q (q (q (w 0x58c0ad80b904ae 0x424340809c8033 0xe7c28d4029820e 0x11e02482050c32) (w 0xe6a024c3c504ed 0xa0c01b81a50052 0x20c0a1804904f6 0x640238107026e)) (q (w 0x56c01e81eb078a 0x6602a800302c6 0x1fa00ec01d0861 0x13426d4029815a) (w 0xd5c021403d88ca 0x1261608042808f 0x10a025c5670085 0x58c021404d84ba))) (q (q (w 0x1561528042809f 0x10a02cc01f0c79 0x4a4021405b83ae 0x18605c804280bb) (w 0x24a032c01f01a9 0x10a00fc34b003e 0xd2c00b406781fa 0x1ae1a58086802f)) (q (w 0x10a038c17f0085 0x49c021402b8056 0x6600c804280e7 0x10b422e80c90945) (w 0x1b4412f849a8087 0x82021c0430002 0x72c0ae407b865e 0x2c10684e080fb)))))))) (q (q (q (q (q (q (w 0xe42354007800e 0xe6106857c8017 0x82040c0cf09a5 0x28405b40838392) (w 0x52409a40878536 0x4f41a3408981da 0x2460068006811f 0x10f2049c1c10041)) (q (w 0x26628984710192 0x11c406786d109a5 0x26604c80010a26 0x8a005c1750015) (w 0xdd4010402386ea 0x27e19280208137 0x62051c37f0041 0x125426c4019802e))) (q (q (w 0x32406784250886 0x2ae28c8477019a 0x163c13780530b5d 0x234034807f0296) (w 0x23606486a90192 0x932040c08108e1 0x33c22f40ad80a2 0x33c26c40af8962)) (q (w 0x6942e740b388ee 0x9401d820c8173 0x2b406b81d300c6 0x11ec0be40258412) (w 0xa7c042806d00de 0x7e404b81e704ce 0xdd402c403b80ee 0xcc3354059865e)))) (q (q (q (w 0x16405a4033853e 0x2e40c18133015e 0x7e403b80330166 0x82401380d7007e) (w 0x2b202cc14903a6 0x7dc02c80510076 0x9c01f82e90216 0x8240a480d703a6)) (q (w 0x1a0c0ea406382b6 0x7e40fe8149010e 0x144056803b01fe 0x9c01f80770066) (w 0x7e4104814901ae 0x7da019c06303a6 0x56c019808900b2 0x1c09e80248067))) (q (q (w 0xb2410040258412 0xcc012800d027a 0x74c06b8027007e 0x1bca006c1490412) (w 0x3c1a981ed0c6e 0x30c01e8010804b 0xfb4087849d0022 0x1a013c00f004a)) (q (w 0x1e0078027012a 0x941f6807b0b79 0xce1bf8572804f 0x8e1b085e30045) (w 0x19c02384eb093a 0x15cc03d83a30032 0x16f40f883530afa 0x1c019801b07fe))))) (q (q (q (q (w 0x66007802507da 0x1a742bc80790c09 0x52c09a857d01fe 0x10400d80330032) (w 0xcbc1f480450826 0x9400385bd07da 0xcc1f64019801e 0xfca013c025004e)) (q (w 0x13ac2be830b0442 0x414001854d0ade 0xd4c00c8027044a 0xfb42de800f03de) (w 0x15bc0914019804a 0x15cc363824309ce 0x941f681ef06a6 0x3c2be80190b7a))) (q (q (w 0x660078027020a 0x11c2b981610045 0x18424e84eb0afa 0x9c1d1807900ce) (w 0xd4c00c801b07fe 0x1e003800f03e2 0x143a00ac07d0029 0x2bc25c401983ee)) (q (w 0x8e04683ee8037 0x9600883330799 0x9e21a809b0881 0x1a401080130029) (w 0xbc0ad855d088a 0x5606980c9011a 0x44019c0570a25 0x8401181ad064a)))) (q (q (q (w 0x2c009807d02de 0x56c2ae84f100d2 0x1a2008c02f002a 0x8401a814302c2) (w 0x157400a8011048e 0x74008c02f02b6 0x54009800a802b 0x55c02980248027)) (q (w 0x1fc03284390882 0x10d4009844300d6 0xf3200ec0150022 0x110400e843d064a) (w 0x7600880130886 0x8e03f8031061d 0x124011809f0879 0x1f405480650872))) (q (q (w 0x11041ba801d0016 0x440098015086a 0x63a005c0110866 0x54013803702c2) (w 0x10ca009c0110016 0x2c21d80130656 0x2e03480290022 0x6a008c01f02b5)) (q (w 0xe741d280ab0bd6 0x40608011002e 0xcac05a40118016 0x340404013846e) (w 0x405a83250066 0x4400980110016 0x7dc19780b4801b 0x42009c00d0022)))))) (q (q (q (q (w 0x360068013035a 0x400686d10015 0x1b44000400d8016 0x53c04740118016) (w 0x1cc2fd401380aa 0x3407681470a1a 0xeda00ac00b0002 0x541044017855a)) (q (w 0x4640038130802b 0x8240058001028e 0x1ac407780e9010a 0x4a003c00b0002) (w 0x2c000800d0622 0xed417d802c8027 0x6d400c401d801a 0x5404c815b0306))) (q (q (w 0x7400b83610026 0x1d405b804d053a 0x51c08c800f0142 0x824286800d00ba) (w 0x1c156800b0002 0x5c1b081810182 0x1d405b829d003a 0x13406082ad0142)) (q (w 0x51c2868119001e 0x2c00082090026 0x34003805d002a 0x641d0807a800f) (w 0x542ac801b016a 0x62003c0070156 0x540ad80b500ca 0x24c003c0070006)))) (q (q (q (w 0x362007c0150ab2 0x8407d805f0776 0xd042ac81c102b6 0x54003800b0002) (w 0x1c2ac81c10106 0x22c0584013802a 0x3c07d805f01b2 0x4c00a800702b6)) (q (w 0x11d4086812e801f 0x1c0e0800f08c2 0x70404180150ab2 0x3e00a8559000e) (w 0x3c00180a30031 0x56c00a80070382 0x1e00680668007 0x1984003808500b5))) (q (q (w 0x4006804f03b2 0x2401040078016 0x14342cb8071013a 0xe0c00280ed028e) (w 0x824003815b0086 0xc00680c10122 0x292002c00b0002 0x12c015804d03d6)) (w 0x51c28685c50072 0x82404880a7000a 0x400680030182 0x110016))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h31 h84 h86 h90 h95 h109 h111 h125 h128 h136
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3854,(R (R u1 Z18 1) u2 2)⟩,⟨Z522,Z2229,Z4020,Z522⟩,⟨(R u84 (R u82 Z999 82) 84),Z2745,(R Z4116 u107 107),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1381,(R u63 Z3036 63),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z130 65),(R Z1877 u45 45),Z3915,(R u65 Z130 65)⟩,⟨(R u109 Z651 109),Z2341,(R Z4039 u107 107),(R u109 Z651 109)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u63 Z2808 63),Z4156,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u84 Z1438 84),(R u63 Z3128 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z300,Z2014,Z3938,Z300⟩,⟨(R u16 Z780 16),Z2525,Z4062,(R u16 Z780 16)⟩,⟨Z1191,Z2897,Z1191,Z1191⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3233 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z402,Z2117,(R Z3966 u79 79),Z402⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2647,(R Z4086 u112 112),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1273,Z2965,Z1273,Z1273⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3317,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1793 u103 103) u107 107),(R Z3897 u79 79),(R u65 Z28 65)⟩,⟨(R (R Z560 u79 79) u107 107),Z2265,(R Z4025 u112 112),(R (R Z560 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2752 u119 119) u125 125),(R Z4121 u107 107),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3094 u188 188),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1901 u103 103),(R Z3919 u79 79),(R u1 Z207 1)⟩,⟨(R u109 Z663 109),(R u109 Z2363 109),Z4046,(R u109 Z663 109)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z2817 63),Z4160,(R (R Z1153 u31 31) u151 151)⟩,⟨Z1457,Z3177,Z1457,Z1457⟩⟩,⟨⟨Z314,Z2031,Z3945,Z314⟩,⟨(R u16 Z784 16),(R u34 (R u18 Z2551 18) 34),(R Z4067 u103 103),(R u16 Z784 16)⟩,⟨(R u84 Z1215 84),(R (R Z2910 u119 119) u128 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1509,(R u63 Z3241 63),Z1509,Z1509⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2157 98),(R (R Z3970 u79 79) u107 107),(R u1 Z421 1)⟩,⟨(R u84 Z948 84),(R u84 Z2680 84),Z4098,(R u84 Z948 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3003,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3488,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1827 98),Z3903,(R u1 Z99 1)⟩,⟨(R Z612 u80 80),(R u111 (R u109 Z2304 109) 111),Z4030,(R Z612 u80 80)⟩,⟨Z1025,Z2781,(R Z4136 u112 112),Z1025⟩,⟨Z1401,Z3113,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1944 98),Z3925,(R u65 Z232 65)⟩,⟨Z716,(R Z2381 u112 112),Z4050,Z716⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2824 63),Z4164,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u157 157),(R Z3201 u190 190),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z332,(R (R Z2059 u103 103) u112 112),Z3956,Z332⟩,⟨(R u16 Z789 16),(R Z2616 u179 179),Z4074,(R u16 Z789 16)⟩,⟨(R u84 Z1225 84),Z2947,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1542,(R u63 Z3267 63),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2163 98),(R Z3977 u79 79),(R u65 Z449 65)⟩,⟨(R u84 Z952 84),(R u84 Z2691 84),(R (R Z4105 u103 103) u112 112),(R u84 Z952 84)⟩,⟨Z1341,(R u63 Z3019 63),Z1341,Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3635,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1837 98),(R Z3909 u112 112),(R u65 Z126 65)⟩,⟨Z621,(R u111 (R u109 Z2315 109) 111),Z4034,Z621⟩,⟨Z1065,(R (R Z2801 u86 86) u114 114),(R Z4140 u112 112),Z1065⟩,⟨(R u84 Z1428 84),(R (R Z3120 u123 123) u128 128),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z244,(R (R Z1979 u47 47) u167 167),Z3934,Z244⟩,⟨(R Z721 u80 80),(R (R Z2456 u47 47) u176 176),(R Z4056 u112 112),(R Z721 u80 80)⟩,⟨Z1182,(R Z2880 u184 184),Z1182,Z1182⟩,⟨Z1490,(R (R Z3225 u125 125) u128 128),Z1490,Z1490⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z2089 u45 45),(R Z3961 u79 79),(R (R Z352 u79 79) u103 103)⟩,⟨(R u16 Z795 16),(R (R Z2642 u119 119) u123 123),Z4078,(R u16 Z795 16)⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),Z1235,Z1235⟩,⟨Z1606,(R u63 Z3271 63),Z1606,Z1606⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z2196 u47 47) u171 171),(R Z3995 u107 107),(R (R Z510 u66 66) u90 90)⟩,⟨Z962,(R Z2722 u181 181),(R Z4111 u103 103),Z962⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z3029 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u98 Z1732 98),Z3703,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,Z3866,(R u65 Z24 65)⟩,⟨Z531,Z2230,Z4021,Z531⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2747 u119 119) u125 125),(R Z4118 u107 107),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3037 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z139,(R u109 Z1886 109),Z3916,Z139⟩,⟨Z652,Z2343,(R Z4041 u112 112),Z652⟩,⟨(R (R Z1074 u81 81) u86 86),(R u63 Z2811 63),Z4157,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1439,(R u63 Z3135 63),Z1439,Z1439⟩⟩,⟨⟨Z308,Z2019,Z3939,Z308⟩,⟨(R u16 Z781 16),(R (R Z2537 u81 81) u114 114),Z4063,(R u16 Z781 16)⟩,⟨Z1192,(R (R Z2906 u119 119) u128 128),Z1192,Z1192⟩,⟨Z1500,(R u63 Z3234 63),Z1500,Z1500⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z2145 98),(R Z3967 u79 79),(R Z403 u80 80)⟩,⟨Z917,Z2652,Z4092,Z917⟩,⟨Z1274,Z2992,Z1274,Z1274⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3318,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1794 u103 103) u107 107),Z3900,(R u65 Z30 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z2269,Z4026,(R (R Z564 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2753,(R Z4122 u107 107),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1394,(R Z3096 u188 188),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1937 98),Z3922,(R u65 Z226 65)⟩,⟨(R u109 Z664 109),(R u109 Z2364 109),Z4047,(R u109 Z664 109)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z2820 63),Z4161,(R (R Z1154 u31 31) u151 151)⟩,⟨Z1465,Z3185,Z1465,Z1465⟩⟩,⟨⟨Z317,Z2053,Z3946,Z317⟩,⟨(R u16 Z785 16),Z2594,(R Z4068 u107 107),(R u16 Z785 16)⟩,⟨Z1216,Z2912,Z1216,Z1216⟩,⟨Z1529,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2158 98),(R (R Z3972 u79 79) u112 112),(R u65 Z440 65)⟩,⟨(R u84 Z949 84),Z2681,Z4100,(R u84 Z949 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z3015 u90 90) u114 114),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3496,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1828 98),Z3905,(R u65 Z117 65)⟩,⟨Z615,(R u111 (R u109 Z2306 109) 111),Z4031,Z615⟩,⟨Z1038,Z2782,(R Z4137 u112 112),Z1038⟩,⟨(R u84 Z1425 84),Z3117,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1948 98),(R Z3928 u103 103),(R u65 Z233 65)⟩,⟨(R Z718 u80 80),Z2446,Z4052,(R Z718 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2826 63),Z4165,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u157 157),Z3220,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z2061 u103 103) u112 112),Z3957,(R Z347 u79 79)⟩,⟨(R u16 Z790 16),(R Z2619 u179 179),Z4075,(R u16 Z790 16)⟩,⟨(R u84 Z1226 84),Z2948,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u63 Z3268 63),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2191 u47 47) u171 171),(R Z3978 u79 79),(R u65 Z452 65)⟩,⟨(R u84 Z953 84),(R u84 Z2692 84),(R Z4108 u103 103),(R u84 Z953 84)⟩,⟨Z1356,(R u63 Z3023 63),Z1356,Z1356⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3637,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1838 98),Z3912,(R u65 Z127 65)⟩,⟨Z630,(R u111 (R u109 Z2317 109) 111),Z4035,Z630⟩,⟨Z1069,(R (R Z2802 u86 86) u114 114),Z4153,Z1069⟩,⟨(R u84 Z1429 84),(R (R Z3122 u123 123) u128 128),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨Z275,(R (R Z1982 u47 47) u167 167),Z3935,Z275⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2488,Z4059,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1185,(R Z2881 u184 184),Z1185,Z1185⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z383,(R u109 Z2096 109),(R Z3963 u79 79),Z383⟩,⟨(R u16 Z796 16),(R Z2643 u119 119),(R Z4080 u103 103),(R u16 Z796 16)⟩,⟨Z1236,(R (R Z2961 u123 123) u125 125),Z1236,Z1236⟩,⟨(R (R Z1628 u31 31) u160 160),(R u63 Z3272 63),(R (R Z1628 u31 31) u160 160),(R (R Z1628 u31 31) u160 160)⟩⟩,⟨⟨Z512,Z2223,Z4017,Z512⟩,⟨Z963,Z2732,(R Z4112 u103 103),Z963⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3030 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u98 Z1735 98),Z3706,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1763,Z3895,(R u65 Z25 65)⟩,⟨Z541,Z2233,(R Z4022 u103 103),Z541⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2748 u119 119) u125 125),(R Z4119 u107 107),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3092 u188 188),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z172,(R u109 Z1887 109),Z3917,Z172⟩,⟨(R u109 Z653 109),(R u109 Z2361 109),Z4044,(R u109 Z653 109)⟩,⟨Z1129,(R u63 Z2814 63),Z4158,Z1129⟩,⟨(R u84 Z1440 84),(R u63 Z3137 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z309,Z2020,(R Z3940 u79 79),Z309⟩,⟨(R u16 Z782 16),(R (R Z2538 u81 81) u114 114),Z4064,(R u16 Z782 16)⟩,⟨(R u84 Z1213 84),(R (R Z2907 u119 119) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1504,(R u63 Z3237 63),Z1504,Z1504⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z2151 98),(R Z3968 u79 79),(R Z404 u80 80)⟩,⟨Z934,Z2678,Z4094,Z934⟩,⟨Z1277,Z2994,Z1277,Z1277⟩,⟨(R (R Z1658 u80 80) u128 128),Z3327,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1799,Z3901,(R u65 Z32 65)⟩,⟨Z565,(R (R Z2271 u107 107) u112 112),Z4028,Z565⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2755,(R Z4123 u107 107),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1398,Z3111,Z1398,Z1398⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1942 98),Z3923,(R u65 Z227 65)⟩,⟨Z703,(R u109 Z2365 109),Z4048,Z703⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z2821 63),Z4162,(R (R Z1155 u31 31) u151 151)⟩,⟨Z1466,Z3194,Z1466,Z1466⟩⟩,⟨⟨Z320,Z2056,(R Z3950 u107 107),Z320⟩,⟨(R u16 Z786 16),Z2613,(R Z4070 u112 112),(R u16 Z786 16)⟩,⟨Z1217,(R Z2934 u185 185),Z1217,Z1217⟩,⟨Z1530,(R u63 Z3265 63),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2160 98),(R Z3975 u79 79),(R u65 Z443 65)⟩,⟨(R u84 Z950 84),(R u84 Z2682 84),Z4102,(R u84 Z950 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3016 u90 90) u114 114),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3613,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1829 98),(R Z3906 u103 103),(R u65 Z118 65)⟩,⟨(R Z616 u80 80),(R u109 Z2307 109),Z4032,(R Z616 u80 80)⟩,⟨Z1063,Z2787,(R Z4138 u112 112),Z1063⟩,⟨Z1426,(R (R Z3118 u123 123) u128 128),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1950 98),(R Z3929 u107 107),(R u65 Z237 65)⟩,⟨(R Z719 u80 80),(R u16 Z2450 16),(R Z4053 u103 103),(R Z719 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2859,Z4166,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u157 157),Z3221,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z2062 u103 103) u112 112),Z3958,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 Z792 16),(R Z2620 u179 179),Z4076,(R u16 Z792 16)⟩,⟨(R u84 Z1227 84),Z2958,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1548 u86 86) u90 90),(R u63 Z3269 63),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨Z486,(R (R Z2193 u47 47) u171 171),(R Z3979 u79 79),Z486⟩,⟨Z960,(R u84 Z2693 84),(R Z4109 u103 103),Z960⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3024 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3661,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1839 98),Z3913,(R u65 Z128 65)⟩,⟨Z632,(R (R u109 Z2327 109) u125 125),Z4037,Z632⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2804 u86 86) u114 114),Z4154,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1430,(R u63 Z3125 63),Z1430,Z1430⟩⟩,⟨⟨Z282,(R (R Z1983 u47 47) u167 167),Z3936,Z282⟩,⟨(R u16 Z778 16),Z2499,Z4060,(R u16 Z778 16)⟩,⟨Z1186,(R Z2883 u184 184),Z1186,Z1186⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z400 u80 80),(R u109 Z2109 109),(R Z3964 u79 79),(R Z400 u80 80)⟩,⟨(R u16 Z797 16),(R (R Z2645 u119 119) u123 123),(R Z4081 u107 107),(R u16 Z797 16)⟩,⟨Z1247,(R Z2963 u125 125),Z1247,Z1247⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3273 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z518,Z2224,Z4018,Z518⟩,⟨(R u84 (R u82 Z997 82) 84),Z2733,(R Z4113 u103 103),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1369,(R u63 Z3031 63),Z1369,Z1369⟩,⟨(R u98 Z1736 98),Z3774,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1782,Z3896,(R u65 Z27 65)⟩,⟨Z546,Z2242,(R Z4023 u107 107),Z546⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2750 u119 119) u125 125),(R Z4120 u107 107),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3093 u188 188),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u84 Z184 84),(R u109 Z1898 109),Z3918,(R u84 Z184 84)⟩,⟨(R u109 Z654 109),(R u109 Z2362 109),Z4045,(R u109 Z654 109)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z2815 63),Z4159,(R (R Z1151 u31 31) u151 151)⟩,⟨Z1447,(R u63 Z3139 63),Z1447,Z1447⟩⟩,⟨⟨Z310,Z2021,Z3943,Z310⟩,⟨(R u16 Z783 16),(R (R Z2539 u81 81) u114 114),Z4066,(R u16 Z783 16)⟩,⟨(R u84 Z1214 84),(R (R Z2909 u119 119) u128 128),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1507,(R u63 Z3238 63),Z1507,Z1507⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z2154 98),(R (R Z3969 u79 79) u103 103),(R Z405 u80 80)⟩,⟨Z935,Z2679,Z4096,Z935⟩,⟨Z1280,Z2997,Z1280,Z1280⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3328,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1826 98),Z3902,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z595,(R u111 (R u109 Z2303 109) 111),Z4029,Z595⟩,⟨Z1023,Z2767,(R Z4135 u112 112),Z1023⟩,⟨Z1400,Z3112,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1943 98),Z3924,(R u65 Z231 65)⟩,⟨Z714,Z2375,Z4049,Z714⟩,⟨(R Z1176 u95 95),(R u63 Z2823 63),Z4163,(R Z1176 u95 95)⟩,⟨(R (R Z1469 u31 31) u157 157),(R Z3199 u190 190),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z329,(R (R Z2058 u103 103) u112 112),(R Z3952 u112 112),Z329⟩,⟨(R u16 Z787 16),(R Z2615 u179 179),Z4073,(R u16 Z787 16)⟩,⟨Z1218,Z2946,Z1218,Z1218⟩,⟨Z1536,(R u63 Z3266 63),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2161 98),(R Z3976 u79 79),(R u65 Z446 65)⟩,⟨(R u84 Z951 84),Z2690,(R (R Z4103 u103 103) u107 107),(R u84 Z951 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3017 u90 90) u114 114),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3632,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1836 98),(R Z3907 u107 107),(R u65 Z125 65)⟩,⟨(R Z617 u80 80),(R u111 (R u109 Z2313 109) 111),Z4033,(R Z617 u80 80)⟩,⟨Z1064,Z2793,(R Z4139 u112 112),Z1064⟩,⟨Z1427,(R (R Z3119 u123 123) u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z239 65),Z1955,(R Z3931 u112 112),(R u65 Z239 65)⟩,⟨(R Z720 u80 80),Z2452,(R Z4054 u107 107),(R Z720 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2874,Z4167,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1478,(R (R Z3224 u125 125) u128 128),Z1478,Z1478⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2064,Z3960,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 Z793 16),(R (R Z2641 u119 119) u123 123),Z4077,(R u16 Z793 16)⟩,⟨Z1228,(R (R Z2959 u123 123) u125 125),Z1228,Z1228⟩,⟨(R (R Z1551 u86 86) u90 90),(R u63 Z3270 63),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨Z498,(R (R Z2195 u47 47) u171 171),(R Z3980 u79 79),Z498⟩,⟨Z961,Z2700,(R Z4110 u103 103),Z961⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3025 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u98 Z1731 98),Z3665,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1852,Z3914,(R u65 Z129 65)⟩,⟨Z650,Z2329,(R Z4038 u103 103),Z650⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2805 u86 86) u114 114),Z4155,(R (R Z1071 u81 81) u86 86)⟩,⟨(R u84 Z1437 84),(R u63 Z3126 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨Z288,Z2011,Z3937,Z288⟩,⟨(R u16 Z779 16),Z2513,Z4061,(R u16 Z779 16)⟩,⟨Z1190,(R Z2884 u184 184),Z1190,Z1190⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3232 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u80 80),(R Z2114 u107 107),(R Z3965 u79 79),(R Z401 u80 80)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2646 u119 119) u123 123),(R Z4082 u107 107),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,(R (R Z2964 u123 123) u125 125),Z1248,Z1248⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3274 63),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z519,Z2228,Z4019,Z519⟩,⟨(R u84 (R u82 Z998 82) 84),Z2736,(R (R Z4115 u107 107) u112 112),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1370,(R u63 Z3035 63),Z1370,Z1370⟩,⟨(R u98 Z1739 98),Z3823,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
