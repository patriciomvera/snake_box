import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2571626 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15101272217) (lf 141838208024582) (lf 141838208024582)) (node (lf 35736342732825) (lf 130857051930790) (lf 35736342732825) (lf 35736342732825)) (node (lf 1532083) (lf 1949918) (lf 1532083) (lf 1532083)) (node (lf 15638143177) (lf 131951596797976) (lf 15638143177) (lf 15638143177))) (node (node (lf 13624500363) (lf 68725987057741) (lf 13624500363) (lf 13624500363)) (node (lf 123708011454609) (lf 68727060930667) (lf 123708011454609) (lf 123708011454609)) (node (lf 1515673) (lf 3350935) (lf 1515673) (lf 1515673)) (node (lf 15906611405) (lf 2064508) (lf 15906611405) (lf 15906611405))) (node (node (lf 14161207443) (lf 8265136760400524181660) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 1085498367919587536) (lf 1548459) (lf 1548459)) (node (lf 12685107357) (lf 3408225) (lf 12685107357) (lf 12685107357)) (lf 132506252353737)) (node (node (lf 1269787) (lf 1013431976714698912) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 16376463576) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 3309941) (lf 1679561) (lf 1679561)) (lf 16443416787))) (node (node (node (lf 9799024774) (lf 1558296054712647754) (lf 9799024774) (lf 9799024774)) (node (lf 53330676293661) (lf 1908937) (lf 53330676293661) (lf 53330676293661)) (node (lf 3825639445) (lf 3277077) (lf 3825639445) (lf 3825639445)) (node (lf 129206509478091) (lf 105563585773596) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 5301985297) (lf 123709890977997) (lf 5301985297) (lf 5301985297)) (node (lf 1433767) (lf 16175177933) (lf 1433767) (lf 1433767)) (node (lf 1414163272303001626) (lf 3473729) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 114912858300615) (lf 138550948364346) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 15944596496403) (lf 123160269373646) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450125) (lf 16443531443) (lf 1450125) (lf 1450125)) (node (lf 139101174472861) (lf 3539297) (lf 139101174472861) (lf 139101174472861)) (lf 8265082710607389065360)) (node (node (lf 102814874558603) (lf 2900067) (lf 102814874558603) (lf 102814874558603)) (node (lf 62126769446929) (lf 15571026104) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893181639) (lf 3375485) (lf 13893181639) (lf 13893181639)) (lf 16443482325))) (node (node (node (lf 13356032135) (lf 121510733439179) (lf 13356032135) (lf 13356032135)) (node (lf 53330676293649) (lf 1630362445917274154) (lf 53330676293649) (lf 53330676293649)) (node (lf 12349489302) (lf 3260709) (lf 12349489302) (lf 12349489302)) (node (lf 129207314768011) (lf 1425454) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 936845489248239752) (lf 139103053766861) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 58827831894059) (lf 1958123) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643761306) (lf 3178821) (lf 103366643761306) (lf 103366643761306)) (node (lf 62127843434513) (lf 123159127523406) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 116558434312338) (lf 1585320401323032608) (lf 116558434312338) (lf 116558434312338)) (node (lf 1941645) (lf 16376283314) (lf 1941645) (lf 1941645)) (node (lf 1441187618913452064) (lf 3391851) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 14698586323)) (node (node (lf 981870491076804746) (lf 15638225063) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 132504104607919) (lf 1711436585662906428) (lf 132504104607919) (lf 132504104607919)) (node (lf 1646665) (lf 3383707) (lf 1646665) (lf 1646665)) (lf 1777753))) (node (node (node (lf 221195) (lf 68725987057755) (lf 221195) (lf 221195)) (node (lf 123705863938193) (lf 1071986469458690218) (lf 123705863938193) (lf 123705863938193)) (node (lf 35737953542169) (lf 3162419) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738507) (lf 1785946) (lf 14832738507) (lf 14832738507))) (node (node (lf 10403094675) (lf 139103322218701) (lf 10403094675) (lf 10403094675)) (node (lf 15772115115) (lf 1657386792527921232) (lf 15772115115) (lf 15772115115)) (node (lf 68723839311931) (lf 3359067) (lf 68723839311931) (lf 68723839311931)) (node (lf 132505178595529) (lf 131956428636256) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1253401) (lf 123710025179297) (lf 1253401) (lf 1253401)) (node (lf 1071953480082866342) (lf 2072821) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115490054304) (lf 3408241) (lf 106115490054304) (lf 106115490054304)) (lf 7852433491)) (node (node (lf 8117414157133615939724) (lf 130857454813382) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 132504104607889) (lf 139104597409980) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638012103) (lf 102264782405656) (lf 15638012103) (lf 15638012103)) (lf 15101272277)))) (node (node (node (node (lf 1138823) (lf 14564270233) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 1908841) (lf 53328528777241) (lf 53328528777241)) (node (lf 1466515) (lf 3326211) (lf 1466515) (lf 1466515)) (node (lf 1663051) (lf 138548666662936) (lf 1663051) (lf 1663051))) (node (node (lf 9731940491) (lf 68725987057693) (lf 9731940491) (lf 9731940491)) (node (lf 1008894837687255184) (lf 16980484331) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12953526425) (lf 3375425) (lf 12953526425) (lf 12953526425)) (node (lf 15906480269) (lf 105564793733166) (lf 15906480269) (lf 15906480269))) (node (node (lf 12013756563) (lf 15101321435) (lf 12013756563) (lf 12013756563)) (node (lf 1400973) (lf 1085498367919587504) (lf 1400973) (lf 1400973)) (node (lf 16980091067) (lf 3473761) (lf 16980091067) (lf 16980091067)) (lf 123709085524113)) (node (node (lf 50029725442067) (lf 1013431976446263456) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737416622097) (lf 16376463544) (lf 35737416622097) (lf 35737416622097)) (node (lf 1745097) (lf 3342709) (lf 1745097) (lf 1745097)) (lf 14295916693))) (node (node (node (lf 10134560903) (lf 1558296054712647706) (lf 10134560903) (lf 10134560903)) (node (lf 35736342700049) (lf 16175145161) (lf 35736342700049) (lf 35736342700049)) (node (lf 12416606375) (lf 3424537) (lf 12416606375) (lf 12416606375)) (node (lf 129207314784459) (lf 119857237147676) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 5301985291) (lf 123709890977949) (lf 5301985291) (lf 5301985291)) (node (lf 1368199) (lf 16980484301) (lf 1368199) (lf 1368199)) (node (lf 1414163272302936090) (lf 3506497) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209))) (node (node (lf 29139004497941) (lf 1843297) (lf 29139004497941) (lf 29139004497941)) (node (lf 1941681) (lf 16443400371) (lf 1941681) (lf 1941681)) (node (lf 16980091037) (lf 3309923) (lf 16980091037) (lf 16980091037)) (lf 8855378520966094717072)) (node (node (lf 120407060603019) (lf 1925347) (lf 120407060603019) (lf 120407060603019)) (node (lf 12953460911) (lf 2072701) (lf 12953460911) (lf 12953460911)) (node (lf 13490512007) (lf 3391869) (lf 13490512007) (lf 13490512007)) (lf 14832803989))) (node (node (node (lf 84122371432583) (lf 122610245066955) (lf 84122371432583) (lf 84122371432583)) (node (lf 106113677893785) (lf 1630361895557480490) (lf 106113677893785) (lf 106113677893785)) (node (lf 12349390998) (lf 3309861) (lf 12349390998) (lf 12349390998)) (node (lf 981897982156300426) (lf 1523770) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 936845490254913676) (lf 121510733389981) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550791339) (lf 16040943791) (lf 12550791339) (lf 12550791339)) (node (lf 102816283967642) (lf 3293509) (lf 102816283967642) (lf 102816283967642)) (node (lf 62128917192777) (lf 123159932829786) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1237015) (lf 1585320401054597152) (lf 1237015) (lf 1237015)) (node (lf 1062952877965000844) (lf 15168323762) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1441187618913386528) (lf 3539307) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 14295916691)) (node (node (lf 981886983751221386) (lf 16040927399) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953460881) (lf 1711436585126035516) (lf 12953460881) (lf 12953460881)) (node (lf 7047094345) (lf 83572547584016) (lf 7047094345) (lf 7047094345)) (lf 5973385241))) (node (node (node (lf 13624254603) (lf 53332555816989) (lf 13624254603) (lf 13624254603)) (node (lf 123708011454621) (lf 1071986469458493610) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953443865) (lf 3326259) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906480331) (lf 1835104) (lf 15906480331) (lf 15906480331))) (node (node (lf 14161191059) (lf 123709890863261) (lf 14161191059) (lf 14161191059)) (node (lf 15771984011) (lf 1657386792527921200) (lf 15771984011) (lf 15771984011)) (node (lf 68723570860061) (lf 3391835) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506252353741) (lf 138553498501216) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 48932092846101) (lf 123710025113761) (lf 48932092846101) (lf 48932092846101)) (node (lf 130853696299178) (lf 2007253) (lf 130853696299178) (lf 130853696299178)) (node (lf 106115489988768) (lf 3457393) (lf 106115489988768) (lf 106115489988768)) (lf 5973385237)) (node (node (lf 8117414155484147122316) (lf 130857454813350) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466419) (lf 139104597278908) (lf 1466419) (lf 1466419)) (node (lf 14564335817) (lf 105563317338136) (lf 14564335817) (lf 14564335817)) (lf 123709622493337)))) (node (node (node (node (lf 1204359) (lf 1008925627771322520) (lf 1204359) (lf 1204359)) (node (lf 35736342732817) (lf 1974505) (lf 35736342732817) (lf 35736342732817)) (node (lf 3825639475) (lf 3482023) (lf 3825639475) (lf 3825639475)) (node (lf 58829979639883) (lf 1277980) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10537246859) (lf 68725718556701) (lf 10537246859) (lf 10537246859)) (node (lf 19596214312) (lf 15906726093) (lf 19596214312) (lf 19596214312)) (node (lf 1531963) (lf 3408193) (lf 1531963) (lf 1531963)) (node (lf 1695823) (lf 105565599039546) (lf 1695823) (lf 1695823))) (node (node (lf 14161240211) (lf 15101321423) (lf 14161240211) (lf 14161240211)) (node (lf 1941675) (lf 1085498367919390896) (lf 1941675) (lf 1941675)) (node (lf 12953559197) (lf 3490145) (lf 12953559197) (lf 12953559197)) (lf 132505178546321)) (node (node (lf 50031738724379) (lf 1013430876934635680) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446959) (lf 16376332472) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745101) (lf 3449251) (lf 1745101) (lf 1745101)) (lf 14832836821))) (node (node (node (lf 11208417415) (lf 1558296054712582170) (lf 11208417415) (lf 11208417415)) (node (lf 53328528744465) (lf 1630362445917470794) (lf 53328528744465) (lf 53328528744465)) (node (lf 12013854871) (lf 3522845) (lf 12013854871) (lf 12013854871)) (node (lf 120410282221707) (lf 123155772080156) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 5301985287) (lf 139103053766869) (lf 5301985287) (lf 5301985287)) (node (lf 3825606697) (lf 1974511) (lf 3825606697) (lf 3825606697)) (node (lf 103366643826858) (lf 3522881) (lf 103366643826858) (lf 103366643826858)) (node (lf 62127843434573) (lf 128655746220096) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 10182981059645284720658) (lf 53332555735073) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1548429) (lf 16376414418) (lf 1548429) (lf 1548429)) (node (lf 1581121) (lf 3342691) (lf 1581121) (lf 1581121)) (lf 1728595)) (node (node (lf 120409073885339) (lf 16040927459) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879702673) (lf 1711436585663037532) (lf 11879702673) (lf 11879702673)) (node (lf 13893165191) (lf 3416479) (lf 13893165191) (lf 13893165191)) (lf 16443416725))) (node (node (node (lf 109960827576454) (lf 999920078253801626) (lf 109960827576454) (lf 109960827576454)) (node (lf 123705863938201) (lf 130307900137643) (lf 123705863938201) (lf 123705863938201)) (node (lf 11946737814) (lf 3408175) (lf 11946737814) (lf 11946737814)) (node (lf 1679437) (lf 1572928) (lf 1679437) (lf 1679437))) (node (node (lf 5570207763) (lf 139103322218709) (lf 5570207763) (lf 5570207763)) (node (lf 15772016811) (lf 1958095) (lf 15772016811) (lf 15772016811)) (node (lf 1548349) (lf 3162443) (lf 1548349) (lf 1548349)) (node (lf 62128917192721) (lf 138553095848026) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 10268893331) (lf 123710025212113) (lf 10268893331) (lf 10268893331)) (node (lf 1433647) (lf 2007157) (lf 1433647) (lf 1433647)) (node (lf 1441187618644951072) (lf 3285391) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 14698569875)) (node (node (lf 85837127663781805736280084) (lf 15637995687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16174817457) (lf 139104664395965) (lf 16174817457) (lf 16174817457)) (node (lf 7047159881) (lf 1179664) (lf 7047159881) (lf 7047159881)) (lf 6510288921))) (node (node (node (lf 11476885643) (lf 68725718605853) (lf 11476885643) (lf 11476885643)) (node (lf 106113677861009) (lf 1071985919098699946) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953526425) (lf 3359035) (lf 12953526425) (lf 12953526425)) (node (lf 13758980237) (lf 1917034) (lf 13758980237) (lf 13758980237))) (node (node (lf 10403111059) (lf 139103053717661) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715851) (lf 1657386792527724592) (lf 129204361715851) (lf 129204361715851)) (node (lf 68723839311901) (lf 3318163) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709085556881) (lf 131957099724906) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 84628054252200188107210772) (lf 1013431976714764496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 130853696299174) (lf 16980549845) (lf 130853696299174) (lf 130853696299174)) (node (lf 106115221553312) (lf 3506545) (lf 106115221553312) (lf 106115221553312)) (lf 14564368595)) (node (node (lf 8117414157133615890572) (lf 127558517047462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 168228769128466) (lf 139104060407996) (lf 168228769128466) (lf 168228769128466)) (node (lf 15638077641) (lf 123155503644696) (lf 15638077641) (lf 15638077641)) (lf 14564368537)))) (node (node (node (node (lf 1204363) (lf 1794139) (lf 1204363) (lf 1204363)) (node (lf 53328528777233) (lf 16175145161) (lf 53328528777233) (lf 53328528777233)) (node (lf 7852171315) (lf 3547567) (lf 7852171315) (lf 7852171315)) (node (lf 12175256455500821782538) (lf 102265050841116) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 10537279629) (lf 123709890978005) (lf 10537279629) (lf 10537279629)) (node (lf 1368103) (lf 16980517101) (lf 1368103) (lf 1368103)) (node (lf 1414163272303001642) (lf 3440961) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1504246261309063238) (lf 131953878499386) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 14161436819) (lf 14967070927) (lf 14161436819) (lf 14161436819)) (node (lf 1548465) (lf 1085498367650955440) (lf 1548465) (lf 1548465)) (node (lf 16980123837) (lf 3514795) (lf 16980123837) (lf 16980123837)) (lf 132506252353681)) (node (node (lf 102814874558611) (lf 1859683) (lf 102814874558611) (lf 102814874558611)) (node (lf 62125695688721) (lf 134155989614776) (lf 62125695688721) (lf 62125695688721)) (node (lf 14228750536) (lf 3187075) (lf 14228750536) (lf 14228750536)) (lf 16443449557))) (node (node (node (lf 13355901063) (lf 122610379350227) (lf 13355901063) (lf 13355901063)) (node (lf 53330676293657) (lf 1630362445917470762) (lf 53330676293657) (lf 53330676293657)) (node (lf 12349489318) (lf 3178789) (lf 12349489318) (lf 12349489318)) (node (lf 129206509461643) (lf 138548935098396) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 792721505079361672) (lf 121510733455517) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1400875) (lf 16175194287) (lf 1400875) (lf 1400875)) (node (lf 103366643826842) (lf 3547567) (lf 103366643826842) (lf 103366643826842)) (node (lf 62128917192783) (lf 138551351017536) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 117108525703317) (lf 1585320401323098144) (lf 117108525703317) (lf 117108525703317)) (node (lf 1941693) (lf 16376414386) (lf 1941693) (lf 1941693)) (node (lf 1441187618913452080) (lf 3359083) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 6107603027)) (node (node (lf 120409073868939) (lf 15638225095) (lf 120409073868939) (lf 120409073868939)) (node (lf 16174686383) (lf 1711436585663037500) (lf 16174686383) (lf 16174686383)) (node (lf 113263121064070) (lf 3539325) (lf 113263121064070) (lf 113263121064070)) (lf 680007))) (node (node (node (lf 109961364447366) (lf 1810525) (lf 109961364447366) (lf 109961364447366)) (node (lf 106113677893777) (lf 1071986469458690250) (lf 106113677893777) (lf 106113677893777)) (node (lf 1515577) (lf 3522863) (lf 1515577) (lf 1515577)) (node (lf 14027432139) (lf 1687630) (lf 14027432139) (lf 14027432139))) (node (node (lf 3422773267) (lf 123709890928797) (lf 3422773267) (lf 3422773267)) (node (lf 12550758539) (lf 1958063) (lf 12550758539) (lf 12550758539)) (node (lf 35738222026781) (lf 3359055) (lf 35738222026781) (lf 35738222026781)) (node (lf 132505178595533) (lf 128657893703776) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 10268893319) (lf 123710025179345) (lf 10268893319) (lf 10268893319)) (node (lf 1360113478899417126) (lf 204517015191604) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 106115490054320) (lf 3375473) (lf 106115490054320) (lf 106115490054320)) (lf 119860996235410)) (node (node (lf 6936696433977169445004) (lf 16040878247) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16174686353) (lf 139104597410012) (lf 16174686353) (lf 16174686353)) (node (lf 14564270279) (lf 1245208) (lf 14564270279) (lf 14564270279)) (lf 5973286937))) (node (node (node (lf 13624369291) (lf 68725987057749) (lf 13624369291) (lf 13624369291)) (node (lf 123705863905425) (lf 1941613) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581241) (lf 3522875) (lf 1581241) (lf 1581241)) (node (lf 14832771277) (lf 1966192) (lf 14832771277) (lf 14832771277))) (node (node (lf 12013723795) (lf 139103053652125) (lf 12013723795) (lf 12013723795)) (node (lf 1450155) (lf 1657386792259289136) (lf 1450155) (lf 1450155)) (node (lf 12953559227) (lf 3375457) (lf 12953559227) (lf 12953559227)) (node (lf 132505178579089) (lf 138554572243056) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 7969822190145161576584) (lf 1013431976714764448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 130853629149350) (lf 16443580601) (lf 130853629149350) (lf 130853629149350)) (node (lf 178126521466952) (lf 3539313) (lf 178126521466952) (lf 178126521466952)) (lf 14832804051)) (node (node (lf 1318945) (lf 130857454583974) (lf 1318945) (lf 1318945)) (node (lf 12550824083) (lf 1958111) (lf 12550824083) (lf 12550824083)) (node (lf 14027399305) (lf 128653061865496) (lf 14027399305) (lf 14027399305)) (lf 15101272265)))))
set_option maxRecDepth 65536 in
private def p2571626 : Prog := (q (q (q (q (q (q (q (q (w 0x9e2196c3070659 0xdc418e427984d6 0x5521e0c33f063b 0xd9c18c43c381ca) (w 0xc3e05280fd061e 0x36a18cc139029d 0x2d605a83c581de 0xf1e06080c505f1)) (q (w 0xb421e4c31d0645 0xdb41a043cb85b2 0xd1c1a243cd86d6 0x9441e8c32b079f) (w 0xdb419243d382a6 0xdc419c43d586d6 0xda21ebc33f0673 0xd5418843d98672))) (q (q (w 0x13602680a50612 0xc260ac80c702b9 0x8d611c823502cd 0x54a11cc0a901b1) (w 0xc1c18b431187a2 0xd56075815a862f 0xdaa118c23102cd 0xf4c1cd436b86da)) (q (w 0xb6417243d1872a 0x55c05f812c87a7 0x7409643db827e 0xb6416743dd825e) (w 0xf86135829887bf 0xcda1f1c0a901b9 0xdb419d433786e2 0xf9616c82e08677)))) (q (q (q (w 0xe3a1f3c0a901bd 0x4421f4c139026e 0xb1a1f5c05501fe 0xd6a1f6c17b0302) (w 0x8741d943ef860a 0xa6a1c6c38d0776 0xd3a1d9c0c1019e 0x2c4095434f86e2)) (q (w 0xdac1ac43718276 0xf261e4812a86b3 0xc7a0dcc1b902cd 0xc741b44307860e) (w 0x7400f829c863f 0xd6c182832887e3 0x8b61168230860b 0x8c606080c701b5))) (q (q (w 0xd421adc0b10521 0xa1c160435186da 0xcc41b3833486db 0xbca0c3c15f030e) (w 0xa8415e43318542 0x8a61148166866b 0x59a1b3c13b0711 0x89c114438983fe)) (q (w 0x7060e08166844f 0x97a114c1010229 0x4ca1f9c263033e 0xc4412743f58202) (w 0xfde0da82528623 0xb321a3c34706b9 0xac41f0435d83d2 0xfe606782f687c3))))) (q (q (q (q (w 0xa321fdc13d02a1 0xa14163428d8542 0x24e049815887fb 0x7021c4c1f90711) (w 0x32c16041bb8376 0xaa40b341c1858e 0x93a1ffc3ed0586 0xd121ebc20b07ae)) (q (w 0x4041674345868e 0x100608582e8868f 0xb32201c0c50539 0x524049440585b6) (w 0x101e1ea82f28293 0xfea204c1ab04a1 0x4a2205c349065a 0x6bc15e440d8276))) (q (q (w 0x10461588300881f 0x5ba1fcc3f905f5 0xb82209c27b0022 0xb6417b4415850a) (w 0x57e199815e882f 0x93a199c1fd05c9 0x840c9440b8816 0xbda20cc299052e)) (q (w 0x40c004441b846a 0x107e13d8011083b 0x2d2210c2850581 0xc0c00040b5855e) (w 0x29618980a48003 0xc32181c3650615 0xcf40af430b865e 0xc36190831a82bf)))) (q (q (q (w 0x75a000c3210001 0xb7c0884313808e 0xc86032840c8637 0x4ba197c32502a5) (w 0xaf219ec1330182 0xd721b2c153060a 0x784169435d83be 0xad418041e1859e)) (q (w 0x108e1568300881b 0x19417983d90419 0x1052212c13b043a 0x5140ad442785b6) (w 0x101e20381528853 0x44a0e0c2850381 0x41a6442b8156 0x264130400184d2))) (q (q (w 0xbba1a6c23b037a 0x734168442d86b2 0xaae15582fc839b 0x101a138c271021d) (w 0xb04163829f01c2 0x2ac0044407850a 0xc22218c10f085f 0x40419e4433823e)) (q (w 0x109e0fc8426886b 0x3d607a813f02b5 0x85221bc2a10571 0x14221cc18300c2) (w 0x10ee03e80790072 0x59a21ec0890621 0xbb211ec23d047e 0x5f416142ed8542)))))) (q (q (q (q (q (w 0xac413c443f858a 0x1106135829684f3 0x3e40ae44438562 0xbc41e6824e81f3) (w 0x100e2018440888b 0x1126158844784d6 0x112e140817904f5 0x75a21ec1370879)) (q (w 0x43a226c193000e 0x8bc0b3444f8202 0xb54171422f8466 0xdac0a882f1022e) (w 0x9441a48341065a 0x8ce14284070356 0xbca203c11f02ad 0x88c09d8251079a))) (q (q (w 0x70615681c0879b 0x59a145c28b02cd 0x24a228c20303fa 0x48c0ae4093828a) (w 0x115609c815088a7 0x4b222bc13902a5 0xb4a05cc1010172 0x8b420b445983aa)) (q (w 0x5dc0c0827888b7 0x117e09c823288bb 0xfe2215c0570855 0x404097446185b2) (w 0xa2411683f888c7 0x10da1fcc2d905c2 0x9c0174437835e 0xb3418982ce88cb)))) (q (q (q (w 0x119e0c481668627 0x852234c3450579 0x414187422f845e 0x11ae0e98166820b) (w 0xd860af836105ad 0x43a0dbc1b70371 0x11a41fb41b981f6 0x21c22243f7836a)) (q (w 0x19410540878446 0x340208008888b 0x42401a804c8083 0x82c056805b03b6) (w 0xce40a8815300ea 0xd2419f832d0616 0x88c205404d826e 0x4de00e800880b7))) (q (q (w 0xcd20edc26b0539 0x8dc0b3440b860a 0x86c21e44698476 0x79c0ee82cc887b) (w 0x75a237c26b08db 0x2fc06f41dd83ba 0x66c0c940dd81ba 0x10a2238c29d0532)) (q (w 0xe403e442981e6 0xc7c198403980f2 0x54a18fc13b06e2 0x102c22b43718792) (w 0x60413f43c981d2 0x6860d0824084ff 0xa0c16a842d0575 0x6e2205c2e905ca))))) (q (q (q (q (w 0xc1c06b8127014e 0x12403a41b9862e 0x66c14e404980c6 0xa41ba40638532) (w 0xe44216c3970337 0x11d6044838488e7 0xa02157c2af0789 0x77c0eb43c584d6)) (q (w 0xa8e151829883bf 0xe3e10c821b071d 0xed20d3c185034d 0xe2e1c7838b0446) (w 0x7321c7c2d905f1 0xe2c1c641cd85aa 0xe36133828e8717 0x75a1dac2a10739))) (q (q (w 0x70c0b344778486 0x8b412041bd837a 0x7a411e819f046a 0x31406580d8833f) (w 0x6bc12840d985fe 0x90615382c0847b 0xa1c12081b70859 0xdb20dbc2ad02c6)) (q (w 0xe42120c2a7055a 0xab421f80ef036e 0x3be1538241038a 0x67e17c819f05f9) (w 0x2b40848035061d 0xf5c0a880750252 0x134196830b060e 0x19412883d10692)))) (q (q (q (w 0xe541cd80890436 0xa1415682c2806b 0xd601a8398809b 0x1d60cf82f5082d) (w 0xbdc20d822d0069 0x51c1c9838500ea 0x67c09a81430296 0x108201ac2a70356)) (q (w 0xa9c01a8075855a 0x614106403581de 0x4260e2816681df 0x2c418e80190255) (w 0x4a6058828e8033 0x11aa0a8c2190731 0x2ec22080090312 0x5a40b682b1018a))) (q (q (w 0x59c0e98008833f 0x67c14e8063031e 0x5a40b6826b0562 0x624152844282db) (w 0x5b416682db02ce 0xe120b6c16904d6 0x109406880cf00f6 0x75a0c4c3a1053e)) (q (w 0x59c0c5816f000a 0x7540c88008831f 0x314221419f889a 0x5ac0cf8402836f) (w 0x5b413582b102c2 0x6dc03141c585b6 0xac40e28167031e 0x6de16d816d04d6))))))) (q (q (q (q (q (q (w 0xb7c0b7800f0225 0x5b4158841f04ea 0x10720e2c26b05a6 0x6dc16981c502d6) (w 0x5940c941b784d6 0x1044201818f0426 0x5ac13582cd0562 0xb3416780470012)) (q (w 0x5ae0b6826b036e 0x774170828902dd 0x6440038003059a 0x5ac05d82b1053a) (w 0x112a0c7c16d04d6 0x59c0bb82890802 0x2ec031818f05b6 0x63e13582b102d6))) (q (q (w 0xac414e8063033d 0xb4c0b5800302da 0x2ec135818f03c2 0xb2c18d416b82d6) (w 0x5ac140804104f2 0x10605d826b0562 0xb3a023c047085d 0xa0405d80470082)) (q (w 0x1060b5826b0562 0x11e1408103085d 0x2ec023804105a5 0x1060b5826b0562) (w 0x2ee158826b0546 0xe4c023801f0311 0x7440f183990202 0xb6c1ae81e1059a)))) (q (q (q (w 0x5ac13c828902ce 0xa740c180630532 0x2ec13582b10082 0x11e0f882e88083) (w 0x72a05dc11f05d1 0xf9a0b1c16302ca 0x7d41bf416b856e 0x51c0ab416d876e)) (q (w 0x2f406d418981d6 0x63e15b8300817b 0x2461ba80910735 0x8120cfc1af04a5) (w 0x2441ca41b782ca 0x2f615980bc8123 0x104a0e2c2ad0465 0x64a0e5c27904d6))) (q (q (w 0x6dc0e44197832e 0xe6c0508374836f 0x7560f680508393 0x4ba0eec2a107ed) (w 0xd6419a41ed807a 0x504098420d8662 0x84e080812c8263 0x404227800d0221)) (q (w 0x37e05980de801b 0x5ee0be817b05d1 0xdd2065c0cb0531 0x734178421b81ce) (w 0x1041ce41cd8416 0x8ce14282e28417 0xe12120c2d905c5 0x3940a9406580ca))))) (q (q (q (q (w 0xb5c186836284eb 0x4a207ec10701fa 0x2dc10941078542 0xa1e08082d0816f) (w 0x362147c0f302b5 0x5d412940d98152 0x61a0bac1b30572 0x864110821f035e)) (q (w 0xf3c198833502ea 0xca4195836b07de 0x5d61508153064a 0xa4a0c3c21904a1) (w 0xc741a7812b0872 0x87e10082e48367 0x75a110c0c50099 0x6ea0ebc2d303c2))) (q (q (w 0xcec0e641e1884e 0x6d410641cd86d6 0x61e0da8186841b 0x6f2128c1bd04c5) (w 0x7ee12f826103f6 0xb12149c2d905f5 0x79c1ff429d8812 0x8ec1c442a385d2)) (q (w 0xa42130c26104c6 0x2c4150801902ea 0x3940a98323069e 0xaa414540198272) (w 0x4220bac2c5058e 0x49a084c175037e 0xdc08241758162 0xba2082c12b024e)))) (q (q (q (w 0x49e09082890406 0x97a095c18506b5 0x27c0fd425f8712 0x7ee0a0812e813f) (w 0x40408880570011 0x98e09083eb00d2 0x7ee131810103f5 0x21a131c00d0011)) (q (w 0xba4043c2d503e2 0x88c1c2428b85c6 0x33c063804c854b 0x734072832e854f) (w 0x7140808391073e 0xe64038801d02d6 0xe1409e8061048e 0x924037826280e3))) (q (q (w 0xfac03f82a500e2 0x7ec1d084350242 0x9ea038c39b072a 0xe420e6c2330592) (w 0x4da0fdc42d01d6 0x444097812d00ae 0x4741f5813f0202 0x732038c07104c7)) (q (w 0x60410241cd850a 0x60617282e303ca 0x68614981a1071d 0xa4a0f2c3050575) (w 0xcb41168153026a 0xa0c10182bb06be 0xb6414f82e307a6 0x394207427b81ca)))))) (q (q (q (q (q (w 0xaa41a2823c8553 0xb0e07283948567 0xba20a8c1510741 0x7f40d042c5850a) (w 0x1403941a187a6 0x49c0b342c78006 0x114417282dd0597 0x8fc15542cf8242)) (q (w 0xb120a5c2cf0296 0x48417f810903fa 0x8fe1ee84308213 0x11c2155c2470731) (w 0x40411f42cf85fe 0x2211fc12107d6 0x8fc1c942d180aa 0xc440f8840a847f))) (q (q (w 0x7141cf80e50542 0x5041c282a50112 0xe840908041073a 0x8fc0a18391026a) (w 0x30414c41438726 0x4241ba423f85fe 0x38407280e3073e 0x52c1c240e38722)) (q (w 0xf4c0f88399087a 0x11d413d41098242 0xe7c084814b08b6 0x49c09082d90466) (w 0x6fc04882528213 0xbbc14f80750356 0x11c17482d508a2 0x11e09082850466)))) (q (q (q (w 0xcc400c824d0669 0xd7c1b78047073e 0xe8409c81b90692 0x1041ce80b10212) (w 0x50c1c880e30242 0x1d60678298808f 0x11e1ca80470735 0x114a071c21b073d)) (q (w 0x4260918159018e 0x48e1d380b10779 0xc220a1c09d01f1 0x11c04ec11d013a) (w 0xc7a0dcc391085a 0xe741c9838500ca 0x6820dfc3a10556 0x91c08e8149028e))) (q (q (w 0xa2a0a4c0470372 0x6861c2813b050a 0xe4a07ac07101e9 0x50c1ba80f50342) (w 0x47404981490742 0x1040df40f5808e 0x474049824702a2 0x1c40844143873e)) (q (w 0x11c0dc80f50286 0x11e1c8839b0292 0xa4a038c08f06ed 0xa3a07ac2d90302) (w 0x47c07a4109812e 0x28e07980a281eb 0x11c079c14701e9 0xe1207ac24b01aa))))) (q (q (q (q (w 0xe52041c3770106 0x92c07940f581ea 0x426084842c81e7 0x43c0e681dd073d) (w 0xe7405880d7014e 0xe4c1ba81f50082 0xd2418b83a106ee 0x92c06a804705fe)) (q (w 0xa1405d414381c2 0x81c0a8824e828f 0xe0c0c383728293 0x7c40fa81470702) (w 0x35402381430292 0xaac08441438496 0x56403f80970286 0x8f2084c11f02ae))) (q (q (w 0xe841cb839f054a 0x55c08480a28287 0x354023811f02b2 0x7d41c140a38496) (w 0x52608083da8213 0xa72051c11f0146 0xbfc1d08143054a 0xe7c198839c8287)) (q (w 0xa9415383e102a3 0x50c1a0836b0742 0x33c0638145026a 0xdda067c0a30182) (w 0x11c127814383ea 0x3f20abc24b01aa 0x1114190804903b2 0xddc1c9838505e2)))) (q (q (q (w 0xc1c19c836b0742 0xd2419f83410616 0x5141c582ab02ae 0x4d412580d5008e) (w 0x4fc06782470146 0x51404140498146 0x92c06a80470092 0x25c0ae40498146)) (q (w 0x23604683768147 0x1241ca40cf86ea 0x7ac028404981ea 0x1032028c07700f2) (w 0x10a203bc14d0092 0x1242114097812e 0x28c1c240d5829a 0xcd41e680e101c6))) (q (q (w 0xe72051c39f0542 0x12408f80a30822 0x6bc1d08393029a 0xd0c1f78397073e) (w 0xe7c0d782530147 0xdd206ac39701aa 0x236041808d012e 0x8f206ac05901aa)) (q (w 0x2ec142839f0146 0x28e1cb80d503e2 0x88c1c280970859 0x16404683a10146) (w 0x164079407780ee 0xf409b405980ee 0x1de097812d0222 0x16608f814900b1)))))))) (q (q (q (q (q (q (q (w 0xcd2046c40d0859 0x24c1bb40a3836a 0x21c119409380b2 0x38c1064087828e) (w 0x88c1ba8087073e 0x4ec020839d013a 0x24c1d08393070a 0x21e08f805906ee)) (q (w 0x1182049c05906ed 0x9b40fe8313045a 0x9041e982d90512 0x21c0498301023a) (w 0xdda043c14d0092 0x166043805904c6 0xde2043c1f50701 0x5402f409383ea))) (q (q (w 0xcc0bf8016802b 0xac40ed4017805e 0x17e15881ca805f 0xf8a01fc03f03d9) (w 0x22402d40bb856e 0x226156845e80b7 0xe4206ac2a1076d 0xe42071c301056e)) (q (w 0x3ac05d40f38176 0x3f60a2835481eb 0xe4208ec0a10335 0x1941cc408d811a) (w 0x36c061801680cb 0x4be0388394825b 0x8ba06bc2c301ad 0x11d41ca413780d6)))) (q (q (q (w 0x51e0818458828b 0x10e021804505a5 0xaea022c1bd0859 0xc140a7414981ca) (w 0x33e067839a829b 0xe42078c0f108e5 0xf64077414f81ea 0x9bc16640ef8662)) (q (w 0xed41cf415785c2 0x35606a83b882b3 0xa32095c2a10255 0x5141cd415d830a) (w 0x5fe07080f2828b 0x61e1cb81af073d 0xb6417082890469 0xbfc07583e28337))) (q (q (w 0xddc04083848343 0xf5413a4081872a 0x6d60338008835f 0x761098463003a) (w 0xeea034c0690369 0x6bc19840d581aa 0x6d61818326835f 0x2161c2808506e9)) (q (w 0xbc20dcc0eb08a5 0x2cc06941bf827a 0x38407380f281a7 0x54c13a817e81cf) (w 0x2ec05f816a82ff 0x50401380d282d7 0x4c6036813081a7 0x1761e181b500b9))))) (q (q (q (q (w 0x9d20dac2ad07f9 0xf409941cb827a 0x1241d5403d81fe 0x3fe0cc81928093) (w 0xe5a099c0e90579 0x8641274199848a 0x28e07480a2839b 0x1ea074c3050551)) (q (w 0x3a413a41d983c6 0x76e0d6815e81d3 0xcd2097c12f0735 0x26412f41dd81ca) (w 0xc20f5c469069a 0x3540a440318186 0xee206ac3ab0772 0x10dc06a4087810e))) (q (q (w 0xefc07283ae81ab 0xc01180168293 0x7b602c839a8047 0x6860d081fd8722) (w 0x52407282a10759 0x5620a4c2bf0572 0xc941b582f30082 0xa8c119420d843a)) (q (w 0x18603084348437 0xa7c0fc81bb0581 0x105415682850736 0xb5410681c505e6) (w 0xdac1ca81bf027a 0x86a0dfc21d064a 0x5fc1cf82ad050a 0x4f408b815301c2)))) (q (q (q (w 0x54e0df839507f6 0x19c057838d03ad 0x2be08084630426 0x6fe19683c3073d) (w 0xe741038159015d 0x3408b81bf06a6 0x2fc1c8804d0012 0x84c03380b3018a)) (q (w 0x50405c8463016e 0x1361ca8153070a 0xe4a033c1e10381 0x804174404d809a) (w 0x6ec10240af8242 0xb140da81e707da 0xba2059c2ad0466 0x63c04640b78712))) (q (q (w 0x2340508308811b 0xe4402c840d0762 0x68202cc11f031e 0xfa02cc0590332) (w 0x10a01ec03d0182 0xf408a843504ee 0xad41cb403d8202 0x2141ca403f8602)) (q (w 0x15e02b82d0810b 0x38a046c0ed0259 0x564205802904b2 0xe8409d80e70082) (w 0x10cc04d811f070a 0xa61c98059073e 0x72204dc0a908e5 0xa6219824b0052)))))) (q (q (q (q (q (w 0x47c014809b089d 0x1640d284330142 0x26e13982e88053 0xc2402c811d0721) (w 0xa408f8189023e 0x53a014c0f503fa 0x28407c40b983da 0x1640d280f08143)) (q (w 0xa405c811f0142 0x164153840680b3 0xb6c0ab40298052 0x28617f80dc80b3) (w 0xbfc0d1819d052d 0x3161f880728173 0x33a071c1fb02b5 0x1fc04b80fd008e))) (q (q (w 0x11c05480a0812f 0xe1c09e83a88143 0x3941c840a987d2 0x9840e181ea819f) (w 0x4e009846481cf 0xe541c2808107f5 0xd2c0ed81a681e3 0x82413481ef039e)) (q (w 0x8ac1cc818502ba 0xcdc19c834f01e2 0xbb41b78369065a 0xb841d0811705aa) (w 0x49c14483e505d2 0xa4105821702e2 0x3bc030839281e3 0x614150813d084a)))) (q (q (q (w 0x11a41cc83a1070a 0xe5410b8227046a 0x7fc07840618052 0xfa030c20b00c2) (w 0x1861cf80610332 0x48410f40ef80ce 0x3d6122847281e3 0xaf207cc0ef08c1)) (q (w 0x6c409940fd829a 0x476090842a822b 0x33606680c30425 0x59a08fc2b10789) (w 0xc2096c46f08ba 0xf241ca4031817e 0x4840884133873e 0xa40b583a28223))) (q (q (w 0x5360cd84608277 0x902038c07106f9 0x32a0a7c3df04da 0xb6c17240cb84d6) (w 0x8041328121037a 0x204042807f00c2 0x71c0e04157828a 0x55e0ab8085028a)) (q (w 0xe82024c0490275 0x55c1c2839902a6 0xdea09dc0f90486 0x23c024415380e2) (w 0x92c023815382a6 0x20e04b808282b7 0x20a023c04702b6 0x92c02340838496))))) (q (q (q (q (w 0x20c1258152808f 0x25e03f81b88107 0x25c05d80ed0121 0x11e04180470496) (w 0x1f2041c2ff088d 0xbfc06d82310186 0x95409d804f08e6 0x13e12d8453048a)) (q (w 0x3d204bc0b508e5 0x58c02780bf055e 0xc641c9404f848a 0x9c205ac3950742) (w 0x43414040db8592 0x15423b80db05a6 0xbfc215816f002a 0x5f412d8257048a))) (q (q (w 0x2bc09080f1009e 0x87c16d81bc802b 0x8e200ac121002a 0x39407e404f85fe) (w 0xe541d0839f02b2 0x31c060804f0722 0xa40d580f9026a 0xd7c19680b4815f)) (q (w 0xe7c01480f90292 0x8c04680e10722 0xe403c8073058e 0x6ac12182ff015e) (w 0x71c00a825b04aa 0x9c12b82e10506 0x1f2011c0290276 0x8c0a0828703c6)))) (q (q (q (w 0xb6c014813b004e 0x6f408b825b04aa 0x8406580168047 0x20c0cb801b0006) (w 0x90c12282ff0046 0x58a001c01504b6 0x5e0018245012e 0x90c00b826b0625)) (q (w 0x914071813a802f 0x9403c402384b6 0xa6a00fc197003e 0x7c21d80c301a2) (w 0x90c12282ff0046 0x11ca00fc25b04aa 0x31c1d98197017a 0x91412182ff003e))) (q (q (w 0x50409f813a803f 0xb6c00a801e8047 0x10ea00bc0170006 0x4ec06681e102c6) (w 0x5412d8255048a 0x8c07180230006 0x7e122800304b6 0xc122842702c5)) (q (w 0xe4c04581328047 0xddc1ca83a106ea 0xa401181bb073a 0x5c00180150356) (w 0xe42001c01f01f2 0xb6c122816b008a 0xe12b800305ca 0x5606480c70875))))))) (q (q (q (q (q (q (w 0x5e1ba808b06ed 0x9fa00fc08f00e1 0xec169402382ee 0x9d407281e4804b) (w 0xee07b80b28073 0x1160548367075d 0xe92038c2170479 0xdea022c0450152)) (q (w 0x5b404981090032 0x77a039c08703ea 0x3b4069407d8422 0x21e055811e8107) (w 0x40c021802500f5 0xa5400480b9047e 0x100c167819301fe 0x11dc03e81d8804b))) (q (q (w 0x1ec04a81d48087 0xa24234407980f2 0x1d402182cd00f2 0xfc4201801b0042) (w 0x91409d8025000e 0x21c13c826b0562 0x2da00dc4110052 0x18c0b3844b0216)) (q (w 0x1c0eb826b0562 0x59c0b481790326 0x9ac1588063005e 0x1ec09d40078036) (w 0x34401480c50602 0x1d40e981e3068e 0xac41f0840505b6 0x1e135800706ba)))) (q (q (q (w 0x44a010c16908cd 0x17c008800f05be 0x6c135831302de 0xac4010841902c2) (w 0x3e221801b04d6 0x106412281a904b9 0x3c0b2846d06ba 0x6c13582b10886)) (q (w 0x3c14a8448801f 0x31c0194007800e 0x460a08212801f 0x59a00bc0170729) (w 0xf040e6401b832a 0x9d40918073020a 0x38405680bb0722 0x92c014845508ae))) (q (q (w 0x542010c139024a 0x224010832506d6 0x12402382190272 0xbac02680290496) (w 0x92c0148049003e 0x860fa8252803f 0xe12012c03d0601 0xbe1ca83a10396)) (q (w 0xf6080800d00ed 0x264013800f00a1 0x914001842d000a 0xa409d811d058e) (w 0xbfc06e83910486 0xbfc06f40058156 0x10b2007c0050156 0x2c00783910062))))) (q (q (q (q (w 0x2ac114813b0022 0x1412280030052 0x3b40758090800b 0x3e0c6822e8017) (w 0x57a018c1430735 0x29414482db0036 0x46c08c82e905ca 0x4541ba401b822e)) (q (w 0xca413283ef0132 0xe7c0ac845500c2 0xc0e080070036 0xe5409d8245072e) (w 0x90c07c83a10052 0x7cc0fb81f10726 0x1a419e401b8062 0xa400281010276))) (q (q (w 0x161bb80310036 0x1403f80ef04c9 0x1601881f10006 0xf2c085802307f1) (w 0x1184107822d0302 0x6e12182ff05b2 0xec162817b036d 0x5ac1c840238382)) (q (w 0xc8c1a7812b0063 0xe54026813902fe 0x19c1cf83a1072e 0x82c1cc824901f2) (w 0xe4c11081308077 0xcb40aa845501c2 0x8402d8349070a 0x70401181ab022e)))) (q (q (q (w 0xe84121839b000a 0xe4c06c80828047 0x4e41ba8391070a 0x5fc05181dd027a) (w 0xd241a1832d07de 0x8c0c3839f0042 0x90c1cd801b0742 0x6e01d83950416)) (q (w 0xd402780cf073d 0xd24196815501c2 0x85c0c0824f022e 0xe8416c8461078e) (w 0x1041cd8005003e 0x6c1ca82ab048a 0x7e400a8032800b 0x704030802704ca))) (q (q (w 0x4bc04080170006 0xddc014800500fe 0xb2a00ac0a1000b 0x80413282370476) (w 0x1409d80950006 0x108c001c029002a 0x56001840c800b 0x16200dc0030601)) (q (w 0x47c225816703a2 0x64409680090156 0x9ac0a384030316 0x1ac007401f8562) (w 0xb6c199400f8006 0x8e001825c8043 0xfca013c0030429 0xc0d940338006)))))) (q (q (q (q (q (w 0xee001809e806b 0xfa021c00304c1 0xc128403f8006 0x12600180e6808f) (w 0x4da012c0030049 0x2c1c840038006 0x13e01483948017 0x105a028c0990091)) (q (w 0xcac14f83cf00e2 0xaca02cc27501d2 0xa4c1c78217053e 0xe7c1cb8059026a) (w 0xe8402cc3950736 0xe7c1cd839d0032 0x1040188393072a 0xe7200cc0150052))) (q (q (w 0x16e07283710162 0x8a003c01f000d 0x1841d083350356 0x9d419483ef073a) (w 0x534022804f01ca 0x6401880070052 0x4d41498044803f 0xdc000405f8052)) (q (w 0x2c40ba8371006a 0xe4c1ce802b005a 0x9d4191831d072e 0x89c02f804f01ca) (w 0x54028801f03fe 0x10b400c8031000e 0x17a000c031002a 0xae0148045046a)))) (q (q (q (w 0xac1c9806500b5 0x13c028801f03fe 0xc400c80070002 0xe7c00a8031085a) (w 0xec0f480468003 0x124040820101e2 0x5ec0198166800f 0x10c100812102c6)) (q (w 0xa40488085002e 0x66000807f002a 0x2e000800b01e5 0xc1c0ba81390729) (w 0xe84133812906a6 0xe7409781450296 0x7e07d80290726 0x4ac1a7835701a9))) (q (q (w 0x9f400782830732 0x49c010816f02ce 0x43c02a8009003e 0x541cb83930226) (w 0xa8408e800b0242 0x52c1d08041073a 0xa4097839f028a 0xb54176400f8002)) (q (w 0xa24101821705ce 0x240358003004e 0x99c1cc8183028e 0xdac083812b0522) (w 0x29c06b831506a2 0xe7405882a1001e 0xe5c1c9811d0082 0xe840058121002a))))) (q (q (q (q (w 0x4bc1cf81450296 0x6400380010052 0x14000807f0052 0x2001c1250003) (w 0x1b4000400780de 0x3e08080008017 0x200cc2290001 0x74000401f8282)) (q (w 0x861fa8000803b 0x2001c0030099 0x10d40004027889e 0x3600680008057) (w 0x2008c0110001 0xf40004025804a 0x20402880168003 0x39409e8364802f))) (q (q (w 0x9e0908026805b 0x4bc018800500b1 0xaa41a2819e8067 0x7d40028159073e) (w 0xe841bb83950736 0x104018812f0066 0x12c02e4033807e 0xbbc029836103e2)) (q (w 0x45c00c82250046 0x6ac0b981ad06d6 0x3405581af0072 0x2409e802d064a) (w 0x2c0038385005e 0x56403080030732 0xc41cf80f90742 0x14012839d007e)))) (q (q (w 0x1040158033002e 0xa400a8377072a 0x4840a7801a800b 0xe62004c00f000a) (w 0x30401080070006 0x2402b80010742 0x3c00281110242 0x7405f80128003)) (q (w 0x24400f8011000a 0x6000807f02ae 0x484013809b0035 0x27400080050402) (w 0x54018842d000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2571626 : (runProg 5 (evenMask 217) (s2571626,get4 s2571626 0) p2571626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h15 h59 h79 h86 h90 h95 h107 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u60 := (R u63 (R u59 (R u43 Z3024 43) 59) 63)
  have u57 := (R u63 (R u59 (R u43 Z3030 43) 59) 63)
  have u27 := (R u63 (R u59 (R u43 Z3037 43) 59) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have good : Claims4 f s2571626 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u124 Z2268 124),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z789,(R (R u115 Z2646 115) u123 123),Z789,Z789⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u98 Z1839 98),Z3936,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2343,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z823,Z2755,Z823,Z823⟩,⟨(R u124 (R u91 Z1430 91) 124),Z3613,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u98 Z1948 98),(R (R Z3980 u15 15) u79 79),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2377,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2906 u128 128),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u86 Z1534 86),Z3759,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2054⟩,⟨⟨Z618,(R Z2485 u128 128),Z618,Z618⟩,⟨Z1182,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z1182,Z1182⟩,⟨(R u98 Z1735 98),Z3848,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2297 u47 47) u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z793,(R u124 (R u115 Z2681 115) 124),Z793,Z793⟩,⟨(R u18 Z1302 18),Z3417,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1881,Z3946,Z1881,Z1881⟩⟩,⟨⟨(R u7 Z310 7),Z2357,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u115 (R u91 Z961 91) 115),(R u86 Z2795 86),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3617,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z1985,Z4064,Z1985,Z1985⟩⟩,⟨⟨Z460,(R (R Z2430 u79 79) u107 107),Z460,Z460⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u121 Z2947 121),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1542,Z3764,Z1542,Z1542⟩,Z2059⟩,⟨⟨Z652,(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57),Z652,Z652⟩,⟨Z1202,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z1202,Z1202⟩,⟨(R u115 Z1778 115),Z3873,(R u115 Z1778 115),(R u115 Z1778 115)⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2307,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z797,(R (R Z2724 u55 55) u61 61),Z797,Z797⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z3493,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨Z1898,(R (R Z3963 u15 15) u79 79),Z1898,Z1898⟩⟩,⟨⟨(R Z402 u71 71),Z2363,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1038,(R u127 (R u115 Z2843 115) 127),Z1038,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),Z3632,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2021,Z4105,Z2021,Z2021⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z2459 u47 47) u64 64),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3803,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,(R u121 Z2096 121)⟩,⟨⟨(R Z666 u79 79),(R u115 Z2624 115),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1217,(R (R Z3200 u61 61) u64 64),Z1217,Z1217⟩,⟨Z1799,Z3881,Z1799,Z1799⟩,Z2223⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z2332,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z818,(R Z2748 u125 125),Z818,Z818⟩,⟨Z1406,Z3553,Z1406,Z1406⟩,⟨(R u98 Z1936 98),(R (R Z3971 u15 15) u79 79),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z437 65),Z2369,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1058 86),(R (R Z2880 u55 55) u64 64),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1504,Z3733,Z1504,Z1504⟩,⟨Z2043,Z4137,Z2043,Z2043⟩⟩,⟨⟨Z565,Z2468,Z565,Z565⟩,⟨(R Z1177 u95 95),(R u124 (R u121 Z2992 121) 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3827,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u34 Z2125 34)⟩,⟨⟨Z721,(R (R u115 Z2641 115) u123 123),Z721,Z721⟩,⟨Z1228,(R (R Z3225 u125 125) u128 128),Z1228,Z1228⟩,⟨(R u98 Z1828 98),Z3924,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u124 Z2261 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z2269 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,Z2647,Z790,Z790⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3327,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1852,Z3939,Z1852,Z1852⟩⟩,⟨⟨(R u86 Z276 86),Z2345,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z825 u79 79),(R u86 Z2788 86),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u124 Z1439 124),Z3614,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u98 Z1950 98),Z4019,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u127 Z2411 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2907 u128 128),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u86 Z1535 86),Z3761,(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2055⟩,⟨⟨Z625,(R Z2486 u128 128),Z625,Z625⟩,⟨Z1190,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z1190,Z1190⟩,⟨(R u98 Z1736 98),Z3849,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 Z2152 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2299 u47 47) u61 61),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z794,(R u124 Z2690 124),Z794,Z794⟩,⟨(R u91 Z1369 91),Z3434,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z1886,Z3951,Z1886,Z1886⟩⟩,⟨⟨(R u7 Z316 7),Z2359,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u115 (R u91 Z963 91) 115),(R u86 Z2799 86),(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3618,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2011,Z4070,Z2011,Z2011⟩⟩,⟨⟨Z471,Z2435,Z471,Z471⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u121 Z2948 121),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u86 Z1546 86),Z3773,(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2060⟩,⟨⟨Z653,(R u121 (R u115 Z2525 115) 121),Z653,Z653⟩,⟨(R u86 Z1210 86),Z3177,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u115 Z1782 115),Z3874,(R u115 Z1782 115),(R u115 Z1782 115)⟩,(R u98 Z2161 98)⟩⟩,⟨⟨⟨Z172,Z2313,Z172,Z172⟩,⟨Z815,(R (R Z2726 u55 55) u61 61),Z815,Z815⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z3495,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R Z1900 u97 97),(R (R Z3965 u15 15) u79 79),(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R Z403 u71 71),Z2364,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u86 Z1051 86),(R u127 Z2847 127),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3639,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2028,Z4124,Z2028,Z2028⟩⟩,⟨⟨Z512,(R (R Z2460 u47 47) u64 64),Z512,Z512⟩,⟨(R u86 Z1126 86),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3809,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u121 Z2100 121)⟩,⟨⟨(R Z670 u79 79),(R u115 Z2627 115),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u86 Z1222 86),(R (R Z3201 u61 61) u64 64),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u34 Z1811 34),Z3895,(R u34 Z1811 34),(R u34 Z1811 34)⟩,(R u43 Z2227 43)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2333,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z819,(R Z2750 u125 125),Z819,Z819⟩,⟨Z1411,Z3561,Z1411,Z1411⟩,⟨(R u98 Z1937 98),(R (R Z3972 u15 15) u79 79),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z441 65),Z2370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1059 86),(R (R Z2881 u55 55) u64 64),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1510,Z3735,Z1510,Z1510⟩,⟨Z2051,Z4140,Z2051,Z2051⟩⟩,⟨⟨Z581,Z2470,Z581,Z581⟩,⟨(R (R Z1179 u71 71) u95 95),(R u124 (R u121 Z2994 121) 124),(R (R Z1179 u71 71) u95 95),(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3829,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u34 Z2132 34)⟩,⟨⟨Z722,(R (R u115 Z2642 115) u123 123),Z722,Z722⟩,⟨Z1235,(R (R Z3226 u125 125) u128 128),Z1235,Z1235⟩,⟨(R u98 Z1836 98),Z3925,(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2271 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,(R u124 (R u115 Z2678 115) 124),Z791,Z791⟩,⟨(R u18 Z1290 18),Z3335,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1866,(R (R Z3940 u15 15) u79 79),Z1866,Z1866⟩⟩,⟨⟨(R u86 Z281 86),Z2348,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u86 Z2789 86),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1447,Z3615,Z1447,Z1447⟩,⟨Z1958,Z4050,Z1958,Z1958⟩⟩,⟨⟨(R u65 Z450 65),(R u127 Z2416 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2909 u128 128),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u86 Z1540 86),Z3762,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2056⟩,⟨⟨Z628,(R Z2487 u128 128),Z628,Z628⟩,⟨Z1191,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z1191,Z1191⟩,⟨(R u98 Z1739 98),Z3861,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u98 Z2154 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2300 u47 47) u61 61),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z795,(R (R Z2721 u55 55) u61 61),Z795,Z795⟩,⟨(R u91 Z1381 91),Z3458,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z1887,Z3952,Z1887,Z1887⟩⟩,⟨⟨(R u7 Z319 7),Z2361,(R u7 Z319 7),(R u7 Z319 7)⟩,⟨(R u18 Z981 18),(R u127 (R u115 Z2837 115) 127),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3619,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2014,Z4074,Z2014,Z2014⟩⟩,⟨⟨(R Z483 u2 2),Z2450,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1606,Z3774,Z1606,Z1606⟩,Z2064⟩,⟨⟨Z654,(R u115 Z2621 115),Z654,Z654⟩,⟨(R u86 Z1211 86),(R (R Z3198 u61 61) u64 64),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u115 Z1791 115),Z3875,(R u115 Z1791 115),(R u115 Z1791 115)⟩,(R u98 Z2163 98)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z2326 u125 125),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z816,Z2736,Z816,Z816⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z3538,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z1905,(R (R Z3966 u15 15) u79 79),Z1905,Z1905⟩⟩,⟨⟨(R u1 Z415 1),Z2367,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1053 86),(R u127 (R u115 Z2849 115) 127),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1500,Z3661,Z1500,Z1500⟩,⟨Z2031,Z4132,Z2031,Z2031⟩⟩,⟨⟨(R u91 Z541 91),Z2463,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1129,Z2965,Z1129,Z1129⟩,⟨(R (R Z1631 u31 31) u64 64),Z3823,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩,(R u121 Z2109 121)⟩,⟨⟨Z694,(R u115 Z2630 115),Z694,Z694⟩,⟨(R u86 Z1223 86),Z3222,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u34 Z1813 34),(R (R Z3897 u15 15) u79 79),(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R u43 Z2230 43)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2339,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z820,(R Z2752 u125 125),Z820,Z820⟩,⟨(R u91 Z1426 91),Z3589,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z1938 98),(R (R Z3976 u15 15) u79 79),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2374,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1065,(R (R Z2883 u55 55) u64 64),Z1065,Z1065⟩,⟨Z1516,Z3756,Z1516,Z1516⟩,⟨Z2052,Z4158,Z2052,Z2052⟩⟩,⟨⟨Z588,(R Z2482 u128 128),Z588,Z588⟩,⟨(R (R Z1180 u71 71) u95 95),(R u124 Z3003 124),(R (R Z1180 u71 71) u95 95),(R (R Z1180 u71 71) u95 95)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3831,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R u98 Z2145 98)⟩,⟨⟨Z723,(R (R u115 Z2644 115) u123 123),Z723,Z723⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z3227 u125 125) u128 128),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,⟨(R u98 Z1837 98),Z3931,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R u124 Z2265 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2276,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z792,(R u115 Z2679 115),Z792,Z792⟩,⟨(R u18 Z1297 18),Z3339,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z1874 u33 33),Z3945,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨(R u86 Z287 86),Z2356,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z917,(R u86 Z2794 86),Z917,Z917⟩,⟨(R (R Z1469 u31 31) u61 61),Z3616,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4061,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z452 65),(R u127 Z2422 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2910 u128 128),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u86 Z1541 86),Z3763,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2057⟩,⟨⟨Z650,Z2488,Z650,Z650⟩,⟨Z1192,(R u124 (R Z3121 u123 123) 124),Z1192,Z1192⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3866,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u98 Z2157 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2303,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z796,(R (R Z2722 u55 55) u61 61),Z796,Z796⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z3488,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z1894,Z3960,Z1894,Z1894⟩⟩,⟨⟨(R Z400 u71 71),Z2362,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1023,(R u127 Z2841 127),Z1023,Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),Z3620,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2019,Z4078,Z2019,Z2019⟩⟩,⟨⟨Z498,(R (R Z2458 u47 47) u64 64),Z498,Z498⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3801,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,(R u43 Z2065 43)⟩,⟨⟨Z664,(R u115 Z2623 115),Z664,Z664⟩,⟨(R u86 Z1212 86),(R (R Z3199 u61 61) u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z1794 u97 97) u107 107),Z3879,(R (R Z1794 u97 97) u107 107),(R (R Z1794 u97 97) u107 107)⟩,(R u59 (R u43 Z2184 43) 59)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z2329,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z817,(R Z2747 u125 125),Z817,Z817⟩,⟨Z1394,Z3543,Z1394,Z1394⟩,⟨(R u98 Z1932 98),(R (R Z3969 u15 15) u79 79),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u1 Z423 1),Z2368,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u86 Z1057 86),(R u127 (R u115 Z2850 115) 127),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1503,Z3680,Z1503,Z1503⟩,⟨Z2040,Z4136,Z2040,Z2040⟩⟩,⟨⟨(R u91 Z546 91),Z2466,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2989 u50 50) u57 57) u60 60),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3826,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R (R Z2112 u97 97) u107 107)⟩,⟨⟨Z718,(R u115 Z2633 115),Z718,Z718⟩,⟨(R u86 Z1224 86),(R (R Z3224 u125 125) u128 128),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u98 Z1827 98),(R (R Z3919 u15 15) u79 79),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u43 Z2232 43)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2341,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z821,Z2753,Z821,Z821⟩,⟨(R u124 (R u91 Z1427 91) 124),Z3596,(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,⟨(R u98 Z1942 98),(R (R Z3977 u15 15) u79 79),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2375,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2884 u55 55) u64 64),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u86 Z1528 86),Z3758,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2053,Z4164,Z2053,Z2053⟩⟩,⟨⟨Z616,(R Z2484 u128 128),Z616,Z616⟩,⟨(R (R Z1181 u71 71) u95 95),(R u124 Z3112 124),(R (R Z1181 u71 71) u95 95),(R (R Z1181 u71 71) u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3832,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u98 Z2148 98)⟩,⟨⟨Z777,(R (R u115 Z2645 115) u123 123),Z777,Z777⟩,⟨(R u91 Z1273 91),(R u127 Z3260 127),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u98 Z1838 98),Z3935,(R u98 Z1838 98),(R u98 Z1838 98)⟩,(R u124 Z2266 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2571626 ok2571626)
