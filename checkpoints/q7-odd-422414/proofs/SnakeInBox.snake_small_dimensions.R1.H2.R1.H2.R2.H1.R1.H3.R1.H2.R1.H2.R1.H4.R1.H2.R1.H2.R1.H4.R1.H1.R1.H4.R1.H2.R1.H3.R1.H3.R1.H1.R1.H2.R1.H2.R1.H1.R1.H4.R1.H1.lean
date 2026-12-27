import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 50033618214931) (lf 3195187)) (node (lf 1187857) (lf 97318524493969) (lf 119311441666201) (lf 3309929)) (node (lf 7969822190145161576584) (lf 94300641405253634983526424) (lf 127558852821190) (lf 15369175064)) (node (lf 53330676293661) (lf 127008023044231) (lf 112434528969722038816768052) (lf 1015843))) (node (node (node (lf 11208351879) (lf 15704342624) (lf 11208351879) (lf 11208351879)) (lf 837765199746654370) (lf 7852433491) (lf 3350935)) (node (lf 5570224147) (lf 133603213631667) (lf 53332555817037) (lf 3506547)) (node (lf 102815008792731) (lf 103366643826842) (lf 59930564976683) (lf 10469769244)) (node (lf 1368227) (lf 14564335817) (lf 3162371) (lf 102266795671606))) (node (node (node (lf 1812062219) (lf 15436021862) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 9003002018649834406036) (lf 3162443)) (node (lf 30238650327059) (lf 16443154611) (lf 53332555800657) (lf 3441021)) (node (lf 121508719763613) (lf 68723570745373) (lf 1067481769849749676) (lf 119857371365406)) (node (lf 1026919682631073954) (lf 6241787981) (lf 3522833) (lf 119859250413626))) (node (node (lf 17043571204103) (lf 97318524477583) (lf 972895731106496662) (lf 3539291)) (node (lf 118209782145159) (lf 101167352037526) (lf 1876195) (lf 126453501706256)) (node (lf 87971601760398) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 1335360)) (node (lf 127005875298439) (lf 114362766901390) (lf 3522847) (lf 15704342592)))) (node (node (node (node (lf 1006706695) (lf 14362312790) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 102158438020455122562727954) (lf 3359031)) (node (lf 114910844559501) (lf 1466419) (lf 1794139) (lf 3244397)) (node (lf 32437673631771) (lf 1531963) (lf 127008761233574) (lf 10201530392)) (node (lf 53330676293649) (lf 7047028807) (lf 66528305946681) (lf 11677466670))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 5973385237) (lf 3506497)) (node (lf 1220629) (lf 1482805) (lf 68725718605901) (lf 3252619)) (node (lf 102265185861787) (lf 1548349) (lf 129207851638955) (lf 128653330300956)) (node (lf 368681) (lf 8560262142083443769480) (lf 3260675) (lf 119858981978166))) (node (node (node (lf 5033385995) (lf 15704490090) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 1540279456911474758) (lf 3162451)) (node (lf 47830836371463) (lf 16443220149) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 201217742258222) (lf 126454441230366)) (node (lf 30239724199943) (lf 6241755149) (lf 3375385) (lf 126456320278586))) (node (node (lf 9961448974183116652550) (lf 96768768688270) (lf 53332287348821) (lf 3408225)) (node (lf 963870386419851398) (lf 66524279136309) (lf 1892455) (lf 9664692240)) (node (lf 35736342749213) (lf 1876181) (lf 134706483716275) (lf 14630469667)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3260709) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 126458467762266) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 133605361377491) (lf 3522871)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 1558295504352788506) (lf 3211631)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 13282128667113555558440) (lf 10940022812)) (node (lf 88521290514576) (lf 5436416009) (lf 1693419987324829752) (lf 11677728814))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 14564368595) (lf 3195205)) (node (lf 117108525703317) (lf 4094107701) (lf 68725987057741) (lf 3449251)) (node (lf 33537319477275) (lf 68723839311931) (lf 129207784521898) (lf 10603487262)) (node (lf 1417379) (lf 14698520779) (lf 3350935) (lf 126456051843126))) (node (node (lf 42333143965709) (lf 3288719399) (lf 1540278906820018198) (lf 3408215)) (node (lf 100615985504407) (lf 1396146674501828646) (lf 133606435250403) (lf 95667175669776)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 15906513073) (lf 10604216350)) (node (lf 96218610196615) (lf 15906480331) (lf 3244315) (lf 12483264570))) (node (node (lf 96217938927759) (lf 35737416622125) (lf 66526426882121) (lf 3514795)) (node (lf 48932092846101) (lf 66524279136297) (lf 7047274535) (lf 95667712540696)) (node (lf 53328528793625) (lf 12027736542807803314182) (lf 134156727763122) (lf 15435874339)) (node (lf 3825606697) (lf 14027432081) (lf 3309863) (lf 15704342595)))) (node (node (node (node (lf 10134560903) (lf 14630748250) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 133055538446547) (lf 3391803)) (node (lf 3422724115) (lf 92487031319405306755432466) (lf 120960977551514) (lf 3482023)) (node (lf 50031738707987) (lf 103916399648939) (lf 1925227) (lf 10469507100)) (node (lf 319523) (lf 14027399367) (lf 1711436585663037532) (lf 128654538260526))) (node (node (node (lf 900812294115631238) (lf 1015909) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 14832836821) (lf 3342661)) (node (lf 17044108140551) (lf 7852171285) (lf 121510733455517) (lf 3219847)) (node (lf 88521223397525) (lf 68723839311925) (lf 13429720636300764741676) (lf 102265185058846)) (node (lf 1876137) (lf 128657491853515) (lf 3383707) (lf 12214829110))) (node (node (lf 112161729937549) (lf 3154436111) (lf 118211661586583) (lf 3359067)) (node (lf 118209782161559) (lf 828762948696850582) (lf 827491) (lf 117657408552976)) (node (lf 87421577519247) (lf 614467) (lf 1712305) (lf 12215148598)) (node (lf 127004935774343) (lf 14027415695) (lf 3408159) (lf 786496))) (node (node (lf 10671480967) (lf 35737416572945) (lf 66526963769417) (lf 3309923)) (node (lf 6789122479188201341064) (lf 66524816023593) (lf 6912794663) (lf 10201096216)) (node (lf 35736342732825) (lf 127008023060679) (lf 68727597867123) (lf 16241279011)) (node (lf 7046766601) (lf 1728595) (lf 3359023) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 63227757748243) (lf 3277107)) (node (lf 44533509398543) (lf 11879702697) (lf 119311374647496) (lf 3342697)) (node (lf 1269787) (lf 101717107974297) (lf 127558852821158) (lf 126454038577176)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 112434676543674628493180980) (lf 1335420))) (node (node (node (lf 13355835527) (lf 16241279072) (lf 13355835527) (lf 13355835527)) (lf 8633913991695816810658) (lf 5704933397) (lf 3375425)) (node (lf 3422773267) (lf 837769598330101922) (lf 68725987057755) (lf 3539315)) (node (lf 120407194837147) (lf 103366643761306) (lf 13355929156955920744490) (lf 10469810204)) (node (lf 1400995) (lf 15638077641) (lf 3187075) (lf 12214337590))) (node (node (node (lf 2885804043) (lf 15436054630) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 1761367) (lf 3342667)) (node (lf 47830836371475) (lf 12685090997) (lf 1585320401323098192) (lf 3506557)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 876647) (lf 10603986974)) (node (lf 1368103) (lf 7315529805) (lf 3178773) (lf 12483035194))) (node (node (lf 25840603766799) (lf 96218744414351) (lf 118761685827734) (lf 3244381)) (node (lf 819742003801809030) (lf 100617260679318) (lf 1908965) (lf 128652524994576)) (node (lf 87421510402190) (lf 1679561) (lf 1666395641519816754) (lf 1335363)) (node (lf 6715398561535624495238) (lf 13960298638) (lf 3178789) (lf 16241279040)))) (node (node (node (node (lf 1543577607) (lf 14630518874) (lf 1543577607) (lf 1543577607)) (lf 1400875) (lf 120410953392339) (lf 3408183)) (node (lf 114910844690577) (lf 32439284441139) (lf 1558296054712647754) (lf 3309933)) (node (lf 50029859676187) (lf 33539064487963) (lf 1908841) (lf 10201563160)) (node (lf 88521357631641) (lf 4899528713) (lf 1693419988130267224) (lf 11677491246))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 7852499029) (lf 3522881)) (node (lf 10182981059645284720658) (lf 3825639475) (lf 68725718605853) (lf 3375481)) (node (lf 119859250954395) (lf 35738222026805) (lf 129758144512202) (lf 133051376877596)) (node (lf 434217) (lf 1663051) (lf 3285391) (lf 12214599734))) (node (node (node (lf 5033517067) (lf 16241328242) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 12617969311018801217558) (lf 3293523)) (node (lf 47832447049751) (lf 1499191) (lf 1859683) (lf 85771570872336)) (node (lf 1302559) (lf 35738222010401) (lf 1941737) (lf 128653464518686)) (node (lf 56628540137479) (lf 100344827939109294114947084) (lf 3424537) (lf 128655343566906))) (node (node (lf 87420906365063) (lf 96768768655502) (lf 53332287348809) (lf 3440993)) (node (lf 1253401) (lf 35737953558569) (lf 7047274595) (lf 85772107743256)) (node (lf 53328528793629) (lf 125358554317000) (lf 133605898215603) (lf 14631067738)) (node (lf 1384489) (lf 53331750395921) (lf 3309861) (lf 14630469699)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 119861130461395) (lf 3211577)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 120410684874907) (lf 3244399)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 15638257865) (lf 95667980976156)) (node (lf 88521290481808) (lf 7047159881) (lf 68727329366109) (lf 11677769774))) (node (node (node (lf 92919001325703) (lf 16242221170) (lf 92919001325703) (lf 92919001325703)) (lf 3288702989) (lf 14832804051) (lf 3227973)) (node (lf 117110136348821) (lf 3825639445) (lf 53332555702301) (lf 3506553)) (node (lf 51131384569877) (lf 68723570860085) (lf 1941613) (lf 10940039198)) (node (lf 1482915) (lf 15772262603) (lf 3449251) (lf 128655075131446))) (node (node (lf 42334217707533) (lf 3288719375) (lf 119311441748167) (lf 3424599)) (node (lf 118208171548823) (lf 1396146674501828630) (lf 1053968771944571042) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 1908945) (lf 11677319203)) (node (lf 127005338443943) (lf 13758980237) (lf 3391773) (lf 548928))) (node (node (lf 10671497359) (lf 35737416622121) (lf 66526426882073) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 57731273252903) (lf 100065759117336)) (node (lf 35736342749201) (lf 14430052551) (lf 1099011914909499570) (lf 15436374118)) (node (lf 7046832169) (lf 1712329) (lf 3244331) (lf 16241279043)))) (node (node (node (node (lf 11208302727) (lf 827488) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 1744981) (lf 3440955)) (node (lf 5570207763) (lf 102816619602099) (lf 120410617757850) (lf 3359091)) (node (lf 50031738707979) (lf 103916399648923) (lf 7315742795) (lf 10469531676)) (node (lf 352291) (lf 14564270279) (lf 1711436585663037500) (lf 133052584837166))) (node (node (node (lf 900812294652502150) (lf 1876092) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 16443449557) (lf 3162439)) (node (lf 30238650343447) (lf 12416622771) (lf 121510733389981) (lf 3375485)) (node (lf 103914654638235) (lf 68723839311917) (lf 15906726093) (lf 10603724830)) (node (lf 1482925) (lf 1679437) (lf 3211529) (lf 12482773050))) (node (node (lf 112161730035853) (lf 11142049619144025096206) (lf 118761685926086) (lf 3391835)) (node (lf 100615985488007) (lf 101167352135846) (lf 860261) (lf 119856431841296)) (node (lf 720663361889681550) (lf 680003) (lf 129757943038128) (lf 12482723875)) (node (lf 100617059360903) (lf 14027382927) (lf 3440927) (lf 827456))) (node (node (lf 11745222791) (lf 11215841098488869093392) (lf 66526963769369) (lf 3342691)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 128108608643239) (lf 117657945423896)) (node (lf 53328528777241) (lf 15503909063) (lf 66528306159701) (lf 16241680498)) (node (lf 11879653543) (lf 50033618231379) (lf 3522863) (lf 14362083414))))) (node (node (node (node (node (lf 1327238) (lf 133055269191766) (lf 1327238) (lf 1327238)) (lf 15637815465) (lf 63228026183699) (lf 3309875)) (node (lf 82209907429036952849072140) (lf 11879702673) (lf 119311374549144) (lf 3359083)) (node (lf 17044376608787) (lf 101717107875993) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 53328528744465) (lf 5436416071) (lf 134706483601589) (lf 100067235512366))) (node (node (node (lf 11208417415) (lf 983136) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438178) (lf 6241853525) (lf 3408193)) (node (lf 5570256915) (lf 1089971177462849698) (lf 53332555816989) (lf 3309941)) (node (lf 120409073885339) (lf 846779546229620890) (lf 130307900334283) (lf 15369207836)) (node (lf 1466531) (lf 15638143177) (lf 3195139) (lf 12214362166))) (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 48934106587159) (lf 3391821)) (node (lf 47832446984211) (lf 16443187381) (lf 1585320401323098144) (lf 3539325)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 876591) (lf 10604027934)) (node (lf 30239724216359) (lf 5436448781) (lf 3277077) (lf 12483076154))) (node (node (lf 25840603750411) (lf 96768768688294) (lf 118211594469526) (lf 3318163)) (node (lf 963857191877664902) (lf 1515577) (lf 1941733) (lf 133050571571216)) (node (lf 1318945) (lf 1745097) (lf 1666395641519685682) (lf 14362001443)) (node (lf 8486285992611741450374) (lf 13960265870) (lf 3195173) (lf 983104)))) (node (node (node (node (lf 2617319431) (lf 14630559834) (lf 2617319431) (lf 2617319431)) (lf 32438747504683) (lf 133605092925651) (lf 3424567)) (node (lf 6493974569610265067656) (lf 63225610018867) (lf 1558296054712647706) (lf 3342701)) (node (lf 50031738724379) (lf 33539064422427) (lf 66527500755017) (lf 86871887822876)) (node (lf 88521357631633) (lf 5973352521) (lf 1693419988130267192) (lf 117659421818926))) (node (node (node (lf 22541666230281) (lf 15704342629) (lf 22541666230281) (lf 22541666230281)) (lf 3020251149) (lf 6241820693) (lf 3547567)) (node (lf 10182981059645553156114) (lf 4094074931) (lf 68725987057749) (lf 3408249)) (node (lf 119859250970779) (lf 35738222026797) (lf 129758144512170) (lf 10469965852)) (node (lf 10773348927599370633250) (lf 50032947060747) (lf 3293443) (lf 12214640694))) (node (node (node (lf 15944059559947) (lf 16241361010) (lf 15944059559947) (lf 15944059559947)) (lf 3288719403) (lf 1540279456911474710) (lf 3342675)) (node (lf 47832446984199) (lf 31339772796951) (lf 106993846205060452603936802) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1941713) (lf 133051511095326)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 3490073) (lf 133053390143546))) (node (node (lf 96216999387271) (lf 96218677297294) (lf 66526963769431) (lf 3473761)) (node (lf 31338296188951) (lf 35737953558553) (lf 57731273482279) (lf 86871619387416)) (node (lf 18144022437905) (lf 1630279) (lf 134156727894226) (lf 786467)) (node (lf 3288670247) (lf 53331750363153) (lf 3326245) (lf 786499)))) (node (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 133055269994707) (lf 3277113)) (node (lf 1543675923) (lf 92484965266054652776169490) (lf 120960977617098) (lf 3285391)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 15638257833) (lf 100066027552796)) (node (lf 88521156264080) (lf 5973286921) (lf 68727329235005) (lf 15369355310))) (node (node (node (lf 92919001391241) (lf 983141) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 16443416787) (lf 3260741)) (node (lf 1237015) (lf 7852204085) (lf 68725987057693) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 68726792478765) (lf 95668115193886)) (node (lf 1417385) (lf 129207314784459) (lf 3514795) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 3154468903) (lf 119311441748119) (lf 3490135)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 1089997568963535010) (lf 9664200720)) (node (lf 88521357615255) (lf 11806208974138999439392) (lf 1908913) (lf 11678277678)) (node (lf 100616656707719) (lf 14832771277) (lf 3522845) (lf 14362001472))) (node (node (lf 11745239183) (lf 35737416622097) (lf 66526963769429) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 6913024071) (lf 102264782405656)) (node (lf 53328528793617) (lf 15503794375) (lf 133605831098546) (lf 15704342563)) (node (lf 3825541129) (lf 14027399313) (lf 3309867) (lf 983107)))) (node (node (node (node (lf 13355786375) (lf 1876064) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 5973385299) (lf 3506491)) (node (lf 1812127763) (lf 133602945179827) (lf 1810525) (lf 3391859)) (node (lf 85231410240267290920763402) (lf 102816351084699) (lf 7315742763) (lf 117658213859356)) (node (lf 417827) (lf 15638012103) (lf 1711436585662906428) (lf 11677925422))) (node (node (node (lf 900812294652559497) (lf 128658296356966) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992683) (lf 16443482325) (lf 3211591)) (node (lf 47830836387863) (lf 12685058227) (lf 121510666272924) (lf 3391869)) (node (lf 121506840682651) (lf 68723839311901) (lf 15906726061) (lf 10603749406)) (node (lf 1876141) (lf 5436448843) (lf 3244303) (lf 12482797626))) (node (node (lf 1171471) (lf 97318524510375) (lf 972895731106496662) (lf 3440987)) (node (lf 118208171532423) (lf 101167352135830) (lf 893029) (lf 9664462864)) (node (lf 87971601793174) (lf 811075) (lf 1990771) (lf 12483584058)) (node (lf 127005875364007) (lf 13624729743) (lf 3473695) (lf 1876032))) (node (node (lf 11745353871) (lf 97318524526737) (lf 66526426767385) (lf 3178857)) (node (lf 7969822190145161576596) (lf 66524279021593) (lf 128108608413863) (lf 119856968712216)) (node (lf 35736342732817) (lf 14430036103) (lf 68727597867093) (lf 983075)) (node (lf 12416524455) (lf 63228026200147) (lf 3211569) (lf 14362124374))))) (node (node (node (node (node (lf 1105927) (lf 14362280022) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 102158438002440724053245970) (lf 3326259)) (node (lf 82209907429036952849072136) (lf 11879686289) (lf 119311240331416) (lf 3178861)) (node (lf 17044376608779) (lf 101716906541208) (lf 127558852591782) (lf 133051108442136)) (node (lf 53330676293657) (lf 5973286983) (lf 134705476960436) (lf 102266258800686))) (node (node (node (lf 13355901063) (lf 1015904) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204834) (lf 7852466261) (lf 3440961)) (node (lf 5570453523) (lf 1089973376486105250) (lf 68725718605909) (lf 3342709)) (node (lf 120409073901723) (lf 102816283967642) (lf 130307900137643) (lf 126454307012636)) (node (lf 1859747) (lf 14564270217) (lf 3227907) (lf 117659958689846))) (node (node (node (lf 2885902347) (lf 15704457322) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 48934106488855) (lf 3457357)) (node (lf 30238650327047) (lf 12685058197) (lf 1585320401323032608) (lf 3383707)) (node (lf 8117414155484147122316) (lf 103915929829532) (lf 843823) (lf 15369224222)) (node (lf 56628540153895) (lf 7315628109) (lf 3326229) (lf 15369453626))) (node (node (lf 25840603750407) (lf 792729753094504590) (lf 1777753) (lf 3375457)) (node (lf 963870386017198214) (lf 35737953558581) (lf 2007269) (lf 9664659472)) (node (lf 18144022470681) (lf 1745101) (lf 1666395090623021106) (lf 14362632278)) (node (lf 8486322021408760414342) (lf 13557612686) (lf 3227941) (lf 1015872)))) (node (node (node (node (lf 1543626759) (lf 15369715802) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 133605361361107) (lf 3506487)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 1558296054712582170) (lf 3162479)) (node (lf 32437673615379) (lf 32439015923739) (lf 66527500754985) (lf 10469269532)) (node (lf 88521357598865) (lf 7047094345) (lf 1693419988130136120) (lf 119858445107246))) (node (node (node (lf 9740205152083120300038) (lf 15705350250) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 7852433429) (lf 3178821)) (node (lf 99516339658901) (lf 7852171315) (lf 53332555767837) (lf 3424633)) (node (lf 1286173) (lf 35738222026781) (lf 129758144315562) (lf 10469998620)) (node (lf 1384611) (lf 12175328511995280900106) (lf 3326211) (lf 15369420854))) (node (node (node (lf 42332338626571) (lf 1015928) (lf 42332338626571) (lf 42332338626571)) (lf 26941189316623) (lf 1540279456911376406) (lf 3359063)) (node (lf 87421443301511) (lf 30239992635415) (lf 106994141370980030466244642) (lf 10939924496)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 1941681) (lf 10604183582)) (node (lf 100617059377319) (lf 14832738507) (lf 3522841) (lf 12483231802))) (node (node (lf 9731956871) (lf 1450033) (lf 53332287348761) (lf 3490145)) (node (lf 48932092846103) (lf 66524816023607) (lf 7047274567) (lf 10939990040)) (node (lf 35736342749209) (lf 56630687899719) (lf 134156727894194) (lf 1335392)) (node (lf 7046766631) (lf 1712333) (lf 3162407) (lf 15435874371)))) (node (node (node (node (lf 4765048839) (lf 14630715482) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 133055538430163) (lf 3359035)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 120960977617050) (lf 3342703)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 1049465172316979368) (lf 102265050841116)) (node (lf 1335331) (lf 7047028745) (lf 68726792364093) (lf 126455514972206))) (node (node (node (lf 110511187435657) (lf 1876088) (lf 110511187435657) (lf 110511187435657)) (lf 4094009357) (lf 14295916693) (lf 3293509)) (node (lf 17044108140563) (lf 7852236853) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 68726792233005) (lf 100066161770526)) (node (lf 1482921) (lf 15772377291) (lf 3547567) (lf 12214796342))) (node (node (lf 112710479126669) (lf 3154468879) (lf 119311441649815) (lf 3539287)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 1089999767986790562) (lf 9664225296)) (node (lf 88521357582479) (lf 581699) (lf 15638077617) (lf 12214255651)) (node (lf 127005875314855) (lf 14027415751) (lf 3359007) (lf 14630469696))) (node (node (lf 96217938911367) (lf 35737416605713) (lf 66526426865689) (lf 3228003)) (node (lf 84628054252200188107194376) (lf 35737953443865) (lf 6913024039) (lf 10201071640)) (node (lf 53330676293663) (lf 13490512007) (lf 2007157) (lf 15704809578)) (node (lf 7046897705) (lf 1712273) (lf 3326251) (lf 1015875)))) (node (node (node (node (lf 10134610055) (lf 15435874400) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 6241820755) (lf 3522875)) (node (lf 3422740499) (lf 133603213615283) (lf 53332555817045) (lf 3424627)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 59930565173323) (lf 119857237147676)) (node (lf 811043) (lf 13490512009) (lf 1711436585126035516) (lf 11677958190))) (node (node (node (lf 2885787659) (lf 133056342933606) (lf 2885787659) (lf 2885787659)) (lf 15906218155) (lf 16443416725) (lf 3342663)) (node (lf 47832447000599) (lf 12148170901) (lf 121510263619740) (lf 3416479)) (node (lf 86322065875085) (lf 68723570810909) (lf 15906480301) (lf 117658348077086)) (node (lf 1876149) (lf 7315497035) (lf 3457297) (lf 117660227125306))) (node (node (lf 17043571204107) (lf 97318524510351) (lf 118761685926038) (lf 3490139)) (node (lf 118209782210711) (lf 828762948696850582) (lf 958565) (lf 15369109520)) (node (lf 87971601793166) (lf 630857) (lf 64329148424243) (lf 524323)) (node (lf 127005338427527) (lf 13960298694) (lf 3490079) (lf 15435874368))) (node (node (lf 783713206245908614) (lf 11879702701) (lf 119311441764505) (lf 3211625)) (node (lf 7969822186296669536392) (lf 94298575369917379513745432) (lf 127008828350631) (lf 10201333784)) (node (lf 53328528777233) (lf 15503777927) (lf 68727597867061) (lf 1335416)) (node (lf 11342766217) (lf 63228026216531) (lf 3162419) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa428c41108b5 0xe641f148538742 0x1b1c2eb485587ce 0x53442bc6230baf) (w 0x216e23d870290b3 0xd4242ec6c70c45 0x45c0a6485f90ae 0x1d3c3e7817710c3)) (q (w 0x16dc3154863902e 0x207a432c3530c57 0x18a242dc84110b6 0x219e2ef83530b6a) (w 0x189c434c6b10d5d 0x21b61a9858d10d7 0x1402437c1170f85 0x12041b5487189a2))) (q (q (w 0x17e636385f890e7 0x1abc43ac6b10cd5 0x163c43cc4c910ef 0x21f60bb84c890f7) (w 0x1aaa43fc5d70ccd 0x1b1c33348818d8e 0x185e36386169107 0x221e18a88858cce)) (q (w 0x6b431b86650bd5 0xd4a445c3611113 0x1822446c58f10d6 0xedc24a48819102) (w 0x224617282dc911f 0x214a449c01f07c9 0x225e1f28895879a 0xfc61f883f506d5)))) (q (q (q (w 0xe0a44cc5b50d65 0x178244dc3e710aa 0x45c0a785e18b6e 0x227e105852c913b) (w 0xb72450c21f04d9 0x76c17048a38542 0xdb41f348a581aa 0x22a60658860914f)) (q (w 0x118a455c0b505b9 0x45c0a748ad81ae 0xf9a458c177115f 0x5cc36e4897912e) (w 0x62c38e48b382ee 0x11ec3fc86fb094a 0x59426484c708da 0x22de0d28004916b))) (q (q (w 0x178c2ffc6b70bfd 0x58a45cc1ad052e 0xbbc16848bb81be 0x117c21d856c917b) (w 0x13f428b48bf881a 0xcc41a648c1873a 0x231616285869187 0x542463c3ef06d5)) (q (w 0xa8a464c1710176 0x185c31148cb8576 0x22562188894919b 0xd8433186a90c65) (w 0x77428144b7896e 0x198e42b81508c67 0x1afc33448cf86a2 0x1f40af48d18d7a))))) (q (q (q (q (w 0x23563b3800491a7 0x1aea46bc07d0f09 0xc1407c48d98b72 0x2376338866e91b7) (w 0x238626388df8c52 0xb542d9c5b30c19 0x238e43f84c68c1b 0x239635e86bf0c49)) (q (w 0x1b1c32c48e786a2 0x1872475c66711d3 0x1afc30c48ed8b6a 0x197a477c5d90c33) (w 0x1d7400248ed91da 0x1dae3b580048ebb 0x1aea478c75d024a 0x23841a848f391d2))) (q (q (w 0x23de3c1800491eb 0x123b0c7610009 0x1a542f4476f8ede 0x23e605581ad0b8a) (w 0x21ca47dc37b07bd 0x237c1a8487388fe 0x23fe03e879091fb 0x163a480c6c70c11)) (q (w 0x34c46a48999132 0x2416435858e9207 0xb54483c9010c45 0x242e14483129213) (w 0xb54486c5b50c1d 0x1ac4329490f8bbe 0x113c489c5db1223 0x245e363864e922b)))) (q (q (q (w 0x16cc2ed49198d56 0x1d663ac80049237 0x19522fdc5b70bf5 0xbbc40348999132) (w 0xb8a48ec7d50f4e 0x11b43db491f83ba 0x199a490c7ab0f4e 0x1afc35e4923922e)) (q (w 0x16d62da85de924b 0x20922efc85d0c9d 0x1eac493c7d905de 0x24ae03e82689253) (w 0x17a414c85ab0c05 0x1ffc3b381c08b57 0x24b631783608ecf 0x1e0e41d87830381))) (q (q (w 0x17b2497c5470a21 0x22222d8c1ad0b62 0x113a2f6c3610566 0x139c2b748898c9e) (w 0xb8a499c4e11263 0x99249ac1a1034a 0x87c2974937843e 0x24ee03e81629273)) (q (w 0x196a49ec4d10a59 0x2506328893f8d7e 0x141a4a1c3ff0919 0xf924a2c1d30a2a) (w 0x774283494780fe 0x252e0ee826c9293 0x20fc4a6c3ff1021 0xcc4197872e929f)))))) (q (q (q (q (q (w 0x1f24197872692a3 0x1cac19787cc92a7 0x1c4c19e879e92ab 0x2566433815092af) (w 0x124adc7550009 0x139c2b64935926a 0x14fc2ad495d89c2 0x6840f2453f87de)) (q (w 0x1e34236879c83cb 0x25862a2882092bf 0x12ac40549638f22 0xea24b2c721104e) (w 0x1a121d4c3f30a26 0xdfc1f246858d8e 0x25a613a835292cf 0x186c34fc6b10d3d))) (q (q (w 0x25b61e683b892d7 0x5724b7c6c70d35 0x25ce06989718316 0x16744bac8e5069d) (w 0x1a7435f860a92ef 0x1a6e46c869a92f3 0xf9246cc0dd0009 0x13942a0497b87d2)) (q (w 0xaec16183208a83 0x25fe49286ac92fb 0xc4a4c0c623069d 0x26161a78983919a) (w 0x178c4c3c6b70b41 0x16324c4c1ad0002 0x15ec2c7498b8a16 0x263e23d858e931b)))) (q (q (q (w 0x1a724c8c5790e9d 0xe9c01c469d8d7e 0x211c17787e08073 0x26464c88750874f) (w 0x16862d185a10001 0x122d1c3990705 0x9c1f2499381b6 0x265e2bc8564932b)) (q (w 0x266616a88810b21 0x9b4135823b044d 0x12fe21984be9337 0x266c0d081a304d9) (w 0xbb417787089337 0x267e4668314933b 0x8463e782110f39 0x26863c282ef0f11))) (q (q (w 0x494002807b0441 0x26961f9836a9347 0x16722dbc5b70c3d 0xbcc4c7461f8af2) (w 0x69c27084d4931f 0x269e30b86ba89ab 0x1f624d4c07902c1 0xedc1f349ab867a)) (q (w 0x26be1778352935b 0x9b24d8c8770b21 0x9a24d9c1c30416 0xbbc39d49b5843e) (w 0xd3c48382d2936f 0x8f412082689373 0x26f60fd82689377 0xf924dfc2910625))))) (q (q (q (q (w 0x33c00249c187e6 0x192635b86489387 0x1adc32049c58c5e 0x1e403e895a8c83) (w 0x27262858504938f 0xb724e5c1c305a9 0xbcc3f249cd8512 0x27461ba8500939f)) (q (w 0x274e03c802502c5 0x58a4eac37308c5 0x104424d49d78926 0x276e1bd83e693b3) (w 0x11924eec3370e31 0xdaa4efc0250052 0x1f41f149e18872 0x27961b983de93c7))) (q (q (w 0xdaa4f3c0790ec1 0x225423149e98762 0x27ae1be8464912b 0xf9a4f6c1b5060d) (w 0x11cc2c749ef80f2 0xf9a4f9c57913e3 0x7f40f249f580fa 0x124fbc2e305ba)) (q (w 0x1aec2cf46ef8dde 0x261c31745b98b72 0x2622317c3610002 0x124c3c28b051e) (w 0xa8417141af835e 0x27e615083269313 0x27ee3fc810d0e39 0x1312269c4e109a5)))) (q (q (q (w 0x21cc45648fd91fa 0x27f61db83de915b 0x27fe3c280630da5 0x11322d5c5ab0359) (w 0x21fc2624a019226 0xf3c24b4a03829a 0x2f40a64a058936 0x28261508574940f)) (q (w 0x1762505c4ff09a9 0xbf407a4a0d8d7e 0xe6428342fd805a 0x23bc18a43a38746) (w 0xb4c48d8150941f 0x284e19e834e9423 0xc82482c905069d 0x16e432c4a15824e))) (q (q (w 0x15dc2c545b98916 0x285e280856d0a16 0x7600e839f0075 0x113c01dc9230991) (w 0x2836506865a873f 0x286608b848f10c2 0xd2e262834b0b1d 0x53c50dc87f0991)) (q (w 0x287e084814c943b 0x12510c37b08c9 0x128c2474a2380f2 0x26f64de826c944b) (w 0xd2e2bc834b0b39 0x1234513c8eb0989 0x158433886a09453 0x18843214a2b8cbe))))))) (q (q (q (q (q (q (w 0x28b600083af0b5e 0x582517c2a10f0d 0x270c0398a31831e 0x28d6150856e9467) (w 0x70251bc12302bd 0x15c251cc5850a7a 0x243432a4a3b8512 0x28ee2bb8a3a921b)) (q (w 0x28f63c383290645 0xb4a51fc28905a5 0x290e0a68a419236 0x21d632988750989) (w 0x19c430784f905ad 0x542522c0cb0cde 0x532523c44d1226 0x24540a64a1b9436))) (q (q (w 0x140a524c0cb122b 0x29360eb8a4b8a2a 0x199c52286c71111 0x29160c387889113) (w 0x293e0ea830505c1 0x222606588890989 0x1bc231cc63906c1 0xb94076816501fa)) (q (w 0x19442c784c5089e 0x1af435f86ad0cd2 0x10fc3cf84a30b32 0x163a076c5770876) (w 0x7645254a519342 0x6d451c4a4b8382 0x13442b685851496 0x292e06c86f09473)))) (q (q (q (w 0xb4c26288830c11 0x220e472859e8c13 0x1662529c8b70ae1 0x61c1cf4a5591a2) (w 0x5940ae4a57817e 0x1956338865494b3 0x131a52dc0b5089d 0x257c3c84a5d910a)) (q (w 0x29863158a1294bf 0x18b43084a638ce6 0x116c013845e8c23 0xdb41f483de94cb) (w 0xf8c01183de94cf 0x29ae00f83e694d3 0x29a2536c9eb06fa 0x3b2537c95b0a9a))) (q (q (w 0x19442c584ef14b6 0x166435e86bf0d5a 0x1e7c3ce85770946 0x1e3452f87970f22) (w 0x14942b6843b14ca 0x256c299878f14de 0x19c4361859e81db 0xcdc18946bd8cde)) (q (w 0x297e1db8a6e94b7 0x13c445e40ed81da 0x13bc2274a6f8b22 0x29ce43a844e94e3) (w 0x1253ac37b08b5 0x1e543aa80ed1472 0x1b44039873481db 0xf7c53483829473))))) (q (q (q (q (w 0x29e629d836a94ef 0x1c4a076c79501da 0xca40818131028a 0x153453b413182ca) (w 0x1e5429d836b081a 0x5d439a4a7b81da 0x1403780790da2 0x1314224836d07ca)) (q (w 0x199c328895f0a9a 0x196432d86c70d7e 0x1e343cf84a30916 0xeac1e8836b081a) (w 0xfe43ca875514f6 0x53232dc79101da 0x103c53c4a7b8196 0x3b43ca865b0f1e))) (q (q (w 0x18dc33286a481db 0xb8232dc3610b06 0x24442264a798406 0x9c1714a7d8cd6) (w 0x2a060eb850294ff 0xf92541c37f0a11 0xdfc2848a858042 0x1d542a684d1000a)) (q (w 0xeac53b40ed81da 0x130c2458a8787d2 0x1b1c35886670cba 0x123a327c64f0ca6) (w 0x36424346c7822e 0xd82544c45b08ca 0xb042c346378c6e 0x162a545c56d0aea)))) (q (q (q (w 0x62451c4a8d90ee 0x29a40024a3982ee 0xdac3aa83b307de 0x1ac0024a8f8f2a) (w 0x1cd436888d902c2 0x1d540b281770312 0x27164e2836091b3 0x196232fc6710cbd)) (q (w 0x32c169465990ba 0x2a4602c814690bb 0x268416984470b21 0x7c4ad44478f0a) (w 0x4840ae815f1527 0x22260bb8888952b 0x295c29483e914ed 0x62c0a086f10646))) (q (q (w 0x222439a8121152a 0x1e343cb82a10f0a 0x221418941418512 0x295e0bb8117098a) (w 0xfa418888850985 0x2a562978a770416 0x1d544e18a2302c1 0x2fc0c38a729387)) (q (w 0x1bc40c589c29447 0x29ce3c28a231387 0x271c0b0813d02c5 0x1cd4539813d9326) (w 0x5043c3833114ae 0x1e342448755097a 0x5063c884a30512 0xa843c3833114ad)))))) (q (q (q (q (q (w 0x128c14488890f0a 0x295e53184c49113 0x2c4368871302fe 0x268451186f11466) (w 0x1e243c687550f0a 0x58c09c812a9447 0xa844c989c702c2 0x1d540a084411446)) (q (w 0x128c2448a8f06ce 0x257c3c488890e6a 0x15c43ce856d0f22 0x182209cc7970f1a) (w 0x26844e180bf030e 0x12f409e87890f0a 0x1e44144878d0eaa 0xa840868786827b))) (q (q (w 0x183c2ea8447026a 0x19cc338862d0d66 0x60426284ef0cde 0x128c144871312ae) (w 0x13bc4d841418f12 0x1bc417d8187098a 0x110405481410162 0x222439a8139027a)) (q (w 0x1e44251895f0f12 0x1e5c3ce8a8f06ce 0x1e7c2b8878d0912 0x2894098859c8273) (w 0x19ac32e86c1098a 0x62c09541318946 0x271c4c980fd02c6 0xbec50487350de2)))) (q (q (q (w 0xb943c489a11112 0x4c435886af0b1e 0x1d542b4852b0756 0x130a09ec5770912) (w 0x128c3358131150e 0xb7405a8a708283 0x162c2c782e51342 0x50435886530d5e)) (q (w 0x1e7c3c8895f027a 0x4e42bb843f087a 0x1e5c3ce8a8f01da 0x268453741398f1a) (w 0x58a09ec7890f0a 0x111e0818141938e 0x3443c383310626 0x183c30e813d0542))) (q (q (w 0x131433786710d66 0x1cd451986d10312 0x121425187891112 0x1e5c3ce87550f22) (w 0x1e7c14484670f1a 0x2a3c09c843b0ae2 0x1d5453280048273 0x4f41988a2e890b)) (q (w 0x18a4359860f069e 0x61c262866f0ce2 0x21cc378878905f6 0x15c4144848508ce) (w 0x1e7454783670f2a 0x4e43c884a30f2e 0x268417d8a4a827b 0x10ec24244bd8f12))))) (q (q (q (q (w 0x1e7c09c8a8f027a 0x4f6435834e8273 0x2a543c345698b22 0x14bc24d8957063a) (w 0x223c1db849d0972 0xa243c8895f0f12 0x1e3c54780ed0ae2 0x10f444746098272)) (q (w 0x4e43c78a8f0c12 0x223c21c84848c13 0x2a3c09c878f0c12 0x18261d9836a8273) (w 0x1abc50b837f0009 0x1d544af81310d62 0x29d43ce856d0aee 0x10f43cf83b70f1e))) (q (q (w 0xeac2b6843b087e 0x4e407684d10a56 0x269c2ce41318f22 0x1e540988608887f) (w 0x3b409c84d10a56 0x4e60d384d28263 0x78a153c1a5054d 0x6840f441e38342)) (q (w 0x134e0d384d683d3 0x882152c1a50549 0x68c11142218346 0x89e0d182268447) (w 0x79a112c1a30449 0x138c46041e78342 0xa8e0d282a289af 0x161a304c4e71189)))) (q (q (q (w 0x138c28b458789ce 0x6960d288ca8a2f 0x144210ac19b0429 0x137c2c1451189b6) (w 0xebe1ac83ae8b07 0x160210bc19b042d 0x67414c458189be 0xa5e0ce82968533)) (q (w 0x14e214ac19d0529 0xd6c204453989ba 0x101e1ad84068813 0xdc20e6c1990399) (w 0x67c266437186ae 0x67e0cf84ce899b 0xea2267c4db125d 0x35452743a986ea))) (q (q (w 0x19be3bf80048ca7 0x268a357c19d1171 0xd6451647558346 0x6c60d880048eff) (w 0x22d6c5ad0001 0x169400045af8b5e 0x169e2d380008b4b 0x6b2000c5a90001)) (q (w 0x17940d645a98bc6 0x17962f381ac8bc7 0x6b22f3c5e90359 0x18c41b041ad8bd6) (w 0xd8631a83608bd3 0xf2a2f5c6470795 0x1a4c2a443cb8c8a 0x18d634885488c63)))))))) (q (q (q (q (q (q (q (w 0x1522322c6970a91 0x1afc2e945498d1e 0xf2e35f83ca8ba7 0x16fa2e5c6b10b95) (w 0x1a642f545bf8d32 0x173633885cc8bd7 0x173a2e0c62d0b81 0x18b42ea45cf8c5a)) (q (w 0x18b635b86748bab 0x17ba31dc6b70c75 0x1adc2a445ef8d6e 0x180635c86008a93) (w 0x178a2d2c6b90b49 0x1ae42f445e38d72 0x191e35486768bd3 0x17922d3c6a90b4d))) (q (q (w 0x1a5400045e58d52 0x179e34a85e68003 0x192a1b0c69506c1 0x19942d6464b8cca) (w 0x18de33286368b5b 0x17da2e3c6210b8d 0x188430345f78c42 0x16be31085ae8c0f)) (q (w 0x120d0c1a10009 0x69c00241b38366 0x65e0cb8004834f 0x120d1c1a30009) (w 0x1ccc00246218ec6 0x19c63b980048ccb 0x1233ac77b0009 0x1ddc00246778e22)))) (q (q (q (w 0x1636780048d1f 0x1332001c0030381 0xd740cf41c186ba 0x70626c81c0833f) (w 0x134a0cfc4d9033d 0x80426b44cd89c2 0xb7e16f878489a7 0xa8a26bc36d07bd)) (q (w 0xa40d0469183c2 0x1a562a187988d27 0x166a34bc10d14b5 0x841714699934e) (w 0x1ac600188b68d53 0x222a35bc32f069d 0x89235cc50d0a1e 0x1afe1938321047a))) (q (q (w 0x1132302c5ad0c09 0x29da367c58f1232 0x150c3cb47118762 0x1d8e30882d28e67) (w 0x1dce2b784350ae9 0xf7a3bbc14f0e69 0x2834248477b8772 0x22e619d85b09113)) (q (w 0x23062cf88f3091d 0x2882462c0db034d 0x16bc33d48cb87f2 0x24be1fc857091e7) (w 0x264e28581c30a0d 0x22424d1c05d029d 0x7844ad48918512 0x270e070895a9363))))) (q (q (q (q (w 0x288e19881250f0d 0x28b6509834f0e26 0x1b3a519c62b069d 0x283424646cf817e) (w 0x158428f85989497 0xd3a28fc9250916 0x239c2ce4a4f90ae 0x296e05f844c91cf)) (q (w 0x22aa531c0210341 0xbcc36748ab8512 0x1a0631b86808d9f 0x11cc05e816d148d) (w 0x29c605e844c94df 0x1a2e29c86370d15 0x19fc2884a738472 0x702547c5e3150f))) (q (q (w 0x13d42b048f391e6 0x126254bc449152b 0x1ac0b04a99876e 0x2a76534895a9537) (w 0x5b45034a9f8926 0x2a8e4b3895a9543 0x158a552c3bf0efd 0x24942cd4aa78512)) (q (w 0x2aae08184989553 0x117a556c10314f5 0x1a7c32e4aaf87f2 0x28ae515848a9563) (w 0x23f2559c02308c9 0x27142034ab58302 0x271609c856c880f 0x122a55bc1f70a21)))) (q (q (q (w 0x13441fc852b0756 0x61c1a74ab98262 0x2af649285989577 0x14e255fc41708b5) (w 0x2b062cc859d0472 0x1402344c6890a71 0x1e7a561c3790a26 0x2b0a1a5c7890696)) (q (w 0x2b160768ac389a2 0x2a2a46cc8d90f11 0x13442954ac789a2 0x113c05084089593) (w 0x103c09840a18892 0x163a565c79506d6 0x19fc55bc58b156e 0x1ac4ad467f8bd2))) (q (q (w 0x132c2804acd82be 0xed42954acf8ac2 0xf4c0474ad18a76 0x1216208848495a7) (w 0x2b0455bc35f156d 0x2b5646884c49583 0x237c2624ad78b3a 0x4c256dc34f15b3)) (q (w 0x2b1e3ca8ac706ca 0x162c28589b10a0d 0x2b7e2f881cc95bb 0x2b86284839d0a05) (w 0x2ad253eca7d0989 0xb242c34ae3865e 0x2b961c084628593 0xc9c19182bd0549)))))) (q (q (q (q (q (w 0x238e471814c95cf 0x2ba63c282f305a5 0x242a575c0d712b5 0x2bb624b85710206) (w 0xdaa577c2a105b5 0x85225dc4bb0972 0x2b32578c5e50be6 0x78a566c123031a)) (q (w 0x2bce28185010052 0xb8c17082bb054d 0xd445118956854f 0x2bd629d852a9447) (w 0x214e21c83d510a5 0xd3a57bc4150929 0xcc41a84af98662 0x2bf6152831e95f7))) (q (q (w 0x23f2080c0350201 0x23ac2474aff8662 0x2c0e0c38afe9603 0x28ca582c8df0991) (w 0x2ec0a64a338652 0x2c261ea836a960f 0xc82555c49d1555 0x1540464b0b8542)) (q (w 0x2c36209856c811b 0x2c3e0cf862d0b51 0x57a26bc3ab09ad 0x122a588c073031a) (w 0x245c474844909ae 0x2c4e51c878889af 0x29da58ac37b0a01 0x223a58bc3df0736)))) (q (q (q (w 0x271c3bb4b198862 0xd7c1b8477780ba 0x2742d7877f0c7e 0x123400a804906bf) (w 0x1dfe22684490916 0x9ee13d85e30bf9 0x17f61be889308c5 0x1fa449c06f12b5)) (q (w 0xeac1f3801f138e 0x116c23183f90916 0x2c6c1eb852a9637 0xfa4263866711d2) (w 0x19a42998abc9637 0x2af61f484c71636 0x19064968641075d 0xd7a589cb1307c9))) (q (q (w 0x124224844d002a 0x10f421a888e86bf 0x296e2378a5a886b 0x256a58dc5fd12b5) (w 0x28e45514b1d86fe 0x288e511879e963f 0x1192590c4bb0931 0x2c8e24583f91526)) (q (w 0x2914262866711d2 0xeac1d988730de2 0x1e541bd88fb07ca 0x541b84b2588ce) (w 0x1dfa00ac44d0892 0x15e4560477f87fe 0x2af62bc8abc9583 0x2a5e48b896f152d))))) (q (q (q (q (w 0x2c6a58cc4391631 0x2bac3784b25964a 0x2c9e233847b08c6 0x1a1c53a84671581) (w 0x15842a483f90cfa 0x132c4b7892510d2 0x2c5433386690cd6 0x2c941f48553098e)) (q (w 0x15e446c851909d2 0x27342b145498f3e 0x13ac17284bd1342 0x25bc434858b0b1e) (w 0x12f626286670cd6 0x2af2343c3b315e9 0x12f42338b1b07ee 0x15e42a4879709aa))) (q (q (w 0x1e443c788d90f3e 0x29d225ec79d0f36 0xfcc1b5840b1632 0xedc3ca88fb07de) (w 0x297c2954549897a 0xedc2a484d511b3 0x2c7c3c444bd897a 0x135c33384c50a93)) (q (w 0x2a7c24c49cd87fe 0x167252fc3b7111e 0x255c56b48d191a2 0x1e7c2bc87891472) (w 0xf8c1ba8a5f0976 0x27343c783b707be 0x27363c6879b0f2a 0x40c2248777114d)))) (q (q (q (w 0xedc447849907f2 0xbbc2018294957b 0x158c30083310672 0x18d42ce858f0ac2) (w 0x1e2429585790996 0x1e3c1db854d0f3e 0x25bc49288690efe 0x19a4335891711d2)) (q (w 0x27341f484c30cce 0x1e6c3a9878b09d2 0xd2a14ac78d0a32 0xd2e33386ab0d76) (w 0xffc3cf8579152e 0xedc46c44038f2e 0xa5426a84030f1e 0x1e4425e878d12be))) (q (q (w 0x256a14ac79d0f36 0xdec1f284038042 0x1e7c4ab861e897b 0x12f2300c7950976) (w 0xdec58a85090aa6 0x154c1b68ace91b3 0x25bc26b85790892 0xffc1a5879f122e)) (q (w 0x21de43b84c4939b 0xf942858a390b16 0x23c424b4a978a02 0x1674300833112ae) (w 0x2c7c2628669124a 0xdfc1ba844907f2 0x245c2bc8a9706da 0x1e3c1a5879f0f12))))))) (q (q (q (q (q (q (w 0xd24511434b939a 0x62424c859d0b1e 0x1b44300857907ae 0xfcc3cf87890a02) (w 0x2494434855307ee 0x19cc334866b0c56 0x1e3c1a583e90986 0x23643c6895f139a)) (q (w 0xa54266879d0f22 0xa543cc87330f36 0xd2e2af82d2852b 0x135a300c0cb02a1) (w 0xaac35748d987fe 0x255e1d583e291e3 0x78a4e6c3730261 0x1a942c04a238042))) (q (q (w 0xf3c4f04a978c6e 0xedc536895a879f 0x15dc5284ac18822 0x22f44c9859094a3) (w 0xa2415087851342 0x2b744d049938f12 0x2b3e2b885770b1e 0x166415b8427152d)) (q (w 0x273422d4a978b3e 0x4c422983de939b 0x10c40984add8766 0x2c7e1d983de95eb) (w 0xfbc4d24b2587de 0xdac1f78b1a934b 0x27364e6840d0f2a 0x13124f2c3f313c9)))) (q (q (q (w 0xdb433383e51472 0x1e34327844909ae 0x19ca327c78f0f12 0x84284486590ca) (w 0xee447d4b2992b6 0x19a40ba84c49657 0x224c49f87350da2 0x28841fc848b138e)) (q (w 0xeac1d88aeb0f1e 0x1e541bd88fb112e 0x1e64399836708ce 0xd8c1b38add090e) (w 0x1e3a56ec2950f22 0x2b045628ac31572 0x10445498a209573 0xdec1f28ab91656))) (q (q (w 0xdac20681309527 0xeac5914ab98f2a 0xd941cd889707be 0x1e54560878f1572) (w 0x23a454987970d2a 0x1bc452284c50cce 0x1e443ca8add10e6 0x2ba2522c467052a)) (q (w 0xa2451080b51386 0x18442b685710272 0x19cc378840d0876 0x130c439836b1572) (w 0x29141f483ef07e6 0x1e7414a87910f2a 0xd9c24149c388ce 0x14cc2ad4a4586c6))))) (q (q (q (q (w 0x2bec198826f0b3e 0xdfc45b4a938f0e 0x2b06244877b1573 0x125c08187771545) (w 0x15c45638ac10f1e 0x2a8e21d84390862 0xe6c2838403112d 0x1e5455184830a26)) (q (w 0x17844e18a45052a 0x119c3c884c50ce6 0x2bec51e83508807 0x14a42ad826f0f12) (w 0xd941d28a8b0a4a 0x123c1fc81030262 0x1e541db878f09ae 0xeac47484670f3e))) (q (q (w 0x100c3cb8b170d2a 0x131433986670c56 0x1e3423382950f22 0x15243c844039386) (w 0x2a8e57a8482947b 0x2712560c39b1625 0x120c551843b0862 0x1e442018a3d1582)) (q (w 0xc42201c9c3052a 0x2716198859f0a3a 0x27143c38ab91325 0x4e42b882890f12) (w 0x16dc49288690ada 0x10ec21887990c22 0x2a8c33986690cd6 0xfa41f984c30906)))) (q (q (q (w 0x1e4423389c30806 0x100e3cf879d052a 0x29d458d840d1349 0xfcc58d49c38f2a) (w 0x270c3cb8695139a 0x2c7459483e49387 0x193a51ec4d1139b 0x257c51e8a77076e)) (q (w 0xb7a327c13107f2 0x1fc17280cb0042 0x15ac4e385910e6a 0xd7c29583e709de) (w 0x122c1b680b50756 0x21a42468449089a 0x19ac3c7891711d2 0xfbc2618acb0cce))) (q (q (w 0xfe432783e907ee 0x1e2c28c813101da 0x3b64af878d0ea6 0xa244c989c50f0d) (w 0x1e7c3cc8789159e 0x249433985b70c22 0x131433588690cd2 0x15c41718a508263)) (q (w 0xd7e05a82df916e 0x22f43c38a090f09 0x13fc2ba8289138a 0x113c3c4835f0386) (w 0x1e64098836d06fe 0x19cc2db86110f3e 0x19a44928667122e 0x4c6262866b10d2)))))) (q (q (q (q (q (w 0x1e3c20789e91539 0x199c09883f909ae 0x1e342a48795098a 0x1e6439980ed12be) (w 0xeac1f3413181da 0x271451d859c8a93 0x2682327c7870662 0x15c42bb858f1362)) (q (w 0x150c3cb864f1326 0x8403f464f8f12 0x122c1d583e7138e 0x193c1fc840f0f1e) (w 0x193e2a187970a0e 0x22f44e28a2f0f09 0x70c27f87730512 0x113c22483f906be))) (q (q (w 0x154c327836d06fe 0xfbc1b583f70f12 0x19cc2db86110f2a 0x19a449288e9122e) (w 0x150c3cb866b10d2 0x4c41f484c30cce 0x1e343cf80ed0f32 0x144c4e840ed92be)) (q (w 0x27e43c2413189a2 0x54445780cb0f0e 0xd7c4e3873486bf 0xfe40818a8b0a52) (w 0xedc3c784d7091e 0xf941ef805d0756 0xb721afc8e90f2a 0x135e15085710c12)))) (q (q (q (w 0x2a4c26b81e905bd 0x113c22480b507f2 0xd7c1b6839d06ee 0xfcc1b2879f0262) (w 0x256a098c789122e 0xdd41d485070036 0x1e642a187970a26 0x178449288690262)) (q (w 0x199c334866b0c56 0x257c3c684c50ce6 0x256a098c9c301da 0x1e2451c83e506ee) (w 0x270c07683f30262 0x1e7414a87910806 0x245c474877e81db 0x1322098c4c50cce))) (q (q (w 0xfa443c41e988da 0xdec59342958b16 0xd7e1b6897a85bf 0x2af21d4c37f07cd) (w 0x19cc33385e1122e 0x297c1f487910992 0x882201c0ed093a 0x135e29585310a7a)) (q (w 0x102c3c6895f0805 0x223c1f783f306d6 0x1e3c24e879514be 0x193e3c880ed0946) (w 0x1e7425e85790529 0xdec58a85090a16 0x1e643cf87910e66 0xb7c3ce42958f1a))))) (q (q (q (q (w 0x1e443c682950e66 0xe3c33f42958f32 0x199c35584c90b16 0x142c58e850085bf) (w 0xfa44e644bd8b16 0x12f435988dd0992 0x13343ce87910af2 0x1ccc3cd879f0c9e)) (q (w 0x257c3cf864f0f32 0x193c26682950886 0xa563cf879b0f22 0x12f619882911371) (w 0x7c05a897b1435 0x1cd44ad837d13d6 0x119c24b81030246 0x1c4c24e84850822))) (q (q (w 0x128c3c78295096a 0x12163c880ed0f3e 0x141a327c1e11505 0x141a33fc1e106fe) (w 0xdfc1f98513150a 0xec4207895b06d6 0x1cce3ca8499092e 0xb7c2bb859515d9)) (q (w 0x17642eb86190f3a 0x1e4c1f28a9f0eee 0x1e1c08184e90f16 0x1ccc4ad837f024a) (w 0x1c4c14a84ad0962 0x1e7c251878f096a 0xb7e076849d0f22 0x180c18982ab052d)))) (q (q (q (w 0x1e240008331145a 0x17842db814f00be 0x19cc06580c30c56 0xfdc2648a1b0da2) (w 0x1cd400382df07d2 0x494091878712b6 0x1d4c3c587330206 0xa54242878d0aba)) (q (w 0x128c3c784b50e26 0x3b424e87910f3e 0x1e5c2018694852b 0x1e3c242878d052a) (w 0x3b43c8879f0946 0xa563c8848512be 0x14b216fc431082d 0x2a3426444038442))) (q (q (w 0x1a560fd81e2890b 0x5dc3688acd0e69 0x12d438987890312 0x1e7c251878f052a) (w 0x1132076c79101da 0xffc224429587fe 0x1cce2bc89048da3 0x1cd61ef836d0da1)) (q (w 0x11423a9c8b70641 0xc523bbc48b1282 0x2ec508477f91da 0x12d40bf8ad68f0f) (w 0x1e4e56a85988f23 0x6823cac0d102c1 0x77c09c4797804a 0x239a3ccc21f04d6))))))))) (q (q (q (q (q (q (q (q (w 0xdf4231479d8af2 0xdf449088fc8f3f 0x12d426383e907ca 0x18a446e87ab0f72) (w 0x2484262487986a2 0x131c1f483e506fa 0x239e3d587b9096a 0x23b619483230f41)) (q (w 0x23f44adc4a30f71 0x2bfa4afc3230652 0x219426449938946 0x26c47c49a185f6) (w 0x8cc07884290566 0x4dc09a848d03e2 0x1754474834f06a2 0xcbc33986670c56))) (q (q (w 0xf1421485ec81e3 0x4dc09a81f10466 0xace06787588467 0x1ac3ac43c582c2) (w 0x1cdc37983c50853 0x6240bb81870da6 0x2bec47643c582ca 0x9d43d145ed86a2)) (q (w 0x128c24c87a891db 0x12d452b48f9893a 0x26e62b887b49363 0x270e19e84b511f9) (w 0x1eda4e2c0790eb1 0x18ac50989cd85f6 0x1e8c25a84c50ce6 0x63c0c686f30e2a)))) (q (q (q (w 0x27a610f832693a3 0x282625188e115f5 0x9a413580250345 0x28b613788ed0f0a) (w 0xba517c4d10a61 0x7e41e085e90b76 0x1324262838f0842 0x11342c8858f01ea)) (q (w 0x245c43485cb11ba 0xd4c31186270c52 0x1eb43d287b705f6 0x1eac3d3846f030e) (w 0x1bcc06e8007016a 0x9aa017c759019e 0xbc3d141f9850a 0x24c00c8758805f))) (q (q (w 0x27140aa826f07ee 0x28e619b859e8b77 0xbe36985bb005d 0x16ee18a820b04d1) (w 0xdf42318431112d 0xfdc1f24a3b93d6 0x11bc4e887b8947b 0x5943d78a3b0f4e)) (q (w 0x1eac0b0818f0de6 0x11ec4e84a51938a 0x1bcc0b287b90f6e 0xbc52849d1831e) (w 0x28ea017c7590da6 0x55449089c50f5e 0xabc3574a518eb2 0x1674189827704f2))))) (q (q (q (q (w 0xffc3dc83311606 0x1e843798a290802 0x40c3d681210316 0x249433985b7005e) (w 0x295e52884c50cd2 0xae42d085c30155 0x28a420083fb0f22 0x175409b804d026a)) (q (w 0x1ee419e84c50ce6 0x295c38a819501d6 0x40c3ab87a50f4e 0x1d64003802f0102) (w 0x27143d78a3b14a2 0x1364ad875902aa 0x82c18a888511cd 0x9bc476878504d2))) (q (q (w 0x1e8438a832f10f2 0x1343d481270246 0xbc08189c50eb2 0x1c5457187a0809b) (w 0x5845168a37024e 0x123a055c9c5005e 0x23a405587a90a92 0x9c08184c50cce)) (q (w 0x1bcc06e87a708de 0x1340b08759019e 0x5564ad80ab938a 0x28dc38a84b50f71) (w 0x13405581550f52 0x1363d587a3138a 0x1e8a055c88315f5 0xacc37941558306)))) (q (q (q (w 0x1340b2816102aa 0x26e2017c9c5005e 0xf2a026c5770af2 0x12a41d6804f0a6e) (w 0x16841b085e70812 0x2b42e185c50c92 0xae4211809b0af2 0x3cc226858f0716)) (q (w 0x245c43482fd01ea 0x199c334866b0b9e 0x11bc264839f0ce6 0x1ee43db82fb12f6) (w 0x1e940408195025e 0x59405a87ad0eae 0x9c00387a302be 0x33c37980dd0f4e))) (q (q (w 0x13e4e2802f02c6 0x57c02789d10da5 0x1d643d589c5005e 0x13e2bc87b6805f) (w 0x2b6a040c3b70f51 0x1ec204dc47b05f6 0x15143d941558a8e 0xe2e1f48a6885fb)) (q (w 0xfdc53443ad898e 0x19cc2f0814f13fe 0xf2e0178737078a 0x11ec37980d70f3d) (w 0x132423387b71242 0x40c1e5838b078a 0xf141e583ac8717 0x16ba1e5c38b11f2)))))) (q (q (q (q (q (w 0x1c521fdc10f0226 0x45408387a91642 0x41e01787370f5e 0x126402e88550975) (w 0x2743d4871502a2 0x1cdc3d78111020a 0xfcc5344105805e 0xbd419c834e8803)) (q (w 0xd3c15a859c8847 0x9cc2d442b58672 0xbe43db479184e2 0xd441a9833b0b52) (w 0x41c2d082b50f22 0x178449281050802 0xeb433986690c56 0x1e141c588f90796))) (q (q (w 0xf143d687570f4a 0x267c57d4105800e 0x20447c41078662 0x4c12d40818946) (w 0xe2e2d0806702a2 0x45408885a90f0a 0xcec17c820b043e 0xd4c2f682b5091e)) (q (w 0x1784474892506a2 0x19a43d0862b0bf6 0x131c50486730cce 0x1cdc3d687570f4a) (w 0xf2e3db83c5005e 0x454088838b0b51 0xad4247833b05f2 0x23a4492835106a6)))) (q (q (q (w 0x19a431585fb0bc2 0x1d621c5c6730cce 0x100623389210bfa 0x82c1c5821f0f09) (w 0x1cdc3d687570f4a 0xcc43d0895f005e 0xfa420088fd098a 0xeac04087b70796)) (q (w 0x2061e283b70f52 0x16a42d08007116d 0xd3c2cf81f1046a 0x1e9419183270652) (w 0x249415a87ad0eae 0xe2e339862b0cd2 0x1e9c379887308bd 0x54405a80c90172))) (q (q (w 0x1e143c885a100ce 0x20415a838b043e 0x1eb43ab87a50f5e 0x19cc2f0862b0766) (w 0x4540818669124a 0x1e8424583f90222 0x23a41d58a25022e 0x1cdc1db87a90cce)) (q (w 0x2063dc87a3005e 0x131c26283e90801 0xe2e294826c8173 0xf2e08881150b59) (w 0x6b2200c4a515c5 0xc9a2f6c27104e6 0x21e619185fb857a 0x220e3d985430f61))))) (q (q (q (q (w 0x1582473c55107c9 0x1ec3ac48ed8af2 0x256e2a2878511f3 0x225c1ef83b70f66) (w 0xd943d784a30f52 0x257e3dc83a10736 0x1a5601082610d29 0x1a542ad852507bd)) (q (w 0xf943d885070a02 0x14961cd83a50742 0x1e144bdc1df0eb1 0x141c29287b30a8a) (w 0x14963d8839b074a 0x1b4c0ba80810989 0xf7c46b80750e6e 0xd9423387af112e))) (q (q (w 0x1ecc4af83a10736 0x14942a387850a86 0x256c1f245258f56 0xc3ac48d78f66) (w 0x257e0c387a292b7 0xc5234ac69507c9 0x271624b89b98206 0x274621d84310ad9)) (q (w 0x2e24ffc4a30261 0x1eac25183c50102 0xf7c3d487b90f46 0x9aa05cc8d713fa) (w 0xa1413448d780da 0x28de10f8322945b 0x1e82528c4d113a1 0x132449c8673113a)))) (q (q (q (w 0x1d436981750a9a 0x295e02e87ab07d2 0x1ee43d1810500fd 0x1cdc1f38a5707ee) (w 0x20443e41058f56 0x1ee43d181750946 0x4141f483f70da6 0x1cdc05c84670f56)) (q (w 0x2c644634105805e 0x231e3d780b90a4a 0x28061ff8a0110c1 0x41646381050f51) (w 0x142c3db85790b15 0x1ec43da84cd0a02 0x9aa463c7b30a86 0x9a227dc4fb0aae))) (q (q (w 0x25ec2834a5784fe 0x274447c84fb89f6 0x1ec42a28785118e 0x14941f7836b0a86) (w 0x19ac43487b90f5e 0x1b4c0ba83e90992 0x1ecc05c87ab07ee 0x27d247cc467020a)) (q (w 0x122447c87370772 0x1ecc1f785450f0a 0x13ea47cc0b9020a 0x13ee50b849507b2) (w 0x1e1427d88c70f71 0x132433588690a8a 0x1b4c017873702ea 0xfa43d5846707ee))))))) (q (q (q (q (q (q (w 0x10c447c87a90f6e 0x1ec429283ef06d6 0x214c08287b30a86 0x9b205cc7af0172) (w 0x130a082c9bd03ce 0xa413644fb8946 0x29a42ac826a90a7 0x2043ac80230052)) (q (w 0x128c3d183c5098a 0x29443da40818f72 0xdec3d384830da2 0x2043c285470f62) (w 0xf142628667122e 0x119c3dc87a30946 0x20605c836d0a4a 0x2c64241837d0eb1))) (q (q (w 0x2e429280810f52 0x14742cd40818f56 0x14962bc88d0878b 0x150c3d8837f0eb1) (w 0x20605c80810f66 0xf9205cc3310e65 0x10c4209478580fa 0x2346475848a918f)) (q (w 0x250422448eb898a 0x1ebc4ad48f98922 0x25ee03a826a92b7 0x99250bc20103cd) (w 0x91402c4a5f83a6 0xf820a2c143028a 0xf92122c37d00de 0xf7a1f0c37d00de)))) (q (q (q (w 0x1e5c2314a7787e6 0x142c0e18998951b 0x22da549c5010a12 0x267c1a84a9d803e) (w 0xaf615e8346933f 0x118a484c90906a5 0x3743b74a9f85be 0x2ae64e988b69547)) (q (w 0x126c24c84331611 0x15b416082a2957b 0x25b41f24ac18aea 0xf92561c9f512db) (w 0x27ac4fa8895912a 0x10442ba4ac586fa 0x15b41608574958f 0xa8c2ba42c18822))) (q (q (w 0xb82160c4110582 0x6841364acb83ba 0x3745624acd8346 0xbb44844ac580fa) (w 0x142410081e29213 0x10c42314acf8a02 0x3f256bc37d13d6 0xdec2844add886e)) (q (w 0xf8c1cc8abc95d3 0xdec567439987ce 0x2bb61db853095d7 0x15924b5c96b0ac9) (w 0xa4416845658522 0x138c58a882a95eb 0x22545104aff89c2 0x225a44ac37b13b6))))) (q (q (q (q (w 0x141a229c43108a6 0x240416849db86f6 0x8c2844b038c46 0xa244cb4b098042) (w 0xde42314b1387f2 0x2c5e06d88d486f3 0x22da4abc3e912ad 0x2c6e17082db01b6)) (q (w 0x10524bfc97f0b35 0x63c36e44158866 0x27061bb89c0963b 0x259a591c2ed0fad) (w 0x15e440c4b2780f2 0x14b41e885309653 0x2cbe065844c965b 0x1f6439d81750da9))) (q (q (w 0x2cce25a84c49663 0x87459ac53d0a59 0x28460658a10966f 0x19d259cc5ad0be9) (w 0xc9a59dc8330006 0x1dc0b04b3d824e 0x6841324b3f819e 0x9925a0c0030346)) (q (w 0x1992531c26914c6 0x16325a1c7470006 0xc3b0497f92fe 0x2d1e3ee8219168b) (w 0xb8a5a2c7dd1689 0x18225a4c1db01aa 0x1d825a5c56f0ee6 0x21dc2c74b4d80ee)))) (q (q (q (w 0x26a403e81e4969f 0xdfc0154b5182c2 0x2d56268850896a7 0xc7a5abc4d10a05) (w 0x7f41324b598586 0x63c54d4b5b8406 0x2d7e219841296bb 0x2d86136821b1335)) (q (w 0x2d8e10c89bb0645 0x1cba5acc2bb16b1 0x1baa5b2c4a3094a 0x1bf25b3c72d08f6) (w 0x125b4c81708f6 0x58a5b5c07700e2 0x2dbe06e8b6d80ee 0x24d25b8c579169d))) (q (q (w 0x76c1714b7381be 0x2dde2518a2896eb 0x2de606f806b1269 0x2d9438f84b51031) (w 0x1ba42bc86e496cb 0x57c54e832096f7 0x21d643a8294953b 0x22825bec21f0a61)) (q (w 0x24ba5bfc161004a 0x2d944b2492f8aee 0x2e060ef826a92cb 0x2c0c1a64b839612) (w 0x7c012826a9607 0x2d0a5c3c8b7170b 0x2cd25c4c28304fe 0x1dcc1b54b8b8436)))))) (q (q (q (q (q (w 0x2e3e2a1874a971b 0x125a5c8c5450e95 0x128c3a04b93824a 0xe941cd8870972b) (w 0x2e6645b8772972f 0x1b3a5cdc37f0cc9 0x144c1b546cf88e6 0x77c1104b9d8a76)) (q (w 0x2e7e2b7829f0cca 0x1d1c2898b2506d5 0x6ec5cf858510e2 0x2e7e2688b9b0a12) (w 0x161a348c6910cc9 0x1a445d0c56f0ee6 0x8045cf8b43043a 0x2e6c43884d10a12))) (q (q (w 0xbcc05f8a928d23 0x3fc3a186ed08da 0x142456780250036 0x19925cfc73f0e6e) (w 0x15b42068b9f03be 0x161414e82bb057e 0x1d3c5a18a510ee6 0x8043a38b35173a)) (q (w 0x14b45cd88710a12 0xf8a348c4d10d22 0x76c0154b9b876e 0x1bfa5cec07701b6) (w 0x20925cfc46d08e6 0x2e8e5cf870908de 0x2e963fd847b0df5 0x208a5d3cba3100e)))) (q (q (q (w 0x1d325d4c70708de 0xee442a4bab8d22 0x59c5834bad86c6 0x127424b896482cf) (w 0x190e2fb8642960f 0x57c0ae801f1205 0x1b340c487429207 0x60447a48b39166)) (q (w 0x115446348f5865e 0x224e03a8892918f 0x2cc258bc0df162d 0x2e7c5d24b319166) (w 0xace06882b2973f 0x2dd25aec0cf16b9 0x25745454b7581c2 0x101e1ad84069517))) (q (q (w 0x270a320c3590c81 0xd8c38849c38302 0x1ae626d86b88e23 0x2b0a04dc1870135) (w 0x4340784ac380fa 0x169c2de806881e3 0x16f600f8ab280d3 0x25da559c1db054d)) (q (w 0x15e444c4ba5867a 0x940b048998da2 0x2ec624e8496975f 0x285a5d9c3b70731) (w 0x27d227ec02909fa 0x2d122d1c9e30b46 0x23e250bc29d0362 0x23e61f1836d0756))))) (q (q (q (q (w 0xbfa0bdc17b0e31 0x270217fc5e30c26 0x76c0d045e380f2 0x2b325dacb1b0c27) (w 0x1ec3324bb781b6 0x2eee01388b69773 0x19ba5dec07b1329 0x20225dfc8370006)) (q (w 0x1f9a5e0c8050af2 0x15442954bc38946 0x2f1e10f8a62978b 0x99243bc8770b21) (w 0xf442a04bc98436 0x9ac26983e48a83 0x2f2e06c82dc89a7 0x15825e6c2a11695))) (q (q (w 0x15e441d4bcf87fe 0x2cea5e8c8371066 0xc33788f70af2 0xc0d34bd397a2) (w 0xa6c3584bd589c2 0x1cac255881497af 0xea603d83a897b3 0x29925edc4110ad9)) (q (w 0xd145eb4bdd8822 0xc7a5efc3270646 0x9c1704be18542 0x2bbc01282dc97c7) (w 0x2f5c16e4be58542 0xc1a5f3c02503aa 0xe6c4f04be981d6 0x27224f0c45f08ca)))) (q (q (q (w 0x7c17049c986da 0x76c1364beb8042 0x2fbe0ee82da97db 0x2f5a5d8c3f91761) (w 0x2fc616e82e103ae 0x167234dc69b0c3d 0x1312497c48d125e 0x1a443a54bf38a4a)) (q (w 0x2fc4cc46918e9a 0xb4a4ccc2f308e6 0x2d6c5ea4bf58522 0x2eec16d4b5b96b2) (w 0x2fde06d86ee9777 0x40c1fc896b062d 0x222a4b5c499092a 0xc347488b83ea))) (q (q (w 0xc0d14bf9905e 0x151c2a2883c97f7 0x2ffe084871e97fb 0x2ffa34fc69f0bb5) (w 0x82c1324bff822e 0x2ec37d4c018386 0xc3b74c038196 0x43408b870c980b)) (q (w 0x30260858716980f 0x300c37980bd0f4d 0x5b40b886dc9807 0x301640e8c0482db) (w 0x302e41580030ce1 0x104450289e1092d 0xe741d2885093c3 0x10f45ee8a52873b)))))))) (q (q (q (q (q (q (q (w 0x27641ce836b079e 0xe762088497140a 0x156a1d2c0cb05a9 0x5bc1a743cf87ee) (w 0x153c296443d85da 0x294e5f382e090a3 0x15643b9852904d1 0x1ec1f283e7134a)) (q (w 0xc4c0238214981b 0x35c0d14c0f8622 0x304e2a3881e9823 0x305613a806312b1) (w 0x14e22b2c3ff0ac9 0x17de10a85f70d1a 0xa5c2c086070d4d 0xa842b84581855e))) (q (q (w 0x30660388a2c982f 0x123a4f6c1bb13d9 0x26f4076477f8efe 0x30760e8826a9837) (w 0x53a60fc5450f19 0x62c4694c2180c6 0x134c29383ce9847 0xfdc03a826907c6)) (q (w 0x1f5413c86d9079f 0x1f40b044d384de 0x15e42bf8b0e8a4f 0xcc45e387be961f) (w 0x131a612c7d51012 0x6b446e863707d6 0x25dc2ce82f50d86 0x309e0c4847908ea)))) (q (q (q (w 0x6b42cd88e50845 0x309c25886370d16 0x1b640c48277161e 0x1d943fe87e9079e) (w 0x9bc61287d51012 0x1fec23c84751006 0x8d45874c27900e 0x309a614c59d0b3e)) (q (w 0x200c2a3878d09a6 0x30a42568636984f 0xfac1f68925035a 0x241424286ad05ea) (w 0x62413b8b0f0b16 0x1fa427583cf0db2 0x1fec40387650ffa 0x9bc61287d51012))) (q (q (w 0x200c2a3878d09a6 0x1ab617d8aba89a7 0x1e9a269cc2709a5 0x15bc144829d1606) (w 0x13dc2c685771782 0x2d041a6862710d2 0x1ffc0f5850f05f2 0x167a5a0c8070996)) (q (w 0x19e431b84b10a6e 0x11d42bc8b0f033e 0xedc3fc419f88f2 0x14cc251852b184f) (w 0x30ae2cd859d1853 0xd443128925033e 0x1fa41e786d90312 0x1fec40387650ffa))))) (q (q (q (q (w 0x200c61287d51012 0x1f546128b410996 0x200c2658b8b09a6 0x1b1c611873e9683) (w 0x2e6c3fc89fb0946 0x41c311810311d2 0x1efc0c483ab15f6 0x97c10f86d90a56)) (q (w 0xa142a785590416 0x132c5d38b4110a2 0x1f5440487fb1006 0x1d545cd49fb89a6) (w 0x14c424c83e90eab 0x1fe446e83b70992 0xd4424e84a30c52 0xf3c36c818911fa))) (q (q (w 0x1f544e1871d1716 0x2d0661288090ff6 0x1efc0c48993184d 0x153c10f86d90a56) (w 0x27ec5a08851050a 0x20243fd88030996 0xb52269c4d30faa 0x188c14c8901013e)) (q (w 0x2e824fdc34d1606 0x2c0c4fd82890552 0x22e619c88b89607 0x134e26985470f19) (w 0x21ae2c8886b0699 0x1efc10f885114c5 0x2cfc46a4b418662 0x1bec0b281770e7e)))) (q (q (q (w 0x2a740ae4c2d830e 0x28d45e04a9d8242 0x2a7438e4c2f8aee 0x5940bb81810e7e) (w 0x1efc1a683530652 0x484481434d9186 0x150c26949038e3a 0x309e5128c2689a7)) (q (w 0x30c625884ad0c71 0x2f34451879715dd 0x187c614859a9147 0xa743b34c298af2) (w 0x22f42d887a703d6 0x82c12a820d166a 0x15fc2b782890622 0xcc43b287fd0aee))) (q (q (w 0x18c461488051856 0x240430b8925100e 0x200c26586230c4a 0x134c0e086470cf6) (w 0x235259ac3310ff6 0x1cfc36c8c3396ba 0x61c0bb81890df6 0x1fec59a8afb186b)) (q (w 0x15e45814c378f7e 0x166c3d3891d1782 0x201c29981c303ba 0x87c296885104ca) (w 0x181c40188010996 0xc2426981c10cf6 0x142c4354b03986e 0x70c0e28503033e)))))) (q (q (q (q (q (w 0x30bc3d3891d13f6 0x1d943fe87e90afe 0x19ec30388010996 0xc243fd84d30382) (w 0x201c581878d186e 0x132c4038c291856 0x189449287fb1006 0x181e0f088d4833f)) (q (w 0x1634285850315e6 0x201c26988010996 0xa240e288bc90d7 0x2f04617856f0f4e) (w 0x201c17c886b0aee 0x189c43486231202 0x30dc2658b410f1a 0xcec2d881eb1006))) (q (q (w 0x134c0e0867b0ffa 0x67e0cf83390eca 0x60437d89030e7d 0x21ae0b2818702ee) (w 0x240e0f080d505c1 0x1e9c37d89fb91aa 0xcec2d882eb05ee 0xd3417283510672)) (q (w 0x2c0e43587650ffa 0x20043fd8c37033e 0x67e26981c10cf6 0x134c0e086470c61) (w 0x163423c85108c63 0x1e4458782f5120a 0x1ff4318827304e2 0x704316867d0eca)))) (q (q (q (w 0x201c313886909a6 0x1efc0cf87fb10d6 0x1e443c64631966a 0x1ff43188c250672) (w 0x70431688030eca 0x18c60cf826f09a6 0x7745658bbb0a11 0x30b41a782e5123a)) (q (w 0x2004265878d0ff6 0x191e26986310662 0x5dc37d8c330e7d 0x1b6421187fb0d5a) (w 0x201c32382750f22 0x18b43b287fd0662 0x18c40cf84d30382 0xd3c0ee891c8c8f))) (q (q (w 0x1e3410f8c2504ca 0x201c43584230f22 0x18c432387bf0ff6 0x200c40087650ffa) (w 0x9bc26981c10c5a 0x77c541419f833e 0x1e34323c8d50c63 0x134c40084cb0a8a)) (q (w 0x2e1446a419f833e 0x2e0c46a44d39596 0x1d9600981cc8cfb 0x16c20cfc19f1011) (w 0x1f52541c2f105d2 0x484588419f833e 0x2cd60528406961f 0xa8a54cc1251531))))) (q (q (q (q (w 0x1ec0d34bbb836e 0x223c3fc4c299142 0x1c72615c49d0946 0x128c25a87f91532) (w 0x82c18b4c2f893a 0xc8c0818c269867 0xb8a613c3ab0a52 0x2f940d34c37816a)) (q (w 0x259a61cc35305ca 0x7746144c3b80de 0xd4c61c891c9853 0x17bc0e64c398faa) (w 0x30f62d78c308bdf 0x15842ce83f91855 0x1fec0cf88051782 0x122a615c8071012))) (q (q (w 0xf0c23a8479080e 0x28244c984a30232 0xedc10587f9020e 0x14cc295852d0756) (w 0x23a440387fb0ffa 0x1f544048afb0c46 0x28264e0836a880f 0x23543fc840f00f6)) (q (w 0x167c2bb84a30ada 0x1ffc34384070b36 0x2bec31289250662 0x1f543fd8c2d1012) (w 0x30dc4674c3f8aba 0x1f4188873f0512 0x994135820b00ba 0x2bec31186170662)))) (q (q (q (w 0x1f543fd8c2d1012 0x31060ed88d4986f 0xc0c5de8b1701c9 0x1d9c14e82db05c6) (w 0x30dc141827f0ab2 0x18944928c2b1882 0xcc457d862312de 0x1f543fd8c2d1012)) (q (w 0x310603d88d4986f 0xe2c5344c4384d6 0x310c2ac88d500f6 0x23540148c0c8717) (w 0xe2c0e188bd0512 0x201c3ff8c370f4e 0x24946158c3f1202 0x2bec311896f0c4a))) (q (q (w 0x1fec61688090662 0x2cd4245438b8faa 0xeac1db87f9144a 0x1ff429983c30a5e) (w 0x24e259ac8090ff6 0xca46128c270a9e 0x11d423c8b350b3e 0x202461784c5098e)) (q (w 0x1f543fd8c2d100e 0x23a449288dd043e 0x30e431186250c52 0x1efc3ea87fb185a) (w 0x235249cc55d0716 0x2cd613282690042 0x1efc10f893910a2 0x2a9c18f49398716))))))) (q (q (q (q (q (q (w 0x25dc311832912de 0x30bc614891d069a 0x1f543fd8c2d033e 0x2f041c587bf043e) (w 0x13544048805100e 0x2aa43124aa79272 0x2d0429683510a66 0x87c49c8bc1154e)) (q (w 0x1fec616838b0f7e 0xe2e40387d51012 0x134449cc5471001 0x2822553c38b0f1a) (w 0x23543fc840f1612 0x167c2bb84a30ada 0x101c31289250b36 0x15743fd87ff15f6))) (q (q (w 0x1a1c40487d50662 0x24e43ea87fb186a 0x101e553838b0f1a 0x28261c589390f19) (w 0x14241b5837f1731 0x6dc0f14aa995c2 0xa2402e8ba112ce 0x2aa40e182d104b6)) (q (w 0x2e820f1c8a30416 0x6dc0ec8aa9916e 0x14b42a5850315e6 0x30bc26383e903c6) (w 0xe2c3c687ff0d0e 0x24042fc87a710d6 0xd3431488dd0c46 0x101c3df88a3123a)))) (q (q (q (w 0x20243fd87d5154e 0x249461541d99412 0x78e311862512de 0x20243ea833115f6) (w 0x7643ea87fb186a 0x23741d688d48717 0x21ac404834d0c52 0xb6a1a6c7fb0faa)) (q (w 0xd34172891d0c0e 0x20243fd8c2f0a52 0x1a341e18538869b 0x1aec58184c70b32) (w 0x1a844b7862b11ba 0x21ac28c88090d46 0xc7a203c7fb0faa 0x101c2b18289069a))) (q (q (w 0x30bc3ce83290676 0x20144038bc1033e 0x1efc435880903b2 0x28243fd87d50716) (w 0x259c2a9850083b3 0x76446a8b0906fe 0x150c40041d99412 0xe2e0ec834d9006)) (q (w 0x77c203c07b1335 0x152e2ac83e48a73 0x13fe136826909fe 0x764303c53911a9) (w 0x200c2a2878d0716 0x1554283468d83b2 0x77c03d837f0f32 0x310427f479991aa))))) (q (q (q (q (w 0x1a3427fc6470f32 0x7644018c1f0716 0x77445b82da83b3 0xf0c1f6868a8717) (w 0x16742cf84c70afa 0x18a446e8625124a 0x103c4d28a688c8f 0x1fe446a83b7111e)) (q (w 0x1fec3ff849d0946 0x76c135468d9012 0x23543cec07b0f33 0x1a34323834f123a) (w 0x200c1e786d904ee 0x9bc40387fd0fd2 0x1fec61688090662 0x134c48e43cf8faa))) (q (q (w 0x2002269c34f05ca 0xf3c28c85430c0e 0x2fac3cc43cf8f7e 0xf3e1e781d88c0f) (w 0x20243ea833103c5 0x9bc30388d48c8f 0xd3c346c2e5123a 0xcc40ec88030c8e)) (q (w 0x1f543fd8c2d1012 0x14744e287f88c8f 0x166c1fc849d0946 0x25bc49285610b3a) (w 0x67c31186250c2e 0x20243ea83310ff6 0x134c4038bc1100a 0x9bc32385431002)))) (q (q (q (w 0x30b4404833103b2 0x1efc1e787d50ff6 0xfdc61d88d4833f 0x9d436c85471002) (w 0x7640cf83cf8f1a 0x87c59a419f8faa 0x67c0ec826f1006 0x150c27f880089a7)) (q (w 0x2e32269c19f09a6 0x1a1c56788b706ea 0xfdc61d84d11146 0x151c36c88031002) (w 0x1ffc3c682750a8a 0x67c0ec84d30faa 0x13fe1db8a6889a7 0x764617868d12ed))) (q (q (w 0x1fec3ea819f10d6 0x202426988071782 0x27ec40046479006 0x2474323878d0a8e) (w 0x1ab437d834f05ca 0x21ac269880303c6 0x201c3ea87fb033e 0x67c61283ce833f)) (q (w 0x1f540ec880304de 0x200433e878c833f 0x146426685430a8a 0x76413784d3033e) (w 0x76608985a0833f 0x14ba0f1c5e50d11 0xf9a1e7c53b0766 0x14ee44d84d38052)))))) (q (q (q (q (q (w 0x17962ba87730825 0x14862cf8521091d 0x191e492893f125d 0x22f233ec05d04d5) (w 0x31c2d046898386 0x45c25188e28d1b 0x3e400d80388db3 0xe616182c701fa)) (q (w 0xb1e457805d04d1 0x26a237dcc010621 0x40c619478d819e 0x1bee37d8af48f33) (w 0x1e9e3118617137d 0xf8a3fdc619137d 0x71416847ff8766 0x43c0ec41c585e2))) (q (q (w 0x1a36060868c83b3 0x200e2d4862d0381 0x191a435cc030e7d 0x135a451c4a3022e) (w 0x242c451491d876e 0x148418a48a3822e 0x242e10d852e8a43 0x24be11d82430a5d)) (q (w 0xc5418880a311e1 0x24602a8090938b 0x7745658b8705b5 0x2184455831293f7) (w 0xd4431185d70c2e 0x81c54048ab822e 0x164421385829413 0x15e439744278b1a)))) (q (q (q (w 0xbbc1a74a818e56 0x2b861778714954f 0x205a302c6050531 0x163a581c84f0946) (w 0x1aac1a78b358b2a 0x3fa5c3c6231683 0x9d44d74b8d8036 0x2b662518ad9135f)) (q (w 0x2e6633885430d1d 0x9b248dc91b0749 0x174408f4bc180f6 0xf0c2cf411f8b4e) (w 0x17b617385ed0c6e 0x211a606c5471081 0x1ec1354c1f8a86 0x309e13580ec984b))) (q (q (w 0x9bc02e81c3049e 0x6740518604849f 0x181603d8b808147 0x3b2614ca6301d9) (w 0x9e41a94c2b84ca 0x30be2a380ec985b 0x29ea619c54501d9 0x2042520c0cb1482)) (q (w 0x128c2ce4c358a8e 0x30e62a38842986f 0x3b261fc063119d 0x245c5974c4196c6) (w 0x311628487269887 0x3072623c1c31141 0x9d461f4c498506 0x280e0858a02987f))))) (q (q (q (w 0x21d2625c5450fc1 0x9f41344c4d8946 0x26744e686f2989f 0x26744e786f6939b) (w 0x21de2518876939f 0x1bb2628c769023d 0x314e2218c03017e 0x9aa62ac94b01d9)) (q (w 0xa061408c57839e 0x20ca501c4a51405 0x237c4d7495d92ba 0x316e0d082da98b3) (w 0x317637484a30db5 0x1d4262fc4a30fad 0x9341a84b95972a 0x175c30c8623062a))) (q (q (w 0xbbc56d4c618bb2 0x1a443a44c6388da 0x94c12b81068d23 0xcc408b8c61115e) (w 0x137c26d858a98cb 0x1fe406587a898cf 0x16840fa85a88ff3 0x16741e18a7283eb)) (w 0x59d8b32 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(2,9664774160),(10,103375185313602399407587400),(14,109412682498185),(23,12215115830),(28,467996044942069503757403734160),(29,1544788004408262688),(38,63475320946320323218677814),(39,819723859510845494),(52,163421989087055435124835434502),(64,14564114486),(70,53199119357155448965939336),(72,62870636653085369849487502),(77,4464548965583463874585),(80,846853145309220565352855535686),(81,282270278373146871828672757766),(85,309517654212968340240143351840),(92,309521584070535900715809177632),(118,1425454),(120,58654213782778251633642296189116481565),(128,65288783422205408773849233),(130,8486322025257252274310),(131,37781330205425513064038426),(143,1825580289944514897476308764278790),(152,156547503123621811077211596800598703620128),(156,15705358563),(158,1697892797673570336),(160,87421510402094),(162,66498447071048940483936400),(170,126456051449903),(179,10551785325185745502233),(182,79167052046361),(189,702614872478982169),(203,1097763),(207,1753174),(208,1368198),(209,1400966),(210,102266998014131),(211,1859718),(214,14905419600110310195234),(215,1384582),(216,1417350),(217,1482886),(224,194620672491619),(226,11437526291494759424041),(230,10847144907794660253702),(236,117570471193471488694116358),(241,269902968788123804504984715298),(242,1035923583082487942),(243,1035927981128999046),(244,12987052816778589241376),(250,16616688727486171559200521059907477510),(252,96218408689806),(264,837765196256469035),(266,10994736874783114616842),(267,10994736881380184383498),(272,102266259734699),(273,1053944579064430763),(274,128654538801323),(275,128655344107691),(281,212523165492200682788326650029407069528578917757329434),(290,968388282651123847),(295,3288653839),(317,247603725700719154157431570448),(320,824254950418817166),(330,12618090910408166268950),(331,11289920813158069854226),(332,11289920815357093109778),(337,102266796671155),(338,133053122248883),(339,1089973376687325334),(345,87421443301430),(346,114859759342597481028821024),(350,103915862720668),(352,8966135553749580988598),(355,708154901664426648692720926751),(356,16443408573),(367,133055538471123),(382,128655074705455),(383,2028399433919380983149711151349784),(421,93696068076206599713513494),(422,128658297241686),(431,9530122311),(432,14794739153262386675778),(440,1468229558448218118),(444,1040450275608436886),(453,1040432681274695814),(460,1026941125120966798),(462,8966167083895043580058),(463,29319698144468883111936022),(465,127007620407462),(466,11437373169657520111647),(467,128649974456375),(468,127007150432391),(470,12987417629239798366240),(471,1486246156249423882),(482,14020088509751536091179),(485,122407096840658888262115334),(487,15772262570),(496,118211459817607),(504,125358554357905),(509,123615100291544634567647238),(512,29319808829428677921341469),(513,8707921672960638042284),(515,1053944579131490439),(516,12470512453668838203410),(522,133055739773139),(529,11806479223652350337056),(531,931043344219167655751412285492),(532,819742553087795254),(538,134705946779861),(542,11806208974138932191257),(543,1418702609883824188),(547,87421241114651),(553,1026940026482221198),(578,36574286156395326617550880),(603,2028478672963555933725056765018140),(605,1026942225773822109),(606,309519768837001462063827255318),(607,121510196510876),(614,16242262243),(615,1621353595046060072),(617,111061882749063),(618,16242229475),(619,1058470170803519662),(637,12987070831177367224400),(638,128106460790951),(639,129207314808967),(648,1621353597059530792),(651,128108541313192),(655,69293514628534381390676508779802746962),(656,63145348290970494991996903881989120026),(658,13023964332520536506428),(659,96218006151318),(668,1053969318881386631),(669,1035945575596744846),(671,127557107581101),(672,130307833028780),(676,13288718411),(677,13289005198),(690,111829918476942290041921591),(692,36573843362462369485094944),(704,36272091640008663909163026),(705,13724936101522781667380),(707,16443408564),(718,63140865388218089759925032312006836290),(720,14351864145614343323654),(721,8486466155289070788742),(722,14499438098204019736582),(723,14647012050793696149510),(724,14315123789751604543522),(725,2312442300355490579888528234397714),(726,14942159955973048975366),(727,15089733908562725388294),(728,15089887040847405711394),(729,3449143),(730,3514655),(731,3547451),(732,37782916774058281973399612),(733,94907170881870340119027738),(734,118211594018951),(735,3481873),(736,3547409),(739,3350805),(741,3449113),(742,3514649),(743,3547417),(745,3416349),(746,3547421),(747,3383583),(751,2810177),(752,3547423),(753,13490184327),(754,1094498968896454834),(755,14794739135668052885538),(756,14499591248083033849922),(757,128452353245149422426865676),(758,2329486767356351424437063343924869841002446768916767563810),(759,14352026281799475060742),(763,32947139636541134836424714),(764,3383599),(765,851283146058317978),(766,118761685909639),(767,3186995),(768,10551929453568162258958),(770,127005405601927),(771,828762948562706567),(772,16443408569),(774,1896046233139855382),(776,3547447),(777,12282355879),(779,3383611),(780,3416379),(783,14020088512500852293692),(784,1097795),(789,3547457),(790,3187043),(791,2028448957264014187361744988487686),(792,127008761045127),(793,1044962122311065775),(794,215511393419310),(795,14942313105852063088706),(796,15052993570294320398402),(797,3187015),(800,32040223946946570214768650),(801,2711851),(802,224307486441518),(803,1032515441575152628765896966170),(804,3187027),(805,3318099),(807,127008761110663),(809,100616656593031),(810,3514711),(812,2842945),(813,2515308503280075497729613917339700),(815,3514715),(817,1445673074652528654),(818,10604298270),(823,1097848),(824,15436136550),(826,16241442930),(827,10470080540),(830,96768768655375),(831,127558852468871),(832,13318999627365622546498),(834,3383659),(835,15772434637),(836,11437733493362508881970),(837,269902968788159846498022473772),(838,117570471175457090184601610),(839,15704572010),(840,711631420401696798),(841,1630375),(842,936857586359476391),(843,11585118278274758623261),(844,1418702609883955260),(845,13688047119174080364604),(846,3416435),(847,3039519),(852,824256598411174023),(854,11806461196059701379097),(855,282280554095039643588122443794),(856,1026919683100868776),(859,11806208973589243494429),(860,2454431560583041301546289728946210),(862,1589839395187032124),(863,1053945129088696474),(867,12765561280205473407007),(871,4464634531228745654297),(872,12618090910408166268998),(876,309514329630138465305336471574),(887,10201645080),(893,52178486817342868605389232924977979442),(904,1035948325181456589),(921,309521584070535900715876286496),(922,103370832332375810365915223),(937,103366643630214),(938,71032472513107040767549595),(940,12214911030),(942,12483346490),(944,1097792),(945,1950089428668399638),(946,10847144907794660253719),(947,963869287847886934),(949,14630830170),(951,1097824),(953,133605831123122),(955,27808651550416138681237526),(957,1053962173532438726),(959,27808651491857247890653210),(961,98967590600828),(962,114362498277535),(963,16926990841650492131713038),(966,87971601784967),(968,117269494144196338226946082),(969,37783211994024354570240032),(970,824246703410585742),(971,1368215),(972,1414224301640867890),(974,100617126535303),(975,118761685434503),(979,11843327642267988451354),(1020,8043744286519219970071),(1021,15385102504420222361626),(1023,129206576586894),(1025,262474119626695491017844785186),(1064,129207784317098),(1065,896312544523829383),(1066,13557637262),(1067,2629919),(1068,1445673074652561430),(1069,126454038577241),(1070,11437373169657520209951),(1071,1292568831210160160),(1072,10551947470165694996502),(1073,708167595791306944670606041110),(1074,1589806406348177440),(1075,1292568830941724704),(1076,3449209),(1077,7896026205551489368087),(1078,36574286156377732283760672),(1079,837722313356206107),(1080,1094503917638443206),(1081,1026940026482163865),(1082,284755528881373903497283764246),(1083,309521583664748077786442694688),(1084,102816485294234),(1085,36574286124865180886564896),(1086,12986944725439260139551),(1087,2892063),(1088,3088695),(1089,128658296979510),(1090,2892091),(1091,1589803657770385434),(1092,1292583126337929242),(1093,16617053857906804222971016431100248073),(1094,36574286084320138245832736),(1095,129207382008018),(1096,100615380738099),(1097,9731956782),(1098,1040456872677785742),(1099,1026940026280788110),(1100,309521584070549424160954171448),(1101,1035945575596540038),(1102,15975290227836303171598),(1103,129758144512043),(1104,1058448728514674830),(1105,8458542304514273450104985848602655),(1106,828762948495417479),(1107,13557153863),(1108,86441553801713007995387935),(1109,3732416480631746550397719739105311),(1110,8412683683694915035271),(1111,10551947470165694996494),(1112,86441775180659589822799886),(1113,86871082803233),(1114,871575682010008341325995057232),(1115,1466502),(1116,123617277192009961460531234),(1117,968374535870169230),(1118,11437526296992653131814),(1119,1094498968695120022),(1120,37782916774058281436413978),(1121,11806479192865622130736),(1122,124806851977367),(1123,119861331779735),(1124,10551974489564368805902),(1125,127008022642771),(1126,2629947),(1127,19647258394216945615552526),(1128,1589821252104241226),(1129,96218006151322),(1130,14362394710),(1131,792729752825897095),(1132,124829265238709666251997271),(1133,55314591967526261657600136),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,29319845686869884500394006),(1138,3121473),(1139,130305416896654),(1140,3383643),(1141,29319845736440270149992480),(1142,13651153631026661310546),(1143,2580767),(1144,282280554205729115229634494482),(1145,262474119589653374185372729350),(1146,29319845686888028321480733),(1147,1097852),(1148,515043205641529215043431448602),(1149,127008023118026),(1150,29319845722916825407553568),(1151,87420771762222),(1152,3383607),(1153,1040432681274515591),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,1062978718233125037),(1158,2810167),(1159,1292563883072208918),(1160,3449175),(1161,2810143),(1162,26599578080260235488083990),(1163,3383639),(1164,3088727),(1165,10588822942266880737311),(1166,1058470171944370350),(1167,1040432131183337622),(1168,117659958714422),(1169,2892119),(1170,3416445),(1171,6442917943),(1172,12214599737),(1173,96768768688287),(1174,14315123807345938333762),(1175,129206173704365),(1176,133606032556210),(1177,16309330098),(1178,12282151046),(1179,1058448728581857446),(1180,126458199195695),(1181,96217939001494),(1182,1094504467595583658),(1183,3416411),(1184,2842967),(1185,12765664863547799822362),(1186,127006881996969),(1187,7674737343057508827270),(1188,1044962120432017583),(1189,1040432130981970062),(1190,8486484121853924925523),(1191,8929260079443331440723),(1192,85766269542459),(1193,8486340029205837258813),(1194,8929061886975671803965),(1195,9530122315),(1196,19647110820264355939139598),(1197,819754099772031030),(1198,15369650290),(1199,819708462119526425),(1200,15704260655),(1201,15704899680),(1202,14631010397),(1203,127007552815239),(1204,11806208971939372072977),(1205,544759813427198308464242081834),(1206,1053962173196845198),(1207,3383667),(1208,716158662750707862),(1209,968361341596418201),(1210,1715907196183052320),(1211,37783211921949166198521888),(1212,3039543),(1213,96768768655505),(1214,102816753819802),(1215,37783396497499936803749944),(1216,1855518784631537696),(1217,1445688469694595098),(1218,19647258443769736931311642),(1219,16616688732438838669006218255830958086),(1220,1094477526070509718),(1221,1693481561117065272),(1222,13872496542212319518776),(1223,13872496542762679066649),(1224,86869271273502),(1225,309514329630174497402702397472),(1226,114359343890567),(1227,13651153631026661179442),(1228,4464580488031405129753),(1229,1053944579131490446),(1230,83567246254135),(1231,19647258443765338347929626),(1232,299610809205174961963494801433),(1233,1288108110657085466),(1234,15302557905),(1235,3121467),(1236,87971601760391),(1237,68725919686685),(1238,129207314727054),(1239,96718529974000387191210001),(1240,37782510927659966457446429),(1241,96216797241383),(1242,1058448728581857422),(1243,711635265403674654),(1244,1414215499172503594),(1245,103915594293390),(1246,96218677321870),(1247,11585073225236054728730),(1248,13490045063),(1249,4612122915974116933661),(1250,52174511276858908223245567086349860904),(1251,10671480878),(1252,1040455769877454919),(1253,1396207697464320022),(1254,100065759207481),(1255,10201014327),(1256,133605831155925),(1257,91819892490375),(1258,118761685852310),(1259,8080624275417260540046),(1260,1094495120404332698),(1261,127558852731046),(1262,702630265642000443),(1263,118211594215559),(1264,8966144560948835467414),(1265,114362766712991),(1266,14430060745),(1267,10671480896),(1268,1058448728716075162),(1269,118211594076295),(1270,12416557208),(1271,111063963263111),(1272,13872496542762007986201),(1273,113643639274792352479641625),(1274,111063963394207),(1275,8486326530506415587462),(1276,1094477526070542490),(1277,1040432681274704047),(1278,129207314809030),(1279,170160293263096626972260407897636712235040),(1280,284753715345052498618726211606),(1281,29319808829410534100279318),(1282,120410617782426),(1283,10551929440923711389721),(1284,1040455771153162409),(1285,133056142303399),(1286,2842911),(1287,1292566082363932698),(1288,26296202859679909463449614),(1289,11806479192865420607517),(1290,986391685037965471),(1291,8965941876972216959040),(1292,27808651491856696322809878),(1293,29319698112917294823981078),(1294,29319698112917294823981070),(1295,10551803340134145040406),(1296,127008023134358),(1297,819750800968704143),(1298,12765709902292852490266),(1299,1562802403186245664),(1300,29319845736440270149648410),(1301,35063091961364546388115530),(1302,96218677125262),(1303,1094503917571096746),(1304,716156463458951310),(1305,1950162546862784544),(1306,1099011914909311159),(1307,1058449279075868826),(1308,14020088505352482938909),(1309,1026938922607952007),(1310,13288743054),(1311,1396214294534086678),(1312,26296202859679909463449626),(1313,16926990841650492131721238),(1314,14564376781),(1315,26599578134303431016497166),(1316,26599578080272879938953242),(1317,1292583676697788442),(1318,127008761110697),(1319,1292568831210225696),(1320,1094503917571219669),(1321,68915671629080378624622727),(1322,1589839395724034140),(1323,96218878656654),(1324,87421510402081),(1325,12618009843415447429145),(1326,1418687215110324256),(1327,1040428282691272873),(1328,15975443353523779272733),(1329,11812593834),(1330,118761685926023),(1331,13556654151),(1332,13960298631),(1333,111063963197575),(1334,118211594502279),(1335,36573216146123571549315086),(1336,12617969311018800898073),(1338,127008090284242),(1339,13557637318),(1340,824256049930616982),(1341,10551929453568162258970),(1342,29319845722928921511723030),(1343,896316943107408007),(1344,1089956879851757596),(1345,123617129618052973334986786),(1346,114362498211975),(1347,1765468785135386664),(1348,7933054830278254051511),(1349,133605831114962),(1350,118761685827751),(1351,259998239548003133278107533346),(1352,544755279439118144216222564496),(1353,571996609764109550677930729494),(1354,13651113095330674655303),(1355,517249969341432039186687935647780430217282),(1356,1058466873409495197),(1357,720663361621205127),(1358,846779545021571229),(1359,8929206034605851328662),(1360,10551929440373620023313),(1361,118208171532384),(1362,32947139632030936394186758),(1363,11806461178467179749408),(1364,133605830852742),(1365,120410079993883),(1366,10552235715936553009183),(1367,118761685434451),(1368,3039579),(1369,8929061901823173116039),(1370,29319845722916825407553565),(1371,113652309244507546731610189),(1372,98417499168922),(1373,11806353092076122865689),(1374,8412701700842472407194),(1375,8929206035155875692742),(1376,1094498968359354550),(1377,1053962172861112479),(1378,1026938924285812871),(1379,1094498968963571890),(1380,1094504467595583690),(1381,1040432681274695830),(1382,11745214598),(1383,8523413684433464967302),(1384,129207784661197),(1385,62871706699349633019265160),(1386,1715924790516842528),(1387,118211795402887),(1388,20771641845889226296923010266824966161),(1389,29319845722916825407619104),(1390,65289853522526062886723734),(1391,14905428604010761609222),(1392,6715317470896962609180),(1393,29319845722916825340444701),(1394,1040450275608019079),(1395,1089973926376063130),(1396,127008761372838),(1397,8523413693779313803398),(1398,129207784661162),(1399,1094477526137757862),(1400,2150183021712667094620374800023562),(1401,8560329705972183711912),(1402,11437499272096421175334),(1403,8929215044004330766538),(1404,11806479192865622130720),(1405,11806479192865622065184),(1406,8929070911221921120426),(1407,15369691238),(1408,1589821252104175642),(1409,119854821285981),(1410,1445708812606111776),(1411,115459191160925),(1412,127008760782983),(1413,1094478076094898330),(1414,9003105606939157643476),(1415,102815008792721),(1416,87421711761553),(1417,13651540972481123655795),(1418,127558852821207),(1419,100615985487958),(1420,129207314882773),(1421,101167352037535),(1422,725166961449500688),(1423,129206576586950),(1424,8412701696994047139994),(1425,981834200615673881),(1426,15772262598),(1427,127007552954503),(1428,981851247072927834),(1429,8634116677871190278348),(1430,129207784546474),(1431,12617969311018801094687),(1432,10604380193),(1433,12987070831177165439005),(1434,113643639274780257918885944),(1435,129207784399021),(1436,11031450212346624032774),(1437,1089970077414260850),(1438,986391134678106271),(1439,788217906391621767),(1440,8357145076113027251948350610014240),(1441,810742502202261534),(1442,98967590600768),(1443,6899893027719043416128),(1444,824256600088977543),(1445,133605830893746),(1446,96217938911296),(1447,36574286124867380446691360),(1448,8486258970463751626902),(1449,8523143442064859005063),(1450,1094503917571063974),(1451,1094503917638443174),(1452,102816753819818),(1453,8375664084311025746090),(1454,87421443252359),(1455,121510666354899),(1456,837765749569536142),(1457,842269349196808334),(1458,119857237205085),(1459,702645111263797276),(1460,981868288160776281),(1461,96217938911248),(1462,788217356300238983),(1463,968370137823658119),(1464,309521584070576447957808644128),(1465,118209782210694),(1466,968374537145409671),(1467,37782510941183411468107802),(1468,968374535870095503),(1469,1089950282781990928),(1470,1058470170803527855),(1471,71031291772860937777823879),(1472,1040428282691043463),(1473,1040455770549117063),(1474,96768768532615),(1475,1020100375767547252664519032864),(1476,810745251451093022),(1477,129207784300717),(1478,65288783413194361027068039),(1479,128653464494110),(1480,128653464035358),(1481,990912328639144093),(1482,981871586695684126),(1483,1094503917571219657),(1484,15705358470),(1485,129207314808974),(1486,7305734908138730094727),(1487,117657945710681),(1488,133605830852786),(1489,10201276503),(1490,37783211921949165929889821),(1491,14362542169),(1492,1089954680358510679),(1493,1058472916629209118),(1494,128657491828878),(1495,752189109372567687),(1496,120406858768467),(1497,1058471271455735950),(1498,101167352111263),(1499,824254949747777678),(1500,96217871802398),(1501,102266796662953),(1502,114360954577031),(1503,98967590600824),(1504,96218677297287),(1505,53332555817024),(1506,1058470171273412785),(1507,129205167063215),(1508,1058442681200779430),(1509,968375087236792473),(1510,1094498966815842487),(1511,13651113095330339184727),(1512,16242221173),(1513,1089970077414260853),(1514,124806650757288),(1515,8412557571359201657000),(1516,8929206002164486258781),(1517,1099011914909573335),(1518,1094495120471548039),(1519,68915671624569631903293594),(1520,1094478076094898346),(1521,896317493198766215),(1522,1094477526137757831),(1523,68915671629080378624761991),(1524,101716906541081),(1525,101167351849095),(1526,824254950485901447),(1527,1040432681274720431),(1528,69823878640316744065187990),(1529,309521584070576447957808676896),(1530,11437499272096421175318),(1531,824246153184993304),(1532,1053941280395296874),(1533,1026919682631098536),(1534,15705358383),(1535,981870484633411611),(1536,96768767647783),(1537,963870386016215063),(1538,98967590600800),(1539,711654509138894875),(1540,6862891406993494630427),(1541,1035926881885814886),(1542,15436021807),(1543,777516413555760094553181634604),(1544,118208976855191),(1545,15435825199),(1546,19647110815760756311769105),(1547,1099011913835569335),(1548,96218677239953),(1549,93469830922286),(1550,792729753027199111),(1551,15704457319),(1552,10551749296938616569873),(1553,788217356501598361),(1554,96768768655495),(1555,96768164479022),(1556,11812552750),(1557,96768433111086),(1558,11806208971938969419793),(1559,1425511),(1560,123315045737123898500644930),(1561,1425515),(1562,126458467663919),(1563,14020088509750865256508),(1564,15436054575),(1565,127007552839815),(1566,20771215915288153484462596383238602758),(1567,19647258389713345988182033),(1568,842268248410013742),(1569,15237406969485557424159),(1570,8338820125312871612444),(1571,1058448728514478119),(1572,96218609991815),(1573,15703998511),(1574,309519770017737215563647942678),(1575,788225053955334286),(1576,4421788142752551492939548494741510),(1577,6715326495140123959319),(1578,1040432130646196270),(1579,824255500577480846),(1580,106692167985821077882535953),(1581,101167352135814),(1582,981863890114289680),(1583,981853444753825856),(1584,86742825904327641916506138),(1585,299610809352780439751368302624),(1586,37782289463144991374442527),(1587,206716307021912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c12885b30749 0xe92539c60112b2 0xa1c0484c69920e 0x31a663483528123) (w 0x9443064c6b82ee 0x18360a889590bb6 0x31b6129825918d5 0x2d4a637c4a311ed)) (q (w 0xc406a806f03c2 0x31c645c8c3096a7 0x1e82639c3f70121 0x2bc07c4c75822e) (w 0x316e45b8c5a98ef 0x402108c211108d 0x14f41234101860a 0x472123c055043a))) (q (q (w 0x122a08ec5a70ba2 0x151c3a445d18cb2 0x6040c486ca98f3 0xbbc236859098f7) (w 0xd141a18b4298fb 0x2b86570872c98ff 0x32064ad82ef177d 0x3f256dc46d15b5)) (q (w 0xffc2b34c838162 0x128c4094c858522 0x46c2d64c879092 0x151c3c441198232) (w 0x151c3ef411b8fbe 0x322e0b587189913 0x1792646c23b17f5 0x22bc3a84c8f8d62)))) (q (q (q (w 0x5ac50f4c918fa2 0x5dc0b886f69927 0x5dc0c386ec992b 0x323e5ea8c8e992f) (w 0x326640780030ed5 0x213a64dc47b0f9d 0x1bd264ec70b08f6 0x12d43964c9b9936)) (q (w 0x1c2c2378808993f 0x327e64f884e9943 0x328e0ba81850dd9 0x328c36681710d91) (w 0x32961f48c3a9947 0x1dc43f789ff107d 0x2a2a4ffc8111086 0x324440c4ca793a2))) (q (q (w 0x1f4408b88189923 0x121e1b384869953 0x118a655c0e1034d 0xdec44b4cad86f6) (w 0x32c601481e4995f 0x32ce50f88610e3d 0x75c65ac2050a05 0x32de0d1853083af)) (q (w 0x2c6e62d81e11635 0x58265cc0db1535 0x2ee25bccb7901be 0x3445fb4bb980fa) (w 0xe76271839c97ef 0xe2629c2cb18a5 0xa1c1234039836e 0xa1e26e868a848f))))) (q (q (q (q (w 0x31420f1c4dd03c5 0x5cc61f468b8fd6 0x31460b98c14987f 0x91a0cec19d130d) (w 0x5ac5014247868a 0x26c60c089b0930f 0xc9a501c0db0345 0x8c54f4cbb916e)) (q (w 0x8fc5fd4a9f8b7a 0x24fc34e851e847f 0x32f606d89a88a3f 0x1f0a49bc1cf126d) (w 0x210a3dfc7bf08da 0x20fa65fc8490a86 0x19d2660c8450a86 0x2022661c59b0af2))) (q (q (w 0x1f22404c82708da 0x1ca2662c7cb0a86 0x204a663c7270a86 0x1b8a664c8110a86) (w 0x2d9c3904ccb80c6 0x333e2088494999b 0x2aba668c1090625 0x11b46024aaf88ce)) (q (w 0x26b2602c767177e 0x12744474cd380ba 0x1efc3e74cd587f2 0x33660e1899a99af) (w 0x1cea66dc21917f5 0x1b5266ecc95192e 0x6245b54cdf830a 0x61c3774b4d969a)))) (q (q (q (w 0x1eec0c386f496d7 0x3445a6816099c3 0x36449a4ce382ca 0x69c5e68c5a81b3) (w 0x33960388a30926b 0x339e2518ad5186d 0x19da674c0d10cc9 0x127453e4ceb8242)) (q (w 0x29f624d849907f2 0x1cea66fccdf0ded 0x117c0cf4c8b9916 0x1bba676c46708da) (w 0x10843204cef99d2 0x1bba210c48f091a 0x6cc5f440d981b2 0x36606c8c5b035e))) (q (q (w 0x2fa60c081770e19 0x5dc3a44c8b9916 0x5dc3324cf18fbe 0x338c5b54cf38ec2) (w 0x16dc2dd4b6b8ec2 0x338e01b808e8b77 0x3b267ac5430fc1 0x151c3c74cf797fa)) (q (w 0x33d667a87de8f1f 0x1514400846d13fd 0x27fe07680d90a8e 0x20f265dc21f1975) (w 0x147c368856109ea 0x199c334891712de 0x128c2bc83ff098a 0x13d61a68cbf1982)))))) (q (q (q (q (q (w 0x32ec27a846d0699 0x128c5b844f593fe 0x24d406c84f48a3f 0x13d43c7881089eb) (w 0x158465d8cc88ac3 0xbe461644f589ea 0x1e3e2a387c88ac3 0x27fe2bc833119cd)) (q (w 0x2aa25b8c5470ce1 0x23da554c1a70366 0x1d843ae867513fe 0x36427a819f08da) (w 0x27fe44488ae89eb 0x99227acaa909e9 0x1daa616c283039e 0x55c5db44f589ea))) (q (q (w 0x33e62a3883e82af 0x32ec67dcb7101d9 0xedc2954cfd9732 0x14cc24e879299ff) (w 0x15e41db852b0932 0x127456a8cc28f27 0xedc29584990a66 0x13543c987cd0662)) (q (w 0x33f447b87611732 0x3640cf44f589ea 0x13d655484f508da 0xf7a3c9c2750dc1) (w 0xcf46634ad5934a 0xffc5bb4cc3997e 0x1dac33a88f711aa 0x11b446a4cfd8206)))) (q (q (q (w 0x36627a80d919fa 0x13d626a83b7196d 0x36267ec33717e5 0x1d2206ccb9909ea) (w 0x2aa406c44f5971e 0x6240c386c881b3 0x34062a38cf0971f 0x340e3b0818119d5)) (q (w 0x14677807302c1 0x5943b08189030e 0x3b2677c0d90296 0x33be06c8cef1a02) (w 0x1b52680c1810ced 0x341663d871902fe 0x28b201bc0370705 0x2dac6794a2d80ea))) (q (q (w 0x1f7206cccef01b2 0x19ba5b5c74702ee 0x22441894cef81b2 0x2246314861d069e) (w 0x341e1db8abd13f9 0x26b426b837f09a9 0x2f345f24d09876e 0x34360ed84069a17)) (q (w 0x9ac136820319b5 0x2b5c20b89ea99b7 0x343e03e8acc882f 0x316c17180d1060d) (w 0x6cc0d781a1116e 0x2a340d38ae8860f 0x25d42cd4d1186f6 0x344e08189be92eb))))) (q (q (q (q (w 0x21aa68acb8515ad 0x2d4510486b98a6 0x345e2fe8d1098a7 0x339254dc0dd1535) (w 0xd744794d1981a6 0x346e198877e91e7 0x118a68ec9cf0f45 0x1b2a68fc023003e)) (q (w 0x1232690c17302d2 0x21845068d23822e 0x1bfc0b68742941b 0x5dc3f0416d9946) (w 0x1c12651c74b1042 0x22da692c7e1030e 0xbcc5494d2781ba 0x10f405d88589a53))) (q (q (w 0x1bfc0c186dc9a57 0x71c16a4183971e 0x18644514b8f85e2 0x30da696c5d91147) (w 0x289c3634d2f8d76 0x34944104a2782ee 0x1c840b487429a4b 0x532698cc8b0fb2)) (q (w 0x1a9c213490f921e 0x1a9e17a85a8884f 0x287e1978a4f143d 0x293e0c18cdf0fb1) (w 0x1ac266fc9cd06a5 0x2b92699c29f0432 0x34cc1904d35970a 0x77c46b4d338646)))) (q (q (q (w 0x34de45b86be91af 0x14224b9c12112e5 0xc7a69cc38103be 0x298a69dc8b70346) (w 0x16c42134d3d84de 0x1c340be86cc884f 0x28c60698a308d9b 0x1d3a69ecd3d06a5)) (q (w 0x1cda69fc82502ee 0x1b326a0c7ab02ee 0x269c30f46cd9a42 0x2dd40d149a78626) (w 0xb9414489849a43 0x26160ee8acb05c6 0x1cda5f6c01f17d9 0x2f8a435cc0310d6))) (q (q (w 0x4343bf4be38052 0x300e48984508eff 0x30226a1c02103cd 0x23ea604c14d10c2) (w 0x7c54f4d458762 0x351e68f8d10953f 0x2be2519ca330ce5 0x1e7a6a4c8af10ae)) (q (w 0x4240a74d4b81c2 0x2f7e0928bde9a9b 0x107e20f80a50c5d 0x18be21680970c5d) (w 0x25a2005c00b03e9 0x25c0a641f5960a 0x19d204bc0b701e6 0x62405bc6e516ba))))))) (q (q (q (q (q (q (w 0x5dc3a681870e0e 0x353e0678674960b 0x522582cb050fc5 0x45c40a40898112) (w 0x2c1658288228293 0x2cea6a8c2ef0f69 0x15144224d538606 0xe841cd89fc908b)) (q (w 0xe860f688b88737 0x122a4fec353069e 0x1aa44fb4d558946 0x27de0ed88a08d53) (w 0x22da6abc2950fad 0x25b41f34d599782 0x356e070876092db 0xb826aec0d90fc9))) (q (q (w 0x24fc24546138c26 0x7742844d5f8ca2 0x358e014896c9ac3 0xb726b2c0dd0ec1) (w 0x300c0a94d678606 0x35a61ff849082a7 0x2b326b5c28301d9 0x86c52b4d6d8006)) (q (w 0x23bc53d4a579ada 0x1bdc05f87a29adf 0x8e411783149ae3 0x27364e68d1c9ae7) (w 0x3b268ec29105ad 0x9dc2d84d758c66 0x27fe08b89fe9aef 0x35e640f85431041)))) (q (q (q (w 0x30266598c090f81 0x34f2659c16f1a55 0x11cc5384d2b843e 0xebc321821494e3) (w 0x190e10d8c4e875f 0x3b2627c16f140d 0x35f64b48d7b9a56 0x24a6bfc3b70935)) (q (w 0x236a6c0c06d0062 0x1312019c03301aa 0x1ec07648db8946 0x36166c080ec9b07) (w 0x24a433c867029d 0xa145c24d8787ee 0x362e1f8808e9b13 0x236a6c6c25905a9))) (q (q (w 0x32d452f4a5594aa 0x350c13241d383a6 0xbb44ac4a5f84d2 0xab615685aa996b) (w 0x2f026a1c4a5091d 0x7cc5474d8f83be 0x9bc285886c951f 0x2a6625d8a9890db)) (q (w 0x30726c8c07307c9 0x146c2474c1d80f6 0x12d45f94d938b3e 0x14ba6cac7ab1242) (w 0x28e418a85330416 0x2f040764a39866e 0x11a423586389b2f 0x366e23784c89b33))))) (q (q (q (q (w 0x11bc26489230529 0x129458084c69b3b 0x350e0868d429603 0x1a9a6cfc5430f65) (w 0xd441a7827704f2 0xfac1f6892c8d4f 0x368e584894a9b43 0x357a6d2c859069d)) (q (w 0x1eea6afc6d107fe 0x1cb26d3c7cf05de 0x18026d4c7e502d2 0x36ae3da874d160a) (w 0xc4264acc950fb1 0xf1630c8925078a 0x2fd24d5c9ab0e41 0x28c2486c44f121a))) (q (q (w 0x10742044a3180e6 0x2c8220ec44f08a2 0x211407643b5876a 0x36be44a88049b5b) (w 0x36ba6d8c32b0359 0x36be41980b50196 0x3b2569c3cd15a5 0xedc42a4db384da)) (q (w 0x36d603e8daa90ab 0x87c13481fb1141 0xc141818c989b6f 0x22604580889933) (w 0x1802045c21f01d9 0x126a6dcc0cb1806 0x1ac225fc499097e 0x5bc64a4dbb84fe)))) (q (q (q (w 0x337437f8743192b 0xd444728c369b7b 0x16e1e9805a91cb 0x1f8c1e9cd570fa9) (w 0x36fe5ca87429aaf 0x14b25b5cb6b1039 0xa746b34dc1843e 0x370e15085e49acf)) (q (w 0x2d41a788590e9d 0x2166577898905ca 0x2d41a786630e9d 0x198e577898905ca) (w 0x2bbe0fe897d17f5 0x371623780bf089d 0xf925dbc07d176d 0x2a121e6c3e7079a))) (q (q (w 0x1fa0f2c1e51962 0x157c61b4a859612 0x24941898cb19a46 0x45c2ec8619127e) (w 0xf92691c4a3115e 0x1943454dc780ea 0x21644d688db012e 0x3b45d3874f0cc6)) (q (w 0x38401380db003e 0x172c46e8989126e 0x754101812f0bae 0xd1c31186270c52) (w 0xca41618abb0006 0x1c15089330612 0x27b442787e505ca 0x2e9a331cbe501d6)))))) (q (q (q (q (q (w 0x237426484671a96 0xfdc3738d7d0c52 0x2f842948a6907d2 0xb9468580eb0cc6) (w 0x30ba331c7e517ca 0x4e433187091692 0x198e68582a11082 0x141c00f855312cd)) (q (w 0x1a2e0f0837f1312 0x62469f8cb90dcd 0x198e3f2866302ca 0x14a43298c7f17c1) (w 0x32e45348c9717d2 0x21660bb816507ee 0x2164364878d1661 0x1b260b28189030e))) (q (q (w 0x2cc40c28bf71351 0x2d1242cc1650daa 0x322c3298303048e 0x1b2442c8cb919ba) (w 0x2622123cbe502ca 0x30ba329c029004e 0x24de3ef86c983b6 0x262400f88a1185d)) (q (w 0x4e43ef893713db 0x28cc5f049379a16 0xfa42948a338992 0x7c5d383e507ce) (w 0x2f9417280d501c2 0x11b45194b498ca6 0xf9c1f4819f0a52 0x76c01081e51476)))) (q (q (q (w 0x24dc5a482e303aa 0xa844998663048e 0x1a2c09c8be505ca 0x79649a86531a16) (w 0x207c4f686c9103d 0x342c345813903ca 0x2f5449841e5926a 0xa844fc823d15de)) (q (w 0xb8c58582c303fa 0x13120fec2a105ba 0x1e40b1423d88da 0x1dc06d8162848f) (w 0xc1416c42a1824e 0x8fa329c0d503aa 0xfe4621423f89ca 0x1a2e06a8ce88cc7))) (q (q (w 0x2bc2498c0eb1929 0x136c547419b8336 0x107e1ad841e89b7 0x108249ac19913f9) (w 0xd242f6442189be 0x9d442f814e8bdb 0x33c5b6485f80c6 0x25c60918970926f)) (q (w 0x2d3a4f6c92b01d9 0x26dc39b49f988da 0x27f613884da936f 0x28ce39d8adb0e85) (w 0x19f2547c24f0749 0xbcc5a7467d84de 0xdec6578a8c95b7 0x2bbe5758ae91612))))) (q (q (q (q (w 0x179a578c10d0e41 0x1bf2585c273056a 0x131c2378ca10946 0x1f0a5a4c4430992) (w 0x33c440f4b6d99c2 0xcc469688b097cb 0x1bf405d87a89163 0x1c2c4c787b897d3)) (q (w 0x1f3a621c827109e 0x29e263fc6f505f6 0xaac05141fb83f6 0x29e669f87e48557) (w 0x1e82645c9b70e9d 0x10ec2c34c959b4e 0x32861778af88b0f 0x1f42670c1e704d5))) (q (q (w 0x33a64a88717067a 0x1b6a696c2831b75 0x63465c4d3f84ea 0x126420a849a9b4f) (w 0x2ae19880aa882b 0x78a24dc3bd0c81 0x8fc29846418472 0xdfc3b0423f8a56)) (q (w 0x359449d4dbb87ce 0x12241dc4dc981da 0x373623687e49b97 0x372c1f3836d089e) (w 0x128c2638667122e 0x2d40b280ed00fa 0x336416a4dcb8faa 0x6544e684b91726)))) (q (q (q (w 0x12e449b87608973 0x11341fc81570f46 0x19cc3338611122e 0x372c3eb8dcd0992) (w 0xfdc1f78dc90faa 0x1f7449d80b5134a 0x1464076807d07d2 0x77c67a415782ca)) (q (w 0x2ef44eb44b99336 0x1f9a49bc07d07c6 0x1f84124815782ae 0x275e3b089370fb2) (w 0x49c24984d31335 0x134e03e876113ae 0x2ef43f081570fb1 0x92449d88d31afe))) (q (q (w 0x49c03e84b882af 0x221c26344b982ae 0x9b43ec83370416 0xfa4014849d0fce) (w 0x12e45cd89ad111e 0x1eec081807d02ca 0x55c0918719024e 0x9c4d6899a8973)) (q (w 0x12e44d48887804a 0x1d8403e8157024e 0x9c4d684d282af 0x55c03e87611276) (w 0x14ac20784d48973 0x9ac4cd8551134a 0x24dc1f3837f0052 0x49c3b081570926)))))))) (q (q (q (q (q (q (q (w 0x55e25c807d0fba 0x58409388870ec1 0x55e03e815702be 0x12e627784f91331) (w 0x1d84269c5591709 0x13e603e816107ca 0x58427c80270ec1 0x69c57544f980fa)) (q (w 0x3b42a387df01ba 0xffc4cb87e6910f 0x24de3dd82910fca 0x21663ec88590ec1) (w 0x12449b83090239 0x12343d180c5019a 0x25bc42c8d570916 0x5d4333891711d2))) (q (q (w 0xfdc36a84c302fe 0xffc221855d07d2 0x1f643f2846d0262 0x151c2a287d70ebe) (w 0x247a08ec7d301da 0x229462d41758512 0x1a4c450417f8606 0xcc4148884c8987)) (q (w 0x2f12349c315062e 0x4c43e048a587ae 0x1d6c3de87cd0f86 0x26665ec884c926f) (w 0x275e3d880cb0e91 0x1c843ec817d0db9 0x33a43dd417d9a0a 0x11344898c089727)))) (q (q (q (w 0x2f6603d8854978b 0xc44023822b0335 0xbec3a74cd98626 0xe341194d058dda) (w 0x372653286648467 0x67a5f0c22517c1 0x372e233846d17ba 0x148225bc3c7096d)) (q (w 0x19642474337866e 0x42c60387168a43 0x29c2085cbff0f82 0x292c0a649139226) (w 0x1f9421e87089497 0x2c8e59186fc887b 0x2ffe3d181730da5 0x1bb2603cc750f51))) (q (q (w 0x252263ac74f08e6 0xbec38c4dcd86f6 0x131c11984c49b9f 0x188c3338351069e) (w 0xcbc2ec85d70ba6 0x20940c486e68467 0x373e6e786ea9ba3 0x374e206847f08bd)) (q (w 0x2aea6eac8df11b5 0x273e38487e5139e 0x1bac37f81810ded 0x5e60bc87208dd7) (w 0x375e3d58a410e85 0x37661db854f0a5d 0x1f41368d630209 0x2c641cd836a9bb7))))) (q (q (q (q (w 0x17462387ba8737 0x232443082d5188f 0x1f9a6eec5e10c22 0x37743398ddf91b6) (w 0x24c44e687e508f6 0x377637b87a30176 0x2fd40088041023d 0x23240a6809705aa)) (q (w 0x1ad42f085cf0c22 0x1f9c2bc8b330b1e 0x24c423d875f0fa6 0x2fd462340978176) (w 0x178430888c905aa 0x19cc04b411f8176 0x1e8c3f28ddd023e 0x1f9a04bc6f7139a))) (q (q (w 0x1ad44c7811f8af2 0x37761c8862e988f 0x3cc16a801100ca 0x1844464814d01ea) (w 0xf0462385e10b9e 0x1f4c3ed84c9098a 0x2ec498847b0ebe 0x18446c688c880cb)) (q (w 0x3b403286730bc2 0x1f9437b80bb012e 0x3b2032c9cd0f46 0x10fc18a409784be) (w 0x24c64ee87e6887f 0x277660c8b3f0345 0x311e3ef85471b05 0x8e010802316aa)))) (q (q (q (w 0x8f43f24d8d8ec2 0x2ffe5ff87369bc3 0x40c6f1cbb30fad 0x18040a6886100ba) (w 0x15926f2c0cb0fba 0x2e5c1b545658af2 0x16dc1884b9794a2 0xf5c4384de78ce6)) (q (w 0x2ae43b943d79592 0x1b1c29481030e76 0x23a4134826b144a 0x13ec2a3866701da) (w 0x13ee1d584a308da 0x359439d8dbd0db1 0x116c232847f016a 0x13ec3ea840d0fb2))) (q (q (w 0x359403f44fb8fb2 0x29b61f38a6d08ca 0x29b42188d1f0ec1 0xdf43b04a6d87ce) (w 0x141c6c684d49573 0x2ae41f38a6d04c6 0xfdc3ee89a50aa6 0x98e2a6852b0a5e)) (q (w 0x15342a983d71911 0x1224251811c87af 0x18c50e411d8fb2 0x1b543ec873b1662) (w 0x29b44f38dba94db 0x1d82536c10307d2 0x11b453680ed0c0a 0x14ac13184d50faa)))))) (q (q (q (q (q (w 0x1f642ac83b7157a 0x1f741f983f70fca 0x7746ae4a6d8a9a 0x1743d1826b03b6) (w 0x19cc2f08a1d14f6 0x2ae63f2846d0992 0x33d46db8de50f75 0x180402e826b03ce)) (q (w 0x19cc2f08d5d0f46 0x2b263f2846d0992 0x24b429b80530bd5 0x16842d785a91862) (w 0x29402f82e906de 0x18041d2839f171e 0x1e8c1d580cb165e 0x70c01481db07ce))) (q (q (w 0x2b24003807b04d6 0x1d7c3e987db0fbe 0x18442f0866d0fce 0x132433389170ce6) (w 0x14e55c87e508da 0xeac31a85350a45 0x16a428083e70996 0xbc41b685a10b4a)) (q (w 0x29402f806105d2 0x2cbc30083a5073e 0x77410587a30196 0x1f6c13582690386) (w 0x9243f3875f0fa6 0x245c33986110bc2 0x11b426486670d0a 0xf6c4a440a589d2)))) (q (q (q (w 0x29402e86010f46 0x11b426486730bc2 0x106c02940a587d2 0x2cc455c80a5134a) (w 0x15641f487dd0e76 0x1b543f287d90aa6 0x168c27d8d5680a7 0x58c4e980b50706)) (q (w 0x1f7c3ec846d0886 0x1eec0ab87d704d6 0xeac29d40a5936a 0x33d40528103144a) (w 0x26941f981570fae 0x245c22187e70fba 0x11b4264866711d2 0x9ac3ec83e90fca))) (q (q (w 0x1d82052c07d0ab2 0x61437b82e9967e 0xdbe36a87d902ca 0x2943b080771701) (w 0xfdc2ac805306de 0x269468a876080a7 0x156402987d50fba 0x2963c6876080a7)) (q (w 0x1b5459881850dee 0x6163ec816507ee 0x1f8c536811d0fad 0x1f9c2a287e107ae) (w 0x225208ec05301da 0x1f843ef826307b2 0x3b43ee85450a8e 0x37c443436f80a6))))) (q (q (q (q (w 0xedc62f43d786de 0x1f843338263098e 0x2d40a885450bae 0x18c08e87d506de) (w 0x3b43f387d907d2 0x61636a818500a6 0x61439d805307ad 0x14e1fb811d0faa)) (q (w 0x1ae03580cf02b5 0x28f208ec1db03f1 0x3b20adc76100de 0x1f7c2a3818583f2) (w 0x1bc0ad837f0052 0x32f46de415b8ec2 0x12ec447426382ca 0xd945d9840f0252))) (q (q (w 0xf5e08b849086df 0x3b21ecc3ab07fe 0x1d8462583db9a1a 0x14ee06d824689f7) (w 0x168e08181170e76 0x377a2d2ca250fcd 0x11bc2d288e90cce 0x4ac0c586f70fb2)) (q (w 0x36c65e893b02ca 0xedc3eb85a30756 0x32322d2c7610f76 0x35432982d90606) (w 0x2a8418b86f70512 0x82c3ee85e10b6e 0x194e14e8d2c8bd7 0xfe41ff87e30aea)))) (q (q (q (w 0x1cec2f586610922 0x14a43eb85a30b4a 0x1b543ee83ab076e 0x2f0403d826b0f76) (w 0x169627d876103b6 0x1bdc141817f1919 0xc5c30e85b51542 0x1eec36a87dd0512)) (q (w 0x2f04105807b04d6 0x37820bfc76103b6 0x19cc3ec88591786 0x9ac3dd86d50bd6) (w 0x1d840ed8bc100f6 0x19b602989e28bd7 0x1f5c33685eb0e75 0x5fc17145a58b4a))) (q (q (w 0x55c4d6873b004e 0x1d8403d81db0b4a 0x168c6f1417f89f6 0x1ec0bf87dd0206) (w 0x5fe27d87bb0ec2 0x46c2d1c05312cd 0x8401182a68237 0x13ec0bf811b003e)) (q (w 0x47c2c640238ec2 0x1f942b3896f0d56 0x142c26582e50512 0x19fc5428beb05c6) (w 0x279c00f8021188e 0x7943f183ff0ec2 0x168c64440218046 0x56c3b080ed0042))))))) (q (q (q (q (q (q (w 0x27da010c7d70faa 0x14c534411b80f6 0x1d8408d8021076e 0x863ea815b0046) (w 0x794266864f19e9 0x1d840ad80230042 0x150c38140238faa 0x188c2eb8c4f0e0a)) (q (w 0x494366835309ea 0x336c4be83030206 0x14e135826f05ca 0x1c0c42089a1103d) (w 0x1c144d08820823f 0x2e8c08f8543108e 0x3545de83e91166 0x9ac137829b05b2))) (q (q (w 0x46c266864f00f6 0x35b208fc1db03ca 0x2f0410c811f0506 0x14c0ed807b04d6) (w 0x193c03d81db0542 0x14e0f2811b099a 0x193c4158543105d 0x47e0f2811b099a)) (q (w 0x193c08f80530699 0x14e0f2811b099a 0x2ff208fc1270a75 0x3b40f284cd0c9e) (w 0x19fa0adc02300a6 0x5fe1db8a690aa6 0x1c9c42f833d1085 0x40c07685470dc2)))) (q (q (q (w 0xedc20a81250d9a 0x3b40ad817f18f2 0x47c0f2802300a6 0x14c418e82e280a7) (w 0x105426a8029004e 0x7941db817f135a 0x10c407d415b80de 0xa40fc8cf682ff)) (q (w 0x1334327806f07ca 0x14c1fb81e502b6 0x210c19e872680a7 0x35f45bd858c82b7) (w 0x1a8c4b7862b0d56 0x158c1ff8b288543 0x25a2150c2a10ace 0x209458183ff0ba2))) (q (q (w 0xa8615088170dce 0x21344b4846d1ba9 0x2054372884b1046 0xb9414488b30542) (w 0x7c5f583ab05c6 0x154c4b38b2714d2 0x133408d80ed033e 0x19fc327850b0996)) (q (w 0x14c0f2802303c2 0x10c63ce80ec8543 0x1aa43bd8b3717ad 0x27041bb807b003e) (w 0x135428b855306c6 0x14c10384e303ca 0x2f3c3fe44fb8542 0x137c26c880d1062))))) (q (q (q (q (w 0x168e23684488a77 0x2fac5f1855307c9 0x8245eb44fb89f6 0x294c5f3801905b6) (w 0x642a3882a8033 0x46c0768559166e 0xf341f283e70772 0x13540298beb17c6)) (q (w 0x6627d81e50542 0x2f440c484a313f1 0x203c40e883b106e 0x18ac6be42098dbe) (w 0x8f42bc86731982 0xa6c53f44fb93f2 0x76c08d8cdb12da 0x13ec420411b80f6))) (q (q (w 0xa6e25185470dc2 0x13ee0b28cbd1661 0x304c61c829b1869 0x82408d80ed09f6) (w 0x67c00c82e503ca 0x6615080530046 0x200442081e9103d 0xb8c1038bd68237)) (q (w 0x62104c4e305c2 0x5bc3a7429b87ee 0x151c381416f8e12 0xdb46c88c788543) (w 0x16961ff86d114e2 0x245c35589f31871 0x24e467c82fb0b4a 0x14c00c8ba7186a)))) (q (q (q (w 0xa6c60680230542 0x210a2d2c1e501da 0x11b467888eb0946 0x30342a3881f129e) (w 0x2d741fb8a690756 0x14c61a80530032 0x16940f280ed1272 0x14c14d896680a7)) (q (w 0x1bc08e801900de 0x215c43040538032 0x18c374411d95f2 0x169600f89948537) (w 0x17463a48c651021 0x2b4c12245eb8a8e 0x1bc1be88ad07e2 0x59465c8b6b0062))) (q (q (w 0x31da122c0d515ae 0x10e4044466d8606 0x23c1f880b101f6 0x15604680550482) (w 0xac05883770905 0xc0ea80330202 0x34c45b5866d00aa 0x1bc0188245197a)) (q (w 0xae06a816509f6 0x27aa019c43702fd 0xac131405581c2 0x27a415e8a368057) (w 0x23610f8d8e8113 0x34c40c38b5d0dd5 0x29ec386410182fa 0x127424c8b6482ff)))))) (q (q (q (q (q (w 0x2d942088b0683ab 0x18a446e83ac848b 0xaf6080867684c7 0x1c9a1bbca65033d) (w 0x98c1a743ad8a8e 0x98e39086770202 0x135a21cc0cf048d 0x1514393872909a2)) (q (w 0x2b82241c0ed0a8e 0x339c4fc8ce91b86 0x404397871f12ca 0x11b422186770e32) (w 0x30c226bc72d0e42 0x112445e8385126a 0x2c1c19083f90512 0x11b4397871b0e46))) (q (q (w 0x5fa27dc72d0e42 0x245c27d8103024e 0xca431585e10c22 0x241443d86b50d56) (w 0x1c5457089f90b1e 0x19dc38c81011a16 0x135c396872108da 0xb84364872682ff)) (q (w 0x2b8426bc0d51206 0x33a448282e51b9e 0x19dc38c810102fe 0x5fe396872108da) (w 0x1cb417284d71b9d 0xe1404e8c3c89af 0x113411e84c9008e 0x237418983110892)))) (q (q (q (w 0x188c3148617122e 0x135c57044fb88da 0x33a427d8af909af 0x1c6c38787230e2e) (w 0x1c84080872f000e 0xa2439686770e32 0x15dc2b683f90ade 0xdb462244fb82fe)) (q (w 0x112463e81c309e6 0x240448b8869117a 0x11b438c86230c4e 0x136a336c72d0e42) (w 0x112463e84f30712 0x184448b8869117a 0x131433986670cd6 0xd3c1a9833b0b2a))) (q (q (w 0x342c38a8ae10cda 0x15b414483f909f6 0x5fc2bb857f0ade 0x1cbc396870f08da) (w 0x19dc38c87210202 0x27402485a082ff 0x1c7c4b28a2911d6 0x16a445f8a8b0822)) (q (w 0x22f416981ed016a 0x1cb438d870f0e46 0x67c3908101000e 0x1cbc19d833902fe) (w 0x33a46858ae10e2a 0x1312279c7190cee 0x240446e86ab166a 0x1cbc39684f30c1e))))) (q (q (q (q (w 0x342c57087210202 0x13ce38c867719d2 0x333468f80d71475 0x299227dc72508ce) (w 0x219446d456d994e 0x1c84080872f09e6 0x15b4208871f07f2 0x342c570817f033e)) (q (w 0x13ce38c867719d2 0x23ac27980490145 0x254419c84fb1452 0x404003855d0e36) (w 0x25941fc87190e42 0x19dc2b684110e3e 0x126397817f033e 0x23a424583ab04c5))) (q (q (w 0x1241fc834f0c46 0x104438f810112ca 0x5fc0cf86770ada 0x1c6426b87210e32) (w 0x3640f340498cee 0x1c4a0bfc01b03fe 0x2a3c30041ff8a8e 0x18ac2f0861106a6)) (q (w 0x19da26bc6b504c7 0x101c38944f381aa 0x78439489890a8a 0x30920f0c04909a2) (w 0xa742a387131a5a 0x784393872505c6 0x101c0ed81fe880f 0x16920f0c1e10e4e)))) (q (q (q (w 0x314436581ff87ee 0x2e12203c0b50e32 0x1c3420387130a96 0x35401380db1b9e) (w 0x19dc39681e1003e 0x1c6415e872083c3 0x101e2918728857b 0xc7c1d585290416)) (q (w 0x165c1948685092a 0x2414355849d12ca 0x132c396858f169e 0x2b8439787210092) (w 0x15c42bb871903c2 0x119c2368376892b 0x241424a8ce886ef 0x1cb42b8857706ee))) (q (q (w 0x1c640f08ae10e42 0x112403b88a686ef 0x188c38e8483122e 0x2be46e584110926) (w 0x1cb438b81290256 0x784570872f0e42 0x120e1fc86770e32 0x124e1318657165d)) (q (w 0x1c8438f89651451 0x1c34249871c89f7 0x1c5427d81270822 0x40c38c81e115c2) (w 0x1e7c0cf449387f2 0x120c249846708da 0x1c84396867706ee 0x1e7c33b4483857a))))))))) (q (q (q (q (q (q (q (q (w 0x119c236819f09f7 0x101a291c7210e5a 0x164c0ea83ab0a52 0x18a434288dd098a) (w 0xca41a789050c46 0x1cb419383210416 0x1cbc39080490996 0x75638c81e115c2)) (q (w 0x112400384ef06e1 0x17a438e863d0cee 0x13141c784b1048a 0x21a446e85910992) (w 0x189c314857d122e 0x33a457c89050c46 0xfe429181d50e2e 0x1c84396871b0e46))) (q (q (w 0x1c640f08ae10e5e 0x19da0eac483057a 0x75615e81d506ee 0x22dc03b82510e25) (w 0xd4c45e870d02c6 0x19cc315861104c6 0x2b8438a8b07098a 0xa2415e871903c2)) (q (w 0x1240ea856b19da 0x17ba122c72d0e42 0x7cc2d484f104a2 0xd4c45e85910676) (w 0x18ac3088869069e 0x2d3c339866b0afe 0x260c57c4263898a 0x2594093871719d2)))) (q (q (q (w 0x19dc386800704c6 0x1c8c12281031482 0x2b8438a872f0e1e 0xa2415e871903c2) (w 0x1240ea856b19da 0x19da122c72d0e42 0x15ac122819f13d6 0x98a024c04903aa)) (q (w 0x1c0808901170e 0x1c8c14488b705a6 0x1cbc390872d0e1e 0x1c640f08ae10e2a) (w 0x2d02080c049016a 0x75632b89170c56 0x33a419084930929 0x91608087190652))) (q (q (w 0x754208844d0e39 0x12405a872f12ca 0x24142bb857107f2 0x784570872d048a) (w 0x237426281010e32 0x1c84122834f0c52 0x40638c81e115c2 0x67c0f0c0d70ced)) (q (w 0xaf4080846d16ce 0x12639687210092 0x2d9c0cf81e109f5 0x406233872d08da) (w 0x188c222896f132d 0x40439041e1897a 0x91606d86768203 0x124029811f082d))))) (q (q (q (q (w 0x19da08fc677048a 0x47c12280491566 0x1cbc674873284c7 0x12439581010e5a) (w 0x101e5f5867686ef 0x1c4c1728b1b0759 0x1cc0be426384c6 0x98c1bb816502c2)) (q (w 0x47e1228719023e 0x49c4b78b13092d 0x1aac24e8965142a 0x163c5a7832919d2) (w 0xaf43978a810e66 0x1cb4024872b0e42 0x1c6408f8ae10202 0x331c3188676823f))) (q (q (w 0x1ad43158d2b099a 0x2a04399858f19d2 0x1cb4024872b0e5e 0xaf638c82638202) (w 0x2aca1bbc4f30c25 0xddc570448381aa 0x1cb415e82e51b9e 0x240c1d642bd8e32)) (q (w 0x373c17287130cee 0xaf438c8ae10e5a 0xfa45cd872886ef 0x2d3c43d854512ca) (w 0x1c4c1bb87211502 0x4043968049057a 0x1ca427f8676857b 0x21ec2a2896507d2)))) (q (q (q (w 0x1243908a81169e 0x1c4a024c1010e5a 0x12638c804904c6 0x124172840715c1) (w 0x47c6988719057a 0x40603988948093 0x47e56784591581 0x2962131c8df15f1)) (q (w 0x155c34a42bd8206 0xdde1bd8b1515d2 0x288c1d6c0251475 0xdaa203cae915d6) (w 0x1e40d34493879a 0x124a24ac4e1195e 0x3232249c37b15fe 0x2ed417181fb0576))) (q (q (w 0x11ec43b41fb84ba 0xd4448382d684bb 0x24ec0e18165016a 0x2102279c26d11a6) (w 0x13cc2a187b71296 0x1d3c137884700fa 0x82c3a787e51256 0xc3418781030422)) (q (w 0x1840ec42118f9e 0x19d2186c151029a 0x11b4599430f80ee 0x13ee1bf867489e7) (w 0x19d2291cba90991 0x13fc33a454b8f1a 0xfdc2b6c8450ad7 0x128c42645938f36)))))) (q (q (q (q (q (w 0x165e68888048b2b 0x119c5d48d171009 0x3dc04a80ac8bdf 0x136c1cb857d01ea) (w 0x9742c785c51426 0x212c15a8b0b05f6 0x20c43bc8271109a 0x18ac27488150f36)) (q (w 0x19a449286730b9e 0x61c262866b10d2 0xbec42542718fc6 0x18ac138835309b7) (w 0x1f8c0c384c50ce6 0x1e6c67c88150b2a 0x15f623d884a84e3 0x9c62c9870704e2))) (q (q (w 0x133a26dc4db0fc5 0x163c2c8842b0d02 0x21a446e84c51096 0x136c4b486270c52) (w 0xfa41f583ed0bde 0x1c1c0c388310fe6 0x20fc13886e50fc6 0x7d2267c79b0a8e)) (q (w 0x7d60c382fb08f6 0x1e6c26784db9096 0x9c437287e30e0e 0x2b44d88582899f) (w 0x18e431b85c70d4a 0x212c21680950b1e 0x17bc26280f501ee 0x1fcc1f483eb07da)))) (q (q (q (w 0x21a401681ab1062 0x18a446e86270b96 0x1b942a3883f12d2 0x9c426782f7030e) (w 0x136c3f1879b0e0e 0x1f8c3cd82710dca 0x2052016c8230e0e 0x11b458288db0ad6)) (q (w 0x30ec33a40959046 0x1e6c2a3883f07ee 0x40c19e885e81ef 0xfcc54c8abd0e56) (w 0x1e6c419884d076e 0x3dc37287e3160a 0xbde081885e84e3 0xfcc4268abd0662))) (q (q (w 0x20cc13887cd076e 0x3dc37287e3160a 0x1fa138cdad0f36 0x52c1388b9b09fe) (w 0xf8a138cdad01ee 0x3dc0a58a6900fe 0x23f41948752885b 0x208c2518993126e)) (q (w 0x20546d6851904ea 0x3dc37282710a8e 0x133e3cd87e3160a 0x19cc00c85e11b55) (w 0x20142368095099e 0x212c031814b1046 0x20544268c650f9a 0x3dc37282711b5a))))) (q (q (q (q (w 0x663cd87e3160a 0xecc00c88731a2d 0x36b40168833085a 0x663cd8547107e) (w 0x29a449f83ab1449 0x40c61086750bb2 0x2054411884d0032 0x2c1407b86e504e2)) (q (w 0x45400540198f36 0x21c15a833b013a 0x25a41a88151029e 0x18ac2f085c1124a) (w 0x128c26386730cd2 0x2134005c06304ea 0x9c440a801907d2 0x1fcc3bc80f70dca))) (q (q (w 0x2c14411879b1062 0x62c54e40198fc6 0xcc419e87cd0e56 0x1d3401687e30652) (w 0x62c2a540f78032 0x131c25a872b04e3 0x3dc1a8862911ba 0x1e6c1fb86e504ea)) (q (w 0x1f8c5828823005a 0x21341f480190e9a 0x212c04a8596885b 0x151c233883f164e) (w 0x1d34411881511b6 0x18a446e842d0032 0x2c1407b8351108a 0x1e6a04ac79b0fc6)))) (q (q (q (w 0x2da07bc42d0ada 0x1e6c07b809504ea 0x643a6802d0fc6 0x2dfc33a4019909a) (w 0x19d2016c019061e 0x7e40ca40958c62 0x3de1a887e2816f 0x33042d285570a09)) (q (w 0x2e140128027099a 0x2282216c6750032 0x19d4267c025003e 0xb52216c019085a) (w 0x2f641b544db85e6 0x20cc6bf840b0cea 0x152e4028ad10032 0x2d450181510e99))) (q (q (w 0x185c1888289123e 0x82c1a786230bae 0x9ac13282e500ba 0x6426a81dd13f6) (w 0x3de13780f68ad7 0xfc028851d0bed 0x15b609b859f045a 0x1cac42684b51045)) (q (w 0x164e5d988148b07 0x8b401f8051075d 0x24fc09b8315091e 0x2ce201fc5d30c32) (w 0xc4c6b98215013e 0x26644604051862a 0x14cc42683b7102a 0x13545be83ab1b82))))))) (q (q (q (q (q (q (w 0x4ec19481030032 0x640468674826f 0x53c3a6408d826e 0x4de00c805d00fa) (w 0x4ee09b8daf0299 0x33040ee8d511095 0xa433a422d8032 0x78a116c22d135a)) (q (w 0x167c1de82350a36 0x289425182b5098e 0x205215ac34f03e2 0xd3c13582b5045a) (w 0x237431186bb026e 0x187430b85b50cbe 0x41c198826f062a 0x643bc88230fc6))) (q (q (w 0xad605f8804845b 0x354a116c22d1099 0x1ed456583af860a 0x2d405e80cb0e0e) (w 0xbbc63545958032 0x170611687cc8b2f 0x247a2e3c46d1095 0xcc442645ef8576)) (q (w 0x34ac57c87cc8c73 0x36231ecb050032 0xbbc3da89fb0c0e 0x643f1863d05ca) (w 0x19b6177863c8c0f 0x6417586130f69 0x362309c42d05ca 0xf9233bc1db03ba)))) (q (q (q (w 0x36d227ec26b09fa 0x19d2340c01900ba 0x1a5600c86858c0a 0xedc1be807b07cd) (w 0x27d450585308d4b 0x1f8c4aa83508d53 0x20546a186610c56 0x9b435483ab076e)) (q (w 0x9bc582801900fa 0x2ad2364c12f0612 0x20144aa85c70b06 0x1f44a583770fc6) (w 0x4bc36484cd1982 0x160e184826f0032 0xddc3f182b51211 0x9b44a581c30f6a))) (q (q (w 0x642668cc100fa 0x289215ac26f160a 0x2c144268afb0cb2 0xeac1db88150fc6) (w 0x6403e826d0d52 0x9c438382b504de 0x8b410585830e56 0x48451b4271960a)) (q (w 0x119c5c642b58686 0xc3c0ca89c31142 0xb415f884d0cea 0x2d643f1842d063e) (w 0x6415a872b043e 0x2341878160805b 0x2cec15a802d0112 0x64141827f050a))))) (q (q (q (q (w 0x25b2016c42d04de 0x1f449d812709f6 0x64216802d1982 0xc3c6a78162805b) (w 0xb43e682710206 0x148c40240898032 0x19d45de8b6f07d2 0xbb41a9862911ba)) (q (w 0x1c1c5db87b50fc6 0x40c18781630112 0x9bc01687cd04e2 0x19d2016cb050032) (w 0x22600c802d170a 0x82c58281030459 0x64495821f0f9a 0x234044893a811b))) (q (q (w 0x3302044c02d0032 0x64044808d8d0a 0x23400c402d805a 0x1f3408b85928113) (w 0x29ec6d5805d136a 0x1d3458280191066 0x2363da8089005a 0x201400c8d351a21)) (q (w 0x2f1c00c4163811a 0xed440a42718112 0x1f3408481170e56 0x1c1c439848104e2) (w 0x2c14419814f1192 0x1ed4044802d0e9a 0x2360b1808d100a 0x20cc5d981490275)))) (q (q (q (w 0x1744da87cd160a 0xb43a68019011a 0x212a046c7b50112 0x22409dc84d0c0e) (w 0x23604685d70c46 0x175c2a5859502a1 0xcc440a86230ad6 0x8b442681170c7a)) (q (w 0x1f8c016874d160a 0x9ac02e89fb05ca 0x87c3e6821b0416 0x22404681dd04ca) (w 0x364425408d8032 0x52600c808d0f3a 0x175c40a86810a95 0x19b417786231a92))) (q (q (w 0x2134016874d160a 0x212c02e87cd0f6a 0x205408b822c82c7 0x20cc1348bb30416) (w 0xb43a68b050032 0x58c3f1421b8112 0x23426a87cd0436 0x2b9a046c1490112)) (q (w 0x640a4808d043e 0x188c09d40898112 0x40c58281370bae 0x1702046ccc10112) (w 0x6413489b50416 0x40c660808d160a 0x222a044c6950112 0x10941e48237072a)))))) (q (q (q (q (q (w 0x28740428087098e 0x175c33385dd0b7e 0x184c3e64085829e 0x213457d8c71010f) (w 0xd4c41887f30ef2 0x2c1407b826f0fc6 0x6414286e507da 0xbe4425408d8112)) (q (w 0x2c143f18353026f 0x166209dc08904de 0x20c43f98a970b12 0x131409d8641109a) (w 0x2141f683eb011a 0x188c33380f706a6 0x53c2ec85d7124a 0x2c1441887f30ef2))) (q (q (w 0x1464137802d0e9a 0xaa414286e50fc6 0x6413f82831676 0xa447340858112) (w 0x13a433a84d50a5a 0x1f34322821f1142 0x3dc4268afb1172 0x2c1412488310ef2)) (q (w 0x643f1851904de 0x5fc180408d8112 0x1a3445084e901fe 0x1f3432280af0c2a) (w 0x22e439585e70b52 0x1de419e833b0662 0x6412488310fe6 0xaa428c802d0e9a)))) (q (q (q (w 0x3de38380b505ca 0x2bc07f801b0ce9 0x4d405480fc8277 0x2c143958191096a) (w 0x22400c8285005a 0x6409d88a08153 0x10942c48580826b 0x167c2cd82cd013e)) (q (w 0x4d43e680510626 0x1fcc3bc80f70152 0x2cec3f185190492 0x17c030827f0506) (w 0x174c30b82e508ce 0x1c1c05a8625124a 0x188c2eb814d01de 0x6414286e5011a))) (q (q (w 0x2c14042805d0112 0x4dc426802d0e9a 0x18e418940518fc6 0x8542f985a7013e) (w 0x9243f98779045a 0x175c0a686170032 0x3be016874d160a 0x3f401c82bf063d)) (q (w 0x87c45081350322 0x3fa01cc02d0032 0x213400d80a9015e 0xa5c27482cb020a) (w 0x42d786030c8a 0xcb41368313013e 0x1f3411680ef0416 0x9243f987790072))))) (q (q (q (q (w 0xa0c59d82a90a32 0x17c030805d04fe 0x119c14286e5010a 0x2d431285d30c2e) (w 0xd4c31185d7029a 0x9bc00c87e300a2 0xb43a68b050112 0xe42be87068073)) (q (w 0x16bc61884c68073 0x30423c84751b42 0xebc3da884b0d1a 0xe4426857d0e0e) (w 0x18a42eb88dd029a 0x1de402883530c46 0x9bc58288310fe6 0x17c030827f0fc6))) (q (q (w 0x6414286e5010a 0xe6016874d0112 0x236c1f48b9b1029 0x21a028cb050992) (w 0x18ac1a9808d15f6 0x9bc58280510ce6 0xe442680890fc6 0x24ba01cc08500ba)) (q (w 0x1f3408b8815076e 0x1d3400c8241146e 0xe40818089005a 0x2ecc12f8dd880a3) (w 0x40c4198117102a 0x6401c802d0e9a 0x17ec51b402d8112 0x2cec01687cd043e)))) (q (q (q (w 0x40c04480190506 0x29da016c0510072 0x25400c403986ea 0x660168cc1099a) (w 0x199c227835f0991 0xb62ed85d71222 0x23742568da10991 0x2bec198862911fa)) (q (w 0x6600c882280a3 0x8bc02583bf0bed 0x188c47480ab091e 0x7746ac408595f6) (w 0x2fb43b04087843e 0x21e10f8087123e 0x2263b08b750041 0x27ec5c18207142d))) (q (q (w 0x2d14121893c811b 0xa740468205191a 0x7743ee8b5709a2 0x356c15340898112) (w 0x84044808703ba 0x6c411340218f12 0x842668b09010f 0x1e2401081dd1336)) (q (w 0x1d4c0eb8b848113 0xc6418e8bd70412 0x7743ee80890432 0x1e2401084cd0c66) (w 0x21c0d98b468113 0x247c5f780271412 0x842668d610112 0x6cc5a240878f12)))))))) (q (q (q (q (q (q (q (w 0x74c0ee826504fe 0x21c01084cd1b46 0x1ec3b040878f12 0x27ea046c7890113) (w 0x29ba04acbef0ca6 0x305c39d87d507f2 0x1bdc4cd8a031a42 0xb14181891f0fca)) (q (w 0x2541418b45053a 0x2344a5826b0476 0x843c481dd0fba 0x3732010c6d5010e) (w 0x77402e826b040a 0x2d1414e8d20811b 0x9ac11d8023011a 0x774010805d1296))) (q (q (w 0x1e22010c0870f12 0x844bd8021050a 0x1c62010c78903ba 0xa245f7408d821a) (w 0x18442db86fa8153 0x30ec37740ef8522 0x1bc42a3870307ee 0x5846c486ee81ef)) (q (w 0x6207bc0f700e2 0x128c68d40fd96aa 0x1bfc07b8c9681ff 0xc4207bc1650306) (w 0x4d61488af50496 0x1bda09bcac70031 0x228c00c413b81ee 0x58e05d86f48293)))) (q (q (q (w 0x307a0bfc5750031 0x2f020c8c841043e 0x1ec41b8191075a 0x26b4562812c8323) (w 0x74e1be807b106e 0x74c0ebcc1f1081 0x363c33741918322 0x816581882483a7)) (q (w 0x17641d5893f091e 0x1edc0148a7b07ce 0x19bc029807b1782 0x26b440b81030886) (w 0x21040c88807183e 0x19bc5e0802900f6 0x1ec337419183a6 0x6c2103c9bd03a7))) (q (q (w 0xc8c5df89bb00f6 0x64210ac20710f2 0x9045df83431b52 0x1f9210dca63040e) (w 0x9400d80f902de 0xafc0c881650cde 0x52c1038bbf0576 0x85410d831f1ab2)) (q (w 0x1b9c0b981908037 0x298c00d827d0fca 0x2c04412401b842a 0x26a41d583e902ca) (w 0x1cb41f383e5102e 0x49c13680250052 0x1d3c5dc866f0242 0x6e10a81030036))))) (q (q (q (q (w 0x3e649f89251b25 0xc4a0b7c23503c5 0x33620b9c1170662 0x6460f8829105ce) (w 0x62103c27f1791 0x104400c4215927a 0x89e14e80188437 0x62116c29f0031)) (q (w 0x15bc00c422f8b0a 0x8ee2b88018846f 0x62120c5730031 0x1574266424389a2) (w 0x97e2ae82a48497 0x62134c40d0031 0x157420c4271881e 0xa764ec801884fb))) (q (q (w 0x6214fc55d09a9 0x157455f42a59312 0xad643880188553 0x2bda162c7730031) (w 0x2c3400c42cd8aba 0xc3e4e880188603 0x62191ca510031 0x157415342c18582)) (q (w 0xd7e5a58018854f 0x621bbcbcd0031 0x2f7400c43959742 0xebe5ed8018875b) (w 0x621dac55d17a5 0x305c00c43c9946a 0x103e5608018881b 0x621cec39d0031)))) (q (q (q (w 0x179400c441193c2 0x109632380188833 0x2bf2216ca2f0031 0x157454f44438aba) (w 0x13465548018899b 0x342220bc55d082d 0x333c00c44d58aba 0x148e699801889f7)) (q (w 0x622a5cc8f0031 0x79400c456b96ae 0x7f60fe801883cb 0xb7a2b7c55d15cd) (w 0x24cc00c42df8aba 0x10562ae84148ae3 0x1a4a2b9cbe10031 0x22c400c45758aba))) (q (q (w 0x16065cb80188afb 0x14ea2c1cd8d0031 0x47c00c453b8aba 0x16162ae8ab2823f) (w 0x62241c55d0905 0xdbc00c45939ba6 0x21e2ae808686df 0x6204ac0950031)) (q (w 0x1f444a40199ace 0x16565b987588abb 0xcde08684ab066d 0x12ae3ee8d650ab9) (w 0x131413785bb0ce5 0x24045fa45a791fa 0x34e468745bb8c46 0x202c23688168b7f)))))) (q (q (q (q (q (w 0x171e34c83108b83 0x3da059c0b3028d 0x2a6c3b74147830e 0x281c1ff89128ba7) (w 0x121e1b184868bbb 0x15e430f84b70b35 0x1e8c0c087aa896f 0x1ac3ac45e58e2a)) (q (w 0x59415980fb027e 0x1e8c6a085e50102 0x1e8c1598d4080d7 0x1ac3d78d8a827f) (w 0x59409f80fb0162 0x3502035c5e50102 0x1ae3d1806b0852 0x1ae03580310eb1))) (q (q (w 0x1ae035802f17fd 0x1ac379895f0f55 0x13f42a0855a80d7 0x4fe03a83f707c6) (w 0x1f3c3e18c9513f1 0x10a66e887e48567 0x297a27ec27f01d9 0x1f5a2a0c1b50432)) (q (w 0x2bc4405408d811a 0x43608688168bcb 0xbbc09ec13d0b19 0x436086872c8be7) (w 0x17de169876505a1 0x5e22fdc0d70edd 0x5ec3ec4179830e 0xeb20bcc13b02f2)))) (q (q (q (w 0x1dba0bdc7590102 0x3212303c077169a 0x1592309caf512f2 0x87c12546158d36) (w 0x18f668087608c73 0x143b781890ec1 0x177e2ef89688c83 0x18c2322c3ff14b5)) (q (w 0x18e66878d8f0c72 0x3b2323c5791315 0x33a449846538c72 0x19b66e080ec8cb3) (w 0x13842a18547105e 0x1a06605867589ca 0x33fa342c90115e9 0x20aa349c4e509c2))) (q (q (w 0x112433a836d0a02 0x138c270860f0caa 0x1d1c4b887008d2b 0xb4c42e80b5017e) (w 0x30144d887250d2a 0xa2440e8b451902 0x1d9c4ae83f90ae2 0x6e40df81bd075e)) (q (w 0x138427383c90f5e 0xf26619882e875f 0x1a4e6198693105d 0x1a4c340c6330d01) (w 0x6f40dc84e309c2 0x135c2c74695837e 0x30145b58b4309af 0x20ac58a86390ece))))) (q (q (q (q (w 0x1ebc27184e10cea 0x1e0c1d783b5106e 0x6e40df8b451902 0xebe34981bd0d2a) (w 0x1d9c5a181c30749 0x2c5431c89010a06 0xd4c33a86231056 0x9bc14286df0312)) (q (w 0x6fc0dc8b4509c6 0x18e6270881d037a 0x21ec33a8aff1809 0x6e45a286df0312) (w 0xfa440e81bd037e 0x156c1da83f7106e 0x6f40dc84e30c72 0xb2c64084e5037e))) (q (q (w 0x6f40df81b9168a 0x18e434087ae8c73 0x6f40dc84e309c2 0x30146af4639837e) (w 0x8fc57f83ab0ece 0x14041b68c33105e 0x6e427081bf1056 0x207425184e3037a)) (q (w 0x1e0c1d7880f0a8e 0x3b40df81bd0372 0x19d457f45018c72 0x13841d785010602) (w 0x1d1a180c36909ce 0x45c39287011846 0x3fc3bf809b0206 0xeac1db880f0946)))) (q (q (q (w 0x20bc296823f0416 0x207427284e10a86 0x6fc0dc8b450662 0x343406c40ff837a) (w 0xc0407f87c686d3 0x6fc0de81b90f06 0xf2207fcc2f106e 0x6f418084e50806)) (q (w 0xa8c2b843af89c2 0x227c18843c9837e 0x182c1e28619105e 0xf241da829115ea) (w 0xebc31987af1902 0x3fc41585030386 0xcc427284e309c2 0x1e0c5a283010f8e))) (q (q (w 0x3fe0df81bd0372 0x105a0dcc0e10b09 0x33cc3b741bd81c2 0xc063458c74837f) (w 0xeac3a08dbf0eed 0x13d41f384ef135a 0x341448b86ab0b22 0x9c00f844d0e9e)) (q (w 0x2d434580e50602 0x1cfc3a4873b07f2 0x113448c8590875f 0x1d3c682850b076b) (w 0x2d407283010cfe 0xebc39f873b07f2 0x234426343018d16 0x11546a58664875f))))))) (q (q (q (q (w 0x34445b843018602 0x100e07f8ad48793 0x994172826f12b1 0x45c44444e198b6) (w 0x11546a583c889c7 0x138e27188608793 0x3b2272ccef1af1 0x352c1e484e7959a)) (q (w 0x138403f43c988aa 0x1743cb81a30ec2 0xc0405a8b310792 0x224a03fc4551a96) (w 0x352c6888a3d16e2 0x33da03fc07f08aa 0x14c00f89ad1a1a 0x2e621e4c07f01ca))) (q (q (w 0x3540d381a315da 0x174461c43c98792 0x138607685470f92 0x64c5d381431789) (w 0x2d840cf81f900b2 0x14c00f812d09c2 0xc041fc80b501ca 0xd9c5af80230f2e)) (q (w 0x1fc1e48413086e 0x69c45b84188287 0xf2413e814301aa 0xee41f3414380fe) (w 0x9f41b380fd0793 0x9c41b544e18826 0x16941e6824b0746 0x3fc00f8509135a)))) (q (q (q (w 0x14240d3801f09c2 0x50e3cb807f0286 0x5dc6de80d50edd 0x1fc18080230286) (w 0x202c27187c280ff 0x138661988128287 0x14060768c331995 0x152a2b8cc4b0041)) (q (w 0x6c422c81af04fa 0x3fc03f80270366 0x18e6619868e8ba3 0x174081894b1766) (w 0x301406c8a47122a 0x23540d781a30cde 0x1dbc0bb81b30362 0xdb41fc80ff0046))) (w 0x1fc22c80270ba2 0x3fc0b50602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(2,9664774160),(5,1393932703973667667987760962823637930990624785),(10,103375185313602399407587400),(12,824258247879999602),(13,102816082641016),(14,109412682498185),(16,127005874454574),(17,14362796096),(21,12282028065),(22,86745666869564125003120662),(23,12215115830),(25,7859263322892843270280),(27,69521130730605173451858054),(28,15503802569),(29,1544788004408262688),(31,567608602161276513951392656056229189337105),(36,1277980),(38,63475320946320323218677814),(39,819723859510845494),(40,528139004677211781937263213393462801203217),(41,117660295028871),(42,118211594346631),(45,111611974221965),(50,71031107201812666079772703),(52,163421989087055435124835434502),(53,12214255649),(63,116010758946967),(64,14564114486),(66,170158797597620390137328398109107162447898),(67,1040432126954569774),(68,11745222720),(69,129205167022126),(70,981870484969185307),(72,7674624745370176069774),(74,8523422683936205430898),(75,97318255845422),(77,4464548965583463874585),(80,846853145309220565352855535686),(81,282270278373146871828672757766),(82,87971601784896),(84,1040432681274695731),(85,37782916774043986778521632),(89,66498779238556251163148428),(91,6457108111857642832014),(92,309521584070535900715809177632),(108,1035928528602734689),(118,1425454),(119,1072109273214080734491128037431),(120,58654213782778251633642296189116481565),(123,83567246057496),(124,126035128862779262621941786),(126,1058472919313989746),(127,229),(128,8523422700977024843921),(130,8486322025257252274310),(131,37781330205425513064038426),(133,8043618172539943247899),(134,981870488727281691),(140,122407096840672632358789126),(141,12987543773460409483296),(142,309512515282083774287235506198),(143,4685796232327918672648607372460146),(152,156547503123621811077211596800598703620128),(154,6369444173129812637842476311650351),(155,1017933926738837618),(156,15705358563),(157,10200817688),(158,36574286156377732552261664),(159,8633895978397020291217),(160,87421510402094),(161,539798075721182078118398255126),(162,66498447071048940483936400),(163,83569393803297),(164,1032479775902164654429017956383),(169,26297162157915291007500302),(170,126456051449903),(171,120408268595264),(173,1035913683047817277),(177,6862873374452841963543),(179,10551785325185745502233),(182,86871620321313),(183,32947139636544433706827810),(185,94905288935630121780789279),(186,1040432130981806131),(188,10470228001),(189,986406528108871734),(190,10470162465),(191,124258908258418),(193,83572547919905),(194,91269197053998),(200,427413762655321143917864083924467887513646),(203,1097763),(205,262473513392659557448776220682),(206,2028404386284037923462673126735878),(207,1753174),(208,1368198),(209,1400966),(210,102266998014131),(211,1859718),(214,14905419600110310195234),(215,1384582),(216,1417350),(217,1482886),(220,7932937721842857205875),(222,981902928548782195),(223,10604298273),(224,194620672491619),(226,11437526291494759424041),(230,10847144907794660253702),(233,11745222776),(234,849264650346164774728439889952),(235,15705358456),(236,117570471193471488694116358),(240,3579439765654531617179110517549393493321203744),(241,32947139636544433371283490),(242,12550856818),(243,1035927981128999046),(244,12987052816778589241376),(250,36573585072016539659739153),(252,96218408689806),(253,68915524023598193443070102),(254,842273745968218226),(255,10134626439),(258,14630715485),(259,129204361732262),(260,8597025012095827361942),(264,8633913962000344662043),(266,1062978720179241074),(267,10994736881380184383498),(269,120410953375858),(272,102266259734699),(273,1053944579064430763),(274,128654538801323),(275,100617462112370),(278,102816485367922),(279,134704470073458),(281,390660774542806199975480254115423709274138),(283,134155586650226),(285,134154512908402),(286,12987052816778924843040),(287,1058470170803470504),(288,1099002567986659442),(289,129208120270962),(290,824246153453428764),(291,87421510402183),(293,15705333875),(295,3288653839),(302,309521583664748077784295014425),(303,100067639189619),(305,13023964301730452537376),(308,118211795902578),(312,120410819158130),(317,247603725700719154157431570448),(318,119861130453107),(320,824254950418817166),(323,32947139672586426409041964),(330,12618090910408166268950),(331,11289920813158069854226),(332,11289920815357093109778),(333,648586519216644111),(334,986406529451376754),(335,15436898419),(336,126454038126616),(337,102266796671155),(338,842273746773524594),(339,837770147146154099),(340,8043753311868605218931),(341,282270278373169389826809610246),(342,2312442301262406305528384630046738),(345,56221765749391227049426976),(346,1058473471284658290),(350,87421241008155),(352,8338914727845095194738),(354,124259109585010),(355,708154901664426648692720926751),(356,16443408573),(358,8117553798412569755763),(367,119861331779699),(372,788217906391621696),(379,46848273857038281074794513),(382,128655074705455),(383,2028399433919380983149711151349784),(387,12282224774),(390,7890565457472423925014783756255249),(391,124259378307186),(401,1058472920589443186),(411,940939013525403961419945697309),(421,93696068076206599713513494),(422,128658297241686),(431,124257230536818),(432,14794739153262386675778),(436,70730646787499860863950945),(439,581900735316480036336145907826),(440,1468229558448218118),(443,1017916332539568242),(444,1040450275608436886),(453,1040432681274695814),(458,124256894992498),(460,1026941125120966798),(461,1058471271456252108),(462,1049459124130234482),(463,29319698144468883111936022),(464,1012672734756945604285275889698),(465,127007620407462),(466,11437373169657520111647),(467,128649974456375),(468,127007150432391),(470,986407080079450226),(471,29319845736436971480891424),(474,36573843362474465589395478),(482,126035128903319903525101618),(484,1053962173263954062),(485,122407096840658888262115334),(486,13758939278),(487,15772262570),(489,103371201321300479883870230),(491,12765556771658043711519),(492,104579573292723340455665695),(493,1053944579668107310),(496,118211459817607),(504,125358554357905),(509,123615100291544634567647238),(512,29319808829428677921341469),(513,14228734150),(515,69823878815974171895775400),(516,12470512453668838203410),(518,1098993770350174322),(519,1017928976990388338),(520,8412701704137785655410),(522,986405979695562867),(523,981902926334189683),(524,1017933376915914866),(526,846853145309220564801958363154),(527,2028471242300489109506482273075206),(528,7018003432872599576236663391862794),(529,11806479223652350337056),(530,1032495794575179479632694444058),(531,511805285337479959051515517612377982173218),(532,9664659489),(534,1058472919582457970),(536,100617126207534),(538,134705946779861),(540,87421510426759),(542,11806600820292197998623),(543,37783211921946417352228890),(545,6936818044912748806259),(547,87421241114651),(553,1026940026482221198),(577,6863013050369298194547),(578,36574286156395326617550880),(579,14564303000),(585,8523364152535352983654),(586,8523418198480667705503),(589,32040223946949318993838090),(597,1040449723167924288),(603,4237311749011185027091816076414821594164592668),(604,4464575984432851640345),(605,1026942225773822109),(606,309519768837001462063827255318),(607,986400482137440410),(609,1058455326389821582),(614,981902925864427635),(615,1058448728514551943),(616,1097842),(617,114910710390919),(618,71032472414028946530689139),(619,2454458790730544387276827103854623),(621,11437526291493953937430),(624,128657491607642),(625,27506087995559712257204246),(626,128658296987782),(627,9530556462),(633,106390084357094681826557981),(634,128658296782878),(636,96218006151232),(637,990912328974811250),(638,11879686190),(639,129207314808967),(640,1053937979980242959),(648,1621353597059530792),(651,128108541313192),(655,309521584070576447408052830240),(656,1445706064028319770),(657,68915708536074926610923634),(658,13023964332520536506428),(659,96218006151318),(668,1053969318881386631),(669,1666451723256750181),(671,127557107581101),(672,8486344547104082747565),(676,13288718411),(677,68916815462319288170643570),(686,8523422700978098659478),(688,11806461178465904492561),(690,916113412467674390415538610231),(692,36573843362462369485094944),(693,1058473471284396146),(694,517276387849205828537089389757512491941905),(695,842273197286178931),(696,128658364096576),(697,70729097265501268822294642),(698,94904919883651758474739738),(702,309519467786282299260091490318),(704,8671010171516301705330),(705,129202213765184),(706,6863013050369096867955),(707,16443449524),(713,968391028141899890),(714,118208171393078),(715,299610809168213914324107051039),(718,63140865388218089759925032312006836290),(720,14351864145614343323654),(721,12618117935304398225478),(722,13959880839),(723,29079742750146929419105613692732178458),(724,14315123789751604543522),(725,2312442300355490579888528234397714),(726,14942159955973048975366),(727,15089733908562725388294),(728,15089887040847405711394),(729,3449143),(730,3514655),(731,3547451),(732,37782916774058281973399612),(733,11843327641718031310870),(734,118211594018951),(735,1040455773166362783),(736,119852807954519),(739,37783211994004011390222378),(741,3449113),(742,3514649),(743,3547417),(745,968361891486376032),(746,3547421),(747,3383583),(750,299616249482075199291347124249),(751,12654759199330011447313),(752,3547423),(753,13490184327),(754,981870487116668955),(755,14794739135668052885538),(756,14499591248083033849922),(757,569518310358178036727345963040),(758,284361177655804617240852458975203837999482091549876258),(759,8523229028602338467990),(761,36574286156377732552253472),(763,767611684168065468537604784168),(764,3383599),(765,118207768879200),(766,118761685909639),(767,3186995),(768,10551929453568162258958),(770,127005405601927),(771,96217938911265),(772,16443408569),(774,160949132097927575430135726094),(776,3547447),(777,284755831075917288663650066470),(778,2535600816705977789725482202652727),(779,3383611),(780,3416379),(783,14020088512500852293692),(784,1097795),(789,3547457),(790,3187043),(791,16617236399593237087901235419493253126),(792,127008761045127),(793,1044962122311065775),(794,215511393419310),(795,14942313105852063088706),(796,15704899718),(797,3187015),(798,85770900348961),(800,9664774177),(801,1058442131310518414),(802,103367400765086945107173401),(803,13873000950870357991480),(804,3187027),(805,3318099),(807,127008761110663),(809,1040434328931033134),(810,3514711),(812,102265050865723),(813,2515308503280075497729613917339700),(815,3514715),(817,15237960912789815353375),(818,10604298270),(822,1062978719843835950),(823,1097848),(824,15436136550),(827,824254950284402785),(830,96218407903247),(831,127558852468871),(834,15237528551280588808230),(835,15772434637),(836,11437733493362508881970),(837,100615582834718),(838,117570471175457090184601610),(839,15704572010),(840,711631420401696798),(843,11585118278274758623261),(846,3416435),(847,3039519),(850,1058466323385147527),(851,7870367244415686452791706793541649),(854,11806461196059701379097),(855,282280554095039643588122443794),(856,1026919683100868776),(859,11806208973589243494429),(860,2454431560583041301546289728946210),(862,1589839395187032124),(863,1053945129088696474),(867,12765561280205473407007),(871,4464634531228745654297),(872,12618090910408166268998),(876,309514329630138465305336471574),(904,1035948325181456589),(921,309521584070535900715876286496),(922,103370832332375810365915223),(938,71032472513107040767549595),(940,12214911030),(942,12483346490),(944,1097792),(945,1950089428668399638),(949,14630830170),(951,1097824),(955,27808651550416138681237526),(961,98967590600828),(962,114362498277535),(963,16926990841650492131713038),(966,87971601784967),(967,126456319918127),(968,117269494144196338226946082),(969,8486150848332190588975),(970,824246703410585742),(971,1368215),(972,1414224301640867890),(974,100617126535303),(979,11843327642267988451354),(991,963872582959571002),(1020,8043744286519219970071),(1021,15385102504420222361626),(1023,129206576586894),(1025,262474119626695491017844785186),(1028,117656066662489),(1064,129207784317098),(1065,896312544523829383),(1066,129207314751630),(1067,2629919),(1069,126454038577241),(1070,11437373169657520209951),(1071,19647258389713345988214801),(1072,10551947470165694996502),(1073,708167595791306944670606041110),(1075,19647110820264355939172366),(1076,3449209),(1077,963870386419859479),(1078,70426459684953573556682784),(1079,837722313356206107),(1081,1026940026482163865),(1082,284755528881373903497283764246),(1084,102816485294234),(1085,36574286124865180886564896),(1086,12986944725439260139551),(1087,2892063),(1088,3088695),(1089,128658296979510),(1090,2892091),(1094,36574286084320138245832736),(1095,129207382008018),(1096,1059731987518848873676346228762),(1097,9731956782),(1098,1040456872677785742),(1099,1026940026280788110),(1100,309521584070549424160954171448),(1101,1035945575596540038),(1102,15975290227836303171598),(1104,1058448728514674830),(1106,1058470171273388209),(1108,86441553801713007995387935),(1109,3732416480631746550397719739105311),(1111,10551947470165694996494),(1114,871575682010008341325995057232),(1115,1466502),(1116,123617277192009961460531234),(1117,968374535870169230),(1118,11437526296992653131814),(1121,11806479192865622130736),(1122,124806851977367),(1123,119861331779735),(1124,10551974489564368805902),(1125,127008022642771),(1126,2629947),(1127,19647258394216945615552526),(1129,96218006151322),(1130,14362394710),(1131,1040428282691068039),(1132,124829265238709666251997271),(1133,12987070831177367224352),(1134,3514721),(1136,1445708812874547232),(1137,29319845686869884500394006),(1138,309520072249192106574746091552),(1139,130305416896654),(1140,3383643),(1141,29319845736440270149992480),(1142,13651153631026661310546),(1143,2580767),(1144,282280554205729115229634494482),(1145,32040297801453765893636102),(1146,29319845686888028321480733),(1147,1097852),(1148,515043205641529215043431448602),(1149,127008023118026),(1150,29319845722916825407553568),(1151,87420771762222),(1152,3383607),(1153,1040432681274515591),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1157,1062978718233125037),(1158,284752808613717738307371589654),(1159,16926990787607296603275286),(1160,3449175),(1163,3383639),(1165,10588822942266880737311),(1166,1058470171944370350),(1167,1040432131183337622),(1168,117659958714422),(1169,2892119),(1170,3416445),(1171,6442917943),(1172,12214599737),(1174,14315123807345938333762),(1175,129206173704365),(1181,96217939001494),(1183,3416411),(1184,2842967),(1185,12765664863547799822362),(1186,127006881996969),(1187,7674737343057508827270),(1190,8486484121853924925523),(1192,85766269542459),(1193,8486340029205837258813),(1195,9530122315),(1196,19647110820264355939139598),(1197,819754099772031030),(1200,15704260655),(1201,15704899680),(1202,14631010397),(1203,127007552815239),(1204,11806208971939372072977),(1205,544759813427198308464242081834),(1206,128657491804302),(1207,3383667),(1208,986375740105891990),(1209,968376734893449369),(1210,37783211994006760236449824),(1211,37783211921949166198521888),(1215,37783396497499936803749944),(1216,1855518784631537696),(1218,4685689757393953241241532473016346),(1219,3579078226246335963158),(1222,13872496542212319518776),(1223,13872496542762679066649),(1224,86869271273502),(1225,309514329630174497402702397472),(1227,13651153631026661179442),(1229,1053944579131490446),(1230,83567246254135),(1231,19647258443765338347929626),(1233,1288108110657085466),(1234,15302557905),(1235,309521584070553912365539541018),(1236,87971601760391),(1237,85770296361021),(1238,129207314727054),(1239,96718529974000387191210001),(1240,4612122915974116999197),(1241,96216797241383),(1243,819742001720664094),(1244,1414215499172503594),(1247,11585073225236054728730),(1248,13490045063),(1249,4612122915974116933661),(1250,52174511276858908223245567086349860904),(1251,10671480878),(1252,1040455769877454919),(1253,1396207697464320022),(1254,12215058489),(1255,11806600820294681067575),(1257,91819892490375),(1258,118761685852310),(1259,8486322015906839584791),(1261,127558852731046),(1262,788217906391621777),(1263,118211594215559),(1265,114362766712991),(1266,14430060745),(1270,96768433053742),(1271,111063963263111),(1272,13872496542762007986201),(1274,111063963394207),(1276,36574286124867380379582496),(1277,1040432681274704047),(1278,259998238514953939953316651042),(1279,27506087995559712257204238),(1280,284753715345052498618726211606),(1282,120410617782426),(1286,27808651527885493341773846),(1287,1292566082363932698),(1288,26296202859679909463449614),(1289,11806479192865420607517),(1292,27808651491856696322809878),(1293,29319698112917294823981078),(1294,29319698112917294823981070),(1295,19647221536757595215470614),(1296,127008023134358),(1298,12765709902292852490266),(1299,240188176272918688670088126495),(1300,29319845736440270149648410),(1301,35063091961364546388115530),(1302,11745443985),(1304,118208171548817),(1305,391225625814816265119904038942),(1308,7708093146764150929878369727389722),(1309,1026938922607952007),(1310,13288743054),(1311,1396214294534086678),(1312,26296202859679909463449626),(1313,16926990841650492131721238),(1314,14564376781),(1315,26599578134303431016497166),(1316,26599578080272879938953242),(1317,27808651527870649867649046),(1318,127008761110697),(1319,10201727009),(1322,309520072655047512639608127520),(1323,8670996634326321660046),(1326,1418687215110324256),(1327,8486322025807343861928),(1328,15975443353523779272733),(1331,13556654151),(1332,13960298631),(1333,111063963197575),(1337,1764730584649793254458840997609486),(1338,127008090284242),(1339,13557637318),(1340,10604183585),(1341,10551929453568162258970),(1342,542278793642921171429886263318),(1345,123617129618052973334986786),(1347,1765468785135386664),(1348,7933054830278254051511),(1350,118761685827751),(1352,544755279439118144216222564496),(1353,571996609764109550677930729494),(1354,13651113095330674655303),(1356,8670996655768476278941),(1357,968361891486376071),(1361,118208171532384),(1362,32947139632030936394186758),(1363,11806461178467179749408),(1365,120410079993883),(1366,10552235715936553009183),(1367,118207567044691),(1368,3039579),(1371,113652309244507546731610189),(1373,11806353092076122865689),(1374,8412701700842472407194),(1377,1053962172861112479),(1378,1026938924285812871),(1381,1040432681274695830),(1383,8523413684433464967302),(1384,129207784661197),(1386,125358554300614),(1388,20771641845889226296923010266824966161),(1389,299616551934913580619228512281),(1390,65289853522526062886723734),(1391,14905428604010761609222),(1392,819740898450939932),(1393,29319845722916825340444701),(1394,1040450275608019079),(1396,127008761372838),(1397,8523413693779313803398),(1398,129207784661162),(1399,69823878815974173909106862),(1401,8560329705972183711912),(1402,11437499272096421175334),(1404,11806479192865622130720),(1405,11806479192865622065184),(1409,119854821285981),(1412,127008760782983),(1415,102815008792721),(1416,87421711761553),(1418,127558852821207),(1419,100615985487958),(1420,129207314882773),(1422,725166961449500688),(1423,129206576586950),(1424,8412701696994047139994),(1425,981868287690743863),(1426,15772262598),(1427,127007552954503),(1429,8634116677871190278348),(1430,129207784546474),(1431,12617969311018801094687),(1432,10604380193),(1435,129207784399021),(1438,986391134678106271),(1439,788217906391621767),(1442,98967590600768),(1444,106393515591103980252037152),(1447,36574286124867380446691360),(1448,8486258970463751626902),(1449,1040432129505370247),(1452,102816753819818),(1453,8375664084311025746090),(1454,87421443252359),(1457,842269349196808334),(1460,981868288160776281),(1462,102264782405665),(1464,15436136495),(1466,968374537145409671),(1467,37782510941183411468107802),(1468,968374535937319057),(1470,1058470170803527855),(1476,810745251451093022),(1477,129207784300717),(1479,11437526317883373985814),(1480,128653464035358),(1481,102265050865722),(1482,981871586695684126),(1484,15705358470),(1485,129207314808974),(1486,7305734908138730094727),(1487,117657945710681),(1489,10201276503),(1490,37783211921949165929889821),(1491,14362542169),(1493,1058472916629209118),(1494,128657491828878),(1495,752189109372567687),(1496,120406858768467),(1497,1058471271455735950),(1499,100617059295383),(1501,102266796662953),(1502,114360954577031),(1503,98967590600824),(1504,96218677297287),(1505,53332555817024),(1509,968375087236792473),(1514,124806650757288),(1515,8412557571359201657000),(1519,68916852234211894783967389),(1522,126454441230369),(1524,8043600154838469697559),(1526,824254950485975175),(1527,1040432681274720431),(1528,69823878640316744065187990),(1529,309521584070576447957808676896),(1530,11437499272096421175318),(1531,100615985487896),(1532,1053941280395296874),(1533,1026919682631098536),(1534,15705358383),(1536,96768767647783),(1537,1292580927314640918),(1538,963869287847886937),(1539,8043618185727237677083),(1540,86446239720617418101612566),(1542,15436021807),(1543,777516413555760094553181634604),(1544,118208976855191),(1545,15435825199),(1546,19647110815760756311769105),(1548,96218677239953),(1549,93469830922286),(1550,96768768680071),(1554,96768768655495),(1555,96768164479022),(1556,11812552750),(1557,96768433111086),(1558,100617059385513),(1559,1425511),(1560,123315045737123898500644930),(1561,1425515),(1563,14020088509750865256508),(1564,15436054575),(1565,127007552839815),(1567,2398346971400487747601),(1568,842268248410013742),(1569,1693453525650997364),(1571,126453434867776),(1572,96218609991815),(1573,15703998511),(1574,309519770017737215563647942678),(1576,2398328957001978265617),(1577,127008023134231),(1578,1040432130646196270),(1579,824255500577480846),(1580,106692167985821077882535953),(1581,12349530246),(1582,981863890114289680),(1584,86742825904327641916506138),(1585,299610809352780439751368302624),(1586,37782289463144991374442527),(1587,206716307021912),(1588,215421213946507966182341214239),(1589,240186664156269352916145717279),(1590,240186664156269352916078551055),(1591,73673789382747),(1593,779210707002597518),(1596,126454440779806),(1597,702640713217089569),(1598,113643491624268673533354039),(1599,837753097937174585),(1600,6715425585332478287929),(1601,65289853400915678606860438),(1602,111829881506892948957519927),(1603,1053962166686457949),(1604,15435563055),(1605,100066161795102),(1606,1026919682966642856),(1608,86446239720618523787264014),(1609,10551974491763392094230),(1610,102266795671609),(1612,8043613682685285965914),(1613,837753100084912186),(1614,83571206004825),(1615,85769960824925),(1616,96718677800160054364004384),(1617,128653464518689),(1618,127003324899409),(1620,981886981669904411),(1621,124808999657623),(1622,127008090284182),(1623,8523422702080295075982),(1624,517286689366230118061172669833153459150879),(1625,2398346975798534291481),(1626,160948829608150700196339302414),(1627,129207784521862),(1629,1058448728514576518),(1630,100616052662407),(1631,15705358460),(1633,1053968767111405629),(1634,128658297012282),(1635,128658296766492),(1636,128658297274458),(1640,11584825526706189361181),(1641,129207314726927),(1642,129207313866835),(1643,117660227149882),(1644,52174349017582079009859655311515041832),(1646,86871619936289),(1647,11806735945873540644896),(1648,69519950035413760782483590),(1649,62871558931738411075223692),(1650,788217356233130129),(1651,37783211944481459865616416),(1653,842260551895662620),(1654,945838393240854617),(1655,126456119214177),(1656,1035914782559707169),(1657,86870411976737),(1658,15705358400),(1661,15436464262),(1662,2535600816706162261670368614023197),(1665,6899798441129268748321),(1666,711652308370792478),(1667,8670996655768476369050),(1670,1053944579668435079),(1671,11745353862),(1672,127008090284166),(1673,11585253399457786454071),(1675,127008090284240),(1676,968370137823649937),(1678,11437499272096353927190),(1679,118761685377159),(1681,2535585955985303143781221217329166),(1682,128653061865505),(1683,118209513775255),(1684,571996609764109550677863374870),(1685,96722736381154319414001696),(1686,1026919683100909743),(1687,15200680130468276559932),(1688,10604478497),(1691,1053945128820097158),(1692,1040455773166362759),(1693,12617998470),(1694,11806704430571753766944),(1695,8043428983966091583535),(1698,1040451924875935949),(1699,127008090284175),(1700,309512515282083774287235506190),(1701,118761685704839),(1702,10551803340134145040398),(1706,12765709902292852555850),(1708,98418036129958),(1709,118209782145088),(1710,1035928528602538048),(1711,34760011924706101771714630),(1712,1040455772025577647),(1713,1053962170780467335),(1716,12765664862997775466522),(1717,11879653422),(1718,8412526041763293757582),(1719,11621840609843316252698),(1720,819738700904136727),(1721,1414190210337841178),(1722,1044962122311065646),(1723,1012665177679242374300435759121),(1724,15705358432),(1725,96722736381093845670412320),(1726,96722736381093845670297617),(1727,129207314825370),(1728,62870636662092568835793031),(1729,9597673518),(1730,62870636594534725597585454),(1731,792721505079378056),(1735,127005338452103),(1736,114362498146449),(1738,4340886303139153842114720598065181),(1739,93469629538350),(1740,123314123386405015691821122),(1741,12986944724889504055321),(1742,284755528844462396549617623062),(1743,128655075106870),(1744,117269494288329120636485649),(1746,19647258430245742634549270),(1747,824246153520488583),(1752,1000285777286429109445917474850),(1753,93469629595694),(1755,1058448728514699406),(1756,26297162157928485549760526),(1758,10604445729),(1759,119857371389982),(1762,12618009843414642122777),(1763,114362498277521),(1764,972895731106168862),(1771,450657930411919904025178538010),(1773,70730646931614499184394399),(1774,136128400686889749762659555718424179056646),(1779,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4a180c809109d 0x134c2d245d18cb2 0x1fc0748c3309a7 0x11b401d844c8cb3) (w 0x2cc432c88471042 0x26b40cf83f9016a 0x16941f4801f004e 0x16941fb807f01d2)) (q (w 0x23aa32cc07f01d2 0x207c42184a308da 0x131a33ac8111082 0x19d2340c6dd18ba) (w 0xf9c1d58b310a8e 0x67c1fc84d301da 0x9f401280fd003e 0x1fc07480270cb2))) (q (q (w 0x7c01383c889a7 0xfa41d583ae8793 0x7c01385a507ce 0x3a426983c8875f) (w 0x1964209836700fe 0x3a603f80e903fe 0x7fe07480d709a1 0x17f21e4c4a3075d)) (q (w 0x9a40ff80e3134a 0x3fc074845500fe 0x50c08588e283ff 0x1ce417684bc8287) (w 0x1cec39b87510dda 0x64c0a289650286 0xfe405a84cf025a 0x50e1d580e302da)))) (q (q (q (w 0x1d0c3a08b95075d 0x1f5c5918c14828b 0x32d20c9c7a90db6 0x1f9c1d7c06304ea) (w 0x134e38587b90dd2 0x1b7437f83af0fb1 0x64c26983c90f56 0xfa40a180ed028a)) (q (w 0x5b400f85fd07ce 0x1fc1fc80b501c6 0xaa4219843706ce 0x3a422a845903fe) (w 0x2f0c4d78b028287 0x131a0a2c929098e 0x1ee20c9c7d91786 0x1d5c3d287ab0016))) (q (q (w 0x9d44ac81450f5a 0x175c31186670326 0x18c4a3815107d2 0x6bc52f400b8492) (w 0x34440d1829f10a2 0x3b40058004828b 0x2cc4332876b028a 0x1fc05a814301ae)) (q (w 0x3a422a845903fe 0xeac19485b88017 0x14b429883250a66 0x292c50681030eba) (w 0x1dbc3b588f70946 0x304433281a7116e 0x3a41fc80b501ae 0x196032873a8287))))) (q (q (q (q (w 0x38c0a2c3f707c1 0x2c074807f0286 0x2c06b81be8017 0x2e0058dbd01d2) (w 0x2c20583b715a9 0x2e07f80e908b2 0x102c4d285a51731 0x2c125879715d2)) (q (w 0x1fe07f80e90436 0x1e5c6a383a30925 0x50e22a8d1709d2 0x3a422a84591519) (w 0xee45358b988327 0x115422c82a906ce 0x3a40c98ae900fe 0x25b20c9c00b0496))) (q (q (w 0x2c22c8b99003e 0x64c134814300fe 0x26942d2400b81d2 0x2c5c005407f81fe) (w 0x50e17282da81d3 0x4cc049818d0489 0x25a4079826f000a 0x199c26283531576)) (q (w 0x195c48b862b0b9e 0xdb400e83dd0896 0x6bc06883f9016a 0x3a42378d0f01da) (w 0x8c45b8143030e 0x36c3cb8bf701be 0x14245b8401d8016 0x343c07688c5003a)))) (q (q (q (w 0x7600580db0f2e 0xdb400285df0895 0x741f183df00e6 0x343c07683f9016a) (w 0x50c0c380e908de 0x2fdc06f8023116e 0x7600580db0f2e 0x14339862b12d1)) (q (w 0x741f483f70992 0x3b423781870286 0x1e5c5fb8023116e 0x2c06f80db1a1e) (w 0xfdc527401d81d2 0x36c00e876e81a3 0x284c413401d8016 0x2642f385c5015a))) (q (q (w 0x7cc11882b7085e 0x337c55380f305a6 0x195c31585cf0c22 0x209422686cf076a) (w 0x1db41fc80b51746 0x1bfc3ec82ed1036 0x67a074c01d0f56 0x3a600580e91546)) (q (w 0x2c06e85bf15d5 0xfa401d4143803a 0x39c5d385a5089a 0x741fc80b5033e) (w 0xfbc20583b88077 0x33ea073c0ff134a 0x92c0a180e70f0a 0x2c01d845901ba)))))) (q (q (q (q (q (w 0x269468b8b9881cf 0x37422a80e704d2 0x3a407f800b0076 0xee01d80e881cf) (w 0x3444074cd0f19f5 0xedc463803b01ba 0x152a01dc00b01ce 0x9f40d881af0366)) (q (w 0xec06980cf076e 0x18e2073c0ff0016 0x33c07381439a1e 0xe6401dc00b0076) (w 0x30cc5fc40e781fe 0x6cc0d3823f0327 0x7c03e81b1035e 0x39e01d800b01ce))) (q (q (w 0x741f3801f159d 0x56401d83e683ff 0x64a0acc0e70016 0x6c40d781b3123a) (w 0x9c68781a70327 0x2c073812702b2 0x9c0a1800a81cf 0x50c0d1842c8287)) (q (w 0x9f420983650706 0x39c01d8459004e 0xf9c00f81a681cf 0xec07389f503fe) (w 0x27d467d41438016 0x50c005803b01ce 0x39c01d800b13de 0x2c6878c2e8077)))) (q (q (q (w 0x9f4162841281cf 0x50a0accb3d0287 0x22dc0ac8193034e 0x39c3388aeb0346) (w 0x740d3800b1a1e 0xec06780d081cf 0x2e07385a50016 0x3fc22b847f112d)) (q (w 0x39e07f836a8077 0xa0a1c0ff10e5 0x3fc25d400381fe 0x64e07f8ac482b3) (w 0x22520ffc0ff1475 0x3fc55e423181fe 0x91607f8398847f 0x114a13ec0ff0d61))) (q (q (w 0x3fc4d242a981fe 0xb6e07f8bd6856f 0x10421b2c0ff17e1 0x3fc5fd436b81fe) (w 0xe8e07f8cae8733 0x341a1d7c0ff1641 0x3fc29143b981fe 0x104607f8a568793)) (q (w 0x35b21f8c0ff07e1 0x3fc5ef441381fe 0x112e07f8a98886f 0x2bba229c0ff1919) (w 0x3fc696445581fe 0x124e07f8bb288af 0x101a25dc0ff0b01 0x3fc080440781fe))))) (q (q (q (q (w 0x7ee07f81fa8203 0xe6a1b7c0ff06dd 0x3fc04a439b81fe 0x3fe07f855c812b) (w 0x136a15dc2bb06bd 0x32c50f435f817e 0x377407a416982d2 0x1a421e0c3c101e6)) (q (w 0x136e0768c330a8e 0x14261ad835d11d9 0x148e53a800b1959 0x363c310454b8fd2) (w 0x16061bf896c8abb 0x1ec302855912cd 0x15762ae81a30bbf 0x11b42a545e79866))) (q (q (w 0x25bc355858f08ce 0x1fdc17785790a12 0x152e3e987f50fda 0x32c3bb84a30fd9) (w 0x18161ad835906ae 0x1ef2185c30b10b9 0x12ea31ccd2b15f2 0x100a32cc2430d0e)) (q (w 0xd641eb46759632 0x5ac3f643d786b6 0x1fa40ac8db90e36 0xadc20188fb06ea) (w 0x35fc24c805d0866 0xd6c1ab83b70926 0x19d20b5c5e70fe2 0x10ce1db852306f6)))) (q (q (q (w 0x32c1bf8cd302a5 0x40c21987e90c42 0x1fc41ad835702d6 0xfdc36b41538bce) (w 0x1fac30287f682d7 0x128c475460582a6 0x1fdc3f68dbd0ceb 0x119c1ad83590286)) (q (w 0x1fa41bd8523164a 0x52c2f387f10c0a 0x35f20a9c1530fd6 0x18ac58786d70312) (w 0x11244d886570e36 0x1fd43f682ef08da 0xd6c1ab87d30fee 0x54c39e85e70fe2))) (q (q (w 0x196429146058fd2 0x18162f387f10c0a 0x82c65082bd0629 0x854069862b0b6e) (w 0x122c29986f90cc2 0xcc425185b90136 0x1f4c3fa87ed0fee 0x54c39e835b06b2)) (q (w 0x1fc412182c10fd6 0x18143de82cb0bce 0x2d740d982a2842b 0x1be42bb86d7046e) (w 0x3284356858f0312 0x195c48b862b0d56 0xbbc23683310892 0x1f4c3fa87ed0fee))))))) (q (q (q (q (q (q (w 0x1cf4165835b06ae 0x179c3f8824302a6 0x8543f486050f7a 0x25cc38d41538a96) (w 0x5dc0c087bd0e7a 0x1be431c87e915ea 0x1fc43c5846d09e2 0x151c2c7858d131e)) (q (w 0x18ac30886ab0a86 0x14242bc86a312de 0x64c310421585de 0x355215ec5470f16) (w 0x18822a5c35b06b2 0x23a42a587eb075a 0x151c3c586390c46 0x5dc3fb87ed0fa6))) (q (q (w 0x1f4c23382bd0e7a 0x27940ac42bd8fda 0xeb610d83b7111e 0x51c39e8d190dad) (w 0x128c47581770312 0x151c3c583ad0fd6 0xd6415e89b10e36 0x1fdc3f687d306b6)) (q (w 0xaf62a187f0828f 0x149a0a3c7ef028e 0x18e439e80b502ca 0x13c43c583a505aa) (w 0x31f42a187f10a8e 0x245c31586110d56 0x1fa423684490cae 0x1fdc1778215028e)))) (q (q (q (w 0xd5c3e987f50fda 0x51e0a987ef06b6 0xedc11f87990a61 0xd6c1ab85a282a7) (w 0x148c1878454842b 0x1ec0ff430f8486 0x168e61987f08a4f 0x86c0a380550f49)) (q (w 0x49c0fe40558c42 0x31ec279871a83fb 0x1ab437c8b5d12e2 0x36c0fe87bd0662) (w 0x245c3158667060e 0x1fd43fb82150cae 0x51c3d287ed0fa6 0x8f20fec0550fd2))) (q (q (w 0x1fd42dcc2151246 0x14f629e890a8bcf 0x14f42988c2d17a9 0x1f4c0ea87f68c0b) (w 0x16e610a85b908da 0x51c3d284ff01b1 0xb9404a87ef057a 0x21f41f481770b72)) (q (w 0x11b410a89170cce 0x7f439e80550fd2 0x51c3d287d30fda 0x168c27f8620857b) (w 0x199c43e83e9057a 0x1fa42368215122e 0x1f4c0fe873d00aa 0x85202ac7f50fda))))) (q (q (q (q (w 0x1fdc3f6854b1282 0x1fa43fa80550fd6 0x196415ec52303fb 0x15cc16183648b73) (w 0x89c0dd891f0446 0x2542b982228587 0x8ec21d86090592 0x6ec11382c3118e)) (q (w 0x1e9468686208447 0x231c20642c3828e 0x30cc0ee82c3054a 0x51c3d282230b0e) (w 0x16e43f882bd00aa 0xa965ad83768447 0x188c474854b0fd9 0x9fc15287bd1186))) (q (q (w 0x25413282e504de 0x51c3d287d303ba 0x30cc3fb80550fd6 0x1562dc87f10446) (w 0x3842a385270f15 0x1fbc0a387a501b2 0x1fb40fe80550fea 0xa416f846280ab)) (q (w 0x484153862113be 0x1e9406f80550246 0x119c33a41fd828e 0x148c3f582238fee) (w 0x151c3f887ef0866 0xd6403e878b1866 0x5740b2826586b6 0x1e9406f81fd1176)))) (q (q (q (w 0x32f431041fd828e 0x1fda152c1470f4a 0x1a743fa80550a12 0x1be423784490ca2) (w 0xd6c1ab82a50316 0x7f63f681fd0fd2 0x1e9406f82650461 0x12d42f340df828e)) (q (w 0x1fa43e981810fee 0x7f438d818101be 0x2da132c7ed0fa6 0x1fd205bc2d90606) (w 0x7f43f680b70cee 0x1e2c5db807d02c2 0x2de0a387a50a8e 0x2dc208828318ad))) (q (q (w 0x151c3f8878b00fa 0x2de0a387a50a86 0x2de05b82650fdd 0x8563f482150fe9) (w 0x54c3de40df81be 0x1fac09388551736 0x1f449d81030922 0x151c3f8878b176e)) (q (w 0x37c3f7829f0a86 0x1a842db86550cbe 0x2dc14485670d46 0xd640fe871b0302) (w 0x1e943e9835b06ba 0x2de3f68055028e 0x1fd206fc32f19a1 0x1fdc2518a2b0af2)))))) (q (q (q (q (q (w 0x1541ad835d06b2 0x161406c41538fda 0x1fac1db8b7d0fea 0x15414f87ed02a6) (w 0x151c3c585430fe2 0x6060a387a50fde 0x2e2c2a687550251 0x35fc5be852b0a62)) (q (w 0x2dc0a987eb076e 0x150c3f88055053e 0x60400e85470f16 0x1563f781470f4a) (w 0x17448882310429 0xf5c4ff80b50cba 0x5dc1ad835909c6 0x1fb43e980b70e7a))) (q (q (w 0x5ac5cd415380aa 0x2dc39e805d00c6 0x5340818d7e82d7 0xeba00ec0b5003a) (w 0x1c6c08181818072 0x17840b58d4d029e 0xedc21982150cae 0x1cf40bb81530fd6)) (q (w 0x1543f687d3016e 0x10cc02941538f7a 0x1540a387a50c42 0x88c291414782a6) (w 0x1cf40bb835b06b2 0x1543f687d3016e 0x250410a40b78fd6 0x1fac05b87f70a96)))) (q (q (q (w 0x9242d187ed028e 0xd4c33e8150816f 0x1e2a0a3c62b0bc2 0x15602a80b70aba) (w 0x39a05bc0b502e9 0xecc073415386ea 0x1f9a0bac37502d7 0x37447b41fd82ee)) (q (w 0x88e0948498842b 0x9964508db703cd 0x36dc5b188790825 0x1e40ff421f843e) (w 0xa761db829c854b 0x2de215ec0dd048d 0x283c0a642c3831a 0xe9402082aa8593))) (q (q (w 0x184453d860105ae 0xb22155c0550bc2 0x128c52a4357822e 0x128424f865a86b3) (w 0x90c1ca435b80aa 0x39c25d837886bb 0x2c2419183a286cb 0x117a191c24315ca)) (q (w 0xd9625d836504d2 0xd9459683230345 0x2ddc3eb43658486 0x2d411843778fb2) (w 0xb541d1c19f06f3 0xd4c3118901074a 0x29cc02e825904a6 0x12d467e43d78196))))) (q (q (q (q (w 0x174081821e881b 0x3f221dc60114f6 0x9619180250702 0x8761a2821d0885) (w 0x2712191c91f01d9 0x16dc1a8834f03e2 0xc346d043458c56 0x21fc11e444380aa)) (q (w 0x1246341851088bf 0x37e64988ef01bd 0x2be2271c5bb0d6d 0x1802284c4a311c2) (w 0x1892288caa710ae 0x87c0764425884a 0x152e21d80ec843f 0xd6a2aec0f90bb1))) (q (q (w 0x163c26288db055e 0x175c1c288690cce 0x292450d8a410bb6 0xd6a2b9c0cb14f6) (w 0x131446d82af071e 0x21a4333858f0b22 0x286c52185db0bae 0x1540004587829a)) (q (w 0x168e02a85ac8003 0xd822d6c0550b5d 0x15431b436180aa 0x16e602a892c8b5f) (w 0x16822ddc0550bd1 0x1541e545a180aa 0x4c602a81308797 0x1ae21fdc05507f5)))) (q (q (q (w 0x15414345e780aa 0x17a602a8c30850f 0x672304c0550d19 0x1540ec419d80aa) (w 0x17b602a85ec83b3 0x28a2cec0550b39 0x15408c40a380aa 0x188602a862e8233)) (q (w 0x1a2317c0551b31 0x154119406980aa 0xc3602a830c8467 0x12da028c05500a1) (w 0x1541e044b780aa 0x3cc09984c480ab 0x176c2eb85cb0cce 0xbb405d8cb302ce))) (q (q (w 0x52c085413382ee 0x59e6818cf28217 0x353210ec1bb0439 0x217c3f043c198c2) (w 0x14fa2e5c74b0dc6 0x217c3a145178a2e 0x29ea29fc7d90dba 0x25da31bc0cb1806)) (q (w 0x28cc3a74639896a 0x328442346519916 0x21243d987e10f96 0x3b448e8bfc8cab) (w 0x19760d38cb68cb7 0x7f641381fd0ea1 0x16e233ac21b092d 0xb4c4c682930b42)))))))) (q (q (q (q (q (q (q (w 0x19f61fc89fe8527 0x8840da892f0a2d 0xd8c1f783cf11f6 0xd2c2c741b58766) (w 0x8ac478422185de 0x1d40fc41f183e2 0x1b40fc434b83ba 0x7e607081fe80db)) (q (w 0x145e18880470625 0x66a346c7a706a1 0x35cc2cf46918086 0x2ec42624693866a) (w 0x18a448b88dd089a 0x128431046958c46 0x131426483910012 0x173446e80f501e6))) (q (q (w 0xb4c52180410c1e 0x10605d81710f0e 0x1324004811500a9 0x3d40a688c9098a) (w 0x5c42e685b511ba 0x157c51440098176 0xd8414c81150942 0x170c2e285ff0b42)) (q (w 0x3404c842f015a 0x5c407a80f3072e 0xa4c051400d855e 0x45400884a1071e) (w 0x53446484c50992 0x17242e785d70ce6 0x164416a82af001a 0x24359860f131e)))) (q (q (q (w 0x11ec0b880bb0082 0x3612980ec8013 0x13fc020c3b70cb9 0x2665d78d0e80ab) (w 0x36f40c3816509f1 0x3ac6de40ad81d6 0xfdc593876082e3 0x3b42a381870fbe)) (q (w 0x3ac52780ad02e2 0x3b43c68d0e815b 0x5943c6800481d7 0x5c6056813b1662) (w 0x62459881650149 0x296056813b02e2 0x18f20b8c243081d 0xa4e05283f7164e))) (q (q (w 0x320447b889909a1 0x1dac0d78bbf180a 0xa4c63987610366 0x2e6c1b6837b033e) (w 0x1e541fb8b271b22 0x4ec052816500e6 0x5dc39c4293815a 0xd46c342998f76)) (q (w 0xa0c0b28cdd1662 0xd403a8b30806b 0xabe116817e806b 0x2c5211ac2350689) (w 0x240435585910a16 0x2b2c07643458496 0xe5e276856286c3 0x10be17980bb1485))))) (q (q (q (q (w 0xc5a276c5ef1595 0x10ba2afc8bd1366 0x2334553442f8522 0x300418b45c3937e) (w 0x1716307861d117a 0x1f3c64d8adb0de9 0x1f5c08b87ba8b93 0x133626680248b9b)) (q (w 0x158a22cc45901f9 0x148a0e2c1c51006 0xe5201dc2310076 0x265a118c1a7116e) (w 0x11921cac48d1562 0x207a16fc46305be 0x6263ef86e10312 0x17be06e81651351))) (q (q (w 0x5b22ffc99b01d9 0x1bc047416d87c2 0x34c40b2814300ae 0x1f0a02bcb310062) (w 0x15c2fe406f8532 0x151c5f240578bde 0x17bc02b816c811f 0x5b62f78b3080af)) (q (w 0x17bc0b680311b79 0x9b4101845282db 0x2c41f8420384d6 0x5b402b816501f6) (w 0x36f406b8b311a62 0x11fc1f840b18bde 0x15c6de8b310162 0x119c29140578bde)))) (q (q (q (w 0x3ee0b285d28163 0x3ec06980ad0275 0x2b408080e8815b 0x151c0c440ad80ae) (w 0x15c056864081d3 0x3ee60c80ec815b 0x116a034c1cb00d1 0x28b407641018016)) (q (w 0xb945e589288277 0x2b402b81be82db 0x2b62a18ca280af 0x39a0c4c28501d9) (w 0x349c59e41cb86e6 0x343c5758cfa84db 0xb0c0c68a9b034e 0x118c1548464831b))) (q (q (w 0x34943c6868e8533 0xc52154c1651946 0xdb448642c38ada 0xfc61f484c107ca) (w 0x18bc22783850991 0xb5a229c4b10bd2 0x175c48086010022 0x28fc11d445b8196)) (q (w 0x19cc2bb861108c7 0x202a232c4c513f2 0x1c7c3eb88191386 0x86610c80ec8983) (w 0x15b6454869f0ac9 0x1f6214ac295102d 0x128c5a7406580ca 0x98e13188da8ba7)))))) (q (q (q (q (q (w 0x27c415c839106b5 0x3d426288db18ce 0x173c33386ab01e6 0x37141cf8657122e) (w 0x34f407640f3817e 0x34ac42b843a81eb 0x34ac39c42b981da 0x4c454a86d08723)) (q (w 0x245c25183ff0af2 0xe7e46d866712de 0x16cc48882210899 0x31343e8422190d2) (w 0x19242dc443b8f82 0x10ec3e140a18142 0x173e5be80ec8877 0x6422f7c86f1015))) (q (q (w 0x40c50e41918692 0x10ee66b843a8693 0xa5648882210529 0x2efa1e9c91107a6) (w 0x220457a4621860a 0x347231ec50b0b22 0xcc43af46998196 0x11b42bc839f19ce)) (q (w 0x1a7e0658a008d37 0x13d44eb80cb1b3d 0x9fe13f85408d53 0x2b2a1c8cca10721) (w 0xd643e845418406 0x1ab63e187c119ae 0x119623286630ccd 0x198e06582ef0b0d)))) (q (q (q (w 0x128c22fc45f1151 0xe1400b841e8d63 0x113c59782d50992 0x12c4089890111ba) (w 0x3694311862903aa 0xbbc1988ca118c6 0xe1635e823c802f 0x180200bc46d002d)) (q (w 0x13b42a046b99236 0xcc44df454183ba 0x1af63f287b7109e 0x3024364c0b51309) (w 0xb94054410b8216 0x176430c811d02e6 0xcc42e140a990c2 0xcc436480a88d97))) (q (q (w 0x2ec2c340a9822e 0x1b2641c8c9d0e16 0x70c1b28459081d 0x90c2c3890f1012) (w 0x67a207c839104e 0x116605a80cb06ca 0x45c22c811d081d 0xbec399440f85de)) (q (w 0x116640b86fd16d2 0x120e64c84830715 0x249425b812f0215 0x189423e84770bae) (w 0xbec57c89050c46 0xcc424186fd08b2 0x77410388190af2 0x42e40b87c1101a))))) (q (q (q (q (w 0x4be02e8a3d0a01 0xeac1f489110e69 0x22bc4ff8a1d0bb6 0x375a23bc3ff022e) (w 0x2484236829105de 0x120e47c83e488fb 0x1a9c2b0832d1b61 0x17c31585a10b46)) (q (w 0xfdc0f486d30ce6 0x11dc02e848307d2 0x1eb43ab80c30192 0x11f434f8a010f56) (w 0x17e1ff81170296 0xbe40a183bb03c5 0x8e45a7833918fe 0x1f0c1ac84a319ce))) (q (q (w 0x1f3c3ad852308ce 0x128c09842398a32 0x67c3ad87c319ae 0x15e427485190472) (w 0x146c6af42398f9e 0x1ab41b6819f0946 0x358457487c319ae 0x92c3e58c3303ba)) (q (w 0x1f3c3e885790472 0x2a407642398f76 0x1f9442783bb98ca 0xfdc14d8a1c88fb) (w 0x13b43c1429b87d2 0x251405482071956 0x12de1bd81dd1ac2 0xa6c1f284cd11ed)))) (q (q (q (w 0x45c25b80ed18ca 0x12de291846706f6 0x12dc266c3bb104d 0xfe46ad8a20896f) (w 0x45c25b87e706ee 0x3b225bc52308ce 0x120c2a0829b8536 0x1a6c500805d016a)) (q (w 0xffc08b846d08ee 0x13b426687d889db 0x12de28c84b7033e 0xeee3f083bb1091) (w 0x67c135805d08ed 0x2ba42aa88270602 0x21c0ee80a90c66 0x92c1dd85451866))) (q (q (w 0x21e11c847d096e 0x148c23385d30f85 0x32c21d42398f9e 0x1f442bc8239033e) (w 0x21c3e787a1192a 0x22a402e83a28473 0x18742da88af10c2 0x9ae08b87b70d7a)) (q (w 0x11fc0a182b7163d 0x1bda21dc70b0747 0x10bc21d86cb0746 0x11de291837b0102) (w 0x17c3d1856d0fcd 0xd1445e405f833e 0x227435a434585de 0x15e401d858b00ba))))))) (q (q (q (q (q (q (w 0x142c1a287e70dee 0x10bc5748b150386 0x119c040824b0522 0x9ac02f852308ee) (w 0x21e0438239022e 0x292211cc1a115d1 0x211c3d9882108da 0x90c32784d084d7)) (q (w 0x30cc686875c868b 0x21c1a2842f8f96 0x2d445b891e88ef 0x236a0a3c1dd028e) (w 0x358223ec7c319ae 0x2a2225bcd0d034e 0xd9c1d5805d0cfa 0x2cac47d83e506c6))) (q (q (w 0x286c4b0436386f6 0xadc1348a21016a 0x119c08b836307d2 0xdec25b80ed0a46) (w 0xd8e23b8087068a 0xd6c2dd81ab150d 0x7a424f84a107da 0x209c2c78591098a)) (q (w 0x1ad441c884f0602 0x2a40a386e90ce6 0x343404a802105ca 0x67c27482490696) (w 0x2a461983ba8153 0x21c1a2847706c6 0x100c1e8855a8153 0x50c137850b056e)))) (q (q (q (w 0x1bd41a9859108fe 0x19ac004862b10d2 0x119c46d89b10ce6 0x32543e1875b0f8a) (w 0x1eec3e787d10f42 0x17ec63786c68357 0xfe42ec8a21127e 0x17403d89ff115e)) (q (w 0x23ec1f284870756 0xd6e1bd85231656 0x2d450d811d104d 0x50c13489cd1442) (w 0xd6c1f483ef056e 0x45c291865908ce 0xfa462988e286c7 0xddc1ad84a307f2))) (q (q (w 0x45c29184670fb2 0x19640d583630fce 0x2a4043852306f6 0x31f40f985aa86b7) (w 0x21a419d835310ba 0x4442bf862b0c22 0x27e4339866b18c6 0x335c23e84a30ae6)) (q (w 0x1d6c3e2819f0f86 0x1e8464a83638f9e 0x2a404387bb0fa2 0x213c20787b886ef) (w 0x90c31884d08777 0x209c33187b8881f 0x24a223bc8390602 0x81423b8d49144a))))) (q (q (q (q (w 0x22bc2ec893f0d8e 0xf941ef805d0756 0x11dc4274487822e 0x8142ae88a888ef) (w 0x19a2266c1170f6e 0x1eac25188db01f2 0x47207cc1171242 0x3e417784ed8196)) (q (w 0x9ac23b8331099a 0x9ae08b848706da 0x1f9c3f286b10fb1 0x9ae13584878f46) (w 0x103c1bb80a9033e 0x1eca266c08706b6 0x1b6449440f981f2 0xcc407c80cb023a))) (q (q (w 0x286a07cc11708ee 0x1f943ec80cb08da 0x13341f480f90f46 0x67c1bb8117081e) (w 0xd6e054808706b6 0x27fc1fc85bd034d 0xd9c1d5805d08aa 0xdec59588fb07ca)) (q (w 0x47436c87d8881f 0x273451080b509a6 0xfbc15b814304d2 0x3b420783e907ee) (w 0xdec0d5830f0a46 0x2a41ad80870a46 0x121c63283ba8357 0xfa407c8c4a84d3)))) (q (q (q (w 0x67c1bb826904d6 0x21c1ad80ed0356 0xb9439940878152 0x67c2aa85c113f6) (w 0x42c1258ae90c66 0x1f0440c833103ba 0xe8c22c40a9902e 0x3e6291837b1016)) (q (w 0x1ccc172890318b5 0x170440584590662 0xcc440b80f9033e 0x206405484e10f82) (w 0x3e61bd84b68153 0x192406184090029 0x12b42dc84430c76 0x7a411e83eb07da))) (q (q (w 0x20343b4880b0b82 0x175c07c819f102e 0xd3c32b86730c46 0x343436d82e5028e) (w 0xcc4274834b012a 0x2a41a287c11032 0x2a41a288131866 0x18f200ac0870fae)) (q (w 0x2ba458a84670386 0x2c43fc40a98a46 0x206419884bd0e66 0x543d482ef0f82) (w 0x2c604387d7102e 0xf941e882610ab5 0x276c1f48b2b11f6 0x202c2858c330992)))))) (q (q (q (q (q (w 0x119c32c85911026 0x202a07cc52306f6 0x3e40cf87f9002e 0x189c314886911ba) (w 0xbbc05888191942 0x1f5c40b80150f52 0x21c3b4880d0f82 0xfdc61d81be802b)) (q (w 0x540a580879662 0xa14048813e802b 0x30cc048c3f700ea 0x119c2918cd68163) (w 0x42e02e8a1c81f3 0x119c2368523033d 0x5d620d8174828f 0x148c01d84670215))) (q (q (w 0x6ae2a080ec8217 0x266a130c5b10c5d 0xc42134c07503ba 0x175c30b8151016e) (w 0x17d205bc34f0c46 0x16b42f4426b8b46 0x2fbc2ef88b6868b 0xd6e1fb80548697)) (q (w 0x1b9c42f81030829 0xdde1ad80ed076e 0x213c19884330696 0x774153434b8f9e) (w 0x175c00e8377054f 0xd2c1728af90c46 0x1f3c219884f0662 0x19fc28584848697)))) (q (q (q (w 0xedc02a865d07d2 0x161414d43778af2 0x15432e81030016 0xedc0ac83af111e) (w 0x53c153800c8537 0x12745718233003a 0xa6c39782230212 0xddc3e887811072)) (q (w 0x52c219819f08da 0x1dba006c3b70072 0x95c1e0429b8bbe 0x88c084849d087e) (w 0x1f0c198814b0e42 0xfdc29f42238af2 0x88c1d780550206 0x1f0c198829b01da))) (q (q (w 0xd2c01c800d104e 0x3600a83b70296 0x135402e83e90691 0x40c6b786bc8447) (w 0x32c06f872d075e 0x20942198291033e 0xe400687cf0f6e 0x2ab212bc015076e)) (q (w 0x32c1108a7d0bb6 0x3e43d08433033e 0x40c520429b876e 0x1ee41d7829105de) (w 0x1ee21a4c3310ba2 0xd2e2368bf318c6 0xea432e43498692 0x12621ddc3b70747))))) (q (q (q (q (w 0x127402a865d0446 0x10cc0cf834908da 0xe4006829b0776 0x88e12b8015076e) (w 0x95e41380cb0979 0x1eac4948433033e 0x3400a82230f86 0x88e0658220801b)) (q (w 0x10b448e86310345 0x541db800d0486 0x1f9c2368376801b 0x1f643f28433033e) (w 0x42a14dc00d002a 0x12041dc83e90206 0xedc291837b11f6 0x286c5338a488217))) (q (q (w 0x11b40658a7d0206 0x1e8c032810b033e 0x1f643f2814b0536 0x42e00a83b7001a) (w 0x90c48e83a90ec1 0x5400683b70216 0x42e1388170801b 0xa6e1ba83f507bd)) (q (w 0xb3400580310065 0xa6c0ac888f0cba 0x15c0b28015076e 0x345988d311b7a) (w 0xe8c48e400d8296 0x540068243076e 0xc66b080ec801b 0xce41687750689)))) (q (q (q (w 0x2a214dc64f0471 0x2a6291808105de 0xb36125864f0eb9 0x92c1a2c64f0cdd) (w 0x193c1728c5a8693 0x193c47b43a38496 0xb341d180b90496 0x92c14d819f08da)) (q (w 0x147405b43a38692 0xcc42bc805d12fe 0x142c413899b05ca 0x258c31981dd18b6) (w 0xb341a483a31042 0x68205bc24b0c9e 0x1a62166cae91a72 0x240422d85a315be))) (q (q (w 0xd4434686230226 0x14d413043498522 0x19cc263859f0786 0x4fc37342618d8a) (w 0x8a6137822904ee 0x199c22982610989 0x176c2eb85e11222 0x16c42d4827b061a)) (q (w 0x211c3be88350452 0xbac42783310196 0xd22114c7b705ce 0xbac114868d021e) (w 0x213c19887b70efa 0x67c065884f097a 0x1edc2a28c33059a 0x13a43e78825108e))))))))) (q (q (q (q (q (q (q (q (w 0x98600680b70496 0xdec0a181631525 0x114a0b1cd450a46 0x67c06583a50742) (w 0x184446e835302c6 0x1acc1f481d50c56 0x163c43d8b4f0d6a 0x32543e885790e66)) (q (w 0x1d6c3e180f90f42 0x3405b824b0f8a 0x35320b1c261002a 0x6b42d18c93001e) (w 0x188c10782130bae 0x3e0848351133e 0x17411e83f103d1 0x32c1118a110cd6))) (q (q (w 0x14e43ac42238522 0x2dc17787b31866 0x1ee213bc00d04c2 0x88e23680b90446) (w 0x9dc11182570f55 0x9840b180a9033e 0x2de00680b70496 0x2cc465182691865)) (q (w 0x2cc469881650162 0x2dc006814b1946 0x50c1f48d44816f 0x30cc29c876082c7) (w 0x2de05b800d0fc2 0x86c14d8cab1441 0x98668681a684af 0xd1400688471866)))) (q (q (q (w 0x286c0b1870884ef 0x148c23381090266 0x19cc315843c82c7 0x12740ac84c50902) (w 0x2ef461942cd88ce 0x19bc0818a1b07d2 0x213c19882cd0cea 0x288405a81630e5a)) (q (w 0x1f3c291821b08ce 0x1edc00a800d108e 0x18bc2048a4682c7 0x6b42d880610c96) (w 0x12cc257827b033a 0xbac1078213001e 0x1514147828b0466 0x37c64981690592))) (q (q (w 0x3e0658109065e 0x17435c8229119d 0xfcc28383e50386 0x1edc06583750a26) (w 0xb2206fc84f0662 0x99c24b820b0206 0x141c15b855704e2 0x1ec0ef837f12ce)) (q (w 0x30cc06f81590cde 0x1cb442783310a8a 0x58c0cf80cb001e 0x1f3c3be88350912) (w 0x543db800d108e 0x52c53c882504ee 0xdb4097400f816e 0x178448b8151089e))))) (q (q (q (q (w 0x8c206fc6730cce 0x343404a82610576 0x7a465286e2812b 0x3b423680df187e) (w 0x76402840df9866 0x2d4c37185cb04ea 0x1c06f80bd0e0a 0x1dd442483310d1e)) (q (w 0x2540768c33105a 0x67c006846d085e 0x1e00a814b04ae 0x34003809512c5) (w 0x6fa003c00f016e 0x1e0a580070056 0x23f4339851d0469 0x146198823d070a))) (q (q (w 0x15dc22082bf0545 0x142c1388485009a 0x259c28380e707d2 0xdfc0ef89c1079a) (w 0x14424e875900f6 0x1ee4040819f1866 0x1e843d687b31242 0xfa42d2404d82f6)) (q (w 0x119c0818a1b034e 0x38a028c0b50a46 0x28144ed814313be 0x86c5108051073a) (w 0x1460a582c10a46 0x32c23684650479 0x40c0168a7a812b 0xfe43ae849700f6)))) (q (q (q (w 0xbbc3e881d5165e 0x37e24e80cb08da 0xb4198807b11ed 0x38e0658a7b1b4a) (w 0x23dc03d82b712cd 0x1a5424b8af904e2 0xbbc06f80e30206 0x37e24e80cb08da)) (q (w 0x25406f83d701d9 0x1341778051033e 0x2dc0078007001a 0x15dc231404d802a) (w 0x119c510858f016a 0x164204ac5230436 0x7341b881ef08e2 0x18fc32685f1083a))) (q (q (w 0x44c08783fb0b46 0x144453d83a50022 0x21a404a819f0196 0x189c2eb8901122e) (w 0x209c1988ca10c46 0x1db43d589290a8a 0x13a402688210f86 0x3c003800d0912)) (q (w 0x258a007c015016e 0x2cc469881650122 0x1c00781770296 0x342b84007801a) (w 0x1f64028800f800e 0x460038015016e 0x1d8415b805d12cd 0x1361fc8271148e)))))) (q (q (q (q (q (w 0xdb41f283f302b1 0x324c227805d0e32 0x199c2f0891702a2 0x11b424e823d0ce6) (w 0x29ec044802c80a3 0x13402884970206 0x440cf846d0196 0x1f943dd80b71866)) (q (w 0x1e8c3ec800d0fc2 0x4600a8007001e 0x59469880b11661 0x1c3f0800f0022) (w 0x3b2003c00d0296 0x9bc2e2400f8b0a 0x4645788670b6a 0x22f418b81c70d21))) (q (q (w 0x36200ac9010c2e 0x6e406c402d83f2 0x45c1778010809b 0x240430b855e8023) (w 0x226081849280a3 0x166a04aca7b033d 0x1e7467740b182de 0x5ca05bcafb04de)) (q (w 0x185c47489251962 0x37e19886230c4a 0x1141c683bd0841 0x1b1c46d84c7186e) (w 0x185c32f88dd0d76 0x37c05b86bd0c3a 0x205c58181171a46 0x1f3c4278331000e)))) (q (q (q (w 0x9bc3ce81a2808b 0x2aac2cf40b795f6 0x189430b8925062a 0x40c04a40e38c46) (w 0x127432e84990d4a 0x185c2da86bb0b3e 0x2dc3db81910c3a 0x82c0718af915f6)) (q (w 0xedc29585310a66 0x151c19880ed008a 0x20d442087cf109e 0x11628c8007053e) (w 0x1d6c0cf8cd7073d 0xb5405a8cec812b 0x122c2c683f909e2 0x19ac30888e910d2))) (q (q (w 0x131c1df86730cce 0x11d42cc859d050e 0x58e2518b4f08f2 0x143c2f383eb04f5) (w 0x237443484c70b1a 0x151c0b186c30d82 0x58e2518b4f08ea 0x249446e859d098d)) (q (w 0x58c1a986250c52 0xce419d847508f2 0x1e8464a8977169e 0x1f142518095009a) (w 0x151c07685790eb6 0x15443ce41638f92 0x1d720b4c0d909fe 0x335422641778d4a))))) (q (q (q (q (w 0x335c06582b303aa 0x5dc64a87a1033e 0x1f041db852b02d2 0x15e42a380ed02c6) (w 0x1c14f87d10f92 0x2a420bbc0450a32 0x2bc24e83ef0652 0x120c385872f133e)) (q (w 0x100410584131452 0x9bc14183ff0bba 0xc045e0806d040e 0x4b43ce807b033e) (w 0x52c06c804d0cee 0x22f2057cca91032 0x186c2d98011049e 0xa44298820b0aea))) (q (q (w 0x15d40f686908023 0x18442db88af117a 0xcb419582910bc2 0xeac008412d8b86) (w 0x146409686610d8e 0x54311401181da 0x56177886706a6 0x1ba403a814519c1)) (q (w 0x16bc0d681eb04f2 0x127c2f3859108f2 0x4b400886b50942 0xcac196801504de) (w 0x1ee414882ef0b86 0x151c07680af00be 0x210c65488390f02 0x1464003829f1032)))) (q (q (q (w 0x3a008c177008a 0x204422c854701aa 0x3640de819f0d36 0x66a007c3310a32) (w 0x10c115842305f2 0x10fc06f89770f5a 0x128c69188e50d96 0x561988579022e)) (q (w 0x17cc31184f10d09 0x20443d482ef1942 0x5202fc3310af2 0x44007805f18ca) (w 0x5dc0228519000e 0x67c35281a2801f 0x67a008c2ef0446 0x12741d7838513ca))) (q (q (w 0xc540818499097e 0xcc42cd86c50b6e 0x82c00887b9009e 0x14ac298853302d2) (w 0x3c568865b076e 0x1c14f804502ee 0x178413782c6801f 0x10fc362820b010a)) (q (w 0x3b419885790c3e 0x185c35d80b08023 0x5b414488ab02e6 0xbd417283310eda) (w 0x209417d86ff05f2 0x23a41ec8530802b 0x2bec08386230416 0x9bc3ce876e808b))))))) (q (q (q (q (q (q (w 0x540cf804500bf 0x442548579053e 0x17bc07686cb0f56 0x1c40f85471016) (w 0x3c3e18825104e 0x143414340158a32 0x21a42cd858d1ae6 0x18943138617124a)) (q (w 0x129c00a8af90c46 0x202c2f780110952 0xcc441285790a32 0x207c2a387c3104e) (w 0x24a2008c007001e 0x82c0718af9016e 0xedc29585310a66 0x151c19880ed0022))) (q (q (w 0x3c3e1881f104e 0x32fc007c007053e 0x3c0eb4011800e 0xda40764015800e) (w 0xf14019404597fa 0x44c0878393018e 0x2e425e89770c4a 0xbbc65086cb0be6)) (q (w 0x15e402288830522 0x33140088331002a 0x3c6bc8007001e 0x463f3800f800e) (w 0x67a00ac4ad0bcd 0x27943d1836d1b72 0x311c1d78d5d14ee 0xedc38c83f900ba)))) (q (q (q (w 0x17340848d7f0926 0x1c67a87bb0206 0x10c5524033801e 0xc5c5128599018e) (w 0x197c35d814d029e 0x1a844b785e10b6e 0x66a021c4a30d46 0x1634025c04b05e2)) (q (w 0x24fc4348317144a 0x2be2ec85db0c32 0xdf418b820b0209 0x119c362845d0b6e) (w 0x2c625183590b32 0x2bd418b804b1449 0x199c30885b711d2 0x269c19a83330ce6))) (q (q (w 0xa1a025c4a30522 0x131c26283c3071a 0x2d402e80b10096 0x13ac057814d029e) (w 0xff4021856309ee 0xccc19a83f9080a 0x1e8c14889a7072a 0x128c34d819f009a)) (q (w 0x15e43dd87db0ebe 0x1f7c2a380ed0a86 0x185c35d85988087 0xa444b58317093a) (w 0x82c29981690f46 0x1f5c1db85310a56 0x1eec14f80330086 0x33d43f280110af2))))) (q (q (q (q (w 0x3c3ef854701da 0x3e00787d9000e 0xb82008c1c71179 0x4cc00440338cee) (w 0x1d6c3e286f51936 0x89c10140438f9e 0x3840ed8b7505c2 0xcc33b82028097)) (q (w 0xcc11382e28067 0x149c07640338cee 0x2be0198826809b 0x2c60f483e900a9) (w 0x21842ec81491049 0x27c0f840b78662 0x5cc18a8af915f6 0x17642eb86190c46))) (q (q (w 0x209204fc1170662 0x53c02e81f919de 0x45c41a80b7013e 0x27e16587cf102e) (w 0x37e5c782ad05a5 0x182405180110b51 0x45408880df018e 0x137c26e859a8023)) (q (w 0x15645de80328147 0xce06c879d00f6 0x17f43ae40e18f86 0x236c263846707d2) (w 0x42071c4a311ba 0x183c1a784230676 0x38c3e140118c52 0x1f0400888dd08fa)))) (q (q (q (w 0x3843d0875b0f8a 0x1f3c3e4854701da 0x124c03d875c8023 0x3b466281030022) (w 0x37a008c7c90a8e 0x176c19d80a70b66 0x5346d28a431496 0x123455788da814f)) (q (w 0x17642eb893f0cce 0xdcc0b540df8946 0x53c02e829907c6 0x2d42c982b701be) (w 0x1f1402184a3014e 0xd8c3e187cf0eb6 0x38464a80110f42 0x33143e4854701da))) (q (q (w 0x1c00787d10f9e 0xeb4094829c8087 0x29ec43f80b0814f 0x1f0c0a580a7033e) (w 0x325400880430f82 0x3b43e880e10f42 0x1f3c3e48cc50a8e 0x209a008c00f000e)) (q (w 0x164c0e540438066 0x53402e80b50532 0x386654814b1922 0x243c5c784f1084d) (w 0x23da071c5b310d2 0x176c07180b50a4e 0x3b417787811072 0xcb419588430a8e)))))) (q (q (q (q (q (w 0xecc1f783e281c7 0x52c64880e100ba 0x175c071898081c3 0x1ee41778ca901c2) (w 0x210c2a380ed0086 0x11dc0cf40e1997e 0x32a441386c901c2 0x10c3dc82ef1032)) (q (w 0x213c421854701da 0x10e003800f0022 0x29a070c1030d29 0x1ec05740e38296) (w 0x29ea00ec01d01b2 0x1ee41778aa70616 0x18ac2f08611003a 0x67c41380b10ce6))) (q (q (w 0x32fc2a380ed01c6 0x1c42780431086 0x39a00ec011001e 0x164c1f480438ffe) (w 0xa644e784c706e6 0x2d4312866900ba 0x2dc0a4857d0f6e 0x741988007013e)) (q (w 0x27e40b800f0022 0x2d4170879d0341 0x2bec43182e504de 0x52431285d915f2) (w 0x2be40b83310296 0x8ac1de81e30b3d 0x249417582e7010a 0x4741ab88e31432)))) (q (q (q (w 0x1edc45480cb0bb2 0x3b404f819f015e 0x20941028547022e 0x1c3be8841102e) (w 0x4400e8331001e 0x1ec01640858a32 0x17c455402d81b2 0x174025876e80bf)) (q (w 0x202c02f82e51a92 0x9ea025c331005a 0x1624041843f0456 0x19a457d88db098e) (w 0x128c2be81490c4a 0x301c3d487ad0eae 0xcc417c82ef05ea 0x17a422184c680f7))) (q (q (w 0xfec2b4847908ea 0x54416a806109e2 0x237431189010bae 0x189449280a30c52) (w 0x39a030c33115f2 0x1a2041c14313aa 0x175c0a882d500c2 0x44c57c86231202)) (q (w 0x149c2684061821e 0x20440768061016a 0x18940a487a90ed2 0x52c2f5807b15f2) (w 0xf3c0e540618662 0x17410585930532 0x53c18a80b517d2 0x185c0a480611b4a))))) (q (q (q (q (w 0x2be431186250bae 0x52c2f5833100f6 0xdcc15b804280c3 0x1bfc14c80438b26) (w 0x474659805d016a 0x17bc3d589291a92 0x21402580611016 0x742f580ed0662)) (q (w 0x3c0a580070022 0x32840a486248097 0x33246bc80451106 0x3c003804b03ae) (w 0x12e008801d0662 0x104202fc2e500bd 0xc5400c820b185a 0x2d405e86170dfe))) (q (q (w 0x352408e862300ba 0x202c2f7805f15f2 0x5ba02fc3310066 0x264c1c28a27077e) (w 0xbd43d487570946 0x11b419882f905de 0x1ea43fc801680c3 0x1841318769101a)) (q (w 0x24a4276401788da 0x17c00b880b0f56 0x3b40078519010a 0x1c008801d0bd6) (w 0x5e025819f0296 0x128c0228c631105 0x5c0eb8cc91af2 0xcc4003804b033e)))) (q (q (q (w 0x124a00bc011003a 0x2fb40d3404b83a6 0x16d410588910a62 0x17e081814d0592) (w 0xb8411381cf04f9 0x64310406185ba 0x2d405e870900c2 0x52c053819f00be)) (q (w 0x1a602583b70a7a 0x1ee0a583ad0251 0x8ac2cf85b108a5 0x199c2978afb0a66) (w 0x82c49289110c46 0x176c2eb82eb05ce 0x29ec6d282c90bb2 0x1edc03d819f0196))) (q (q (w 0x3b4025810300d2 0x75c4128547076e 0xcc441a877d1082 0x1a60708da48097) (w 0x2d4005805f1afd 0x174249407b876e 0xedc02f8151010b 0xc141cc860480bf)) (q (w 0x17c05e86ff0032 0xb9457c86230bae 0x29c0cf807b00c2 0x14f4198814b0066) (w 0x1a942684019876e 0x5340818a7c80bf 0x4089831480c3 0xa5c35786030456)))))))) (q (q (q (q (q (q (w 0x336403080c30192 0x18ac2f085b715f6 0x1d5c49080b10ce6 0xbbc17a89290f5a) (w 0xedc28c833105f2 0x180408180848003 0x237405887ab14f6 0x2be431186290bae)) (q (w 0x6402f819f0002 0x7400b804b0492 0x6003800f0022 0xfcc37082f7047d) (w 0x151c1db805507ee 0x5c198800101da 0x60038011003a 0x67c23686a900d1))) (q (q (w 0x220c1608ca105de 0x409c8d79008a 0xcc4003814b0096 0x3c00b8011003a) (w 0x2862008c7e70003 0x5e25186d912ae 0x2ec14c80430ded 0x5e2c18017016a)) (q (w 0x1e8c00b845f033d 0x128c2a380ed0066 0x1f643eb87df0f76 0x400387e50022) (w 0x1c0008cf5001e 0xadc2c1836e8023 0x3c2c1814b1736 0x467a80110002)))) (q (q (q (w 0xdc6e34001800e 0xfdc03a80931b02 0x2cc42a380ed050a 0x1c0a58be51b7a) (w 0x6000805702ca 0x1e32182810825 0x182007c1a70471 0x3354262401190fe)) (q (w 0x11b40084017948e 0x3a008c3b70162 0x15e440b401981ae 0x12ea00ec5631032) (w 0x2c0b84037948a 0x11661982a88087 0x90c0858ad101cd 0xf9c42981048097))) (q (q (w 0x50c080808280c3 0x3212034c0e706e6 0x1bf203ac0cd11e6 0x2644cd407b86be) (w 0x11f43e8407d80fa 0xf5427d40838f82 0xe7a042cd450762 0x1dac0cb809388da)) (q (w 0x2cfc33740998cde 0x29e236840c813f 0x761488c850039 0x2be233852310b5) (w 0x297205bc9e301d9 0x13c457a40c387d2 0x210c42782f30b22 0x21a433986110e16))))) (q (q (q (q (w 0x191440c40c98cd6 0x2bc5d340d78e16 0x2bd41cb858c81c3 0x234a071c2910af2) (w 0x9c0b041018256 0x42e0ed80ec8213 0x3b2087c1df01d9 0x1dc076411183a2)) (q (w 0x44e124822480ef 0x3b208bc1dd01d9 0x924579407180e2 0x41608280ec823b) (w 0x3b2094c19301d9 0x924567412d9586 0x52659f80ec8267 0x3b20a5cb8901d9))) (q (q (w 0x1e140764169973a 0x5b65ad80ec82d7 0x3b20b7c2491239 0x92426a4173985a) (w 0x5ee65d80ec82ef 0x1afa0c9c3c901d9 0x92469b41978492 0x67646b80ec8337)) (q (w 0x3b20dcc41301d9 0x312407641bf91a6 0x72e6c780ec838f 0x3b20e6cbef01d9) (w 0x339407641cf9ab2 0x7565db80ec83a3 0x3b20eccc1d01d9 0xe2c076415782ae)))) (q (q (q (w 0x77627c80ec83b7 0x3b20efc45701d9 0x92420341eb8986 0x47e124811e83db) (w 0x3b20f7cddb01d9 0x277407641f183f6 0x80e31880ec83f7 0x3b2103cc2501d9)) (q (w 0x74c076420f899e 0x6e00d80ec83a7 0x3b2077c0ef01d9 0x169c07642138cee) (w 0x3fe07f80ec8437 0x3b2111c5bf01d9 0x4fc076422584fe 0x89e25580ec827f))) (q (q (w 0x3b2114cd0f01d9 0x92426d422b8c0e 0x8d62ef80ec8467 0x3b211cc249061d) (w 0x9240da424f84ca 0x95e1c880ec836b 0x3b2130c2e901d9 0xd4076406d80da)) (q (w 0x1161248044806b 0x3b2003c00701d9 0xa9c076409f813e 0x4be124812e84cb) (w 0x3b203ec07d01d9 0xea407642498a72 0x18603080ec84cf 0x3b2016c02d01d9)))))) (q (q (q (q (w 0x24407640338066 0x9a613480ec8123 0x3b2028c05101d9 0x404076405f80be) (w 0x40602b819e81db 0x9de2658c850485 0x171a08cc1190359 0x14c4295820b0a66)) (q (w 0x185408041ad876e 0xcc43a08dbf12ee 0x26440d682798ea2 0x1d441988291053e) (w 0xb2c645873b0e72 0x67a13dc0010e9e 0x151c46e805f0162 0x322c3a78af90c52))) (q (q (w 0x17e000873b0e72 0x2cc41fb84ff19e5 0x43a4874300be 0x1cfc2fe84d080bf) (w 0x98c32883e908ce 0xcc43a08c8b0a12 0x79a13fc73b0e86 0x224c0c481851b0a)) (q (w 0x2cc41fb8547006a 0x26c376827f02ca 0x1d3c3a1805f1b7e 0x1ce43a883310e92) (w 0xb2c13d80010e76 0x17e0148206806b 0x111a075c18b01d5 0x2fd40288185816a)))) (q (q (q (w 0x52411584e683cf 0x9ee0b2818701ee 0x1a213fc8dd0161 0x4a411440698b26) (w 0x2342e8803e8503 0x74407586d50e32 0xd7c16a86f7016a 0x1f5c3dd859109e2)) (q (w 0x1b520e8c54702ae 0x1c6404685d10586 0x7444e680eb031e 0x18442db892510d2) (w 0x19cc334866b0baa 0xa040cf846d047a 0x7740ab87d70946 0xd428c82cb0a8e))) (w 0x1eec3f387d90fbe 0x11b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,98967590600839),(2,9664774160),(3,8670793972341076508718),(4,164713282907300581937537245383196120678425),(5,1728663),(6,129208119935007),(7,15503908998),(8,581898011617301592982373523478),(10,20771641865699894035115444214281109538),(11,58490798723040213455458141154419326990),(12,127008022667415),(13,102815746687022),(14,111833681612737175081148471),(16,127005874454574),(17,14362796096),(18,1058472920454586482),(21,12282028065),(22,8486470648439713308718),(23,12215115830),(24,1040455772025577518),(25,8486326499166307229742),(26,1058472368752803895),(27,1058472920589451378),(28,15503802569),(29,127008022667406),(31,567608602161276513951392656056229189337105),(32,15772377222),(33,8671010148424208277618),(34,15703859233),(36,1277980),(37,71032915284519799867490418),(38,118207567421486),(39,819723859510845494),(40,8376986777851701318903018849419290),(41,117660295028871),(42,15772377296),(43,1761313),(45,111611974221965),(47,109413219229742),(48,8486412101098090381358),(50,8670789456647290773568),(52,968386080339574898),(53,12214255649),(54,91269196996654),(55,102265185058849),(56,87420906364974),(58,4125794409231288888138392282597397246993645578),(59,87420772081710),(61,767588716422459951173956198438),(62,1053944578124800046),(63,14228316295),(64,14564114486),(65,12987489730270518001696),(66,1040451924875911282),(67,15503441953),(68,129207314268187),(69,129205167022126),(70,71032878242369425847541792),(71,126454440779809),(72,8633895969599719088174),(73,2535600816706494325583344669311008),(74,35560621724954362881492676154673807392),(75,97318255845422),(76,539782360755586880598532874272),(77,4464548965583463874585),(79,720663361822326830),(80,56826809262115181792102282274938617926),(81,208915598712892),(82,9664471073),(83,309521584070576445207083221021),(84,571996610391573586907226447931),(85,37782916774043986778521632),(86,128653464494113),(87,118207701368921),(88,106394143082156856221294624),(89,66498779238556251163148428),(91,114362766581806),(92,309521584070535900715809177632),(97,1418748788097122336),(100,874055186578475023245649600567),(104,14026997793),(107,846816878936737813310948958263),(108,1035928528602734689),(111,710642567847198789508945674266),(112,10201383001),(113,62481221061005004897964556338986418231),(115,14228750536),(116,126453501255713),(117,87421711753262),(118,8043618173639657226286),(119,1072109271000223747116519317550),(120,58654213782778251633642296189116481565),(121,164715609056293214608402239853931062886425),(122,11806681854848652394528),(123,83567246057496),(124,127006075985978),(125,93469159858222),(126,1058472919313989746),(127,1040449722094108718),(128,704545),(130,8486322022506594091054),(131,37781330205425513064038426),(132,896304297448423559),(133,100616522227758),(134,981870488727281691),(135,127004801294382),(136,92919940833326),(137,128654404575279),(139,127005875298350),(140,2028466283285891480484579008274438),(141,12987543773460409483296),(142,8560329705972183662639),(143,4685796232327918672635961847726127),(148,118208171401262),(150,1053962172860981294),(151,1053951167610216463),(152,19109802627395240610011181250072821792),(153,8523413684433464639535),(154,6369444173129812637842476311650351),(155,1017933926738837618),(156,15705358563),(157,11409694766),(158,36574286156377732552261664),(159,8633895978396818743342),(160,87421510402094),(161,119311441690777),(162,14429593735),(163,127001713975385),(164,720663361822449710),(165,810745250309324830),(169,127007821758663),(170,126456051449903),(171,120407194075182),(172,121510733349021),(173,1035913683047817277),(177,313090684653766202386843977934721465663520),(179,842258351462817825),(180,7305734899341093560366),(181,114362498146350),(182,8375664084310824402990),(183,1058470171944370223),(184,8671010161618616500338),(185,100616723832878),(186,1058472919649804373),(187,71032472414011353874718767),(188,10470228001),(189,1058448727105126446),(190,10470162465),(191,124258908258418),(192,1040451924003102874),(193,83572547919905),(194,87414261637143),(196,11879456814),(198,118208171581585),(200,52174531574135881825906638357912756270),(201,6936818037214422122542),(203,1053945129088532527),(205,1053945127477755951),(206,1040428280677720110),(207,1753174),(208,1368198),(209,1400966),(210,102266998014131),(211,1859718),(213,1040432129304018990),(214,581900130853173873764865630258),(215,1384582),(216,1417350),(217,1482886),(218,1058464123690893359),(220,810742502202130478),(222,981902928548782195),(223,87971601793070),(224,194620672491619),(226,276895188119542529707702894009510433681369394770706466),(227,92918263111726),(229,127005002620974),(230,1040432681274720302),(231,98417700552750),(233,9597550638),(234,100615985487918),(235,15705358456),(236,96768365748270),(237,1040432681274359854),(238,87971601055790),(239,98968060436526),(240,3579439765654531617179110517549393493321203744),(241,32947139636544433371283490),(242,12550856818),(243,4605525860052842460426990441696887740956033070),(244,12987052816778589241376),(245,1058455326389551150),(246,8523413693779313754159),(247,70730646931614498848759854),(248,6752305562130656182318),(250,36573585072016539659739153),(252,118209782071431),(253,720663361822531630),(254,10604216353),(255,118207567478919),(257,127008760717358),(258,14630715485),(259,96768164421678),(260,8597025012095827361942),(263,1058448726903808046),(264,8633913962000344662043),(265,824250549150687278),(266,118208171532412),(267,10994736881380184383498),(268,102815948431406),(269,23595764546721376950962168625197482010),(270,8670811987840976789619),(271,1058448727105191982),(272,1042382087327481035551121268758),(273,1040455773166231598),(274,1035930730847641646),(275,1040449722093404206),(276,10671407150),(277,87420771352609),(278,102816485367922),(279,134704470073458),(280,12080693362),(281,86869069389854),(282,15503253550),(283,134155586650226),(284,8671010164367126577199),(285,134154512908402),(286,12987052816778924843040),(287,986403230916870298),(288,1099002567986659442),(289,129208120270962),(290,120410080493710),(291,87421510402183),(292,1053969318881058862),(293,15705333875),(295,71032878246906565814698030),(299,435600478936107654096075691201383096385566),(302,309521583664748077784295014425),(303,100067639189619),(304,720663361821868078),(305,309514329630174497402702463008),(306,8523233532199884972078),(307,127007150104622),(308,8634116660276856234030),(309,1346594981489491974),(310,8080642281020415271063),(312,120410819158130),(315,916146661986501892092209881143),(316,36224667805472887099430480198324641822),(317,716125671428309025),(318,98968060395688),(319,129665965109738467834388512),(320,14429708334),(323,4021867635813772754988),(329,1058472916696178721),(330,1042411403778606690308607893526),(333,127008761372855),(334,1058466323384975474),(335,15436898419),(336,126454038126616),(337,102266796671155),(338,118208171524231),(340,15704342561),(341,71946777681972486200700469567958466566),(343,1017928977057489010),(346,1058473471284658290),(347,1736913),(348,4766829272729370187430001906024479),(350,118208171556999),(352,8338914727845095194738),(354,124259109585010),(365,842273747646120104),(367,981902929555538035),(382,128655074705455),(383,2028399433919380983149711151349784),(384,14362312793),(387,12282224774),(401,1040432131183132718),(411,940939013525403961419945697309),(421,3691698164114307475834812584394784),(422,128658297241686),(428,37783211994024354503131168),(429,15772377233),(430,1058472918106128498),(431,11437526309087280939033),(432,1040432681274490926),(434,1058472920454709362),(437,986406526230118514),(443,39050758155073397477892211112070021152),(444,127008022577175),(460,98967590625448),(461,129207314882764),(463,20771641890459601515178760084308377632),(466,11437373169657520111647),(467,128649974456375),(470,1058466323385000050),(474,36573843362474465589395478),(485,14942272545964605792262),(487,15772262570),(489,1042411407431183614644270325782),(493,1053944579668107310),(496,118211459817607),(504,23596129642475155042909435547246583830),(513,14228734150),(518,309521584070576445756839034909),(522,986405979695562867),(523,981902926334189683),(524,1017933376915914866),(527,2028471242300489109506482273075206),(530,794811307032386466852062593050),(532,9664659489),(536,100617126207534),(537,129208120205527),(538,134705946779861),(539,8080516178031825715357),(540,87421510426759),(541,8670947113973417213976),(549,1058466322378612893),(571,35560540592837951690526592687690473498),(577,62869381905153601038860314),(584,1837526379173314600),(585,129207314366606),(586,8523418198480667705503),(589,32040223946949318993838090),(604,4464575984432851640345),(606,309519768837001462063827255318),(608,981870486714253360),(616,1097842),(619,2454458790730544387276827103854623),(625,284745856257174233466464870422),(626,128658296987782),(633,106390084357094681826557981),(634,128658296782878),(637,990912328974811250),(638,11879686190),(639,129207314808967),(644,309514329630138468605683499040),(651,1414163272303001611),(655,309521584070576447408052830240),(656,1445706064028319770),(657,15503917271),(658,13023964332520536506428),(669,1666451723256750181),(676,13288718411),(677,708172733762614003680923615263),(690,916113412467674390415538610231),(692,36573843362462369485094944),(693,1058473471284396146),(695,842273197286178931),(704,1053969321028599943),(713,968391028141899890),(714,118208171393078),(715,299610809168213914324107051039),(721,1823976541990764550),(722,13959880839),(724,14315123789751604543522),(727,1824012830304206920),(728,15089887040847405711394),(731,3547451),(733,1769969634775760968),(736,119852807954519),(737,299616248522722925113529073690),(740,460559638075388343017011601440),(743,1058470170803527726),(744,12483526717),(747,3383583),(752,3547423),(753,13490184327),(754,981870487116668955),(755,299613227610234533879222730786),(758,34712057819312087065533747433459632737751801389090),(763,767611684168065468537604784168),(764,3383599),(767,1053944578527313966),(768,10551929453568162258958),(772,14351814606019314769930),(774,160949132097927575430135726094),(776,3547447),(777,284755831075917288663650066470),(779,3383611),(783,14020088512500852293692),(789,3547457),(790,3187043),(791,15052993577442018517068),(794,215511393419310),(795,26297162157928485549760538),(796,309520072249075010235386822685),(800,9664774177),(803,13873000950870357991480),(809,1040434328931033134),(810,11806970151753713795104),(814,15772237958),(818,10604298270),(822,1062978719843835950),(823,1097848),(824,15436136550),(831,127558852468871),(832,12987489691780497276944),(835,15772434637),(836,11437733493362508881970),(837,100615582834718),(839,15704572010),(841,114859537981668596111482906),(843,11585118278274758623261),(845,2535600816706494325583344669515808),(846,3416435),(859,11806208973589243494429),(860,26296202859673312393682958),(904,1035948325181456589),(942,12483346490),(945,1950089428668399638),(951,1097824),(955,27808651550416138681237526),(961,98967590600828),(966,87971601784967),(967,126456319918127),(968,117269494144196338226946082),(969,8486150848332190588975),(991,963872582959571002),(1021,15385102504420222361626),(1069,126454038577241),(1075,19647110820264355939172366),(1076,3449209),(1077,963870386419859479),(1078,70426459684953573556682784),(1082,284755528881373903497283764246),(1084,102816485294234),(1085,36574286124865180886564896),(1089,128658296979510),(1090,2892091),(1094,36574286084320138245832736),(1097,9731956782),(1101,1035945575596540038),(1106,1058470171273388209),(1114,871575682010008341325995057232),(1115,1466502),(1116,123617277192009961460531234),(1118,11437526296992653131814),(1121,11806479192865622130736),(1125,127008022642771),(1130,14362394710),(1132,124829265238709666251997271),(1133,12987070831177367224352),(1134,3514721),(1139,130305416896654),(1140,3383643),(1141,29319845736440270149992480),(1146,29319845686888028321480733),(1147,1097852),(1151,87420771762222),(1152,3383607),(1154,36574286084320138514333728),(1155,2629943),(1156,19647073926779507122053142),(1163,3383639),(1168,117659958714422),(1170,3416445),(1171,6442917943),(1172,12214599737),(1183,3416411),(1185,12765664863547799822362),(1190,8486484121853924925523),(1192,85766269542459),(1193,8486340029205837258813),(1196,19647110820264355939139598),(1197,819754099772031030),(1200,15704260655),(1202,14631010397),(1203,127007552815239),(1206,128657491804302),(1207,3383667),(1210,37783211994006760236449824),(1211,37783211921949166198521888),(1219,3579078226246335963158),(1224,86869271273502),(1225,309514329630174497402702397472),(1227,13651153631026661179442),(1230,83567246254135),(1233,1288108110657085466),(1236,87971601760391),(1237,85770296361021),(1238,129207314727054),(1239,96718529974000387191210001),(1240,4612122915974116999197),(1243,819742001720664094),(1244,1414215499172503594),(1247,11585073225236054728730),(1248,13490045063),(1251,10671480878),(1252,1040455769877454919),(1253,1396207697464320022),(1254,12215058489),(1257,91819892490375),(1270,96768433053742),(1276,36574286124867380379582496),(1278,259998238514953939953316651042),(1296,127008023134358),(1298,12765709902292852490266),(1304,118208171548817),(1308,7708093146764150929878369727389722),(1317,27808651527870649867649046),(1318,127008761110697),(1319,10201727009),(1328,15975443353523779272733),(1332,13960298631),(1345,123617129618052973334986786),(1361,118208171532384),(1363,11806461178467179749408),(1371,113652309244507546731610189),(1388,20771641845889226296923010266824966161),(1390,65289853522526062886723734),(1392,819740898450939932),(1396,127008761372838),(1398,129207784661162),(1402,11437499272096421175334),(1404,11806479192865622130720),(1405,11806479192865622065184),(1412,127008760782983),(1415,102815008792721),(1416,87421711761553),(1418,127558852821207),(1422,725166961449500688),(1426,15772262598),(1427,127007552954503),(1432,10604380193),(1435,129207784399021),(1442,98967590600768),(1444,106393515591103980252037152),(1447,36574286124867380446691360),(1448,8486258970463751626902),(1452,102816753819818),(1454,87421443252359),(1462,102264782405665),(1464,15436136495),(1480,128653464035358),(1482,981871586695684126),(1484,15705358470),(1485,129207314808974),(1487,117657945710681),(1489,10201276503),(1490,37783211921949165929889821),(1491,14362542169),(1493,1058472916629209118),(1494,128657491828878),(1501,102266796662953),(1522,126454441230369),(1524,8043600154838469697559),(1529,309521584070576447957808676896),(1530,11437499272096421175318),(1534,15705358383),(1542,15436021807),(1543,777516413555760094553181634604),(1544,118208976855191),(1545,15435825199),(1549,93469830922286),(1555,96768164479022),(1556,11812552750),(1557,96768433111086),(1563,14020088509750865256508),(1564,15436054575),(1565,127007552839815),(1568,842268248410013742),(1569,1693453525650997364),(1573,15703998511),(1576,2398328957001978265617),(1578,1040432130646196270),(1580,106692167985821077882535953),(1581,12349530246),(1585,299610809352780439751368302624),(1588,215421213946507966182341214239),(1589,240186664156269352916145717279),(1590,240186664156269352916078551055),(1596,126454440779806),(1598,113643491624268673533354039),(1601,65289853400915678606860438),(1603,1053962166686457949),(1604,15435563055),(1605,100066161795102),(1610,102266795671609),(1613,837753100084912186),(1614,83571206004825),(1615,85769960824925),(1616,96718677800160054364004384),(1630,100616052662407),(1631,15705358460),(1633,1053968767111405629),(1634,128658297012282),(1635,128658296766492),(1636,128658297274458),(1647,11806735945873540644896),(1649,62871558931738411075223692),(1651,37783211944481459865616416),(1653,842260551895662620),(1655,126456119214177),(1656,1035914782559707169),(1658,15705358400),(1666,711652308370792478),(1673,11585253399457786454071),(1679,118761685377159),(1684,571996609764109550677863374870),(1687,15200680130468276559932),(1688,10604478497),(1693,12617998470),(1695,8043428983966091583535),(1701,118761685704839),(1713,1053962170780467335),(1716,12765664862997775466522),(1717,11879653422),(1720,819738700904136727),(1722,1044962122311065646),(1723,1012665177679242374300435759121),(1724,15705358432),(1725,96722736381093845670412320),(1727,129207314825370),(1729,9597673518),(1736,114362498146449),(1738,4340886303139153842114720598065181),(1739,93469629538350),(1741,12986944724889504055321),(1742,284755528844462396549617623062),(1747,824246153520488583),(1753,93469629595694),(1756,26297162157928485549760526),(1758,10604445729),(1759,119857371389982),(1762,12618009843414642122777),(1764,972895731106168862),(1779,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13242c883eb0bcd 0x310c64e86e90af6 0x199c35580eb031a 0x1442e8832d0656) (w 0x8540a081030b86 0x1e044e382ef0596 0x170a028c7d10522 0x1cbc4a884e3030a)) (q (w 0xfc411e418585de 0x1c2c06480bf1b36 0x67c180818501d6 0x1f444e382ef00a2) (w 0x9fc4b240519086 0x254435b8c630c52 0x124a064c2ef0e5e 0x3ca0c6c9c70246))) (q (q (w 0x1c2c0c688190972 0x67c18080c901d6 0x1f4442180510502 0x14601a808d05de) (w 0x26b43ae88a500bd 0xa7c0b187c11736 0x3ca02fc9c70a32 0x1bd43e0825d09de)) (q (w 0x26c438b80eb031a 0x17c140819f0f7e 0xd404682ef0f92 0x30dc408405f80a2) (w 0xa442bc80e3035a 0x13c403d40e3853e 0x98c4b2881101d6 0x11b46318c7d0162)))) (q (q (q (w 0x21a446e8281033e 0x188c31386291202 0x14402f8ca10662 0x14604682ef006a) (w 0x1c9c081849d1471 0xedc1d6829d09f6 0x216c069806880bf 0x6d402f881111b6)) (q (w 0x98c408405f833e 0x38c02f846d0162 0x249443488dd0a8e 0x18a4480861712de) (w 0xcc431186250c4e 0x14461c878f1942 0x14604682ef006a 0x188c21589170141))) (q (q (w 0xbbc5538c63120a 0x1ee10589b880bf 0x4a455181050282 0x124c03d80608143) (w 0xfc58e407b876e 0x1c844b285e501da 0x202c3e1851901d6 0xd7c278856881c7)) (q (w 0x1ec07186ff173e 0x151c47f80a1033e 0x188c31289010c2e 0x207c4138ca10662) (w 0x23417780510f86 0x772028c0350596 0x1f7c2a3808d82ca 0x2dc2050c051006a))))) (q (q (q (q (w 0x61c07b81650f1a 0xd402880a104f6 0x5940a4876e8143 0xfdc0148d9081c7) (w 0x6240388c270346 0x1f64071818301f6 0x144050881f0a8e 0xa040cf4029806a)) (q (w 0x4343494051806a 0x2e8c1e180eb050e 0x236c2cf838d08d2 0x1ec40b82050a12) (w 0x185c49288dd138e 0xd3c31186250c52 0x213c19888250a32 0xedc2a6852a80e3))) (q (q (w 0x1ea050c9c71736 0x18ba03dcb9b0186 0x18941f58afb1aee 0x434078803f098e) (w 0x63c373807b102e 0x3ac3968c9f013e 0x209428c82cb138e 0x213c19888350efa)) (q (w 0x86c03d810c807f 0xfc4e380eb193e 0x1c44ce82eb05ce 0xd4165827b00a2) (w 0x213c3e78331104a 0x21042a380290fca 0x13642b140298052 0x344c0a0403589be)))) (q (q (q (w 0x12f431180b50c2e 0x1d7201fc33115f2 0x5945b680518292 0x1ee08a849a80e3) (w 0x1522061c0690e15 0x1144245805d06da 0x178448b88e902a2 0x1d8a076c6730cce)) (q (w 0x1c2c32b82ed017e 0x11bc43a40d781ae 0x1c6407586f71ae2 0x1694095824681e3) (w 0x4360c781fa81ef 0x9820b1c1570e75 0x264413c41838316 0x2e43a841ad8e9e))) (q (q (w 0xb2c3a789b7028e 0x3439d8739036b 0x6d439d41d18052 0x3bc35a41b58e86) (w 0x1d444c883310b1e 0x404598846d0312 0x1d3c4db8743036a 0x303a077c73b0596)) (q (w 0x17c42fa85f70352 0x3bc39c41b58b46 0x142077c029001a 0x1543e040518316) (w 0x15643d84a307d2 0x1f0c0288c9b0b92 0x1461658c950f9e 0x1442e886390e2d)))))) (q (q (q (q (q (w 0x1eec64a87d10af2 0x14616587c30f9e 0x18445fa81831ae1 0x15e4236858f0d6a) (w 0xb2c11387e7033e 0x7740c189cc83bb 0x67a0c1c7e50596 0x1c6411387e7014e)) (q (w 0xa43f287d90306 0x3fa053c0ef00a2 0x3fe177803f042a 0x5260c5814911ed) (w 0x2e40a4818d01ad 0x35e177829108da 0x209c65081e10171 0xa4407f819f01ae))) (q (q (w 0x2740da40d785de 0x2fd428b81990026 0x188c480861715ea 0x35c2e88aa70b86) (w 0xa4274851905de 0x29c07780510522 0x27601f884e8027 0x2744ce818b013d)) (q (w 0x131c4428190813b 0x5d42dd409f91ea 0xfb431a80b702d6 0x1b9c04f83e907d6) (w 0x327c01f899d021a 0x209404e872d109e 0x1440538013106a 0x3bc01484e90a32)))) (q (q (q (w 0x14614987d88027 0x62407d819d0345 0x14413d80e3149e 0x4e07780290026) (w 0x9dc63e81c31391 0x25bc43488bd0892 0x188c3138901122e 0x7041288612813b)) (q (w 0xd4c19587910c5a 0x14641ff809d154e 0x276177829109d2 0x27e09183b70829) (w 0x18442db81351185 0x5ba053c3310c56 0x25bc0e240b78996 0xcd433986670c22))) (q (q (w 0x15e467388db0666 0x146421987e70fae 0xa443ed875f09d2 0xedc091818081af) (w 0x10343eb871901c7 0x35c0cf87e70d36 0x4c28c87d9028e 0x3439d87e50f76)) (q (w 0x1545a740d78052 0x1f0c07c87d10af2 0x1d0a02ac7cf192a 0x3be014800d03a2) (w 0x25bc2b382151195 0x364207cc9af0c46 0x3e437480fb87ee 0x2a423384cb0172))))) (q (q (q (q (w 0xa44165852306f6 0x38c40c40a985de 0x20e418080c9013a 0x2760cf88270f02) (w 0x29c22286a3132d 0x67c04e80b9097a 0xa4401482ef0152 0x379a04ec01301de)) (q (w 0x205c4c988db049a 0xcc4291843308ce 0x197403c81768153 0x145c03a40c9876e) (w 0x188c06286a30c2e 0xa4457c84bd014e 0x14dc05540758662 0x18b42d785b10f22))) (q (q (w 0x131a055c6790cf6 0x1aec57d80c58bda 0x1a844b7862b11ba 0x2ac0e0801d0d46) (w 0x11ac03a82eb05ce 0x205c102813108d2 0x213c054819f0192 0x2743be8835104a)) (q (w 0xb2c02a829101de 0x35c01484e90a32 0xa4c3e1401d8026 0x72416b405580de) (w 0x14439d4075819a 0x2cc41ad81ac80a3 0x158c05b880a813b 0x15e405386a30aca)))) (q (q (q (w 0xbbc04e8293104e 0x15402882910202 0xa4006801d0026 0x1d3c14988248027) (w 0x74014800d0026 0x9408f83648027 0xdb4099401d8486 0x9605a80cf089e)) (q (w 0x146121820309a1 0x4740db82a306b9 0x144121804b0a26 0x1565dd811c8097) (w 0x16442bb850b046e 0x276236824313f2 0x1a5c38c818b1905 0x4ca053c2c50512))) (q (q (w 0xadc0738b2706ea 0x273401280a70153 0x245c434809d05ca 0x19cc333866b0b6e) (w 0x11b434384a311b6 0x1eec3ec87e70fae 0x7401b819f0486 0x12c0068bab00a2)) (q (w 0x19ac434809c804b 0x1f443e080830946 0x14400e819f0f86 0x142c02a40838096) (w 0xb2c00e819f18fa 0x4c0148243058a 0xd4c12882d080ab 0x15435a862b0c22))))))) (q (q (q (q (q (q (w 0x14412182c50512 0x15617780290026 0x15404ec6870151 0x2eac16580510486) (w 0x1560148013001a 0x185c188825505a1 0xb1431182891202 0x209c04e83311942)) (q (w 0x94177808300aa 0x345d580510486 0x9616580290026 0x1561f48b2709a1) (w 0x3141a840838a12 0x29e31186670d76 0xc44189820d0231 0x1d6480861700ea))) (q (q (w 0x199c053846b11b5 0x20c17582e700ea 0x27420d82c50512 0x20d4412884f0662) (w 0x8143e787e50efa 0x90c0258025102e 0x2eac028801d033e 0xb2c0148013001a)) (q (w 0x70c285856a803b 0x5c40d28adc804b 0x2c9a025c243058a 0x10c3b7804b01a2) (w 0x5941218293013a 0xdc0068bab00a2 0xa4009801d00ae 0x1c4037400d8596)))) (q (q (q (w 0x7600089908027 0x17fa014c4950a45 0x8ac0b080b51396 0x17fa01bc165001a) (w 0x9241144043938e 0x79a028c00d0097 0x271c17782911202 0x13d4177803e80af)) (q (w 0x33d465f800103ae 0xfe0068cc517fa 0x294678810d0e05 0x35e467a8543030e) (w 0x3401f82a9008a 0x26740868428807f 0x17a01bc03705de 0x11b425884ef0a1a))) (q (q (w 0xb040cf8c6318fa 0x35e401f81390912 0x2494051862710d2 0x1f40b28ca10c4a) (w 0xb2c5fe800109ea 0x33d4662833103ae 0x2e62037c00d197e 0x321c11e819f0252)) (q (w 0x23746bc883d00de 0x1f40b28ca10c52 0x32fc5fe800109ea 0x340eb8cc519ea) (w 0x17c1b6816a80df 0x11b41f484b1071e 0x67c08d8c6318fa 0xfc09c84890582))))) (q (q (q (q (w 0x237431388691af2 0x189449280a30c52 0x13d403e81651942 0x75c1658bfd0002) (w 0x32fc67a8cc50662 0xfe0378543001a 0xcdc070818b198d 0x150c01f8cc911b6)) (q (w 0x23a449288dd00de 0x188c31286290c2e 0x1f40b28d791942 0x32fc00081d709ea) (w 0x346628bfd19ea 0x17e45c8490807f 0x1f5c0cf84a301e1 0x51c0b18227081a))) (q (q (w 0x1f9439d87d90a8a 0xb2c3dd87e10fce 0x1be000803f001a 0x1f2c39c854500a1) (w 0x1460068001007e 0x8f438580bf07e1 0x67c075866703d2 0x6144e382ef00ae)) (q (w 0x209c42787510446 0x191c28140578496 0x26fc18881c30422 0x240430b886915ea) (w 0xfc57c86230c4e 0xa44006824b0002 0x88c64540718662 0x401f82cb00e2)))) (q (q (q (w 0x107a038c00d0496 0x265c4ba83c708e2 0x8442bc861f0172 0xc4428b80350332) (w 0x25bc4928af5137e 0x189406689010c2e 0x3457c84bd0c46 0xd619882910002)) (q (w 0x67c01a804b1915 0x34165805700e2 0x1440378001007e 0xe9c0a380b8806b) (w 0x15144b08849108e 0x340378051006a 0x23439d4035807e 0x59403e81fc8097))) (q (q (w 0x34c2028c00d008a 0x1140b28b310122 0x182c08187fa80af 0x15c01b822b02be) (w 0x4c02580510662 0xb2c01a8165008a 0x1342009c001001a 0xfc0098035846a)) (q (w 0x237402a84c8806f 0x19544238629028e 0xdc2a289610466 0x4c000800d0596) (w 0x43c0d04013807e 0x11402b822b0bfe 0xfc00682cb0026 0x10c40f88d96801b)))))) (q (q (q (q (q (w 0x3540ed40138216 0xde1728d0506c2 0x58201fc1d50355 0x146115804b83aa) (w 0x224c003830303b5 0x1440158b311b7a 0x9a4598400782ca 0x146006806b000e)) (q (w 0xe0a025c9c70095 0xfa02ac96d175a 0x439b403f938e 0x15e006802f001a) (w 0xe7c08380890e81 0x11b4137820b0ea2 0x67c2188d831b66 0x15c01680d90426))) (q (q (w 0x1ce439d874f0a32 0x43a180010e62 0xb400084f4805b 0x1be1ed84e4805b) (w 0x1f0c3e080950fa1 0x8a401640718f9e 0x22941ff848280eb 0xf408381691032)) (q (w 0x9bc075820b174e 0x71c09580231b66 0x42c21885e300da 0x271c0cf807100ea) (w 0xa7c05081030a32 0x15c01681d50282 0xf40de8594807b 0xb414f80a1001a)))) (q (q (q (w 0xb602b806f00ae 0x43a780330e85 0x1342019c057005a 0xcc009c1d50026) (w 0x392016c057005a 0xedc13282670d16 0xce02b802d0866 0x1d441988dbf12ed)) (q (w 0x1ce400e8033006e 0x15c01680010042 0xce0168057007e 0x316c19882e50279) (w 0xf6c0108751003a 0xcc1258d750a16 0x1ce43a7802d00ae 0xcc2ff89c70002))) (q (q (w 0xce02b802d022e 0x1992009c0131755 0xcc000801307b6 0x4c021802d00ae) (w 0xb401981170002 0x3643a1401380ae 0x594025874f0056 0x4006801300d6)) (q (w 0x1c03e80508057 0x4c03581650056 0x2b45f24007801a 0x463c80068027) (w 0x1c00681548057 0x210406c881e805b 0xce01680070a8e 0x1a01bc0db0549))))) (q (q (q (q (w 0x62c4a9403d8f1e 0x7d431583510e06 0x46c370867304ea 0x8c4d483e907ee) (w 0x151c40f8841006e 0xcc01680db000e 0x1e4c4c9403f8056 0x3dc40888431b4e)) (q (w 0x207c236803f09fe 0x1c01e85471082 0xb401b8023033e 0x1c5fe802b0066) (w 0x59465e876e8047 0x5940158cbd19de 0x8e006802300d6 0xcc45f983771729))) (q (q (w 0x2eac3a181470ea2 0x1cec39c874f0046 0x2e44000800d0e6e 0x34ba006c001000e) (w 0x2e5400e833111b2 0xd6c0a387410ea2 0x1d3c598874307ee 0x34080873b0e72)) (q (w 0x2e4400080231756 0x2c9a000c001000e 0x8c183867f0aa6 0x8da000c0570002) (w 0x7fa003c1a7116e 0x1dba006c07901ba 0x13cc3f3401d81b2 0x2011c7e50fb2)))) (q (q (q (w 0x360c0d3402b8612 0x22c1db80610b9e 0x173c14f81e50002 0x2016c001076e) (w 0xd0c0004033845a 0xf60458000806f 0x201fc1250001 0xc740004043824e)) (q (w 0x14618d80008097 0x202bc1210001 0xc94000406b863e 0x1be190800080db) (w 0x85a038c3270001 0x86400040758056 0x20e18c800080fb 0x2044cc410001))) (q (q (w 0xb6c000408b96b2 0x2460b68000811b 0x204ac17b0001 0x34ec000409d99d6) (w 0x28e0c980008143 0x2052c1970001 0x10dc00040a98336 0x2b622580008157)) (q (w 0x205bc66d0001 0x79400040b99af6 0x3162b78000817f 0x2064cb370001) (w 0x82400040cd83d6 0x14e029800081a3 0x206ac20f0001 0x6c00040d790f2)))))))) (q (q (q (q (q (q (q (w 0x36e0b380008037 0x2071c2250001 0x194c00040e5961e 0x3be127800081d7) (w 0xaaa078c21f0001 0x152c00040f78056 0x3fe10e800081f3 0x2080c2af0001)) (q (w 0xac004410784da 0x615c80008013 0x224015cc1b0371 0x4661d58060821b) (w 0x1edc3dc84f30e29 0x14c6c181f88237 0x75c2928cbe823b 0x125c1f4849d098e))) (q (q (w 0x47e1be840b07ca 0xd2a090cd6b03b1 0x75c65f8cf5096a 0x48400180370092) (w 0xec4073811f033e 0x68c6c189c1048a 0x1bc194803d01c6 0x2e92024c03d1af2)) (q (w 0x33d42bc84b505de 0x220c0eb8cbf198e 0x12401f8d7900df 0x1c440734049807a) (w 0x48e6c182b71382 0x4dc0bf82710346 0x12601e81390092 0xc138822f0481)))) (q (q (q (w 0x48e09b81210246 0x47c24b81591985 0x9141d880e70816 0x11b42bc84d6823f) (w 0x220c0eb8cbf05de 0x33d408f819f09ea 0x68c6c1803d1382 0xf46bc80490096)) (q (w 0x22dc09080a2823f 0x1240258083023e 0x17417788668093 0xac0a58b4512b6) (w 0x1ba015cd6b04de 0x35e402480c5007e 0x48c5cc403f805a 0x6ba037c13901c6))) (q (q (w 0x77c13e8c2b0222 0xb401f806f0066 0x4fa01fc0e30092 0xb400940498312) (w 0x42c16c4013807e 0xd1c04581b301aa 0x30a427e808d00d6 0xb601e81730156)) (q (w 0xb401fc11d09c9 0x7433740138026 0x360c6b18206805b 0x22dc6c1810c80df) (w 0x68a041c0d700e2 0x358a045cc11009a 0x1ac45b81cf1b06 0x13602680ee811b))))) (q (q (q (q (w 0x132051c0d5034d 0x3c2026c0df1346 0x5340a8810300ba 0x163425880148157) (w 0xce449288690b32 0x25d431286270676 0x1f5c2bc82ef0172 0x1ea43b488111032)) (q (w 0x11841ee80f0802b 0x122c24783f90206 0xf406240df8756 0x1741be88e681df) (w 0x40c0a788f71852 0x188c0cf85d701de 0x1f9c17780b90002 0x2d406f410b807a))) (q (q (w 0x67c2f088e90156 0x119c23686c50d76 0x15e425183590b32 0x37c08587b881bf) (w 0x14b42988533002a 0x5601e801b053e 0x2ac05a806917d1 0x4311819f0bae)) (q (w 0x1ea43eb82ef0172 0x30a06fc03d079e 0x175c05580b50176 0x1f9c17780b90c46) (w 0x28c08082308187 0x136026800b01aa 0x20c081801b0186 0x11dc3f340a3807a)))) (q (q (q (w 0x3e42eb866711b6 0xf3c051819f08da 0x5406f80830206 0x28e009803d0036) (w 0xf404181030099 0x289402e8118809b 0x199c2f088e9029e 0x1340cf823d0ce6)) (q (w 0x37c05187b90946 0x4c00a80830206 0x67a00ac03d0036 0x8f41fc84671b92) (w 0x23a446e848d11b6 0x1cec12b86230c52 0x1d4404181031916 0x5439b8741172a))) (q (q (w 0x56009803d0036 0x163425484a70bcd 0xce449288690b32 0x25d431286270676) (w 0x14cc49487d90172 0x207c14f852d0af2 0x6c40588270eda 0x1a437f404d807a)) (q (w 0x175c05580b50176 0x2e40008623033e 0xf3c02689290fb2 0x543a187ab007a) (w 0x4ec59840018026 0x601e8001002b 0x136382854301c1 0x25c4b6837d1731)))))) (q (q (q (q (q (w 0x25c03781a2812f 0x73c4808688812f 0x3d403586230512 0xd34194809705de) (w 0x33d417789f912ee 0x332465f85790946 0x4c000806b83ae 0x13204bc0011106)) (q (w 0x11b423d834d0116 0x1bc050404d83ae 0x2a9c1a9832904de 0x332446d86730c56) (w 0x144212406f85de 0x20c07a83290206 0xbbc037804d011a 0x332465f84a319ea))) (q (q (w 0x25c000801303ae 0x46bc80011106 0x407180491662 0x47406c801a8003) (w 0x47400e4013807a 0x400988250002 0x47406c81d6803b 0x400e803e8093)) (q (w 0x7602180ee8003 0x11b411e82210cd5 0x125c24e815703ae 0x50405a800b005e) (w 0xa0400e8043033e 0x400e8d790002 0x740b281be803b 0x27b200ec0010086)))) (q (q (q (w 0xa7c01e80b70a9e 0xfc035802e807f 0xfc6bc8001003a 0x42402a404d8002) (w 0x14614089c7025a 0x7401f804d02ca 0x1dc078401d8002 0x4840dc403f812a)) (q (w 0x2c0bf8033116e 0x4e44e381410112 0x400e8043007e 0x259424784c08017) (w 0x271c01e80610756 0x11b445a866711d2 0x40c0058281033e 0xfc614826f00ae))) (q (q (w 0x306c6cb8b510036 0xfa401e810501aa 0x44e380cd02d6 0x1f642908354809b) (w 0x249c41389651356 0x1841d5804d1016 0x40c017800b138e 0xfc614826f00ae)) (q (w 0x106201fc03d0002 0x9c0a081390096 0x4b414089c700aa 0x74005803f03de) (w 0x36c3b7401d8002 0x14406a8228807f 0x740b289c702c2 0x122000c0010016))))) (q (q (q (q (w 0x408e876f0026 0x2e08d87aa8003 0x1edc3dc8d950e29 0x762e084c08027) (w 0x68a024c2ef0d71 0x22da026c001046a 0x1c40ef8c2b021e 0x146000804d01ae)) (q (w 0x7600e89651285 0x30a40d981b10055 0x14408181cb0036 0x13400a8001009a) (w 0x34401381b2802b 0x293428180310732 0x45c01e807d0496 0x21b200dc001002a))) (q (q (w 0x2444ac85031322 0x73459880b505ca 0x9bc0c484fd0646 0x30ac0e7805d03a6) (w 0x45c010801b18aa 0x5405f8001002a 0x401a800101d6 0xa3417382d08003)) (q (w 0x6e1c9805e802b 0x35fc33c83cb1021 0x265c2b183f90382 0x219c31182cf12de) (w 0x724128835312b2 0x15e42a387710a32 0x347c0d1402185de 0xae57684930736)))) (q (q (q (w 0x2a9c2c6801b0b1d 0x6e17786230d56 0x128c2d4833b12ed 0x5408a881f0c12) (w 0xac408814f02a2 0x1a1c0108049033e 0x24042eb82ef053e 0x20a442185790036)) (q (w 0x5600085470ee2 0x1a02015c5470001 0x2f92018c3e907ee 0x8412d40358056) (w 0xbbc1a986230bf2 0x67c1f086708043 0x124c1d286e10062 0x1d2402e825900c6))) (q (q (w 0x237431189010002 0xf617783530c52 0x31c023826b00e9 0x219c01081a90182) (w 0x175c01e801502a2 0x146400083530c46 0x210417787490ee2 0x52010c8430fbe)) (q (w 0x4010827304a6 0x151c42087df0e92 0x2ff400081550002 0xd4a00ac0350002) (w 0xbbc2c6801b03e6 0x21a431188410af2 0x1dc40a785db0bae 0x40c3ef88431052))))))) (q (q (q (q (q (q (w 0x253431b401b802a 0x67c0a286708043 0x2e6c1f2836d0042 0x17403186e107ee) (w 0x5408180010036 0x463c80010a8e 0x45fe800102aa 0xb544838cde802b)) (q (w 0x6e4ce825904a6 0x292c245807b098d 0x192010c4a308d2 0x54000803b0036) (w 0x261c004401b80ba 0x209c42782ed0176 0x20e421d87e71032 0x1c22004c4670f02))) (q (q (w 0x2ec5f486ff0a3e 0x50c032899d0c1a 0x148c2338009164a 0x54000843306f6) (w 0xc04110884e8013 0xdfc32e40358fce 0x1c6201dc3b7135a 0x11a405340238046)) (q (w 0x5c64f833d08d6 0x24a4570877d106a 0xd4011860d05de 0x41db8039015a) (w 0x175c33385db0196 0x183200bc19f0c02 0xe1c01087d91252 0xd42e083ff1b72)))) (q (q (q (w 0x14ec2eb8667127e 0x32c1e985d90d3a 0x5c0cf86010bb6 0x5428c80010012) (w 0x541bc801a8013 0xec00a401780ba 0x165c427401b80ba 0x1f92010c7e7104e)) (q (w 0x1d7c3eb87d90126 0x202c2cb88168047 0xeac1b68776806b 0x3b401883e307ca) (w 0x31a2018c06300ba 0xffc018820505de 0x32c0108023006a 0x94c00b819f0036))) (q (q (w 0x1464000800904b2 0x19bc1fb8c3a8013 0x7dc2c540178dce 0xdfc1fb80048037) (w 0x7b2002c9ad1736 0x865748b150402 0x15143f083a70c19 0x1f841d38c6a8063)) (q (w 0x151412c825312c2 0xd60cf80cb0062 0x24000824b0042 0x1a0c55b4009802a) (w 0xd040fb8a8303c6 0x2d3c2cc858b0562 0x12d4492886917e6 0x2c438686690cd6))))) (q (q (q (q (w 0x26443a780ad08da 0x10cc01c873f0e86 0x1d1439884e9076e 0x146400480150ea2) (w 0x1d3c6458b4e8077 0x1d0c6df84671322 0xec00480150a46 0x1d0c049874e807b)) (q (w 0x1cfc28c87510e62 0x2401d8741007a 0x2600080091722 0x21a44fc801b05fd) (w 0x12d419e8341067e 0x1c5400980bd0cd6 0x248405680110162 0xedc01c87b7009e))) (q (q (w 0x67c3dc87ad0eae 0x463d580810a46 0x443d480930f6d 0x67c3dc87570f56) (w 0xbf428c80810a46 0x400a80090e6e 0x352c1cd81bc8013 0x6f40074011805a)) (q (w 0x42007c0090866 0x24007829f0d0e 0x92c14d8bfc801f 0x3e0008009001e) (w 0x1dba008c0230fcd 0x1040cf88f70132 0x3c02980010a8a 0x3c029868f0012)))) (q (q (q (w 0x2600480010a8a 0x24000808f010e 0x3e0d180c48013 0x44a009c38105bd) (w 0x294062825f0376 0x68c45b806c802b 0x8e06e84168037 0x4a016c3070011)) (q (w 0xa52009c0dd0086 0xe605a80cf174e 0x1ea2007c02d001d 0x2d2443a866b0072) (w 0xb60cf80cf016a 0x202c41283ff0769 0xdc059849d005a 0x4428585150006))) (q (q (w 0x274c28280e1139a 0xaf4029819f016a 0x33c0ca85a507d2 0xd9c02c807902be) (w 0xe123802701f6 0x204440f8d9d0e05 0x27c07f85290006 0xfa40ca8015018a)) (q (w 0x16940cf80fb07ce 0x2d403f80cf004e 0x91c15e805302be 0x151c004800f00f2) (w 0x2352001c0010a8a 0x19c43c18ae90132 0x6bc0d981b10342 0x24021876f034e)))))) (q (q (q (q (q (w 0x746b48d3e801f 0x131c4d78824802b 0x18ac333800b0d02 0x4400a866111d2) (w 0x14c1d5819f12ca 0x4c1f483f707ce 0x10c081896706fe 0xc007807900ae)) (q (w 0x2400085470a8a 0x2402180228017 0x23a40538a608023 0x210c0ad846b0cc2) (w 0x20043d881311286 0x39c20d801100a6 0x207c3938687094a 0x204441487710fbe))) (q (q (w 0x10c081800b053e 0xc00785e300ae 0x2400085470a8a 0x2c2c08bfc8017) (w 0xc021800f00f2 0x2400085470a8a 0x7c03986408007 0x2e0b2815d02be)) (q (w 0x5f40bc8b5d007d 0x24001800b00ae 0xb5401285908007 0x195c48b86110d56) (w 0x90c694836d1b8a 0x68c083400988de 0x3e021836b01ba 0x2008cc4b0001)))) (q (q (q (w 0x96448440139912 0x4200ac60d04a6 0xc05f80010472 0x1f8400487d8803b) (w 0x400e819f0a8a 0x1e8c05d87e5139a 0x1cec37b8003017e 0x1342004c0011912)) (q (w 0xc12180051612 0x4cc1628152800b 0xc05f8001116e 0xcc100827c803b) (w 0xdfc20c82b501fa 0x32400ec687003a 0x4bc05d860c803f 0x8e41bd87050f66))) (q (q (w 0x42a28003017e 0x1c1400a87b28047 0x1400f40258a8a 0x21ac62880250486) (w 0x2fc4e680010046 0x411980030012 0x2ec00a40058006 0x42a387b10e06)) (q (w 0x2fc0028009139a 0x8cc00040058006 0x36f400280098006 0xdfc2a982b4800b) (w 0x5600184d1164e 0xfa42bb8b27000d 0x1b8c13a81f5111a 0x26c439480571622))))) (q (q (q (q (w 0x211c42480e112c2 0x542a287e10e0a 0x2fc00084e9139a 0x3224003c0050006) (w 0xc268401f8002 0x124c03c80408047 0x303400040258086 0x42a380ae804f)) (q (w 0x274194801a805b 0x204425189b10136 0x3c00085471086 0x304c000400f8006) (w 0x2734016800e8037 0x1400d8027001a 0xc05f8007003e 0x3e00380010542))) (q (q (w 0x15fc31589fd19bd 0x3cc4fc86730712 0x2044251825d11b6 0xc00087711086) (w 0x42a3881f08e6 0x140078025033e 0x1c4e6801f004e 0x41508003017e)) (q (w 0x1c0008155000e 0x1c5fe8003017e 0x15c0bc40078002 0x1600280070016) (w 0x10d4297804b0475 0xadc2a6823f04e2 0xedc2688a6907e6 0x8400e40078006)))) (q (q (q (w 0xc00082430192 0x514268400b800e 0xbbc0018c510dc2 0x3e00085471082) (w 0x1a4592837d09a1 0xc002800f016a 0x2c000801302aa 0x19c12c80f6801f)) (q (w 0x11b446d860d0ce6 0x207c408884305de 0x4065802b1082 0x67c00981550006) (w 0x1c000800b001e 0x1e00180bf0012 0x1c000808f010e 0x148c0428142800f))) (q (q (w 0x2004c0050006 0x5c4b082ef18da 0x32c01880630022 0x1c0008009033e) (w 0x26003800105fa 0x15144098c8711d5 0x6451083f912c2 0x119c23f84030756)) (q (w 0x14000852306f6 0x401a80070012 0x1c00082fd000e 0x8cc003800117fa) (w 0xc05f80030002 0x1e0038001008a 0x10e40544009802a 0x3e01480208017))))))))) (q (q (q (w 0x3a008c0090021 0xc00080d30b26 0x2d74268400f800a 0x2a00ac0050006) (w 0x2e00280010086 0x321c3718c590479 0x2c2a28961108e 0x44007819f002a)) (q (w 0x1c000802f0012 0x2c00480448017 0x16c67140098002 0xfdc44d83830362) (w 0x1cc51880e501f6 0x1c002818f16ba 0x2400940058012 0x3600680228017))) (q (q (w 0x1b84408846d15b1 0x1ec4420881f1086 0x340cf80250a8e 0x2400380010016) (w 0x240008bfd000a 0x4004800501d2 0x3017e 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h69 h73 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2077,Z3555⟩,⟨Z353,Z1214,Z2258,Z3799⟩,⟨Z616,Z1418,(R (R Z2641 u119 119) u123 123),Z3933⟩,⟨Z793,Z1792,Z2989,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4136 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u69 69),(R u34 Z2125 34),Z3613⟩,⟨(R u1 Z421 1),Z1274,Z2331,Z3840⟩,⟨Z647,(R (R Z1496 u95 95) u125 125),Z2710,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z3317,Z4034⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4156 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2166,Z3661⟩,⟨Z524,(R u82 Z1323 82),Z2446,Z3876⟩,⟨Z713,Z1520,(R Z2804 u126 126),Z3971⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3399,Z4055⟩⟩,⟨⟨Z305,Z1161,(R Z2220 u123 123),Z3741⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),(R Z3988 u96 96)⟩,⟨Z963,(R (R u103 Z2006 103) u111 111),Z3467,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4123 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,Z2089,Z3572⟩,⟨Z395,Z1235,Z2276,Z3813⟩,⟨Z621,Z1447,(R (R Z2646 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨Z797,(R u34 Z1802 34),Z3087,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u34 Z2132 34),Z3618⟩,⟨Z459,Z1288,Z2337,Z3854⟩,⟨(R (R Z665 u69 69) u73 73),Z1500,Z2745,Z3956⟩,⟨(R u18 Z890 18),Z1850,Z3323,Z4040⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R (R Z2191 u47 47) u59 59),Z3697⟩,⟨Z530,(R u82 Z1332 82),(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z723,Z1617,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3975⟩,⟨Z934,(R u34 Z1923 34),Z3432,Z4059⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1179 u95 95) u119 119),Z2224,Z3759⟩,⟨(R Z564 u73 73),Z1398,Z2594,(R Z3917 u126 126)⟩,⟨Z780,(R u98 Z1742 98),Z2947,Z3997⟩,⟨Z969,Z2011,Z3493,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4127,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z2102,Z3579⟩,⟨Z403,Z1248,(R (R Z2302 u47 47) u61 61),Z3820⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),(R Z2670 u56 56),Z3942⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1812 34),(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z2145 98),Z3633⟩,⟨Z498,(R u18 Z1299 18),Z2343,Z3861⟩,⟨Z674,Z1504,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u82 Z902 82),(R u103 Z1880 103),Z3328,Z4044⟩⟩,⟨⟨Z262,(R u55 Z1136 55),(R (R Z2196 u47 47) u59 59),Z3718⟩,⟨Z544,(R (R Z1363 u31 31) u59 59),Z2525,Z3900⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u120 Z2901 120),(R Z3980 u126 126)⟩,⟨Z949,(R u98 Z1937 98),Z3445,(R Z4064 u126 126)⟩⟩,⟨⟨Z334,Z1184,Z2231,Z3763⟩,⟨Z581,Z1403,(R u55 Z2601 55),Z3922⟩,⟨Z784,(R Z1769 u39 39),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R u18 Z981 18),(R u103 Z2041 103),Z3505,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4132 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1051,(R (R Z2116 u73 73) u97 97),Z3591⟩,⟨(R u1 Z414 1),Z1260,(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z637,Z1478,Z2700,(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4151 u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3641⟩,⟨Z517,(R u18 Z1308 18),Z2362,Z3868⟩,⟨Z698,Z1513,(R Z2776 u56 56),Z3965⟩,⟨(R u82 Z909 82),(R (R Z1903 u69 69) u97 97),Z3341,(R Z4049 u126 126)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u55 Z1148 55),Z2211,Z3733⟩,⟨Z548,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),(R u128 (R u120 Z2905 120) 128),Z3984⟩,⟨Z953,(R u103 Z1988 103),Z3462,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u103 Z344 103),Z1199,Z2240,Z3773⟩,⟨Z612,Z1412,(R u55 Z2613 55),Z3926⟩,⟨Z789,Z1780,Z2966,Z4011⟩,⟨(R u18 Z986 18),Z2064,Z3536,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),Z2080,Z3559⟩,⟨Z363,(R u120 Z1215 120),(R (R Z2270 u112 112) u124 124),Z3800⟩,⟨Z618,Z1423,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨Z794,(R Z1796 u97 97),Z2990,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1071,(R u34 Z2126 34),Z3614⟩,⟨(R u1 Z423 1),(R Z1282 u73 73),Z2332,Z3841⟩,⟨Z648,(R (R Z1497 u95 95) u125 125),(R Z2725 u61 61),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z3318,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4157 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2170,Z3670⟩,⟨Z525,(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨Z719,Z1532,(R u63 (R u55 Z2817 55) 63),(R Z3972 u112 112)⟩,⟨Z917,(R u34 Z1917 34),Z3412,(R Z4056 u112 112)⟩⟩,⟨⟨Z308,Z1167,(R (R Z2221 u111 111) u123 123),Z3745⟩,⟨(R Z559 u73 73),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3991⟩,⟨Z964,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3488,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4124 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1023,Z2091,Z3574⟩,⟨Z399,Z1236,(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z622,Z1453,Z2647,(R Z3939 u126 126)⟩,⟨Z804,(R u34 Z1803 34),(R (R Z3092 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,(R u18 Z1077 18),(R u34 Z2134 34),Z3619⟩,⟨(R Z483 u2 2),(R u18 Z1290 18),Z2339,Z3858⟩,⟨(R (R Z669 u69 69) u73 73),Z1501,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u18 Z891 18),Z1852,Z3324,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4165 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R Z2192 u47 47),Z3704⟩,⟨Z531,Z1341,Z2488,Z3896⟩,⟨Z724,Z1618,(R u128 (R u120 Z2896 120) 128),Z3976⟩,⟨Z937,Z1929,Z3434,Z4060⟩⟩,⟨⟨Z331,(R (R Z1180 u95 95) u119 119),Z2228,Z3760⟩,⟨Z565,Z1399,(R u55 Z2595 55),Z3918⟩,⟨Z781,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,Z3998⟩,⟨Z970,Z2026,Z3495,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R (R Z2112 u73 73) u97 97),Z3582⟩,⟨Z404,Z1251,Z2320,Z3821⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),(R u120 Z2679 120),Z3943⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1813 34),Z3194,Z4026⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,(R u18 Z1088 18),(R u98 Z2148 98),Z3635⟩,⟨Z504,(R u18 Z1302 18),Z2344,Z3863⟩,⟨Z690,Z1507,Z2753,Z3962⟩,⟨(R u82 Z903 82),(R u103 Z1881 103),Z3333,Z4045⟩⟩,⟨⟨Z263,(R u55 Z1139 55),Z2198,Z3719⟩,⟨Z545,(R (R Z1364 u31 31) u59 59),(R Z2537 u97 97),Z3901⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u128 (R u120 Z2902 120) 128),Z3981⟩,⟨Z950,(R u98 Z1938 98),Z3452,(R Z4065 u96 96)⟩⟩,⟨⟨(R u103 Z335 103),Z1187,Z2233,Z3764⟩,⟨Z588,Z1404,Z2604,Z3923⟩,⟨Z785,(R u103 Z1777 103),(R Z2963 u125 125),Z4006⟩,⟨(R u18 Z983 18),(R u120 (R u103 Z2043 103) 120),Z3521,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4133 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z2117,Z3593⟩,⟨(R u1 Z415 1),Z1262,(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨Z638,Z1479,(R u55 Z2703 55),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4152 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),(R u98 Z2157 98),Z3642⟩,⟨Z518,(R u82 Z1316 82),Z2364,Z3873⟩,⟨Z700,Z1515,(R u120 Z2782 120),(R Z3966 u96 96)⟩,⟨(R u82 Z910 82),Z1905,Z3352,(R Z4050 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1150 u31 31),(R (R Z2217 u111 111) u123 123),Z3735⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),(R u120 (R Z2908 u119 119) 120),Z3985⟩,⟨Z960,(R u103 Z1991 103),Z3463,(R Z4071 u96 96)⟩⟩,⟨⟨(R u103 Z345 103),(R Z1205 u56 56),Z2242,Z3774⟩,⟨Z613,Z1413,Z2624,Z3929⟩,⟨Z790,(R u103 Z1789 103),Z2968,Z4012⟩,⟨(R u82 Z997 82),Z2065,Z3543,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4121,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u82 Z1009 82),Z2083,Z3560⟩,⟨Z377,(R u120 Z1218 120),(R (R Z2274 u112 112) u124 124),Z3801⟩,⟨Z619,Z1428,(R Z2643 u119 119),Z3935⟩,⟨Z795,(R u34 Z1800 34),Z3001,Z4017⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4139 u112 112) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u69 69),(R u34 Z2128 34),Z3615⟩,⟨(R u1 Z424 1),(R Z1285 u73 73),Z2333,Z3848⟩,⟨Z654,(R Z1498 u125 125),Z2732,Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3319,Z4036⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2174,Z3672⟩,⟨Z528,(R u82 Z1329 82),(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z720,Z1534,(R u63 (R u55 Z2821 55) 63),Z3973⟩,⟨Z922,(R u34 Z1918 34),Z3417,Z4057⟩⟩,⟨⟨Z314,(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3756⟩,⟨(R Z560 u73 73),Z1394,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z777,(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨Z966,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3489,(R (R Z4077 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4125,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,Z2093,Z3575⟩,⟨Z400,Z1239,(R (R Z2299 u47 47) u61 61),Z3817⟩,⟨Z628,Z1455,Z2655,Z3940⟩,⟨Z805,(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,(R u18 Z1082 18),(R u34 Z2135 34),Z3620⟩,⟨(R Z484 u2 2),(R u18 Z1293 18),Z2341,Z3859⟩,⟨(R (R Z670 u69 69) u73 73),Z1502,(R (R Z2748 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1861,Z3325,Z4042⟩⟩,⟨⟨⟨Z249,(R Z4166 u126 126),Z249,Z249⟩,(R u55 Z1133 55),(R (R Z2193 u47 47) u59 59),Z3706⟩,⟨Z532,Z1344,Z2511,Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u128 (R u120 Z2899 120) 128),Z3978⟩,⟨Z940,(R u98 Z1932 98),Z3437,Z4062⟩⟩,⟨⟨Z332,(R (R Z1181 u95 95) u119 119),Z2229,Z3761⟩,⟨Z571,Z1400,Z2598,Z3919⟩,⟨Z782,Z1746,(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u18 Z971 18),Z2029,Z3496,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R (R Z2114 u73 73) u97 97),Z3585⟩,⟨(R u1 Z408 1),Z1256,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),(R u120 Z2680 120),Z3944⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1814 34),Z3196,Z4027⟩⟩,⟨⟨⟨Z184,(R Z4149 u124 124),Z184,Z184⟩,(R u18 Z1089 18),(R u98 Z2151 98),Z3637⟩,⟨Z512,(R u18 Z1303 18),Z2345,Z3864⟩,⟨Z694,Z1509,Z2762,Z3963⟩,⟨(R u82 Z906 82),Z1886,Z3337,Z4047⟩⟩,⟨⟨Z287,(R u55 Z1142 55),Z2200,Z3722⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),(R Z2538 u97 97),(R Z3903 u96 96)⟩,⟨Z751,(R Z1632 u64 64),(R u128 (R u120 Z2903 120) 128),Z3982⟩,⟨Z951,(R u98 Z1942 98),Z3458,(R Z4068 u96 96)⟩⟩,⟨⟨(R u103 Z336 103),Z1190,Z2235,Z3765⟩,⟨Z590,Z1407,(R u55 Z2606 55),Z3924⟩,⟨Z786,(R u103 Z1778 103),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨(R u18 Z984 18),(R u103 Z2044 103),Z3524,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4134 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R u34 Z2119 34),Z3595⟩,⟨(R u1 Z417 1),Z1265,Z2329,Z3835⟩,⟨Z639,Z1490,(R u55 Z2704 55),Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4153,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1107 82),(R u98 Z2160 98),Z3644⟩,⟨Z519,(R u82 Z1319 82),(R (R Z2379 u112 112) u126 126),Z3874⟩,⟨Z701,Z1516,(R u120 Z2783 120),Z3967⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z3385,Z4051⟩⟩,⟨⟨Z300,Z1156,(R Z2218 u111 111),Z3737⟩,⟨Z556,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2912,Z3986⟩,⟨Z961,(R u103 Z1997 103),Z3464,(R Z4072 u96 96)⟩⟩,⟨⟨(R u103 Z346 103),Z1211,Z2243,Z3793⟩,⟨Z614,Z1414,Z2630,Z3930⟩,⟨Z791,(R u103 Z1790 103),Z2977,(R Z4013 u124 124)⟩,⟨(R u82 Z998 82),Z2070,Z3546,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z88,(R Z4122 u124 124),Z88,Z88⟩,(R u82 Z1011 82),Z2088,Z3561⟩,⟨Z378,(R u120 Z1224 120),(R (R Z2275 u112 112) u124 124),Z3810⟩,⟨Z620,(R (R Z1446 u96 96) u124 124),(R (R Z2645 u119 119) u123 123),Z3937⟩,⟨Z796,(R u34 Z1801 34),(R (R Z3017 u124 124) u126 126),Z4018⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4140 u112 112) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u69 69),(R u34 Z2131 34),Z3616⟩,⟨(R u1 Z426 1),(R Z1286 u73 73),Z2335,Z3849⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),Z2736,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z3321,Z4039⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4160 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2179,Z3675⟩,⟨Z529,(R u82 Z1331 82),(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z722,(R (R Z1552 u96 96) u126 126),(R u63 (R u55 Z2824 55) 63),Z3974⟩,⟨Z926,(R u34 Z1922 34),Z3420,Z4058⟩⟩,⟨⟨Z317,(R Z1178 u119 119),Z2223,Z3758⟩,⟨(R Z562 u73 73),Z1395,(R u98 (R u82 Z2587 82) 98),(R Z3916 u124 124)⟩,⟨Z778,(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z3996⟩,⟨Z967,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3491,(R (R Z4078 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,Z2096,Z3578⟩,⟨Z401,Z1247,(R (R Z2300 u47 47) u61 61),Z3818⟩,⟨Z630,Z1464,Z2656,Z3941⟩,⟨Z808,(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4144,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R u34 Z2137 34),Z3632⟩,⟨Z497,(R u18 Z1297 18),Z2342,Z3860⟩,⟨Z671,Z1503,(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 Z901 82),(R Z1875 u39 39),Z3327,Z4043⟩⟩,⟨⟨⟨Z251,(R (R Z4167 u124 124) u126 126),Z251,Z251⟩,Z1135,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z543,Z1355,Z2513,Z3899⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u128 (R u120 Z2900 120) 128),(R Z3979 u124 124)⟩,⟨Z948,(R u98 Z1936 98),Z3439,(R Z4063 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z1182,Z2230,Z3762⟩,⟨Z575,Z1401,(R u55 Z2600 55),Z3921⟩,⟨Z783,Z1754,(R (R Z2960 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨(R u18 Z974 18),(R u120 (R u103 Z2040 103) 120),Z3498,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4131 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,(R (R Z2115 u73 73) u97 97),Z3589⟩,⟨(R u1 Z411 1),Z1259,(R (R Z2325 u111 111) u125 125),Z3825⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),(R Z2697 u124 124),Z3945⟩,⟨Z830,(R u34 Z1815 34),Z3197,Z4028⟩⟩,⟨⟨⟨Z185,(R Z4150 u124 124),Z185,Z185⟩,(R u18 Z1093 18),(R u98 Z2152 98),Z3639⟩,⟨Z513,(R u18 Z1306 18),Z2351,Z3866⟩,⟨Z695,Z1510,Z2773,Z3964⟩,⟨(R u82 Z907 82),(R u103 Z1892 103),Z3339,(R Z4048 u124 124)⟩⟩,⟨⟨Z288,(R u55 Z1145 55),Z2205,Z3724⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),(R Z2539 u97 97),Z3904⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),(R u120 Z2904 120),Z3983⟩,⟨Z952,(R u103 Z1985 103),Z3460,(R Z4069 u96 96)⟩⟩,⟨⟨Z343,Z1196,Z2239,Z3769⟩,⟨Z591,Z1411,(R u55 Z2607 55),(R Z3925 u96 96)⟩,⟨Z787,(R u103 Z1779 103),Z2965,Z4008⟩,⟨(R u18 Z985 18),(R u120 (R u103 Z2047 103) 120),Z3525,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4135 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R u34 Z2122 34),Z3596⟩,⟨(R u1 Z420 1),Z1268,Z2330,Z3837⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),Z2706,Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R Z3201 u61 61) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4155,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1109 82),(R u98 Z2163 98),Z3651⟩,⟨Z522,(R u82 Z1322 82),(R (R Z2381 u112 112) u126 126),Z3875⟩,⟨Z702,Z1519,(R u120 Z2795 120),Z3970⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z3395,Z4054⟩⟩,⟨⟨Z302,Z1158,(R (R Z2219 u111 111) u123 123),Z3739⟩,⟨Z557,(R Z1391 u123 123),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1719 34),Z2922,(R Z3987 u96 96)⟩,⟨Z962,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3465,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z347 u69 69),(R u120 Z1212 120),Z2253,Z3794⟩,⟨Z615,Z1415,Z2636,(R Z3931 u112 112)⟩,⟨Z792,(R u103 Z1791 103),Z2978,(R Z4014 u124 124)⟩,⟨(R u82 Z999 82),Z2076,Z3553,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
