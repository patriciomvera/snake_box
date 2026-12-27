import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 155655) (lf 8707709976289488486540) (lf 1728595) (lf 8657969217)) (node (lf 96217938911367) (lf 12416622741) (lf 121510733373595) (lf 15369175064)) (node (lf 32437673631771) (lf 68723570860077) (lf 132506789404841) (lf 113261375242286)) (node (lf 1876141) (lf 120410416455883) (lf 16309313747) (lf 14630600794))) (node (node (lf 13355901063) (lf 1450033) (lf 7852433429) (lf 3211577)) (node (lf 1204243) (lf 101717107859607) (lf 14832803997) (lf 15369207836)) (node (lf 120407194820747) (lf 4228341791) (lf 1941613) (lf 15369420854)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 1103514964915290292) (lf 1876092))) (node (node (lf 13624369291) (lf 132503030800529) (lf 118761350283414) (lf 3187075)) (node (lf 46731190542357) (lf 66524816023577) (lf 860261) (lf 15369224222)) (node (lf 12684861589) (lf 1745097) (lf 7449960527) (lf 133053390143546)) (node (lf 15637881001) (lf 114912858300615) (lf 136905641238745) (lf 15637881001))) (node (node (lf 25840603766799) (lf 6863008549520194945170) (lf 136903762026649) (lf 131951059927056)) (node (lf 100615985488019) (lf 279256166205636634) (lf 127558852821158) (lf 14630469667)) (node (lf 319523) (lf 1035941177416278150) (lf 132506722107568) (lf 15435874371)) (node (lf 837764100167843978) (lf 132505178595533) (lf 1056887) (lf 837764100167843978)))) (node (node (node (lf 1335431) (lf 4058562945784431853582) (lf 12470512450370236071954) (lf 3178789)) (node (lf 6420178585566483398790) (lf 16443154581) (lf 14698504347) (lf 133051108442136)) (node (lf 50031738740763) (lf 68723839311917) (lf 136905372803241) (lf 126455514972206)) (node (lf 56628003282983) (lf 119860593524939) (lf 1099011914909499570) (lf 14630748250))) (node (node (lf 900812294115631238) (lf 62125695688721) (lf 14295916693) (lf 3342661)) (node (lf 5570453523) (lf 101167352135830) (lf 6376087583) (lf 133051376877596)) (node (lf 6862900449933387776138) (lf 292768064666533936) (lf 68726792478765) (lf 133053121708086)) (node (lf 3288670247) (lf 15906513101) (lf 8121147447) (lf 136354877866086))) (node (node (lf 42333143965709) (lf 32439284441139) (lf 1777753) (lf 86871082516496)) (node (lf 810733705035423890) (lf 101717107875993) (lf 1908965) (lf 133051511095326)) (node (lf 10671579279) (lf 1876181) (lf 7449731119) (lf 13825065024)) (node (lf 58827831877675) (lf 114363102478534) (lf 136905574121656) (lf 58827831877675))) (node (node (lf 87420906365067) (lf 1482805) (lf 136903761928345) (lf 85772107743256)) (node (lf 10671546503) (lf 12685107371) (lf 127008761233574) (lf 868387)) (node (lf 1368227) (lf 14027399367) (lf 64329148424243) (lf 16643981379)) (node (lf 7315234859) (lf 114912858284177) (lf 974959) (lf 7315234859)))) (node (node (node (lf 89070240874630) (lf 97318524510351) (lf 133604958691475) (lf 3326245)) (node (lf 360314359609671692) (lf 65424767508519) (lf 68725718605901) (lf 10940022812)) (node (lf 102814874558611) (lf 103916332548268) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 100617059377319) (lf 119860593516682) (lf 68727597867093) (lf 1876074))) (node (node (lf 9597722763) (lf 62126769446953) (lf 16443482325) (lf 3318163)) (node (lf 10403111059) (lf 1515577) (lf 1810641) (lf 95668115193886)) (node (lf 8043618171440365453450) (lf 576496490592534576) (lf 132507057627309) (lf 12482797626)) (node (lf 7046897705) (lf 15906480269) (lf 13798705064518622167094) (lf 16643981418))) (node (node (lf 95118293049483) (lf 102816619602099) (lf 14564368537) (lf 102264245534736)) (node (lf 1237015) (lf 136901614182553) (lf 65427989127207) (lf 11678277678)) (node (lf 10671595665) (lf 13893181639) (lf 4722875450107926020144) (lf 15435874368)) (node (lf 90068884478223274941366282) (lf 113813011087502) (lf 1990843) (lf 90068884478223274941366282))) (node (node (lf 96216999387271) (lf 4094107701) (lf 423388948615282762) (lf 95667712540696)) (node (lf 1253401) (lf 12550824091) (lf 62129454243881) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 531488535422451762) (lf 126457662455886)) (node (lf 11879686315) (lf 16174948557) (lf 909375) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 96768768688294) (lf 1089990970819895442) (lf 3244331)) (node (lf 11879456911) (lf 4353710855362368028694) (lf 14832853197) (lf 10469507100)) (node (lf 120409073885339) (lf 4362592303) (lf 495455339820105802) (lf 12214362166)) (node (lf 100617059360903) (lf 7315529805) (lf 136905641320629) (lf 16242221170))) (node (node (lf 10403045515) (lf 97318524493969) (lf 14564352151) (lf 3285391)) (node (lf 14161240211) (lf 35737953542169) (lf 63229100089443) (lf 10603749406)) (node (lf 414364153013288980) (lf 811075) (lf 7584211047) (lf 15369453626)) (node (lf 12416589993) (lf 4058644027621966921742) (lf 4722911483303528562776) (lf 16107143280))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 16711885001) (lf 119856431841296)) (node (lf 100615985504407) (lf 1116994424628641944) (lf 4353927053985891008550) (lf 524323)) (node (lf 1286297) (lf 15503843527) (lf 132506789224625) (lf 16643981376)) (node (lf 102815948431499) (lf 62127843434569) (lf 576529479565672540) (lf 102815948431499))) (node (node (lf 113811198713999) (lf 12685058227) (lf 121510733439179) (lf 10201096216)) (node (lf 12416393353) (lf 35738222026805) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 1417385) (lf 8560262142083443769480) (lf 16443662547) (lf 136353267253326)) (node (lf 11879686285) (lf 14027399313) (lf 8658067569) (lf 11879686285))))) (node (node (node (node (lf 9518817198302440800262) (lf 1433647) (lf 63228026200147) (lf 3162371)) (node (lf 113810124955783) (lf 16443187381) (lf 14698569931) (lf 126454038577176)) (node (lf 50029859676187) (lf 68723570860061) (lf 136904835915977) (lf 119858445107246)) (node (lf 1876149) (lf 113813212455051) (lf 16309313715) (lf 131956025983066))) (node (node (lf 13356032135) (lf 35737416622125) (lf 14564368595) (lf 3350935)) (node (lf 3422724115) (lf 100617327796375) (lf 14832738461) (lf 126454307012636)) (node (lf 120409073901723) (lf 4228309039) (lf 68727060930667) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 1117027413064843444) (lf 15435907174))) (node (node (lf 13624500363) (lf 797232803100295312) (lf 14497235094) (lf 3219847)) (node (lf 86321931657363) (lf 94300641405253634983526424) (lf 893029) (lf 126454441230366)) (node (lf 8117414155484147122316) (lf 1876169) (lf 7449960495) (lf 136351925076026)) (node (lf 15637749897) (lf 114912858300559) (lf 136905641238713) (lf 15637749897))) (node (node (lf 43432789811215) (lf 8929061901273753084066) (lf 16711885001) (lf 133050571571216)) (node (lf 10671546515) (lf 279256166205571098) (lf 1044962122311188646) (lf 14631067738)) (node (lf 352291) (lf 1646665) (lf 1085497268139327664) (lf 868419)) (node (lf 1417261) (lf 114912858316945) (lf 1056879) (lf 1417261)))) (node (node (node (lf 1204363) (lf 4058562945784431820814) (lf 14698586323) (lf 3195173)) (node (lf 7600770206283894702214) (lf 9002857885867424759956) (lf 990912328639266970) (lf 136349643374616)) (node (lf 87421711769739) (lf 68723839311901) (lf 136904835670185) (lf 11677810734)) (node (lf 56628540203047) (lf 981897982156300426) (lf 2007157) (lf 15435874405))) (node (node (lf 900812294652502150) (lf 35737416605713) (lf 14832836821) (lf 3342667)) (node (lf 10134659219) (lf 828762948696850582) (lf 6375989279) (lf 136349911810076)) (node (lf 8043492070650799079562) (lf 4722659250934311747632) (lf 68727060930637) (lf 136351656640566)) (node (lf 3825541159) (lf 14027432077) (lf 7986896999) (lf 15436054630))) (node (node (lf 9887797121270329483274) (lf 63225610018867) (lf 66526426767385) (lf 10939924496)) (node (lf 954862087250813074) (lf 136901614297257) (lf 1941733) (lf 136350046027806)) (node (lf 10671546511) (lf 125358554317000) (lf 1974385) (lf 14630469696)) (node (lf 58827831894059) (lf 936862535504150670) (lf 136905573990584) (lf 58827831894059))) (node (node (lf 96216999387275) (lf 3825639475) (lf 1794139) (lf 86871619387416)) (node (lf 12282224791) (lf 12685107355) (lf 1908841) (lf 1335402)) (node (lf 1400995) (lf 14564270279) (lf 65428660183091) (lf 1015875)) (node (lf 4094042157) (lf 16174948559) (lf 974943) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 97318524477583) (lf 16309248211) (lf 3162407)) (node (lf 9731956877) (lf 4353710855362368127014) (lf 68725718605853) (lf 95667980976156)) (node (lf 120407060603027) (lf 103915929829532) (lf 61030211084363) (lf 11677958190)) (node (lf 127005338443943) (lf 1679437) (lf 68727597867061) (lf 16107044965))) (node (node (lf 10403029131) (lf 62126769446929) (lf 16443416725) (lf 3211625)) (node (lf 12013723795) (lf 35737953558553) (lf 1777873) (lf 100066161770526)) (node (lf 8043618172539877081226) (lf 581699) (lf 131957302001836) (lf 113262180548666)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 2039929) (lf 1015914))) (node (node (lf 112711552835723) (lf 100617462112403) (lf 1777865) (lf 9664200720)) (node (lf 30238650343447) (lf 833265998702641304) (lf 4353927054535982596166) (lf 12214255651)) (node (lf 1302685) (lf 127007486189767) (lf 4722875450107657584688) (lf 868416)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 1794235) (lf 90068884532266470469812234))) (node (node (lf 113809185431687) (lf 7852204085) (lf 423388948615282714) (lf 100065759117336)) (node (lf 396347555212083220) (lf 12550758555) (lf 66527500755017) (lf 16643981347)) (node (lf 1384611) (lf 15638077641) (lf 531488535422320690) (lf 13825294414)) (node (lf 12684992683) (lf 14027432081) (lf 778303) (lf 12684992683)))) (node (node (node (lf 11208351879) (lf 96768768688270) (lf 1744981) (lf 3326251)) (node (lf 14026940559) (lf 4353710854812276670486) (lf 14832853149) (lf 10469531676)) (node (lf 102815008776339) (lf 4362592287) (lf 495455339820105770) (lf 113261912113206)) (node (lf 127005875364007) (lf 7315628109) (lf 134706483601589) (lf 16643981413))) (node (node (lf 11476787339) (lf 132503030849705) (lf 14564253847) (lf 3342709)) (node (lf 14161436819) (lf 66524816023605) (lf 126459139874978) (lf 113260301500446)) (node (lf 414364153013288972) (lf 598083) (lf 7584211023) (lf 126456320278586)) (node (lf 11879653513) (lf 4058707078566841499662) (lf 4722911483303528562744) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 16711884953) (lf 15369109520)) (node (lf 10671562903) (lf 1116994424494424216) (lf 128108608643271) (lf 1335360)) (node (lf 1286289) (lf 13893165191) (lf 132506990739664) (lf 1015872)) (node (lf 102816082649227) (lf 44535523123217) (lf 576529479565672508) (lf 102816082649227))) (node (node (lf 96217938911371) (lf 12148170901) (lf 14832853203) (lf 113259898847256)) (node (lf 14564139161) (lf 35738222026797) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 1482921) (lf 1663051) (lf 16443662515) (lf 13825441870)) (node (lf 15906250925) (lf 132505178546321) (lf 8658067521) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 61026184060971) (lf 63228026183699) (lf 3350935)) (node (lf 113811198697607) (lf 12685058197) (lf 120410684874907) (lf 10201415704)) (node (lf 50029725442067) (lf 68723839311925) (lf 136904835915945) (lf 11677769774)) (node (lf 1026919682631073954) (lf 120410282221707) (lf 16309182643) (lf 133055537627226))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 14832804051) (lf 3178821)) (node (lf 5570207763) (lf 828762948696850582) (lf 995415378645057692) (lf 10469851164)) (node (lf 120409073868947) (lf 4228309023) (lf 62129722712141) (lf 12214681654)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 8121147507) (lf 131956831289446))) (node (node (lf 7453250302387237781643) (lf 1080961228892078224) (lf 14497136790) (lf 83572547584016)) (node (lf 99516071190675) (lf 101717107974297) (lf 958565) (lf 10604068894)) (node (lf 1302559) (lf 1745101) (lf 7449927759) (lf 12483264570)) (node (lf 1400875) (lf 114912858267791) (lf 136904835801273) (lf 1400875))) (node (node (lf 43433863553039) (lf 8929043885775664726162) (lf 14564270233) (lf 136349106503696)) (node (lf 12282159251) (lf 279255615845777434) (lf 1044962122311188646) (lf 15435874339)) (node (lf 417827) (lf 7047028807) (lf 1990771) (lf 16107044931)) (node (lf 3288703019) (lf 14027448521) (lf 1056863) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 4058562945234340462606) (lf 16309199059) (lf 3260709)) (node (lf 7600842263877932630150) (lf 1499191) (lf 1810525) (lf 10201563160)) (node (lf 102815008792731) (lf 103916399665309) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 56628003266567) (lf 113263389532298) (lf 68727597867123) (lf 15436914790))) (node (node (lf 1138699) (lf 62126769446957) (lf 16443449557) (lf 3162451)) (node (lf 12013707411) (lf 101167352037526) (lf 14832836817) (lf 10469998620)) (node (lf 8043618172539944263826) (lf 576496490592567352) (lf 68727060930605) (lf 12214829110)) (node (lf 3825606697) (lf 15906611405) (lf 7986896951) (lf 16107044970))) (node (node (lf 95117487743115) (lf 63225878470707) (lf 1777877) (lf 95667175669776)) (node (lf 954862087519248530) (lf 136901614297241) (lf 2007269) (lf 10604216350)) (node (lf 87421577519247) (lf 1630279) (lf 4722875450107926216784) (lf 827456)) (node (lf 58827831861259) (lf 114363102478478) (lf 136904768684216) (lf 58827831861259))) (node (node (lf 113809185431691) (lf 4094074931) (lf 52233044189267) (lf 10200834072)) (node (lf 12282159239) (lf 102816351084699) (lf 66528037642343) (lf 16107462768)) (node (lf 1466531) (lf 15638012103) (lf 63228563054643) (lf 119860592590926)) (node (lf 4094009357) (lf 14027448465) (lf 974911) (lf 4094009357)))) (node (node (node (lf 9597689991) (lf 96218744414351) (lf 14698569875) (lf 3211559)) (node (lf 114908697059469) (lf 4353710855362368126998) (lf 68725718556701) (lf 100066027552796)) (node (lf 102814874558603) (lf 4362592315) (lf 61030211084331) (lf 102266795671606)) (node (lf 100616656707719) (lf 5436448843) (lf 112434528969722038816768052) (lf 16108003440))) (node (node (lf 11476770955) (lf 97318524526737) (lf 9003002018649834406036) (lf 3342697)) (node (lf 14161207443) (lf 66524816023607) (lf 14765719760) (lf 102265185058846)) (node (lf 1286173) (lf 614467) (lf 130307430383788) (lf 119859250413626)) (node (lf 12416524455) (lf 1695823) (lf 66528440393785) (lf 133057014022256))) (node (node (lf 774704907479523466) (lf 133602945179827) (lf 2040025) (lf 9664225296)) (node (lf 100615582834835) (lf 1116994424628740264) (lf 4353927054535982596134) (lf 12215148598)) (node (lf 1302681) (lf 15503794375) (lf 132507057856721) (lf 16107044928)) (node (lf 102816082665643) (lf 62127843434573) (lf 16242131130) (lf 102816082665643))) (node (node (lf 96217938927759) (lf 7852171285) (lf 423388948615217178) (lf 102264782405656)) (node (lf 12416393367) (lf 846779546229620890) (lf 66527500754985) (lf 16644333688)) (node (lf 1417379) (lf 15638143177) (lf 531487984525656114) (lf 131955220676686)) (node (lf 15906218155) (lf 132505178579089) (lf 576525630872207422) (lf 15906218155)))) (node (node (node (lf 13355835527) (lf 96768768655502) (lf 6241820755) (lf 3162419)) (node (lf 14027202705) (lf 101717107957927) (lf 121510733455517) (lf 113260167282716)) (node (lf 120407194820755) (lf 4228341815) (lf 495455339819909162) (lf 119858981978166)) (node (lf 127005338427527) (lf 6241755149) (lf 136905641074869) (lf 16644874360))) (node (node (lf 13624270987) (lf 132503030849681) (lf 14161600663) (lf 3252619)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 133056209641634) (lf 119857371365406)) (node (lf 10537361549) (lf 11953940565911115726914) (lf 7584210991) (lf 12483117114)) (node (lf 15637815465) (lf 4058707078566841466894) (lf 4722911483303528431672) (lf 16241361010))) (node (node (lf 918828892453732493) (lf 133602945163411) (lf 16711885013) (lf 126453501706256)) (node (lf 100615582834823) (lf 1531963) (lf 128108608413863) (lf 548899)) (node (lf 1253521) (lf 127007486173319) (lf 132506990739632) (lf 13825065027)) (node (lf 837765199746654370) (lf 62127843434513) (lf 576529479565541436) (lf 837765199746654370))) (node (node (lf 113810124955787) (lf 16443154611) (lf 121510733439131) (lf 119856968712216)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 136905372803303) (lf 11677466670)) (node (lf 1876137) (lf 58829979639883) (lf 134706483716307) (lf 15369715802)) (node (lf 15906349229) (lf 16174948497) (lf 8658034801) (lf 15906349229))))) (node (node (node (node (lf 1204359) (lf 4058562945784431853606) (lf 12470404363979179180050) (lf 3293453)) (node (lf 113811198828687) (lf 16443220149) (lf 14698569883) (lf 131951596797976)) (node (lf 50031738724379) (lf 35738221912093) (lf 136905372803273) (lf 15369355310)) (node (lf 1368103) (lf 120410416439435) (lf 133605898215603) (lf 136354072559706))) (node (node (lf 756688309946753158) (lf 62126769446959) (lf 16443416787) (lf 3227973)) (node (lf 5570224147) (lf 101167352135846) (lf 6376087631) (lf 131951865233436)) (node (lf 120409073868939) (lf 4228243487) (lf 68726792478797) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 8121147495) (lf 133056342933606))) (node (node (lf 1155085) (lf 1466419) (lf 14094483606) (lf 85771570872336)) (node (lf 99516339626131) (lf 136901614297269) (lf 1876195) (lf 131951999451166)) (node (lf 10671579287) (lf 1876173) (lf 7449927727) (lf 548928)) (node (lf 32438747504683) (lf 113813078204559) (lf 136905574121688) (lf 32438747504683))) (node (node (lf 43433863667727) (lf 8929061900174174208146) (lf 16711884953) (lf 9664692240)) (node (lf 100615985488007) (lf 12685107379) (lf 127558852591782) (lf 15436374118)) (node (lf 811043) (lf 7047094345) (lf 65428794531891) (lf 16241279043)) (node (lf 3020251149) (lf 132505178595529) (lf 1056831) (lf 3020251149)))) (node (node (node (lf 1335443) (lf 97318524510375) (lf 14295916691) (lf 3309861)) (node (lf 1187857) (lf 65424767508531) (lf 68725718605909) (lf 86871887822876)) (node (lf 120407194837147) (lf 103916399599773) (lf 9150634525732254580904) (lf 133052584837166)) (node (lf 88859811120682653817520134) (lf 119860459298954) (lf 68727329415221) (lf 868453))) (node (node (lf 2885787659) (lf 35737416572945) (lf 14564368533) (lf 3277139)) (node (lf 14161191059) (lf 100617260679318) (lf 1810649) (lf 10940039198)) (node (lf 8043618172539944263818) (lf 576496490592567344) (lf 110016382146554406048989228) (lf 12482773050)) (node (lf 7046832169) (lf 14832738445) (lf 7986798647) (lf 16241279082))) (node (node (lf 112709673787531) (lf 92487031301390908245950482) (lf 16711885013) (lf 100065222246416)) (node (lf 954862087519273109) (lf 136901614280857) (lf 1892455) (lf 11677319203)) (node (lf 87421510402190) (lf 56630151028807) (lf 4722875450107926216752) (lf 1876032)) (node (lf 90067113590792198824411146) (lf 114363102445710) (lf 1990875) (lf 90067113590792198824411146))) (node (node (lf 87420906365063) (lf 7852171315) (lf 51133398278219) (lf 10939990040)) (node (lf 6715326495144419672198) (lf 12550824107) (lf 62129454243913) (lf 16241279011)) (node (lf 1859747) (lf 13490512009) (lf 531488535422451794) (lf 15369617486)) (node (lf 7315365933) (lf 132505178595473) (lf 909407) (lf 7315365933)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 16309182611) (lf 3162411)) (node (lf 9731956873) (lf 4353683833214512447510) (lf 14832853205) (lf 102265050841116)) (node (lf 120407060603019) (lf 4362592311) (lf 59930564976683) (lf 12214337590)) (node (lf 127005875314855) (lf 6241755211) (lf 136905641320661) (lf 16241279077))) (node (node (lf 13624254603) (lf 132503030849709) (lf 14564352199) (lf 3260781)) (node (lf 12013756563) (lf 66524279136281) (lf 1859683) (lf 10603724830)) (node (lf 270231922305826828) (lf 680003) (lf 7584211051) (lf 12483076154)) (node (lf 15637749927) (lf 4058707078566841499718) (lf 66528440295481) (lf 136355548954736))) (node (node (lf 918820095555379338) (lf 102816485367955) (lf 1777817) (lf 113259361976336)) (node (lf 10268893331) (lf 1116994424628740248) (lf 4353927054535982366758) (lf 12483584058)) (node (lf 1302673) (lf 13490512007) (lf 132507057856689) (lf 16241279040)) (node (lf 96218878664843) (lf 44535523155985) (lf 68727329366109) (lf 96218878664843))) (node (node (lf 113810124972175) (lf 12416622771) (lf 423388398255423514) (lf 10201071640)) (node (lf 14563877013) (lf 1548349) (lf 108807456308923179341512744) (lf 1335420)) (node (lf 1482915) (lf 14564270217) (lf 16443662563) (lf 133054732320846)) (node (lf 12685025453) (lf 16174948553) (lf 8658067577) (lf 12685025453)))) (node (node (node (lf 11208417415) (lf 96218677297294) (lf 7852433491) (lf 3277107)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 121510733389981) (lf 119857237147676)) (node (lf 102815008776331) (lf 4228341807) (lf 495454789460115498) (lf 12214640694)) (node (lf 127005875298439) (lf 7315496973) (lf 1117027414004498644) (lf 1015909))) (node (node (lf 11476885643) (lf 132503030833297) (lf 14497235142) (lf 3342711)) (node (lf 15944596496403) (lf 66524816023593) (lf 827491) (lf 10604027934)) (node (lf 14832345243) (lf 1679561) (lf 7449960551) (lf 131953878499386)) (node (lf 12416524425) (lf 4058707078016750108686) (lf 4722911483302723125304) (lf 16644014200))) (node (node (lf 1171471) (lf 133603213598867) (lf 14564368537) (lf 9664544784)) (node (lf 12282175639) (lf 279256166205636650) (lf 127558852821190) (lf 13825761358)) (node (lf 86871888822416) (lf 15503777927) (lf 132506990543024) (lf 14630469699)) (node (lf 783720904639398026) (lf 14027448525) (lf 576529479028670524) (lf 783720904639398026))) (node (node (lf 113811198697611) (lf 12685090997) (lf 14832853195) (lf 10201374744)) (node (lf 1269787) (lf 68723839311931) (lf 132506789404873) (lf 11677491246)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 134706483585203) (lf 126458467762266)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 8658034753) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf23e0c413087d 0x194a3e1c2290466 0x1f0e3e1864d044e 0x1f1629c853b0ee1) (w 0xf323e3c3710695 0x10fa3e4c3d106d2 0x169c26947cb869a 0x1f3e3e185528f9b)) (q (w 0x1f463d2853d0e11 0x1f4429c85470e19 0x1f4e03082088fa3 0xcc23eac2250661) (w 0x1f6615987d78466 0x1f6e27685a70b71 0x1f7618c83170df1 0x1cea3efc2c10661))) (q (q (w 0xa4a3f0c77f0212 0xaa23f1c317056a 0x6dc28847e58562 0x1fa600c83ce8fcf) (w 0xf3c3f5c3a10f8d 0xd2c1c180108fdb 0xd2a3f7c35106b6 0xd2a1f1c3e307d2)) (q (w 0x89c19843e98706 0x1fce17e86a68fe3 0xaba3fac2b10b79 0x1bf23fbc4d9030e) (w 0xc9435b47f9863e 0xc5c38a47fb8e2e 0x14fc3d247fd862a 0x1fb41e847ff8a6e)))) (q (q (q (w 0x169c2d487228fdb 0x1cac2d787a89003 0x13b43e748019002 0x200e0e582088f9f) (w 0x1bea402c6b10d6a 0x1dfa403c319062a 0xfb41e7480986b2 0x1876320861c9017)) (q (w 0x20360b8824f0c12 0x143a407c0eb029d 0xf22408c36d09ba 0xbfc19548138706) (w 0x205e14185a2902b 0x20662b083a90ab9 0x206e1b483710889 0x16fa40ec4ed09ad))) (q (q (w 0x169c2fb881f89da 0xd841f0834a9043 0x9dc130482386d2 0x209617f832c84c3) (w 0x156a413c4fd0ab9 0x108c3f5482987d6 0x20b60cd84e09057 0x1c5c3a8882f89fa)) (q (w 0x20c63ac87550dfa 0x13f4419c45b0b99 0x20de18d832e906b 0x20e637c80870e35) (w 0x1b5441dc07b0021 0x20ec389483d8df2 0xc54197483b8dee 0x210618e86b4907f))))) (q (q (q (q (w 0x210e08981170021 0x42422c6d70e6a 0x44408a86e38dc6 0x4208cc8450232) (w 0x1b6c00848458dee 0x1b5e36b8010908f 0x184419e86050c51 0x212e1f2834a9093)) (q (w 0x212a426c3590791 0x2c096484b8932 0xf7c1a5412d825e 0x213e3a78749025f) (w 0x214608e81210021 0xa6a429c24705c1 0x16a438d4855849a 0xc8435b48578ef2))) (q (q (w 0x1b540084859862a 0x216e0cd82ae8dab 0x182a42ec45b0b95 0x18860b886210c86) (w 0xcf242fc4970695 0x1bdc0c248618c4a 0x16a436546f78f42 0x181430848638d66)) (q (w 0x1fc10f460582e2 0xe410f461183b6 0x219e18b86b290cb 0x211a434c4150885) (w 0x5b4157486b80fa 0x46c371486d82d2 0x53a437c123023e 0x21ce08f887180f6)))) (q (q (q (w 0x1bf2435c86b0e91 0x1c5c04388758646 0xc5c41c48778e92 0x4243bc8770632) (w 0x53a43cc11f0236 0x16943ab487b810e 0x16a43ac487d8eb2 0x474008487f8e2e)) (q (w 0x17ec2fb87589103 0x1dec1f587b89107 0x221e06b80fc910b 0xf3c1e4803d0111) (w 0x126409680449113 0xc8437d412d8746 0xc7c35a488b8d62 0x1ac2445c88b064e))) (q (q (w 0xf32446c7010956 0xd2c03f838307be 0x14dc362488f8022 0x66c27348918d8e) (w 0x22560cd821e9127 0x225e36185450d75 0x226635d85410d89 0x226e17f82fd0d59)) (q (w 0x227639d82fd0d45 0x227e35482fd0e81 0x42450c1db043d 0x1c4a308c6b50c22) (w 0x1eca451c6930616 0x1d22452c6a50616 0x22a637e88a78a92 0x22ae35b83190d61)))))) (q (q (q (q (q (w 0x22ac18d83270df9 0x157c0fa82189157 0x1e1a456c3eb046e 0x1de2457c6cb0952) (w 0xcc2458c6cb0956 0x188416148b38636 0x188636880108587 0x42368c86d0021)) (q (w 0x12e436246df8dbe 0x9ec066486d8d92 0x22d60ed821a84f7 0xc9c10548b780fe) (w 0x22ee20784429173 0x5a40d1445188a2 0x15741b9850e917b 0x14e43d648bf8abe))) (q (q (w 0x15ec13348c18a7e 0x404351457b84fa 0x1722461c73b0d86 0xaa2462c4c9099a) (w 0xdd42b048c784b2 0x150c38648c986e2 0x14dc38548cb8f5a 0x16f2465c8cb0a7a)) (q (w 0xd741e748cd8b1a 0x2346185832c919f 0x234e18181cb05c5 0xb5e16c817b05ad) (w 0xb662f985e50fa9 0x148c46ac4ed0a99 0x23660dc824291af 0x1772012c35b0049)))) (q (q (q (w 0x148c2ec48db8616 0x237e126857091bb 0x238607480e30021 0x235a471c4cb0a69) (w 0xb8a472c5ef0bca 0x72c10648e78606 0x23ae2f985ef11d3 0xc30486410c05)) (q (w 0x13ac2dd400382e2 0x23b62c686ca8c07 0x1362477c2210abd 0x23b436648f1830e) (w 0x17bc112820891db 0xc0c2ee48f38be6 0x23de2c685dc91eb 0xf3a47cc5230bbd))) (q (q (w 0x16342b948fb8042 0x23f615b82988ae7 0xcba47fc1f103c1 0x179441249018442) (w 0x240e15988258be6 0x1a2a482c2210661 0x1c42483c2b3056a 0x1bf2484c7430396)) (q (w 0x237a485c6f9056a 0xadc2de48df8972 0x243e1f3834a921b 0x244600c80b10021) (w 0xcc2489c18b0419 0xf741dc4915856a 0x245e17e832c8773 0xa4a48cc5f30bca))))) (q (q (q (q (w 0xad435b491b849a 0x247e1268574923b 0xa52490c18b0415 0x934491c2b701a6) (w 0x7cc0fb821a924b 0x24a60d9821a924f 0x1904316492b834a 0x1dea312c6250c5b)) (q (w 0x22043c3492d8b1a 0x212e24b884a9103 0x1882497c3eb0969 0x1f5a498c083010e) (w 0x1982499c5f30bca 0x89c49ac70d044a 0x1f0c49a49378406 0x17ac2f2881e926b))) (q (q (w 0x1d6427585c69273 0x154249dc7cf0aa6 0x1f0c105493d8f86 0x250615b8758927f) (w 0xa6a49fc93f0ea9 0x10bc067494381a2 0x77a4a2c0bd0502 0x9fc2ea82f5042a)) (q (w 0xb6c05c841702fe 0xaa42238381036a 0x113422980e50696 0x12d4008845708aa) (w 0x251e1e183c7007a 0x110c1a8844d0695 0x4420a8949888e 0x12a43a583870702)))) (q (q (q (w 0x1b6c3a7814f0d6e 0x12a41c3874a9297 0x3ac07286b7108e 0x1adc43c85d4929b) (w 0x1d2c25d84a90b12 0x115422688170912 0x2e4223844306b2 0xaa44a580410022)) (q (w 0x253436d874f128e 0x251e1b583608913 0x2546223894f8886 0x4404684150336) (w 0x21440a7803d02ae 0x129c35b874b01d6 0x254e36d87490956 0x25564a583c7088d))) (q (q (w 0xe1c00880b7082a 0x2ec4aa49578db6 0x1044a54955816e 0x1adc4aa884710d6) (w 0x12244ab874b0952 0x12264a983b5129a 0x252e22983510889 0x109425a83c10889)) (q (w 0x252c4a4834b0846 0x25541d1848892ab 0x12264a9894d0e9e 0x108c3f5801b079d) (w 0x7c0118445088e 0x53a4a6c74f0912 0x1adc3a58953890a 0x1d224abc4ab094e))))))) (q (q (q (q (q (q (w 0x8c2238957129a 0x1226244801b003e 0x2536011801b07a2 0x1d2c4abc487029d) (w 0x1d2425584a70d6e 0x7c0118447129a 0x148c2a8494d8036 0x17bc47486fc92b3)) (q (w 0x53c02f81870be6 0x1adc42880eb0ea6 0x1d2c36d894d0956 0x12bc221495b894e) (w 0x1cba4afc48b12bb 0x1ec4ad89618ba6 0x53c4af8415108e 0x1adc3a580eb10a2))) (q (q (w 0x122436d84ab094e 0x206449f495b929a 0x1bf445e81b3036e 0x53c02f808700ee) (w 0x25340c385f30bde 0x111c1ac874f1292 0x24fe075895b0e92 0x257e45e81b50551)) (q (w 0x1d244358087016e 0xf7c49f83cd01d6 0x1d3c223894906b2 0x256c3a4894d0912) (w 0x213c1e6493f81d6 0x6d41548267081a 0x252c24488bd02f6 0x21ac36d88790e92)))) (q (q (q (w 0x256c4a6893f0172 0x99c154496381d6 0x9142e3817f05b6 0x103421383eb0a1a) (w 0x223c10d83cd089a 0x12243a789630322 0x1b6c43c87491296 0x5540ab8847007e)) (q (w 0x253449f80b910d6 0xf42447c0eb12b6 0x21ac447896386b2 0x1d244a684890172) (w 0x68a447c93f12b6 0x213c15481b5109a 0x21ac043840f0176 0x252c49f888f029e))) (q (q (w 0x253424486db01d6 0x213a447c95b0e92 0x12d249fc74907ca 0xd4421b834b0932) (w 0x12d24b2c3c90816 0x24fc4b24967886e 0x1d243a7840b12cb 0x25ae1a8834a92d3)) (q (w 0x122c4b6c4990695 0xf341e4803906a2 0x113424b84b492df 0x6d403c81a292e3) (w 0x2dc1e682a902be 0x115c24c848b1086 0x111c221894906b2 0x25c44b7801101ca))))) (q (q (q (q (w 0x122c421815e8347 0x24fc4a4849701be 0x25a40d183df07da 0x223c35b84a90e96) (w 0x12244a6895b0e92 0x1a620d1c6db0e9e 0x34442a44898606 0x173c4a4872f0eae)) (q (w 0x1d3c2f985eb0ba6 0x223e0d18717030e 0xadc4a6c4ed0b75 0x173421a87590b16) (w 0x5ec0da81b70192 0xd6433b8751034a 0x10fc0aa815301c6 0x1d3c2f585e51292))) (q (q (w 0x11340d187170db6 0x256e01f89288193 0xfac3aa84b10191 0x223c3a584a90d6e) (w 0x3261ef83b5127e 0x32400f80230881 0x3261da893f089a 0x223e00f8023088d)) (q (w 0x110c4b4c42b0695 0xf224b7c3a71036 0x25c4245849912d6 0x25d604383cc92e7) (w 0x1541d988190a65 0x25cc1a588430932 0xd44254874b12e2 0xf2435b807f00f2)))) (q (q (q (w 0x5e40d981b7079a 0x1d3c0d381a512ea 0x32442681a30db6 0x6c01183ca80ab) (w 0x110a02ac0c900aa 0x17cc2f584531286 0x217c0d18717030e 0x174c24c872f049a)) (q (w 0x21442e7848b0eae 0x129c35b874b111e 0x1d3c02a87490956 0x1560d187170db6) (w 0x24fc064c3510791 0x1ec37e485f8e92 0x6c4b9c84711d6 0x61c21c814f00be))) (q (q (w 0x17c00e897292ef 0x250c0c3814f088a 0x17ac25586b712ee 0x121c20a81870be6) (w 0x174c397824d0ea6 0x104c3ab81a30e2e 0x25943a4494380aa 0x250e02a874f1286)) (q (w 0x21344ba8083034d 0x1d2449f86b7079a 0x250c3a584a70952 0x21aa4a1c1a30db6) (w 0x53a435c7490106 0x211c0d381a512b6 0xf440118359087a 0x12a43a486b710d6)))))) (q (q (q (q (q (w 0x102c207874b094e 0x1540d186db1286 0x53c43c81e080ab 0x1b6c10d804311c2) (w 0x25c41a5487980aa 0x12a43a589438702 0x5e40d988790d6e 0xf041a881a7034a)) (q (w 0x68c36d874f06b2 0x53a43cc02300aa 0x256e36d802310a2 0x1d62495c92b034d) (w 0x25962c5858d0b8e 0x174c3ab88550e5d 0x1d2c4ad80d10b9e 0x1d2425584a70d6e))) (q (q (w 0x61c2f985eb10f2 0x110a42ac1a30e2e 0xf1c4a7487986d6 0x8c01e8011082a) (w 0x1d541dc8652929f 0xd2c1d2855b02ae 0x1374221844d0fd6 0x238420a894f06aa)) (q (w 0x12ac25386b70e96 0xf1c01e87490022 0xd34011885500be 0xdec36d874f0bde) (w 0xe041a543b980aa 0x1adc2558749089a 0x1054223843f01c6 0x1fae1dc80550e9e)))) (q (q (q (w 0x6dc20b84bd09bd 0x21c47081a1088e 0x129c25487490d6e 0x68c3a787eb0e96) (w 0x15401e80110772 0x23844a548558db6 0x11ac254838b0d6e 0x253e19f80550db6)) (q (w 0x10544adc453087d 0xee442a894f0e96 0x1b6c02a803d0022 0x253e1dc895a90ab) (w 0xe2c25480870d6d 0xcfc4a784150e96 0x69c02a803d0022 0x253e0d186db10aa))) (q (q (w 0x1d2c3a483c31285 0x1543a784a90956 0x1fae3f5874a9287 0x1adc0438749094e) (w 0x21540d3894f1286 0x68c36d803d0022 0x4740a7485580aa 0x103c22684409287)) (q (w 0x129c3a483cf127e 0xee447089430e96 0x253e36d801110aa 0x253c35b84a90fd5) (w 0xf3a3f5c6db0022 0xee42558749127e 0x206c1e7494f90aa 0x1054229844092b7))))) (q (q (q (q (w 0x1adc470895b0716 0x1fac19f8341129e 0xee402a86db0022 0x120c21f438b90aa) (w 0xee4253874b08a6 0xf941e7444180aa 0x21541dc84410e92 0x1fae0bf82448883)) (q (w 0x6842e5821b05a6 0x12f426f81b70a22 0x10fc06d840d084e 0x12a435b892b029e) (w 0xfac1f6874b089a 0xed41e78387127e 0xee40d186db0e9e 0x1104020804310aa))) (q (q (w 0x10fa0d1c0550716 0xe141a5840b089a 0xee43a784a70e96 0xe2e02a838b0882) (w 0x68e1c581a30e91 0x223c1c5c82b0889 0x7c1dc80550e9e 0x6c1dc83cf0346)) (q (w 0x19447543b98346 0x1544a9888e8883 0x1adc0d1801f0036 0x1d24253874b0956) (w 0x87c37e40558772 0x157c0de850e8347 0x17cc47343b98ab6 0x1134229834a9057)))) (q (q (q (w 0x68a473c44310ab 0x1c5a0d1c1c50396 0x23ae15882b7055a 0x3fc02a81a31055) (w 0x1d6c34c872f0ea6 0x24ae1ad84468347 0x210e36d84851086 0x1d2c25481530d6d)) (q (w 0x1adc2558748929f 0x210e4a7810f1086 0xe4425581230d6d 0x211a1c8c0410e92) (w 0x10424281251256 0x46c3f783ce890b 0x12a41a283a10d6e 0xe44242874b071e))) (q (q (w 0x1b6c3a788430346 0xda41a541a38082 0xe4625a84450742 0x12ac242c14f0d6d) (w 0xddc01248438346 0x1fbc1a58847088a 0x1b6c3a7840b082a 0x1d3c4a48381070e)) (q (w 0x210c3a4838100aa 0x17cc2f588fc804b 0x210e231834a86ef 0x943a584a90909) (w 0x16342b740258346 0x1d4425c875b0347 0x105c3ab84bd09d2 0x11543ac84470802)))))))) (q (q (q (q (q (q (q (w 0x17ac1d184b50ea6 0xf1c02a86db0e9e 0x1adc1da886b0786 0x1d2c4aa80250952) (w 0x148447744858e9e 0x23f623f848491df 0xe0447e88550969 0x941e1874f090a)) (q (w 0x23f60bc82da890b 0x129c3a58483088d 0x1d6a4a7c4850e92 0x256e3ab8953919a) (w 0x19dc3ac85cf11d6 0x110c224845708aa 0x74008841512e3 0x1b6c2f585e5129e))) (q (q (w 0x1d2c012803d00aa 0x962428749094e 0x1112242c5210bb1 0x23ac4a9494f90aa) (w 0x1d5c02a85eb0bca 0x25ce0e5872e92a7 0x1d6433b844912a5 0x104c222845708aa)) (q (w 0x24fc1e44953888e 0x941e8886b081e 0x12a435b84a70e92 0x254e22389530e96) (w 0x16824bbc4250695 0x25e62e385cd0506 0x25ee3ab89650bb9 0x1c5a415c1cb1055)))) (q (q (q (w 0x173c1578757124a 0x115c22a86770eb2 0x49405b84430e5e 0x214442386b70172) (w 0x17ac1e6801d0072 0x9402a86db0be6 0x25c24bec74b12a6 0x25c602a85eb0bca)) (q (w 0x25fe4a9874b12ce 0x25fc4c0c49712d9 0x12ac35b885106ae 0x1b6c3a7897d0e92) (w 0x25ea428c74b12a6 0xdac24685e50b9e 0x1cbc181895306da 0x125c24c834b0ba6))) (q (q (w 0x1d6c24d86990e9e 0x259c245497b8e96 0x943a5885112f6 0x17942de485192a6) (w 0x234a4b3c7590bd6 0x17443978753020e 0x17cc4b3858d0eae 0x12a435b89750dfa)) (q (w 0x1d6434c84a70e92 0x1d6447580250eb6 0x112422a80550cee 0x1adc25a815302aa) (w 0x1d524b3c8510952 0x82c11082290abe 0x110c212834b075a 0x1bf42f985ef095e))))) (q (q (q (q (w 0x252c3a7802512ea 0x259c03b865300be 0x129c3a484a90d6e 0x2ec4ae497b90a2) (w 0x25ec0c58717055e 0x25d437e805510d6 0x21343a884a90d6e 0x9442884a70e92)) (q (w 0x129c3a483cd12ce 0x1bf2428c02510a2 0x179449d495d9056 0x1d541e987c30bde) (w 0x4401f821f0ea2 0x1544a983c50db6 0x53c42883eb07da 0x11344a4840f084e))) (q (q (w 0x24fc3a7835906b6 0x1d241ef8953078a 0x121c4b8493b90a2 0x259e49d84a70e96) (w 0x1d5437e87c31005 0x4404d83f100f6 0x743a9872f0696 0x174c205841500be)) (q (w 0x1d2c4b3848b029e 0x17cc2f7893b094e 0xda401286db0e9e 0x2522012c95310a2) (w 0x1d2449f83df0816 0x1adc25484ab0e96 0x12c4428874f004a 0x62c26a402590a2)))) (q (q (q (w 0x10fc23c885e90a3 0x125c1a583b506a2 0x217e3a7849910aa 0x24ee126830305bd) (w 0x174c3a988df0e5d 0x1d6c3ab89650bd6 0xdb41aa87510b9e 0x3ac38b847b087e)) (q (w 0x217c3a484ab0d6e 0x125c24c834b10aa 0xf2a42fc0250e9e 0x113442a884f0702) (w 0x211c010843f08a6 0x1b6c3a789110162 0xf0421f484f8e92 0x122c1c08855096a))) (q (q (w 0x1adc2558749109e 0x9436d874f11c2 0x24ec34c484f90be 0x72c07581530e2e) (w 0x1cbc25586fd0d6e 0x1d2410f87530eb6 0xe1c021803d0ba6 0x9402a85f30916)) (q (w 0x213c2e7875710be 0x1d6c4ae875291bf 0xe43978699043e 0x3fc0938117007e) (w 0x213e02a884f11be 0x12e4075891f0e2d 0x13a425587510d6e 0x1d4c25e872f127e)))))) (q (q (q (q (q (w 0x1d3c2f585d3096a 0x1d5c42f80550db6 0x10e421e84010b9e 0x213e427840b004a) (w 0x217e2f589650add 0x62c01280d106ed 0x171c27584d691bf 0x1bf40c588df0eb2)) (q (w 0x10c3f7821f0862 0x1542f785eb079a 0x36c33b80eb0e2e 0x1b6c47080e310d6) (w 0xd3425486b7004a 0x129c3a483590ea2 0x213c3a584b50e9e 0x13ac2c585c68fdf))) (q (q (w 0x17bc2f2854f0bb2 0xac427585cc91bf 0x247e276854e9223 0xf3a1bbc18b06ed) (w 0x129c43587490fde 0x1d2c25486b701c6 0xf2a3f7c025109e 0x1fbc21d88550706)) (q (w 0x1b6c47087490e9e 0x1adc07184a710d6 0x94427874b0952 0x172c0e0850c8fdf) (w 0xddc3ac893b8b8e 0x12f437e84e90ea2 0x1b6c3a78043043e 0xf9401280d100aa)))) (q (q (q (w 0x103421383d107d6 0x21ac36d88e1087e 0x19dc075871701c6 0x9425486b701b6) (w 0x1d243f7893f089a 0x254e427874b094e 0x25762f785e50aa5 0x148c46f846d10bd)) (q (w 0x165c3ab875b0972 0x11b64ae84eb0b8e 0x6e442fc1bd0b99 0x87410f81d7048a) (w 0x237c3e1846c91bf 0x154a236c75500aa 0xddc37e821d0442 0x1794236875909da))) (q (q (w 0x9406880550bde 0x19dc25486b710d6 0x1d541f6893f07a6 0x1d4c253874907d6) (w 0x11344a983590ea2 0x36c38b87ef127e 0x1adc07588e101c6 0x1d2c25384a90e92)) (q (w 0x9601286db109e 0x4ba02ac5230a99 0x21c1e8412f87ca 0x11b61f583c886ef) (w 0x4236dc95f055d 0x129c3be466f8cde 0x129c3c347ef8ede 0x5cc008484f8ef2))))) (q (q (q (q (w 0x23861fb834a82e7 0x24fe2e384cd12f1 0x254e38e84a70e35 0x257633d84a70cf9) (w 0x154a4b2c25b055d 0x17942df496789da 0x13b415889718bd6 0x2126424817092f7)) (q (w 0xcc24bec58b0bb9 0x177a4bfc5f30bca 0x261629189838926 0x110a25dc4c70975) (w 0xbf441f49878826 0x171c0e085ca9313 0x21e643c84469317 0x263619082ff05c1))) (q (q (w 0x139a4c7c5a50be9 0xb8a4c8c37306d2 0x115422149938202 0x23462fd88d0932b) (w 0xffa4cbc5ff0659 0xd141a084b502b6 0x14d61d685349333 0x14624cdc6010be9)) (q (w 0xaa4cec5370a46 0x5e0df801706de 0x11d20dfc4fd0ac1 0x13ac2b0436f8212) (w 0xb0419885bf0442 0x210e22e8842933f 0x11d2470c3f111c1 0x14d24d0c37d0206)))) (q (q (q (w 0x268e2b0855b03f6 0xd2a4d2c37d0a3d 0x269e464855d0a62 0x87a4d4c359088d) (w 0x6c44449299252 0xe41e649ab879e 0x15242fa49ad8082 0x26c63e18330935f)) (q (w 0x26ce38485a70be9 0xf4c1db49b58fa2 0x65c28084e0936f 0x26ee27584d29373) (w 0x1c32314c6290679 0x13b43e649bd8fb6 0x26fe06f86708f9b 0x171a4e0c07d029d))) (q (q (w 0xadc2df49c38aaa 0x26f64de8708938b 0x271e181810705c1 0x15324e4c4a10d26) (w 0x8422149cb87a6 0x4244c649cd887e 0xf3400e83c8931b 0x265a4e8c3eb139f)) (q (w 0xd8421f49d39146 0x162c2ec49d5939a 0x2766275854c93af 0x12d24edc4551275) (w 0x201c37e49dd88aa 0xaa400f88bc93bf 0x96c37c49e1854e 0xb7a4f1c88b064a))))))) (q (q (q (q (q (q (w 0x11ca4f2c31505fe 0x109c49d49e78212 0xeb41d484b493d3 0x27b60ae867093d7) (w 0xab24f7c37b08e1 0x2d415449f18372 0x13840da85cc93e7 0x65c27049f58a0a)) (q (w 0xcf24fcc50513ef 0xd7427446278c4e 0x137c3f384e886bb 0x27ee27e85c68fcf) (w 0xb924e5c9cb0969 0x228c37e42e58212 0x6dc28649fd82a6 0x17d2500c5cd13ff))) (q (q (w 0xb041964a038952 0x169c2fe85b8940b 0x11544ea4a0789da 0x282e03183ba9413) (w 0x156a506c5fb0be9 0x18c1de49bb9376 0xcf6312833c941f 0x172a312c32f0df9)) (q (w 0x41c23a4a1188c2 0x2856295854c9427 0x27524f1c9e30d61 0x3ac3ee4a17889a) (w 0xb044df4a199156 0x10fa4dfc6fd1216 0x13f42ad4a1b86b2 0x287e22489bc943b)))) (q (q (q (w 0xcc2510c34d0779 0xfb43e74a238566 0x2b413d47cf87a6 0x9ee0b784ba815b) (w 0x682133c16d04cd 0x5a40d341a182d2 0x12ee266859e834f 0x12f22cfc4cd0b41)) (q (w 0x5b413244bd82de 0x7760b581dc84cb 0x77a0f0c16b03c1 0x5a40d241df82d6) (w 0x16862648810834b 0x205a131c16d04c5 0x13342d14811899a 0x1436264850c8b47))) (q (q (w 0x14ca288c4c90a21 0x132428745338996 0x9860b682608a1f 0x24c22bdc16d0af5) (w 0x5ac47f481780fa 0x7460b181d091ff 0xdfa27bc4c109ed 0x58c0e9437f866a)) (q (w 0x13e626084f883a7 0x165227dc4c109f5 0x5941274595898a 0x14be261852e849f) (w 0x1022203c337080d 0x58c0e74409866e 0x63e0b0818e839f 0x2052228c0d708a1))))) (q (q (q (q (w 0x1bd44404815862a 0x20360b2880c9103 0x2662475c2c111d5 0x222c40249318942) (w 0x4b6251812c900b 0x248a308c6af0c21 0xc844c9488b864a 0x264e29c854c9247)) (q (w 0x237a4ccc4ab141d 0x18240b848df80f6 0x182e30581708c13 0x5c2306c60d02e1) (w 0x18fc2d841718c1e 0x183e32086128b63 0x182a309c6410c2d 0x18f4313460b8c86))) (q (q (w 0x189e31c86368c2f 0x181a306c6390c19 0x188c30d46078c62 0x5a60b480108c37) (w 0x420bbc1770021 0x5ac008416f82de 0x5b60b6801082d7 0x420bac1750021)) (q (w 0x1b9c00846238d5e 0x18de37880108c63 0x4231cc6ed0021 0x1bd4008463d8d22) (w 0x190637580108c7f 0x612008c64b0021 0x340c240098012 0x3e0078184801b)))) (q (q (q (w 0x16820c2c4c70979 0x17ec40a44bd836e 0x190e2d487e28b43 0xdba325c31f11a5) (w 0xebc096436f8952 0xebe2d4888a825b 0x1c4a348c3a30969 0x14fc276854d0a46)) (q (w 0x143c2b046af8e16 0x1b9e47181fb02f2 0x3ac37c46eb8772 0x1c32376c9e3063a) (w 0x12d449783d30d5e 0x91c38487111392 0x1bc614f82608d5f 0x2cc37686af0b96))) (q (q (w 0xd2c226844313aa 0x1c4c2c487030e0e 0x1abe13d85d10df6 0x1abc376c5fb0df9) (w 0x17444ef46af8e26 0x1ac4075890a8deb 0x24bc46b870c8fc7 0x12d42fb83d313aa)) (q (w 0x165c21887130e22 0x1c2429f86af085a 0x103438587070696 0x1abe2e787070696) (w 0x2056006800902d9 0xf340a58a030d61 0x2cc31083df0706 0x234e22189cd13aa)))))) (q (q (q (q (q (w 0x1bf434982c11231 0x17d425486b102a6 0x1bec46984570ce2 0x14fc13d85890ba2) (w 0x1bd438587030d5e 0x17d2469c7090b4e 0x169c46bc70b0a7e 0x272616088d09217)) (q (w 0xe42485c90b0e21 0xf3421b843d0746 0x1ac41ef8817079e 0x129c2548701082e) (w 0x1c1c38888d31216 0x1c0c35783450e12 0xc0c31243918dea 0x17442af86fb0442))) (q (q (w 0xeb425186930e26 0x1c1c49d83f1096a 0x1bd41c884550d5e 0x18961d6855e8723) (w 0xe44469c6ed0e25 0x128c47a86928723 0x278e389890b891a 0xf7c38084a71369)) (q (w 0x1bec4f184b507e2 0x162c35785d10dea 0xfc44de49b58e22 0x13cc27a884893c7) (w 0x16e4180848f09eb 0x14842d385db0bb2 0x9a44f18a1f0772 0x174438985a30df6)))) (q (q (q (w 0x1c1c38889b50892 0x1c2436786ff0e0a 0x1c0c3578393068a 0x2752134c3910b16) (w 0x1abc48584b507be 0x1bec1c887130b16 0x9a613484550ba2 0xc0600380b50db5)) (q (w 0x9a61c8857904d1 0x1ac21c8c2ff107d 0xdf423b45a39342 0x173c46982688d5f) (w 0x242e1be899c84d3 0x17d24dac5410be9 0xf41c749e39196 0x283e1e783c91407))) (q (q (w 0xeda50fca1b0e01 0x238a512c43f069a 0x289e2ad856103f6 0x28a6385899d0e19) (w 0x24f2515c49308e1 0xcba516c3d307da 0x1a4a517c7c31146 0x1bec24684a11426)) (q (w 0xc0c4c14a3186fa 0x28ce4da870a9307 0x289251ac59713f5 0x113425a83d3081a) (w 0x1c042a0837d1462 0x1744383834b0e16 0x1c32512c5cf0e06 0x1c2c518c30311f2))))) (q (q (q (q (w 0x136c4298588946f 0xfac2368a270dea 0x10c4246837b146e 0x41c3898303084a) (w 0x41c23a84a10d26 0x214e24684a10d26 0x232c516c5231459 0x28e6497870d146f)) (q (w 0x1c4c3858853096a 0x1bf417f8a0490a7 0x1bec38986f51477 0x210c33887110ba2) (w 0x9a4512885308be 0x174437d87070696 0x287a22fc5cf0e06 0x117c20684a7089a))) (q (q (w 0xd2c13485cf0e06 0x124c4d0445f8e0e 0x177a512c69310a7 0x128c34985a313fa) (w 0x24f22d1c523091a 0x213249ec3d307e6 0x1f7a4fec3df0746 0x282a51ec6710f86)) (q (w 0x28fe3268a0b87ba 0x177a485c4b71215 0xc2c1974a418616 0x289651286b09487) (w 0x157a520c4931481 0x243104a45920a 0x4c2523c00d001e 0x27f43804a49800e)))) (q (q (q (w 0x41c246847506fa 0x117c13484a30d26 0x27f62e886fb0e16 0x24f2525ca0b0d61) (w 0xfc438688cb0a46 0x24f6389870b08be 0x12d422b8a3b0ce1 0x1c4437a89fd127a)) (q (w 0x1bd62e886fb0e26 0x24f612e80e10551 0x260c34981531495 0x232c380852306fa) (w 0xfc41ef864d0e1a 0x1bec389870b07e6 0x268a4fec45f0ba2 0x28c43494a3b89fa))) (q (q (w 0x1c1c24684a31476 0x1f92518c70b0e26 0xaf440647e5848e 0x27f451889dc9497) (w 0x9a42e886fb0dea 0x173c38146f588be 0x105c22346f58dea 0xf3c40b80e313fb)) (q (w 0x1c0435883df06b2 0x28c638184a70952 0x28c2526c35f088d 0x9a422f86f50b9e) (w 0x117e22e8a3484d3 0x15ba134c8d304d1 0x38c0b546f58972 0x28c624283b891a7))))))))) (q (q (q (q (q (q (q (q (w 0x287a527c8dd0e15 0x234250fc703094e 0x293c3864a518566 0x1c3c388858d091a) (w 0x143a529c71304d2 0xee4513853502f2 0x27541f58a3094ab 0x1634212842b091a)) (q (w 0x1c4c134870f0e22 0x28c652987070696 0x26de2a0837d136d 0x13ac2dd88530fc5) (w 0xd3438589b7144e 0x286c21f84430e02 0x1a4c212842b1462 0x169424b87030942))) (q (q (w 0x9a438787110b1a 0x294c383834b0e26 0x285c1f58a548fc7 0x10ac52987e3143e) (w 0x1c1c1a58497084a 0x26de08384728fc7 0x2892518c53b0a99 0xf743268a2582ae)) (q (w 0x1c0438585231462 0x1c1c386893b1436 0x1772529c5c709d6 0x14fc26945698ad2) (w 0x1c242d5870b0972 0x10fc1a68a5313f6 0x1c0c2508713084a 0x13ac134870f092e)))) (q (q (q (w 0x10ac21887e30b8e 0x1752529c7070696 0x10c13b827f05ea 0x18840a383cd05a6) (w 0x36c07180eb102e 0x2734358893b07d6 0x12a450f8a170886 0x1f8c4c585cb14a6)) (q (w 0x125c21284310e06 0x1c1c1a582690856 0x163424988da8fc7 0x39c0708620943f) (w 0x56451e86fc94a7 0x29562c689bc947b 0x233252bc01b02d1 0x296e1608a598b4a))) (q (q (w 0x15ba52ec2c1103d 0x18cc27b4a5f8b16 0x8bc18284f78c16 0xcc419685bb0456) (w 0xb042d285f50a8a 0x8ae36787050b1a 0x1462319c58d140d 0xac419846cf8972)) (q (w 0x17bc3e784b48e0b 0x129c380892f0e1a 0x298616089328f9f 0x1c4a531c5230bb5) (w 0x15043854a6594b2 0x29a61be83b694cf 0x22ac5194a6b8a82 0x29a2536c7010b4a))))) (q (q (q (q (w 0x2864222870b069a 0x8ac3894a698be2 0x152c532844b14d2 0x19c432683ff0582) (w 0x1bf4536815502ae 0x1c4425a83d30e02 0x8ae134870f0fc6 0x1c4c2c68493149d)) (q (w 0x22ac4f1444b8d26 0x112a326c92f0b4a 0x24bc386864d02a6 0x9a438787110456) (w 0x16944da422b8fc6 0x112c51c87008897 0x174c38589df0e26 0x1f8c25a822b0e06))) (q (q (w 0x8ae134870f0e22 0x2122225c49311e9 0x176a295c52d0a56 0x113411545158a2a) (w 0x1f9a115c7070696 0x1c241ac852d830a 0x113438087cf125e 0xd2c1348703094e)) (q (w 0x8ac38887e30e0e 0x1bf44df88d08c9b 0x264a3e7c1530d26 0x1c34384852309da) (w 0x1f3c446892f1436 0x12d41e9840b0886 0x1c2c389844d0be6 0xd2c388822b0c9a)))) (q (q (q (w 0x2892115c7e30e0e 0x12d438083ff1262 0x1c1c1a5845d0fc6 0x1c142e5464d8456) (w 0x29a437e47cf884e 0xf4c383834b08ba 0x193438548498e02 0x23d62c585ca8c9b)) (q (w 0x26fe27082a10885 0x27ec27e84270b9a 0x16b42d586f90e12 0x1c2c0c285410bea) (w 0x1c04134870f0c9a 0xd2c22e84b51092 0x1c4c11587e30e0e 0x1c2c51687128c9b))) (q (q (w 0x1c3451b870a9093 0x26c64d886fc93c7 0x193449789e30e25 0xd2c22e87e3096a) (w 0x176a326c22b0e0e 0xc2c2fa82e10ace 0x1a4c35886fd0202 0xffc498852302ae)) (q (w 0x12d4134870f0e1a 0x11742e989df0df6 0x8ac3f187070696 0x1c2c38085410e26) (w 0x28224f1c64d0e06 0x17342e584fd084e 0x1bf417f832d0562 0xd2c22e89df13c6)))))) (q (q (q (q (q (w 0x1bec389822b0e0e 0x28e432687030ba6 0x1f8c25a870b0e26 0x1c1c1a5822b08ba) (w 0x3ac0d084e08c9b 0x27340c284fd13ea 0xffc20589d50886 0x223425381570e06)) (q (w 0x117425a82690e02 0x1bf24f1c7070696 0x17bc4244a25945e 0x1174497870d096a) (w 0x1f8c115864d13c6 0x11ca115c7070696 0xc02326c1030926 0x212620c87e38176))) (q (q (w 0x111a4f1c15b1479 0x16945194a2d803a 0x22aa517c70f0e22 0x1c1c5234a3382a6) (w 0x28e619e8408946f 0x110a367c37d0d9d 0x10042384a3d81b6 0x29962c685d8948f)) (q (w 0x111421f80b50831 0x29b627f84de94d3 0xd5426f4a6f86aa 0xdb41b4855a94e3) (w 0x157c1b9855c94e7 0x29de06f844494eb 0x101a53cc3a50719 0x101e2b8856f0152)))) (q (q (q (w 0x1c3a526c0ed1499 0xe5c28c4a7b8b9e 0x181431a43978736 0xcf619e84068737) (w 0x3f2203c58d11b9 0xdb42704a7d815a 0xac41964a7f89d2 0x2a0e1af84449503)) (q (w 0xaa2542c3570695 0x228c5024a87816e 0x1bf451289ed1147 0xafc118832a93db) (w 0x17742c985910a56 0x278c4f645938bbe 0xf561ea8a1493c7 0x12d41fb83f10455))) (q (q (w 0xd041b48a6893db 0xd041aa8a68940b 0x278e4f1870c942b 0x9a4229871113da) (w 0x13fc5134a25945e 0x299c4d98a89867e 0x12c451782690e22 0x26ce38889e3144a)) (q (w 0xeea4f1c25b054d 0x24d41984a2586fa 0x127c24e834a945f 0x127e0748a82893b) (w 0x17d2533c0e90889 0xdb44bc4a8b8b56 0x137c01181a0951b 0x9dc1334a8f89c2))))) (q (q (q (q (w 0x1112548c2af055a 0x2882549c35508b2 0x28860a7844500be 0x137a54ac5070695) (w 0x140c5384a978a06 0x2a660768a8294e3 0x118623484610695 0x27ec54dc43112f1)) (q (w 0xe9c3e34a9d89fa 0x141c4bc47c78856 0x140c4bc4a9f8682 0x2a8e2cf85ca9543) (w 0x7c0da82a10341 0xd542e6844509ca 0xd041b9897889cb 0xd144ec8978954b))) (q (q (w 0x1c2c2918aa50456 0x12d438683d30a76 0x1c4c4d9870713da 0x1514545870e93b3) (w 0x12641158aa10e12 0x26cc38189d9092e 0x27664d984550e0e 0x172a545c259055d)) (q (w 0xa1c2cf4aa7858e 0x2aae16585cc9553 0xd141154aad8a0a 0xe8c4ee4aaf8682) (w 0x5ec2cf4ab18742 0xf4c5184ab38a1a 0x1c3429185a313ba 0x25e411584eb09fa)))) (q (q (q (w 0x276438587071542 0x168e3898aaf1366 0x14844dd834d14d1 0x12e451488e10a32) (w 0x1c4c2d187090b56 0x1504387846b0e0e 0x2abc4ec870b06fa 0x157a2d1c9b308aa)) (q (w 0x166455349bb87a6 0x28a61b88a8893b3 0x1ac2518c5231461 0xdf40a9815b147e) (w 0xcfc25a870b094a 0x2abc235853b04d2 0x168c134846306e6 0x1f043814a3f9366))) (q (q (w 0x9a4231836d147e 0x1c4a51fc9b30b46 0x28fc2e3858b149e 0x26cc2d1826908c6) (w 0x293e2838a26947f 0x1c1c51f870d11c2 0x168c134833f155e 0xdcc4ee4a3f9366)) (q (w 0x2a864d985a304d2 0xac425a83f91361 0x26cc2318aa10b9a 0x28fc2d18269091a) (w 0x9a423189ec9363 0x27b44d8870c93db 0x26cc2d18a3f091a 0x232c27e87088b47))))))) (q (q (q (q (q (q (w 0x137a4d8c70b0a7e 0x12e426949b386b2 0x21341a6870913db 0x16742e54a3f8792) (w 0xd6c3f484449543 0x2a9e213834a8fd3 0x2ad6039806d0c41 0x2ade28484fd1179)) (q (w 0x2ae61a0835114d1 0x111a55dc0e51351 0x8c43024abd8802 0x6c0d0422d845a) (w 0x2afe1d189688463 0x110a560c36d0791 0x156a561c41701ca 0x13f44268ac5874a))) (q (q (w 0x10dc1e44ac787c2 0x243e1f0890e9593 0x293e1a583e7149d 0x110a064c3e70191) (w 0x2cc1304acb882e 0x110c2e585890ba2 0x2b3e0dc8560959b 0xd644268a03079d)) (q (w 0x2b461a88a0e9407 0xe943734ad3867e 0x2b165628a268dcf 0x25da373c6e70771) (w 0x13f44d949778746 0x111c1e3848a95ab 0x2b5e0cf835c878f 0x286a56cc4230831)))) (q (q (q (w 0x2b6e1ac8445016a 0x2b7605c80b11351 0x2b7e26f83750fcd 0x68254bc353152d) (w 0xb2c2e44ae18366 0xe944264ae38a0a 0xd4420b843e95cb 0x2914572870895cf)) (q (w 0x263c38588cb0a7e 0x115442a87110582 0x168c3808aaf025e 0xdac5074ae58e0e) (w 0x2b943878269067e 0x168c3808aaf025e 0x1c42572c6710e0e 0x12d4224845514b6))) (q (q (w 0x4bc0ac86710dfa 0x2b9453d8707155e 0x4bc25a81590dfa 0x1c1c2d18701155e) (w 0x1fa44444a5b8e26 0x8ac257815306a2 0x2abc0978a5b0946 0x56c38385a30e02)) (q (w 0x14b619f852c94b7 0xd6438883b914a9 0x1c04557812f08aa 0x295622487070b46) (w 0x1c044de83590a59 0x14b638887070b46 0x2644d5814b1351 0x27bc2af84e90802))))) (q (q (q (q (w 0xf241d286e7030a 0x121452a49bd879e 0x1c442c6852d137a 0x4bc22a845310aa) (w 0x1c1c2d18701155e 0x1c4c38184930aca 0x12162248a5b0d26 0x28fc38884eb12f1)) (q (w 0x1c343e8870b080e 0x1a4c38987030926 0x213438485ab0aca 0x12d452d84a50746) (w 0x1c1c557812f090a 0x28fa296c5a30e02 0xee4275870b1362 0x1c242d5852d0ab6))) (q (q (w 0xe8c4f5833f109a 0x121425a8a5b094a 0x1c043838aaf025e 0x235c38444858b46) (w 0x1c441c085a5109a 0x2abc097845510aa 0x121438385a30e02 0xf2423c843e8a5b)) (q (w 0x2abc097870986a2 0x8ac38385a30e02 0x2abc09784b50932 0x14b42d187010e0e) (w 0x228c37e422b890a 0x118c23287110ce2 0x2abc09784a5096a 0x296c38385a30e02)))) (q (q (q (w 0x8ac3878269067e 0x8ae115870f0b9e 0x8aa232c351087d 0x156a115c7130dda) (w 0x137a242c34b075a 0x173c4bc452d89fa 0x1bb6216859e8b47 0x1c1e1ba81bd0a21)) (q (w 0x5a2451c8f50bb9 0x111246bc01f016a 0x150438d48f586b6 0xd6440049b18e4a) (w 0x27be22b8444937b 0x168251fc2c10e55 0xc2c3964a558582 0x111421187ec94b7))) (q (q (w 0x256253dc92b06b6 0x8cc19749598a6e 0x2ba603f83cc95cb 0xcba575c9010435) (w 0xc141964aed844e 0x9cc2ee4aef8576 0xd2a578c305065a 0x12d4579c4a30942)) (q (w 0xbe415c832c95eb 0x3c00686d495ef 0x296c34a4af98e42 0x6c1098ae094b7) (w 0x1c9c514872295c3 0x28a639285370a7e 0x2b842af83a510a9 0x1c9c390818509d2)))))) (q (q (q (q (q (w 0xf2429f87230a6e 0x1c942a0871b079e 0xd142e78a0e95f7 0x8842f1839095fb) (w 0x174439687150abe 0x2bf41a583a50e2e 0x28a439083c915f6 0x150438d85370e4e)) (q (w 0x2457c4a298e4a 0x2bee2a2871a95f3 0x86a57ec0710439 0x8941c84aff847a) (w 0x2c0e11b821a9603 0x3a4582c0e30da9 0x15041f5871a960f 0x28a439285370e4e))) (q (q (w 0x2c2603f83d09453 0x1c92585c3eb0799 0x87a586c7270a6e 0x25b2587c929034a) (w 0x23fc10f496d8856 0x78410c48ff843a 0x14fc1ac87229623 0x872514ca290e4a)) (q (w 0x64c2704b13847a 0x28a651489b0962b 0xe3a58bc087079d 0x46c36a4b198742) (w 0x1c8457c4b1b823e 0x2c760db81a495f3 0xee258fc1930431 0x41c3254b21875a)))) (q (q (q (w 0x2c961be84749647 0x2c9e2f985e50659 0xf3a594c1cb0a35 0x122a595c35b00e6) (w 0xf241e887c70072 0x2a6c2e34b2d870e 0x25e4559893a9537 0x2cbe13e82649567)) (q (w 0x1112598c2330aa5 0x13a2599c43f11ae 0x640b64b35830a 0x72c28f4b378166) (w 0x2cee11b88be9673 0x23ca59ec2b305b1 0x38c4a148f38396 0x2cfe159832c9287))) (q (q (w 0x2d0617e85f30bca 0x11125a1c2b30529 0xd6c4958b4595b2 0x2d26059816c968f) (w 0x2c3c0d2817903c1 0x2d2e587803f11fe 0xddc58ccb19079d 0x2d3e25c84d8969b)) (q (w 0x2c3a1c5c38b079d 0x10544a84b5186b2 0x17ac2f98b4296a7 0x2d5611983909687) (w 0x23fa1c6c38d0915 0x66c1564b578332 0x1794483832c96b3 0x61c14d4b5b8be6))))) (q (q (q (q (w 0x5ac0b4821e96bb 0x6941ac837696bf 0x87410d81b50086 0x10c5874377810e) (w 0x2d861e783cd06b2 0x2d8e07480e30dc5 0x137c27481b70341 0xee41d283cc96cb)) (q (w 0x8944c44b679046 0x24ac211844496d3 0x17cc14c4b6b86b6 0xdec28f4b6d8bd6) (w 0x2dc6071866e96df 0x13625b9c35909d1 0xd541a54b75869a 0x2de61ac8b6496ef))) (q (q (w 0x62c2f585ef169d 0x6d413382a896f7 0x2df654888bd02f6 0xe0c681890005) (w 0x2aca0c4c89b0659 0x13ac2a7418d86a2 0x184c3044b7f8b9a 0x13244d9878c8c27)) (q (w 0xe2c4d44b81898e 0x1fb21c5c35912c6 0xf325c1c423086e 0x62c26b4b858706) (w 0x2e2625c84d4970f 0x1e525c5c35909cd 0x2e3626484cb0ab6 0x2e3e1ba836d0889)))) (q (q (q (w 0x172c4c5827f05a5 0x7d40ff80449723 0x110c00e894683ff 0x6c5484947888e) (w 0x742744b9396fa 0xac43f84b958036 0x2e6605d8442972f 0x2e6e207842b0885)) (q (w 0x198438688f30f59 0x179441f470d8e7e 0xa9c0738b48973b 0xc2c4cb4b9f855a) (w 0x289c1b683ce9743 0x13f427043e787ce 0x233e04188ce9747 0xb625d2c225065d))) (q (q (w 0x12e428d4ba78582 0x1e142c687889753 0x1bd62f586f49757 0x12d25d6c2010019) (w 0x23425d7c5cb0862 0xbcc10f4bb18be6 0x17cc2f287de9767 0x2ede38285cc976b)) (q (w 0x2fe08280bf0271 0x17ac5dcc4b90ae1 0x2ef6283855a9777 0x1804598c3dd1661) (w 0x19c3244bbf8a76 0x18432b4bc180ca 0x8aa5e0cbc10d76 0xf742a94bc3911a)))))))) (q (q (q (q (q (q (q (w 0x1f7443a8716978b 0x1b1c08086a68fbb 0x18043dc48758e7e 0x12d409f84a4978f) (w 0x2f261138748827f 0x2f2e3a480670d6d 0x1e6400680090c6d 0x240b58218979b)) (q (w 0x340048169001a 0x210642086b2979f 0x86c10c803914ad 0xc94190871494af) (w 0xbd42e882648643 0xc86190884097a3 0x219a420c00f179d 0x10623fdc7fb0636))) (q (q (w 0x188a23ec47d084a 0x219e3608009001a 0x179c5ca894d0d85 0xf744ac4bcf8bda) (w 0x2f3c30886bb17a7 0x1924363829d043e 0x7c411a823705ea 0x88415885e710ce)) (q (w 0x1b342c681850d8a 0x184635a85d10d92 0x3c12c81f105e9 0x184636086b50c22) (w 0x219e360800f10cd 0x87a4c2c30b1309 0x4543118199179e 0x1af42c689850d1e)))) (q (q (q (w 0x1b3436281850d92 0x2f3e2f385d10ba6 0x1af408889850d1d 0x174c5e786cd0d8a) (w 0x7dc11b86110d8e 0x1ad415885e703e2 0x1352308c8670d96 0x2f562e88bcf90da)) (q (w 0x13b45ebc5f10bda 0x66c36181870d96 0x2f6643381d50432 0x1a3c476830b0bb5) (w 0x174452b81110d92 0x22fc29081fd05ea 0xa743668bd90d8e 0x179c30882190336))) (q (q (w 0x1ad443381d50d82 0xb1445588590d6e 0x18463fd82c9059a 0x245ecc00f108d) (w 0x2f6e3a781d503b6 0x25362f685e71299 0x1d3c004800d17b1 0x2f7611b8a5697b3)) (q (w 0x3760cc80dd055d 0x45434c84930bb1 0x179c17880dd108e 0x1d5c2c685d30e96) (w 0x3763a985230ba2 0x211a5e9c5e717a5 0x2f4c3a4808500fe 0x87c11082350ca6))))) (q (q (q (q (w 0x37417a829d0432 0x22ac5ed82cd0eb2 0x1fec16282c917b2 0x216439787530eb6) (w 0xbd206ec6110636 0x8dc5ee8219053a 0x1cbc5ed80dd0eaa 0xc6c5ec88ab10b2)) (q (w 0x1fec16282c90c22 0x1d542908b3a81bb 0x163424984070bb2 0x1d5c3a586990336) (w 0x174c08882af0ea6 0x35412c82f50ba2 0x1d643a785e701ba 0x21643978bdb059a))) (q (q (w 0xb141648bd91156 0x184418d875b0ff6 0x22fc4a6875481bb 0x1d5c0cd858d0ea2) (w 0x1d643a785d10432 0x1d6c06e81f703fa 0xc6c3978bdb17b2 0xb1416682c90c22)) (q (w 0xac442c88ab0ff6 0x1846040884681bb 0x15742b083a911c5 0x2cee5e98754929b) (w 0x1d2a06ec15501b9 0x16345dc4bdf86fa 0x184603d861097c3 0x22f25f1c5d10e5d)))) (q (q (q (w 0x211a5f2c01b010e 0x1cba5f3c11b023e 0x67c37e8be7063e 0x2f9c3974be98336) (w 0x1f7438b819d063a 0x1fe43974be997d2 0x6e40da82188ff3 0x2fb61a684e897d7)) (q (w 0x53a5f7c23317a5 0x6d410b4bf18102 0x66410f42178372 0x1cfc2768b3097e7) (w 0x2fd652689469663 0x2fde08d8739001d 0xb6a5f4cbe90db5 0x11345b34bf988aa))) (q (q (w 0x297439f8b679292 0x1cec5fb82c70e86 0x179c18a87390cea 0x11240da80dd0bda) (w 0x2dc157819b06c2 0x2e4223844306d6 0x2d9c1b04a5d81d6 0x2d9e223844306d6)) (q (w 0x2d9c5fbc81f0ea9 0x1d3c5ec82c70eb2 0x17b42f38a5d0ea2 0x110c22481b50562) (w 0x2dc157819b0172 0x5fc5fc4a5d81d6 0xabc0da80dd14ba 0x1b4405c8443016e)))))) (q (q (q (q (q (w 0x201c5f44a5d81d6 0x2dc1578a5d16cf 0x23252ec0eb0da2 0x2fee4a38be98336) (w 0x29725f2c9a917c9 0x3ac5b34a5d8292 0x14844c1875a96cf 0x179c25984af0766)) (q (w 0x1d2c3a788550d32 0xd041b4813e97fb 0x2ff42228361067e 0xcc08580410e5e) (w 0x2d9c0cd8a5d0242 0x28aa019c0eb053a 0x1ccc39e874506fa 0xcc18a86970e6a))) (q (q (w 0x42c2f989510802 0x66c0758a5d0242 0x4ba019c29d16ce 0x5fc0c082db13d2) (w 0x12cc1f58443048a 0x26b43e48a57013a 0x3745b3819b0066 0xe4020803f0016)) (q (w 0xa740da80eb14ba 0x4fe40387f88067 0x1fe64ed8b8f0b8d 0xfc019821f027d) (w 0x25e2019ca5d0072 0x2fe42228361171e 0x37439c89e985b6 0xabc0da840f082e)))) (q (q (q (w 0x1b4404389470176 0xcc40780eb00f6 0x29765c7850e9457 0x2cc45b3c8e10ac1) (w 0xb1c397874314ba 0x1ce42f885e71456 0x1cec03a86510e66 0xabc10981b5081e)) (q (w 0x1b4404389470176 0xcc40780eb00f6 0x17c41ee83bc9457 0x2cc632887330be6) (w 0xb6c0dc81c116cd 0x2cc439f4bfd889a 0x111c1a6845517fa 0xabc13b80bb0886))) (q (q (w 0x3ac02f80dd0336 0x203c03a80870e72 0x203c03d86d11456 0x2c7a515c0eb0066) (w 0xb6c0bc81b903c2 0x2cc60cd82af04ee 0x84c52e8b6717ed 0x1d4405d82af036a)) (q (w 0x11543ac8b31128e 0x17b42f38449089a 0x1d3c03d80dd0562 0xc54075880f010e) (w 0x12d424684729663 0xd8450281070be6 0x2ec3a582af0336 0x11145618401082a))))) (q (q (q (q (w 0x54c34c8b310886 0x1ec3688a2b062a 0x3ac019880f010e 0x9dc1574033827e) (w 0x37409f82db0332 0x66404088fe9457 0xce0198005027e 0x1ff4397831d0e2d)) (q (w 0x2542019c0331663 0x1ec0084bf7882e 0x211a5fec08100ea 0xbd25ffc6d5062e) (w 0x85c169827704fe 0x51c5ff81db1803 0xcc06e80e901d6 0x8c5a24c0397fa))) (q (q (w 0x174410f8c05911e 0xbcc603c14f0246 0x300c0a7811f17fe 0x87a5ffc03317fa) (w 0x1b440cc82af05da 0x300c0a7811f17fe 0x27a25fec03317fa 0xbd4207841704fe)) (q (w 0x6d40cd821517f6 0x2c0038259055e 0x25164a2844293d3 0x27a432783170ca5) (w 0x53c04380750cb6 0x3745fe811b01c6 0x3a45f84bfd8066 0x374177894497e3)))) (q (q (q (w 0x76c5f8816b01c6 0x37416b4bff8066 0x11544c582d29807 0x300e06e859f1806) (w 0x30263a983170e49 0x1d6c3aa83dd1461 0x2fbc3934a318bce 0x302451883170e5a)) (q (w 0x13ac5c7836113f6 0x21dc22a85c7088a 0x37460182d70506 0xabc04380e317fa) (w 0x2ec071814f042a 0x5ac5ff8417081e 0x28c601981db17e2 0x2c6a5f7c0eb0da1))) (q (q (w 0x46c3688847062e 0x300e0cc82ae97ff 0x54c01982f31461 0x184418b883c9463) (w 0x3002604c2030102 0x300608f807b101e 0xbd40a38c0717fd 0x85c169827704fe)) (q (w 0xcc5188c011812 0x2045f94bff81ba 0x30045ff80eb0da2 0x2ffe06e80331462) (w 0x301e0038bfb1515 0x110c603845505ad 0x28c46008bfd011e 0xcc08d814f010e))))))) (q (q (q (q (q (q (w 0x300606e8bff01c6 0x27a40c081530625 0xbd413f8beb05a6 0x53c0438c010176) (w 0x28c45ff811b01c6 0xcc06e8bfd011e 0x2b6c2e289b293d3 0x2ff6207834a9463)) (q (w 0x28c45ffc1570119 0x46c45e814f1803 0x17440c280070016 0x171a603c1b505b6) (w 0x109c211844509ba 0x2fe42214c0b8832 0x53c00d88bd1816 0xb6c2e885d305d6))) (q (q (w 0x301436842eb836a 0xbac17a811f1817 0xa7407580dd180e 0x17442e989e90fba) (w 0x46c60542eb8066 0xbac13f82f5023e 0x3ac01985d30ba2 0xbae4f487dd053a)) (q (w 0x3ac034806f0da1 0x2fe40e084e080d3 0xb6a037c443128e 0xffc27089fb0382) (w 0x109422284b506c2 0xd041a284270846 0x1403e806f0832 0x745a28bf480df)))) (q (q (q (w 0x61403786d10106 0xabc13b89650ba6 0x3ac1758a8b00d2 0x27a43ee803301ba) (w 0x1bc178880e80df 0x1f7407582af0066 0x1b42037c2eb13d2 0xaba175c03b003a)) (q (w 0x47c17686d1111e 0x3ac22382eb101e 0x2f940a88bfa85d7 0x2a2c4a2814f036a) (w 0x1c005811b04b2 0xb6a175c0eb05d6 0x6140ef817f1802 0x105c180814f036a))) (q (q (w 0x2c08d82591516 0x1bc17580eb000e 0x37401989e90fba 0x6c17782ae85d7) (w 0x3ac0a7803b0da2 0xcc4f487dd00de 0xcc03782f305d6 0x1be2e884188067)) (q (w 0x1114175c01d029d 0xbae07482ea8603 0x111c222842300dd 0x24b6496877680df) (w 0x2516333858d0cc5 0x27a617a80b317a1 0x1caa5f2c4b90e45 0xba45f54bfb91ee))))) (q (q (q (q (w 0x1a5418b86989803 0x1c7418b874a980f 0x1d6c18b872c9817 0xcfc1a084a4981b) (w 0x148c2f385da981f 0x304e29186c49823 0x305622189cd01dd 0x305e5ca819d0439)) (q (w 0x174460cc18509c1 0xfcc1fc834a9837 0x6400f821c983b 0x8ec11b8866983f) (w 0x172c1ba89fe9843 0xd045004c238b92 0x2806611859f085a 0xa9a612c53d0aa5))) (q (q (w 0x1cc3114c27841e 0x23e4366407380da 0xec0f04c2985ee 0x6d40bc8beb043a) (w 0x89c48f4c2b8372 0x904433491f8a8e 0x23845444c2d847e 0x136c21f4a898682)) (q (w 0x30c6253898e985f 0xd2a619c8e10969 0x304c2a643fb87f6 0xf4c27585f90a72) (w 0x30de2918992986b 0x1b341f58c350d8d 0x16ac2694c358d86 0x29a400383609873)))) (q (q (q (w 0x28242138c3b8832 0x30d42e0837308d6 0x1562fc8054986b 0x70461ec3750a21) (w 0x14142704c3f8b8a 0xfb403c83cc8a0b 0x310e2fc8a629883 0x1c5a622c0231665)) (q (w 0x144218ec31d062a 0x2ec1334c4786e6 0x312e13e857f1893 0xffa626c2a3043d) (w 0x12d4627c341068a 0x314e54d897918a3 0x315608e812102d1 0xa9a62bc37d0f65))) (q (q (w 0x2e42214c5984fa 0x3176072862298b7 0x317e24c83850915 0x318621f836d13a9) (w 0x99a631c03b0431 0x319615682a70166 0x8725b0c07f16c1 0xff45e04c6398c6)) (q (w 0xb9c1534c6787d6 0x6dc10e4c6998ca 0x46c3684c6b837a 0x31b6075880f023e) (w 0x25321f3c33f07cd 0x8cc2a84c6f8a12 0x1732639c60118e3 0x231a63ac43f06da)))))) (q (q (q (q (w 0x1ec45a48c781c2 0x1abe2f986ae916b 0x192a30dc61b0c55 0x404170462b8202) (w 0x150c2fa4c778606 0x200e2a1880298f3 0x11f263dc45312d9 0x21dc3fd447d8172)) (q (w 0x14d6265853490ef 0x2ad24ffc4c913fd 0x1dc0394ab580f2 0xe462fd839080e7) (w 0x20524acc5f912b1 0x17dc47b4815801e 0x23e62fc88f891ef 0x300a604cc090fb9))) (q (q (w 0x129c4d04c0381da 0x1936254864c9343 0xf52429c4a710a5 0xdc450243d58a76) (w 0x2a7e1a18a9e940b 0x2bda577c5f715dd 0x14ec5e24af7862a 0x247e2fe891e978b)) (q (w 0x296263ac45918e9 0xcdc51c4a598bee 0xdde00283769473 0x2d525b0c00516c1) (w 0x23146114b558c02 0x2fd600c8bf49847 0x263a637c17918dd 0x6044d34c7d8bee)))) (w 0x287e2fb8a1e934f 0x1772505c4ab1415 0x17e42a94c7f8bf6 0x1903))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17115838850114959986196219847254360074),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,109413823348873),(18,778304),(25,12416442431),(42,4612194985665601798224),(52,824246152782291087),(55,981893582968504466),(57,932325396946477086),(86,116560246309013),(95,3394610770115943407635),(100,132505044336841),(110,12416393279),(140,707150362641645626),(150,66800715536541482602315915),(151,125358554357967),(159,12483674175),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,1982691),(196,5755960647487972663352),(198,5050919226832315765707050147504327),(199,10847144912192706764806),(208,819750800968704134),(209,4612231018861204095058),(210,1035927981128999046),(211,1035927981531652230),(223,1121528813870252208),(231,10994520702001000833034),(232,10994736874783114616842),(233,10994736881380184383498),(238,102266259734699),(239,95669055742090),(240,102266125508746),(255,8744666513181148037259),(267,833262149740863630),(277,95663820357678),(278,123616834470152191827386402),(280,819750800968704143),(295,11289920813158069854226),(304,837771247731761298),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(308,133604085973038),(317,1884387),(353,2434136757675242939008448914014232),(363,136351858475160),(364,427877702486581265),(370,3357586677030984171551),(373,109412078534791),(384,972864941022429319),(398,12214329403),(400,102266796490815),(414,19608465982097968516195369574575177794),(430,1040455772629418119),(439,414381198463688735),(443,62568737280116233275170955),(447,12175328513094859710474),(453,1040456872140914830),(454,66499000698578074529382538),(456,68723839295536),(459,495454789460271181),(461,13318999609771288756258),(471,544965794837291033),(476,74962293209726508034818248),(483,66499000698578620929720463),(490,4722929494952453464141),(497,1026937277300465809),(499,132505044328590),(500,8412670174545636294795),(509,8892357580805304320145),(515,38690238458685345393107036),(516,1522279351851835410),(544,32342270911882144547913745),(549,4722929496600848326685),(552,14295441555),(559,1121529914053157077),(560,1121521666105114777),(562,118761350357193),(566,132505044336838),(574,133055739748507),(578,72846340947973834312122568),(580,702630265642000443),(590,1026942225773822109),(591,127008089825415),(605,136355885498580),(606,136355079839911),(626,75264192600716640591093934),(634,20106703344301110340738612848971055138),(635,2271889873848535090615370251567138),(636,13282196222757367775272),(637,13282196226605859799080),(642,1121523315976249510),(646,1080992019110232232),(647,1117020816129196200),(648,1117024664621220008),(650,38690238436165147829960747),(661,20771479616325677961960456857401491490),(662,1121528813870399686),(663,13429734148749316948012),(665,16108069036),(666,15906611372),(692,38690238431651101231513651),(697,4612231018861203963954),(701,134702658117778),(713,1427417853996285946437898680736810225338122274),(714,13724918087124272185396),(719,134706416484532),(720,562985691509096496),(721,9187523509179930837204),(728,15053083661530871676982),(769,8596759265629327753272),(770,15089887040847405711394),(771,3318029),(772,14315123789751604543522),(773,14499591230488700059682),(774,14794739135668052885538),(775,3186983),(776,788217355763310656),(777,11031603344631304355874),(779,14647165200672710262850),(781,2711851),(782,3186995),(784,783706608773414958),(785,711649014735487006),(786,1085489020191482032),(787,3285357),(788,15052993570294320398402),(789,4612167936026263937053),(790,3187027),(792,1035908187906162790),(793,4612231017211802476632),(795,1089951383434608754),(796,1080944184179867760),(798,702641815480746012),(799,1116972981198831736),(800,80273610948714),(801,544971292731129894),(805,4612167936026263920666),(806,562999986703556637),(823,684627416971264024),(840,118761216123083),(855,3948013104425213616154),(871,34760676084064395415216207),(872,824241204979908742),(874,819735405792378934),(875,837749804301860922),(877,8486326530506415587462),(879,927821796849270862),(881,981864992377716826),(883,74962293182703809416749256),(885,74962293182703809416757448),(886,134706416525492),(888,837771247530205330),(890,4280162597888548659282),(891,98967590600828),(898,833236304170303536),(899,1117024664621359281),(900,8154447287659232092361),(902,594267440327710129784495808526),(992,133605361385670),(993,95667176218673),(994,126457662546031),(995,125359158403281),(996,113813011112078),(997,14497235015),(998,4464621033075656900678),(999,616559429417641872169948921904),(1000,131956831797359),(1001,33247747651866065744683025),(1002,4722659250934043238417),(1003,4722875425365827190801),(1004,38689795484596856279998481),(1005,4722911482203815600216),(1006,12215238719),(1007,4722911454162846089241),(1008,8486484160886587252763),(1009,1035943925054292115),(1010,100615380738099),(1011,74962256293719262832951494),(1012,118761216139399),(1013,1080963428250878096),(1014,8412692695292820635790),(1015,125908712800351),(1016,4722875425365827190831),(1017,8855139778499468304443),(1018,6825871834553210798168),(1019,453139857111976738960301637702),(1020,75264635363109006095351958),(1021,12215107647),(1022,102266795728959),(1023,131956831281259),(1024,136354878374007),(1025,3947882487389555646478),(1026,460566288716981280709896552462),(1027,102266258858047),(1028,981898531575742554),(1029,113812742217870),(1030,282280554095039643588122443794),(1031,100615985512590),(1032,136355885252793),(1033,936862535705477259),(1034,1026919683100868776),(1035,932332543839166510),(1036,132506722082992),(1037,14027399318),(1038,36574359983911165934223398),(1039,38690090871220856651710520),(1040,4612231016111619637304),(1041,72846267160992591470190726),(1042,563002184586190904),(1043,1121528814205984944),(1044,132506990739663),(1045,37782879894063338901184538),(1046,1044962122311065775),(1047,9187564043226314105007),(1048,68308736531263476317208622),(1049,136904768422041),(1050,1121528813870055577),(1051,576496490458251295),(1052,6715330993791345016878),(1053,5866722219609308495918),(1054,55011991514685236757053486),(1055,576496490458341424),(1056,8412526042313250930856),(1057,136904500256972),(1058,80273610948732),(1059,80273610948672),(1060,73148498570860252624249006),(1061,1026942225773895887),(1062,127007553347786),(1063,1117012568180719711),(1064,35667370430758769427669039),(1065,4612167953620597465117),(1066,15302598860),(1067,1117005969500332110),(1068,10603716667),(1069,1040432131183337622),(1070,136905573728409),(1071,1121515066820534441),(1072,14315123807345938333762),(1073,1116992773750186014),(1074,788223404419539083),(1075,810742502202261534),(1076,120411019985043),(1077,716152614697943104),(1078,1089957978155278366),(1079,842260551895662682),(1080,788217356300238987),(1081,842269348257251467),(1082,8855274911783164182555),(1083,100065155334207),(1084,14094508182),(1085,932341340804694166),(1086,136355683164224),(1087,136351656632384),(1088,74959267578856266007511130),(1089,16644055165),(1090,114907287519310),(1091,7969822186296535310472),(1092,62871780463815627174445190),(1093,4464643520833666670617),(1094,927837191353917486),(1095,14094229639),(1096,131951999442974),(1097,1044962120432017583),(1098,1040432130981970062),(1099,1035941174596984862),(1100,113260301770782),(1101,85766269542459),(1102,8486340029205837258813),(1103,8929061886975671803965),(1104,842269348726947979),(1105,75263602093183217221468220),(1106,85769021038653),(1107,113257147269167),(1108,113261375512640),(1109,11678236735),(1110,1085481321395232934),(1111,1117012564959494239),(1112,1117005967889727583),(1113,576496490189815839),(1114,842269899086880907),(1115,932347939015483531),(1116,4058499894839288782862),(1117,118761551216787),(1118,1035923583082487942),(1119,74962293209726508034556072),(1120,16107036775),(1121,8486340030308973068315),(1122,16711983288),(1123,842274297670262931),(1124,132505715417264),(1125,16107552879),(1126,38690238458686994794610744),(1127,1040445877024710791),(1128,562985691710423069),(1129,770202957589332102),(1130,38690090848701209583083600),(1131,116009685147786),(1132,833263249520951440),(1133,4722929496600915484701),(1134,4722929496602325114972),(1135,616566683083077915697698963595),(1136,132506453704913),(1137,15906472108),(1138,37783396483988588099002448),(1139,125358420099222),(1140,33249407921889691792883726),(1141,747680009636225049),(1142,1116979576859156510),(1143,132505110683697),(1144,6161744005855072501830),(1145,32342270848831749764554766),(1146,118761148563591),(1147,563016481593065532),(1148,563012083009683516),(1149,936862532081139847),(1150,1116994424494465176),(1151,837765749099577482),(1152,797207507151339580),(1153,4612113896130075877401),(1154,797207507151339576),(1155,1116976274834137143),(1156,9150422825756194070571),(1157,8375384821547146109007),(1158,38690090871222504912248857),(1159,1085492868750647503),(1160,136903694032953),(1161,33249260347934903093248014),(1162,4722911454162846146608),(1163,4722659250934244638749),(1164,427877702687981597),(1165,35667554709024130099240998),(1166,711635265403674654),(1167,4464621031976145002543),(1168,33249260347934903160397838),(1169,270248416054075421),(1170,299617157061771050655619997721),(1171,103915594293390),(1172,96218677321870),(1173,115462613680263),(1174,1089984367642452046),(1175,132505916866767),(1176,1080982672120594589),(1177,508958989057720337),(1178,1080959577744744497),(1179,1080943079768596527),(1180,4464621029226829250616),(1181,75264635363109006095352008),(1182,1094475876803010707),(1183,1121529363693240532),(1184,1116927895785627673),(1185,120407194755214),(1186,1089950282781990928),(1187,1035943376841785487),(1188,1026936177654595734),(1189,13893181590),(1190,132506721845420),(1191,125358017396886),(1192,1035943376841785478),(1193,981897980679020598),(1194,1026934528185819286),(1195,986404327542407310),(1196,563012083009585200),(1197,73144734998168366718910520),(1198,981897978665754648),(1199,69519986937908557633470598),(1200,14697365562),(1201,127007486197902),(1202,1094477526070509718),(1203,38690090848701209247350832),(1204,1026942225639637192),(1205,1026937277166223559),(1206,1026942225773961416),(1207,1026942225169916054),(1208,544992735892537400),(1209,837728358858350635),(1210,936862535503962271),(1211,1026942225236975816),(1212,9187568547375831777492),(1213,6825840304956765888600),(1214,1103452285839310908),(1215,52231164854320),(1216,125359158419656),(1217,4722929492202801815581),(1218,38690238422652148850892829),(1219,133605361385622),(1220,576496490391142429),(1221,136905573990569),(1222,4612095881731566354463),(1223,4722911481653858385982),(1224,127007620407462),(1225,4722875449008146145360),(1226,16711827606),(1227,544971293200973880),(1228,4058644027621698166801),(1229,4353940568632795340862),(1230,563012083009732682),(1231,4888575736226486161572755801620505),(1232,3948017612972643049501),(1233,1085495068847743184),(1234,4058765635258407313450),(1235,8892375597952793968813),(1236,127007687565462),(1237,62871780463815627778539664),(1238,114363102093451),(1239,4722897959308023545903),(1240,113261912383542),(1241,127558852821199),(1242,4722897966455855898686),(1243,3468402267056396263453),(1244,1085494518957400233),(1245,132506990280785),(1246,1117006520397512823),(1247,70126220951342823081713847),(1248,932332544376094859),(1249,9187577559523492823249),(1250,38690090871215907842482201),(1251,4612095880082298912797),(1252,4612230989720588623897),(1253,66498889648767329228390504),(1254,14497235079),(1255,114363102478471),(1256,132505044336775),(1257,52594029082358659680763950),(1258,1035946675645563080),(1259,1103452285839442012),(1260,1121529912375042229),(1261,9187577558973267345608),(1262,16711909584),(1263,102266258841646),(1264,8486331036855090659496),(1265,1094477526137757862),(1266,562985691509047338),(1267,3468402267056396263455),(1268,56826413423925238221193367),(1269,15906570445),(1270,35667554925223303713710150),(1271,13288808598),(1272,824256049930616982),(1273,950360688727310483),(1274,1121523315976634537),(1275,1044962122311065769),(1276,1121523315976364201),(1277,1121530463808970968),(1278,133603951558803),(1279,1080992019110232231),(1280,616567288431679170616388649127),(1281,1040451374650351820),(1282,133055538405577),(1283,544999334170386520),(1284,1121522765146996936),(1285,4169459600053045026833),(1286,4612217503662865915966),(1287,981899081869263046),(1288,1121530461929537689),(1289,3468402267055859392541),(1290,1089998118048170185),(1291,1035945026378121416),(1292,95667645587519),(1293,127008090243279),(1294,1121528814205984976),(1295,4612231017210325770269),(1296,534838157454886735392212123727),(1297,4722659250933976137753),(1298,33249408066022474269712398),(1299,132506722107596),(1300,119309226336310),(1301,614074481362280254979976519743),(1302,115458788417671),(1303,72541969292404120854446136),(1304,9187519004479986278547),(1305,11678228543),(1306,9187573055923462799573),(1307,810743601982406702),(1308,34458075586179676921987090),(1309,9187564043226448634064),(1310,118761349963929),(1311,9150404751430072582169),(1312,4722929492202801864733),(1313,4722929468561355571229),(1314,72846488431803294284234808),(1315,950311204596441162),(1316,8043618171440365387911),(1317,18943527341844850648433164718503567378),(1318,127007687368839),(1319,9187564041576107335884),(1320,4611978786491718672409),(1321,6752292044734167334958),(1322,4612230989720387452953),(1323,792729753094414482),(1324,563016481593032760),(1325,819740898450972726),(1326,1117020816128934038),(1327,1103446787610132562),(1328,4464621024826768957457),(1329,4722929496602325114940),(1330,4722929499351238410332),(1331,118760544657543),(1332,1089990971088339142),(1333,3948026620171965292614),(1334,1085494518957547718),(1335,132506655146185),(1336,136904701657289),(1337,132506990485703),(1338,132506990485680),(1339,118760544854169),(1340,130305953980554),(1341,1026934524561440903),(1342,534854176828931903333271257224),(1343,127008761258150),(1344,833236304170303548),(1345,127008089751687),(1346,1026937276964855943),(1347,828762947153215635),(1348,132506655162569),(1349,842273746773524627),(1350,75264561522081818073440455),(1351,8560329705972183711912),(1352,8929061901822569136274),(1353,136904701452438),(1354,9187564044325960188108),(1355,1121523315976560841),(1356,127008090022023),(1357,9187568547375831818456),(1358,75264561580636860640370904),(1359,1121529364297220297),(1360,1121515068766748853),(1361,9187568538578664751284),(1362,9187568545176003158217),(1363,1103507267192979656),(1364,134706416484541),(1365,1121523865061089449),(1366,1121523315305275561),(1367,117109666349102),(1368,16711786699),(1369,616567288431679170618536394952),(1370,932325396946477102),(1371,9187564044322335940742),(1372,1089990971088298185),(1373,1040446976536535187),(1374,13288783955),(1375,1026942225639629000),(1376,1049453076279804105),(1377,133605159788691),(1378,132506722107595),(1379,1121528813870244045),(1380,977397131576467658),(1381,133605159518355),(1382,75264635376617605148852406),(1383,1085495067505270953),(1384,981899081869263049),(1385,119860727767241),(1386,1121528813870399695),(1387,1040455772629557383),(1388,1089990971155439762),(1389,127008090218643),(1390,127007485812883),(1391,74962256293719262833090758),(1392,100067437764751),(1393,1121530463137489065),(1394,4722875425365827223569),(1395,1094493470600011923),(1396,936862535503962251),(1397,52896777140706607834316860),(1398,4722875425365827223599),(1399,563016478237376565),(1400,4722929483404963987509),(1401,125359158263965),(1402,1026939476256555165),(1403,576496490391183385),(1404,819754099772031030),(1405,927841586246377526),(1406,792729752825897095),(1407,1085463728873414798),(1408,4722929468561154236433),(1409,1085463729074946190),(1410,6715330998193418715190),(1411,819742553490407478),(1412,932356186829086859),(1413,132505044336782),(1414,131953610055734),(1415,8486322025257252274310),(1416,6862981525173181923466),(1417,1085463728604979342),(1418,1044962122311000233),(1419,936862535235526815),(1420,8043712772873949134986),(1421,6899902026121131114550),(1422,1049465169229701254),(1423,1040428282691272873),(1424,614091105752709613889171071176),(1425,4612167953619255418909),(1426,3948026620722459303962),(1427,52231164887096),(1428,4058770143806306607151),(1429,114363102011527),(1430,68916852369334729495330955),(1431,1103514961828012178),(1432,12483739711),(1433,118760544723082),(1434,133056410730662),(1435,98416425296010),(1436,4058765635257266298927),(1437,594249001736804540446295851025),(1438,3505174138220317974545),(1439,4722659250934311739417),(1440,3505174140419878133785),(1441,3505174138220519301142),(1442,8929206032405955264658),(1443,8929206030203710750855),(1444,98416425255046),(1445,69520097636387947350704262),(1446,65894095012852749934117002),(1447,35667554925223303646330918),(1448,62569253788949747051118726),(1449,8486488675484553076870),(1450,563012080190840849),(1451,6863013050368560021639),(1452,1040432681274695830),(1453,9150269659934462804023),(1454,6161743979463571816470),(1455,788210208669253766),(1456,936862534161784971),(1457,981872140075745370),(1458,8523413684433464967302),(1459,1085495068847669424),(1460,4722659249284171669521),(1461,117111881121927),(1462,427872754617073686),(1463,914291204677189674),(1464,5866749245605387747352),(1465,127008761307302),(1466,7342335626572483805222),(1467,1040456872476901575),(1468,8523413689381267292294),(1469,34760565381075355736399919),(1470,599232499111764944048062873734),(1471,616559428347356908882406244400),(1472,15369625702),(1473,1026940026213752974),(1474,936862535705018507),(1475,35667370430758767548620847),(1476,35667554925223303713710118),(1477,127558852665510),(1478,15369633904),(1479,15638012054),(1480,9187577545776375971992),(1481,599232499111764944048062873743),(1482,127008760782983),(1483,6825871830151607074863),(1484,118759269515411),(1485,121510330286227),(1486,427877702755115056),(1487,828762947891486858),(1488,4612230989720588845085),(1489,1121528813870399654),(1490,4722659250934311673873),(1491,4464539943539593912337),(1492,4243246592293017018410),(1493,1089990964712218714),(1494,4787213223945863495938016134922379),(1495,1121515068766945464),(1496,563002184586166301),(1497,842269348727054478),(1498,544987786076618777),(1499,75264192533108759976198192),(1500,4353954082181329248306),(1501,4280162597888548659250),(1502,1121528814205796553),(1503,508963937799643153),(1504,927828394320977935),(1505,927837191353647150),(1506,4722875446807444717585),(1507,131950053392449),(1508,927803650880184367),(1509,927828388952268815),(1510,8929034874177625145458),(1511,599210735937925885439559122974),(1512,56826413423925238221193362),(1513,37783101309046415134425105),(1514,463037331616534055200655458334),(1515,56523111706542196459356190),(1516,98967590600768),(1517,6899893027719043416128),(1518,8892118868581959295122),(1519,981843547941068864),(1520,37783396506510984550866994),(1521,16307978298),(1522,8486321992267675230262),(1523,842260551895662656),(1524,571990564581816351695794421894),(1525,101716571013289),(1526,127008760971335),(1527,824246152782233734),(1528,96217939001479),(1529,824254950485901447),(1530,945869183727558791),(1531,8966153560996902494342),(1532,977382836045938840),(1533,614073270333270578028574375990),(1534,1026936727209050259),(1535,7600842272124269838470),(1536,851283146326794409),(1537,100617260753031),(1538,8929206008213478195335),(1539,100066027626524),(1540,819742553154904127),(1541,119858981978175),(1542,12214829119),(1543,121510666248348),(1544,4612208498113751015484),(1545,711637468185468958),(1546,7969939295830436675730),(1547,1040455770549117063),(1548,133056478109862),(1549,127558852501670),(1550,125358554357905),(1551,96768768532615),(1552,8892141388779454971934),(1553,9187577558973266985127),(1554,4722875446807511826479),(1555,6789226075725338370219),(1556,57127574724441402614972446),(1557,102266997956777),(1558,8892141388778314014750),(1559,1049465722005815506),(1560,38690090857708407696777278),(1561,1085492869287575764),(1562,5050926655077125077263803726127134),(1563,38690238422652149723619408),(1564,4243246590093725286470),(1565,599232500292505204447992463560),(1566,1117024664621359272),(1567,131957033476281),(1568,113813010899089),(1569,563013732679901244),(1570,118758464110727),(1571,1117024664621293736),(1572,1089987120784113843),(1573,134704335896755),(1574,6752314571529672384654),(1575,1080981022584717456),(1576,8855428066060157960336),(1577,616567288431688177817791086736),(1578,986380138286637190),(1579,68175828475979),(1580,1103483076057931942),(1581,118757658902675),(1582,6752219982741210447902),(1583,986403780873633931),(1584,1049465171511754958),(1585,96768768655499),(1586,8929061902373466046630),(1587,1085482419764977679),(1588,8929075413172348158118),(1589,128104850071694),(1590,842273746303697030),(1591,136905372336297),(1592,38689795687284129957158929),(1593,4169459615996366561297),(1594,136903292166328),(1595,4611965274043233591325),(1596,4722897966455855759407),(1597,125359158419673),(1598,4612231017211601076286),(1599,563013731270271036),(1600,4612194985665400274992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2295c4c30a55 0xc641044af18bf6 0x288e18b8a229907 0xa642c3150be9) (w 0x130427a400382c2 0x13d6300898482c3 0x2d3a4c2c5411861 0x3ec5fc4b4f8a7e)) (q (w 0x322618c87f0990f 0x267a522c5ff1489 0x17e45bf499f8bfe 0x302660487fa96ff) (w 0x2ae21eac5f907a9 0x174c0374c8b88b2 0x2ca62a18b2880df 0x2c02203c5fd080d))) (q (q (w 0x15044d24b018bf6 0x323625389b4934b 0x2d32505c53b1415 0x17ec6424b4d810e) (w 0x2d3e2d58b4e990b 0xe3a644c6011911 0x28b2240c0410902 0x6645484a2d8032)) (q (w 0x324611e8b66991f 0x1f32649c30b18fd 0x124c47b47cd8a72 0x29260028a48992b) (w 0x325e01184dd1639 0x13240fe8841146d 0x78251bc5610abe 0x326610c8c6303ea)))) (q (q (q (w 0x254264dc33f11c5 0x2dc0cd814f010e 0xcc1548b9f0176 0xc74003800b01c2) (w 0x327616e813f10b2 0x211c64fc03f101d 0x184410e821b0332 0xb7442c813f193a)) (q (w 0x254264ec31d062a 0xcc15486d10176 0x99c00388bc9943 0x1324265855c9947) (w 0x329e1b08444994b 0x143a654c0190559 0x66c6114c9b9936 0x38412e82ae9957))) (q (q (w 0x5d2657c611195b 0x95412e8bd903ae 0x32ce01982a89963 0xc7e18f82dd13bd) (w 0xc7265ac03f14ad 0x32de0a7885901d6 0x144265ccca10639 0xa9a65dc4e114fe)) (q (w 0x31544074b37966e 0x3284211807b0832 0x6640758951088a 0xffc25a4cbd8336) (w 0x32fe1a08345084a 0x13e2660c49311f1 0x6640b4439b8736 0x39c51544f9973e))))) (q (q (q (q (w 0x28ae42c831d05ba 0x330e07080e716bd 0x32ca5abcb57108d 0x330c43d8b57016e) (w 0x194c1ee8749010e 0xc7c18e831505ba 0x26b44074b5782ae 0x55c32983dd0e92)) (q (w 0x1ec1e9831d062a 0x188a5abcb57063e 0x23ea662c08500fe 0x2d5c42c4cc7810a) (w 0x172413e82a896af 0x1e9c27687ba9993 0x1d444b387589997 0x33360078b5e92cf))) (q (q (w 0x333e0cc80e70549 0x24006800f0c7d 0x1abc3a44cd18f3a 0x1d6c4ac87528d5f) (w 0xc5464e8b570442 0x2a1e0708a8696af 0x5da669c27b0b11 0xb1c1578a2b01c2)) (q (w 0x2f6418e8b9f04ee 0x2d5c3aa823b046e 0x28ae18a8c9d063e 0x28ac03d8c9f043d) (w 0x2e7e18f831d0336 0xc5464fc3eb0ea9 0x166c2c44cd596ae 0x335e1f58b168b37)))) (q (q (q (w 0x2d7c66182531965 0xc743a48cd5135a 0x1d5411d823717b2 0xc5464e831f16ae) (w 0x2e7c65c4cd5996e 0x32ca65cccd5076a 0x8dc5ec831d04aa 0xc7c5ab87550476)) (q (w 0xd8266cc315193a 0xc7420c8cbd0682 0x87c66c8951063e 0x32e4005803f0242) (w 0xed465b8b9f063e 0x2e7e18e80eb19aa 0x84c0708253055d 0x2f6418e8b9f0c22))) (q (q (w 0x2d5c3aa823b046e 0xc5618a8c9d063e 0xc5400281991455 0xc5642c831f063a) (w 0x4aa18ec37d0a39 0x64045412b8162 0x157a18fc21d18c6 0x1e404f48599932)) (q (w 0x2d5e2c18b949457 0x21525cfc0df0551 0xf744ac4c9d8946 0x32e6291854e996f) (w 0x1e743cc858d0f41 0x34007816e997b 0x32ea66ac4c70012 0x94440a4cd98336)))))) (q (q (q (q (q (w 0x3376007816899b7 0x1ed266fc4270b3d 0x1eb2670c7b90b1a 0x1e0c3ba86a710a6) (w 0x1e1a671c6c70f72 0x1e12672c6ab0926 0x2ee2673c6a90926 0x10c45594ce98bda)) (q (w 0x14341b98ac099d7 0x33b620989cc9583 0xbd2677c30b11f1 0x1b1a678c30d04a2) (w 0x7c1544c139826 0xaa2679c25b13c6 0x33d600f819519b6 0xa9a0e7c619039d))) (q (q (w 0x1b044338cdb058e 0x2a2c05882f48c33 0x87c0fb8cc504b2 0x1b3267bc1d50432) (w 0x1aec32486c517a6 0x174435a4cf799ee 0x2a2a67dc31519f3 0x2e543118cfd81ca)) (q (w 0x1fea67fc3150d6a 0x340618a86b519fa 0x91c00e8abd0ae9 0x307c0cc8c03043a) (w 0x1ad40ed85ed0c46 0x2af63fd88ab062a 0x17b42f388ed0b79 0x219c16386cb0562)))) (q (q (q (w 0x1ad43fd81d50322 0x1112681c8ab062a 0x21b4681844916ea 0x61c0cd82a10d86) (w 0x159445585f10bda 0x340455e4b758ff6 0x87467f86c310da 0x1fec0ed8b75030a)) (q (w 0x159445583150d6a 0x2dd65f588aa957b 0x110c223836b12d1 0x33fe2758bc492d3) (w 0x30a2680c233196d 0x179c2e986bd0926 0xc5435a830f0d1e 0x15742758bd49853))) (q (q (w 0x1b0c3628c290d8e 0x7f410c81870336 0x9fc43381d503ee 0xc5435a85f10bda) (w 0x44402b4bd59156 0x2541d582f50c46 0x8040cc829d0062 0x308410c855f0436)) (q (w 0xc5435a81d502fe 0x44408a862280af 0xa7417a84f50d1e 0x7545ea86b70332) (w 0x174c35e86c51156 0x33da04ac3150d6a 0x25410c8221046a 0x22ac0ea80570d8e))))) (q (q (q (q (w 0x15e18a86b517aa 0x188c0888a410d1d 0x66414e82f50072 0x14840fd82190436) (w 0x75435b85e700ae 0x174c35e8bd51156 0x138202bc3150d6a 0x17b42f3819b0c06)) (q (w 0x219417a40958562 0xa84072862303b6 0x80660183150d6a 0x1114157834d11e1) (w 0x21b42de84490402 0x61447680950d86 0xb1c36585d10d92 0x2f5402b8cdb10ce))) (q (q (w 0x17c42f685e70d82 0x22ac15883150d6a 0x33ec55e86c880af 0x15e02b86cc812b) (w 0x6e40da80950431 0x317202bc0571156 0x15c3fd40959806 0x80600d8ca880af)) (q (w 0xeae1b983710b99 0x180e12d82510b3d 0x2f3a432cc210431 0x33c2478c2a904b6) (w 0x30d435e4a41822a 0xbd451b85d10ba6 0x28de27e83150d6a 0x2f7451b82a310c9)))) (q (q (q (w 0x173410188671842 0x15c22a87fb0b96 0x29a44d68360946f 0x16642e982f511c2) (w 0x1b0412882870b3a 0x141c2e583150d6a 0x15c22a85cd09fa 0x23c255ec6230ff6)) (q (w 0x2af44328a37030e 0xc5435a85f10bda 0x173427e86c309d6 0x23c63fd805708aa) (w 0x23c451bc20117e5 0x28da478c7fb00ae 0x2f4a51bc7fb00ae 0x318c35d86490442))) (q (q (w 0x22540cd8cc500d6 0x17442cf83410a1a 0x1b1c36683150d6a 0x5fc4788a370c46) (w 0x11542e687fb0d8a 0x15c22a85cb00ae 0x2af602b85ca946f 0x174c559841918e9)) (q (w 0x66c55e859d0b32 0x23c451b88670c32 0x15c18a86b50d82 0x86230cc4550ff6) (w 0x64402b845510be 0x186645586190ff6 0x96442fc0e50551 0xc5435a861911e3))))))) (q (q (q (q (q (q (w 0x217a30cc7fb00ae 0x1ad43fd825900ae 0x2c41544a37862a 0x1b1255ec25905ea) (w 0x8a45e24bcf99d2 0x2f562c68c1097a7 0x1fec153818717ad 0x2f5e18a86b500ae)) (q (w 0x14a430b81cf0a3d 0x23dc2ed839708de 0x163418a85f10bce 0x1b1435f86b90806) (w 0x1b2436685d30d7a 0x1ad42e8886d0632 0x2f5c279856f062a 0x22ac0cd86c310da))) (q (q (w 0x1634311802d0d6e 0xaa436686c9003e 0xbdc2e882e7054e 0x15c18a86b50bda) (w 0x28dc30c86cb0ff6 0x94400c82a4839f 0x1ad40cc8865043e 0x22ac3fd8057062a)) (q (w 0xc2c64a86bc854b 0x1b2c520868f0ba6 0x1fec2e886c90c32 0x188c35b83150d6a) (w 0x1ba152ca37054a 0xbd426c82a3069a 0x30844328a57030e 0xc5435a85f10bda)))) (q (q (q (w 0x28dc45581cf0ff6 0x1b1c15286cc839f 0xa9630c86cb09da 0x1b1c152886d039d) (w 0x174430c86cb09da 0x1b220e7c3150d6a 0xc5435a85d1179e 0x73e0e78bd7048e)) (q (w 0x28cc3478493080d 0x174436486190d96 0x1ad436685d30d7a 0x32ea152c6c5062a) (w 0x66c4168219037a 0x1b0c30c854b054a 0x1fec2e88185039e 0xa9a152c3150d6a))) (q (q (w 0x22ac0cd886504a2 0x1fec02b83150d6a 0xe5c15286c6872f 0x1b2447681cf0d86) (w 0xc5435a86190ba2 0x96404a82a8839f 0x1ad40ed87fb00ae 0xa9a04ac1cf062a)) (q (w 0x254311819905de 0x22ac0ed87fb00ae 0x15e0e783150d6a 0xa9a04acc9b1299) (w 0x10c1e641cf8336 0x65c66d42a58076 0x1b1a1cbc2a9055a 0x1bb42e644038c66))))) (q (q (q (q (w 0x176a26cc5c908df 0x14a629185f90b1a 0x19ba30bc0eb16b1 0xf241e787e9007a) (w 0x1866222843f016a 0x219616382cb19a9 0x2b92476c47f0791 0x215430c4a338616)) (q (w 0x1a0424b834b06a2 0x17945d246198932 0x28de33b830b0be6 0x12041c7880f16c1) (w 0x19c404389750746 0x19140a98669146e 0x19f4254866b02ae 0x28ca240c68d0c32))) (q (q (w 0x120230cc5f30bca 0x163464944818962 0x28de64986769467 0x19da572c68b0b1a) (w 0x2b9454f86870c32 0x104c34481570c8a 0x125c1a5849b0cd2 0x257424c88550d1a)) (q (w 0x19ec255866b0d02 0x28da572c48d0902 0x2d6a51bc5c70b16 0x19cc51b86770616) (w 0x10fc221836d01d6 0xd2c42a868d15ca 0x125c24c866b0cd2 0x19ec4ae84ab0936)))) (q (q (q (w 0x120624686810902 0x164a51bc0e916e1 0x2432045938bee 0x2b963c8800f001a) (w 0x2d6e007800902d5 0x21425b8c31505c5 0x2f3e2a184b90b5e 0x2f5e2a385430f45)) (q (w 0x1a7a4efc9df0455 0xc544014bdd8202 0x304627e8a8e9007 0x1dfa614c0611171) (w 0x4245ee4c358972 0x31761be836e97bb 0xc8c2d7818b1235 0x326e2d787a69237))) (q (q (w 0x32a60c585af09ad 0x33c612685ad0529 0x33de38a81cb0e49 0x86a622c0051889) (w 0x4243474cfb83c2 0x12a435d4d03820e 0xc541044d05894e 0x342600680109a0f)) (q (w 0x3400780090c61 0x3c5e64d0b8f1a 0x72c0308d06979b 0xfbc2b04d078a86) (w 0xdb41ba87c09a1b 0xda41b887c086eb 0x344625583be9a1f 0x3ba689c31505c1)))))) (q (q (q (q (q (w 0x2c00282cf058e 0x152403388b89a2b 0x346611288b29a2f 0x15a68dc31b00ad) (w 0x4046894d1d864e 0x133426485c69a3f 0xec0188bac899b 0x24dc3e18754975b)) (q (w 0x1ecc2d087529a43 0x16845e3832a9a47 0x15242a187729a4b 0x18042ff87b69a4f) (w 0x22d446384f89a53 0x23f60bf88fc918f 0x9cc2ca822d0c75 0x16562b28c6484e7))) (q (q (w 0x63a1aec19d06b9 0x4e10382090026 0x32ea31dc5b50bb5 0x4a635c4e118d6) (w 0x86a009c6090c1e 0xe1c46b460f80fe 0x1b41c383cc9a57 0x34be11083909a5b)) (q (w 0x1722698c3150be9 0x8842d04d3389fa 0x14160c985049a6b 0x17ec69bc3150659) (w 0x23bc41f4d3985fe 0x7d44a648ef8bbe 0xff42af4d3b904e 0x34fe2fd832c9a7b)))) (q (q (q (w 0x34e2147c28f05c1 0x145c23a42e1856a 0x117c4704d418bbe 0x35160c382189a87) (w 0x33026a3c24d1a25 0xc5463b4d498606 0x352e00d8b1c98ef 0x12d26a6c6010661)) (q (w 0x141c5b34d4f825e 0x354e119883e9aa3 0x1542147c28f0659 0x89c1c84d558a76) (w 0x17ec18a8a809aaf 0x10b44d34d5985fe 0x10b6699894d0b9a 0x34fa4d3c0671905))) (q (q (w 0xa441034d5b85fe 0xd2a148c3150b42 0x157c4648d5d875a 0xb7e18a82de9abf) (w 0x358618181011a8d 0x256263cc31518f1 0x19c1064d6387a6 0x357e2158d5e9acb)) (q (w 0x2a526b3c4490969 0x2a562af85610a62 0xfd654a83f507f5 0xa9c6318c1f1691) (w 0x28021fdc19b16b2 0x2c426b4cc2304fa 0x7044fb4b1198c6 0x140c23485cc93ef))))) (q (q (q (q (w 0x9fc1534469859a 0xb04412427984f2 0x35ae17f8b70904b 0x31926b6ca810b99) (w 0x1946414d6f8322 0x1aa42c686ac9ae3 0x1ffc46087a29ae7 0x35d615a832c8fff)) (q (w 0x35de3d785410eed 0x139a6bcc2251229 0xac44824d7b869a 0x35fe1128c829afb) (w 0x31ca6c0c225106d 0x24a2639c5370a46 0xd40a14d8380fe 0x361e185869c9b0b))) (q (q (w 0x36260fe81f7104d 0x87a454c8a90be9 0x25f46994d8b810a 0x363629b878292fb) (w 0x363e2a085370ee9 0x364639184fd0e4d 0x180a6c9c5470ee1 0x26bc6c94d958862)) (q (w 0x9042b04d938bea 0x19ca120c3ef0a12 0x19da51fc907147e 0x1ee2483c9071282) (w 0x345ad4941933e 0x33606680fc933f 0x2f32490c5471241 0x8946b84b5b8f32)))) (q (q (q (w 0x152429e8774979b 0x29e60218a789ae3 0x194a6cbc169054d 0x1b126ccc74900ca) (w 0xdf46884d9b991a 0x1a9c18587b89b3b 0x1a9c08187829b3f 0x1acc6ba86ca9b43)) (q (w 0xb8c102883e9aeb 0x3192171c109040b 0xbfc1714da3832e 0x16a435542e38bea) (w 0x13f42e64da58d2a 0x240078d089b4f 0x1400381329a13 0x36ae08487149b53))) (q (q (w 0x365a683c2251a0d 0x24243d84d9782da 0x36be00283609b5b 0x191a6d8c5a50eed) (w 0x17ec1714db385fa 0x178c10242e38636 0x36d62c58c7e840b 0x36de13d819f02dd)) (q (w 0x36e63b985230ee9 0x36ee38d82b50ef1 0x36f657c82b519a1 0x1b0a6dfc319065d) (w 0x18e26e0c6cb0b4e 0x370e0068009001e 0x37162ae81fd1299 0x17d26e3c5991a65)))))))) (q (q (q (q (q (q (q (w 0x72c1724dc990fe 0x372e0f8899e85cb 0x3400785ad0c6d 0x1aca57ccaf90012) (w 0x373e3648dcd8b5a 0x37462d685ab0e45 0x326e6e88c9b0e51 0x246e3dd891b0e85)) (q (w 0x1ec26e9c37d1415 0x1e1a6eac7430396 0x16a438e4dd7991a 0x18ac3654dd98f0e) (w 0x18ae3a187bf0d56 0x376e39f81cb0f59 0x377639685a90f7d 0x29f606f8a7d173d))) (q (q (w 0x377e39980670d69 0x1d0a6f0c5ab0f45 0x1eda6f1c7150b52 0x1a0a6f2c7270b52) (w 0x370a6f3c6730b5e 0x196c6844dc38f2a 0x37a66dc877a9a13 0x37ae3a885ab0ead)) (q (w 0x25426f6c01912c9 0x37be15684470046 0x37c6150843d09d1 0x37ce3a281090f11) (w 0x280c42683a50abd 0x37de56f84449beb 0x37e639d85a70e85 0x5ba6fdc04d013d)))) (q (q (q (w 0x1e9a6fec0e501da 0x1ec26ffc5a50b4e 0x16ac3dd462b8c56 0x380e08b848a9c03) (w 0x198c702c5a50cc9 0x1ee463e87b49c0f 0xd645c08df69c13 0x1d140e587b29bef)) (q (w 0x2854695884c9c17 0x2b7c3f38c471436 0x133c1ac8b811366 0x133c6fb4d2b9976) (w 0x2a440118b7c9bef 0x368a706c4450fc6 0x38043d44da382f6 0x132426f4dff9bfe))) (q (q (w 0x382670487b69c03 0x1ed4707c5a50f6d 0x36c66d887789c23 0x1ed4709c5ab0f49) (w 0x1dc42d587769c2b 0x286c2138a689c2f 0xd642224e1986b2 0x38766f087ae9c37)) (q (w 0x3376006800919b9 0x253270fc3590fd9 0x26ac5b94e218a02 0x207e40f86c69c47) (w 0x31964f08ca318c9 0x1ed43d68ce11771 0x1e8c2c68a629773 0x298e3d287ab0f4e))))) (q (q (q (q (w 0x1382651c8f90d09 0x1e32712c197037a 0x23e43c14e278b4e 0x1dfc2d387869c53) (w 0x38b603e838a9c57 0xaba717c5a70f61 0x104c5164e318b0a 0x199403287789c67)) (q (w 0x33160438cc49c6b 0x3482659c0eb1965 0x36c51b4d218406 0x271e18a89c6946f) (w 0x2a222d1c4cd0b45 0x129c5354a898686 0x33261638cc894d7 0x1fc271bc317167d))) (q (q (w 0xc643ea47f18c02 0x22fe65288be9c73 0x3282552c3431549 0x13041cd4ca181d6) (w 0x32fe2118cbe8737 0x3542692c3151a49 0x17a41484d518682 0x35e618c8d788523)) (q (w 0x2f32490c3231241 0x15241044e3b8a92 0xcae18c832a9c7b 0x245271fc5f70b75) (w 0x60454a4915862e 0xfd60c083f4952b 0x23a24d7c4ab135d 0x169c2df48e98a86)))) (q (q (q (w 0x28064628a009c83 0x2ee26b4c8c51ad1 0x15c6ba4bb98b4e 0x33c618a8cf09aeb) (w 0x2a92721c4a71649 0x17fc6bc437186e2 0xb9618a82e4954b 0x357a48ac5ff1229)) (q (w 0x8fc1fa4d5f994a 0x26be19389ae87eb 0x5aa102c5f10409 0x1e926bcc0e701c2) (w 0x5b25dcc7b71772 0x30146364e4580fa 0x301607581490246 0x2d16516801d1689))) (q (q (w 0x37ba723c1f5133d 0x1eba624c2a91892 0x2c8c35e4def8a86 0x392e1148cb69c93) (w 0x1a5a726c1070d59 0x23e4727c7350926 0x1a8c083877e9ca3 0x395612c816c9ca7)) (q (w 0x1f143d285450ee9 0x1eac1818a628f8b 0x1ebc29f87a694c7 0x1ecc29f87aa9caf) (w 0x25604a88be9cb3 0x1cfa45fc5450ef5 0x160c1534e5b8c66 0x16443144e5d8336)))))) (q (q (q (q (q (w 0x2540db8b109cbf 0x14fc39d4e61929a 0x14fc3524e638e7a 0x14fc3c04e658d46) (w 0x2d5c1574e678efe 0x2d5e0cd821d183e 0x13e40cc807b18d9 0x32cc0198259055a)) (q (w 0x358c1e64e6981d6 0x1cec53186a29cd7 0x164424a85d894c7 0x35be0bd8d6e892b) (w 0x2dcc6fb81b71a55 0x39243474d2b9366 0x388a6fbc6b50d8a 0xd2a711c35907d6))) (q (q (w 0x392624b84991512 0x203430a8001031d 0x2ca2000c1650c16 0x6a400084bf0986) (w 0x2dc410681eb04da 0x60e5880305ca 0x93c29786270c3d 0x17740e3839f04ea)) (q (w 0x4ec09c80bf0bbe 0xc0c63b849316e2 0x5963d986a50d0a 0x608485430001) (w 0x1eaa0c7c5410ee1 0x105c55d41a9917e 0x7ae40286c4838f 0x3152029c0530765)))) (q (q (q (w 0x2f7435e426d8332 0x41c72142759a06 0x12fe0328802873f 0x19c297c3150001) (w 0x603380008c17 0xf2430ac34d0f99 0x189e0ea899e8c3f 0xf34402c0430435)) (q (w 0x2aee0c88c62917f 0x21a2594c25d10bd 0xb04644486981ca 0x39b618782f498ab) (w 0x39be12d895f12c9 0x39c612c80e50db5 0x3f2739c2f705e9 0x2ec5484e75818a))) (q (q (w 0x257c5454e77855e 0xac4720495f84b2 0x43431e4e798552 0x4745f74e7b8236) (w 0xcc42db85529cfb 0x206e40d83608b6f 0x203a73fc5d11bfd 0x38443d4e8180f6)) (q (w 0x46c08f863e9d07 0x10ce21981429d0b 0x10641a08423194d 0x1761f0805c994f) (w 0x3a1e3a8853f0ea5 0x190257fc06b15fd 0x1d4a744c6310a7e 0x3a2e3a88757169e))))) (q (q (q (q (w 0x203a653cca712a1 0x2aea746c6b710d6 0xe941dc4abb8476 0x283c1e4833f068e) (w 0x8ec0c882189d1f 0x27ce05d89f29d23 0x1e8a749c7e316f9 0x90c652418f831e)) (q (w 0x243c1e44e958302 0xc5468d872e9d2f 0x1d4c32586989d33 0x203274dc72f0eb6) (w 0x15143b94e9d83ca 0x1b120c7c18f0a7e 0x39f274fc6c30a7e 0x12e40d14e7d8242))) (q (q (w 0x34b61f78d2c9d43 0xcb43f2c7e51a25 0x2a4400c88fe9d47 0x1c00285cf0ba6) (w 0x3a9e0a981309d4b 0x3a92754c4551531 0x17945214ea58332 0x110a521c2270be6)) (q (w 0x3aae0768455090e 0x8c756cb1907a1 0x3ac617882af1d5f 0x1409881531b51) (w 0xbc41574da9800e 0x11140118da91d67 0x3aae75580ed08aa 0xd2c24c8c331565)))) (q (q (q (w 0x1114266840b06ae 0x1154754844319da 0x12ac3b6435781da 0x203c676cd050d7a) (w 0x1154222835b003a 0xd5e755835701da 0x2e725b4c5e516d1 0x2ed433a4b9d9136)) (q (w 0x2ed43464d058e86 0x26243554ea98f7e 0x2da43344eab8bca 0x34147558bb50c8a) (w 0x1c445da867096d3 0x247a5b4c93516d2 0x2e4c1e5491f8a46 0x32f45034d058702))) (q (q (w 0x21543ce878d0f2a 0xf7c6824eb58892 0x173c1ab80071d6a 0x3416076835b088a) (w 0x3ad60cc808511fd 0x1dba682c0051a0a 0x2a1275bc6c10956 0x21544e684450816)) (q (w 0x1b1c62a866a9d73 0x1dd448f877a9d77 0x3aee75d84ab0ee6 0x3af636184ab0ee1) (w 0x3aee01284571d75 0x3b475d8e0d1399 0x223475e83571162 0x3b40038d05191e))))))) (q (q (q (q (q (q (w 0x179440f4d058b9e 0x12ac3ba481f8bd6 0x6e43134e0d8d8e 0x3412313c21d043e) (w 0x48c4074d058ba6 0x1c0cc80811522 0x121c4074ebb81da 0x1c5488b93111e)) (q (w 0x34142e98ebb01da 0x120c4e84d058b9e 0x19ea75dc0ed1256 0x9275fc66b0956) (w 0x297440c82210fbe 0x17cc2f28a91032a 0xd5c2e788b1000e 0xd1461984571d7e))) (q (q (w 0x3adc0768eb90932 0x1a3a75ccd051d76 0x3ae2760c6cd1742 0x2f843464eb98ba6) (w 0x2f862f586890d0a 0x3b0e3a089190d51 0x23343a289190d59 0x24662f585e51d86)) (q (w 0x24641608be10d05 0x1c441128eaa9233 0x199a5f0c6650e86 0x1d143d9877b0882) (w 0xbfc18586968883 0x11062f98441132e 0x91c15482b113a6 0x43c2248be11232)))) (q (q (q (w 0x8c4078155088a 0x2a445c98025030e 0x3b41ab80070be6 0x3ae40ab8ebb0b9e) (w 0x43e2e98d051d4a 0x29341af84131669 0x82a087c10f033e 0x103454249199a42)) (q (w 0x2a1642a89cd088a 0x2cd63bf84a90d85 0x34163c484a90d99 0x320a75cc01b1705) (w 0x32243c14ebb9bb6 0xab4158881f0952 0x11241ab810f115e 0xcfc134835b088a))) (q (q (w 0x3ae401280ed150a 0x1114495810f166a 0x2e0a75cc0ed06b6 0x24ac2228eb9010a) (w 0x24ac20c80ed06b6 0x43c6768b6b000e 0x12a43be492b81da 0x43c4958b6b8d82)) (q (w 0x203c2e88da89257 0x3b0e08780831d73 0x28b600d8e311459 0x36a60878da9101d) (w 0x38c63c188210f11 0x129c3bd88210ee9 0x129c3b84ec59c62 0x23ac7624ec78efe))))) (q (q (q (q (w 0x11144ae84490036 0x3b475c801d13de 0x3b1c4958357109e 0x3ae64958ec3021e) (w 0x36a25a3c007168d 0x3b0e07680071726 0x30144ae88eb0661 0x17cc2f2880f02aa)) (q (w 0x2d1c1ab884f000e 0x9449a810f01da 0x23ae4958ec302ae 0x225a2c0071689) (w 0x23f412882ed042e 0x36a447584f91806 0x3ae45a2880f02aa 0x43c1ab8007000a))) (q (q (w 0x36a2475c92b01da 0x20c5a38eb98ba2 0x43c49588eb0fde 0x129c3ba48eb81da) (w 0xd6c747492b8f06 0x3b1625386589d87 0x3b0c6768a2d1d71 0xd5c0768a8507e2)) (q (w 0x27421abc8eb021e 0x141a387ef071e 0x24b42538baa945b 0x2eae6028eb2950b) (w 0x2d14676880f1b52 0x1c5168357168e 0xd5e47580ed021e 0x113420c858109d1)))) (q (q (q (w 0x67c5268a9906be 0x43e003810f06ae 0x2d7a1abc1211381 0x12ac36f48eb810e) (w 0x12ac3bd4a2d8c46 0x12a43714da98d9a 0x12a43634eb38c46 0x12a43584eb98f06)) (q (w 0x4bc1e446b18e06 0x3b1e226843b1d87 0x1cd2764c03d079d 0x34146fb84a9173a) (w 0x12a43354df7844e 0x8846314ecb8cfa 0x103421e8ec29d9b 0x92761c43d1d92))) (q (q (w 0x4bc7614df79bee 0x204c42a4ec3881a 0x1b40af4ecf8876 0x1ac2769cced1da3) (w 0x1624151821f1bee 0x3b4c09684a50862 0x10fc25a835115ea 0x174406f82a51d9e)) (q (w 0x3947598b6b1d86 0x37de0758ced021e 0x276a2cdc2550b35 0x75c4cf4ecf8b2e) (w 0x1f0c631821b0322 0x2dac0128bb50442 0xf142cd8ecf115e 0xf7c0978855087e)))))) (q (q (q (q (q (w 0x3b0c6fb83ed07ca 0x3ae45b58ecb04f6 0x3ac06f8ced1d66 0x166e2e7810f01ca) (w 0xf7c097840d1291 0x115422688108f87 0x2b0c408cb290b12 0x2ba25dac25d082e)) (q (w 0x16141a586db0706 0x12a440f4ae9881a 0x3b2c01282c11c62 0x112422a8457115e) (w 0x2ed47598ae90886 0x2cd45b587c304f6 0x173c2cd894b021e 0x2ba67558742903f))) (q (q (w 0x1a843c884f50f41 0x943e1877d0f2a 0x1f4407810b135a 0x207c13d8bb50da2) (w 0x207e2e7859b021e 0xcb44998db30ca1 0x23f464387f89b67 0xfc10d824502fe)) (q (w 0x55c4388c2b02aa 0x15e436d82a900f6 0x105c36885d10b0a 0x207c3f78ced12a2) (w 0x166e08785cf0b36 0x100e36184030d91 0x365a3fcc91f0049 0x5cc0bb80df05b6)))) (q (q (q (w 0x2ff44a4481f821e 0x18cc3ce491f9296 0x1e125fec7990f42 0x2cd431984030952) (w 0x12a436244039d72 0x206c2224df78f02 0x1e84203879c9037 0x38c63ca87990f22)) (q (w 0x148c2f28cbd0bb1 0x11542664eab8f42 0x3b4e25587769d87 0x3b5636284ab0ee5) (w 0x2752769ced30d91 0x3b665598ed78816 0x2ae261cc4ed1871 0x12a43644edb88a6))) (q (q (w 0x11243194edd8f0a 0x12e41c0861e9dbf 0x1ecc3d087bd10aa 0x1b4405b8e788c3f) (w 0xf2421b848b0072 0x21541c083cd1d8e 0x39e6224810f0bca 0x39e4319c6330f31)) (q (w 0x187e27684490c3e 0x1f6e2f28cbd0fb5 0x1134224861f025e 0x18fc05b87f68c3f) (w 0xd3421b848b0072 0xe041e68ec70792 0x1eec09788550972 0x17bc30f879d0f62))))) (q (q (q (q (w 0x187e226810f0bd6 0x112430f8bfd12d9 0x1fd4154461f88a6 0xf1c01c86d1016e) (w 0xf341e48ec7086e 0x17ac2f288550702 0x25b40978449021e 0x187c3ca87b719c2)) (q (w 0x298a30fc453089a 0xf1c01c86d10226 0xf341e48ec7086e 0x43c2f288550702) (w 0x4bc2cd878d0ba6 0x187c3d4878d12da 0x187e2cd844d08a6 0x1f323fac21b155d))) (q (q (w 0x179461b87bd0972 0x8a43fa47cd89da 0x154c3fac5e50442 0x179427687cd0cbe) (w 0x17bc26947cd8bde 0x17942ed44d38bd6 0x1fdc293833c8fef 0xc0c25c84d309e6)) (q (w 0x33843dc87b50e7e 0x1a9c3b287930f5a 0x207c08b803f0f9a 0xd341e083c50916) (w 0x106c2058443087e 0x174c235859b0bd6 0x12d41f683d310d2 0x23943d0433d8c3e)))) (q (q (q (w 0x4ba269c7950f22 0x12d41e984d3067a 0x38c41a5433d8c3e 0x125c23d843f06a2) (w 0x39aa279c48d0932 0x122c1e2803f0fea 0x4bc1c3840b087e 0x1edc3d8863f0cca)) (q (w 0xcf41f6879d0f7e 0x166c08784f3096a 0x298a19ec61f10d2 0x4bc205848b022e) (w 0x1e342e985e5096a 0x11941a544f3870e 0x13cc24c849708f6 0xcf43d4878d0c62))) (q (q (w 0x166c087861f10d2 0x123476f89ca867b 0x22c427684070a46 0x383476a8ed31b52) (w 0x17bc2f2833d1d7a 0x2d54008433d8b36 0x464422863908cb 0x122c012815f022e)) (q (w 0x110c21f80df0782 0x13341f6812f0816 0x43c22a89dd10d2 0x632293c33d08d6) (w 0x11ec22a843f099a 0xcf42cd8527092e 0x149e23d8c60831b 0xd041b88979096a))))))))) (q (q (q (q (q (q (q (q (w 0x63475b84551db2 0xaa20c6c59b067a 0x10e420c80bb12f6 0x3aca19ec44d0892) (w 0x43c409844701ca 0x2154097861519da 0xcf42268b6b19da 0x2cd476e8df70972)) (q (w 0x88410d8934867b 0x37da30fc3310c2b 0x12d41e98d05186e 0x13b42cd85e5067a) (w 0xcf60c68b351d72 0x123468284071bed 0x166c76e8eb9067a 0x166c2ea433d831a))) (q (q (w 0x4540224793831a 0x340af81d900a2 0x148c4c984eb1556 0xf1475987931bee) (w 0xfb407280df0782 0x2774221843f07a6 0x2acc21884270b3a 0x22bc22a89db1a0a)) (q (w 0x3ae45b58edb067a 0x17940c68b3519da 0xb6a0c6c59b021e 0x5b46cb82af01b2) (w 0x3660bb817302d2 0x1f8c43484af078d 0xd5c43d814f0da2 0x63408780eb1cfa)))) (q (q (q (w 0x3a042e98b7c867b 0x39f44a8841501b2 0x166c087833d01d6 0x33bc0124357831a) (w 0x102c54683608f27 0x11544a884cd088a 0x43c1ab833d01d6 0x2da219ec18d0b36)) (q (w 0x265a1abc18d00ee 0x54c1ab47cd913a 0x203c7418e7102aa 0xd5e0c68025021e) (w 0x64447e824519f5 0xabc22b808702ae 0x2dc54384430db6 0x1b441ab811b0172))) (q (q (w 0xd5e0c680eb021e 0x110c49d84271565 0x3ac1ab8455099a 0x166c19e8edb031a) (w 0x1f463685d486af 0x6342cd810f06ae 0x17946d94357867a 0x2e3c55947f58be6)) (q (w 0x1fd2409c45518a6 0x204c16d827f05ea 0x8540aa8153004a 0x55c158880f0322) (w 0x1f8c4f980b9055e 0x2544653840f0176 0xd5c3f7892b01d6 0x43c2cd818d067a))))) (q (q (q (q (w 0x1b9c2648ac4831b 0x289c26486ea867b 0xee42cdc3ad06af 0x3982373ce8f06a2) (w 0x2dc36d82af0426 0x14c41e380390da2 0xf3476383b9086e 0xcf41a3849908da)) (q (w 0x43c22a845306ae 0xf1e2e9818d07d6 0x289c06484c90695 0x1bae24c849708fe) (w 0x6341f583c7125e 0x204e0a1815e878f 0xc4406589ad00da 0x174412e82551d66))) (q (q (w 0x16345dd40cb821e 0x341412380cb1dba 0x64410980948197 0x3b1c06586db055e) (w 0xe941d88df7079a 0x22bc1dc8531075a 0x115c226845310aa 0x2cd40c683eb08aa)) (q (w 0x32e1e3810f16d6 0x34188c23f1bf5 0x57c75983ad80da 0x39406f8017058e) (w 0x109421884430b96 0x2bd42848a0f094a 0x43c49789a30a0e 0x29f240fcb6b07d6)))) (q (q (q (w 0x264014815f059a 0x2ac44f583cd0abe 0x141c57a881f068a 0xfac37389a30a12) (w 0x24bc1e3810f16d6 0x2962065c18d0196 0x132c2ad481f8582 0x2ed42ea48e58992)) (q (w 0x1b6c03e816d1ce2 0xe9413d8975079a 0x43c22a88550772 0x252c1f588e5078e) (w 0xf1e0c680cb01d6 0xf3436d87e31c89 0x24bc221897712ea 0x3ac4a588e5078e))) (q (q (w 0x63408783eb0196 0xf1e0728b528197 0x11237ac4010de9 0x2a44730820f0426) (w 0xe1462f843916fa 0xbfc255873292f7 0x17cc16089971d82 0x25ec08b80251b52)) (q (w 0x3adc42a88b1031a 0x3afc08783c7145a 0x32c67685cf08ae 0xee429883b10ba6) (w 0x277425a845310aa 0x32c6768eb7031a 0x2b605682aa92f7 0x272e23d8c611345)))))) (q (q (q (q (q (w 0x33b44bd849910aa 0x25ee065818d1d6e 0x1b4403d85d31725 0x39f41e38413101e) (w 0x43c4bd80eb12a2 0x129c3bd44138196 0x260c3994a638f12 0x398253ec76d0d3a)) (q (w 0x17542c286db120a 0x3ac4a885f30bca 0x115c4ae82c1021e 0xee42988025109e) (w 0x25ec4ee87ef10aa 0x104c0c684b508a6 0x8547394a878196 0x39c45458259132e))) (q (q (w 0x2a1c636806f0292 0x10dc4ae80250582 0x277425a884f08ae 0x25ec07589510be6) (w 0x2a1e0658413021e 0x11140a98c0f06c1 0x114c5908854951b 0x1fbc5438a8d08aa)) (q (w 0x43c4bd80eb0826 0x3b5a209c0cb031a 0x3adc67688e110aa 0x104c1f883f70196) (w 0x12cc222497b831a 0xfdc1b0897b01d6 0x43c0c680cb0826 0xe1c4d6848a8197)))) (q (q (q (w 0x104e7008ade831b 0x2b6c599816f16e5 0x37f44fe497b86b2 0x27ca4fec18502de) (w 0x384223824311fa 0x37d404c81691c46 0x1f9c5b989b90336 0x114c42a838113fa)) (q (w 0xf44bd845508ae 0x2e044268359079e 0x27f606584cf021e 0x2a1e39984ab0d69) (w 0xb042e9899705fe 0x22c42f98da9004a 0x27f425a84571d7e 0x2b7e23d843e951b))) (q (q (w 0x21541a58b2186aa 0x3adc5468499092e 0x3362546c9fd0196 0xf404686171856) (w 0x61420984370916 0x55c25a85cf0ba6 0x27f45468e7d101e 0x110a5a9c10f0196)) (q (w 0x3ac5a984af08f6 0x1f0454d447b951a 0x125c1a583550a06 0x115426689dd0932) (w 0x195a23dc0cb08f6 0x36e453e4a8d9d8a 0x2d4e5aa873494fb 0x2a3253eca7d094e))))) (q (q (q (q (w 0x257401282c11266 0x24ac25a845702ae 0x11ec4ee884f19da 0x2fa41574b6993fa) (w 0x29f25dac80f16fb 0x2df2495c92b0bca 0x1064407800b0176 0x12bc221847d084a)) (q (w 0x3ac065810f02ae 0x2da44fe847b19da 0x298c2e8892a94fb 0x54c0ab8a8d004a) (w 0x27f423d8ced14fa 0x1a74253869e88f7 0x298c53ec8d1094f 0x17cc427895d0582))) (q (q (w 0x5540a989dd13fa 0x8946df4b69804a 0x1d1433387131136 0x23a43384b7d8bca) (w 0x25c416086750d0a 0x137c2758be10be6 0x1ec5488437030e 0x2774075800b18be)) (q (w 0x11240aa815302ae 0x239401284b510aa 0x32c2e781850ba6 0x39f4407805f08f6) (w 0x321a474c10f16d2 0x66c30b82af04ee 0x203c4dc88e9011a 0x2da42e78e7d030a)))) (q (q (q (w 0x27f40878157096a 0x23a623d80cb01d6 0xc2c4278a8518fd 0x12bc2538025153a) (w 0x27f4531848d02a6 0x11ec47288e91c92 0x137415749718196 0x2a1622184450b0a)) (q (w 0x23a44b889a3095e 0x11ec06588e501d6 0x25c6412802491d3 0x115c75f85d3150e) (w 0x22c467684b51b52 0x392447489fd13ba 0x11ec47288e919da 0x57a23dc0cb13fa))) (q (q (w 0x102c22180df07fa 0xfc442a83f70696 0x11ec1f58ced1d6e 0x195c255864891d3) (w 0x223463388f293fb 0x122c01e8043112a 0x45c5438ed5004a 0x102c06588e90ba6)) (q (w 0x125c42a8869145a 0xfc475b83f70696 0xff44fe8ced021e 0x172a08bc47b07d6) (w 0x2d5401248e98af6 0x45c70689fd16d3 0x33b42e98a871b52 0x66c576888c9777))))))) (q (q (q (q (q (q (w 0x383406585f30bca 0x89c6404be1822e 0x138463184eb111a 0x27401282ff17c2) (w 0x38341e980cb0bde 0x28b42e98a87022e 0x33b423d84b310d2 0x6146d48bbb021e)) (q (w 0x4ba04ecced0b9e 0x115450d888d8816 0x45c23d81851a56 0x27406584cf1702) (w 0x34ac6f885ca945b 0x386422281851436 0x2e041ac8a2d10aa 0xf7c0658117099e))) (q (q (w 0x286a08bc47b013a 0x4bc42a8a2d881a 0x32c5ddc4cf1702 0x45c23d809d07be) (w 0x45e74a8c32813b 0x1a1432f8ba70e15 0x1c3449a8ae912b2 0x13745be85a3022e)) (q (w 0x3a042e98a91032e 0x111422186d10816 0x54c0aa802510d2 0x17c04d84b30962) (w 0xf4c0878e7d101e 0x32c04e80eb08f6 0x27ec4e4884e822f 0x129c4ae8025084e)))) (q (q (q (w 0x21540a981550886 0x11ec2f983f111c2 0x1fbc065809d01d6 0x11ea386c11714c6) (w 0x2ec5da49c98966 0x313c20c800b0172 0x11ec087870d02ae 0x3ac08b89c90886)) (q (w 0x253a087c0cb013a 0x43c1ef8b8106b2 0x11ec06584cf01d6 0x27dc6d1410f813a) (w 0x1c362e7810e822f 0x2a3401288e11255 0x110c0a98157081a 0x1fbc4e48a6301d6))) (q (q (w 0x174404e870d08f6 0x2e043e1470d821e 0x11ec267870d01d6 0x276065809d021e) (w 0x27435984ab0e35 0x16344868ebe8197 0x12d4458844908ae 0x36a42f585e513ba)) (q (w 0x2c41c6410f8196 0x20d4458438d8016 0x9444d8b27056a 0xe34077815901ea) (w 0x30cc20589cd0886 0x32c75b809d0966 0x238442a8ed707e2 0x32e75b83f707e2))))) (q (q (q (q (w 0x2c41c683a10915 0x102c04e8443182a 0x2d544fe8c1d02ba 0x36a475b84b3004a) (w 0x2a1c08780cb1c1a 0x2152065ced30ba6 0x25c4339410f8702 0x241c2de447b813a)) (q (w 0x17ac2f2858d08f6 0x12ae0698cf088f7 0x1cac365868b120e 0x58223dc09d08f6) (w 0x2dc424a85bf0392 0x44c12486a90606 0x1eec31b82b7075e 0x1d9c37787af0e52))) (q (q (w 0x11ec3d386890d92 0x3fc04e85eb0bca 0x1d0c48388cc8493 0x179412487150e82) (w 0x9262e9809d0bd6 0x1efc346824d075d 0x1ef43a286cd0e5a 0x2740c6848b0492)) (q (w 0x10dc06589d10ba6 0xee41ab85210726 0x2394087884d0792 0x115c22a84490196) (w 0xbfc3fb418d88a6 0x57a124c521004a 0x21541d9813d0126 0x115c08783cd0916)))) (q (q (q (w 0x1e3431987948127 0x11242c682490126 0x614065818d1a56 0x3264388413d88aa) (w 0x5e40fd8b7b034a 0x273c1e48533069a 0x1ea43d8810f0126 0x27409e872b0f3a)) (q (w 0x32c0c68d2b0ba6 0x1eea049c455030a 0x1a246658729138a 0x2742f585e50f6a) (w 0x4f622b84550892 0x24c39d8e5b0e85 0x34ac09e84490ba6 0x63422a81850196))) (q (q (w 0x1efc492868c8127 0x24c3a286cd0e5a 0x2742f585f3027a 0x63469584570ba6) (w 0x24e22a81850196 0x32c04984831591 0x4f615a80248127 0x1e343ca87db0f39)) (q (w 0x11542268d2b025e 0x24c1f58449030a 0xad44bf40938196 0x1cb42768c80831b) (w 0x4a4279818d0e4e 0x2abc0ac80251a42 0x122c0588b4b182a 0x110c21f83c50782)))))) (q (q (q (q (q (w 0x17bc2f2840b139a 0xf4c49785d3013a 0x24c06584b507da 0x4bc269878c8253) (w 0x34ac25a83d30252 0x32c049892f030a 0x1d0c5b486648253 0x174c09487b70f7e)) (q (w 0x32c25a83ed125e 0x39ac39f41298126 0x34845ce87450e7a 0x30545578159004a) (w 0xf0424580b11696 0x286c221843f078a 0x1334097840b139a 0x174c04e85e50252))) (q (q (w 0x32c25a83ed125e 0x2b842af40938126 0x2dcc70f8a03074a 0x12a438e40cb909a) (w 0x3b2a094c09d0d66 0x24bc2248457121a 0x4a467685eb0bca 0x24c76e88af0b1a)) (q (w 0x34ac6b38402831b 0x24c4578ced031a 0x235459a418d830a 0xfac75c8d2b0a46) (w 0x37dc0c2818d07a6 0x22bc67685ef0bca 0x12a435a418d8126 0x63468242498e6a)))) (q (q (q (w 0x4f4094418d8126 0x7c07a80ee827b 0x2b6c5b984450b96 0x33b404e83591c32) (w 0x189c358435788aa 0x4a45b581870316 0x17341588b6d0baa 0x3441e2899309d6)) (q (w 0x109c2ce8949087e 0x148c1ab8b351276 0x4a42f28df7030a 0xf7c1e983711a0a) (w 0x2dac22a812f1d72 0x11544ee892f19da 0x24e0498ced031a 0x32e0c280cb1a55))) (q (q (w 0x3b2a0c6c5cf0125 0x2774457845712e2 0x24c68285d10492 0x24e459a4249831a) (w 0x280c1c1897a86af 0x92425a43af909a 0x148c46a88ae8493 0x286c6828b351d9e)) (q (w 0x4bc75c8855081a 0xf4c1f583e507be 0x17bc2f28df70492 0x24c0c68b6b19da) (w 0x213415b83568127 0x2a242038e0c831b 0x36a476a8093091a 0x21546308a268493))))) (q (q (q (q (w 0x1bd404984991d6e 0x163424684071c1a 0x3b5475e80931b52 0x3adc24b834b0492) (w 0x149a124c0930932 0x22c44bc83578a06 0x125c1a58ed30492 0x24c24c8eb710aa)) (q (w 0xece4728c7a8493 0xd2a201ceab0f21 0x11ee22a84530f3a 0x1cb434a8a430df1) (w 0xd2a241c09d0e4e 0x38c442a44958e12 0x11540498499091a 0x100a1d9c0930766))) (q (q (w 0x1254201c795099a 0x125c24c848d0dd6 0x92604982490766 0x9221d9cb410e89) (w 0x12b456f42498b9e 0x125c24c834b06d2 0x12561248eb70126 0x12b424684031095)) (q (w 0x924049849507d6 0x11fc56042498b9e 0x11e41e544038a16 0x21341d18a02892b) (w 0xfac256c6e70953 0x9245b58ced0126 0x134c2038eb889a7 0x3b74457848d1bee)))) (q (q (q (w 0x101e12480931a0a 0x13ce2f585e50b75 0x634240450b89da 0x33b42248457157e) (w 0x134c75c88af0252 0x636124809316d6 0x9246fb87f90d61 0x110c5a485888a4f)) (q (w 0x149c5b08eb3082e 0x13cc2c5827b013a 0xebc59a84ed027a 0x134c75c8ced080e) (w 0x1fa412488af1a0a 0x2b4c1248ced031a 0x24c258824919da 0x17ac2f78850827b))) (q (q (w 0x39d20c6c2490252 0xa40af80d7059e 0x3acc2af800f047a 0x2744568b610a6a) (w 0x1fa45b58af50126 0x92409e845519da 0x14240c684078d62 0x37dc59a8edd0972)) (q (w 0x2dac54d8b1d09d6 0x11543f483af0126 0x2741248ced027a 0x134e675893a831b) (w 0xebc0498b6b031a 0x33b409e84550fd2 0x17bc5c3418d8492 0x11b41a684070bd6)))))))) (q (q (q (q (q (q (q (w 0x142459a81290746 0x2dac4d18b1d09d6 0x11543f483af0126 0x2741248ced027a) (w 0x10342188acc8253 0x4f422a8093013a 0x24ec29189d6880f 0x101c1a581291d72)) (q (w 0x1fa41d7827b031a 0x1154676848d0bca 0x24c5b58d05027a 0x303a094c2491bee) (w 0x1fa4077418d82b2 0x2ae4573894b031a 0x33b4049809d0252 0x4a6124813d08aa))) (q (q (w 0x10942188a1b1275 0xfac1f2812f031b 0x2dac09e84550252 0x24e049824919da) (w 0x2114094c8250cdd 0x47409088810dae 0x24c012848b0ba6 0x250c0ba413d88d6)) (q (w 0x157c04685010486 0x4f41d28385158a 0x115c04e8b65086e 0x21540c2809302ae) (w 0x19cc1608a448493 0xe1604e85f30e56 0x2e540748957088d 0x614049824906be)))) (q (q (q (w 0x101e47987148493 0x27441e87250c9e 0x17c049802502ae 0x149e3e687a889e7) (w 0x54c48d818b0881 0x1106049802502ae 0x11042f5c9d30e21 0x13cc220c9070a4e)) (q (w 0x10e4243814f0ba6 0x115c2f9813d082a 0x149e049802502a6 0x1c9437c882b0e29) (w 0x110404e872d0d2a 0x54c2f980ff0246 0x1be2319c093004a 0x274392864f080e))) (q (q (w 0x101e049802502ae 0x53c02f85d30882 0xcf429380e90c66 0x54c22b85f30492) (w 0x23fa124c093004a 0x4842438b5f111e 0x1106049814f1286 0x24c07484390279)) (q (w 0x4a431f448788ae 0x4f420a883b0dae 0x121c220808100f6 0x80c049802508ae) (w 0x88448383308253 0x4a41d2855f070a 0x17cc2f282490ba6 0x4a642a802508ae))))) (q (q (q (q (w 0x9263518ba10f55 0xb643338ba10c8d 0x940ab81530be6 0xb6433243858126) (w 0x24c0128157070a 0x4a21c2c5eb05b3 0x2d5438a412991ca 0x1106393872d0c9e)) (q (w 0x54c2f98d9f132d 0x1fd4243c093004a 0x24c012815702a6 0x1d0c5aa87b68a4f) (w 0x241c29387bf0cca 0x115c04e85d30882 0x149e049802502ae 0x1c52243c939090d))) (q (q (w 0x1c9432786f9097e 0x4a429345eb8e36 0x2e8453141298b9e 0x129c42780250be6) (w 0x2744a9890702a6 0x4a6094809308ae 0x149e2f988d114c5 0x191a094c4af0251)) (q (w 0x12d2319c6a71266 0x32f463f46b18252 0x1e8435085cf0616 0x126424b849b0696) (w 0x9435886e7891a 0x17cc57a8a7c8d63 0x213c04e8953056a 0x1fbc0948a63004a)))) (q (q (q (w 0x17c40141298d62 0x1a5427a87268d63 0x12b44ba8a2e8dd7 0x17cc2f283470746) (w 0x55451f81570252 0x1c9237ac09d0126 0x91c5a1871d0dd6 0x12b4221858901a2)) (q (w 0x9ec1a484250862 0x120437a8a03094a 0x2740a98155095e 0x199a375c1290126) (w 0xad404981571266 0x12b43dc809d0e5a 0x9409486eb0f42 0x55451f88d08dd7))) (q (q (w 0x1bd6049809d0be6 0x2bcc3db87930d55 0x1e743df87b1095a 0x1bae24681290dd6) (w 0x101c37a8aa50c8d 0x25d41e6826900be 0x17cc52283a50ba2 0x9451f815702a6)) (q (w 0x215404e84570126 0x101e09486eb096a 0x1c260a585811351 0x1c361ac8e1f0826) (w 0x1a8a3c9c6f50049 0x1c343c986a71042 0x28fc0a9844d0892 0x27422b8093004a)))))) (q (q (q (q (q (w 0x1bac25a8129080e 0x25d459e8712880f 0x942f98a45074a 0x1a3404e872d10aa) (w 0x55c33384b508ae 0x24cc3dc470d8126 0x101c333870d0f9b 0x9451f81570252)) (q (w 0x1bac25a84570126 0x13d45c64407813a 0x1df43c887a10d42 0x1efc37a86aa8dd7) (w 0x54c37584070e1b 0x1e12203c093004a 0x163467087af09ea 0x142c35147db9ae6))) (q (q (w 0x1f6c63f830b1b3e 0x142c3e686668a17 0x61424684ad1a56 0x9451f815702a6) (w 0x12b604e809302aa 0xcf44ba82d913a5 0x28fc0a981290be6 0x2740498155004a)) (q (w 0x11340658249090e 0x28fc25684b50892 0x17cc0a98155004a 0x101c0948093013a) (w 0x54c3c986aa8197 0x32e06587bf0126 0x24c0a986eb0049 0x46c5a540cb8196)))) (q (q (q (w 0xd6c21d8b5f10f6 0x2740438b1716c2 0x298401242498126 0x5540ab86810cb6) (w 0x1bd43dc42d98126 0x38c56544078d4e 0x142a256c093090f 0x1a9c3dc87830926)) (q (w 0x199c64986468a17 0x38c48f46eb928a 0x1b9c01247938126 0x4f2373c0cb096a) (w 0x115c1e489cf086e 0x32c094810f12da 0x15843ca40cb8dce 0x5f412482d90486))) (q (q (w 0x131c26489b30302 0x32c3ce809302ae 0x32ea065c1290dce 0x303a094c16902e6) (w 0x114c04984b502a6 0x114c590413d8196 0xb665a0873e8493 0x554373ca3f1265)) (q (w 0x19923e6c09d0126 0xb643e687db8dd6 0x174c4e584410c66 0x55c0a983430b9e) (w 0x123404e8025147e 0x92404981550902 0x32c09e8453096a 0xde40dd80268493))))) (q (q (q (q (w 0x173c09e41bb8ac2 0x11e623c84b48c67 0x940a98a611b3d 0x54c18586470126) (w 0x1f36049802502ae 0x1fbe3dc82331d51 0xd0c4d1836d11d9 0x4f609e82490196)) (q (w 0x17cc2f287cd0659 0x24c0aa8025147e 0x54c37587ef013a 0x24c0aa802502ae) (w 0x1234240813d0e1a 0x24c012815502a6 0x2c5c1c2413d8c66 0x17cc09e84b506d6))) (q (q (w 0x28fc0a982490196 0x2740498155004a 0x4f618587f68197 0x2cfa124ca3f0661) (w 0x257453189530616 0x2742f985e5094e 0x24c012815502a6 0xe165bb87c086d7)) (q (w 0xdaa319cdb50b8d 0x9842c446eb8b9e 0x9862cb840d0b96 0x1f42798b3d0021) (w 0x2ac44ba83cd04d2 0x55c04e8261094a 0x12040a98c0f004a 0x9ec256809302aa)))) (q (q (q (w 0x32c37587e9075e 0x921d7c5d1095e 0xd6c53344ad92fe 0xebc4ee44f38126) (w 0x148c5bf43af8196 0xac415987250e4e 0x9404e85ef095a 0x5f416988c4895b)) (q (w 0x173c1d745ef8306 0x54c29384a6875f 0x120404e89530566 0x129e049802502aa) (w 0x17bc54d83571301 0x24c0aa84af094e 0x2efc3934357813a 0x32a253c71b0c9e))) (q (q (w 0x32c4ee83af06ae 0x2d84558838e86af 0x32c049809d12ea 0x1bae5d880248a4f) (w 0x17943238e390d25 0x199c71c87128e1b 0x54c2f2870d0dd6 0x1bae049802502ae)) (q (w 0x1cb434a858b11b5 0x1bac15882b30b96 0x940a985e50a4e 0x5541ab8481091a) (w 0x12bc04e80cb0126 0x125624a843e8903 0x2a6c4c085030805 0x17bc52784af075e))))))) (q (q (q (w 0x125c04e809302aa 0x32c1ab84810932 0x1cfc677874486af 0x27721d7c6970e7a) (w 0x31ba065c0cb06ae 0x13f427083578366 0x55404944039822 0x149e2068a088903)) (q (w 0x1732375c455146a 0x27d427e859d05a6 0x10c42c4470d93f6 0x142c3db47cd884a) (w 0x142e065836b07d6 0x28fc28587d70fb5 0xfb404e85f30bca 0x1f6e07880cb06d6))) (q (q (w 0x1fbe06583df1775 0x101e0498153080d 0x1b9e04e80f10dcd 0x54c2e887f5080d) (w 0xdac1f683eb0126 0x2740788a3f0196 0x28fc3eb4407804a 0x1f0c06d86450d0e)) (w 0x24c04e85f30bca 0x1fd606583ed07d6 0x24c3fa81550d01 0x101e1b58407004a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909093241120251830303),(1,2089335797133173826439968242941962),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1226679837741495606097674426274549346397913122),(11,109413823348873),(18,778304),(25,12416442431),(41,71334740861516989502693515),(42,4612194985665601798224),(43,10603716638),(46,72845492303143909704466573),(52,824246152782291087),(55,108864201736338),(57,932325396946477086),(73,1294431),(74,9150670554525783654568),(78,1499231),(86,64079857665644473118539925),(95,3394610770115943407635),(100,132505044336841),(101,1704031),(102,4381525416582647045594305558364296),(108,9150409306712719835270),(110,12416393279),(135,1026941126128033995),(139,8929264587446643253417),(140,707150362641645626),(148,74962256293718157952106630),(149,8043492070650799120522),(150,66800715536541482602315915),(151,125358554357967),(158,4612208495364166656029),(159,12483674175),(176,2454431560583041301546289728946210),(178,1739665038434436940209650705635266397326270490),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,1982691),(196,5755960647487972663352),(198,616566683526006966541002334408),(199,15436726383),(208,819750800968704134),(209,4612231018861204095058),(210,1035927981128999046),(211,1035927981531652230),(212,126457662636143),(221,4888635183947949998675866315522182),(223,1121528813870252208),(227,1094501716937072787),(231,1040432681274720431),(232,10994736874783114616842),(233,10994736881380184383498),(238,102266259734699),(239,95669055742090),(240,102266125508746),(245,56221470790647125033336846),(255,8744666513181148037259),(256,101167351849095),(258,4095469951328608182298),(267,833262149740863630),(277,95663820357678),(278,123616834470152191827386402),(280,819750800968704143),(288,1121528812259319953),(292,74960116115567355575648304),(295,11289920813158069854226),(304,616567590146562181568828719250),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(308,133604085973038),(310,8080498159235068321947),(313,19940793260981850140194676532354359330),(314,981871590654828571),(316,103916131229862),(317,1884387),(327,316948617998546871340570697754),(328,309520977762821076142776508458),(338,114363102224523),(353,2434136757675242939008448914014232),(363,136351858475160),(364,594267438040093162421562351641),(367,32989308665898),(368,563016478237351991),(369,309520676601421449447009017887),(370,3948013091778883608607),(373,109412078534791),(384,972864941022429319),(392,72845455256518530608226440),(394,516155),(398,4058770143805837008938),(399,62266173752288553118916752),(400,102266796490815),(405,4722659249834531618863),(414,9150670554527931392200),(427,136905372278951),(430,1040455772629491847),(437,14631419999),(439,414381198463688735),(440,136905439715529),(442,133606300934345),(443,62568737280116233275170955),(447,12175328513094859710474),(450,73450766964291902237212876),(453,1040456872140914830),(454,66499000698578074529357971),(456,68723839295536),(459,69823878640316744065187990),(461,297137347494716228791800496162),(463,3948017612972643278877),(469,136903225057464),(470,4888625278009747088324176035012744),(471,8855274910679357202490),(473,56219625832488239011962905),(476,74962293209726508034818248),(483,8486488675486767669382),(490,563012082808250445),(497,1026937277300465809),(499,132505044328590),(500,8412670174545636294795),(506,1121528812594897041),(509,1040432681274704047),(513,9187564043226314096814),(515,136355751084127),(516,1522279351851835410),(521,9150666051479267909830),(534,9187564043776405471408),(537,74054823978158554413744268),(544,8855274924976498024502),(549,4722929496600848326685),(552,14295441555),(559,1121529914053157077),(560,1121521666105114777),(562,361522017892742082341798158395),(564,1121523314298642585),(566,132505044336838),(567,9187582063672540201140),(572,986407079811612875),(573,119311240364152),(574,133055739748507),(576,1253471),(577,8855220867484030083126),(578,72846340947973834312122568),(579,133605159592083),(580,702630265642000443),(586,66801232180504429300596878),(590,1026942225773822109),(591,127008089825415),(595,72543150055170422816120886),(596,1040453024588890319),(597,4243016880121228550169),(598,75264487681012292074733593),(605,136355885498580),(606,136355079839911),(607,3947959048583220944913),(614,16711983320),(617,616567288431679170618871972040),(620,1121529363692978356),(626,75264192600716640591093934),(633,118761148440671),(634,4612194984015260295197),(635,2271889873848535090615370251567138),(636,6789226074074862731402),(637,13282196226605859799080),(642,1121523315976298665),(645,5030636814205906500072405301993528),(646,1080992019110232232),(647,1117020816129196200),(648,1117024664621220008),(650,38690238436165147829960747),(659,9187573049874940805320),(660,4612231017211802509372),(661,2535581007851665260734022372622370),(662,1121528813870399686),(663,2312459644815663473045342135771150),(665,16108069036),(666,15906611372),(692,38690238431651101231513651),(697,4612231018861203963954),(701,134702658117778),(713,170161290326065379612711287315088955375650),(714,6863017558368784269427),(717,74962293214230107192426696),(719,134706416484532),(720,562985691509096496),(721,1121523865262686420),(728,15053083661530871676982),(731,2596448046726633469427593897295920),(757,62266542718699621807734832),(759,136904567079064),(769,1103498469489172659),(770,15089887040847405711394),(771,3318029),(772,14315123789751604543522),(773,2312459644815663563120083932143647),(774,14794739135668052885538),(775,932341891634380939),(776,788217355763310656),(777,11031603344631304355874),(778,8855202846491604951089),(779,1040432681274695839),(780,4612194977416445403153),(781,2711851),(782,3186995),(783,594262603517618028440048877624),(784,783706608773414958),(785,711649014735487006),(786,1085489020191482032),(787,68915671633582329186009230),(788,15052993570294320398402),(789,9150422816962517073967),(790,3187027),(792,1035908187906162790),(793,75264192533107112520720444),(795,1089951383434608754),(796,1080944184179867760),(797,38690238458687544080433209),(798,702641815480746012),(799,1116972981198831736),(800,80273610948714),(801,544971292731129894),(805,4612167936026263920666),(806,562999986703556637),(823,684627416971264024),(840,118761216123083),(855,62263627723257826704351258),(856,644073574545883183),(871,34760676084064395415216207),(872,824241204979908742),(874,819735405792378934),(875,837749804301860922),(877,8486326530506415587462),(879,927821796849270862),(881,981864992377716826),(883,9150094019548995067921),(885,9187573055922254758088),(886,134706416525492),(888,837771247530205330),(890,1116961433440493597),(891,98967590600828),(898,833236304170303536),(899,1117024664621359281),(900,8966158076145227260047),(902,616566985868164852638689968280),(969,1026934528185360479),(992,133605361385670),(993,1094500067804045462),(994,131956832059503),(995,125359158403281),(996,113813011112078),(997,14497235015),(998,1094498969097773234),(999,616559429417641872169948921904),(1000,131956831797359),(1001,33247747651866065744683025),(1002,4722659250934043238417),(1003,4722875425365827190801),(1004,38689795484596856279998481),(1005,5030636814205906500063059251830809),(1006,12215238719),(1007,4722911454162846089241),(1008,8486484160886587252763),(1009,1035943925054292115),(1010,6752183903911110189082),(1011,74962256293719262832951494),(1012,118761216139399),(1013,1080963428250878096),(1014,8412692695292820635790),(1015,133606166618207),(1016,508942496181977135),(1017,8855139778499468304443),(1021,12215107647),(1022,102266795728959),(1023,16108011631),(1024,136354878374007),(1025,481917598943272974),(1026,914327493124669579),(1027,102266258858047),(1028,981898531575742554),(1029,113812742217870),(1030,282280554095039643588122443794),(1031,100615985512590),(1032,73450582447306619223425171),(1033,544750442628953973734476218508),(1034,1026919683100868776),(1035,932332543839166510),(1036,132506722082992),(1037,8486475166338696528006),(1038,36574359983911165934223398),(1039,4612231017210124443673),(1041,72846267160992591470190726),(1043,1121528814205984944),(1044,132506990739663),(1046,1044962122311065775),(1047,9187564043226314105007),(1048,68308736531263476317208622),(1049,136904768422041),(1051,576496490458251295),(1052,6715330993791345016878),(1055,576496490458341424),(1056,8412526042313250930856),(1057,136904500256972),(1058,80273610948732),(1059,80273610948672),(1060,73148498570860252624249006),(1061,1026942225773895887),(1062,127007553347786),(1065,4612167953620597465117),(1066,15302598860),(1067,1117005969500332110),(1068,8892267494516890919078),(1069,1040432131183337622),(1070,136905573728409),(1071,101167352135827),(1072,14315123807345938333762),(1073,1116992773750186014),(1074,1121521114201645228),(1075,810742502202261534),(1076,120411020255379),(1077,716152614697943104),(1078,1089957978155278366),(1079,842260551895662682),(1080,788217356300238987),(1081,842269348257251467),(1082,8855274911783164182555),(1083,100065155334207),(1084,14094508182),(1085,932341340804694166),(1086,136355683164224),(1087,136351656632384),(1089,16644055165),(1090,114907287519310),(1091,7969822186296535310472),(1092,62871780463815627174445190),(1093,4464643520833666670617),(1094,1026941125725397199),(1095,14094229639),(1096,131951999442974),(1097,1044962120432017583),(1098,1040432130981970062),(1099,1035941174596984862),(1100,113260301770782),(1101,85766269542459),(1102,8486340029205837258813),(1103,8929061886975671803965),(1104,842269348726947979),(1105,75263602093183217221468220),(1106,85769021038653),(1107,113257147269167),(1108,62266099753616683219550270),(1109,11678236735),(1113,576496490189815839),(1114,842269899086880907),(1115,932347939015483531),(1116,4058499894839288782862),(1117,118761551216787),(1118,1035923583082487942),(1119,7674777876554807623819),(1120,16107036775),(1121,8486340030308973068315),(1122,16711983288),(1123,6899911046515935010975),(1124,132505715417264),(1125,16107552879),(1127,1040445877024710791),(1128,562985691710423069),(1129,770202957589332102),(1131,116009685147786),(1132,833263249520951440),(1133,4722929496600915484701),(1134,4722929496602325114972),(1135,616566683083077915697698963595),(1136,132506453704913),(1137,15906472108),(1138,16175112400),(1139,125358420099222),(1140,9187451428493799612562),(1141,7637740263871517638790),(1143,596749967801102736623426568251),(1144,102816686727315),(1146,118761148563591),(1147,563016481593065532),(1148,563012083009683516),(1149,936862532081139847),(1150,136351858401432),(1151,837765749099577482),(1152,797207507151339580),(1153,4612113896130075877401),(1154,797207507151339576),(1155,136349642858551),(1156,9150422825756194070571),(1157,8375384821547146109007),(1159,1085492868750647503),(1160,136903694032953),(1161,33249260347934903093248014),(1162,66524816007216),(1163,4722659250934244638749),(1164,72540862334601025858879502),(1166,711635265403674654),(1167,1026934528185385107),(1168,463901001410535438),(1169,270248416054075421),(1171,103915594293390),(1172,96218677321870),(1174,1089984367642452046),(1175,132505916866767),(1176,1080982672120594589),(1178,1080959577744744497),(1179,1080943079768596527),(1181,75264635363109006095352008),(1182,1094475876803010707),(1183,1121529363693240532),(1184,4219048243263650201884672379043865),(1187,1035943376841785487),(1189,13893181590),(1190,132506721845420),(1192,1035943376841785478),(1194,1026934528185819286),(1196,563012083009585200),(1197,73144734998168366718910520),(1199,69520134534379144305860742),(1200,14697365562),(1201,127007486197902),(1202,1094477526070509718),(1203,614087777443051907633558061104),(1204,1026942225169875094),(1205,1026937277166223559),(1207,1026942225169916054),(1209,837728358858350635),(1210,936862535503962271),(1211,1026942225236975816),(1212,9187568547375831777492),(1213,1040450275071049862),(1214,616566985867975653069922467900),(1216,125359158419656),(1217,4722929492202801815581),(1218,38690090857706758429335614),(1219,133605361385622),(1220,576496490391142429),(1221,136905573990569),(1222,4612095881731566354463),(1223,4722911481653858385982),(1224,127007620407462),(1226,16711827606),(1227,544971293200973880),(1228,4058644027621698166801),(1229,4353940568632795340862),(1230,563012083009732682),(1231,1026919682631098536),(1232,3948017612972643049501),(1233,1085495068847743184),(1234,481939042305957930),(1235,33248374917726315626184735),(1236,127007687565462),(1237,62871780463815627778539664),(1238,114363102093451),(1239,576525628791447583),(1240,113261912383542),(1241,127558852821199),(1242,4722897966455855898686),(1243,3468402267056396263453),(1244,1085494518957400233),(1245,132506990280785),(1246,1117006520397512823),(1247,70126220951342823081713847),(1248,932332544376094859),(1249,9187577559523492823249),(1251,562999985160208413),(1254,14497235079),(1255,114363102478471),(1258,1035946675645563080),(1260,1121529912375042229),(1261,9187577558973267345608),(1262,16711909584),(1263,102266259095598),(1264,8486331036855090659496),(1265,1094477526137757862),(1266,562985691509047338),(1267,3468402267056396263455),(1268,56826413423925238221193367),(1269,15906570445),(1270,35667554925223303713710150),(1271,13288808598),(1272,824256049930616982),(1273,116010826260627),(1274,1121523315976634537),(1275,1040455771153162409),(1276,1121523315976364201),(1277,1121530463808970968),(1279,1080992019110232231),(1280,75264561576132708304060583),(1282,133055538405577),(1283,544999334170386520),(1284,1121522765146996936),(1285,508950193568473105),(1286,4612217503662865915966),(1287,981899081869263046),(1288,1121530461929537689),(1289,3468402267055859392541),(1290,1089998118048170185),(1291,1035945026378121416),(1292,95667645587519),(1293,127008090243279),(1294,1121528814205984976),(1295,4612231017210325770269),(1296,534838157454886735392212123727),(1297,576496490122706969),(1298,33249408066022474269712398),(1299,132506722107596),(1300,119309226336310),(1301,62871780364736984255660168),(1302,1094501717541298383),(1304,9187519004479986278547),(1305,4612231017210392879133),(1306,9187573055923462799573),(1307,87421308977176),(1308,34458075586179676921987090),(1309,9187564043226448634064),(1310,118761349963929),(1311,1116992773347090489),(1312,6899906541816393212043),(1314,72846488431799445993537592),(1315,950311204596441162),(1316,981886983818403975),(1317,18943527341844850648433164718503567378),(1318,127007687368839),(1319,9187564041576107335884),(1320,4611978786491718672409),(1321,6752292044734167334958),(1322,4612230989720387452953),(1323,792729753094414482),(1324,563016481593032760),(1325,819740898450972726),(1326,1117020816128934038),(1327,1103446787610132562),(1330,4722929499351238410332),(1332,1089990971088339142),(1333,481935193277063238),(1334,1085494518957547718),(1335,132506655146185),(1336,136904701657289),(1337,132506990485703),(1338,132506990485680),(1339,118760544854169),(1340,130305953980587),(1341,1026934524561440903),(1343,127008761258150),(1344,833236304170303548),(1345,127008089751687),(1346,8966167085544109432982),(1348,16175128777),(1349,842273746773524627),(1351,8560329705972183711912),(1352,8929061901822569136274),(1353,136904701452438),(1354,9187564032779745624237),(1355,1121523315976560841),(1356,127008090022023),(1357,9187568547375831818456),(1358,75264561580636860640370904),(1359,1121529364297220297),(1360,1121515068766748853),(1361,9187568538578664751284),(1363,1103507267192979656),(1364,134706416484541),(1365,1121523865061089449),(1366,1121523315305275561),(1368,16711786699),(1369,616567288431679170618536394952),(1370,932325396946477102),(1371,9187564044322335940742),(1372,1089990971088298185),(1373,1085468127255666827),(1374,6936818046012461760659),(1377,133605159788691),(1378,132506722107595),(1379,1121528813870244045),(1381,133605159518355),(1383,1085495067505270953),(1384,981899081869263049),(1386,1121528813870399695),(1387,1040455772629557383),(1388,1089990971155439762),(1389,127008090218643),(1390,127007485812883),(1392,100067437764751),(1393,1121530463137489065),(1394,98967590600810),(1395,1094493470600011923),(1397,52896777140706607834316860),(1398,4722875425365827223599),(1399,563016478237376565),(1400,563000535318773813),(1401,125359158263965),(1402,1026939476256555165),(1403,576496490391183385),(1404,73148424621736776397291639),(1405,927841586246377526),(1406,792729752825897095),(1407,1085463728873414795),(1408,562985691509022737),(1409,1085463729074946190),(1410,6715330998193418715190),(1411,819742553490407478),(1412,932356186829086859),(1413,132505044336782),(1414,131953610055734),(1415,8486322025257252274310),(1416,837766299459616934),(1417,1085463728604979342),(1418,1044962122311000233),(1419,936862535235526815),(1420,8043712772873949134986),(1421,6899902026121131114550),(1423,1040428282691272873),(1425,4612167953619255418909),(1426,3948026620722459303962),(1427,52231164887096),(1428,133603012305043),(1429,114363102011527),(1430,68916852369334729495330955),(1431,1103514961828012178),(1432,12483739711),(1433,118760544723082),(1435,6789226069126523510922),(1436,4058765635257266298927),(1437,594249001736804540446295851025),(1442,1089990966658588807),(1443,1089990970483851399),(1444,98416425255046),(1446,8043712770123626700938),(1447,517972787932479526),(1448,62569253788949747051118726),(1449,65893319920804791843299345),(1450,563012080190840849),(1451,8966158051953891205255),(1452,1040432681274695830),(1453,1089970077414260850),(1454,6161743979463571816470),(1455,788210208669253766),(1456,936862534161784971),(1457,981872140075745370),(1458,8523413684433464967302),(1459,1085495068847669424),(1463,914291204677189674),(1464,32989308600346),(1465,127008761307302),(1466,833259400894595135),(1468,8523413689381267292294),(1471,616559428347343398083524132912),(1472,15369625702),(1473,1026940026213752974),(1474,936862535705018507),(1476,35667554925223303713710118),(1477,127558852665510),(1479,15638012054),(1480,9187577545776375971992),(1481,599232499111764944048062873743),(1482,127008760782983),(1483,6825871830151607074863),(1484,118759269515411),(1485,121510330286227),(1487,101167352135833),(1489,1121528813870399654),(1490,4722659250934311673873),(1492,4243246592293017018410),(1493,73146911993214785828339858),(1494,584376614251204040031361687691),(1495,1121515068766945464),(1497,842269348727054478),(1499,75264192533108759976198192),(1500,9150675063626592550962),(1502,1121528814205796553),(1503,508963937799643153),(1504,927828394320977935),(1505,927837191353647150),(1506,4722875446807444717585),(1507,131950053392449),(1508,927803650880184367),(1509,927828388952268815),(1510,4058639516323945988113),(1511,4243233079294842822703),(1512,56826413423925238221193362),(1513,4722875446807444709393),(1514,37783396492999086156800060),(1515,15435948079),(1516,98967590600768),(1517,6899893027719043416128),(1518,981870484633411611),(1519,981843547941068864),(1521,16307978298),(1522,8486321992267675230262),(1523,842260551895662656),(1525,101716571013289),(1526,127008760971335),(1527,824246152782233734),(1528,96217939001479),(1529,824254950485901447),(1530,945869183727558791),(1531,8966153560996902494342),(1532,977382836045938840),(1533,614073270333270578028574375990),(1535,7600842272124269838470),(1536,851283146326794409),(1537,100617260753031),(1538,73146911993219184143327378),(1539,100066027626524),(1540,100065357193279),(1541,119858981978175),(1542,12214829119),(1543,121510666248348),(1545,1080950780377014302),(1546,7969939295830436675730),(1547,1040455770549117063),(1548,133056478109862),(1549,127558852501670),(1550,125358554357905),(1551,96768768532615),(1552,8892141388779454971934),(1553,9187577558973266985127),(1554,4722875446807511826479),(1555,6789226075725338370219),(1556,4058499894839288782865),(1557,102266997956777),(1558,8892141388778314014750),(1559,1049465722005815506),(1560,38690090857708407696777278),(1561,1085492869287575764),(1562,8486484121854260568154),(1564,36574249303446723677143110),(1565,599232500292505204447992463560),(1566,1117024664621359272),(1567,131957033476281),(1568,113813010899089),(1569,563013732679901244),(1570,14496882823),(1571,1117024664621293736),(1572,599232499849648223295100059798),(1573,134704335896755),(1574,6752314571529672384654),(1575,1080981022584717456),(1576,8855428066060157960336),(1578,544997681681260569),(1579,68175828475979),(1580,1103483076057931942),(1581,118757658902675),(1582,3948017612972643278879),(1584,1049465171511754958),(1585,96768768655499),(1586,599232499111769452597506064552),(1588,8929075413172348158118),(1589,74962256293718159898493070),(1590,842273746303697030),(1591,136905372336297),(1592,38689795687284129957158929),(1593,4612194984014522097681),(1594,136903292166328),(1595,562982392370028573),(1596,4722897966455855734831),(1598,4612231017211601076286),(1600,4612194985665400274992),(1601,4058576456583313965070),(1602,4612217503662865915963),(1604,62126769504303),(1605,1121529362753642697),(1606,4722897966455654572094),(1607,73146875099735434166681735),(1608,8892375604000107913361),(1609,563013731270271005),(1610,4612231017210325729309),(1611,128106460790951),(1612,1067455378080784550),(1613,133056343490679),(1614,125359158403229),(1615,114912857555008),(1616,69520835510645698126200895),(1617,5608373210489706479640),(1618,16175112368),(1619,73148498570856949995421830),(1620,4058752127206894788655),(1621,75264635363083714307678375),(1622,1094475325906346131),(1623,73448995838140904985714752),(1624,601694174053664785228046057536),(1625,100617260621887),(1626,792729752087707787),(1627,4612194984014454849553),(1628,38690238422653799192395824),(1629,9150666051479267508390),(1631,1080981022718935184),(1632,4612194984015260254237),(1633,6752296548333794738314),(1634,932341339932188702),(1635,936862533691826311),(1636,1121523862846480534),(1638,564555066033151200969620537478),(1639,6789226075725204021383),(1640,1116991675178483832),(1641,1099011915177935026),(1642,124806650757288),(1643,1085481322938753183),(1644,74962256293718160435437736),(1645,8412557571359201657000),(1646,1026919682631073959),(1647,134706416476340),(1648,1090003059340124272),(1649,8855419053359653683312),(1650,9150566931049000927325),(1651,8929206002164486258781),(1652,4280162597888548397106),(1655,4612194984015327404061),(1656,517946396499173398),(1657,1094477526137757831),(1658,68915671629080378624761991),(1659,837769589873303595),(1660,133601266450462),(1662,102816619479187),(1663,8596759261228663439377),(1664,4612194984014454988817),(1665,711654509138894875),(1667,3947895998188370518033),(1668,810742502202146832),(1669,1035926881885814886),(1670,1085495067438088337),(1671,133605361328329),(1672,4058639521273291726862),(1673,32989308665882),(1674,9187311814154826997899),(1675,355810761995763743),(1676,4722659247634904244241),(1677,10603733055),(1678,10603716655),(1679,270248416590946333),(1680,131951059410991),(1681,58278076153904),(1682,8854729922345672572976),(1683,13825335343),(1684,136355549028417),(1685,9150675063626660593871),(1686,1085487920612253835),(1687,97315168198715),(1688,576525630872207419),(1689,1121530463808970936),(1690,797205857883873336),(1691,576496490458341432),(1692,68723839295544),(1693,9187564043776405405867),(1694,132506990280849),(1695,562985691710455864),(1696,2596457946619469236292358288793626),(1697,9187573055923462897873),(1698,96768768688167),(1699,517946946456313882),(1700,4612194984015260246045),(1701,1049465169229701263),(1702,508942496181977136),(1703,1026941675816779983),(1704,1121528813668868272),(1705,4722875425365692997649),(1706,4722875449006535335984),(1707,563012080190840879),(1708,101713214709819),(1709,562985691710447672),(1710,1067478470845169864),(1711,1085489020795486384),(1712,4612203964823819771933),(1713,941321049181347888),(1714,33248374904214966652682271),(1715,14765654105),(1716,75264561576132708304052391),(1717,562985691508981786),(1718,75264192533108759976198204),(1719,8929061902373466005673),(1720,131955220668463),(1722,74960116142588953339854878),(1723,133054732320879),(1724,824252750724522122),(1725,127558852329543),(1726,833263246433067070),(1727,4058576456033222402062),(1728,4722659249833927499793),(1729,932341341543014539),(1730,66497856824778177679360139),(1731,7600761188634916823101),(1732,1121528813870096557),(1733,932341341542989959),(1734,1080983764786307162),(1735,131955220668523),(1736,9187527987483609186358),(1737,69520835262925175679074351),(1738,1103503417291497651),(1739,828762946549137542),(1740,927820692370874383),(1741,47757292772735511156998174),(1742,33249408052505077646352398),(1743,1080949679992610877),(1744,8855419025868774957083),(1746,1116992773615968284),(1747,1121528813870317752),(1749,6863008500583537827867),(1750,1116994973847191595),(1751,1035941177416278155),(1752,1117025762320244814),(1755,1022417731935420554),(1757,9150512902143969075257),(1758,74960116241692341310070841),(1759,576496490458251311),(1760,1117019162029252638),(1761,1080962878159519856),(1762,132506721951920),(1763,9187573055923462537397),(1764,74960116007471070860279870),(1765,1026919682966642856),(1766,819742001586921502),(1767,1089971175985963038),(1768,126456051982451),(1769,4169446095851568226321),(1770,1116994970222714923),(1771,614084150665624593343284109374),(1772,1117012566570098778),(1773,1080966172666880043),(1774,136351656673399),(1775,7600896314764337471503),(1776,126451824091242),(1777,1116994974384054330),(1778,1117024661198004336),(1779,1035927980054863896),(1780,131955220652110),(1781,133056342974528),(1782,8965959893569615552647),(1783,133048558280751),(1785,981886981669904411),(1786,8892371094902654230704),(1788,1117019163908300858),(1790,124806851911818),(1791,136355684073591),(1793,8117553796212875042955),(1794,1116971880411979792),(1795,1117025758159495184),(1796,74962330121164174857584702),(1797,102262903267371),(1799,1117024656970113136),(1800,1117025764601946224),(1801,1080990362393010288),(1802,1090003066655006832),(1803,1089997567486255182),(1804,9039994594235728462031),(1805,127008090218646),(1806,133056342974570),(1807,8523422702080093708430),(1808,1085494515601866921),(1810,1040455771018895529),(1811,126459206115447),(1812,72543592520302671315025980),(1813,1117019166055784538),(1814,8523422696578978332811),(1815,136347428667495),(1817,133605360787591),(1818,9150512881256066572303),(1819,576496490458308633),(1820,576496490189807633),(1821,355820107844632593),(1822,2914864813214439653390),(1823,4612231018861271253048),(1824,4722911475606074622008),(1825,481935743771074586),(1827,1067478468093370536),(1828,1085494519091929307),(1829,4612194984014454841361),(1830,702629717698109467),(1831,8043618171438351753274),(1832,539798077934985043193031524410),(1833,8486484144393913065499),(1834,842273747645841542),(1835,133056342933615),(1836,15436054639),(1838,8966158076143683952815),(1839,1010196855453372303454191026242),(1841,126456320352314),(1842,126454307086364),(1843,126458467835994),(1844,842273747377578047),(1845,62569364289242712597422128),(1846,6899884019420209848474),(1847,73450729886136376067539078),(1848,8486344547653704114310),(1851,8929174493463661822102),(1853,6899798441129537486876),(1854,986388934379659398),(1855,136354878414967),(1856,824254949747802251),(1857,7637776301465502171283),(1858,9150427321111833264248),(1859,15435948096),(1860,1035908187906162799),(1861,1089997558358999078),(1862,6752201965589894791198),(1863,74962293182698311858643142),(1864,1085468127255675049),(1865,599232500034115663481835536518),(1867,8892357580805170086086),(1868,12483543103),(1869,837755296893231130),(1870,2312442299146564760276648040136722),(1871,126454441304094),(1872,37783396506510984550867026),(1873,453131393819343980141442719770),(1874,120408805597319),(1875,8043618173089632895114),(1878,981898531508961418),(1879,8043712753078981705863),(1880,4422077857296362573309615776284807),(1882,7637789816663504404615),(1885,594267438040160716415503294478),(1889,2040037),(1892,936862535571259531),(1894,96218408640561),(1895,75264598469620858676224200),(1896,7637663701028987592843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196433384930c8d 0x54c28587db0dce 0x32c1b583ed0126 0x34ac04e80f1147e) (w 0xdac1f58407030a 0x13d434340f18196 0x19a4346867d0d0a 0xfac049815302aa)) (q (w 0x3c401280cb06d6 0x47c31c40f1804a 0xbd416c44078236 0x258c13b81470086) (w 0x2e444ed82d31c5a 0x324c2c585cb1316 0x1a9c34380250926 0x1c9c1f2815302aa))) (q (q (w 0xfac31c807d013a 0x32c1ef84cd0f26 0xb66049845509e6 0x63622a84cd0319) (w 0xed43c182d91109 0x3c41b580cb07d6 0x172c6be837685b3 0x25ec0c28e1916f2)) (q (w 0x2742f985e50fde 0xdac01284f30126 0x32a1bbc0f108aa 0x1a32285c2331ac6) (w 0x1b9e01285e51446 0x1b9c28584ad0d09 0xb6401284810466 0xdac078845507d6)))) (q (q (q (w 0x148c09e44ad8196 0x12b432f86670c8e 0x24c0a9802507da 0xddc49d858b05b2) (w 0xfac22a84cd07ca 0x4f607880cb06d6 0x1b5416cc1db161d 0x2742ea813d0906)) (q (w 0x941ef879309e6 0x110c0a58ecf02a6 0xddc49d84270126 0x133409783eb07ca) (w 0x32c1b580f108aa 0x1a5c44d8b2681e3 0x55451f81530dea 0x3c42e9809d0126))) (q (q (w 0x1a342e983b2827b 0x1cb40a981550d5a 0x3c4049809d027a 0xdae1b4843e827b) (w 0x32a09ec13d0049 0x51c24543779096 0x102c221843f0782 0xf7c049834b10aa)) (q (w 0xdde1bb80cb07ca 0x32c4c08d0f06e1 0xd2a1d9c455099a 0x122c55883ff0e1a) (w 0x2745048443028e 0x120426683770196 0x24c22a83b302ae 0x1a9c528868686ef))))) (q (q (q (q (w 0x2742f987b90e4e 0x24c0a980250902 0xddc20584cd11c2 0x173c0c280cb06e2) (w 0xece09e845501e2 0xf0632289030ca1 0x8cc30c8a230cd1 0x17942e984410782)) (q (w 0x54c0128481013a 0x102c470809302ae 0x614065837106ee 0x3c42e78455099a) (w 0x1a32065c3b3027a 0x32c39686670fb2 0x2742f985e50766 0x24c0ab80250902))) (q (q (w 0x24e3ca834a804b 0x53a04ec8d10d2d 0xe443a140cb8106 0x157c11089150f7e) (w 0x3c4694861e81e3 0x17aa078c907062e 0x2a1464b8221043e 0x11142e889a30abe)) (q (w 0xaa46598704827b 0x4f469484410c2a 0xd1c2c285d101e2 0x3c62218425094a) (w 0x1d2c3a98b250e91 0x3c6012848d01e2 0x4f66448d9f0651 0x237c1158d211d36)))) (q (q (q (w 0xac40198a85192e 0x3c44fd85cb0b8e 0x1401f89eb06c2 0x10942bc8131094a) (w 0x303c2218445082e 0x5540ab8149028e 0x9407f85d102a6 0x226c441874481e3)) (q (w 0x19620a3c3290662 0x89432b865f164a 0x94110821b0456 0xece2d4872486ef) (w 0xf063d88e351005 0xffe01285a91a61 0x1c6c39284bf0c9d 0x199c25f877a8903))) (q (q (w 0x12041ff85f70f66 0x17d21e0cd270782 0x390c39e43ff804a 0x1c5a240c7350e66) (w 0x17dc3dc4483920e 0x390c3c444ad8bfa 0x3c2279c7b30ef6 0xddc1c840f18962)) (q (w 0x18f44238845020e 0x3a45b186d702d6 0x3232285c14b01c6 0x211431f85a90bf6) (w 0x1b8c36a88470c82 0x53c20b801d0dbe 0x2cc42858443088a 0xc0436845e58ba2)))))) (q (q (q (q (q (w 0x1792180c0eb1586 0xb4a2f2c30102ae 0x742e5898b02ee 0x11140a784170af2) (w 0x1794598850b0886 0x1744246815502ae 0xc060a980f10602 0x157c0a3c221028d)) (q (w 0x318a285c4b113d6 0x109421f84bd028e 0x268c2e8850b094a 0x7720a3c4b111ca) (w 0xddc2af804303fe 0x51c11583c10442 0x9425885d1091a 0x1744598848d0902))) (q (q (w 0x7fe7268788828f 0xcb21bbc3a30711 0xe2644d81ff1106 0x51c1c4809d0e89) (w 0x2762e88b31147e 0x1a643a9839f0e91 0x1eb20a3c72f0e96 0x6221c4cd8f0a76)) (q (w 0x13d439f41899a52 0x1cd439e87450d2e 0x28fc04e8189073f 0x3ac0a58b31028e) (w 0x5540ab85d1091a 0x62644d8328813b 0x62438a89150e85 0x8842af89368653)))) (q (q (q (w 0xca60a38a3f0652 0xabc4d181871231 0xd1c4f58329150a 0x9a409f84a51a4e) (w 0x10942c2836100be 0x110c222814f10e2 0x142e8848d013a 0x5542588c0f02ae)) (q (w 0x1cec2d78a0c813b 0x8840c487150e8a 0x27ac2e5855f0562 0x63c4ea84a50af2) (w 0x12c46078a3b0dd6 0x3c4180809d099a 0x62601285d11662 0x24a40fcc1f90489))) (q (q (w 0x1e02194c0450436 0x34fc0ff43c19c52 0x226c19481c516e2 0xca449a8d248653) (w 0x2cc41cf81571136 0x19145aa86748653 0xca4159868d0d0e 0xddc2e881890882)) (q (w 0x3c4180815502ae 0x6262e8848d028e 0x1a643a98b230eb5 0x348409e872f0e96) (w 0xd842e589fb0562 0x110c22282690af2 0x2cc40c4814b00f6 0x303c0ab80050ba2))))) (q (q (q (q (w 0x4f60788301013a 0x15e41b08a850b8d 0x4f40758443088a 0xc0400280f1013a) (w 0x72c71e409d981e 0x13cc23983c081e3 0x54c04e413d804a 0x1d144298696813b)) (q (w 0x1ad439a87330e7a 0x18bc0d6860c8313 0xe4457881e5098a 0xcb42ee841f0812) (w 0x7400c8444835b 0xc066ed8b7084d3 0x1d6a0ffc1ff09e5 0x1a643a587531a92))) (q (q (w 0x390c35243298eaa 0x2dc4181869d0d3e 0x3524363437797ba 0xe7e35e86c50d1e) (w 0x344c0b180a90359 0x226c2fd8b71027a 0x1a5a09ec39f17ba 0x1cd4399873d1342)) (q (w 0x17ec47741ad8d6a 0x12340a381ff1136 0x2740c484b10ba2 0x123409e41478ba2) (w 0x4f4194439f8aca 0x17441908565091a 0x1dec62e8788827b 0x4f4190c6cd0f66)))) (q (q (q (w 0x17440a38189091a 0x12f4157413d813a 0x51e22184450b0a 0x190436f8c5d0dc5) (w 0xaba0c4c0ed0c46 0x110c3688585188a 0x390a0c4cac30312 0x1af435d86c51a06)) (q (w 0x17dc0b287808783 0xc545e18dad0396 0x2bfc0af416597ba 0xf041bb81c502ca) (w 0x17442b2814701be 0x51e2a58189051a 0xfd40b2c0df02bd 0x14241b0800d088a))) (q (q (w 0x143758a3b13b2 0xdde25888e51346 0x268c1bb81470641 0x6242588c0f11ca) (w 0x4f6246809d027a 0x51e2fb85f90f6d 0x7fc1948315073d 0x6b404e848d027a)) (q (w 0x4f604e85d1091a 0x1dbc3608c5d0f21 0x1ada0c4c8e10efa 0x6b6363864916aa) (w 0x7fe39080d30d01 0xdde35e8d9b0d75 0x199a1cfc02513cd 0xacc45943c180c6))))))) (q (q (q (q (q (q (w 0x1cbc33a86510466 0xdda20fc15902b6 0x169c3b843779b82 0xe7c71544418ef2) (w 0x63c200837707fe 0x141c27f843f1106 0x23944d18af306da 0xdde18a848d0962)) (q (w 0x10fc240c401073d 0x2bcc1b686cd0f12 0x62447289a306ee 0x1d3a0c4c4a1091a) (w 0x2bd4049865b16aa 0x19ec1198a548127 0x1dd432b87790e92 0x1eb417f859286ef))) (q (q (w 0x1ba43c787530f62 0xe7c1b7833706fa 0x2d543a544bd862a 0x12f4279c6590f06) (w 0x2d543a4437786ee 0x348a25ec7750cae 0x1d4c3d6865f0466 0x31d4158836f06fa)) (q (w 0xddc25e84f30902 0x56c0d6809306c6 0x128424684b102b2 0x27409e81890946) (w 0x24e04e848d0642 0x3a644418df91369 0x238454489a30a0e 0x2bcc3a2873d0942)))) (q (q (q (w 0x19420c4c0250e72 0x1cfc0ad872f1a02 0x1ccc39e87450312 0x174404e813d0126) (w 0x111413483608127 0x11c204ec0eb101e 0x12bc049413d804a 0x62607f8e428127)) (q (w 0x1ec20d6c0251425 0x3a45a443218766 0xece0128d3086ef 0x1932238c1cb1c75) (w 0x2c0432f44818802 0x12f62cc89fa8943 0x1d4a279cd2f0abd 0x1db227fc7490a82))) (q (q (w 0x269a285c7810a82 0xac445145e58396 0x17ce1d386248bd7 0x1c722faca470885) (w 0x169c3a8460d8b5e 0xe243b946158eb2 0x16bc39246199b1e 0x2cc378461f8f46)) (q (w 0x18be1668b9e8c4b 0x1d5232dc4cd1275 0x1c9a34fc5f90bf6 0x1efa373c7a50b5e) (w 0x169c3d244ad895a 0x1bd603289208de3 0x1cb2306c60d0efd 0x169c355478f8b5e))))) (q (q (q (q (w 0x11ca3c9c89d05fa 0x38bc3d14473804a 0x1fbe0128dc88fb7 0x3ac0988daf0889) (w 0x2a045ac47f5813a 0x1bc637887b68fef 0x34da3c9c2dd0f25 0xd344cc47f985fa)) (q (w 0x2096713879c9043 0x1d6a3f9c7f30ea9 0x17fe44187bf0bfe 0x194a1d7c3af0e5d) (w 0x1dea415cd21196e 0x33bc36348359b0e 0x20f62128a169077 0x212e5e08d210411))) (q (q (w 0x12b2427c31915d9 0x17ec3a54147828e 0x33bc39f44ad8f12 0x22066e9865290a3) (w 0x3882441c8530d6d 0x67457e488582f2 0x22b611088b29147 0x13a22fac0250be9)) (q (w 0x1b7a457c35f033a 0x1d6a458c1150222 0x5aa34fc69f178e 0x946c948cd83b6) (w 0x237e11988b291ab 0xaa2476c37d0be9 0x20f461d48ef8872 0x1de241ec09313aa)))) (q (q (q (w 0x16b43dd48f3925a 0x169439549038b52 0x1ec2483c9030e52 0x1eca486c7790a82) (w 0x285248cc77b0a82 0x5aa48dcaf3193a 0x24961578c0301ca 0x11da23ac02508e9)) (q (w 0x941dd4477804a 0xef601283bc8777 0xefa1dbc025076d 0x9450643bf804a) (w 0x24b60128c7c9257 0x2882499c025131d 0x941154935804a 0x24e60128c848457))) (q (q (w 0x277a49dc025136d 0x946a04943804a 0x25260128c78928b 0x26d2454c0251151) (w 0x94171494f804a 0x254e012899a85c7 0x28924abc0251c11 0x13f42374025804a)) (q (w 0x645f9446f9a66 0x25b629f83fe92bb 0x1ef24b8c37b08e9 0x20f24bfc7570bf6) (w 0x2a7c54e883d9302 0x262e3cc845513ba 0x17c032821b0455 0x264e1be83be931f)))))) (q (q (q (q (q (w 0x266e39685fb0e2d 0x26863d585fb0ea1 0x16224d3c1530d31 0x17ec3a748ef91de) (w 0x124c0d649b58f42 0x199a4dbc37d035b 0x36642fd877b00ca 0x11542668c32938b)) (q (w 0x1dec2fd87489393 0x1b342fd86b69397 0x1c94429871a93a3 0x274e34a871d0e5a) (w 0x11741a0892f0dd5 0x357222ec97f1392 0x1bae2e3855b0b2e 0x2dc24e4c5fb0f65))) (q (q (w 0x1d14705889b020e 0x12b44bf81350ba2 0xd440dd41358bf6 0x2bcc0ad81590a0e) (w 0x25dc21f41bb88aa 0x9ec13049d788da 0x98624380eb0ba2 0x9844e8810312e1)) (q (w 0x9865588955094a 0x303c37584fd091a 0x11543f481bb0d5a 0x26d4256897f0126) (w 0x2b2a4aac5fb08ba 0x1fc0af884501ae 0x25541e689751882 0x17ec35681350456)))) (q (q (q (w 0x11543f481bb0bce 0x11744da897f0126 0x57c06b8846826b 0x211a4aacc4100fe) (w 0x266c56180df1da2 0x110c4aa822b0316 0x40c23984d70802 0x179c2f185e113a2)) (q (w 0x121c43544738d32 0x1fa41da83cd08e6 0x4d44d0869904c2 0x13ac27e89d7069a) (w 0x1fa40dd8c0f0dd6 0x12344bf84550126 0x12c425689b508ba 0x17ec37b413588ba))) (q (q (w 0x2ef40dc81fb17b2 0x6ee1fb89b51aa2 0x6ea130c5fb0ccd 0x141c2e385cd0b32) (w 0x26d409a898108c6 0x69209ac45d12fe 0x260425a41bb8036 0x11ce5ee8b7088bb)) (q (w 0x11cc35e8d0316e1 0x8646a5821a89af 0x24ee249893a8dd7 0x129661985f30949) (w 0x2d124aac455087d 0x6458c49df8032 0xa3464d8359168e 0x2ccc5b949e7800a))))) (q (q (q (q (w 0x1e641c08843030a 0x240c00289e706b2 0x198a4f3c28d1936 0x115448149fd91be) (w 0x154c110821a9407 0xf402185e90bc2 0x6144d984eb16ca 0x240c70c89fb0f6a)) (q (w 0x279c4bd8a0f07a6 0xd645018a69068a 0x25ec1c3828d1936 0x279c1468c9b1406) (w 0x28360c28b7893cf 0x144f383591612 0x25ea509c28d1936 0x61c45c4a1784d2))) (q (q (w 0x280c5098a169443 0xa3464d89e712c6 0x1ddc5df866293cf 0x369c3da875713ce) (w 0x240c1468c9b08b6 0x116c2e684eb02ba 0x17841474a039206 0x23443de428f8bda)) (q (w 0x1aa43ab8a138bda 0x280e50182b102b2 0x27ec6d3828319bd 0x28be1a68a6a944b) (w 0x1e6448dc49b1235 0x109c3e583bc9477 0x237c3da89fb1866 0x56c1e9866300c6)))) (q (q (q (w 0x17843cc8a3b096a 0x1ddc1468c9b0bd2 0x280c34482b313ce 0x38da3e5c90308aa) (w 0x1aa42f087bd0616 0x1f2e50186890f96 0x373a521c28305a5 0x22ba3e5c28d0f96)) (q (w 0x1f2c3ab4a47830a 0x17b42f087d88f97 0x29460ab87ca8fb3 0x1d5c52887d90cc5) (w 0x306a3ecca030d12 0x1c321abc4fd06ae 0x11544bc8a51830a 0x280c3ec87b509fa))) (q (q (w 0x1e6414689031936 0x28940c289be8fb3 0x13f43ec87290b9a 0x17a4012490388aa) (w 0x1fd24dfc7af00c6 0x3ac0a9809d1756 0x103c3c289bf0d92 0x28243bb86630816)) (q (w 0xf4c1f583fd11c2 0x2a7c3ec87290f32 0x21223fac90308aa 0x110c4bb842512ea) (w 0x3b441e6484981d6 0x37c31b847506f6 0x40c240844301ca 0x1aa43c288490d92)))))))) (q (q (q (q (q (q (q (w 0x2bd43f4848d1302 0x2a7c3fa898b13ba 0x1e6448184550f7a 0x332240c7d90e52) (w 0x1434213817b0386 0x252c221885d1066 0x22406f82cd0016 0x33622a826902be)) (q (w 0x3945cd8c8b1565 0xfb431b89dd10d2 0x1f64394879900da 0x70e22a82690902) (w 0x247c64583451565 0x1fc31b886901ca 0x1ca43cc81c3019a 0x115413484810fb2))) (q (q (w 0x11140368164819b 0x1ca40668359142e 0x57a066c4550fb2 0xe2c1e780df07da) (w 0x1f64394879906b2 0x59422141c3819a 0xf9409789db084e 0x12043ec87290f32)) (q (w 0x134a0b2c1c308aa 0x125464547f58f32 0x11544ee87f506a2 0x12541f68164892b) (w 0x33624080cd0386 0x13c427782b90a55 0x17842a985510662 0x106c3de85e90bda)))) (q (q (q (w 0x1d9c3cc83d3025e 0x8cc0ac86890dde 0x1ed40ad86630eae 0x322a0b2c7a70902) (w 0x1e644ee8af50936 0x1f3c50d41c388aa 0x8cc0e1812f02ca 0x3340ad87570cc6)) (q (w 0x1ed42f685e10f32 0x8aa066c4550902 0x596158822107f6 0x70e354830b0f79) (w 0xcbc42781650659 0x106e2758bbe82cb 0x9c416144958b9a 0xcbc19881ef0356))) (q (q (w 0x13ac113854f0416 0xc1c15e860483df 0x178441b88b304e2 0xb340f788328587) (w 0x28ec35482c30d12 0x17b42f086ef0f2e 0x1ddc03387290bd2 0x12043da8227019a)) (q (w 0x133c3ec85b30b62 0x2b407e41ef8d92 0x11140148c4f09ba 0x37c166815d1066) (w 0x1aa4161868908d2 0x89c06686ef0f2e 0x16cc2d884810f6a 0x1ca45568a99099e))))) (q (q (q (q (w 0x277436484550fb2 0x13ac5db40ad83de 0x2b40ad8663177e 0x17b42f0822708aa) (w 0x3343bb84810f6a 0x106c0c2882c815b 0x1ed43ec87290cc6 0x8ac06687770902)) (q (w 0x15ea0f7c5ed015a 0xa9c072823519b6 0x66c5ac83fb0b96 0x3945cc42c3955a) (w 0x318c10c8637124a 0x2d6a183c7d90e52 0x7bc1618235058e 0x115454c8aad060e))) (q (q (w 0x2b4115819b0f32 0x2b63ec87290bda 0x7be1638c590b95 0x2aca056c0ad0ead) (w 0x1aa2161c7990756 0x29a424d87bd11b6 0x277424687f506da 0x162c63084270586)) (q (w 0x12042f085cb0b9a 0x1d5c0568455019a 0x1ef446886a88587 0x17b41b68a690936) (w 0xd043ab82c30562 0x120405684550fea 0xeae22a87991536 0xfe62f083f913f9)))) (q (q (q (w 0x109c60e87d70cc5 0x27741fc8a0913b6 0x1d5c16182b10756 0x1e6436480cd015a) (w 0x12043da85ed0bc2 0x3360ab8662815b 0x1c12161c1570159 0xcba1d5c5ed0bc2)) (q (w 0x198c11981530386 0x1ed405687570586 0x2b62f685e10902 0x23f413b85011081) (w 0x185c0aa82af1832 0x8943da822b0336 0x37fc2f687990466 0x1f6439480eb0eae))) (q (q (w 0x3360668221015a 0x3340aa87df0d11 0x2b43ab87bb0bda 0x70c3ab40cd8bc2) (w 0x336c0c289f68387 0x66c5ac82af11fa 0x18dc4568c628587 0x66c16180ed01ca)) (q (w 0x1a2416087d50456 0x37fc3dd85ed0f32 0x1ca42f080ad0eae 0xfe606686c90fb2) (w 0x2d6c11b85111835 0x2d6418382c50592 0xd5422b8a830336 0x1f6439480df13de)))))) (q (q (q (q (q (w 0x1c3a164c0ad1bfe 0x5640e182c9174a 0x1d5c70385ed07f2 0x3a8a0e1c5e1015a) (w 0x37c354889f0202 0x17843ab85ed02b2 0x33436487d90e52 0x23f458840cd8e82)) (q (w 0x88411583fb0336 0x37fc2f683311c72 0x17843ab86890582 0x2b43dd87d90e52) (w 0x2b470381c3019a 0xf3a0e1c15d019b 0x284c35442c980da 0x2b43dd87570582))) (q (q (w 0x70c34480cd02b6 0x336129885e815b 0x23d20e1c0e51175 0x141c553430781da) (w 0xef21fcc5cd0b96 0x14c4029441b80ce 0x11a61e28a9480a7 0x1432240c43b0b99)) (q (w 0x6e46b744ef971e 0xb1c62c8d3289e3 0x81e0d582068a03 0x1582288c4151351) (w 0xd3420d452b8a0e 0x28740fd81be8af7 0x1c3f1895083f7 0x6c60d8839a8b63)))) (q (q (q (w 0xffa009c2070025 0x15241ff4207815a 0x198e03d8b028737 0x254a354c00b1969) (w 0x19c68846ef8632 0x1d9e185884e8e0b 0xeda377c53d0ddd 0x174c3a543b787a6)) (q (w 0x22c23484ee8f2f 0x249c0fb89791666 0x105c05c840f05ea 0x9640cd874f0886) (w 0x23c41638bdb17b2 0xc54397819902d2 0x11a63fd88ab0322 0x1e420081030d5d))) (q (q (w 0x110c3a587530d32 0xbd42e9830f124e 0x2f6c5ec82590d6e 0x6640b488f1058e) (w 0x22ac0c883150e5e 0x5a462d84690ff6 0x11a63fd88ab0332 0x253425c8c390ea9)) (q (w 0x2e417a820f0ea6 0x2ccc2218a5d069a 0xb6c13f85d10eae 0x1124234875911fa) (w 0x66c3a881910be2 0x5a447880dd04b2 0x1cbc3fd88ab0332 0x281c3aa44ef862a))))) (q (q (q (q (w 0x83c52e894d0b1a 0x9fc2e882f50eae 0x11a43ac88fd05b6 0x23c406e819b0ea2) (w 0x5a412c875b09de 0x64418a872f0332 0x1d4a357c8ab0ff6 0x2f43ab84011d42)) (q (w 0xb1c14087590ba2 0x1cbc3fd82590bda 0x1d6c3578bf9062a 0x3740cd87510322) (w 0x22ac0cc816911e2 0x1abe18a872f0ff6 0x37447e845508d1 0x5a418a872f11e2))) (q (q (w 0x11a645587fb0332 0x1d3c2268c9102bd 0x390427687550886 0x66c3a885e714ba) (w 0x374158811109de 0xb1c3ac86af0172 0x23c40c8846917b2 0x1fec455819902d2)) (q (w 0x5b2234c3150e5e 0x2582277cd8b00fe 0xf741de46af862a 0xeec1be87968f4f) (w 0x8e402f865307ba 0x6442f88219043e 0x3a443aa8d830e92 0x22ac18a872f03b6)))) (q (q (q (w 0x3b442387530ff6 0x1cbc0c888f1055a 0x1f3e3fd88ab062a 0x1a623eac8830eb5) (w 0x1adc08a87d790a6 0x1a623ecc3150e5e 0x249c5ec8a410faa 0x1fec10f82a305ea)) (q (w 0x22ac18a872f03b6 0x88411b8b3a8fab 0xbd415182190fbf 0x1a645208bd9061e) (w 0x1f54035865310a6 0x174c3ad874b0fb2 0x76c3e787fb0d6e 0x1f5645583150e5e))) (q (q (w 0x290408a8e6d17b1 0x1d4a3ecc3150e5e 0x174c65347d58faa 0x1fec3ea8b590fc7) (w 0x1cbc0058005076a 0x1cbc2e888ab062a 0x23c442347d5862a 0x22ac18a872f0332)) (q (w 0x211a3fac7d50ff6 0xc5439788f101da 0x1f563ea88338ff6 0x1fec3ea87f50559) (w 0x1fd610a8eac8fab 0x1d6461182871401 0x1d6c3ab875517aa 0x10417a483785ee))))))) (q (q (q (q (q (q (w 0x1cbc3aa88371cd6 0x26b241bc75b062a 0x1d4c2e8883707d6 0x87c3fd88950546) (w 0x76c03f88b70442 0x20cc45583150e5e 0x112441c7d50e92 0x220c4b883cd00ba)) (q (w 0x124c41b8aff046e 0x17442e9874b0206 0x1f643ad86990ea6 0x88410f88950546) (w 0x20cc0ed88b700fe 0x22ac35b83150e5e 0x1f543a487cf0ff6 0x1d642c68ce880bb))) (q (q (w 0x2c0c3a9875b1ad2 0x1d5c154824719b6 0x1d443e7874f0ba2 0x87c3fd805d16b2) (w 0x1cbc0ed874900fe 0x1f3e3ea88ab062a 0xaa40cc825902d1 0x325434c47d5855a)) (q (w 0x1f3c3ea48338e96 0x22ac18a872f00ba 0x11a4157405d8ff6 0xa7431344698ff6) (w 0x1fec02e846904a2 0x1d3c18a872f1156 0x1f3c2e98b448f9f 0x11a412d825902da)))) (q (q (q (w 0x11a63fd83150e5e 0x1cbc3a782c30fc5 0x2c00287fb062a 0x37423488ab00fe) (w 0x66c65340dd80ba 0x174c3a987df18c6 0xb1c1658bd90eb6 0x1d2432985d101ba)) (q (w 0x1743fd807f00d6 0x1cbc234800b000a 0x1d2206ec8ab062a 0xbd402088531cd6) (w 0x1adc58189270eaa 0x1f6434c821b0442 0x1fec10f829d0eb6 0x76c02e80dd042e))) (q (q (w 0x22ac18a872f08d2 0x39ac64f89ac8587 0x174417a8041194e 0x1d2c161800d04fe) (w 0x225400580050e9e 0xa743ad821b0442 0x37410b87fb043e 0x1cbc23481db00ba)) (q (w 0x1cbc2e988ab062a 0x2f6206ec753062a 0x214c3a4421783ee 0x1adc3ec807f0d32) (w 0x37414f875b1156 0x85a161c05d0ff6 0x211c05882f504fe 0x8642e9874b0586))))) (q (q (q (q (w 0x1cbc4ae8b75043e 0xa7c15088ab062a 0x1d4c02e87fb01ba 0xa7c1508924842f) (w 0x76c3fd805d01ba 0x22ac18a872f042e 0x37624989a680bb 0x2f8a10bc4b71349)) (q (w 0x37409e42c3862a 0x20ac3a444698eb6 0x66c27447cf8eaa 0x1f7e5d9814e8fb3) (w 0x7ea3f1ceaf1765 0x3a403747fb87d6 0xc54397811b17ce 0x3014156483780ba))) (q (q (w 0x220e074811b19e6 0x20dc01180e90fbd 0x2f9c44187dd0292 0xc54397805d0066) (w 0x215425980528293 0xdf43e785f5095e 0x3741cb803d0dfa 0x3ac1618ca70eb6)) (q (w 0xed47348201011a 0x51401988f11d1a 0x5243a7880f02ae 0x17418a872f0e96) (w 0xc5439785d30ea6 0x3a4071884680a7 0xdf423442c380ba 0x1abc3a5814f10ee)))) (q (q (q (w 0x14c02e81490ea6 0x156425a43978802 0x9140d2842509be 0x87c49481850832) (w 0xbd42e8821b124e 0xb0c21c843d03b6 0xe5c07480e30296 0x1740a486af02ae)) (q (w 0xc5439780530fba 0x11a647b8758872f 0x69406e82871a66 0x1d5c3ad8313048a) (w 0x86c493821f1252 0x76c17a85d105ee 0xcc074814b0586 0x1abc3a5815702a6))) (q (q (w 0x14c3ee805d0292 0x264a161c3150e5e 0x111c02f8877069a 0x1d4c1cb82c3029e) (w 0x14c02e81490be2 0x256a161c6af0e96 0x115412f87590906 0x53c2218c090892)) (q (w 0x5240aa85ed0bce 0x14c18a872f00ba 0x120c14b425f8586 0x6940bf82451a66) (w 0x24a45978265030e 0x17b42e8821b043e 0x1c5c0aa81570066 0x38c07480d1048e)))))) (q (q (q (q (q (w 0xb0c1bb81db0296 0x1f7418a872f00ba 0x97e12f829780a6 0x2ec6048297029d) (w 0x52402982c304be 0xdf423b405380ba 0x526031866080bb 0x1d4a12fc4550bfd)) (q (w 0x98432942979392 0x340048ccc84c3 0x17540ed81688013 0x8ac10e898f188a) (w 0x15942f3805f138a 0x272c1fe8261026a 0x1564207840b07d6 0x26d447084270b8e))) (q (q (w 0xeec34f825f0bfe 0x272c1e985e306fa 0x2a7c504840b095a 0x23841f581350aca) (w 0x97c2ff89b50d3e 0x178c4cc4297852e 0x27440758a508587 0x10fc07a834d0586)) (q (w 0xa5c5128da70886 0x17fc12f81350aca 0x9844da88e107a6 0x1a7c1f589cb07fa) (w 0x5dc5b0822a84c3 0x38c4cd82d31952 0x26042f385e31092 0x2a6c28484eb1342)))) (q (q (q (w 0x20f44eb834d0fd2 0x159454f89b5153a 0x110c07a869f026a 0x12d421885cb084a) (w 0xa5e12f85ff04c2 0x1fa442385fb1089 0x2a7c25a8a9d107a 0x1a7c4da81350aca)) (q (w 0xb0e13085ff04be 0x14240e182c7075a 0x20f44eb80171536 0x3d414b815f153a) (w 0x10c42e584250886 0x26d41308af5096a 0x97c09a8565153e 0x28aa189c69f0bfe))) (q (q (w 0x3454115805b047a 0x266c1698ca902fe 0x5c14b815f0626 0x10c422185cb01ea) (w 0x179c2f18345084a 0x142427589a115ea 0x20f44eb834d1536 0x159454f89b5153a)) (q (w 0x12d434f85ff026a 0x57a00bc25f04c2 0x5fc16788d9010e 0x8dc044405b8132) (w 0x16c169800f02aa 0x221c0af405b8132 0xa240bf8243010e 0xa5e04c85cb0b3e))))) (q (q (q (q (w 0x16c166884902bd 0x26401482c3052e 0x12941a58ab1079a 0x1fa457a8981002e) (w 0x2a6c2848a9d107a 0x2a7c4da8261096a 0x17fc12f81350aca 0x3d4551405b8d3e)) (q (w 0x57c121844302fe 0x2c03e807f0832 0x2ac41e6809900b6 0x142400b834b094a) (w 0x2a744c08a9b107a 0x2a7c13084b515ea 0x26d409a856504be 0x267a00bc69f0bfe))) (q (q (w 0x2b3a02dc2d1059e 0x1a441c741358a12 0x4d609a85cc84bf 0xeea130ca3f0905) (w 0x1941dd429780c6 0xb3e1598cf08587 0xb4625a83d30775 0xb42169c10908ed)) (q (w 0xb461be8e43091a 0x14a189cbd707fd 0x5c1ff43779a36 0xeb63ee822a872f) (w 0x1d22241c0051d59 0x186c0e844ad9b76 0xddc1ff41d186fe 0xfbc2af437f802e)))) (q (q (q (w 0x12ce24688dc895f 0x12ba2cfc0850fc5 0x136c2e344af847a 0x171c52185cc89b7) (w 0x186e29b83fe8bff 0x6ee10d81bb0431 0xffa132c0bb04c9 0x6746c546918a72)) (q (w 0x13de0d784f68d3f 0xf3a357c2b5132d 0x150c1ff47cf95c2 0x20de2a0831c8fc7) (w 0x21de2ef851308e9 0x221e187830d1081 0xffa253c4a70e2d 0x294079489f8bee))) (q (q (w 0xdda052c409014e 0x2d5438b40a782aa 0x1026119898881e7 0x22ae1be85410775) (w 0x3672456ce430e49 0x115441e48bb869a 0x3e401348db93ba 0xf3c0da8097002a)) (q (w 0xd4c2e6837909ce 0x245a00ac4630a06 0xffa013c1451a36 0x3e670a80978ffe) (w 0x3e41a9ce6906ed 0x3e60cd80170ba2 0xde608881150c71 0xab2231c017012d))))))))) (q (q (q (q (q (q (q (q (w 0x7dc6e148dd81f2 0x23d613f821917d6 0x86411083310ea9 0x3e40ed88dd0562) (w 0x21cc1bb4903802e 0x18641ff49039206 0xd4c3ca8627010a 0x240c12c863904a2)) (q (w 0x259470888dd002e 0x2e5444a491781f2 0x254470a83fe92a3 0xd4c4b281850c32) (w 0x370c0ea8d8b002e 0x94446e89170596 0x3e448182590c72 0x318a46ec0f9055e))) (q (q (w 0x24945f549038372 0xa7c1508dc31206 0x1ac122490391ba 0x245e0ed8c63043e) (w 0x5dc0ed803905e9 0xa7c150801919fa 0x245a4a9c27f11ba 0x249410f491782f6)) (q (w 0xa844818953122e 0x4aa481c8dd053e 0xbd40a683790072 0x174c31388f512ba) (w 0x237414f82a10f2a 0x53648181d502fe 0x1ffc17a840706fd 0x257410f88950546)))) (q (q (q (w 0xddc4a7437991ba 0xde403f807b0eea 0x25740a68abd0c72 0xdfa1bcc7ad11ba) (w 0x1a9a313c14d118e 0x7dc6e1830d192a 0x66c0c887ff0c4e 0xde417b82e7054e)) (q (w 0x51c3da8e110f06 0x5342e885d30f72 0x85459b41478f6e 0xde646e81db029a) (w 0x3894313c7ff06fd 0x1e5410e82a719b6 0x38440ed8d7903aa 0x23740a685d1030a))) (q (q (w 0x189a1bcc14706f2 0x76c6bc83790336 0x51c46e85d11c22 0x3940768638828f) (w 0x32aa463c8dd06f3 0xa8c17a8a01050e 0x17440a3814d11ba 0x1ec44a8005080e)) (q (w 0x1ec10f88c703b6 0x189a0a3c8c703b6 0x18644c942879c2a 0x1fc1a687830eea) (w 0x225427485d300be 0x76c3d68185050e 0x5344f18147118e 0x100409e40f981f2))))) (q (q (q (q (w 0x1ecc24986a4828f 0x1d0c15a872e829b 0x5c19886b6850f 0x42439f462786ee) (w 0x156440248c78f06 0x3ac5b089b312c6 0x145416f480580f6 0x17e62fc86908a2b)) (q (w 0x1d8a348c23b163d 0x237619a83390a32 0xffa47ac5ab0159 0xc9402b49039aee) (w 0x245e3e38d5e864b 0x20524a9c8f507fd 0x3a4410c895b846e 0x3144301495d84a2))) (q (q (w 0x257422a85cb1b2a 0xa8c0ed829f118a 0x212a4b0c06b00fe 0x89c4ac484b86ee) (w 0x25c60768e5492cb 0x13542c784050005 0x21b435e85710aea 0x1b2435f86b90ba6)) (q (w 0x2574115854711ea 0x1b0c40a81e303b2 0x11bc36684eb0a12 0xa8c128824709b2) (w 0xa7c4628971005a 0x2572001c25b00ae 0xc2c6c041d983b6 0x1d443d586a30cba)))) (q (q (q (w 0x13564a98405802e 0x15c61bb8017047e 0xac03683ef013d 0x101406f8c61009a) (w 0x337c2b8837f11ea 0x141c00180050b96 0x1364284881517ae 0x94423783770456)) (q (w 0xa7c46281d904b6 0x1352026c2a312e2 0x134421834507ea 0x20545eb80170006) (w 0xddc11584d90a12 0x25c446281d908de 0x944151829f04b6 0x365421986028007))) (q (q (w 0x27e22a85ca809b 0x31a40018051009a 0x1364284881505e2 0xa7c462825104b6) (w 0x14a001c2a312e2 0x1461ff804d8632 0x142001c0eb0005 0x1f44504051802e)) (q (w 0xfd63ff805085e3 0x25844b881db1899 0x109c20c440592e2 0xddc202822a8867) (w 0x367c19744d581d6 0xf4c4ee45718eaa 0x34742b88c250b1f 0x10fc1e9857a8d7f)))))) (q (q (q (q (q (w 0x1dd22bdcd7113ba 0x13ac35f857b1792 0x11542e58cdf09b2 0x89c6098b7e8af7) (w 0x15ec36386b70d9a 0x365400184d51ae2 0x94407584550b96 0x24c400b829f04b6)) (q (w 0xa7c22a85cb0c06 0x10cc2e544d58006 0x6145b9457b95b2 0x1eac1138cb88c07) (w 0x23d470a8e1d0ea2 0x13ac00b83ff002e 0x8ac128829f09b2 0x232c12d80eb06ee))) (q (q (w 0xa8c3018003080a 0x1dfa001c25b09aa 0x349c02844059c86 0x1afe0c783fe89ab) (w 0x10b240ac37b0359 0x350c0fd442d89fa 0xd9c0d8486d8302 0x22861638dc686cf)) (q (w 0x9542cc88ef13b1 0xc941ff48c5858e 0xc5c0294325828a 0x840ed8b5091df) (w 0x22dc60f81689263 0x2d7a45bc087043a 0x254e091811b0b3e 0x294c31088171d61)))) (q (q (q (w 0x1bec091811f0236 0x258602b86f9062a 0x1bec12c8817101d 0x1c044b08cb3062a) (w 0x1be647780570df2 0x1be237dc5d10e51 0x167c58d46f9809a 0x167e2e9887b10e6)) (q (w 0x1c0617a89270489 0x205e1f58cef0e4d 0x2c5c66389311609 0x1c5c34a8493102e) (w 0x1cb438e859f02a6 0x1c6c41c87250ba6 0x23bc02b83150e2a 0x11d22cfc6f90406))) (q (q (w 0xdec075887b01fe 0xbb4157481792ea 0x21ec43781991b16 0x23fc13687349263) (w 0xc5443d89ad1262 0x24c6075826d810e 0x2dc6594817902e 0x21c661887b16be)) (q (w 0x9140dc8cce92c3 0x87447f81d505da 0x330c43d81991b16 0x1cf2176c961010e) (w 0xa8c380485190a2 0x47c0ed82f11252 0x2144178c873116e 0x205c1f582ed0016))))) (q (q (q (q (w 0x15c043859f062a 0xbc2380c0530df2 0x1cfa178c00b010e 0xbc4328873d18e6) (w 0x1be418a83d307d6 0x24c402980570b3e 0xbc637c80570b3e 0x330c17683eb04d9)) (q (w 0x15c043859f05e2 0x9b638084930df2 0xbb62cf80eb00ad 0x46c31e81991765) (w 0x21ec0a9869710e6 0x21c18a826d05da 0x9b637c859f00ae 0x1d14043895310f5))) (q (q (w 0x21cc3a242ed862a 0x1732176c31505da 0x3ac17642f19086 0x1be402b859f04da) (w 0x1cca136c05702ae 0x1be42cf826d1cd2 0x1b52136c31500ae 0xdda176c01900fe)) (q (w 0xffc136c26d028a 0x2c4231ec8f50b3f 0xf3a37cc8410322 0x1dca1d0c3d10742) (w 0x13744ff47018396 0xe00182ac902f 0x30ca420c01b1bd9 0xa9a428c34b1192)))) (q (q (q (w 0x14242b040038006 0x6541658002916f 0x23262658e46832b 0xe22164c2c91111) (w 0x16b44f34389876a 0x1f2e2d687ca9113 0x39ea23dc44d08f5 0xf9400a4931823e)) (q (w 0xd0e1a18d50802b 0xf1a4a9c0071ce1 0x180442743c7800e 0x106e2a4841a909f) (w 0x1c12331c1d70cc5 0x14ec3d349618a92 0x207629c881c8f4f 0x15ca4afc00712bd))) (q (q (w 0xd040c645738b4a 0x1d9e3008766831b 0x268a48bcca5122d 0x23941dc497191ca) (w 0x23962668a9a8773 0x3b3a104c3270411 0x2d41c649798682 0x244e2a38912871b)) (q (w 0x3c246fc60111bd 0xc9c3e940f1862a 0x1f4e18a8396864f 0x212a27bc4c109ed) (w 0x14164484b9ae2 0x59630081648593 0x15c228ac5e30a29 0x13345594571802e))))))) (q (q (q (q (q (q (w 0x180600b87ee8bc7 0x16da269c4cd09a5 0xc5475145b78bda 0x1fde18a87f68fdf) (w 0xf32168c54105a1 0xcba03bc3ed00ee 0xc6e18d898b802e 0x25e240ec5a71039)) (q (w 0xc8c48949798692 0x11be0bf846e8647 0x2992489c0b31731 0x46c602498f8bee) (w 0x16c607285b09337 0x16da300c0530c01 0x2ae442445b78bd2 0x2686033822a9093))) (q (q (w 0xc9a4d1c2210635 0x247435949a7844a 0x88e11184f6923b 0x2cca1f1c3e31655) (w 0x2e541ac80051c3e 0x10fa27bcb7916e6 0x15b44d249b58afa 0x214c3c3456d88ee)) (q (w 0x26fe3df86ab0f62 0x2716684806310cd 0x1b3240bc36d102d 0x19433043c18782) (w 0x23a40c088429393 0x7f40fb855f07e2 0x27840bf8c6504ba 0x27841738d8902f2)))) (q (q (q (w 0x10fa474cd8902f2 0xfac1f8836107f2 0x6640c08a7508aa 0x23a40f9855f0432) (w 0x7ce6c481fd03ee 0x1ecc3c480010e89 0x1d0a000c77b0d9a 0x22120fec6750582)) (q (w 0x2c7a0d0c1a10366 0x1721fccb15037a 0x2f04104405d8212 0x6cc4f848e99a42) (w 0x4ce01c81329397 0x2746003800b0115 0x1eaa4ebcc570f11 0x89c2f2478f8f1e))) (q (q (w 0x11046ce87da8bcb 0x247436549e387fe 0xa1e1438714923b 0x1c9c3aa82b50f6d) (w 0x1c542d7873a93cf 0x27f617f8e3693e3 0x1a2c501c5a9072d 0x8cc3244a078ce6)) (q (w 0x28ae35b8a138d8e 0x28ee36380670ee9 0x3692520c0d70179 0xc2c3a24a4391a2) (w 0x50a44dc89b0d2e 0x1a32099c0310266 0x8ec4ad49419282 0x1de42a287a892b7))))) (q (q (q (q (w 0x13be277821e94a3 0xe5a529c3eb0549 0x14e43a84a5580a6 0x339c3de4a5d8eaa) (w 0x10ac3e3848494c3 0x1216113822a8857 0x1b2a45bc23b116d 0x322531c66b0582)) (q (w 0x3261a8890f1d92 0x57a532ccf31cdd 0x3a7c4954a678c5e 0x29d602b86cd0d6e) (w 0x29f635986c30b5e 0x1adc02b892b0d99 0x1172495c6c30b56 0x3a7c495445d88aa))) (q (q (w 0x15c480855e9503 0x174435a82ff002e 0x1adc54086c90d9a 0x2a0e69786cc9203) (w 0x10c44b486250b95 0x14c454a84250f9a 0x31bc43389dd08aa 0x231435a89011506)) (q (w 0x1b0454086c90ba2 0x240653e86b704f6 0x306c1ab82130485 0x1b3427e8d2f0d6a) (w 0x2b141e680990d6e 0x24040df84fd03f6 0x240629a89dc86af 0x236a4b4ca1d03f6)))) (q (q (q (w 0x25a44ee89710a0e 0x35fa1abc6c106ae 0x1cc11586490396 0x1adc02f8057198a) (w 0x71c13d881080e7 0x2046561825d082e 0x3314115854300e5 0x3b24426407380ae)) (q (w 0xd6450d8425025e 0xf3c1d1896a943b 0x25ae360812f079a 0x174440880730d69) (w 0x287450b40738d8a 0x218c2d784550d86 0x25aa039c0730d66 0x25dc50d418d831a))) (q (q (w 0x258c1e783e50f8e 0x1b040c68dc106b2 0x1ada039c6c100e6 0x37042e3858b1926) (w 0x114c1ba83850d1e 0x126424b849b0d9a 0x1b0403980931302 0x123441d4073891a)) (q (w 0x1b04579868f0d9a 0x2aac433418d8d6e 0x228427e886d0856 0xe1636086c5031a) (w 0x10ae27e842b1539 0x1adc185805702c9 0x1b1c3668af30d1e 0xe1636083850856)))))) (q (q (q (q (q (w 0x1b343478a330d6d 0x95461044978d96 0x33e241dc3fb039e 0xac441d822b1646) (w 0x1b3434786bd00ae 0x125c36486c5031a 0x1b044c08af3070a 0x5c1964385891a)) (q (w 0x1adc1858057092f 0x1b0457986cd0d1e 0x25f448e4385870a 0xc2c0c684970562) (w 0x1b3424680570bf6 0xe143608af30d1e 0x1b1a0c6c6b70d8a 0xe1636680570bf2))) (q (q (w 0x23d402b8e9f07fd 0x1af600b818d0d86 0xee21abc4b106ad 0x12c40c683570b36) (w 0x6342fc86c286af 0x1cc02b86cd0d8e 0x291202bc6bd06ae 0x14dc39e418d84c2)) (q (w 0x259c3aa44b18e7e 0x37fc1ff459b802e 0xce01983768d7b 0x1cd40818d030d2d) (w 0xbf43a4483b97ba 0x36ac38e48638d3a 0x25ae1ee8c7092cf 0x21341e7803d12f5)))) (q (q (q (w 0x20ac3aa497d8fd2 0x28762e780929057 0x2fda53ecbf71bfd 0x17440564a81800e) (w 0x159454f4a858b5a 0xe541cc8518950f 0x209c1d481be872b 0xd2c487852a8733)) (q (w 0x14ae26881b08a33 0x209e2f685e11749 0x25221cec39d0095 0x1cea148c1cb0522) (w 0x1c92546c73d0972 0x8c2414a9b97ca 0x120e043821f161e 0x13ea551c9ad1381))) (q (q (w 0x3742c688f90c6a 0x92c3ad82f70c0a 0x2ec2ba856f05ea 0xd941a684470802) (w 0x12e45e78b4f035e 0x7940c586d90e9a 0x53c02f83231242 0x1c5c2d680530456)) (q (w 0x329a0c5c7510ea6 0x277c0c588471382 0x62e0a7846b0aca 0x14c00b89c11151) (w 0x28345ff814e835f 0x16b40c581af03cb 0x11ac2b289df0e2e 0x13fc1ff418b829e))))) (q (q (q (q (w 0x14c125c017035f 0x62c31ac87b09f7 0x18d20c5c7170b5a 0x7943a846358b5a) (w 0xec31a822b0646 0x1c5c4ef818b038a 0x17c235856500a6 0x28c447e418b829e)) (q (w 0x83207dc97b01f6 0x85411587530a86 0xec0b58cfd030e 0x277c02f8053038a) (w 0x53c23585650316 0x1b6c07d8bfe8317 0x13ea07dc00b01d6 0x3ec741819b1bd6))) (q (q (w 0x6d417a827f17b2 0x17440c288f104b2 0x23b207dc80f0036 0x30c43ac41b58926) (w 0xdf406e85f508aa 0x1d5c02980170e96 0x174c0f2c5490ea6 0x21ac07585d10eb6)) (q (w 0x3ec02986110456 0x7943ad40fb901e 0x14c308822b01d6 0x3ec54585d310d6) (w 0x3ee07585d1101e 0x1d5c07d818b0f2d 0x295207dc0eb0ba2 0xfac690418b8c2a)))) (q (q (q (w 0x5c49941e587da 0xc8e3ac8053041b 0x126c35187670f55 0x1e942838d6c8c23) (w 0x1a8c421830b0c22 0x126c24c89810f56 0xc6600b83190f1a 0x1d4a24cc3b50b3d)) (q (w 0x283a308c0171292 0x9b4189437386e6 0xed4136822b002e 0x18d62e881848627) (w 0xe8e1d383a3139d 0x1b6639d8d570f55 0x323a3a6c2b11a99 0x1475a4767800e))) (q (q (w 0x21ae22a83068f2f 0x1dfa454c01911f5 0x18f2171c6c305c6 0x3a3a31ec017076a) (w 0x1fc16c48ed921e 0x8dc10c48fb800a 0x112506c19903aa 0x26b41c1804f054a)) (q (w 0x34bc631404f80da 0x1fae0bd87ea935b 0x32ea507c0df16b1 0x1a9252ac4e10382) (w 0x11bc4a64aa58a6e 0x15946e8890709fa 0x31bc21681ba954f 0x1c72555c2b1038a)))))))) (q (q (q (q (q (q (w 0x176c28b84770b9e 0x2a4555872b0b6a 0x187455380ad049e 0x8cc15886090e4e) (w 0x7241358221045e 0x2dc46898391065a 0x2e94115871f0da6 0x17ec1d9831505fe)) (q (w 0xbfc2fd83b3051e 0x16b42e780ac845f 0x1d641308a42849f 0x17b46ee815502a6) (w 0x1b2c135c5a9051a 0x8cc3a9432d8b52 0x163c1dd45b58cbe 0xed4049832d0bd2))) (q (q (w 0x17ee2d680ad08d6 0x29ba304c45504d5 0x18761cc834b0aee 0xd2c1b489b514dd) (w 0x28f42ff49b5944e 0x6e427e89fb0afa 0x8dc66e457d9b4e 0x6e42be84e10806)) (q (w 0x133427e84bd1b4e 0x28d44fd84cd0c3a 0x2b4146826b0c12 0x26d44fd426b8b5a) (w 0x32941cc8843146a 0x33545d1457d89fa 0x15dc201461d99ba 0x13340dc861d046e)))) (q (q (q (w 0x11546d389fb097a 0x16b4056828d0afa 0x2dcc2ac87ce8afb 0x37723e7c3591366) (w 0x3764084828f05fe 0x2b414687590b9e 0x16a42be86cb0b5a 0xbfc147426b84d6)) (q (w 0x8c400f8a7a851f 0xd2a118cb7316f2 0xfac6fa457d8742 0x12a62548092936b) (w 0x12a448787c71459 0x18946694a278126 0x25bc48785970b96 0xa443a8496f8f8e))) (q (q (w 0x17b42f082370456 0xa46110826b0b5e 0x28b62e586250b11 0xd2c68582910be5) (w 0x142451685970b32 0x1eac30f827b12e2 0x25bc21f844306a2 0x16bc3c6824f0126)) (q (w 0x2b416e826b1002 0x200422a828d0b5a 0x1fa2148c28d04d6 0x1b0a1d1c3a31086) (w 0x25dc1e6807d073e 0x243c1d186310192 0xa442008417081a 0x1234127860d0126))))) (q (q (q (q (w 0x16bc3c685ad015a 0xa46146826b1002 0x10342cb8a2d0885 0x210c13d8a4f0747) (w 0x142409a496f8f1a 0x25bc1f089dc826b 0xb742d680ad0b5e 0xa44146826b1002)) (q (w 0xa344ee88008a13 0x2752148c26b0522 0x115447083f7081a 0x149e1a0852692df) (w 0xa421b5c36b13a9 0x14242d7878d12de 0x16b4056826b1002 0x24ec351426b851a))) (q (q (w 0x1d444fe8de68523 0xdac200829102b2 0x1eac30685e113ba 0x16b4056824f0126) (w 0x11542d7828d1002 0x2002148c28d1002 0x24ee146850988aa 0x171c19f835106e5)) (q (w 0x2004135893b0cb6 0x93e148824f051a 0x178430f84b31a9d 0xa443c6826b0dce) (w 0x165c2c585af0f56 0x2b41468801049e 0xa3440084550b5a 0x131c3848e1e849f)))) (q (q (q (w 0x1ee411986668523 0x17b42f08d390662 0x12ce5aa864486e7 0x15f227bcb8109ed) (w 0x17ea2bec3591702 0x2d7c371805f06fa 0x10342be45e1828a 0x137410f45fb9436)) (q (w 0x166400485ff03ae 0x110c21f8a2d147a 0x2603d84cd0a0a 0x166632c89b70c8d) (w 0x8cc2da86670cae 0x55c0a983291a9a 0x16bc2f6807b0bf6 0xac453885cf04d6))) (q (q (w 0x16b405685790b96 0x18240a2832d049e 0x19042f086de8c3f 0x121c30f897b0bc3) (w 0x93c2e78609093e 0x1d5230fc5ad015a 0xac430f815706e6 0xcb413585790b96)) (q (w 0x16b40568609028a 0x286c00485e08c3f 0x182424f84870c3e 0x93c2e78145065a) (w 0xa342d680ad05ba 0x15dc26d843e8013 0x51419680090b02 0x16b40568609049e)))))) (q (q (q (q (q (w 0x103461783a28013 0x136e51f8a588747 0x1606338881f0e21 0x14c18b86fb1661) (w 0x1c3c2e8813e8bc3 0xcc30b461f809a 0xddc2f0861f0df7 0x115422b85808bc3)) (q (w 0x9b41be85f50892 0x134349849300a6 0xddc37d80eb0e16 0x1caa2c0c5e1009a) (w 0x17d4224845509b6 0x301c24985e1014e 0x14c18b872506fa 0x234a053c26d0b02))) (q (q (w 0x13a410f802103b6 0x1a4e21d85fe89b7 0x13744aa470989be 0x36c5fd857b0e12) (w 0x179c235803301c6 0x64c603830b0926 0x614053814b09b6 0x14c18b85e10aca)) (q (w 0x16043ee83771662 0x136e0a98376814f 0x76c44a40a7814e 0x124c456826c8b03) (w 0xc5c07f84db180e 0x251a2f0c35300a6 0x1c941be814f028e 0x29c13683b50bc2)))) (q (q (q (w 0x124c1bb8053062e 0x51e26d8353180e 0xddc0a5800505b1 0xddc1a98147160e) (w 0x51e0538053062e 0xb663fe80eb06ed 0x9b41bb818910e1 0x1786721826c8313)) (q (w 0xddc2f080ff029d 0x17840408ca08bc3 0xed41bb82d90312 0x11ac18a8e4f0ffa) (w 0x9b402984db028e 0xc540a3873d014e 0x257c1008ca6828f 0xed41bb846b029e))) (q (q (w 0x4fc02683ad04da 0x286402941898aca 0xcc0c442d9828e 0x187c0a380a705b2) (w 0xcc44140a7828e 0x29c08d811f0c42 0x4fc02683ad06ee 0x277c40740a7828e)) (q (w 0xed40758953194e 0x4fc02683ad04da 0xef209fc61f0aca 0x51e02f82131af6) (w 0x58c0b389a50dd1 0x2dcc1ac87f482cf 0xb6629b83b28313 0x1ea21d6c90d07fd))))) (q (q (q (q (w 0xece29f82190336 0x123c51c80a91a25 0x390c169834f0922 0x14fc1da837d13c6) (w 0x1fc31f40a98212 0x2a2235c811069f 0x1d0c3df878705fe 0x1b2c1bb85d10b9e)) (q (w 0x1ea43ac80170f36 0x11ac3bc805f0f62 0x2a0431f40a98f76 0x11ac054807b01d6) (w 0x1743c340a98f76 0x1b2c3a187790802 0x21040428bf51c66 0x1ec43dd80a90102))) (q (q (w 0x71448482210436 0x5c3d88b71065e 0x2a61bb82dd0eb2 0x3232235c0ad1205) (w 0x29c1ff4491814e 0x1e1405387bc89b7 0x178618a87410ba6 0x37bc1ff4207840e)) (q (w 0x81a2f3c5e1015a 0x179c387461f92fe 0xc13345e792fe 0x172c45e891304fa) (w 0x11aa133cda713c2 0x1f3c3da446b8bc2 0x179c72b8537112a 0x2532310c7af030a)))) (w 0x15643da4709841e 0x395c29b88a909c6 0x843d781851aee 0x7e2f38c1f003e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36225641522078761540078312358022660143),(1,1121499123901980838),(4,788217353950683191),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1226679837741495613525919272475096149085470754),(10,136904701501641),(11,129),(15,1089954132012187759),(18,4058765631409378418702),(19,4722659249284775665693),(25,1515583),(38,516143),(39,936862535705043083),(40,7919747119),(41,524351),(42,4612194985665601798224),(43,121509457936414),(45,9187505471138766872729),(46,3948013104425213583391),(52,824246152782291087),(55,108864201736338),(57,8966198605240050049054),(59,113813010768017),(73,133605495619790),(74,9150670554525783654568),(75,1080990362997014590),(78,69521204549132506755227802),(79,16712106168),(82,102158438011447923307905049),(83,8389353535),(84,5030607089437871499056580351451162),(86,16241320050),(95,3394610770115943407635),(100,8892357580805170077835),(101,932332544376094855),(102,101167352160403),(108,9150409306712719835270),(110,716141066470514752),(120,3947959048583220944910),(121,6715177854910064934929),(124,1080966727188471920),(125,842273746303795264),(135,1026941126128033995),(139,8929264587446643253417),(140,707150362641645626),(148,74962256293718157952106630),(149,8043492070650799120522),(150,66800715536541482602315915),(151,125358554357967),(153,36558191914900458220800452084559372427),(154,1121528812863619241),(158,50583642456138),(159,8486484154293343699007),(163,574474000225434803038468046927),(164,8855085735304879136783),(166,85769021268059),(176,2454431560583041301546289728946210),(178,8523219982912391200828),(179,6107553827),(180,91819019944070),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,1982691),(196,69823804992964681522307210),(197,136354877784128),(198,5030634340138847840967907363790910),(199,15436726383),(202,1121499123834757255),(208,8892371075109162901638),(209,4612231018861204095058),(210,1035927981128999046),(211,1035927981531652230),(212,126457662636143),(214,562999986166915101),(215,927811899901870142),(216,297137347494716231541116469282),(218,65287528845420871700570141),(221,8486322025807343861928),(223,1121528813870252208),(225,118761551487123),(227,1094501716937072787),(231,1040432681274720431),(232,262466865186225998015146319882),(233,10994736881380184383498),(236,596756014607177867081553330315),(238,102266259734699),(239,95669055742090),(240,102266125508746),(242,114912857038895),(245,56221470790647125033336846),(247,1121515066753458342),(249,9187564020133751349421),(252,1080961228623446157),(253,1121528813870252205),(254,9150422813657874776121),(255,1031424380426772503),(256,101167351849095),(258,4095469951328608182298),(259,133049497829486),(260,4058499894839557218318),(262,66528171900990),(267,1022375945392742442),(273,2271889873847502041422045460684834),(277,11677450286),(278,123616834470152191827386402),(279,450647957290506994339308322833),(280,69823878815969773849264296),(288,1121528812259319953),(292,74960116115567355575648304),(293,113257617031230),(295,126451823632439),(303,981903479982874762),(304,136351656902713),(305,1089973376620331187),(306,1089987120515678387),(307,5050919227134030513600115477119110),(308,14496686215),(309,132499137585207),(310,639039),(313,19940793260981850140194676532354359330),(314,981871590654828571),(316,103916131229862),(317,1884387),(323,1116994974383554617),(327,4612221982521132769306),(328,73450766959787202829738143),(331,4058644027621966602257),(338,114363102224523),(353,4058644027621966733329),(356,7674777888649368551563),(359,4243043903368260165654),(360,7969475375035735818254),(361,409872651033993247),(363,136351858475160),(364,576525631073640507),(367,32989308665898),(368,563016478237351991),(369,4665493998454194715584839088037935),(370,3948013091778883608607),(373,109412078534791),(374,62568626568112847784632374),(376,1121523865866567864),(384,72542411870109318009708570),(387,118761148833927),(392,72845455256518530608226440),(393,126457730154614),(394,516155),(396,75264118768700493536960559),(397,35738154827807),(398,4058770143805837008938),(399,62266173752288553118916752),(400,136351656632426),(401,136347160264768),(402,576525630871887903),(403,4058499894839557218321),(404,1080983767805853755),(405,4722659249834531618863),(406,136347428249630),(414,9150670554527931392200),(417,136905372541104),(423,74961038556363733322481784),(425,102816619552831),(427,1085489019654225950),(430,1040455772629491847),(435,297137347494756763937762803746),(437,1035946675645587662),(439,414381198463688735),(440,136905439715529),(441,8855085739152230539320),(442,133606300934345),(443,1294399),(444,1080964526017429616),(447,10604167278),(450,1080950779907203102),(452,16107036751),(453,1040456872140914830),(454,8117553794013985955987),(456,68723839295536),(458,495454789460172877),(459,7919747134),(460,1121528813870227632),(461,576525628791570479),(462,9887873682463994781706),(463,414381199000559647),(464,113813212414094),(465,75264598438096210235138234),(469,101712812056624),(470,9150512872459974131774),(471,1080966175620038714),(473,614073574335838122981802762347),(475,941312800562167878),(476,9150670557827942711496),(477,495439944778072078),(478,495439944778039310),(479,495439394686681102),(480,711647914283884559),(483,1035948324644380819),(490,563012082808250445),(497,1026937277165740167),(499,132505044328590),(500,8412670174545636294795),(506,131956831338543),(508,1040455770481967273),(509,1040432681274704047),(511,70376663924798),(513,9187564043226314096814),(514,69521277890198556306432026),(515,8855279415932480438384),(516,4722875425365625643025),(521,9150666051479267909830),(525,360331405596942367),(527,56220843466242280026202143),(533,75264561580636860640370888),(534,1121528813870055600),(537,1103514964244193426),(544,1117019165250478158),(549,4722929496600848326685),(552,14295441555),(558,1121521666239365320),(559,1121529914053157077),(560,1121521666105114777),(561,131956831338558),(562,361522017892742082341798158395),(564,9150148073741452050492),(565,133054732435570),(566,132505044336838),(567,9187568552323835166893),(568,3947959051882494025745),(569,8043483010668542902303),(570,50583642390554),(571,50033282596890),(572,986407079811612875),(573,14564294776),(574,133055739748507),(576,1121523863920246935),(577,69521278340602505079373983),(578,783688461932019761),(579,133605159592083),(580,702630265642000443),(584,4722929497701433958479),(586,75263602093174967797030929),(587,35738289143864),(588,113808044376174),(590,1026942225773822109),(591,127008089825415),(592,5313225301460251009071),(594,72846193328982499582673052),(595,8855364996969045753910),(596,1094501717876883664),(597,4243016880121228550169),(598,1117005969499996217),(599,1085497266461335697),(600,131953878491194),(601,45944494370661217180540952),(605,136355885498580),(606,9187573055923462799541),(607,3947959048583220944913),(614,16711983320),(617,75264561576132710787383496),(618,13825392687),(619,8043492070644423024682),(620,1121529363692978356),(621,576529479699906651),(626,75264192600716640591093934),(631,7637758287067730985106),(632,8929061901823307538601),(633,8892393607397661745211),(634,4612194984015260295197),(635,69823804965943084227870822),(636,6789226074074862731402),(637,13825392704),(639,13825335360),(640,9187564043223428407462),(642,1121523315976298665),(644,126458401308791),(645,119860592762970),(646,1080992019110232232),(647,1117020816129196200),(648,1040451924338589843),(650,37783212007540648862769202),(652,75264524628591471295561904),(659,1121529913314812110),(660,4612231017211802509372),(661,2434183813904509724143495172907042),(662,1121528813870399686),(663,2312459644815663473045342135771150),(665,16108069036),(666,15906611372),(692,38690238431651101231513651),(694,284758551158975401028275748890),(696,1080949679992586288),(697,563016481592983602),(701,9187568539678109270162),(702,8523350638987691802726),(704,8523238035801190285451),(711,16711909457),(713,170161290326065379612711287315088955375650),(714,6863017558368784269427),(716,539789010548616072404778049552),(717,74962256289150782220533808),(719,70376663924814),(720,562985691509096496),(721,1121523865262686420),(728,1035941176275222675),(730,79172421369905),(731,38690090875724454735388720),(752,16241279039),(753,75264561576132710451806408),(754,279807698286494396312000520223),(755,16241770610),(757,75263601840979986606424121),(759,136904567079064),(761,132505983885488),(762,972859989058871370),(764,563014832191496254),(765,73450766910242108564684902),(767,9187523502580377649304),(768,136351656558656),(769,133056410804390),(770,15089887040847405711394),(771,3318029),(772,119307682897975),(773,2312459644815663563120083932143647),(774,1035947773277429850),(775,932341891634380939),(776,64875481489455),(777,11031603344631304355874),(778,136354877857856),(779,1040432681274695839),(780,16107815023),(781,576525631073640510),(782,75264524642111064458494120),(783,16241279086),(784,73147649835962182887424111),(785,711649014735487006),(786,102266997989527),(787,86865177083934),(788,15052993570294320398402),(789,9150422816962517073967),(790,3187027),(791,136901480038553),(792,1035908187906162790),(793,75264192533107112520720444),(794,1859771),(795,1089951383434608754),(796,1080944184179867760),(797,38690238458687544080433209),(798,133054799396967),(799,1116972981198831736),(800,80273610948714),(801,544971292731129894),(805,4612167936026263920666),(806,562999986703556637),(813,9187577558973267247304),(817,1085463729074856075),(823,684627416971264024),(840,1085494515534741673),(841,75264192456577260037800087),(847,1040445325121503367),(852,96768768565387),(855,544971293200973879),(856,644073574545883183),(862,9150675058122189291582),(863,1035941172583776318),(871,34760676084064395415216207),(872,824241204979908742),(874,819735405792378934),(875,837749804301860922),(876,8486340005566337261615),(877,8486326530506415587462),(879,927821796849270862),(881,981864992377716826),(883,1080990366620901488),(885,8597218666330316988586),(886,134706416525492),(887,64878769872943),(888,1117024664419229808),(890,3800385093794521276433),(891,98967590600828),(892,68915634731086982579347628),(893,1040432130981879871),(896,927784408151613483),(898,4058639521273291857951),(899,1117024664621359281),(900,8892375574860365389991),(902,616566985868164852638689968280),(934,833228057833095216),(947,8929061901823173116039),(967,126456052023415),(969,74961887021007882399752251),(971,932347389729431687),(979,508950193299922958),(992,133605361385670),(993,1094500067804045462),(994,131956832059503),(995,125359158403281),(996,113813011112078),(997,133051511136311),(998,1094498969097773234),(999,8892371099300633428145),(1000,131956831797359),(1001,7919747131),(1002,6899911046515867697290),(1003,47152719132924158411276319),(1004,1040455772025577647),(1005,136354877857898),(1006,12215238719),(1007,6899870504772298784910),(1008,8486484160886587252763),(1009,576525630670618671),(1010,6752183903911110189082),(1011,74962256293719262832951494),(1012,118761216139399),(1013,131953543487632),(1014,8412692695292820635790),(1015,55313890847087888066633754),(1016,508942496181977135),(1017,1080949679992578107),(1019,571983612963129092403693584443),(1020,576496490391207965),(1021,1121528813870244013),(1022,102266795728959),(1023,16108011631),(1024,136354878374007),(1025,481917598943272974),(1026,596756922740496699993739157643),(1027,102266258858047),(1028,981898531575742554),(1029,113812742217870),(1030,282280554095039643588122443794),(1031,100615985512590),(1032,133604555808915),(1033,544750442628953973734476218508),(1034,914299449940336669),(1035,131957033328807),(1036,132506722082992),(1037,8486475166338696528006),(1038,544997684231585830),(1040,7342299581281179262993),(1041,72846267160992591470190726),(1042,136354878759031),(1043,535964093811908625),(1044,132506990739663),(1045,72540862402179761428758575),(1046,1044962122311065775),(1047,9187564043226314105007),(1048,68308736531263476317208622),(1049,65892213116164768994426940),(1050,927827290380312637),(1051,486447589735653418),(1052,6715330993791345016878),(1053,8043618172539943247899),(1054,8486529216131966288072),(1055,576496490458341424),(1057,136904500256972),(1058,80273610948732),(1059,80273610948672),(1060,40213812391270004148958093077158224031),(1061,8855364983774905753642),(1062,127007553347786),(1063,62126769537071),(1064,8892357585203552157872),(1065,4612167953620597465117),(1066,15302598860),(1067,1117005969500332110),(1068,8892267494516890919078),(1069,1040432131183337622),(1070,136905573728409),(1071,101167352135827),(1072,14315123807345938333762),(1073,927827290380279867),(1074,1121521114201645228),(1075,810742502202261534),(1076,120411020255379),(1077,136903090692231),(1078,1121529914053157037),(1079,842260551895662682),(1080,788217356300238987),(1081,842269348257251467),(1082,8855274911783164182555),(1083,316950433084579427643176747034),(1084,14094508182),(1085,932341340804694166),(1086,136355683164224),(1087,136351656632384),(1088,43525498952222501857919007),(1089,6899911046514793996423),(1090,132506654736553),(1091,68915745429563624255717533),(1092,133054799470647),(1093,4464643520833666670617),(1094,1026941125725397199),(1095,14094229639),(1096,131951999442974),(1097,1044962120432017583),(1098,1040432130981970062),(1099,1035941174596984862),(1100,113260301770782),(1101,102265050898493),(1102,8486340029205837258813),(1103,563016481794539582),(1104,9187573055923462529205),(1105,1040428282691068039),(1106,85769021038653),(1107,113257147269167),(1108,114363102060679),(1109,481935193277063182),(1111,127008761045127),(1112,7600900817820719300686),(1113,576496490189815839),(1114,842269899086880907),(1115,1121528812326477993),(1116,4058499894839288782862),(1117,60148118291459210752548878),(1118,1035923583082487942),(1119,7674777876554807623819),(1120,16107036775),(1121,8486340030308973068315),(1122,1121529913046130869),(1123,8855419042361449373723),(1124,130304208887976),(1125,16107552879),(1126,842269349062525062),(1127,1040445877024710791),(1128,562985691710423069),(1130,8486430085806295597103),(1131,116009685147786),(1132,833263249520951440),(1133,9187514501979937816776),(1134,7382859843),(1135,508942495779119121),(1136,132506453704913),(1137,15906472108),(1138,1121529363693281496),(1139,125358420099222),(1140,594273484366512391468930646047),(1141,7637740263871517638790),(1142,614091105752709612240172081350),(1143,516151),(1144,102816686727315),(1145,1117025762320228430),(1146,16241320039),(1147,563016481593065532),(1148,563012083009683516),(1149,8486434621845811880075),(1150,136351858401432),(1151,837765749099577482),(1152,136905104162988),(1154,797207507151339576),(1155,136355683680375),(1157,8375384821547146109007),(1158,136353267253359),(1159,1085492868750647503),(1160,136903694032953),(1161,14496981139),(1162,66524816007216),(1163,132505983983792),(1164,13825441903),(1165,1089998118719299741),(1166,1116992773749678110),(1167,1026934528185385107),(1168,463901001410535438),(1169,270248416054075421),(1170,6752310067930112245898),(1171,103915594293390),(1172,96218677321870),(1173,1035914783432228894),(1174,563016481593212990),(1175,132505916866767),(1176,842260551895662620),(1177,576527280475324478),(1178,65287861017442228441317455),(1179,1080943079768596527),(1180,563014831989858363),(1182,1094475876803010707),(1183,1121529363693240532),(1184,4219117568812655255390274315624510),(1185,12483674158),(1186,316950432936937920507253448730),(1188,576525630670594095),(1189,13893181590),(1190,132506721845420),(1191,576525630670757950),(1192,8523413676186657964167),(1193,1035930730914758803),(1195,9150675063618673688638),(1196,563012083009585200),(1197,8892357563211104788655),(1198,596756014607177867081553363110),(1199,8486344547653704138899),(1200,355825057190502431),(1201,127007486197902),(1202,4612194984014522097711),(1203,8043618185727237677083),(1204,136905372786896),(1205,38689795687284129890050065),(1206,576525630670954558),(1207,75264598474124458303561934),(1208,132506722214096),(1209,837728358858350635),(1210,936862535503962271),(1211,1026942225236975816),(1212,1121529913986040021),(1213,1040450275071049862),(1214,1040450275138724038),(1215,16241401970),(1216,125359158419656),(1217,4722929492202801815581),(1218,38690090857706758429335614),(1219,133605361385622),(1220,576496490391142429),(1221,35738289143856),(1222,4612095881731566354463),(1223,563016481593196636),(1224,127007620407462),(1225,4058765631409311236110),(1226,16711827606),(1227,544971293200973880),(1228,4058644027621698166801),(1229,8929066405422263689371),(1230,563012083009732682),(1231,1026919682631098536),(1232,783669770032766991),(1233,97311141625887),(1234,481939042305957930),(1235,4058576456033222516753),(1236,127007687565462),(1237,62871780463815627778539664),(1238,6457108099760933838907),(1239,576525628791447583),(1240,113261912383542),(1241,127558852821199),(1242,1085494518420725936),(1243,4612167953620597694493),(1244,1085494518957400233),(1245,132506990280785),(1246,1117006520397512823),(1247,9150566931048665047071),(1248,932332544376094859),(1249,9187577559523492823249),(1250,54408008319311277428695055),(1251,562999985160208413),(1252,8855085735304879267855),(1253,100617193595030),(1254,14497235079),(1255,114363102478471),(1256,927828394523099279),(1257,8043708257726630379551),(1258,1035946675645563080),(1259,119855089573963),(1260,1121529912375042229),(1261,9187577558973267345608),(1262,16711909584),(1263,133055537864839),(1266,562985691509047338),(1267,1117024661197946937),(1268,56826413423925238221193367),(1269,15906570445),(1270,35667554925223303713710150),(1271,13288808598),(1272,1035930181091385402),(1273,116010826260627),(1274,1121523315976634537),(1275,1040455771153162409),(1276,1121523315976364201),(1277,1121530463808970968),(1279,1080992019110232231),(1280,75264561576132708304060583),(1281,66527835963447),(1282,133055538405577),(1283,9150404799262385225752),(1284,1121522765146996936),(1285,508950193568473105),(1286,8892172917275381571719),(1287,1040432681274695833),(1288,1121530461929537689),(1289,8855148803290908991518),(1290,1089998118048170185),(1291,1040450275071090826),(1293,127008090243279),(1294,16309264590),(1295,4612231017210325770269),(1296,6161707942969434431502),(1297,576496490122706969),(1298,9187568552323835429075),(1299,8966203114341934014682),(1300,119309226336310),(1301,1080950781651591198),(1303,896275155826376783),(1304,9187519004479986278547),(1305,4612231017210392879133),(1307,87421308977176),(1308,34458075586179676921987090),(1309,8855364983772758269967),(1311,1116992773347090489),(1312,7748434236364347834515),(1314,72846488431799445993537592),(1315,133056410542215),(1316,981886983818403975),(1317,18943527341844850648433164718503567378),(1318,127007687368839),(1319,9187564041576107335884),(1320,1117019165250486383),(1321,132505044082827),(1322,9150666051479267647654),(1323,792729753094414482),(1325,819740898450972726),(1326,131956831281216),(1327,1103446787610132562),(1328,1089990967061004381),(1329,9150296712868308394014),(1330,73450729886136926427529366),(1331,9187302805306304856208),(1332,1089990971088339142),(1333,481935193277063238),(1334,1085494518957547718),(1336,136904701657289),(1337,132506990485703),(1338,126454441361438),(1339,118760544854169),(1340,130305953980587),(1341,1026934524561440903),(1342,74961887246204911702032503),(1343,127008761258150),(1344,1094501167113879699),(1345,797223999825731614),(1346,12550332471),(1347,1121528812863561843),(1348,16175128777),(1349,842273746773524627),(1350,1035930176594927674),(1351,8560329705972183711912),(1352,8929061901822569136274),(1353,136904701452438),(1354,9187564032779745624237),(1355,1121523315976560841),(1356,127008090022023),(1357,1035927977571672118),(1358,75264561580636860640370904),(1359,1121529364297220297),(1360,1121515068766748853),(1361,936862532618076299),(1362,85769491177500),(1364,134706416484541),(1368,16711786699),(1370,932325396946477102),(1371,9187564044322335940742),(1373,1085468127255666827),(1377,133605159788691),(1378,132506722107595),(1379,1121528813870244045),(1384,981899081869263049),(1386,1121528813870399695),(1387,1040455772629557383),(1388,1089990971155439762),(1389,127008090218643),(1390,127007485812883),(1392,100067437764751),(1393,1121530463137489065),(1394,98967590600810),(1395,1094493470600011923),(1397,52896777140706607834316860),(1399,563016478237376565),(1401,125359158263965),(1402,1026939476256555165),(1403,576496490391183385),(1404,73148424621736776397291639),(1405,927841586246377526),(1408,562985691509022737),(1409,1085463729074946190),(1412,932356186829086859),(1413,132505044336782),(1414,131953610055734),(1415,8486322025257252274310),(1416,837766299459616934),(1417,1085463728604979342),(1421,6899902026121131114550),(1428,133603012305043),(1430,68916852369334729495330955),(1431,1103514961828012178),(1432,12483739711),(1433,118760544723082),(1436,4058765635257266298927),(1443,1089990970483851399),(1444,98416425255046),(1446,8043712770123626700938),(1447,517972787932479526),(1449,65893319920804791843299345),(1450,563012080190840849),(1451,8966158051953891205255),(1452,1040432681274695830),(1454,6161743979463571816470),(1455,788210208669253766),(1456,936862534161784971),(1459,1085495068847669424),(1463,914291204677189674),(1464,32989308600346),(1465,127008761307302),(1468,8523413689381267292294),(1472,15369625702),(1473,1026940026213752974),(1474,936862535705018507),(1476,35667554925223303713710118),(1477,127558852665510),(1481,599232499111764944048062873743),(1482,127008760782983),(1483,6825871830151607074863),(1489,1121528813870399654),(1490,4722659250934311673873),(1492,4243246592293017018410),(1494,584376614251204040031361687691),(1495,1121515068766945464),(1500,9150675063626592550962),(1503,508963937799643153),(1504,927828394320977935),(1506,4722875446807444717585),(1509,927828388952268815),(1510,4058639516323945988113),(1512,56826413423925238221193362),(1513,4722875446807444709393),(1515,15435948079),(1516,98967590600768),(1519,981843547941068864),(1523,842260551895662656),(1526,127008760971335),(1527,824246152782233734),(1528,96217939001479),(1536,851283146326794409),(1537,100617260753031),(1541,119858981978175),(1542,12214829119),(1546,7969939295830436675730),(1547,1040455770549117063),(1549,127558852501670),(1550,125358554357905),(1552,8892141388779454971934),(1554,4722875446807511826479),(1555,6789226075725338370219),(1556,4058499894839288782865),(1557,102266997956777),(1558,8892141388778314014750),(1561,1085492869287575764),(1562,8486484121854260568154),(1565,599232500292505204447992463560),(1566,1117024664621359272),(1567,131957033476281),(1568,113813010899089),(1569,563013732679901244),(1571,1117024664621293736),(1572,599232499849648223295100059798),(1573,134704335896755),(1575,1080981022584717456),(1578,544997681681260569),(1585,96768768655499),(1589,74962256293718159898493070),(1590,842273746303697030),(1591,136905372336297),(1593,4612194984014522097681),(1595,562982392370028573),(1600,4612194985665400274992),(1601,4058576456583313965070),(1604,62126769504303),(1605,1121529362753642697),(1609,563013731270271005),(1611,128106460790951),(1612,1067455378080784550),(1617,5608373210489706479640),(1618,16175112368),(1619,73148498570856949995421830),(1622,1094475325906346131),(1623,73448995838140904985714752),(1624,601694174053664785228046057536),(1625,100617260621887),(1629,9150666051479267508390),(1631,1080981022718935184),(1632,4612194984015260254237),(1633,6752296548333794738314),(1636,1121523862846480534),(1640,1116991675178483832),(1643,1085481322938753183),(1644,74962256293718160435437736),(1645,8412557571359201657000),(1646,1026919682631073959),(1647,134706416476340),(1648,1090003059340124272),(1649,8855419053359653683312),(1650,9150566931049000927325),(1655,4612194984015327404061),(1656,517946396499173398),(1658,68915671629080378624761991),(1659,837769589873303595),(1662,102816619479187),(1663,8596759261228663439377),(1667,3947895998188370518033),(1668,810742502202146832),(1669,1035926881885814886),(1670,1085495067438088337),(1672,4058639521273291726862),(1673,32989308665882),(1675,355810761995763743),(1676,4722659247634904244241),(1679,270248416590946333),(1680,131951059410991),(1681,58278076153904),(1683,13825335343),(1685,9150675063626660593871),(1686,1085487920612253835),(1687,97315168198715),(1689,1121530463808970936),(1690,797205857883873336),(1692,68723839295544),(1693,9187564043776405405867),(1694,132506990280849),(1698,96768768688167),(1699,517946946456313882),(1702,508942496181977136),(1703,1026941675816779983),(1705,4722875425365692997649),(1706,4722875449006535335984),(1707,563012080190840879),(1708,101713214709819),(1709,562985691710447672),(1712,4612203964823819771933),(1714,33248374904214966652682271),(1715,14765654105),(1717,562985691508981786),(1718,75264192533108759976198204),(1719,8929061902373466005673),(1720,131955220668463),(1722,74960116142588953339854878),(1723,133054732320879),(1728,4722659249833927499793),(1729,932341341543014539),(1730,66497856824778177679360139),(1733,932341341542989959),(1734,1080983764786307162),(1736,9187527987483609186358),(1739,828762946549137542),(1740,927820692370874383),(1744,8855419025868774957083),(1746,1116992773615968284),(1747,1121528813870317752),(1750,1116994973847191595),(1752,1117025762320244814),(1755,1022417731935420554),(1757,9150512902143969075257),(1758,74960116241692341310070841),(1759,576496490458251311),(1760,1117019162029252638),(1762,132506721951920),(1765,1026919682966642856),(1766,819742001586921502),(1768,126456051982451),(1770,1116994970222714923),(1771,614084150665624593343284109374),(1772,1117012566570098778),(1773,1080966172666880043),(1774,136351656673399),(1775,7600896314764337471503),(1776,126451824091242),(1777,1116994974384054330),(1778,1117024661198004336),(1779,1035927980054863896),(1780,131955220652110),(1785,981886981669904411),(1786,8892371094902654230704),(1788,1117019163908300858),(1790,124806851911818),(1791,136355684073591),(1793,8117553796212875042955),(1794,1116971880411979792),(1797,102262903267371),(1799,1117024656970113136),(1801,1080990362393010288),(1803,1089997567486255182),(1805,127008090218646),(1810,1040455771018895529),(1814,8523422696578978332811),(1819,576496490458308633),(1820,576496490189807633),(1821,355820107844632593),(1823,4612231018861271253048),(1825,481935743771074586),(1828,1085494519091929307),(1829,4612194984014454841361),(1831,8043618171438351753274),(1832,539798077934985043193031524410),(1833,8486484144393913065499),(1834,842273747645841542),(1835,133056342933615),(1836,15436054639),(1838,8966158076143683952815),(1839,1010196855453372303454191026242),(1841,126456320352314),(1842,126454307086364),(1843,126458467835994),(1844,842273747377578047),(1845,62569364289242712597422128),(1851,8929174493463661822102),(1854,986388934379659398),(1855,136354878414967),(1856,824254949747802251),(1858,9150427321111833264248),(1859,15435948096),(1860,1035908187906162799),(1861,1089997558358999078),(1863,74962293182698311858643142),(1864,1085468127255675049),(1865,599232500034115663481835536518),(1867,8892357580805170086086),(1870,2312442299146564760276648040136722),(1871,126454441304094),(1874,120408805597319),(1875,8043618173089632895114),(1878,981898531508961418),(1879,8043712753078981705863),(1885,594267438040160716415503294478),(1889,2040037),(1894,96218408640561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35dc307807f0c41 0x138e30f85e703b6 0x25d410f84dd1589 0x177a310c087169a) (w 0x157c443852114c2 0x1884364831b0442 0xfe43da83eb0eae 0x187c6bb8e570a6e)) (q (w 0x174c17b87bd12fe 0x6142f3879905ea 0x18dc0588b490f5e 0x62472b462189c6) (w 0x188427181851aee 0x25fc1ff85d30bce 0x81c00f80ad0bc2 0xb0469c401f92fe))) (q (q (w 0x1ddc29d820689c7 0x18861fd8728840f 0x18de3da85370f5d 0x79c017804903a1) (w 0xbe09d8b7108ea 0x216a024c97f08d5 0x10c756413b84ee 0x13f469d41d187a2)) (q (w 0x87464b83ce83cf 0x84c5b9446b8ac2 0x283c34446c98716 0x179c15a82c10e52) (w 0x11546d3470b8562 0xcc4158870b0f76 0x8842f080170eae 0x6f40d984e68bc3)))) (q (q (q (w 0x1d041c887568e17 0x1ed2387c7bd0442 0x81e2f0897f040e 0x84c22a870709cd) (w 0x81c1ac838b1c36 0x179c3cc870f003e 0x115461e42078bc2 0xac415b862089cf)) (q (w 0x20643dd84eb0b7e 0x115c42a84550d12 0x81c05687990892 0x122056c5e712fe) (w 0x1752024c0ad125e 0xd2c2128443003e 0x39242f98917142a 0x18dc10387990092))) (q (q (w 0xbfc0b2401f8c3e 0xbe181802e8093 0x187a056c0171c6d 0x3ea00fc01f1cae) (w 0x13ac0a340fb97ce 0x32c20a3c3dd178a 0xfec10c8c170382 0xf142af42078336)) (q (w 0xfec0cd8a550fb2 0x1d244dd83bc856f 0x66c52a82b709fe 0x61402f87d9069a) (w 0x2f7a15bc6fd07f6 0x1d4c3a483bf10d2 0xef637e87d9069a 0xadc2d9861b1061))))) (q (q (q (q (w 0x133c0298017051a 0xef215bc1850ea6 0x17a443e85c516e6 0x32640f08175056e) (w 0x84401d8b9507f6 0x614416819b00be 0x10ec0f742b78dfa 0x1bf40c287d90336)) (q (w 0x6be1e681ae877b 0xef465d887d0ab2 0x372c00580431522 0x45c15b821d11fe) (w 0x66c3a78053002e 0xbbc37e8185105a 0xef60ed8924856f 0x7840ba80d511f9))) (q (q (w 0x156401d81ae81ab 0x21f406a8c630086 0x20b4029801714aa 0x216c0e78021077a) (w 0x66c0c287d9056e 0x318c49240d58dfa 0x66c3a782c71b96 0x61415b81cf13ee)) (q (w 0x1d2206ac0d50dfa 0x14c00b807f129e 0x35443e88950ea6 0x3940bb41af8dfa) (w 0x32ec11b8bd9035e 0x25441fc819b0432 0x6be37e80d5030a 0x1ac3a487a70ca5)))) (q (q (q (w 0x20c4072884700fe 0x133c14681af0b66 0x6144a887d9069a 0x1bf406a889500be) (w 0x1e9c5b98748835f 0x256c11a87550ca6 0x2d6442d827717b2 0x8641fc805f035e)) (q (w 0x1f641a680d5112a 0x1bf40cd874f030a 0x1fc408884681ab 0x6be06a86fd010a) (w 0x1d6c3a581330fad 0x9e414085cf143a 0x318c11b85d1001a 0x1d3c35b89d10116))) (q (q (w 0x81a099c0190e92 0x216c13b895b0b06 0x1d4c3a781c10266 0x66c06a8caf035e) (w 0x10d461941338dfa 0x216c21d843d143a 0x3412a82830502 0x22c55d8c63046e)) (q (w 0x1d3c0998893003a 0x1bf40cd80d5195e 0x9544ad401d835e 0x74099c1cf07f6) (w 0x7606a86fd0e9e 0x66c6318b57108d 0x33fa0e0c0d50dfa 0x81e3298755002e)))))) (q (q (q (q (q (w 0x81c449834d0f4d 0x743aa86fd0442 0x70432981af0e92 0x66c06a8caf13a2) (w 0x397200ec1af0dfa 0x3541228e250372 0x7410e889503e2 0x204a0d7c6fd0336)) (q (w 0xd4529880f143a 0xb141408279007e 0x8ec5ec874f0266 0x87444a81f1035e) (w 0x1bf406a819b003a 0xd42e888fe806b 0x35437e819b003a 0xd640318748803b))) (q (q (w 0x6f407588930d6e 0x66c02f821d1396 0x1d2403186b6806b 0x216c4928a5301d6) (w 0xd45ec824504aa 0x17c44a821d03e2 0x1bf40cd8653003a 0x26943a4401d81aa)) (q (w 0x10c2e789630e96 0x37f40358895038a 0x295425b885b0ea6 0x9540e782c70336) (w 0x8d411c8bd901aa 0xd600e86fd047a 0x228c423825d1249 0x7401a821918c6)))) (q (q (q (w 0x7637e819b01aa 0x297201ac0250e95 0x3562a5853d003a 0x2dcc2a182130455) (w 0x133c2be81850d0a 0x70644f868c835f 0x169c342853f04da 0x7c622a868b0d06)) (q (w 0xe5a103c92d0d19 0x6146958df5035e 0x1a2c22985650b4a 0x21341c0826d08aa) (w 0x19ec226812f03e2 0x19120d7c68110aa 0xf8c115866b1a0e 0x19d43378797119e))) (q (q (w 0x1a042e881c70cee 0x8d633d868504da 0x1a2c11cc5f70d19 0x1a1c0c68676856f) (w 0x16a415b859f0a6e 0x6bc00f82350ce6 0x7c44268383074a 0x115434588550d0a)) (q (w 0x1a0433d812f04da 0x29c33e418d889a 0xc5433a85d30d1a 0x7c61ee82c2835f) (w 0x7a11ac933003d 0x115434585d1040e 0x6bc0c686850a82 0xade0d783fe840f))))) (q (q (q (q (w 0x63434282c38a82 0xe0e2e7801e858b 0x115434582c50b4a 0x8e622a868b0472) (w 0x152c1ee8a2f0fcd 0xef60ad8644858b 0x72c4db8e3b0cd2 0x4ca1f1c685031a)) (q (w 0x15041178d390562 0x54c33583bd0212 0xf8c11581ad0cd2 0x19d40d785d50cee) (w 0x8e433e837d040e 0x1a043468685031a 0x191448582c4877b 0x148c4c1866902b6))) (q (q (w 0x1a342fb83bd0d0e 0x81c33a82390cfa 0x115434584530d02 0x632103c18d0d0a) (w 0x1a1c2fe85a70586 0x81c34184550d16 0x169c0e042398d0a 0x19d418a868b0d06)) (q (w 0x1a140c68541040e 0x148436741c188aa 0x174c1dc801f0cfa 0x1a1434185410ba2) (w 0x2384103818d08a6 0x704340844d0472 0x25b4342418d88aa 0x1a2c2fb86830b4e)))) (q (q (q (w 0xdaa0e0c1af0d1a 0x24bc25a8c33081a 0x2b9c064866e840f 0x3261a080c88473) (w 0x102c47a84db0cf9 0x30cc103836b002e 0x1a340c6868113ba 0x1a0c33d85450382)) (q (w 0x20f450e8a9e8587 0x7040c686810586 0xd0411c8a9e8587 0x1f40af42398d02) (w 0x19bc243815e858b 0x2ac41e68099058a 0x24bc579834b094a 0x6343f4823908ba))) (q (q (w 0x70434082c307d6 0xef613d87cc8773 0x172c1de85d10c49 0xee42128431132a) (w 0x7040c682c3125e 0xac446886768773 0xed413684310b96 0x57a1dec18d125e)) (q (w 0x212433943e392ea 0xf8c33880891242 0xf3402f8099058a 0xd2c2528ab10442) (w 0x2bcc33483b9077a 0xfac3f4823908ba 0x1a0c0e082c3125e 0x706346818d0d02))))))) (q (q (q (q (q (q (w 0xfac11cc35912f9 0xb163e08a268587 0x10941628e4914d1 0x19da162c4b5087e) (w 0x7c54e868b143e 0x2604334867d0952 0x12d4162835515e6 0x6340e0868d0d02)) (q (w 0xee612381ce858b 0xb0c33d89850d09 0x17dc053818d0382 0xef600f868b0d1a) (w 0x10fc1a68a6b0d09 0xb0c33d83bd144a 0xb141e9818d0382 0x18743318c14877b))) (q (q (w 0x27d414182a1151e 0x13f46d389fb1746 0x150411a44318886 0x10c4345867b0d0a) (w 0xfc41c689cd0cde 0xfdc4c084430586 0xef433e840b030a 0x6340e082c511c2)) (q (w 0x10c434585f70d02 0x1a340c2838d0cde 0xfdc4c083f10586 0x19f420589cd0886) (w 0x1a0416288e1077a 0x8d60d781c1031a 0x1a142e78a6b0cf9 0x103421f834d0cf6)))) (q (q (q (w 0xb141e988e1046a 0x63434081c10586 0x5c0d783308383 0x191411987d50562) (w 0x19dc0e0868702ae 0x8d633980eb10e6 0x7c29b85ad07fd 0x70434385d10d0a)) (q (w 0x8d611a8017035e 0x89c1ad86f50cf5 0x1a1c33984450cee 0x63424f86830382) (w 0xb145cb8882858b 0x5c0d781c10d0e 0x19bc33b82350ce2 0x254a162ca370236))) (q (q (w 0x9a4368808d15b6 0xfde4908682877b 0x89c003808d15b6 0x70434386770ce2) (w 0x53c1de867300be 0x8d451b808f058a 0x9a43374431831a 0x634162814f0862)) (q (w 0x55c3224269946e 0xfdc339426984d2 0xf7429e8934858b 0x47c0a5807d0cf6) (w 0x19ec1ee809087ef 0x19dc11382c512c6 0x258c6f383fe858b 0x11c16280650cf6))))) (q (q (q (q (w 0x14f400b81af008a 0x2222023c1c10d0e 0x19cc0d783970ba2 0xb140f8867a858b) (w 0x1a1c29e804706f6 0x9433e40478382 0x19ec2e783dd00ca 0x379c2d68963003e)) (q (w 0x1a141ff86730a7a 0xfdc63680470086 0x1408f81570c8a 0x8d4338853d04d2) (w 0x6bc0e08687031a 0x10243344025802e 0x1a1c0ab81530c8a 0x19d433b80170382))) (q (q (w 0x14dc3424047804a 0x8d400b82b6846b 0x1a32134c1c10d0e 0x6bc0e086870092) (w 0x1a0c2d686730cee 0x19d400f82690b56 0x26041d384a88093 0x18cc1d185030696)) (q (w 0x35b215bc2ff091a 0x19d417f81af002e 0x1912162c18d0cee 0xe8c6408c1d0466) (w 0x12d41e982c509d6 0x19dc340868d056e 0x1a1c02482350cea 0x281a15bc18d0382)))) (q (q (q (w 0x19dc34682ff02ca 0x1a1c0d782350cea 0x1a3215bc2b70382 0x19dc11382c58722) (w 0xe8e0e086870cea 0xfb403c88bf0cdd 0x8843228ac3060e 0x1a341c88b55140e)) (q (w 0x12411a86750cee 0x8ac0c681c10d0e 0x34e21d1c1af0746 0x1a341d3c2ff0bd6) (w 0xe8c4bc8d4f091a 0x5c0e0818d0d02 0xadc02486750cee 0x1a3460e84b28747))) (q (q (w 0x1a1c340897913ba 0x12433a86770382 0x8b472f43f7856e 0xbfc57783d91886) (w 0x1a341c8805507aa 0x19b41fb868b09da 0x19d433b867f0cf2 0x70434381af046a)) (q (w 0xe8c33d82b70d06 0x108413940558d0a 0x177408081390b26 0x19a444d83911a72) (w 0x24c1b1849b0d1a 0xe8c02a848d107a 0x19d40248565056e 0x1a0433f86790cda)))))) (q (q (q (q (q (w 0x6bc0e08687031a 0x11c3358677002e 0x70465186868093 0x17440244055891a) (w 0x15602a868c845b 0x246c34188f50bf1 0x1541858669045a 0x70434386810d1a)) (q (w 0x8aa02ac677035e 0x19bc19782270b02 0x26c33481c30616 0x31cc322815b183a) (w 0x1a0c3398a990d0a 0x9a411688f50f96 0x5c34084b507a6 0x6bc02480470cee))) (q (q (w 0x15434681c10d0e 0x8f46864047831a 0x199403187788093 0x26e28b83ba80ab) (w 0x7a0c6c5650ba9 0x34c02341af8ba2 0x8b662584428383 0x143c1a0836d11d9)) (q (w 0x9ce246839e84d3 0xade04983751301 0xcbe3db861b0f61 0x1eda1bacb5d09dd) (w 0x104584439f8c36 0xe8e56e83590c7e 0xffc1eac53f0f61 0xf6600b83b504da)))) (q (q (q (w 0x1ea21fbc4cf1cfe 0xe8a1fbc3f715ba 0x9b457543a38d3e 0x5c3ac82f7076a) (w 0x33942b4864c8813 0xa6c2e987bf0f0e 0x221c10c86ab030e 0xc6c2e88221003e)) (q (w 0x1cac20480870d96 0xbdc1da826d0f3a 0x1ec2204c0170eb2 0xc6c1ff82210766) (w 0xed413680870d96 0x1d642048aeb002e 0x5c1da826d05ee 0xf561ea87a88813))) (q (q (w 0xed413683ff112a 0x96417a4421802e 0x1fc042863f07ee 0x3512210c4090842) (w 0x14dc3db829b046e 0x5c1da826d07fe 0x1084395825719a2 0x102417a82470f62)) (q (w 0x1cac1da826d06ea 0x102417a82470842 0x2147578d8a8537 0x1a7c1ec87a886eb) (w 0x108410983a3161e 0xe8e14d83f714ae 0xe8c6c5834f043d 0x25a14dc29b07ee))))) (q (q (q (q (w 0x8ec1da826d1836 0x25e00b8219037a 0x84c0db894d065d 0x9b40bc8929012e) (w 0x126204bc017076a 0x243c6fa41bd802e 0x34c34586c908a2 0x14dc3db829b01a2)) (q (w 0xb9c0e7872b037a 0x1ec42e980970f3a 0xf643d485d1030a 0x2d2405d89a8865f) (w 0xf643d4832f05ea 0xcbe1fb800b000e 0xd3e12c825705a9 0xb540fb83b30379))) (q (q (w 0xd3c17a827f19a2 0x1ec41fb8097065e 0x53c068829a85ab 0x25c16a86cb010e) (w 0xdd431f429b87ee 0xdec4ce87b685ab 0xd3458483cf07d6 0x1fc3d484b9169e)) (q (w 0xf3c2ac8c46865f 0xfac3db434f89be 0x183c11083d312b2 0x1efc3d8829b05aa) (w 0x2b141cf43758ba6 0xd3c64b8375079a 0x87c0c3832f0336 0x61416a807f0c1e)))) (q (q (q (w 0x17443df801f0f62 0x9b404b829b0ba6 0x37fa04bc017076a 0x241a14dc5d1112a) (w 0x1fc14d82d58ba2 0xb5404b432f812e 0x66c67e863e869f 0x174414d8dff010a)) (q (w 0x25e04b832f069e 0x49c04b89bf0ef1 0x49e08f86cb022a 0x300c31f80e514f9) (w 0x96e4008dff04b6 0xac44ae8d4d0f6d 0x33f431f82011806 0x66c00e82190442))) (q (q (w 0x17b4101879d112a 0xb5404b812704b6 0x33f4523863e824f 0x96c16a85d10336) (w 0x51c3db4201812e 0x8840cd879d03b2 0x51e00b806b0cca 0x9e460080df05b5)) (q (w 0x51c17a81cf10b6 0x1de414d819b0432 0x80409385e9012e 0x1e1a093ce7f05aa) (w 0x51e2e987bf014e 0x29440a38127072d 0x5c2484147812e 0x49c04b83ac83b3)))))))) (q (q (q (q (q (q (q (w 0x80600b8787014e 0x216c0a382151515 0xc5c395825901c2 0x20403d863f0eb2) (w 0x216c35e427986ee 0x9e412c80e10ba2 0x20431f8087121a 0x375a14dc01700f6)) (q (w 0xa6c395832d0ba6 0x1de40a282790f62 0x18fa14dc017010e 0x253a035c07100d6) (w 0x85c4574071802e 0x7140ed816b04b6 0x1ec42e98787024e 0xa6c04789d10ef2))) (q (q (w 0x85e4868279072e 0x8542e88cfd120d 0x1994035812704b7 0x243413c83ff042e) (w 0x2a0400f406b802e 0x18fc12d8096824f 0x85e035807f010a 0x1ec45b9896d0f51)) (q (w 0x1ac04b821504f2 0x5c2e88185042e 0x25e448837e80d7 0x247435b8a130c4d) (w 0x7ec25e861c842f 0x9e600b887684b7 0x1d1216ac0170735 0xca43974317814e)))) (q (q (q (w 0x19645a98782865f 0xc921a7c74b0f12 0x5c4d74325802e 0xe1c24e8e0286eb) (w 0xe7e1c38c408737 0x174c39d864b0f45 0xe7e1cf822b0f56 0x1dd216cc01705b1)) (q (w 0x5c46a43a39392 0x95612a801e875b 0x12ea1d9c589003d 0x15940c243d98aca) (w 0xfde2c3801e830b 0x7a1ffc583003d 0x5c19844098aee 0x10662b284188663))) (q (q (w 0x16fa210c0170b79 0x5c2dc4431802e 0x114e00b85ba88a3 0x7a206c40d003d) (w 0x105c00f44118822 0x12462bf801e882f 0x7a24cc585003d 0x5c2a844a58af2)) (q (w 0x12ce00b854c8953 0x177a25dc0170bb1 0x5c2a744bd802e 0x13b600b85da89b7) (w 0x7a131c56504c5 0x97400f44ef8b2e 0x143e00b855284bb 0x21f228bc017107d))))) (q (q (q (q (w 0x5c459454d8aca 0x15462b2893e8a9f 0x7a2a9c56514d1 0x5c225445f88be) (w 0x15a649e801e8897 0x2a722bbc0171305 0x15941b845798aca 0x15fe2b28a0486e3)) (q (w 0x7a2c0cac3003d 0x1594645458393b2 0x161e00b8af68b0b 0x288a2c4c5651521) (w 0x15942f14593802e 0x167e2b28aa88b2f 0x2e4a2dcc0171311 0x159447245bb8aca))) (q (q (w 0x11f62b2847c8b7b 0x28022dfc0171849 0x5c19545cf8aca 0x17462b28ce08657) (w 0x25122eac5650dd9 0x5c4a445d9802e 0x177600b8d748bb7 0x36022efc0171c71)) (q (w 0x5c68c45e1802e 0x179e00b8dbe8bc7 0x255a2f5c56515f1 0x15946ff45ed8aca) (w 0x17e62b28d2a8bef 0x385a2fec5651891 0x15946d8461b8aca 0x188600b8bd28c3f)))) (q (q (q (w 0x35ba312c5651771 0x15944cd46278aca 0x19162b28e8a8c6f 0x16da326c979003d) (w 0x5c3f745b7802e 0x19b62b28e928cd3 0x277a337cb29003d 0x159473b46718aca)) (q (w 0x19f62b28b468cef 0x329a33fc7c3003d 0x159408b46818aca 0x1a0e00b87f6822f) (w 0x7a344c565120d 0x5c12440938126 0x121e243801e8493 0x23ca269c56509a5))) (q (q (w 0x5c20f468b8aca 0x1a7e2b28a24883f 0x13c2237c56508dd 0x159461d44f18aca) (w 0x1b262b28b2e8d7b 0x9a367c56519bd 0x5c3fc4027802e 0x1bd600b8d548ddb)) (q (w 0x136237ec8a1003d 0x15942bd44d98aca 0x1c1e436801e8af7 0x1afa387c56515b1) (w 0x159430146bf802e 0x1c4600b8d528c07 0x10ca394c0171749 0x231400f44338aca)))))) (q (q (q (q (q (w 0x71e0e3801e8e83 0x7a039c073003d 0x5c4b5474f943a 0x1dde408801e8eaf) (w 0x24123c2ca65003d 0x15942154799802e 0xa46148801e8857 0x1d9a3cdc96f003d)) (q (w 0x17ec00f47678aca 0x99e2b282668bf7 0x9923d3c987003d 0x149c00f42658aca) (w 0x18f62b2863c8a4f 0x246a3d4ccad003d 0x4cc00f45658aca 0x1ebe00b87e28267))) (q (q (w 0x7a31dc0170c75 0x5c1d34207840e 0xade15b801e802f 0x1cfa00fc25b003d) (w 0x116c116425b8fe6 0xb3442e862f01be 0x1f7c011806e845b 0x30321d3c0e9000e)) (q (w 0x10623dacc0b014e 0x2041d347bb997e 0x15b61be856c874f 0x1cb23dec7c5072d) (w 0xe5a3e0c71d014e 0x29c3d947c38b5a 0x76442247cb8f02 0x37441cb47cd8b5a)))) (q (q (q (w 0x1f5e2d783968fab 0x1f340d747df8c62 0x1b7c3208bef1636 0x46c08f886f11d6) (w 0x23bc03847cd874e 0x19041d388eb0dbe 0x8844c547e3874e 0x1fa647b82008fcf)) (q (w 0x10bc0a08285019d 0x33e22180bd01ee 0xacc22a89970401 0x3de3a988ef0d0a) (w 0x3dc22d86af0401 0x1fa207bc75311de 0x3dc5998c970c66 0xa3457281f70432))) (q (q (w 0xbdc3d98753035e 0x174c3c0814d05d2 0x172427385ca81ef 0x9fc51987b11a66) (w 0x1e040a686a501ee 0x167c3d987530ba6 0x38c17380cf081e 0x6bc0c283f90f9a)) (q (w 0xc3c57240cf85d2 0x6141fc80cf061a 0x23bc35f82e9035e 0x1f343f180e310f6) (w 0x21ec47786be819f 0x114a07bc7cd01c6 0x2e8c14d82b50b1a 0x306c2758bbf0f5a))))) (q (q (q (q (w 0x6bc0c280750cbe 0x17243d840758f66 0xac464b86430baa 0x2ec14984470886) (w 0x85417a824704ae 0x23bc1468075030e 0x21ec3b98753029e 0x6bc07b87cd01c6)) (q (w 0xbd405d88e680eb 0x306c57082151032 0x3de3e680e3029e 0x1d63f180cf00e9) (w 0xe5c30c84fd031d 0x1a2c22940cf91de 0xa6c03887491b76 0x21ec47784eb019e))) (q (q (w 0xa3407181af029e 0x2b846e240cf8f9a 0x18640c784e101ee 0x1f34071887b029e) (w 0x1dbc1cb81af030a 0xa34071887b11de 0x23bc03880cf0f9a 0x10c203ac0750fc6)) (q (w 0x2a1403a40cf8892 0x3de5f786d480eb 0x1a520a0c4550be9 0xdf40a0849302a6) (w 0x174c39687250e3a 0x53c10188390d12 0x1c441c41418f9a 0x5043e6814f0406)))) (q (q (q (w 0x6bc39285d30f6a 0xbdc24b414181c6 0x2a2c158821505ea 0x23c407d8e6904b2) (w 0x3dc071814f0282 0x1d63e683a700ea 0x5063da898b0e2d 0xac464b857b087d)) (q (w 0x61c22a82990bfe 0x1d6c06e84690b5a 0x940a085930e96 0x21cc06d80d10016) (w 0x174c3da81af1252 0x1f3474088b50442 0x1d403d81db043e 0x7de2c9824a8283))) (q (q (w 0x1a240fb8a5b0e2d 0x943f58d33100a 0x21cc06d815702a6 0x1ed40c283a7161e) (w 0x1ec45a82210ba6 0x2f4413b81af0d92 0xbdc17a800b1d02 0x1f3403a81db0282)) (q (w 0xc0c2ec8b70804b 0x5a203ac1070926 0x1cf206dcbf110e2 0x1f9a0a0c7330a82) (w 0x7de08586a91136 0x1c6a100c03f1b09 0x2ea43b9424b906e 0x146a142c18f0ee2))))))) (q (q (q (q (q (q (w 0x1f72149c837186a 0xa6e1bb80251966 0xa4e0e285210525 0x2a343d589390ea1) (w 0xa4c2e9851b0972 0xb7a149c1c50a42 0x1eac17f851b0ad6 0x16ac3a885d30e76)) (q (w 0xc0c18e877e8607 0xa140c782930b56 0x2752142c521038a 0xb0422942938d7a) (w 0xc140ac8161008e 0x13b40a6848f0612 0x236c3d8858d131e 0x1d8c29084cb0ea6))) (q (q (w 0x1e043d987a30dd2 0x280a0b0cde10ba6 0x582181c5d30f96 0xea41c9833f050a) (w 0x1cf20b0c1f511c6 0xa146f081610fa6 0x7bc66c4161831e 0x162421d88c90aae)) (q (w 0x20b43ec8117043a 0xec00581850336 0x1ec2142c1f503ba 0x61439284030606) (w 0x1b142d283748607 0x6145d18c6d0f62 0x359436243758ee6 0xc0c1ba818718da)))) (q (q (q (w 0x1f2c0ed822b1a4e 0x1401d818d0a66 0x1dcc0b081f5038a 0xc0e0cd89248077) (w 0x38fa1bac0c70285 0x1ec42c68753056a 0x6142708ba309d6 0x1c942d687b30a66)) (q (w 0x77c0f082ef0606 0xe9e0b0803b03ea 0x16341ba814d0975 0x5a40f388c90f62) (w 0xe9c1078193033a 0x238c29987b30762 0x77c17982e90a6a 0x14843c0803b03c2))) (q (q (w 0x1d4a01dc16103ea 0xa14392824d13ca 0x174c0f0873d0f66 0x5840fa81c50076) (w 0x2e8c10781e68077 0x243449c87428327 0xbfc27643a78d12 0x1c24270442f850e)) (q (w 0x1634217845288d3 0xe5a1d3c689074e 0x1a243fe83a71232 0x1d1448c87d2874f) (w 0x114e3448396885f 0x243438d824d0ae5 0x2cc439784530a82 0x11a427583a7085e))))) (q (q (q (q (w 0xa1420081930d12 0x63429a85330916 0x5840c28a790a42 0x7d40ee803f0076) (w 0x1ccc41b8734850b 0x8ac6938396874f 0x61420186890536 0x14cc0ed82ef02c2)) (q (w 0x332214dc1f5050a 0x14b416382670876 0x1c0a133c9b909fa 0x14428e826d06fa) (w 0x150c115442f872e 0x29c381448f8be2 0x10ba25cc7130456 0x1e1a217c5d3091e))) (q (q (w 0x10bc2d2861f063a 0x26e44648267091e 0x174c0ed85330536 0x7142908005050a) (w 0xec0b0818503ea 0xc0c0c9845284cf 0x5840c281df05de 0x7d413381e10a66)) (q (w 0x16342568e3e850b 0xa1448c8541121a 0xc0c0c986890076 0x77c23484eb05de) (w 0x7842998161030a 0x1e1a01dc1f504ce 0x1ed401d4193906e 0x77c2e982ef0606)))) (q (q (q (w 0x7d40b0826703c2 0xc5418b87348077 0x99e1d3873c82c3 0x66c00e8d351931) (w 0x26dc34c42858406 0x1a7214dc7530e92 0x12f4249814d106e 0x804133829b1136)) (q (w 0x232413f85350502 0x7d40f081dd1856 0x71401d81af0706 0x20dc3bd414d8a42) (w 0x714290814d0f66 0x1d2c3cc8094829b 0x1e240b08533050a 0x774615814d0e6a))) (q (q (w 0xec1c181af03ea 0x8046ec87d28403 0xe0c0a6850b0e6a 0x309a0a6c03b035e) (w 0x4cc464809504aa 0x7740f084cb1576 0x2560fa8533035e 0x5842858dd9072d)) (q (w 0x2540d7838303bb 0x1c92100c03b029a 0x5841cb424b8496 0x215a12ac1af0706) (w 0x95612a8321063a 0x9542f48d670861 0x14d40e2852109d6 0x2540fa88e30752)))))) (q (q (q (q (q (w 0x536100803b029a 0x20dc3bd85a10e91 0x253411082671a46 0xe0c0e28521029a) (w 0xec0fa8533035e 0x20dc3a9414d8402 0x148412582b5095a 0x5341588095038a)) (q (w 0xac404a81dd0076 0xec0d78383029a 0x1de40c987b0812b 0xe0c0e28521012a) (w 0x9ec3a0403b8076 0xea448040958dfa 0xee0fa803b11c6 0x20220a6c26b072d))) (q (q (w 0xd343c08e6713da 0x238c1f089008327 0x3a1a0eec03b03ea 0xe5c72c8e65143e) (w 0x98406742019ba2 0x2bc05580c30886 0x77403582010286 0x9b44928dd10326)) (q (w 0x3a5c1d88535076a 0x5ac10a84cb068a 0x6bc2e982f3139e 0x13ac0f082ef05d2) (w 0xe941e68211129a 0x238c1f082a503be 0x6140c481f50076 0x7840ef85d3035e)))) (q (q (q (w 0x7d447183e1054a 0x2d3c351403b8076 0x2d3c39d40cf8d4a 0xec29941898e7a) (w 0x36343c0403b83ea 0x12a41b384da8327 0x77e2d5839683bb 0xe5a0facdd10fa5)) (q (w 0x174c3e042019452 0x95618a87150497 0x802133c52109d9 0x80622a868904aa) (w 0x1bd212ac15504c1 0x14f41cb42858a46 0xc5e1c1871c8607 0xc7638b82611ab5))) (q (q (w 0x128c24d83e515a1 0xe9e3908af306cf 0x1c5c39382330491 0x9b40ad864f125e) (w 0xe9e1d38a29076a 0x25f41d4c40d025d 0x37d439343b1887e 0x43c2a782210466)) (q (w 0xf7c0a9884d0d66 0x1c5c13083b110aa 0x6f44008689137a 0x56c3278721074e) (w 0xec629c8396874f 0x1c92217c545072d 0xddc3ea84698a7e 0xdfa251c72302a6))))) (q (q (q (q (w 0x541d344a982a6 0x8043908af502b2 0x8cc3a643a78946 0x353c21387270b96) (w 0xb0e3908a1b0586 0x129e27584fd094d 0xcc4119894d0e4d 0x17fc15881790372)) (q (w 0x56416184a70b9a 0x56c2b2864f0e2e 0xddc39084a90d12 0xb0e251820102a6) (w 0xfac1d344a39362 0xb0e1618b0d0946 0xc5a1d3c3910e59 0x3cc39643178212))) (q (q (w 0x56c079c64f0e2a 0x126c04944a38e4e 0x30cc22f82068937 0xb0c39084550936) (w 0x141c2ff44a78946 0x12a60ac8af5026a 0xc5c396822f0e49 0xfac38b84a91452)) (q (w 0x56c32784a3094e 0xb0c0a986b30e42 0x56418e43178e2a 0x1c5418b815306ee) (w 0xc5e16181af0e5a 0x10c218ec26b1bc5 0x151c1cb44a389d6 0x12a62bf8292894f)))) (q (q (q (w 0x183a256ca7314d9 0x398c1cb44e783ae 0x5e40ea81ba8a37 0x16ac27b8dd08a3b) (w 0x10862c6842089ef 0x369c4fd82830c39 0xe5a290c23b046e 0xd141ec45338a6e)) (q (w 0xf66419875a868b 0x12e229ac6af0e59 0x12243ad44b98ba6 0x20a43b744899136) (w 0x1df405387a08ae7 0x29e18a87390ba6 0xd1c3ce847b0aa1 0xc2c47b84c90692))) (q (q (w 0x1bdc0a986a10926 0x6040c1817d17b2 0x1e821a3c1af0efa 0xec4685434985fe) (w 0x131c181822b105a 0x60c0be80a70992 0x10bc3b743b18302 0x20b4685855b07d6)) (q (w 0x29c26584c9098e 0x10be0c0818302fa 0x8942b183fd1a11 0x6040be81830442) (w 0x1dba23dc4cb0992 0xe5c2a485471702 0x10bc1154563814e 0x29c1d887950ac6))))))))) (q (q (q (q (q (q (q (q (w 0x32940ab82428763 0x131c7618825105a 0xec4264818102fa 0x148c31d832a885f) (w 0x3b0c3ce86f70f22 0x5f45ec87390692 0xd1c1d881810306 0x20b4115842f0f2a)) (q (w 0x121405384c70992 0x1e54761882519b2 0x2f6426383b1085e 0x29c0c0818302fa) (w 0x89c23d8794868f 0x19c40187908763 0x26cc0d7876f0e72 0x1324263879d0b4a))) (q (q (w 0x20b41158ec30762 0x29c5ec84c9098e 0x6040be834710ce 0x3b0c41243478306) (w 0x7a40e94347868e 0x15142b9879483a7 0xec626584c90a72 0xec41a387d30e71)) (q (w 0x60c0be81811a16 0x11ee1108ca4885f 0xec4217820d035d 0x5f46858ec30f3a) (w 0x10be05381810306 0x156c65283fd0485 0x132c264818102fa 0x12141818794890b)))) (q (q (q (w 0xd1c217882d0456 0xd1e05384c9098e 0x10be26384c91365 0x271414c815d03fd) (w 0x5f40a281830302 0x1c84761879d0b52 0x10bc3b78ec31b7a 0x6040c1817d17b2)) (q (w 0x29c1a384e1030e 0x7fa217c4c70992 0x36f414c80d113de 0x60c0be8bd91d86) (w 0x7fe39080a70302 0xa662f784670999 0x2e043b785410f21 0x264c3b744858762))) (q (q (w 0x1df43c68b81085e 0x2f6423d8914885f 0x1c840c0818302fa 0x1e42265c2990f3a) (w 0x132c3ca881d085e 0x16a40ff834d090a 0xd1c39082990f3a 0x1c84501879c83ff)) (q (w 0x10be05383470532 0x131c1d884e10f19 0x7fc0c3842f0992 0x1ce41a486ae83ff) (w 0xec43c68a8f004a 0x1e740ff86c1085e 0x131c1a387210532 0x60c0be8bd90992))))) (q (q (q (q (w 0xe42053c0a70302 0x1bdc294879508f6 0x2f6439c83490f22 0x1e740c0818302fa) (w 0x174c05383831d86 0x112422840a7814e 0x606076876682fb 0x77a0c1c0ed0cf9)) (q (w 0x89c26d41ff8a8e 0x15c06480728533 0x15e0538dc113ba 0x1b32039c891072d) (w 0xd5c61943479a72 0x1ca1a4c0a70192 0x8e41da826d00ae 0xc1c3118349025e))) (q (q (w 0x77c0538439016a 0x1b0c1a486c70a72 0xed4136812f0472 0x2d421c83070c46) (w 0x27c5314057814e 0x9b419840738562 0x28ac03986b7076a 0x109449784b507da)) (q (w 0x37c35b8057084e 0xfa474b40578872 0x2112039c0a70192 0x1b5c74b83791aae) (w 0xe5c2d581af081a 0x211c4bd86310a8e 0x9b41e8806d156a 0x10e418380b5076a)))) (q (q (q (w 0x29c09740c9814e 0x143a1a4c3c90473 0x37821abcb8b09d6 0xec62d5873b0396) (w 0xac4160809f0f6d 0x11c23687550a9e 0x9b411580df0a7a 0xbdc40943e9876a)) (q (w 0x10be02b80df0636 0x10bc3aa83570ea1 0x8ac45c818708da 0xc41f483970b56) (w 0x109c2128b090072 0xed413680c90852 0xd24206805f00ae 0x3482018c3c907a6))) (q (q (w 0x2c24115803108da 0xc606483b504da 0xac41a4c2210a9d 0x211c0448d970432) (w 0xc40b5c8d702d6 0x32421c8307016a 0x16ac0d7403180ae 0xc41e840c98e5e)) (q (w 0x77e0ef81ae8063 0xd5e32c82d30ca1 0x19741c3854703be 0xdec1da826d0022) (w 0x6bc00185f683bf 0x16ac401873a8793 0x16dc29543d19bc2 0x243c1b18ddb0a1e)))))) (q (q (q (q (q (w 0xf4c1e8840d0696 0x61c1e480a702c6 0x9b44d38c29072e 0x178c13882b1076a) (w 0xf4c030809103da 0x10040ef85e1044a 0xb4c064409197ae 0x1d441c3874b072e)) (q (w 0xed41368091108e 0x2465eb837b0802 0x180c2a682a1013d 0xe5c39781af0866) (w 0x1d2c3a982d3091e 0xdec20083b504da 0x2444bd83870406 0x2d402b83cf0742))) (q (q (w 0x27e0188439060e 0x133c30189910bf5 0x22e41f588ca8193 0x186101822500c2) (w 0x123c2bd8e05072d 0xa841ab865f035e 0x27c064818700c2 0x80c048897b070e)) (q (w 0xdec20083b504da 0xc1c01883a1079e 0x18605a80570872 0x12340a18429025d) (w 0x100423b813d1076 0x243c1a74091814e 0xe5c2d581af081a 0x29c1da826d0efe)))) (q (q (q (w 0x249c3a08cdc813f 0x24439d85ab1bf2 0x29c20082d306fe 0x109449782448123) (w 0x6bc17a8553124e 0x360c01b809f0122 0x87c151827b079e 0x10c02088950436)) (q (w 0x10e41838b5f070e 0x9b4030822b016a 0xed402b803106f6 0xdc1f587fe806f) (w 0x8ac5af8043112a 0xed413683cf00c2 0x2d421c83070062 0xdc01e816a806f))) (q (q (w 0x10e41838057016a 0xe9428c40378062 0x18e42d5855f081a 0x2f5c1108227072e) (w 0x9b41e18ab50a9e 0xf60538631076a 0xfbc11587f106f1 0xed413683cf16be)) (q (w 0x10e418388470562 0x5dc16d803d016a 0x2d40b9884712f6 0x37c21c830700ae) (w 0xc615880370062 0xde01b806d1015 0xdc6cb40318062 0x2d421c83070062))))) (q (q (q (q (w 0xed413684a68063 0xf65eb81bc806f 0x1cba018c43d0061 0xe5a020c4891136) (w 0x15e28d82d31cce 0x1f7a030c24f13e1 0x16bc19240919d12 0x285c04882ec813f)) (q (w 0x2d41da826d0032 0xf3a048c4390062 0x10f40488ead111a 0x11e41e54091814e) (w 0x326053840b025e 0x1f520a1c25f0795 0x10341c789631196 0x50c09783eb07be))) (q (q (w 0x29c1da826d0192 0x3a2404f86308287 0x6450b86230daa 0xc405a80910286) (w 0x1d5200cc43d0872 0x24743f840918bc6 0x24204fc6c70d6e 0xe5c29e866113ce)) (q (w 0xfac2068689013e 0x9b411583ed025e 0x10f416480a7076a 0xb22048c0310032) (w 0x15ea0a1c019087a 0x4bc205840d01ea 0x1407780910286 0x29c05a80310032)))) (q (q (q (w 0x85c47d80568123 0x3d442e86890bf2 0xfac2068427030a 0xf3c1bd83ed025e) (w 0x24403f8b090192 0x10f400c800501de 0xed413680310872 0x6605380b50802)) (q (w 0x4bc012840b0319 0x4bc20680a70032 0x29c1d44031814e 0x196c124859a80af) (w 0x232c1da826d16f2 0xf4c0aa80e9030a 0x79421383eb07ca 0x8ac00c812f0846))) (q (q (w 0x15c1da826d0062 0x52c1e74031814e 0xc600c8031087a 0x1043ad80dd11f1) (w 0x1d543a981530e96 0x64075803080af 0xc615882a68033 0xeca048c019087d)) (q (w 0x29c57a40b584f6 0x376053834a8193 0x2152097c0a71045 0x29c4704143814e) (w 0x58e05387ec8297 0x210a0b5c0a713b5 0x29c0074173814e 0x36053800c801f))))))) (q (q (q (q (q (q (w 0x15e20bbc0a7149d 0x29c3e341df814e 0x7b6053849c83cb 0x2cb210bc0a708c1) (w 0x29c53d4249814e 0xa8e053838a84bf 0x3072176c0a71705 0x29c6194307814e)) (q (w 0xd2e053890e864b 0x2d9a1a7c0a712ed 0x29c66d4357814e 0xe2e0538cf486ff) (w 0x267a1c7c0a71759 0x29c2f543a1814e 0xea60538e2c874b 0x19fa1e1c0a71c91))) (q (q (w 0x29c48f43c9814e 0x43e053810e8797 0x2bca1e8c0a71301 0x29c02d43e5814e) (w 0xfa6053888680b7 0x236a214c0a71b95 0x29c37c442f814e 0x10f60538cdc8873)) (q (w 0x1172230c0a712b9 0x29c178445d814e 0x11e6053895a85e3 0x8c2215c0a70855) (w 0x29c30e4231814e 0x12160538d4e88f7 0x81a244c0a70f35 0x29c4284207814e)))) (q (q (q (w 0x9a60538268893b 0x159215bc0a7056d 0x29c09944a7814e 0x7e053801e8267) (w 0x14821cdc0a70735 0x9ac3e940a7814e 0x1d413a802e84d7 0xe2c001402f8926)) (q (w 0x68a0bfc17f058e 0x1dac0d1c3370672 0x250c2478b388717 0x123e3988339066a) (w 0x131e50d80191c35 0x5362a0814d0e61 0x23bc0a68a8500e1 0x131a264c75d029b))) (q (q (w 0x133656384cb82e6 0x1da2287c5a90ed2 0x143c3b58ad50346 0x68e0d781850992) (w 0xb4c3af810f08d9 0x68c3988337066a 0x43e26484c706b2 0xd640878cd70d71)) (q (w 0x43e26481a3091e 0x68e19b833505a5 0x1d7a087c10f0ec5 0x5343b141a38346) (w 0x14fc13687d6829b 0x53408787610ec6 0xce419a899c821f 0x123e22a84c6829b))))) (q (q (q (q (w 0x1d941cb85370ec5 0x1a6a087c8ef021e 0x2772264c10702a6 0xcd41998093076e) (w 0x1154263875d0bd2 0x1d842d487690b5a 0x16b41c1810f0b5e 0x26743b2410f821e)) (q (w 0x1cc41c181a2876f 0x13243af41a3835e 0x1ae40d787310706 0xcdc19a84770346) (w 0xefa0d1c3830ebe 0x15d21dfc3350666 0x11de0d183370672 0x2132264c2fd1a3d))) (q (q (w 0x19520f2c4c703ca 0x19c03286b902ae 0x11340b143bf877e 0x88a0b1c359098e) (w 0xcc43f8843104de 0x169416084770ade 0x115422b87690cf2 0xefc3ae84c70892)) (q (w 0xcec19b86dd0672 0x133c02681a30e8e 0x150c3b142238dfe 0x1d82111c6ff0446) (w 0x1bfc026822303fe 0x1bec1bb41ff8346 0x1da42d2838a8447 0x2e8c1db426f8346)))) (q (q (q (w 0xce419a8763030a 0x1c640ff819b0346 0x9bc19dc76b021e 0x8641588d348717) (w 0x61c0e28247054e 0x14fc5a7851f08ee 0xcd419987630ed6 0x1c640ff87470672)) (q (w 0x1d842d58731021e 0x1d82199c1a30716 0x9bc0d185ab0676 0xe2e2a087628677) (w 0x1c640ff8353072d 0xcec199838b021e 0x66c5b9433b8eba 0x43c38c85ab0ec2))) (q (q (w 0x1d8a1a9c1ff0346 0x23720a6c76b029a 0xcd42b7813d0bae 0x174c3af83370672) (w 0xccc0c283530ed6 0x1d82199c33b0346 0x1d94199853f105e 0x9bc3b18185029a)) (q (w 0x43c38c81ff0346 0x5fc0ca83a0821f 0x5fe18389dc829b 0x6561da829b0eb5) (w 0x1b7c3118b5f1341 0x39428841a380be 0x9be0ad866683ff 0x133c263844f0af9)))))) (q (q (q (q (q (w 0xcce70984628537 0x3dc340812101b5 0x1d9c2fe8253055a 0xed40758cb30066) (w 0xc5438a837704da 0x94e029880711de 0x88c129838302c1 0x201c47783150e2a)) (q (w 0x13425c805380a6 0x12e2026c3770df6 0x174c09f4161804a 0x9415687850c6e) (w 0x134029837701d6 0x23bc029824b0066 0x1f52026c3970067 0xcc14a40538066))) (q (q (w 0x88e22484a2827f 0x10fa125c2b1092d 0xd6420942538286 0x131c22d85f884db) (w 0xab66b087b8852b 0x44c39f86a70d8e 0xc56393811d024a 0x96c39f80ff0601)) (q (w 0xcc1158113024a 0x816102804c8603 0x9a19ac2030db5 0x2c43aa82a90562) (w 0x49439f86c7016e 0x44e089811d0d4e 0xcc08986e708c5 0x2c442d83148227)))) (q (q (q (w 0xe0c1808113016e 0x44e22a8868816f 0xe0c2d68e0f0e4e 0xc0601987bc824b) (w 0x4943ba83890099 0xcde01985ec862b 0x144443c816b0c49 0x2d2405d8315048e)) (q (w 0x2ee1c180070016 0xce63aa89e7092d 0x1cfc09285db0f59 0x23fa19dc0330456) (w 0x21ec04380d116ba 0xcec05b81250016 0xcc1c1873f049a 0xe0410b85ca86a7))) (q (q (w 0x2a5c2c581ed0916 0x279c1cb87ff0a2a 0xbfc14687ad0562 0xcc39f87b90eaa) (w 0x1cfc126818519e2 0x85c1678686842f 0x1d541c1812501a2 0x34639f80b7082a)) (q (w 0xe0c05d827d04c5 0x85e15984aa8177 0x34405e80c30d0e 0x1b1c39f83830eaa) (w 0x105414680bb06a6 0x1ffc02640b7816e 0x1a9c156873e8177 0xe0c1a986c7016e))))) (q (q (q (q (w 0x2cc12582a6816f 0x1343ff86830336 0x1ee417f833b024a 0x1cfc05b87270eaa) (w 0x2ce18a85d30066 0x1ea205bc6190099 0xacc37640c38336 0x49615187fe81a3)) (q (w 0x38c09280871195 0x384c02641258c32 0x41c3f286ec8497 0x1d5416e86a704b6) (w 0xcc092839684c7 0x1ee403a87ac854f 0xb3e6ed8e3a855b 0x1e0c0a980e104c5))) (q (q (w 0x105c4ca42638166 0xc5639385ad1bca 0x98c09280e3072e 0x11541de41258066) (w 0xc540a781571c1e 0x2c0718025035e 0xa9c092873f0236 0x49622b8442804b)) (q (w 0x1ee2131c0330d5d 0x1d540d7873f1a72 0xbfc05642a78562 0x1ee40d783158e7e) (w 0xbfc3dc433b8e4e 0x974153885e86a7 0x56434387550676 0x2c1bc8668854f)))) (q (q (q (w 0x9436388c70eaa 0x1cfc17f873f0166 0x177c330433b8eaa 0x8ac47882b102b6) (w 0xcc3aa833b01f2 0x131c231433b8f72 0x16b43d680710eea 0x4fa1bbc0330e4e)) (q (w 0xde62d6873f049a 0xcdc3ff85f90c31 0xde41bb863508aa 0x70434387550566) (w 0xa9c19d872702b2 0x1862153c0250d8e 0x2c003845512f6 0xdde28987ac8677))) (q (q (w 0x17443db833b0665 0x124c23a83770976 0xe5c35387830f72 0x2cc1538da10b5a) (w 0xcce01980250d8e 0xcee01985ad08c5 0x6146718a310bf1 0x2cc07c88f112a6)) (q (w 0x2cc0c64025804a 0xa9c1998727004a 0x6bc156873e804b 0xa9c01286a70f06) (w 0xcc19c40258166 0x82e019820a81f3 0x262a153c0330661 0xcc24b42ad8066)))))))) (q (q (q (q (q (q (w 0xcce01989968663 0x24b219cc03311a1 0xcc52243778066 0xe2608788608703) (w 0x832087c10f0c51 0xcc115420d8066 0x1c601980708457 0x592009c0330025)) (q (w 0xcc35f41658066 0xe5e01987288717 0x25021dbc0330ae1 0xcc00043bd8066) (w 0xefe01987ae8003 0xe7a16ac03305a9 0xcc04f439f8066 0x7de01981f6813f))) (q (q (w 0xeb2181c0330605 0xcc29a43ad8066 0x116e0198532882f 0x68a231c0330f85) (w 0xcc22941a38066 0x18614680608067 0x1d5a18ec28d0639 0x16ac5c444538a76)) (q (w 0x6860d081a688eb 0x23a20d3c3eb0911 0x1c3c4d44477828a 0x8942dc4489898e) (w 0x1d4a24bc6a50cbe 0x922255c65f072e 0xd6426380730846 0x92603f831280e7)))) (q (q (q (w 0x2c2a189cbd70099 0x9260398249070e 0xf3403f88270455 0x1eac17f83eb070e) (w 0x16ac39d87510cba 0x1cc69683830492 0x145c35a40738ba6 0x1942090c1210d6e)) (q (w 0x92669083970a2e 0x248c25cc1cb0ea5 0x484124872f0d32 0x48602080731a42) (w 0x16ac32e8b550f55 0x19140c4804d1c26 0x87c1a687ff030e 0x4841158b09112a))) (q (q (w 0xfc0398383070e 0x16ac1cf41218072 0x1ffc0c380cf009a 0x2c2444a821f069a) (w 0x3fc0398383070e 0x384a067c039007e 0xe1c2d589630db2 0x81439f42498072)) (q (w 0x1cc1c182490dde 0x484067822b01fe 0x3543e940cf8082 0x16ac4b1875081ab) (w 0x33c3aa872f01aa 0xe40398383070e 0x1b2c24786c2819f 0x1b1c37785a50b56))))) (q (q (q (q (w 0x123c1d840d58d6e 0x14f41c186ef1906 0x194c25c83268243 0x48629e81210e5e) (w 0x16943a185b90d55 0x14f409083230dde 0x16e435341218706 0x35409087550e7e)) (q (w 0x1f403f822b1a42 0x1cc1c1805f00da 0x1d6c735875281ab 0x258c1cb865c8243) (w 0x348409086ef0b56 0x91463141218082 0x66c63589f903ae 0x13c41224205912a))) (q (q (w 0x332416384808493 0xe7c2fb87d2873f 0x10e40c389ff0312 0xd340eb824918c6) (w 0x7e430741898ffe 0x8140c480451252 0x6141c38b090f92 0x4841db40458706)) (q (w 0xe1c022822b1a42 0x33c06a80730706 0xe1c1f683cc808b 0x1212022c04501aa) (w 0xe6c0f684370816 0xe1c03f8b090f92 0xd441294073808a 0x19b2067c39b067e)))) (q (q (q (w 0xe0c00280cf0032 0x33c21182388033 0x1cc00c84c7109a 0x662e98387008a) (w 0x692022c5f70099 0xfc587407382f2 0x1fc1c38963000a 0x102c245403f8032)) (q (w 0xf343e483d10472 0xfe01f838700fe 0x14a067c0f30e4d 0xb843d840d597ae) (w 0x1ecc39287530e7a 0xfc189822a81e7 0x2de427b83128243 0x64002840b030a))) (q (q (w 0x5e61c1803f0456 0x5e424581e501a9 0x8ac00c83870706 0x37441c1403f807e) (w 0x258c00c812102f3 0x6601f8039070e 0x24a01cc5ab0099 0x293201fc7d30b56)) (q (w 0x1112090c27b07ee 0x26520c4c0ed08aa 0x8c07682af0932 0x66c28041898312) (w 0x1114206812e834b 0x17142e184750766 0x1ecc2af855d09d6 0x61c13d8e590f56)))))) (q (q (q (q (q (w 0xa74581801b0542 0xb2c37b82370432 0x270c54a401b858e 0x5cc22184a5081a) (w 0x86400d82a10a62 0x1eac2d387bf0f1e 0x17142c0401b846e 0xec0eb855d108a)) (q (w 0xb2c37b82370036 0x1eac2d387bf0312 0x14c424e401b8f1e 0x139c1c7874f0a4e) (w 0x75c11b81f31606 0x19bc6cb8abb001a 0x1e3c0c480950036 0x6e3d585a70f7e))) (q (q (w 0x16fc097c4d10415 0x7962d3804c8313 0x1320f6c2b10661 0x7dc3ad41f39cb2) (w 0x69c4ee41f7823e 0xfc3e985a70f7e 0x292a01fc7ab0352 0x132401380bf03c6)) (q (w 0x10424685830dee 0x11542c382410d5a 0x169c3df815b13ba 0x1d14146879f0fa6) (w 0x1a341fe81af0f12 0x1eac3ad86cd02ba 0x1e458940bf9cb2 0x10426b41a78336)))) (q (q (q (w 0x8ac705874502b6 0x2fe0d780bf034e 0x69e0cd823d10b1 0xff40d380010455) (w 0x69e26781af051a 0xac431680a50d19 0x4cc1c4844908ae 0xf5c115841d05a2)) (q (w 0x472182d307b6 0x69c33383c1052e 0x133c3d9891913ae 0x1e243a2828d0f3e) (w 0x1dec36681af1be6 0x396400d804c814b 0x6bc01f87448037 0x2fc6838666807f))) (q (q (w 0x1d143ad86cd007e 0x6c11587b3035e 0x1d142dc86ac807f 0x2fe0a9875b044a) (w 0xfc05f81570ccd 0x6e0d7801b0456 0xfe0708777024d 0x97a05fc221054d)) (q (w 0x230402640e181da 0x34c1bc41a78b5a 0x69c3d240d38566 0x69c14a80b6834f) (w 0x34c34381850b5a 0x69e4b9875281a7 0x1ce0f0807311fd 0x6a61cc817313f5))))) (q (q (q (q (w 0x78627e846f1299 0x78e3b6853b0f05 0x7e621682830351 0x222a09dc13b16b1) (w 0x98c1ec4205849a 0x94e30d804c8483 0x8aa13dc3fb0455 0x42439742839126)) (q (w 0xcb402642d38e96 0x1d0c1bb8744865b 0xd561aa80dc86f3 0x111a1c3cdf90099) (w 0x1321c4c4450e1e 0x23fc115406180c2 0x87c0dc84288737 0x14ec10641b9843a))) (q (q (w 0xece400804c8763 0x103405ac4ef0169 0x252c1a88090876f 0xf0603c822a8123) (w 0x16221ebc5490419 0x29dc16685cd102e 0x8f411543d981be 0xb0400e8260847b)) (q (w 0xfee693803287db 0x105620a80e30885 0x8aa20ec2370455 0x35646d341d583aa) (w 0x10a6506822a8847 0x10b644c83770d99 0x592237c8990099 0x2c0c115447585fe)))) (q (q (q (w 0x126645b822a8917 0x12208bc11719b1 0x2bec391404989fa 0x12960598638893b) (w 0x14721c2c3850d85 0xc5c34a4237846e 0x12ee0c9804c8973 0x132639385390e45)) (q (w 0x592268c4b10099 0x2a9435344d785fa 0x13de0dc8b5889e3 0x14063dc85370f65) (w 0x1c9a287c2ff0bb9 0x1b32288c72508b6 0x8aa287c6b70a1e 0x141c1f245138436))) (q (q (w 0x66c09d84f68a2b 0x14660f6813289ef 0x15228dc2c10dd9 0x1f6202ac05f1626) (w 0x14760c287b11176 0x1ec46d6856d05c9 0xb9611587430212 0x1cd428cc2ff0a31)) (q (w 0x15428e451f8f12 0x1a242d283b50336 0xde43e985a505ca 0xc6c766863e80ab) (w 0x66c34180ed01ca 0x5cb 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4422075381113130070810340863950895),(1,1121499123901980838),(4,788217353950683191),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,149741191130541283453327168935843458269218),(10,136904701501641),(11,9187451394952520015931),(12,14698537099),(13,8892366591301348458610),(14,127005874454574),(15,75264524642104469267742834),(18,16107331696),(19,292766415130451997),(23,36224667892131409047116063613332463633),(24,100617260679225),(25,136351656599662),(26,65890515934622652018720782),(27,113807373164591),(28,7718420583),(29,1941675),(30,126457729695791),(31,1035928530280669298),(32,12483526717),(34,136354877825134),(35,1245208),(36,9187564043225038971025),(38,966766),(39,936862535705043083),(40,7919747119),(41,126456051949678),(42,5030634338626878607946110883979295),(43,1080983769819897920),(45,1121498023584948377),(46,3948013104425213583391),(48,126456320344119),(52,824246152782291087),(53,1116995523670302840),(55,108864201736338),(56,7919722575),(57,569508639837290073493062369414),(58,563008783400787997),(59,113813010768017),(72,14497210569),(73,121510666289266),(74,1121528810648805490),(75,131951999500318),(77,33249481911539516882378766),(78,69521204549132506755227802),(79,9150666024536668233758),(82,596756922445344295612738142322),(83,9187564043225642967215),(84,5030607089437871499056580351451162),(86,35738154885145),(89,131956093378672),(90,9187514493733734596722),(91,16107815030),(93,16108011638),(95,11878801464),(97,8523220017003560591474),(100,118761216082077),(101,932332544376094855),(102,101167352160403),(103,1080966177365295158),(104,292766415063326745),(105,72542411883648704596860959),(106,126456051949615),(108,9150409306712719835270),(109,6457112614357624340626),(110,14228750536),(112,113811735560327),(120,3947959048583220944910),(121,136351925583978),(123,716152614362857526),(124,1117024661197946940),(125,842273746303631424),(135,1837523629186318408),(137,136903895998611),(139,614090803558139171936910303347),(140,707150362641645626),(144,1022417732740636786),(146,14094114966),(147,1035941174060408946),(148,74962256293718157952106630),(149,8043492070650799120522),(150,66800715536541482602315915),(151,35969601890166022993207310),(153,8892371076209278574706),(154,1121528812863619241),(157,1040432131384664214),(158,50583642456138),(159,531455546046693398),(160,113262180819002),(161,1777868),(163,9150620991290315456632),(164,8855085735304879136783),(165,16174973137),(166,9187320822454533054599),(176,12550660142),(177,15503843470),(178,1040432126820360252),(179,6107553827),(180,91819019944070),(181,1121530463741853896),(182,98416089710726),(183,124804368777350),(184,14905419600110310195234),(185,16711885004),(186,95117554827398),(187,1121528812595175628),(188,126458535526519),(190,977347647512674408),(191,136903963345041),(192,837770147750010995),(193,981898530502271091),(194,1859699),(196,294663885563072229661584252942),(197,136354877784128),(198,14631256179),(199,15436726383),(201,131956025974874),(202,702611574950985787),(208,1085467577432727686),(209,7600770207383070752783),(210,9187564043223428407471),(211,102258876735531),(212,1121530463808970928),(214,562999986166915101),(215,1532018),(216,297137347494716231541116469282),(218,65287528845420871700570141),(220,833264898855452814),(221,8486322025807343861928),(222,13892501614),(223,1121528813870252208),(224,83566574952471),(225,118761551487123),(227,1040445325658185842),(231,1040432681274720431),(232,981898531509198990),(233,10994750418568285085706),(234,102815948431406),(236,563014831788744783),(238,19940712121438404135620792215157440546),(239,9187564043225978830963),(240,9187564043223495475315),(241,1080983771161682010),(242,8121073767),(243,1121528813869990059),(245,56221470790647125033336846),(246,12415672380),(247,1121515066753458342),(248,4169459600053045157905),(249,15436054646),(250,1035927977571762235),(251,788217356367257724),(252,1121528813870031024),(253,1121528813870252205),(254,9150422813657874776121),(255,1040451924338860179),(256,119309226369078),(258,36574359992890324420911129),(259,1085493968799203442),(260,4058499894839557218318),(261,495422350444249102),(262,8121114734),(267,4243043903368260214809),(273,1049458018310078520),(277,1425454),(278,136901681406105),(279,450647957290506994339308322833),(280,8523413689381267292328),(282,83570467921944),(283,8892366574258851537069),(284,14228791503),(286,132503030603822),(288,8043483044207405793335),(292,594267440659900176538755268723),(293,1080990362124550254),(295,126451823632439),(297,1035941171711295566),(298,136351656960057),(301,1080966175620202557),(302,100617327632498),(303,113809520967815),(304,136351656902713),(305,66524816048183),(306,950359589014364275),(307,130300517449788),(308,74962293196215708481609896),(309,132498533605431),(310,9150666051479267909839),(311,10537107472),(313,995345550931353631),(314,981871590654828571),(316,37783027522077269000945690),(317,1040432681274703918),(321,1044962120432017454),(322,4612194984014522212400),(323,1116994974383554617),(327,4612221982521132769306),(328,69823841881951980240494706),(329,69521278381151396480745587),(330,8855477611153214087283),(331,4058644027621966602257),(332,4169459615997977174063),(333,1121523314701435022),(337,127007485771918),(338,114363102224523),(339,4362534960),(342,4362567728),(347,128107937382514),(353,100066095161398),(354,684582881448034328),(356,7674777888649368551563),(359,72542411870119763772825617),(360,7969475375035735818254),(361,981886977643372571),(362,7919493167),(363,136351858475160),(364,64878770217019),(367,32989308665898),(368,563016478237351991),(369,4665493998454194715584839088037935),(370,5030609565318577259088698239574047),(373,109412078534791),(374,119311173279886),(376,136904768585912),(384,131956832059510),(385,7919771695),(387,14228791441),(392,72845455256518530608226440),(393,15436005423),(394,72542411928684700870565913),(395,12215099446),(396,75264118768700493536960559),(397,35738154827807),(398,1117025211222253623),(399,62266173752288553118916752),(400,136351656632426),(401,136347160264768),(402,132505916866772),(403,4058499894839557218321),(404,1080983767805853755),(405,292766964886405167),(406,136346824269854),(407,1080983769819873344),(408,4362567736),(409,66524816048184),(410,8486326530504804843567),(411,1117024656701653102),(412,68723839270941),(413,131956831313975),(414,9150670554527931392200),(417,136905372541104),(418,136355885195379),(419,711604479212322846),(420,97311141593119),(421,132505379938511),(423,121510196502728),(425,1080925487582650427),(426,127007821758663),(427,132506722140336),(430,1040455772629491847),(435,121509928050845),(437,1035946675645587662),(439,414381198463688735),(440,136903225057395),(441,8855085739152230539320),(442,66497856869814173953056908),(443,68727597850734),(447,842273747646120104),(448,8892393607397393309752),(449,1794162),(450,1080990365010280478),(451,1117019163908227130),(452,981893580485443699),(453,15436726390),(454,8117553794013985955987),(455,71333560143779537324466315),(456,68723839295536),(458,495454789460172877),(459,35738154819601),(460,1121528813870227632),(461,837760799686606894),(462,9887873682463994781706),(463,1121523863920238773),(464,98967590625448),(465,8855364976076176875535),(466,6715425585332478730355),(467,819690870269198384),(468,1040445324047597707),(469,101712812056624),(470,126457662586927),(471,1080966175620038714),(472,66528171925583),(473,136354878373998),(475,1121522765348094066),(476,1040432681274695731),(477,495439944778072078),(478,515029000099201080980258095169),(479,7919722543),(480,113809185431598),(481,132506655105243),(483,1035948324644380819),(484,114912857866354),(485,113813144912019),(488,14832853192),(490,136354877866095),(491,66528171647023),(492,616566683083127464639046238323),(497,62871780481830575305588880),(498,14832697501),(499,132505044328590),(500,6973711529761297465501),(502,74961923896482730284007449),(506,131956831338543),(507,124808731189362),(508,1040455770481967273),(509,1117005969500299311),(511,15235178610),(513,9187564043226314096814),(514,69521277890198556306432026),(515,8855279415932480438384),(516,16443531378),(518,14295916658),(520,117112149532786),(521,9150666051479267909830),(522,120411020058771),(523,819723310023057468),(524,981901281160478835),(525,360331405596942367),(526,132503030833198),(527,6862895922687750103071),(528,4612231018861204013112),(529,75264524642104463696863291),(532,8892172917275247042606),(533,9187564043225978699891),(534,927828392778031134),(535,1121522765012779208),(536,545000433077911608),(537,1103501769634365555),(540,6863013053119621095596),(542,98967590600871),(544,1117019165250478158),(549,563013731203112989),(552,545000433883349080),(553,508966136822898705),(557,7919771755),(558,136903896203464),(559,1121528813870293106),(560,72844680538322124993282214),(561,7718420535),(562,361522017892742082341798158395),(564,100063008055350),(565,72845455409661261185933454),(566,132505044336838),(567,113260301828126),(568,3947959051882494025745),(569,8043483010668542902303),(570,8523219989512682217531),(571,72543149884014941452976159),(572,1085466478256726191),(573,9187564043223227007144),(574,121510196109427),(576,1121523863920246935),(577,69521278340602505079373983),(578,120960776306895),(579,118757927313522),(580,8523377660582100615283),(581,1085462629361762350),(583,16711999695),(584,134704335839346),(586,75263602093174967797030929),(587,5756032727622200287279),(588,1121528812326428718),(589,121509860581490),(590,1035941176207597622),(591,127008089825415),(592,5313225301460251009071),(593,1049405241550372920),(594,1080984316354281584),(595,127008425353331),(596,69521278381151396682121331),(597,79171951231023),(598,1085497268072366281),(599,1085497266461335697),(600,131953878491194),(601,508967238281003088),(604,12214255644),(605,131956026032218),(606,68726725247036),(607,3947959048583220944913),(611,15503917263),(612,1080990366620835894),(613,136904701501644),(614,136905372786895),(616,131953878548538),(617,75264487744115471537471603),(618,13825392687),(619,8523219982912391176221),(620,1121523862913581171),(621,508967238281003056),(625,563016478237351961),(626,75264192600716640591093934),(627,932341891634405515),(630,68727262249020),(631,136905641074802),(632,131951865225244),(633,8892393607397661745211),(634,4612194984015260295197),(635,1040432130981806222),(636,6789226074074862731402),(637,13825392704),(639,13825335360),(640,16107143279),(642,1121523315976298665),(644,126458401308791),(645,119860592762970),(646,1080992019110232232),(647,1116992773749694494),(648,131953610113078),(649,96768432914478),(650,1121528814004576413),(651,35738154917936),(652,596756921153932566975830564923),(653,544971292999393305),(655,4888632708671522599905947657388097),(662,1121528813870399686),(663,2312459644815663473045342135771150),(678,136347428741184),(679,35737886392351),(680,1121523865061326963),(681,981903480251269235),(692,828762947421626482),(699,563009333156601885),(701,9187460449436949430387),(703,119860794826867),(706,1121516167875862643),(708,6863013045421294633075),(711,16711909457),(714,6863017558368784269427),(715,75264487744112722489966707),(716,539789010548616072404778049552),(721,1121523865262686420),(728,1035941176275222675),(730,79172421369905),(732,35738087718941),(733,569508639874179046496250486899),(734,1121523865396904051),(735,508963937866612783),(743,75264487744095128156168307),(748,37782879880570133077647386),(751,35737886384145),(753,292764765259030545),(754,279807698286494396312000520223),(755,35738154827823),(761,132505983885488),(762,972859989058871370),(763,136354877857907),(764,9150666051479267827827),(767,9187523502580377649304),(768,136351656558656),(770,15089887040847405711394),(771,3318029),(772,119307682897975),(773,2312459644815663563120083932143647),(774,1035947773277429850),(776,64875481489455),(777,11031603344631304355874),(778,136354877857856),(779,1040432681274695839),(780,16107815023),(781,1035941171979771982),(783,1117005965272440910),(784,508963937799495697),(785,711649014735487006),(787,6863017558368448749683),(789,9150422816962517073967),(791,136901480038553),(792,1035908187906162790),(794,1859771),(796,1080944184179867760),(797,4612231019410489835577),(798,113807171895399),(800,80273610948714),(805,4612167936026263920666),(806,1121528264047370354),(813,9187577558973267247304),(817,1085463729074856075),(820,6752183906659956383770),(822,569516195771272647961903939699),(824,119856365101171),(827,7785363769252576936051),(832,69521278336081311319507059),(836,136351656632435),(840,1085494515534741673),(841,75264192456577260037800087),(847,9187564043225643245683),(856,644073574545883183),(862,569518312498392242719450267763),(871,134704335847539),(872,824241204979908742),(874,819735405792378934),(875,837749804301860922),(879,927821796849270862),(881,981864992377716826),(885,8597218666330316988586),(886,35738087784477),(887,64878769872943),(888,1117024664419229808),(894,9187564043223428407410),(896,927784408151613483),(898,4058639521273291857951),(899,1121528813869965426),(901,127006882013353),(902,616566985868164852638689968280),(903,981904029939548275),(904,508942496047783953),(955,113811735601266),(969,74961887021007882399752251),(971,932347389729431687),(979,120411019985010),(989,72543592907666668718784627),(994,131956832059503),(999,8892371099300633428145),(1000,131956831797359),(1001,7919747131),(1004,1040455772025577647),(1005,136354877857898),(1008,8486484160886587252763),(1021,1121528813870244013),(1023,16108011631),(1024,136354878374007),(1030,282280554095039643588122443794),(1031,100615985512590),(1034,914299449940336669),(1035,131957033328807),(1036,132506722082992),(1037,8486475166338696528006),(1040,7342299581281179262993),(1043,535964093811908625),(1045,72540862402179761428758575),(1046,1044962122311065775),(1050,927827290380312637),(1058,80273610948732),(1059,80273610948672),(1061,8855364983774905753642),(1062,127007553347786),(1063,62126769537071),(1065,4612167953620597465117),(1067,1117005969500332110),(1069,1040432131183337622),(1073,927827290380279867),(1074,1121521114201645228),(1076,120411020255379),(1077,136903090692231),(1079,842260551895662682),(1082,8855274911783164182555),(1085,932341340804694166),(1087,136351656632384),(1088,43525498952222501857919007),(1090,132506654736553),(1095,14094229639),(1096,131951999442974),(1098,1040432130981970062),(1099,1035941174596984862),(1100,113260301770782),(1102,8486340029205837258813),(1106,85769021038653),(1107,113257147269167),(1108,114363102060679),(1109,481935193277063182),(1111,127008761045127),(1112,7600900817820719300686),(1118,1035923583082487942),(1121,8486340030308973068315),(1123,8855419042361449373723),(1125,16107552879),(1126,842269349062525062),(1127,1040445877024710791),(1132,833263249520951440),(1135,508942495779119121),(1141,7637740263871517638790),(1144,102816686727315),(1149,8486434621845811880075),(1150,136351858401432),(1151,837765749099577482),(1158,136353267253359),(1160,136903694032953),(1161,14496981139),(1162,66524816007216),(1164,13825441903),(1169,270248416054075421),(1170,6752310067930112245898),(1173,1035914783432228894),(1175,132505916866767),(1176,842260551895662620),(1179,1080943079768596527),(1190,132506721845420),(1193,1035930730914758803),(1199,8486344547653704138899),(1200,355825057190502431),(1202,4612194984014522097711),(1203,8043618185727237677083),(1204,136905372786896),(1208,132506722214096),(1210,936862535503962271),(1222,4612095881731566354463),(1226,16711827606),(1228,4058644027621698166801),(1233,97311141625887),(1236,127007687565462),(1237,62871780463815627778539664),(1238,6457108099760933838907),(1240,113261912383542),(1241,127558852821199),(1242,1085494518420725936),(1243,4612167953620597694493),(1244,1085494518957400233),(1248,932332544376094859),(1251,562999985160208413),(1254,14497235079),(1256,927828394523099279),(1257,8043708257726630379551),(1258,1035946675645563080),(1259,119855089573963),(1262,16711909584),(1268,56826413423925238221193367),(1269,15906570445),(1271,13288808598),(1272,1035930181091385402),(1273,116010826260627),(1284,1121522765146996936),(1285,508950193568473105),(1287,1040432681274695833),(1288,1121530461929537689),(1295,4612231017210325770269),(1296,6161707942969434431502),(1301,1080950781651591198),(1304,9187519004479986278547),(1308,34458075586179676921987090),(1309,8855364983772758269967),(1311,1116992773347090489),(1312,7748434236364347834515),(1316,981886983818403975),(1321,132505044082827),(1322,9150666051479267647654),(1323,792729753094414482),(1327,1103446787610132562),(1329,9150296712868308394014),(1331,9187302805306304856208),(1336,136904701657289),(1338,126454441361438),(1343,127008761258150),(1345,797223999825731614),(1347,1121528812863561843),(1348,16175128777),(1353,136904701452438),(1354,9187564032779745624237),(1356,127008090022023),(1357,1035927977571672118),(1360,1121515068766748853),(1361,936862532618076299),(1368,16711786699),(1370,932325396946477102),(1371,9187564044322335940742),(1373,1085468127255666827),(1378,132506722107595),(1387,1040455772629557383),(1390,127007485812883),(1393,1121530463137489065),(1408,562985691509022737),(1413,132505044336782),(1414,131953610055734),(1415,8486322025257252274310),(1416,837766299459616934),(1421,6899902026121131114550),(1433,118760544723082),(1450,563012080190840849),(1452,1040432681274695830),(1455,788210208669253766),(1456,936862534161784971),(1463,914291204677189674),(1464,32989308600346),(1465,127008761307302),(1468,8523413689381267292294),(1474,936862535705018507),(1482,127008760782983),(1489,1121528813870399654),(1495,1121515068766945464),(1503,508963937799643153),(1504,927828394320977935),(1509,927828388952268815),(1510,4058639516323945988113),(1512,56826413423925238221193362),(1515,15435948079),(1523,842260551895662656),(1526,127008760971335),(1527,824246152782233734),(1528,96217939001479),(1537,100617260753031),(1546,7969939295830436675730),(1552,8892141388779454971934),(1556,4058499894839288782865),(1557,102266997956777),(1558,8892141388778314014750),(1567,131957033476281),(1568,113813010899089),(1575,1080981022584717456),(1578,544997681681260569),(1585,96768768655499),(1591,136905372336297),(1595,562982392370028573),(1604,62126769504303),(1609,563013731270271005),(1632,4612194984015260254237),(1633,6752296548333794738314),(1644,74962256293718160435437736),(1655,4612194984015327404061),(1656,517946396499173398),(1659,837769589873303595),(1669,1035926881885814886),(1672,4058639521273291726862),(1673,32989308665882),(1675,355810761995763743),(1680,131951059410991),(1683,13825335343),(1687,97315168198715),(1689,1121530463808970936),(1692,68723839295544),(1694,132506990280849),(1699,517946946456313882),(1707,563012080190840879),(1708,101713214709819),(1717,562985691508981786),(1720,131955220668463),(1736,9187527987483609186358),(1740,927820692370874383),(1746,1116992773615968284),(1747,1121528813870317752),(1750,1116994973847191595),(1755,1022417731935420554),(1760,1117019162029252638),(1766,819742001586921502),(1768,126456051982451),(1770,1116994970222714923),(1772,1117012566570098778),(1773,1080966172666880043),(1774,136351656673399),(1775,7600896314764337471503),(1776,126451824091242),(1777,1116994974384054330),(1778,1117024661198004336),(1780,131955220652110),(1786,8892371094902654230704),(1788,1117019163908300858),(1790,124806851911818),(1794,1116971880411979792),(1801,1080990362393010288),(1810,1040455771018895529),(1821,355820107844632593),(1829,4612194984014454841361),(1831,8043618171438351753274),(1832,539798077934985043193031524410),(1833,8486484144393913065499),(1834,842273747645841542),(1836,15436054639),(1841,126456320352314),(1843,126458467835994),(1854,986388934379659398),(1856,824254949747802251),(1858,9150427321111833264248),(1859,15435948096),(1860,1035908187906162799),(1863,74962293182698311858643142),(1864,1085468127255675049),(1870,2312442299146564760276648040136722),(1871,126454441304094),(1874,120408805597319),(1875,8043618173089632895114),(1885,594267438040160716415503294478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56447e83491621 0xd26158819b0e5e 0xac41a483390d2d 0x194219cc72f0266) (w 0x56c1a4c1fd0bbe 0x8ac429869702b2 0x1cf46f187450672 0x29219cc0550e5e)) (q (w 0x51400e81331ab2 0x6b46d240a58406 0x3774190831706fa 0x11a052c3b5014a) (w 0x34e425582c102ba 0x1d4c3d8800105fe 0xce4052822b0c16 0xed42678145063a))) (q (q (w 0x1e22000c04d00aa 0x1e1c1068dd90a32 0x156000874b0e6a 0x11cc71d815b0cb1) (w 0xbfc02a822b0396 0x1e043a587350f12 0x1622000c04d0002 0xac41dc405593a2)) (q (w 0x1a12052cd39131a 0x104198433982b2 0x504052891886f3 0xed4079822b003a) (w 0xee600085490a82 0x142a239c2e10f11 0x61da80010772 0xd646fa80991355)))) (q (q (q (w 0xee61f5816316e6 0x1de438d82e10ef5 0x26d2285c7490e66 0x14760c285198f9e) (w 0x1a7402382c1004d 0xe5c32b815b02ba 0xbfc3bc80a50456 0x1ccc28587490ef6)) (q (w 0x74444a43978002 0x1e5c3ec816f00fe 0x23f409082aa8a17 0x26412180891bfa) (w 0x37d41648db70e16 0xfac0b183b908ae 0x2260e38359098e 0x5141ac81c70a16))) (q (q (w 0x2fa155c18d072e 0xfac22b8df504c2 0x128c56242c9898e 0xfac22b846d04c2) (w 0x1124164875910fe 0xaac1cb84c706b2 0x13cc2c682668557 0xb261f5826785fe)) (q (w 0xe5e3c487350f0e 0x71e1ac81c70a15 0xee63b683970a3d 0xe5c1dc81450111) (w 0xaac3a580010eda 0x131c11189b28003 0x4239871c8113 0xaac39a874b0f0e))))) (q (q (q (q (w 0x88e1df87528003 0x1ccc3a183b10e7d 0x45e0c281168557 0x1a243db853b0fa5) (w 0xee600082aa872f 0xbe45df83650361 0x266438882a705f6 0x1bcc332823307ba)) (q (w 0x135c35541b18a76 0x133c3db81b102b6 0x11b62d280b686cb 0x11b43bc436586ca) (w 0xd9600083b906ca 0x41b280d30e4d 0xd9415583970762 0x56433d40d38002))) (q (q (w 0x1c6c6a3820510c6 0xaac08480d30ef2 0x34e00083650d12 0x34c0f1820d0f0d) (w 0x6142fc40d38002 0x34e00080d303c7 0x4fa08bc1170455 0x1a5209fc2610382)) (q (w 0x193c11982058b72 0xd9603686388557 0x1f4c1cbc5370ea5 0x15343aa872f0763) (w 0x1ee2069c00101a6 0x182c1dcc22b014a 0x1edc2678de50b52 0x1e0c30c87ad009a)))) (q (q (q (w 0x34c00087750e7e 0x11ce27b822a88db 0x128e0b282ff0ef5 0x135e1588a0f03f9) (w 0x237c328815b06f1 0x27ba26bc46d09ae 0x153c1a681fd01be 0x135c11582270e0a)) (q (w 0xdf4000861908da 0x49416d44d78e7a 0x216c52a8c2b07ee 0x4960cd8b590276) (w 0x594505826f0081 0x135c23680a513ae 0x1a140ac86a4814b 0x213c3d882c105fa))) (q (q (w 0x294115860b1912 0xa34069846d099e 0x49411540a589ae 0x294251873284df) (w 0x26b437140a588da 0x49407280ed0f12 0x8aa092c7350336 0x1cd43c081250bca)) (q (w 0x186423680a50eda 0x1aaa052c0d30002 0x5740ad8261004e 0x28fa092c8570362) (w 0x1a5417e833102ba 0x4942d483170c9e 0x215c6f1837d1416 0x29402683211bb2)))))) (q (q (q (q (q (w 0x4267846d0c32 0x49613684c6814b 0x8aa009c0131911 0x71c02f81b18a5e) (w 0x133c39f87ad02c6 0x7f4644426d851a 0x131c0e384570456 0x59417f87be83fb)) (q (w 0x8ac62a80468643 0xc8426381c708ae 0x34c000826d03fa 0x2dbc42641fd814a) (w 0x8ac0e5844d0472 0x104c25b8781038e 0x7f439a84c706b2 0x29406980010bd2))) (q (q (w 0x130426184da838f 0x7f40e384ba84db 0x34e46ee41c78002 0x378c263845704c2) (w 0x1342052c1c7014a 0x1ec20fec0a50002 0x2c343e942d985b2 0xd4c07c4321856a)) (q (w 0x3e60fe81c70002 0x13c40ad85b5054d 0xc843e980270a6e 0x40fe80f905b2) (w 0x1d4a013c0a5038e 0x133c146801d0c16 0x14ec300872f0e96 0x9c3aa80d30e92)))) (q (q (q (w 0x17c0b140a58002 0xa3426787530a5e 0x1cbc3a580d3003a 0xec2052c0a5004e) (w 0x1cbc3aa80a510fe 0x13da000c001004e 0x179a013c19b00aa 0xc0c39f405585fe)) (q (w 0x34e30c8032814b 0x3e644a804311fd 0x5a20e3c54d09f5 0x2b5c00c8b7303fe) (w 0x7fe11085b883fb 0x1eda16cc4210e89 0x18aa181c7b10a6e 0x36b471d8e0502b6))) (q (q (w 0x1efc17f82e50456 0x16943a1861f028a 0x110c205814a85cb 0xc8622b80df096a) (w 0xcc2172c2e50099 0xbfc190804707da 0x66c53f891907a2 0x24340a08d270456)) (q (w 0x61400082e50c32 0x71e0008383038e 0x71c0c281fd0001 0xca0e3c0010706) (w 0x98c4d842e58a82 0x71c0194263921a 0x98e0e3804104c6 0x7040268cf10281))))) (q (q (q (q (w 0x98c161815904c2 0x41c181c70d12 0x70427f86008383 0xa1c16c41c1838e) (w 0x24bc22486890e86 0x7040008a8907a2 0x115c09f4263838e 0x804131824d0d12)) (q (w 0x454483d1125e 0x6142fc81c70382 0x600083830382 0x70618182e10a01) (w 0x71e3a9845b0ea9 0x832131c5f70715 0x132161c7431cc6 0xb6600085f707aa))) (q (q (w 0x1c8a181c0010089 0x17dc05d432188d2 0x42fb81f286a7 0xe5429284b283e7) (w 0xec63ff8302872b 0x63a0bec4eb02f9 0xb6416183030592 0x41d881f30002)) (q (w 0xb0e1b383e483e7 0x40f98e870605 0xb66000838683e7 0x4243c381e50efd) (w 0xc0e3c9884e83cb 0x1efc3d585a70fa5 0x8aa1b3c2d90002 0x7cc1c143878f2e)))) (q (q (q (w 0xcf619e8b0a8763 0x2a617f81450151 0x81c22b84e3008d 0xbfc31d8d3887db) (w 0x24c1f686f10a46 0x1fc0d843ed876a 0xd6c19e863100be 0x1dfc1f58e8f06a2)) (q (w 0x86c0218b5e8363 0x8ac55a87971882 0x88411982270cba 0x1ddc0d886f1055a) (w 0x2a42d383ed0882 0x79417f828d0fb6 0xd9c00082d9009a 0xdec62040a983e6))) (q (q (w 0xfac1f3833c8363 0x405483b283cb 0x130c27640a98762 0x4731421b898a) (w 0x396405442d98152 0x40c7433d8002 0x151c17143518152 0x3a741c842e38bd2)) (q (w 0x2844c68b710436 0x3a2415f82b50576 0x42403f80851a72 0xd441ea8e6703ca) (w 0xb8c11582ff03e6 0x405482d9067a 0x2a400087ff028a 0x1f4a050c1f30706))))))) (q (q (q (q (q (q (w 0x28430a872f1d0e 0x2f0410540018002 0x7e09a801e8143 0x802054c3a50099) (w 0x614416413588c6 0x33616380cc83e7 0x292093c0e5024d 0x5146ef82270312)) (q (w 0xec2af40a58e7e 0x10ac22c81de8417 0x5cc367844283bf 0x7820d4c3990352) (w 0xe4469c82210562 0xaee22c84e48437 0xafe205844f13a9 0x189a16cc459150d))) (q (q (w 0x108c39642e38596 0x100452f433d8402 0x271a1a8c9d50cb6 0x1a721b3c44b0ace) (w 0x1db43bd877300ea 0x111420583548733 0x13bc50843558886 0xdbc0d8865e874b)) (q (w 0x13c4017849300ea 0x64c10183b5028a 0xc8401c8722805f 0xfbc03c846a80eb) (w 0x1c8c2a3805280f3 0x6c61df873c828b 0x131a1b7c4c90099 0x225c02643b18402)))) (q (q (q (w 0xe661cc8732876b 0x18841148065025d 0x8a64ba822a825f 0x1a721aec35d0c71) (w 0x24263822b1c96 0x1a5c35686470c12 0x12d4283897087cf 0xfb61f5845508ba)) (q (w 0x8aa094c16f0251 0x66411541918322 0x216042822a8333 0x8aa0cec19d0455) (w 0x80c04640818102 0x86610c822a811b 0x8aa10ec21d0455 0x80c121423b8476))) (q (q (w 0x87e10f822a8487 0x8aa0edc1db0455 0x80c3e8419b8336 0x1ee03d822a87ef) (w 0x8aa10ac2150455 0x1fc11542138426 0x21e043822a80ff 0x8aa108c2110455)) (q (w 0x75c115420f841e 0x104e10188ca83af 0x2362210c2031179 0x80c4d544238406) (w 0x112e587822a8857 0x8aa227cb610455 0x80c2dd445996be 0x11a61018b7888b7))))) (q (q (q (q (w 0x8aa235cc210455 0x30ac115446d94ae 0x12ce601822a8947 0x8aa25bcc410455) (w 0x21ec11544bb98c6 0x130e27c822a8983 0x2ada262ccc30455 0x225411544c98406)) (q (w 0x136e30b822a89af 0x7aa271ccd90455 0x80c4a941eb8406 0x13b6101866c89cb) (w 0x257a279ce910455 0x3a9411544f78406 0x13ee740822a89f3 0x100a285cabb0455))) (q (q (w 0x141411544038406 0x147e457822a8a0b 0x8aa290c9250455 0x80c2d845258dd6) (w 0x14a6331822a8a4f 0x8aa1f4c3e90455 0x6ec115452b90b6 0x14be348822a8377)) (q (w 0x8aa21cc4390455 0x118411541cf839e 0x68610181a088c3 0x8aa23cc4790455) (w 0x80c11843f987f2 0x26004822a8463 0x8aa241c4830455 0x2fc4115453391f6)))) (q (q (q (w 0x51e0a3822a8a6b 0x8aa035c06b0455 0xf8c11541338266 0x14e6466822a87c7) (w 0x8aa06dc0db0455 0x8dc11540a7814e 0x139e273822a846f 0x8aa29dc8eb0455)) (q (w 0x92411540c38186 0x7de0fb822a8493 0x8aa0d2c1a50455 0x6e411540498092) (w 0x1ce039822a8373 0xaea09dc13b0455 0x7cc11542038406 0x1e603c822a83e7))) (q (q (w 0x8aa013c0270455 0x3e411542bb85c6 0xb8e18f822a81f3 0x8aa18fc35d0455) (w 0x12bc11541818302 0xbe017822a86bb 0x1c72115c0650311 0x1bb435644af9982)) (q (w 0x8f403c42b5856a 0x22a452480ca80f3 0x57c28a85fe8a7b 0x2a1c15f80dc8a2b) (w 0x10419942bf82e6 0x47608e84c08667 0x34634280d10d49 0xc7a1cbc3970ea9)))))) (q (q (q (q (q (w 0xce2059c0190166 0x13c40c980b30a6e 0x224410b8c77131a 0x140430c833b030a) (w 0x118c1cb84b1049a 0x55411a80b2842f 0x85c69c82b3031a 0x186428084b1072e)) (q (w 0x2ce19d818508c6 0x85e291830903b9 0x2cc11ac4130099 0x10472840b38b5a) (w 0xc7e3a2873d083e 0x54c1f38e4f19dd 0xe0c18f86b502ae 0xa343a284d113e2))) (q (q (w 0x1cfc397873d0166 0xa4614884c6863f 0x114c03283dd0135 0x4196409b979a) (w 0xc5618a8686865b 0xce61cb828d0c01 0xca43a4815b1101 0x1adc1c1848f0e96)) (q (w 0xce40e38009049e 0xc7c05987550ea6 0xc7c0e0832c838f 0xf4424241c1838e) (w 0xde415883a5005e 0x54280846702b2 0x1a1200ac7ff0c32 0x140417f8537015a)))) (q (q (q (w 0x13400a8501062a 0xc7c0e381c1012e 0x9e406840158166 0x13c4083849302aa) (w 0xe0c0a982ff0326 0xc7c00a804d0a02 0xa5a00ac0b3038e 0x1b343bd866713ae)) (q (w 0x56413a828f005f 0x242f481c702ba 0x24c22a84b507a6 0xc7c1278383091e) (w 0x25e0e080b3002a 0x25c02382b306e5 0x2b60e3831f002a 0x10d44ca80ab1829))) (q (q (w 0x2b418384ef081a 0x115404984b5012e 0x241278383091e 0x2cc14681c1002a) (w 0x404f4009863e 0x2200ac009051a 0x9d41474097846a 0x5740ac802f0652)) (q (w 0x27741e980090826 0x93c1c1848f0126 0x25c00a80b3063e 0x1d245e582d0813f) (w 0x1d4c35b874b05a6 0xde40ad8372815b 0x123c22a80ad0566 0x2cc18f824f0706))))) (q (q (q (q (w 0x27c0238009002a 0x26c3334015812e 0xab419440978f66 0x55c0a98d210082) (w 0x2cc00480150706 0x22427f4009863e 0x554130832d1d0e 0x2418e828d030a)) (q (w 0x5600086b70eb2 0x22600083bf0d89 0xf5204fc3bf0f61 0x398c7438e5905c2) (w 0x14f40218072815b 0x54c04382290906 0xfb4733898d1d3e 0x3a1c72c828d015a))) (q (q (w 0xfac731824d17ae 0x10e0048061031e 0x6ea059c41d1529 0x182068c4990416) (w 0x10c1c140ad815a 0x88463781ba820f 0x4245b881c50722 0x396417f81071cce)) (q (w 0xa340568e871cc6 0x41e004806117ae 0x1cc1db834b089d 0x3fc12384c10042) (w 0x396417f8b7105be 0x7440e28e871cc6 0x63c043828d0906 0x240308bd70706)))) (q (q (q (w 0x41c74f8043015a 0x9ac397402180c2 0x3d40d440438012 0xd5c22a81f90e1a) (w 0x19d2030c4fd03c2 0xa9c23382b3058a 0x100c0308221014e 0x10c196828d030a)) (q (w 0x25a2021c0090042 0x10c056c45f0296 0x10e0048021065a 0x3ca07ac2e11219) (w 0x54c19940f38a86 0x1cbc3a182870d6a 0xad2083c001051a 0x1d6c3df86cd02a6))) (q (q (w 0x2262084c1070002 0x64e36586b70592 0x64c00a82551a71 0x10c14681070212) (w 0x58a00ac0090002 0x50435a8107810e 0x42600080430042 0x424000828d0a1d)) (q (w 0x2c2c40a86988327 0x1d6c3a5808702a6 0x6ee021800909fe 0x1efc0a98041082d) (w 0x41c01041c1851a 0xe0c0dd81c101ea 0x10c00a81090326 0x56021828d01e6)))))))) (q (q (q (q (q (q (q (w 0x3ce0b781691745 0x5401084cd0011 0x1154053806081eb 0x34bc4a64061830a) (w 0x13fc0a080610e0e 0x13f407a8d271232 0x240108043002a 0x20041b78009851a)) (q (w 0x86039844a802b 0x64262811d08b1 0x10e2021c18d010e 0xcfc14d407389ce) (w 0x70c2cb40a78996 0xe1207ac4550b0a 0x1832083c0011b82 0x144429181790aee))) (q (q (w 0x1c9418b86950e5a 0x42600487150e4e 0x63400c811308b1 0x1194423411d870e) (w 0x1fc1e086d7108a 0x1fc0c684a50226 0x4241c38353023a 0x374152812c8227)) (q (w 0x24422c84850472 0xe1c22a87770c9a 0x47608381090226 0x5b40b480311a71) (w 0x1ddc36b8845108e 0x474096c07f070e 0x2a8a08ec1090226 0x1ddc075853b0792)))) (q (q (q (w 0x4241c38113023a 0x47600483b10227 0xe0c0a0c4af0e59 0x1a5417e8725023a) (w 0x1c5c38a8727062e 0xf0410e411d8012 0xbfc15682211456 0x66c00086b50d9a)) (q (w 0x123c089811d003a 0xffc0e7416f8226 0x9241228e250946 0x87407c81d7096e) (w 0x5bc043821f0736 0x3e6089811d0336 0x259a03ac00900e9 0x1d4396822f0706))) (q (q (w 0x1c5c07c80790c9e 0x2419087250e2a 0x47637686948227 0xc5c529853d0041) (w 0x1d41c1848307d6 0x2408986b3010e 0x11fc0c6402181f2 0x1acc0438b0b125e)) (q (w 0x3e4100833d0002 0x8400487150e2e 0x2b1423383e28227 0x1241f58317003e) (w 0x152c35980011b22 0x84267800901f2 0x205434a401f8226 0x1cb4010c3171616))))) (q (q (q (q (w 0x7c04383830e3a 0x3e400487150226 0x12613386cc803f 0xb640b98aa101b9) (w 0x1ad41f580488227 0x3e400086cb0d6e 0x5be744804c8093 0x1240bcc3ed0319)) (q (w 0xe1c021404981f2 0x29d2021c049003e 0x1ca024c0011b82 0x3e4285800d083a) (w 0x64e3bb845880e7 0x3a05ac4110169 0x2d41a580b30932 0x64a05ac09504ba))) (q (q (w 0x21ac04a8073025a 0x7c07c80430092 0x21c0f280f8825b 0x14ec04a80728327) (w 0x4b40c9886b016a 0x1ce00f80f90086 0x7405ac3470d69 0x10c00081330562)) (q (w 0x4b6039801f01f2 0x4b404380bf0439 0x4cc158819b003a 0x7c07c80730086) (w 0x6e41e281fa810f 0x6945d188650506 0x10c099808709fa 0x3e400f80730336)))) (q (q (q (w 0xfdc4008050803f 0x37043774043803e 0x1ce00086c70d6e 0x21e00f83f70089) (w 0x62a039c073003d 0x7a07cc01f07ee 0x1e4c28b412d87ea 0x3ac07b89c10216)) (q (w 0x1bc46fc82270eee 0x21c0398009025a 0x3e600f804301f2 0x39c06583831d4d) (w 0x21c07c8005000e 0x1922021c04300e6 0x56453185df02b6 0x1922039c0010d6e))) (q (q (w 0xab4335822502ba 0x1cc34782fd0a36 0x1adc35a86cb003e 0xdc36140738002) (w 0xde000801f1b82 0x2439185470765 0xf400f4087803e 0x3dc03e81e4807b)) (q (w 0x2401e85f70eee 0x10e01b80870086 0x21c021808301c1 0x8d400f4037806e) (w 0xa8c04186d08087 0x21e07587770752 0x1cbc0aa81570691 0x7a065c073003e)))))) (q (q (q (q (q (w 0x11241de40f98446 0x5541e1892f04ce 0xdc03983eb0a96 0x63402180cb01f2) (w 0xdec03b84a08197 0x1e0435287b3035a 0x6c4308804d0a86 0x7c065838302a6)) (q (w 0x27e00f809f00e6 0x20c148808708d1 0x16942638163089a 0x27c0398037003e) (w 0x32e0f18086813f 0x54c6fa81ff0d55 0x21c1f5818503fa 0x1d0c39587590196))) (q (q (w 0x1cc01b8009013e 0x40467b8b70806f 0x1acc18b869505fa 0x7c00487170e2a) (w 0xfdc31e875080e7 0x16ac377409f803e 0x32e00f873f0e76 0x145c17c82fb0025)) (q (w 0x89c0e586e50f16 0x10c7098de10b56 0x32c00f84130012 0x35ac3dc4013813e) (w 0x1b1c6ab86cc8087 0x32e1388216813f 0x3e601b848f0025 0x10425e410b8706)))) (q (q (q (w 0x1934242848d0586 0x1d4c3ad852308aa 0x4b601b80f90eaa 0xb0c0c5c041109d) (w 0xdc22a864d090a 0x63609680f9003e 0x1cfc6ed88c70085 0x7c085812d031a)) (q (w 0x1ada021c037091e 0x7c02186b5013e 0x1eac580865c8087 0x42e0d8801e813f) (w 0xedc206829f0885 0x5dc0b984ef0b96 0x190402784aa825b 0x63610d86cc82ef))) (q (q (w 0xfac22a8a8708b9 0x2c2c04c82428327 0x6fc56281851c4a 0x1a8a0d2c4fd0ff6) (w 0x115416c83670192 0x1cec2d5810a8363 0x1dfc0d887aa8377 0xfac0dd803d0b56)) (q (w 0x69401b80430326 0xfac01b801f00e6 0x209c328403d8086 0x32436b8041009e) (w 0x11543bb812d0122 0x1cc435872f0216 0x7c01e803707d6 0x1ac40bb404f8086))))) (q (q (q (q (w 0x17cc0208b0b0442 0x4b404880c91562 0x13c22a877713ba 0xdc00f807310d6) (w 0x13e01e804307d6 0x11ec4dc840915c5 0x13c3fd86fd0217 0x10c01b8073007a)) (q (w 0x20c074825e807b 0x13e07589a88087 0x13c0c28a3113e5 0xf84551404f810e) (w 0x3ac3bb80f7025a 0x13b4221407390d6 0xe9a043c45501d6 0x1c5c38a8727044e))) (q (q (w 0x5aa096c01f0012 0x2444ca83350922 0x4b4435845501d6 0xf401b801f0026) (w 0x7c00481448027 0x24443580868123 0x21e01e8037003e 0x1b54396807d0041)) (q (w 0xe0c02184870e3a 0x1c8c2a3804d0a12 0xf400f80090e2a 0x21c03980870026) (w 0xdc01e80090026 0x8602b803c8027 0x1d140a98e4f075d 0x10e01e80f90706)))) (q (q (q (w 0x1041c181650041 0x3e401e812d02a6 0x1dc49b40578026 0x1a9c0d6839106f6) (w 0x54c02b87b90f06 0xf41c18021003e 0xda010c04301f2 0x2e8a021c02102f2)) (q (w 0x90c69981b30812 0x6fc02181570846 0x4c01083eb0ff6 0x4e01e8037003e) (w 0x1d2200fc5030405 0x1732010c013006a 0x39f406d40359ab2 0x66c34080eb078e))) (q (q (w 0x4c0c080eb0b12 0x322448885be806f 0x4c3808732807b 0x1ccc43185168087) (w 0x1543dc40578026 0x1ce07f866880ab 0x5b203bc0130601 0x11cc295808100f6)) (q (w 0x34846cc80f080f7 0x1d24397819502a2 0x3ac03d407d8026 0x2062fb807680f7) (w 0x21e00983c7006d 0x24600481f50e29 0x11541a883710969 0x4c3e2803881b7))))))) (q (q (q (q (q (q (w 0x3e60ad865c8073 0x43c02580c1026d 0x14342b5839506c6 0x1734689860709d6) (w 0xae415e81710c0a 0x2dc419881c90562 0x56c461889d0d46 0x1cec3a88455011e)) (q (w 0x1f14026878b0dca 0xac424a404b8026 0xb4025865d11be 0x1d443b886310f46) (w 0xf6402380390d86 0x60422a82bb10d2 0x4c3e280810122 0xda413989dc811f))) (q (q (w 0x1114200840f0d7a 0x115400989950d02 0x3e2060c77f0e76 0xd9c17f86a30e22) (w 0x12c505865c81f3 0x11c01687a306fa 0x30407280df0c62 0xe436187710efe)) (q (w 0x24415d8181011e 0x92c04080130f8a 0x1cb2023c0130f8a 0x2a6c06d848d002e) (w 0x21c38b87151ba2 0x204009800908aa 0x22743344017808e 0x1cec07581531ca6)))) (q (q (q (w 0x5c01c87230ea2 0xe0c00bc0470012 0x1934049817e8073 0x1d4c0318020808f) (w 0x4c35b87490ca6 0x1cf411982848043 0x12e00987330ca2 0x197a040cb550cad)) (q (w 0x2d54324865900ba 0x1004010804b0102 0x27742c7802f06d6 0x1f1422a8093008e) (w 0x41c01c80170026 0x11c0a482d08043 0x231c3c1877508aa 0x41c01086c70f5a))) (q (q (w 0x8601c80170026 0x17606c81310a69 0x7dc040cb550b31 0x54c3ed805d09f6) (w 0x1bc46fc803f02ae 0x5403b84410c2a 0xe401080170026 0x2402380ce802b)) (q (w 0x5401c80170026 0x1040f684c2810f 0x8401c8153065e 0x206c4ee408f810e) (w 0x24622a809301d6 0x21c0108013000a 0x5600b8039002a 0x4c00a8127011d))))) (q (q (q (q (w 0x1b1a00ac017010e 0x42fb86b70dde 0xf4c01e4017802a 0xc6422a89dd044e) (w 0x1dc2d58e130ea2 0x370200bc015002e 0xf7405240218002 0x1ad4399873b0ca2)) (q (w 0x5400987c50e7e 0xf61b589dc8073 0x194a00bc0170705 0x1d442d58047025e) (w 0x4c3e287550e92 0x1dc0108017002a 0x1dfc07c87aa810f 0x23e2d58e130e76))) (q (q (w 0x5c00980470071 0xe604380770042 0x21c0478013008d 0x11e00b80770042) (w 0x24c2c78189013d 0x21c04780390f8a 0x348400b80770042 0x4c00a80471782)) (q (w 0x21c047803900aa 0x11c690801700ee 0xc0c0a98017802a 0x5430a86f11bf2) (w 0x55c00b402180ee 0x19441ee822a8073 0x11e00987330e76 0x24417581531491)))) (q (q (q (w 0x115407587a7088a 0x1e8a02ac0130b56 0x3484023806501e2 0xe432e87c5002a) (w 0x1dc01080550ee2 0x1e940098109002e 0x42403b802100aa 0x5e08b8015802e)) (q (w 0x102010c013016d 0x6543a5403982b6 0x1ccc0f88650808f 0x26c39e40778026) (w 0x2a0c25d40878ca2 0x394076819b0252 0x1ad435b85a504de 0x8400486cb0d66))) (q (q (w 0x1c92047c0150002 0x1a541c182fd0282 0x1c5c38a83170d12 0x30c03d40918012) (w 0x8404880170137 0x1ea00bc08f002a 0x23c00b8727004a 0xcaa00bc0150012)) (q (w 0x56c531868f05fa 0x2f04078408f82ba 0x1aec11386c5011e 0x4c36386b50d6e) (w 0x1d4a047c0170002 0x15341c1874b00fa 0x1f60108017011e 0x55c6ea8e3b1c09)))))) (q (q (q (q (q (w 0x24600985a50c3e 0x1cf41be815700ed 0x4c39983830e6a 0x55c04740778bd2) (w 0x2962dc86a4813f 0x213c17e84bf0c8d 0x54c1138057014a 0x1f40488077013e)) (q (w 0x15e04780170042 0x55c69083a31d75 0x5c04780570eaa 0x5e01085e90026) (w 0xd541e883f313b9 0xfcc1c640579526 0x15c1e880ef13ba 0xd9c396405782ba))) (q (q (w 0x147c53880570e3a 0x840098201030a 0x1a5438a8015002e 0x4e202bc009062e) (w 0x20340518137073a 0xae40b88d130c0e 0xcc40e481cd057a 0x1b4c0ae86731246)) (q (w 0x40438b82fd0e3e 0x193c38a83170d2a 0x193c02b87250012 0x1acc34a82fd0e22) (w 0x2438b8715062e 0x7401c816480af 0xb8a01cc057002a 0x4c01c8027017e)))) (q (q (q (w 0x7bc2ca82b1003a 0x15c0cd801708aa 0x11d40254077802a 0x4c049858f005e) (w 0xe0c00e80210bd2 0x15c00a8077002e 0x192c3ad402f8072 0x1adc34c81010ea6)) (q (w 0x62a01cc15b0e5e 0xbc01c802f02b6 0x1adc0d384768073 0xc9c32b404b8026) (w 0x21c021c0130086 0x15c1c8809680af 0x12c0f585e90086 0x4c01c8d211782))) (q (q (w 0x8601780210bd2 0x1ee425d82ff1345 0x1cfc3aa84f90c72 0x1c9c0cd86c7004a) (w 0xbe00a80090042 0x5401783b90f05 0x1cfc3aa80090e4e 0x2dc2017c0210d8e)) (q (w 0x1cfc0ad887504b6 0x212c01780211bb6 0x4c010802f1bb6 0x1c5c15587148043) (w 0x19dc4ca402f8012 0x54c01780eb0336 0x5c010801502ae 0x1c5c1028714805f))))) (q (q (q (q (w 0x205c2d140398012 0x265422285890816 0x34840a9803901d6 0x5c22a841502ae) (w 0x82021c02f0042 0x234407404b82ae 0x26543dd800b0172 0x34840a9803901d6)) (q (w 0x127c01780430096 0x5c00a801308aa 0x392c3ad40178042 0x4c3a486530ea6) (w 0xe600b8382805f 0x1c6c39280810e59 0x2438b8715062e 0x82021c09b0026))) (q (q (w 0x10c017818b02a6 0x12c00a80170072 0x1ec00a40178042 0x2400b8727004a) (w 0xb3c3aa40158042 0x12c33080130eea 0xed200ac015002e 0x48428f40178026)) (q (w 0x11ac4e884bb02da 0x4ec239852b004e 0x66c00a801301be 0x1ada010c0090d66) (w 0x1adc0ac8a63016a 0x57401040258002 0x1bb2010c0010092 0x1adc35a802114c6)))) (q (q (q (w 0x8600080250d1e 0x72c5b8838304e9 0x1b2c04485a50d8a 0x1ad435b868f05fa) (w 0x601280210002 0x8600980090939 0x961c18093040d 0x24391804d0b56)) (q (w 0x119c11680150026 0x9e009818f0002 0x126c017c5070b79 0x5400989dd085e) (w 0x27ac69e403988aa 0x4c0af82bf047a 0x10e0008455002a 0xe2024c0130715))) (q (q (w 0x4c02182bf07e2 0x1e8a01cc001002a 0x1974031804385a2 0x1eaa025c45502b6) (w 0x1f8402586a306ce 0x16ac39d80390efe 0x401380130c36 0x4c22a80250092)) (q (w 0x10ba013c001002a 0x102c0a58325005e 0xbe22a80150026 0x4c01783190079) (w 0x10a017c75108aa 0x19c017877f0fc2 0x1154009861b0b56 0x422a8049004a))))))))) (q (q (q (q (q (q (q (q (w 0x960098027002a 0x5e36185ab002d 0x81c36682b70069 0x540098455002e) (w 0x401286b70d6a 0x9640c82f0802f 0x9e004801d0e2d 0x54004833d0e29)) (q (w 0x5427e81f3004e 0xbf40f68da6804f 0x194a017c6950402 0xf4c1fe843f1042) (w 0x77c22a89dd0d3e 0x4c4538749002a 0xd60008017004e 0xd342f1841b0cad))) (q (q (w 0xf4c1fe82b1087e 0x11544ee8da70d3e 0x5c013801303be 0x2b401a80150002) (w 0xd600a80170002 0x400b818d0029 0xe601a86b70d6a 0x66c23581e70431)) (q (w 0xff40df403d8dfa 0x72c71d8649185a 0xe436286fd007a 0x1acc35a86b70d76) (w 0x4c0048017006a 0x132000c001002a 0x55c00040178042 0xc5c130811c8043)))) (q (q (q (w 0xd600487170e2a 0x136c09d84a305b5 0xd402685f701d6 0x38ea01cc00102aa) (w 0x1de433280391baa 0x840098323041a 0x4c00489b08043 0xd60aa80348073)) (q (w 0x63a01ec13b05b5 0x55401e40438026 0x6144dc80eb09b6 0x400a80390086) (w 0x4c0108d270042 0xe60a980008043 0x2ca013c02700e9 0x3340e1800f0296))) (q (q (w 0xaec00a803708aa 0x9e0108001004e 0x203a01bc013075a 0x1cec44e845b00e6) (w 0x16ac07585270ea2 0x9c01c8013006e 0x1c52013c00100ea 0x540048717005e)) (q (w 0x265422a869e805f 0x84000802f01d6 0x860138039002a 0xe0a00bc801002d) (w 0x7643ad40278042 0xbe3a4874b0ea6 0x1cc27d40378026 0x1e4c075803f00ba))))) (q (q (q (q (w 0x40a986151bf2 0x5c02480270042 0x54c00d859908e2 0x18546fc8157004e) (w 0x5c02487db0882 0x8400080150026 0x1cbc0238748802f 0xd4000403d8026)) (q (w 0xfe0f68132806b 0x841c181530079 0x10401f803d8002 0x5400b80210072) (w 0xf6c51c4017806a 0x22ac09e81050726 0x16442fa85d90286 0x324c1be80651c76))) (q (q (w 0x1cf43a28e4f0ca2 0x1d0c39987350d2e 0xe4020803d0e6e 0x4c0758157002e) (w 0x401080350706 0xfe0098398806b 0x72c71d85990ccd 0x55c01a803f092e)) (q (w 0x8401c803d0706 0x1cb200bc0170002 0x54c34a8715035a 0x1c74392837d0002) (w 0x24009871b004e 0x14a4285800c8013 0xe62b484c2806b 0x1cec01ec0550099)))) (q (q (q (w 0x2400b8001031e 0x1543a8403f8026 0x5c0008009006e 0xac40a98378806f) (w 0xdc04a80350072 0x5c01080090706 0x11ea01bc001002a 0xe416580370e0e)) (q (w 0x5c0008095006a 0xd600a80210012 0x1dfc3d189b70d45 0x6c01f803d0ee2) (w 0xd400480131a4e 0x40a980270042 0x42a000c015002e 0x2404a80010e0e))) (q (q (w 0x600a8021002e 0x374405d400985ba 0x562e980008027 0x200bc2510001) (w 0xc34000401b84ae 0x9e09180008043 0x201ac11f0001 0x4340004037822a)) (q (w 0xf617980008073 0x201fc11b0001 0xbd400040418222 0x11e0d780008087) (w 0x2024c2e90001 0x76c000404b83aa 0x15e177800080ab 0x202ec2590001)))))) (q (q (q (q (q (w 0xc3c000406385ce 0x1ce004811880cb 0x203ac86f0001 0x2f9c00040779636) (w 0x1be037800080f7 0x203ec9e90001 0xdfc000408197a2 0x22631a8000810f)) (q (w 0x2047c4e50001 0x13dc000409191e2 0x25674280008127 0x204bc9310001) (w 0x101c000409b9162 0x28e1f48000813f 0x2001c0030001 0x14cc00040a588c2))) (q (q (w 0x2ce2148000815b 0x205ac0fb0001 0x1ac00040bb828e 0x2fe29c800080d7) (w 0x2004c00903a5 0x58400040c1846e 0x33e72a80008187 0x382000c14d0001)) (q (w 0x64400140d9810a 0x1ffc1d940db8596 0x2ccc387888e81c3 0x1c338821d0046) (w 0x304292894c8047 0x8c11d808681cb 0x1605980050966 0xf041ae803b0a25)))) (q (q (q (w 0xf845c24023847a 0x122c21e82c70226 0x1fe03f80db043e 0x8541d082c70005) (w 0x2fa059c0db0096 0x1b7a000c04b0002 0xfc01a807503b2 0x12141a783cc81db)) (q (w 0x3c620782ed0472 0xfac0f282110415 0x20041c580e101f3 0xddc48a875a81f7) (w 0x3a7c2a78e868203 0x80422b82610202 0xfac1348971125e 0x394110823b0716))) (q (q (w 0x200407d80bb01c2 0xf3a05dc047002a 0x5aa042c08506b6 0x15fc1b584a9084e) (w 0xdb42a940e188aa 0x10bc4ee83410b7a 0x2902070c45501c2 0x2fc02b80c501e2)) (q (w 0x3f2062c2110742 0x3c057804304fe 0x110c21284191226 0x39406b816e81cb) (w 0x3160568dd1018a 0x31423e812b1329 0x1454064802901a2 0x11542c289dd010a))))) (q (q (q (q (w 0x1e405680c1002a 0x4c05d83eb0932 0x4c0c780528027 0x1cb2009c0c3008e) (w 0x1c74392871b03b2 0x1ffc02280468053 0xa841e281b880f3 0x17342ce8995087e)) (q (w 0x14342cb843313ba 0x3d42c2816b09a6 0x5406d804708aa 0xaba03cc01300f2) (w 0x79449782130876 0x158420e808712e2 0x3a3c07c84f304d2 0x2161f58013002a))) (q (q (w 0x12c05f80cd0741 0x2b600980db01b2 0x1fc06480cf14cd 0xfac06c84550b0a) (w 0x11c0c980ad0046 0x8e03c80850026 0x38203cc04704c6 0x1e4023807f802a)) (q (w 0x16740a540858046 0x83c055855f0516 0x12416380030552 0x41d0803b00ae) (w 0x600980db0096 0x57c2e385590145 0x282414983fd084e 0x115416c862f085e)))) (q (q (q (w 0x5406d80470046 0x1e400080430026 0x2ebc06e40a3810a 0xe3c298855502e6) (w 0xd0c289802502ea 0x21c0318199053a 0x5c02e80a508f2 0x1e406d80010146)) (q (w 0x1ba00bc013010a 0xd8405c857b0542 0x87a012c2d91412 0x1dfc01282d100be) (w 0x378430d8455000a 0x54011838b0b56 0x1e404280470002 0x30c009801701fe))) (q (q (w 0x11c0c285f90003 0x4e023800581a6 0x5e03280210879 0xd645b9821503a1) (w 0x8e0008185002a 0x132012c23b1109 0xd1402c405d921a 0xf9416b83750516)) (q (w 0x12b4063815b02b2 0xe8402a80490076 0x147c05f804b004a 0x960008013030a) (w 0x90445282e51069 0x8c00a8025005e 0x7643c340258d12 0xee3df87b10ef2))))))) (q (q (q (q (q (q (w 0x8c3448029004a 0x1c441a4025802a 0x9202cc241114a 0x1474000402580ae) (w 0x34045821e80af 0x19400b802102b6 0x341208028801b 0x614000851f05ee)) (q (w 0x14bc344805700ba 0x4c02180150002 0x1464000400d804a 0x56409f8316802f) (w 0x10b436540258d12 0x5400b8247004a 0x360098185001a 0xbc01480590075))) (q (q (w 0x6143448017001a 0x360238013002a 0x2e42234013807a 0x2b7423640178162) (w 0x1f3c00680130002 0x960c28001000a 0x110c26e88190285 0x2e40588219002e)) (q (w 0x4c006800108da 0x245401d4005800a 0x8843448029005e 0x11c0128015000a) (w 0x2954712827a800b 0x14044819b09c6 0x21c290400d8002 0x12c02a81851372)))) (q (q (q (w 0x4002800d0336 0x15642ab83808027 0x73c158808909c2 0x135c10c80a500d6) (w 0x340cd801d0026 0x160238001000a 0x111c2e080af0515 0xe8426f801b088a)) (q (w 0x12402581850a0a 0x2f2006c001000a 0x17242e68289086e 0xe8400d800d09ba) (w 0x400281850a0a 0x17042a9400d8096 0xe842ce801509be 0x12c00081850a0a))) (q (q (w 0x13742404013800a 0x34055828b0026 0x14141d080490036 0x140258001030a) (w 0x137c61f8444801b 0x137421b85508027 0x4e05e840f0026 0x5e26f8c3f1665)) (q (w 0x4c00b84dd0d25 0x154006805b0502 0x61428283a10036 0x36002804b0002) (w 0x4e2d689d31b99 0x22c0ad8017816e 0x54011800d043a 0x12006c0bf00aa))))) (q (q (q (q (w 0x40068211014e 0x5c0ad82448037 0x1414006801b002a 0x12c0008005030a) (w 0x61428f8000801b 0x3ba006c03d001a 0x1200dc489052a 0x2a2011c001091e)) (q (w 0x12012c08100ca 0x10c03e8265132a 0xfe4012800f00ca 0x3400081850c32) (w 0x4c026400f8046 0x5400780168027 0x4d42e5400f8046 0x84021827d04ee))) (q (q (w 0x340078619000a 0x5401180170046 0x5456e801a801f 0x5e0078001030a) (w 0x68c1be8bed1a21 0x26c0b486230c82 0x4020803700e6 0x5c0c286190026)) (q (w 0x2e52007c00f002a 0x3c0ce821f0112 0x360238001001a 0x140068061008d) (w 0xa9c00e400d8002 0x2cc10c82210562 0x1400182c70372 0x30c000800d0336)))) (q (q (q (w 0x7a430980088003 0x37441898000800b 0x1600281dc8013 0x16b4006c4d50001) (w 0x26cc0db8230801f 0x3c0c2801396e6 0x12e2007c0010012 0x1cb400a871d10a6)) (q (w 0x3c35987250e36 0x240078201098e 0xb2c0cb80028013 0x5e1d58090801f) (w 0xc1418481ab0009 0xc6c68b82090a9e 0x1d2a002c067044e 0x32c644401b802a))) (q (q (w 0x6a00ec2270bce 0x1d4c0ad869910a6 0x1d4c000875b1056 0x40c06486ac8037) (w 0x1e241dd82d107a6 0x19c3d9801513ae 0xb400240218002 0x2772002c5b30c82)) (q (w 0xa641e984eb0b7a 0x14291802392ca 0x1600084550042 0x5400281670dc1) (w 0x115400f80171532 0x9b402684cf030a 0x35c400d8001044e 0x8a002c0010012)))))) (q (q (q (q (q (w 0x1dcc6f4801788aa 0x35c4002877b0e92 0xc8c002c07f0002 0x1efa00dc0011ae2) (w 0x16943d886f3003a 0x133c00d8d71009a 0x1402280050002 0x22aa002c0011ae2)) (q (w 0x214c35384a70b1e 0x1dd43dc80150f06 0x46b883370f5a 0x35c40028a3b0496) (w 0x148c00b40058002 0x1adc3628d710d9a 0x5e00080050d8e 0x35c400b820d0d95))) (q (q (w 0x282002c001000a 0xa840d48221047e 0x61c1cf847b09b2 0x13f45d1800f0a5a) (w 0x140048d27030a 0x22ac3bf400f8002 0xb6421783d3002a 0x19c0068de10b56)) (q (w 0x349c00782530002 0x2002c0050002 0x1534017400d85aa 0x30a200bc015000a) (w 0x25841a684e9030e 0x1aac0ad8665044a 0x1ec43c3837d10a6 0x5c00685a50f7e)))) (q (q (q (w 0x42a48015030a 0x349c106400d800a 0x3400287790002 0x1b2a002c00504c6) (w 0x1435d800f07ae 0x16ac237400d8002 0x16002800d0d86 0x123c3a8400d837a)) (q (w 0x28845b9400f8b56 0x411380178002 0xd9200dc185001e 0x5c61f8d210122) (w 0x6c26380a71366 0x5e0c2886b0002 0x3400b805f014d 0x142668009000a))) (q (q (w 0x173c0bd8420802f 0x1e9464482b10006 0x21ac2d58001001e 0x3400b80050012) (w 0x761f783108037 0x7400fc5e30cb9 0x76435808f0c62 0xac00e806d003d)) (q (w 0xb2c16382cd1a16 0x404786310562 0x5ec26c401d90d6 0x7400184c90842) (w 0x18c400c85850036 0x16ac0078017011e 0x144358001001a 0x104c00040038012))))) (q (q (q (q (w 0x2f5c00284cd0006 0x12001c0010006 0xc022800303c6 0x1a3406f8488801b) (w 0x163415882c10122 0x131c22484510862 0x37d404c842a801f 0x7f45b983eb02c6)) (q (w 0x24000818506b2 0xc0228005001a 0x131c2c6817c801b 0x2f5c3d887b31366) (w 0x17a40018005030a 0xe000800d0a86 0x61426384550249 0x1694007400d800a))) (q (q (w 0x7f44d986cb09d6 0x61435b8005099a 0x24ac004800d0006 0x400186c50a86) (w 0x161af83888007 0x27045f7804f011d 0x26435800101d6 0xe22006c4030001)) (q (w 0x5400380e905d6 0xfc0138004800f 0x1407b400f81d2 0xfc013803501d6) (w 0x10146f04005851a 0xa00bc5ab0c36 0x2340a74007800e 0x6e0ab80028033)))) (q (q (q (w 0x16f42a88c4f13b9 0x13d46c8401d88aa 0x1a5438e87250e5a 0x7426a85ad0e2e) (w 0x400a80e1099e 0x6845d18052803b 0x46938185003a 0x469380330036)) (q (w 0x6200ec00302a6 0x2e00580e302ae 0x27200cc0150f75 0x265400c869f05b2) (w 0x203c03480eb08aa 0x89418585e68033 0x169470287bf0d56 0x54c0348019009a))) (q (q (w 0x349c40780b50016 0x2e0008003003a 0x40c2801301a9 0x108c6fa40138016) (w 0x2441ef85f911fa 0x270436883cb0126 0x61400080eb0012 0x4c00a800302ae)) (q (w 0xc0aa80070016 0x16b40078076800f 0x2e02880099ba2 0x11544e6400f9a4e) (w 0x1c00780008027 0xc42ef400f8006 0x27a008c1690022 0x1ec320884509ea)))))))) (q (q (q (q (w 0xd400ac075012e 0xfc3dd8013007e 0x4e0018007004e 0x3cc0768493002d) (w 0x1d404b8641108a 0x9c01f803501fe 0x6c00180070026 0x660cf8ba2802f)) (q (w 0x1a8c3d584550369 0x16ac30d8de10efe 0x5c073801909aa 0xe400d800f0026) (w 0x6140018007004e 0x5b4008400f8002 0xd4000801180f6 0x4e0018007007e))) (q (q (w 0xfec26a80050bed 0xc0038001001e 0x3e0c18012800b 0x52009c4130015) (w 0xd4000801310d6 0xc0038005007e 0x2400683128027 0x4c00180070002)) (q (w 0x21ac0084009830a 0xfc01a80010012 0xc003800502ae 0x2c00d800e8013) (w 0x1c01380010826 0x792000c0050006 0x2e1f58083119e 0x1ec4228a1f0129)))) (w 0x40058075012e 0xc003803f006a 0x238009000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h80 h95 h96 h97 h107 h112 h117 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1126,Z2064,(R u63 Z3273 63)⟩,⟨Z343,(R u82 Z1328 82),Z2311,Z3933⟩,⟨Z621,Z1509,Z2680,Z4022⟩,⟨(R u82 Z912 82),Z1880,(R u125 Z2955 125),(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u34 Z2137 34),Z3582⟩,⟨Z406,Z1375,(R u112 Z2368 112),Z3954⟩,⟨Z659,(R u63 Z1569 63),Z2753,Z4043⟩,⟨Z964,(R u98 Z1932 98),(R Z3016 u126 126),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1227,(R (R u107 Z2218 107) u111 111),Z3866⟩,⟨Z472,Z1413,(R u34 (R u18 Z2557 18) 34),Z3974⟩,⟨(R u80 Z709 80),(R u98 Z1736 98),(R u63 Z2820 63),Z4062⟩,⟨(R u82 Z1011 82),Z1985,Z3111,(R u82 Z1011 82)⟩⟩,⟨⟨Z308,Z1282,Z2265,Z3914⟩,⟨Z550,(R (R Z1470 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),(R (R Z2910 u119 119) u128 128),Z4091⟩,⟨(R Z1074 u117 117),Z2040,(R u63 Z3233 63),(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1153 u151 151),(R Z2088 u43 43),Z3488⟩,⟨Z347,(R u82 Z1334 82),(R u125 Z2322 125),Z3937⟩,⟨Z634,Z1515,Z2691,Z4028⟩,⟨Z924,(R (R Z1899 u97 97) u117 117),(R Z2962 u123 123),(R Z4132 u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1192,(R u98 Z2152 98),Z3641⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),(R u63 Z2398 63),Z3958⟩,⟨Z665,(R (R Z1627 u16 16) u160 160),Z2762,Z4047⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u63 Z3025 63),Z4156⟩⟩,⟨⟨Z262,Z1236,Z2223,Z3897⟩,⟨(R Z506 u66 66),Z1428,(R u98 (R u82 Z2583 82) 98),Z3978⟩,⟨(R u80 Z752 80),(R u98 Z1742 98),(R u63 Z2826 63),(R Z4067 u96 96)⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z1032⟩⟩,⟨⟨Z328,Z1288,Z2269,Z3918⟩,⟨(R u107 Z556 107),(R u125 Z1482 125),(R (R Z2646 u119 119) u123 123),(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2922,Z4099⟩,⟨(R u18 Z1083 18),Z2044,(R u63 Z3241 63),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1158,Z2100,Z3496⟩,⟨(R (R Z377 u16 16) u136 136),Z1350,Z2337,Z3942⟩,⟨Z650,(R (R Z1548 u96 96) u126 126),Z2699,Z4032⟩,⟨Z948,(R (R Z1904 u97 97) u117 117),Z2977,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1200,(R u98 Z2160 98),Z3756⟩,⟨(R u65 Z443 65),Z1394,(R u112 (R u80 Z2476 80) 112),Z3963⟩,⟨Z669,(R (R Z1631 u16 16) u160 160),Z2795,Z4051⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R Z3042 u43 43),(R Z4160 u117 117)⟩⟩,⟨⟨Z281,Z1262,(R u107 Z2253 107),Z3902⟩,⟨Z512,Z1440,Z2603,Z3982⟩,⟨(R u80 Z805 80),(R u107 Z1777 107),(R Z2883 u184 184),(R Z4073 u96 96)⟩,⟨Z1046,(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z1046⟩⟩,⟨⟨Z332,(R u18 Z1299 18),(R (R Z2297 u61 61) u173 173),Z3922⟩,⟨Z565,(R u125 Z1492 125),Z2654,Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2934 u61 61) u185 185),Z4108⟩,⟨(R u82 Z1103 82),(R u112 Z2051 112),(R u63 Z3245 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1177 u95 95) u119 119),(R Z2115 u97 97),Z3521⟩,⟨(R u80 Z387 80),(R Z1366 u155 155),(R u112 Z2357 112),(R Z3946 u96 96)⟩,⟨Z654,(R u63 Z1562 63),(R (R Z2721 u61 61) u181 181),Z4036⟩,⟨Z960,(R u34 Z1917 34),Z2995,Z4148⟩⟩,⟨⟨(R u65 Z231 65),Z1214,(R u107 Z2200 107),Z3823⟩,⟨(R u65 Z450 65),Z1406,Z2499,Z3967⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),Z4058⟩,⟨(R u82 Z1007 82),(R Z1981 u167 167),(R Z3092 u188 188),(R Z4164 u126 126)⟩⟩,⟨⟨(R Z296 u66 66),Z1273,(R u107 Z2257 107),Z3908⟩,⟨Z544,(R Z1445 u96 96),(R Z2620 u179 179),(R Z3987 u96 96)⟩,⟨(R u112 (R u80 Z816 80) 112),(R u107 Z1789 107),Z2904,(R Z4077 u96 96)⟩,⟨Z1057,Z2017,(R (R Z3198 u61 61) u190 190),Z1057⟩⟩,⟨⟨Z336,(R u82 Z1319 82),Z2307,Z3926⟩,⟨(R u80 Z608 80),Z1501,Z2671,Z4017⟩,⟨(R u82 Z906 82),Z1850,(R u125 Z2944 125),Z4112⟩,⟨(R u82 Z1114 82),(R u112 Z2055 112),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1129,Z2070,Z3317⟩,⟨Z344,(R u82 Z1329 82),(R u125 Z2319 125),Z3934⟩,⟨Z622,Z1510,Z2681,Z4024⟩,⟨(R u82 Z914 82),Z1882,(R u125 Z2956 125),Z4129⟩⟩,⟨⟨(R u65 Z130 65),Z1184,(R u98 Z2145 98),Z3613⟩,⟨(R u1 Z414 1),Z1381,(R u112 Z2370 112),Z3955⟩,⟨Z660,(R u63 Z1571 63),Z2755,Z4044⟩,⟨Z966,(R u98 Z1936 98),(R Z3017 u126 126),(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1229 u96 96),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3868⟩,⟨Z486,Z1418,(R u34 (R u18 Z2560 18) 34),Z3975⟩,⟨Z722,(R u98 Z1737 98),(R u63 Z2821 63),Z4063⟩,⟨(R u82 Z1012 82),Z1988,Z3112,(R u82 Z1012 82)⟩⟩,⟨⟨Z309,Z1283,(R u112 Z2266 112),Z3915⟩,⟨(R u107 Z551 107),(R (R Z1471 u61 61) u157 157),(R Z2643 u119 119),Z3998⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R Z2911 u128 128),(R Z4093 u117 117)⟩,⟨Z1076,Z2041,(R u63 Z3234 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1154 u151 151),(R u107 Z2091 107),Z3489⟩,⟨Z348,Z1337,(R Z2324 u111 111),Z3938⟩,⟨Z646,Z1516,Z2693,(R Z4029 u117 117)⟩,⟨Z935,(R Z1900 u97 97),Z2965,Z4141⟩⟩,⟨⟨(R Z191 u66 66),Z1196,(R u98 Z2154 98),Z3670⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),(R u63 Z2402 63),Z3959⟩,⟨Z666,(R Z1628 u160 160),Z2767,Z4048⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R u63 Z3029 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R Z270 u2 2),Z1239,Z2243,Z3899⟩,⟨(R Z509 u66 66),Z1429,(R u98 (R u82 Z2586 82) 98),Z3979⟩,⟨(R u80 Z755 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,(R Z4069 u96 96)⟩,⟨Z1038,(R Z2006 u111 111),(R (R Z3120 u123 123) u128 128),Z1038⟩⟩,⟨⟨Z329,(R u18 Z1290 18),Z2276,Z3919⟩,⟨(R u107 Z557 107),(R u125 Z1483 125),Z2647,(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2927,(R Z4101 u126 126)⟩,⟨(R u18 Z1087 18),(R u112 Z2045 112),(R u63 Z3242 63),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1161,(R u107 Z2102 107),Z3498⟩,⟨(R u80 Z381 80),(R Z1363 u155 155),Z2339,Z3943⟩,⟨Z651,(R (R Z1552 u96 96) u126 126),Z2703,(R Z4033 u126 126)⟩,⟨Z950,Z1905,Z2978,Z4145⟩⟩,⟨⟨(R u65 Z225 65),Z1202,(R u98 Z2163 98),Z3794⟩,⟨(R u65 Z446 65),Z1400,(R u112 (R u80 Z2479 80) 112),Z3964⟩,⟨Z670,(R u34 (R u1 Z1663 1) 34),(R (R Z2801 u117 117) u126 126),Z4053⟩,⟨(R u82 Z997 82),Z1955,Z3071,(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨Z283,Z1264,(R u112 (R u107 Z2254 107) 112),(R Z3903 u96 96)⟩,⟨Z518,(R Z1441 u96 96),(R Z2615 u179 179),Z3983⟩,⟨(R u112 (R u80 Z807 80) 112),Z1778,(R Z2884 u184 184),(R (R Z4074 u96 96) u117 117)⟩,⟨Z1048,Z2011,(R u127 (R u125 Z3166 125) 127),Z1048⟩⟩,⟨⟨Z333,(R u18 Z1303 18),(R (R Z2299 u61 61) u173 173),Z3923⟩,⟨(R (R Z588 u16 16) u140 140),(R u125 Z1493 125),Z2655,Z4013⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),(R (R Z2935 u61 61) u185 185),(R Z4109 u117 117)⟩,⟨(R u82 Z1107 82),(R u112 Z2052 112),(R u63 Z3246 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),Z2117,Z3525⟩,⟨(R u80 Z388 80),(R Z1367 u155 155),(R u112 Z2359 112),Z3947⟩,⟨Z656,(R u63 Z1563 63),(R (R Z2722 u61 61) u181 181),Z4038⟩,⟨Z961,(R u34 Z1922 34),Z3001,Z4149⟩⟩,⟨⟨(R u65 Z232 65),Z1215,(R u107 Z2205 107),Z3849⟩,⟨(R u65 Z452 65),Z1407,(R (R Z2537 u97 97) u117 117),Z3969⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 Z1714 34),(R u63 Z2814 63),Z4059⟩,⟨(R u82 Z1008 82),(R Z1982 u167 167),(R Z3093 u188 188),Z4165⟩⟩,⟨⟨(R Z298 u66 66),Z1274,(R u107 Z2259 107),Z3911⟩,⟨(R u107 Z545 107),(R Z1446 u96 96),Z2623,(R Z3988 u96 96)⟩,⟨(R u112 (R u80 Z818 80) 112),(R u107 Z1790 107),(R (R Z2906 u119 119) u128 128),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1063,Z2018,(R (R Z3199 u61 61) u190 190),Z1063⟩⟩,⟨⟨Z340,(R u82 Z1322 82),(R u125 Z2308 125),Z3928⟩,⟨(R u80 Z610 80),Z1502,Z2673,Z4018⟩,⟨(R u82 Z907 82),Z1852,(R u125 Z2945 125),(R Z4113 u126 126)⟩,⟨(R u82 Z1115 82),Z2056,(R u63 Z3268 63),(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1133,Z2083,Z3328⟩,⟨Z345,(R u82 Z1331 82),Z2320,(R Z3935 u117 117)⟩,⟨Z625,Z1513,Z2682,Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),Z1887,(R u125 Z2957 125),Z4130⟩⟩,⟨⟨Z139,Z1190,(R u98 Z2148 98),Z3632⟩,⟨(R u1 Z415 1),(R Z1388 u95 95),(R Z2380 u126 126),(R Z3956 u117 117)⟩,⟨Z663,(R u63 Z1572 63),Z2756,(R Z4045 u117 117)⟩,⟨Z967,(R u98 Z1937 98),(R u63 Z3019 63),Z4154⟩⟩,⟨⟨Z244,(R Z1234 u96 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3895⟩,⟨Z488,Z1423,(R u34 (R u18 Z2561 18) 34),(R Z3976 u117 117)⟩,⟨Z724,(R u98 Z1739 98),(R u63 Z2823 63),(R Z4064 u126 126)⟩,⟨Z1023,Z1991,Z3117,Z1023⟩⟩,⟨⟨Z310,Z1285,(R u112 Z2267 112),Z3916⟩,⟨(R u107 Z554 107),(R (R Z1473 u61 61) u157 157),(R Z2644 u123 123),Z4005⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2912,Z4095⟩,⟨(R u18 Z1077 18),(R u112 Z2042 112),(R u63 Z3235 63),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1155 u151 151),(R u107 Z2093 107),Z3493⟩,⟨Z349,Z1341,Z2329,(R Z3939 u126 126)⟩,⟨Z647,Z1532,Z2696,Z4030⟩,⟨Z936,(R (R Z1901 u97 97) u117 117),Z2966,Z4142⟩⟩,⟨⟨Z194,Z1197,(R u98 Z2157 98),Z3697⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R u112 Z2472 112),(R Z3960 u126 126)⟩,⟨Z667,(R (R Z1629 u16 16) u160 160),Z2768,(R Z4049 u126 126)⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R u63 Z3031 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z276,Z1248,(R u112 (R u107 Z2250 107) 112),Z3900⟩,⟨(R Z510 u66 66),Z1430,(R u98 (R u82 Z2587 82) 98),(R Z3980 u126 126)⟩,⟨Z761,Z1746,(R Z2880 u184 184),(R Z4071 u96 96)⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z1043⟩⟩,⟨⟨Z330,(R u18 Z1293 18),Z2277,Z3920⟩,⟨(R u107 Z558 107),Z1490,Z2652,Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2932,Z4104⟩,⟨(R u18 Z1093 18),(R u112 Z2046 112),(R u63 Z3243 63),(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1167,(R u107 Z2103 107),Z3500⟩,⟨Z383,(R Z1364 u155 155),Z2348,Z3944⟩,⟨Z652,(R u63 Z1557 63),Z2704,Z4034⟩,⟨Z951,(R u34 Z1906 34),Z2989,Z4146⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2166,Z3800⟩,⟨(R u65 Z447 65),Z1401,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3965⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R Z2804 u117 117) u126 126),Z4055⟩,⟨(R u82 Z998 82),Z1958,Z3075,Z4162⟩⟩,⟨⟨(R Z294 u66 66),Z1265,(R u112 (R u107 Z2255 107) 112),Z3904⟩,⟨Z541,(R Z1442 u96 96),(R Z2616 u179 179),Z3984⟩,⟨(R u112 (R u80 Z810 80) 112),(R u107 Z1780 107),Z2897,(R Z4075 u96 96)⟩,⟨Z1051,Z2014,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z1051⟩⟩,⟨⟨Z334,(R u18 Z1308 18),(R (R Z2300 u61 61) u173 173),Z3924⟩,⟨(R u80 Z597 80),(R Z1494 u95 95),Z2656,Z4014⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R (R Z2938 u61 61) u185 185),Z4110⟩,⟨(R u82 Z1109 82),Z2053,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3553⟩,⟨(R u80 Z399 80),Z1369,Z2362,Z3949⟩,⟨Z657,(R u63 Z1566 63),(R (R Z2724 u61 61) u181 181),Z4040⟩,⟨Z962,(R u34 Z1923 34),Z3007,Z4150⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u107 Z2211 107),Z3854⟩,⟨Z455,Z1411,(R (R Z2539 u97 97) u117 117),Z3971⟩,⟨(R u80 Z699 80),(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),(R Z4060 u117 117)⟩,⟨(R u82 Z1009 82),(R Z1983 u167 167),(R Z3094 u188 188),(R Z4166 u126 126)⟩⟩,⟨⟨(R Z299 u66 66),Z1277,(R u112 Z2261 112),Z3912⟩,⟨Z546,Z1447,Z2630,Z3989⟩,⟨(R u112 (R u80 Z821 80) 112),Z1791,(R (R Z2907 u119 119) u128 128),Z4079⟩,⟨(R Z1071 u117 117),Z2021,(R (R Z3200 u61 61) u190 190),(R Z1071 u117 117)⟩⟩,⟨⟨Z341,(R u82 Z1323 82),Z2309,Z3930⟩,⟨Z615,Z1503,Z2678,(R Z4019 u96 96)⟩,⟨(R u82 Z909 82),Z1866,Z2946,Z4126⟩,⟨(R u82 Z1120 82),(R u112 Z2057 112),(R u63 Z3269 63),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1151 u151 151),(R Z2086 u43 43),Z3378⟩,⟨Z346,(R u82 Z1332 82),(R u125 Z2321 125),Z3936⟩,⟨Z628,Z1514,Z2690,Z4027⟩,⟨Z917,Z1893,Z2958,Z4131⟩⟩,⟨⟨(R Z188 u66 66),Z1191,(R u98 Z2151 98),Z3635⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3957⟩,⟨Z664,(R u63 Z1573 63),Z2761,Z4046⟩,⟨Z969,(R u98 Z1942 98),(R u63 Z3023 63),Z4155⟩⟩,⟨⟨Z247,Z1235,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3896⟩,⟨Z491,Z1424,(R u98 (R u82 Z2577 82) 98),Z3977⟩,⟨(R u80 Z751 80),(R u98 Z1740 98),(R u63 Z2824 63),(R Z4065 u96 96)⟩,⟨Z1025,Z1997,(R (R Z3118 u123 123) u128 128),Z1025⟩⟩,⟨⟨Z320,Z1286,(R u112 Z2268 112),(R Z3917 u126 126)⟩,⟨Z555,(R u125 Z1480 125),(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2916,Z4097⟩,⟨(R u18 Z1082 18),Z2043,(R u63 Z3236 63),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1156,(R u107 Z2094 107),Z3495⟩,⟨Z353,Z1345,Z2335,Z3940⟩,⟨Z648,Z1534,Z2697,Z4031⟩,⟨Z941,(R (R Z1903 u97 97) u117 117),Z2972,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z200 1),Z1199,(R u98 Z2158 98),Z3703⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R u112 (R u80 Z2474 80) 112),Z3962⟩,⟨Z668,(R (R Z1630 u16 16) u160 160),Z2776,(R Z4050 u96 96)⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),(R u63 Z3036 63),(R Z4159 u117 117)⟩⟩,⟨⟨Z277,Z1259,(R u107 Z2252 107),Z3901⟩,⟨(R Z511 u66 66),Z1436,Z2594,Z3981⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,(R Z2881 u184 184),(R Z4072 u96 96)⟩,⟨Z1044,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3162 125) 127),Z1044⟩⟩,⟨⟨Z331,(R u18 Z1297 18),Z2281,Z3921⟩,⟨Z559,(R u125 Z1491 125),Z2653,Z4011⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z2933 u61 61) u185 185),Z4107⟩,⟨(R u18 Z1094 18),Z2047,(R u63 Z3244 63),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1176 u95 95),(R u107 Z2106 107),Z3517⟩,⟨(R u80 Z384 80),(R Z1365 u155 155),(R u112 Z2356 112),Z3945⟩,⟨Z653,(R u63 Z1560 63),Z2710,(R Z4035 u96 96)⟩,⟨Z952,(R u34 Z1910 34),Z2994,Z4147⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R u107 Z2198 107),Z3814⟩,⟨(R u65 Z449 65),Z1404,Z2488,(R Z3966 u96 96)⟩,⟨(R (R Z692 u16 16) u142 142),(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),Z4057⟩,⟨(R u82 Z1000 82),(R Z1979 u167 167),Z3080,Z4163⟩⟩,⟨⟨(R Z295 u66 66),Z1267,(R u112 (R u107 Z2256 107) 112),Z3906⟩,⟨(R u107 Z542 107),(R Z1443 u96 96),(R Z2619 u179 179),Z3986⟩,⟨(R u112 (R u80 Z812 80) 112),(R u107 Z1781 107),Z2898,(R Z4076 u96 96)⟩,⟨Z1052,Z2015,Z3194,Z1052⟩⟩,⟨⟨Z335,(R u82 Z1316 82),(R (R Z2302 u61 61) u173 173),(R Z3925 u96 96)⟩,⟨(R u80 Z604 80),Z1500,Z2670,(R Z4016 u126 126)⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),(R u125 Z2943 125),Z4111⟩,⟨(R u82 Z1113 82),(R u112 Z2054 112),(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3559⟩,⟨Z402,Z1370,Z2364,Z3951⟩,⟨Z658,(R u63 Z1568 63),(R (R Z2726 u61 61) u181 181),Z4042⟩,⟨Z963,(R u34 Z1924 34),(R Z3012 u126 126),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1224,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3857⟩,⟨Z460,Z1412,(R u34 (R u18 Z2551 18) 34),Z3973⟩,⟨(R u80 Z701 80),(R u98 Z1735 98),(R u63 Z2817 63),Z4061⟩,⟨(R u82 Z1010 82),(R Z1984 u167 167),(R Z3096 u188 188),(R Z4167 u126 126)⟩⟩,⟨⟨Z300,Z1280,(R u112 Z2262 112),(R Z3913 u117 117)⟩,⟨(R u107 Z548 107),(R (R Z1469 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z3994⟩,⟨(R (R u80 Z824 80) u96 96),(R u107 Z1792 107),(R (R Z2909 u119 119) u128 128),Z4083⟩,⟨(R Z1072 u117 117),(R u112 Z2039 112),(R (R Z3201 u61 61) u190 190),(R Z1072 u117 117)⟩⟩,⟨⟨Z342,(R u82 Z1325 82),(R u125 Z2310 125),Z3932⟩,⟨Z618,Z1504,Z2679,Z4020⟩,⟨(R u82 Z910 82),Z1875,Z2948,Z4127⟩,⟨(R u82 Z1121 82),Z2060,(R u63 Z3271 63),(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
