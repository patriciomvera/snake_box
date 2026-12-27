import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577461 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 1089987672217763986) (lf 1056833)) (node (lf 13892706439) (lf 101717107974297) (lf 139103053652125) (lf 133051108442136)) (node (lf 10537361549) (lf 9298023808193998979228) (lf 549497984988561450) (lf 12214550582)) (node (lf 12416524455) (lf 14564270217) (lf 7986667575) (lf 15369683030))) (node (node (lf 11208302727) (lf 102816619585683) (lf 65426915254343) (lf 3342663)) (node (lf 14161207443) (lf 9150449853405433594024) (lf 70375053131856) (lf 131951865233436)) (node (lf 12953297049) (lf 12953526449) (lf 1892559) (lf 126456320278586)) (node (lf 102816082649227) (lf 15906480331) (lf 136905573990584) (lf 16107044965))) (node (node (lf 5033287691) (lf 16443154611) (lf 66526426882073) (lf 85771570872336)) (node (lf 100615582834823) (lf 103366643826858) (lf 56631493189671) (lf 1876131)) (node (lf 1417385) (lf 1876169) (lf 4501537041969656250418) (lf 136352327729216)) (node (lf 279249568330498062) (lf 1712209) (lf 4722929499901061333084) (lf 133057014022256))) (node (node (lf 918828892453732493) (lf 101717107957911) (lf 51133398278219) (lf 138548129792016)) (node (lf 14564139161) (lf 106115557187741) (lf 1908841) (lf 117659421818926)) (node (lf 100616656707719) (lf 127008023044231) (lf 139104664576181) (lf 16241942642)) (node (lf 62125695688721) (lf 941365585509941392) (lf 1007735) (lf 62125695688721)))) (node (node (node (lf 1597575) (lf 1466419) (lf 14564368595) (lf 3178789)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 138553297830044) (lf 95667980976156)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 110016824881924623227781164) (lf 12214681654)) (node (lf 15637815465) (lf 58829174317131) (lf 66528440393785) (lf 133055269191766))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 4353854987594686316566) (lf 3318163)) (node (lf 7748434236364146507923) (lf 9150449853405299277976) (lf 106994141370980030466244642) (lf 11677319203)) (node (lf 319523) (lf 680003) (lf 1974385) (lf 136351925076026)) (node (lf 837765199679471754) (lf 14027432077) (lf 8389615731) (lf 16643981413))) (node (node (lf 11476787339) (lf 12685058197) (lf 8120901657) (lf 102264245534736)) (node (lf 14429642899) (lf 1548349) (lf 531481937547149350) (lf 16107462768)) (node (lf 1876141) (lf 1026937276964864194) (lf 134156727894194) (lf 14362001475)) (node (lf 11879702699) (lf 5436465169) (lf 139104664527069) (lf 138554706460786))) (node (node (lf 43433863536647) (lf 101167352135846) (lf 4501428942933745811482) (lf 100065759117336)) (node (lf 50031738724379) (lf 139100906021037) (lf 136904835915977) (lf 126455514972206)) (node (lf 127005875364007) (lf 8486466154191170060422) (lf 9150688575524852891828) (lf 16913031292)) (node (lf 106114751783081) (lf 1728595) (lf 974911) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 32439284424723) (lf 14832836821) (lf 3326247)) (node (lf 3422773267) (lf 106115288703129) (lf 6376087639) (lf 10469531676)) (node (lf 10335993998) (lf 1581121) (lf 139104127393965) (lf 138550679928886)) (node (lf 8560118009301034123400) (lf 113813212455051) (lf 4722911483303528431672) (lf 15435874394))) (node (node (lf 7305658333200028598407) (lf 8929061901273685835922) (lf 118211661586583) (lf 3285391)) (node (lf 1237015) (lf 4501284810151336230938) (lf 860261) (lf 12483584058)) (node (lf 1368227) (lf 1728707) (lf 16175145169) (lf 117660629778496)) (node (lf 12685025453) (lf 8707854109071898132620) (lf 8255332459) (lf 131956831289446))) (node (node (lf 13624500363) (lf 31339772796967) (lf 119311441666201) (lf 117657408552976)) (node (lf 14429905047) (lf 68723839311931) (lf 15638257863) (lf 16644333688)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 2007157) (lf 1876163)) (node (lf 11745452175) (lf 132505178595533) (lf 139104597409980) (lf 11745452175))) (node (node (lf 9731956871) (lf 1515577) (lf 6241869901) (lf 13087473688)) (node (lf 12550643867) (lf 139101174472877) (lf 136904835670185) (lf 136351119769646)) (node (lf 8486322024707362447522) (lf 5973352521) (lf 8121147495) (lf 126457662455886)) (node (lf 106114751766673) (lf 102158438002440724053245970) (lf 8658067569) (lf 106114751766673)))) (node (node (node (lf 2617368583) (lf 102816619602099) (lf 14832803989) (lf 3178821)) (node (lf 12013707411) (lf 136902151184553) (lf 576512435524665424) (lf 10469720092)) (node (lf 1253521) (lf 576496490592534576) (lf 1135037413527748780) (lf 113262180548666)) (node (lf 58827026554891) (lf 1679437) (lf 136905641107641) (lf 16643981402))) (node (node (lf 900812294115631238) (lf 7852236853) (lf 118211594469526) (lf 3277175)) (node (lf 118207768879251) (lf 103916399648923) (lf 1908965) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 1679555) (lf 65428660183123) (lf 126456722931776)) (node (lf 8707709976289488486540) (lf 423382350740111374) (lf 8255266875) (lf 16107044970))) (node (node (lf 112711552868493) (lf 4353710855362368126998) (lf 977398781112287384) (lf 9664544784)) (node (lf 12416393367) (lf 68723570810909) (lf 15504007335) (lf 105564793733166)) (node (lf 56628003266567) (lf 127008023060679) (lf 139104933028083) (lf 1597546)) (node (lf 35737416622125) (lf 132505178595473) (lf 1056891) (lf 35737416622125))) (node (node (lf 13892722831) (lf 35737953542169) (lf 6241820701) (lf 15369175064)) (node (lf 12550627467) (lf 7084401006900703232156) (lf 9150666052578913616040) (lf 12214362166)) (node (lf 1384489) (lf 13490512009) (lf 7986896983) (lf 136353267253326)) (node (lf 132504104607913) (lf 133605092909203) (lf 1056889) (lf 132504104607913))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320592) (lf 1089988771729391762) (lf 3162371)) (node (lf 13892968591) (lf 136901614297269) (lf 138553297895628) (lf 136349643374616)) (node (lf 12684861595) (lf 4362592315) (lf 1941613) (lf 12214640694)) (node (lf 11342766217) (lf 15638012041) (lf 113038991888536552793096246) (lf 126458199326806))) (node (node (lf 13355786375) (lf 133603213631667) (lf 4353854988144777773126) (lf 3162451)) (node (lf 12013756563) (lf 9150449853405433594008) (lf 70374918914128) (lf 133051376877596)) (node (lf 12953297041) (lf 106115490054320) (lf 1892527) (lf 12483117114)) (node (lf 837765199746654370) (lf 13758980237) (lf 1121530463204868280) (lf 16108003440))) (node (node (lf 9597722763) (lf 12685090997) (lf 5973385241) (lf 10939924496)) (node (lf 118207768879239) (lf 103366643826842) (lf 65427854647335) (lf 15436374118)) (node (lf 1482921) (lf 1745101) (lf 134706483585203) (lf 138551351017536)) (node (lf 279249568330465294) (lf 5436465229) (lf 4722929499901061333052) (lf 136355548954736))) (node (node (lf 1171471) (lf 101717107859607) (lf 67626206978131) (lf 85772107743256)) (node (lf 119309428007049) (lf 139101174472891) (lf 66528037642343) (lf 11677679662)) (node (lf 127005875314855) (lf 8486466157489772093634) (lf 139104933028053) (lf 16643981379)) (node (lf 62126769446929) (lf 1080978823360118928) (lf 1007711) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 14832804051) (lf 3309861)) (node (lf 1204243) (lf 101717107875993) (lf 778331) (lf 100066027552796)) (node (lf 1269911) (lf 4228341807) (lf 139104396091597) (lf 131953610063926)) (node (lf 12416524425) (lf 58829979639883) (lf 66528440164409) (lf 136353804124246))) (node (node (lf 11208417415) (lf 8929061901273753084066) (lf 119311441748167) (lf 3162467)) (node (lf 954848893111279762) (lf 1531963) (lf 1035953273856082082) (lf 11678277678)) (node (lf 352291) (lf 811075) (lf 16175177961) (lf 138550948364346)) (node (lf 11879686315) (lf 15906611405) (lf 8389615723) (lf 16644874360))) (node (node (lf 13624270987) (lf 16443220149) (lf 136903762043093) (lf 105562780467216)) (node (lf 118209782145171) (lf 35738222026805) (lf 531481387455791142) (lf 16241279011)) (node (lf 1876149) (lf 1630279) (lf 134156727763122) (lf 14362894422)) (node (lf 11879702695) (lf 62127843434513) (lf 139104664527037) (lf 138555109113976))) (node (node (lf 9731956875) (lf 101167352135830) (lf 4501428942383386017818) (lf 102264782405656)) (node (lf 50031738707979) (lf 139100906021021) (lf 136904835915945) (lf 11677810734)) (node (lf 127005338427527) (lf 5436416071) (lf 9298262528114529304756) (lf 117661569302606)) (node (lf 97318524493969) (lf 63228026216531) (lf 778303) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 63225878470707) (lf 16443449557) (lf 3162419)) (node (lf 5570453523) (lf 136902151184565) (lf 6376087631) (lf 13087506460)) (node (lf 1286297) (lf 4722659250934311747632) (lf 1135039063399366860) (lf 105565599039546)) (node (lf 1400875) (lf 113263389532354) (lf 4722911483302723125304) (lf 868442))) (node (node (lf 92918464454791) (lf 3825639475) (lf 118761685926086) (lf 3277173)) (node (lf 47832447000599) (lf 4501284810151336165402) (lf 893029) (lf 12886237248)) (node (lf 1400995) (lf 1859779) (lf 16175145137) (lf 12885639232)) (node (lf 15906250925) (lf 1695823) (lf 8255332443) (lf 133056342933606))) (node (node (lf 7453250302387237781643) (lf 65424767508519) (lf 136903762043033) (lf 9664413712)) (node (lf 118209782145159) (lf 68723570860061) (lf 15638257831) (lf 16912769148)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 68727597867123) (lf 15435874371)) (node (lf 11745419407) (lf 114912858316945) (lf 139104597278908) (lf 11745419407))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 8389369947) (lf 113259898847256)) (node (lf 102814874558611) (lf 139101174472861) (lf 9150666052579048063176) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 8121147479) (lf 13825294414)) (node (lf 132504104607917) (lf 102158438020455122562727954) (lf 1056893) (lf 132504104607917)))) (node (node (node (lf 4764852231) (lf 100617462112403) (lf 16443416725) (lf 3260741)) (node (lf 14161191059) (lf 136902151184537) (lf 51683221241936) (lf 15369207836)) (node (lf 1581209) (lf 576496490458316848) (lf 1974503) (lf 117660227125306)) (node (lf 102816082665643) (lf 7315529805) (lf 136904835801273) (lf 16912449626))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 1777753) (lf 3342711)) (node (lf 10268893319) (lf 103916399583387) (lf 1941733) (lf 14362632278)) (node (lf 1384611) (lf 1745091) (lf 4501537042520553046098) (lf 12885770304)) (node (lf 1433647) (lf 423381800648753166) (lf 8255135803) (lf 16241279082))) (node (node (lf 112711552966797) (lf 4353710855362368028694) (lf 1117012018962530456) (lf 131951059927056)) (node (lf 14563877015) (lf 68723570745373) (lf 127008828350631) (lf 11677491246)) (node (lf 88859811120682653817520134) (lf 118210990497927) (lf 136905641320661) (lf 16107044931)) (node (lf 35737416622121) (lf 132505178579089) (lf 1056887) (lf 35737416622121))) (node (node (lf 11745222795) (lf 66524816023577) (lf 6241755165) (lf 126454038577176)) (node (lf 837755303000948874) (lf 9298023808194401697948) (lf 549498535348551754) (lf 13087719478)) (node (lf 3825541159) (lf 14564335817) (lf 7986896951) (lf 138552290541646)) (node (lf 132503030800529) (lf 1089988771796639938) (lf 8658034753) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 8855301943827497287824) (lf 5973385299) (lf 3326211)) (node (lf 7600842263877932630150) (lf 106115288719529) (lf 121510263619740) (lf 138548666662936)) (node (lf 14832345243) (lf 4362592311) (lf 68727060930667) (lf 15369420854)) (node (lf 15637749927) (lf 1663051) (lf 2039929) (lf 14362165334))) (node (node (lf 10134610055) (lf 133602945163411) (lf 4353854988144777773078) (lf 3277139)) (node (lf 14161240211) (lf 9150418326558640242840) (lf 1859683) (lf 136349911810076)) (node (lf 12953264273) (lf 581699) (lf 1695919) (lf 131953878499386)) (node (lf 783720904639398026) (lf 14832771277) (lf 136904768684216) (lf 16241279077))) (node (node (lf 10403029131) (lf 12416622741) (lf 8120901705) (lf 95667175669776)) (node (lf 118209782161559) (lf 103366643761306) (lf 531481937547378758) (lf 1335402)) (node (lf 1876137) (lf 1876173) (lf 133605898215603) (lf 13825065027)) (node (lf 279249018239107086) (lf 5436465225) (lf 4722929499901061201980) (lf 138554572243056))) (node (node (lf 43431850270727) (lf 100617327796375) (lf 4501428942933745877066) (lf 10939990040)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 108807751488355205353373736) (lf 11677769774)) (node (lf 127004935774343) (lf 7896134315035445444742) (lf 139104933028021) (lf 16644595832)) (node (lf 106114751783085) (lf 1080978823360086160) (lf 1007679) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 16443416787) (lf 3326245)) (node (lf 5570207763) (lf 136901614297257) (lf 778327) (lf 102265050841116)) (node (lf 1269903) (lf 4228309039) (lf 139104396091565) (lf 133053121708086)) (node (lf 15637881001) (lf 50033081278475) (lf 4722911483303528562776) (lf 138552827412566))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 119311441748119) (lf 3342697)) (node (lf 954862087519248530) (lf 33539064422427) (lf 1089996469384528034) (lf 12214255651)) (node (lf 417827) (lf 1630403) (lf 16175177937) (lf 13087801408)) (node (lf 12684992683) (lf 14832738445) (lf 8389615707) (lf 16913309820))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 119311441764505) (lf 13087408144)) (node (lf 12282159239) (lf 35738222026797) (lf 15638257891) (lf 16241680498)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 1099011914909499570) (lf 737347)) (node (lf 96218744414351) (lf 7583965261) (lf 139104664395965) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 101167352037526) (lf 1810525) (lf 105563317338136)) (node (lf 10537361555) (lf 139101174472885) (lf 136905372803273) (lf 131953073193006)) (node (lf 127005875298439) (lf 5973286983) (lf 9298276040562678857908) (lf 13825163342)) (node (lf 106114751783057) (lf 63228026183699) (lf 576527830432333886) (lf 106114751783057)))) (node (node (node (lf 873787397950750854) (lf 63225878437907) (lf 14564368533) (lf 3162431)) (node (lf 10134659219) (lf 136901614280857) (lf 6376054863) (lf 113260167282716)) (node (lf 1286289) (lf 576496490592567352) (lf 1135039063399366828) (lf 12482797626)) (node (lf 58827026571307) (lf 112163810721930) (lf 136905641238745) (lf 16107044954))) (node (node (lf 92919001325703) (lf 7852171315) (lf 118761685926038) (lf 3309941)) (node (lf 10268893331) (lf 4501284809600976371738) (lf 958565) (lf 1597603)) (node (lf 1466531) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 12885729344)) (node (lf 12684992653) (lf 423382350740144198) (lf 8255332411) (lf 136354877866086))) (node (node (lf 95117487743115) (lf 65424633258023) (lf 136903762026649) (lf 15369109520)) (node (lf 7896026202252887867526) (lf 68723839311925) (lf 128108608413863) (lf 100067235512366)) (node (lf 30239724199943) (lf 98531217821732469624815622) (lf 112434528969722038816768052) (lf 15436636262)) (node (lf 792729753094504590) (lf 132505178595529) (lf 139104060407996) (lf 792729753094504590))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 6241869853) (lf 117657945423896)) (node (lf 102814874558603) (lf 139100905971869) (lf 8855486620552901755048) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 8121147447) (lf 131955220676686)) (node (lf 132503030833297) (lf 133605092925651) (lf 8658067521) (lf 132503030833297)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 1761367) (lf 3293509)) (node (lf 10403111059) (lf 136901614182553) (lf 70375053164632) (lf 126454307012636)) (node (lf 1581201) (lf 12953559225) (lf 1974479) (lf 12482986042)) (node (lf 96218878664843) (lf 14027432139) (lf 136905574121688) (lf 15436914790))) (node (node (lf 900812294652559497) (lf 12685058227) (lf 8120901719) (lf 3187075)) (node (lf 12282175639) (lf 102816351084699) (lf 2007269) (lf 737315)) (node (lf 1417379) (lf 1679561) (lf 4501537042520553046066) (lf 131954281152576)) (node (lf 26941189349415) (lf 13893165199) (lf 2072701) (lf 16643981418))) (node (node (lf 918820095555379338) (lf 4353710854812276670486) (lf 1117012018962432152) (lf 133050571571216)) (node (lf 14563877013) (lf 106115557187765) (lf 15503777959) (lf 13087653934)) (node (lf 100617059377319) (lf 127008023109831) (lf 136905641320629) (lf 16107724912)) (node (lf 35737416622097) (lf 132505178546321) (lf 1056863) (lf 35737416622097))) (node (node (lf 13892706443) (lf 66524279021593) (lf 8389369885) (lf 10201415704)) (node (lf 1286173) (lf 9298023808194401632412) (lf 549498535348551722) (lf 113261912113206)) (node (lf 3825606697) (lf 15638077641) (lf 7986798679) (lf 14362034262)) (node (lf 132504104607889) (lf 963886882651390098) (lf 1056881) (lf 132504104607889))))) (node (node (node (node (lf 1335431) (lf 8855301943827363070096) (lf 7852466261) (lf 3350935)) (node (lf 1187857) (lf 106115288719513) (lf 138553297895580) (lf 10940022812)) (node (lf 12684861589) (lf 4362592303) (lf 68726792478765) (lf 126456051843126)) (node (lf 12416589993) (lf 50033081294923) (lf 66528440393817) (lf 131955757547606))) (node (node (lf 11208351879) (lf 133603213598867) (lf 4353854988144777674774) (lf 3342675)) (node (lf 14161436819) (lf 9150449853405433495704) (lf 63229100089443) (lf 138548935098396)) (node (lf 105563586494608) (lf 614467) (lf 131956832059566) (lf 133053390143546)) (node (lf 837764100167843978) (lf 15906513101) (lf 1121530463204868280) (lf 16242221170))) (node (node (lf 10403045515) (lf 16443187381) (lf 5973286937) (lf 100065222246416)) (node (lf 12282159251) (lf 102816283967642) (lf 531481937547378726) (lf 16107044899)) (node (lf 1482925) (lf 1876181) (lf 134156727894226) (lf 13826023502)) (node (lf 97318524510375) (lf 7583965263) (lf 4722929499900524331068) (lf 136355683172466))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 4501428942933745877018) (lf 95667712540696)) (node (lf 1269787) (lf 103916399599773) (lf 136905372803303) (lf 15369355310)) (node (lf 100617059360903) (lf 8486430125394151096454) (lf 9298276040563618513076) (lf 16912449603)) (node (lf 97318524526737) (lf 1080978823225868432) (lf 974943) (lf 97318524526737)))) (node (node (node (lf 1597579) (lf 63225878454323) (lf 14295916693) (lf 3162407)) (node (lf 5570224147) (lf 136901614297241) (lf 778319) (lf 105563585773596)) (node (lf 1237135) (lf 11732417495893935570990) (lf 132507057627309) (lf 136351656640566)) (node (lf 15637749897) (lf 58829174300683) (lf 4722911483303528562744) (lf 1876058))) (node (node (lf 13356032135) (lf 8929061900174174208146) (lf 119311441649815) (lf 3342701)) (node (lf 954862087519273109) (lf 4501284810151336230954) (lf 827491) (lf 12215148598)) (node (lf 811043) (lf 1663171) (lf 16175177905) (lf 113262583201856)) (node (lf 15906218155) (lf 15906480269) (lf 8389615675) (lf 15435907174))) (node (node (lf 13624369291) (lf 1499191) (lf 136903762043081) (lf 113259361976336)) (node (lf 14429642887) (lf 35738222026781) (lf 128108608643271) (lf 16643981347)) (node (lf 1368103) (lf 56630151012359) (lf 133605831098546) (lf 1597530)) (node (lf 11745452199) (lf 7583965201) (lf 139104597410012) (lf 11745452199))) (node (node (lf 113809185431691) (lf 100617260679318) (lf 6241869909) (lf 10201096216)) (node (lf 10537361547) (lf 106115557073053) (lf 136905372803241) (lf 133052584837166)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 8121147507) (lf 15369617486)) (node (lf 132504104607919) (lf 102157552558725185994768402) (lf 8658067577) (lf 132504104607919)))) (node (node (node (lf 1543626759) (lf 92487031301390908245950482) (lf 16443482325) (lf 3350935)) (node (lf 10403094675) (lf 106115288604825) (lf 6241853521) (lf 117658213859356)) (node (lf 1581213) (lf 576496490592567344) (lf 1080994217999302828) (lf 13087752250)) (node (lf 58827831894059) (lf 113263322349706) (lf 136905641238713) (lf 16241279066))) (node (node (lf 900803498022609030) (lf 7852204085) (lf 118761685827734) (lf 3342709)) (node (lf 100615582834835) (lf 103916399648939) (lf 1876195) (lf 13825761358)) (node (lf 1859747) (lf 1646787) (lf 1990771) (lf 15369502784)) (node (lf 15906349229) (lf 423382350740144142) (lf 8255266907) (lf 138553901154406))) (node (node (lf 95118293049483) (lf 4353710855362368127014) (lf 136903761928345) (lf 126453501706256)) (node (lf 1253401) (lf 68723839311901) (lf 15504007367) (lf 102266258800686)) (node (lf 56628540203047) (lf 118211393167559) (lf 112434676557187076642734132) (lf 868419)) (node (lf 1450033) (lf 114912858284177) (lf 1139544861982818492) (lf 1450033))) (node (node (lf 11745239183) (lf 66524279136281) (lf 68725718605853) (lf 10201284632)) (node (lf 12550627475) (lf 139100905906333) (lf 9150634525732254580904) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 15638012103) (lf 7986896999) (lf 133054732320846)) (node (lf 106114751733905) (lf 118211795902611) (lf 8658034801) (lf 106114751733905)))) (node (node (node (lf 4765048839) (lf 133603213615283) (lf 65426915254355) (lf 3162439)) (node (lf 12013723795) (lf 7084382990303170461848) (lf 70375053164624) (lf 10469851164)) (node (lf 10537345169) (lf 12953559217) (lf 1974447) (lf 15369453626)) (node (lf 102815948431499) (lf 14832738507) (lf 136905574121656) (lf 1876074))) (node (node (lf 1812062219) (lf 12148170901) (lf 5973401625) (lf 83572547584016)) (node (lf 14429659287) (lf 846779546229620890) (lf 1892455) (lf 1335386)) (node (lf 1482915) (lf 1745097) (lf 4501537042520552914994) (lf 133053792796736)) (node (lf 279249568330498086) (lf 936862535504150670) (lf 68727731888189) (lf 16912449642))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 1117012018828214424) (lf 136349106503696)) (node (lf 119309428007061) (lf 106115557187757) (lf 1044962122311188646) (lf 113261375242286)) (node (lf 96218610196615) (lf 118211393151111) (lf 139104664576213) (lf 16241279043)) (node (lf 62126769446959) (lf 1080978823360118984) (lf 1056831) (lf 62126769446959))) (node (node (lf 11745222791) (lf 106115288719541) (lf 139103053717661) (lf 131951596797976)) (node (lf 414364153013288980) (lf 9298010295745849426076) (lf 549498535348355114) (lf 117659958689846)) (node (lf 11879653543) (lf 15638143177) (lf 7986798647) (lf 14362124374)) (node (lf 8855301943827497320616) (lf 8929188018558074372242) (lf 8657969217) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f360f081e30db1 0x1f3432281df0c95 0x1f3e24783b48f9b 0xdec1a447d1878e) (w 0x1f562b884c48fa7 0x132a3ebc1dd0631 0x112433d47d982ae 0x1f0c224867e8fb7)) (q (w 0x1f6e3ed87b48fbb 0xd223efc37b08bd 0x15c42c6445188a2 0xc1436a47e189c6) (w 0xf3c32b47e3860e 0x60413547e58f62 0x1fa62b885ec8fcf 0x1fae182827504ad))) (q (q (w 0x9a43f6c14f098d 0xf4c1eb83488fdf 0x1fc61d8834887af 0xc623f9c157037d) (w 0x11d435047f583be 0xb3c35047f78f2a 0x1fee21e85908ff3 0x1b623fec3cf0941)) (q (w 0x30c21b47ff8616 0x16dc2dc871c9003 0xc0c18286f49007 0x15c42b98782900b) (w 0x122c246877c900f 0x1ed42be878a9013 0x20c36b480b900e 0x1c3a406c3070606)))) (q (q (q (w 0x1bfa407c5730b02 0x203e407878b0aea 0x20462b885750e0d 0x2044387857f0f69) (w 0x204e0cb81c09023 0x205618383030dad 0x1a5a40bc43d0941 0x1df433a84750226)) (q (w 0x128424f843d0892 0x4d411380149033 0x182431e86129037 0x44210bc139042e) (w 0x91c2b6461381a2 0x207e0ef81be903b 0x10da410c0210075 0x1322411c37306f6))) (q (q (w 0x164a412c57109c6 0x15c42f7882789c6 0x20ae26e84369053 0x1742416c23b0451) (w 0xc52417c1ad035e 0x114c2d2483185a2 0x20d62ac854a9067 0xb863a182e10e55)) (q (w 0x1c4a41bc2910299 0xb8617082f305d6 0x20e63a586bb0029 0x20ee36a80830df9) (w 0x1bec357807b0029 0xc0c18b483d8daa 0x1c742d6872a907f 0x210e30087129083))))) (q (q (q (q (w 0x52422c6010e65 0x5235fc74f0d7e 0x52423c6d30ed2 0x52359c72d0d66) (w 0x20da358c7170d62 0x11342284837852e 0x1b8c041876c88a3 0x124c24a877c9093)) (q (w 0x1afc03e876c9097 0x213e138825a909b 0x214639785250db1 0x1e3a360c6c10029) (w 0x122c3cd48538916 0x12ec25e85ce90ab 0x1bec357801490af 0x1bfc13a878a8d5f))) (q (q (w 0x160438848598e62 0x1bfc21e870e90b7 0x217e0c2814c90bb 0x20da430c28f04d5) (w 0xb7c17187ad0da6 0x1bcc0f2814c90c7 0x1712432c7ad0da6 0x7a437948678b52)) (q (w 0x1aec0a6486590ca 0x186419a46bb8f02 0x4cc09a82c090d3 0x12ec25e85d090d7) (w 0x20de435883710db 0x1b4e3d686d30299 0xa461488297106e 0xa5e09c86070c19)))) (q (q (q (w 0x9ba303c5590b41 0x6ac160460d9056 0x217a415c2df0646 0x16842d284bd0aba) (w 0x12f42a448378262 0xb0a435c4b710bf 0x124163486f85c6 0x21ce24586be90e3)) (q (w 0x1b7a43ac07d0d65 0x9ba43bc07d00f6 0x1afa43cc131026a 0x44243dc0f901ee) (w 0x1ec088487d81b2 0x1cba440c0f910ff 0xcc421c487590ea 0xc3436c4883865a))) (q (q (w 0x1cbc37b8083110b 0xc1c182883a910f 0xc143574887910e 0x20c08848898d66) (w 0x1d042b7873e9117 0x1bdc2ba8740911b 0x1cc42bc873e911f 0x224e0f783229123)) (q (w 0x1d0244ac5590a91 0x1f1244bc5f50bde 0x167244cc6f303de 0x17e43a0489b8ab2) (w 0x17e4387489d8c02 0xda61968368913f 0x200c39185bb0f25 0x1ecc1f587909143)))))) (q (q (q (q (q (w 0xb4416786a69147 0x229e2d485ec914b 0x22a639082cf0d39 0x22ae35182cf0e4d) (w 0x22b634482d70de5 0x22be34f82d70f7d 0x1aae35586dd0029 0x220c43cc8790029)) (q (w 0x1d1c35b80149163 0x8fe11f80ac8d6f 0x151a459c5f90f69 0x42245ac4b7097a) (w 0x10d245bc48105ee 0x4c40b948b987ee 0x15f42bb878882e7 0x17f42fc87c29177))) (q (q (w 0xb7410c82c0917b 0x12e425e859e917f 0x230e110826a9183 0x10f437848c5816e) (w 0xd0c1f348c78dc2 0x154c2c843e7867e 0x232e16b83149193 0x233616981970565)) (q (w 0xa8e15381430545 0xa9e0a081470549 0xa82467c2130561 0x3ea468c141028e) (w 0x6040b848d3800a 0x1c040ab879082e3 0x235e224859091ab 0x14f246cc5050b81)))) (q (q (q (w 0x82429e48db8426 0x2136245884c91bb 0xaca28cc4bb0a31 0x90c16148df85a6) (w 0xb4c2e348e18476 0x23960cb81c491c7 0x1824301c63d0c05 0x664473c1390002)) (q (w 0x1c43294199832a 0x75c0e148e990f6 0x1ef413a873a91d7 0x235e13b88d691db) (w 0x170a477c5050b8d 0x9dc12d48f18aa2 0x23d6164831491e7 0x23de13982750d05))) (q (q (w 0xc8a47cc4a70a01 0x23f60fc88fb85fe 0x1bc247fc1410286 0x1db2480c729032e) (w 0xd22481c48b091e 0xb4c2e243d587aa 0x241e0ab81c2920b 0x95a484c2750631)) (q (w 0xb3c18a490b82ae 0x243e1098256921b 0x15a2488c1e1037d 0x92c2e749138826) (w 0x129c3ec49158baa 0x24661428322922f 0x95a48dc3cf0945 0xb2418b491d8412))))) (q (q (q (q (w 0x248603c8126923f 0x2132491c48b0f21 0x213648183b30102 0x1752492c48b0f25) (w 0x18f43114927882e 0x1aaa494c6190c47 0x174a495c0810106 0x77432d492d85c6)) (q (w 0x11042c9492f8dda 0x6ec0ef892e9263 0x24be3e6892e9267 0x1d0249ac197037d) (w 0x1054057493784ee 0x1cca49cc0a9048a 0x1f9c0b9493b8916 0x24f6169868e8fcf))) (q (q (w 0x10e249fc4e30b1d 0xd224a0c02b005e 0xbc1df49438822 0x20443a4945804e) (w 0x178c46f48758e5e 0x6c417c48df8bd6 0x25261af8438928f 0x23ce2f585e711e5)) (q (w 0xaa24a5c8f90e71 0x65c389494d8282 0x1694123856a929f 0x65c46f49518b3a) (w 0x254e11e82f891bf 0x255613782090569 0x80a4abc5530b1d 0x752101c2050282)))) (q (q (q (w 0x55c4794205835a 0x256611d829e91e7 0x16742d0818d09e9 0x25762f384c892b7) (w 0x9ba4afc18102e5 0x199400a49618fce 0x102c21946658ce2 0x152c2a885908ce3)) (q (w 0x4301861892c7 0x148c2554603866a 0x82c10888e68c33 0x1734125856c8417) (w 0x4ee09d80148423 0x17362ce84bd12a1 0x9ba4b2c4a50a91 0x12443b549678446))) (q (q (w 0xb1a425c84b0eda 0xb7c16249698446 0x25b62a885c492d7 0x173a4b7c2c90ba9) (w 0x23cc3cc49718826 0x23ce37186770f22 0x25ce3be80e90d2d 0x147432781dd0dbd)) (q (w 0x12dc2554975925e 0x17cc30087428957 0xd961ba836492ef 0x121e24383430911) (w 0x2002244c5430b9d 0x105c2a3480188a2 0x17942ec831492f3 0x25f62db86ea92f7))))))) (q (q (q (q (q (q (w 0x16724bfc43f0939 0x16824c0c4f1089e 0x10d24c1c59d031a 0x1bca4c2c43906ea) (w 0x16ec3ca49878ba6 0x262e2db87949313 0x26361d283ad0111 0x153a46bc57511ad)) (q (w 0x86c135498f8446 0x264e2b785ec9323 0x265624585f30bd9 0xe1e1c3838d0c05) (w 0x15a21c6c5f51195 0xc52301c2410a86 0x17fc2f648cb8bf6 0x16ac28284fa932f))) (q (q (w 0x8c1bc803a9333 0xe2c280499b8316 0x90412582c0933b 0x138c2248592933f) (w 0x268e1ae84389343 0x15224d2c27b0b25 0x2cc21349a78446 0x26ae05884269353)) (q (w 0x12724d6c3c9076d 0xf1425049af88ea 0x26ce224849c9363 0x12824dac4730939) (w 0xf2432249b78792 0x26ee0bf81729373 0x12724dec34d084d 0xbac34449bf88fa)))) (q (q (q (w 0x270623984750de6 0x9b24c3c473130e 0x261a4e1c1610516 0x16bc2f6498788da) (w 0x271e3f086ec938b 0x4424e4c4e30fa9 0x11cc24c49cb80fa 0x273e2d685ec939b)) (q (w 0x6424e8c4ef0b3d 0x15f42f649d3806e 0x271e4e386e893ab 0x10d24ebc34d0769) (w 0xc8a4ecc433005a 0xd9c21949db83f2 0xac0b949dd93b2 0x2786134826b13bf))) (q (q (w 0x9a4135814313bd 0x278e1e3849893bf 0x127a4f2c28f0ccd 0xd3421149e7878e) (w 0x27ae245846493d3 0x9a24bfc97f0ccd 0x231c24e49ed850a 0x27c6050826a93df)) (q (w 0x27ce2ae821d0a91 0x160421f89e50da9 0x27d6273859c93cb 0x119a4fbc47313d5) (w 0xa2413649f981ce 0x273624589cc93f7 0x9aa4fec5590b9d 0x61427a49ff8b32))))) (q (q (q (q (w 0x9b2501c5a51403 0x31422f4a059402 0xcd2503c4330872 0x11cc371461d8c3a) (w 0x153c120856c9413 0x17dc2c64a0b8a8e 0x127a2c6c4e30ae2 0x10ec24e4a0d88e6)) (q (w 0x24a64948334941f 0x11a2508c34d0fa1 0x1b5a509c5bb01d2 0x88c3f14a158612) (w 0x44c07d4a17902a 0x286e06887e29433 0x11b423985cf0de5 0x287e1648322943b))) (q (q (w 0xc8a510c209055d 0xd742194a23831a 0x289e2f885ec944b 0x232a514c0850221) (w 0x271c3784a2b84f6 0x28b61a583b8938f 0x1682517c2730631 0x60c4104a318512)) (q (w 0x8fe04c823e9043 0x8ba255c1370955 0x4c40b7422f826a 0x5de098817682df) (w 0x15a21fec33107f9 0x12f42b54569897a 0x12b609b84ac8ad7 0x8b21b1c32d06c5)))) (q (q (q (w 0xcc4200422d826a 0x68e09981a28803 0x6920d3c133034d 0xcc41fd41a58266) (w 0xffe19883fe87f7 0x5d2201c3310805 0x4d411841758262 0xd9e19683668463)) (q (w 0x8aa2b3c4bd0acd 0x4d4114422b826a 0x207625e881c8453 0x6a22b6c4bd0ad9) (w 0xcbc1ca41a98266 0x145e25d8516872b 0xe5a1c9c32f0725 0x12e4279432f865e))) (q (q (w 0x13ce25c84f4872f 0x144a27ac4b909f1 0x12ec28a44f98976 0x13de25c84f68a27) (w 0x24ba28ac1351059 0x1f4495482d8622 0x5c609881709257 0x1862489c4bd1225)) (q (w 0xcb41b24619826e 0x180e25e860286cb 0xd52108c4170421 0x12c42724355864a) (w 0x139625a85568963 0x142225ac4b50aa9 0xca41f945098966 0xfbe19483ee87e7)))))) (q (q (q (q (q (w 0x56a1f8c32907e1 0xc941a9415b8252 0xd46192835086a7 0x22da097c12f0951) (w 0x17e446b405b80b6 0x155618889748953 0x1ff22abc0c11385 0x218c14848b78bfa)) (q (w 0x4b609682168523 0x233210bc5fb0fc1 0x16b44ca47e18b5e 0x2066404881890c7) (w 0x109a0ccc12b0331 0xc9c1c348cd891a 0x235e2d68464870f 0x1282497c6010939))) (q (q (w 0x122c4da4975891e 0x12662fe8498932b 0x229a4e1c48b08cd 0x17e44d048a78bea) (w 0x26a621f89a89343 0x20c2519c5810bd9 0x17f448d48318606 0x630280009237)) (q (w 0x4e2302c6090271 0x185418741398c16 0xcd630d8334861f 0x160a304c6390b05) (w 0x18f431545838c76 0x185631e861e8c17 0xc3a307c63d0c1d 0x18c419a430f8c7a)))) (q (q (q (w 0x186e314861c866b 0x2308c6170c21 0x4c400a40018c2e 0x4fe09f80148263) (w 0x5209bc1370029 0x4d400a41338266 0x4f609e8014826b 0x5230bc6c30029)) (q (w 0x1b2400a461d8d9a 0x18a634380148c3f 0x52315c6d10029 0x190c00a46318d8a) (w 0x1e003814c802b 0x532006c00d0299 0x1ad40a640118022 0x12bc195812e829b))) (q (q (w 0x12be3a886c0825f 0x12b231cc3330955 0x12dc30c44ad896e 0x180e20686028c33) (w 0x4da108c4bd0421 0x1d440a641378666 0x185e3aa8616829b 0x187a30ec7610c39)) (q (w 0x1a4c314461f8eba 0x18ae3b2862a8c53 0x52318c7590c61 0x15d43f540158c9a) (w 0x18f618587e08c77 0x2652321c5f91031 0x15c44d0464d8be6 0x1ad62c089a88d0f))))) (q (q (q (q (w 0x275a360c7e90de1 0x16dc2f646c38716 0x1b52364c6eb0d8b 0x1b3618486d90512) (w 0x5ca368c2610a29 0x9c13740218042 0x3400381348ea3 0x1fae1c584648fc3)) (q (w 0x20661fe80a70a91 0x26ea4d0c5970645 0x26a61358269019a 0x25824ebc04d0349) (w 0x69251ac0050142 0xb1c51bc2c3035a 0x28ee00580a51473 0x13fa51ec57f0bd9))) (q (q (w 0xb4441f42ad855a 0x29061c5846a947f 0x25e2521c5ab0bd9 0x10342a749798816) (w 0xe2c4cc4a458a92 0x291e29086de9333 0x29262e981b70a2d 0x4da525c0f10585)) (q (w 0x1bb2526c0cd018e 0x2841fe4a4f8a36 0x2666252899894a3 0x1aaa529c0490349) (w 0x29560068011000e 0x259252bc3e90a95 0x31c13549658412 0xb8c2ea4a59844a)))) (q (q (q (w 0x29762dc85ec94b7 0x28de1118a3712d1 0x10e252fc3f90871 0xd3c1dc4a6186c2) (w 0xe2c46b406580ca 0xa4c14c8a54869f 0x20543664a638dce 0x3a423346cd8dae)) (q (w 0x299e2d985ec94cb 0x1aaa534c3150db1 0x174a535c0cd018e 0x146c3744a6d85d6) (w 0x27a61f589e894df 0x17b2538c4a709f5 0x9c418c4a738b62 0x29de2da85ec94eb))) (q (q (w 0x17b253cc38b0769 0x29f63748a7b8aee 0x29fe37785b30a42 0x158c524ca490b9d) (w 0x2a0e1f484349503 0x28d2542c2cf062d 0x2a1e2008a35814e 0x1192544c24b0ad1)) (q (w 0xa421c4a8b8b66 0x173c54485d4951b 0x2a3e06884349513 0x126a52ac6e714a9) (w 0x24a41f84a918792 0x24a61f487ea87e3 0xd52549c9e30dd9 0xf1c1db87d10036)))))))) (q (q (q (q (q (q (q (w 0x2a561c58a7086ab 0xfc00d80010c41 0x1f441db835507da 0xf1c2d9846508d2) (w 0xfe05f84348037 0xd5623f84810691 0xfb623283e9007d 0xfb2310c3e908c9)) (q (w 0x18ba1f6c6eb0716 0x10444b8462f852e 0xd2c1f4843292e3 0x100254bc7d108ca) (w 0x2a6621b84330142 0x44c3444a9b86b2 0x1bc4224866708ea 0x2a7e0628436953b))) (q (q (w 0xfb2550c0bf086d 0x112433388c70876 0xfb654e849d0de2 0x2a762af83f50a8d) (w 0x1bc42f6857114dd 0x2a962b085489547 0x1bb41e383ed0941 0xf1c25043ed9546)) (q (w 0x10400b80009547 0xfca000c3b9076a 0x5e2118427011e 0x23c1f980010c4d) (w 0x1282000c423084e 0x24c1f74041918e 0x2982047c53d0a76 0xfb437143ef81a6)))) (q (q (q (w 0xfce11f80e487db 0x692313c5510b19 0xb12530c2c705d2 0x20744ef4aa785c6) (w 0x26e44ba49df8ada 0xfb44be86e29373 0x25f61b0843687db 0xb14554c23d0459)) (q (w 0x9dc3434aab858e 0x2abe051826a955b 0x275a51dc0a71475 0x2a62558c2c30356) (w 0x2a6a1b9c33f06e6 0x88c1344a9b867e 0x2ad61748a549567 0xeda55bc5b70dc5))) (q (q (w 0xa5c31b4ab98716 0x2aee23e849e8c6f 0x25f255ec2710629 0x33c21b4abf819e) (w 0x2b0e4f386ec9583 0xc8a562c35b086d 0x142c2e74ac78512 0x9b411d822e9593)) (q (w 0x3340b68acb84de 0xd642278436959b 0x10dc0318a2c959f 0x112c1a44a2d8222) (w 0x34c4be4ad1889e 0x115c22a834895a7 0x10441d287d288ab 0xcfc27689508fa7))))) (q (q (q (q (w 0x2b562b585a092a3 0xac0c0826302dd 0x167a56bc43709be 0x169256cc5650506) (w 0x174a56bc35915ae 0x8b256dc56505ca 0x2b7616082c50146 0x15aa56fc22104dd)) (q (w 0x16cc53d4ae18496 0x2b8e14685a494f7 0x61c2d24ae589d6 0x1bbc53386e295cf) (w 0x2b0e28d8ac295d3 0x1bbc57485770dd2 0x2bae37986e308e6 0x2bb617a82f714a9))) (q (q (w 0x1aac08480570a2d 0x2b4c20783f70686 0x11ac07384331532 0x1f441a584fb0a72) (w 0x1bac1c585b30a06 0x15dc37485790dc2 0x1bb4377857b0daa 0x11d43448aed0baa)) (q (w 0x1ba427584e708da 0x6a1fbc6ef0aee 0xe2c3e8849906da 0x139c37683f7078e) (w 0x2ba42bc85770dd2 0x1bac37786a90db6 0x6e1f68aeb0dc6 0x2a6c1a485110ba9)))) (q (q (q (w 0x15945728aed14aa 0x1b8437486d50ac6 0x15e42bb857b0b3a 0x11b423a868915d2) (w 0x1b7437186ef0dce 0x2b0c00d83ed15d6 0x1b8c37785b314fa 0xfde21d864c8037)) (q (w 0x25d224cc4e71525 0xf1c52745398876 0x27a200dc01b0a72 0x29ec37445398aee) (w 0x6e37786e30036 0x11924f4c9ff0a91 0x126437449ff8bc2 0x293e31085468933))) (q (q (w 0x14d24dac43b1369 0x1bca287c50f03ea 0x2bb434449b5936a 0x29ee23684750ba6) (w 0x1266374849909d6 0x149a4ffc3e913fd 0x151c4ff8a1d0a16 0xecc36e84bf0956)) (q (w 0x29a253ec6eb0716 0x174c34482c905e6 0x1274138846d08ea 0x2b4453e84990b3e) (w 0x156421d86e70dba 0x1262534c01b07da 0x6dc2e944998afa 0x283c2368a1d14fb)))))) (q (q (q (q (q (w 0x167c56c828d14aa 0x1b842c086d50932 0x10ec4da855914d2 0x2a5a24cc3ed0036) (w 0x27724dac4730716 0x11cc4ff83b30dba 0x26d437684e709da 0x1bac1c585e107da)) (q (w 0x26d62f089b493ff 0x1bcc4da8a6f0dd9 0x18844c749b58dd6 0x1b642e282d10dae) (w 0x15fc25586d50512 0x16942a889b5097e 0xfb400d86dd0b3a 0x11cc375838b0bc2))) (q (q (w 0xed24dac6f313fe 0x1bb41e389e30842 0x1ba4239838b09ce 0xa3c4bf43b58afa) (w 0xed423983ed0b4a 0x26d437085810daa 0xed637583ed0de6 0x1bb427384ab149d)) (q (w 0xe2c2f086dd13ce 0xed42ac859d0dd6 0x260c53d83ed0036 0x6c24c83b50ab2) (w 0x88c161401b87da 0x6e00d86e2876b 0x152a1f6ca430dd5 0x1b22210c55d043e)))) (q (q (q (w 0x121200dc6e30036 0x15644fe85d105d6 0x25fe28685d08933 0x151a4dac2431569) (w 0xb7c19148199032 0x27fe11189e093c7 0x108a50ec18909e5 0x158c4ad4a4387d6)) (q (w 0x10341a44a69867e 0x6c53f86de94df 0x13bc273817294ff 0x150411a84e49527) (w 0x2a041a442358a76 0x2a061e7849e89cb 0xb0a53fca7f0dc5 0x92c1614a9b813e))) (q (q (w 0x108c00e8352956b 0x6c523401d884a 0x219e2a9886686a7 0x291e17882ed14a9) (w 0x4b2561c33f0909 0x24ac088412d8466 0x186c31a84b48467 0x12d631b84b48c6b)) (q (w 0x8e611c84070c69 0x18d61fc80cb0869 0x18de1fa855b0a8d 0xf342e382390b81) (w 0x1bac282849f06e2 0x14dc36d86e50bc2 0x29fc37983ed0dda 0x98421b4239893a))))) (q (q (q (q (w 0x15fc1bb85490daa 0xd4c374895b0956 0x1b9c36e89e50dc2 0x8e42ac859d0b42) (w 0x1bc424e843b14fe 0x8e455b85ec8473 0xd7454f42398dd6 0x15c42ba86e90daa)) (q (w 0xd4c36486e286a7 0x161446384490cce 0x8e400d86df0876 0x7c1a84239893a) (w 0xf441ea401f898e 0xd4e1fc843486a3 0x9aa1b8c23d0451 0x89c16343cd817a))) (q (q (w 0x1b7c28e823887a3 0x282437942398036 0x102420043d58472 0x29404e89a287db) (w 0x27962a8853e8d93 0x2a261a1850b1511 0x2ade275829d0b49 0x2ba6275828d0b3d)) (q (w 0x271e2a88559138d 0x10f4097801f0fa9 0x1bb436284e3088a 0x1ba453f85370036) (w 0x111443486150c16 0x11c423786e50db6 0x28142cf401f8472 0x1b044c1828d085a)))) (q (q (q (w 0xfe41148517067a 0x151c2a482f505ee 0x173c2e98a7b130e 0xf5453f846d0dce) (w 0x12ac11c84750d12 0x1bac2db86e90dba 0x1bc42b8801e825f 0x29fc1ea8559138e)) (q (w 0xd0c28b401f8dd2 0x4bc17b88190c17 0x12ac00f85cf0ba6 0x1b7c36e85210a3a) (w 0xf5453f846d0036 0x8e437184750d12 0x7e45b86448037 0x2a82097c3eb0849))) (q (q (w 0x202c2f6423988a2 0x11462b285a087ab 0x1742360c5cb0645 0x14ac2998a471342) (w 0x15942cf498789de 0x7cc0fc8a6314aa 0x298c360859e9343 0x1672360c9a10a1a)) (q (w 0x11a24e3c5cf0fa6 0x1b5c0748a0588ea 0x175417982e30d12 0x176437386dd0fa6) (w 0x17cc37986010db2 0xfac1b986e094f7 0x11b41d28a8b0692 0x169414c8a470baa))))))) (q (q (q (q (q (q (w 0x15642b186ef14f6 0x26843608535138e 0x1bcc375838b130e 0x17cc36c86f10dda) (w 0x1b7430085f90bfa 0xdce36f86e30dce 0x6a360c3eb08c9 0x11d424d437386e6)) (q (w 0x261e28e86ec8937 0x6e1b9801b0bfa 0x17421b9c2990b49 0xf3c55d49a18366) (w 0x291e209856a938f 0x92c2cf4a7b8b3e 0x2a2e2ef84a094ff 0x9a413680c7045d))) (q (q (w 0x2bae23e85c49543 0x170e2f285df0b85 0x23262f485df1191 0x1912576c5df10cd) (w 0x177c24e4aef9502 0x2bce21f86e095e3 0x6c2ef811d15dd 0x28263798a090dda)) (q (w 0x2bbe01580a10261 0x10da57ac0cf0221 0x16dc3844af786be 0x2bee239892e95f3) (w 0xb1257ec475125d 0x11f44974aff8342 0x2c0e16b868a9603 0x1c3a582cabb0d15)))) (q (q (q (w 0x11243344b0784f6 0x2fc3344b098e1e 0x2c3623a849e9617 0x1c3c42e84491615) (w 0x2c3e22488b69617 0x1282588c4730e01 0x23ba589c43f091a 0x77c18b48ef8b56)) (q (w 0xc5411b85c4962b 0x76c09c423785aa 0x15dc53b413983b2 0xb1411e82c685ab) (w 0x4400686ae94ef 0x26dc37e4b178e0a 0x2c6e1e486469633 0x2c5a58ec4751385))) (q (q (w 0x10242a34b17800e 0xbac1624b1f8826 0x2c8e0ee8a3e9643 0x174a592c40907f9) (w 0x10245284b27847a 0x2ca61e4897494a3 0x1aba595c21f0581 0x1172596c0f901ee)) (q (w 0x2c5a22dc45b067e 0x89c161445d8e0a 0x2c1608b8b04962f 0x2cbe10f855d0a91) (w 0x1bdc08e88b70c8d 0x147458c4b31860e 0x4743238b310e16 0x69258cc3070dee))))) (q (q (q (q (w 0xb02598c2c101f2 0x2c6a599c2c50146 0x2c6e36a883b00ee 0x11a2097c579025d) (w 0x62c01e4b358716 0x65c27e40e381c6 0xd7c03a83be966f 0x2ce621d84a280eb)) (q (w 0x10da59dc2410459 0x140259ec43315de 0xe741f04b3f832e 0x2d061398314873b) (w 0x2d0e0d8823d0601 0x10da5a2c265058d 0xd7c4a48b4787da 0x2d2e04f81349693))) (q (q (w 0x153c2a382410451 0x2d3e25384ca969b 0x2d461478321024d 0x10d45a9c37506cd) (w 0x14944814b558872 0x2aae0d08aaa96af 0x246a5acc1e3147d 0x5a41364b5b8892)) (q (w 0x2576271895c96bb 0x2d7e06780c90d7d 0x213e2f385eb109d 0xd7c4a48409086d) (w 0x19d4064866496c3 0x2d961a584ca96c7 0x2d9e0ab85e7169d 0x50c0c0822f04d5)))) (q (q (q (w 0x10e25b4cacb02e6 0x1c045b3834b168e 0x14843c9892316d2 0x3e424586e30a6e) (w 0x2dae5ab810b10e6 0xd241e989110ca5 0x10e41df83f51046 0x214c08588830bd6)) (q (w 0xf4e5ab86e3032e 0x15242ac895d0f31 0xad431e820910aa 0x1b8c0cb85e30bd6) (w 0x24ea4aecb570916 0x7840ef8653023a 0xf4c1a5895c96db 0x12ac3ca892302ae))) (q (q (w 0x39c28e85210f26 0x122c371810b1106 0x3bc34c804f16ae 0x2dbe07c848b0e3a) (w 0x39c2f185eb12a9 0x53c4ae49558216 0x1b8c0cb80e712aa 0x1e541a58b570916)) (q (w 0x12224aac48b1246 0x53c1a4826f074e 0xefc1e987d31046 0x255454e8439086e) (w 0x12ac3ca88df10aa 0x1c0428e85210f26 0x1c745b5879716de 0x39c24586e30d32)))))) (q (q (q (q (q (w 0x13c07788531106 0x2d5c085887301f2 0x5640a988e687a7 0x56625284ca82a7) (w 0x2d9c255854f0f2d 0x122c3718701124a 0x248c4b084390696 0xf4c36480a3014a)) (q (w 0xf4e085888316ae 0x47449d82d711dd 0x11f425183cf0ca6 0x24ea244c48b0bba) (w 0x3c408b871d147e 0x2db42ee84890d32 0x85c3cc44898916 0x24ec2e985510ab2))) (q (q (w 0x122c08b8103020a 0x17441d584848207 0x152415c84a38ba6 0x15642c687988d93) (w 0x40c07d86c90aa2 0x1e54491848910aa 0x147429087930956 0x220c5ab84010dc6)) (q (w 0x25245b080050006 0xf4c1af84370876 0x20fa081c48b0216 0x78432443d383be) (w 0x12ae46087aa8913 0x15442e085050f25 0x11f41e78b390b42 0x45c08e86990ca6)))) (q (q (q (w 0x213c24585e30bba 0x2fc33b8a2f1276 0x17742f580b116da 0x11f45ad87990916) (w 0x45c08e86990ca6 0x19dc0ab8a2f1276 0x17743718b6d0f36 0x2fc2458b570bd6)) (q (w 0x28ba2c6c1030222 0x9ec41445e383be 0x122c38048298892 0x40c309858d109f) (w 0x40c309884e8b1b 0x2d5c24588f290ab 0x29a420048df897e 0x2d9421948e7885a))) (q (q (w 0x179e25381570bce 0x14c17182f10345 0x1f4c1d383a90baa 0x10bc5688391077e) (w 0x239c2f347d3801e 0x179e25f85290f2e 0xcf418e84850ba5 0x45c2ac895b0b42)) (q (w 0x179a473c85314d2 0x215442980c90916 0x122c32945e78b1a 0x1f4c47385e691e7) (w 0x14a40818b5711be 0x163442980bf097e 0x215405885e31276 0x163649285dd0bd6))))) (q (q (q (q (w 0x1b8a2eec48b0ced 0x17742c685e78916 0x33c43980bf16ae 0x40e08181110192) (w 0x17422c6c5210f39 0x2d5c2f345dd8482 0x40c29089228bcf 0x1f4e24587948207)) (q (w 0x278a429c1d7037d 0x14743e9485583e6 0xddc21b41038206 0xc7414f487386fe) (w 0x237e2d089830486 0x240a473c197055d 0xa45a941038206 0x14d2492c439086a))) (q (q (w 0x21cc1cb493b8b36 0x2584483884e872f 0x23cc49180a703c2 0x17ac2f387d3109a) (w 0x20403c806316ae 0xef421c85210a3a 0x40e081810f1206 0x25822f3c45f0869)) (q (w 0x31c41c47d3844a 0x2984161484d819a 0xc00580d4909f 0x23ce426811081ab) (w 0x2d2a481c14f037d 0x248e1368269019a 0x23ee0a0817f11f5 0x9a406681730286)))) (q (q (q (w 0x40c404495584d6 0x20261bb83688207 0x14f24aec37506d1 0x15644d34a61894e) (w 0x27162f889c49673 0x193a5abc34d0771 0x221437b4b5b878e 0x17f455148858fc6)) (q (w 0x2d9e326879496cb 0x20625b5c64d0e65 0x11cc2334b6d963e 0x2dc60c3859e96df) (w 0x2dce38085810ef9 0x28125bac0bf053d 0x1cfa502c5eb0bca 0x18725bbc65d03da))) (q (q (w 0x2de63d3800d000e 0x2dee0f481e5000d 0x2df60f481e50fc1 0x1c7c00680070d61) (w 0x3400386be96ff 0x1abc18486b09703 0x1c7418487009707 0x28561868a14970b)) (q (w 0x7540bac52302e9 0x17ac2f28468970f 0x177c24f4b898716 0x2e361e38b8b8bd6) (w 0x270a5c7c4750e01 0x445bf4b9187d6 0x2e561c58a049727 0x10025cbc3eb0a7d))))))))) (q (q (q (q (q (q (q (q (w 0x11dc4774b998816 0x177c4774b9b85ae 0x2e7e00886b2973b 0x1cdc0cd81a1000e) (w 0x17a42ef893e9743 0x1c0068b9e9747 0x291440e4b9f8e6e 0x1fc359481d8a92)) (q (w 0x259c08982fa974b 0x23741374ba7817a 0x154c05e85e90bca 0x16f45d3873f094e) (w 0x2bb25d3c7410e72 0x11f45c44ba988fa 0xb9c073868f0e66 0xc2c01387130222))) (q (q (w 0x147c39786d902e6 0x154c5d1873d0a3a 0x2e9c12f881d0e7e 0x9c414580bd173e) (w 0x90c31c87390b7a 0xc025c4c11b0e82 0x16f45c488d10226 0x2e72468c11b0486)) (q (w 0x147c39e873308e6 0x234414788850592 0x2e5434748d18236 0x2e2607380f10e66) (w 0x22140dd8851058a 0x2e7637b83090e26 0xc2438988851742 0x3dc0884ba78dee)))) (q (q (q (w 0xe2c3994bab816a 0xc41a587d1175b 0x7445d581330176 0x21445ce873d0342) (w 0x2344396818b0a3e 0xc2438988850376 0x255a5cec11b0dee 0x207439e873f09c6)) (q (w 0x9c42f485df0a3e 0x1d0431c87390b7a 0x8ec14a89578236 0x22144688b9d174e) (w 0x129c4ce4b9d8236 0x1cfc2a98a60975f 0x179410482251763 0xa3c3a087390bd2))) (q (q (w 0x2f4137811b173a 0x1ec5d24bb3973a 0x2ed605e826e974b 0x2ec25dbcba50221) (w 0x1b64185871312ce 0x2f42f485e5176e 0xfa45b787329763 0x10ec21e8731007e)) (q (w 0x164407385eb0bca 0x2dbe5d885e90bbe 0x46434789c70c95 0x1b6428f873d0226) (w 0x1cfc4b387130616 0x17ac2ef8b6f0aa6 0x38401f4b6f817a 0x2ed41048b6e9763))))) (q (q (q (q (w 0x2e7414787411766 0x2dbe08d873904e2 0x16142de825f1039 0x2e7608d85530e7e) (w 0x2e74150823b1039 0x46c2de85530e7e 0x16145b781810c72 0xa8411d8956973b)) (q (w 0x2dbc0c0811b110a 0xd3426542a18b0a 0x179429d49578bd2 0x2d4c01f4bb38bd2) (w 0xfa421c894116a7 0x129c4ab87311766 0x255e1d9814f0e72 0x2e525a9cb530871))) (q (q (w 0x44c3478bb381d2 0x255c40e873e976b 0xa8412f80bd0b0a 0x46c31c8b9d16de) (w 0x1fec39849578b7a 0x17a42ef80e1007e 0x5ca3fdc11b04e2 0x4425dbc0270106)) (q (w 0xfa423b8bb713f2 0x1cbc08987fb0d1e 0x2f42f585e512ae 0x2e745b782a10302) (w 0x10f439842a18236 0x46c15087328ff7 0xa3c14a8ba68543 0x2dbc0c082a10e82)))) (q (q (q (w 0x1aca150c11b11a2 0xb0a468c0f701f2 0x1c4a4abc2c7035a 0x5b436c88d10616) (w 0x234438949f982d2 0x221437b816b0612 0xf2424f416b93f2 0x17ac1e48ab893f3)) (q (w 0x1ffe3ff871296df 0x11f44fc85210e5d 0x44c08c868f0c96 0xa8408d85eb0bbe) (w 0x2e765b787328543 0x2e9e39c834d0e61 0xa8608d82a10e75 0xeea5dcc2430581))) (q (q (w 0x2ef62f58bbb8716 0x2e425dfc3c9102d 0xd345de4bc18bca 0x2f0e1748adc977b) (w 0x152c5e2c40b07f9 0x2eac0e88884978f 0x249c2b44bc98442 0x2e7c41781af124f)) (q (w 0x2f24116828f0516 0xa843a182c50586 0x2e5c3984bc98236 0x15443018913007e) (w 0x82439f85e90bca 0xfc5e08730972f 0x1444242846d0822 0x2e5c2e985d11732)))))) (q (q (q (q (q (w 0x8b4147828b173e 0x39c39f82a10e86 0x145a5cbc11b0e66 0x6941d58bcb8a3e) (w 0x2f3641785d30ba2 0x145c5e7c51f0349 0xd0c20b85d5035e 0x2e844424bd1979a)) (q (w 0x2f442b4828f053a 0x3c45cb82c1179a 0x1d0c5e480f901ee 0x2f325cbc11b0542) (w 0x91c16182c101f2 0xa843a18b970476 0x1fc0ea4b978236 0x1cca5d0c8d10576))) (q (q (w 0x2d4c1e587310d86 0x1dc05a80a70c96 0xb1c0ea822d00fe 0x2144292873b0bd6) (w 0x1cf429187390376 0xa2c4428ba10a3e 0xba45cf81870302 0x2e5c12182a10e86)) (q (w 0x2ec3594b538236 0x7440d08bab0222 0x22145d08b531757 0x2e7c0c3828b0302) (w 0x1d0c5cb824305d2 0x442150c11b0542 0x221405e8a370092 0x2e9443e4b539756)))) (q (q (q (w 0x2d4c1e88969110a 0x214243ec2a10236 0xff25a9c1bb172a 0x263c52280e1086e) (w 0x259c0b5802f0c72 0x1a3c5a988850446 0x3dc07880bb0e66 0xa8443e80e711a2)) (q (w 0x1cca150c11b0e76 0xc2c428873b176a 0xa8608d82a10e26 0x1c641e488170e35) (w 0x3840418649007e 0x17ac2ef81110232 0x2054181828f0e52 0x88405388178542))) (q (q (w 0x255c52a487d84de 0xa041508307102a 0x255e43e825f0516 0xc045a9c4850b9d) (w 0x12f41a283470976 0xb0c0cd80110226 0x154c5d14b97858e 0x197c32d86571743)) (q (w 0x190a5d1c6610cba 0x129c3914bab87f2 0x147c39284e3098e 0x17a41e48bab0e4e) (w 0x2eae18187210e52 0x205a406c80d0221 0x44403b86491756 0x5a45cb880d0e32))))) (q (q (q (q (w 0x21f40a7825f12ae 0xa0415083030236 0x442406c28b051e 0x2efc41c481780fe) (w 0x1adc31580151162 0x1fc03d80771256 0xc1c2f585df0222 0x21f6406828f0542)) (q (w 0x28b42f585df0081 0x24ac36f83c90bd6 0x1b8a020c1190c8a 0x384020495788ea) (w 0xa84183880d051e 0x17ac545404190fa 0x21f623a89f8901b 0x191a020c0410221))) (q (q (w 0x177c5864a8b96de 0xc141838b1b0bd6 0x44c34587010542 0xa8418280410222) (w 0x8ec5dc404181b2 0x2e5e29286fc9637 0x1f8c0738709172a 0x1bd438080f10d16)) (q (w 0xa8418280410606 0x61c0c081d48fc7 0x159e49385669757 0x249e1e483cf0ee9) (w 0x2e8c2f585df093e 0x11cc23a86a69747 0x2ea25d1cba3176b 0x1e6434c879705ae)))) (q (q (q (w 0x159c2e88ba30f36 0x1caa5d1c0bd12ce 0xb5c23685510bae 0xf3c18d849f0b1e) (w 0x1c84324868d09c6 0x44c5d187290e4a 0x75c0d881b303ce 0x147c0ea85230a4a)) (q (w 0x17ac2f485df02ce 0xa04150830304e2 0x1c725d1c7e3051e 0x1c8c38c868d172a) (w 0x2efe07380f91773 0x2ee607380f71771 0x18a43588b9510f5 0x2efc5dc86310d6e))) (q (q (w 0x14940898bb981ce 0x1c741e78b0c977f 0x3b439286490d1a 0xc0c2f585df01ee) (w 0x1a34586871c9793 0x192435883cf01de 0xc0c2f585df0e4a 0x2e8c5df4bc99792)) (q (w 0x43402082a10606 0x14442e84ba38082 0xfa45d889ee977f 0x11d414785eb0bbe) (w 0x3c434487e30dc6 0xa841838041102a 0x1a244f7c4751386 0x2e8c40a86e301e2))))))) (q (q (q (q (q (q (w 0x39c15083070bca 0x147c1034ba38082 0x3e4458816703aa 0x2ec4052811916fe) (w 0x2f4e05e828b0502 0x2f5607b871f0021 0x2f45e9807f1161 0xa2c5ea8b7f01f2)) (q (w 0x11d45e04bd38502 0x1a6c3c787a71783 0x2f40b3800712ce 0x21e45ebc30714aa) (w 0x3e40788bd30d76 0x53452a8bd516fe 0xc1c181811b1746 0xa0402080e70542))) (q (q (w 0x21e63f180bd0516 0x4cc5bf80f117ad 0xc0c0a68bd50d76 0x27ba5d1c04d01ce) (w 0x1a2437180e70bca 0x2e8c0cd830701e2 0x1f8c140828b10f2 0x12824f7c2a10082)) (q (w 0x1c6421e86490796 0x147c39285250232 0x27bc39488150e36 0xa3c18185eb0bbe) (w 0x2cf2150c2a10fc6 0x4cc137802f01c2 0x220c02680f7057a 0x1450c49ef817a)))) (q (q (q (w 0x22c40528bb09433 0x13415089ef1432 0x1043f180bd10f2 0x1c9445b86488083) (w 0x1f8e343873c8543 0x9bc0b4852506cd 0x10e421a83750146 0x21e606888b1014a)) (q (w 0x177c45b8b5b0941 0x2e543754b5b8bd6 0x2e8e37186890dbe 0x25825e9c5eb116d) (w 0x9bc43c8bd589ba 0x22c405284390146 0x5a4042487981a2 0x268c5db4bd7924a))) (q (q (w 0x20540b58960976f 0x18642a44bd981a2 0x2f762f28b1c97b7 0x39c5efc68f0e66) (w 0x2d541f4887901de 0x34412f8bd902d2 0x39c5ee868c97c3 0x5a45aa83e901de)) (q (w 0x1c74068825f17b2 0x149443c8be10606 0x1a525ecc25f17b2 0x1e525f0c6a116ca) (w 0x2f845ee876d16ca 0x2f86073851f0bd6 0x2f8e3718bdd0d11 0xc2c3468bdd0e39))))) (q (q (q (q (w 0x39c4b085211746 0x11243314be581a2 0x112433b4be78d4a 0x2f9c5ee8be98f32) (w 0xfa45f2852517c2 0x97c07780e70082 0x2f6643c8bd90512 0x5a45f0c52516a9)) (q (w 0x2f6421c8bd501a2 0x2e8a5eac0d104be 0x2f660738bb90616 0x2f623ffc8150ffd) (w 0x26ba5ecc87901de 0x1a3438e87290892 0x2f962f585df0cd6 0x246c4c34beb8082))) (q (q (w 0x199c32284750892 0xc2c37886e30d12 0xa2408e8bd917d6 0x21e407780410ffe) (w 0x2f660f38126930f 0x1caa5f5c321173e 0x6c40d985d11736 0x1c745bf87230e4a)) (q (w 0x150c5f583030d1a 0x148c28f852516aa 0x8ec4c38bab03aa 0x3bc5ea826f1596) (w 0x21e40058047009a 0x11e06880410bbe 0x9ba43cc87309ed 0x20c49280a703a6)))) (q (q (q (w 0x184c068807b1162 0x177c4db4987808e 0x148c4c349b78bd6 0x1a240748bdc930f) (w 0x26da5eac30b0dc6 0x19243948beb8892 0x2f545f6c66b0e32 0xfa4053813500fa)) (q (w 0x19145f5887697df 0x2fb418586f10cce 0x2fbc4b0835d010a 0x3444418435086e) (w 0x2f561f48bd497db 0x26dc36f4bef9346 0x1bb25f8c30b0c8a 0xef421c4bf38d0e))) (q (q (w 0x2fbc4b080a717eb 0x3441858bf11256 0x1c8c5b7871c97df 0x1a1c392851d0e32) (w 0x1ca432480630e42 0x146c45b872497e3 0x2fbc335864917e2 0xa2408e8bed0876)) (q (w 0x184c4c387ff022e 0x10413885eb008e 0x21cc28d84f4808f 0x9bc2a284df031a) (w 0x2b340b683ef06c2 0x9ba4c3c00501a2 0x1ffc15481670476 0x19c5b74bed8082)))))) (q (q (q (q (q (w 0x147438e87190e46 0x1a1c392851f0dae 0x9c45f6811d0c92 0x1ca4020866b01a2) (w 0x261e02389870e42 0x1ffc03f81a703a9 0x50414281870302 0x3ec0884bef8006)) (q (w 0x14001807f17e3 0x252459486de97ef 0x199c322844917aa 0x4741858bf70de2) (w 0x1042ef8987022e 0x11c0688bef17da 0x199c5f986e8930f 0x1a1c3924bd58de2))) (q (q (w 0x19ac3948bed8e42 0x2fde1e48aba97e7 0x10dc018844f01c5 0x6bc1f287f097f3) (w 0x18dc0d3832f0292 0x75428f86190a4a 0x18dc19787f097f7 0xf940a481b30c32)) (q (w 0x4041ad8bfb040e 0x220c0938bf9020a 0x40603f81110006 0x81e21a85990a8d) (w 0x149407d81150201 0x1fc56581110a3e 0x261c14487ff02ce 0x11c001800517de)))) (q (q (q (w 0x1bda023c04101a2 0x40640287130612 0x1a2c1698b1111dd 0xc2438587090e22) (w 0x1ec5c147f18bbe 0x13407d480580fe 0x44419081d5022e 0x261e02388050202)) (q (w 0x2c465bf830908b9 0x6745c180cf130d 0x201458881e503aa 0x11c08082930532) (w 0x2dfe2918be0930f 0x3240028111014a 0x1c2454586fc9707 0x1c8c5b786489517))) (q (q (w 0x2f8654583090e32 0x2e125f7c4750d19 0x2e0c031808317c2 0x261c0238101023a) (w 0x10d421d89b6930f 0x2f8623a84669707 0x2e0c1f48b8501d2 0x17ac2f281170d16)) (q (w 0xc2441d80c90202 0x145c380770c8e 0x1fc241dc3090376 0xc742cc8ad1177e) (w 0xbc28f8437022e 0x20ec4028b870056 0x79437d8705130e 0xa4c14c830908ba))))) (q (q (q (q (w 0x2fc23f8c0470202 0x1fc25dfc1330056 0x5d23f8c987039e 0x6745df4175800a) (w 0x10dc21d88b6977f 0x19242f5851f0e4a 0x2c445df8b87005e 0xa64149811d02ea)) (q (w 0xc844c38717022e 0xac3f880470202 0x5d45888bbf170e 0x1c5c4c382930532) (w 0x11c0808321022e 0x2c345c241758fe2 0x5d404187190792 0x45c08e868d0c92))) (q (q (w 0x1fc408085eb0bbe 0xc2c37a4175808e 0x11c0ba8a150d9a 0x177c4d78b8482eb) (w 0x40422481170d16 0x10433481750e1e 0x1fc62f580470612 0x2fb24c3c3f916a9)) (q (w 0x19ac13885230a3e 0x28540ba87290082 0x5d602387f10dea 0x523f8cbab170d) (w 0x2c4603f807700f6 0x54182811d0d65 0x90c15f4bbf8d5e 0x2e1c190829f0476)))) (q (q (q (w 0x2efc0d08bed9756 0x10406780d10216 0x2d1a5dfcb1102ea 0x1cea5fdc941005e) (w 0x1ccc347872f172a 0x1c045ca870897fb 0xc145ffc6fd0d16 0x3c4073852517fa)) (q (w 0x5d45888bbf0222 0x14945ca864e97fb 0x47432986410cb2 0x44407880e717fa) (w 0x2ff60ba8b11177e 0x1e7c32c81e70fc1 0x1e3c5ca869a9803 0x49c0f387e10ede))) (q (q (w 0x75419085251802 0x9bc11d82bd1756 0x2ff4458888302ce 0x44407380f901e2) (w 0x5d40208b11177e 0x9bc0e682c6977f 0x24e421a4bfd8442 0x17ac2ef89ae9273)) (q (w 0x30160e882c49807 0x191c182864b063a 0x324088807717fa 0x2efe0ba8bbf01ee) (w 0x2e2a5fec0cf102d 0x2fac3cc4b8b8792 0x3240e8811097d7 0x5d40d08bfd0266)))))))) (q (q (q (q (q (q (q (w 0x19f434387b8980f 0x1c22604c7af0f7a 0x1c02605c73b060a 0x177c43e4a8b9516) (w 0x14943a386930bd6 0x34445846938e9e 0x2efc3498c0690fb 0x1acc1828b2c980f)) (q (w 0x9ba606c0f71162 0x1040934c0f82ce 0x1a608cbbf010e 0x38a609c2930532) (w 0x38e21b80310702 0x1e6260ac5eb14f1 0x1e443ca8c130d0e 0x305e138878f0cee))) (q (q (w 0x1de260ac9271829 0x1dc43ba8c130d0e 0x3066138876f0ce6 0x30543cf8c131811) (w 0x38c1a58c171832 0x148c28f8525039e 0x66c043804104e2 0x4ca071c175177e)) (q (w 0x3dc60880e30d26 0x2efc603810d0216 0x2222071c1750342 0x1a4e30981110192) (w 0x221c5ce83051515 0x302c031808715be 0x734441813315be 0x2ff43498083021e)))) (q (q (q (w 0x2efc07180f1022e 0x20f2071c1750342 0x6ec03f8ba5060a 0x1ec3098bec8d27) (w 0xa7a41ec00301f2 0x38c3498bab1636 0x49a349c04102ea 0x3444588bfd01e2)) (q (w 0x20f45df80870d26 0x1a4e020817501c6 0x22c403f816703a9 0x2f7434a488981a2) (w 0x10ec4db8b9d8eda 0x25040178b3d07d2 0x2ff40ea80e70a4a 0x45c5df800900fe))) (q (q (w 0x5d441e86930642 0xb125eec0e30082 0x22245ee87f1021a 0x20f43498321063a) (w 0x1a4e020817501c6 0x17ac2ef89af0d29 0x10ec08b81110106 0xafc06480a7086a)) (q (w 0x5d407180f7063a 0x29c5df8b830d26 0xc7406480f7057e 0x1fc6349817501c6) (w 0x29c3f88b831091 0x2efc0dd831d057e 0x5d407b811101c6 0x221a3f8c6930192))))) (q (q (q (q (w 0x2f5c56f48499706 0x2efc0438849000a 0x44404180e3107a 0x1a4c064817501ee) (w 0xb1a3f8c0410fe2 0x3dc3f8883d814e 0x38e0ba80e30d26 0x1a4e5cf830714a9)) (q (w 0x1fc607c8bfb1161 0x179437189c11385 0x1ccc58e868e9093 0x25041f48849060e) (w 0x3e407b80f11162 0x97c16382c101ce 0x221406881750bca 0xb9c093484981c6))) (q (q (w 0x2214020828d0d26 0x1bbc4e08aec9113 0xb2437886f30dc6 0x1d0423988669383) (w 0xc1c39982e10e7e 0x177c09382eb1382 0x222416482ab0082 0x10dc01488b100d6)) (q (w 0x2b7c4b384010812 0x5d415c81110476 0x38c44280d104de 0x1ac03888b090cf) (w 0x20b418d488981a2 0x2eec43a49c18bbe 0x146c4e087330e76 0xa4458807d06ce)))) (q (q (q (w 0x10d421c834b06ea 0x444031888910ce 0x9c42f582c90572 0x344137817515be) (w 0x1a3a433c0e3110a 0x1a224e0c733135e 0x17ac2ef86e3135e 0x2bb418389c095db)) (q (w 0x17ac2ef84350876 0x1b8c5f0868895db 0x2bb41f48bdf060e 0x179430980e701e2) (w 0x221406881750bd6 0x4240934aed81c6 0xa445880f90086 0x1024207840b086e))) (q (q (w 0x2e0e200888901a2 0xa445880f90589 0x219c5768b830872 0x5d4424896715be) (w 0x38c44280d10082 0x12401488b09093 0x22c44a0826e90cf 0x219c30980f9057a)) (q (w 0x2f5a576c0d10872 0x4440c08bb7022a 0x3dc1108adf1272 0x34457680050016) (w 0x22144248a3b1273 0x2bb6020817501c6 0x9c20489670801 0x12443388b1086e)))))) (q (q (q (q (q (w 0x212449c80d10222 0x1040ba80e3110a 0x51c0d2486795da 0x27a25c1c0410552) (w 0x10242008b830c72 0x5b40c0802f086e 0x3e415e88b104de 0x212449c8aed10ce)) (q (w 0x5d4020888501a2 0xc34531484981c6 0xa64149828908ba 0x191c0338a8a90cf) (w 0x2e743648a09061a 0x5c4290851b09b2 0x434200813d17f2 0xa242f580e701ee))) (q (q (w 0x166420483e9023a 0x219c198842d0856 0x3e40ba80e31092 0x2dbc375417182ea) (w 0xc3432286e30dbe 0xcc409980811516 0xb1451d804900c6 0x5d421681710222)) (q (w 0xc7408e80e30512 0xa408841719092 0x4cc06784371273 0xcc4162819f1476) (w 0x2e8c1868bfe94c7 0x10dc09e835f1517 0x39c08580f901ee 0xa240ba817114c6)))) (q (q (q (w 0x212418e80e310ce 0x8b416141718662 0xef45a5811094c7 0x28a2576c32d06be) (w 0x33c49c4b839696 0xcb45768b831273 0x8b409b854695db 0x10cc06480cf0b32)) (q (w 0xb0c0cf8aed0872 0xa4c1448175058a 0xc7408e80e310ce 0x2a2a576c1711092) (w 0x3dc441813d1292 0x2bb4073810b01f2 0x219c144817502e2 0x212408b80e31092))) (q (q (w 0xd0c20085e682e3 0x2fac32945e7867a 0xb12433c76d0cee 0x34445880f9033e) (w 0x5c40ba8041054e 0x298a545c849063a 0xc343804a6391c2 0x25a42004aed8dc6)) (q (w 0x184c22f8049086a 0x3407c8341068e 0x344142827f1162 0xc345858b18973b) (w 0x1aac18686ae9617 0x17ac2ef8b0a9747 0x1bc44ab89b29617 0x44458586670d12))))) (q (q (q (q (w 0x2e8c07c82c50092 0x17ac2ef8a8b173a 0x5c407181750082 0x2a2e424831d022e) (w 0xb0c11082a70349 0x2c2e0058041058a 0x1c445cec47d1365 0xc34334868b0e1e)) (q (w 0x2e8e02085eb0bbe 0x5d454580f71615 0x212418e817101c6 0x1bcc5ce86f09517) (w 0x17ac2ef86670d12 0x45c0b880e30082 0x5b431c4b0b9092 0x88c4b3881d176f))) (q (q (w 0x1a6423e879a9777 0x270c4334bbf976a 0x10dc49c80e7177e 0x1042f284010812) (w 0x33c5dd8005023a 0x5c408b8b0b1746 0xfa40ba88491516 0x1a945ca87bc90cf)) (q (w 0x2efc24e4bd78ef2 0x219c4ec843b17bb 0x2a2c08b85eb0bbe 0x154c32e48679092) (w 0x177c2c84bdf8cc2 0x11244644be18bd2 0x2eec5a488669193 0x5c40ba8b0b1746)))) (q (q (q (w 0x33c0028849022e 0x10442e948679516 0x259c1ba891308be 0x2c2e4a089d90872) (w 0x121400381af14b5 0x88c19e83410582 0x14204840108be 0x2e6430185d29747)) (q (w 0x10dc017896704de 0xa1413f8b0b1746 0x2c62585c0cf000a 0x17ac2ef830d1612) (w 0x39c0d282c49613 0x121258cc3e917c6 0x174c4ec83ab0822 0x2f842a88b190ba2))) (q (q (w 0x2c2433386f10892 0x1041388b0b054e 0xc7408b817101c6 0x219c54580031092) (w 0x14bc2e8417182ea 0x219e28d86389093 0x2a2e385830d0dd9 0x2c2637f830d0dc1)) (q (w 0xee2585c5590ba1 0x17ac5784b1980ce 0xc34333843f15e3 0x2e8e0b88b090082) (w 0x2e8c5ddc47515d9 0x221408b830d0d12 0x2f8e25387069747 0x45c3458bbb0939))))))) (q (q (q (q (q (q (w 0x2e8c334843f0bbe 0x5c458485eb110a 0xc343234ba38082 0x72458d4bbb8c8a) (w 0x17441d5851697d7 0xb941604bed8ba6 0x28361e78a0c97f3 0x1c1a578c46d15e1)) (q (w 0x11725fdc739060a 0x1a3a5ffcb9f060a 0x295a603c68b060a 0x2e543ba4a578aa2) (w 0xc143994c098d42 0xc143884c118e02 0xc143254c138e86 0x7441634c158c8e))) (q (q (w 0x306617582c2982f 0x306e2f585df1365 0x170a60ec4a509f9 0x2942a545c38a0a) (w 0x177c5ce4c1f962e 0x1cc0ea4c218bd6 0x1212611c1eb02be 0x309620b8355074a)) (q (w 0x167c2d0837f1401 0x104c19f8a02984f 0xf92501cc270ad6 0x10021f1c3e3067a) (w 0xd0c1f043e58ab2 0x30ae17183229853 0x30962e88c250ba9 0x299255cc4931571)))) (q (q (q (w 0x146c27b4a658b76 0xb942e844f78a6a 0x18042f64c2d8aca 0x30c6081892e985f) (w 0xc52619c2991855 0xfac2a04c358c02 0x28be3008a2e986f 0xd2261cc2990b3d)) (q (w 0x15dc26243dd87ba 0x2a640028366898b 0x40c57d4c3b8802 0x30f617a85d295f7) (w 0x13d261fcad11649 0x31062cd818d06fe 0xbf2621c46d0ba9 0x278a17dc2fb028e))) (q (q (w 0x17e43e542fd8512 0xbdc2eb4c458be6 0xa2413445d786aa 0x147429084f2988f) (w 0x1ca4220866a9893 0x159458287109897 0x794385845d079e 0x47432381e903de)) (q (w 0x129c5d9808e960b 0xcd437e87090c4a 0xd2438683990a4a 0x13c453485590e0e) (w 0x117417f84ef09d6 0x1bec38285e90bca 0xc2c36a87030df2 0x92c2d285510d16))))) (q (q (q (q (w 0xaac37f81750b42 0xbc59e408f8612 0x20145c381d50006 0x23c0a081ad1076) (w 0x5d42d08b050646 0x10fc22384430dfe 0x17ac2ef843b022e 0x1b5437d83030dee)) (q (w 0x23e18482ab0616 0x19a404784490e1d 0x1104315408f8612 0xa242d241758cca) (w 0x201609889228c4b 0x20ee21e843f0d05 0x8ba582c4490ce9 0x9042a18b87814e))) (q (q (w 0x31362f586c29767 0xc0c336843f0e61 0x2144520873a989f 0x2e9430980e70e66) (w 0x10d413583e9014e 0x10ec62780d1008e 0xc0c2f585e50556 0x1e2a627c08f0616)) (q (w 0xa24628c83b160a 0x315623a8a6498a7 0x9b41a5814f0991 0x2c142718047086e) (w 0x20ec3ed87dd17ae 0x1efa023c5e90876 0x10fc3b544c98716 0x30243dc4b058ce6)))) (q (q (q (w 0xbc45df8b05171a 0x10d419b83230fc2 0x5740e580a30482 0x9b41358bb31402) (w 0xa244608a310c4a 0x10ec08b810b008e 0x148c28f852501ce 0x2e361208268808f)) (q (w 0x313c04782ab008d 0x10d45d9826a808f 0x1df41448a3117af 0x42c224843f0f32) (w 0xaac21d80470cee 0x20e2023cc4f011e 0xddc4ee4c099162 0x10fc33e4c578866))) (q (q (w 0x316e21f868098b3 0x22c2071c0e318a5 0x10d4135807b014e 0x314e068861317fa) (w 0x317608881d304d9 0x81618f820505fd 0x7a40f2814d16f9 0x8bc2ac82050646)) (q (w 0x153a102c2650482 0x156c1fe8c5f8c72 0x230428f8a0298c3 0x10fc360867698c7) (w 0x2efc62d85eb0bca 0x1a5c4b98a048d83 0x14c1c286c10efa 0xcdc19e813100c2)))))) (q (q (q (q (q (w 0x224c1918a01038e 0x189463181470496 0x9a40b48c61019a 0xaac08b88c1040a) (w 0x47462e80c7021e 0x11c6298c511462 0x10ec627808f01c6 0xbc4006813080c3)) (q (w 0x72c5008323066e 0x5a403085650a3e 0x43c102826902ba 0xaac62e80c7019a) (w 0x189451888c1022e 0x11c0718c5318a2 0x11e21d808f189e 0x1860f282f10645))) (q (q (w 0x2f5a071c47311b1 0x1b843668a3101a2 0x199c224843f0de2 0x10ec04780470ffe) (w 0x1ffa023c30b0556 0x8e4398408f8236 0xde42d28741087a 0x59c01c833d0706)) (q (w 0x1cdc21d826d02ba 0x1d02102c0bd0e5a 0x106c01f85a10ff6 0x814072823f081e) (w 0x9ac21d81190226 0x46c0208101017a 0x11c18182ab011e 0x23e2f98b22808f)))) (q (q (q (w 0x3e4102c0f71811 0x1ee211fc0d10c26 0x230a1bcc659116e 0x3c45dc46c1818e) (w 0x1b3615585250222 0x2d3a3fdc34d1199 0xc1437e48c3869a 0x17ac2f28a4091b3)) (q (w 0x1d841f58759140b 0x14943a38b2d131e 0x4dc41c83050662 0x3dc4688c0d0262) (w 0x2c8e07380f910f6 0xd1c25c84590b39 0x23625dcc341097a 0x23660dd88510a4a))) (q (q (w 0xb0c16281a11695 0x1bfc182873097af 0x1c2c1e386fc981b 0x12b619984ac989f) (w 0x2bba30cc3330c31 0x10b45284aef8662 0x2e660528b9894a3 0x2132500c4b91401)) (q (w 0x17d451f484d81a2 0x143e1ed850e947f 0x23ba3f0c0110fc1 0x124409748ef8be2) (w 0x303e0698c0e98bb 0x14e2361c4930d85 0xd044a845398926 0x290e2bc8a4292a3))))) (q (q (q (q (w 0x2d92504c1031411 0x184c4794b65891e 0x30fe1988c3e91e7 0x2cda630c5fd13cd) (w 0x244004b378b72 0x282e45a8a0a9003 0xfc235ac48d0d69 0xd1c53443f18652)) (q (w 0x2b360028acc94d3 0x178a5acc5ff16b1 0x230461345e3860a 0x175e0a485d6984f) (w 0x17024c9c5ef1325 0x17f42f645c18be2 0x319e2fa85c498cb 0x1192634c49108d5))) (q (q (w 0x122c24f44658922 0x31b62db850098d7 0x2baa11bc5f5046d 0xc1c0e04c6f8be6) (w 0x4a6094815298e3 0x108a0a9c5ff1735 0x1d646004b9b892a 0x31ce2fc84a09803)) (q (w 0x1fd2517c305145d 0x122c24e4c75860e 0x1f860a687e098ef 0x3182248c4911485) (w 0x89c60f4a43891e 0x31862458afc983f 0x178a555c00b1555 0x16a44c945e38bfe)))) (q (q (q (w 0x31e62478c649327 0x2aea63dc4930d89 0x16ac5134abb8be6 0x31f62bb8a72944f) (w 0x286263ac5ff18e9 0x15e45394a198006 0x31fe0d7851694e7 0x12341a683c91631)) (q (w 0x320615389e29633 0x2e4a641c04f0729 0x15b42a44b938e3e 0x94546456d948a) (w 0x32160b38aca951b 0x2032643c2d718cd 0x3a45c8480d808e 0x3222645c4751913))) (q (q (w 0xc4694c898bca 0x3236153832291a7 0x1c2c1e5811d0c8d 0x40429286fd0a3e) (w 0xc24155830b0daa 0x177c4df4309901a 0xbb41914c8f8bd6 0x1982649c27f1923)) (w 0x1a5264ac77b0792 0x64bc6410792 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1315899151092877298530780984082012781664550946),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,6855746634341390205314186816946246),(13,95663820357678),(14,6612357715470792692375182931247176),(15,6420115518125981237294),(16,1035923583082487945),(31,118761685926041),(32,12416393279),(35,5973205051),(45,9334975834338937225364),(48,1139516820946280621),(50,3800452661534907310087),(58,7933036814230610911367),(71,562985691509022737),(106,963870386017198219),(113,38690238463189494776291419),(128,105565600006207),(129,95),(148,2089335797133173826439968242941962),(150,282280554205729115229634494482),(151,4243174525351855054870),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,122105197422654854925770786),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,107214464712872),(169,4612194984015260295197),(172,1022381993511927846),(173,10847144912192706764806),(181,8523260545001891299391),(183,819750800968704134),(184,14429921343),(185,1035923583082487942),(186,74959009283906837427200087),(187,1035927981531652230),(204,2170465435547780508135207559380998),(209,102266259734699),(210,95669055742090),(211,102266125508746),(212,102266259726474),(257,1080969475564880016),(258,56524034273455306490036310),(259,75264598406562216347639958),(261,16616688732438838669006218255830958086),(264,136355885326525),(267,4464634545523806371905),(276,837769598330101906),(277,1089973376620331187),(278,1089971177462849682),(279,1089973376486105234),(280,1089973376620322962),(281,932329795328557102),(282,7545363418564829420328417107804242),(283,4612235508163824566325),(284,8412683683694915371161),(287,7932942225440269975638),(328,7121285487298574753916),(331,15089887040847405711394),(336,8855274904082421841978),(337,1116998273120780440),(339,1116994424628682904),(342,36876222476891957244682267),(362,4722884453457950392379),(368,851266649557827642),(381,1135012671898730652),(382,9187347846252058771629),(388,12214329403),(391,14351855154360691900462),(407,13826089098),(410,14794739153262386675778),(423,37782879889577884168896591),(424,8892357580805304344770),(425,1094493471136465043),(426,9335079443521531822237),(433,1035945575865450695),(434,977398780709625990),(435,1035941177416278150),(436,1035945575462789254),(440,851282596369686674),(441,1121523865061171369),(444,1080943082520428632),(451,2028466290842674116885172300431366),(454,562985691710423069),(457,13826097355),(458,13691871370),(459,9150666052579047956630),(462,941365585442832528),(474,1094478076094898330),(486,101167352135833),(488,1094477525197996179),(489,4722875425365692997679),(490,74961887282221612415041598),(491,8412670175645416308881),(494,72846193301957052991029393),(497,131955422773392),(498,9335174032308651581586),(499,131955691233424),(502,133055471313042),(503,1040449725516931207),(504,282280555275775397087943393298),(505,534854176828931903333271257224),(507,14563647579),(509,133055269994707),(510,117661972979858),(511,1089988771796639890),(512,133055135768722),(513,133055269986450),(528,1121529911972421813),(552,1139547609419415733),(554,9187505488733100589209),(557,136354006220952),(558,819754099772031030),(562,4501419935184466886730),(579,16913244316),(580,6862837375892594237487),(584,517963990832963654),(588,76473745663678468708729019),(589,423388398658125853),(593,1139544860371943580),(596,66528238559257),(597,15369437304),(598,1982691),(599,125903880405126),(600,13282196226605859799080),(602,2434178864865468816020628893401122),(610,517971138665267270),(612,1134975281925840971),(626,626472924366137526820678467778),(633,1080992019110232232),(634,1117024664621220008),(635,74962293209714411527602344),(636,138554573168844),(644,13429788193594314162220),(647,1085495067303846033),(649,138554573168812),(650,837771247731761298),(651,131957301805228),(652,138554371571884),(668,4243215057748501389391),(682,783705505234690097),(683,100616656593031),(691,9150688575525389566132),(692,1117027414004367540),(693,1135041812513849524),(694,9298276039463032750258),(705,123314861355260900778098742),(710,15369625702),(736,4612235521361185701980),(737,4612208498113751015484),(742,9298280542513307254996),(747,76473561164692741804105885),(750,1139540460714762419),(753,508942495712141337),(755,74962330008625314283045010),(769,136355885244595),(770,14315123789751604543522),(771,1139547611231617208),(772,120897009716031642428686390),(773,131957301878956),(774,8523368657783107240086),(775,3186983),(776,3350823),(777,118209782169742),(778,3187015),(779,1035908187906162790),(780,1859759),(781,14942313105852063088706),(782,1089951383434608754),(783,1080944184179867760),(784,7785075489943191248970),(785,3187027),(786,1121523865061171383),(787,1103448436743397464),(788,702641815480746012),(789,1116972981198831736),(791,13466573562360965169186),(792,80273610948714),(794,1094493471136735379),(795,1121529913046393045),(796,1884387),(797,544971292731129894),(798,4612167936026263920666),(801,14362288208),(806,8389353560),(818,684627416971264024),(824,995414279334830278),(835,544997684231471129),(841,7084360467906450227263),(853,783706608773414958),(855,819735405792378934),(856,837749804301860922),(857,864771402066083904),(858,47833453879321),(859,927821796849270862),(861,963869287847886934),(863,80273610948698),(864,102816686727315),(865,3948067152569081397327),(866,4722897966455855996990),(868,626471413319534461378024931483),(870,6899870495975064780863),(872,837771247530205330),(873,1135006073687965820),(936,824256598411174023),(998,864786795631353905),(999,43985767317574),(1000,62127709175878),(1001,73450729868117028145094790),(1002,544992736429490246),(1003,4722659250934043238417),(1004,4353895526037841174575),(1005,1117019161626460249),(1006,1117024659184681049),(1007,1117012018828288152),(1008,1026919683100868776),(1009,72542633271594239006277657),(1010,1080990364070625361),(1011,69519986937908557633470598),(1012,4722915988551550877758),(1013,36876185524866912287866959),(1014,752166015937077346),(1015,55617340012309531570528354),(1016,599227965676834873488121708690),(1017,3800308532600855978026),(1018,4722875425365827190831),(1019,131951865233501),(1020,8855139778499468304443),(1021,4353895520541424082966),(1022,576522881019346961),(1023,105565599940671),(1024,8412683683694915035271),(1025,12483256427),(1026,7158165463545855164550),(1027,126458199482487),(1028,1049465171377447046),(1029,136354878636151),(1030,5369225275),(1031,136353804632183),(1032,136354878374007),(1033,3947882487389555646478),(1034,102266258858047),(1035,96217603424391),(1036,1099011914909532372),(1037,8965991420966902775942),(1038,9298276039463032791218),(1039,4169256928722152669222),(1040,109962371203209),(1041,118211527385238),(1042,544997684231585830),(1043,38690090871220856651710520),(1044,4612231016111619448857),(1045,869297544769192109),(1046,1080959577744744497),(1047,139104596893867),(1048,576529476142719032),(1049,1121523864993988761),(1050,1139547611231568050),(1051,9187573042176412975271),(1052,963850593868234838),(1053,136349643120727),(1054,950362337122140307),(1055,576496490458341424),(1056,138550948356154),(1057,105565599572026),(1058,12885958746),(1059,1134987379708313724),(1060,1139544862318100657),(1061,14362984543),(1062,100615448510550),(1063,9334894772295564476554),(1064,105558351282222),(1065,797171222059499558),(1066,1085473625619234989),(1067,16980418780),(1068,9150548936445525671993),(1069,1135007169977966679),(1070,1117010367546597430),(1071,133606032556210),(1072,1121496924475826326),(1073,68727396327486),(1074,9298028306845622304814),(1075,1974499),(1076,14315123807345938333762),(1077,16309330098),(1078,16980418748),(1079,1139516821147631770),(1080,842270997189091467),(1081,128107534688406),(1082,864771402401169472),(1083,78624410157102),(1084,9150634525731381903510),(1085,102814740168794),(1086,968374534997622918),(1087,96217603424395),(1088,102816082477195),(1089,14430003350),(1090,105565331505215),(1091,864791193610469439),(1092,968374534997680271),(1093,113811198787734),(1094,1117025761380720704),(1095,1116998272918937664),(1096,1089988770453708864),(1097,1085473625686343855),(1098,1139547611231699122),(1099,136352327803005),(1100,9298028305192797995054),(1101,1139547611231748312),(1102,16644571265),(1103,136351656714294),(1104,1523835),(1105,1089997560506671187),(1106,1134992872366907451),(1107,4612217506411644985406),(1108,8486340029205837258813),(1109,8929061886975671803965),(1110,9297942725251046023214),(1111,1134992875118403645),(1112,7932924192900087103622),(1113,136354877939814),(1114,16309330130),(1115,62128715923473),(1116,972895731307430035),(1117,133055269232743),(1118,16644964481),(1119,869297544702107818),(1120,16711983288),(1121,35667554911710304667295782),(1122,842274297670213779),(1123,1117010367009726510),(1124,4612231017208446648345),(1125,544971293200973880),(1126,531473140380385302),(1127,36876480528639309231087642),(1128,864793943195304000),(1129,102265051635847),(1130,1035927975893524519),(1131,4612109407376003186762),(1132,864791195757953087),(1133,36876591452328370553446455),(1134,6604483882421530288226),(1135,9187577545776375971992),(1136,102816753819802),(1137,38690238463185095320100893),(1138,3947882487389488463886),(1139,36876185380734129878220847),(1140,842258352066740240),(1141,797171222059466766),(1142,1116998267818156087),(1143,563012083009683516),(1144,9039481125597648617532),(1145,824243403734728790),(1146,851250702679785528),(1147,1116976274834137143),(1148,4501523526773063106602),(1149,623980117333645621125616820380),(1150,5111763965556690314089785361506460),(1151,76171218835662161023672476),(1152,9150422825756194070571),(1153,752135225852944426),(1154,38690238463189493366611997),(1155,3800308532600855977998),(1156,4722911454162846146608),(1157,35667111987164711735410735),(1158,4722659250934244638749),(1159,35667554709024130099240998),(1160,4169243409676597772305),(1161,1117027414004408500),(1162,139104060407989),(1163,35667554911710303526248495),(1164,869298094457880745),(1165,62128581705745),(1166,6604465837232668205094),(1167,851250702679785520),(1168,932350686452187279),(1169,873799495061913738),(1170,8486470663288824971407),(1171,131955220422673),(1172,63775338472162517446254671),(1173,113809252540462),(1174,1139544860908855483),(1175,51683221241921),(1176,38690090871215907775381529),(1177,1080943079768596527),(1178,3947882487389555646502),(1179,9150449786876590481433),(1180,118210855911559),(1181,75264524664623017160548528),(1182,7084252354570109820987),(1183,38690090871222506590363704),(1184,118211594215559),(1185,8412710712439907877058),(1186,936862535503896711),(1187,7084401006900703273116),(1188,968389382498336903),(1189,569510451012139955425099907114),(1190,9150449853405299318936),(1191,7084387452663326171179),(1192,9298280542513911234761),(1193,7084401006900636123292),(1194,5111736730875826035725387250909340),(1195,95663753117725),(1196,7084382990303103352984),(1197,75264635363109006095352008),(1198,1035947225669755014),(1199,1035929630799093894),(1200,8486326530506415587462),(1201,601702334265841999153923293240),(1202,134156726853683),(1203,1094477526070509718),(1204,1094477526070542490),(1205,869297544030929050),(1206,9039481125597648486460),(1207,139104060407869),(1208,139104060383445),(1209,963856087936098331),(1210,70374650413135),(1211,16913006721),(1212,133605831188693),(1213,67624327675960),(1214,1040450275608019079),(1215,1139544862318100653),(1216,1121530462063894697),(1217,136905573990569),(1218,118211594494102),(1219,73450730012249808406995078),(1220,131949650640955),(1221,131949650641003),(1222,8154384215269987958920),(1223,1094498968359362743),(1224,828762948898046099),(1225,563016481593081918),(1226,70377133531224),(1227,4501537040869876047934),(1228,8375384821547146109007),(1229,109413823348873),(1230,4501487493027436552234),(1231,134702725243050),(1232,1139544858761240749),(1233,1040449725517127830),(1234,38690090871215907842564121),(1235,1099011914909311159),(1236,8486331036855090684078),(1237,5571448186699267104838),(1238,423381800648318990),(1239,576512435457556509),(1240,576512435256156233),(1241,576527279065890841),(1242,76471531802160004332847150),(1243,48383813738513),(1244,6420115526371915718702),(1245,1035925232752582790),(1246,35667112131297494145032214),(1247,576529478089113629),(1248,7084252356221390749760),(1249,549489738181656602),(1250,4612217505312133333051),(1251,4722929494951781965841),(1252,544997684231815238),(1253,113809789468811),(1254,576529477887787088),(1255,4722929497700561543230),(1256,1121530463808585897),(1257,4706014259679983407852216439144582),(1258,4722915978655342190654),(1259,95669055742107),(1260,118761685926023),(1261,1085473625686343849),(1262,69521204589670402503540930),(1263,623996742240588306150480822446),(1264,8486331036855090659496),(1265,869297544769175725),(1266,9039454100151123722290),(1267,576522881019379791),(1268,75264598406563314047271062),(1269,549489738181656650),(1270,869295345343209638),(1271,64986662719836433367130265),(1272,950360688727310483),(1273,1121529913046130869),(1274,1121530463808970968),(1275,563017029738184778),(1276,576512435524591633),(1277,1121502422369616022),(1278,1139547611231781084),(1279,73450729886136926427529384),(1280,1080992019110232231),(1281,5111783787408652626005323712725159),(1282,3948013104425213616154),(1283,74961333870937287085834423),(1284,1135039060446134318),(1285,9298276039463033012434),(1286,4722929494951782473745),(1287,119305602318428),(1288,508963388580814922),(1289,3468402267055859392541),(1290,102266258841655),(1291,1094473127419191359),(1292,102264984510599),(1293,968369587530244159),(1294,1080992019110232241),(1295,106115221553213),(1296,6604483851631446155306),(1297,1049444828667314345),(1298,1040450275608510671),(1299,4612217505313006010430),(1300,62266099870727869073277062),(1301,544971293200973849),(1302,65289927052778482837356623),(1303,35737819283481),(1304,1121530462130938039),(1305,4722915973707069898807),(1306,1035943925054292115),(1307,8965959893570152513674),(1308,842270998531358858),(1309,116011027513491),(1310,4722915978655341985847),(1311,68723839295536),(1312,36876185524866361928048666),(1313,7584055375),(1314,133605831123122),(1315,1135041812513890484),(1316,1139544862251253964),(1317,103366643826845),(1318,124806851911818),(1319,604188189753284975027613818954),(1320,14564352151),(1321,95669055742095),(1322,810743601982406702),(1323,133602609111123),(1324,133603012305043),(1325,1139540462862344379),(1326,4722897966455855759419),(1327,1094492920239800467),(1328,36876591452328371157786674),(1329,73146948904731627220058258),(1330,3468402267056396263453),(1331,4722897970853902508094),(1332,9335174029561080512725),(1333,824254399454986286),(1334,1139544860908806301),(1335,9039931532844889342146),(1336,4501523527323087593546),(1337,4722884455656973852734),(1338,833236304170303536),(1339,102816485294234),(1340,3948026620171965292614),(1341,76171514204269013099806900),(1342,1139544862049927341),(1343,1121523863249158325),(1344,576522881019379729),(1345,118761685434451),(1346,4722659250934244573213),(1347,8929260076152112210094),(1348,9335169527061703000269),(1349,1080963977804906559),(1350,118211594018951),(1351,118761685926071),(1352,423388948413931537),(1353,9187564044322335940742),(1354,36876480735830733566468175),(1355,4381532825482060410886609703657546),(1356,1089989871509602502),(1357,846779544618852499),(1358,1139544311555875029),(1359,972895730301067417),(1360,8929061902373466046630),(1361,576522881019347023),(1362,1139544311555596466),(1363,1139516821147566234),(1364,1089975025887764626),(1365,8929066404873044705419),(1366,544997684231462937),(1367,828762947153215635),(1368,6936818042713524256939),(1369,1094477526137757862),(1370,1103484725191131290),(1371,1121523315305160857),(1372,481935193277063182),(1373,68725785624605),(1374,833236304170303548),(1375,127008090284167),(1376,118761685827719),(1377,121509726724252),(1378,972895730502123655),(1379,1121502422705299632),(1380,1139544862318362829),(1381,8929061901822569136274),(1382,1089998115900416135),(1383,1121523315238314134),(1384,9187505488733838868674),(1385,1040450275608289415),(1386,76171514204260216671240372),(1387,616564265785070719723181252782),(1388,1139547610493149365),(1389,1139547609687875765),(1390,8929070911221921120426),(1391,842273746773524627),(1392,1135041812513849533),(1393,1121523865061089449),(1394,1121523315305275561),(1395,1121523865061040297),(1396,1121530463137489065),(1397,4722929499901060939805),(1398,100067235807295),(1399,116009685147786),(1400,14831779903),(1401,963865983741968409),(1402,118207835914375),(1403,972895730904776839),(1404,100063813263414),(1405,68725584363585),(1406,423388398658002973),(1407,846779546028163211),(1408,563001636373930013),(1409,6715317473095985897526),(1410,963883580156223566),(1411,9150404751430072582169),(1412,963870387493060671),(1413,1139547611231781052),(1414,576512435457490973),(1415,544997683627237393),(1416,96217066496016),(1417,70374583304217),(1418,4722875425365827223599),(1419,1094478076094660755),(1420,463918595676954641),(1421,102816753819818),(1422,549489187821428762),(1423,133605831155925),(1424,1139513521471725722),(1425,475425498824765621633513734207),(1426,119311374639250),(1427,1139544860908757171),(1428,70374650404881),(1429,1094478076094881962),(1430,842273196279382070),(1431,1121529913046163637),(1432,6936818042713322913947),(1433,103366643761299),(1434,36876185524866912287842330),(1435,486447590205251631),(1436,9335174031210079281335),(1437,1103514961828012178),(1438,7969961822627082592394),(1439,4501487493026295537711),(1440,4722659250934311739417),(1441,9298023808193931911324),(1442,6899906535768877908119),(1443,8929192521607073153170),(1444,8929192519404828639367),(1445,873796744135131270),(1446,8966135548799832473746),(1447,4353949574183386660902),(1448,9187311815255613735056),(1449,9335151509362712346780),(1450,8486470663288824971398),(1451,3800452665383265624078),(1452,563012080190840849),(1453,927820695659544639),(1454,1040432681274695830),(1455,118207634554970),(1456,968391031765778567),(1457,5608490317826732245016),(1458,7584022607),(1459,131949784858712),(1460,599232499111764944048062873734),(1461,105561505595456),(1462,1099011914909556950),(1463,3948013102774872055822),(1464,1121530463204548777),(1465,117659958960218),(1466,64986847187276621310918807),(1467,8929021365024385925136),(1468,8929034874177625145458),(1469,8412584591307564245127),(1470,564559297937638673671957897362),(1471,968389380350853254),(1472,8412526040113757700186),(1473,510089935692546072168654520454),(1474,102266795933759),(1475,1089987120784113843),(1476,58035339121902539174838335),(1477,50582836994065),(1478,1103483076057931942),(1479,100061799694365),(1480,4501523518525920698394),(1481,837768498281513018),(1482,3948013102774872154138),(1483,100067302817846),(1484,133055739748507),(1485,4353827965996922167366),(1486,4722929499349828476953),(1487,864790096045736000),(1488,37783396492999085888364600),(1489,101717040807999),(1490,864787345521631296),(1491,8486466149785069477952),(1492,4612231017208446681117),(1493,833262149740863630),(1494,864749957629435968),(1495,36876480731324934110437418),(1496,118211594363033),(1497,134704335896755),(1498,138548934844507),(1499,124806852042887),(1500,136904567341208),(1501,819750799357239312),(1502,32342566113845914739662862),(1503,16912711773),(1504,4243161012352271491098),(1505,76473487157030168680571050),(1506,121510397894802),(1507,9003105604190109843602),(1508,72542412063810286508318783),(1509,130305819533484),(1510,1139544858761191562),(1511,132502695272586),(1512,1139527816330961034),(1513,62128313065489),(1514,74962256289185971424395310),(1515,58639839069350577686372486),(1516,7084346957657390940312),(1517,1099011912761753775),(1518,1134992876595036248),(1519,9298248963432396005392),(1520,544999332492337208),(1521,8486321992267675230262),(1522,9150422815862736543802),(1523,1116978479696125980),(1524,136349643128921),(1525,842274847292006575),(1526,1139544862250991788),(1527,837755298839748666),(1528,6862891439434994139274),(1529,74962256289192568494178360),(1530,968389382498336911),(1531,4722929484505414869009),(1532,1139513522210095274),(1533,1035933479626129471),(1534,118209245298823),(1535,7084369478404239851583),(1536,445712520104100278015999426576),(1537,50033685159965),(1538,846779546028163215),(1539,864791194482761756),(1540,6752183951195412414550),(1541,105565330948159),(1542,963875885588070463),(1543,968374537145409671),(1544,105565330817087),(1545,1135012671428460607),(1546,864791193677455376),(1547,842270998598467727),(1548,1139513522008596634),(1549,66526628012057),(1550,1022384192871030826),(1551,1099011912359174291),(1552,563016478102888473),(1553,788223404620783751),(1554,76473265980763713637466300),(1555,9187577558973266985127),(1556,959381633421082768),(1557,1139516821147680944),(1558,1139547610761617589),(1559,549504032034005054),(1560,6174736449),(1561,9335174003719671251113),(1562,35738289143864),(1563,36876591447815424607707186),(1564,1121530463204679849),(1565,599232500218713724553526886600),(1566,1139544860908757149),(1567,9187505488733570433170),(1568,131957033476281),(1569,139104060145757),(1570,16913465473),(1571,1121502422369714342),(1572,128106997809320),(1573,9150422813659485626426),(1574,32342566113845914806902847),(1575,1080977172481056822),(1576,136353804386393),(1577,7969961814929763066010),(1578,423388398255300637),(1579,70428415467721786926940354),(1580,83569997979735),(1581,1089954680358510679),(1582,517963990832963606),(1583,133606099534002),(1584,50033685176349),(1585,623997044361362729972153049255),(1586,549504033309311038),(1587,4612235521359776063548),(1588,4501415429385480650778),(1589,70374918938704),(1590,481939042305916970),(1591,563017031415726109),(1592,292760367212609550),(1593,66526762434640),(1594,62126769504303),(1595,70374918938712),(1596,549504033309188158),(1597,4722897966455654572094),(1598,4722884455657577889854),(1599,131957301805227),(1600,74960522101592658407694488),(1601,13691871387),(1602,73146875099735434166681735),(1603,4612235521359776063517),(1604,34760011924705550405165085),(1605,4501523517975896219677),(1606,74960522106096258035064984),(1607,68725382832157),(1608,1139516820946329776),(1609,1139516820879220912),(1610,1135020365459718225),(1611,927827294809628700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577461,get4 s2577461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264264cc27f0645 0x14e43994991818e 0x20e08880830e5e 0xaac64dc51f0ffd) (w 0x327e11e826a993b 0x328608e89b70c89 0x328e34b8abb0f19 0x5ca652c0a3045d)) (q (w 0x2e6a653c22f000a 0xd343db4ca9869a 0x43c1364cab8ef6 0x1b7c0238ca0995b) (w 0x147c64ecc9d0a3a 0xd9c21b4ca18616 0x32c6012826c995f 0x2bae2f285df15d5))) (q (q (w 0x153a659c169184d 0x8941374cb5814a 0x9046524cb7818e 0x32b2652c11104d6) (w 0x32b6184828903a6 0x1bb465cc11d003d 0x11c18585eb195a 0x1b8c23a8c88995b)) (q (w 0xc2c34486ef0dc2 0x340a681309913 0x148c0ae8c6305e2 0x33406880c71912) (w 0x12ac1558aa1194a 0x45c2c283090512 0x249c32d4c638496 0x17ac2ef84a116b6)))) (q (q (q (w 0x1564504852516b7 0x32b4023830b18c6 0x2c7c22c4c63823a 0x9b40a180d11542) (w 0x148c30c8cb309e6 0x1bb2644c59f06fe 0x318c5188c89003e 0xaac2f5811b023a)) (q (w 0xc2414480470616 0x318e1848ca1158e 0x89405180830e7d 0x32cc1364083974a) (w 0x25d61e389749913 0x328439e80470bbe 0xc0c631830b10a2 0xc2c5d6885098c7))) (q (q (w 0x151a5d6c3030e76 0x31a439f83e90c4e 0x179407387330a72 0x1ce430c8741008e) (w 0x214415587ff0a46 0x2eb65d683030616 0x11c2f585e91355 0x1ffc2918739069a)) (q (w 0xc0c18588510556 0x74c041826e9357 0x11c5d689ab0222 0x1ffc29187390612) (w 0x1cca041c3030556 0x2dfc07383e91482 0x9b40e981670222 0x20c398817101a2))))) (q (q (q (q (w 0x17ac2f288510e76 0xaac3ff83090616 0x3284181873d0606 0x31c099408398c6) (w 0x17a42ef88268613 0x21460238bd2904f 0x26da4d5c9b70cbd 0x17a44de4bad808e)) (q (w 0x11c5ad49bd8bd6 0x20c08e85251942 0x26464c8801096b7 0x20c02385eb1971) (w 0xc2c5ad8ca10dda 0x2d6e26c85488107 0x32725e9c4e70b3d 0x4741004c638616))) (q (q (w 0x191264ec143028e 0x318c37681f710a2 0xc2c04183030db2 0x29540f8801e90a3) (w 0x1bb402385eb10a2 0xc0c36c8c63193a 0x4c2185c30b0106 0x2702428c92302ce)) (q (w 0x11c2f585df022a 0x2706181864b0606 0x45c32089af0ca5 0x7b402385eb0bbe) (w 0xf3c4e0830b0106 0x26be1f58c68808f 0x27062cf824104d5 0x1c00680110c55)))) (q (q (q (w 0x23bc39d4c638f56 0x2abe0638aae98d3 0x220a650c10b04d9 0x32b60048839109a) (w 0x2332023c0471019 0x5c4135480d8696 0x14945d687749973 0xc0c39e81ed0cb6)) (q (w 0xc2c28f80470106 0x20e2248be0808f 0xea181c40d0869 0x10f4647430b8706) (w 0xbf60f982fc975b 0x51c45f89d70585 0x7e448c49d785ba 0x32ee062826a9233))) (q (q (w 0x2ea63448ba90de5 0x270a65ec2231039 0x33061f48cbf81ce 0x18e2661c50d0ba9) (w 0x25fa662c56d02c6 0x26f2663c50d0ace 0x5fc5594cc98882 0x154c3d64ccb93fe)) (q (w 0x2de2666c7ab0f4e 0x4431588470aa6 0x33366668007001a 0x17627c805d0371) (w 0x13e60ea825f0581 0x1c0068011026d 0x8643f04ccf896e 0x334e008813099a3)))))) (q (q (q (q (q (w 0x278a66ac14d001a 0x10342b54cd783ca 0x336e253854099b3 0x33763e285530f81) (w 0x337e35284770f31 0xb7445f81c70645 0x17a42f28a60917f 0xa640f4832299c3)) (q (w 0x17ac2f4842899c7 0x339e23988ee99cb 0x2a02674c47d1485 0x23ba2f5c5eb0bbe) (w 0xb9c6684ceb85ae 0xb02676c2c7058a 0x3cc15f4cef8446 0x33ce21f8c8e99e3))) (q (q (w 0x88c559802b04d5 0x584668826a99eb 0x314424e402b8056 0x159e2b385d099ef) (w 0x33e63018b990ba5 0x10e444183751285 0x179427e4943886a 0x110462e44fd8a0a)) (q (w 0x159c305856899f7 0x33f6123860b97da 0x33fe2b184110b41 0x1692658c0271961) (w 0x15aa1bec37d06f6 0x9aa2b5c2230432 0x340611082bf013a 0x159a2e1c5530b85)))) (q (q (q (w 0x9aa681c60b0366 0x5a41344d058196 0x9b40b18cd09a0f 0xadc1914d0984d6) (w 0x343610c860a9a17 0x295e2338a570b89 0x13bc687ca7b0c49 0x61a680009a23)) (q (w 0x1692689c43d0939 0x13ac68ac59f148e 0x3445ae4d178532 0x30e41498cce9a33) (w 0xa346674c398b3e 0xb941614d1b8506 0x2ad655a89a69a3b 0x2d8a68fc29f0b41))) (q (q (w 0x19925b1c41d019e 0x1992690c0c7019a 0x1c33c800d0022 0x28ec2a546798cf2) (w 0x3400386309a47 0x2cca692c79f0022 0x1c0994d278336 0x6040a68d298022)) (q (w 0x34ae137826b0486 0xa241428ccf0ad9 0x3400386b69a5b 0x1bf2697c76f0022) (w 0xaca698c77102ae 0x11c36b4d33808e 0x34422c4d358036 0x34e65b480db1a6f))))) (q (q (q (q (w 0x2cda69dc0471025 0x2a4400a4d3d894e 0x4400680071a5e 0x11b42b2843b0206) (w 0x1754255859f0b4a 0x7cc299851d0a5e 0x16144ed832303fa 0x29544738d2493b7)) (q (w 0x84c2da80470a3e 0x239e02388e69523 0xb8c5c982c91521 0x333c3f0889516f2) (w 0xbc42c284ab0022 0x1172548c9db05da 0x1c0988a9104d2 0x12ac00687e10022))) (q (q (w 0xbb4178814d0b0a 0x32940bb4a9193b6 0x116401b80c90322 0x14e43904037800a) (w 0x21408d8036994b 0x147c1be834907b6 0x158c28d853506a2 0x167c2d285cb0ab2)) (q (w 0xb8c00280130016 0x7e44ed84ef028a 0x15642cf40379522 0x16e40cb84fe86a3) (w 0x1a3424d871c89ff 0x43c5aa4d3f8206 0x10e26a0c00300a6 0x350409d80cf1272)))) (q (q (q (w 0xc5aa4d418802 0xaca6a1c40101f6 0xc3437a4d458b72 0x16d44674d47808e) (w 0x35040858d42919f 0xf8422c83390752 0xdf41ce85a50346 0x158c28d85350a3e)) (q (w 0x46c28e859f0b96 0x276c17982f105c6 0x13bc1a8803703f2 0xf6c1a441a39522) (w 0x172c2b1853506fa 0x13bc0fc814513b6 0x2744548439d9522 0x169421d849a93a3))) (q (q (w 0x3c1e086bf0c52 0x172c1ce85350012 0xbcc08181a313a2 0x13bc01b81f913b6) (w 0x147c52a40379522 0xa64149850d0347 0xb8c160439d806e 0x185c69e8b930937)) (q (w 0x1874099839d0a36 0x440038d25112a 0x333c0a6800d0fc2 0xa4c25d85030a1a) (w 0x243a1cec0370532 0x243e186857f02ae 0x22545bc849b1726 0x9c409a81330c2e))))))) (q (q (q (q (q (q (w 0x534667828908ba 0x274601b82930532 0x145444a890f16f1 0x117413882ab13b7) (w 0xa4c14c8ccf0512 0xb8c2e84a91806e 0x1e74548871f1a83 0xa4c4e88007097a)) (q (w 0x27461ce80370532 0x1e746a089db1725 0x9c44e8800d097a 0x333c144845d073a) (w 0x274601b82930532 0xd1c1a282f316a5 0xe744e88011097a 0x276e01b82930532))) (q (q (w 0x276c585890f0f4d 0x12f43ce8d411726 0xe7413889d10022 0xa2414c829308ba) (w 0xa4c0d1851b006e 0x31720d1c0370532 0x2746059845d887e 0xe942b181170909)) (q (w 0xbc42e885970a6a 0xe740d181f3006e 0x276e0338776806f 0x2a462da85b10e45) (w 0x9625a9c57f0f65 0x1c226a1c2130af6 0x17526a4c6f5032e 0xe740d182f1006e)))) (q (q (q (w 0x68e2fc849e806f 0xe7631484750d7d 0x1a8c34f8d3d0d39 0x4400386169a97) (w 0x17b26a6c79d001a 0x445bc4d4f8bf2 0x1c3c0ab87b496f3 0x26ce4d9867c9aa3)) (q (w 0x192438c83c91a7d 0x271602389c49a7f 0x10d2158c0470561 0x15444b24d539696) (w 0x163e2c7863b098e 0x2a924b2c2090c75 0x13ac1b94d55843e 0x356606388509aaf))) (q (q (w 0x1e226adc0470bd9 0x16726aec57b0b02 0x1cf26afc4bd0972 0x7fa3e6c9330f9a) (w 0xcec50541ff830e 0x33ba505c3330662 0x152a6b0c2df033e 0x18640d24d638446)) (q (w 0x25360a3894c9acb 0x1df26b3c5bb08d1 0x7ac35d4d698b66 0x11144d84d6b83ce) (w 0x26c6060826c888b 0x6fc0e0801902b5 0x56e302860f0033 0x9a2307c27118e9))))) (q (q (q (q (w 0x162418a4d6d99a2 0x16242f085c48b13 0xf3602083cc8b13 0xc526b7c0411299) (w 0x35c616885f5008e 0x35ce2fa85af1ab5 0x319a6bac38b09f5 0x39c4454d7788e6)) (q (w 0x153c52283fc9af3 0x2fde5fb86969af7 0x1e1a6bec3c90ca1 0x40c4e34d7f8a3e) (w 0x157414985a09b03 0x361608b86969b07 0x3602506c5f11419 0xb4c1584d818be2))) (q (q (w 0x1a5c6c08d7e9b0f 0x362608e81170ca2 0x362e28f8b590f0d 0x363639881190ca2) (w 0x19d46c7c2731869 0xb4437f80471b1a 0x36266c4871b0e62 0x363617a82f70d75)) (q (w 0xc5a6c8c5bb0ef9 0x102c2424d938c02 0x365e1e381a29b2b 0x254a542c6011509) (w 0x15645ed4953836e 0x233e02388ce9b33 0x254e6cc895313f9 0x35fa6ccc5590ba5)))) (q (q (q (w 0x15fc52e4d9b8bfe 0x14943c1884b0f0a 0x1bfc38d80470a46 0x22da425c7311b36) (w 0x2c343be4a5d98a2 0x46c52e86509b37 0x147c3c38103023a 0x2a043284a5d9096)) (q (w 0x19441e78d9a9503 0x17f41798697023a 0x356a6cdc0370f0e 0x1e1c6ae8d9d8bfa) (w 0x36643c485b5006e 0x297437f81031b36 0x1c6c6c4878d1096 0x367e17886ba9b37))) (q (q (w 0x40c2fe811d1501 0x366c23680370f0e 0x36243c6884b14ba 0x29760238a3c9097) (w 0xaba540c1df147d 0x1e1a12ac1bf04aa 0x366e3c18d898a36 0x13fa12ac04704a9)) (q (w 0x35cc3c644ff8716 0x132c1b784b09b43 0x15fc6b9436f898e 0x140c59b44b18f06) (w 0xb442d782549ae7 0x9540ef8d9a84ab 0x12fc6d08785032e 0x1bfc38d81030962)))))) (q (q (q (q (q (w 0x1cc43c6884b0dc2 0x366e02382ae8963 0x45c4b94da18426 0x368e258871b12e7) (w 0x45c34b863d0f09 0x212c370871b1b46 0x233a258c4b10f1a 0x239a4b9c78912e6)) (q (w 0x22546d1c7850412 0x167c27084c7094a 0x1bfc2bf81570ab2 0x18040818a5c898f) (w 0x1cc438d8d910dfe 0x82c075877c94bb 0x7640de82af0566 0x1ae43bf87490626))) (q (q (w 0x554300871b008e 0x212c37086ff02a2 0x6fc0ef8d8881d7 0x1e0c0238785032e) (w 0x944473878482a3 0x1b840a886ff01d6 0x29746c8871b1096 0x356a075c7310e36)) (q (w 0x1c6c30081518206 0x1c6c6c8880f0e62 0x129459b878482ab 0x3664281847f1032) (w 0x17b20dec5591616 0x11c0de820b9aba 0x1a5c16486010206 0x3ac0aa8d91059e)))) (q (q (q (w 0x1b8437f871b0e62 0x1942075c4b11096 0xbb46cf4155823a 0x40c6ad871a837b) (w 0x9463c585f9101e 0x2252189c71b1b22 0x9c412b82090c72 0x15fc0ab84bf098e)) (q (w 0x1bfc4b980470dfe 0x25ce2758c38898f 0x2c2a0dec2f1037a 0x6f625281bd1ae6) (w 0x1e142ac8783112a 0x6f62ac81bc94bb 0xcfc1a1897909c9 0x1b846d1871a9873))) (q (q (w 0x3ac2638a5d1096 0x1c6c42586e10962 0x1c6c023820b0626 0x1e1c2fe81030dfe) (w 0x3ac2588313006e 0x1e2a105c71b1b22 0x8a2189c0471a9e 0x151c0a384c7814e)) (q (w 0x1e1a52ec517112a 0x15fc189803718ca 0x12c437f871b008e 0x2972189c0eb0206) (w 0x36643c283ab037a 0x1b8438d85591616 0xdc10582c91096 0x1e0c12880eb0962))))) (q (q (q (q (w 0x367438d41bd8626 0x94401b87870206 0x3572075c0eb0962 0x364437f80eb037a) (w 0x12b426f40eb8e36 0x82e16488ce837b 0x356a128c38b1acd 0xa3435d43138c02)) (q (w 0xcd430444b18506 0xf6e1ed83dc8c13 0x4b21e9c3d30f0d 0x11c15982af0122) (w 0x28fc0ed81d9062a 0x147c3708785032e 0x180412780470efe 0x1c6c3c682d10b5e))) (q (q (w 0x1b82048c0eb0a6e 0x454651412d9502 0x362c3b58651078e 0x1c6c3c681030a4a) (w 0x1e3409680910f0e 0x24604887870e36 0xb52096c2d50f05 0xace30082af808e)) (q (w 0x40c02385230259 0x1e0a096c7890c02 0x40c3c3851b0566 0x4b43708a810f12) (w 0x1cc4048878d0e36 0x309c1208a028123 0xace45d85ec825b 0x20e21eec56f0f11)))) (q (q (q (w 0x11c1ea484b816e 0x1c6c2dc860114bb 0xd441bf8a1c98cb 0xdfc1aa4a1d8c0e) (w 0x328e30383511b32 0x168216ac2d50f11 0x2b642b284f306fe 0x353e10e8aa495b3)) (q (w 0x2972284c62f0a11 0x12c2317c6010206 0x1e042ac8ca312fe 0x1a5c1598d5d8e96) (w 0x11c41f82c9059e 0xace38d85b901d6 0x206216ac04705a9 0x18e416a85591872))) (q (q (w 0x30e63a587810f06 0x1692481c9031541 0x115e14784e908ae 0x35ce370852318c9) (w 0x31941e9c51b07a5 0x3196300871b1ae6 0x19c33a811f0ca1 0x11c18c881304f6)) (q (w 0x16e431748138e36 0x77c409462f8e36 0x146c29087870ed6 0xb3c34b8d730c5e) (w 0x180438d878b18ca 0x2d92317c1030f0a 0x2a8430388138876 0x363417a828d02ba)))))))) (q (q (q (q (q (q (q (w 0xc4a632c78701d6 0x40c38d87850b72 0x11b452143138e62 0xc4c45d89531ae7) (w 0x1dac3c1874b18ca 0x24431785230a4a 0xc4e28f87870e62 0x1e0c38d860105a9)) (q (w 0xb546b98d9885ab 0x14943c3876b0626 0x18bc081851f0a46 0x225216ac7310122) (w 0xc4e16480471442 0x4a414b862d06dd 0x239c1c78215041e 0x1e2445d84a711f2))) (q (q (w 0x1e1c28e876b0626 0x20fc0ef81db03b2 0x1dfc3a487830c72 0x16142dc86010d72) (w 0xb5437081970c5e 0x1cc404887850e36 0x180416483d30592 0x1cc438d82d50dc2)) (q (w 0x8561c5877c8253 0x3ac6ae878911f2 0xa5e38d81970b72 0x25fc29584b106a1) (w 0x2cda189c5591616 0x239c1c4820f0a12 0xc4c3c484a711f2 0x76414b8697059e)))) (q (q (q (w 0x1474159876b03b6 0x1dfc3c18c390a52 0x16e42de80eb0d72 0x7663c2871b032e) (w 0x77c2e985651205 0x9c434b8ca31ae6 0x77c18b87f5059e 0x146c29087870ed6)) (q (w 0x1b840cb812903b2 0x1e043c2862f05aa 0x3ac38d80470e96 0x24439886010206) (w 0x8f412182688123 0x7660ae8aa08253 0x31c20edc50309fd 0x9d418a420f80ce))) (q (q (w 0x16ac2d68792852f 0xb565b587428567 0x1f1a189c5a90f2d 0x1c021b7c5730af2) (w 0x77448443898c9a 0xf4e0cd8cd0871f 0x33b2258c0b118b9 0x6b418044ff81ea)) (q (w 0x295a295c2c3058e 0x10ec1c4462d8b5a 0xc4e2d683128713 0x1ee2317c2d70d29) (w 0x2efc24f46b99486 0x10ec4f285a08eff 0x1f242d9879a91f3 0x193c1e3865a9207))))) (q (q (q (q (w 0xc4c4814927924e 0xf3c21e87c28627 0x17aa481c49f093a 0x16ac388495388fa) (w 0x288620b856a93cb 0x295e2c0857d0e0d 0x11cc59bc3c90ed9 0x2c125b5c49d0942)) (q (w 0x30e624f849d0792 0x167c208837f08b1 0x11642d24c658b42 0x23dc583866899db) (w 0x23dc49b866c960f 0x19b4183866691ef 0x5340068d28926f 0x357625d85d09a53))) (q (q (w 0x1eea6c4c5591031 0x17526c5c5b30b6e 0x36361aa83490a16 0x36760fa81fb0fc1) (w 0x1a7c63bc47518ed 0x368e13a87f49b3f 0x16c45bcc7a716f1 0x369e49384a09b4b)) (q (w 0x36a63b685b70ee5 0x83a6d5c46d141d 0xba4661420f83ba 0x197c13a86469b5b) (w 0x36be18b831503ba 0x1f024b7c46d12dd 0x4c41344db18b62 0x192a6d9c007001a)))) (q (q (q (w 0x215a6dac72f00ce 0x16c43cf4db7890a 0x1aac18386b29b73 0x31ae2398c6a9b77) (w 0x36f63e284730f29 0x36fe33084730ca5 0x370635082d70f89 0x1c426e1c6010e61)) (q (w 0xac26e2c647011e 0xbdc6614dc78412 0x330e2bc86a285ef 0x37263b680e90d29) (w 0x2a826e5c5af0f35 0x31843b64dcd82c6 0x9c41364dcf8d2a 0x37460e18319029e))) (q (q (w 0x374e34585750d49 0x6fa6eac4e70b49 0x64c6384dd782f6 0x37660b18ab298e3) (w 0x35ea2dfc5bf1195 0x11d43514ddb826e 0x16c43cb4ddd8f2e 0x27826c5cd8b0f26)) (q (w 0xc4c2f64ddf99a2 0xc543fa8dc09bc3 0x346688d1c8feb 0x378e12087e09b83) (w 0x2a826f2c2c90371 0x1f846d94de7830a 0x372e2dd8dca9b67 0xd9a480c9010f79)))))) (q (q (q (q (q (w 0x87465d4de98006 0x17ec6d142818502 0x37ae18385ec9b47 0x1e2a6f6cc7b0e11) (w 0x4da1b7c36f07ba 0x17021eec63902da 0x16ac3dc4def8a0a 0x16dc3df4df18f8a)) (q (w 0x1ee2159c2b30f36 0x2be4380498b9316 0x1dcc282877495f3 0x37d61838d929be7) (w 0x1bfa42dc85b0f19 0x37de52b87830afe 0x18a26fcc4751485 0x37ee00680070022))) (q (q (w 0xa7614e84eb0b3d 0x1eca6fec1191059 0x22ee45d87830af2 0xc5a661ccc30d2d) (w 0x3e40984317860e 0x1c008861e9bff 0x60c0104e01801a 0x152405385148043)) (q (w 0x15745e94e038a8e 0x36ce4c88db28abb 0x336a702c4ef06a1 0x22142f64e078af2) (w 0xb86170868e9c13 0x1f82705c5b70e65 0x223c2f64e0d85d2 0x38462d987329c1f)))) (q (q (q (w 0x17b2709cc5d0e65 0x129c61b4e158ffe 0x385e23a868e986f 0x175270cc06316dd) (w 0x6ac6944e1b890a 0x1c1a70fc1891c3b 0x1c32710c57b0aee 0x34925a9ce2116a6)) (q (w 0x1eea711cb930b72 0x2a4654887270b72 0x21b430581f90fc1 0xbc46634e2585c6) (w 0x19445fb878c9c4f 0x1ee401b87bc97ef 0x2c6432c4e298f7e 0x2c643244e2b8f5e))) (q (q (w 0x38ac2dc8e2d8e42 0x1c642dc87729c57 0xbc41768cce9c5f 0x1ca40cb87bc9c63) (w 0x1e642ba87009c67 0x1ca42dc87bc9c6b 0x51c1768bec9c6f 0x1ef42db87989c73)) (q (w 0x1ebc2db87909c77 0x38fe12585489c7b 0x39062fe85f30f89 0x390e37a85b90e11) (w 0x391639281970f71 0x36ca5fbcbf70ed5 0xfcc65d4db3829a 0x51c10043f3818a))))) (q (q (q (q (w 0x12243924e478286 0x39262bb87ae8913 0x392e3ba81e10c9d 0x1f22420cdcb1081) (w 0x1c9a6e5c5b50b5e 0x16a66e5872b0b52 0xfca6e5c5730ef1 0x6246154e4d867e)) (q (w 0x39460f983229c9f 0x394e33b85bb0cd5 0x395638585750f85 0x395e334857f0cf5) (w 0x38025c0c0111701 0xd343d84e018f46 0x19cc22487789cb3 0x2cd62db8b349cb7))) (q (q (w 0x1ca25c0c78f1701 0x112431f4e5d8892 0x127c72d83c90cbe 0xa0c2284e5f893a) (w 0x398e694849a9cc3 0x1f2a732c86d19a2 0x19aa733c6850892 0x11f43bd4e5d9cba)) (q (w 0x11cc64a4e698d2a 0x1a82735c4a1093a 0x36f2736c7c508fa 0x12746decdbf116e) (w 0x397c2398e669cdf 0x1a1421f878c9ce3 0x7c40fe8e009ce7 0x39ae7388e6a83fb)))) (q (q (q (w 0x5fc0c48ab31a1d 0x1e52738c2850286 0xf1c3ee4e759486 0x39de24e849f1cb6) (w 0x1daa73ccbbf19ed 0x15f43c84dcb9b96 0x15f43db4e7b8efa 0x10fc33d4e7d8f1a)) (q (w 0x1db403386529cff 0x264e4c98b789d03 0x3a0e3c385730f85 0x2a82742c0f10589) (w 0x1a1c3b84e878252 0x3a2633987790eea 0x1f82745ca430e79 0x146c43389e113e6))) (q (q (w 0x3a3e25587e09d1b 0x3122748c7e11129 0x3a4e1a8860706fe 0x181c58f84f108b1) (w 0x38c458f4e9586a2 0x31941bf8d9908b2 0x3a5e2ac83510c0e 0x3a663dc85b90e49)) (q (w 0x259a713c1471c4d 0x4bc3e04e9b804a 0x16e43d7412f8f2a 0xbc5aa4e9d8e42) (w 0x153a74fc26d0872 0x137421c4ea189b2 0x3a86750826889bb 0xcba751c4731485))))))) (q (q (q (q (q (q (w 0x9b41d881730006 0x10b461f8531090e 0x167c17781b5036e 0x7cc5d983231462) (w 0x230428d8e8d13c2 0x18920dac3f90512 0x9ac6238a5109a6 0x134c13642ef8512)) (q (w 0x2ecc518859f085a 0xa240da852705de 0x1e6c5f48b6a836b 0xbbe72f8e6b1b7e) (w 0xcbe13f87e11a59 0x167a298c4130a99 0x283432f4b6b9766 0x399c2248be90fba))) (q (q (w 0x15c43944d2d81ae 0xe0421b4dbf8e42 0x117a01dc03b1336 0x33144f6499b8686) (w 0x136431c4cc58286 0x259c1448cbd1cd7 0x4da746c22304d6 0x263a752c0cb01a6)) (q (w 0x264c6314ea794a2 0x15c43d949938da6 0x15dc3e34ea98ade 0x3ab62bb89c49d57) (w 0x3abe3bb83c90cb9 0x1efa758cea90bd9 0x1f0a759c72b032e 0x1f2c3e387b51d5a)))) (q (q (q (w 0x2a8c3bc4ead8e52 0x2b2c0178b689d6b 0x50c6e64eb7946a 0x230417e8dde9b9b) (w 0x117c59e4ddf8512 0xd041a38003005e 0x33440a686bb02e6 0x278442a826d0432)) (q (w 0x3aac3da4eb99bbe 0x8644eb4eab9d52 0x275c2698d0e93af 0x310426f4ebb8512) (w 0x67c604836112fa 0xb0c162822104be 0xcfc1bf8ad49d7b 0x278410c8d0f09e6))) (q (q (w 0x3aac2f64ad58512 0xa140a18d109d7f 0x3b062b787c29a23 0x15dc3d84ec38f82) (w 0x1dda763c7c11d8b 0x1e1a764c7710aee 0x1702765c77d1d46 0x10da2e0c50508e6)) (q (w 0xbc47284ecd86ba 0x36466c8871a9ca3 0x7cc29a88231849 0x1c4b04ecf8a1a) (w 0xbc47674ed18fc2 0x220c4338d4f1da2 0x21e628d803710f2 0x34ca767c2f30909))))) (q (q (q (q (w 0x1c6694ed3832e 0x151a669c00d029a 0x13341368ed594a2 0x15641a8860709a6) (w 0x26864d08bec9daf 0x3b562ac8ed50c0d 0x10d421c837508bd 0x3b6e2ac8c269db3)) (q (w 0xcf476ec3951289 0xd7c59e845f0fbe 0x141174edf8006 0x2a840c2817313c2) (w 0x3b8631285a10aca 0x15a2771cbef0e39 0x174a181c9130606 0x33422b4c3031286))) (q (q (w 0x30ac135826d02fe 0x3b42772c2e310da 0x18e476a4ee7850a 0x379e6f385349dd3) (w 0xd92775cd111bbd 0x802776c02d085e 0x16a42f64eef8366 0x3bce27386249de3)) (q (w 0x3bd6723824b158d 0x17b40e184c30771 0x280c55044c383c2 0xbc0b94ef79182) (w 0xfd40c183f29df3 0xfce062843504da 0x329e4f08ca71541 0x3bee32488e70cb1)))) (q (q (q (w 0x3bf639088e70f5d 0x2bba77fc4750f2d 0x20ac4eb8ea1001a 0x58c111826b0956) (w 0x13642b64ea19566 0x3c061118ab313ae 0x37ea726ce4d06cd 0xdf4612469b8d36)) (q (w 0x3c0e08b8e789bf7 0x3c163d7857d0f09 0x6d606881b51d3d 0x2fdc61c8b191cd1) (w 0x14740da8efd1df6 0x7cc56382c90412 0x255410e85851d1e 0x146c0dd8841022e))) (q (q (w 0x32c407d88f297ef 0x34413681730006 0xf5461cca59083a 0x146c08b81bb17ee) (w 0x50447e4bf79082 0x3bee21f89b691fb 0x14740da87190e36 0x11c32480470376)) (q (w 0x45c4aa821d11fa 0x306c39441b58376 0x1cac346847d036a 0x23f45fb80470cd6) (w 0x146c08b8955043a 0x2efc72f41b58376 0x1a34610872891fb 0x2fde023866b0e56)))))) (q (q (q (q (q (w 0x306e64a847d192d 0xc8c12085330b3d 0x255447f8ca7047a 0x3bc247fc1bb022e) (w 0x45c47f8bf71d56 0x369a0dac51b036a 0x2c3c39248ff8a42 0x2fde33586490e52)) (q (w 0x308633f843f0f0d 0x45c29089270efd 0xf3c350477f836a 0x23bc3ca4c958c82) (w 0x316662c87849de3 0x192434689c70e49 0x1e1a4e3c0470e56 0x1a5a77ec7b10afa))) (q (q (w 0x1c62783c69d0afa 0x3c2638d8e2d9c5a 0x3c2e335843f0e35 0x3252786c1bb0a4d) (w 0x1f12787c4a1137e 0x1ff678786610ffa 0x241624b89051929 0x3256331843f0d2d)) (q (w 0x1544482849f08fa 0x10ec7398f0b0b42 0x5ca482c8410ffa 0x309c5d9894911f6) (w 0x3c3448280d104da 0x45c4aa821d036a 0x1ff247dc77f0376 0x24443e2490598a2)))) (q (q (q (w 0x2fa2488c6611d66 0x2f9c21a83e918aa 0x24445fb8f0f0876 0x2414068826d029e) (w 0x271c08b81b511f6 0xc8a47dc1b5022e 0x3bdc4aa8e47047a 0x3bd42cf49119d7e)) (q (w 0x254c39249559a1e 0x11c39586490d1a 0x271c3bf8910938f 0x6d447d85a9022e) (w 0x248a0dac11d0376 0x6d23bfc80502da 0x31446d341b58236 0xa1c1448f0291f7))) (q (q (w 0x248e06881b51223 0x10e476c84db0a61 0x8941fc863504de 0xa241438e791162) (w 0x136e49181b5022e 0x18ac4238b9d0c51 0x5cc13782250cca 0xa1414481bb09b6)) (q (w 0x248c0da8287022e 0xa1c28e88fc89b7 0x14c608b81b50512 0xa1c144852105dd) (w 0x15c43de48fd836a 0x399c6c38be6973b 0x1f430980e71cde 0x2fcc48288410a4e))))) (q (q (q (q (w 0x23f40b9826f0412 0x6ec49184db0a62 0x45c142828904e2 0x2fc226dc1b5050e) (w 0xbbc00280030102 0xa2414384db019a 0xcba26dc117036a 0xa141448a0b027a)) (q (w 0x47426d432f895e 0x1c9c4648728895f 0x136e023866b0e56 0x9c426d88fd1d7d) (w 0xa1c14484af0b52 0x14d2257c11d036a 0xcf41be84db8a32 0x332c277883708b2))) (q (q (w 0xa246ef82fd188e 0x15b452280d1017a 0x146c4eb88671d1a 0x146c77545318446) (w 0x197c03387789193 0x24164ed865c91fb 0x19e46318ccd0105 0x248e07c89ca8cf3)) (q (w 0x14c408d88c919ed 0x45c2578bbf0376 0x10dc1ae82ee93b7 0x276c068849d0876) (w 0x46c4648117177e 0x2fc60dd84af0a62 0xc2a641c39f1905 0x34465c430b831e)))) (q (q (q (w 0x236646c88849973 0x2d8a3e6c1bb0f99 0x2f46904b63817e 0x7de0fb81fc9997) (w 0xad20fec11b1109 0x11c18742b5808e 0x32b60078cac861f 0x351211fc41d047d)) (q (w 0x12545ab4d0f808e 0x29e62498a7896af 0x389a62ac48b18a9 0x16dc4ce4d21806e) (w 0x270614189c09a8b 0x2ad268bc1431a2d 0x123c2224ab58432 0x122e2458a0c888b))) (q (q (w 0x3442247c3070fad 0x16bc47147d7806e 0x238e1218c9e8b5f 0x34aa506c147198d) (w 0x89c6914c9f835a 0x239e2dc88e6998f 0x241a1c7c307071d 0xc346d14907861a)) (q (w 0x12ce25985089a23 0x2422284c5f90b21 0x12344814591860a 0x240e2b88592891b) (w 0x280a691c5b11c0d 0x124c1dd4a039182 0x16262ed85889a57 0x2096c8c10259))))))))) (q (q (q (q (q (q (q (q (w 0x4c6564001892a 0x32b60238d42892b 0x2cd2222c5f90889 0x17ec1c744938926) (w 0x22fe13f88be871f 0x1642542c0471509 0x17a42c445918bf6 0x62be80008b13)) (q (w 0x30a259ac11d17e1 0x100428c8535067e 0x3a7c0fc81850bce 0x88442a826d1d72) (w 0x14742f68cb902e2 0x4744648b351d56 0xc4c20e80d10236 0x12bc4ed81bb0a62))) (q (q (w 0x1441df85268a63 0xcdc1ba837d100a 0x3a84613855b08b2 0x2acc67a8585106e) (w 0x88c16182df058e 0x3c0431c856c9193 0x42c16182dd1192 0x46c1358a59021e)) (q (w 0x42c74648c98446 0x88c464831d0586 0x278c0d5896a9193 0x345c75d8d6c93b7) (w 0x4be0978786966b 0x10ec739896d12b5 0xb241898bbf1cde 0x2b5473884f1158e)))) (q (q (q (w 0x2ee44aa89db166a 0x232408d811d022e 0x25560dd84af0a62 0x314408e81170ff9) (w 0x1ff629889550236 0x33da184c0cd0611 0x46c135826d025a 0x12bc5df810b1192)) (q (w 0x1ff40dd8531022e 0x9b475d88fa92ab 0x46c08e89550a42 0x14c446487fd0216) (w 0x1ff648881bb095e 0x33da464c00d0efd 0x1f417748fb817a 0x12543098cb10262))) (q (q (w 0x9b408d811d083a 0x2446068826b0442 0x24443f8c0d10fe1 0x344136826b0442) (w 0x244475d8a029223 0x344135826d0432 0x22c404085269223 0x294c02482211d7a)) (q (w 0x34420e82c50586 0x6ec25689558c26 0xaf402e899292db 0x3dc3f885e704de) (w 0x45c068896d01f2 0x9fc142811b023a 0xc7414481710642 0x25b67558de08bcf))))) (q (q (q (q (w 0x12bc0dd85e71221 0x2d1a298c7fd0a62 0x14c22f3ca8d0052 0x12bc3fe80d11d1a) (w 0x6ac10c8e24895f 0x12bc1718aa70586 0x69471282c08a63 0xb8c4eb85670366)) (q (w 0x194c23a86408ffb 0x12743fb88b71223 0x14c407c87fc951b 0x14c62578c2b0376) (w 0x116419e8c7f1c35 0x6242cf85a50ac6 0x21b455389db1a52 0x30ac08d811705c6))) (q (q (w 0x251429347fd806e 0xe7c1d281350efe 0x175467f84850672 0x3b94136826b0366) (w 0x1ff408580f901ee 0x30ac29880371c8e 0x45c25782e30376 0x6bc694439f823a)) (q (w 0x20e45c8861c8a63 0x3e4073887b073a 0x33442868a8c8ffb 0x159c62885310582) (w 0xe7c142827f0512 0x21b408b811d0236 0x398a1cfc4af05c6 0x391c6814ad58fc2)))) (q (q (q (w 0x2c760748b1c966b 0x2de434d8c8b1725 0x27825a3cb810d76 0x1e4a5dcc5d10482) (w 0x11d43c887971a7a 0x12747718bf19a96 0x2a445a38bb90a06 0x7e40dd8b350a36)) (q (w 0x45c0dd8b351ca2 0xc8c08d8c51023a 0x2f925dcc39f095e 0x140c5f84be5808e) (w 0x128477183c11bce 0xc7c28d8c51093a 0x31445dc82ed151a 0xe7c08b811d0236))) (q (q (w 0xe7c5488b47095e 0x2ee417882ed022e 0x28345a34bb9895e 0xa1413f831d151a) (w 0xe7c2578a911772 0x46c628811d022e 0x47408b8a8c968f 0x3b8421d8a8c9773)) (q (w 0x47414481171b9a 0x26444644a8d806e 0xdc5dc414d829a 0x3162464c4af168e) (w 0x23247858047126a 0x534178832303ae 0x23045508ca7029e 0x2d1c546811b0512)))))) (q (q (q (q (q (w 0x5360dd84af073e 0xe7e1768e471931 0xdc0dd811d029a 0x35ea0a6c4af168e) (w 0x42c07b826f1cd6 0x232617182230586 0x46c6288a5d0541 0x12bc0a688c9023a)) (q (w 0x24d42dc8378926b 0x534464811d0542 0x23fc08d8c51095e 0xde608d8c51023a) (w 0x23fe33e86870f5d 0x1dca49ac1e11a75 0x29742dc8d911c56 0x47428d851d1e12))) (q (q (w 0xde4257814d1192 0x3a5c31c8e9486f3 0x46c1bc82891dae 0x6920a6c4af029a) (w 0x2e644a143798356 0x174c19183ab12aa 0xc0c59a8567095a 0xb8c436839f01a2)) (q (w 0x5b476f85269287 0x1345e880f71162 0x88c4b38cef0586 0x125406882e31286) (w 0x250e08d811d083a 0xfa44aacc5517d1 0x2f9c72e84351323 0x45c0688bb90876)))) (q (q (q (w 0x12bc0a689430236 0x15c432b4a8d8376 0x3b9c7724b358cbe 0x2f9c4aa8e5c968f) (w 0xb8c4368b4692ab 0x50443c8a0c968f 0x21b44eb851b168e 0x2e1c74f4b4785c6)) (q (w 0x35747684b8784d6 0xc0c5c38285063a 0x9ac29785dc9773 0x2ee413f82ed1932) (w 0x17765a3851d1a42 0x239c15880e90d3d 0x1e4c74088e48563 0x228469f80470562))) (q (q (w 0x53c25182c912aa 0x9ac13682090a86 0xac61f48639153a 0xc7443c84bd0945) (w 0x147476c82b1050a 0x45c31c85dd153a 0x2a345a3811b023a 0x6ec257814d01a2)) (q (w 0x276a158ca8d0a36 0x9ac77282210fe2 0x2e0a2eec0d104da 0x28c053861317ea) (w 0x177411780050016 0xa24135841d092a 0x47401b839f01a2 0x177476b8eda8bbb))))) (q (q (q (q (w 0xac4144803704da 0x53406884af0376 0xac61428c2a829b 0xac2257c4e10a69) (w 0xb0c29881af1c4a 0xb8c2b3886d154e 0x19242dd86528563 0x12141d283be89c3)) (q (w 0xcc42a345dd9906 0x39140f0865892ab 0xb4c6994a8d832e 0x2fc66ad872a9773) (w 0x1a325facc4b0e35 0x264a614c71d08ee 0xd343c8427f84fe 0x2e4a213c42718ba))) (q (q (w 0x1c8a4c9ce01138a 0x2822625c72b11de 0x43c0ea4c8b83d2 0x9a413682b719ef) (w 0x50c504815d1542 0xa140a68c8b0646 0x1bac2e186f29917 0x1bbc376801b0de2)) (q (w 0xbfe08b82fe8b87 0xb1267fc265057d 0x42c67f4ca19942 0x328665081670d9a) (w 0x1afc35b8e190c61 0x328403d8b1100fe 0xc8429281c91a02 0x3afc08d811717ca)))) (q (q (q (w 0x88409a4b118626 0x17415f83391943 0x13e403d810d00fe 0x19e413f405d8336) (w 0x2f941ea427f84e2 0x3264191827f00ba 0x5345048c8b1622 0x46c08b811d0626)) (q (w 0x2f7c48d8cdc80bb 0x1ca213fcdbd17c2 0x148c02e43d5855e 0xa8202ec14d1412) (w 0x10f438d42a1808e 0x1b4c5758eb08cf3 0xb7416f869b199a 0x3ac234dc3130592))) (q (q (w 0x1a6e189869b138e 0x1f2c3528c8f1d7d 0x46c08e8c510d36 0x1a3234dc313022e) (w 0x11c38d872b175a 0x2824291869a8e37 0x17602e8c8b029a 0x154c302827d0105)) (q (w 0xb6c37786e50d52 0x6c187827d85b2 0x199c344855318de 0x93c28f86ef0de6) (w 0x6c37885e50622 0x17408d81170a3e 0x147c69a405d829a 0x1bbc5d4801a85b3))))))) (q (q (q (q (q (q (w 0x18166ad872885b7 0x1a6e2b688bf1565 0x88c5048619197a 0x1b9645085ec8d53) (w 0x246e5b285250e31 0x11c5fa80470e4a 0x1740a686a91a6a 0x53435488410bda)) (q (w 0x1ca24e3c05d1016 0x4842f680470e36 0x1aa4420880b138e 0x34d4291805d029a) (w 0x1aa602e814d0d52 0x219238dc7e90f6d 0x33144f048659326 0x18e41118cbd0a3e))) (q (q (w 0x1aa40a682d91327 0x176354851b00ba 0x129c67082090fdd 0x1bac16cc4e30aa6) (w 0x1bc437986e90dde 0xc840a686ed0036 0x287c2e146a99d56 0x1aa40a6801b02e2)) (q (w 0x275c2b645c380ba 0x170e2e182230c72 0x21440b3807b047d 0x32e40b8822104da) (w 0x1aa620e849501a2 0x3aac2e1805d0bda 0xcec50347ef8626 0x88c34d49c7865a)))) (q (q (q (w 0x170c31c87ef197a 0x2a840bf8ca68b87 0x7a40dd88648d37 0xb6439047ef83ca) (w 0x1cac39387250e46 0x3aac42085ed008e 0xf543da42d98b86 0xb662e182d90f8e)) (q (w 0x1c9c3928ba10e41 0x21042f680470e56 0xb641388eab0b86 0x34d216cc5c31d5a) (w 0x2d9438c43d5829a 0x246e72e891a90cb 0x246a503cc290b8d 0x246e2e183d5008e))) (q (q (w 0xc8c09082c9140d 0xf5448d82810fde 0x11c39587230a0a 0xb642e1884100ba) (w 0xa062e188410bda 0xb662d784770f21 0x48c33d8b0f0cad 0x1c8416c869d0242)) (q (w 0x15c43d785050ae2 0x1fbe239879085b3 0xb662b882d90f6d 0x9aa140c5c30502) (w 0x1494493491b81a2 0x1bb43ee849f024a 0x1f140da89bf08fa 0x1f745b341b58d42))))) (q (q (q (q (w 0xa043e281b50242 0x9c45f941b58b86 0x27142e181b5050e 0x6d62e1884117e2) (w 0x6d2140cd5b0e41 0x356a0dac5c305b2 0x1ec439282d98ae2 0x6d62e18841036a)) (q (w 0x1ca43528cdf0b5d 0x1f2c3e187bd0a0a 0x197c69688b68b5f 0x48c09086830f86) (w 0x6d62e181b50b5e 0x27120ecc14303b1 0x53450445af8ae2 0x281e0a686f28b87))) (q (q (w 0x6d60da85230b85 0xcba2e1c2851b99 0x32c2b68ccf1ac2 0x33144eb8f0101a6) (w 0xf5411185231d1a 0x287e0a686f0865f 0x31ba541c43b1505 0x199c187855304fa)) (q (w 0x53400d86890dde 0xc4c188824f0236 0x9f650f8117140e 0x9f40da899307a9) (w 0x17602e827d065e 0x17213ec28503b1 0x199a02ec1b50a3e 0x278c13882871262)))) (q (q (q (w 0xb8c4eb860b1a06 0x1b8437886ed09c6 0x534374805d029a 0x33e42b441b59d56) (w 0x1444298849b04c2 0x159c681814113c6 0x21b44eb82b10c16 0x1740da830f85c6)) (q (w 0x6d44a188c8836b 0x275c73241b580ba 0xc4e1718919141a 0x4cc0668b471191) (w 0x153c0268331146a 0x88c67786390586 0x17417181b50626 0x14c408684f8836b))) (q (q (w 0x326414285670562 0xac6171886d1856 0x347445f810b04cd 0x7940f48d0319a2) (w 0xb8c43682b10642 0x3992133c1b500ba 0x2a940e7819b13da 0x99c1118cef0c72)) (q (w 0x17417181b50a3e 0x239a133c3d5036b 0x4746d342b18412 0x99c292811b18a2) (w 0xcbe2da87248627 0x15a63e1843d0f0d 0x1e6233cc6790e51 0x11c43248bf88ea)))))) (q (q (q (q (q (w 0x6d413385250bda 0x1dc2432c1b51142 0x99c464c5251546 0x24c42b88eb49263) (w 0x219643282670a4a 0x128449381230fed 0x99c2928865093a 0xd2c25387d490cb)) (q (w 0x46c21b86810cfa 0x112421d84e301a2 0x1a7458687908fab 0x1f6c09281210fca) (w 0x49618988650faa 0x127c319847b0669 0xf3c2218447046a 0x197c352868307d2))) (q (q (w 0x47408b811b086a 0x1ea43b1843b01a2 0x1ed43e387bd094e 0x16f47558a91024a) (w 0x219402e8313036a 0xfcc0308b92824b 0x356c33582870242 0x8d602e843b0892)) (q (w 0x32ec1f980610fc1 0x1e743ed82870242 0x45c35243358876 0x1e641e38b0d07e7) (w 0x228429282350ef2 0x1e646fc83f2846b 0xcd411a85710ef2 0x6d40928d4f0a4a)))) (q (q (q (w 0x17413383130c72 0x353c3e0412590ca 0x9b40ae8c7d1c02 0x11c062828700c2) (w 0x1ec43dc87250fba 0x6d443281250c72 0x49602e82670626 0x99a0dac0e90925)) (q (w 0x1b7a092c1250a3e 0x53437688c716ca 0x49402e8521061e 0x1bc45f0801a846b) (w 0xa1c4a1814d18a2 0x2f34415855104e2 0x33bc161804d034a 0x17417182350446))) (q (q (w 0x8d603381c080bb 0x494291805d07a9 0x341202ec1250a36 0x12943f641258442) (w 0xa1e0cd8d2884cf 0xc3e19b8331138d 0x1f143308e67116d 0xcd61128d048627)) (q (w 0x32c2a584131db1 0xf561fc8635044a 0x31d21f9c80b1bc1 0x187c332863384f6) (w 0x9ec33247d58d66 0x22dc32547ed8d66 0x2f52432c3070e7a 0x24dc43286d904f6))))) (q (q (q (q (w 0x1d0c4df868e9263 0xc1c45682da9287 0xb6e49881151286 0xfca4a1c18302e5) (w 0x264e02e8c5105b6 0x19da4e3c0c715bd 0x11cc3c887331052 0x1742928e770626)) (q (w 0x3e408880b1025e 0x17413f87ed00f6 0x52097c99318a2 0x4545ee427f916e) (w 0x3c43fe431398a2 0x4be189812e9053 0x14245ef88b719b9 0x3dc138811100ee))) (q (q (w 0x202c09786c1018e 0x4be1f9899318a2 0x2fdc4df81150d19 0x4bc62880470e56) (w 0x4be09785a91d7e 0x67c31c8ab50601 0x3e408a89690586 0x257c4b343018446)) (q (w 0xc046dd8a59018e 0x4bc628805d1262 0x2acc0e7899e8603 0x18645ed8cbd0ada) (w 0x15b2189ca0b0446 0xfce1118639156a 0x16a611187e712cd 0x264e3ea80f907e5)))) (q (q (q (w 0x264c005809d146d 0xc4c180801b0b52 0x1a1a097c12f00ba 0x1c84335830184f6) (w 0x17402387130e4a 0x27b61688a2a9327 0x4bc4c988410bd9 0x112416d412f9016)) (q (w 0x4bc354805d126e 0x884065896085b7 0xb6e16d896c940f 0x88c18980d112c1) (w 0x19ea097c12f05b6 0x15c43db873913da 0x17442085ed1b7e 0x1bb2097c12f1326))) (q (q (w 0x191434486f312a6 0xb6e08c811310ca 0x254e05e807b0d99 0x185c4238553042d) (w 0x1b0444086b30c3a 0x85e16d8041017a 0x154e36088810c3d 0x85c4c9c041017a)) (q (w 0x85e02e812f05b6 0x103c493803f0c85 0x44408980ad00fa 0x250c07c80e50232) (w 0x9ac1368dbb0432 0x2f421d8041118a 0x1cf418386ec85b7 0x1aa44a98838881f)))))))) (q (q (q (q (q (q (q (w 0x10f416d8041118a 0x85e097805d042e 0x2dc462895f15bd 0x190e48f82c285b7) (w 0x25b24a9c0c51811 0x2f42d44217842e 0x85e09782170626 0x2b2a4afc05d1c29)) (q (w 0xa824b6c26f014e 0x16bc38942a18232 0x1ce22d7c7390e86 0x193438e49ed8fd2) (w 0x15c43f785889417 0x1c6c50582d10bda 0x85c150884113da 0x249a38dc05d025e))) (q (q (w 0x53c41247ef8232 0x104392872104da 0x31421b834b008e 0xb446bb8790904b) (w 0x17b46df85710b0e 0x15c43db4a0b9082 0x21042d785ed1416 0x10ec21e8091104a)) (q (w 0x17409782170e36 0x1e542b888628b5f 0x20942d787c50f62 0x1c6c21d843d0122) (w 0x4be02e812f042e 0x2c40688c5d0e61 0x8843f38ade842f 0x4440358dbb0b5f)))) (q (q (q (w 0x1c6c10b87328e37 0x174468873f1262 0x85c08c8864842f 0x393210bc05d0db2) (w 0x9b4089807d1286 0x8fc21b81711162 0x1cc433682db018a 0x85c21d843d0892)) (q (w 0x269449b421780ba 0x1ba4271805d0bd2 0x7a38dc217060e 0x85c183871b0232) (w 0x290c4ab8688803f 0x8fc45888770226 0x231c49b82db018a 0x85c183801f0892))) (q (q (w 0x18e46bd401f80ba 0x16a465c80c7042f 0x370200fc01f0446 0x240a38dc2c505d2) (w 0x1a3a3f3c26b04e2 0x26f46a648259782 0x14946b581eb1a5e 0xba4132812703aa)) (q (w 0x2f5c16382eb05ca 0x220407c807b0162 0x2196354800f0342 0x19943f686870c2d) (w 0x21de03b81268fdb 0x3dc161811105d6 0x1fb411080c71207 0x46413f47ed90ca))))) (q (q (q (q (w 0x10405e86c11102 0x220441c47ed8fda 0x314402080bd0d82 0x7c3f686a9087a) (w 0x2fca00fc12f00ba 0xa84023866b04f6 0x174023801f0e26 0x314c08c8bc88543)) (q (w 0x10ec72e86790082 0x1ffc38982a1008e 0x7e023805d003e 0x99409381eb03a9) (w 0x2f5c163871b05d6 0x3c0d080f900f6 0xa863d180c70c3e 0x220430f82211205))) (q (q (w 0xc1c37689930542 0x11c00f873d0e4a 0x1cfa00fc12f00ba 0x85a150c7311c26) (w 0xa8615087ed8446 0x240e05880c701a2 0x240a498ce0b0e75 0x27b2481c66d0892)) (q (w 0x240c2d4873f1c22 0xb6c51688749207 0x22dc21d843d0e62 0x44408c864b079e) (w 0x370216dc8d1017a 0x240a38dc71b033e 0xb6e00f805d05b6 0x31d445b827b0c7d)))) (q (q (q (w 0x1a0462e86769207 0x2c3f649438cea 0x31d413d894292af 0x250e05880d112ae) (w 0x250c088806b1205 0x240e16d801f0036 0x190a4a1c6330cf5 0x17448187d50442)) (q (w 0x7c00d82db03be 0x3e407b87d49207 0x7c00d805d1206 0x240e0688c508fab) (w 0x1ac0248b21024d 0x269607c89938222 0x314450386651206 0x4bc02e87d50892))) (q (q (w 0x240e03e8da68fab 0x9fa505cc71058d 0x18c4818a0b0442 0x77c05e81110232) (w 0x67c686427f8036 0x247c481c2c50586 0xb0c11081329417 0x287e48f8a0d858a)) (q (w 0x1f5400f827f05b5 0x35ea516c0f904ff 0x16cc3fe4a378446 0x21ec07888b10c3a) (w 0x28b405e85a901ee 0x282a13fc7d504fe 0x77c09780bd0b52 0x1f5400f801b05b6)))))) (q (q (q (q (q (w 0x22c66dc87a68ffb 0x287a425c0c51095 0x1ff44258c090026 0x7c00d82db03be) (w 0xb6e13f843d0faa 0xb6c07c884b0409 0x8163ea827f087a 0x3e407b80f10c51)) (q (w 0x1f0467d879484ff 0x2c4068878712ae 0x15c4533879485b7 0x19fc16d85a90f82) (w 0xb6e10287b1003e 0x37f448182c91be9 0x17439e801f0036 0x1f562d4812f040a))) (q (q (w 0x1f523fec5b10f71 0xc5a16dc2db017a 0x28ac33f81191266 0x187c0098a0d0592) (w 0x1cf400f801b05b6 0x187a16dc20500ba 0xb6c3eac0f901ee 0x16e439d4205840a)) (q (w 0x212e38987e905b7 0x394c3f449038e72 0x1a72505cc7504f6 0x6a50fc79118c2) (w 0x250e00d89431416 0x282e2b888a1132d 0x162e2f6858b18e9 0x28b635885bb0d7d)))) (q (q (q (w 0x1f92533cee30939 0x1a744a184a1023e 0x240c3f4879118c2 0x47e102801f00ba) (w 0x25840cb82090569 0x6c2c5811e856b 0x17400f82051206 0x47c5058e9c823f)) (q (w 0x17400f82051206 0x10f421a8090823f 0x26243f449038876 0x1ec41028725003e) (w 0x2c150411f823e 0x2c430987391096 0x17b2102c07b0222 0x21c0f58c011b4a))) (q (q (w 0xba4132812703aa 0x2f5c16382eb05ca 0x2c00781a112ae 0x212e1808e528543) (w 0x81415085ed1d3a 0x184c05e880b18a2 0x4bc02e807b0222 0x1c4a102c11f003e)) (q (w 0x15c450f42a185b6 0xb6e02e89ed185e 0x46423a87e5093d 0x1fa43ed869d0f22) (w 0x81400f80ef05b6 0x1f6e1fa854a85b7 0x81416d80f91141 0xb6e0658ade840b))))) (q (q (q (q (w 0x34a40ae85ed100e 0x28341638d1d05d2 0x1e7430b80130442 0x254c33248078fd2) (w 0x254e52e87209287 0xcd41ea80df0151 0x3aa411283f90c6a 0x185c4a980cb0bda)) (q (w 0x7c09788070fd2 0x1872403c205023e 0x4dc35f85b3146e 0x4fc06b82a892a7) (w 0xc3c4a188050276 0x28b44a980d7883a 0x2b7c0ae8d28861f 0x263c4d380a1097a))) (q (q (w 0x18e41748d8b1287 0x88450682c71a3a 0x2dc42549538026 0x2a4411282a10fce) (w 0x254c048843d09c6 0x34a44a188b08543 0x347431c82e902ba 0x8845068adf058e)) (q (w 0x1f9e45080cb0026 0xba42d889430f65 0xb1c68e86390f5e 0x3a740098221141a) (w 0x201c18787e70542 0x81408f812f00ba 0x1f9e3f486168543 0x1e0a403ce170e65)))) (q (q (q (w 0x283c21a484b9a26 0x1e4434e84751096 0x29404e80f30fd2 0xa8400f82050fce) (w 0x27448188c881e7 0x1fa415087e7014a 0x7c08f820501e6 0x18644c740f380ba)) (q (w 0x153a3f3c0a51b16 0x138c548826f04ce 0x2943f38e9d0bc2 0x3cc18780a3013a) (w 0x47c02e82050542 0x8161758a0c81e7 0x1cec3998a410e5d 0xa8607c8e9884cf))) (q (q (w 0xa8430f87e71d31 0x3cc3f487b08543 0x1ff43e0401f803e 0x3a640d082c70446) (w 0x1ee44a18db0861f 0xb9417482c70c72 0x187c0098a0d0442 0x4bc00f830f1d32)) (q (w 0x7a097c0f3023e 0x3cc08f812f0542 0x3aac1118642803f 0x1bc40ef83071bd6) (w 0x37ac3a040f38f86 0x2a1208fc6f100ba 0x4be39486f103be 0x1f41e784c30ef1))))))) (q (q (q (q (q (w 0x454309865f00c6 0x202c02e8741060e 0x1a943da86f1023e 0x1743a080f3025e) (w 0x265a079c01f0f86 0x1743a086f1060e 0x3aac06587d2823f 0x3cc315811f1016)) (q (w 0x1f1a079c01f0f86 0x314462e886507e6 0x22043c580b1017a 0x1743a08c2f0d52) (w 0x7c3cc80f3003e 0x47c4b48eaa823f 0x26aa08fc0f30342 0x444628877900ee))) (q (q (w 0x1b0406380411116 0x574008412f8d52 0xf444b388e10336 0x202c75580cb024a) (w 0x47c315812f0bda 0x47e079801f0f56 0x184a097c01f0c0a 0x202c07982a180f6)) (q (w 0x31c445412f825e 0x130e52e8728861f 0x119a302c01f023e 0xaa2233c49d1506) (w 0x2a40ae824501be 0xfe419a863504de 0x181475f80cb044a 0x1ca4023812f0c56)))) (q (q (q (w 0x7c02e80f3023e 0x1a946288afc81bf 0x37c00f8e3a81e7 0x119a08fc0f901bf) (w 0x130c073879901a2 0x47e00f811f01be 0x47c23a80ef0d49 0x47e00f80df0f32)) (q (w 0x7c08f80f70c55 0x2434352412f81be 0x11c55780ed04e2 0x1d0408f862b0e52) (w 0x37c097801f00ba 0x3dc07c862a823f 0x38dc00f80df025f 0x44200fc01f023e))) (q (q (w 0x2e6a06fc07d0962 0xfac06f872f174e 0x1ccc398843d0e62 0x23ec08840df8e7e) (w 0x4646be411f80fa 0x127421e8c510ed6 0x49a08fc11f0346 0x147434a4245817a)) (q (w 0x1a5c351843d0a72 0x29ca19ac4750d3a 0x1e4c3be8797060e 0x255c08f83350dc6) (w 0x26e436f411f8a3e 0x42219ac307118e 0x147400f441b8836 0x202c19a85ec88cf))))) (q (q (q (q (w 0x47c08a84670a3e 0x174405895701be 0x102465740df803e 0x249408fc401067e) (w 0xa84068807d0b52 0x37c19ac00b0c26 0x36ec06385ae81bf 0x147c06f8ebf00ba)) (q (w 0x6b45e74409803e 0x102411182c3058e 0x1e4206fc0df003e 0x47c5aa44098fd2) (w 0x1cbc58c864a823f 0x2443ff89d488cf 0xa0602e880b0502 0x184a258c0df12bd))) (q (q (w 0xb442c444c390ea 0x7740e0458988e6 0x184c08a80630cae 0x2d541f48b1d0d3a) (w 0x1ce400f80d10a3a 0x15c43d7819700ba 0x1ffc14084b11b7e 0x147c06f805d1a6a)) (q (w 0x28d42a74281803e 0x11c20444b1844a 0x37e06f82810e3a 0x255c0628a2b0cf9) (w 0xb2439d83f3109e 0x88c28f82c30b52 0x16dc2f2801f00ba 0xa0606f8d8b1142)))) (q (q (w 0x255c0628a2b0ced 0x16a416482b3109e 0x1794111851f0586 0xa043998d8b1142) (w 0x37e00f805d01be 0x213a140caff1419 0x29c4f843f3826a 0x18161208b268813)) (q (w 0x1cba31ac2cf1a65 0x35c4144643974e 0x362c06f805d01f2 0x20e23f3c0df01ee) (w 0x11c53347fd81ae 0x3aac3f38a910bda 0x1053 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,6855746634341390205314186816946246),(12,727939572995843260595935985704),(13,95663820357678),(14,6612357715470792692375182931247176),(15,74962256289190918019350622),(16,126455515504777),(21,68915671629080378624761991),(27,139104932995265),(29,64986588856281901023961222),(31,118761685926041),(32,12416393279),(35,516155),(45,9334975834338937225364),(46,1116998822741934174),(48,1139516820946280621),(50,3800452661534907310087),(58,7933036814230610911367),(65,544999330814558233),(71,562985691509022737),(72,117660630597718),(106,963870386017198219),(107,74961333780850447507079302),(111,614087779472378416523692154974),(113,38690238463189494776291419),(117,117660227911766),(121,614082942772966763128559460417),(128,105565600006207),(129,95),(143,73148498557346151113310342),(146,968376736571383955),(148,103916131229862),(150,623997044361407791257462661287),(151,1116995522328051832),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,122105197422654854925770786),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,869295341987151919),(168,70376932425787),(169,4612194984015260295197),(170,117660696887312),(172,1022381993511927846),(173,138851822311333313209921278889463568990242),(181,8523260545001891299391),(183,819750800968704134),(184,14429921343),(185,1035923583082487942),(186,74959009283906837427200087),(187,1035927981531652230),(204,2170465435547780508135207559380998),(209,66526762467408),(210,95669055742090),(211,102266125508746),(212,102266259726474),(218,3948017612972643278877),(222,1089998668676251814),(236,8929061902373466005673),(237,8744238626131537256495),(251,869293696008462448),(254,100067236323391),(255,8855301948225745174700),(257,1080969475564880016),(258,626456299680560257235109888134),(259,75264598406562216347639958),(261,851243555451494426),(263,355820107844632593),(264,136355885326525),(266,963829149901381707),(267,1094501167650979986),(276,837769598330101906),(277,1089973376620331187),(278,1089971177462849682),(279,1089973376486105234),(280,1089973376620322962),(281,932329795328557102),(282,2914864813214439653393),(283,4612235508163824566325),(284,8412683683694915371161),(287,968376736503939206),(290,864791744239296656),(296,32342234076958386618327066),(298,309520977762821076142776508458),(307,62266763809368544054345754),(318,8929093428670369226921),(319,102814740168732),(320,58639839069354977142194310),(323,8412557569709665771688),(328,7121285487298574753916),(331,4722911454162846187575),(334,1121530463137374361),(336,968374536943911051),(337,1116998273120780440),(339,1116994424628682904),(342,36876222476891957244682267),(343,576523981135003707),(344,806203161198420015),(345,2064507),(346,38219016990622272935496829325522886682),(362,138551350722624),(364,4722915988551550877755),(365,968376736504135827),(368,7084400972808057208860),(375,76171477148607293730848862),(379,1139543211641249949),(381,1135012671898730652),(382,9187564022332975931565),(383,9298028311794029068460),(384,544997684231544857),(385,9150688575523980214422),(388,873798944500670602),(389,128103306305670),(391,932345739924947091),(393,9298276039460415529135),(395,576496490458251311),(407,1080966173405634672),(410,69521167570066618620928134),(423,37782879889577884168896591),(424,1139547611231748280),(425,1094493471136465043),(426,9335079443521531822237),(433,1035945575865450695),(434,977398780709625990),(435,1035941177416278150),(436,1035945575462789254),(439,136355683942519),(440,851282596369686674),(441,1121523865061171369),(444,97318457401482),(446,136903225057464),(451,2028466290842674116885172300431366),(452,119309226450998),(454,562985691710423069),(455,544971292731105297),(457,13826097355),(458,13691871370),(459,9150666052579047956630),(462,702641815480746077),(463,76473413397076021429518480),(474,1094478076094898330),(486,100617260572735),(488,1094477525197996179),(489,68915671624574580175495336),(490,9150679553479170785427),(491,8412670175645416308881),(493,8892357580805304238225),(494,1022417731935420554),(497,131955422773392),(498,9335174032308651581586),(499,131955691233424),(502,133055471313042),(503,1040449725516931207),(504,282280555275775397087943393298),(505,626456299680519723188659241094),(507,14563647579),(509,133055269994707),(510,117661972979858),(511,1089988771796639890),(512,133055135768722),(513,133055269986450),(516,116010826260627),(519,1080969475363045439),(525,74054823978158554413744268),(528,1121529911972421813),(531,569488085626128081716771414038),(546,8120819785),(552,1139547609419415733),(554,9187505488733100589209),(555,1121523314298642585),(557,136354006220952),(558,517963990765346838),(562,4501419935184466886730),(563,62266763908452683994365999),(579,16913244316),(580,8855274904080005603375),(581,68727060783121),(582,9150665994845425426449),(583,576496490189807633),(584,517963990832963654),(585,481935743771074586),(586,13087727702),(588,76473745663678468708729019),(589,1139516821147631786),(593,1139544860371943580),(596,66528238559257),(597,15369437304),(598,1982691),(599,1085497266528452713),(600,8966153571994233585811),(601,307042983687456028022492430370),(602,2434178864865468816020628893401122),(609,64986847178254026610950208),(610,517971138665267270),(611,950361788171845811),(612,1134975281925840971),(621,76171219011314642461261996),(622,1040449725516800150),(624,102264246067216),(626,626472924366137526820678467778),(633,1080992019110232232),(634,1117024664621220008),(635,74962293209714411527602344),(636,465521978879489530049099808910),(638,4612194984015730040874),(639,68915671624569631903293579),(644,545000433883217976),(647,1085495067303846033),(649,138554573168812),(650,837771247731761298),(651,131957301805228),(652,138554371571884),(661,76169411027718040785748122),(664,1067478468093370536),(668,4243215057748501389391),(681,594267742928275589939755794544),(682,783705505234690097),(683,100616656593031),(686,9187573055923462537397),(691,9335169527061367193780),(692,1117024663345430617),(693,9298262511619103187123),(694,9298276039463032750258),(705,123314861355260900778098742),(708,4612231019409349025851),(709,2596450523211174877942812047294511),(710,15369625702),(711,40377896820013243709394736621514317862),(712,66524816007216),(724,73450729886136376067539078),(727,69520134534379144305860742),(735,37783470306985980824371256),(736,4612235521361185693787),(737,8929264569304701395113),(742,9298280542513307254996),(747,76473561164692741804105885),(750,66800973885549499739496590),(753,508942495712141337),(755,8929192488068478787719),(757,62128581500945),(769,136355885244595),(770,139102986346675),(771,1139547611231617208),(772,163355310700935027896652610293898863460406),(773,76473708765688919074701484),(774,8523368657783107240086),(775,101712409403439),(776,3350823),(777,118209782169742),(778,3187015),(779,1035908187906162790),(780,1859759),(781,14942313105852063088706),(782,1089951383434608754),(783,1080944184179867760),(784,7785075489943191248970),(785,3187027),(786,1121523865061171383),(787,1103448436743397464),(788,702641815480746012),(789,1116972981198831736),(790,4929066279031579845472555744329754),(791,7600761188634916823101),(792,80273610948714),(793,544997681681260569),(794,4501298320399321505818),(795,1121529913046393045),(796,1884387),(797,544971292731129894),(798,4612167936026263920666),(801,8486466157489234174016),(806,8389353560),(818,684627416971264024),(824,995414279334830278),(828,1117010367815032890),(835,544997684231471129),(841,7084360467906450227263),(845,599232499111769452597506089134),(852,968376736504209471),(853,783706608773414958),(855,819735405792378934),(856,837749804301860922),(857,864771402066083904),(858,47833453879321),(859,927821796849270862),(860,131948509626447),(861,963869287847886934),(863,80273610948698),(864,102816686727315),(865,3948067152569081397327),(866,4722897966455855996990),(868,626471413319534461378024931483),(870,6899870495975064780863),(872,837771247530205330),(873,1135006073687965820),(882,837739907354705982),(909,76472970648196653763477643),(936,824256598411174023),(959,8523269561548874596490),(998,1080969473349263407),(999,43985767317574),(1000,62127709175878),(1001,73450729868117028145094790),(1002,1080966725309087856),(1003,9187568552321285021865),(1004,4353895526037841174575),(1005,1099011914171326642),(1006,1117024659184681049),(1007,1117012018828288152),(1008,1026919683100868776),(1009,72542633271594239006277657),(1010,1080990364070625361),(1011,5030636814204762923549122091753566),(1012,4722915988551550877758),(1013,36876185524866912287866959),(1014,8966153565397432328338),(1015,131955221012561),(1016,73147945028910507017592978),(1017,3800308532600855978026),(1018,623994321104969183787613618223),(1019,131951865233501),(1020,8855139778499468304443),(1021,4353895520541424082966),(1022,74960485190070318719352918),(1023,105565599940671),(1024,8412683683694915035271),(1025,12483256427),(1026,7158165463545855164550),(1027,105563586011200),(1028,1049465171377447046),(1029,136354878636151),(1030,896281202939060246),(1031,136353804632183),(1032,136354878374007),(1033,14563549263),(1034,102266258858047),(1035,96217603424391),(1036,1099011914909532372),(1037,8965991420966902775942),(1038,9298276039463032791218),(1039,4169256928722152669222),(1040,109962371203209),(1041,118211527385238),(1042,475416127435712008451416121370),(1043,4464621029226359283768),(1044,41210976781964207947770613566154719320),(1045,869297544769192109),(1046,1080959577744744497),(1047,139104596893867),(1048,576529476142719032),(1049,1121523864993988761),(1050,1139547611231568050),(1051,9187573042176412975271),(1052,963850593868234838),(1053,136349643120727),(1054,950362337122140307),(1055,576496490458341424),(1056,16912957563),(1057,105565599572026),(1058,12885958746),(1059,1134987379708313724),(1060,1139544862318100657),(1062,100615448510550),(1063,9334894772295564476554),(1064,7158165463547801387146),(1065,797171222059499558),(1066,1085473625619234989),(1067,16980418780),(1068,9150548936445525671993),(1069,1135024766056366199),(1070,1117010367546597430),(1071,133606032556210),(1072,1121496924475826326),(1073,68727396327486),(1075,1974499),(1076,14315123807345938333762),(1077,16309330098),(1078,16980418748),(1079,1139516821147631770),(1080,842270997189091467),(1081,128107534688406),(1082,864771402401169472),(1083,864787346192793743),(1084,42041764588987667476736490867946487958),(1085,102814740168794),(1086,968374534997622918),(1087,96217603424395),(1088,102816082477195),(1089,14430003350),(1090,105565331505215),(1091,864791193610469439),(1092,968374534997680271),(1093,113811198787734),(1094,1117025761380720704),(1095,1116998272918937664),(1096,1089988770453708864),(1097,1085473625686343855),(1098,1139547611231699122),(1099,136352327803005),(1100,9298028305192797995054),(1101,1139547611231748312),(1102,16644571265),(1103,136351656714294),(1104,1523835),(1105,1089997560506671187),(1106,1134992872366907451),(1107,4612217506411644985406),(1108,8486340029205837258813),(1109,8929061886975671803965),(1110,9297942725251046023214),(1111,1134992875118403645),(1113,136354877939814),(1114,16309330130),(1115,62128715923473),(1116,972895731307430035),(1117,133056343752823),(1118,16644964481),(1119,136347495669789),(1120,16711983288),(1121,35667554911710304667295782),(1122,842274297670213779),(1125,544971293200973880),(1126,531473140380385302),(1127,517946946456313882),(1128,864793943195304000),(1129,102265051635847),(1130,1035927975893524519),(1131,4612109407376003186762),(1132,105565330718783),(1133,36876591452328370553446455),(1134,6604483882421530288226),(1135,9187577545776375971992),(1136,102816753819802),(1137,103916131229846),(1138,3947882487389488463886),(1139,481918149437308975),(1140,842258352066740240),(1141,797171222059466766),(1142,1116998267818156087),(1143,563012083009683516),(1144,9039481125597648617532),(1145,824243403734728790),(1146,851250702679785528),(1147,1116998270905163831),(1148,616549754653358691810852618290),(1150,9150512881256066572303),(1151,8486186887577791709240),(1152,1116994973847191595),(1153,7748497304351115518041),(1154,8929151952371149299727),(1155,463901001410535438),(1156,4722911454162846146608),(1157,35667111987164711735410735),(1159,4243215040154167599151),(1160,85771571404816),(1161,1117027414004408500),(1162,139104060407989),(1163,35667554911710303526248495),(1164,1085473625686335657),(1165,118209849516210),(1166,6604465837232668205094),(1167,851250702679785520),(1168,932350686452187279),(1169,113812004061323),(1170,8486470663288824971407),(1171,131955220938833),(1172,63775338472162517446254671),(1173,113809252540462),(1174,1139544860908855483),(1175,51683221241921),(1176,12885909568),(1177,1080943079768596527),(1178,4169446078257234583566),(1179,864786796167815192),(1180,118210855911559),(1181,75264524664623017160548528),(1182,7084252354570109820987),(1183,38690090871222506590363704),(1184,118211594215559),(1186,936862535503896711),(1187,7084401006900703273116),(1188,968389382498336903),(1189,569510451012139955425099907114),(1190,1116998273120706712),(1191,7084387452663326171179),(1192,9298280542513911234761),(1194,134156727894211),(1195,8966153565397432328331),(1196,7084382990303103352984),(1197,75264635363109006095352008),(1198,1035947225669755014),(1199,614074481288452724296380235870),(1200,8486326530506415587462),(1201,601702334265841999153923293240),(1202,806210858115325990),(1203,1094477526070509718),(1204,1094477526070542490),(1205,869297544030929050),(1206,8929174493463661822102),(1207,139104059367485),(1208,139104060383445),(1209,75264635322574957832405161),(1210,70376328200271),(1211,16913006721),(1212,133605831188693),(1213,67624327675960),(1214,1040450275608019079),(1215,1139544862318100653),(1216,1121530462063894697),(1217,136905573990569),(1218,118211594494102),(1219,73450730012249808406995078),(1221,16107135088),(1222,8154384215269987958920),(1223,1094498968359362743),(1224,9150535403650169659421),(1225,76471642482607402683383947),(1226,70377133531224),(1227,4501537040869876047934),(1228,8375384821547146109007),(1229,1117012018358452376),(1230,4501487493027436552234),(1231,134702725243050),(1232,1139544862250991793),(1233,1040449725517127830),(1234,9334917295240027226251),(1235,1099011914909311159),(1236,8486331036855090684078),(1238,423381800648318990),(1239,4501523517975896342554),(1240,828762947891437703),(1241,5608386725687574904924),(1242,76471531802160004332847150),(1243,48383813738513),(1245,1035925232752582790),(1246,3800425643785434161174),(1247,576529478089113629),(1248,1121523862846480534),(1249,549489738181656602),(1250,563014832191422523),(1251,102816619479187),(1252,544997684231815238),(1253,113809789468811),(1254,576529477887787088),(1255,4722929497700561543230),(1256,517963990765592601),(1257,4706014259679983407852216439144582),(1259,869297544702107822),(1260,118761685926023),(1261,869297544769151130),(1262,69521204589670402503540930),(1263,623996742240588306150480822446),(1264,8486331036855090659496),(1265,869297544769175725),(1266,1135007169910759478),(1267,576522881019379791),(1268,75264598406563314047271062),(1269,549489738181656650),(1271,64986662719836433367130265),(1273,1121529913046130869),(1274,1121530463808970968),(1275,563017029738184778),(1276,576512435524591633),(1277,1121502422369616022),(1278,1139547611231781084),(1279,73450729886136926427529384),(1280,1080992019110232231),(1281,623997044361407791257462669479),(1282,3948013104425213616154),(1283,69521167570066619963170950),(1284,1135039060446134318),(1286,58639839069354975732777094),(1287,119305602318428),(1288,508963388580814922),(1289,3468402267055859392541),(1290,102266258841655),(1291,1094473127419191359),(1292,102264984510599),(1293,968369587530244159),(1294,76473745663680668939780273),(1296,9298262516566905512115),(1297,1049444828667314345),(1298,1040450275608510671),(1299,4612217505313006010430),(1300,62266099870727869073277062),(1301,544971293200973849),(1302,837749804301860987),(1303,35737819283481),(1304,1121530462130938039),(1305,4722915973707069898807),(1306,1035943925054292115),(1307,8966135550998922846354),(1308,842270998531358858),(1309,116011027513491),(1310,4722915978655341985847),(1311,68723839295536),(1313,7584055375),(1314,133605831123122),(1315,1135041812513890484),(1316,1139544862251253964),(1317,103366643826845),(1318,124806851911818),(1319,604188189753284975027613818954),(1320,14564352151),(1321,95669055742095),(1322,810743601982406702),(1323,126456051982423),(1324,133603012305043),(1325,1139540462862344379),(1327,1094492920239800467),(1328,36876591452328371157786674),(1329,73146948904731627220058258),(1330,3468402267056396263453),(1332,9335174029561080512725),(1333,824254399454986286),(1334,1139544860908806301),(1335,9039931532844889342146),(1336,4501523527323087593546),(1337,4722884455656973852734),(1338,833236304170303536),(1339,102816485294234),(1340,481935193277063238),(1341,76171514204269013099806900),(1342,1139544862049927341),(1343,1121523863249158325),(1344,563012080190840879),(1345,118207567044691),(1346,35738087718941),(1347,8929260076152112210094),(1348,9335169527061703000269),(1349,1080963977804906559),(1350,72542412014223955658661931),(1351,118761685926071),(1352,16241868923),(1353,9187564044322335940742),(1354,36876480735830733566468175),(1355,4381532825482060410886609703657546),(1356,1089989871509602502),(1357,846779544618852499),(1358,1139544311555875029),(1359,972895730301067417),(1360,8929061902373466046630),(1362,1139544311555596466),(1363,1139516821147566234),(1364,1089975025887764626),(1365,8929066404873044705419),(1366,544997684231462937),(1367,101167351947411),(1368,6936818042713524256939),(1369,1094477526137757862),(1370,8966135536155247419546),(1371,1121523315305160857),(1372,481935193277063182),(1373,68725785624605),(1374,833236304170303548),(1375,127008090284167),(1376,118761685827719),(1377,121509726724252),(1378,972895730502123655),(1379,1121502422705299632),(1380,1139544862318362829),(1381,8929061901822569136274),(1382,1089998115900416135),(1383,1121523315238314134),(1384,9187505488733838868674),(1385,1040450275608289415),(1386,76472970675220451356410024),(1387,616564265785070719723181252782),(1388,626472924366146514227314466984),(1389,1139547609687875765),(1390,8929070911221921120426),(1391,842273746773524627),(1392,1135041812513849533),(1393,1121523865061089449),(1394,1121523315305275561),(1395,1121523865061040297),(1396,1121530463137489065),(1398,100067235807295),(1399,116009685147786),(1400,14831779903),(1401,963865983741968409),(1402,118207835914375),(1403,972895730904776839),(1404,12214820918),(1405,68725584363585),(1408,563001636373930013),(1409,6715317473095985897526),(1410,963883580156223566),(1411,1116992773347090489),(1412,963870387493060671),(1413,1139547611231781052),(1414,576512435457490973),(1417,70374583304217),(1418,4722875425365827223599),(1419,1094478076094660755),(1421,102816753819818),(1423,133605831155925),(1425,475425498824765621633513734207),(1426,119311374639250),(1428,70374650404881),(1429,1094478076094881962),(1430,842273196279382070),(1431,1121529913046163637),(1432,6936818042713322913947),(1433,103366643761299),(1434,1117019161089728528),(1435,113255738122257),(1436,9335174031210079281335),(1437,1103514961828012178),(1438,7969961822627082592394),(1439,4501487493026295537711),(1440,4722659250934311739417),(1441,9298023808193931911324),(1442,6899906535768877908119),(1444,8929192519404828639367),(1445,873796744135131270),(1446,8966135548799832473746),(1447,4353949574183386660902),(1448,9187311815255613735056),(1449,133056343490679),(1450,8486470663288824971398),(1451,463918595744325646),(1452,563012080190840849),(1453,1099011915244781735),(1454,1040432681274695830),(1455,118207634554970),(1456,968391031765778567),(1457,118207634554904),(1458,7584022607),(1460,599232499111764944048062873734),(1461,9187523499831867146419),(1462,1099011914909556950),(1463,3948013102774872055822),(1464,1121530463204548777),(1465,117659958960218),(1466,64986847187276621310918807),(1467,8929021365024385925136),(1468,1089970077414260850),(1469,8412584591307564245127),(1470,564559297937638673671957897362),(1471,968389380350853254),(1472,98967590600794),(1473,510089935692546072168654520454),(1474,102266795933759),(1475,4908912641489139218137072927146134),(1476,58035339121902539174838335),(1477,50582836994065),(1478,1103483076057931942),(1479,100061799694365),(1480,4501523518525920698394),(1482,3948013102774872154138),(1483,100067302817846),(1484,133055739748507),(1486,136347428667495),(1487,864790096045736000),(1489,101717040807999),(1490,864787345521631296),(1493,833262149740863630),(1495,36876480731324934110437418),(1496,118211594363033),(1497,134704335896755),(1498,138548934844507),(1499,124806852042887),(1500,4612235490020338933786),(1501,819750799357239312),(1502,32342566113845914739662862),(1503,16912711773),(1504,4243161012352271491098),(1505,76473487157030168680571050),(1506,121510397894802),(1507,9003105604190109843602),(1509,130305819533484),(1510,1139544858761191562),(1512,1139527816330961034),(1513,1121530463808970936),(1515,58639839069350577686372486),(1516,7084346957657390940312),(1517,1099011912761753775),(1521,8486321992267675230262),(1523,1116978479696125980),(1524,136349643128921),(1525,842274847292006575),(1526,1139544862250991788),(1527,837755298839748666),(1530,9150548933144977547322),(1532,1139513522210095274),(1533,1035933479626129471),(1534,118209245298823),(1535,7084369478404239851583),(1537,50033685159965),(1538,846779546028163215),(1539,864791194482761756),(1540,6752183951195412414550),(1541,105565330948159),(1542,963875885588070463),(1543,968374537145409671),(1544,105565330817087),(1545,1135012671428460607),(1546,864791193677455376),(1547,842270998598467727),(1548,1139513522008596634),(1549,9298086840444423741521),(1550,1022384192871030826),(1551,1099011912359174291),(1552,1080981568514555993),(1553,788223404620783751),(1554,76473265980763713637466300),(1555,9187577558973266985127),(1556,837755300987248698),(1557,1139516821147680944),(1558,1139547610761617589),(1560,6174736449),(1561,9335174003719671251113),(1562,35738289143864),(1563,302093037140544497380322107442),(1564,4929195051092053009790322181734556),(1565,599232500218713724553526886600),(1566,1139544860908757149),(1567,9187505488733570433170),(1568,131957033476281),(1569,139104060145757),(1570,16913465473),(1571,1121502422369714342),(1572,128106997809320),(1573,9297996744808886403130),(1574,32342566113845914806902847),(1575,1080977172481056822),(1576,136353804386393),(1578,50033282474013),(1579,70428415467721786926940354),(1580,117657945587801),(1581,1089954680358510679),(1582,517963990832963606),(1583,133606099534002),(1585,1116991675178483832),(1586,9187577548526832779416),(1587,4612235521359776063548),(1588,7084112736386470641724),(1589,70377133531216),(1590,481939042305916970),(1593,66526762434640),(1594,62126769504303),(1595,70374851805213),(1596,549504033309188158),(1597,4722897966455654572094),(1599,131957301805227),(1600,74960522101592658407694488),(1601,14832722075),(1602,73146875099735434166681735),(1603,4612235521359776063517),(1604,75264635363083714307678358),(1606,74960522106096258035064984),(1608,1139516820946329776),(1609,1139516820879220912),(1610,963856092365529116),(1611,927827294809628700),(1612,869298094457921712),(1613,132504037572671),(1614,1080970025589153966),(1615,68915745411550324989280394),(1616,7158178974346951868550),(1617,626472924476817976968210743453),(1618,569508637365048019613859307578),(1619,599232499111769452597506064552),(1620,4353895520541424107599),(1621,9298194954321929101383),(1622,517946396499173398),(1624,101167351849095),(1625,75264635363083714307678375),(1626,1094498966211616915),(1627,133602945056915),(1628,118209782366271),(1629,968375087236792473),(1630,76171477315281164759933111),(1631,698125018626482258),(1632,950344741714362459),(1633,1089988768037789724),(1635,1099011912291958931),(1636,36573806464478319221088278),(1637,100615448510488),(1639,124806650757288),(1640,8412557571359201657000),(1641,1026919682631073959),(1642,8412526040113757872262),(1643,869297544769167533),(1644,1135041812513841332),(1645,36876591447820373215297586),(1649,1121502422705234089),(1650,391858252256108566),(1651,563012083009675324),(1652,68727060684829),(1653,4612194984015327404061),(1654,75264192524147749270519960),(1655,1094478076094898346),(1656,6936818042713054355603),(1657,562997786405216281),(1658,1094477526137757831),(1659,792729753094504599),(1660,76473708765672976156090523),(1661,4464630029828476837910),(1662,626472622319213125289305907372),(1664,6936818046012461760659),(1665,76473708765688919074701489),(1667,1040432681274720431),(1668,69823878640316744065187990),(1669,7121285486749288890539),(1671,481918149437243418),(1672,544997681681326127),(1674,9298280542513306992820),(1675,9298280542513239957673),(1676,1040449723772100783),(1677,1121521114201645228),(1678,1139513522210095258),(1679,616567892008974100318041473176),(1680,1139543762806513837),(1681,4243233078744013488178),(1682,98967590600810),(1683,846779546028318867),(1684,1026919682631098536),(1685,409871001766641678),(1687,927840490828922958),(1688,8486430115490425069607),(1689,549472143847800858),(1690,102266259095598),(1691,8006841801074392891543),(1692,40213812364032602537367685725259186310),(1693,481917598943272974),(1694,4243237584543737667631),(1695,7600896313670597541946),(1696,1139544861982597307),(1698,481939042305957930),(1699,102266795712559),(1700,837769589873303595),(1702,1035926881885814886),(1703,1139544311555612853),(1704,9150620988537844391975),(1705,65289927305004256930644102),(1706,1139544311555645621),(1707,1121523315305357481),(1708,7158165463547801428106),(1709,576527830432333883),(1711,16711983320),(1713,1099011913835569335),(1714,124806113878154),(1715,3468402267055859392538),(1716,117655999504470),(1719,1116998273120706623),(1720,68723839295544),(1721,14831984719),(1722,4501492001575336108111),(1724,113811198754843),(1725,1094498968627724434),(1727,117659489140822),(1728,68727060275217),(1729,1121529912375124149),(1730,117660696887324),(1732,9335174031210079502548),(1733,1982587),(1734,626470506071704371203474423965),(1735,292768064666525721),(1737,35738289143856),(1738,121510196510876),(1739,544997683627786319),(1740,1139547611231649980),(1741,549472143847866410),(1742,8892357563211104788625),(1743,702631917728260184),(1744,4501523500931586908202),(1748,13825433678),(1749,121510598541406),(1750,1139543211641364653),(1751,614073270923579871696358178863),(1753,8412544060560386654376),(1754,7600923328665922953231),(1755,1139536614034866332),(1757,7084333430913241235519),(1759,1117019163908300858),(1761,117660630130774),(1762,76169041899118552712396847),(1763,806211407535628314),(1764,927827290380263451),(1765,1117010369157455950),(1767,927827291051507777),(1768,453131393819343980140637315086),(1769,1116992773615968284),(1770,1121528813870317752),(1771,2287652996710178045993),(1772,8966158054153451397289),(1773,8966081488009433268358),(1774,133051376877661),(1775,616566985831122729758635704488),(1777,1103507265045233832),(1778,8707655931444491026493),(1780,1035941177416278155),(1781,4722915986901679218735),(1782,55010847690423286205235254),(1783,4612235521361185693788),(1784,138554572234864),(1785,1080977168656080974),(1786,35738154827823),(1787,126458199982199),(1788,62128514523165),(1789,626472924218563568183016915128),(1791,7158178965549248299142),(1792,1080962878159519856),(1793,9003105606937009922230),(1794,9335174031211085889705),(1796,58035154740041742757576798),(1798,76472970657206052846985384),(1799,614076294640081489209449775166),(1801,7084067686645966045206),(1806,1026919682966642856),(1807,1049464069583937707),(1808,126456051982451),(1809,837768498281513083),(1812,869262905857409130),(1814,69520835524148247247929391),(1815,113262180917326),(1816,1139535513248047272),(1817,1116994970222714923),(1818,136351656632410),(1819,136351925100664),(1820,1139544862251032757),(1821,16644006008),(1822,15436046438),(1823,1094498966950027442),(1824,16913399937),(1825,102266796204086),(1826,1080966172666880043),(1827,1080963428250927248),(1828,126451824091242),(1829,8855364976073895190575),(1831,9335101946125633388713),(1832,1139543209829400749),(1833,102264782938136),(1834,1117024661198004336),(1835,1035927980054863896),(1836,8855473044873370263623),(1837,1117005967486820430),(1838,1116994972370542650),(1839,74961001559291693955268700),(1840,1139547609419407541),(1844,1135020366264770638),(1845,1859751),(1846,1135039057962598493),(1849,1135024764043100249),(1850,131947570085967),(1851,74962256181087484129296476),(1853,126458199466074),(1854,1135033564296872055),(1855,1035911484024758359),(1857,1117024663345487984),(1858,103366643761309),(1859,8929075414271926919334),(1860,74962256289203563610619960),(1861,1080969469859848256),(1863,6789212565475876470904),(1864,626472924476817994559859818664),(1865,9335174031208804188328),(1866,626472924476808980763803721880),(1868,131953878589552),(1869,8965959893569615552647),(1870,126456320450662),(1871,69521167673662056447795350),(1873,68727060783183),(1874,1022435325195247754),(1875,8966135552648190288023),(1877,136355684073591),(1879,1089984369185931345),(1881,1135009369000632363),(1883,599232500034174211926862971030),(1887,74962330076136975482208318),(1888,1117024656970113136),(1889,1117025764601946224),(1890,1080990362393010288),(1891,1090003066655006832),(1892,1089997567486255182),(1893,1080981566702403663),(1894,1040450275608486038),(1895,9335047913376606331069),(1897,4501487472134567878682),(1898,9335174031210079256727),(1900,9150553451042148909206),(1901,76473745663680668939780263),(1902,7674777891947433508999),(1906,76471679376112044857458838),(1908,9335174031210347692183),(1910,119310837670039),(1911,8855504605810728960144),(1912,8855000164164052926524),(1913,9187564043225643098295),(1916,1035937327380496551),(1917,391856602518593553),(1918,1080990368768385136),(1919,133048558133277),(1922,126458199466090),(1923,1035945572509343772),(1925,963872585039945786),(1926,131956832059439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff429c851d0d6d 0x3bc35f861d0c2e 0x7c06f805d1052 0x34428e811e9053) (w 0x174414843d0122 0x194a3f3c7e7003e 0x147c4b04829966e 0x1f9c00f809d0146)) (q (w 0x3e406b47e781be 0x263c52280a507fa 0x1f9c06f805d0446 0x1ffc37247e78c72) (w 0x7c02e880b0a3e 0x22844af46e58fce 0x34415a484b8fce 0x212c6df85710f5e))) (q (q (w 0x34d437280df01ce 0x7c28f87e71142 0xad60518cb481bf 0x1ccc39d8baf0e5d) (w 0x38ec75f46e58e7e 0x1bc402e8741060e 0xcd44ab47e781be 0x240447e81c0866b)) (q (w 0x7743f383350a3a 0xc1c315801f0cbe 0x17406f87410de2 0x46430980f2866b) (w 0x1d0419a806b022a 0x37c315879900ba 0x1f9a079c01f0a3e 0xcd607980c70fa6)))) (q (q (q (w 0x1941dc836d070d 0x127c250846f135a 0x1ed404587a90d9e 0x1de432f83c901be) (w 0x18c19a830f00ee 0x1e6407980c70222 0x9ec247406581be 0x3ce65e8cf48117)) (q (w 0x179a187c0051691 0x6841634335800a 0xe1e2af87da86db 0x179e11283f90a9d) (w 0x213a367cbab0551 0x129c4e447d38442 0xcc419684328fb7 0x212e0cb8d0e8fcf))) (q (q (w 0x201413780bd0551 0x4fc09d8131026a 0x21960518612900b 0x297a458c37706cd) (w 0x231e25681371d4a 0x8fc11180f910e1 0x23260f98d2890e3 0x1c443238b590de9)) (q (w 0x2436033893491f7 0x197c37887290f86 0x1e8a49ac7790f7a 0x3241a9494398ea) (w 0x254e675878c86a7 0x15221afc35f1581 0x255e2d0898312b2 0x52c0a2829f1181))))) (q (q (q (q (w 0x257e1648b4092b3 0x1e1a4c4c5210c71 0x254e34b878512a6 0x153620584170a99) (w 0x26ae3d1875d0691 0x2d324dcc0b31959 0x272619983310026 0x33c4eac0810221)) (q (w 0x27c62ba870893db 0x17b2505c2d31da5 0x3acc11a4a1f8206 0x1bda11ac6610ef6) (w 0x124c3cd48f791ee 0x1ca2520c7bf0ef6 0x3bc43c94a5d8b22 0xa4012843694bf))) (q (q (w 0x17bc2f887c294cf 0x2a8e2ba8c7a8bdf 0x2b063bc85710ee1 0x2bae3998be91861) (w 0x1cea57ec1030fd5 0x299c1b34aff947e 0x299e0688613086e 0x383a57fcafd15fd)) (q (w 0x15fc63d4b0f8206 0x45c4bb849e9623 0x45c2434b198206 0x1a546e48a0a963b) (w 0x284a505c7730ef6 0x40c4e24a138206 0x2c860818a0e938b 0x297a593c1030939)))) (q (q (q (w 0x2c8252fc73305a2 0x27c43de4b3788da 0xe2c156849293e3 0x2d1e0678b4a855b) (w 0x273e0818047139d 0x83a532ca650d3d 0x193a5a4c653032e 0x2d9e08a8b59811e)) (q (w 0x2e4e19e833f0905 0x147c69a8b67090d 0x2d9e39781030556 0x19643238b110cad) (w 0x2bfe0238aff03ba 0xfa457f8b490f25 0x45428d89dd14ce 0x121c420846d020a))) (q (q (w 0x34d45b389771726 0x2bfe08182ab0a3e 0x192a4fcc10313f1 0x11b44fc8b49822a) (w 0x2d9c57f8977090e 0x1124089866c95ff 0x40c3a08977093a 0x121c08b8afe96cf)) (q (w 0x19840ee823495ff 0x1efa11ac2ab008e 0x1e6c28d89dd1252 0x21042368aff0ef6) (w 0x2bfe0818b930556 0x1c025cdc6210869 0x13bc5714ba18afe 0x273e2f789ce974f)))))) (q (q (q (q (q (w 0x1ce21a7c103069d 0x27c25d4c7410ae2 0x24d25d6ce5511de 0xaac29181150b12) (w 0x2ebe0828a66926b 0xb442368bad126a 0x2d9c4e78b93090e 0x11b452f848708da)) (q (w 0x484177493595fe 0x48e08185ef0246 0x121a156c5050559 0x48e49a8aff0246) (w 0x1a82177c3f90451 0x1cf2282c7b9036a 0xab439d45ef98d2 0xab6168872f0e7a))) (q (q (w 0x28fc11b817d0969 0x11c59384071062 0x1e842e385c50a0e 0x8de29b88ef0d8e) (w 0x28fc0f181150cb1 0xaac42082370f72 0x21042c282ad0bde 0x2bfc23684870556)) (q (w 0x15fc37e41238246 0x15fc38442378ee2 0x357c4ad42ad8f5e 0x17c42fa873c880f) (w 0x48e58e8aff0246 0x12d62ce84cf0a8d 0x151c2a4829305dd 0x1c2a283ca310b42)))) (q (q (q (w 0x191a2e2c7b10afe 0x12d421945c78afe 0x1e546b9876c896b 0x127a091caff0246) (w 0x40c54b45ef8206 0x210423687bf0716 0x2bfc3e2879b0556 0x282a091c1230ef6)) (q (w 0x1ec2363c2ab1082 0x25dc24e49358ae2 0x11b4091843b0206 0x256e2368b268247) (w 0x48a090c12108bd 0xf1c3ca4123963a 0x2e843c849cf8eda 0x297e2bf87109417))) (q (q (w 0x1a543b982cf1095 0x2992425c72f1b92 0x2996081804718f6 0xd4c21a80d11699) (w 0x14d44a385d0952f 0xaac4508d5a928f 0x15c43524aff8206 0x2bfa454c8a9059e)) (q (w 0x2e743d74aff9022 0x1ef40748250963b 0xd6c40042518d4a 0x374c0da89f09003) (w 0x228402385ed1c6a 0x10da0dac1030556 0x299c06880fb1bd2 0x121419e81b50bdb))))) (q (q (q (q (w 0x212c28d8639153a 0x34d41a9889d08da 0x6d608182ab0a3e 0x40c63d89b30f79) (w 0x40c5f4849c9367 0x24be72d892e93e3 0x40c236872f0226 0x26cc3f58b1c96cf)) (q (w 0x11b4575810308da 0x2d9c575c113113a 0x146c31c8a9707d2 0x22840918047036a) (w 0x148c69a41b58556 0x212e08182ab1096 0x374a5b3c1031ced 0x2d9a5cece551bf2))) (q (q (w 0x162c2504ba1913a 0x249c54286a50d42 0x40c15588a1008e 0x1a3c6fc873c975b) (w 0x34d408c87cd175a 0x22741558ba10a46 0x1e525d0c1031096 0x212c5d087991b2e)) (q (w 0x315434a484b8206 0x299473a4ba18eda 0xcf42f688111742 0x2a7454b848507d2) (w 0x48c236884b0c72 0x6d41a9889d0556 0xd6411c892e9097 0x11b43b7872f06aa)))) (q (q (q (w 0x1ae2497c1030902 0x299623686b998f6 0x26aa5d6ca431ca9 0x34421b83591486) (w 0x120423f846d175a 0x11c497889d14ca 0xd6411c89f0925f 0x11b4497878f06aa)) (q (w 0x212c24081b5113a 0xb643bc41b58246 0x2bac44e87710206 0xfa442588a1008e) (w 0xaac0da8639152e 0x2d3404f854e836b 0x24d43e14239886a 0x212e15588a885b3))) (q (q (w 0x2b12454c33d1585 0x134421b492f81a6 0x90c5ba44d181a2 0xe1c26784a3086e) (w 0x181c2688515112a 0xd4c2ac89830b3a 0x17b428a854889a3 0x15641a984d10c72)) (q (w 0x6d415588a90c0e 0xfe436849358246 0x21cc31c8c570a92 0xaac49a835509d2) (w 0x15642ce8d5f0c0e 0x1cf20dac123036a 0x8a2368c5fd0c02 0x2a7425182ed0bda))))))) (q (q (q (q (q (q (w 0x18e42a383f90a92 0x48c0da82ab0a36 0x135c54b45ed9152 0x249c24f49358866) (w 0x127e08e8103117a 0x17b60da85ed08da 0x26ae3cc85f70f29 0x18e45ed82ef0a8d)) (q (w 0x45c0da42ef8a46 0x1de22f6c5ed152f 0x288c29a4ac38bf2 0x17e46314a2389ee) (w 0x2bfc51181f903e6 0x12f428d88a9184a 0x17b42b082110b92 0x21e22e4c1b50246))) (q (q (w 0x147c2e4891901a2 0x17b410884bd036a 0x24d44ee45c98246 0x27c45ce89b28bdb) (w 0x17b41f48ba10236 0x11c23688bd00ba 0x40c0da85c90556 0x17e448045c99152)) (q (w 0x172654b85c88bdb 0x13a426786710691 0x38c458586390756 0x357c2ce89830a0e) (w 0xaac0da85c90ab2 0x227424e41b58246 0x6d421d846d0206 0x1726618872e899f)))) (q (q (q (w 0x6d2338c7f90e79 0x94456147f9966e 0x40c23687f90bf2 0x36aa128c4cf022e) (w 0x6d412887990bf2 0x147c61c42518206 0x251c114859b09de 0x22542a3823d07f2)) (q (w 0x128c155851b0c72 0xeac1d281230ab2 0x6d41288411090a 0x40c368849c8453) (w 0x11b40da843b0452 0x17f428287748453 0x3b54644449d964e 0xbbc29182890c72))) (q (q (w 0xbbe2ac80371c72 0x1272267c9730c71 0x10ec2368229006e 0x12760da82510246) (w 0x15fc76a826d0e01 0x13ac0c287910c72 0x2e0463c829906a2 0xdc71c82f10f2a)) (q (w 0x128c24e876d0452 0x15640da8411008e 0xaac450812304a2 0x22d4494879e8453) (w 0x8a41aa878f0ede 0x48c155846d1142 0x40c0da8251089e 0x6d62bf868a8247))))) (q (q (q (q (w 0x8a619c833b0905 0xaac09184951391 0x17ec3a14123883a 0x31ea128c8970f96) (w 0x36fc28f849d8ffe 0x88c4ef45058a36 0x1dea189c313134e 0xc1c58a462f8c5e)) (q (w 0x21e63f582ac8ff3 0x225e3cd85f50e65 0x22d631284ef1bbd 0x107406888711811) (w 0x1c644fc86489203 0x87c0cd87e09233 0x30e061897c9253 0xb0a2e4ce5b0b91))) (q (q (w 0x192a494c2c51252 0x251e397893593f2 0x1c643918aa30de9 0x206c51c49b38e52) (w 0x277e0818b9a9393 0x2a5e0b680d312cd 0x1c643918dbf0939 0x40c1288e08893b)) (q (w 0x127415983131022 0x94431c89790a3e 0x2462128c1230a36 0x1cac2fa846d022a) (w 0xc4e24381230e26 0x19cc51781150aa9 0x1efa24ec72f0dfa 0xacc43c8c7b10c6)))) (q (q (q (w 0x27722aac10312ee 0x25dc2aa83e9141e 0x11b4442849d0206 0x44c28d8b930a3e) (w 0x3444f4449d890e 0x2e4c24e8baf0446 0x146c31c82510626 0x29444f44251890e)) (q (w 0x147c6f586e28627 0x1e4439987990ae2 0x28f224ec103112e 0x15560818733060e) (w 0x165c16081ab0a69 0x2e9c5c089ff05ce 0x88c4c789a70626 0x147c37185550e02))) (q (q (w 0x2cbc24183a50756 0x1c743c88897093a 0x146c31c897904a2 0x45c15984870246) (w 0x17cc3bd4251890e 0x1bf42f186728627 0x346c0b182688907 0x290c392449d8446)) (q (w 0x4544938b188aab 0x946128848708da 0x2bd22fac9270bdd 0x3c45fe487981e2) (w 0x24660d08132912f 0x10444ee49e9858e 0x9d42c74a2f8816 0x1ec40ab870a8b1f)))))) (q (q (q (q (q (w 0x10844c18d1e947b 0x26ca210c40b082e 0x1c82562c8430202 0x1552575c7231622) (w 0x210c2368b3713ea 0x210c5628aeb0ab2 0x1c6438e82510202 0x26ca080c1230dea)) (q (w 0x1bd438e8523142a 0x2d524d9c7290bf2 0x2d3422f80050172 0x18e4517862113ba) (w 0xe2c450846d1366 0x48c38c871d0e46 0x40408b81031152 0x167426685068c43))) (q (q (w 0x10ec08e8d3e8a0f 0xbbc50a8aeb0a0e 0x17f42ac87190e3a 0x48c12880370e4a) (w 0x1bd40808621022e 0xe3c32941018246 0x17243f781a285df 0x29920d1c1030ef2)) (q (w 0x279c3ca438f913a 0x40c44e846d071e 0x146c23681a3175a 0x75c257858e871f) (w 0x1bf43b88d310b22 0x204444e872f0ef2 0x1ac1e886308a0f 0x2634529810d00e2)))) (q (q (q (w 0x13dc32c818f0282 0x24240eb81dd0a6a 0x40c00d83ab074a 0x227463d873b0f7a) (w 0xf441f9458f9022 0x23a4529807100d6 0x194c0c78141131a 0x75c0ee853509ee)) (q (w 0x163c3cc87331212 0x147c00d85070202 0x12141d283ab1152 0x22741288639153a) (w 0x1c020c7c103071e 0x6c283818f1bda 0xe94408889d0a3e 0x18e454e84850756))) (q (q (w 0x63e0818251071e 0x39d4408889d0d71 0x11b41c7818f0346 0x1c2c182873c831f) (w 0x221428f88d91486 0x397a0c7c46d031e 0x22742368113022a 0x1b120c7c18f0206)) (q (w 0x2fa428441a38206 0xf4645e8b66871f 0x63c236851f093d 0x2fb44d08c80893f) (w 0x16dc33b44f785c6 0x11b41e845078cfa 0x163e0c7811b0a36 0x288c0fc81f315a9))))) (q (q (q (q (w 0x355424283a50756 0x21b431c8a2f0a4e 0x163c2c8c25105c6 0x22a4080818f093e) (w 0x23220c7c18f022e 0x21dc088449f83f2 0x17260c38a1c8b1f 0x101c2298a510b1d)) (q (w 0x18e454e85470d92 0x1564080851f0a46 0x163e128818f1152 0x1f8409d8071024d) (w 0x294417481111326 0x151c36489570946 0x219c5178895165e 0x256445485590a36))) (q (q (w 0x1886128818f0202 0x4ea210c4110841 0x22403586b980e2 0x333c1a881ff0316) (w 0x264c35c41ff899a 0x1b243f08a510222 0x237c0ff88950a8e 0xba41728959024e)) (q (w 0x188429385590946 0xe942ac858f198e 0x4042108485075a 0x128a0ffc251031e) (w 0x18e451788951c1a 0x9440c785590202 0x333c74843ad9152 0x102c25182e90843)))) (q (q (q (w 0x260c14a83ad096a 0x7fc2298d5f0c0e 0x9440c785590202 0x101c20584b483ff) (w 0xeac56888a90946 0xdc1718d4110da 0x63c2ac810103fe 0x36443941ff84a2)) (q (w 0x13a4651863912ae 0xbac4368ad10b3a 0x21b41aa84810ab2 0x414553429585d6) (w 0x260414a82930a62 0x126443683551946 0x7fc240847f05d6 0x944080818f0ab2))) (q (q (w 0x1ca42fd85048203 0x11b42aa87130e32 0x48c391871d0e32 0x40c2db87ea831f) (w 0x33d44f7894c83ff 0x33bc02680d7034a 0x179c4d38211076a 0x33ba06bc51f10ce)) (q (w 0x240214ac3b5009a 0xeb6080818f152e 0x303c10882950ff9 0xeb431c8527134e) (w 0x63c06b8223083a 0x135c5aa40d78202 0xfe405b85e7118e 0x35c002800b07aa)))))))) (q (q (q (q (q (q (q (w 0x17e402e40b78202 0x40405b81030e52 0x22a42c840d78246 0x17445e851b0a3e) (w 0x40c05b810101ae 0x40411182c3020a 0x94405b80d705c6 0x11b450784d0816f)) (q (w 0x48c4218251016e 0x18e452740d78206 0x22842ac846d01ae 0x1c6438e87230716) (w 0x40c0918251016e 0x18e4130889481af 0x181c2ce84e910e6 0x35c240835515a2))) (q (q (w 0x94405b85590202 0x333a06bc1230e3e 0xa5417282e9093a 0xfe459c8a97026e) (w 0x2ce431c85591ac6 0x32242918ee8831f 0x1c942fe814d1a6a 0x63c06b8289006e)) (q (w 0x94408080b70ab2 0x1d6205bc1030246 0x1cb418285fb1546 0x3c009898f0d5e) (w 0x1d9419983310012 0x1f9c090848481af 0x35c19c833b066e 0x1c5c11485470ab2)))) (q (q (q (w 0xccc198874f0e8e 0x30ea05bc123016e 0x35e05b89dd145e 0x4062ba857b0f8d) (w 0x404386856f0e1d 0x48608184228203 0x22da0c7c1030941 0x40c23442118206)) (q (w 0x94608184288453 0x11aa1d6c1030849 0x40c1db43d58206 0xee608183b8876f) (w 0x229a1ddc1030775 0x40c46b44238206 0x10a60818a32884b 0x2aea00bc103002d))) (q (q (w 0x40c15744698206 0x6e081801a855f 0x2c0200ec1030039 0x40c513446b8206) (w 0x12660818c7288ff 0x34d224ec10314e5 0x40c6b344a18206 0x1346081862c896b)) (q (w 0x265a282c1031619 0x40c3f445558206 0x536081814c8b1f 0x26b2213c103084d) (w 0x40c4df45918206 0x176081805c8bcf 0x99a06fc10301bd 0x40c00f42678206))))) (q (q (q (q (w 0x162e081858a803f 0x1f22032c10300c9 0x17f42f987c1006e 0xdce27783728207) (w 0x50c277829914f6 0xccc4aa45fb806e 0x156428583490c43 0x151a316c85713fa)) (q (w 0xf401846b990ce 0x1b1610e8e8e807b 0x23323f4c4771425 0xe2c3f447eb8166) (w 0x7fe23b81fe8fd3 0x2b723f7c5df0381 0x1ff661582e30526 0x1ff4149886d050d))) (q (q (w 0xa1e61582e31866 0x2d4a43bc0250669 0x17ba453c24f0a42 0x46432e83c91dfe) (w 0x1ddc2ed81130d46 0x91c66c48b7914e 0x1e5a463c9f51baa 0x20c439348c988e6)) (q (w 0x237e23989f891af 0x45c3518df90eed 0x6a453c797114e 0x17a42f188e98a46) (w 0x1cfc1278b531213 0x229e45b8681114e 0x229c45bc51b0f81 0x1682453c24f16a6)))) (q (q (q (w 0x10024aac283171a 0x176c53a4957881a 0x70a4c0c1e30bd2 0x2d740a786ef120a) (w 0x17a40f1898104da 0x241632e88a70e1a 0x13ac572836509bd 0x260663a88e886cb)) (q (w 0x1cfa45cc0cb1171 0x1c342ed814d03be 0xa341e9498d914e 0x303c1368acb03aa) (w 0xf4e00280d302ce 0x75404482630075 0xa3c5bc819d00aa 0x229c38683d30506))) (q (q (w 0x107c1f843d38f4e 0x2a3c3c443f1880a 0x229c38683e9083e 0xa3c6ea44058876) (w 0x270a20fc36f18b6 0x2bda4c9c5e1080a 0x13b4537499781a6 0x17ba4d6c5a50b42)) (q (w 0x2de24d9c3c308e2 0x4b412089bf80c2 0x6c1368b5d04d6 0xa242f485db029a) (w 0x22ea4f3c8a70e1a 0x8445bb49f58a46 0x176c0a688e8941f 0x229c386873f0bd2)))))) (q (q (q (q (q (w 0x92c5078ac6942b 0x176c39f814d0036 0x10ec2f488a70e1a 0x283c4df8a46941f) (w 0x22ec22784f30b3e 0x176c0a6801b142a 0x1cfc14485290bd2 0x279a4dfc8a70e1a)) (q (w 0x53400d826d02ba 0x1c3414485e90bb6 0x28c429480d1114e 0x27d4453870d0e7e) (w 0x17a42ed814d0036 0x279e453870d0e7e 0x22ec507c0d104d9 0x279c4df8a1502ba))) (q (q (w 0x1cfc0a6801b0512 0x17a4453870d0bb6 0x176c02e873e937f 0x26fe4df88a70e1a) (w 0x26fc4f3c51f0f81 0x176c39f814d0036 0x26fe453870d0bd2 0x169250ac0cb0c39)) (q (w 0x34445d442f885e 0x288e453870d0a46 0x14945aa8409023d 0x22ec511826d02ce) (w 0x288e453870d0a46 0x10d250ac0d31429 0x25b43b087a715a2 0x1c34511826104be)))) (q (q (q (w 0x30d2513c9f5114e 0x264513805b1156 0x26fc2f4822f0146 0xa341418b7904e2) (w 0x16e453870d1446 0x1c341378a1513e9 0x21cc27949f5914e 0x74c052861290e7)) (q (w 0x98c09888bb16fe 0x16c4fa816902ce 0x229c3868a230ec2 0x27d61648c3480b7) (w 0x78c27c80730cb9 0x18743e0831903ae 0x66c1748d270a3e 0x9c42f485db00b6))) (q (q (w 0x288c146828316f2 0x16e4df88a70e1a 0xe9c131882307bd 0x1541e981d50372) (w 0x75c0f1865d00da 0x176c28f87c10632 0x6744df82710bd2 0xa341418b7900b6)) (q (w 0x22ec453870d1446 0x17a44fa85250a46 0x16e4df8a2304e2 0x1b604385251d5d) (w 0x1b432e81e707a5 0x2de429188bb0782 0x1c34511828d0506 0x23242f7406d914e))))) (q (q (q (q (w 0x1b402d87c90bb6 0x78c3e0406d80f6 0x6761108cf0810f 0x1cc28f80870cb9) (w 0xb240cd819d0c3a 0x20c418a86a30e4e 0x17a42ed8319071a 0xa341418b7904e2)) (q (w 0x26fc453870d1446 0x1b6036805b0f92 0x9c44df85e913e9 0x13e439340739446) (w 0x176c18c883103ae 0x1c3451182710bd2 0x16c3e489bf114e 0x235a036c07300da))) (q (q (w 0x16c3e4806d0336 0xa0c5bc82710bb6 0x229c3868a23051a 0x148c755405b937e) (w 0x377202dc05b00db 0x844593865d022a 0x1e2462d80738bb6 0x229c38680bd01a2)) (q (w 0x1c3406888bb116e 0x110c3044087914e 0x176c593419d8892 0x222465f811087a7) (w 0x229c38680870bc2 0xef453343df88e6 0x264c07383bd8c26 0x22ec21b879708e6)))) (q (q (q (w 0x10ec04388a70e1a 0x3abc1dc44f9867e 0xd2c1ae80630eee 0x1c3455f8437047e) (w 0x1e22304c087114e 0x10ec453870d083e 0x23c3048726883f 0x16c37789bf0cba)) (q (w 0x107c45c879707be 0x10ec453870d09f2 0x11f464343df880a 0x161c34081130d46) (w 0x10d446387c70892 0x21c4df85e1083e 0x10d2202c5bd0876 0xf7c20288bb150e))) (q (q (w 0x229c386808700b6 0x1c6c50643df8876 0xba42ea8b991272 0x3adc1378cd10a1a) (w 0x2e9c21b84351df2 0x1d843d388bb1d56 0x229c386808700b6 0xf7c3e484058a36)) (q (w 0x11ac35143df8876 0x1a8c07883bc883f 0x10dc21a8eb708d6 0x146c45d8eab12a2) (w 0x16c4df84050f92 0xf7c453870d010e 0x8fc03e861c877b 0x16c453870d0b5e))))))) (q (q (q (q (q (q (w 0x2d52202c8bb010e 0x2502235c005146a 0x2da427ccacb0802 0x11ac75583bd0896) (w 0x16c04388bb0a3a 0x123a2c3c8a70e1a 0x2224658865d04e2 0x16c37789bf0bb6)) (q (w 0x107a304c8a70e1a 0xf7c4df860910f2 0x14742358587023e 0x229c386808700b6) (w 0x269430e43df9176 0x16c4df831116d2 0x107e453870d010e 0x9bc1ed8d9d1275))) (q (q (w 0x21e43f8812704da 0xc4461686090222 0x229c3868087137e 0x1e9c568850b0896) (w 0xf7c3e4841f0ec2 0x22ec1de8eab08a6 0x1c34043841f09f2 0x3aac229844b114e)) (q (w 0xf7c3e488bb077a 0xc4428e846a8623 0x1c34043805b1176 0x1e22188c51b114e) (w 0x22ac18b43bd9d9a 0x26344df85db0226 0x16c37783110f82 0x2314491861c862f)))) (q (q (q (w 0xa3c136816d062e 0x21c453870d18b6 0x21c108843b077a 0xc5e188865d0f82) (w 0x17a42ed858b031d 0x21c48243bd8bc2 0xf3c1de87c7062e 0x1bbc18887c10cba)) (q (w 0x1c6a18bc9bf00b6 0x11d43e486a301ea 0x5b430e879708e6 0x21c3d3826d1a02) (w 0x6fc0c988a70e1a 0x34241368141029e 0x1e9c18c8b2704e2 0x21c4df85e90bb6))) (q (q (w 0x1f0402d86ef131a 0x229c38682c90622 0x56e6eb815a81eb 0xc640ad81970f75) (w 0x17a42ed86cb0f4a 0x16c377898d114e 0xb3418887c1097e 0x26fc07a87270596)) (q (w 0x1f044df85db0ff2 0x3d602d86ef0622 0x111c0ce847b1485 0x45408c86a30d02) (w 0x12fc3af87a5083a 0xc443e080f5062e 0x46462d415b914e 0xc5c0ad819d8f12))))) (q (q (q (q (w 0x3b340ce415b81ea 0x3d421d815b0eee 0x3ada07ac087062e 0x265c21b8435080a) (w 0x21c453870d0876 0x56e07a88bb00b6 0x56c18880730f81 0xddc500826c80e7)) (q (w 0xa3c0adc4370b4a 0x183c0ad419d88a6 0x3aac3e086ef137e 0x21c18880f51176) (w 0x16e453870d00b6 0x16c043c43b031d 0x1f040398777078e 0x287c02dc5db0622))) (q (q (w 0x10ec2f989cc80e7 0x56e0c982be81eb 0x1f1a165c3070aa9 0x442081c5f90206) (w 0x3c441242cd9242 0xd34672431181ce 0x4440738266862f 0xeea133c0b10bca)) (q (w 0xecc13383df80c6 0x99e18b834d0716 0x2c9a18bc75112c1 0x107e3368405887e) (w 0x300a23dccf50fe1 0x19b227cc733087e 0x13e627c85558232 0x161e110809d058d)))) (q (q (q (w 0x23322c5c3eb04a1 0x11dc26846098882 0x1b2e1f5826689a3 0x4c23a8c0df0e81) (w 0x9b413581670442 0xfac133873a8ebf 0x2d0c0ea42678e5e 0x1ce429282668f4b)) (q (w 0x22142918733110a 0x18642a748238e7e 0x2214050809f1046 0x12946a24823818e) (w 0x147c508873c904b 0x221429187390716 0x149439787330e76 0x1b2c3994831910a))) (q (q (w 0xeda365c73f0e76 0xe2c28d873d0796 0xd9467d8740914f 0x2c422e87329157) (w 0x25a439f80bd0cda 0x1c4c41880cd11a2 0x10fc5b2445d808e 0x22e621f85e6916f)) (q (w 0x1d0421d85511305 0x179467d8c5d0a76 0x2f433680b10bd2 0xfac27e87430e36) (w 0x1cfc39c84a70e66 0x1cf420e85210fda 0x1cec22e81930a3a 0x234439b88230d66)))))) (q (q (q (q (q (w 0x11c3898831019a 0x2c40b188aa89fb 0x1ccc25680bd0cda 0x14dc3658739083a) (w 0x13f43978831019a 0x1d0c239834e8d97 0x1ccc1f586cb0e36 0x208c359873b0e6e)) (q (w 0x1c4c41880cd11a2 0xd3e27e872f008e 0x17946bd84a51339 0x13f439781930e76) (w 0x11741a7873f0446 0x1c4c20e88231062 0x1a4a1a7c733008e 0x5a40b188e3035a))) (q (q (w 0x11764b38969076a 0x1cea27ec28d04d5 0x14aa365c7330716 0x208e1108a0d11c6) (w 0x10fc10289950e85 0x9ac020866d024e 0x20403e80790442 0x1c4c396811110ea)) (q (w 0x177c399834f008e 0x1c4a102c3b3110a 0x22ae39980470622 0x44c3258efb0cd9) (w 0x107a463c72f022a 0x1ccc34784750bbe 0x107c08c8946883f 0x1484463868f08ea)))) (q (q (q (w 0x99a20fc5df0e66 0x107c39c8733040a 0x1ccc02387130622 0x1ccc5b7873a840b) (w 0x1dc325806304cf 0xd3c455888b0e5e 0xd3c4558111040a 0xc460b18364840b)) (q (w 0x3dc10bc16b042d 0x88c4b3841d0222 0x107e1a780470e26 0x88c18b816b08b9) (w 0x11c389888512ce 0xd3c442841f02d7 0x11d427c8934883f 0x1c4c2ef80f10d1e))) (q (q (w 0xd3c0888733008e 0x11cc23a82e088bb 0x3dc58b8b8b008e 0x117403b8ba50c96) (w 0x107c39980470e26 0x259a170c2050e7e 0x3dc4188223042e 0x1cfc0238713083a)) (q (w 0x44210bc34f040a 0x1cbc10b888b02d6 0xd3c102873f05c2 0x81664183be82d7) (w 0x33c07b847b04d9 0x33c06486b2842f 0xdb40b5873105c3 0x1d0447b8686869f))))) (q (q (q (q (w 0x148c39c80bf0cda 0x344442851f0e7a 0x1cca20fc16b0e62 0x2f5c16488ef08e6) (w 0x42c0688885019e 0x1c4c396816b0e62 0x107c76a8743008e 0x147c30c873d0e76)) (q (w 0x2d1c08581711556 0x221402387130e5a 0x107e0b5873101a2 0x221428f8e8b11b1) (w 0x99c325445d88e6 0x2214031888700ee 0x1d0c22e873284cf 0x1ccc239894688bb))) (q (q (w 0x44426188890766 0x494111826d0fe2 0x5c42ef874308ba 0x11c389816b0e62) (w 0x20cc3a8445d883e 0x269438d8163030a 0x32c444483b31706 0x9b43f881110986)) (q (w 0x1cdc35481250446 0x1cc40b885df0e5a 0x107c023871302d6 0x1b2c443445d88ba) (w 0xedc22e841f0222 0x221c03b864b0792 0x1174442811100c6 0x11c3898b89083e)))) (q (q (q (w 0x1494397441f8e76 0x1174442841f08f7 0x32e423d8884883f 0x11760b58731083e) (w 0x1cc420f8cb904cd 0xd3c088426782d6 0x2214023871304ce 0x5ac398841f1972)) (q (w 0x39c249845c82d7 0x1ccc078868f08ea 0x1cec023871302d6 0x99e2d98a1e82d7) (w 0x8a21a7c46d13d5 0xe2c4d7441f88da 0x11ee1a687b488bb 0x2e7a261c38b07a9))) (q (q (w 0x147436844f98c02 0x1cfc48786f68d97 0x13e2418c6010e72 0x221e0a581450292) (w 0x13e2455c6010e59 0x25dc61685d105d2 0x1ce2464c4ef118f 0x284c34748d78c02)) (q (w 0x180439d48d98c02 0x248658d8adc920b 0xb12491c6010ded 0x180439f493585d2) (w 0xa3414184f89277 0x180437249479062 0x65c36585d90246 0x18043974123920a))))))))) (q (q (q (q (q (q (q (q (w 0x180439a46e58d96 0x24ec2ac8b6c92a3 0x10ec4bb88450a72 0x26366e186e5113a) (w 0x14524c9c50b15a2 0x8ec05384f9051a 0x22744bb88950a8e 0x167c1388947132b)) (q (w 0x6c433851b113a 0x210c2ef86d10a3e 0x22745b888c6928f 0x251e0d88946918f) (w 0x263456881231591 0x22ac443889d12ee 0x6c28d88d710ce 0x210c2ef86d10a3e))) (q (q (w 0x156469e893a8247 0x22744bb88430246 0x6c482851b11ae 0x48e2ef86d10a3e) (w 0x263625385d91ae9 0x235c48286e5108a 0x156449d86d10a36 0x231a4cec89d12ee)) (q (w 0x231e36885330a5e 0x1b4444e88c90a69 0x267446389931193 0x221c44e89770246) (w 0x146c46b88671156 0xe2c46c41238da2 0x11b42408843108a 0xdfc2e788c90692)))) (q (q (q (w 0x221c44e85350b2a 0x1b4448286e51156 0x25dc091850312e2 0x231c4a385d09193) (w 0x14ce368853312ee 0x231e2ed85d911b5 0x210c463869b1245 0x1a6e46b893b094e)) (q (w 0x2372463c6011b69 0x248a46cc5db0bb2 0x6c46c89a90fe6 0x15440eb85df0a3e) (w 0x156449d84a70b32 0x48c28188c90a66 0x146c46b889d12ee 0x370a46cc6d1120a))) (q (q (w 0xe6c0348ad116ae 0x83425981990732 0x14ec29e83290126 0x221c2de85db0bb2) (w 0x254437285291156 0x4ac46b893b094e 0x248c2ef801b032a 0x64c5e184f902f2)) (q (w 0x15642cc869b11b2 0x146c28f89050aa2 0x232429985650da2 0x25dc44e81230a06) (w 0x24e36588c680d3 0x129c03488dd1351 0x15442ac85991276 0x48c28188c90a66))))) (q (q (q (q (w 0x146c28f88d7120a 0x22744bb85db0bb2 0x2ae442240698da2 0x1a448283c10dca) (w 0x1b4429680688247 0x221c03483db12e2 0x24c36889771156 0x18c1db40698246)) (q (w 0x1a428f801a8127 0x1bda034c5df0da2 0x23da091c66d0166 0xfac1d6412b960e) (w 0x656266863882f3 0x1ce20ccc7e70e95 0x176c39d851b122e 0x10cc1a585df0036))) (q (q (w 0x34437b820d80d2 0x147c3008731086a 0xfac1f486d100d2 0x147c300820c8737) (w 0x1a421a80d11246 0x24ec2ac86b8841b 0xe6c44e84b392ee 0xe6e42283e90da2)) (q (w 0xffc30980d1062d 0x6c1388831146a 0x177c28d851f0b4a 0x25dc44e80691136) (w 0xffc51c884287ff 0x100400580a70a3e 0x1a444d840b1732 0x210a296c977113a)))) (q (q (q (w 0x29c0528a3b07fe 0x147c2e785630802 0x25dc44e80691136 0xfea1ffc6d10a5a) (w 0x14b62b183fb9876 0x1b2c4bb89fd0b9e 0xffc27384ed00d2 0x3622299c89d0da2)) (q (w 0x102c1fd80b710ce 0xffc27684e70a66 0x1b4403486cb12ee 0x265430343fb913a) (w 0xffe44e806912ee 0x2b6c1ff8a711275 0x235c31c85630816 0x13bc273834909f2))) (q (q (w 0x1b444bb85d909da 0xe2c44e88ab110e 0x263449d43ff920a 0x25dc44e80691136) (w 0x139c28d88d689cf 0x1434285890507fe 0x1b444bb83fb0a06 0x146c36843fb908a)) (q (w 0x6c425784c487ff 0x24546e184f9069a 0x129c4bb820d0baa 0x12cc1ff88d7120a) (w 0x12be368889d07f6 0x83610686c31b85 0x235c42284af0782 0xfec25983ff120a)))))) (q (q (q (q (q (w 0x2112257c6d1113a 0xffc48288d7041a 0x1b4444e83fb0966 0xf045738534841b) (w 0x1a425784ef041a 0xe2c1a786d1113a 0x21141cd85d9120a 0x140c54a890480d3)) (q (w 0x12cc1ff88d700d2 0x176444e884507f6 0x1c6a034c6e50da2 0x1a450f420d81f2) (w 0xe6e2d88a1e869f 0xfee07483850969 0x193a1ffc8850035 0x16d450f44af891e))) (q (q (w 0xc1c50f44b3808e 0x139e4078a1e898b 0x1e1c276ca430ed5 0x1e142c0870889f3) (w 0x16c61218a7e8a67 0x176c18c8253037d 0xb140c982538bd2 0x247a2dac0eb0dfe)) (q (w 0x13b2300c5e90bb6 0x37dc28d87870a42 0x3c434b8b7308ea 0x13b607586010b6a) (w 0x23a22dac3cf0bdd 0x13b66fb85e909da 0x19c1e58215076d 0x14843b5811d0ca2)))) (q (q (q (w 0x148c00d851b0f0e 0x13b43988df70bd2 0x55439842158f0a 0x146c3c381df03c2) (w 0x37dc10a85e90036 0xc8a0f0cdf70a46 0x16ac50f42158526 0xf2e2f88a1e876f)) (q (w 0x287a276c5fd0b69 0x154428445b583c2 0x68e0d1877c8be3 0xff2300c2c912f5) (w 0x11d46c2464f814a 0x5541e785fd0bde 0x115430341558efa 0x1ae6053822c8d37))) (q (q (w 0x20a2dacb090b69 0x338c69440838aa2 0x66c5f682410c16 0x1e3423e89528d87) (w 0x15945f646cb8d2e 0x7840d146d1828e 0x1e140aa8c0d00d2 0xb944cf85d082ab)) (q (w 0x20c60aa8d7e8dcb 0x210e5e98a471ba9 0x16d2422c2751195 0x16d63c48d691062) (w 0x1e3401b85f90f15 0x1a40aa87870be6 0x17e40d145b58b6a 0x7843c2851f1612))))) (q (q (q (q (w 0x5543c380370f16 0x307c10f8bc68347 0x9c47028858910f 0x22ae59882c2913b) (w 0x16d40aa889d0f0d 0x2474455489d8346 0x303407581e10dfe 0x55c35d889d11ea)) (q (w 0x146c43387831aaa 0x1e1c37f88310dc2 0x1a407585b502aa 0x20c60d18731181a) (w 0xb0c2a782b507f9 0x1e0c0ab891d113b 0x1b8442c851b10ce 0x25fc28f8b0b0abe))) (q (q (w 0x1bfc41882e90a1a 0x16d40aa878703c2 0x3ae0d18c0d01d6 0xeda0d1c40b0c9d) (w 0x78428f87851612 0x1e1c075878d0be6 0x38fc45540eb82aa 0x55610f814710ce)) (q (w 0x70c0e28a8d0911 0x7862f985e68387 0x124a244c4751425 0x124c384455f88ee) (w 0x1d743ea82808b6b 0xba470045e782ce 0x179e0ae85e705ca 0x3344700824304d5)))) (q (q (q (w 0x1f52327c15d0f46 0x108c3e246ff82ce 0x1e52418cec70f82 0x1e1c0318775177a) (w 0x20c435481111116 0x1cf437f89690f72 0x1ec432782df035a 0x154a2f3c5e702d2)) (q (w 0x59c0cd82bf04be 0x73408845538bce 0x1e8c2a98cd1057e 0x59c3ea85e702ba) (w 0x3b1c1cd87b88aa7 0x1ee21cdc7c10a46 0x82429187b119b6 0x1e541f585e90bca))) (q (q (w 0x259c3e086a90f0e 0x179e2a9826f0aa6 0x27ec327c8bd00b9 0x1a41cd46ff8aa6) (w 0x154c4b385e70dfe 0x187c3ea836c8737 0xdb61cd80c7019a 0x1e522a9c39b04c2)) (q (w 0x19fc3c3844102f2 0x1f0c05880bd01a2 0x88c76187c10736 0x18e44c7417986da) (w 0x684559816915de 0x179e0d0830886db 0x154c1cd875d1ab1 0x280c1258cb28dff))))))) (q (q (q (q (q (q (w 0x9940ae82bf0e36 0x5e42a9839b0f46 0x148c00187d512d2 0x1e52418c6ff0342) (w 0x169421d885998ba 0xb140d88e010312 0x20c413481d50432 0x1ec3c389690f82)) (q (w 0xe6c05880d10faa 0x68400181790aa6 0x15ec0a841798dfe 0x154e22087ea8737) (w 0x16a37fcb130cd5 0x10f459347c18aee 0x16c5488a1e8fd7 0x2a6a418c727008e))) (q (q (w 0x10f45b2409d813a 0xa340b0826c918f 0x232e1758e849193 0x128a46bc2eb1495) (w 0xba416048d98822 0xfac47c8c5c91b7 0x2c410485790d7e 0x88c110861d04c2)) (q (w 0x23761118d8b109a 0x1daa474c7d71bbd 0x1ddc3b98771186e 0x23de45d8d8b0eda) (w 0x16c44885790d95 0x23e621f863e8d97 0x752482c57900b5 0x162a48acb7d1a16)))) (q (q (q (w 0x384c398458b869a 0x237606688dc922f 0x24763cb8a610f25 0x106e510841b0ad5) (w 0x1b8a1c9c3d90725 0xf6637786e118ba 0xeb248fc30702d5 0x1cc2491c7fb1146)) (q (w 0x248c3c4878d0846 0x14741ec891f11ee 0x2c4104843b1176 0x210c068851f11d2) (w 0x108e11182610432 0x248e49b891f15e5 0x210c28f88e90489 0x91613082230432))) (q (q (w 0x15e17380570835 0x154044839300a5 0xc2c07c8d9d00d6 0x1f840cf8003017a) (w 0xd0c02b82450432 0x1f8421185a10ad6 0x8641118d1509de 0x237407c82611182)) (q (w 0x15648f8a1e80a7 0x22ec0348d8b07b2 0x2c428e8eed037a 0x2e9c21d803701a2) (w 0x147c029820d09de 0x99413082231182 0x1a402a405391ba 0x1e1a02bcd8b00ab))))) (q (q (q (q (w 0x53408185fd10b2 0x22ec02980b100ae 0x916068843b0446 0x15a185ce410299) (w 0xf9c57040579176 0x15c08e8c2b0646 0x15e1be84f30312 0x14402a8aa70615)) (q (w 0x3e403e8057077e 0x20242d088bb00a6 0x362c1ec82450b4a 0x98411180b10a4a) (w 0x15e06888dd0006 0x23041858e4f0419 0x14c46e82610c4a 0x34445d8d8b00aa))) (q (q (w 0x91602b843b0446 0x15c1228af30ccd 0x15e29280bd01a2 0x15a122c4910dc5) (w 0x276c3f040578a42 0x237407c82610432 0x43c48a85268617 0x99413082190442)) (q (w 0xc2c1888053001e 0x88c25688dd0006 0x1b2c50f430b81a2 0xc4648f80691b16) (w 0x1b8437683c71625 0x13fc18886df0cce 0xd9410687e1033e 0x2f406880030a4e)))) (q (q (q (w 0x15c1858069095a 0x86413288dd00a6 0x232c09340538446 0x1f840c481eb1a2a) (w 0x1ec0ea82810362 0x88c18580530342 0xc13282610432 0x237407c80bd001e)) (q (w 0x11642d1405380ae 0xd0425e83470972 0x2f4068826100a6 0x109c62e876c80a7) (w 0x14fc1f5891c80af 0x248c62e41eb9b16 0xc46370801b0617 0xd963e281df0e85))) (q (q (w 0x34521c9c2d70c81 0x4b21ecc28d09de 0xa341ec826d1a12 0x14c10c82230fc2) (w 0xf665e08688825b 0x36ca1f3c923164d 0x106e2c282890956 0x108e0bf85c91541)) (q (w 0x1e2c213c3eb1a45 0x2b0c01b831289ff 0x17261468dd88ad7 0x18960c088e11a51) (w 0x17ba2aec2830ab9 0x34bc36886cb9cd2 0x20260f481e5063e 0x24a40d186190a8d)))))) (q (q (q (q (q (w 0x30cc0b88d990ab2 0x93c61582e3050e 0x2024365830502d6 0x11c38c876f0bbe) (w 0x5ac08e8927022e 0x396c0c746cb860a 0x4742ef89270d96 0x147c182816b0236)) (q (w 0x87c52a46cb8a4a 0x7cc18f81f91156 0x210e28e8a089013 0xc3436f830502d6) (w 0x169470f8adc90b3 0x5c4191860708a2 0x10fc2248b090de2 0x7f433386e70876))) (q (q (w 0x237602386d705c6 0xdc474c2110dd9 0x2b7424f8d02922b 0x256c302449f85c6) (w 0x245424f81471156 0x47432286e70bbe 0xb8c0b8832311ba 0x23a224fc0470dae)) (q (w 0x5c4191849f1012 0x1b5c171811d0c8a 0x268224fc8dd008e 0x1b5c17188090106) (w 0x2e8c6154083808e 0x7f433382770106 0xc140b580470dae 0x3662041c24f061a)))) (q (q (q (w 0xb8c04186f115e2 0x5ac46e80470dae 0x20e186824f060a 0x20c3778c5d15d9) (w 0x237424f80eb0166 0x1b2c0fe866710b2 0x93c182830d02d6 0xbc2ee85d48107)) (q (w 0x9b408881b31376 0x14c2b1892b1dca 0x2b1c4d489a10442 0x45c2908289006e) (w 0x1b5c2ef805d05c6 0x3c41ec449f808e 0x177602386d701ce 0xb0c11082610465))) (q (q (w 0x8cc2ee86e28467 0x11c36b81710dc2 0x17762ee86e08467 0x3dc3718dbb042e) (w 0x127c02386d701f2 0x148403246058dbe 0x24ac08880cd00a6 0x8cc30282c30442)) (q (w 0x1bbc02386d70bbe 0x2c416642338dbe 0x10446242cd8622 0xc4605e81111256) (w 0x49419a89a50269 0x286c0b88cb90c26 0x1bbc36e8311059a 0x1b5c175849f02d6))))) (q (q (q (q (w 0x1772166c6e3008e 0xb3415c86e31972 0x1b7c02386d70466 0x12c43f642338dde) (w 0x88c65c85210c72 0x8cc36f80470dae 0x32e45db8d7a8467 0x1b82166c22312ce)) (q (w 0x11dc2f2830f1722 0x1a2416686ef0de6 0x3e453586ab01e2 0x1b5407380f70dc6) (w 0x1b8a166c0470dae 0x34437080b10616 0x14843f6430b8daa 0x31c068830b0dde))) (q (q (w 0xc2e36a80470dae 0x1bc406f816315bd 0xb1c0d6801109fa 0x24ac506822111c6) (w 0xc2c4e581110102 0x1b9c02386d70bbe 0x24aa008c6d50dba 0x272c08880811046)) (q (w 0x210c0088113017a 0x1b7c36e8233059a 0x20c02386d70daa 0x247c2ef814c8023) (w 0xb3628e8a8a8467 0xb3408e85eb0c8d 0x247c08b868b171e 0x20c00882330dfa)))) (q (q (q (w 0x8cc0418b968467 0xb3629282328107 0x1fc0e98adf0d6d 0x9bc10488f68617) (w 0x3dc35b816712ce 0x1aa4291830b0222 0x20c11980470e32 0x1c641198881059a)) (q (w 0x15a185c047059a 0xb1c02987790882 0x2c4354876b0bd2 0x25a43bb80bd0ce6) (w 0x1c640d0852301f2 0x33406386b7008e 0xb3411980830616 0x335c0ae8cd080af))) (q (q (w 0xf2a041c26d04d6 0x2d543bd876b0afa 0x210429287750ee2 0x9045d98e8f00c2) (w 0x32245ae815d02ce 0x161402b826d04d6 0x33da119c05d0512 0x23c465942cd84ca)) (q (w 0x6b46f982cd188e 0xc8c420877b0592 0x17414481e500c2 0x22e434a42cd8466) (w 0x2f408b876b0ce6 0x34bc2b2877b01a2 0x174144815d1966 0x13ca185c2cd0466)))))))) (q (q (q (q (q (q (w 0x9042cf837f0a46 0x23040f48b7d12aa 0x311c04f87470512 0x3b5417f431180ba) (w 0xc8c0948e870c72 0xb3418583110a46 0x1494119805d0512 0xb360a6801a8467)) (q (w 0xb3217fc5591341 0x2aa119c0570466 0x11441268415012a 0x8ca04ac56505da) (w 0x13ac774430b8bfa 0x50c1368aa106a2 0xfec1df4311850a 0xdf41ba87950fee))) (q (q (w 0x1a843928d39021e 0xac4135410f818e 0xb241798563021e 0xc8c6138edb15c6) (w 0x5fc0b181850036 0x1ee4188815d02c2 0x15c18587750e4a 0x3904119410f850a)) (q (w 0x43e11988bd021e 0x2b1a0c2c8bd0465 0x380465382f1143a 0x14942908e41073e) (w 0x43c08e82330eea 0x329a087c1850512 0x43a0c2c5211d26 0x38e2087c2330bfa)))) (q (q (q (w 0x18469782338aca 0x311402e42858512 0xc4628e810e8617 0x53219ac5f90cbd) (w 0x15c00d83110ad6 0x43e087851f021e 0x17f402e8ce30509 0x43c17181790a4a)) (q (w 0xc4602b82cd050b 0x32c452d8dfb0409 0x3be40b981b313b6 0x14c1368ee502fe) (w 0x1dd43ae85211352 0x22f41448ac70bfa 0xb8c43682850622 0x15c1664285821e))) (q (q (w 0xafa166c2851c82 0xb7464c81c70216 0x9a40ae816719aa 0xb3466b8083025a) (w 0xa1418582891182 0x13545004083821e 0xa16029826c838f 0x3a9a15fc289188e)) (q (w 0xdc096826b10ce 0xbf415f88371182 0xb36144810f0106 0x335416e889313ad) (w 0xbf401582cd0fae 0x43c14488c1057e 0x1474561410f8106 0x20e041810f00ba))))) (q (q (q (q (w 0x14342ea80b71139 0x43e1118a4505d2 0x387429a83db095d 0x6c0348cef035e) (w 0x1cbc3b7874700ae 0x165c1388a450106 0x219c087856d0a92 0x88c0a089e102aa)) (q (w 0xafe28e851b0a3e 0xb241738e6918cd 0x43c3bd85ab057e 0x20c28e872f0ee6) (w 0x88c43385490aa2 0x2e9c21684fc821f 0x1dc42be8ac10ed6 0xb3602b8a1e857f))) (q (q (w 0x34bc15f830b80d2 0x263c28f8155021e 0x20c111851b10ce 0x28ac3bc42bf8a3a) (w 0xafc2d5877b1672 0x20c397877300ae 0x147c08788ab0592 0xafe111851d10ce)) (q (w 0x19cc1458cbb1af5 0x12c40878d2f057e 0x146c28e886702aa 0x10e2087c2230a3e) (w 0xafe1ae83f90196 0xc46017802d12cd 0x6a1aec0271d35 0x6b404e437598ea)))) (q (q (q (w 0x333c42f439f8b0e 0x88c4b481ad0c4a 0x263a1e5c2430302 0xfee09981370662) (w 0x263a24fccef013a 0x161c050839f1aca 0xf2c1da44af8016 0xf2e111826b04de)) (q (w 0xad430c84d90b51 0x14257826f0796 0x39ac13744af8446 0x10dc6bd44d58446) (w 0x12bc17480f30b32 0x91c25e80070622 0x9bc13581810a92 0x27bc15440f38446))) (q (q (w 0x149c51b89970b32 0x12bc0b680f319de 0x91c13781810796 0x3ce111826b0a92) (w 0x12bc08780831bfe 0x263c198826f0796 0x37fa27ec22309aa 0x263c19884fd02ce)) (q (w 0x88c13783cb09aa 0x3446ed44d5895e 0xb9c29580f9019a 0x88c041814705d2) (w 0x2d6c0b944fd895e 0x92c094862117b6 0x18cc3bc45638286 0x1cbc69786730b92)))))) (q (q (q (q (w 0x148c290801b0eea 0x43c27e808300ae 0x13540668563017a 0x12bc06887ed0446) (w 0x33424f410f89aa 0x43e26a810f052a 0x1cc439f8c370e65 0x362c45d873b0e72)) (q (w 0x13560a38bc2895f 0xa5a142c28504d1 0x24ba27ec5e50bb2 0xa122b1c34915a2) (w 0x17260b0856d851a 0x2a5c15988870ba5 0x269c60f8639026e 0x17766c58295048e))) (q (q (w 0x22ac2ee836d04d5 0xdb60a38d8b19de 0xdb61b682e50565 0x17640b18abd1565) (w 0x6b469282c90bca 0x1922eec73b1b16 0xc2ec82b31672 0x17746c586391472)) (q (w 0xaca032c2bb06da 0x2af2032c06505c6 0x18c22eec5e50bb2 0x33d4135858701f2) (w 0xacc171873b0bba 0xb246c5806512d2 0x349417482b280cb 0xdb46c58ab302ba)))) (q (q (q (w 0x6c469245dd80ca 0xd740b38bab03aa 0x177407c80f70c62 0x1941b68d8b0576) (w 0xf2c2f389688363 0x1d646c580650362 0x574184896680cb 0xdb43ac819b1a4a)) (q (w 0x362c0328cef052a 0xa543ac83088363 0xaa22eecd8b19de 0x18e46bd89ef00ba) (w 0xacc1fd8b0b02da 0x17642ee896701ee 0x50414a83b506da 0x33bc0d888ab035e))) (q (q (w 0x9aa0d8cd8b00ca 0xa540d88cf5093e 0x127a032cd8b00ca 0xe7c0d241b1852a) (w 0x18e409b81690b0e 0xdb66c58aef131e 0xaec25b871b0565 0x58c1b68d8b0362)) (q (w 0x2ad425e8d28873f 0x2acc0b1839f0a92 0x9ac0d881ad0576 0x35ea1cfcd8b19ea) (w 0x1241cf86390c26 0xdb400581b10576 0x362c67a8ab304d6 0x6db))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,1026919682631073927),(6,1026919682631073931),(8,95662746624046),(10,657604719695413264),(11,836883134074858718549053702214),(12,727939572995843260595935985704),(13,11677450286),(14,807172572689278726433099333704),(15,9150666050926625734784),(16,126455515504777),(21,68915671629080378624761991),(27,139104932995265),(29,64986588856281901023961222),(30,4056972195766900522854823616430215),(31,118761685926041),(32,12416393279),(35,516155),(41,1121499123834839191),(42,105561304514607),(43,639039),(45,16241320050),(46,136352395354240),(48,1139516820946280621),(50,842273747578609770),(52,1572993),(54,136355683623031),(57,1089941486756053054),(58,7933036814230610911367),(65,12953509966),(67,14563672144),(69,4722911454161839267857),(71,562985691509022737),(72,117660630597718),(73,78620450742346),(74,5132066182200896750109936692953239),(78,103366643605651),(91,133605495595214),(97,1040450275608043655),(106,963870386017198219),(107,69521389061617488005497026),(111,9150620989088540393593),(113,38690238463189494776291419),(117,14362787926),(121,4929219813217606095775733791244423),(122,119305400967248),(128,136355683680375),(129,133053860028530),(135,133603213631566),(143,73148498557346151113310342),(144,531473140380483654),(145,7084369463005371957271),(146,968376736571383955),(148,103916131229862),(149,1116998272919207993),(150,76171514141193877023252652),(151,1116995522328051832),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,122105197422654854925770786),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,106115154051119),(168,70376932425787),(169,4612194984015260295197),(170,1094507213153018030),(172,1022381993511927846),(173,846779546229489707),(181,12885426239),(183,819750800968704134),(184,14429921343),(185,1035923583082487942),(186,74959009283906837427200087),(187,1035927981531652230),(188,1080966727188471920),(194,5132066186432210919250982914605224),(199,8590655568),(202,1908963),(204,14497112150),(206,75264487744112170787610774),(209,121510397894811),(210,95669055742090),(211,102266125508746),(212,102266259726474),(216,8965964399369407094918),(218,819740902075195420),(222,1089998668676251814),(225,72542412014225604791812110),(227,1080992017096958119),(236,8929061902373466005673),(237,8744238626131537256495),(240,8389328925),(245,73144366040767246130405426),(251,869293696008462448),(254,100067236323391),(255,4612167953620799184925),(257,1080969475564880016),(258,8154397743114857177230),(259,75264598406562216347639958),(261,851243555451494426),(262,9335079424828693086347),(263,355820107844632593),(264,7584022545),(266,1121502422705283248),(267,7932942225992777425031),(276,549489738181591066),(277,1089973376620331187),(278,1089971177462849682),(279,1089973376486105234),(280,1089973376620322962),(281,1139547611030102197),(282,76169927342866526766587951),(283,1035941176207663182),(284,73450582442805770187129014),(287,968376736503939206),(290,6419984899992422236206),(296,531472590289027094),(297,4390617853758443741226),(298,309520977762821076142776508458),(307,576525631207727166),(318,8929093428670369226921),(319,102814740168732),(320,58639839069354977142194310),(322,1121499123901980838),(323,626472924439766858985140256943),(328,7121285487298574753916),(330,1094478076094898315),(331,4722911454162846187575),(334,1121530463137374361),(336,968374536943911051),(337,1116998273120780440),(339,1116994424628682904),(342,126456051982442),(343,70376462540859),(344,806203161198420015),(345,2064507),(346,133605830647955),(351,8966158069548157690003),(357,549504033309073455),(358,70376932425806),(362,138551350722624),(364,1117024664419229808),(365,968376736504135827),(368,968379483135492160),(375,5313207278265648472111),(379,1139543211641249949),(381,1135012671898730652),(382,9187564022332975931565),(383,9335174031211018813617),(384,544997684231544857),(385,9150688575523980214422),(388,873798944500670602),(389,105561304514638),(391,1089989321216409735),(392,1094484123408851079),(393,138552290582606),(395,8486326530506415587471),(407,1080966173405634672),(410,136349106577424),(423,105561304514622),(424,1139547611231748280),(425,133605160050835),(426,9335079443521531822237),(430,1094477526070321287),(431,118761685901447),(433,1035945575865450695),(434,9298239982621621100591),(435,1035941177416278150),(436,1035945575462789254),(438,6899911046516069195899),(439,136355683942519),(440,851282596369686674),(441,1121528812863496361),(442,783688461932019768),(444,97318457401482),(446,136903225057464),(451,1139544310817661106),(452,119309226450998),(454,562985691710423069),(455,74959009171305850418708536),(457,5756032738067560767504),(458,13691871370),(459,9150666052579047956630),(461,576527830230720567),(462,702641815480746077),(470,531473140380483606),(475,576529479699882046),(476,43985767284750),(477,43435675926542),(478,4464648056321144791087),(485,1094477526070411414),(486,100617260572735),(488,1117024662808887388),(489,7986708568),(490,549489187821797402),(491,8412670175645416308881),(492,430850286021438318554980401178),(493,8892357580805304238225),(494,1022417731935420554),(495,78620383592518),(497,131955422773392),(498,9335174032308651581586),(499,64684615682816871951466559),(502,133055471313042),(503,1040449725516931207),(504,294664187425529203101050404882),(505,626456299680519723188659241094),(507,14563647579),(509,73449143448125039587704966),(510,117661972979858),(511,105565331505198),(512,133055135768722),(513,133055269986450),(514,70374918905881),(515,9187577558973267247304),(516,116010826260627),(519,1080969475363045439),(525,9187347844052834156712),(527,995362593965686810),(528,76473745663674068514472104),(529,42041886280970012701146392644845707433),(530,563000537063768138),(531,4243233078744281964594),(532,576527828351696951),(535,9187523502031762817175),(546,8120819785),(552,1139547609419415733),(554,9187505488733100589209),(555,1121523314298642585),(557,136354006220952),(558,36876480731318336772235290),(562,4501419935184466886730),(563,62266763908452683994365999),(564,8389263389),(565,69521167655635012883234963),(573,9150620954450769600583),(575,563014832191529022),(577,62266395009605503776464943),(579,16913244316),(580,50032745603101),(581,68727060783121),(582,9150665994845425426449),(583,576496490189807633),(584,517963990832963654),(585,481935743771074586),(586,13087727702),(588,8120893520),(589,1139516821147631786),(590,576523981403381822),(592,12483674158),(593,1139544860371943580),(596,66528238559257),(597,15369437304),(598,1982691),(599,8929260077250347794482),(600,8966153571994233585811),(601,70376663965755),(602,414381198463688730),(609,4501487489178541875226),(610,576527830432096303),(611,950361788171845811),(612,1134975281925840971),(615,9187577551823958278313),(616,601692661014597147454121156634),(618,9335142475223409205418),(621,76171219011314642461261996),(622,1040449725516800150),(624,102264246067216),(626,626472924366137526820678467778),(627,9150548930944343949374),(630,7584055313),(633,1080992019110232232),(634,1117024664621220008),(635,626472622282310604104041676952),(636,1080981572138270806),(638,554009278982619191),(639,614082941444634549489037434930),(642,70374851739677),(643,10201554968),(644,545000433883217976),(647,1085495067303846033),(649,138554573168812),(650,837771247731761298),(651,131957301805228),(652,138554371571884),(661,76169411027718040785748122),(662,5132066197919072448109942425632968),(664,1067478468093370536),(665,117659958960234),(668,4243215057748501389391),(678,1094498969097773234),(681,4464643538427195088921),(682,105562847576088),(683,100616656593031),(686,9187573055923462529205),(687,4612167953620597448730),(689,616563056268892237742038507655),(691,9335169527061367193780),(692,1117024663345430617),(693,1085480772847018062),(694,1121499123834757286),(705,123314861355260900778098742),(708,4612231019409349025851),(709,35667554893689309088047126),(710,15369625702),(711,576527830633734206),(712,43435675492366),(724,73450729886136376067539078),(727,69520134534379144305860742),(728,136904768463029),(730,6715029224029075980314),(735,37783470306985980824371256),(736,4612235521361185693787),(737,8929264569304701395113),(738,1080990366620901488),(739,819734305005428752),(740,1121499123834757255),(742,9298280542513307254996),(747,76473561164692741804105885),(753,508942495712141337),(758,1116994973847265323),(759,8590688336),(760,1103448437078818872),(762,1080977169931305052),(765,1121529364297031849),(768,103912103747640),(769,136355885244595),(771,1139547611231617208),(772,4464643538427194843158),(773,76473708765688919074701484),(774,8523368657783107240086),(775,101712409403439),(776,3350823),(777,118209782169742),(778,3187015),(779,1035908187906162790),(780,1859759),(781,14942313105852063088706),(782,1089951383434608754),(783,1080944184179867760),(784,16376553667),(785,3187027),(787,1103448436743397464),(788,702641815480746012),(789,1116972981198831736),(790,76473745663681218024734920),(791,9298086840439994327101),(792,80273610948714),(794,4501298320399321505818),(795,1121529913046393045),(796,1884387),(797,544971292731129894),(798,4612167936026263920666),(801,8486466157489234174016),(806,8389353560),(807,136355549552823),(818,684627416971264024),(824,8855301932278463569979),(828,1117010367815032890),(835,544997684231471129),(841,7084360467906450227263),(845,626472924476817982466171535513),(852,968376736504209471),(853,783706608773414958),(855,819735405792378934),(856,837749804301860922),(857,864771402066083904),(858,47833453879321),(859,927821796849270862),(860,1089987120515678387),(861,963869287847886934),(863,80273610948698),(864,102816686727315),(865,42041744304102182934816051328898687147),(866,73449032767664997121982584),(867,9298086840439994277935),(868,626471413319534461378024931483),(870,6899870495975064780863),(871,614076294750996169974489481358),(872,1139547611030061237),(873,1135006073687965820),(882,1139540460647653546),(895,6862873412937896820794),(909,76472970648196653763477643),(936,74961887183172657988239424),(943,58639802162356030840946826),(959,8523269561548874596490),(978,5111642646223656232253289531670670),(992,16241320039),(998,1080969473349263407),(999,43985767317574),(1000,62127709175878),(1001,76471457997163262328856714),(1002,1080966725309087856),(1004,4353895526037841174575),(1005,4464630041924447559750),(1006,1117024659184681049),(1007,1117012018828288152),(1008,1026919683100868776),(1009,72542633271594239006277657),(1010,1080990364070625361),(1011,14497276099),(1012,4612167953620597694493),(1013,70376865103959),(1015,580990743364321294),(1016,73147945028910507017592978),(1017,3800308532600855978026),(1018,623994321104969183787613618223),(1019,131951865233501),(1020,576522879072960559),(1021,4353895520541424082966),(1022,626472924439766858985140256938),(1023,105565599940671),(1024,8412683683695116361863),(1025,12483256427),(1026,74960559017599351705911430),(1027,105563586011200),(1029,136354878636151),(1030,896281202939060246),(1031,136353804632183),(1032,136354878374007),(1033,14563549263),(1034,102266258858047),(1035,96217603424391),(1036,1099011914909532372),(1037,8965991420966902775942),(1038,9298276039463032791218),(1039,4169256928722152669222),(1040,109962371203209),(1042,1022375945392742442),(1043,4464621029226359283768),(1044,113259362074705),(1045,869297544769192109),(1046,1080959577744744497),(1047,139104596893867),(1048,133053390258290),(1049,1121523864993988761),(1050,1139547611231568050),(1052,963850593868234838),(1053,136349643120727),(1054,950362337122140307),(1055,576496490458341424),(1056,16912957563),(1058,544971293200973879),(1059,1134987379708313724),(1060,1139544862318100657),(1061,74961887021007882399752251),(1062,100615448510550),(1063,9334894772295564476554),(1064,7158165463547801387146),(1065,797171222059499558),(1066,1085473625619234989),(1067,16980418780),(1069,1135024766056366199),(1070,1117010367546597430),(1072,1121496924475826326),(1073,68727396327486),(1074,968374537212289166),(1075,1974499),(1076,14315123807345938333762),(1077,16309330098),(1078,16980418748),(1079,1139516821147631770),(1080,8966085996559346000006),(1081,8855486620552029077654),(1082,864771402401169472),(1083,133055336538247),(1084,968376734759108743),(1085,102814740168794),(1086,968374534997622918),(1087,96217603424395),(1088,102816082477195),(1089,14430003350),(1090,105565331505215),(1092,968374534997680271),(1093,113811198787734),(1094,1117025761380720704),(1095,1116998272918937664),(1096,1089988770453708864),(1098,1139547611231699122),(1099,968376735967191175),(1100,9298028305192797995054),(1101,1139547611231748312),(1102,73450582433796920188559538),(1103,136351656714294),(1104,1523835),(1105,1089997560506671187),(1106,1134992872366907451),(1107,571986330537200291978720452622),(1108,14832705692),(1109,846779546229653676),(1110,9297942725251046023214),(1111,1134992875118403645),(1112,1049465170840576134),(1113,136354877939814),(1114,616566985831226315848868618414),(1115,62128246087705),(1117,133056343752823),(1118,16644964481),(1119,136347495669789),(1120,16711983288),(1121,35667554911710304667295782),(1123,66528037494863),(1124,1121496923871821959),(1125,139100771664029),(1126,531473140380385302),(1127,517946946456313882),(1128,864793943195304000),(1129,102265051635847),(1130,1035927975893524519),(1131,139100771729565),(1132,9335151501116710551708),(1133,1139513522008727722),(1135,576529477887713297),(1136,102816753819802),(1138,3947882487389488463886),(1139,481918149437308975),(1141,797171222059466766),(1142,1116998267818156087),(1143,563012083009683516),(1145,824243403734728790),(1146,851250702679785528),(1147,8929260077251287433266),(1148,684626314170916880),(1149,76169189644251362562154550),(1150,9150512881256066572303),(1151,8486186887577791709240),(1152,8966085996559346057350),(1153,7748497304351115518041),(1154,16241320023),(1155,463901001410535438),(1156,8522931752536239431705),(1157,35667111987164711735410735),(1158,4169446089253156413457),(1159,4243215040154167599151),(1160,85771571404816),(1161,1117027414004408500),(1163,7896071217903967928342),(1164,7158178969948368552070),(1165,118209849516210),(1167,12885418031),(1168,8929070911222122463402),(1169,7896071250343856119871),(1170,8486470663288824971407),(1171,131955220938833),(1174,1139544860908855483),(1176,12885909568),(1177,1080943079768596527),(1178,1139513521673158810),(1179,864786796167815192),(1180,118210855911559),(1182,7084252354570109820987),(1183,38690090871222506590363704),(1184,118211594215559),(1185,1080989809012834351),(1186,936862535503896711),(1188,968389382498336903),(1189,569510451012139955425099907114),(1190,1116998273120706712),(1191,7084387452663326171179),(1195,134706416476306),(1196,1121522214183026840),(1197,14832107608),(1198,1035947225669755014),(1199,6973445756352803037209),(1200,8486326530506415587462),(1201,601702334265841999153923293240),(1202,806210858115325990),(1203,1094477526070509718),(1204,1094477526070542490),(1205,869297544030929050),(1206,8929174493463661822102),(1207,139104059367485),(1209,75264635322574957832405161),(1210,70376328200271),(1212,133605831188693),(1214,1040450275608019079),(1215,1139544862318100653),(1216,1040393640692138040),(1217,136905573990569),(1218,118211594494102),(1219,73450730012249808406995078),(1220,1859791),(1221,16107135088),(1223,1094498968359362743),(1224,9150535403650169659421),(1227,972895730905047175),(1228,8375384821547146109007),(1229,1117012018358452376),(1231,134702725243050),(1232,1139544862250991793),(1233,1040449725517127830),(1235,1099011914909311159),(1236,8486331036855090684078),(1237,136355549028442),(1238,616566985757439349450776002744),(1240,828762947891437703),(1241,70374851731533),(1242,76471531802160004332847150),(1243,48383813738513),(1244,4243142982560129671193),(1246,3800425643785434161174),(1248,1121523862846480534),(1249,549489738181656602),(1250,68727396507707),(1251,102816619479187),(1252,73449401720558119835222150),(1253,113809789468811),(1255,131955220496465),(1256,517963990765592601),(1257,4706014259679983407852216439144582),(1258,113809789468807),(1259,869297544702107822),(1260,118761685926023),(1262,69521204589670402503540930),(1263,65289927034748691030958154),(1265,869297544769175725),(1266,1135007169910759478),(1267,133052651946096),(1268,58639802135330033620893830),(1269,549489738181656650),(1270,118211392782471),(1271,64986662719836433367130265),(1272,1116976279062282330),(1273,1121529913046130869),(1275,563017029738184778),(1276,70374918840337),(1278,1139547611231781084),(1279,73450729886136926427529384),(1280,1080992019110232231),(1281,623997044361407791257462669479),(1282,3948013104425213616154),(1283,69521167570066619963170950),(1285,126456051982426),(1287,118209849516198),(1289,414381198463688733),(1291,1094473127419191359),(1292,102264984510599),(1293,968369587530244159),(1295,70376932425790),(1298,1040450275608510671),(1300,62266099870727869073277062),(1301,544971293200973849),(1302,837749804301860987),(1308,842270998531358858),(1309,116011027513491),(1310,8855473083357954695207),(1311,68723839295536),(1312,1135020364117278746),(1313,7584055375),(1314,133605831123122),(1316,1139544862251253964),(1318,124806851911818),(1320,14564352151),(1321,95669055742095),(1322,810743601982406702),(1323,126456051982423),(1324,133603012305043),(1325,1139540462862344379),(1326,9150422765828649181232),(1327,1135007169977966695),(1329,73146948904731627220058258),(1332,9335174029561080512725),(1333,824254399454986286),(1334,1139544860908806301),(1338,833236304170303536),(1339,102816485294234),(1340,481935193277063238),(1342,1139544862049927341),(1344,563012080190840879),(1345,118207567044691),(1346,35738087718941),(1348,9335169527061703000269),(1349,1080963977804906559),(1353,9187564044322335940742),(1355,8966158069546815512711),(1356,1089989871509602502),(1358,1139544311555875029),(1359,972895730301067417),(1362,1139544311555596466),(1363,1139516821147566234),(1364,1089975025887764626),(1365,8929066404873044705419),(1366,544997684231462937),(1367,101167351947411),(1368,6936818042713524256939),(1369,1094477526137757862),(1371,1121523315305160857),(1372,481935193277063182),(1375,127008090284167),(1376,1117019165250478158),(1379,1121502422705299632),(1380,1139544862318362829),(1381,8929061901822569136274),(1382,1089998115900416135),(1383,1121523315238314134),(1384,9187505488733838868674),(1385,1040450275608289415),(1386,76472970675220451356410024),(1387,616564265785070719723181252782),(1388,626472924366146514227314466984),(1389,1139547609687875765),(1390,8929070911221921120426),(1391,842273746773524627),(1393,1121523865061089449),(1396,1121530463137489065),(1399,116009685147786),(1404,12214820918),(1405,68725584363585),(1406,4501487489728901693519),(1409,6715317473095985897526),(1410,963883580156223566),(1413,1139547611231781052),(1415,74960485185556822413017150),(1417,70374583304217),(1419,1094478076094660755),(1421,102816753819818),(1422,136354877857898),(1423,133605831155925),(1424,14563672156),(1425,475425498824765621633513734207),(1426,119311374639250),(1427,8590688344),(1428,70374650404881),(1429,1094478076094881962),(1430,842273196279382070),(1431,1121529913046163637),(1433,103366643761299),(1434,1117019161089728528),(1436,9335174031210079281335),(1437,1103514961828012178),(1438,7969961822627082592394),(1439,4501487493026295537711),(1440,4722659250934311739417),(1442,6899906535768877908119),(1444,105563652882448),(1445,873796744135131270),(1447,4353949574183386660902),(1448,9187311815255613735056),(1450,8486470663288824971398),(1452,62264992935439469585588271),(1455,118207634554970),(1456,968391031765778567),(1457,118207634554904),(1458,7584022607),(1460,599232499111764944048062873734),(1461,9187523499831867146419),(1463,3948013102774872055822),(1468,1089970077414260850),(1469,8412584591307564245127),(1471,968389380350853254),(1472,98967590600794),(1473,510089935692546072168654520454),(1474,102266795933759),(1475,4908912641489139218137072927146134),(1477,50582836994065),(1479,100061799694365),(1480,4501523518525920698394),(1482,3948013102774872154138),(1484,133055739748507),(1487,864790096045736000),(1489,101717040807999),(1490,864787345521631296),(1492,1117019164310954048),(1493,833262149740863630),(1496,118211594363033),(1497,134704335896755),(1498,138548934844507),(1500,4612235490020338933786),(1501,819750799357239312),(1503,16912711773),(1506,121510397894802),(1509,130305819533484),(1510,1139544858761191562),(1512,1139527816330961034),(1513,1121530463808970936),(1515,58639839069350577686372486),(1516,7084346957657390940312),(1517,1099011912761753775),(1521,8486321992267675230262),(1523,1116978479696125980),(1524,136349643128921),(1525,842274847292006575),(1526,1139544862250991788),(1527,837755298839748666),(1530,9150548933144977547322),(1532,1139513522210095274),(1533,1035933479626129471),(1534,118209245298823),(1535,7084369478404239851583),(1538,846779546028163215),(1539,864791194482761756),(1540,6752183951195412414550),(1541,105565330948159),(1543,968374537145409671),(1544,105565330817087),(1545,1135012671428460607),(1546,864791193677455376),(1547,842270998598467727),(1548,1139513522008596634),(1549,9298086840444423741521),(1550,1022384192871030826),(1552,1080981568514555993),(1553,788223404620783751),(1554,76473265980763713637466300),(1555,9187577558973266985127),(1556,837755300987248698),(1557,1139516821147680944),(1560,6174736449),(1561,9335174003719671251113),(1562,35738289143864),(1566,1139544860908757149),(1567,9187505488733570433170),(1568,131957033476281),(1569,139104060145757),(1570,16913465473),(1571,1121502422369714342),(1572,128106997809320),(1573,9297996744808886403130),(1574,32342566113845914806902847),(1575,1080977172481056822),(1576,136353804386393),(1578,50033282474013),(1579,70428415467721786926940354),(1580,117657945587801),(1582,517963990832963606),(1583,133606099534002),(1586,9187577548526832779416),(1589,70377133531216),(1590,481939042305916970),(1594,62126769504303),(1595,70374851805213),(1597,4722897966455654572094),(1599,131957301805227),(1602,73146875099735434166681735),(1606,74960522106096258035064984),(1608,1139516820946329776),(1609,1139516820879220912),(1610,963856092365529116),(1611,927827294809628700),(1613,132504037572671),(1614,1080970025589153966),(1615,68915745411550324989280394),(1616,7158178974346951868550),(1617,626472924476817976968210743453),(1618,569508637365048019613859307578),(1620,4353895520541424107599),(1621,9298194954321929101383),(1624,101167351849095),(1627,133602945056915),(1628,118209782366271),(1630,76171477315281164759933111),(1631,698125018626482258),(1632,950344741714362459),(1633,1089988768037789724),(1635,1099011912291958931),(1636,36573806464478319221088278),(1637,100615448510488),(1639,124806650757288),(1640,8412557571359201657000),(1641,1026919682631073959),(1649,1121502422705234089),(1651,563012083009675324),(1652,68727060684829),(1653,4612194984015327404061),(1654,75264192524147749270519960),(1655,1094478076094898346),(1657,562997786405216281),(1658,1094477526137757831),(1660,76473708765672976156090523),(1662,626472622319213125289305907372),(1665,76473708765688919074701489),(1667,1040432681274720431),(1668,69823878640316744065187990),(1672,544997681681326127),(1674,9298280542513306992820),(1675,9298280542513239957673),(1676,1040449723772100783),(1678,1139513522210095258),(1680,1139543762806513837),(1681,4243233078744013488178),(1684,1026919682631098536),(1685,409871001766641678),(1687,927840490828922958),(1688,8486430115490425069607),(1689,549472143847800858),(1691,8006841801074392891543),(1693,481917598943272974),(1696,1139544861982597307),(1698,481939042305957930),(1699,102266795712559),(1700,837769589873303595),(1702,1035926881885814886),(1703,1139544311555612853),(1704,9150620988537844391975),(1705,65289927305004256930644102),(1706,1139544311555645621),(1707,1121523315305357481),(1711,16711983320),(1713,1099011913835569335),(1714,124806113878154),(1719,1116998273120706623),(1720,68723839295544),(1721,14831984719),(1724,113811198754843),(1725,1094498968627724434),(1727,117659489140822),(1728,68727060275217),(1729,1121529912375124149),(1732,9335174031210079502548),(1733,1982587),(1734,626470506071704371203474423965),(1735,292768064666525721),(1737,35738289143856),(1738,121510196510876),(1740,1139547611231649980),(1741,549472143847866410),(1742,8892357563211104788625),(1743,702631917728260184),(1744,4501523500931586908202),(1748,13825433678),(1750,1139543211641364653),(1751,614073270923579871696358178863),(1754,7600923328665922953231),(1755,1139536614034866332),(1757,7084333430913241235519),(1759,1117019163908300858),(1762,76169041899118552712396847),(1763,806211407535628314),(1765,1117010369157455950),(1767,927827291051507777),(1768,453131393819343980140637315086),(1769,1116992773615968284),(1777,1103507265045233832),(1778,8707655931444491026493),(1783,4612235521361185693788),(1784,138554572234864),(1786,35738154827823),(1787,126458199982199),(1788,62128514523165),(1792,1080962878159519856),(1793,9003105606937009922230),(1806,1026919682966642856),(1808,126456051982451),(1809,837768498281513083),(1812,869262905857409130),(1814,69520835524148247247929391),(1815,113262180917326),(1817,1116994970222714923),(1818,136351656632410),(1819,136351925100664),(1820,1139544862251032757),(1821,16644006008),(1822,15436046438),(1824,16913399937),(1825,102266796204086),(1826,1080966172666880043),(1827,1080963428250927248),(1828,126451824091242),(1829,8855364976073895190575),(1832,1139543209829400749),(1833,102264782938136),(1834,1117024661198004336),(1835,1035927980054863896),(1836,8855473044873370263623),(1837,1117005967486820430),(1838,1116994972370542650),(1840,1139547609419407541),(1846,1135039057962598493),(1849,1135024764043100249),(1853,126458199466074),(1854,1135033564296872055),(1855,1035911484024758359),(1857,1117024663345487984),(1859,8929075414271926919334),(1860,74962256289203563610619960),(1866,626472924476808980763803721880),(1868,131953878589552),(1870,126456320450662),(1871,69521167673662056447795350),(1873,68727060783183),(1877,136355684073591),(1881,1135009369000632363),(1888,1117024656970113136),(1890,1080990362393010288),(1892,1089997567486255182),(1893,1080981566702403663),(1894,1040450275608486038),(1895,9335047913376606331069),(1897,4501487472134567878682),(1898,9335174031210079256727),(1900,9150553451042148909206),(1902,7674777891947433508999),(1911,8855504605810728960144),(1913,9187564043225643098295),(1916,1035937327380496551),(1918,1080990368768385136),(1922,126458199466090),(1923,1035945572509343772),(1925,963872585039945786),(1926,131956832059439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33d41b6887b12d1 0xdb603285b71b16 0x1cca1cfc4bb0a61 0xb8c2f285d9062a) (w 0xb2413880650b6e 0xdb46c580cd0362 0x225415443b58566 0xba45c0449f9aaa)) (q (w 0x127a298ccef1636 0x35ec44a89ef00ba 0x3e407b853107ba 0x259c1e581810566) (w 0x1942db836d076a 0x1964508d8b0bb2 0x6a081c10300d1 0x15642a340118022))) (q (q (w 0x55628f815486db 0x12821dac56b00d1 0x14503449f936a 0x15ae2ff87f88a63) (w 0x2cf22c3c30d0fe5 0x2e5402b45dd8fce 0x17ae5b780568bcf 0x23922ffc9b700ad)) (q (w 0x17e406f4605808e 0x16be00285ae81bf 0x2002312c00310e1 0x2e2c02b4633867a) (w 0x1b5600587d28d97 0x277236bc307103d 0x1f9c62b46df8fce 0x1f4e4368c248eef)))) (q (q (q (w 0x15a3ebcc4d00ad 0x332402b47ed937a 0xee0c5803a8fe7 0x99a3fccef31169) (w 0x1a43a842678af2 0x200619889ac8ea3 0x1fea404c5791199 0x281402b481f8afa)) (q (w 0x164e2fb85929047 0x35a2c7c5f70b1d 0xc1c6d740d78fce 0x15362a6889c906f) (w 0x2c3a3fac3070fe9 0xa4c04a484380d2 0x14b62ca852c812b 0x37a183c3071ba1))) (q (q (w 0xd0431940df8b0a 0x21661418ad88c67 0x11aa3f8c0f70fe1 0x5ac421446b8196) (w 0x316062819c9087 0x1c220cec5590a59 0x2ec40b452d93ca 0x1ef42d587ca902f)) (q (w 0x21c66b2889490bf 0x24c2443c6191af5 0x2d044984893862a 0xb8c57c8507113b) (w 0x17942ec82c30592 0x221a45ac2b300ca 0x362c20e888781ee 0x23162db86309173))))) (q (q (q (q (w 0x126c160895f1261 0x22d645c88b491bb 0x9dc1d683e912c5 0x6bc5858e3b0882) (w 0x17842ec82bb034a 0x2be405988b51b16 0xacc07c850700ca 0x179415985d911ba)) (q (w 0x22d6283806515f2 0xb0c16482e31139 0x17642838af9116a 0x227615980650bca) (w 0x46c16482971261 0x2be42f285d90586 0x6844388e3b00ca 0x22746c582b30336))) (q (q (w 0x3dc462887a852f 0x17642db8d9e916b 0x152c0d185d29173 0x9d42f882b31b16) (w 0xaec08d8931087a 0x227420e85e1052e 0x21c471d806515f2 0x362c159819b0342)) (q (w 0x362c44382c6852f 0x17c627586388a97 0xa5e20e82970a95 0x36c06c8607106d) (w 0x294c49881110232 0xb2417482bb05c6 0x1941598d8b0bb2 0x227414b85e50036)))) (q (q (q (w 0x10f445c82ee8a97 0x19457c82b311ae 0xa5c08c85e50036 0x362c5858e3b113a) (w 0x46c49842ef8566 0x152c45581af05de 0x1eba177c297113a 0xb94455454b8b6e)) (q (w 0xb1a443c2b3028e 0xc245cc2ef021a 0xd40b288b909ae 0x21ac6bd80070c72) (w 0xa5c443841d1b16 0xacc16082e901ee 0xb1c07c88b50176 0x6a01ac89d05de))) (q (q (w 0x16e438a40bb8a4a 0xd445041658eae 0x1d3c2db8758806b 0xba41728cce852f) (w 0x174c1d58b0a85df 0x13a417788878692 0x174a44ec55909d6 0x9d457c48b985de)) (q (w 0x17944c048c580ca 0x231431c851b1316 0x17842ec893e91bb 0x175428688aa91c7) (w 0x147405b88f50566 0x1764471898b0a3e 0x3ac4628d8b0bca 0x38f44508065006a)))))) (q (q (q (q (q (w 0x148c1ba898a91c7 0x15242a888e30a36 0x23146c585e511ba 0x1a7c2db869886eb) (w 0x2f342a8838e918b 0x228417185850bc2 0x46c026850704ee 0xb0c24d806515f2)) (q (w 0xacc1ba893105c6 0x23fc4c5404d9142 0x6bc45585230a3e 0x16dc08d850704ee) (w 0xb8c24d8af9009a 0xdd449888a10566 0xa9c415404d80ca 0x2dc0268a5a871f))) (q (q (w 0x46c1c788ab0a4a 0x362c450893105c6 0x19401a80eb0566 0x224a026c3750b0a) (w 0x17942ec82c905c6 0x128a1bac2711142 0x2b441ba8d990902 0x18e444e889b06a2)) (q (w 0x38ec44a85590666 0xacc1c3804d1142 0x19401a80eb10d6 0x1845e540359b16) (w 0xdd603381c4809b 0x197a1c7c5f900b9 0xe2c2fc8591023a 0x224c08e88fc9127)))) (q (q (q (w 0x1ef43cc85f90766 0x20c02e851f0de2 0x226202ec38f0c9e 0x173a1c7c1d71a76) (w 0x12f425d87a7016e 0x19411188a08c9f 0xb8c4368ad480cb 0x1a942fb86a09127)) (q (w 0x1c942fb87289133 0x17414484228bef 0xd442e144238286 0x13ae02e828909d6) (w 0x108a20dc41b00b9 0xddc0e3442389d6 0x170e76a826c838f 0x13ac31c8e9504f9))) (q (q (w 0x196a46ec05d0512 0x275c0fb88e380ce 0x20c0bc8c2b0036 0x23720fbc05d0512) (w 0x174144815d141e 0x23741198e0091bb 0x19c00d811b00c2 0x7dc02e82890106)) (q (w 0x9f40ae85c283ef 0x47432d427d8c72 0x7de2ef81f70b87 0x18420d84eb04f9) (w 0x8a213ec05d0512 0x1e543fb80e90716 0x1742c280831c52 0x1c942de80fd0bb2))))) (q (q (q (q (w 0x23ac00d40fd8bfa 0xa140bc8c2b029e 0x17414481f701fa 0x3f672085fd0bbe) (w 0x3f42fe81170d41 0x50c291885881fb 0x134c2d241f780ba 0x1840fb841a8453)) (q (w 0x106e0a684a083ef 0x1741448c2b01fa 0xa246498c2b04fa 0xa240fb427d80ba) (w 0x106c13e842300ba 0x12ac10641f781fa 0xa24142817f0b0a 0x106e0fb805d04fa))) (q (q (w 0x5b420d814d0d55 0x275c70e8b3301fa 0x5fc2c284ab0396 0x9f402e8289050a) (w 0x72c29381f705c6 0xecc13e81f7050a 0x5fe02e82890106 0x17d20e5cbb3184d)) (q (w 0x5fc07e8117177e 0x325207ec0830766 0x5fe0c78e7308d2 0x14d207ec11d01f9) (w 0xdf428d85191352 0x3f401b8289067a 0x147c07e41f780ba 0x7dc2098d3684fb)))) (q (q (q (w 0x1fe454980db0b3e 0xac096826b04fa 0x1614255828505fa 0x3f402e80370512) (w 0x19c08e866081b7 0x4b430287be825b 0x36c07e80370e56 0x5320fbc05d0106)) (q (w 0x53c0fb814d8be6 0xc8c096838e83ef 0xa2404185291d0e 0xdc0a687bf0e56) (w 0x1b12041c05d01fa 0xa242c281f303f2 0x239a096c0fd00ba 0x20c0968ac70592))) (q (q (w 0xdc0a6872b0f7e 0x311c10480db01fa 0x128202ec05d03ee 0x3f406d805d0a3e) (w 0x20e047865880bb 0x1c7206dc8e70f7e 0x36e06d872b15f6 0x3f60c78c1b164d)) (q (w 0x4b629f81eb1145 0x19da0a6c1dd1a75 0x17bc21f8e7308e6 0x1ca20f5c41d031e) (w 0x287a0fbc66b04f6 0x28fc330427d8aea 0x173a144c6490c96 0x290c3b642fd94fa))))))) (q (q (q (q (q (q (w 0x106e2e38656871f 0x108e1fc82270a9d 0x1d0c2398a430e5d 0x1e6a269c73d0e66) (w 0xed42f984c98992 0x297c3db44eb9c82 0x27f40db87e08a33 0x1f0a29fc8951b32)) (q (w 0x1616385873d04ea 0x1ce43a087e30cd9 0x1bd42bf87208b8f 0x6d60da869c8b9f) (w 0x18166cc81b713f9 0x106a362cea30e39 0x146450585c50916 0x1a3416b872a8fc7))) (q (q (w 0x158461e47f9914a 0x55c2908e3c914b 0x1e3c2db879e91bb 0x38ec16484fc91d3) (w 0x55c2a588d491d7 0xb8c27e89308a97 0x88c57c82b30592 0x13f64508d8b006a)) (q (w 0x134615852f0a4d 0xacc13882751262 0x362c01a822315f2 0x13f471d404d9142) (w 0x362c15989fd09fb 0x149c46e801a91ab 0xd41118af90bca 0x13f2293c8a11b16)))) (q (q (q (w 0x1f8446a85cb1306 0xd410f82b305d2 0x87e47488a11b16 0x96413b803f0a0d) (w 0x38ec2a184350162 0x179410f8d990ba6 0x2be415982090bc2 0x22846c580350446)) (q (w 0x18e42a28a24807f 0xeac6a08930843f 0xd5c71d834904ea 0x10d421b86070a86) (w 0x97412b80b104e2 0x82414b85e10bca 0x23a4450822315f2 0xfc05b821f153a))) (q (q (w 0x87e6c582b3006a 0x2dc10f88dd0175 0x88c57c85e5007e 0xfe4508d8b006a) (w 0x87e4c58d111c75 0x36a412cc813007d 0x147c12c898a86af 0x152c57c42599b52)) (q (w 0x22846c580350446 0x146c1ab898a89fb 0x179412c801b09fa 0x149428e852684b3) (w 0x38ea12cc2590a42 0xacc6cc85d30c4e 0x262c2ec895b1b16 0x114c28345279c7a))))) (q (q (q (q (w 0x31d413a82731c76 0xd41118af91262 0x152e01f88a11b16 0xacc45082e30a4d) (w 0x152c05d83568a4f 0x25d46d440bb8bca 0x262c05d85270a42 0x2ee01f843b0bb2)) (q (w 0x38ec285804d04ad 0x17842f2803714b6 0x9641118af90412 0x2ec28e80b70a36) (w 0x362c45080350566 0x38ec227862c809b 0x2dc02689310c76 0x2ec433851d153a))) (q (q (w 0x88c57c82b30412 0xfc4508d8b006a 0x39643ba404d84b2 0x7b41498c908177) (w 0x24402e80ea83db 0x96621d8c308123 0xeb438380b30cf5 0xf1c39743579952)) (q (w 0xe0c07245278e7a 0x152e493818e8707 0x246a271c4e30b25 0x694677459384e2) (w 0x33d42d44295852a 0x172e04f82308b53 0x8941fc82bf18bd 0x23560eb8906857f)))) (q (q (q (w 0x260a3edc34d0fb5 0x24c442148dd8ab2 0x1a54167872e91e3 0x23d646e8420859f) (w 0x23fe75589871015 0x20a2483c005130d 0x2c9c0c78c9708ea 0x1a9408a865e9053)) (q (w 0x11f4521865a922b 0x146c20d88629237 0x2eea48ec05d1236 0x246c02e891d0a3e) (w 0x357c12184209237 0x90e6cc860711ba 0x11361fa844d0869 0xcec5228b1f1aa5))) (q (q (w 0x95450f433b87ea 0x380c2d04255832e 0x24a65f18708923b 0x20c626a81031061) (w 0x145416281050945 0xdb444a840b014e 0xa9c41886050ab2 0x20c60db81af0c72)) (q (w 0x24ae2e98d950a8d 0x15ec2d9816b069d 0x71400d434f8dee 0x4cc16d814f039a) (w 0x1cb40b581930092 0x14dc1a7887700c6 0x884163434f8222 0x10e41a58d2a8b67)))))) (q (q (q (q (q (w 0xe2c23989df07da 0x24be6c5873b0e66 0x24bc0b1871b0e85 0x1acc43a89cb023e) (w 0xf2c39b80270b66 0x9e309806301a2 0x1ccc43b88a7023d 0xecc39d806301a2)) (q (w 0x2b7c444864b10ea 0x3441e58613004e 0x9c1a78732804f 0x9e06883cb0e7e) (w 0x5ac0348ba9143d 0x90e3028242869f 0x305a2d9c2dd1655 0x1ba407b81110442))) (q (q (w 0x11c3908bfb123e 0x247c37488810c2e 0x130a38dc0470e42 0x1e4445187af01ce) (w 0x59c03f89670222 0x1e0c02b85e50e36 0x1c8448f86e90d52 0x26c2261cbfb008e)) (q (w 0x112424c471b851e 0x15f429087388f07 0x1262451c05d0e62 0xecc16648a7887a) (w 0x24be02e82cd80d2 0x24ee07380cd13a9 0xb3602e89310599 0xb3249fc3b3021d)))) (q (q (q (w 0x251413642cd9146 0x1edc16b869c9147 0xefc01688a2928b 0x43c29088ba928f) (w 0x362c09649518766 0x362c02e830a825b 0xc2e4a883b3021e 0x964a380251145)) (q (w 0x36a032c0651b15 0x16940dc843b0592 0x312410183a9074e 0x1741be83d70692) (w 0xecc02b801b0012 0xc0d488c10a3a 0x6e408982fa81b7 0xc0d4805d0406))) (q (q (w 0xe8c1d081190616 0x280c2ad80db004a 0x9040c288c119a6 0x8240b6851d184e) (w 0x1c6c0b080c104d6 0xa3c29282cd0616 0x156c06d8025072a 0x9040c28cd31406)) (q (w 0x9ac4608c270412 0x1c6c0b681610a3a 0xc16680c1051e 0x1eda012c5250616) (w 0x3bf42be87211502 0x228449740c18122 0x1dfa0c2c30b01b7 0x1464241b99882))))) (q (q (q (q (w 0x2440128e7e8407 0x63c290843b132e 0x14743f2805d00d2 0x21c4cb42fb8a42) (w 0x1a43f282fb0616 0x21e290851d00ba 0xbee1358a0116d5 0x1a41d9805714e9)) (q (w 0xdf602e851d105a 0x113c1be82fb04d9 0x2444cb80d31292 0x14842be87c1127e) (w 0x21e04381bb0a3a 0x287c450810f1b15 0x1a41d98057010e 0x34c187408780ba))) (q (q (w 0xbec45d818485f7 0x31d477e437d8a42 0x9c4290851d030a 0xc540eb8de48747) (w 0x16403a83a10632 0x250c0038ad107ae 0x34c5b0810f0352 0xa341be83a3132e)) (q (w 0xecc02b82710506 0x17403480090006 0x16604381bb0a3a 0x252413681cb04d5) (w 0x1d628e852101a6 0x2302043c11511a5 0x33d417d41cb80b2 0x319429f42fb8616)))) (q (q (q (w 0x3042ac8e951a9e 0x1d401281851176 0x16431c81cb05f6 0x15c00d851d0a42) (w 0x14fa012c5250766 0x11b423987431192 0x18e44f9893b1386 0x1cdc2f087c10e66)) (q (w 0xfa402e85210e72 0x9416680d31292 0x3cc187405981b6 0x1474292863900b2) (w 0xb3402e80d30a42 0x5247114025804a 0xbf417c4059828a 0x2841e540758ba6))) (q (q (w 0x88c4c78d7b014a 0x19dc2d686848183 0x17e42f98e2881b7 0x3be421b40f380d2) (w 0x72e21d83d2830b 0x1312166c9f90c81 0x33431442f9877a 0x32431542fb818e)) (q (w 0x146c40842fd819e 0x178c00d430b849e 0x93c4848810862b 0x1d0418587c30d06) (w 0x37e43bc437d8aea 0x204408985211ba6 0x15d418587c31c6a 0x27e43bc430b849e)))))))) (q (q (q (q (q (q (q (w 0x197c6e984750a42 0x176c1be811d022e 0x93c2ba8e351022 0x147405b430b8616) (w 0x15ec02d858101d6 0x11cc57e437d849e 0xab411c83e91416 0x178412187b710ce)) (q (w 0x1dc4155857b00b6 0xdf42c080eb0a3a 0x15fc28d824f1022 0x282c23981ca8747) (w 0x16c225862d0f6e 0x3ac1d1844f0af6 0x93c408837d0b02 0x1b7a0e5c57f0a36))) (q (q (w 0xdf619f844b07ea 0xdb42a483f906e1 0xaac31c83a38ab2 0x1604075857b00b6) (w 0x112c443824f1022 0x1e742c080eb089e 0x16c2ac857f0eaa 0xea612788110af6)) (q (w 0xea41dec6391239 0x15ec02d85590556 0x16a1d4c24f1022 0x2044155857b077a) (w 0x176c2398b21049e 0xea43db824f1416 0x176c071405b8afe 0x282c0e585c50bc2)))) (q (q (q (w 0x15441d487b7049e 0x93c156857f00b6 0x10ec2ed854a80b7 0x16c0e58521023a) (w 0x201c5b28dce81c7 0x72c2ed8b270fee 0x152a071c0e30876 0x10ec0e585db022a)) (q (w 0x38e02d852101c6 0x1aca0e5c3a31b31 0xe8e423861f1502 0x27aa1d4c52300b5) (w 0x11dc4f543bd977e 0x16b437586890716 0x112e291888487a7 0x6c407c81290a55))) (q (q (w 0x247c4b380cd14d6 0x31b2094c7ff0446 0xe2c07c89690326 0x3dc4e444c580ae) (w 0x4a40b684c50d56 0x148c3ff86ef0dd6 0x247c2de8333094a 0x32e406041298896)) (q (w 0x247c3ff86ef0446 0x112c0948523094b 0xfac1e980568253 0x4a4291891f0dc2) (w 0x19142f586ea8253 0x5b411f80631112 0x5c4068812504da 0x247c29187ff0252))))) (q (q (q (q (w 0x237c60a41298896 0x8fe02b85df022a 0x247c08a86cb0c89 0x177c1f343d38a46) (w 0xf4c09443e78226 0x237c324412988e6 0x11c02b85df022a 0x112e066811087a7)) (q (w 0x131602b85df11bd 0x177c26284050c7d 0x290c6bf44c588e6 0x44c3548473098a) (w 0x8fc02b83d3022a 0xf4e1ef8110847f 0xf4a0ffc1ff00ad 0xf4e02b838b069a))) (q (q (w 0xf7e13781671645 0x18c430e83eb03fd 0x1aa4526884d0182 0x1e920ffc0cd018e) (w 0x3e414082c704ca 0x334007807b0342 0x9940ff82fa84cb 0x18c20ffc23f0b7a)) (q (w 0x185c41c861d084e 0x327a132c2090442 0xb1c29582c30296 0xbee35483cb04ca) (w 0x2c8c4b3826507bd 0x1aa411f812905f6 0xc6a132c1ff0b7a 0x7540eb826d04e2)))) (q (q (q (w 0xb5c2ef83df057a 0x99403f816702d6 0x99403f811103fe 0xf4c34f426583fe) (w 0xbee34e86a90d2e 0x259c351845d0d3d 0xbec073827f02ce 0x7fc44082650d2e)) (q (w 0x4a402b85ad0d52 0x33ac0b541ff847e 0x99428f870a84cb 0x7fc60384770e12) (w 0x7fe11f816b060a 0x30a428f88ef0e49 0x16f40ff87f9008e 0x7fc391816b047e))) (q (q (w 0x3a7c37041ff808e 0x15c1d983e907d6 0x1b8469186ea847f 0x16bc6588209023e) (w 0xecc088823f04d6 0x247c37483ff00ae 0x1b8211fc5370ffe 0x17a40588a1b0b16)) (q (w 0x247c0b586e900ae 0x1baa132c12903fe 0x8fc0b886e107a6 0x247c09486e904ca) (w 0x18e4252423f83fe 0x8fc132c91f07fe 0x134211fc1ff0252 0x1a242ef86ef142e)))))) (q (q (q (q (q (w 0x8fc073816b115a 0xbee48f81ff0b7a 0x2e443708171042d 0x3dc07c86ab05f6) (w 0x1a2423b823f01ce 0x1ffc48f83ff0b5a 0x21dc309423f83fe 0x1b840688531023e)) (q (w 0x247c1ff80570766 0xbee13285370ffe 0xbec20e847307cd 0x7fc3ff823f01e2) (w 0x351c25041298252 0x2efc4fc8bba83ff 0x16f42ef8117023a 0x8fe094805d00ae))) (q (q (w 0x1c9408b8c291485 0x8fc09480570a3e 0x2efc521423f808e 0x4a42de8057022e) (w 0x47448d805687a7 0x15c2ef89f90252 0x4a42de8117177e 0x47402b85df059a)) (q (w 0x4a42de8117177e 0xa9e08d82a68253 0xa02166c5f318d5 0xc14386844b0ec2) (w 0xf4c3cb43e78e7e 0xc2413743d38f92 0x1bbc38681a102ba 0x34a439f891f060a)))) (q (q (q (w 0x6b41e98d1d05c6 0x1d843d382c3058e 0xf9a184c0470e4e 0x1bbc386828100fe) (w 0x1d8439f891f060a 0x1bba140c0470e4e 0x17438686c3061a 0x14a43d382b70502)) (q (w 0xa0618480470e4e 0xf9e03f807b0c39 0x2f43e387f30d01 0x2eac36682850162) (w 0x148c3d983e70896 0x1aa4110815d0f12 0x2de418286ef0e1a 0x8f4174873f123e))) (q (q (w 0x1c9c14082c5154e 0xa061e98309008e 0x19743cb847509d9 0xc2608b811d0d46) (w 0x1c6c2e48bd9000d 0x59c3e481d51a06 0x18741f382190252 0x3e4377870d0f2e)) (q (w 0x1cfc48f830501e2 0x28c15e82b90612 0x14a402387270f4e 0x3341ef43098502) (w 0x3dc377870d0c3a 0x1cfc48f830501f2 0xc2414080470e4e 0x1e5c2f387ba8613))))) (q (q (q (q (w 0x39c18481170d46 0x1c32140c9e70502 0x1bbc186891f00ba 0x22aa039c0730502) (w 0x165c4bf42819a42 0x1ca184c50d0a6a 0x15b2039cd8b0206 0x267c668860b02ba)) (q (w 0x371a081cbed0582 0x5a406f43d385a2 0x234401343e782ce 0x148c36c402780ba) (w 0x3a4347442780ba 0x11de23984b488bb 0x11be237847110d1 0x17f434180370cfd))) (q (q (w 0x17cc34284718bf2 0x12d667e8bec894b 0xd8a262c10d1809 0x296c0188517067a) (w 0xaf415a854d0276 0x4446aa889305c6 0x142423d88cc856b 0x314474482b50162)) (q (w 0x62c26281d50342 0x224c2a885590302 0x16f4075829117da 0x1494171832304e2) (w 0x37dc30c8d550a3e 0xdb20c5c05d0a46 0x24b215acd990346 0xa9a0d1c1a30a86)))) (q (q (q (w 0x62c0cd896b056a 0xb8c191805d0c32 0xa9e02e82a68317 0x18843aa86270eb9) (w 0xa440ba85230a3e 0x4c1b68765054e 0xccc0048331001e 0x17407583230316)) (q (w 0x2fb20c5c2e30b7a 0x7a40f288930ac2 0x62e171818b03de 0x7960f782e317d9) (w 0x224c0f281c9133d 0x147c25a41e583d2 0x1740f28323050e 0x13520f2c18b05c6))) (q (q (w 0x1740c581e50336 0x7962fe870a8317 0x241403985210259 0x14009811d1706) (w 0x3ac4378a630412 0x6ac1918551033e 0x17426a882f05c6 0x27443ca412d8316)) (q (w 0x17d40f284710bfa 0x348403980eb023a 0xc8c2b3829b08da 0x296c0a382e30356) (w 0x7a602e84d5035e 0x17f421f84910f29 0x1ad438041ef88e2 0xd2c0f782670cee))))))) (q (q (q (q (q (q (w 0x43424283a5040a 0x4140f483b300ae 0x34840758073025a 0xa6c4178a5b082e) (w 0xc8c0a381af0ace 0xb8c02e84d50356 0x6ac2ac8c8c825b 0x6ae171805d105e)) (q (w 0x296c6cc8eef1919 0x7a60a082e300ba 0x11b462888bd164d 0x7c40d981e91616) (w 0x46c0c58c2b1ca2 0xf20d9c2e3025a 0x22a409b84d709b2 0x47407c810d0216))) (q (q (w 0x25ac0828b330282 0xa946cc836d0c72 0x25ac16081a30366 0x504096811b0356) (w 0xf6171805d028e 0xf4171855917d9 0x25c055412d806e 0xa4c12640978832)) (q (w 0x62420885a68347 0x224c2518c33030e 0xb0c04b81a30367 0x6ca04bc2e3022e) (w 0x3bba0d9c2e3022e 0x50c11d8c2b023a 0xdc6a080970366 0x105c4548cec812f)))) (q (q (q (w 0x224c61981870312 0x62c08b80970aca 0x17f43ca4097807a 0x62c01e88aa830f) (w 0x2c0d241b385c6 0x2b6c56e81b31676 0x1740968097125a 0x25e01e818b05c6)) (q (w 0xf4171824717d9 0x4b464e8c2a825b 0x1f44e4412d8316 0xe9c1df8081021a) (w 0x182c28b83390742 0xf40c582e314b6 0x4b445e8c5112b6 0x203c406803d812e))) (q (q (w 0x174075809718a2 0x19fc059870a821b 0x8442318652825b 0x4b450f8121164e) (w 0x203c086803d0696 0x3ac04b88bd18a2 0x4742a5811d00ba 0xf604b88bd18a2)) (q (w 0xf402b8b651515 0x25c628818b00ba 0x4742ff8bba807b 0x31dc33b410d80ba) (w 0x25c628866308e2 0x31dc38041b3822e 0x227c02e81170d16 0x25c62881b30166))))) (q (q (q (q (w 0x1de20d9c05d01d6 0x1fec12d82770a3a 0x43400d880f02ae 0x3ac04b8c51007a) (w 0x4360d9818b00ba 0x195c28e8b290ee1 0xf408e810d1166 0x19ca086c09718a2)) (q (w 0x6cc40787fb0a3a 0x314401e810d0cf6 0x43602e80eb012e 0x1c1c3fd851d0df9) (w 0x314401e81b3021a 0x17404b880f01d6 0x11043cc410d8a36 0x233412883eb0cee))) (q (q (w 0xf6086803c8317 0x224c45582bd0dc9 0x43617181f90a5e 0x391201ec11b0079) (w 0x12842f680370bfa 0x3ce2fe80f28367 0x1a40d985f31d65 0x17cc36941b38376)) (q (w 0x24ac0ca889a83d3 0x18841d5810515a2 0x2b742ac8b0b1b32 0xf455386d110da) (w 0x17472088bd05c6 0x6cc0c9810580d2 0x7c62f987b683df 0x17cc33042058a36)))) (q (q (q (w 0x91e16e81e88423 0x432126c90b1165 0x2a9c0dd81ef03e6 0x1a40d98193188a) (w 0x24b43018ed8821b 0x147443380b7153a 0x42c0868c2b1242 0xb8c01e849b154e)) (q (w 0x64c02e8c450236 0x43603481b303de 0x274a0d9c9250221 0x150c0d980cf02ee) (w 0x13bc1b9859f089e 0x25ac16281e9063a 0x47408d803700ba 0x1a428e85b30a36))) (q (q (w 0x29dc4b581e882ef 0xdec26d41b380d2 0x167c2098459067a 0x6cc18e84ef06e6) (w 0x1a401b82c512d6 0x9de48581f08367 0xc4c03384eb0b21 0xdc08e82110a3a)) (q (w 0x43603481ef021a 0x7be03482df048d 0x1c42123c4a500d1 0xa1e034805d0be6) (w 0x9045e981f10b0e 0x75c62281e90526 0x7a603481f303f2 0x7c60eb85df037d)))))) (q (q (q (q (q (w 0x7c40ab851b1165 0x4340f48037113e 0x1fba0f4c06900ba 0x12f46f141f183ae) (w 0xa460f48e4083e7 0x2cec152c00b06f1 0x1744d086d115ba 0x8aa153c2ff00d2)) (q (w 0x22f417f82a7193a 0x7a40dd806900ba 0x146c12641e98522 0x17444f85df0bb6) (w 0x9c4104803700d2 0x9360f480690646 0x14540538c1d06d9 0x2c2c281839f020a))) (q (q (w 0x174079823b0bb2 0xa4603488bd0532 0x27441785990869 0x1ae401e87fd1126) (w 0xa64148822b045a 0x43402e824d117a 0x7a403483230476 0x177c2ed8276813b)) (q (w 0x7a41918271050e 0x146c04e820900d2 0xdb204ec09d1c82 0x1ca20f4c3510be2) (w 0x17cc395424d8bf2 0x18e44b98cce84ef 0x8ac053855906da 0x390417182f106e2)))) (q (q (q (w 0x8f4034805d117a 0xdc6cd824c8457 0xb2410485d905c6 0x366c13b429180d2) (w 0x9de16482090bb2 0x46c2fd81770365 0xadc15c81ef03f2 0x8ac1488c4504ee)) (q (w 0x4340dd8069013a 0xc4c1ba8210813b 0x4342ef851d023a 0x814143815700d2) (w 0x34bc6a28b8082ef 0x7be2a780728367 0xed2102c2e31155 0x47419a42118a3a))) (q (q (w 0x55c2ef81c500ce 0x17444f851b1166 0x5dc01b810d0422 0x4340f8417780d2) (w 0x84608687ee83e3 0x392c2c8838b030d 0x1740798a3d0a42 0x1a408e81770cb6)) (q (w 0x4742fe82110386 0x70e03481770bbe 0x2e64108c10b0869 0x20bc0d585d50b32) (w 0x126c43788ab035e 0x22f414d81c3007a 0x2740dd80690646 0x2ac424d41ab82ee))))) (q (q (q (q (w 0x70e2fe8724835f 0x6aa13bc5fd0d41 0xbfc03941ab83e2 0x5dc0d58e4083e3) (w 0xa1e0bb8e408357 0x1cc44a819506a1 0x38020cacd9b0426 0xa640ca42918bfa)) (q (w 0x17640f281c30522 0x5dc04e810d00ba 0xbb417882e30592 0x65603481ab050e) (w 0x226469980e91355 0xb8c17981950bee 0x17640d582c9050e 0x6560bb810d00d2))) (q (q (w 0x1a20d5c1771179 0x42c1874287823a 0x1c9401e886f0faa 0x1ec444a8073121e) (w 0x19c3ba85210c72 0x27419182710cb6 0xa1c02e81e5032a 0x6ac0348e410bfa)) (q (w 0x36840e142a782ee 0x176415382c905c6 0x1cc02e81e5021a 0x148404e8639112a) (w 0xa1c32d80670eea 0x6540d580691c82 0x28f442985fd02ee 0x196c03387750a42)))) (q (q (q (w 0x177c0ca82870bfa 0x5dc086806900ba 0x4362fe87b0813b 0x61a0bbc5fd0ee9) (w 0x133c210419581d2 0x1d720d5c8950ab2 0x158471c42878bfa 0xad64dc80ea854f)) (q (w 0x1ca15bc2930521 0xa6415b42ff906a 0x147c45e429980d2 0xade2ef809d0036) (w 0x412149c29308a1 0x177c04e801b0336 0xc3e08b8068820b 0x14f425385230219))) (q (q (w 0x6c2ed85d90aa2 0x79410985df013a 0xc4e034805d006e 0x2cc40485fd0175) (w 0x17442888ad101d6 0xa1c02e81e50a46 0x6c0a482b7006e 0x10ec03485df013a)) (q (w 0x6c292811b048e 0x2ee03485df013a 0x15041f484330569 0x43427984a706ee) (w 0xc4c05d859d0a46 0x176c2ec80730426 0x9c40e180f303ca 0xdc08d824700c2))))))))) (q (q (q (q (q (q (q (q (w 0x6c15b805d19c6 0x18603485df013a 0x6c02e86191239 0x156403485df013a) (w 0x1842ac8d9911b2 0x5da030c2b7061e 0x249c21c834b14f2 0x116405585210136)) (q (w 0xc3c0d18095082a 0x6c03481ed006e 0xadc2b285df013a 0x249c55c8176812b) (w 0x28c088888b00c6 0x13cc04a85cb0462 0x46c2cf818706fe 0x7b42b282a70526))) (q (q (w 0x17403082990522 0x177c04e801b19c6 0x1a415b803701e6 0x8cc082829080c3) (w 0x27400d8ce300c2 0x1a415b80370bbe 0x6ac105807280c3 0x8ac1788291028a)) (q (w 0x18417682b7006e 0xdc13b819500d2 0x1a403082f3056e 0x227c01b81e4812b) (w 0x25604a806900ba 0xb8c04a80370385 0x254126806900c2 0x3904034806105c6)))) (q (q (q (w 0x177c04e801b0a3e 0x287a034c4e700c3 0x26e408809580c2 0x1c3a036c96900d9) (w 0x32c47f409d8616 0x202c1118c0f0c56 0x3e429188111d56 0x1b604e806d0a4a)) (q (w 0x1840368e3b143d 0x1f2c0948798813b 0x274182816b05c6 0x2764b4870f058a) (w 0x2aa4055c07f0895 0x2ee1628005013a 0x1ef45aa84ff0f31 0x27403985250f6a))) (q (q (w 0x29c3b28b4b0412 0x62a05dc0bb0c56 0x1e2c05880bd069a 0x1de455582a11102) (w 0x1cc3da806d0a4a 0x1b6163809d0176 0x1401a881b1b15 0x18463d40bb8016)) (q (w 0x416483807281e7 0x4363bd85ab0ee5 0xd3465585ab0f5d 0x8fc3954177821a) (w 0x62e0238b85030f 0x8b20cac0610735 0x1dd20d1cadd054a 0x18425941ab91c6))))) (q (q (q (q (w 0x796030827c8387 0x1ca0f6c537045d 0x1584039420b843a 0x8762a480728427) (w 0x1ca115c54700e5 0x14dc256422f9036 0x8fe2a280728463 0xc6a123c0610631)) (q (w 0x14dc116424d80c2 0x9de29b8400845b 0x2c9a0c7c061031d 0x1564039427d80c2) (w 0xa461fa8072850f 0x1ca149c5370805 0x150c039429987f2 0xad603085ee854b))) (q (q (w 0x1ca111c22300e5 0x8940394227844e 0xade030883e844b 0x2232176c5371121) (w 0x14dc48942f18a6e 0xc3e29b85cc85e7 0x1ca189c98f00e5 0x259c039431993fa)) (q (w 0xc7603084288637 0x1ca199c5371531 0x29640394335953a 0x546030815086c7) (w 0x1ca1b8c97900e5 0x18dc0394373948a 0xdde29b8acc86eb 0x1ca1bcc81900e5)))) (q (q (q (w 0x184157437b93fe 0xdfe29b8a88855f 0x2da21cdcb1f00e5 0x14dc565439f8a6e) (w 0xe9659c80728743 0x2aaa1d3cb2f00e5 0x1b2403943b58a6e 0x81e103807287eb)) (q (w 0x1ca1fccb1700e5 0x22540394401903a 0x105e5ed80728807 0x127220cccbd00e5) (w 0x33d4039442980c2 0x11464d380728897 0x1ca22ccab300e5 0x2a9403944639616))) (q (q (w 0x11ee29b8d0288e3 0x345a242c53719f1 0x358c039449d8a6e 0xd461a88072894b) (w 0x1ca256cd5500e5 0x366403944b3998e 0x13163038072896b 0x1ca267cca300e5)) (q (w 0x35ec03944d19a9e 0x136e030850489af 0x1232247c061091d 0x14dc1b7448d80c2) (w 0x139e29b88ba86df 0x3aaa275c5371985 0x14dc5c344ed8a6e 0xc0e29b830289e7)))))) (q (q (q (q (q (w 0x1ca27fc5371d91 0x3a5403945059daa 0x76629b81d88a13 0x1ca28bc5370fe1) (w 0x18400f44b18962 0xe1e1c38072803f 0x47a294c53712d9 0x1894039411f8a6e)) (q (w 0x40629b81008a5f 0x1ca29ec06113f1 0x2a5c03940b7816e 0x151603089f08a87) (w 0x1ca11cc23900e5 0xd4c03945479202 0x15264e4807286a7 0x99a2a5c0611365))) (q (q (w 0x14dc0de426780c2 0x15364b48072837b 0x1ca183c061060d 0xdb4039454f9b12) (w 0x1566310807286db 0x1ca2adc89b00e5 0x1a6c03945619b06 0x159e03086fe8acb)) (q (w 0x2c4a2b6c061106d 0x554039458780c2 0x164629b86c282ab 0x1faa1dbc061076d) (w 0x1840f545a780c2 0x43e087807283d7 0x12ba2aec55d00e5 0x14dc6c544af8a6e)))) (q (q (q (w 0x16be29b8d148b5b 0x5fa2d9c53711ed 0x2274039417f80c2 0xfee1fd80728b7b) (w 0x1ca2e5c87100e5 0x6c403943cb8796 0xfb629b83ec8363 0x1fd207ec06101f9)) (q (w 0xd7403945cd80c2 0x1746435807286bb 0x1ca2ecc53712ad 0xc4403945db93e6) (w 0x135629b84d48623 0x20a22efc60500e5 0x108403945e180c2 0x17ae47a80728843))) (q (q (w 0x1ca2f6c8a500e5 0xa54039453f8a7e 0x17be46e8072852b 0x1ca15fc2bf00e5) (w 0x16a403944238846 0x72e0e580728b53 0xbe2045c0610115 0x18420242f980c2)) (q (w 0x80e29b8202880b 0x1ca121c24300e5 0x1134039433b8676 0x9560308254889b) (w 0x1ca030c0611651 0x304039437d86fa 0x17ce65b80728183 0x1ca081c5370205))))) (q (q (q (q (w 0x14dc14041e983d2 0xa9e15380728503 0x68a039c09d00e5 0x19c4392409d8a6e) (w 0x60c08c80388347 0x27c04c800501ca 0x2641c1403984be 0x39842d281ed0072)) (q (w 0xafc0824039851e 0x2ee05d88a0813f 0x334a0c1c5770129 0xfd432782a511b6) (w 0x73c2928619095a 0x2efc13e41cf8522 0x10ec0af8897039e 0x2ff4002894107da))) (q (q (w 0x57e001802f0bba 0x73e60881291825 0xad2081c86d0205 0x249c44b8383977e) (w 0x7521fac5250a3e 0x338c5bd88930336 0x14de171823310da 0x18cc53483e5080d)) (q (w 0x1429b812708a6 0x148c28f807f112e 0xe0a1f2c3f502be 0x1fc28f815f0a6e) (w 0x27642298127112e 0x147c493889707ca 0xe0401843e58a4a 0xc676c845f0856)))) (q (q (q (w 0xc420984f70705 0x2dea1c0c05d124e 0x215c61585d90426 0x5c41e88bbf09ee) (w 0xd6c06b8435000a 0x148c02e8381086e 0x14940af83e50236 0x1fc06788970a3e)) (q (w 0x148c02e8811012a 0x26a06bc3e5009a 0x304204dc04d0a46 0x26c6058c070bce) (w 0x13b404a409b81ce 0x35c04d86a90636 0x148c067889707ca 0x26e0af8bfd009a))) (q (q (w 0x303c11d82bd0d9d 0x2fb40e740d784da 0x308c0f381f3012a 0x84e15c82bd03aa) (w 0x2540e782e517fd 0x7541608c2303ce 0x3b6413b84ac8703 0xc4368bd1000e)) (q (w 0x2efc1e843e5800a 0xcc0c843d187ca 0x7240cd82bb07a2 0x204415182130702) (w 0x186444b839701ae 0x13429285230a3e 0x47408c815f17fa 0x35e03f80cf0136))))))) (q (q (q (q (q (q (w 0x6762ca819d0869 0x17640c8859913b1 0x145f68403033a 0x67602680948323) (w 0x282c1568493046d 0x148c5df81cf033a 0xd6c0c8419d8a4a 0x176400384390066)) (q (w 0x6745f684030da2 0x140e4819b0576 0x148c28f861901ce 0x16c400341918a4a) (w 0xb0461181e710e6 0x2ff444b819103aa 0x25640af85230a3e 0x46406b807f023a))) (q (q (w 0x167a0c8c0cf0136 0x21cc0f9800717d6 0xaf40ea8c2303ce 0x147c5fe89590322) (w 0x47408c815f0a46 0x35c03f80cf0136 0x79c0c18d4c8323 0x172414182bd03aa)) (q (w 0x9b4354831b181e 0x57c04d80d70322 0x33c5fe8523009a 0xc140b5409b80fe) (w 0x1f9a0afc09501af 0xcec143833708be 0x18e45f6811b045e 0x148c0cd81a10b22)))) (q (q (q (w 0x2a9c171886d10de 0xb120c1c51f0136 0x1c420c8c3f91232 0x2520cdc7010252) (w 0x726080819d8b5a 0xe0a109c2cd16bd 0x60c08e8927022e 0x4a43df41838a3e)) (q (w 0x14940c142a38f26 0x60c08588828307 0x126c2af88468577 0x1adc15d8919026a) (w 0x9fc43d86310a4a 0x60c07380f701f2 0x15fc04a41838136 0x2cb406b85230c2e))) (q (q (w 0x3dc0c1887d116a 0x25215dc0f90136 0x60c0af42c18af6 0x41c12480ae82bf) (w 0x10d405480dd082a 0x74441e8b7e8153 0xfe414c80a8815f 0x185a054c0c9044e)) (q (w 0x15ec05480dd8a46 0xaec04d815f0afe 0x57e43e86ae820f 0x324088809b015d) (w 0x26c083815f0576 0x339c2e2409b809a 0x25415685191416 0x60c291851f039e))))) (q (q (q (q (w 0x68416282c9009a 0x2be15d809b0542 0x2fec33486870e15 0x4ac4788c35060a) (w 0x345d5850500e6 0x1494291864f0c32 0x29dc1da80bf0306 0x220403d851f0592)) (q (w 0xb1405782e90542 0x1ce15d809b0342 0x1cba04dc53d0df9 0xf0415a40af8a7a) (w 0x73e077887e820f 0x1bf20e8c1010129 0x4a4371424981e6 0x1c7215dc6f30036))) (q (q (w 0x1a3a0c3c047030e 0xc1639d872f0fd2 0x176a124c2490e11 0x216219dc55d0c72) (w 0x329402b43818286 0x11b413e4383808e 0xed628885d6872f 0x191a1e8c2c10e15)) (q (w 0x2e3c13e43e580c2 0x266a1fac68b0876 0x15e40ce43f9867a 0x1056542868a8827) (w 0x192a22fc8a10129 0x10ec0c740af815e 0x229c45f86a4895b 0x117439944f7856a)))) (q (q (q (w 0x1a94074879888bb 0x60e0c1803c8a0b 0x3aa00bc623002d 0x1bec2bc810115a2) (w 0xfac00e41018e0a 0x116c0398884803b 0x11c37a8113022e 0x31fc621445b87ea)) (q (w 0x221446584050a3e 0x115404b80eb0cd2 0x1bd4175845b15a2 0x1c1437d80470336) (w 0x16b4080809507ea 0x146c7108094812f 0x4062d683c70e16 0x254202c5211c41))) (q (q (w 0x40437e81ff0b5a 0x40621d818f03fe 0x9f429d846109f5 0x140c2a885ad0e02) (w 0x148449484050e12 0x1c2c5368b650dfa 0xcf437d83431b1a 0xbac2ea843b0e0a)) (q (w 0x1c441fa84810202 0xf9204bc389012e 0x10ec29286fd022a 0xbca04bc3f5012e) (w 0x249c15a41018b32 0x66e186819a85e7 0xe263928c550d41 0x421f2c067060d)))))) (q (q (q (q (q (w 0xd2c122401196ca 0x63437881bd0882 0xffc370828d02c6 0xf400d8041126e) (w 0x9bc0b68dba831b 0x8344708a6b01ee 0x6c0c68a5519a2 0x63601e83ff0dce)) (q (w 0xa1437884410021 0x29ac49b820d02c6 0x1bb40c68d09017a 0x6c37386e10a36) (w 0x46291803d07fe 0xaea0c6c43f03c1 0x1d0a008c0110a46 0x1e3a0f0c7f9127a))) (q (q (w 0x1192122c6d30252 0xe2c3d6885708da 0x1e7c3c7812907d6 0x1c7c22886a90d76) (w 0x179402b8bff0d26 0x51425e84b7008e 0x2541fac1490296 0x1016291879c87ff)) (q (w 0xc6421d846d1861 0x2e7c25d84b90ab6 0x52c2d68149028a 0xc663cf85ab0f5a) (w 0x1c141fa82c91089 0x1642288b9f0f56 0x12f42d6814b0632 0x21b40a28149096e)))) (q (q (q (w 0xffc3cf85ab0f5a 0x1eac1fb830e80b3 0x12e41a380590ade 0x52c0a481450da6) (w 0x9c4255430f8f1e 0x15fc0ab82570c76 0x147c00d851b1a9a 0x5240a58145173e)) (q (w 0x1144104870507ea 0x12f425b830f0ba2 0xb4415885d084af 0x5240a58145173e) (w 0x129c0d942b18e3e 0x35340cb82b10367 0x6c28d851d0f3e 0x1b4c12b871f0a3e))) (q (q (w 0xfd40a4814b028a 0x14740d98d4c84af 0x5240a2814b0a36 0xfd400d879f032e) (w 0x239c3cf41b38a3e 0xb2428f801b0563 0x6cc2e8886d0412 0x36da0d9c25707ea)) (q (w 0x6cc38f886d05d6 0x6ce12b8347068a 0x6c43682c90561 0x1744104871f07ea) (w 0x1494327837884af 0x95c1a384bd096e 0xac6069820284af 0xc3e6af845312b1))))) (q (q (q (q (w 0x1dba18cc5770809 0x1eac2c68d5f1026 0x6cc3d1856f0aee 0x1e3a12bc25700b2) (w 0xb440d987a319ce 0x5145cf82570da6 0x1e7c38f81490296 0xde6147883284af)) (q (w 0x12e425e860f0b45 0x5240a58145173e 0x1dbc40981b30f46 0x15dc3d5879d0a42) (w 0x12f425b84510ade 0x6ce0d987a304ae 0x15d43c0830f0f55 0x6cc187c7050b02))) (q (q (w 0xc3a0d9c3f50036 0x12dc0d9831908a2 0x16602c8257097a 0xd144368ecf10ad) (w 0x2520d9c059068e 0x6cc122425791d2 0x9160a58149028a 0x1e3c6af83c701e9)) (q (w 0x15fc3d5858d0ede 0x16402e87050aea 0x5240a281b30da6 0x91412b40f58296) (w 0x14d207ac7a301ea 0x19541f0806711aa 0x12ec25c83450682 0x353402c805d0e0a)))) (q (q (q (w 0x52c0a481450a36 0x3d41d9851f0dce 0x3d202cc059023a 0x16602c876f0a3a) (w 0x16403783d7077d 0x3d64168d9280df 0x5160f087f90e25 0x2520a4c43d1aa1)) (q (w 0x52412e414b8566 0xdcc10483ad10ba 0x101c00d86391bee 0xecc02b85250a42) (w 0x173a0a4c33f01d6 0x90c28c405b80b6 0x11a43a141b388da 0x101c00f41e18d1e))) (q (q (w 0x29441fe833f081a 0x34406680a10a42 0xcfc2068406848b 0x95e0508a5107fa) (w 0xe52122c51d0489 0xc3e06a83fd0686 0x2d8c29283150d5d 0xecc02b861f05c2)) (q (w 0xb8606782450142 0xc561d980570129 0x122c0d94319809a 0x204420d83cf056a) (w 0x109428c41b39c42 0x4544548243176a 0x6cc7108a0b1022 0x171471082910692)))))))) (q (q (q (q (q (q (q (w 0xe4418c85211416 0xfa4198842d05c2 0x16428e8385048a 0x91406a83948367) (w 0xd0c1fe40d58366 0x2840d980d505c3 0x914050830e81ab 0x185a187c3190367)) (q (w 0xc6629086af0afe 0x204450582430779 0x45c4548521022e 0xc3c18c83910692) (w 0x2841f483310666 0x10b40678385048a 0x6cc06a804d0862 0x27ac2a2430f80b2))) (q (q (w 0x14745248407177e 0x103420581170a42 0x134187833f0686 0x10b406a838507d2) (w 0x159427b40d58366 0x6ce02c8bbf092e 0x6cc4f585a10f31 0xb120d9c3ad087a)) (q (w 0x2284498856511d6 0xc3e02c8af90566 0x3ac1c28df70365 0x44c06c830f0a42) (w 0xfa419880b10236 0x10341498a51048a 0xe54028804f07fa 0x28406a80bf05c2)))) (q (q (q (w 0xcfc2908368809f 0x284218802d07fa 0x13142e08846805b 0x12a412d82fd04e2) (w 0xd430f8b630aa2 0x147426b821d0c62 0x4dc30b857f02ae 0x2c435f8b4b0d5e)) (q (w 0x294412280a10662 0xecc02b85250036 0x15c0a540518a42 0x5241fe40d58766) (w 0xfa401a803f054a 0xa7c4188d40807f 0x13142f783a70bd6 0x145406cc059050e))) (q (q (w 0x122c28c84c50806 0x2fc148806f0836 0x282c4088df70b8a 0x147431c803f062a) (w 0x91405083310162 0x1484027802d14a2 0xff42068148805b 0xb402880cf0a3a)) (q (w 0x91405083e90162 0x388406a402d94a2 0x147452482450a42 0x9dc20583430bb2) (w 0x20ca016c0a1005a 0x1641a4403f89de 0x3602c800c809f 0x2b42003c059000d))))) (q (q (q (q (w 0x164272405180b2 0x35602c84548143 0x1f820a4c05906a9 0x16461f414b80b2) (w 0x6ce02c8cd082af 0x3422015c0590055 0x164267424580b2 0xa4602c8d2884ef)) (q (w 0xf6a170c0591b39 0x16410642fd80b2 0xc3e02c8800841b 0x387218ac0590ac9) (w 0x164669431980b2 0xcfe02c85bc8667 0x10821a0c0590ac5 0x16429f434380b2))) (q (q (w 0x10ec236824280b3 0xa0c0158284868b 0xe440ab402b828e 0xd1e215895c82af) (w 0x12821a4c5b70e99 0x5941958327167e 0xb476641658e2a 0xc9c4fb4355944a)) (q (w 0x35e41ea43698652 0x1b6a1b9c329064e 0x33cc34843858fb2 0x45c3a487670cde) (w 0xe4603981830236 0x1d4c2bf851f0709 0xe1619583250a36 0x2541a4c3490ead)))) (q (q (q (w 0xeb636d830d072b 0xef619383250fa1 0x15fc3a985210e8a 0xe161c2875b075a) (w 0x1d5a1d6c5bb0129 0x2c41b9416582ca 0xca419285bb04a2 0xe141c880d684a3)) (q (w 0x15021c8c0470e2a 0xe521dfc3290656 0xda43b343918722 0xe56291875286d3) (w 0xe161c283910afe 0x48619483250241 0x30621c8c51f02c9 0x39c34883910446))) (q (q (w 0xc9c4f583d508ea 0xe1437c874d0652 0x90c56480508653 0xca41b44391850e) (w 0xc6a194c3490e9a 0xef43ad436989b2 0xe1437c810f0652 0x1c54128816487ab)) (q (w 0xe520b2c74d07aa 0x5963a481650afa 0x16ec1958327167d 0x1d5c3a683d50e2a) (w 0x1d140b286db04a3 0x16ec068837282cb 0x1d143a683d50e2a 0x1b6c1c286f902ca)))))) (q (q (q (q (q (w 0xca43ad83bd04a2 0x7760ee830682cb 0x4860b285790241 0x592128c7d10eb5) (w 0x8240328329877e 0x1d8c33780bd10c2 0x15e4090843d087e 0x4861c286f902ca)) (q (w 0xdce1de851b0eb5 0xc943a2851b04a1 0xca42bb8753064e 0x14840b282090692) (w 0xd2419485770ea6 0x132a128c1650412 0x14843a983278aee 0x53c0b2832b064a))) (q (q (w 0xe1437c80d104de 0xcac19283268653 0xdcc3a9416582ca 0x53c194874502ca) (w 0x1d24068825104de 0x4861c286f90242 0x3c320b2c16b01e5 0x130447242518766)) (q (w 0xe42192cdb50776 0x15f40488327816e 0xaac39681651752 0x65c4a587390766) (w 0x59612885bb0716 0xc1428081150649 0xecc0b581650e86 0x16ec1c581970e72)))) (q (q (q (w 0x284c4b78ed282cb 0xe2c22e868f0b76 0x76c1d983050e86 0x9462e4800683b7) (w 0x4420bcc1790e49 0x324423430580e2 0x112413e4325819e 0x10d42088ed88653)) (q (w 0x1c8455687248657 0x11c37a866b0e52 0x14242f883508693 0x1408a8a2886a3) (w 0xdce06380ed0016 0x9f40c78475139d 0x1740bc840e870b 0x66c15d4179808e))) (q (q (w 0x17428f8ba28337 0x199c18686688723 0xc3438741fd83fa 0x17428f819a861b) (w 0x21240f98280872b 0xb8c615889302aa 0x7fc1c88855072a 0x66a0f9c05d0a3e)) (q (w 0xe440f981f91856 0x7ce02e851f03fe 0x2e1408b8bef1485 0x17402b80470e4a) (w 0x2740d741f983e6 0x8cc03981711856 0x7e417181f300ba 0x6be039819a813b))))) (q (q (q (q (w 0x27602e81f9013a 0x4746158e4708f5 0x27417181f302e2 0x1cc02e81f9035e) (w 0x249c2b3409d83f2 0x7cc02b83b3023a 0x174023803d01d6 0x7aa0d7c11b013a)) (q (w 0x6bc08e811b124e 0x15c1d9809d01d6 0x7aa04ec1f300ba 0xecc49381830236) (w 0x3ac08e81f300ae 0x1bc20c1c05d00e6 0x7c419141af861a 0x7cc01e82e302e2))) (q (q (w 0x60c02e819b013a 0x66c3c181ae8337 0x60c0fe811d124e 0x7cc02e80570766) (w 0x66e5fa87ec8307 0x62e02e81830315 0x105c1158e39098d 0x148c1a482870c32)) (q (w 0x11c38b81ff03e6 0x60c0c5811b013a 0x148c40a409d80ba 0x208a0c1c09d02d6) (w 0x8ec154418b87d6 0x35ba0d7c26f0082 0x7dc27141eb813a 0x5ac2f480470e52)))) (q (q (q (w 0xe0c38e41f1813a 0x86c08f41f3808e 0x32e40b8820309e6 0x1bd402b83b301a2) (w 0x5ac40a80d7008e 0x11c33c41f7813a 0x2f401c826c83f3 0x61c78583cd051e)) (q (w 0x2440f9843b03f2 0x27406b86f503ee 0x290c0bc4039808e 0x15c121851f08da) (w 0x11c37a816b102a 0x7ce0c3809d01ae 0x5e20fbc09d1935 0x1bd402b81f716ca))) (q (q (w 0x7cc21d809d01ae 0x205201cc0470072 0x35c37a816b07ce 0x11c01c8729013a) (w 0x7e606680de83e7 0x7cc0fc81af04d9 0x11c37a80390e52 0xe60c1809d01ae)) (q (w 0xa340ec81e9030d 0x205406b86f50072 0x61e023809d02d6 0x2f4068819b0121) (w 0xe40ae826d0162 0x5ac40a80d70dea 0x1c820cdc047013a 0x5ac40a852303e2))))))) (q (w 0x1bd4146828b17ea 0x11c01c809d01ae 0x11c37a817902e2 0x66a0d7c09d01ae) (w 0x6bc0c18721030e 0x5ac40a851f008e 0x183813a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,98967590600839),(6,98967590600843),(8,8523359635189950996526),(10,657604719695413264),(11,963153018081967506588764373062),(12,727939572995843260595935985704),(13,11677450286),(14,6612357719400096767539256075337800),(15,1117024664419754118),(16,126455515504777),(18,136903090692231),(19,968376736503873600),(21,1121499123834855559),(22,14161666199),(24,5030574912670249091632906623893639),(26,1458299),(27,139104932995265),(28,12483625023),(29,7932933201199121899654),(30,139102583791803),(31,9187564034427402395801),(32,12416393279),(35,516155),(38,1761403),(39,116561924391106),(40,1121515618656944322),(41,1121499123834839191),(42,105561304514607),(43,639039),(44,76473745587108476802629746),(45,1035930181091385399),(46,1581239),(48,5906227217),(50,1499259),(52,1117010367546867774),(54,74961887160650264221007992),(55,64080706301457851414093963),(57,14429937839),(58,76473561092630749182853276),(65,5313225301460251009071),(67,102264984445063),(69,544971292194054161),(71,562985691509022737),(72,14362820694),(73,78620450742346),(74,8188248126),(75,119309226369078),(77,927841584970907665),(78,1581119),(79,8486470648441659875442),(80,76473745650158873196691650),(84,968376734557823090),(85,100617059254407),(87,927847086019018816),(91,121510464962674),(93,13020323963),(96,1017931176080760946),(97,1040450275608043655),(98,9187559539076192723097),(106,1121515617918664857),(107,12885418039),(108,5132066193385010265678384666443890),(109,138548666654744),(110,788210208400785510),(111,126456119214201),(113,119304998051895),(117,14362787926),(121,531483586009358398),(122,8855220860884947025980),(126,1135020366265188440),(128,1103501218133999731),(129,5132043897769143028216695358832755),(130,8486470661086043594866),(131,1712220),(134,138552290533454),(135,102816619053134),(143,69521167655616869062197363),(144,67),(145,7084369463005371957271),(146,968376736571383955),(148,8389353535),(149,1116998272919207993),(150,8855256894083166822423),(151,1116995522328051832),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,122105197422654854925770786),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(162,1135012671697158205),(164,1139532215182966941),(165,98968060395688),(166,3947895998188370403342),(168,8188248123),(169,4612194984015260295197),(170,132503701987442),(171,75263639108311990523805835),(172,1022381993511927846),(173,846779546229489707),(175,968354193495605302),(178,569510450458629531428922548271),(181,12885426239),(183,819750800968704134),(184,14429921343),(185,1035923583082487942),(186,74959009283906837427200087),(187,9298194954321861992519),(188,131953677172799),(191,1135024764311765072),(193,14094385215),(194,69521204589650608743833750),(197,4243233072146943565850),(198,68725315444761),(199,720976),(200,58639839069350577686233202),(202,67077927297079),(204,14497112150),(205,1116994974518140991),(206,7919788094),(209,8855301948774091194429),(210,95669055742090),(211,102266125508746),(212,102266259726474),(213,8855364976076176875535),(215,131953879097407),(216,6936818045460558168178),(217,842273747646120104),(218,1035927980323299356),(220,594281647309348233938868519050),(222,1044962120431878259),(225,7919788091),(227,131957033328807),(228,136351656599614),(229,626472923849592661209804882034),(231,96217804750987),(232,1116992771334234174),(237,475416127140564098874016751663),(238,6752183906659083624462),(240,1135012669683269696),(242,67078329974839),(245,136351858401343),(246,837768498751094899),(247,124258908258418),(251,16174759999),(258,9334921798841399623852),(259,75263971167721363864731762),(261,100617462112370),(262,1139513522344231051),(263,355820107844632593),(264,118761685926043),(265,968356942274601040),(266,1121502422705283248),(267,7932942225992777425031),(270,134155586650226),(271,9150665992094834155567),(273,102816619585650),(274,100617327632498),(275,102816350888050),(276,1121523315305283751),(277,134155586912370),(278,819754100241612915),(279,7158178972145177116786),(280,1859699),(282,76169927342866526766587951),(283,1035941176207663182),(284,68312278770055771986509938),(287,124808731189362),(289,1139547609688113266),(290,8523238036351483216022),(291,35738289111088),(292,7600878278377810149430),(294,35738154893360),(296,9187320822455069933703),(297,4390617853758443741226),(298,2535603290167208466457010643533871),(299,9187559539076125843607),(300,14563377217),(306,1035933479089356863),(307,63228026216510),(315,76473745442975696809074802),(318,753752),(319,102814740168732),(322,1121499123901980838),(323,139104933027954),(324,9298023806542314602512),(328,98967590625448),(329,117661905338483),(330,6936818045462101983346),(331,1597563),(332,118211661160562),(334,1121530463137374361),(336,968374536943911051),(337,16912302143),(338,134704335839346),(339,1139542660073562226),(342,126456051982442),(343,7718363195),(344,7932937721842857205875),(345,2064507),(346,753744),(347,35738154917936),(349,16912859182),(351,968387731620257906),(352,67077927321655),(357,549504033309073455),(358,8389353552),(359,7600923335263932358715),(362,138551350722624),(364,1117024664419229808),(365,968376736504135827),(368,1085466478256726161),(374,963875881360449600),(375,1139535512979595432),(376,1116998268691046464),(377,131955220938844),(379,1139543211641249949),(380,4501550551667818635311),(381,8486367060702695964735),(382,1085484072456175761),(383,1139547609016713330),(384,544997684231544857),(385,9150688560678224183411),(386,84672462856327),(387,6752183906659150979086),(388,626472924402940925382088851629),(389,16643973175),(391,9187564034978970435768),(392,896319142465953906),(393,1017928977057505394),(394,76473745488014991617630322),(395,8486326530506415587471),(396,98967926169768),(397,842273746773524594),(398,67076048273463),(402,1135025313731919996),(403,76473745654659724179161202),(404,8120926233),(405,9150580474289180573846),(407,1080966173405634672),(409,98967590600871),(410,1139534964968824946),(413,1121528810648805490),(415,5132066194291889147383434245005426),(416,75263565325837645441851527),(417,9335173996571838972018),(418,1139547602573566041),(419,1035947225468428422),(423,1117019164310978624),(424,76473745533045489326555250),(425,118761685409906),(426,127008090284239),(427,569507429804409063629130448975),(430,842273745229897842),(431,118761685901447),(433,101167351881842),(434,9298239982621621100591),(435,1035941177416278150),(436,8523418181985845297266),(438,1139547610090717298),(439,136353804116083),(440,124259646742642),(441,927842140230492307),(442,1121520566459342962),(443,1040433780785995891),(444,1121523864993980569),(445,69520134538887693346340978),(446,9187514494833447780466),(447,9335169526510537777267),(448,9335174029561080242357),(450,131955220480029),(451,1139528917520367730),(452,8855274910680699592786),(454,562985691710423069),(455,113257281716314),(457,5756032738067560767504),(459,1810520),(461,124259378307186),(462,702641815480746077),(463,569508639874179046496250413171),(464,6863013045421294633075),(465,623994322433215862025000280111),(466,9335174021861613166706),(467,1121520564580032626),(468,96215253868599),(470,64877293453371),(474,76473561025081153355620509),(475,68727396458558),(476,43985767284750),(485,842273745968218226),(488,8855256877590693937214),(489,6604497395416012644378),(492,430850286021438318554980401178),(494,1022417731935420554),(495,475425499119963077404219588671),(497,131955422773392),(498,55313890626411505520074769),(499,100617059360889),(502,119311172780147),(503,1040449725516931207),(504,294664187425529203101050404882),(505,626456299680519723188659241094),(507,14563647579),(508,136354006147224),(509,56524034345510701504708722),(512,9298276030114432434290),(513,1139547610090455154),(515,9187577558973267247304),(516,116010826260627),(521,7718232126),(522,6715317440110234353712),(524,76171477238698530483658866),(527,995362593965686810),(529,1017931725836279922),(531,127005874454574),(532,63229099958334),(535,9187523502031762817175),(546,8120819785),(549,842274297670066290),(550,968391028141899890),(552,1099002566443196530),(555,1121523314298642585),(556,842274297670320242),(559,12483215422),(561,1139547610761625714),(563,62266763908452683994365999),(564,8389263389),(565,8486470661088258408595),(567,14315123812294747291714),(568,1139534962686836850),(571,562999986166915098),(575,563014832191529022),(577,62266395009605503776464943),(578,76473708626048742719709299),(579,16913244316),(580,50032745603101),(581,68727060783121),(582,1117024655157944337),(583,35737886384145),(584,517963990832963654),(585,481935743771074586),(586,13087727702),(588,8120893520),(589,1139516821147631786),(590,9298280536463375671411),(591,9334903783343110029358),(593,1139544860371943580),(594,1098993770350174322),(598,1777744),(599,8486466149787485339698),(600,8486520188039171563634),(601,1098981125093744754),(602,1139547609687883890),(609,1035933477478645823),(611,950361788171845811),(612,138546787246155),(616,1139534962821079154),(617,1135039061318697024),(618,9334894774494520754291),(621,6107562013),(622,1040449725516800150),(624,102264246067216),(627,126458199466099),(629,963856090151149596),(630,136354877857907),(634,1117024664621220008),(635,136349911539792),(636,1080981572138270806),(638,126452091969575),(639,1035941171979771982),(642,1116978477548396571),(643,10201554968),(647,1085495067303846033),(649,138554573168812),(651,7932942225441947869299),(652,1135033562149388407),(659,1080977173152145472),(660,7785363769252576936051),(661,76169411027718040785748122),(662,138550679920694),(663,968376736503914610),(664,8486470650642897944723),(665,117659958960234),(668,4243215057748501389391),(670,6174662673),(673,8523364138790316728434),(675,7932942225440538411122),(676,58639802117304089165480050),(677,6107553869),(678,842273747041992818),(679,9335174021863425343602),(681,4464643538427195088921),(682,105562847576088),(683,100616656593031),(684,16376160370),(685,1139547610493419634),(687,4612167953620597448730),(688,1121515067424546930),(692,1117024663345430617),(693,62126769537071),(694,9150404794861318799407),(705,123314861355260900778098742),(706,9150666030035837517881),(707,5839126553),(708,4612231019409349025851),(709,35667554893689309088047126),(711,549505682576826430),(713,118209782366265),(723,8120926295),(724,69520134538887693346193522),(726,1007731),(727,9298280537012527595635),(729,8486466157484066848818),(730,6715029224029075980314),(735,37783470306985980824371256),(737,131954348261392),(738,1080990366620901488),(739,74962256289195867029110840),(741,76473745370909305805553778),(742,9298239962826452434991),(743,1035930181091385402),(750,972895730300936330),(751,1139547609687761010),(752,113260167823448),(753,508942495712141337),(758,1139531664151781490),(759,1139547609419292786),(761,100616455217266),(768,103912103747640),(772,4464643538427194843158),(774,8523368657783107240086),(775,101712409403439),(776,3350823),(777,118209782169742),(778,3187015),(779,1035908187906162790),(781,14942313105852063088706),(783,1080944184179867760),(791,9298086840439994327101),(792,80273610948714),(794,4501298320399321505818),(796,1884387),(798,4612167936026263920666),(801,8486466157489234174016),(806,8389353560),(818,684627416971264024),(824,8855301932278463569979),(853,783706608773414958),(855,819735405792378934),(856,837749804301860922),(858,47833453879321),(859,927821796849270862),(863,80273610948698),(864,102816686727315),(866,837738257751597114),(867,9298086840439994277935),(870,6899870495975064780863),(872,1139547611030061237),(873,1135006073687965820),(874,9334894775044343546003),(875,508942495175229478),(936,9150620994039631102016),(943,58639802162356030840946826),(955,8597218685024632193230),(959,8523269561548874596490),(998,1080969473349263407),(999,43985767317574),(1001,9335115465721481019580),(1002,1080966725309087856),(1003,3948067152569081397311),(1005,36574249303445074409611343),(1006,1117024659184681049),(1007,1117012018828288152),(1009,9298240003516235120759),(1012,4612167953620597694493),(1017,4464575984432314523670),(1019,131951865233501),(1021,4353895520541424082966),(1025,12483256427),(1026,74960559017599351705911430),(1027,105563586011200),(1029,136354878636151),(1031,136353804632183),(1032,136354878374007),(1033,14563549263),(1034,102266258858047),(1035,96217603448967),(1039,463919145969901590),(1040,109962371203209),(1041,481935193411149850),(1042,1022375945392742442),(1043,4464621029226359283768),(1045,869297544769192109),(1046,1080959577744744497),(1047,139104596893867),(1052,963850593868234838),(1053,136349643120727),(1056,16912957563),(1057,1116998272918962240),(1059,1134987379708313724),(1061,74961887021007882399752251),(1062,100615448510550),(1063,9334894772295564476554),(1064,7158165463547801387146),(1069,1135024766056366199),(1070,1117010367546597430),(1071,138555109105784),(1072,1121496924475826326),(1073,68727396327486),(1074,968374537212289166),(1075,1974499),(1076,14315123807345938333762),(1079,1139516821147631770),(1081,8855486620552029077654),(1082,864771402401169472),(1084,968376734759108743),(1085,102814740168794),(1086,968374534997622918),(1088,102816082477195),(1089,14430003350),(1090,105565331505215),(1092,968374534997680271),(1093,113811198787734),(1095,1116998272918937664),(1104,1523835),(1107,8120885328),(1109,846779546229653676),(1111,1134992875118403645),(1112,1049465170840576134),(1115,62128246087705),(1116,9335151504415446753448),(1121,35667554911710304667295782),(1122,10469990428),(1123,66528037494863),(1125,139100771664029),(1127,517946946456313882),(1128,864793943195304000),(1131,139100771729565),(1136,102816753819802),(1139,481918149437308975),(1142,1116998267818156087),(1143,563012083009683516),(1145,824243403734728790),(1148,684626314170916880),(1149,76169189644251362562154550),(1150,9150512881256066572303),(1153,7748497304351115518041),(1158,4169446089253156413457),(1160,85771571404816),(1162,136347495137296),(1163,7896071217903967928342),(1167,12885418031),(1169,7896071250343856119871),(1171,131955220938833),(1176,12885909568),(1177,1080943079768596527),(1178,1139513521673158810),(1179,864786796167815192),(1180,118210855911559),(1186,9298194926832661831741),(1190,1116998273120706712),(1191,7084387452663326171179),(1200,8486326530506415587462),(1202,806210858115325990),(1214,1040450275608019079),(1218,118211594494102),(1220,1859791),(1221,16107135088),(1224,9150535403650169659421),(1227,972895730905047175),(1228,8375384821547146109007),(1233,1040449725517127830),(1248,1121523862846480534),(1249,549489738181656602),(1250,68727396507707),(1251,102816619479187),(1253,113809789468811),(1255,131955220496465),(1258,113809789468807),(1265,869297544769175725),(1268,58639802135330033620893830),(1270,118211392782471),(1275,563017029738184778),(1280,1080992019110232231),(1285,126456051982426),(1292,102264984510599),(1301,544971293200973849),(1302,837749804301860987),(1308,842270998531358858),(1309,116011027513491),(1310,8855473083357954695207),(1311,68723839295536),(1312,1135020364117278746),(1313,7584055375),(1318,124806851911818),(1323,126456051982423),(1326,9150422765828649181232),(1332,9335174029561080512725),(1333,824254399454986286),(1334,1139544860908806301),(1339,102816485294234),(1344,563012080190840879),(1345,118207567044691),(1353,9187564044322335940742),(1359,972895730301067417),(1366,544997684231462937),(1367,101167351947411),(1371,1121523315305160857),(1375,127008090284167),(1376,1117019165250478158),(1383,1121523315238314134),(1385,1040450275608289415),(1387,616564265785070719723181252782),(1391,842273746773524627),(1393,1121523865061089449),(1396,1121530463137489065),(1399,116009685147786),(1404,12214820918),(1409,6715317473095985897526),(1410,963883580156223566),(1422,136354877857898),(1426,119311374639250),(1434,1117019161089728528),(1442,6899906535768877908119),(1444,105563652882448),(1445,873796744135131270),(1447,4353949574183386660902),(1448,9187311815255613735056),(1450,8486470663288824971398),(1452,62264992935439469585588271),(1456,968391031765778567),(1458,7584022607),(1480,4501523518525920698394),(1490,864787345521631296),(1492,1117019164310954048),(1493,833262149740863630),(1496,118211594363033),(1500,4612235490020338933786),(1503,16912711773),(1506,121510397894802),(1513,1121530463808970936),(1515,58639839069350577686372486),(1523,1116978479696125980),(1524,136349643128921),(1526,1139544862250991788),(1532,1139513522210095274),(1533,1035933479626129471),(1534,118209245298823),(1540,6752183951195412414550),(1541,105565330948159),(1543,968374537145409671),(1552,1080981568514555993),(1560,6174736449),(1562,35738289143864),(1568,131957033476281),(1573,9297996744808886403130),(1575,1080977172481056822),(1576,136353804386393),(1578,50033282474013),(1580,117657945587801),(1582,517963990832963606),(1586,9187577548526832779416),(1594,62126769504303),(1599,131957301805227),(1616,7158178974346951868550),(1621,9298194954321929101383),(1631,698125018626482258),(1632,950344741714362459),(1637,100615448510488),(1651,563012083009675324),(1652,68727060684829),(1653,4612194984015327404061),(1667,1040432681274720431),(1676,1040449723772100783),(1681,4243233078744013488178),(1688,8486430115490425069607),(1693,481917598943272974),(1698,481939042305957930),(1700,837769589873303595),(1707,1121523315305357481),(1720,68723839295544),(1721,14831984719),(1728,68727060275217),(1735,292768064666525721),(1737,35738289143856),(1748,13825433678),(1750,1139543211641364653),(1754,7600923328665922953231),(1759,1117019163908300858),(1762,76169041899118552712396847),(1763,806211407535628314),(1765,1117010369157455950),(1783,4612235521361185693788),(1784,138554572234864),(1786,35738154827823),(1787,126458199982199),(1788,62128514523165),(1792,1080962878159519856),(1808,126456051982451),(1814,69520835524148247247929391),(1815,113262180917326),(1817,1116994970222714923),(1819,136351925100664),(1820,1139544862251032757),(1821,16644006008),(1822,15436046438),(1825,102266796204086),(1828,126451824091242),(1833,102264782938136),(1834,1117024661198004336),(1835,1035927980054863896),(1837,1117005967486820430),(1838,1116994972370542650),(1846,1135039057962598493),(1849,1135024764043100249),(1853,126458199466074),(1854,1135033564296872055),(1857,1117024663345487984),(1868,131953878589552),(1870,126456320450662),(1873,68727060783183),(1881,1135009369000632363),(1888,1117024656970113136),(1890,1080990362393010288),(1893,1080981566702403663),(1894,1040450275608486038),(1902,7674777891947433508999),(1918,1080990368768385136),(1922,126458199466090),(1923,1035945572509343772),(1926,131956832059439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577461 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e0fb81af0335 0x61c13680d104ad 0x205401c815d0e42 0x35c02386f502d6) (w 0x60c0fb81af013a 0x2740b588150a46 0x11e10682ba8073 0x88c22c8d0702c6)) (q (w 0xcc4204877f123e 0x1024149809d0072 0x884023877e8307 0x1b7401c80110282) (w 0x29aa0c3c09d123e 0x5040c3826b008e 0xe404e891f0022 0x67c19941878a46))) (q (q (w 0x6c407c824b168a 0x9ac68381630d56 0x88c22c83630896 0x247c0c18187094a) (w 0x11a0c1c039013a 0x1254122877f0282 0x10740688073024a 0xe404e891f0306)) (q (w 0x16a428b82fa808f 0x1074068807304da 0x60e0238039013a 0xd342f48b4f0dd5) (w 0x247c37481830dc2 0x53c02b8047013a 0x2f43048936830f 0xa1413686f10162)))) (q (q (q (w 0xd3401c85e9030e 0x247c37481830dc2 0x61e02b8047013a 0x61c023809d04c9) (w 0x348c1f5874e830f 0x1d5410482230c62 0x1d7c13580090e96 0x1b040c180471102)) (q (w 0xc4a0cdc039030e 0x213430b86311186 0x1b0402b85e915de 0xe431c814f019a) (w 0x1eda0d7c0470336 0x4a43c68cab169e 0x76602b83b30bd2 0x7643c888c30ef9))) (q (q (w 0x684106854d0546 0xe402b85e9035e 0x5740a78183008e 0x208c3ac41af830e) (w 0x2134428831307d6 0x3e443d8a4d15de 0x61c36081af01ce 0x6be0cd80cd0072)) (q (w 0x213466587f30c2d 0x1b0402380f9025e 0xa140cd80cd0162 0x1d3a097c1af0072) (w 0x2d2c426817518ba 0x2f406680b10d82 0xe422c82850336 0x19f20bac1af04d2))))) (q (q (q (q (w 0x76602b87f30fb6 0x19ec0f4c27b0499 0x75c04e816b03b2 0x7a433a41d98592) (w 0x5e45eb82c903b2 0x75428f806d03ae 0x5d400781a100f6 0x6bc1428459025e)) (q (w 0x60c023803902d6 0x2f406680b1030e 0x302023c09d0336 0x334526887b0b16) (w 0x5c402b85e90162 0x1b601c80f9008e 0x11c020817118b1 0xd34073818b0922))) (q (q (w 0x10fc33b412f80ae 0x273a0b5c0470082 0x63c02b83b30a3e 0xf7a097c12f02d6) (w 0x274036812f0446 0x18e4060406d8072 0xe402384bf02e2 0xae0158250825f)) (q (w 0x11c02081711245 0x4bc0b5c539013a 0x247c02b806d0dc6 0xf64371406d813a) (w 0xe407880e7123e 0x148c261412f813a 0x3720bac09d019a 0x5d401c80f701f2)))) (q (q (q (w 0x1ba206ec06d025e 0x293418d83df02da 0x37411180c1026e 0x11c0b8891f00da) (w 0x27401c80f701f2 0xaa40f38b5080db 0xae45d581d50206 0x147c1ef8219057a)) (q (w 0x59c094831b0f1a 0x20e4426877d00fe 0x3dc078806d0dc2 0x5c401c891f01f2) (w 0x1b60238041013a 0x2b7c41c40ab8156 0x2ac366803881bb 0x11c0b8891f0dc2))) (q (q (w 0x9844f44103813a 0x1b401c8103018e 0x247c37080ab0e96 0x40e04e804702e2) (w 0x1ec42680ab01b9 0x5c448f86e10206 0x376023809d0072 0x1ec650806d058d)) (q (w 0x2ac01c874b0206 0x11c0b8891f0dc2 0x73406e407b813a 0x247c370810300f6) (w 0x1ee04e804702e2 0x68405585f307f5 0x351435f40dd8072 0x15c3188617094e)))))) (q (q (q (q (q (w 0x351402b41038326 0x148c4e38102825f 0x37401c81a10156 0x17a43fd86e881bb) (w 0x1b408880b100ae 0x10449b8441123e 0x40e03d809d008e 0x15c06088250dc5)) (q (w 0x247c375804702e2 0x40c0088039013a 0x67c006828d0de2 0x247c08888e114d6) (w 0x64c03681710072 0x40e06e809d008e 0x11040238271104d 0x4bc371417580f6))) (q (q (w 0xf2c0c986eb094e 0x247c081804914d6 0x1b401c80dd013a 0x37404e891f0dd2) (w 0x20bc2cb81bc825f 0x7ac09982bb0052 0x11c0b8801115be 0x12453583cb0dba)) (q (w 0x37404e891f0206 0x376097806d0072 0x1ec02b816b0dc5 0xe42a6809d123e) (w 0x247c37480dd00da 0x24d415d407b813a 0x5c448f807b0022 0x1b406e854d013a)))) (q (q (q (w 0x6ca008c039008e 0x5d41748765051a 0x148c0948617108e 0x5e465086650d7e) (w 0x884130851f1102 0x11c02082c7058a 0x2ac036803901ba 0x74c36640118022)) (q (w 0x11c00882630156 0x127c16140418072 0x1b401c809d123e 0x11c008825f0302) (w 0x247c02082bb0082 0xf1c3eb4011813a 0x302c385852317f6 0x1cc07580570a3e))) (q (q (w 0x35c0088701110a 0x254008c039013a 0x3f41e488f88073 0x6cc5fc404182fe) (w 0x1fdc13e4047800e 0x10ec1438a6d00af 0x1b472a80f280db 0x25f42a183f70f8a)) (q (w 0x2dc3dc8795019e 0x1dd2036c0110766 0x170a036c06d0a42 0x1ee08b87f70a7a) (w 0x10ec61881150fed 0x274247865a813b 0x6c385867f04e6 0x1a8204ec0110e7a))))) (q (q (q (q (w 0x10ec04e8113070a 0x6ec4b0409d8766 0x4419780948157 0x38c1a9878681af) (w 0x15a413e40dd8b02 0x4a618e87868207 0xc72097c0111b1d 0x37c404a416b8022)) (q (w 0x6b43fb848d0b96 0xb1c16181130cb6 0x4c002822f0232 0x3d20b8c0110016) (w 0x46400889271116 0x68c39e87f7056a 0x16040b880b50236 0x10a43dc40f58e16))) (q (q (w 0x3d20b8c0110f0e 0x3d60b887870226 0x44c49387f70569 0x5c605a888b0232) (w 0xc2c2bd845306a5 0x5d40ce835282eb 0x123a0bac0110e16 0x196c0ba84530b0a)) (q (w 0x3d40b8801b0232 0x3d6008811b0e7a 0x5c63fb82590e79 0x5c476680c5003d) (w 0x1fdc08140c5800a 0x32841f583888207 0x1e1c0818861044a 0x2c0098005018a)))) (q (q (q (w 0x44c05a811b0f2a 0x4643fb82f301ea 0x240c13e40c58226 0x21843e1805d0fee) (w 0x2943ea80ed0146 0x2d605a8005018a 0x3d606280ed0fed 0x442c08e990129)) (q (w 0x10ec46783528207 0x39c08d81a304fa 0x3d400287d50e4a 0x1c2c3c380c501da) (w 0x1f5408140ed816a 0x2d4076870b000a 0x5a42f940b5818a 0x1e542dd83d0818b))) (q (q (w 0x20b418340ed8022 0x28c309806300f2 0x17439e800512c2 0x149429080110036) (w 0x171404a407981da 0x1e414c89a3057e 0x1e600887950b76 0x3bf4076c0110759)) (q (w 0xc1a03cc0790f2a 0x3b43ca40f580c6 0x1e6290807881db 0x1c2a081cc2100ad) (w 0x1e406380c90252 0x1e600887950b76 0x376076857b01b9 0x31606380c50209))))))) (q (q (q (q (q (q (w 0x14408083b50f89 0xa3421a8d711c02 0x346429482710506 0x3b047628acf02d2) (w 0xaac0098373018a 0x1c2c02e873d018e 0x1e1a062c07901ba 0x45449380c50b0e)) (q (w 0x1e603c80b50cfe 0x31620184710551 0x1e542dd80790129 0x2a0c62a40798022) (w 0x1a843ca810300ae 0x15e03c80b5018e 0x15e02b80dd0e15 0x25407b857b0151))) (q (q (w 0x4402b87251316 0xb240ad81c480f3 0x9c40a78011186a 0x88409282db004e) (w 0x6c03180790e16 0x1406480730222 0x4402b872501ee 0x1f1446b87f680f3)) (q (w 0x1e54110864d04fa 0x1e461080570e4a 0x19343e24095816a 0x3174117810311ae) (w 0x1e1c6108095025a 0x2c009800500f2 0x15c39280b50f2a 0x1e60b5870a80af)))) (q (q (q (w 0x6fa04ac0110381 0x4412340a98022 0x3760088d92816b 0x30d2076c01104b5) (w 0x4412e41018022 0x4a60088862824b 0x3ca096c0110719 0x48430d40f38022)) (q (w 0x5a6090886882b7 0x6a0b8c0111455 0x4423f401b8022 0x5e6008842882eb) (w 0x200cc0110031 0x442c740018242 0x60e008826682ff 0x7920c3c011076d))) (q (q (w 0x4412a418b8022 0x68e00885be8337 0x742090c12108dd 0x440ce41af8022) (w 0x6ce0088412833b 0x922034c01100d1 0x4416041bf8022 0x71600881c88383)) (q (w 0x1cf2008c01108bd 0xbac17187f71862 0x7241cb84b48393 0xe20e4c64d0f8a) (w 0x171409441cd9316 0x1742f78d570f8a 0x36409487c483a3 0xa6c02e85c50c72))))) (q (q (q (q (w 0x1ec3ba40d993c6 0x380203dc0d90a42 0x1ee2b0807b03a2 0x1ee03d843b0391) (w 0xb1408d82111841 0x20ac152831f0632 0x15842d281891c02 0x72421d83210b42)) (q (w 0x171401c407b80f6 0x6c51e80ec81b3 0x9f2094c5c50e16 0x46c03d87f70fba) (w 0x36203dc795022e 0x3620c4c98b0622 0x3620e8c98b0a8e 0x262c1d98355021e))) (q (q (w 0x90c4fb87c481b3 0x1ee41c580b71316 0x10d41f480d90eea 0x88c30641d38f2a) (w 0x1ee40e980f31caa 0x3643ba879506ce 0xd640e840d9886e 0x10dc21a829901b2)) (q (w 0x364036818881b3 0x454350406d886e 0x1f0c24c8385124e 0x1e54036843b0392) (w 0x626292801a81b3 0x43c0e8ce550399 0x10ec0e480d90766 0x562036c79500da)))) (q (q (q (w 0x82421981ef0696 0x161433f812508a6 0x6c0948a3d04e6 0x1cf43d885c50a4a) (w 0x1b401680b100f6 0x14841d9810f0e16 0x73429185c481b3 0x1dd403d809c824b)) (q (w 0x173204ec12501b2 0x9cc29e865b022a 0x1f1423980bf0cfe 0x6c04e81d10486) (w 0x1ec39e870b024a 0x2dc3ba806d0f2a 0x1b603680d101b2 0x154a02dc24f00b5))) (q (q (w 0x15dc2c5407b8ae6 0x3660398a18813b 0xd5a092c05d1009 0x15e401c412994ae) (w 0x72677e803882b3 0x10ba0e8cc4b0e49 0xe20e9c9c10506 0x23ec37b41d589da)) (q (w 0x210401c41d98e16 0x1bd45dc871083cb 0x14620f3cd490d16 0x8fc1f741e98a46) (w 0x204c20341eb8c72 0x15c43e5851f0f8a 0xd04152833d0f6e 0x15c43e5837d040e)))))) (q (q (q (q (q (w 0x7ac13685230f6e 0x1dec3b48c0f02ce 0x7a20b3c1e90a4a 0x4020b3c16701a6) (w 0x1d0c14a81e98592 0xf720f5c27100ba 0xc6c1e580f901ee 0x148c0f5894d017a)) (q (w 0x1cac20c863900ba 0x7be138810083d7 0x88c22581b104d5 0x7ce0b887ca83e3) (w 0x11440608599086d 0x3dc42383dd0622 0x7ac18d83cb01f2 0x3e429541f78556))) (q (q (w 0x3340d8884705ce 0x7dc111805d018e 0x7ac141828d0da6 0x2f4c0f941eb8556) (w 0x14ac0a1824b06f6 0x83c1b28661022a 0x64c0d0801b1bea 0xb2407c8685058e)) (q (w 0x9ac0f88847017a 0x43c0f583630896 0x64e02e87430446 0xd341e484c90f9d) (w 0x3bc0a241a18f1a 0x202c01c41eb81f2 0x27e063809e83e7 0x21ca0fbc4e70071)))) (q (q (q (w 0x1cea0fcc55b0bde 0x160407941fd929e 0x6a629181a883ff 0xfec31881790929) (w 0x20e2101c1330352 0x148c0d242078306 0x13d426f4211828e 0x146c0d2814102de)) (q (w 0xcdc09b821b8a46 0x8861018133065a 0x6b4073841f0ba9 0x1adc0d28a390716) (w 0x18c463f85210a46 0x146c1b6822d0b5a 0xcc409b86bf0442 0x6a410181330672))) (q (q (w 0x15ec0ba41a98422 0x6b642386310d5e 0x16540cc81ff0d7d 0x5bc26f81ad0456) (w 0x86c0d2861f0282 0x148c28d86b70c62 0x80c35781a90a42 0xcb41988337026e)) (q (w 0x19401c41378266 0x1ac4516815082df 0x15fc24a86fa82a3 0xe430b81998afa) (w 0x4de0998297026e 0xe20d4c30b0071 0xfb421c41ad809a 0x16c01c41ff886e))))) (q (q (q (q (w 0x846710819c8407 0x86e4418985009d 0x412110c4530485 0x6dc28940b98172) (w 0x3b613980ec836f 0x10da117ce430071 0x2d941dc843b0696 0xaca119c72f0a4e)) (q (w 0x136c3c9423b807a 0x13411d88a0847f 0x8fc08b869e8477 0xab401c423f878e) (w 0x91611d805d0a42 0x91e02e851b0559 0x1dcc123823f0f71 0x8fe11d8039048a))) (q (q (w 0x2a60be817b0151 0x24c20bdc36f0071 0x207c39c417d8476 0x68e0d1827c848b) (w 0xdac00e86150241 0x7613e818f0922 0xe2090c51f0035 0x33a438542478566)) (q (w 0x372124c6fd0d16 0xe2125c5d30592 0x78c05a424d9bee 0x78e291801a816b) (w 0x1cf2128c36f02dd 0x9563898743138a 0x9b20d0c1a10cc1 0x34c06f425787ce)))) (q (q (q (w 0x56404840d384ae 0x95e17a834282b3 0x412110c0b70441 0x10b413641058196) (w 0x1641b6828d02ba 0x388401c415d8486 0x8dc01c42599142 0x96e2278ad6846f)) (q (w 0x1dda12ec63906d9 0x1bd212fc5a5061e 0x16e411f42618386 0xf2416642638072) (w 0x2fa46fc8be684cb 0x1e543f486a084cf 0x2d941a282b484d3 0x1c44166870084f7))) (q (q (w 0xa2e2d681c08503 0x19ac3948aad0e41 0xa561a6807a8527 0x10ec62889910471) (w 0xc2c13182928473 0x62c3e142638236 0x1f720c5c2631d32 0x249c0c78e5b04ce)) (q (w 0x46c08e81170a42 0x131c1b6418b8316 0x12b42ad42638806 0x148408e8927099a) (w 0x17415382630c72 0x1a520c5c28b0316 0xea41aa801b121a 0x244346864101c6)))))))) (q (q (q (q (q (q (q (w 0x360432442678b02 0x37e43cd428b8e56 0xd5449384690ef6 0x244133828b01c6) (w 0x47408b80390b02 0x8fc450818b0406 0xd5429e877484cf 0x1c9432d8e6d01c6)) (q (w 0xe42c0809104ce 0x62c101811d022e 0x2284101418b9142 0x3f40208b0484cf) (w 0x3f642082028083 0x182101c51d0315 0xa2e32487191cba 0x19045f380610d29))) (q (q (w 0xdc0ca828a8527 0x80c08d811d0316 0x65411c85e0832b 0x18e402e828b0526) (w 0x45c08e811b0406 0x79411d818b006e 0x16e0c5851b00b6 0x21203fc07f0035)) (q (w 0x6ec0d240858376 0x1de03b801a8317 0x5ca0cac1bb0401 0x6ec51d41738376) (w 0x8060dd839e834b 0x6a101c1bb109d 0x36400d4239974a 0xa2e5d5801a81b3)))) (q (q (q (w 0x6a149cc0f0035 0x6ec549429990a2 0xa8e0dd84b28537 0x14c2153c1bb0961) (w 0xa8400d42ab8376 0xaee0dd83f28543 0x28e2010c1bb0041 0x6ec2a442bd8376)) (q (w 0xb9e0dd83168583 0x1b52179c1bb08d5 0x6ec45542f58376 0xc3640b801a85f7) (w 0x612187c3a90035 0x2ff400d41858376 0x8160dd82048627 0x6a0c8c1910035))) (q (q (w 0x73c00d407380e6 0xc5e0dd8372839f 0x6a0b3c1670035 0x6ec12d40d381a6) (w 0x5760ae801a8377 0x1c2200dc2b10035 0x1c3a12dc05b00ba 0xf3c224870b006e)) (q (w 0x11d402e84db04fa 0x191c08b868b0e02 0x16c08d8669023a 0x484385403780ba) (w 0x96c2dc88ef03ce 0xdc388847d05a6 0x45c345870101d2 0xde02e805b0dea))))) (q (q (q (q (w 0x3aa02dc4750925 0x22840e041e782d6 0x96e08a86568383 0x1ccc00ec43d0039) (w 0x231c39742b18e82 0x1b42169c7410e7a 0x8f62018263047a 0x1c8a131c1c1049e)) (q (w 0x173a18cc0391006 0xc66127831903c6 0x1c9418c81df14b9 0x12d218ec0370e26) (w 0xc7e2b582c91ae6 0x98c31c85210e32 0xdc38981c1063a 0x1c6218cc3190e4a))) (q (q (w 0x5d42e785210d8a 0x1c8c12783190e56 0x22840d443198e4a 0x1cbc293827a863b) (w 0xc744c482628643 0x3ac05b824284c7 0xe4127858101c6 0x704450831904c6)) (q (w 0x7060f280e3863a 0x95207ec0e301f9 0xc64187803701c6 0x24345a481e083cb) (w 0x3f4290872f0a4e 0x38c39d873d0632 0x7020f0c1e5006e 0x94a0f2c319061e)))) (q (q (q (w 0x7840ef80e31d66 0x77c51f81c103ca 0x7060f281e10632 0x14843ba811504d1) (w 0x1f143dc819b1266 0x210418c80fd0382 0x38e0f281e101c6 0x38e071851b04cd)) (q (w 0x76207ec02d03f1 0x1520cdc0e3006e 0xdc07188111c86 0x21c18240558312) (w 0x28c1004087819a 0x28e06886130156 0x70602a806503a9 0x76606382250155))) (q (q (w 0xd3a0f0c03703f9 0x79602a8065006e 0xada0fec16f00a9 0x57c4e580ef1096) (w 0x202c0ef82bf01a2 0x38c0fe82d91b7e 0x62402a81e50382 0x1f7c76e80308383)) (q (w 0x2d8407d811307f2 0x275401c880b132e 0xc00280cd0102 0x147402a80650382) (w 0x1560c387428063 0x29a2018c5210061 0x55c03740818736 0x20401681f9068e)))))) (q (q (q (q (q (w 0x90a037c02506da 0x15aa07dcb25178a 0x2042a74145828a 0x2ba41da82568103) (w 0xa1c13b831508ae 0x3d40514157851e 0x139c39c81df01a2 0xdc00885771d8a)) (q (w 0xc412c80250312 0x2a0411e87108147 0xdc37b86f50e16 0x28c018818901c6) (w 0x3bc09341878c72 0x7e44e5806f08a6 0xa9c2ac80d102be 0x38c01b82870102))) (q (q (w 0x1be01880250312 0x454073863d0d1d 0x3440af864b1396 0x1ccc048848b057e) (w 0x1cec39c87430afa 0x38c01b87130e7a 0x1bc01880250312 0x440518639030e)) (q (w 0x7ac23981d08103 0x1f404886130e3a 0x1c8439586b10afa 0x1bc0188025006e) (w 0x440518639030e 0x39c0f58dc681df 0x228406886130156 0x1bc07783a300fa)))) (q (q (q (w 0x61c01280a30c72 0x1f601b81890062 0x39f473d82d119cd 0x3bc03e8efd1e0a) (w 0x28c31c818700de 0x940ec80810022 0xc40c480a3030e 0x6ea018c51d0a42)) (q (w 0x38c130406f89d2 0x66c08a824880fb 0x20601880e30e22 0x1f603e81e31c41) (w 0xe2c05280930c25 0x3445aa8791023e 0x4427f85771c92 0x2943098077124e))) (q (q (w 0x6c0188b55023e 0x5640f1807d01a2 0x45420a401b9142 0x1bd46a4820f0c8e) (w 0xc400d81df0dfa 0x38c38580370dee 0xe84432826e80ef 0x1b5c04a814f00c6)) (q (w 0x15bc17881df1c66 0x34400d8037033a 0x36d404a407d80ee 0x37e434781150f9a) (w 0xc439781e10e66 0x184a049c01b006e 0x183c135409581ea 0x7fc0e381d303da))))) (q (q (q (q (w 0xada051c0d10742 0xc401b8719059e 0x2543078aae814b 0x2560ef80d10146) (w 0x24a051c0370289 0x1dc00d807d012a 0x2442bc801080fb 0x1f34183407d80fa)) (q (w 0x24e06880631112 0x46433881710cfd 0x70a04ac73d022a 0x3be03e87251d82) (w 0x1f439282af0f61 0x114083808881eb 0x222408a86130fee 0x15c39e81d71266))) (q (q (w 0x5160d58306820f 0x51408a86711be9 0x71c1bc8821020e 0xddc567861f03fe) (w 0x6c06883a101ea 0x15c39280370e7a 0x1dc077807d0062 0x2442bc80d68037)) (q (w 0x171a00dc07d0036 0x7c069827101b2 0x41411c86130e82 0x1bdc01884270036) (w 0x134a03bc0e3006e 0x1cbc00d807d84f6 0x34e01b80310a4e 0x1da06bc8071485)))) (q (q (q (w 0x1f43a0407781a6 0x1dc048818f087a 0xc401b872f0a4e 0x38c11740778036) (w 0x1f40f1881080fb 0x2dc31c81ca80fb 0x1f404081e30062 0x69c145407d8036)) (q (w 0x82c06c894d0552 0x1fc18982930532 0xdc04f801f0006 0x1fe0f1841d092a) (w 0x34e1c0863902b9 0x30241f48cbf0541 0x366068841d16aa 0x1c64077c6c50e55))) (q (q (w 0x3641c740f58062 0xc460481cf177e 0xf4a06cc0d1083a 0xc4c149816701ce) (w 0x2dc06980f501b2 0x1dc018809f0022 0x6c03e807f1142 0x9ec388407d83c6)) (q (w 0x37da06cc70f02ea 0x1c2445380d903c6 0xc407186fd189e 0x36603e80910036) (w 0x394c05a811909c1 0xe474e8e370602 0x14004829904e2 0x1dc00f880b0006))))))) (q (q (q (q (q (q (w 0x1de0f180d900fa 0x18e410e80a701f5 0x1dc2053c28704ba 0x15f473e8e7b1d46) (w 0x29c04880310022 0x78c00d807d00ee 0x28fc18f871080ef 0x29e0c2826c80fb)) (q (w 0x2d60188f0d00ed 0x19b4399811303b5 0x1d045b2873b0892 0xc401b87130e5e) (w 0x249c08a80a481b3 0x77c018877905f2 0x3d603b80d9009a 0x184400c80a918e9))) (q (q (w 0xe417c85831c66 0x77c02680f5078e 0x1dc00d80e301b2 0x6620e80b5097e) (w 0x4543e68db51a75 0x1cec39980a983b6 0xc401b87130e5e 0x1bf418f808081b3)) (q (w 0x36400c803101c6 0xd0a040c01b00ee 0xa1c2ef85ed15d2 0x1c640528a810ef6) (w 0xa2207ac1df0062 0xc7c051811507ca 0x20406880b701ea 0xdc00c80d903be)))) (q (q (q (w 0x6c05a803100ee 0x1cbc05487128033 0x1dc39d80370062 0x20601b8733006e) (w 0x38c37e885d16c9 0xb2a051c0190062 0xc46e580311c5e 0x24445387288153)) (q (w 0x6404080a9078e 0x39c31a40d980ee 0x83c0318111122a 0x229c71987bd1a76) (w 0x38da082c3c703be 0xf1c0488105114e 0x1dc00c80810152 0x20ec5b240d981b2))) (q (q (w 0x28c05480d9017a 0x1dc04080190122 0x1bd403e86fc8147 0x77c00d803101c6) (w 0x1f605180770102 0x55c2368b0504f9 0x2a043bd80a501ea 0x2d401887190e8e)) (q (w 0x2040ef80190036 0x29603e80a300ee 0x39ca054c31f01dd 0x2f45b280b59502) (w 0x1f405280a9063e 0x1dc00c80810146 0x46414440d98036 0xdc05a830700ce))))) (q (q (q (q (w 0x294054831f03be 0x6404080a300fa 0x2d9406c801b00ee 0x2544934019814a) (w 0x1f0c03f8091114e 0x1c9400d8031006e 0x1de07180190e16 0x249c08a84890d41)) (q (w 0x34c1c587c5059a 0x7243ba80b70f2a 0x6c071870b0e4a 0x1ee401880771142) (w 0x34ea00dc1e30032 0x1a8408a87cd0356 0x1e543dc838b0912 0xc43ba8725006e))) (q (q (w 0x1ada00cc0190036 0xe200dc6bf013a 0x38c72180779022 0x47c01783a080fb) (w 0xc406882f303fe 0xfc053407f89ce 0x6201fc28f08a6 0x56c09c40818a36)) (q (w 0x19e03381dc812b 0x6204ec0311c59 0x14e432940a38242 0x19e033865711f2) (w 0x964051807f0021 0x22c33d40118102 0x15c400386570aae 0x23f40a6400781be)))) (q (q (q (w 0xbdc58e80070cbe 0x2ea400c85ed0242 0x202c05b8dbf006e 0x1e42003c0310022) (w 0x1fe2b887b70b12 0x1fc32f808f0f95 0x36fc01b8ba9000e 0x19401c80a3022a)) (q (w 0xa94055400780fa 0x21c59a408196aa 0x65c03a820f0102 0x4844338b1d09a2) (w 0x2dc0688ac10032 0x36fc00380311016 0x4403280391752 0xfc2040c03700fa))) (q (q (w 0xad4326808d078a 0x141407f8c550a96 0x1ea43e586a50f32 0x212c0408bbf00fe) (w 0x2b045d48dbf000e 0xc401b80650072 0x1922003c07d0022 0x1f638e872b04ca)) (q (w 0x1a9c3cd84c90911 0x6428d800680ff 0xc9c08a8dc4800f 0x1bdc00380110032) (w 0x38c01886f5006e 0xc40df40818146 0x146c6fb408b81c6 0x6438080810116)))))) (q (q (q (q (q (w 0x3a42da408181c6 0x204345870108ea 0x38c01886fd0dea 0x1ccc28d81648103) (w 0x1c4c397873b0146 0x22e00c8031006e 0x202046c1a10f6d 0x45403e408f82de)) (q (w 0x4400c8007064e 0x272052c0310e32 0x2760528091022a 0x153a052c0fb06d9) (w 0xa1c03a886706e2 0xcec0188037064e 0x20400c80070022 0x6428d809c806f))) (q (q (w 0x219c05240758146 0x4400c8031064e 0x2d6411a409d800e 0x2040518317013a) (w 0x29e04580750062 0x39c10482e70c25 0x194c1c5847711ce 0xb44068820f0cb2)) (q (w 0x2a40cb80828153 0x22c11a80a70107 0xc418b809d00ea 0x2760518081022a) (w 0x65c3b8820f04b5 0x2740488f050afa 0x28c03a808f0116 0x1d600c851b0062)))) (q (q (q (w 0x22245aa8cc10c25 0x1c6438e807d010e 0x1d401b8bbf1142 0x344008809f0062) (w 0x84136407d8102 0x11417080890076 0xbf460480ab0c26 0x1fc04180871112)) (q (w 0x27c01f807d0d8e 0x22c20e80d106fa 0xdc01880a30676 0x44040800700ea) (w 0x1fa439040078032 0x39f4783857d0ee2 0x1c0488e7b1e0a 0x1d401b808f0062))) (q (q (w 0x542003c0190a36 0x21f404887550afa 0x1bec004800f0026 0x6428d80e3000e) (w 0x1a008c219000f 0xb94003401985ba 0xc607c80068043 0x1a01bc2b9000d)) (q (w 0x3dc003403b81e2 0x1d61628006808b 0x1a03ec2c3000d 0xb1c003407f85d6) (w 0x20e11180068103 0x1a043c2e3000d 0x89c003408b85be 0x2460cf8006811f))))) (q (q (q (q (w 0x1a04ec2e9000d 0xc6c003409f90f6 0x29e0d280068147 0x1a054c3a5000d) (w 0x80c00340b5874e 0x366468800681a7 0x1a06fc451000d 0x126c00340e388b2)) (q (w 0x3be151800681d3 0x1a078c2ab000d 0x9fc00340f58576 0x3e643c800681ef) (w 0x1a07fc7d5000d 0xb040034105857a 0x48616d8006820f 0x1a09cc217000d))) (q (q (w 0x834003414585ea 0x53e4658006829b 0x1a0a8c2fb000d 0x43c003415582aa) (w 0x55e1778006821f 0x1a0acc285000d 0xcfc003405380a6 0x5761e5800682b7)) (q (w 0x1a0b2c1b1000d 0xd74003416791ae 0x5d6188800682e3 0x1a0c2c4d5000d) (w 0x108c00341879172 0x65e5368006831f 0x1a0cdc86f000d 0x304003419f9b5a)))) (q (q (q (w 0xf601e80068183 0x1a0d0c52f000d 0x29dc0034027804e 0x69e1028006834b) (w 0x1a0c8c191000d 0xda4003407380e6 0x6c665080068357 0x1a015c02b000d)) (q (w 0x64c0034047808e 0x1b603680068327 0x1d0a003c1f1000d 0xa020ddc5ab04ea) (w 0x2ec05241bf989e 0x67205dc5ad009a 0x7ca0e0c0731016 0x18040c841c380e6))) (q (q (w 0x1af40004191861a 0x244423a84790792 0xec46281190b4e 0x10f403d85070322) (w 0x38f471d8275069a 0x70c0be8af91b52 0x6240e0807301d6 0x27c2af86b68003)) (q (w 0x11401880e701ee 0x1dac02d869680f7 0x1db202dc7850efa 0x202c0b741898306) (w 0x185a000c00100e6 0x2ec159401b8036 0x37dc00086390072 0xe745c8400180e6))))))))) (q (q (q (q (q (q (q (w 0xc401d80e7013e 0x4643294191808a 0x3020e0c3c90cee 0x194039863903ee) (w 0x64441c40018002 0x6462d5874280e7 0x141a0ddc1bb11d9 0x157c3a141c3852a)) (q (w 0x1cec39787330d1e 0x1f6164807c838f 0x2c4066801b1099 0x72607987328037) (w 0x2040c281a50295 0x60f180008297 0x51c0d382411c71 0x6600c8214828f))) (q (q (w 0x5620bcc17901d5 0x28020c2c28d02c6 0xa34571815909e2 0x9c41148158834b) (w 0x69e5b28c750876 0x32c05384dd0241 0x5b41b081bc814f 0x8601086d08197)) (q (w 0x16ba090c2cb0001 0x56414d81730286 0x56602e87508287 0x1adc26d83c701fd) (w 0x1cba0b9c09f01ee 0x35e00082cb01ae 0x1bf43458df90e01 0x4ba06bc0d70af6)))) (q (q (q (w 0x19fc385822d00fa 0x8406b80570e7a 0x7fc1b0817280fb 0x1f4018810b008a) (w 0x7fa06bc5ad01d6 0x29c43e810b86c2 0x1e1c0d38730825f 0x213409781738ed6)) (q (w 0x4be0008185029a 0x35e097811901ad 0x35c097cf0d0001 0x1240a540d7822a) (w 0x114c0888ab7010a 0x16b4000807d017e 0x34a03ec0eb01ae 0x1f40018005045a))) (q (q (w 0x3da03ec0210002 0x7fa069c09f09b6 0x1140698361019e 0x2841d785d481a7) (w 0x52411680990212 0x34c03e816700fe 0x249c00080eb00de 0x1be010823101ae)) (q (w 0x21f406581b915a5 0x6140a68173014e 0x6cc097800100de 0x1f623e8cea80df) (w 0x1a2c388870b0e12 0x4540ce857b0dee 0x84c192407f80de 0x26600080850222))))) (q (q (q (q (w 0x1c2c323848b0e01 0x16b401c857b0e22 0x187a03fc07f00de 0x1afc42386b71d46) (w 0x24c0ef80568143 0x29e03180d1060e 0x18c05382330e79 0x9a031c0d10c26)) (q (w 0x1daa065c613014e 0x15e4065878d1d96 0x310455f81728197 0x1dfc4798029037a) (w 0x32c001800502da 0x15e403f806f0002 0x24c3094003833a 0xc273873901e2))) (q (q (w 0x1fc000819d0aee 0x302408584f88007 0x3b12049c579109a 0x2efc04984ff1486) (w 0xec02285ad0072 0x1bc03f80030062 0x3ac04b83548007 0xc0ce85790af6)) (q (w 0x1484078406f8422 0x406889cb10fa 0xb2c48b407f804a 0x6940b3843b0206) (w 0x53405880bd00a6 0x51427380f51396 0x9403280010a42 0x24e001806f00fe)))) (q (q (q (w 0x122c21f85550c95 0x1cf43a1873305aa 0x19409040978e62 0x193405e8c208163) (w 0x187c3e287951396 0x1fc04b80b100ae 0x4542754057804a 0x122c477865105ae)) (q (w 0x1df43c384730f0a 0x15c2bc82ed0f1a 0x1bc001807f0126 0x27c43e820680af) (w 0x9402b8031008a 0x714001c00300de 0x10f45b282b0804b 0x5643a08731097e))) (q (q (w 0x9c17887350e7a 0x5ea02bc0250006 0xc000806380c6 0x184a037c5ad004a) (w 0x2c402b407f814e 0x14842764093804a 0x7c25f801c812f 0x1e843e187950f0e)) (q (w 0xecc04b809300fe 0xc000805700de 0x16b4031401d804a 0x400e80cd13aa) (w 0x75200ec0250006 0x3342d680450216 0x11409285ad02f6 0xc00e80250062)))))) (q (q (q (q (q (w 0x34c407686728007 0xc28d8210803b 0x33c49c81fe803f 0x34408f4025800a) (w 0x18e273816e80af 0x146c000814500ae 0xa40ff806280af 0x146c02b80cd0222)) (q (w 0x47a02bc001028a 0x3c2031c0d10a36 0xc00080630a36 0x2440404063803e) (w 0x31c029801b001a 0x19c24786508037 0x6c403584af0b66 0x2ac14781110412))) (q (q (w 0x9c4141828d0036 0x15c000851b0286 0x9440318003003e 0x7da00dc01f00c6) (w 0xa40ff85ad0a36 0x6c00280cd0222 0xa00dc003003e 0x42a00dc01b0a3a)) (q (w 0xa014c0cf008a 0x1f4c18440538a36 0xcaa02bc02b0a1a 0xc0c24285d31762) (w 0x9bc00880370272 0xc40af81ff005e 0x460688045049e 0xfc02b81f5024d)))) (q (q (q (w 0xc00080110056 0xdc1ad81390076 0x57c0ff802f04de 0x344022824f0062) (w 0x124c09686988023 0x40431788af1482 0x9c40088bbf038e 0xc4073815f0272)) (q (w 0x93c00d80450076 0x1ca008c053003e 0xbe2d680450062 0x60c0c4843f0381) (w 0xfe15a827d00b6 0x1c401981fb0111 0x13dc1e084970bc2 0x11c1bf805f00b6))) (q (q (w 0x2efc0cf802b0316 0x44017803f08da 0x39c0018001003e 0x147400d803b0062) (w 0x8b40cd40038006 0xa42008c05d028e 0x24424e81950032 0x7e04580748037)) (q (w 0x7c0ca80190019 0x2640d7849d0036 0x174008811d124e 0x146c00180010b5a) (w 0x4602e8210801b 0x212006c003001a 0x2c0648111023a 0x5e40018001001a))))) (q (q (q (q (w 0x94001823f00ba 0x46c08b80408017 0x2c01e80eb023a 0x8fa005c00300ba) (w 0x4f407486d300f6 0x4d4099813b027e 0x2c02280310006 0x2c0148210801b)) (q (w 0x36001800d00ba 0x3401e8bbf007d 0xc00580e70076 0x2c29080108017) (w 0xe4c33040038006 0x2e138848f0202 0x18c4423815301fd 0xc404f80f701b2))) (q (q (w 0x31d4036400d808a 0x31940c380588023 0xe200cc28706a2 0x10b42ce401b81b6) (w 0xa1c31c81ab02b6 0x20c1c380a905fe 0x219c060401f8006 0xc190806c804b)) (q (w 0x15fc0e4402989a6 0x1cec014851b0e72 0x223c0d640298e5e 0x19b2014c6f70052) (w 0x146c122402f8b0e 0x48c397802f0a4e 0x19b401480eb087e 0x143c2ef84d28053)))) (q (q (q (w 0x166c02880b7024e 0x5d401580f90bba 0x9c051826b02e2 0xa404181a101a2) (w 0x3bc07d402b8006 0x20c000828705fe 0x2664399402f8006 0x1cec01781930182)) (q (w 0xa439780030e7a 0x18e406040338056 0xac0128032807f 0x1002015c0290006) (w 0x140b083dd018a 0x34401380a304d6 0x5a002c0830342 0x11d423c81690c86))) (q (q (w 0x9f4222851b0786 0x45434782d3114e 0x1cc42b980610c96 0xac3a08449000a) (w 0xa4336872f0e6a 0xc00840058006 0x5e0958001000a 0x77c14380b70495)) (q (w 0x9e000800300da 0x19da014c273037d 0x31d401486851d46 0x9c001806d0002) (w 0xc0368483000a 0x2fb2013c001000a 0x9c414f814103d2 0x1414380210032))))))) (q (q (q (q (q (q (w 0x5aa014c0270006 0xae45b866901b6 0xac37e810d02d5 0xac6f880788057) (w 0x9e01380eb0052 0x31d40e64017802e 0x9c0958017101e 0x251200bc0050002)) (q (w 0x11cc29e810104b6 0x1464505857f04e6 0x372013c1ad1cae 0x111c12f8399012a) (w 0x9e413e843b0886 0x1a2c16b812d04e2 0x11cc29e8647022a 0x1c0c33487110e02))) (q (q (w 0x146c00080270d5a 0x13411b8003064e 0x10ec09440278a36 0xdb414f83e90bde) (w 0x1ad200cc0eb0032 0x6e00d803902ee 0x6400d852d0071 0x37dc075815510ce)) (q (w 0xc28d8005004e 0x2cc00e4019802e 0x400c86730dfa 0x140138df701d6) (w 0x5a00cc0170a36 0x20440d6401b8a36 0x36a200dc0190036 0xe471e8e3b0386)))) (q (q (q (w 0x2be401c401d8a36 0x6c075880f003a 0x141a00bc0170032 0x6601c898b0bc6) (w 0x38a00dcc751d05 0x164c008401d83de 0x4600180830002 0x31200fc01f005d)) (q (w 0x9ac02283dd0302 0x68406881050146 0xc00b80830002 0x6e00d8038804f) (w 0x38c003816302ad 0x30431c801b04e2 0x4032801f004e 0x1e0018017000a))) (q (q (w 0x9ac01d82710b99 0xc041800102ba 0x1e0028017000e 0xb2431c84d90039) (w 0x30400380cd02ca 0xc00b80050022 0x146c013803e800b 0x1772003c003002e)) (q (w 0x5d406f84010b32 0x9ac022813107ba 0x68406881050146 0x9400180830002) (w 0xc00b8005000e 0x11d40cb81b4800b 0x178c000400788da 0x5e29080048023))))) (q (q (q (q (w 0xdc0528b610945 0x21d4088803b01b2 0x100c1b680ef005a 0xc1d98001050e) (w 0x15fc39d80550c72 0xecc08786f70e72 0x6e00280170006 0x39c4e589d501e9)) (q (w 0xb2c50580071386 0xb405280bb00da 0xa1c1b680ef07d2 0x18e41d9810f0002) (w 0x91c003c0030a3a 0x7600280170036 0x171472b80110035 0x43c00b801d0a3a))) (q (q (w 0x4600180050766 0x11cc08a8b0311dd 0xab400385190fc6 0x43c00e85c51416) (w 0xc002851d0766 0x1e008801b002e 0x1d0439e817d02fd 0x147400b8739000e)) (q (w 0x640004011800a 0x43c00b80071022 0x4400180050766 0x4428e80048023) (w 0xecc0878af88023 0x204400880390006 0xecc0878017000e 0x12d2002c003000a)))) (q (q (q (w 0x195a003c003016e 0x1edc23e811d0a7a 0x12008c7710d3a 0x21c00340178476) (w 0x47449340078a42 0x2efc28d8521056a 0x1740f38007022e 0x128a003c017000a)) (q (w 0x661ba8087050e 0x4200dc0170071 0x18e400c801b0afe 0x1c0018005022e) (w 0x37bc1e786608023 0xb41158551056a 0x27b408e81071396 0x2efc31c8001047e))) (q (q (w 0x6e001806d022e 0x10ec1af811d0029 0x63c15a827d079e 0x18e400d80310006) (w 0xc0368117177e 0x45c00c80110a3a 0x18e40028003002e 0x174003824d000e)) (q (w 0x5c0d48005002e 0x148462782b4800f 0x1a2c38084750a36 0x26a008c05d022e) (w 0x191c245806d0a3a 0x11d400c8711023a 0xc08b868b0e02 0xca4387401580ba)))))) (q (q (q (q (q (w 0x11d40088639002a 0x45c34586690e02 0x46003800500ba 0xf4075818d0e21) (w 0x1c34586690022 0x16002805d022e 0x882003c43d0345 0x23c052845301fa)) (q (w 0x14001840306da 0x6ec42f40118c72 0x5e0c8873a802b 0x14844c5831f1b51) (w 0x5f415980030002 0x87c57c40198a36 0x146c00c817d0002 0xeac06a855a8033))) (q (q (w 0x2740528463099a 0x14841a182210bbe 0xa1c010829d01de 0x6e00180050002) (w 0x14cc42d807d0d15 0x192a00ec0390b02 0x1d0c399848b0232 0x1d200fc0050e7a)) (q (w 0x10c02483b1036e 0x13c08381110096 0x30c567844d001a 0xc00080bf08a6) (w 0x3aa006c01b000a 0x641f1800d003a 0x44c2438119003e 0x36290801b000a)))) (q (q (q (w 0x34385806d03cd 0x210a006c0190006 0xbe200dc00d0032 0xe4185870f189e) (w 0xc000806d0a42 0x6c034800d0032 0x3628d800d0032 0x46400240118022)) (q (w 0x6e08980048033 0x1ce43a0817f0e79 0x259457c401d82fa 0x7e01a8e3b09fa) (w 0x44408801d0072 0xe2008c00d0002 0x4400682b30fc6 0xc05240118032))) (q (q (w 0x4193828701de 0x8c458401d8006 0x2bc00585a501ca 0x2e45df8437015a) (w 0x2fc089845306fa 0x2d40008019000a 0x3431c801d0006 0x37dc123400b8022)) (q (w 0x18e4008801d0016 0x201c057400b801a 0xa9410d401d8032 0x67c2ea81510a16) (w 0x15b416484a3016e 0xc05f8335003a 0x18e40008019000a 0x6c008800d0016))))) (q (q (q (w 0x7c23387388037 0x64005801b01d6 0x2c03b8001001a 0x1c0754001801a) (w 0x1342968015011a 0xe442f810d002e 0x3400588110002 0x6008851d0032)) (q (w 0x5b40708a9f007d 0xc4022812502ea 0x28c0ae826b10c2 0xc0008083017a) (w 0x46c0024001800a 0xe00480018002 0x2002c00f0001 0xc09b80078026))) (q (q (w 0xa5c0004009800a 0x2840a7839c8017 0x1d1c30f83c7056a 0x1c00180050012) (w 0x66400040038002 0x1d64079874e800b 0x1d52003c0010e8e 0x400180050a36)) (w 0x1401c4003800e 0xc00585210eaa 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h48 h79 h80 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,(R Z2115 u109 109),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u79 Z344 79),Z1423,Z2375,Z3937⟩,⟨(R u80 Z699 80),Z1552,(R (R Z2726 u55 55) u181 181),(R Z4040 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),(R u63 Z3037 63),Z4117⟩⟩,⟨⟨(R u65 Z117 65),Z1273,Z2178,Z3651⟩,⟨(R u65 Z447 65),Z1442,(R (R u48 (R Z2460 u16 16) 48) u176 176),Z3957⟩,⟨(R u80 Z815 80),(R u80 Z1649 80),(R u127 (R u119 Z2849 119) 127),Z4059⟩,⟨Z1063,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z4145⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),Z2233,Z3896⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),Z2610,Z4004⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),(R Z2938 u185 185),Z4077⟩,⟨(R (R Z1153 u55 55) u151 151),Z2011,(R Z3198 u190 190),Z4162⟩⟩,⟨⟨(R Z299 u66 66),Z1370,Z2281,Z3917⟩,⟨(R u80 Z610 80),Z1529,Z2647,Z4023⟩,⟨Z951,Z1792,Z2998,Z4098⟩,⟨Z1192,(R Z2059 u112 112),(R u63 Z3237 63),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u98 Z2145 98),Z3488⟩,⟨Z402,Z1427,(R (R Z2379 u109 109) u112 112),Z3943⟩,⟨Z722,(R u63 Z1566 63),Z2779,(R Z4045 u117 117)⟩,⟨(R u82 Z1009 82),Z1855,Z3075,Z4121⟩⟩,⟨⟨(R u65 Z127 65),Z1282,(R Z2196 u171 171),Z3756⟩,⟨Z455,Z1446,Z2513,Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2859,Z4063⟩,⟨(R Z1075 u117 117),(R u98 Z1944 98),(R u63 Z3125 63),Z4149⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R u48 Z2242 48),Z3902⟩,⟨(R u79 Z551 79),Z1500,(R (R Z2619 u55 55) u179 179),Z4010⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),Z4081⟩,⟨(R u119 Z1159 119),(R u48 Z2020 48),Z3220,Z4166⟩⟩,⟨⟨Z319,(R (R Z1389 u95 95) u123 123),(R Z2300 u173 173),Z3923⟩,⟨Z628,Z1535,Z2681,Z4028⟩,⟨Z961,Z1796,Z3015,Z4102⟩,⟨Z1213,Z2064,(R u63 Z3243 63),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1247,(R u98 Z2154 98),Z3506⟩,⟨(R u1 Z423 1),Z1432,(R u63 Z2394 63),Z3947⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1606,Z2799,Z4049⟩,⟨Z1021,Z1882,(R Z3094 u188 188),(R Z4127 u109 109)⟩⟩,⟨⟨Z139,Z1287,Z2211,Z3823⟩,⟨Z512,(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),(R u119 Z2891 119),Z4068⟩,⟨(R u82 Z1113 82),Z1955,(R u63 Z3135 63),Z4154⟩⟩,⟨⟨(R u65 Z239 65),Z1343,Z2258,Z3907⟩,⟨(R u79 Z557 79),Z1504,(R u119 Z2626 119),Z4014⟩,⟨Z922,Z1768,Z2965,Z4090⟩,⟨(R u119 Z1171 119),Z2040,(R (R Z3225 u125 125) u128 128),(R u119 Z1171 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1394,(R u48 Z2331 48),Z3927⟩,⟨(R u79 Z647 79),Z1541,Z2693,Z4032⟩,⟨Z965,(R u34 Z1810 34),(R u63 Z3023 63),Z4108⟩,⟨Z1222,Z2088,(R u63 Z3266 63),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1262,(R u98 Z2161 98),Z3632⟩,⟨(R u65 Z440 65),Z1438,(R (R u48 Z2456 48) u176 176),(R Z3951 u109 109)⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z1631 u16 16) u160 160),(R Z2804 u117 117),Z4053⟩,⟨Z1039,Z1905,Z3113,(R Z4131 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3855⟩,⟨Z542,Z1479,(R u98 (R u82 Z2583 82) 98),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),Z2926,Z4073⟩,⟨Z1126,(R (R Z1983 u55 55) u167 167),(R u63 Z3139 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z289,(R Z1364 u155 155),(R Z2271 u112 112),(R Z3913 u117 117)⟩,⟨(R u80 Z597 80),Z1519,(R u119 Z2633 119),Z4019⟩,⟨Z936,Z1780,Z2992,(R Z4094 u117 117)⟩,⟨Z1184,Z2047,(R u63 Z3232 63),Z1184⟩⟩,⟨⟨(R u79 Z335 79),Z1406,(R u48 Z2342 48),Z3933⟩,⟨(R u79 Z658 79),Z1547,Z2699,Z4036⟩,⟨Z970,(R u98 Z1829 98),(R u63 Z3030 63),Z4112⟩,⟨Z1226,Z2106,(R u63 (R u48 Z3270 48) 63),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1232,(R Z2116 u109 109),Z3317⟩,⟨(R u79 Z346 79),Z1424,(R (R Z2376 u109 109) u112 112),Z3938⟩,⟨(R u80 Z700 80),(R u63 Z1557 63),Z2753,Z4042⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z3042,Z4118⟩⟩,⟨⟨(R u65 Z118 65),Z1274,(R Z2191 u171 171),Z3697⟩,⟨(R u65 Z449 65),Z1443,(R (R u48 (R Z2461 u16 16) 48) u176 176),Z3958⟩,⟨(R u80 Z817 80),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2850 119) 127),(R Z4060 u117 117)⟩,⟨(R Z1071 u117 117),(R u98 Z1938 98),(R Z3121 u123 123),Z4146⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),(R u48 Z2236 48),Z3899⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),Z2614,Z4006⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2948,Z4078⟩,⟨(R (R Z1154 u55 55) u151 151),(R u48 Z2013 48),(R Z3199 u190 190),Z4163⟩⟩,⟨⟨Z300,Z1375,Z2282,Z3918⟩,⟨Z611,Z1530,Z2652,(R Z4024 u109 109)⟩,⟨Z952,Z1793,Z3003,Z4099⟩,⟨Z1202,(R Z2061 u112 112),(R u63 Z3239 63),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R u98 Z2148 98),Z3495⟩,⟨Z406,Z1428,(R u63 (R u48 Z2385 48) 63),Z3944⟩,⟨(R u80 (R u79 Z751 79) 80),(R u63 Z1568 63),Z2793,Z4046⟩,⟨(R u82 Z1010 82),Z1866,Z3081,Z4122⟩⟩,⟨⟨(R u65 Z128 65),Z1283,Z2198,Z3765⟩,⟨(R Z507 u66 66),Z1447,(R Z2537 u117 117),Z3982⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R u119 Z2886 119),Z4064⟩,⟨(R u82 Z1103 82),(R u98 Z1948 98),(R u63 Z3126 63),Z4150⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2252,Z3903⟩,⟨Z554,Z1501,(R (R Z2620 u55 55) u179 179),Z4011⟩,⟨(R u82 Z914 82),Z1746,(R (R Z2961 u123 123) u125 125),Z4082⟩,⟨(R u119 Z1162 119),Z2021,Z3221,Z4167⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1390 u95 95) u123 123),(R Z2302 u173 173),Z3924⟩,⟨Z638,Z1536,Z2682,(R Z4029 u117 117)⟩,⟨Z962,(R u34 Z1800 34),Z3016,Z4103⟩,⟨Z1214,Z2076,(R u63 Z3246 63),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1248,(R u98 Z2157 98),Z3553⟩,⟨(R u1 Z426 1),Z1433,(R u63 Z2396 63),Z3948⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1628 u160 160),(R Z2800 u117 117),Z4050⟩,⟨Z1023,(R (R Z1899 u109 109) u117 117),(R Z3096 u188 188),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z173,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3847⟩,⟨Z522,(R Z1471 u157 157),(R u34 (R u18 Z2560 18) 34),Z3988⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),(R u119 Z2892 119),(R Z4069 u109 109)⟩,⟨(R u82 Z1115 82),Z1958,(R u63 Z3136 63),Z4155⟩⟩,⟨⟨Z244,Z1350,Z2259,(R Z3908 u109 109)⟩,⟨Z558,Z1510,(R u119 Z2627 119),Z4016⟩,⟨Z924,Z1769,Z2966,Z4091⟩,⟨(R u119 Z1174 119),Z2041,(R (R Z3226 u125 125) u128 128),(R u119 Z1174 119)⟩⟩,⟨⟨Z332,Z1400,(R u48 Z2332 48),Z3928⟩,⟨Z650,Z1542,Z2694,Z4033⟩,⟨Z966,(R u98 Z1826 98),(R u63 Z3024 63),(R Z4109 u117 117)⟩,⟨Z1223,Z2089,(R u63 (R u48 Z3267 48) 63),Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1264,(R u98 Z2163 98),Z3637⟩,⟨(R u65 Z441 65),Z1439,(R (R u48 (R Z2457 u16 16) 48) u176 176),Z3954⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z1632 u16 16) u160 160),(R u127 (R u119 Z2837 119) 127),Z4054⟩,⟨Z1051,(R u34 Z1917 34),Z3117,(R Z4132 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),Z2223,Z3857⟩,⟨(R u79 Z543 79),Z1481,(R u98 (R u82 Z2586 82) 98),Z3996⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R Z2933 u185 185),(R Z4074 u117 117)⟩,⟨Z1129,(R (R Z1984 u55 55) u167 167),(R u63 Z3140 63),(R Z4159 u117 117)⟩⟩,⟨⟨Z293,(R Z1366 u155 155),(R Z2272 u112 112),Z3914⟩,⟨(R u80 Z598 80),Z1520,Z2636,Z4020⟩,⟨Z941,Z1781,Z2994,Z4095⟩,⟨Z1187,Z2053,(R u63 Z3233 63),Z1187⟩⟩,⟨⟨(R u79 Z340 79),Z1413,(R u48 Z2344 48),Z3934⟩,⟨(R Z669 u109 109),Z1549,(R (R Z2721 u55 55) u181 181),Z4037⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R u63 Z3031 63),Z4113⟩,⟨Z1227,(R Z2111 u109 109),(R u63 Z3271 63),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1233,(R u34 Z2119 34),Z3327⟩,⟨Z349,Z1425,(R (R Z2377 u109 109) u112 112),Z3939⟩,⟨(R u80 Z701 80),(R u63 Z1560 63),Z2755,Z4043⟩,⟨(R u82 Z1000 82),Z1852,Z3071,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1277,(R Z2193 u171 171),Z3703⟩,⟨(R u65 Z450 65),Z1444,Z2488,Z3959⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2852 119) 127),Z4061⟩,⟨(R Z1072 u117 117),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),Z4147⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),(R u48 Z2240 48),Z3900⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u179 179),(R Z4008 u117 117)⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2958,Z4079⟩,⟨(R (R Z1155 u55 55) u151 151),(R u48 Z2016 48),(R Z3200 u190 190),Z4164⟩⟩,⟨⟨Z307,Z1381,(R Z2297 u173 173),Z3921⟩,⟨Z615,Z1533,Z2673,Z4026⟩,⟨Z953,Z1794,Z3004,Z4100⟩,⟨Z1210,(R Z2062 u112 112),(R u63 Z3240 63),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,(R u98 Z2151 98),Z3496⟩,⟨(R u1 Z415 1),Z1429,(R u63 (R u48 Z2388 48) 63),Z3945⟩,⟨(R u80 (R u79 Z752 79) 80),(R u63 Z1571 63),Z2794,Z4047⟩,⟨(R u82 Z1011 82),Z1867,(R Z3092 u188 188),Z4123⟩⟩,⟨⟨(R u65 Z129 65),Z1285,Z2200,Z3800⟩,⟨(R Z510 u66 66),Z1455,(R Z2539 u117 117),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),(R u119 Z2888 119),Z4066⟩,⟨(R u82 Z1107 82),(R u98 Z1949 98),(R u63 Z3127 63),Z4152⟩⟩,⟨⟨(R u65 Z237 65),Z1337,Z2253,Z3905⟩,⟨(R u79 Z555 79),Z1502,(R u119 Z2621 119),Z4012⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R Z2962 u123 123),(R Z4083 u109 109)⟩,⟨Z1167,(R u48 Z2025 48),Z3222,Z1167⟩⟩,⟨⟨Z329,(R (R Z1392 u95 95) u123 123),Z2329,Z3925⟩,⟨(R u79 Z645 79),Z1539,Z2690,Z4030⟩,⟨Z963,(R u34 Z1801 34),Z3017,(R Z4104 u109 109)⟩,⟨Z1216,Z2083,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1216⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1254,(R u98 Z2158 98),Z3606⟩,⟨(R u65 Z434 65),Z1436,(R u63 Z2399 63),Z3949⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z1629 u16 16) u160 160),(R Z2801 u117 117),Z4051⟩,⟨Z1027,(R (R Z1903 u109 109) u117 117),Z3111,(R Z4129 u109 109)⟩⟩,⟨⟨Z175,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3848⟩,⟨(R u79 Z539 79),(R Z1473 u157 157),(R u34 (R u18 Z2561 18) 34),Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),Z4071⟩,⟨(R u82 Z1119 82),(R (R Z1979 u55 55) u167 167),(R u63 Z3137 63),Z4156⟩⟩,⟨⟨Z276,Z1356,Z2265,Z3911⟩,⟨Z562,Z1513,Z2630,Z4017⟩,⟨Z934,Z1770,Z2989,Z4092⟩,⟨(R Z1176 u95 95),Z2043,(R (R Z3227 u125 125) u128 128),(R Z1176 u95 95)⟩⟩,⟨⟨Z333,Z1401,(R u48 Z2333 48),Z3929⟩,⟨Z652,Z1545,Z2696,Z4034⟩,⟨Z967,(R u98 Z1827 98),(R u63 Z3025 63),Z4110⟩,⟨Z1224,Z2093,(R u63 Z3268 63),Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,Z2170,Z3639⟩,⟨(R u65 Z443 65),Z1440,(R (R u48 (R Z2458 u16 16) 48) u176 176),Z3955⟩,⟨(R u80 (R u79 Z811 79) 80),(R u80 Z1644 80),(R u127 (R u119 Z2840 119) 127),(R Z4055 u109 109)⟩,⟨Z1052,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),Z4142⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1319 82),(R u48 Z2229 48),Z3866⟩,⟨(R u79 Z544 79),Z1490,(R u98 (R u82 Z2587 82) 98),(R Z3997 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R Z2934 u185 185),Z4075⟩,⟨Z1130,(R u119 Z2003 119),Z3177,(R Z4160 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1367 u155 155),(R Z2274 u112 112),Z3915⟩,⟨(R u80 Z604 80),Z1527,(R u119 Z2639 119),Z4021⟩,⟨Z948,Z1789,Z2995,Z4096⟩,⟨Z1190,Z2056,(R u63 Z3235 63),Z1190⟩⟩,⟨⟨(R u79 Z341 79),Z1414,(R u48 Z2345 48),(R Z3935 u117 117)⟩,⟨Z671,Z1550,(R (R Z2722 u55 55) u181 181),Z4038⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R u63 Z3035 63),(R Z4114 u109 109)⟩,⟨Z1228,(R Z2112 u109 109),(R u63 (R u48 Z3272 48) 63),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1234,(R u34 Z2131 34),Z3328⟩,⟨Z353,Z1426,(R (R Z2378 u109 109) u112 112),Z3942⟩,⟨(R u80 Z709 80),(R u63 Z1562 63),Z2762,Z4044⟩,⟨(R u82 Z1007 82),Z1854,Z3074,Z4120⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R Z2195 u171 171),Z3706⟩,⟨(R u65 Z452 65),Z1445,Z2499,Z3960⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 (R u1 Z1666 1) 34),(R u119 (R Z2855 u117 117) 119),Z4062⟩,⟨(R Z1074 u117 117),(R u98 Z1943 98),(R Z3123 u128 128),Z4148⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R u48 Z2241 48),Z3901⟩,⟨(R u79 Z550 79),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u179 179),Z4009⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),Z4080⟩,⟨Z1156,(R u48 Z2019 48),(R Z3201 u190 190),Z4165⟩⟩,⟨⟨Z310,(R Z1388 u95 95),(R Z2299 u173 173),Z3922⟩,⟨Z618,Z1534,Z2678,Z4027⟩,⟨Z960,Z1795,Z3013,Z4101⟩,⟨Z1211,(R Z2063 u112 112),(R u63 Z3242 63),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1242,(R u98 Z2152 98),Z3498⟩,⟨(R u1 Z421 1),Z1430,(R u63 (R u48 Z2390 48) 63),Z3946⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1574 u15 15),Z2795,Z4048⟩,⟨(R u82 Z1012 82),Z1868,(R Z3093 u188 188),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1286,Z2205,Z3817⟩,⟨(R Z511 u66 66),(R Z1469 u157 157),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),(R u119 Z2889 119),Z4067⟩,⟨(R u82 Z1109 82),(R u98 Z1950 98),(R u63 Z3128 63),(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2257,Z3906⟩,⟨(R u79 Z556 79),Z1503,Z2623,Z4013⟩,⟨Z917,Z1765,(R (R Z2964 u123 123) u125 125),(R Z4084 u109 109)⟩,⟨(R u119 Z1168 119),(R u48 Z2031 48),(R (R Z3224 u125 125) u128 128),(R u119 Z1168 119)⟩⟩,⟨⟨Z330,(R (R Z1393 u95 95) u123 123),(R u48 Z2330 48),Z3926⟩,⟨(R u79 Z646 79),Z1540,Z2691,Z4031⟩,⟨Z964,(R u34 Z1802 34),(R u63 Z3019 63),Z4107⟩,⟨Z1217,Z2086,(R u63 Z3265 63),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1259,(R u98 Z2160 98),Z3613⟩,⟨(R u65 Z437 65),Z1437,(R u48 Z2446 48),Z3950⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R Z1630 u16 16) u160 160),(R Z2802 u117 117),Z4052⟩,⟨Z1038,(R (R Z1904 u109 109) u117 117),Z3112,(R Z4130 u109 109)⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3849⟩,⟨Z541,Z1478,(R u98 (R u82 Z2577 82) 98),Z3994⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),Z2912,Z4072⟩,⟨(R u82 Z1120 82),(R (R Z1982 u55 55) u167 167),(R u63 Z3138 63),Z4157⟩⟩,⟨⟨Z281,(R Z1363 u155 155),Z2269,Z3912⟩,⟨Z565,Z1516,(R u119 Z2632 119),Z4018⟩,⟨Z935,Z1777,Z2991,(R Z4093 u117 117)⟩,⟨Z1182,Z2044,(R Z3229 u128 128),Z1182⟩⟩,⟨⟨(R u79 Z334 79),Z1404,Z2339,(R Z3930 u109 109)⟩,⟨(R u79 Z656 79),Z1546,Z2697,Z4035⟩,⟨Z969,(R u98 Z1828 98),(R u63 Z3029 63),Z4111⟩,⟨Z1225,Z2094,(R u63 Z3269 63),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1268,Z2173,Z3642⟩,⟨(R u65 Z446 65),Z1441,(R (R u48 (R Z2459 u16 16) 48) u176 176),(R Z3956 u117 117)⟩,⟨(R u80 Z814 80),(R u80 Z1646 80),(R u127 (R u119 Z2841 119) 127),Z4058⟩,⟨Z1057,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R Z4144 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),(R u48 Z2230 48),Z3895⟩,⟨(R u79 Z545 79),(R Z1494 u95 95),Z2594,(R Z3998 u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R Z2935 u185 185),Z4076⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2006 u111 111),Z3187,(R Z4161 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R Z2275 u112 112),Z3916⟩,⟨Z607,Z1528,(R Z2644 u123 123),Z4022⟩,⟨Z949,Z1790,Z2997,Z4097⟩,⟨Z1191,(R Z2058 u112 112),(R u63 Z3236 63),Z1191⟩⟩,⟨⟨(R u79 Z343 79),Z1421,Z2374,Z3936⟩,⟨(R (R Z694 u16 16) u142 142),Z1551,(R (R Z2724 u55 55) u181 181),Z4039⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),(R u63 Z3036 63),Z4116⟩,⟨Z1230,Z2114,(R u63 Z3273 63),Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
