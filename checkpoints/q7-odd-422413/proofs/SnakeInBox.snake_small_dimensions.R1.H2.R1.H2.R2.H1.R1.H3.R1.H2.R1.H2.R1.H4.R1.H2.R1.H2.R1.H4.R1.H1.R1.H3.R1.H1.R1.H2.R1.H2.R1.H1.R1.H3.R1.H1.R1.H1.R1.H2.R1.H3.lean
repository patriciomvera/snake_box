import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1871561 : Store4 := (node (node (node (node (node (lf 1237135) (lf 66528037642343) (lf 1237135) (lf 1237135)) (node (lf 12416524455) (lf 2040033) (lf 12416524455) (lf 12416524455)) (node (lf 103916399648923) (lf 3383707) (lf 103916399648923) (lf 103916399648923)) (node (lf 1761367) (lf 15369715802) (lf 1761367) (lf 1761367))) (node (node (lf 118208171548823) (lf 62129722712109) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218155) (lf 3522881) (lf 15906218155) (lf 15906218155)) (node (lf 1745097) (lf 15033679968) (lf 1745097) (lf 1745097)) (lf 136903762043081)) (node (node (lf 1286173) (lf 133605898215603) (lf 1286173) (lf 1286173)) (node (lf 102816619602099) (lf 3490145) (lf 102816619602099) (lf 102816619602099)) (node (lf 761933) (lf 14631157850) (lf 761933) (lf 761933)) (lf 68725987057693)) (node (node (lf 1417385) (lf 2039929) (lf 1417385) (lf 1417385)) (node (lf 101167352037526) (lf 3506547) (lf 101167352037526) (lf 101167352037526)) (node (lf 133605092925651) (lf 1491045) (lf 133605092925651) (lf 133605092925651)) (lf 63229100089443))) (node (node (node (lf 1630359) (lf 9150666052578913616040) (lf 1630359) (lf 1630359)) (node (lf 15637881001) (lf 3482023) (lf 15637881001) (lf 15637881001)) (node (lf 103366643761306) (lf 11678220316) (lf 103366643761306) (lf 103366643761306)) (node (lf 118761685926086) (lf 16242221170) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 118209782210711) (lf 132507057873101) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906218125) (lf 3293509) (lf 15906218125) (lf 15906218125)) (node (lf 56630687948871) (lf 15704768618) (lf 56630687948871) (lf 56630687948871)) (lf 1558296054712647754)) (node (node (lf 88521357615255) (lf 133605831098546) (lf 88521357615255) (lf 88521357615255)) (node (lf 7852236853) (lf 3457383) (lf 7852236853) (lf 7852236853)) (node (lf 13893189830) (lf 15436464230) (lf 13893189830) (lf 13893189830)) (lf 139103053766869)) (node (node (lf 1876141) (lf 1693419987324829752) (lf 1876141) (lf 1876141)) (node (lf 8120639529) (lf 3424633) (lf 8120639529) (lf 8120639529)) (node (lf 133055538430163) (lf 16241836146) (lf 133055538430163) (lf 133055538430163)) (lf 133056612303075))) (node (node (node (lf 13892837519) (lf 130307900334283) (lf 13892837519) (lf 13892837519)) (node (lf 129205167038635) (lf 3522845) (lf 129205167038635) (lf 129205167038635)) (node (lf 103916399599773) (lf 1294371) (lf 103916399599773) (lf 103916399599773)) (node (lf 1777753) (lf 133057014022256) (lf 1777753) (lf 1777753))) (node (node (lf 972865490711134356) (lf 9298240007367613317292) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96768768688294) (lf 3440987) (lf 96768768688294) (lf 96768768688294)) (node (lf 15503909063) (lf 16912728188) (lf 15503909063) (lf 15503909063)) (lf 120960977617098)) (node (node (lf 87971601760398) (lf 68727597867061) (lf 87971601760398) (lf 87971601760398)) (node (lf 16443187381) (lf 3506539) (lf 16443187381) (lf 16443187381)) (node (lf 7584096335) (lf 16644423800) (lf 7584096335) (lf 7584096335)) (lf 139103322218709)) (node (node (lf 100617059377319) (lf 1711436585663037500) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107875993) (lf 3219847) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832804051) (lf 14631256154) (lf 14832804051) (lf 14832804051)) (lf 1612345848116297766))) (node (node (node (lf 116560313417877) (lf 129758144315562) (lf 116560313417877) (lf 116560313417877)) (node (lf 128655344107691) (lf 3309863) (lf 128655344107691) (lf 128655344107691)) (node (lf 499769) (lf 1294403) (lf 499769) (lf 499769)) (lf 66526963769369)) (node (node (lf 120409073885339) (lf 1666395641519816754) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849709) (lf 3318163) (lf 132503030849709) (lf 132503030849709)) (node (lf 129207314784459) (lf 1523886) (lf 129207314784459) (lf 129207314784459)) (lf 1810525)) (node (node (lf 123705863954585) (lf 139104664576213) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107859607) (lf 3482023) (lf 101717107859607) (lf 101717107859607)) (node (lf 925793) (lf 13825917006) (lf 925793) (lf 925793)) (lf 15101304993)) (node (node (lf 127005875364007) (lf 2072825) (lf 127005875364007) (lf 127005875364007)) (node (lf 1116994424628740248) (lf 3441021) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443449557) (lf 16912957564) (lf 16443449557) (lf 16443449557)) (lf 127558852821158)))) (node (node (node (node (lf 1368207) (lf 66528037642281) (lf 1368207) (lf 1368207)) (node (lf 15637749927) (lf 1974497) (lf 15637749927) (lf 15637749927)) (node (lf 102816351084699) (lf 10604445720) (lf 102816351084699) (lf 102816351084699)) (node (lf 1540279456911474758) (lf 131956025983066) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 12282175639) (lf 68727060930637) (lf 12282175639) (lf 12282175639)) (node (lf 12685025453) (lf 3547567) (lf 12685025453) (lf 12685025453)) (node (lf 1745101) (lf 1294437) (lf 1745101) (lf 1745101)) (lf 123709622493337)) (node (node (lf 51131384569877) (lf 134156727894226) (lf 51131384569877) (lf 51131384569877)) (node (lf 133603213615283) (lf 3514795) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832738507) (lf 15033811040) (lf 14832738507) (lf 14832738507)) (lf 105181121517887267174711324)) (node (node (lf 1482921) (lf 1693419988130267224) (lf 1482921) (lf 1482921)) (node (lf 100617260679318) (lf 3277173) (lf 100617260679318) (lf 100617260679318)) (node (lf 133605361361107) (lf 15436529766) (lf 133605361361107) (lf 133605361361107)) (lf 133606435250403))) (node (node (node (lf 1630375) (lf 1630362445917470794) (lf 1630375) (lf 1630375)) (node (lf 1400875) (lf 3547567) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 12215091228) (lf 102816283967642) (lf 102816283967642)) (node (lf 118761685926038) (lf 16644874360) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 14429905047) (lf 132507057873069) (lf 14429905047) (lf 14429905047)) (node (lf 97318524510375) (lf 3342661) (lf 97318524510375) (lf 97318524510375)) (node (lf 127008023109831) (lf 16107421808) (lf 127008023109831) (lf 127008023109831)) (lf 1558296054712647706)) (node (node (lf 88521357615247) (lf 2007157) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622771) (lf 3506535) (lf 12416622771) (lf 12416622771)) (node (lf 13893189774) (lf 15704899690) (lf 13893189774) (lf 13893189774)) (lf 121510733455517)) (node (node (lf 125356406571176) (lf 136905641107641) (lf 125356406571176) (lf 125356406571176)) (node (lf 8120639513) (lf 3449251) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 16644489336) (lf 1744981) (lf 1744981)) (lf 1876195))) (node (node (node (lf 13892968591) (lf 129207851638955) (lf 13892968591) (lf 13892968591)) (node (lf 129205167055019) (lf 3195173) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100906021037) (lf 1425566) (lf 139100906021037) (lf 139100906021037)) (lf 66526963769431)) (node (node (lf 7969822190145161576596) (lf 202317723697256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96768768688270) (lf 3490139) (lf 96768768688270) (lf 96768768688270)) (node (lf 1663051) (lf 1425443) (lf 1663051) (lf 1663051)) (lf 120960977617050)) (node (node (lf 87421510402190) (lf 112434528969722038816768052) (lf 87421510402190) (lf 87421510402190)) (node (lf 16443220149) (lf 3285391) (lf 16443220149) (lf 16443220149)) (node (lf 794703) (lf 16912859260) (lf 794703) (lf 794703)) (lf 123709890928797)) (node (node (lf 12282306727) (lf 1711436585662906428) (lf 12282306727) (lf 12282306727)) (node (lf 136901614297257) (lf 3375485) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443416787) (lf 15033909344) (lf 16443416787) (lf 16443416787)) (lf 1612345298024710182))) (node (node (node (lf 1237015) (lf 129207784521898) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 3375425) (lf 11879686315) (lf 11879686315)) (node (lf 21475328056) (lf 13825720398) (lf 21475328056) (lf 21475328056)) (lf 123709622509781)) (node (node (lf 120409073901723) (lf 1666395641519685682) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030849705) (lf 3375457) (lf 132503030849705) (lf 132503030849705)) (node (lf 129207314800843) (lf 1425475) (lf 129207314800843) (lf 129207314800843)) (lf 68725987057755)) (node (node (lf 123156108116120) (lf 139104664576181) (lf 123156108116120) (lf 123156108116120)) (node (lf 828762948696850582) (lf 3359091) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728595) (lf 14362787926) (lf 1728595) (lf 1728595)) (lf 15101272225)) (node (node (lf 15503646887) (lf 2072817) (lf 15503646887) (lf 15503646887)) (node (lf 1116994424628641944) (lf 3473789) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16443482325) (lf 131955220676686) (lf 16443482325) (lf 16443482325)) (lf 127558852591782)))) (node (node (node (node (lf 1630351) (lf 132506789404841) (lf 1630351) (lf 1630351)) (node (lf 12416589993) (lf 3350935) (lf 12416589993) (lf 12416589993)) (node (lf 103366643826858) (lf 11678187544) (lf 103366643826858) (lf 103366643826858)) (node (lf 1540279456911474710) (lf 15369764960) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 12282224791) (lf 68727060930605) (lf 12282224791) (lf 12282224791)) (node (lf 15906250925) (lf 3227973) (lf 15906250925) (lf 15906250925)) (node (lf 125358554317000) (lf 1876126) (lf 125358554317000) (lf 125358554317000)) (lf 9150593986187708924056)) (node (node (lf 1279072875734867994) (lf 134156727894194) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 133603213631667) (lf 3539297) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906480331) (lf 1425509) (lf 15906480331) (lf 15906480331)) (lf 123709890978005)) (node (node (lf 1876137) (lf 1693419988130267192) (lf 1876137) (lf 1876137)) (node (lf 1515577) (lf 3252619) (lf 1515577) (lf 1515577)) (node (lf 133605361377491) (lf 15704965226) (lf 133605361377491) (lf 133605361377491)) (lf 128658297356515))) (node (node (node (lf 13691617421) (lf 1630362445917470762) (lf 13691617421) (lf 13691617421)) (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548349) (lf 12483526684) (lf 1548349) (lf 1548349)) (node (lf 118761685827734) (lf 131956831289446) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 10330573028832560988180) (lf 139104127639757) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 96218744414351) (lf 3359063) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430101703) (lf 16241639538) (lf 14430101703) (lf 14430101703)) (lf 1558296054712582170)) (node (node (lf 88521357582479) (lf 68727597867123) (lf 88521357582479) (lf 88521357582479)) (node (lf 16443154611) (lf 3359083) (lf 16443154611) (lf 16443154611)) (node (lf 13893157006) (lf 16107552880) (lf 13893157006) (lf 13893157006)) (lf 121510733389981)) (node (node (lf 1368103) (lf 2072701) (lf 1368103) (lf 1368103)) (node (lf 101717107974297) (lf 3506553) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704933397) (lf 16912924796) (lf 5704933397) (lf 5704933397)) (lf 2007269))) (node (node (node (lf 113811198828687) (lf 129758144512202) (lf 113811198828687) (lf 113811198828687)) (node (lf 102266259734699) (lf 3326245) (lf 102266259734699) (lf 102266259734699)) (node (lf 139100906021021) (lf 1491102) (lf 139100906021021) (lf 139100906021021)) (lf 53332287348761)) (node (node (lf 1269787) (lf 1990771) (lf 1269787) (lf 1269787)) (node (lf 96768768655502) (lf 3539291) (lf 96768768655502) (lf 96768768655502)) (node (lf 58829979639883) (lf 1490979) (lf 58829979639883) (lf 58829979639883)) (lf 120960977551514)) (node (node (lf 88521357631641) (lf 136905641320661) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107957927) (lf 3375473) (lf 101717107957927) (lf 101717107957927)) (node (lf 925775) (lf 1523894) (lf 925775) (lf 925775)) (lf 1843297)) (node (node (lf 15503532199) (lf 1711436585126035516) (lf 15503532199) (lf 15503532199)) (node (lf 136901614297241) (lf 3391869) (lf 136901614297241) (lf 136901614297241)) (node (lf 14295916693) (lf 1876154) (lf 14295916693) (lf 14295916693)) (lf 127008828350631))) (node (node (node (lf 10671562903) (lf 1941613) (lf 10671562903) (lf 10671562903)) (node (lf 12684992683) (lf 3408193) (lf 12684992683) (lf 12684992683)) (node (lf 1459221260487196738) (lf 14362591318) (lf 1459221260487196738) (lf 1459221260487196738)) (lf 123709622509769)) (node (node (lf 119859250954395) (lf 1666395090623021106) (lf 119859250954395) (lf 119859250954395)) (node (lf 131953275011240) (lf 3408225) (lf 131953275011240) (lf 131953275011240)) (node (lf 119860593524939) (lf 13825851470) (lf 119860593524939) (lf 119860593524939)) (lf 53332555816989)) (node (node (lf 319523) (lf 134706483601589) (lf 319523) (lf 319523)) (node (lf 101167352135846) (lf 3424627) (lf 101167352135846) (lf 101167352135846)) (node (lf 63228026216531) (lf 14631223386) (lf 63228026216531) (lf 63228026216531)) (lf 123709823844512)) (node (node (lf 1384489) (lf 2072801) (lf 1384489) (lf 1384489)) (node (lf 1116994424494424216) (lf 3506557) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832803989) (lf 15369683030) (lf 14832803989) (lf 14832803989)) (lf 127008761233574)))) (node (node (node (node (lf 1368215) (lf 136904835915945) (lf 1368215) (lf 1368215)) (node (lf 15637815465) (lf 3449251) (lf 15637815465) (lf 15637815465)) (node (lf 103366643826842) (lf 10604478492) (lf 103366643826842) (lf 103366643826842)) (node (lf 1540278906820018198) (lf 16108003440) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 14429708439) (lf 139104396091627) (lf 14429708439) (lf 14429708439)) (node (lf 15906349229) (lf 3260741) (lf 15906349229) (lf 15906349229)) (node (lf 1630279) (lf 15436333158) (lf 1630279) (lf 1630279)) (lf 1794139)) (node (node (lf 8117414155484147122316) (lf 134156727763122) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133053390684339) (lf 3359079) (lf 133053390684339) (lf 133053390684339)) (node (lf 15906611405) (lf 1876142) (lf 15906611405) (lf 15906611405)) (lf 123709890977997)) (node (node (lf 1482925) (lf 1693419988130136120) (lf 1482925) (lf 1482925)) (node (lf 8120639541) (lf 3375481) (lf 8120639541) (lf 8120639541)) (node (lf 119861130461395) (lf 16107618416) (lf 119861130461395) (lf 119861130461395)) (lf 133056343867619))) (node (node (node (lf 11745353871) (lf 1630361895557480490) (lf 11745353871) (lf 11745353871)) (node (lf 129204361732267) (lf 3522841) (lf 129204361732267) (lf 129204361732267)) (node (lf 8389107741) (lf 15369207836) (lf 8389107741) (lf 8389107741)) (node (lf 118211594469526) (lf 131957099724906) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 119309428072601) (lf 130307900154029) (lf 119309428072601) (lf 119309428072601)) (node (lf 792729753094504590) (lf 3359067) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15503843527) (lf 16644292728) (lf 15503843527) (lf 15503843527)) (lf 1558295504352788506)) (node (node (lf 87971601793174) (lf 68727597867093) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685090997) (lf 3457387) (lf 12685090997) (lf 12685090997)) (node (lf 113813011087502) (lf 16241770610) (lf 113813011087502) (lf 113813011087502)) (lf 139103053766813)) (node (node (lf 161630893957154) (lf 1711436585663037532) (lf 161630893957154) (lf 161630893957154)) (node (lf 136901614297269) (lf 3539321) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564368595) (lf 13825949774) (lf 14564368595) (lf 14564368595)) (lf 1612345848116297798))) (node (node (node (lf 116560313385109) (lf 129758144512170) (lf 116560313385109) (lf 116560313385109)) (node (lf 128654538801323) (lf 3211559) (lf 128654538801323) (lf 128654538801323)) (node (lf 1135011022027194524) (lf 1523870) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 66526426882073)) (node (node (lf 102815008792731) (lf 1666395641519816786) (lf 102815008792731) (lf 102815008792731)) (node (lf 96218677297294) (lf 3244381) (lf 96218677297294) (lf 96218677297294)) (node (lf 129206509478091) (lf 1491118) (lf 129206509478091) (lf 129206509478091)) (lf 120410617757850)) (node (node (lf 123705863954589) (lf 136905641320629) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107957911) (lf 3441009) (lf 101717107957911) (lf 101717107957911)) (node (lf 7584096333) (lf 1491011) (lf 7584096333) (lf 7584096333)) (lf 193520556802136)) (node (node (lf 12282355879) (lf 14020088509751603462204) (lf 12282355879) (lf 12282355879)) (node (lf 833265998702641304) (lf 3416479) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832836821) (lf 16107651184) (lf 14832836821) (lf 14832836821)) (lf 127558852821190))) (node (node (node (lf 100615985504407) (lf 68727060930667) (lf 100615985504407) (lf 100615985504407)) (node (lf 11611234445) (lf 3440961) (lf 11611234445) (lf 11611234445)) (node (lf 1679561) (lf 14631026778) (lf 1679561) (lf 1679561)) (lf 136904298930391)) (node (node (lf 119859250970779) (lf 134706483716275) (lf 119859250970779) (lf 119859250970779)) (node (lf 1466419) (lf 3440993) (lf 1466419) (lf 1466419)) (node (lf 128656686547147) (lf 14362722390) (lf 128656686547147) (lf 128656686547147)) (lf 68725718605853)) (node (node (lf 10773348927599370633250) (lf 9298276040562678857908) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 101167352135830) (lf 3473779) (lf 101167352135830) (lf 101167352135830)) (node (lf 120410953392339) (lf 15033876576) (lf 120410953392339) (lf 120410953392339)) (lf 1859683)) (node (node (lf 11879653543) (lf 2040049) (lf 11879653543) (lf 11879653543)) (node (lf 103916399648939) (lf 3539325) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443416725) (lf 131955757547606) (lf 16443416725) (lf 16443416725)) (lf 1908841)))))
set_option maxRecDepth 65536 in
private def p1871561 : Prog := (q (q (q (q (q (q (q (q (w 0xa821c9c301058d 0xbac174428b8516 0xba417582d68543 0xd0c049837285af) (w 0xe5e1008262872b 0xe6614382e904cd 0x532144c2890591 0x522164c1fd0006)) (q (w 0x4ac0a4439b824e 0xe7e0418208873b 0x1dc1d0c093016d 0xe9603b80e08747) (w 0x5641bb43a78046 0x1b407143a986e6 0xeb601480528757 0x8ca1d7c0d104bd))) (q (q (w 0x1e40fc42d785ae 0xece16182c08763 0xed617a82f70539 0xaec1dbc301055d) (w 0x47414282aa8773 0xc041564285852a 0xd6c0c9836a852b 0xbdc17a42ab86be)) (q (w 0xdf61be806a86b7 0x85a1ddc01500a5 0x1e40fd43bd83c6 0xefe03c80b683f7) (w 0xf06184810f06a5 0xf0e19681e10651 0xd421e2c0c10209 0xb321e3c33f0326)))) (q (q (q (w 0x4bc0a642cd8602 0x3ec03180f88793 0x3ee17582dc81f3 0x53216dc30105b5) (w 0xb6c16a42dd825a 0xf3617382688797 0xba4139828705f1 0xf3e126832e850f)) (q (w 0xf4611c82db05cd 0x5321e7c3cf0661 0x26c04c43d38016 0x79e0f581e68133) (w 0x2ca167c2d9059d 0x16c027407f80fe 0xf56125826685b3 0x6d21ebc1db00a1))) (q (q (w 0x2c0c743d9838e 0x540a543db800e 0x66c0ce812487bb 0xf7e096818e833b) (w 0xa3614682f304e9 0x17a1f0c0c501c5 0x7ac0f24285850a 0xcf40aa834c83cb)) (q (w 0x6cc0bd824287c7 0x50c0d943e582c6 0x3141244143836e 0x6a414682ae87cf) (w 0x7fc1258262851b 0x82a1f4c1f70486 0xb54119420b843e 0xb560d482af0602))))) (q (q (q (q (w 0x34e06680d30209 0x45a03fc07f016d 0xee40eb411784fa 0x8ac10443b98356) (w 0xfae12e825500d6 0xd4a1f6c1530685 0x8140fc43ef8376 0x89c1f781d687e3)) (q (w 0x544180834d0576 0x54c19e43ef855a 0xbdc15e81d687e7 0xaf60dd826f05ea) (w 0x6f41a981150611 0xfb419e42f58376 0x96415e835285ef 0x1d41f842bd8496))) (q (q (w 0x7e203ac06b0462 0xfc60fb81f98016 0x96403a806107d6 0x48c0f1824304ba) (w 0xfae13e835280eb 0x9941a9811904e1 0xd3208cc24b04b2 0xa041a143f582b2)) (q (w 0xb9c179811887ef 0x77c0f782c70602 0x8c410080a10436 0x48c10e8347069a) (w 0x7be141811984b2 0xfe60aa82830699 0xc4a1fdc21d0579 0x54419e43fd80b2)))) (q (q (q (w 0xffe062833882a3 0x62c0bc8401848e 0x240c544038056 0x100c19b44058312) (w 0xa0c1cd81188807 0x46612a83510692 0x46419e812903dd 0x9541a883fb0686)) (q (w 0x100c19f84010692 0x140a441198682 0x46419b41ef8296 0xf1c13f83f48233) (w 0xcf21fdc4030737 0xd0c0f783f987f2 0xe5a08cc11907f6 0xa0c1a6820105ae))) (q (q (w 0x92c1a482bd0686 0xcda15ec25506a2 0xe5e12482d787fe 0x46608c83fb8422) (w 0xb0416182fd04e9 0xd4c10e83c103ae 0xd0c202839b0686 0x72c0e281c902ee)) (q (w 0xfec08c81b10372 0x6c608180948233 0x1d608c834700e9 0x466092822907e9) (w 0x8a40e4c1ef07c5 0x1d41a38125028a 0x37400380de80eb 0xbf60aa833c8583)))))) (q (q (q (q (q (w 0xd0a103c20707e1 0x60a1cdc34d02b2 0x7bc19e812907de 0x58419f827f078e) (w 0xd1c1cd8229024a 0xd0c1a4807502b6 0x9fc1e381d68737 0x6a415783010576)) (q (w 0xfd411383530376 0x4cc0a2812502c2 0x1d40ad83470736 0x58c08c42278686) (w 0xd1c03a82270682 0x89e14081198686 0xcda0e4c1450391 0x15c023803f018a))) (q (q (w 0xb5412281bf0612 0x8040f781330422 0xd440b98175069a 0x8740ad8349044e) (w 0x58c1a0835303ba 0x9f411880a9014e 0x1d4092816f02e2 0xbf41a381c90232)) (q (w 0xfe08c8283069a 0x29e0a2839d02a1 0x95c092822f00d5 0x25410d40a982e6) (w 0x49405381668233 0x86c0d881b4814f 0x4940a28147045e 0x4720a2c1e302c6)))) (q (q (q (w 0x29c01f4147854a 0x29e03a8347034e 0xb4c15381570239 0x9bc064825305c6) (w 0xa34157830105e6 0x28410d81330352 0x29c091816b0462 0x8d41a2833b0376)) (q (w 0xfc0f1815b043a 0x9e41a98261069a 0x2861fb834700ea 0x51412282070151) (w 0x1d41a380a10682 0xfc2050c03f03c6 0x7f2053c0610412 0x1d2054c1f7073e))) (q (q (w 0x2a409881a702ce 0x28401f834703c6 0x29c13e82308193 0xfd41a180c90246) (w 0x28401f834703c6 0x18c10481f88193 0x514116824504be 0x3241a08163024a)) (q (w 0x1d41a380a10152 0xb22031c03f03c6 0x462050c1e3025e 0x81403580c3027a) (w 0x91405081e307e2 0x8a4092816302e6 0x1d41a380630456 0xd3201fc03f03c6))))) (q (q (q (q (w 0xfd41fb406382a2 0x28613580de80eb 0xd340a8813703dd 0x924066825e8187) (w 0x9c18940c98486 0xebc01280de819b 0xcdc19c80c5048e 0x1d413681198626)) (q (w 0x9f41a14075868e 0x1d41a980c3028b 0x9fc03ac347024a 0x30e1a3826d0232) (w 0x1d4061827b06a5 0x30e16182b280eb 0x95408cc2d7048d 0x94027415180ea))) (q (q (w 0x38c001805082af 0xcdc1fe801f02eb 0x1f407e41b18626 0xa64036806f01ba) (w 0xaa416382b903e2 0x88c173811d0602 0xc140cb82bd04c6 0x9240ef83370362)) (q (w 0xa0c1a6820105ae 0x5ac1a283330676 0x92c1a4815106a2 0x1d412c835304ba) (w 0x6ec15f81d680fb 0x14c02a803c823b 0xc1400880250066 0xcdc07583e70626)))) (q (q (q (w 0xbac174826701ca 0x92c0d3823f023a 0xc1400f831282d7 0x39419b80eb01be) (w 0x47417582e904ce 0xd0c1e383f302d6 0x9640bf835300fa 0xd4403a81190496)) (q (w 0x46203ec33f02a2 0x1d403e815182f2 0x1f4201807480fb 0xc4c01d833880fb) (w 0x6cc03e834102d7 0xd0403a811902f6 0x84c0a7407580fa 0x40c053809480fb))) (q (q (w 0x2a4097813d0366 0x90c091817b04aa 0x2561a382830492 0x25413e82810191) (w 0xef40f18215068e 0xce204ac03f00ea 0x4f412483e50206 0x4bc1f440a78246)) (q (w 0xf1c08e82eb05d2 0x4ac0c4411d86a2 0x29c09d8341023a 0x5e412c825506a6) (w 0x78c10a8243077a 0x2541a18075007e 0x9ec13f80c8814f 0x29c092813700c6))))))) (q (q (q (q (q (q (w 0x8541a380950686 0x18e01f807503c6 0x6140f8801b0755 0xb9c18082ad058e) (w 0xc140cb80eb04d2 0xd3410083370362 0x77c140828306a2 0xd240ad82d7048a)) (q (w 0x18c1a3812502e6 0x7b41d74075867e 0x29e0f6825e812b 0x17a02ec05d00dd) (w 0xa8c147405f8526 0x476151829080df 0x51a02fc2f100bd 0x7ac0f4412b85ca))) (q (q (w 0x4940b08074826f 0x63203ac34700c6 0x38c005800307ae 0xb5c19b8167019a) (w 0x5ac0da41478626 0x48c0a381c70272 0x2a203ac07500c6 0x4f4141812f0502)) (q (w 0x59a097c12502c6 0xa0c14080a90262 0xd1c09781230272 0xfc0f1821500c6) (w 0xff4182403f80ea 0xfc0f2839680c7 0x5cc16b824480eb 0x49401f81e500ea)))) (q (q (q (w 0x4740224075868e 0x25a08ec2ff008b 0x2760858107013a 0x9f414081470191) (w 0x48c01f81e5068e 0x27419c407580ea 0x1d404ec16b05ae 0x5cc1244075807e)) (q (w 0xdc08340c9848a 0x92c138810d0782 0xc4c19c82fb048e 0x87c10582cf05ae) (w 0x4be1a6834b06a6 0x42c1848111012d 0x6a401a81bf020e 0xb4419c80c3035e))) (q (q (w 0xd340ef82410416 0x462098c15b0696 0x134071411982f6 0x7740a4814b03ea) (w 0x9240ef812f0266 0x46416b8313066e 0x1360a8827d0506 0x4409881330295)) (q (w 0xa0c16b83130192 0x58c1a0827d06a6 0x49403a83f9009a 0xf22026c03f068e) (w 0x1ec07141198022 0x4be19b8167019a 0x29c033809701a5 0xce416b812f048e))))) (q (q (q (q (w 0x48c03a803f0502 0xfac13681a7009a 0xd0401f809c809b 0x7c019403f809a) (w 0x99407280eb060a 0xbe41508313066e 0x6e40ec83c104e6 0x74c0be817706a6)) (q (w 0x7441a9834f049a 0x80401f8347024a 0xd441418349069a 0x49c00d81868067) (w 0x77c18980a9009e 0x5740d58237006a 0x3340c5404d868e 0xedc16d804d067e))) (q (q (w 0xf0413982f3052a 0xd4412681b903b2 0x5dc1a9803f069e 0x7141a081d302e2) (w 0xcc1a3812503a2 0x30c16540338506 0xce1408032809b 0x85203ac0570625)) (q (w 0x9bc09981df043a 0xb6c1ad81a9046e 0x27614d829d076e 0x18a053c03303b9) (w 0x6fc04e811b01d6 0x29c03a83090782 0x57413e8353049a 0x18e01f834f06a2)))) (q (q (q (w 0x56c0df809d0235 0x62c18483c101d6 0xff40668057060a 0x29c1a9824d0626) (w 0xd44031833f04fa 0x9da031c03f069e 0xf0408d81bf076a 0xc1402b80eb0612)) (q (w 0x29c1a983fd0626 0x9f41a9824d043e 0xd3c1a880630696 0xcda031c34d007e) (w 0x6c05f831302ea 0xa5416d81850476 0x3ac126826705ce 0x6441a8827d06a6))) (q (q (w 0xcfc0ae81a3060a 0xd1c09280630336 0x99a04ec03f069e 0x9340df810f050e) (w 0x18c0ed809c814f 0x5ac0ab40638506 0xe6204ec313066e 0x46c19f829f032e)) (q (w 0x9340d983c102be 0xd4c0b580eb00ae 0xff4182827d0626 0x49401f834f013a) (w 0xd041a88033068e 0x9c028403380c6 0x8941118284807f 0xce140803280c7)))))) (q (q (q (q (q (w 0x63a04ec0fb0561 0xd1c03540a9800a 0x86010818a8187 0x70a066c25b0489) (w 0x612069c12b056e 0x4a40c1412b852a 0x4c608980c2825f 0x4960e681cb0249)) (q (w 0xce09081230065 0x912090c15d025d 0x33c09840a18142 0x4be06282c08247) (w 0x63a098c24d04e5 0x44029413d82b6 0x5260b78168828f 0xcfa0a8c15d0309))) (q (q (w 0x4b40c64157832a 0x9ec0ac836682bf 0xd920b1c36d02c3 0x5c610e821f0432) (w 0xd7c141815506cd 0xd620b9c35902a6 0x440b9417582aa 0x5de0a6835882e7)) (q (w 0x6fc1af827d06d9 0xb741554179837a 0x54c1b3835904fe 0x5ee0b981d502b2) (w 0xb120bec03706a9 0xdb408781d7008a 0xd40be830b02c2 0x6ec0b1416182f6)))) (q (q (q (w 0xec1aa416182c2 0x5860b0835d02c7 0x7c2031c20300c5 0xd8c0ef81ad009a) (w 0xef410b813300da 0xd940498171016e 0x87410f836900c6 0x9d4127824d04a2)) (q (w 0xf419b811d04e6 0xd5c0208179021e 0xd40b98361066a 0x9f41b6828106d6) (w 0x5841af828306ce 0xc2a020c16306ba 0x5da020c04102fa 0x104029800902a6))) (q (q (w 0x5340ba404d82e6 0x1341af828306ce 0x5cc02080530012 0x18e0de83b8809b) (w 0x26605a8099016d 0x6140ff82950799 0x58613d832a823b 0xcac0acc1590641)) (q (w 0x5c6003818c82c7 0x3820a4c1490319 0x5bc0c6417380f2 0x7f2096c12d07be) (w 0x6320bac003000a 0x9402941778322 0x5ee01280e082f3 0x38a06bc0d7028d))))) (q (q (q (q (w 0x5fe05b817d8206 0x1aa09cc13907b1 0x3c028418786ea 0xecc1704189803a) (w 0x64e0c983b8832b 0x2ce05980030161 0x66e192806b011a 0xc5c07880ed0626)) (q (w 0x55418d41a3862a 0xcac05b8013034f 0x68c04d80b900ee 0x1aa04dc313062a) (w 0x3b404d81a3864a 0x99204dc31501e2 0xf0c1e781a987a2 0xcbc05f80c5065a))) (q (q (w 0x6ce0d3832a8363 0x8e03b802301c5 0x25612280c90129 0x2d20dac0a30165) (w 0x70e05c81bb801e 0x84017c02f00a1 0x71606781048043 0x71e04280810161)) (q (w 0x64a0e4c2a107a9 0x23c04c419382ba 0x3c029408f816e 0xfb20e6c09b0397) (w 0x4419e804f00b2 0x26c02981cd0136 0x71200ec09b003a 0x10404d41c58196)))) (q (q (q (w 0x2040574041803a 0x1dc05b40af810a 0x1420e8c041039b 0x3c0e8405980b2) (w 0x29c1f541d18136 0xcc00c80310322 0xd3c184835101ca 0xc19e83e107da)) (q (w 0x3b400cc04b0022 0xd0402080f5003e 0x26c19c803702d6 0x82018c1d1003a) (w 0x7241234021803e 0x75c1a782bf018a 0x8419f83c702ba 0x3d41a880e502b6))) (q (q (w 0xd0c0b58341037a 0xc24020801f00b2 0x7404d8339006e 0xf1c0af833c814f) (w 0x29c1dc81530322 0xc402c8343037a 0xce41a080370612 0x7401a81d102d6)) (q (w 0x26c020801f01ea 0x57e00781cc8063 0xe041c481bd0325 0x1641c5830f070a) (w 0x1dc007806b07c2 0xec01b80c3003e 0x5ae01a837d030e 0xd0c0de83c70771)))))))) (q (q (q (q (q (q (q (w 0x7c01a8059014e 0xdc184803b0682 0x3c4018816b011a 0x7402080ed01ea) (w 0x2341a080190136 0x5ac00f803b006e 0x3b407a80f10062 0x6604d801d0082)) (q (w 0x3c0e180590751 0x7c00c833900ee 0x3b407a80f102d6 0x6604d801d0082) (w 0x2c001802f02e1 0xbe00f810301c6 0x15401081650079 0x8c0c4800f018e))) (q (q (w 0x64017833901da 0x26c00e80410062 0x16c0cf80fc8033 0xc140cc8062803b) (w 0x861a883410612 0x3f403b80cb01c5 0xce2011c0190672 0xbe04280810376)) (q (w 0x61a011c0290046 0xce403b800f011e 0xd54017802301de 0xf6c00581488047) (w 0x6dc0a1813e805f 0xf601381ca8063 0x3e2020c07701c5 0x6402d80410502)))) (q (q (q (w 0x8c01e81030092 0x12401b803c8093 0x3c01f403d8046 0x71407b403d807a) (w 0x8c01e800f015e 0xf601e815f0032 0xee201fc04b0211 0x67c1a0834305ea)) (q (w 0x2c0ad818d0322 0x3f401a803b07b6 0x3540e2810b020a 0xa400c80230102) (w 0x45a024c03d066e 0x1d414080fd00c2 0xcdc00c80e30196 0x1560ca823a8097))) (q (q (w 0x13c025801105ed 0xa4071810100a6 0x12e01e83370046 0x16600281490151) (w 0x8c024804b007d 0x13c01d8058807f 0xa402483e1007e 0xfe011803d066e)) (q (w 0xf8401d803302d1 0x62a019c3370052 0x1441d6803303b6 0xcdc0148023007e) (w 0x16a019c049007a 0x8c02883ad006e 0xf419b80290032 0xec08440338066))))) (q (q (q (q (w 0x12c0198059007f 0xa4011804907c2 0x38a019c03d066e 0x141d6810307b6) (w 0x11a024c029031e 0x684034809f024a 0x6407e80c3003a 0x75c1268054803b)) (q (w 0xe541a7835306a2 0x3402381b9039e 0x64402b81a5023e 0x4e40ce400d812e) (w 0x3cc04b800d00b6 0x5c00e806100ca 0x12c0b480bf0196 0xc0b783e101c6))) (q (q (w 0x13c0298005031a 0xcc024815b0052 0x64011803d066e 0x76c0108394801b) (w 0x6407e8067012e 0x30c04881e4802f 0x5a400b80ef0142 0xc0c6805102de)) (q (w 0x38c03d80810016 0xd401d80370206 0xcc024815b001a 0xf401183370052) (w 0x5e0268314801b 0x1e00080070169 0x7605d80b90345 0x29403080670335)))) (q (q (q (w 0x3140da81048043 0xce0f883268047 0x43c1838039062d 0xf613e81588073) (w 0xc82023c1550655 0xd0a024c32b0506 0x20c05a404b878e 0xac020404d810e)) (q (w 0x13e0ae80628083 0x17202ac13b0295 0x1dc0bd4059852e 0x4a40fd832680bb) (w 0x9406d4061824e 0x3406f406380ee 0x1a6062809480cb 0x8ca03ac0c100d5))) (q (q (w 0x78410082390796 0x42408880748107 0x31408240878216 0x5cc00083be8123) (w 0x85c01181e7012b 0x8618b80930042 0x68c03a80ef01b9 0x4c05b4023864a)) (q (w 0x69c04dc08d012f 0x28600e8312813f 0xc4c18a800707c1 0x1c07140a5862e) (w 0xc54046832500ea 0x582053c313062e 0x99c13483cf0402 0xa54057c2e70153)))))) (q (q (q (q (q (w 0x56c01840b7865e 0x1840908183063e 0xc5c1898093062a 0xb6c05740b98636) (w 0x2fc002813d047a 0x1c03b8041016a 0xc5419780e50626 0xcbc07280a8815f)) (q (w 0x2ee0a7831a8153 0x1b403c83930065 0x22413480a705ce 0x394189831503fe) (w 0x3441224033865e 0x1c403c81a303ca 0x24c18a80c5014a 0x29618b8313011a))) (q (q (w 0x30e18a80770625 0x2bc003800502ed 0x2d40ba83270786 0xc5c04980c3026e) (w 0x8a002c2350626 0x30c002802381e6 0xc5c189808d062a 0x8e0118316800b)) (q (w 0x1c07181030171 0x65c0448013016e 0xc9c011832f014e 0x23418a80b502ea) (w 0x4dc00c830301ca 0xc4c18b8093046a 0x2ea003c005063a 0x83c09380610266)))) (q (q (q (w 0xb9c1c982cd03e6 0xcbc0cb80330152 0x68c19380ef0786 0x1b40388079015a) (w 0x2340458315000e 0xc4c18b80930652 0xc7411a80190606 0x2340da4005800a)) (q (w 0xc4c18b80cf0346 0x35404f832a800f 0x2340cd81050142 0x1c189831700ce) (w 0x54401c831e8067 0xb9c14582950236 0xc740cb826705de 0x2ac071801b0082))) (q (q (w 0x1a41968005079e 0x6418180e503ca 0xc5c049832f04da 0x56c09540398626) (w 0x4dc134824705ce 0x7ec0fe819703fe 0x6c0208009063a 0x24c01c807901c6)) (q (w 0x39418b8105020e 0xcbc18980190606 0x1d40d180ef01a2 0xc5c19280070066) (w 0x294002832c800f 0x41407180ab000b 0x6ca019c3170626 0x26c060819b0142))))) (q (q (q (q (w 0xc5c189832500ea 0x33c08981a28073 0xe606a803880c3 0x504021816d01a5) (w 0xb40a8818503ae 0x1bc14a83b30236 0xbbc17382ed0516 0x4dc0fe83270152)) (q (w 0x3941918319065a 0x9f4190832f032e 0xb600c83030662 0x7940ad811d03f5) (w 0x65c01680cd048e 0x104004832f063a 0x3640d1802301a2 0xcc04680930036))) (q (q (w 0xcc40308039020a 0x39418b8313000e 0x2c2003c0190606 0xc4c0428081000a) (w 0x382002c315000e 0x58a000c0030002 0x2c2001c28104fe 0x6e0238007803a)) (q (w 0x8e00282c10629 0x14016c00100fd 0xc940898075062a 0xce18b8023062a) (w 0xc5401180c10035 0x4e009831b062e 0xc9c194821f0105 0xcac00983bf0742)))) (q (q (q (w 0x30405f832f000e 0xcb401983cf0662 0xc5c18a8023018a 0x70402440078006) (w 0xbcc0f881310402 0x8e416f82db0512 0xc9c01083070786 0x1c403c8075010e)) (q (w 0xcc41e7800700da 0xcbc00283250066 0x40405f810d0006 0xc5401180c5065a) (w 0x2ca003c313062e 0xc5a009c313003a 0x4c0038315078a 0xcbc100832b0037))) (q (q (w 0x1c082401d8006 0xb403a4023862e 0xc5400283250042 0x162010c313062e) (w 0x20c0f8822100be 0xb7c07380e90512 0xca41e182390352 0xcac01180bf0042)) (q (w 0xc8c188801d0036 0x2441968003065e 0x6e18b8315000e 0xc4c18a80050129) (w 0xf3a00dc01b064e 0x244196801b007a 0xc5c18a80070006 0xc009832a8007))))))) (q (q (q (q (q (w 0xc5c00381050182 0x40c1604003862a 0xc18a8005062e 0x3740268074800f) (w 0x1419280770002 0xc5c189808d062a 0x9e419840138006 0xb7c167820d043e)) (q (w 0xc200dc0030116 0x56c0ae831f029a 0x24c194801b047a 0xcac0038003062e) (w 0x3ac01e81b0800f 0xcac003832f0402 0xac00480a1063a 0x38405a80bf0182))) (q (q (w 0xf0c03b800101ba 0xc0c00983b1064e 0xcb418a8005074e 0xc5c1898093026e) (w 0x1418b812f0006 0x3240b34001862a 0x60402540038492 0x1e1c3806a800b)) (q (w 0xba004c02900c9 0x172009c0290076 0x5a41ef401b801a 0x11415a401d825a) (w 0x8f404e81ae8043 0xa607f80e28047 0x382015c3d307c1 0x4e013812f0026)))) (q (q (q (w 0x2c40e380a3000d 0x1dc0148077019e 0x7840114007874a 0xe3401a838f026a) (w 0xefc02983a106f6 0x57405f800f012e 0xdfc003803f0706 0x1dc1f083910036)) (q (w 0x72a003c07701c6 0x400380e30206 0x94195400780ee 0x940004007800e) (w 0xc140ab83428037 0xdc02783088047 0x41a013c339006a 0x9c1a0402981ae))) (q (q (w 0x8c19f80290076 0x75419c8019001a 0x9c13c8004801b 0xec1a08013067e) (w 0x5e2002c1d50672 0x3400280138022 0x51a006c33d069e 0x9416c401f803e)) (q (w 0xce408a81d5003e 0xcfc0118026803f 0x141a080090032 0x3400f803b0202) (w 0xd3c19e833903aa 0x4c19e4005828a 0x48c03e8090801b 0x1ec005807303ca))))) (q (q (q (q (w 0x9400883e101be 0x24006803b0006 0xcf419c8005018a 0x3941e0811a8007) (w 0x9d2002c33701be 0xd2c10b821d0782 0x2fc081823d03c2 0xa2c07d82f3000a)) (q (w 0x6ac15a82b1076e 0x6fc00e833f02ba 0x79c1a4834f06a6 0x4401b83090056) (w 0xd401d8341004a 0x4640008339066e 0x9419b40058002 0xcf40018005028e))) (q (q (w 0x25a001c001066e 0x161dd807702fa 0x5400280770131 0xe8c1b84005804a) (w 0x1600a800500aa 0xeec01a80210359 0xf74099810f004a 0x2140314009800a)) (q (w 0x2640468103017a 0xeec03b8097016a 0x5a005c015004a 0x2600180010012) (w 0x5c00481bf0009 0x5a002c0030002 0xa0c00540098036 0x15c186800b8746)))) (q (q (q (w 0x54002800900a2 0x1600180170002 0xde2005c0150015 0x5c002800b04fa) (w 0x1aa002c0030002 0x23c07180850196 0x5402e8077016a 0x40c031400b86ea)) (q (w 0x16c03b80970032 0xeec028800b006e 0x400a80170012 0x5fa002c0050006) (w 0xc00b836f00ee 0x3c0008053000a 0x5c01280030002 0x160a980038002))) (q (q (w 0x14a001c1550005 0x26007807702fe 0xdca005c0050685 0x240004005800a) (w 0xd3400383768003 0x161418004800f 0xd540028003000d 0x2a000c01b0002)) (w 0x400180070506 0x2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871561 : (runProg 5 (evenMask 217) (s1871561,get4 s1871561 0) p1871561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h67 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871561 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2652,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u82 Z998 82),(R u128 (R u127 Z3296 127) 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1479,Z3881,Z1479,Z1479⟩,⟨Z2170,Z4126,Z2170,Z2170⟩⟩,⟨⟨Z545,Z2757,Z545,Z545⟩,⟨(R u82 Z1109 82),Z3619,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1736 98),(R Z3972 u15 15),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2257⟩,⟨⟨Z671,Z2958,Z671,Z671⟩,⟨Z1262,Z3762,Z1262,Z1262⟩,⟨(R u40 (R u34 Z1916 34) 40),(R Z4024 u23 23),(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩,Z2345⟩,⟨⟨(R u82 Z906 82),Z3071,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3840,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2093,(R Z4042 u27 27),Z2093,Z2093⟩,Z2499⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2699,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u82 Z1011 82),Z3335,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3943 u23 23),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4148,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z557,Z2782,Z557,Z557⟩,⟨(R u82 Z1121 82),Z3639,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1763,(R Z3976 u15 15),Z1763,Z1763⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z751,(R (R Z2964 u123 123) u125 125),Z751,Z751⟩,⟨(R u18 Z1306 18),Z3789,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z4028 u23 23),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩,Z2361⟩,⟨⟨(R u82 Z912 82),(R (R Z3096 u59 59) u64 64),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u32 Z1412 32),Z3860,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4047 u27 27),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩,(R (R Z2539 u81 81) u97 97)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z2732,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1058,Z3458,Z1058,Z1058⟩,⟨Z1534,(R Z3961 u15 15),Z1534,Z1534⟩,⟨Z2223,Z4162,Z2223,Z2223⟩⟩,⟨⟨(R Z613 u68 68),Z2805,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3737,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u67 Z1792 67),(R Z3980 u15 15),(R u67 Z1792 67),(R u67 Z1792 67)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z2978,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1329 82),Z3808,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u40 Z2019 40),(R Z4032 u23 23),(R u40 Z2019 40),(R u40 Z2019 40)⟩,Z2367⟩,⟨⟨Z948,(R (R Z3199 u61 61) u64 64),Z948,Z948⟩,⟨Z1428,Z3868,Z1428,Z1428⟩,⟨(R u98 Z2148 98),(R Z4055 u29 29),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2750 u119 119) u125 125),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3505,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z3967 u15 15),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,Z2242⟩,⟨⟨Z654,(R (R Z2934 u59 59) u61 61),Z654,Z654⟩,⟨Z1212,Z3756,Z1212,Z1212⟩,⟨Z1886,(R (R Z4018 u23 23) u29 29),Z1886,Z1886⟩,Z2329⟩,⟨⟨Z810,Z2997,Z810,Z810⟩,⟨Z1375,Z3830,Z1375,Z1375⟩,⟨(R u40 (R u8 Z2031 8) 40),(R Z4038 u27 27),(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,(R u128 Z2477 128)⟩,⟨⟨Z961,(R u128 (R u127 Z3291 127) 128),Z961,Z961⟩,⟨(R Z1443 u96 96),Z3876,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u98 Z2157 98),(R Z4064 u29 29),(R u98 Z2157 98),(R u98 Z2157 98)⟩,(R (R Z2642 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z2665,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u82 Z1000 82),(R u128 (R u127 Z3298 127) 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1490,(R Z3919 u15 15),Z1490,Z1490⟩,⟨(R (R Z2191 u47 47) u59 59),Z4129,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u67 Z546 67),Z2767,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u82 Z1113 82),Z3620,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1739 98),(R Z3973 u15 15),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2262⟩,⟨⟨Z690,(R (R Z2959 u123 123) u125 125),Z690,Z690⟩,⟨Z1268,Z3763,Z1268,Z1268⟩,⟨(R u98 Z1936 98),(R Z4025 u23 23),(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2354⟩,⟨⟨(R u82 Z907 82),(R (R Z3092 u59 59) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3847,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2096,(R Z4044 u27 27),Z2096,Z2096⟩,Z2525⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2721 u55 55) u61 61),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1023,Z3339,Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3944 u27 27),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4150,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨(R u67 Z558 67),Z2783,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1156,Z3641,Z1156,Z1156⟩,⟨Z1789,(R Z3977 u15 15),Z1789,Z1789⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z752,Z2965,Z752,Z752⟩,⟨(R u82 Z1316 82),Z3791,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z4029 u23 23),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩,Z2362⟩,⟨⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3113,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1413 32),Z3861,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2117,(R Z4048 u27 27),Z2117,Z2117⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨(R u67 Z345 67),Z2745,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1064,Z3489,Z1064,Z1064⟩,⟨Z1535,(R (R Z3963 u15 15) u23 23),Z1535,Z1535⟩,Z2229⟩,⟨⟨Z614,(R (R (R Z2881 u24 24) u55 55) u64 64),Z614,Z614⟩,⟨(R (R Z1179 u95 95) u119 119),Z3739,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1852,(R Z3981 u23 23),Z1852,Z1852⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z2989,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1332 82),Z3823,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u40 (R u8 Z2020 8) 40),(R Z4033 u23 23),(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,Z2368⟩,⟨⟨(R u67 Z951 67),(R (R Z3200 u61 61) u64 64),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1429,Z3873,Z1429,Z1429⟩,⟨(R u98 Z2151 98),(R Z4056 u29 29),(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨Z512,(R (R Z2752 u119 119) u125 125),Z512,Z512⟩,⟨(R u82 Z1103 82),Z3614,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R Z3969 u15 15),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64)⟩,Z2250⟩,⟨⟨Z660,(R (R Z2935 u59 59) u61 61),Z660,Z660⟩,⟨Z1215,Z3758,Z1215,Z1215⟩,⟨Z1892,(R Z4020 u23 23),Z1892,Z1892⟩,Z2332⟩,⟨⟨(R (R Z829 u72 72) u96 96),Z2998,(R (R Z829 u72 72) u96 96),(R (R Z829 u72 72) u96 96)⟩,⟨(R Z1388 u95 95),Z3833,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2064,(R Z4039 u27 27),Z2064,Z2064⟩,(R u128 Z2480 128)⟩,⟨⟨(R u67 Z963 67),(R u128 (R u127 Z3292 127) 128),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R Z1445 u96 96),Z3877,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u98 Z2160 98),Z4110,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R (R Z2645 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z2680,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u82 Z1007 82),Z3328,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3922 u23 23),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4134,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u67 Z555 67),Z2768,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u82 Z1115 82),Z3635,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3974 u15 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,Z2275⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R Z2960 u123 123) u125 125),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1274,Z3764,Z1274,Z1274⟩,⟨(R u98 Z1937 98),(R Z4026 u23 23),(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2356⟩,⟨⟨(R u82 Z909 82),(R (R Z3093 u59 59) u64 64),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1394,Z3854,Z1394,Z1394⟩,⟨Z2102,(R Z4045 u27 27),Z2102,Z2102⟩,(R (R Z2537 u81 81) u97 97)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z2722 u55 55) u61 61),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1051,Z3341,Z1051,Z1051⟩,⟨Z1500,(R Z3945 u29 29),Z1500,Z1500⟩,⟨(R (R Z2221 u111 111) u123 123),Z4154,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R Z588 u16 16),Z2787,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1167,Z3716,Z1167,Z1167⟩,⟨(R u67 Z1790 67),(R Z3978 u15 15),(R u67 Z1790 67),(R u67 Z1790 67)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z755,Z2966,Z755,Z755⟩,⟨(R u82 Z1323 82),Z3801,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z4030 u23 23),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩,Z2364⟩,⟨⟨Z917,Z3177,Z917,Z917⟩,⟨Z1423,Z3863,Z1423,Z1423⟩,⟨(R u34 Z2126 34),(R Z4049 u27 27),(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩,⟨⟨⟨Z346,(R (R Z2747 u119 119) u125 125),Z346,Z346⟩,⟨(R (R Z1070 u69 69) u81 81),Z3496,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1536,(R (R Z3964 u15 15) u27 27),Z1536,Z1536⟩,Z2230⟩,⟨⟨Z618,Z2912,Z618,Z618⟩,⟨(R (R Z1180 u95 95) u119 119),Z3741,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1866,(R Z3983 u27 27),Z1866,Z1866⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z804,Z2994,Z804,Z804⟩,⟨Z1369,Z3826,Z1369,Z1369⟩,⟨(R u40 (R u8 Z2021 8) 40),(R (R Z4034 u27 27) u29 29),(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,Z2435⟩,⟨⟨(R u67 Z953 67),(R (R Z3201 u61 61) u64 64),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨Z1430,Z3874,Z1430,Z1430⟩,⟨(R u98 Z2152 98),(R Z4058 u29 29),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2636⟩⟩,⟨⟨⟨(R u67 Z543 67),Z2753,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u82 Z1107 82),Z3615,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3970 u15 15),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩,Z2254⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z2938 u59 59) u61 61),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1234 u72 72) u96 96),Z3759,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R Z1900 u69 69) u97 97),(R Z4022 u23 23),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,Z2333⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z3001,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3837,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2076,(R Z4040 u27 27),Z2076,Z2076⟩,(R (R Z2483 u104 104) u111 111)⟩,⟨⟨Z970,(R u128 (R u127 Z3293 127) 128),Z970,Z970⟩,⟨(R Z1446 u96 96),Z3878,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u98 Z2161 98),Z4117,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R (R Z2646 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2682,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u82 Z1009 82),Z3333,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3940 u15 15),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2196 u47 47) u59 59),Z4146,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u67 Z556 67),Z2781,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u82 Z1120 82),Z3637,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1746,(R Z3975 u15 15),Z1746,Z1746⟩,Z2276⟩,⟨⟨Z722,(R (R Z2961 u123 123) u125 125),Z722,Z722⟩,⟨(R (R Z1286 u73 73) u81 81),Z3784,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u98 Z1948 98),(R Z4027 u23 23),(R u98 Z1948 98),(R u98 Z1948 98)⟩,Z2357⟩,⟨⟨(R u82 Z910 82),(R (R Z3094 u59 59) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 Z1407 32),Z3858,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z4046 u27 27),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,(R (R Z2538 u81 81) u97 97)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R Z2726 u55 55) u61 61),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1053,Z3439,Z1053,Z1053⟩,⟨(R u32 Z1516 32),Z3954,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4158,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨Z610,Z2789,Z610,Z610⟩,⟨(R Z1176 u95 95),Z3733,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u67 Z1791 67),(R Z3979 u15 15),(R u67 Z1791 67),(R u67 Z1791 67)⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z2977,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1325 82),Z3806,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4031 u23 23),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,Z2365⟩,⟨⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R (R Z3198 u61 61) u64 64),(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z1424,Z3864,Z1424,Z1424⟩,⟨(R u98 Z2145 98),(R Z4053 u29 29),(R u98 Z2145 98),(R u98 Z2145 98)⟩,(R (R Z2615 u55 55) u59 59)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z2748 u119 119) u125 125),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3500,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1552 u96 96),(R (R Z3965 u15 15) u29 29),(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2233⟩,⟨⟨Z647,(R (R Z2933 u59 59) u61 61),Z647,Z647⟩,⟨(R (R Z1181 u95 95) u119 119),Z3745,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1881,(R (R Z4017 u23 23) u27 27),Z1881,Z1881⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z807,Z2995,Z807,Z807⟩,⟨Z1370,Z3828,Z1370,Z1370⟩,⟨(R u40 Z2025 40),(R Z4036 u27 27),(R u40 Z2025 40),(R u40 Z2025 40)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨⟨(R u67 Z960 67),(R Z3203 u64 64),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R Z1441 u96 96),Z3875,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u98 Z2154 98),(R Z4061 u29 29),(R u98 Z2154 98),(R u98 Z2154 98)⟩,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨Z544,Z2755,Z544,Z544⟩,⟨(R u82 Z1108 82),Z3616,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u98 Z1735 98),(R Z3971 u15 15),(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2255⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2947,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1235,Z3760,Z1235,Z1235⟩,⟨(R (R Z1901 u69 69) u97 97),(R Z4023 u23 23),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,Z2339⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3017,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3839,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2091,(R Z4041 u27 27),Z2091,Z2091⟩,Z2488⟩,⟨⟨(R u82 Z997 82),(R u128 (R u127 Z3295 127) 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1478,Z3879,Z1478,Z1478⟩,⟨(R u98 Z2163 98),Z4120,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2647⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871561 ok1871561)
