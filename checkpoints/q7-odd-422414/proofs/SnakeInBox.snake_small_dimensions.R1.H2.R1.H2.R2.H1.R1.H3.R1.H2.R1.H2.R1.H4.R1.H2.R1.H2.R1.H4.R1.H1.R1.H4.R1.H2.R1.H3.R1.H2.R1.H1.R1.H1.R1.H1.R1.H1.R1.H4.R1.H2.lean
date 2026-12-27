import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449571) (lf 155655) (lf 155655)) (lf 96218744414351) (lf 133605361361107) (lf 136905641320661)) (node (node (lf 81605370723245044522893318) (lf 131956025983066) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 101167352135830) (lf 1558296054712647754) (lf 3522845)) (node (lf 50029725442067) (lf 125358554317000) (lf 827491) (lf 3359079)) (node (lf 1482921) (lf 14832771277) (lf 62129722712109) (lf 1335320))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (lf 91880723694654925561987088) (lf 14832836821) (lf 136905641238745)) (node (node (lf 44533509398541) (lf 16644874360) (lf 44533509398541) (lf 44533509398541)) (lf 136902151184567) (lf 68725987057749) (lf 3391797)) (node (lf 10478164982626875768844) (lf 127007486173319) (lf 131407143526567) (lf 3441009)) (node (lf 127005875364007) (lf 122609573945487) (lf 16175194343) (lf 95667980976156))) (node (node (node (lf 1812045835) (lf 113262583201856) (lf 1812045835) (lf 1812045835)) (lf 132504104607889) (lf 122609976533143) (lf 139104664527069)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 2072757) (lf 15101321435) (lf 3244363)) (node (lf 53328528793625) (lf 14564270217) (lf 132506789404873) (lf 3449251)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 132507192074449) (lf 12214255646))) (node (node (node (lf 15944059559947) (lf 119860592590926) (lf 15944059559947) (lf 15944059559947)) (lf 16443154611) (lf 66526963769369) (lf 3514795)) (node (lf 117657878806662) (lf 1441187618644951072) (lf 123709890961617) (lf 3359067)) (node (lf 123708011454621) (lf 120410416439435) (lf 131407546245347) (lf 10939924496)) (node (lf 7315267629) (lf 132505178546321) (lf 133605898215603) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (lf 1071953480082866342) (lf 133605361344659) (lf 134706483601589)) (node (node (lf 113811198697611) (lf 15369764960) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 121510733439179) (lf 3522847)) (node (lf 10404368998033136959498) (lf 56630687899719) (lf 1876195) (lf 3506535)) (node (lf 1876149) (lf 15906480269) (lf 68727060930605) (lf 13825064984))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 1540279456911474758) (lf 136905574121688)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 864792845495992488) (lf 68725718491165) (lf 3522881)) (node (lf 2214846491) (lf 1035945575462789254) (lf 1071984270166769830) (lf 3539313)) (node (lf 8486322024707362447522) (lf 122609439662223) (lf 16040943823) (lf 119857237147676))) (node (node (node (lf 5033287691) (lf 12885729344) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 999917878962077846) (lf 139104597410012)) (node (lf 46731190542357) (lf 12953493661) (lf 14967070927) (lf 3408207)) (node (lf 18143888220177) (lf 58829979623499) (lf 136905372803241) (lf 3187075)) (node (lf 129204361732267) (lf 62128917192721) (lf 1085498367919587504) (lf 14362001438))) (node (node (node (lf 918828892453732493) (lf 131955220676686) (lf 918828892453732493) (lf 918828892453732493)) (lf 16443154581) (lf 123709622509769) (lf 3293453)) (node (lf 31338296188951) (lf 106115221553312) (lf 1013431976714764496) (lf 3490139)) (node (lf 319523) (lf 1053955576194228362) (lf 130307900137643) (lf 113259361976336)) (node (lf 15906218155) (lf 8855446076609906966672) (lf 133605831098546) (lf 12886237248)))) (node (node (node (node (lf 89070240874630) (lf 123156980039726) (lf 89070240874630) (lf 89070240874630)) (lf 1450033) (lf 1744981) (lf 9298262528114529304756)) (node (node (lf 927837190414786694) (lf 133055940280416) (lf 927837190414786694) (lf 927837190414786694)) (lf 66524279136281) (lf 999920078253801626) (lf 3309861)) (node (lf 14698111123) (lf 98530627489893313900199942) (lf 1892455) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 1504246261309063238) (lf 139104127639757) (lf 1875992))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 122610110882003) (lf 1121530463204868280)) (node (node (lf 7674638256168252833928) (lf 131957099724906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400987) (lf 123709890977949) (lf 3227973)) (node (lf 10551681742394114621454) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3473779)) (node (lf 7046832169) (lf 8781650092016033906830) (lf 16040714415) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (lf 133602945163411) (lf 66526426882133) (lf 3187075)) (node (lf 30238247673863) (lf 532535) (lf 1585320401323098192) (lf 3539279)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 8855486620552901755048) (lf 3416479)) (node (lf 11745452171) (lf 132506252353743) (lf 1990771) (lf 1875998))) (node (node (node (lf 17043571204103) (lf 123159664394326) (lf 17043571204103) (lf 17043571204103)) (lf 30239992635415) (lf 136904298930377) (lf 3490065)) (node (lf 84626873552489231146975240) (lf 811075) (lf 1013430876934635680) (lf 3408225)) (node (lf 1400995) (lf 6241755211) (lf 1071986469458690218) (lf 126453501706256)) (node (lf 1941677) (lf 63227757764691) (lf 66528306159669) (lf 15033720928)))) (node (node (node (node (lf 2617434119) (lf 128654538260526) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 7852433429) (lf 1693419988130267224)) (node (node (lf 26939175854089) (lf 15704342629) (lf 26939175854089) (lf 26939175854089)) (lf 66524279021593) (lf 68725987057755) (lf 3309867)) (node (lf 15944730714125) (lf 127008023060679) (lf 1612345848116068390) (lf 3539307)) (node (lf 100616656707719) (lf 122609573945547) (lf 8855504637150434525356) (lf 16643981336))) (node (node (node (lf 92918464454791) (lf 133053121708086) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 119311441649815) (lf 208915598835820)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 1581229) (lf 123709890928797) (lf 3211591)) (node (lf 35736342749213) (lf 13490512009) (lf 66528037642281) (lf 3252619)) (node (lf 15637749927) (lf 44535523123217) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 7852171285) (lf 66526426882073) (lf 3326211)) (node (lf 47832447049751) (lf 450591) (lf 12986944727638820388896) (lf 3424599)) (node (lf 53330676293657) (lf 129207314784459) (lf 1630362445917470794) (lf 3539325)) (node (lf 8633859947400709554314) (lf 123709085556881) (lf 1666395090623021106) (lf 16241279006))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 101717107859607) (lf 1117015867454554312) (lf 3244315)) (node (lf 1269787) (lf 1745097) (lf 133606435250403) (lf 3514795)) (node (lf 1384611) (lf 7315496973) (lf 1071985919098699946) (lf 136349106503696)) (node (lf 3154436111) (lf 63227757748243) (lf 68727597867061) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912769148) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131403384971431) (lf 133604958691475) (lf 136905641320629)) (node (node (lf 96216999387275) (lf 133055537627226) (lf 96216999387275) (lf 96216999387275)) (lf 828762948696850582) (lf 1558296054712647706) (lf 3408159)) (node (lf 50029725442059) (lf 1630279) (lf 860261) (lf 3408231)) (node (lf 1876137) (lf 15906513101) (lf 68726792478797) (lf 11677319192))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 16443449557) (lf 136905641238713)) (node (node (lf 82208726765350394861289480) (lf 16912449637) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 136901614297257) (lf 68725987057741) (lf 3522869)) (node (lf 10805813403) (lf 127008023044231) (lf 1071984270166999238) (lf 3457393)) (node (lf 127005338427527) (lf 131405666967695) (lf 16175194319) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 117660629778496) (lf 2885787659) (lf 2885787659)) (lf 8855234388183685070992) (lf 999917878962176198) (lf 16980549869)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 1417373) (lf 15101321431) (lf 3293515)) (node (lf 35736342749201) (lf 1663051) (lf 132506789404841) (lf 3473785)) (node (lf 1400875) (lf 62127843418129) (lf 132507057856721) (lf 12885426206))) (node (node (node (lf 24740957921293) (lf 15369617486) (lf 24740957921293) (lf 24740957921293)) (lf 1515701) (lf 66526426767385) (lf 3547567)) (node (lf 117659959222418) (lf 12953526449) (lf 123709890961569) (lf 3391835)) (node (lf 123708011454609) (lf 129206509461643) (lf 131407546245323) (lf 95667175669776)) (node (lf 11068532859376786292748) (lf 132506252353681) (lf 134156727894226) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 113261375242286) (lf 1204363) (lf 1204363)) (lf 1071953480082866318) (lf 981902380739747986) (lf 139104933028053)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 31339772813337) (lf 122610245066955) (lf 3178789)) (node (lf 10537361555) (lf 56630687948871) (lf 1908965) (lf 3211625)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 139104396091627) (lf 14362001432))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 1540279456911474710) (lf 136905574121656)) (node (node (lf 114909770817679) (lf 133056342933606) (lf 114909770817679) (lf 114909770817679)) (lf 1116998273120764072) (lf 123709890978005) (lf 3547567)) (node (lf 2080595991) (lf 1646665) (lf 1071983720075411622) (lf 3359091)) (node (lf 8486285992611741450374) (lf 8781650092566125297862) (lf 16040943791) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 16308936883) (lf 999917328870719638) (lf 1958111)) (node (lf 1237015) (lf 12953428125) (lf 14967038159) (lf 3440975)) (node (lf 35736342732825) (lf 58829979639883) (lf 132506789159081) (lf 3219847)) (node (lf 11611234443) (lf 123709085573325) (lf 1085498367919390896) (lf 14630469662))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 136904298930391) (lf 3326221)) (node (lf 48929945329673) (lf 581699) (lf 1013431976714764448) (lf 3539291)) (node (lf 352291) (lf 1053962173263995018) (lf 131407411962059) (lf 119856431841296)) (node (lf 1450157) (lf 8855446076609906933904) (lf 2007157) (lf 13825761358)))) (node (node (node (node (lf 1105927) (lf 11677769774) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 7852433491) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 66524816023605) (lf 990912328639266970) (lf 3326245)) (node (lf 14698111115) (lf 98531217785703672605851654) (lf 57731273482311) (lf 3441003)) (node (lf 100617059377319) (lf 1504246261309063182) (lf 139104127639725) (lf 15704342552))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849681) (lf 119311441748167) (lf 2072701)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 12013887643) (lf 139103053766869) (lf 3293509)) (node (lf 1318945) (lf 14027399367) (lf 62129454243881) (lf 3506547)) (node (lf 11879653543) (lf 1712209) (lf 8855513644349823500462) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 16308920467) (lf 66526963769431) (lf 3195139)) (node (lf 47832447000599) (lf 532527) (lf 1585320401323098144) (lf 3342675)) (node (lf 53330676293661) (lf 99740291179273090748661770) (lf 9150634525732254580904) (lf 3441021)) (node (lf 15772016811) (lf 123709085573265) (lf 1666395641519816786) (lf 15435874334))) (node (node (node (lf 43431850270727) (lf 15369683030) (lf 43431850270727) (lf 43431850270727)) (lf 3691307031) (lf 9150593986187843240136) (lf 3522833)) (node (lf 84628054144109948558278664) (lf 696397) (lf 1859683) (lf 3440993)) (node (lf 1466531) (lf 5167996941) (lf 8781713157805590528170) (lf 128652524994576)) (node (lf 1433647) (lf 47834460741651) (lf 68727329415253) (lf 15436374118)))) (node (node (node (node (lf 4764917767) (lf 131953073193006) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 14564368595) (lf 1693419988130267192)) (node (node (lf 26940249612303) (lf 15705350250) (lf 26940249612303) (lf 26940249612303)) (lf 106115288719541) (lf 53332555816989) (lf 3326251)) (node (lf 10477894764999764770828) (lf 127007083520135) (lf 1612345298024710182) (lf 3285391)) (node (lf 127005875314855) (lf 131405666967755) (lf 9298226494919463764140) (lf 16912449560))) (node (node (node (lf 109960827576454) (lf 136351656640566) (lf 109960827576454) (lf 109960827576454)) (lf 106114751733905) (lf 122609976631495) (lf 208915598835804)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 1581213) (lf 139103322218701) (lf 3375433)) (node (lf 53328528793629) (lf 14564335817) (lf 62129453998121) (lf 3375481)) (node (lf 12416589993) (lf 62128917192783) (lf 1657386792527724592) (lf 286750))) (node (node (node (lf 13624369291) (lf 15704342595) (lf 13624369291) (lf 13624369291)) (lf 11363716797751741530132) (lf 53332287332377) (lf 3350935)) (node (lf 118209782145171) (lf 385055) (lf 123710025212113) (lf 3473751)) (node (lf 53330676293649) (lf 120410282221707) (lf 1630362445917470762) (lf 3383707)) (node (lf 1417261) (lf 132505178579089) (lf 134706483716307) (lf 16643981342))) (node (node (node (lf 43432789794827) (lf 15369715802) (lf 43432789794827) (lf 43432789794827)) (lf 100617327796375) (lf 1794139) (lf 3277083)) (node (lf 17044376608787) (lf 1745101) (lf 1053968771944571042) (lf 3162467)) (node (lf 1417379) (lf 14027432139) (lf 1941613) (lf 138548129792016)) (node (lf 97318524510375) (lf 102158438020455122562727954) (lf 112434528969722038816768052) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 100067235512366) (lf 1138823) (lf 1138823)) (lf 131403384938639) (lf 133605361377491) (lf 139104664576213)) (node (node (lf 96216999387271) (lf 136354072559706) (lf 96216999387271) (lf 96216999387271)) (lf 101167352037526) (lf 1558296054712582170) (lf 3440927)) (node (lf 50029859659795) (lf 47834058006599) (lf 893029) (lf 3424615)) (node (lf 1482925) (lf 15906611405) (lf 68726792478765) (lf 12214255640))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 16443482325) (lf 136905641107641)) (node (node (lf 82209907356971112272592904) (lf 16913309820) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 136902151184565) (lf 68725987057693) (lf 3350935)) (node (lf 14832345229) (lf 963883583378350214) (lf 1071984270166999206) (lf 3482023)) (node (lf 127005875298439) (lf 122609439695047) (lf 16175194287) (lf 105563585773596))) (node (node (node (lf 5033271307) (lf 119859653066816) (lf 5033271307) (lf 5033271307)) (lf 1466419) (lf 999917878962176150) (lf 16980549853)) (node (lf 15944596496403) (lf 2072749) (lf 15101321423) (lf 3342667)) (node (lf 53328528793617) (lf 50033081294923) (lf 136904835915977) (lf 3506553)) (node (lf 10994466657705893576714) (lf 62128917192777) (lf 132507057660081) (lf 548894))) (node (node (node (lf 42333143965709) (lf 126457662455886) (lf 42333143965709) (lf 42333143965709)) (lf 16443187381) (lf 123709622509781) (lf 3383707)) (node (lf 117659959222406) (lf 12953526433) (lf 123709890896033) (lf 3440987)) (node (lf 123156108116112) (lf 129207314768011) (lf 130307900334283) (lf 100065222246416)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 134156727894194) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 117659421818926) (lf 1335435) (lf 1335435)) (lf 1071953480082833550) (lf 1089988771796639890) (lf 136905641074869)) (node (node (lf 927820697673220230) (lf 128657893703776) (lf 927820697673220230) (lf 927820697673220230)) (lf 66524816023607) (lf 999920078253867210) (lf 3195173)) (node (lf 10537361547) (lf 47834057990151) (lf 1941733) (lf 3309929)) (node (lf 1368103) (lf 1695823) (lf 132507057873101) (lf 14630469656))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 1540279456911376406) (lf 136905573990584)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466539) (lf 123709890977997) (lf 3178821)) (node (lf 2080595983) (lf 7047028807) (lf 1908841) (lf 3391859)) (node (lf 1384489) (lf 8781650092566125297806) (lf 16040911055) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 12282388627) (lf 1777753) (lf 1949918)) (node (lf 17044108140563) (lf 16980123821) (lf 1008928926708973774) (lf 3457359)) (node (lf 53328528777241) (lf 50033081278475) (lf 136904835670185) (lf 3375485)) (node (lf 15772000427) (lf 132505178595533) (lf 1085498367650955440) (lf 15033171998))) (node (node (node (lf 17043571204107) (lf 136353267253326) (lf 17043571204107) (lf 17043571204107)) (lf 3825655847) (lf 136903762043081) (lf 3211535)) (node (lf 48932092846101) (lf 614467) (lf 1013431976714698912) (lf 3318163)) (node (lf 811043) (lf 1679437) (lf 131407411962027) (lf 123154966773776)) (node (lf 15906250925) (lf 1728595) (lf 68727597867123) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 5704933397) (lf 2039929)) (node (node (lf 26939175854093) (lf 138553498501216) (lf 26939175854093) (lf 26939175854093)) (lf 66524279119897) (lf 999919527894007962) (lf 3309863)) (node (lf 981870491076804746) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3457387)) (node (lf 96218610196615) (lf 1504246261309030414) (lf 130307900154029) (lf 16107044888))) (node (node (node (lf 22541666230281) (lf 128655075131446) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 119311441748119) (lf 68727329366109)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 11946770586) (lf 139103053766861) (lf 3342661)) (node (lf 18144022470681) (lf 14564270279) (lf 66527500755017) (lf 3539315)) (node (lf 12416524455) (lf 62127843434573) (lf 62129722695729) (lf 133051376877596))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 8929043885775664726162) (lf 53332287348761) (lf 3260675)) (node (lf 47830836371475) (lf 532511) (lf 1585320401323032608) (lf 3359063)) (node (lf 35736342700049) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 3473789)) (node (lf 129204361715851) (lf 132505178595473) (lf 1666395641519816754) (lf 15704342558))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 101717107957927) (lf 1008925627905638600) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 63229100089443) (lf 3473761)) (node (lf 1859747) (lf 6241787981) (lf 1071986469458493610) (lf 131951059927056)) (node (lf 3288719399) (lf 63228026216531) (lf 68727329415221) (lf 15704342563)))) (node (node (node (node (lf 4765048839) (lf 133052584837166) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 14832804051) (lf 1693419988130136120)) (node (node (lf 26939175837705) (lf 16108003440) (lf 26939175837705) (lf 26939175837705)) (lf 136901614297269) (lf 68725718605901) (lf 3522861)) (node (lf 10478164982626875818004) (lf 127008023109831) (lf 128108608643239) (lf 3375473)) (node (lf 127004935774343) (lf 114912858300559) (lf 9298240007367613317292) (lf 10469228572))) (node (node (node (lf 109962438189190) (lf 138550679928886) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607913) (lf 122609976631447) (lf 208915598770268)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 2072769) (lf 123709890863261) (lf 3457353)) (node (lf 18144022437905) (lf 15638077641) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 15637815465) (lf 53331750412305) (lf 1657386792259289136) (lf 1335326))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 66526426865689) (lf 3449251)) (node (lf 118209782145159) (lf 1581121) (lf 123710025179297) (lf 3490135)) (node (lf 106113677893777) (lf 129206375243915) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 3288703019) (lf 132506252353737) (lf 134706483716275) (lf 16912449566))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 828762948696850582) (lf 51133398278219) (lf 3391773)) (node (lf 17044376608779) (lf 1876173) (lf 1089997568963535010) (lf 3309923)) (node (lf 1482915) (lf 14832738507) (lf 68727060930667) (lf 10469212184)) (node (lf 97318524510351) (lf 120410953392339) (lf 112434676543674628493180980) (lf 16241680498))))) (node (node (node (node (node (lf 1204359) (lf 105564793733166) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 133605092909203) (lf 139104664576181)) (node (node (lf 113811198713999) (lf 138553095848026) (lf 113811198713999) (lf 113811198713999)) (lf 100617260679318) (lf 1558295504352788506) (lf 3473695)) (node (lf 10404098780955983101962) (lf 56630151028807) (lf 958565) (lf 3457383)) (node (lf 1876141) (lf 14832738445) (lf 68727060930637) (lf 12885426200))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 1761367) (lf 136904835801273)) (node (node (lf 82209907429036952849072140) (lf 128658296356966) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 136902151184553) (lf 68725718556701) (lf 3473729)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3506545)) (node (lf 6715398561535624495238) (lf 131405532717255) (lf 16040943847) (lf 113260167282716))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 12282405043) (lf 972895731106496662) (lf 16980484317)) (node (lf 29139004497941) (lf 2072733) (lf 14967070935) (lf 3359055)) (node (lf 53330676293663) (lf 58829174317131) (lf 136904835915945) (lf 3539321)) (node (lf 11745468587) (lf 62127843385361) (lf 1085498367919587536) (lf 13825064990))) (node (node (node (lf 9887797121270329483274) (lf 128656685744206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 2007221) (lf 136903762043093) (lf 3408135)) (node (lf 48929945346069) (lf 12953460897) (lf 123709622460577) (lf 3473755)) (node (lf 123158188531868) (lf 981897982156300426) (lf 130307900334251) (lf 105562780467216)) (node (lf 1417387) (lf 8855378520966094717072) (lf 134156727763122) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (lf 1071952929991475342) (lf 1089990970819895442) (lf 9298276040563618513076)) (node (node (lf 927837190414786698) (lf 131956428636256) (lf 927837190414786698) (lf 927837190414786698)) (lf 31339772715033) (lf 999920078253867162) (lf 3227941)) (node (lf 14698127515) (lf 56630151012359) (lf 2007269) (lf 3359083)) (node (lf 30239321546759) (lf 44535523139655) (lf 132507057873069) (lf 15033171992))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 1540278906820018198) (lf 136904768684216)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466523) (lf 139103322218715) (lf 3195205)) (node (lf 2080563215) (lf 7047159881) (lf 66528037642343) (lf 3424627)) (node (lf 3825606697) (lf 8781650092566125265038) (lf 16040911023) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 128655746220096) (lf 9597722763) (lf 9597722763)) (lf 16308953267) (lf 53332287348821) (lf 3162371)) (node (lf 47830836387863) (lf 1135012671294636188) (lf 1843297) (lf 3490127)) (node (lf 35736342732817) (lf 58829174300683) (lf 9150666052579048063176) (lf 3391869)) (node (lf 129204227498123) (lf 123709085573321) (lf 1085497268139327664) (lf 827422))) (node (node (node (lf 43431850270731) (lf 138552290541646) (lf 43431850270731) (lf 43431850270731)) (lf 3825655831) (lf 136904298930389) (lf 3375377)) (node (lf 48932092846089) (lf 680003) (lf 1013431976446263456) (lf 3375457)) (node (lf 1368227) (lf 5436448843) (lf 1071986469458690250) (lf 15369109520)) (node (lf 1417357) (lf 50033618231379) (lf 66528306159701) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 62126769446957) (lf 6241853525) (lf 66528306077785)) (node (node (lf 44531361898509) (lf 15436914790) (lf 44531361898509) (lf 44531361898509)) (lf 66524816023577) (lf 1810525) (lf 3162411)) (node (lf 1286173) (lf 127007486189767) (lf 1612345848116297766) (lf 3506539)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 132507057627309) (lf 16241279000))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 122610110881943) (lf 1711436585663037532)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 1581237) (lf 139103322218709) (lf 3162439)) (node (lf 18144022470673) (lf 15638012103) (lf 66528037642313) (lf 3309941)) (node (lf 11342766217) (lf 62127843434569) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 66526426882121) (lf 3293443)) (node (lf 47830836371463) (lf 450607) (lf 1585320401054597152) (lf 3408215)) (node (lf 53328528744465) (lf 129206509478091) (lf 1925227) (lf 3506557)) (node (lf 15771984011) (lf 132506252353741) (lf 1666395641519685682) (lf 16107044894))) (node (node (node (lf 43432789811215) (lf 123159932829786) (lf 43432789811215) (lf 43432789811215)) (lf 101717107957911) (lf 1117012018962530504) (lf 3522841)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 3154468903) (lf 50033618214931) (lf 68727597867093) (lf 15704809578)))) (node (node (node (node (lf 79187223900077411688054791) (lf 136351119769646) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446929) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 44531361882121) (lf 16242221170) (lf 44531361882121) (lf 44531361882121)) (lf 106115288719529) (lf 68725718605853) (lf 3211569)) (node (lf 10478164982626875817996) (lf 118211393151111) (lf 131407277777063) (lf 3408241)) (node (lf 100617059360903) (lf 131405666967751) (lf 16175194347) (lf 10940022812))) (node (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 118211661586583) (lf 1711436585663037532)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 1482909) (lf 9298154428528259072156) (lf 3162443)) (node (lf 35736342749209) (lf 15638143177) (lf 136905372803303) (lf 3424633)) (node (lf 15637881001) (lf 62127843434513) (lf 132507192107217) (lf 11677319198))) (node (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482931) (lf 53332287234073) (lf 3482023)) (node (lf 100065692762246) (lf 4362477601) (lf 123710025113761) (lf 3539287)) (node (lf 123705863938193) (lf 129207314800843) (lf 1630361895557480490) (lf 9663922192)) (node (lf 3020251149) (lf 123709085524113) (lf 134706483585203) (lf 11677319203))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 101167352135846) (lf 50033349713947) (lf 3490077)) (node (lf 50029859676187) (lf 1876181) (lf 1089999767986790562) (lf 3342691)) (node (lf 1417385) (lf 15906480331) (lf 62129722712141) (lf 245784)) (node (lf 131403519221903) (lf 133605092925651) (lf 139104933028083) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231610a821f100d 0x23143b182130ecd 0x231e1dd83908427 0xeb2464c33b0601) (w 0x16f2465c3b10666 0x1d6c38042138426 0x223c2308794919b 0xb543ed48cf9176)) (q (w 0x1aa633186a891a3 0x234e38287410d09 0x1c8246ac7410e7d 0x236639f88d78e82) (w 0x201246dc4f90a45 0x1bca46ec2d305a2 0x238639f88df8e82 0x14bc30c48e389ae))) (q (q (w 0x239e3ad873a91cb 0x1cea474c75b0ddd 0x239428a88eb919a 0x197c38348ed8a5e) (w 0x1e2e230878a91df 0x1552478c35f0919 0x941d748f38372 0x23de1bd88c891eb)) (q (w 0x1a2247cc75b0e39 0x1be433846638cc6 0x1a260e9820e8ce3 0xeba47dc4590f1d) (w 0x74c3df48fd8606 0x24060c6828691ff 0x240e1e4815709ad 0x241641182d90f85)))) (q (q (q (w 0x1db2109c52f0425 0x420a1c1470286 0x184a3b6c17304a6 0x23e4380490784ca) (w 0x16e2485c5b71213 0x15f4297861f11b2 0x82c02b8574921b 0x211c2578856921f)) (q (w 0x106c47b4911908a 0x124424784eb09da 0x68429248f78982 0xb1c15d88569227) (w 0x1d3c3a886f0922b 0x1d3248cc4d5122f 0x1be437b491b8cca 0x247e39286cc923b))) (q (q (w 0x1b3a490c23d05d1 0x43400849238df2 0x1d6c37049258216 0x42494c6ef124f) (w 0x249c3a647ef8fde 0x24b640180109257 0x423f4c7e90021 0x196c35a47f18fe2)) (q (w 0xeaa497c69305ea 0x12dc1804931863a 0x68410449338976 0x21042d88806926b) (w 0x24e61e58300926f 0x1a1449dc7410db1 0x1b5249fc42d127b 0x250e39d89418eb6))))) (q (q (q (q (w 0x251e30e8945885a 0x1b2a4a4c7e50021 0xe54216894b9276 0x253e25a8300929b) (w 0x1d3a4a8c9410ddd 0x6e40c549538ea2 0x198437b84d492ab 0xadc114818a8cc3)) (q (w 0x7ac41887e5100a 0x2084111818a8fcb 0x4c24abc8a51006 0x8a4410493f927e) (w 0x1fb40c5495792ae 0x1ab417a47ed90e6 0x2294401818a90e7 0x256616c87be9007))) (q (q (w 0xb5c3e0495b900a 0x257e4ad895d85b6 0x196e0bb865b0d25 0x1a4e0e88089041d) (w 0x1f024b0c6d50859 0x130c32642d185a2 0x143c301895492c7 0x25560b7862d0c5e)) (q (w 0x8224b2c50f0bc9 0xb5c403496783a6 0x25ae0e9857492d3 0x19324b6c93b0859) (w 0x245c26c496f8b62 0x25c648d86c689b3 0x19324b9c4f90ae1 0x1d6c3634975898a)))) (q (q (q (w 0xe544bcc6ef12ef 0x25f63a886e292f7 0x247c343497f8dae 0x146447786da9303) (w 0x1d043654983885a 0x261e4a58394930b 0x26263e4894d0f8d 0x262e0d085af0a51)) (q (w 0x424c6c1a1041d 0x214a4c7c5b10d26 0xb4c3df499187ea 0xb6c40349938f86) (w 0x14624c9c99305aa 0x1f8400849958a5e 0x210c4a68840932f 0x1fae3f580109333))) (q (q (w 0x266e3ec84f50fa9 0x26763d580ff10ed 0x267e04481d10415 0x17324d0c16f0355) (w 0xcf42a949a38372 0x8324d2c5cb0b92 0x18aa4d3c1930452 0x17324d4c50b0a1e)) (q (w 0x1c8a4d5c33b067e 0x114c40f49ad8cbe 0x127c43b49af901a 0x15d243bc7ab112a) (w 0x16724d8c1e703e2 0x1c3a4d9c50d0706 0x26d639d870f8eb6 0xdaa397c7410e5d)))))) (q (q (q (q (q (w 0x1d6c39549b786f6 0x12541be83689373 0x6d40d449bb891e 0x26f64dc871c8353) (w 0x18ec48dc91b0e55 0x270639d861e937f 0x1cfc31d865d0ea5 0x270e286859a8cbb)) (q (w 0x7624e2c9530e79 0x193a4e3c2b503ce 0xc34589c98e92 0x17b43ed49cb82ee) (w 0x273e3a8872c939b 0x27462ea89b90e75 0x1cb639687510e05 0xa4e6c9cd0fb9))) (q (q (w 0x1c7a327c6510c9e 0x274e31e865192a6 0x201a4eac5eb0c71 0x18ea146c805051a) (w 0x142427e49d78bda 0x16c2bc44fd82ea 0x15c2bc49d980b2 0x23e436349db80aa)) (q (w 0x1c8c32f86a691f3 0x12ce259894e8cbf 0x123a353c4610efd 0x1c9438a494f8222) (w 0x79c0f5820a93bb 0x27860d9820a93bf 0x1032388c7510e21 0x1d2435f49e3883e)))) (q (q (q (w 0x27961e884e88d7f 0xad44e3c171138d 0x27a62e6885093cf 0xad24f5c57d0c79) (w 0x250438e49ed8386 0x27c619a832693df 0x12524f9c44b088a 0x15f42dd49f5880a)) (q (w 0x27e63a0870493ef 0x27ee2d6831d0761 0x1232498c5ad1261 0xbc22549fd895a) (w 0x239c36349ff8056 0x28061be848e91cf 0x171c2e581bd0aa5 0x108c1a083009407))) (q (q (w 0x11942348300940b 0xa44142882288d3 0x168c3264a078512 0x282e23883009413) (w 0x174a506c17f0555 0x13f2395c6650e56 0x145a507c5770b4e 0x9943084a1191d6)) (q (w 0x1872509c6290c5e 0x26fc2eb4a1588b2 0x285e3168854937f 0x18a431681bf0aa1) (w 0x286e0de862e9433 0x26ca1e7c3cf1271 0x6d44d0493983e2 0x287e1438a1d8502))))) (q (q (q (q (w 0x110a3c0c7810021 0xba2510c4ef073e 0x6141218a2384c6 0x1d3431e4a258302) (w 0x272435646658cca 0xcc4e4c2f50006 0x3dc06480c5006e 0x13ea513c14901ea)) (q (w 0x184a514c5af0b56 0x28b63228a2b84ce 0x42517c1bb0315 0xf74180417982f2) (w 0x28ce12782869463 0x28d6277838109d5 0x28de17b82fb08ee 0xc0421185990c91))) (q (q (w 0x28ee12782b49473 0x60414d81ab04fd 0x24be4978176947b 0x13aa51fc1eb05d1) (w 0x192219dc4ed0676 0xf5c2df83010846 0x290e2ff86489483 0xc9227dc50909f5)) (q (w 0xf2426b4a45866a 0x292637c8726948f 0x98c0e681b50315 0x93c15a8281050e) (w 0x293621285e29497 0x293e2d4835f0755 0x294631481bf0c59 0x424b9c5a712e5)))) (q (q (q (w 0x1252529c0db01ba 0x93c2f44a019402 0x295e3a8868294ab 0x29660b183d909d9) (w 0xd601a829901ed 0x296e1a2834d1391 0xda252ec4f90bc5 0x297e247848d00b6)) (q (w 0x192413181f10315 0xf9a530c62d14a2 0xbe427484eb02be 0xe142cd4a6385f6) (w 0x199633286e08b37 0x1562532c23d0b91 0xce401e4a678afa 0x14fc2e6403d8046))) (q (q (w 0x254426b4a698c96 0x180c5174a6b885a 0x28be314862f1426 0x2722371ca570dc5) (w 0x10a406a8a5787de 0xfdc52b4a6d885a 0x1454299819094af 0x4ac2414a6f8a36)) (q (w 0x29bc38387250dce 0x195c20b86ed0d2a 0x295c536800314b6 0xd141a6830b01ae) (w 0xd162378a0a81af 0x121220bc3d71461 0x166a505c34b01fe 0x28c62e685c703da))))))) (q (q (q (q (q (q (w 0x1c5638a87250dcd 0x14bc23088e30c3d 0x29b624c848491c7 0x27862d889e1041d) (w 0x29be02d80530759 0x29c6241892909a5 0x1792524ca490ded 0x190c2ce4a73849e)) (q (w 0x69c0bf81b30b9a 0x164c3094a758c96 0x9d40c5862f14ef 0x17a41308a750336) (w 0xccc20585250bc6 0xc9452282f9066e 0x29d627c864b0ae2 0x62c53cc58f0aa9))) (q (q (w 0x29e253dc6090c02 0x92413a818b0c5a 0x29ec2f185e50836 0x292a53cc1b90602) (w 0x20543f0840b087a 0x98453b818a94fb 0x151453e85e30bd2 0x6e40d38a7905f2)) (q (w 0x20543f085230a56 0x264a53bc4f90c96 0x29f63d08a798576 0x1b845368a7f81fe) (w 0x126431b874d0eb6 0xc042f586051042 0xc643df85e31022 0x29dc53a843b0986)))) (q (q (q (w 0xd7402d857b101e 0x15c41a1836306ca 0x192c40a87e10af2 0x1e0a536c00b09f2) (w 0x25e41c84a758282 0x163c0c54a7789ae 0x294450c825d1503 0xa9c0c54a838c5a)) (q (w 0x237c2694a85900e 0x2a0c2f348df8db2 0x1efa541c60108ce 0x29745414a878282) (w 0x75c51d4a5d8c02 0x1492544c95b1507 0x93c2f34a8b8a86 0x2a3e23084d2951b))) (q (q (w 0x1d5c37c87830dee 0x17ac30288210c76 0x93c3d085e70936 0x131c40787e1124a) (w 0x1e0a548c4c31022 0x207c5448a91150e 0x1f84261881114ba 0x1e0a52ec95b102a)) (q (w 0x13dc28a4a8782ae 0x3841404a918dfa 0xb3c0c5829f1527 0x179c30486051362) (w 0x1f843258925049e 0x2974544800b102a 0x16c5444a5d92b6 0x159c15a4a5d94ba))))) (q (q (q (q (w 0x17a2544c76d0bd2 0x2e450f4a958eda 0x256440282511512 0x29740088a9509f2) (w 0xb1c3d04a5d8fc2 0x2a2624c849b1042 0x20124b0c75b12c1 0x1efc1278a9585b2)) (q (w 0x2a66546895a952f 0x29e408a4a9b8c02 0x29541278567056a 0x134a2b3c007000a) (w 0x1d3c3a886f114ea 0x181441084990c6e 0x159c54a4a9d8bd6 0x1e0a54fc4c90f7e))) (q (q (w 0x159c52e4aa188c2 0x159e3df8a95098e 0x66430489b10315 0x2a8e1278a330bce) (w 0x1e0a35ac6b505e9 0x1d3431c40e981d2 0x208436a875b154b 0x32c2f58605085a)) (q (w 0x1f841278aa30bce 0x1e0a551c57b102a 0x2a545518aa788b2 0x159c406830b0f7e) (w 0x2a6c40f8a9f1016 0x159e40b8a5d0c96 0x1efc40889af1539 0x203c1b384cb098a)))) (q (q (q (w 0x1e8254ec60105f6 0x2a8e2528a9f8576 0x1d3430e863f051a 0x10b436a875b0e76) (w 0x26bc52a880501b2 0x204440587bf0616 0x131c26084c9101a 0x181440f8821153a)) (q (w 0x15942f185eb0c02 0x142bd88170ace 0x67454540d994ba 0x14922b3c18b0b3a) (w 0x29ec291863f805e 0x1824302856702fe 0x36417d84f90bc6 0x20543f0864b14ba))) (q (q (w 0x29762d4864c81b3 0x29ee5288a811431 0x14bc28a88eb0c3d 0x2a0640b881b11d7) (w 0x18a2485c90b0a29 0x15843264a9d8b86 0x1e0a555c5e31553 0xeec4854aad88aa)) (q (w 0x1be436e4aaf8a5e 0x2ace0eb876c9563 0x193255ac49f0f41 0x23642db4ab78ac6) (w 0x205c40d852f11ca 0x237415e880691b3 0x2aee09d87be9573 0x3fc3df4abd8f42)))))) (q (q (q (q (q (w 0x110c0168444957f 0x2b0e1d983aa9583 0x17a2562c5dd14a9 0x3645628aa99552) (w 0x202a06cc0d91556 0xa41d54aab8616 0x3644ad4ac5875a 0x2b1e556880c81b3)) (q (w 0x2b2621687250db5 0x2b2e2db8a4909a1 0x2b3639f87410dc9 0x1bdc37c87570c79) (w 0x231c47c85b6959f 0x11343174ad18776 0xeec2db84d10a5a 0x193415385a91016))) (q (q (w 0x110a569c8dd100e 0x1d8a56acac1064e 0x26c0998211015e 0x2b14194409b80d6) (w 0xb414240af8756 0x294c5378a8295af 0xa8c3174ad98fc2 0x97446e8a8495b7)) (q (w 0x1134565852d0c56 0x206c40a87e11432 0x11342968aca950b 0x2b7650c82a30c56) (w 0x4ec4aa844d09a5 0xaec14f87a104fe 0x201415b818b0c26 0x1f843df82d91326)))) (q (q (q (w 0x1d3c3a886f1102a 0x2a5c2f385eb0c6e 0x20842ca857b0932 0x205406c83010b22) (w 0x2b862358a1895bf 0x2682571c46b09d1 0x9fc1408ae58056 0x2aa654b8aa895cf)) (q (w 0x1c1a574c24f1009 0x32c28d844d1592 0x9fc140818d12aa 0x2b26301818b0546) (w 0x9fc140818115c9 0x201456489070c26 0x179c2f484f305b2 0x1efc406830b152e))) (q (q (w 0x2aa426284c31016 0x16543f08adf1022 0x36418088170b22 0xacc2bc4aa9902a) (w 0x11d450c4adf8bd2 0x2a52575c8150bba 0x207c57585e71592 0xc2c56f84f3155e)) (q (w 0x2034408880b0f7e 0x192c26384c10992 0x2aa4407848d0926 0xe141bf857b0fc2) (w 0x163440b881b0b2a 0x2aa640a80d90602 0x13a256fc3bb1595 0xbc5594aeb88ee))))) (q (q (q (q (w 0x151c2918aed8a4a 0x15e4130818b0c26 0x13e42d385e30bd2 0xdfc2c885951552) (w 0x20543f080d90602 0x2a162ef8a8481b3 0x1d44378871f15a5 0x180c31b818b0e9e)) (q (w 0x2aa640a87e10bd6 0x19342b08a850bc9 0x297440583bb1552 0x2a1640d80d90af6) (w 0x177c1248add0315 0x1bc422684d09553 0xa8c3a8827f12aa 0x180c31b818b0e9e))) (q (q (w 0xeec55485e50bd6 0x1f842b085a91016 0x206c06c857b102a 0x445378a4a9553) (w 0x2b140578ad9080e 0x1352537c8150fc2 0x2aa43264ad39252 0x16544108499150a)) (q (w 0x107c50c4a858b22 0x2a14180841b1553 0x2b2a542c0d9102a 0x2b6640583bb1542) (w 0x2b7624c881f0b52 0x201456e8a6f15b1 0xe0c410849912b2 0x14bc06c857b0b22)))) (q (q (q (w 0x206c4088a85103e 0x27bc2144a6f902e 0x27be1dd830b0b6e 0x187c21580e909ad) (w 0x1c943a186db0dea 0x2bc1d985b70e46 0x26bc4f7880b0b52 0x29bc18083ff101a)) (q (w 0x206c542881f0a5e 0x3641f6857b102a 0x1932074c811102e 0x2adc07489ef8b3e) (w 0x16ec04d839481d3 0x1bbc38e86cb09ae 0x1b5436c875b0e82 0x2ab404dc3bb0852))) (q (q (w 0x2a16405830b14df 0x3641f6857b0b52 0x29ba55bc81b102e 0x2bc405830b07da) (w 0xdfc1c18389156e 0xc042c6881b1022 0x101440688150802 0x205c06c80e9101e)) (q (w 0x16a405740e98af6 0xe141c184e894df 0xffc2358ab78602 0x27564ea85e495b3) (w 0x1d6c3a6895b049e 0x13a422684290daa 0x16441c283831042 0x158440683ed0af6)))))))) (q (q (q (q (q (q (q (w 0xc041a28aa895bb 0x16a45558adc9553 0x2b64554864d101a 0x205c40a80d901d2) (w 0x107454e84e89557 0x16341808345083e 0x3a406c88151556 0x28ae40a8a2a953b)) (q (w 0x28ac555ca970bc9 0x16442b08a2b85f6 0x1bec3a486ac8ac3 0xedc2fb84f705ea) (w 0x1c242db88e50a2a 0x1d6c37c871d0e76 0x14bc21486d50dba 0x158432646ad8616))) (q (q (w 0x58c4c94561953a 0x13ac54ec3e70df7 0x16a456ec4e915b3 0xc0420d841d0c9a) (w 0x3a406c88150ac2 0x1586553842881d3 0x120a074c9ef01d1 0x1b84094c4d50252)) (q (w 0x1d343a8875b0de2 0x1bd40944aef8e9e 0x16dc39187250dce 0x17ac50c881f0a5e) (w 0x208424c8aef0c6e 0x203c18083bb0b22 0xffc21887bf1016 0x15ec40a84cb098e)))) (q (q (q (w 0x3a440b80d907da 0x292c40241299036 0x1efc40a87e105b2 0x4ec09387a09497) (w 0x30452541278266 0x1324577c40b017a 0xbec09480e901b2 0x15ec1c18389150a)) (q (w 0x206c40b80d907da 0x1672094c129101a 0x20543198a8583e2 0x2bce15e899295e3) (w 0x4a45788af59042 0x2bc629785148253 0x130406c82fb15dd 0x3a409488110986))) (q (q (w 0x1b6446b85b695ef 0xc2c3568429076a 0x1f7c4048aa70a5e 0x202c2bd85571026) (w 0x206c261880d098a 0x1b660dd82848d5b 0x2aa440f86ad15e9 0xfb42e8881515ee)) (q (w 0x3a4094881101b2 0x98c53d4129902e 0x107c20d87e10c5a 0x2054094858d0602) (w 0x24ec21546ad81b2 0x4ac57bc6f311af 0x2be653a8a7109a6 0x126435689af0f7e))))) (q (q (q (q (w 0x2084200880f07da 0xc041ff880d0b16 0x36440a81290b1a 0x29ec15289928d5b) (w 0xa7c13f4a7b8c5a 0xadc0c6818b15f7 0x93c2f284f30a36 0x1b7437c87091326)) (q (w 0x1f8416c8429100a 0x207c55387bf102a 0x1314405830b14f6 0xfb43f086ad1022) (w 0x107c20d858f01d2 0x163418083ff101a 0x205c06c88150252 0x14940da862e81d3))) (q (q (w 0x16540c541298a8e 0x1ab620f86030602 0x169c27c81290c5a 0x202c2968ade94f7) (w 0x2b7e21d84cb0a46 0x151c57ec19b0a49 0x106c20e8a6095ff 0x29862c885ff0602)) (q (w 0x165418083ff158d 0x2b1e2f2825d0316 0xf2409980b10ec5 0x1d4437884d109a6) (w 0x2c0624c86370e9e 0xe142bc82b30921 0x13e4200830106fe 0x169c3264b038b4e)))) (q (q (q (w 0xbd2583c0e9160b 0x4a435646b18d62 0x113407485a709f2 0x2c263f0881501b2) (w 0x14940db81b31601 0xc042a383830712 0x15ec2f5841f0d5a 0x208407485a709f2)) (q (w 0x1f8440a80d914c2 0x102c17d8a849603 0x2c042f280c315be 0x3a42d384f90af6) (w 0x126423d8b071036 0x205406c8a611042 0x2b1c53d4a858fc2 0x2a142268b090252))) (q (q (w 0x36407485a709f2 0x1ab253dc7e1102a 0xc942f285230a8e 0x169c27c80070186) (w 0xd9c0028a6c950b 0xbec2ce81e90af2 0x13142618a850816 0x13e423d8a7b1022)) (q (w 0x36453080e90b4e 0x298658387e1102a 0x62c536c25f0bc9 0xc0c29185470d5a) (w 0x13e41f6857b0136 0x205406c80e90b4e 0x16541c48aad0fc2 0xc04408880b0706)))))) (q (q (q (q (q (w 0x100426084c9101a 0x2c1c530880f080a 0x1ab640d80d9102a 0x120c07c81270f7d) (w 0x1d6c37886e109a6 0x18dc3a7874d0ea2 0x20542f5861304d2 0x2aca093c8210932)) (q (w 0x2b2c29685230646 0x102c498880b0776 0xfb409385e50186 0x13e42d3857908f6) (w 0x18da093c8210932 0x49a134c5b70ca2 0xe141c183891542 0x2054180837f0b22))) (q (q (w 0x206c07480d90af6 0xc92093c6ad103e 0x1494017801106c6 0x7a42aa85790a46) (w 0x69a370c5a702fe 0x148c29282490642 0x2aca3a7c5550316 0x13e42918a618642)) (q (w 0x29842954a7b8b4e 0xc92530ca7b0372 0x29ee2918525005e 0xc842954a858a5a) (w 0x6761b18011033a 0x169c27c8a610af1 0x169c27c874f033a 0x1c9436d8428833b)))) (q (q (q (w 0x16dc29587230606 0x29ec29685550372 0x1b840ce880b0776 0x107c40689af0bca) (w 0x1f84093840307fe 0x3641f6857b102a 0x206c07485a709f2 0x23cc29541278d5a)) (q (w 0x2754410419d8a46 0xc0420585910186 0x13e406c857b102a 0x1672391c47b01d2) (w 0xbec20186e115e6 0x1b543ad874d0e46 0x10ec40689af0852 0x3641f687e1024e))) (q (q (w 0x169c356819d0606 0x49e40a80e909f2 0x4430c8ac51509 0x12442f280590bd6) (w 0xe1420484051606 0xc041bf85790706 0x1b8627c85a70802 0x1b84264809b1015)) (q (w 0xe2436a875b0e76 0x26bc18084290706 0x203c2028401101a 0xfb42bd87e1024e) (w 0xc0c40f881b01b2 0x13e42d386ad033a 0x2ada04dc81501d2 0x205421d83ff0866))))) (q (q (q (q (w 0xab42bc412781b2 0xbec20f83670bca 0xc9400280070816 0x11ec0938b07098a) (w 0x169c356819d01b2 0x204440a80e909f2 0x155431f41278136 0x184c02c81810022)) (q (w 0xe142f285790922 0xc04581837f0b22 0x203c20084090982 0x67404d8811024e) (w 0x36440a87e10d5a 0x26e07485a709f2 0x62a093c53f0c51 0x13e453d85430496))) (q (q (w 0x26bc57c463f8b4e 0x13143df88110932 0x1794093863f160a 0x106c20f880f101a) (w 0x2084180840107fe 0x26c2c5858f0b1a 0x3641f688150fc2 0x18a204dc0e909f2)) (q (w 0x2a5c2f440d9883e 0x112c12780de81d3 0x179c2f5863a8c7f 0x1bdc37c87570c7e) (w 0x2ae231fc49909a2 0x20842ff85e7049e 0x2b5422683270c7e 0x16a440d880b0776)))) (q (q (q (w 0x1ab606e8a328c7f 0x18fe31f89ff12b6 0xc9c22580db12b5 0x19342d4863f000e) (w 0x112c0898a528c7f 0x27fc35646e1864e 0x1f844ac88050dc2 0x18fc4078a0114ba)) (q (w 0x2b5231fc8150602 0x204423586ad94ba 0x10dc4aa463f8c7e 0xa84140827f0572) (w 0xb644028993049e 0x18fe31f86e18f7e 0x16a41e78357015d 0xd644fe40af8602))) (q (q (w 0x179c15c8ac88e47 0x264c52a824f09e6 0x14c43768a908e9f 0x540018a570cae) (w 0x10a4216834d07ee 0x1b1c36a88c7072a 0x1bbc37c875b0e12 0xeec18584d10dee)) (q (w 0x23ce0dc8550869b 0x29744058aad0699 0x174440987df1012 0x205c40d836d0aae) (w 0x1d3a4eac499101a 0x203440b89fd8fc2 0x29bc405830b102a 0x203c1ac848d0702))))))) (q (q (q (q (q (q (w 0x203440a830113aa 0x27564ad88170c7e 0x179a0afc15f0ec5 0x256a4ffc6030492) (w 0x2bc405830b13fa 0x203440a89d51022 0x202a057c8170c7e 0x29bc4078811069a)) (q (w 0xe0425984bb089a 0x290c50c849706fa 0x202405788210bfe 0x155c2e888130fbe) (w 0x2054180836d102e 0x26c40d863f101a 0x9fc23a8954815f 0x264c12781cd0542))) (q (q (w 0x1efc2ba82d9100a 0x205418084c506ae 0x13c2259c64b0136 0x57e1d983bf02be) (w 0x1efc16c874f1009 0x12cc25dc80b0616 0x18fc40688150fc2 0x1342057c0af102e)) (q (w 0xa02259c42d12a2 0x75c2f38a53120e 0x1acc17a463f849e 0x145437683070d67) (w 0x178c0bb84f30d22 0x17ac2fb85f9035e 0x1c9c472861f0b7a 0x1bdc37c87450e12)))) (q (q (q (w 0x14bc56584d10b12 0x984309474f8776 0x184a4eac5e30bd2 0x201412785e7056e) (w 0x20543df899305b2 0x2be57a80af0c66 0x2b524fec8e10c31 0x27bc0574a6188d6)) (q (w 0x171c2a4818a94df 0xdf41c0825f1362 0x167c2ff8a430bce 0x62c4ff8a949487) (w 0x171c2e5854903ca 0xd5c1e687bf0aea 0x26c18080af0b3e 0x1352542c7e1102a))) (q (q (w 0x1dc4bcc39312f2 0x1b863708a6e9523 0x178c40286230509 0x13cc0c680cb04e6) (w 0x1b5428a8519085a 0x1bbc37c875b0e12 0x2372139c52d0dee 0x8e4403818b13fe)) (q (w 0x13441de87630482 0x171c2e5854904e6 0x90618588150fc2 0x17240f28475145d) (w 0xdec268857504e6 0x12642cf82410766 0xc0452188211022 0xc2c3f088150136))))) (q (q (q (q (w 0x1b844068aad101a 0x205c4088a851016 0x97c2f34241815e 0x264c11b818b0c06) (w 0xf5c2e385cb0a92 0xc0404d87e10482 0x906057859f102a 0x1f84319863f1529)) (q (w 0x9ce57a87bf102a 0x641fb83ef14b5 0x146c1c884290a6a 0x1c2436386d50a2a) (w 0x1bdc37786f90eb6 0x2a2418584d10966 0x13cc139880d135e 0x202c2b785751022))) (q (q (w 0xecc1e6837b082e 0x2024120881f1406 0x205c04d88130fbe 0x2bc2cf88150602) (w 0x132425d880c8033 0x20543f0864d098e 0x25ec26b42418b3e 0x1d8c0a2807704e7)) (q (w 0xecc1ed84530616 0x2034408880b0f7e 0x131c26084c91406 0x203c120881f14de) (w 0xc04057859f0032 0x6640b809b102a 0x1252057c6f90dd1 0x2a6c00c42418226)))) (q (q (q (w 0x231c47388e4879b 0x33c4a2861887df 0x1efc185852f08b2 0x167c405881b0f06) (w 0x20341fbc64d0b52 0x205c1e6881f0d5a 0x12ee00c84230bd6 0x1d3c31fc5871595)) (q (w 0xeec297880f0932 0x167c2b5881b091a 0x193440987df1012 0x11944088a5d1016) (w 0x178c40b83cd103e 0x10843248821089a 0x15ae04d84bb0032 0x2a043c1829115d1))) (q (q (w 0x16a42cf880b0616 0x178c27985e7102e 0x15ac406864d089a 0x15ae25d83cd103e) (w 0x2a04216826f15d1 0x145438387250db6 0x2a9c40b881b0a5e 0x207c40b880d0616)) (q (w 0x167c2f184f30bce 0x16a456a85a91016 0x19342b584bb079a 0x15bc02e836684df) (w 0x2a9c47644bb8ae2 0x12643a9863a8ad7 0x205c578881a8d5b 0x1d3c1dd863e8d8f)))))) (q (q (q (q (q (w 0x18d4476463f8a5e 0x18d6185863f155e 0x1c02370c9850e09 0x29d428a84d711d2) (w 0x1c0640b85c90a5a 0x202c185856b1035 0x8dc0c5456b902e 0x264c2968a650b92)) (q (w 0x1b3c37c87090a2a 0xecc3b18077072a 0x13cc2b58a0307c6 0x202c25d87bf0616) (w 0x20543f084c1098a 0x15ae3258817103e 0xfbc27983430add 0x29da1f7c30b0c6a))) (q (q (w 0x192c2b7834314ea 0x8e40c546358f7e 0x18d42798701047e 0x280c1d983e50f7e) (w 0x202c18583ef1036 0x204c3f087df1012 0x26bc3258817102a 0x1814410856b1022)) (q (w 0x203454c85eb0c12 0x6417d881f04de 0x1ab211cc3cd0136 0x206c472873f0e82) (w 0x9fc146423f902e 0x7940c58a650366 0x1864144852d0b92 0x177437c87450c3a)))) (q (q (q (w 0x13442ba856f0dee 0x8fc50183b30732 0x8e4264880f0932 0x20842b58811135e) (w 0x2a642f586090c0a 0xbec40a87e1101a 0xf3440f826f0c96 0x18fa11cc09b0032)) (q (w 0x1f7c404881b1542 0x8fe24c88171026 0x1bdc37c87570c75 0x280c53a83b309aa) (w 0x18144108499047e 0x202c4078a990bd6 0x132c26388110f7e 0x9bc32582390986))) (q (q (w 0x205400c83cd103e 0x24cc32440198136 0x8fe18583908473 0x2792137c4c10c99) (w 0x13e4074428d898a 0xc7422140198032 0x106c20e8adc8733 0x642d4864b05f6)) (q (w 0x45415a43cd8b3e 0x12b45778407097a 0x15b440a83cd0602 0x145a1f2c0190bc2) (w 0x9fc38483ef831a 0x37c37482e50df2 0xad407c84831326 0x13bc224856b800a))))) (q (q (q (q (w 0xa7c14046358c96 0xae415b88050316 0x1f843df899305b2 0x1ab621a863f902a) (w 0xf9400283270c6a 0x12b44078aef080e 0x16a41f684970702 0x642b685e109e6)) (q (w 0x205c2cf881b0a5e 0xf9640a83cd0602 0x13ac15a81230229 0x10d42f0863e8247) (w 0xf9432581230032 0x15b41e68aef080e 0x1e82091c0190bc2 0x15ac24f82b5124a))) (q (q (w 0x13ac22480050fc2 0xc9c356852f0c96 0x2bbc2038123000a 0x13cc2d483ed101e) (w 0x8e4410856d0bc2 0x206c04d80190bb6 0x20541e688170b3e 0x1b6c2b0412387ca)) (q (w 0xc2c36387070e4a 0xfb40918405101a 0x13cc2d4880b102e 0x264a091c59f0032) (w 0xf364ac88050542 0x1c2428a852d0c56 0xc2c21486dd0df2 0x2864570844d101a)))) (q (q (q (w 0x13cc2ed8123103e 0x205c00c83ed102a 0x48e2cf85a91016 0x641f2c41f1555) (w 0x6d40d545618246 0x256c0d5c281050e 0x102c00380bd0186 0x158600c87e10ac2)) (q (w 0x28aa2b5c9430851 0x3e415a45db8c66 0x1cfc3a086e5090e 0x8e42f585df11ca) (w 0x207c22685db1042 0xdf41bd8ae309d2 0xfb404d85770686 0x167c40d864b102e))) (q (q (w 0xffc180880f0246 0x8e640a80190ac2 0x4545258a5312b5 0x12f420387e103ae) (w 0x15841ff83010472 0x1d8a2edc8150032 0x294c52545e182c6 0xb640b08805022a)) (q (w 0x75c3f087bf1326 0x18fe32584eb0c6b 0x62c0d58199050d 0x289430981e71572) (w 0x13b41d983d90426 0x207c32588150fc2 0x1c8431a88171036 0x207c472873f0e82))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2cf881b08d6 0x10d431f844d102e 0x176c54b85e50c7e 0xffc20383010472) (w 0x48c00c88150ac2 0x1dc4c3842e8357 0x1e0c3df80cf0427 0x13a41d983d90ec6)) (q (w 0xac13f4239895a 0x207c31285618502 0x1b543ad873b11ca 0x201411c844d0852) (w 0x17942f5830b12b2 0x124402c80110566 0xc041ac84ad0aee 0x10142008409101a))) (q (q (w 0x26c40a87e10356 0x192c40b801907da 0x167c40d85a91016 0x32c48041238246) (w 0x35406b84868357 0x10a421784570256 0x1c1c39286db0dce 0x206c554881f0d8e)) (q (w 0x205440987df1012 0xb6440b830b07da 0x10bc0d5851a81af 0x1c9437c86db0e12) (w 0x1d8a0d5c6cd0d9e 0xf8c1ca823980ee 0xa8431645db8766 0x6ac2ed8a030c6b)))) (q (q (q (w 0xc2c16c880501ae 0x131440587bf1326 0x2a5c2f284f30c9a 0x48c40b83ed0136) (w 0xc0420f841b101e 0x35e4068019102a 0x69a0d5c17509f5 0x143c30841a782de)) (q (w 0x13fe0ba84fe89f7 0x76212ac17304a9 0x143c30741d982e2 0x184628789068c1f) (w 0x1662309c50f0c25 0x142c2a745998a1a 0x154628585508a9f 0x16722aac50b0aa9))) (q (q (w 0x142c2a9459d8a1a 0x18fe26389f48aa7 0x6a2356c4cb1261 0x143c50241a982de) (w 0x1b3e0ba8a288d9b 0x264a36ac4251459 0x130c57146dd85ba 0x17f628385fc8dd3)) (q (w 0xd5218ac2eb0629 0xbb41a9435585da 0xd46176835086a7 0x17ea29ec5030a79) (w 0x5a40c845fb8a0e 0x64617783fa82d3 0xc4a0e2c16b0389 0xbac188431385d6))))) (q (q (q (q (w 0x5b60b684f68623 0x23c21fdc5b1133d 0xa5c50344f78992 0x5f60be8a3c8def) (w 0x263a380c4b914c5 0xbb452d47058f7a 0x13862708a408e0f 0x159a177c2ef14ad)) (q (w 0x195c00145678012 0x196632c80028caf 0xa329c6530005 0x199c00f40038caa) (w 0x19563458176803f 0x5da333c68d02ed 0x1a440bb468b8d1e 0x78e34e81e282ef))) (q (q (w 0x96a346c6a104b5 0x1abc17a425b8d46 0x1a3e35e833085eb 0x19f2198c6bb0661) (w 0x1d44346467d8ea2 0x1a3e392868e8d1b 0x19fa33ac6f90ce9 0x1aac339467f8df2)) (q (w 0x19de35586768ce7 0x78a340c6ab0d01 0x1aac12d41e38d56 0x1a463a486b684b7) (w 0x194a34bc7490d2d 0x1d2c33346538e96 0xbd63a582f48ccf 0x1ac2345c7390d15)))) (q (q (q (w 0x1c6c001469d8e72 0x19a637686688007 0x195a350c6ed0d85 0x1bb435946578dda) (w 0x19ae352866a8d47 0x196234dc6a50d35 0x5bc00846598d4a 0x5d60ba801082df)) (q (w 0x420b8c1710021 0x5ec008417382e6 0x1a963de801082f7 0x42355c7f30021) (w 0x1fe400846af8ffa 0x1ace3cf80108d63 0x4235bc7ff0021 0x1d8400846bb8fee))) (q (q (w 0x26004818a8023 0x62a006c00d0315 0xbc40b6400f801e 0x142427f416d8a02) (w 0xbc628486ce8317 0x138227fc50f0da9 0x14342b343dd87ba 0xffc20080d689c3)) (q (w 0x35e40a80190602 0x9bc32684c315dd 0x15ac472450185f6 0x35c09185008acf) (w 0x180c00740d78032 0x140658280d68247 0xa0413281e7001d 0x179429581b9034e)))))) (q (q (q (q (q (w 0x1c05e80c3064a 0x29ec1b382fb0816 0x140426184c50982 0x25cc2d3856f00ba) (w 0x26c00c80d709f2 0x2a9c46c40d7902a 0xecc40c881b0afa 0x8fe1a5823e8a03)) (q (w 0x6ac074456b9016 0xf9435ec0d701d3 0x205418080d70356 0x1b0e2be89d287cb) (w 0x15aa367c97d0d91 0x17322b5c3b307a2 0x270c0f6817f0aa6 0x127c0b087a08dab))) (q (q (w 0x1be606185e48ddb 0x1c6e06b81ab1555 0x1c96006800902e5 0x1be62f186f90815) (w 0x16ce1eb83cb0b65 0x287a39cc9c511c9 0x1e8239fc007017a 0x1d3431d4741957e)) (q (w 0x1d2e2418749924e 0x12f449988210e82 0x203c40a84e9092e 0x19342d983ed0bd6) (w 0x35c1f2871b0d7a 0x6d417282aa8e83 0x10d4140828704ca 0x13fc276895b08ee)))) (q (q (q (w 0x2c06089e68e9f 0x11ac3adc40b0ea3 0x19342d987410e9e 0x177c1f282fb01ae) (w 0x38235ec71b0d7a 0x1c6e13f82810056 0x13a44ad84770c4a 0x2a5c32685e50b66)) (q (w 0x12b417d80d70356 0x1af4204840507ca 0xc2c553856687cb 0x10aa2d9c81b1016) (w 0x3a235ec61d1286 0x2082074c0d707ca 0x252c1cb43e5857a 0x1d3e20e8a4c8e83))) (q (q (w 0x1d862f2841f0bd1 0x282c3d0479f952e 0x13144058497097a 0x1ef6260880f0f7e) (w 0x1d6e54b875b0bd1 0x130426181ab0f3e 0x1932074c0d701d2 0x1f86405879f8b5a)) (q (w 0x202a3f9c5a10c99 0x109454c47f78732 0xb3451c47f9883a 0x179c2118adc859b) (w 0xe3432685a1152e 0x3a440a83010ff2 0x17340f689c28ffb 0x1bb446245c78b8e))))) (q (q (q (q (w 0x1c743a685bb0c6e 0x3a43fe87e08ddb 0x19342d08a9c8ffb 0x106c27584e901d2) (w 0x205418087f90ffa 0x12123fec0e90f3e 0xc0c0ce47ff9256 0x121c24e82ee918b)) (q (w 0x1c5453342ef890a 0x1e8424ec4f31416 0xd2c24b84b90e9e 0x1ec09682ee8e2b) (w 0xe441c9830d060a 0xefc2f084f085df 0x248c05782ef0766 0x1d842798a670e2e))) (q (q (w 0x1f7c4098a971326 0x206c3df87150696 0x130c40688150602 0x130440784c51016) (w 0x178606b88190ffa 0x3e415d8ab50909 0x1c442af81c3056a 0x8e41c9471592fa)) (q (w 0x4c211cc3b307c6 0x32c3a7c0ff00ee 0x58c14387a10ec6 0x13c428e813302c2) (w 0x1a0c36482390b8e 0x1d8440284f30e2a 0x1efc54b899305b2 0x171e31988190696)))) (q (q (q (w 0x171a474c49f1415 0xc0407485e10ff2 0x1314405864b102a 0x35c3fe84c1101e) (w 0x108c54c45c795ea 0x205418085c70836 0x1efc24e875a8b8f 0x127640c834b08f6)) (q (w 0x247c1df80770725 0x282c0b186e70ec6 0x12f43d087bf1326 0x17861a58a35092e) (w 0x1b2424f897d1415 0x1dc0b083930f42 0xf643b187bf1326 0xd2c2f084e90766))) (q (q (w 0x16b42d0880b1036 0xb822f0ca350c9a 0x178440c465f8cbe 0x17862e380e901ae) (w 0xbbc474815f0f41 0x1b2438b80af0f7a 0x264c279871514ce 0x1f7c4098a970eb6)) (q (w 0x130c406847b05f6 0x1314405834b0f7e 0x35c2f085c71032 0x179c05e840a82bf) (w 0x14fc28e84ff050e 0x33c3a742ef9462 0x58c3c187a10ec6 0xbbc278813302c2))))))) (q (q (q (q (q (q (w 0x13cc40287150d06 0x2a5c3ad899305b2 0x18cc23d80e9102a 0x20641a587bf101a) (w 0x57c40d83d701ae 0x192c26184c51016 0x57e2e382fb0bc2 0x27742f284f314cd)) (q (w 0x282c23586e709fe 0xd2c3df8a97093a 0x1e8424b80d71032 0x57c2e382fb097a) (w 0x19342d6880b1036 0x23a454f42ef81d2 0xe4c364897d093b 0x29643b183bf00ee))) (q (q (w 0x12f61a587bf1326 0x12f227fc6130bcd 0x19342d6880b05de 0x206c2e380e91032) (w 0x2bc24e42ef81ae 0x13cc1a58a670e2e 0x1d6c40587bf1326 0xbec17784c3098a)) (q (w 0x206c40c847b0b8e 0x194431c42ef81ae 0x38225ec5bb093b 0xa04301800f0012) (w 0xa84315823d046e 0x201423b853f14d2 0x1efc54b899305b2 0x168440a864d0986)))) (q (q (q (w 0x244cb451d81d2 0x179a2f0c00d001e 0xf5c28e471587da 0x171c17d815f05de) (w 0x6f42f0415f95ea 0x116446b42ef83d6 0x32c09887830d0a 0x4dc03b81a51466)) (q (w 0x43c3df89970f42 0x256c40f80f90226 0x16b44058a590ec6 0x10241f684910c9a) (w 0x12b42468405101a 0x6944cb451d8982 0xa84127811304fe 0x123424884090a3a))) (q (q (w 0x12b44ad84c106f6 0x1d3e38885588d0b 0xe4c4ea86c909e6 0x147423b8343080a) (w 0x13a41df82fb102a 0x16b440587bf00ee 0x20842be8a590ec6 0x206c40c868515e6)) (q (w 0x1b74403864d0b42 0x3a426080d7095a 0x179409180e081af 0x9fc29081a50336) (w 0xa8437482b90502 0x19343428a9701ae 0x205436e880712b6 0x35e25684c101d2))))) (q (q (q (q (w 0x48e06d80dd132d 0x123a28ec323132d 0x28ea342c0f907da 0x203a3adc24f138e) (w 0x35e2e3815f01ae 0x15f42e9891b0c6d 0x16ca0afc5ed09ea 0x206432688170b52)) (q (w 0x205c2f683f502be 0x288432645b39036 0x125c2d9880d15aa 0x12dc410841d0842) (w 0x205418084ab101e 0x139426d80d7103a 0x171e32885b68b67 0x1b2a3dec9530c75))) (q (q (w 0x1ff62e987f98e5e 0x167c40c84f50ad6 0x2b5440683f50c9a 0xf4440b80d7103a) (w 0x1cc187839491af 0x2406367848091e3 0x17b420e842111ad 0x12dc41080d7103a)) (q (w 0x203c40f85b309b6 0x16ce40a83010956 0x20342cf856b1031 0xf4440b8ad50c9a) (w 0x120c56688e491af 0x1c0a483c3f508b2 0x1b1c31b892592a6 0x16a440c84f50afa)))) (q (q (q (w 0x2b5422183030c9a 0x1e0c07f8907101a 0x107421084970f7e 0x12ac40784b90f42) (w 0x208406b881d0bda 0x205c40a8301096e 0x15ec31b46c79036 0x206449384bb0e9a)) (q (w 0xfd407f815f0906 0x130c262880d0f7e 0x1e8424b86c70c96 0x17b4255880f0972) (w 0xc0425b8821103a 0x206c06b84fd102a 0x24ac24146c7902e 0xfd407f8637120f))) (q (q (w 0x280c40687bf0af6 0x17b440a864b0986 0x24c606b881d103e 0x24ce241897f0855) (w 0x25161fa8459019e 0x25144068a0915a9 0x10743df878301fe 0x1e8449880d7103a)) (q (w 0x203c25b88210972 0x207c36384970956 0x16cc40a83010842 0x1b1e36e88068b67) (w 0xd2c31b892b0901 0x16b440c880b0afa 0x252e32689318b4e 0xd2c31b89710721)))))) (q (q (q (q (q (w 0x2c1440c49598afa 0x110c405830312b2 0x252c1fa880d0732 0xecc410849712e3) (w 0x17b42d9881b09b6 0x12ac407881f1042 0xc0421084b7083a 0x136e06b881d102a)) (q (w 0xfd41df87f71019 0x58c4a589710ec6 0x20842f684ef0d8e 0x35c40e881f092e) (w 0x12ec40c46c79036 0x18dc279857b0afa 0x249c397874d0ba6 0xfd407f84830dca))) (q (q (w 0x130c262880d0f7e 0x125c26d86c70c96 0x12e43d0841d0842 0x207c2f684ab101e) (w 0x12dc41080d7103a 0x206c2d988150602 0x13cc2bd84ba89b7 0x1cbc3a685d30c6e)) (q (w 0x1b1e24186e5124e 0x1af23fbc7bd0d05 0x3fc3a546bd81a6 0x130c40687bf07ea) (w 0x17b42d984db0fe6 0x12dc4108497103e 0x12ac40784b90f42 0x35c40e88150602)))) (q (q (q (w 0xd2c3a786c8896f 0x206427a857d047e 0x12e6407880b0976 0x18b226dc2a112b5) (w 0xc042128421079a 0x25621e6c4b7102a 0x205440c818b118a 0x206c40e881f0bda)) (q (w 0x16ce48f8396896f 0x1d2e3ac86a905c1 0x1d3e2db88f90721 0x20742f683f7102d) (w 0x1efa1fbcb0501ae 0x192c26286c714fe 0x17b41fa847b07ee 0x264a1fbc0d7103a))) (q (q (w 0x127c53e48c582c2 0xfde40f882107ee 0x4c24a5c0ff1289 0xfda49ec42b127a) (w 0x130c56e43f795e6 0x130c52e8959879a 0x16721fbc3f7101a 0x25ee2bc897183d2)) (q (w 0x127c25b497f8ade 0x29e425c87a1102e 0x207457988211272 0xecc0c5881b08f6) (w 0x130c262880d1016 0xf3427584f10c96 0x2bd225bc3f701ae 0x1efc07f8945093e))))) (q (q (q (q (w 0x23143d087830973 0x57a49cc0d7103a 0x5843d08af5093e 0x110c1f686dd100e) (w 0x25642d6839f102e 0x13a43268939101a 0x206c1e680d7103a 0x25664be848682bf)) (q (w 0x10ac3d086d701fe 0x11641a580cf02c2 0x202c3df899307ea 0x57c26184c5101a) (w 0x12dc06b881d0f06 0x57e1fb8819103e 0x10aa1fbca7b102d 0x15ec2db44b781a6))) (q (q (w 0x1b6c41089ad0c92 0xc2c2b384290bda 0x127c49845678a5e 0xb344108a7d0bda) (w 0x202c2b388170b4e 0xc04211844d1036 0x159e1d983f5102a 0x20842f6857d11b1)) (q (w 0x16a42d68819059a 0x13b432683b30ace 0x206c1e680d7103a 0xc04232880d089a) (w 0x14b41fb42cd902a 0x174c30c88e509e6 0x1b5c4a089cf0e76 0x33c410842b0bda)))) (q (q (q (w 0x192c26287bf15e6 0xfde40680d7103a 0x264a2b3c02702dd 0x113440d83f7059a) (w 0x119440683f50f06 0x35c40e88150602 0x1af2166c15f103e 0x197430e43f78522)) (q (w 0x1af62f6849f0cbb 0xb3446284b90f41 0x57c232880d0f06 0x207440f88150602) (w 0xc14383415f81ae 0x176c11c8105061a 0x1b6c331891f0262 0x33c09e842b0dbe))) (q (q (w 0x1f7c409878308b2 0x1d8c03b84c3101a 0x1c32082c7bf07c6 0x104408242cd8d46) (w 0xa3440588150602 0x130c40684f107ea 0x35c40e83cd09d6 0x174a082c81f02be)) (q (w 0x17b43fe44b9939e 0x205c410856b09ea 0x167c2d083dd1032 0xfd440a84ed0c9a) (w 0x29ec11e8ae487bb 0x14b4174828104fe 0x186412284f30512 0x1cec2eb85d30c3a)))))))) (q (q (q (q (q (q (q (w 0x17b436b8941139e 0xb64410842b100a 0x13143df8af3019e 0xfd422683dd0c96) (w 0xf3406b881d101a 0x205418084650f06 0x57c40f81051326 0xf7624f894a820b)) (q (w 0x33c03b80ff1279 0x58c3d087bf0ec6 0x11644c9813302c2 0xfd4146880b0f06) (w 0x247c11c87be8ad7 0x20842f685d30e62 0x13d41f6841f0c92 0x206440b8ad50696))) (q (q (w 0x19342cf85a10b7e 0xa3440580d7103a 0x1efa11cc4c309d2 0x13d440c45bf8bb6) (w 0x15ac11c880c8bb7 0x20741e688150602 0x24e4406423981ae 0x2054180823908ca)) (q (w 0x41640f815f020a 0x13aa0afc057132d 0xe9c22142398982 0xe9e1fe848d0c9a) (w 0x14022b5c39b0c99 0x17b432685a90b5a 0xe9c4068af50982 0x8e437d84e907ce)))) (q (q (q (w 0x205418080d7103a 0xe4211cc4c1079a 0xe9e18588e511ce 0x297c1d38b05102d) (w 0xe9e24683431016 0x123440d85ed0ad6 0x20742768af50766 0x1194406844d01ae)) (q (w 0x205418082390836 0xe9a280c3cd0982 0x299a1d3c80b077e 0x17b427a88e5136a) (w 0x16b4190819c8ad7 0x20640c5856b102e 0x20542f683a709ee 0xd0c40d881f103a))) (q (q (w 0x1d8c4cb83e5091a 0x201c28086fb0222 0x123424786dd00b6 0x1134232841b101a) (w 0x205418080d70472 0x203c260881f079a 0xff456a4239820a 0x1b2c067896c874f)) (q (w 0x12341a183910f7e 0x1b6c48f85be8a03 0xc2c28083ed0852 0x1e0c1d3880d08b2) (w 0xa34274880b0766 0xe9e26087f3102e 0xf44405830b0a01 0x1fcc40b84ed0766))))) (q (q (q (q (w 0x1dc49f45018982 0x1ac47e45bf8616 0x198c49d8131085a 0x13d42ac87190e26) (w 0x13dc50188190af6 0x33c2df880b0b46 0x1bec27387630f7e 0xd0c07c85010266)) (q (w 0x2034246848f0f06 0xe9c22684650836 0xc0411c87f3102e 0x207440f83cd102a) (w 0x41440784c101ae 0x8e61d984ec820b 0x20821d3c5811395 0x161c49744658bda))) (q (q (w 0x7ac12144ed8b12 0x1614497450185d2 0xba430682ee8b7f 0x2014150862f0c5a) (w 0x1efc40a899305b2 0x1b762be85b685df 0xc04082846f05dd 0x17ac36342ef902a)) (q (w 0x1e84316849f01fe 0x1efc4c981610542 0x1b1e407895b0c96 0x13a4326859f07cd) (w 0x1b1c1fa880c8e0f 0x35c40e87070986 0x2054180846f079a 0x203c08282ef0df6)))) (q (q (q (w 0x1c362628a5c8d8f 0x20844c9860b0c69 0xc04237870d0d8e 0x1b1e082895b102a) (w 0x203436483f50971 0x17ac20f8a6111ae 0x170440b862909ea 0x13a432683e70b42)) (q (w 0xc0423780d7103a 0x1b8c09844b9902a 0x1e8407f88e90dc7 0x264c067807702c2) (w 0x12e4261880d0f7e 0x1d8c3c181331016 0xfd439544b98df6 0x13d42f5880d0dda))) (q (q (w 0x205c5548a190886 0xecc2d6839f0afa 0xa34274864d1036 0x35c40e84b9098a) (w 0x2054180846f079a 0xbbc37d8763020a 0x2bd43638819101e 0x297c2e080d8873f)) (q (w 0x11bc274870707ce 0x123206cc4c10c9a 0xa342d6839b1552 0x1304274864d01b2) (w 0x11bc1e686fb073e 0xbbc40a8301020a 0x4161af897e81b3 0x120a146c30b0a29)))))) (q (q (q (q (q (w 0xe6e07f82ef893e 0x1b921cfc0c30e7d 0xc0c22543cd8e5e 0x1b1e014844a8973) (w 0x6722f0c8150bc1 0x13e42d381d70a3a 0x101c04d881512e6 0xd0c240451d8032)) (q (w 0x13e42d383ed0ade 0x6bc30d44818032 0x18da376c5390b7a 0x2f420747078afa) (w 0x207a38cc4490886 0xbdc25d472f9542 0x172c19e85c88e7f 0x201e2d388da8ffb))) (q (q (w 0x169c27c873f0901 0x13e42b7448188f6 0x17f2462c5a70e7f 0x178a2fec61f04ae) (w 0x186246bc60507fe 0xdc41c845fd8bfa 0x5432c437186ea 0x1b4c1ca83910092)) (q (w 0x10a421680b50322 0xc042008018816b 0xd642b74191902a 0x131c32643758b1a) (w 0xe4402483548da7 0xcd423c48d9872a 0x36c2f3844b0846 0x18ec48b84d288f3)))) (q (q (q (w 0x1c1e2f6870691b7 0x239e08983650921 0x149247ec9410855 0x134a497c52b066e) (w 0xc8c224493195ee 0x1244060840c9273 0x12b41ac8723127b 0x102a391c4c105f6)) (q (w 0x10a249fc3670016 0x30c3a8494b8616 0x256e185842c8ea3 0x25b61da85870b6d) (w 0x25ce17c83190e31 0x9fa4c2c3690921 0x26041c94987849e 0x15e41c289709303))) (q (q (w 0x1afc43949718ade 0x14f24c7c8d90d7f 0x23e42dd42cd859a 0x26d656784d4933f) (w 0x3561fc80d5085d 0xc021fcc58d0add 0x1342233c46d08ce 0x29ea227c4a1089e)) (q (w 0x284a236c523066a 0xe0446449c7884a 0x24f424648c98842 0x274e2c88300927b) (w 0x284a4dac4a51369 0x1b124f2c2f9067a 0x1ec03e89e78cb2 0xc2c06a839511b2))))) (q (q (q (q (w 0x195434b81c480f7 0x1a5e126828680fb 0xa7431649f581b6 0x281613384fa93ff) (w 0x362503c54715b5 0x13ea50fc2f905f6 0x1982510c5510302 0x2722330c7570766)) (q (w 0x9344cb40418082 0x134c4948484944b 0x252e1fa894a9253 0xcd423684330031) (w 0x10ce40384f90b4e 0x11b61dd857d1595 0x28a61c2837f0919 0xc02515c2f708e9))) (q (q (w 0xeec46c43818702 0x1bf42cf86a11036 0x1454279816d0ade 0x10a436d891f11de) (w 0xd6446288170616 0x26c0c883ed06da 0x203c2e885570032 0x1a861dd86dc8323)) (q (w 0xbcc1f989e706a9 0x2d42148049002a 0x25dc4a088c7072a 0xeec26884b30dde) (w 0x1261278ae6802b 0x4144b882fb1279 0xbce0de8550820b 0x148a1aac5eb0c55)))) (q (q (q (w 0x1a7a1f9c5ad063a 0x23d422444b38cce 0x182c50c431f863e 0x14fc4d046dd85f2) (w 0x107c27b46fd8a92 0x115425b44f7884a 0xf240a884d4896f 0xc7c0af83ae918f)) (q (w 0x4120afc31d0d5a 0x29242dd410586be 0x10a400d831291eb 0x2f4224401b8856) (w 0x57e1cc831d02be 0xd8c2bc80550759 0xd5c1fc43138b52 0xc7c4cb43f98b52))) (q (q (w 0xba218fc5a90626 0x2384269493d82ca 0x26861f6844a91c3 0x196a17ac2f50d71) (w 0x186210bc2170436 0x100c18046b9938a 0x1a8c39b85fa93cf 0x101c06d84448bf7)) (q (w 0x11cc20d8018945b 0x280c1bf86d488e7 0x280e2a18a648dab 0x1cda517c2530569) (w 0x292426b47378d46 0x132c3264a318b6e 0x148c19f819c9473 0x27f64fe84d6947b))))))) (q (q (w 0x6a520c3c50a6e 0x1cca00dc8730d22 0x132432646919562 0x290e52485bc90e7) (w 0x10aa524c3c9148e 0x91413f4a4d87ea 0xd2c480823e94a7 0xf2e1e583449203)) (w 0x7ac52bc2b70bc1 0x189c52cc2e9037a 0x14b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1271296301560332348942882221340195510901293090),(12,8966176081197418266670),(13,465523227633248939804593254790408115388482),(15,125730867955240634914242567),(26,693282995252667918627511648273),(30,13356040329),(32,16617053857906804222867419894030376966),(36,8966153548904489402536),(61,31243321878943707634555287773012210295862385197087),(62,247603725590029681966163705866),(77,8966185102140568354862),(87,3514715),(90,3813882065134267505692918882532686877061300258),(106,12618090908207934595091),(107,1094498417932353582),(108,1013422079767593006),(116,8966153571445618622510),(130,41875590804632092314949770240880984271),(145,7932924206094562181166),(147,1121530463808970968),(148,9187550532427432263849),(161,1008885485730537503),(175,4827785481070600357026493910859822),(180,10846928735012546469894),(182,194621209395299),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,69520355895311878990446726),(197,16242262243),(200,330793510776441123689822448584198598549550),(206,614090803816416130059610947782),(211,819750800968704134),(212,1035929631336022183),(213,15705358563),(226,1342097980676988938),(236,1053937981860438154),(241,15975366782983527022604),(265,215426352766793142379607146513),(267,123616834470152191827386402),(284,1013431976714305617),(287,100949254004974105169363023),(288,999919527894007947),(298,1089971177462849682),(301,15975402816179129434132),(308,37783212016548400826384464),(311,15973753051),(313,29319698112943135964528654),(326,13208337187768711700559),(358,2434149150677748508063339809095720),(360,12214345758),(375,12765709898993713258522),(376,16040878255),(377,1080992019110232241),(378,12064621030353373036610),(392,12027664488512367419398),(393,8670987650219026014347),(394,12027736550504451858438),(399,39050656750462996414069990733902921774),(408,124523196739434889154707464),(413,1013431976714641568),(418,1121521666642092236),(422,85315250605123499506184511839931206082456947326992418),(424,12175256455500821782538),(425,12175328513094859710474),(426,136904768422005),(440,1504253408134668358),(442,8892402629447102718157),(448,1026942225304133832),(460,8523395679932775022799),(461,12765709898993713274909),(463,1035943925054292115),(467,153825742750172190511994113535416440274950),(485,9187505493132019638479),(486,3039579),(487,1026944424327389391),(494,309521584070549423607439925273),(498,106114550038574),(503,1612380482799722594),(505,1044962122311327951),(507,36574286084332234618626073),(508,1085496717980852429),(509,113811266068619),(523,1085492869623087313),(537,601709892044926874090980360238),(551,12987070831177098764368),(562,9297942706013082640430),(563,1121521666105204940),(564,1026944424662982860),(566,309519165923820841466545766479),(569,5030639291597363981055785493184558),(572,41210997049530320405625330495590383763),(576,57494040027610030316928122996325572654),(590,202868284883052),(601,11252964273515818975266),(603,12618009843415447429145),(604,999917328870326343),(605,71939794188743398680805580),(606,4612208498113818263600),(620,14056855883913974382624),(621,1121502422503899182),(624,5111756551216299013700069774164103),(630,20771479616325677961960456857401491490),(635,1103511116020621519),(637,1135041812513849524),(638,16242229475),(639,76171477315273469722001586),(640,72542670448848202592682128),(654,5030639293108927146994638110703662),(670,13282196222757367775272),(679,1117024664621465800),(680,1080992019110232232),(681,1117020816129196200),(682,1117024664621220008),(688,101167352135815),(691,91819019985034),(693,309521584070648513799190675530),(716,1080994218401956012),(717,9298226494919463903404),(718,1135039063399170220),(729,1914073277308387342),(735,170159296362377242199287870806293202927650),(739,1715933587683737680),(749,8633859916060064243758),(752,810743601982406702),(765,2434178864865468816033824912195636),(766,931043344219167655751412547668),(775,1135043461982863540),(776,1135043461982617785),(777,1135043461982617780),(794,1121530462130938039),(799,1094495120404332698),(807,14351864145614343323654),(808,3121521),(809,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,4612231017760148881464),(815,1661864000386105376),(816,1715986363503575072),(817,3547423),(818,190773656911964),(819,14499591230488700059682),(820,3318029),(821,3350797),(824,3514641),(825,3547409),(826,3514649),(827,3547417),(830,3416349),(831,3514653),(832,3547421),(834,999920078252826651),(836,1071985915675852942),(837,14647165183078376472610),(838,15385107005820423782420),(839,128452205653182433972502536),(840,3039575),(841,1071970522513064075),(843,100616455241875),(845,3350827),(846,14647165200672710262850),(848,111225787599529900205940815),(849,14942313105852063088706),(850,80273610948638),(851,66526963769374),(852,3547457),(853,1035908187906162790),(854,1040449725382910154),(855,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(859,1116972981198831736),(860,1715937986267119704),(861,1053922586415644778),(862,37783396492986990253768733),(863,12212194982943049449538),(865,1661896989560627292),(867,8191322758105713991815),(870,134704738697353),(871,2842959),(873,15973703895),(874,41875712501565594266667604023073923272),(876,824256049930616982),(878,76473745650164372365574357),(880,2941263),(881,12802184519386679918606),(884,1121520017039089872),(886,113652604392412726822567977),(891,7084297404314104045593),(892,9003105606939157643476),(893,123706736386193),(894,9187564044322335940742),(896,72543851211628798608523421),(898,7637740267719808303134),(899,114852565094406983399596124),(902,15772426447),(903,3383659),(904,3416427),(906,134156727500883),(908,73148203422957272563351750),(909,963871487609421970),(913,8929282601297611768013),(914,8412526043962317013138),(917,1860050425496748114),(918,3039591),(919,1116988371609788462),(923,13761721485134651785282),(924,14056963983500848717912),(927,8966189606292300816586),(928,1544778107864006670),(932,190773656977500),(933,1715907195914551328),(935,34156139369251542462447686),(936,128657021845651),(941,8966171562752638926986),(944,133605831123122),(950,133602676392070),(960,80273610948632),(965,963836847221055574),(975,15503966415),(990,229256563949660),(1008,1040453571390849070),(1010,869294795519344686),(1012,864771402066083904),(1013,927821796849270862),(1014,963869287847886934),(1015,981864992377716826),(1016,1008886590141939808),(1017,16175128798),(1019,157788308144220),(1020,3039567),(1022,1085498367919333552),(1023,1715922041670549530),(1025,1135006073687965820),(1027,1094503917638443206),(1081,15973703887),(1083,9298167939323382202461),(1122,1094504467595583690),(1123,12987016787981905403921),(1124,125359158403281),(1125,8781650092016033931406),(1126,3383655),(1127,1117024664016519257),(1128,16643981377),(1129,2941215),(1130,3449209),(1131,1139544311555875029),(1132,827043686533867342118183862342),(1133,4612208489316651565088),(1134,12215238721),(1135,1544788004676763680),(1136,1697910392007360544),(1137,299615645461932312132019552281),(1138,13872496542763753201752),(1139,1058467972988493963),(1140,104576695564619044209549341),(1141,36574175471427834488602680),(1142,36574286196931022469922886),(1143,3481959),(1144,12322888955985366491143),(1145,8855486620552901755047),(1146,1589832798117167152),(1147,8412728728488691105946),(1148,3023183),(1149,1008872843427651671),(1150,1860035030454779926),(1151,129204092256286),(1152,264950301641537240492568870991),(1153,12987016787981636935697),(1154,12886392896),(1155,1715922041670615066),(1156,3023207),(1157,34156139369264188121284678),(1158,309521583996834513706558095408),(1159,71939794188715908004135051),(1160,8154325639884241059904),(1161,8781695141208057634991),(1162,10537107520),(1163,3121505),(1164,1715924790516776992),(1165,3121523),(1166,3514721),(1167,3481935),(1168,1085473625417785504),(1169,3514703),(1170,3121511),(1171,3383643),(1172,29319845736440269612777498),(1173,3121499),(1174,1134987379708313724),(1175,1071983720075436198),(1176,29319845722928921511723030),(1177,27808651554922487624187926),(1178,8781690611216795689130),(1179,1076465869292830766),(1180,8523395679932774531207),(1181,3449175),(1182,8265010640916843823248),(1183,65894353330339971014951115),(1184,3383639),(1185,3088727),(1186,299616249518986732073845473305),(1187,36574286084332233813327894),(1188,819735405792378934),(1189,103367400792108542938767439),(1190,26599578125322072902254606),(1191,999920078253867155),(1192,2892119),(1193,3416445),(1194,9187573042176412975271),(1195,9298028306845622304814),(1196,1878051077896093722),(1197,12618036865563303206934),(1198,1490991),(1199,1491118),(1200,1860035030454681622),(1201,15973753047),(1202,133606032556210),(1203,1071985915743035558),(1204,105564793733175),(1205,1071986469458493615),(1206,13577366650333038239821),(1207,14899863727),(1208,76171182144862937690120394),(1209,73148535482366097423524041),(1210,15973753039),(1211,3383631),(1212,29319845686895725909377038),(1213,623994324130726197704858894538),(1214,3416411),(1215,76171182144862937689981130),(1216,1292577078822649870),(1217,31435871735624143372337174),(1218,579423041886100374585972310154),(1219,133603012305062),(1220,529900599740840194487313678350),(1221,1044962120432017583),(1222,8781690611216728539278),(1223,454634856505781752285016908601761049657410),(1224,8929088872837496332352),(1225,1573038),(1226,13208413754460270542886),(1227,783706608773414958),(1228,4340945744509329376183600873127950),(1229,1089999759597133854),(1230,8265123215508995563547),(1231,1508768004824498224),(1232,999917328065019987),(1233,8892402614600339890343),(1234,614091106047893552814687125672),(1235,8781519474430888452238),(1236,16711983288),(1237,1085498366644265136),(1238,3481969),(1239,9150548926544216793134),(1240,130857655943341),(1241,1135039063399211180),(1242,4612172460518826835997),(1243,1053962173599539338),(1244,3383667),(1245,70730351788228314701971594),(1246,3039601),(1247,4612208499212256165938),(1248,1855549573910167608),(1249,1135037413930401964),(1250,3121529),(1251,623997044472097264001439473880),(1252,2028448957264014187361744988487686),(1253,2028404384168011861222355525255174),(1254,1135043453391888414),(1255,3416435),(1256,1697920838911410226),(1257,9335119983616638746824),(1258,76171477315282266889027794),(1259,1711436585998639196),(1260,1071985919098314891),(1261,1071985919098216587),(1262,3481963),(1263,130853629173902),(1264,932341341543014542),(1265,1103514963975757970),(1266,76171514204266814009647305),(1267,8966144556550051135635),(1268,71939646493174924548374592),(1269,1711436585461702748),(1270,11946639403),(1271,16175161566),(1272,1035947225132884102),(1273,69521425950599287017750662),(1274,118209782268051),(1275,13577366650333239574576),(1276,3449191),(1277,8523395679382482272398),(1278,36574286156395326617550880),(1279,1121530462130856117),(1280,999919527894032538),(1281,8892402629997193863337),(1282,138554908754132),(1283,1121523315305275561),(1284,16175055055),(1285,104576031414278396255133725),(1286,1116998273120764077),(1287,8929300621744508846250),(1288,1697914241036337190),(1289,76171514204269013838266580),(1290,13872496542762007986201),(1291,9002983991055238496320),(1292,75264635363109006095352008),(1293,1121515066820534441),(1294,69519986937908557633470598),(1295,123709353738286),(1296,623995835435588178280642674888),(1297,106115020226720),(1298,6752314570977768947758),(1299,3122240455364105195389349438561857214248787978),(1300,1067475172176052429),(1301,1008925627905638605),(1302,8966117537701804040339),(1303,133602072543379),(1304,34156139369260888915312672),(1305,133602945056918),(1306,1013431976446238880),(1307,9150598492536249622688),(1308,15973671119),(1309,133602945089690),(1310,614090803816416130059611087046),(1311,106115221528736),(1312,36574286196927723263828000),(1313,1589832797848731696),(1314,977398780709625990),(1315,12987016787981636993041),(1316,34155991763778151360233489),(1317,8966176061403121762350),(1318,12618090910408166268950),(1319,8670969634171249090758),(1320,136905573990569),(1321,101167352037427),(1322,133605831098551),(1323,869290397138223150),(1324,8597052034243481567278),(1325,75264229431136248466243630),(1326,15772401871),(1327,70730351792736862400528588),(1328,616563661100781968575478481096),(1330,8892402629997260972201),(1331,13356005721448725102666),(1333,29319698144468883111936022),(1334,134156727894197),(1336,29319845736440270149648410),(1337,134156727894199),(1340,1425565),(1341,71939646596776410226475208),(1345,1094503914349478027),(1347,783679664563691537),(1348,783679667718283310),(1349,8892402627248079052966),(1350,134156727763127),(1351,12987052816778924392473),(1352,240188175867049786649616834577),(1353,7896035226496384778374),(1355,133602676686894),(1359,106114549399580),(1361,7121226907513036447790),(1362,226507784880236),(1368,3514711),(1369,1094503914081181830),(1373,783679664563691549),(1374,783712103579369505),(1376,999917878962176135),(1377,8781650092016033906769),(1383,194072191795292),(1384,34156139369260888311283782),(1385,1562802403186180128),(1386,69521425955105635693084872),(1387,896317493198766215),(1388,39881403965420174145682052027805925550),(1389,1121523865061089449),(1392,616567892894588977933727752392),(1395,8486331036855090659496),(1397,614086269754247217548078219464),(1398,4929214864179007986095471384223915),(1400,13208413754460270772294),(1401,2072750),(1405,869295345343209638),(1406,8781695141208057634985),(1407,9187550532427431993513),(1410,15772475614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5434780990441 0x13b433383070d3e 0x202440985f30bea 0x16dc2de81e10fbe) (w 0x3e4525468f935a 0x20341f6843514e2 0x1a3c40e834d0032 0x202440984990c76)) (q (w 0x25dc19f82dd0fbe 0x25b437889530dde 0x1bd44d686a11032 0x14b4226813309ae) (w 0x1014406469f8776 0x1a3c40e80190322 0xaec3d084a50c76 0x15440d6869f101e))) (q (q (w 0x1a8440c85a7102e 0x1bc44bb89ad12a6 0xeec26b86ef0dea 0x14b422682dd1036) (w 0x1a7e3268133067e 0x292e2528acf09a5 0x20642be82bb0f42 0x298e099881b0b52)) (q (w 0x1934531869f1015 0x1134408882114b6 0x296e15c8a568d3f 0x6b42a3868f102d) (w 0x1bbc4bb82dd14b6 0xaec3d084a50c76 0x135c37a86f112a6 0x14b41dd8a590266)))) (q (q (q (w 0x205c1a6880c8d1f 0x207400c84810862 0x1f7c40488130d1e 0x25b43778927067e) (w 0x16dc2bd86a11032 0x26b415d87a1094a 0xeec09984d70dea 0x189c52c852d1016)) (q (w 0x1ec40b4019889a 0x64452d881d0a8e 0x203c263880d0f7e 0x1a844b688190032) (w 0x1bd44bb8941135a 0x202c1dd84d70dde 0xcfc29687df1012 0x11343138a590266))) (q (q (w 0x64654b881c8033 0x6e41cd827f07ea 0x249c15d8a5b0f42 0x2a2440284d30dde) (w 0x20343df880f05b2 0x4cc00c84cb0992 0x206c313869f14b2 0x6622688111042)) (q (w 0x206440e851d08e5 0x18f431d857d0bda 0x129426986f112a6 0xba409982bb0f42) (w 0x153c2aa81bd037e 0x2044410881b103e 0x6600c833f089a 0x18ac1a6c42309f5))))) (q (q (q (q (w 0xb6413f880488e7 0x6cc240c7bf152e 0x23d4523451d8bc2 0x13ec315454f8792) (w 0x1a7e0a887a08d1f 0x1e84350c4a511b5 0x296609982bb11eb 0x236e252815111b5)) (q (w 0x13ec17481eb0a39 0x113441082b714b2 0x136c31584230bd6 0x205a531c0191022) (w 0x193446a85a711ca 0x1d8c5238a698de6 0x134a537c13302ba 0x29bc3d084a514d2))) (q (q (w 0x290c26b4a698266 0x202c40b83bb0a5e 0x17b440e8a5d0866 0x290e099844d14d2) (w 0x2474534cabb09a5 0x18ec53ac75714df 0x17b415d87a1094a 0x2a8c2684a77903a)) (q (w 0x14bc2de8727123a 0x10cc40588170776 0x8442268a7714ba 0x8ec52b4a7785d2) (w 0xaec3d088db0ec6 0x2a1c2a74a7d8bda 0xb242f0823b0ec6 0x18f22a7c1eb0422)))) (q (q (q (w 0x1e842528a7594ea 0x29dc40c857d0a9e 0x14522a7c44d05d2 0x196c18386ff02da) (w 0x205c30f81af09da 0x297421985b51016 0x1f7c40488131486 0x20642c4881d089a)) (q (w 0x254c46a863d0afa 0x1bbc37886f3119a 0x17e42fb84a509a6 0xaec52c87a10bda) (w 0x1134408854f0266 0x128431d416d903e 0x1874376829509da 0x1bcc4d6895311aa))) (q (q (w 0xf2452386f50de2 0x204c0ae87630f06 0x17b452087df1012 0x4cc2f688f50266) (w 0x10cc1d2873e8943 0x1e0a1d2c64b100e 0x10ce1e284ed0532 0x153e0f58a7d1039)) (q (w 0x153c0f582b70a39 0x1476408844d103e 0x153e40c857d14e9 0x17940c684f30a2d) (w 0x14bc376ca970902 0x15f440c83a5102e 0x23344a9863d0af6 0x207426986ef0de2)))))) (q (q (q (q (q (w 0x1e842f585ed094a 0xba409982bb14b2 0x204440d816d0a3a 0x1f820b6c81f089a) (w 0x1bd44d685bb0776 0xe9648688170afa 0x113430f8a6f0e89 0x17b432e451d8512)) (q (w 0x1476252851c8dff 0x14bc40b8b050a9d 0xaec3d084a50a3a 0x1c5400d451d889a) (w 0x202c265880d152e 0x13b42dd83bb0782 0x14dc2f585f90bee 0x187c30e852f0a72))) (q (q (w 0x1bcc4a089ad11aa 0x202440986ef0dea 0x16d430f401b8fbe 0x235400d83c18c7a) (w 0x1bc4379881d12a6 0x1e842528a690dfe 0x5b428e82890576 0x206c00c8a63103e)) (q (w 0x5b622688111042 0x14762fc85f709d9 0x1bc42a7c95313ad 0x16e4219861e8b6b) (w 0x1f7c40488130b7a 0x6be29c861f035e 0x10ce2f684a10c6d 0x128629c82990c3d)))) (q (q (q (w 0x7ac31881bd14ad 0x14dc2de474585d2 0x6bc28e43c5878a 0x207c2fc85f7078a) (w 0x18ec31e85eb0e8a 0x1bcc4d6895311aa 0x202440986f50de2 0x6be17482110fbe)) (q (w 0x8ec2f082c91579 0x134c26883c90ec6 0x6be17481eb035e 0x18ec2f587450e5d) (w 0x134655186f112a6 0xf2426a82bb0d3d 0x99c2f0823b0ec6 0x1cbc17481eb0e8a))) (q (q (w 0x206c55181af09a2 0x66c3768816835f 0x6b428e84810a6e 0x1efc16c8a5b100a) (w 0x17ac3ef88091026 0x18b440f8433103a 0x254c52c863d0bd6 0x134c37786f1119a)) (q (w 0x5b40d781331036 0x18b2219c8211022 0x1752268c63b0bd6 0x36c122831f0bb6) (w 0xa1413f881d09fa 0x17ac40b81b90902 0x294450384cb0c5e 0xb6452d880d100a))))) (q (q (q (q (w 0x202c3c187bf08aa 0x247426a83b30776 0x13443a687571372 0x206c219872f0266) (w 0x2084408816d035e 0x5b640888211546 0x6c58283a51031 0x14bc2f68817103a)) (q (w 0x1bcc46a861f0c3a 0x254c46a83c08037 0x29a437886f30036 0xaec3d084db103e) (w 0x6e40d8aa30512 0x5b400d84db0e5d 0x5ba00dc8211022 0x20e20b6c02b017a))) (q (q (w 0x11643c241af8bce 0x25dc1ca431f9076 0xf06230883a874b 0x10ce29b853909d9) (w 0x6be2f585ed035d 0x2522268c4551051 0x136e418800f001a 0x136a29cc49b14e1)) (q (w 0x106c2f144db8012 0x21410645db8846 0x1bb6119820a8d3f 0x82a397c4f90bb5) (w 0x106c2054745844e 0x20162f688388fc3 0xd9a47ac9411381 0x27062bc857106fe)))) (q (q (q (w 0x2d22fec7370bf9 0x2d64a08977047e 0x25ea26dc83109b5 0x179239bc73f09f2) (w 0x18da4bdc24b0c06 0x1c743a685b70c2e 0x29060cb82088c2f 0x290e15c82b709b5)) (q (w 0x1ac0458393104d 0xf2426c89ea94b3 0x271e4e3862889b3 0x28865098a211431) (w 0x174a531c9bd0b6d 0x10842474a698e5a 0x5fc11389a48843 0x1cb639685d494df))) (q (q (w 0x108650084210601 0x29d60f5825f059d 0x5ca53bc27b0569 0x10741c04a7d8176) (w 0xeba1c0c4950922 0x10142f443af936e 0x29fe10c8176936f 0xa12540c5a50c99)) (q (w 0x5bc1074a858342 0x6e40d34a8782e2 0x1e3a0d3c5230a56 0xadc12a478f8296) (w 0xc742954255856a 0x2a560d585e89513 0x14b42f5849d0b71 0x228254cc62f0c5a))))))) (q (q (q (q (q (q (w 0xbd41884a9b9352 0x2794510431185d6 0x142c1f9889693cb 0xcdc2244a9d8a12) (w 0xb941544aa1867e 0x2a8e3168a5104c6 0x27c2553c6451409 0x27c622584450052)) (q (w 0xd6424883850aed 0x2aae0f8859c9553 0x2ab601380290a55 0x112c22283190841) (w 0x103420e8490955f 0x125c2484ab58482 0x27164e28638956f 0x18b255cc57d0c71))) (q (q (w 0xf2e1e783cb084a 0x272e03080631395 0x2aee08080c50239 0x15da55fc4f50ba9) (w 0x19241be8ac5855a 0x1224562437d8b22 0x192c2484ac58c92 0x122c3264ac78af2)) (q (w 0xabc56345638ac6 0x2b142b182ad0c8e 0x178c1be84670df2 0xdf62ed85ff0bca) (w 0x60c54d82bd0551 0xaa630a837d0312 0x97428582c50e49 0xaa43168a510c52)))) (q (q (q (w 0x17fc2f285e30186 0x15c41bf85788553 0x1e403f875e86fb 0x1f1c03a876880ff) (w 0xc2c1ca407580fe 0x158e1df85bc80ff 0x17fe46e89691045 0x28c2411c2ad0bc9)) (q (w 0x257400c48dd8776 0x1be42358a79059e 0x6040bf82a91552 0xdf42d5864b0aa2) (w 0x142c2ed833f0602 0x6415785e48033 0x12b424840199046 0x3a2411c4c106b2))) (q (q (w 0x130432685ab12ba 0x38c01840e988e2 0x1b6c48f839700d6 0xc6226830b0852) (w 0xc441482d71019 0x205c16b88328063 0x202c16b882692d3 0x16ac0d489690062)) (q (w 0xd941af864d02e6 0x30c1f683430916 0x16ac16b880a8063 0x6a6413864d14ba) (w 0xb5e2ff82d70035 0x5422784a3131d 0x20dc416883d0776 0xb5c3f18825105e))))) (q (q (q (q (w 0x1b6c4a0891f0dde 0x56226830b0852 0x6a400a82d71051 0x192c2d585a912d2) (w 0xcd41a0803112fe 0x3a451584750656 0x17442ab847b080a 0x18ac2ed83ed0552)) (q (w 0x562f285e30032 0x97415c82a70e49 0x16ac16b88310bfe 0x1be423584310c9a) (w 0xaa400c862b002a 0x176c2f285e30186 0x13045158736802b 0x169c21886f90916))) (q (q (w 0x176c2f182a9160a 0x6ec3154015802a 0x1c94180854d1356 0x15e44bd81cd0a1a) (w 0x1be41ba848b0ade 0x544f7859f0862 0x17942f180c30bb6 0x167c2c78570802b)) (q (w 0x1f341858ad08033 0x1f243eb87d30f8e 0x7340f885708063 0x2944316825d0e4a) (w 0x30c00a86290a16 0x2a5a00ac5e50bc6 0x542f285ab12ba 0x6a61dd839281d3)))) (q (q (q (w 0x9761be8aab0ae1 0x12442ce82fb0df1 0x17402c89710ade 0x126c569848485af) (w 0x64616d81908683 0x10c60e286570d31 0x71403386690d31 0x2435740438086)) (q (w 0x22227c89f001a 0x1c92245c2290446 0x20da251c2290446 0x163e1d983bf0b96) (w 0x176e24286cf0725 0x240b8816f0411 0x114c53845ff801a 0x82402985668cd3))) (q (q (w 0xd2c2ed45678416 0x1a661a583408bb7 0xb422ffc00f0bfd 0x1abe48282d185aa) (w 0x1f44004800d0d49 0x241647c83928d9f 0x25a61df834b13ee 0x1b3e3e8800f0d9d)) (q (w 0x53c24f874b13d5 0xd2c3ff89ea8e97 0x25fe4e8861a92e3 0x93c3ec899b139a) (w 0x186a4c7c7db048a 0x17943ec4a2b938a 0x263c51585eb139a 0x14bc3ea87dd0afa)))))) (q (q (q (q (q (w 0x3c3f4498f8fb6 0x71c0e880091463 0x345184a519096 0x159a518c84b0012) (w 0x28aa538c5a5044e 0x184254bc57d0a5e 0x18ea554c5e50ec2 0x1ffe24f85eb0ffe)) (q (w 0x270a562c5a50411 0x2b1e2e485cd0706 0x25e2470c8e10c39 0xc924bcc3bd0696) (w 0xc2c4214ac9925e 0x6d41044acb909a 0xfd43344acd8376 0x25e624d89788cd3))) (q (q (w 0x29ba567c5ed152d 0x6d41034a6f8b4a 0xf244344ad18376 0x126c3dc4ad3877a) (w 0xbc42f24add8932 0x816102864c95bf 0x9ca571c4170b99 0x16bc3264ae5877a)) (q (w 0x2bbe1e488e295d3 0x16bc4f9415782ae 0x29fe3518a7e95eb 0x1286250853713ee) (w 0x1d3a57bc3bb0681 0x16cc373474f8afa 0x2be60cf82868b67 0x2702580c3bd09ad)))) (q (q (q (w 0x169c29449c18b56 0x1ea425288869607 0x17b43bb47a995ba 0x17b44414add8ef6) (w 0x167c2d081aa960f 0x207c35e881c9613 0x12fa585c7a11042 0x24ca586c4eb146a)) (q (w 0x2532587c49f07ea 0x1e618583bf00f2 0xcc246fc8df1499 0xdc29a839512ee) (w 0x16cc24243318772 0xe5419685bc8773 0x19bc33889770e4e 0x14d61df80370152))) (q (q (w 0x1dfa337c7e505d1 0x25e23f2c78505b2 0xb64352494d82a2 0xb6426d49499292) (w 0x74c4e044db8d9e 0x1a262d5868892f3 0x1c524e0c44d09dd 0xbe425f47158bd6)) (q (w 0x1ea443b44bf85ee 0x1f3416c882c8f53 0x20dc16c87d690ef 0x5344e688e09623) (w 0x1f6c3ce87d908c2 0x10241cd882a9627 0x179c58ac2d907da 0x18ec41c85eb0eda))))) (q (q (q (q (w 0x1bc4493895313ae 0x1c23084d30dde 0x12943f281350016 0xb643d182bd107a) (w 0xba258bc6af0576 0x201430e4b19854e 0x25044be873b162a 0xb641f6842b0dae)) (q (w 0x20ac260894e900b 0x20e258ac497093e 0x197437f81af04a6 0x33c22c8805162a) (w 0x1db455441af85b2 0x20d2402c00b000e 0x20142d58839159e 0x16bc1788b111066))) (q (q (w 0x20a4261864d0b4a 0x20b41748289035e 0x20f43d1883b162e 0xaec3f2895f05b2) (w 0xadc26d8b19057a 0x1f520d7c6af0572 0x16ac58887d3152e 0x1f4a567c5a50b5e)) (q (w 0x2b1c5888a970a4a 0x2b340e987d50316 0x1f743ec89cd159e 0x6d43e087db0522) (w 0x13cc2ad4acf837e 0x1f4c3a6870f0a4a 0x2c562be8a970c72 0x13341ef84bf09e1)))) (q (q (q (w 0x10240468325148a 0x14a42f383a9080e 0x12fe00580070c9a 0x17ac25f81ab1009) (w 0x1f545638b11162a 0x2b3410681c303a6 0x1f6c14887dd0576 0x1db40df81b50f82)) (q (w 0x136c58c81af159e 0x1abc15c82bd056e 0x2c003895f0fca 0x12fc1788804897f) (w 0xaf43f2895f159e 0xae415b84db1632 0x1abc17481af0d5e 0x8a415b84da835f))) (q (q (w 0x1abc0d784bf8446 0xadc35741af92be 0x20dc2d285c889e3 0x18f430f857b0866) (w 0x1bc4379895311aa 0x238426985f70bf2 0x1f8c4128461094a 0x74c5634433905e)) (q (w 0x1282379cac50b4a 0x235452c85b7068e 0x1d543a98977135a 0x20bc3f188250e9a) (w 0x22c41383bf0afa 0x17e42fb80850eca 0x127c47b882a8943 0x1972402c831092e)))))))) (q (q (q (q (q (q (q (w 0x20ca250c9eb0942 0x16dc26185131272 0x26b441483950ab6 0x113422c89770e1e) (w 0x27ac25086170eaa 0x1d942be83bf100a 0x940428835104e 0xac40b8806b0116)) (q (w 0x8340e181d303a2 0xa240d787e5159a 0x2c6441d82bb0f46 0x6d40df86f31622) (w 0x18cc35782b91486 0xecc4e044a192be 0x26b446a85b70c3e 0x20144f587550ea6))) (q (q (w 0x17b441c8adf055e 0x2a5c297857d0bd6 0x16bc2d58833106a 0x1e8c14484a10c96) (w 0x2c4458c883b0576 0x290c0da81bf0de6 0x257c31986af0572 0x4d441d8433105a)) (q (w 0x290c3d18b19037e 0x1f944af82890576 0x7cc33782d90d5e 0x10ce16c86af12be) (w 0x1abc21982bd1079 0x8a426d443385b2 0x257c27884330446 0x12fc4af44338d5e)))) (q (q (q (w 0x68c10644a18d5e 0x65434f44bf955a 0x71c0e881710d9e 0x214041816e89e3) (w 0x13c6278820b0412 0x1f542d388ff1481 0x129457784d90fa6 0x13660a481f308c2)) (q (w 0x125c24f88f70f95 0x13cc55446178fa2 0x27ac3a6870f0ab6 0xab43ea857d0c2e) (w 0x1f740e181d30562 0x185c36185b68cdf 0x14bc157857d077e 0x1f4c55487d50f8e))) (q (q (w 0x16bc17885ab0b62 0x13643e6866f0412 0x1f6c0da87dd0512 0x21404186a489b3) (w 0x2aa41568ad10cdf 0x13643af84f105e2 0x6fc56786f31622 0x1b3c3ce8b19036a)) (q (w 0xae415d82bd056e 0x6bc21984a105d2 0x6be4af87e50d5e 0x65426cc085040d) (w 0x1c44533469f8456 0xf641ef83008d87 0x94015820c87b3 0x1b323f2c64b07bf))))) (q (q (q (q (w 0x172431581c10706 0xa8c2a481930c5e 0x7a436746cd8c96 0x17143668ac5100b) (w 0x9fc3f28a7c8b8b 0x89c36746cd850a 0x1ffc3e547e5845a 0x1e743ee81110bce)) (q (w 0xb1407c85670182 0x93c15a81eb0586 0x1f341a2862c8fff 0x18f431c8499139a) (w 0x23ca41bc7dd0fa2 0x23fe315862d067e 0x108c17c88f30c5d 0x13b249cc8ff09f6))) (q (q (w 0x270614c829508c6 0xfaa52cc5170fa5 0x13521f4c3e905ee 0x14bc2dc43eb8776) (w 0x17762ee84fc959f 0x13a20acc1590efd 0x17142e64aef882e 0x8b40c9864d0b92)) (q (w 0x152416889930b4a 0xaf43e142d185ba 0x110c3e442d185a2 0xb0416886ce8b8b) (w 0x2c561ea816485a3 0x2c5258bc34b0909 0x254c36b4b1587a2 0x2814237862e9637)))) (q (q (q (w 0x105c5104b1d8c66 0x167c2d58ad8963f 0xbec21284bb0c96 0x2c7419e8621163e) (w 0x13f423d86330fa2 0x1f641fa89010faa 0xecc24f87c70fa6 0x29862618a609203)) (q (w 0x188c53089010f91 0x1f443108b1f083e 0xcf42a8817f1366 0x15f43ea870d0c66) (w 0x17ac1d9849f04d2 0x16da480c7d70a5a 0x13dc3ea857d093a 0x17ac1d989010f96))) (q (q (w 0x1f741e887d70a5a 0x1f441e786010c16 0x2b66087848e89ef 0x15642e9847d04d1) (w 0x1f643ea899b0afa 0x26e456c87cb14ba 0x87c2de871d0e1e 0x13dc3ce81610f86)) (q (w 0x182c300841f0fba 0xf2c27587d70ebe 0x13141e883d3079e 0x14b42f583b30fa2) (w 0xf2e3e986210c46 0x1f544cd857d1215 0x26cc380864b0976 0x1544480817f0f3a)))))) (q (q (q (q (q (w 0xbec23d83b30fae 0x13f430587dd08de 0x1f24185852d0c02 0x1f1c17c841f14c2) (w 0x14521e9c7d30796 0x1f544cd823f0dc2 0x29a428a423f8616 0x15cc0e487be89ef)) (q (w 0x170c2e080750d9e 0x18341e983e30a92 0x16ac2b741c98796 0xc0403a83830f7e) (w 0xe541a181c907b2 0xcf41d987d10722 0x72627e83cb0f8e 0x32c13882830f81))) (q (q (w 0xfd42eb842f048a 0x1c1934271831a 0x130c20f840f0e32 0x9c428c428394c2) (w 0x1b2c4e7893b13f2 0x72411f42718d92 0xa0c3e4830b04e2 0x11ec2f583b30fb2)) (q (w 0x188419e86230a5a 0x7261e587c70fa6 0x17a211fc4670fc1 0xb5a138c4f91566) (w 0x177c3f086a50992 0x65c4af42838186 0x180c36782d78336 0xdf413882830bca)))) (q (q (q (w 0x16442ca84f90b4e 0x1cbc1808357118a 0xa0c2f243cb8fa2 0xf2c29242838bc6) (w 0x23142c882830c42 0x1cbc18083f906ae 0xc7427c85a70fa2 0x1b3a141c3170642)) (q (w 0x169c30183cb8252 0x132418943d389f2 0xbec1c186f90627 0xf661b188c509f2) (w 0xaa41248aff0d9d 0x1a941b183d90e6e 0xf4c2f281270186 0xc7427c85a70506))) (q (q (w 0xd5c4f341278642 0x7a40e7873f0d4a 0xc842d387d1024e 0x100c3524127862e) (w 0x15e41be83630602 0x13e42d387d1024e 0xdf2093c3170642 0x178c300830104e2)) (q (w 0x13e42d387d1024e 0x102a093c3170642 0x184a138c6a50626 0x9c420486f904ce) (w 0x23141c1859113aa 0x13e43e882fb06ae 0x169c559857884e3 0xd8c3b6428389f2))))) (q (q (q (q (w 0x9c418087610506 0xc741908317024e 0x2aba093c4f90fa2 0x1c2054271898e) (w 0x101c35242a9864a 0xd6415443138646 0x102435243178602 0xc5c17b831b0976)) (q (w 0xab42f487610626 0x169c3e8856900ba 0x1a92190c12709f2 0xd5e49f840906ca) (w 0xd5c2f1864313a9 0x1f4417c83190636 0xc841be8571024e 0xc921acc4f90b4e))) (q (q (w 0x1c05f80bb04e2 0x5fc00c855484e3 0x1a9419184e114f6 0x178c304860504e2) (w 0x15c409383650802 0xdf41ac83010ec2 0x13e43e885a70642 0xf4e0f886ce84e3)) (q (w 0xf6627c85a70ae2 0x16742a182d70a49 0x178c30483d902fe 0x1419283ff11ae) (w 0xd64180827106ce 0x1f44190857106fa 0x9c609384f90b4e 0xa0e27c82830ec1)))) (q (q (q (w 0x169c13881d70af1 0x274c4ea42d789f2 0x1f4419183130506 0xa0e13888c509f2) (w 0xc04154859113a9 0x92c27042a989f2 0x169c2bc88c503d2 0xc8627c876105f6)) (q (w 0x16dc1db83b50bf9 0x1b6c4a089ad0e76 0xfb43bf84590852 0x162c30287d70bc6) (w 0xaa420883210c66 0x1f2453d83250a5a 0x1f143e882d70506 0x13e42d385d10f9e))) (q (q (w 0x1f6c09387c70606 0xaa613888c50af6 0x178c304860509c1 0x1a72190c2fb0802) (w 0x10a4360845108ae 0x1c744bb894111b2 0x2b43af83bf0b6e 0x15544ea81bd07da)) (q (w 0xe241c185910fae 0xc84180836d06ea 0xc942968aad0046 0x1f143e887c914f6) (w 0x1f1c18185570f9e 0x7a42bd87db024e 0x169c1388579118a 0x8e154847b09f2))))))) (q (q (q (q (q (q (w 0x8c31f80590505 0x169c13885790552 0x1904249402389f2 0x178c2f489d5017e) (w 0x11641fb42838812 0x17a41f682a98efe 0x1b3c0cd87c104a6 0x15e446281e90c0e)) (q (w 0x94e2f584f90b4e 0x11641fb82810f81 0xfb4061816d0efe 0x17ac12989d50c22) (w 0xb5c35282830df2 0xc6418d892f0f92 0x9c4462802305f2 0x13e42d387d10fb6))) (q (q (w 0x15e40f483ca8047 0xcd418d8357118a 0x49c27c85a705ee 0x7a601186030c02) (w 0xdf446285471009 0x7a4180831714f6 0x13e42d387d10626 0x8c3018601024e)) (q (w 0x1b3c2a38aec83d3 0x73401184f90b4e 0x169c3e8830106fa 0x17a401186030c02) (w 0xc6c3b6425389f2 0x13e40f485e904a6 0x179412780e883d3 0x3a601184f903d2)))) (q (q (q (w 0x18a421d85450649 0x1f442f1823f160a 0xd941be800b000a 0x3a40e785a70af2) (w 0x7a609384f90046 0x151449782750c5d 0x7a43008301066a 0x2bfc36781cf06fa)) (q (w 0x8c07487d10492 0xf4a0f4c4f90b4e 0xdf418083350252 0x18043018ab30ae2) (w 0x1427c85a70fa2 0x7a400a802301d2 0x5601184f90b4e 0xdf4180831906ad))) (q (q (w 0x49c2d387d10af2 0x1d842f480e9000a 0x3a40eb84f9002a 0x16342a08300802b) (w 0x155417b87368047 0x1d8430186070046 0x69c36782490bca 0x1740ea81cf118a)) (q (w 0x14ac0dc87d1000a 0x5440384f90b4e 0x5b4140895e80bb 0x181c3e8860913aa) (w 0x25ec536826104ca 0x169c00a852b00ba 0xaa43e440e989f2 0x3a40d186a5080e))))) (q (q (q (q (w 0xfb40b682810f82 0x984132860713aa 0x29b43ed85eb0c12 0x13e429587d112f6) (w 0x1762d3805d002a 0x6e402e81cd0d9d 0x201c27c85a70a56 0x181c536405d802a)) (q (w 0x14ac0dc85930d9e 0x1742b88015100e 0x2aaa074c5a709f2 0x1742b880e906fa) (w 0x1d82074c5a709f2 0x6401186cf0496 0x14ac0dc87d101d2 0x1742b88015100e))) (q (q (w 0x173200ac5a709f2 0xa8413f40198b46 0x1764d788108047 0x1552074c1690a2d) (w 0xa843174127867a 0x68e22988fa8253 0x68c3cc84551125 0x73e3c58870834f)) (q (w 0x8a40f4c29f05d1 0x92e2d5864c847f 0x94e17c82fb07cd 0x9c64e38a1309d2) (w 0x69e0d381cf10e9 0x81a141c5af1319 0x145a154c1930452 0x36c35242d79336)))) (q (q (q (w 0xc5e48d86388627 0xc6e221833715a9 0x145a190c9250a2d 0x81414243238e06) (w 0xfac51c87c6840b 0xcd602a8208864b 0x1f1c3ea89710fad 0xcde2d885ab0b4a)) (q (w 0xb2616582c90d9d 0x8320eac1d5121d 0x8dc36742cb866a 0xf8c03a4237847a) (w 0xa94367433587a2 0x1a442ec4357854e 0x8321acc3f5149a 0x232a1b3c1bd0372))) (q (q (w 0x2b1a1b5c2f706d6 0x13b451543758a92 0xb643ea43898a5e 0xf4e1858a6a8797) (w 0x69e226862f034d 0x14240d581970bfd 0x125c24787a887b3 0xbac18282cc87ef)) (q (w 0x56c3e642cd8a06 0x2a9a0a1c1430ebe 0x14342cd415b884a 0xfe628588f2860b) (w 0x27ea1ffc5ab12d5 0x68c0e744018996 0x73e2d08a028347 0x1c921ccc4cb0731)))))) (q (q (q (q (q (w 0x77c0214403801e 0x10262648a5c8087 0x2a22205c5af1481 0x37457c443b8b5a) (w 0x115e3258af488a3 0x1b720eac5ab03a9 0x141c2fd42ff85fe 0x5ae0b5843089c3)) (q (w 0xdd2218c9a911fd 0xc2c166437582fe 0x57e265815e859b 0x412276c50509d9) (w 0x141428e41058b52 0xcc618383308a0b 0x23e04780050121 0x246071800701c9))) (q (q (w 0x115a071c4c9149d 0x61c53740e58b62 0x416264810488af 0xcc228cc21f0e95) (w 0x256c413433188c6 0x14762d785b11066 0x150615e82b70c25 0x15163b086130bc9)) (q (w 0xe522b4c0250d8d 0x1782039c073061a 0x172c28581f10bfe 0x740b4430d8b9a) (w 0x15be4e2861882d3 0x15ce14f829b0bfd 0x2a4a2c5c3450c69 0xbdc4e145918986)))) (q (q (q (w 0xbf428684ba8b27 0xa7c14d85e085fb 0x142c28685c88b37 0x17ee05585ca8b83) (w 0x115a2fec3270891 0x16940f881e7126a 0x6840c989a48c03 0x137c32646058b4a)) (q (w 0x154e2c985528c0f 0x27aa2c9cae50ecd 0x10c2304c6f112a6 0x66c218460b8342) (w 0x184621a80e08c1b 0x155202cc0590acd 0x1f2a2aac525125e 0x9ca309c7cd04de))) (q (q (w 0x23d421642738776 0x1906185852f0c47 0x1d7a348c3bb07a5 0xeec1df87cd02c6) (w 0x1b0601280e08d3b 0x230a11cc4970471 0x13a2363c8af0a5e 0xbe417d841d07ce)) (q (w 0x1b8624787ca8dbb 0x16dc2dc83c314fd 0x1cec47285f70a0a 0x1f2a1e1c52f0e3a) (w 0x272c09046f98992 0x1c0e39c89d68e03 0x2152392c49b1251 0x224352472f8c5e))))) (q (q (q (q (w 0x98414047378116 0x262c3e947398c56 0x1f6a39fc3030616 0x1d2e296852f0c56) (w 0xdf62b8837d0b39 0x1d86455852f117d 0x343c5c00f150d 0x1e6611182290916)) (q (w 0x122c006800f0d55 0x1ada245c2290446 0x2284004800d001e 0x88c14d82a10fc3) (w 0x2b2429542238376 0xe1e1c38068900b 0x9f2403c34b090d 0x17fc0c98ac5055a))) (q (q (w 0x170417282b9056e 0x2822438c5a50462 0x1c0b1808d098a 0xaec043816490eb) (w 0x169410682cb10ea 0x15ec52548c58462 0x2ac3bf85cb08c2 0x21d443b88c5011a)) (q (w 0x1f744388133000e 0xb2c10682bb0f3a 0xaf437985490fb6 0x170415b82b90bfe) (w 0x16fa462c5a50462 0xc1c1a385f70bf2 0xe541c9863b0c7a 0x1bbc378897712a6)))) (q (q (q (w 0x16fe25283bd09aa 0xe4c2fc87bd0d91 0x1ad424f834b0cb6 0xda424884110f96) (w 0xf5c26f84e5082e 0x160c2c285cb0766 0x1eec3e285c10af6 0x10463e387d50f9e)) (q (w 0x28ac4e685450fb1 0x1dfc14883310822 0x1d7c3e385bf10ee 0x1f4c46284f10e6e) (w 0x150c3ea81ab0fb6 0xab4035852d0a92 0xb2c37982b103a6 0x1eec3e28ac5041a))) (q (q (w 0x21c43e081330f9e 0xaec3ce82bd0fba 0xadc15c85ff035a 0x10462d282310b82) (w 0x21da2dfc5a50c0d 0x15ec1d985bf136a 0x10440dc85c90b9a 0xaec2ff87dd0f3a)) (q (w 0x170415c82bd056e 0x21c409985a50462 0x16fe30385cc8823 0x6bc17482b90ae5) (w 0x17de2d282310b82 0x17da2fcc0b90229 0x151458946f385ca 0x21d41488877094a))))))))) (q (q (q (q (q (q (q (q (w 0xd9c2a187db0356 0xad40e98ac706ea 0x169400580b90176 0xadc36782bd0fba) (w 0xaec3ce82310572 0x17dc208877f0f82 0x10441ef80de8f7b 0x1ef411885a50bee)) (q (w 0x17de156827e8823 0x1b3c2088193158a 0x8c437982b9056e 0x3c0c9827e8823) (w 0x170417282b9056e 0x1bce05d85a50462 0x1694521887506cd 0x8c42e687bd8016))) (q (q (w 0x21c620882d90b4a 0x21d6098834b1301 0x20ac0e980ff106a 0x2344a780770416) (w 0xecc1e884e5104e 0x1d9404884c310e2 0x32c20882d902c6 0x2c11885a507be)) (q (w 0x13963798133017a 0x125234cc0ff0d31 0xda434c882b098e 0x82c41381d3106a) (w 0x5941ed80ab07aa 0x2e400585a50122 0x20b43d18133017a 0x139411883b305b2)))) (q (q (q (w 0x104416c86f30f46 0x15241e08a4a8123 0xf0615e8a43107a 0x17342e5857b0f0a) (w 0x1e8c272882d0122 0x8c42d2841105b2 0x24615d86f30266 0x10cc2b982a10c01)) (q (w 0x169411885c105d2 0x64c165817887ab 0x170415c82b70bfe 0x24411885a507be) (w 0x24406f841107aa 0xf542d2823107be 0x130424840918822 0x249c505882b01bf))) (q (q (w 0xc1431e86d50e9a 0x20f441a857b0b86 0x3fc2ed430585b2 0x137c1b483811056) (w 0xc142e5858f07ae 0xb6441388350b82 0xda41bd86d4860b 0x127c41584c10922)) (q (w 0x152c2a18305092e 0x20f41ba87a302ca 0xaf415d82b10382 0x5fc1ea85c105ca) (w 0x8340358ac503a6 0xb643b282310b4a 0x22c01080850822 0x16941188195041a))))) (q (q (q (q (w 0x104416c8a43000a 0xf043de88768043 0x2c542e685cb0af6 0x169411882bb0f46) (w 0xb643c283d50266 0x840e889490822 0x2341b38a42860b 0x841ea85a502c6)) (q (w 0xd9a010c41105b2 0xf04521857b0bf6 0x8c4010882d02ca 0x1e141ea81330b4a) (w 0x8620882d90f46 0x8c401082bd158d 0xc140e881c70b4a 0x6e456340218576))) (q (q (w 0xb6415e8a430572 0x16940108ac50822 0x6e452140218462 0xf5416c80ab0b9a) (w 0x74c1058ac50822 0x2ae11885a50042 0xb6452181b90b7d 0x59411885a5158a)) (q (w 0x840e982bb0156 0x17fa010c41107aa 0x64c055c2b9056e 0x8c42e08ac5060b) (w 0xe0601085a506eb 0xab4055819304f9 0x17041c081c70ae6 0x8404885a50462)))) (q (q (q (w 0x18ac2118a048043 0x100c15e85490252 0xa844d4825f049e 0x246010895f0572) (w 0x167c52a87510c21 0x10dc23a43819612 0x173432689ab0c0e 0x18ac21184fb0702)) (q (w 0xa8415e82e90252 0xb6c2f04381856e 0x8de11e82b9046e 0x9fc01586fd0702) (w 0x257c15080910502 0x10dc32640918042 0xadc048423d81c2 0x265c16d86a48123))) (q (q (w 0x203407f86688703 0x207c40787a11022 0x292a1e0c2db103a 0x1e743e683d588c2) (w 0xb6c3ee877f0fb6 0x4cc0b283e10136 0x17242e6809b8af6 0xb9413f80490372)) (q (w 0x93c2a284f905ce 0x8415b809112be 0x8da1edc2bb0b3e 0xe0211bc2b70042) (w 0xf86004800d001e 0xf02208c1230509 0x257c16d84110902 0x273435386a08867)))))) (q (q (q (q (q (w 0x1f344c384818fb2 0x10cc3ee87db0f3a 0x1ea44af83810332 0x1e7424087cc8703) (w 0x1a82219c7dd0fb6 0x17b43c1848188c2 0x207c3d088111042 0x9fc21982db0322)) (q (w 0x3fc1a044e592be 0xb6c40787a11022 0x1f6448c88368683 0xd0c1a087cb0f9a) (w 0x15ec2c683b30af2 0x66c2e485cd09fa 0x167c4af84e50372 0x75c1ed860f0f52))) (q (q (w 0xf8415d81330122 0x167c11b85c10572 0x10ca1a0c021056e 0x1ea44af80db0782) (w 0xe0412683db0502 0x257c15c83e10682 0x170415b80910042 0xaec099859f046e)) (q (w 0xd060108af305ca 0xf441eb84fd0975 0x73e2cf85cb039e 0x1ae21c0c59f0c0d) (w 0x127c4e689d708b2 0x1e743ec877f0f92 0xb6c3ee87db0f96 0xf06296854b01b2)))) (q (q (q (w 0x16341e083810b99 0xaf40b08091039e 0x8dc2e082b907c2 0x167c1a08963056e) (w 0x137c4d141cf8042 0xf840e7864d130e 0x257c1a082e50572 0x8dc2e082b70042)) (q (w 0xa7c1f041cf8b3e 0x17040e782e90572 0xadc010895f0b3e 0xb6c36741cf846e) (w 0xae414f859b0683 0xadc010895f05d2 0x25144064381846e 0xf461278aa88783))) (q (q (w 0xae41a0c3410bc1 0x28221edc2b70042 0x202c1fa880d0996 0x1d3449388e90736) (w 0x127c16d85ed0c76 0x15140cd81aa8977 0x64427cc98709bf 0x20843d084bb103a)) (q (w 0xb6c40f8819101e 0x93c27c44bb853e 0x157c07c89ec89f3 0x17541a58245090a) (w 0x1f4c2d1899b0f8e 0x5fc0dc819b158e 0x1fca2a1c7d90faa 0x266c3e487d30986))))) (q (q (q (q (w 0x9142eb85d507ea 0x26e44af84e504fe 0x1f644e6863b0e9a 0x1f743ce87cb093e) (w 0x249c38789b90a86 0x1f644e6863b0e9a 0x1f743ce849f09f2 0xaf415d84bb0f96)) (q (w 0x257c0e783db053e 0x8dc15b80910042 0x18620e7c3810266 0xf6e296877f08b2) (w 0x26e425dca530ba9 0x1f644e6895f0e9a 0xa54063825a89cb 0x1d419886a302ee))) (q (q (w 0x9fc50482450f8e 0x1dfc3af84bb0e6a 0x129c3e681630982 0x18ec2c28583094a) (w 0x27344cd84e50c72 0x1f743ce87d90fa6 0x1f3c3df87d50fb6 0x2444af87c50f76)) (q (w 0xe0415d82bd039e 0x10d420644bb8042 0x130450f848f15de 0x18ec24b84a51022) (w 0xabc2ea89b90e9a 0x9fc1428245049a 0x205c2f684f5103a 0x206441087a1103a)))) (q (q (q (w 0x257c25d82db103e 0xaec15e81cf0122 0x12ee0d681830042 0x62c25d85a11515) (w 0xfb4395874c8977 0x15ec4e18a290c72 0x44c464848e89cb 0x203414081230886)) (q (w 0xc0c185824507da 0x26e428d85d50ba6 0x287c20b4543919a 0x1d3431d84a51022) (w 0x13d427285cf0a86 0x207440b880b0bda 0x207c40c88210f42 0x150e56385a30c96))) (q (q (w 0x11640bb82950c39 0xff419887c90d46 0xcd43bf875f14be 0x1f340b183d7082e) (w 0x160c24b84a5094e 0x1d3431c863b0b0a 0x60c0e783810e76 0x1f3c3dd87c5035a)) (q (w 0x1f1c04887db0faa 0x139c21943d785b6 0xc2c1f687c90886 0x26e428d85d30606) (w 0x13942e783d7119a 0x1f4c3e389cd1336 0xb6c3ee879d0fb2 0x2b1c32585a30a86))))))) (q (q (q (q (q (q (w 0x12ec0c681b90336 0x73c099809112be 0x8dc15d82b9057a 0xf5e0c180210702) (w 0xcd43e681a30d41 0x4cc3e3830b072a 0x2443ed83b30702 0x131c26482db0f92)) (q (w 0xb6c3ce81cf13de 0xb6c40b41a38576 0xdcc08f43358fa6 0xdc41ca8391025a) (w 0x202a03dc07b0616 0x2074406807b0812 0x1efc3ef88090f42 0x1a044bb89410346))) (q (q (w 0x4cc31c87590e9a 0x155c1c082bb08f6 0x840e7859f0da6 0xb6c410407b8766) (w 0x11643bf43718fba 0x299446a83da8813 0x1ec0d1857b0d96 0x1b4c3e487db06e2)) (q (w 0x27340e783d70b3e 0xaf404882db0fb2 0x15ec2b7407b8042 0x1ec2e685cb0a5a) (w 0x1f3426087f3066a 0x1f244e684090d42 0xb6c3ed879d0fb2 0xe0415d81330122)))) (q (q (q (w 0x1b4c11b82bd06e2 0x840e783d70b3e 0x3642a58ae280f7 0x167c0c18723143e) (w 0x204402e86a08347 0x1e8440e85ed0346 0x167c369807b103e 0x73c099809107ae)) (q (w 0xaf41b883810576 0x26a02ec021046e 0x167c2e485cd0c0e 0x1744c384f90372) (w 0xaf415b809112be 0x841c082370576 0xadc01082b90682 0x118425288e08043))) (q (q (w 0xe04172802080bb 0x1ee15c859a8043 0x1224221409192be 0xab4047833300be) (w 0x1a406c8411055e 0x2c34406827f079e 0x11642778a3509d6 0x257c50f8815089a)) (q (w 0x11dc08984108137 0x203c19d84eb11ee 0x26c37f8b0b092e 0x6cc11d8987103a) (w 0x7ac15b82bb0bc2 0x20541b8895f05d2 0xa020d1c615143e 0x10440918199144a))))) (q (q (q (q (w 0x1b407e81308247 0x48c40680cf144e 0x15f4407881911ce 0x178424b849f0952) (w 0x1f7c15b865d0c72 0x19dc33188091026 0x187439e89530e8e 0x158a036c7631036)) (q (w 0x169c40583350a5e 0x1b20e7c9630e1a 0x1efc010895f0572 0x57e2d6815e80db) (w 0xefc297880b102e 0x15f44fb85b90766 0x57a0e7c1cf1032 0xbd20afc815079e))) (q (q (w 0x29c019831500ca 0xefc03b80a9072a 0x14bc40b815f1016 0x19cc4bb88d50c36) (w 0x73c394871d0e42 0x287c40488130f7e 0xce401d415f901a 0x28ac29681c10a4e)) (q (w 0x169c40c818b0afa 0xee0cd89870c9a 0xad424f8113101d 0x1a344a982450c76) (w 0x2064063873d03ae 0x14bc54b83890c36 0x48c002803b066a 0x87415c82b70bc2)))) (q (q (q (w 0x1174406815f0422 0x1b4226845908c6 0x5840b187a10ec6 0xdc4010881b0346) (w 0x257c40488130fbe 0xadc27f403b8122 0x10ac40e819107da 0x187439d8941149a)) (q (w 0x20344078459019e 0x1efc01d84c30982 0x2a7a01dc615143e 0x1efc3c1803b026a) (w 0x6f44c3868e8077 0x295c036c1810366 0x2461508a1f0572 0x280440780ff161d))) (q (q (w 0xabc065840d02bf 0x9fc142880d049a 0x6e4226846b09ba 0x2074315858b0c6a) (w 0xa8450f881509f6 0x64615d87a1056e 0x261c06b847112a9 0xba415b85e10322)) (q (w 0x24615080910572 0x3e428b88d30261 0x202c541852f00ee 0x1c340b680cb066a) (w 0xa040c6819b09e6 0x261c2a284f90bce 0x207c3df895f049e 0x2aec03889ca81af)))))) (q (q (q (q (q (w 0x198c3408131023e 0x203c24f863b0eb2 0x3e405c89970226 0x32c40488130fbe) (w 0x13d4190863880e3 0xc2c4c141a38afa 0x48c40681cf88b2 0x32c03882b503ae)) (q (w 0x15da038c1ad0502 0x8de1b288230b3a 0x3fc24f89f30781 0x192c11b880f081e) (w 0xab413d899704ba 0x202c038824d055e 0x13f40cc8a1f0e1a 0x14bc0d188190336))) (q (q (w 0xcd440d881d031a 0x257c3df83710336 0x1c63b18133103e 0x3fc24f87f70261) (w 0xabc0658237101e 0x48c13f828503ae 0xc2c4b083c28247 0x48c4068459019e)) (q (w 0x1c3440580770662 0x202440987df1036 0x48e0d68133103e 0xf1c22c845d0621) (w 0x239400e836f077e 0x235428a85590b6e 0x1d4c466870f135a 0x68c31c874d0eaa)))) (q (q (q (w 0x48c40c857d09ea 0x257c19a84fd0a5e 0x204c3df83711036 0x149a00ec81d103e) (w 0xe542db83030a5a 0x1d343aa8977135a 0xefc03b81238c72 0x20640c5880b0afa)) (q (w 0x203a17ac5a70b5a 0x130c260880d07ba 0x7417a864d0623 0xa5406b881d00e2) (w 0x1e842f087630f06 0xadc2a0813302c6 0x206c15c82e90576 0x207c01d8289143e))) (q (q (w 0x257c1b887bf0122 0xb4070401d8042 0xbd432685290986 0x9fc1428763049a) (w 0x6cc11d81bd130e 0x206c0f582b70bc2 0x1c64af87bf0042 0x16f217ac8f90729)) (q (w 0x254c4d6863b0472 0x26c472873d0e86 0xb9c15d87a10622 0x1c419a852f0422) (w 0x207c01d8289003a 0x257c1b887bf0122 0x13b204dc0211036 0x8e62dc85bd078e))))) (q (q (q (q (w 0x235447289c10c71 0x8e438f872112a6 0x8e614a852f094e 0x18dc472845d1381) (w 0x1c7c390895311aa 0x6cc04d87828623 0x7440e809302fe 0x20642d485708137)) (q (w 0x16e42b1857d1016 0x1e0c14c82390622 0x7940f681610f42 0x13f404d82430a02) (w 0x84440488130fbe 0x7403883350a5e 0x24440f803b0512 0x206c4af83710f7e))) (q (q (w 0x261a04dc0930042 0x1c1a024c0490366 0x295a11cc5d308fa 0x1d8c121c23b046a) (w 0x7403880490136 0x24440f803b0512 0x763df837112be 0x90c01dc07b05d1)) (q (w 0x17b440e404982c6 0x6cc0368987103e 0xee01d82e30a02 0x257c4c3860d01ad) (w 0x17b440f406d9036 0x1784036881d0322 0x1d8c2f582b9056e 0x287c024803b0266)))) (q (q (q (w 0x257c1b887bf003a 0x12401d82e50042 0x257c1b88a1f003a 0xb8c055401d8042) (w 0xa841e8850905e2 0xbc42b9403b853e 0x17b445240498a12 0x113a036c8a1113e)) (q (w 0x3c35b892d0bda 0x1c60368009001a 0x1c203dc34f02d5 0xa7c150829b0572) (w 0x2742048c01d0076 0x22bc45b861b09ea 0x22f446188c10d8e 0x35e2d889748137))) (q (q (w 0xa8445082230ae5 0x254c11c8a668323 0x1cec39e870f1372 0x226c29784f50c36) (w 0x227c452887b112e 0xb8c2b94223913a 0xa240108a5d0446 0x64426280910076)) (q (w 0x8e600e82b90b62 0x143411181d30ae1 0x2343cc424389fa 0x15cc004800d045e) (w 0xa2401081910486 0x1aea0c8c29f0536 0x1adc35586b1152e 0x24006800f125a)))))))) (q (q (q (q (q (w 0x90c11188a08487 0x8411c81910b56 0xa7c150829b0512 0xae4048801d0076) (w 0x3400781748323 0x6420bac5090012 0x6842aa419184de 0xa8400e80210322)) (q (w 0xa6c14f82b902ea 0x299c1c785b68323 0x1c3c4d682238a2a 0x186c39d8743119a) (w 0x225c2be84f50a5e 0x2274450889f114a 0x16c4121889b10c6 0xae40c885af0b56))) (q (q (w 0xa8414f803b0122 0x7401082890536 0x2460c681a28077 0x26b447789dd0445) (w 0x9fc12285d50e62 0x1c444f84f50122 0x218c297857d14e6 0x228445288971136)) (q (w 0x16bc0c4850f113a 0x24617885b10b56 0x5ba0c8c2470805 0x8e60068223801e) (w 0xa0413f802b056e 0x8e2048c0910322 0x9fc015860b04ce 0x2444d481910502)))) (q (q (q (w 0x107c27d40918572 0x9c4316831b0473 0x246c2ec424388d6 0x22b445a89eb09ea) (w 0x9be45d88bf1186 0xa663bb83bf10d5 0x1d3413489b90bae 0xe9a188c63b0afa)) (q (w 0x26b409885b701f6 0x1cd4398830f0cc6 0x176414a83bf09ee 0x1dec437809b09ea) (w 0x228c46087b90f36 0xc443ee880110be 0x246c2eb409b84de 0x22dc4df88b2862b))) (q (q (w 0xc4404d88ae8643 0x26fc45c409b8642 0x22e204dc09b117a 0x171a188c8bd0bda) (w 0x21ac28289eb077e 0x17b442e87fb1166 0x3ec2bf89c88643 0x247c09885b711e2)) (q (w 0x1cd43988663135a 0x17bc27a83bf0bb2 0x1ee443788af116e 0x1f74400885f1182) (w 0x141c56e83110642 0x1c1a04dc26f0136 0x1d8445385ed062a 0x26fa18ac52f0d8e))))) (q (q (q (q (w 0xc5445e88b90622 0xc04195826f0136 0x1c642488497095a 0xfb421a843f0dba) (w 0x1d24474409b8196 0x1ecc4588311093e 0x22f445d888110d2 0x282c3d7426f8fae)) (q (w 0x13d43e9887d10ca 0x21fc07f8130862b 0x175219ac7d50f62 0xefc1344315862a) (w 0xc543b0877710d6 0x249c4dc83350afa 0x18ec3ac874d0cc6 0x1e5c1988320862b))) (q (q (w 0x1d84455877710d6 0x3fc4b84321917e 0x22d443687b7110a 0xc5419089cd0bda) (w 0x1edc24f8884862b 0x242c34a81688643 0xefc2be86a30346 0x21fc198852f09ea)) (q (w 0x21f442c887910c2 0x129c254876b0f1a 0x17520b4c5ed093e 0x13d41df857d14c6) (w 0x1e9c3ae87b10a5e 0x5a62f681690f5e 0x5a43da849f1105 0x21d20b4c3150642)))) (q (q (q (w 0x22dc44380ff077e 0x1f743dc877b10de 0x26c24a826f02d2 0x38401f80570486) (w 0xaa40358025011a 0xab4122824d0196 0x4cc0b08163055e 0xba44c3827f050a)) (q (w 0x60c0d682290326 0x16ac2d880910302 0x74010864b0b5e 0x82200ec03b04d6) (w 0x1a043ac4091860a 0x26e03189eb023e 0x60c11482ad0121 0x5a61e588348123))) (w 0x14bc2ea89bd0b71 0x24389ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,133606435250206),(12,1085495067505451184),(13,9298240000218438680622),(14,9298235497168567197742),(15,125730867955240634914242567),(16,1974465),(17,1121502422369714342),(24,4868347825002214209357479223574558),(26,693282995252667918627511648273),(29,9298172429181061095470),(30,13356040329),(32,16617053857906804222867419894030376966),(33,342298863333408781),(36,68613661539609205741576364),(44,8781442908837834277003),(46,309521584107469916310260129817),(54,1135043461781430389),(56,76171477310752275358351477),(57,12322816898391328563207),(58,113259361722383),(60,279805581965369832402776670225),(61,2170413444786730120627591636467718),(62,247603725590029681966163705866),(63,12322888959833724805134),(71,113261375783055),(72,8781519474431156936873),(77,2535581007247497377216003957800977),(85,8781677105915471716520),(87,3514715),(90,4605259070036403376382635194481843891018940450),(106,12618090908207934595091),(107,15101190319),(108,1013422079767593006),(111,1013430877135913114),(113,1058466322915647686),(114,8818512056613516525702),(116,7261830578286269596016752739024902),(130,623994928667413969166757707983),(145,38386042613893747362376040610110496782),(147,1117024664621293736),(148,1121523865061171383),(161,123154966519841),(171,36574175471427282584936465),(172,53330676293662),(173,16443654365),(175,20280677075272578413384448996602813945916785139734),(180,15704965226),(181,19948973322278186973741062),(182,116009685147786),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124806650757288),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,69520355895311878990446726),(197,16242262243),(200,1026921332368310440),(206,614090803816416130059610947782),(209,309520072913373995512789524518),(211,1044958273215070297),(212,12322934001327489499150),(213,15705358563),(215,1491104),(226,1342097980676988938),(228,5050926655077125077272603241701406),(231,299612925378793142669138927638),(234,1062978716488294539),(236,1053937981860438154),(241,15975366782983527022604),(244,869295345208991904),(258,8191183131675536310415),(265,215426352766793142379607146513),(267,123616834470152191827386402),(273,68915413320611904489603206),(283,41875550227429857472329841547200905355),(284,1135041812513841332),(286,1071976018460426374),(287,869295345141883040),(288,999919527894007947),(289,2454458798891753094050231674617904),(293,15772401839),(297,1080981022584717456),(298,8929093426470473384082),(301,15975402816179129434132),(302,9298240007917839073450),(308,37783212016548400826384464),(312,343046002986612182106297226791240108458128),(313,34155733468823776454246414),(321,1040432130981970062),(326,13208337187768711700559),(332,8929151952371149840465),(356,106114147655710),(357,1071953480082833547),(358,297137346941367964621597106216),(360,1139547611097038878),(363,108207790133540480881049630),(375,12765709898993713258522),(376,16040878255),(377,1080992019110232241),(378,1661872248266997774),(382,8781708650907428405454),(383,9335174029561080512725),(390,72846562218808183874715694),(392,9298249016208954138736),(393,7932924193449306013726),(395,203967796510828),(397,70428415494743934782554318),(399,1116992769119412278),(401,1873554626503786534),(402,871581726675783695750366756894),(408,36573806428446221117038606),(411,72239774645400428595101722),(413,1013431976714641568),(418,1121521666642092236),(422,1135041812513890484),(424,12175256455500821782538),(425,12175328513094859710474),(426,136904768422005),(427,1121502422503882782),(428,34760233285634986286137366),(435,1071984816164249742),(437,589330189051624733917454647434),(440,16912859260),(442,8892402606354472493226),(446,76171182144862937689718954),(451,995390086119030925),(460,1040450275608510671),(461,12765709898993713274909),(463,1035943925054292115),(466,1860030631871299598),(471,4827792908710909820252891741536394),(476,27808651514382943346966542),(482,13577348635934058946608),(486,3039579),(487,1026944424327389391),(488,9298276039463032791223),(489,255044967790932805512935505942),(490,37783396461465087638741017),(492,589330189235921020824535269543),(494,309521584070549423607439925273),(495,1071953480082710663),(496,1026919682765324456),(498,106114550038574),(500,1080987069898670224),(501,12987016787981905813536),(503,1612380482799722594),(505,1044962122311327951),(507,76170591776981236353024093),(508,1080992019110232231),(509,113811266068619),(511,129758144315567),(512,1040449725315760270),(513,1026919683100868776),(516,66526426882078),(517,1040428282691272873),(523,1085492869623087313),(528,68916963058810219499421850),(536,9187577558973266985127),(537,76171477310776463539306526),(541,1040455773166624934),(551,8929034874177625145458),(552,968374537145409671),(555,9150670557827942441133),(562,9297942706013082640430),(563,1121521666105204940),(564,1026944424662982860),(566,309519165923820841466545766479),(569,76171514204269013099806900),(572,41210997049530320405625330495590383763),(576,37783396497493884657704985),(581,69521647212432485109850214),(590,202868284883052),(592,1491121),(593,68915892971992665942253714),(601,11252964273515818975266),(603,12618009843415447429145),(604,999917328870326343),(606,4612208498113818263600),(607,8781690634856295686279),(616,7896026172012156600345),(620,6494042137350181625991),(621,100067639132328),(623,5111781311830583937523975525310631),(624,297140974714950986839901093940),(630,2535581007851665260734022372622370),(632,71937727887666722817318942),(636,623996742166819328860989325481),(637,1135041812513849524),(638,16242229475),(640,72542670448848202592682128),(642,2535600817311215543840439949131810),(652,309519165923762277076787503121),(654,846823226904325103273606823958),(666,279798327856874156190974746638),(668,29319808829438021958082586),(670,13282196222757367775272),(674,9298276039463032750258),(679,1878069772211347548),(680,1080992019110232232),(681,623996741945458426917663637672),(682,74962256325246109491724454),(688,101167352135815),(689,13577312602188029493265),(691,8781442908838840983698),(692,999917328870269063),(693,309521584070648513799190675530),(709,75264635309063060177035447),(712,68010305429942714233929862),(713,3894579199952133019351631326871566),(716,1080994218401956012),(717,7121276478999942758446),(718,1135039063399170220),(729,1562792506373488654),(730,1589839396059635804),(736,132507124932784),(738,8191327261708562120734),(750,134705611301043),(752,810743601982406702),(763,101167352078502),(764,981870491076845706),(766,569519521424225365398324953222),(767,71939498793112749145948328),(770,614091105974070521880817033383),(772,1589839395522699356),(773,75264635363083714307678375),(775,1135043461982863540),(777,130848326893598),(779,68007981005049546466902045),(785,36573843362474464784089110),(794,1121530462130938039),(799,1094495120404332698),(800,299615645461891783585207615510),(807,14351864145614343323654),(808,3121521),(809,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,1661864000386105376),(816,1715986363503575072),(817,3547423),(818,190773656911964),(819,14499591230488700059682),(821,3350797),(823,788210208870621214),(824,3514641),(825,3547409),(826,3514649),(827,3547417),(830,3416349),(831,3514653),(832,3547421),(834,999920078252826651),(836,129204361674894),(837,14647165183078376472610),(838,15385107005820423782420),(840,279805582297415733729370046486),(841,1071970522513064075),(843,100616455241875),(845,3350827),(846,7121168354119737008158),(847,788223404620783751),(848,4612208489316382670877),(849,14942313105852063088706),(850,80273610948638),(852,3547457),(853,1035908187906162790),(854,1040449725382910154),(855,1573046),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(861,1053922586415644778),(862,37783396492986990253768733),(863,12212194982943049449538),(864,117657878806671),(865,15385147569556775780426),(867,9298276032309361516649),(870,67404403669590202182320266),(871,98967590600734),(876,824256049930616982),(880,8191345276104118845470),(881,12802184519386679918606),(884,1121520017039089872),(886,8892402596457995182222),(891,7084297404314104045593),(892,122609438769182),(893,123706736386193),(896,25942769225118331541927407547180849387806027554822),(897,309521584107551012444399435864),(898,7637740267719808303134),(899,114852565094406983399596124),(903,3383659),(904,3416427),(906,133602609111123),(909,963871487609421970),(914,29319808829433623911571482),(918,1616856045618741298),(919,8560262133286209257536),(923,932341339932188702),(924,9187523484988258820246),(927,70124449834157238676676638),(928,1544778107864006670),(930,8892402596458196713614),(933,9002839832431151603742),(935,309519165923820832119824400454),(941,8966171562752638926986),(950,133602676392070),(960,80273610948632),(965,4827778040735130712100415426609286),(967,1008859097451470877),(972,71939498851661743459262606),(975,15503966415),(980,1135030266030686301),(1008,1116991675178483832),(1010,1085466478122491934),(1012,864771402066083904),(1013,927821796849270862),(1014,963869287847886934),(1015,981864992377716826),(1016,1008886590141939808),(1017,16175128798),(1020,3039567),(1022,1085498367919333552),(1023,601710796931258440068520034334),(1025,1135006073687965820),(1026,71939609680763667063554182),(1027,12765628834200420999194),(1081,15973703887),(1082,2170443156859309796560849382588430),(1083,15033876576),(1123,12987016787981905403921),(1126,3383655),(1127,1117024664016519257),(1128,16643981377),(1130,3449209),(1133,4612208489316382646289),(1134,34156139369260888915304480),(1135,284755528881373903497283764246),(1137,299615645461932312132019552281),(1138,13872496542763753201752),(1140,104576695564619044209549341),(1141,36574175471427834488602680),(1142,36574286196931022469922886),(1143,3481959),(1144,12322888955985366491143),(1150,1860035030454779926),(1153,12987016787981636935697),(1154,1661872248267030542),(1155,1715922041670615066),(1156,3023207),(1158,309521583996834513706558095408),(1160,8154325639884241059904),(1161,8781695141208057634991),(1162,10537107520),(1163,3121505),(1165,3121523),(1166,3514721),(1167,3481935),(1168,1085473625417785504),(1169,3514703),(1171,3383643),(1173,3121499),(1174,1134987379708313724),(1176,29319845722928921511723030),(1177,27808651554922487624187926),(1179,1076465869292830766),(1180,5111783787408652626005323712725159),(1181,3449175),(1182,8265010640916843823248),(1184,3383639),(1185,3088727),(1187,36574286084332233813327894),(1188,100065357152390),(1189,103367400792108542938767439),(1190,32342344752912628822712334),(1191,999920078253867155),(1192,2892119),(1193,3416445),(1194,9187573042176412975271),(1195,9298028306845622304814),(1196,1878051077896093722),(1198,1490991),(1199,1491118),(1201,15973753047),(1202,133606032556210),(1203,1071985915743035558),(1204,309519165923762284772831928334),(1206,13577366650333038239821),(1207,14899863727),(1208,37783101309053563839307802),(1209,73148535482366097423524041),(1211,3383631),(1212,8670987648019868278922),(1214,3416411),(1215,36574286205938771480215602),(1217,31435871735624143372337174),(1218,579423041886100374585972310154),(1219,133603012305062),(1220,529900599740840194487313678350),(1221,1044962120432017583),(1223,5111781309110205695449041855774750),(1224,8929088872837496332352),(1225,1573038),(1226,13208413754460270542886),(1228,4340945744509329376183600873127950),(1229,1089999759597133854),(1230,8265123215508995563547),(1231,1508768004824498224),(1232,999917328065019987),(1234,614091106047893552814687125672),(1235,8781519474430888452238),(1236,16711983288),(1238,3481969),(1240,130857655943341),(1243,1094498968963571890),(1244,3383667),(1245,70730351788228314701971594),(1251,76171514204269013838307544),(1252,2028448957264014187361744988487686),(1253,16616688715103144019930474951534026758),(1254,1135043453391888414),(1255,3416435),(1259,1711436585998639196),(1260,1071985919098314891),(1261,1071985919098216587),(1262,3481963),(1263,130853629173902),(1264,932341341543014542),(1265,1103514963975757970),(1266,5111783787408652626005325860470993),(1268,71939646493174924548374592),(1269,1711436585461702748),(1271,16175161566),(1272,69521425950599287017750671),(1273,69521425950599287017750662),(1274,118209782268051),(1275,13577366650333239574576),(1276,3449191),(1278,36574286156395326617550880),(1279,1121530462130856117),(1283,1121523315305275561),(1285,104576031414278396255133725),(1286,1116998273120764077),(1287,8929300621744508846250),(1288,1697914241036337190),(1289,76171514204269013838266580),(1290,13872496542762007986201),(1291,9002983991055238496320),(1292,75264635363109006095352008),(1293,1121515066820534441),(1294,69519986937908557633470598),(1295,123709353738286),(1296,5111783787408652626005325860470984),(1297,106115020226720),(1299,3122240455364105195389349438561857214248787978),(1301,4612231017761222754360),(1302,8966117537701804040339),(1303,133602072543379),(1304,864790096045736000),(1305,133602945056918),(1306,1013431976446238880),(1307,9150598492536249622688),(1309,133602945089690),(1310,614090803816416130059611087046),(1311,106115221528736),(1313,106115087269942),(1314,977398780709625990),(1315,12987016787981636993041),(1316,34155991763778151360233489),(1317,4612172460519363706909),(1318,12618090910408166268950),(1320,7084360468456138932288),(1321,101167352037427),(1322,133605831098551),(1323,869290397138223150),(1324,13208904641871515795486),(1325,106114550399022),(1326,15772401871),(1327,70730351792736862400528588),(1331,13356005721448725102666),(1333,29319698144468883111936022),(1336,8892118868581959295122),(1337,134156727894199),(1338,1135012671227568284),(1339,824252201505603735),(1340,1425565),(1342,98416425255046),(1344,16175055023),(1345,1094503914349478027),(1346,1040432681274695830),(1350,134156727763127),(1351,12987052816778924392473),(1352,240188175867049786649616834577),(1354,1094503367748239538),(1355,37783396497502685784498232),(1356,75263602093181567148851248),(1357,15369437304),(1358,125908511481958),(1360,1049460773398061206),(1361,1121530462130847905),(1362,226507784880236),(1364,9298276039463032791218),(1366,1071983720074961031),(1368,3514711),(1370,599230082477750450636423577739),(1371,999919527356743773),(1372,1711436585663078507),(1373,85837127803393394184757267),(1374,783712103579369505),(1375,13651113095330943262770),(1376,999917878962176135),(1377,8781650092016033906769),(1378,1085464278964977830),(1379,76171219038350535755694252),(1381,8486466149785069477952),(1382,1071958427885191337),(1383,13577348635934797389872),(1384,833262149740863630),(1385,1080977166776803345),(1387,896317493198766215),(1389,1121523865061089449),(1391,1099011915781652655),(1392,616567892894588977933727752392),(1394,29319698108434585984573454),(1395,8486331036855090659496),(1396,15503966383),(1397,614086269754247217548078219464),(1400,13208413754460270772294),(1401,2072750),(1403,279803768687284843354467311642),(1405,869295345343209638),(1406,8781695141208057634985),(1408,12986944725439192760337),(1409,1058473471284658342),(1410,15772475614),(1411,8929205985121787617370),(1416,16107618416),(1417,5111781311525474403186864887676953),(1419,12765628834750780792858),(1420,1121502421899878560),(1421,3121495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9be3ce82d90f45 0xaa63e582d91055 0x20ea182cae91065 0x1f6218ac8390bda) (w 0xc5618a82d9139a 0xc52190c96f12bd 0xb643e343158c66 0xc7c4144335904e)) (q (w 0xce62128a20863f 0x1a741df82d90ec9 0x1abc0108b11035e 0x1dc06781308683) (w 0xb643b287851052 0xe06133862c86df 0x1f243e9899b0519 0x1f4c16c8832851b))) (q (q (w 0xe3e22c86408713 0x1f6c3e4829101a6 0x84588877f0f82 0x131419a43a78d5e) (w 0x1474216864d0616 0x257c414831f019e 0xaa21e0c2d90f0a 0xcd42f18a0b080a)) (q (w 0x16ac2d882f102d2 0x249c1e084c30c9a 0x14bc2db871d1282 0x1abc0108b1112be) (w 0x13821e0c2d91076 0x1064175832d0a5e 0x146c28b863b04b2 0x1a04477874d023a)))) (q (q (q (w 0x121437586e7124e 0x25242e88a2f01f2 0x127c0c6838909fa 0x9bc104840b032a) (w 0xadc15d82e709b6 0xd8c1af82a90572 0xd0c2c381af0266 0x74c2b884f307fe)) (q (w 0x15f40b485ab0af6 0x257c35780211622 0x21dc57b82a884b3 0x28bc0b180f90222) (w 0x65427e808d1292 0x82c10481d50816 0xaec17384db04de 0x6bc09982b9056e))) (q (q (w 0x15c435780211622 0xffc1a185ab03a6 0x9640cac33512be 0x2c442bd857d02d2) (w 0x21da12cc6af0042 0x6a4175c34102c6 0x8458881af0726 0xeec17541a98d5e)) (q (w 0x1abc0108b11035e 0x130c1e083a685d7 0xaa43268431093e 0x14c15a80df0bba) (w 0xbac12c8163011a 0x9c0d782e5066a 0xaec137820b0412 0x6542ce83850aca))))) (q (q (q (q (w 0x136c20584fd0712 0x16ac15c837d056e 0x18cc357802112be 0x18f448b83ea832b) (w 0x9bc0ca8877094a 0x2c440d781330576 0xcd4357802104b2 0x6560d786af05ce)) (q (w 0x105428185310d7d 0xdcc02282ed06a6 0x47424284830a2e 0x1a0449388cd023e) (w 0x127c31e87590e9a 0x28bc07c81110552 0x13cc205838909fa 0xdf426d826f1292))) (q (q (w 0xadc15d808b031a 0xfec10582090572 0x16ac0ca838d0942 0x4cc4af86330aae) (w 0x1abc0108b11035e 0x3042f4419584b2 0x25243b68a2f0683 0xf641fd820b0116)) (q (w 0xadc0ca85b10412 0xd4e4af86af0572 0x266c27a82d91071 0x1a6c35a435f82d2) (w 0x714281853106c7 0x10542ad81df0a2e 0x120c1b9804505da 0x1c3c08f811d090a)))) (q (q (q (w 0x1d343408927119a 0xaa424f89eb0eb2 0x4cc4ae80f90222 0x1abc0108b11035e) (w 0xd8c0e2404584b2 0x47424181df082a 0x77e02682ed023e 0x3fc23f85d90fb1)) (q (w 0x12520efc34903be 0x14c40ef42ed8992 0x23344dc85170a06 0x1d643a68681124e) (w 0xbb4154849f13d6 0x6bc099895d0686 0x77e35780211622 0x21dc15484c5129d))) (q (q (w 0xbb624b84a5093e 0x1c3c2ad81df14cd 0x30c17689eb0e9a 0xd7c02282b5048a) (w 0x9640108b1106a6 0x8240c6819502d2 0x16c4105808b1292 0xe2415d826f07f6)) (q (w 0xae415b84db0816 0xe22022c95f0d5e 0xb9c02241df9336 0x5aa022c6af035e) (w 0x15742dd801703ba 0x1c3c4d681a90722 0x1d54081810112ee 0x127c4f589710e9a)))))) (q (q (q (q (q (w 0x1abc0108b1112ba 0xcd41a582eb04b2 0x5e0ca8169008a 0x272a080c2bb0d5d) (w 0x47c08e80c5018e 0x11c02581a88207 0x424001867a808f 0x18bc22680f282d7)) (q (w 0x2cc0628121013a 0x1f6c081804702d6 0x102c1c4852f11e2 0xb9415c82b709b6) (w 0x21dc0b1875f0efe 0xfac10881b10a5a 0x26b448e85bb0b6e 0x1d5c33b868112ee))) (q (q (w 0x27ac3ac874d0eaa 0x2c440d7813312be 0x5a412c86af0042 0x11419a82eb032a) (w 0x9bc00b87cf0f76 0x1d3a023c7c50202 0x10143a587c90616 0x102c12a83890bbe)) (q (w 0xb9c26d83430186 0x37c24782e5056e 0x6bc4af82b50572 0x5a435780211622) (w 0x11419a82eb032a 0x21dc24b80170552 0x4041378047094a 0x1ba418a40c38f8a)))) (q (q (q (w 0x21dc24b8195051a 0x4041378047094a 0x254c31c871d119a 0xcd417585b70e3e) (w 0x1abc0108b11008a 0x10142f141b184b2 0x1f2418580b483bb 0x17ac0d885d103ba)) (q (w 0x1c7438f89530c72 0x1abc0108b110b6e 0xcd4175816904b2 0x5c15487bb008a) (w 0x4041378047094e 0x65428881ab0f8a 0x31404c80f2816b 0x19dc4d686590b76))) (q (q (w 0x262436f86db00de 0x1f2406982cd085a 0x14cc3ed86b50dd2 0x4cc05a852f0a62) (w 0xbac12c80211622 0x1f3c3dd8045066a 0x129c25484970f82 0x21dc3bf81630ebe)) (q (w 0x4041378047094a 0x1be0d786af0f8a 0x1bc04ccae90fa5 0x21dc4af84e9089a) (w 0x4c0238497094a 0x30c08881131292 0x40413780170552 0xb94317406f8f8a))))) (q (q (q (q (w 0x2d63e88301067a 0xfb431c8b1b085d 0xdec50c848d0bd6 0xe9c18580b505ee) (w 0x1f240698ae90712 0x1f4419a825912be 0xaa424b877f0f82 0x1bc12984e7002e)) (q (w 0x11c252887702c6 0x6bc3e2810104de 0x2d63578021008a 0x28aa079c4051581) (w 0xc543ed852f0522 0x96435780211622 0xe244f281b18f82 0x257c319864d0b5e))) (q (q (w 0x3cc3e886af0042 0x1bc2738253016a 0x30c08881131292 0x5c15480450042) (w 0x129443b877f02c6 0x1f14080826f008e 0x21dc26081af0d5e 0x5c1548047094a)) (q (w 0x11e3e2810104de 0x24ec1b78685085d 0xe5436886cb0cc6 0x20a4067876500ee) (w 0xc12037c2d90f0a 0x257c414806f0616 0xaa426082eb0266 0x1abc0d78163002e)))) (q (q (q (w 0x9bc24b8045066a 0x11c16c88250202 0x3f407d865880df 0xd3c0e2855a816b) (w 0x16dc0d482190a26 0x1c444d6891f0b76 0x2c444ae86830d0e 0x30e17586af0042)) (q (w 0xd3c41c856b1075 0x1964202844d08d6 0x32c066844b0892 0x1a6c05a80c30262) (w 0xc0c183830f0d6a 0x9640108b110266 0x20bc3f1819502d2 0x58c3b280770f0a))) (q (q (w 0x12a40228335035e 0x1bc5748389094e 0x9bc00b82a90982 0xb6441286af0202) (w 0x9c2061c95f008e 0x14bc0ee883b08d6 0x18e42db85eb0a5a 0x1b244bb89530e3a)) (q (w 0x2c4431980c3072a 0x20c417582590042 0x6bc0b1876500ee 0x6ac1c48045066a) (w 0xaa4260806f15d2 0x1abc080826f002e 0x257c02382d9104a 0x11ac3174017832a))))))) (q (q (q (q (q (q (w 0xc2c29788291076 0xb94521840b0712 0x16ec2db82110a5a 0x1d544bb89ad072a) (w 0x1dc00b89eb0e9a 0x6bc4af81630eca 0x96435780211622 0xcd4175819502d2)) (q (w 0x5e02382d9008a 0x21dc252860907d5 0xcd4080826f002e 0x4cc0ca8169008a) (w 0x1abc0108b11035e 0x1e1426584d0802f 0x16c43b28087075a 0xd0c19a83b30792))) (q (q (w 0x15741f584d509a6 0x1d343ab870f123a 0x2c440d7813313d6 0x70c12c86af0042) (w 0x257c00b81d302d2 0x129415d826e808b 0x257a022c6af008a 0xefc023c33501ae)) (q (w 0x2c440d781630eca 0x11443b86af0042 0x20cc2d7852280df 0x13cc21783030a26) (w 0x4c2061c8290a5a 0x1252066c11f012a 0x33407f82a90982 0x20a406780c307da)))) (q (q (q (w 0x9bc3e0813312be 0x1e140b1876502c2 0xcd2061c1af0d5e 0x18fc06b82a90696) (w 0x130c574838906be 0xd0c0b4895f0186 0x156c2ae85bb0b6e 0x1a044a0870f135a)) (q (w 0x1d643a687550cc6 0x9640108b1113d6 0x5c0e981690386 0x1abc022887712be) (w 0x11ac50940c380de 0x18cc20283fd062a 0x1d3431c848f1062 0x1c3c38e85b70a5a))) (q (q (w 0x130424883430aba 0x30c24f82a9092e 0x11443b816104de 0x74c0b481c3035e) (w 0x1bc12c895f002e 0x33635780211622 0x10ac2268629063d 0x17ac0668829019e)) (q (w 0x1d342db86390a5a 0x1c4c387893b0e3a 0x123c1a183ed0aba 0x127c15484c10922) (w 0x8458880c3092e 0x74c0b481c304b2 0x9bc3e0895f002e 0x11443b878502c2))))) (q (q (q (q (w 0x11603781af0d5e 0x1be331806b0261 0x11600b82b10089 0x9bc3bf80d10205) (w 0x1abc26a887702c2 0x1eec3e281af0266 0x77a061c2d90f9e 0x34c3e48ae9136e)) (q (w 0x1304248877f0566 0x129424f88770552 0xb644af801703a6 0x33624b84f3008a) (w 0xaa4263810f0921 0x21dc06984990f92 0x33413781610efe 0xd0c10e80c3092e))) (q (q (w 0x24742ad855d0b76 0x1d5c340870f135a 0x6bc3ac874d0eaa 0x96435780211622) (w 0x5c0e981690386 0x30e02282d912be 0x7740d8846b1545 0x1f2457483890356)) (q (w 0xaa4260877f01a6 0x9bc252849f10ee 0x27ac31c85eb0202 0x1abc0108b11035e) (w 0x5c0e9816904b2 0x33602282d912be 0xf2419a80d710ed 0x6bc06680c30d3a)))) (q (q (q (w 0x257c35780211622 0x472061c04505b2 0x27ac07387590d02 0x9bc3bf84a51496) (w 0x1d7c0b1815d10ee 0x2c440d781330186 0x5a412c86af0042 0xb644af801703a6)) (q (w 0xddc02040c3808a 0x1a0448e812109aa 0x116c07387590eae 0x292c06889eb08be) (w 0x21dc137877f094a 0x6bc099816302ba 0x96435780211622 0x257c00b81d302d2))) (q (q (w 0xb643e787bb0f8a 0x10606180b3008a 0x130c1a583210669 0x3440b287c902d6) (w 0x1eec3e281af01a6 0x12c02282d90166 0x3343a6870f0aba 0x5a412c81c30082)) (q (w 0x30c4af801703a6 0xc33d8107022e 0x1574025877f01a2 0x2cc066874d0e1e) (w 0x5a40e182590186 0x1f144af801703a6 0xe02282d90f76 0x195423582191531)))))) (q (q (q (q (q (w 0xa2c148828f0fb6 0x10ac51387c90512 0x1f1412c80211622 0x19d400187cf0f76) (w 0x11416c875f1562 0x1abc0d7811702ca 0xa3c07687008083 0x8640f140b38516)) (q (w 0x16ea061c6551396 0x3c4090809f013a 0x30a04ec67f0cea 0x31c07580a3043a) (w 0x104059809d0232 0x1f3c0d7813308fe 0x1d6433f86710006 0x193c3af8755135a))) (q (q (w 0x15741a580810692 0x2c444f5874d0e1e 0x9640e186af0042 0x257c00b81d302d2) (w 0x1eec3e286530cda 0x10602282d912ba 0x87435a853b0b71 0x10408e81030192)) (q (w 0x1f3c0d781330692 0x15743aa89ad0cfe 0x2c444f5874d0e1e 0x9640e186af0042) (w 0x257c00b81d302d2 0x1f143dd86590ebe 0x27da020c04505b2 0x19410e835105d6)))) (q (q (q (w 0x1040b5811f0206 0x6bc09986590d8a 0x19fc3e787bb0f8a 0x1c3c2ae8755135a) (w 0x8458889eb0e9a 0x5a412c81c30d5e 0x1d7c4af801703a6 0xe52020c04505b2)) (q (w 0x16dc04a853d0a26 0xd4419582eb0b76 0x12b438586c50602 0x1244333865b0956) (w 0xa2c148828f0982 0xaa407c806300ca 0x2aec08e8121013a 0x1f440998041018a))) (q (q (w 0x19fc00187cf0f76 0x156c3aa89ad1246 0x1d34387855d0686 0x1abc0108b1113d6) (w 0x74c0b482590386 0xb643af895f002e 0x6bc08b8165008a 0x12c030811e8083)) (q (w 0x7c1368a268097 0x16dc351832d065e 0x874050809502ee 0xcc3aa89ad12a6) (w 0x63c00f406180ca 0x13141d5865b0606 0x25c19a86b50b62 0x27dc1d9869d078e))))) (q (q (q (q (w 0x19406480c700c2 0x1f1408f811d0136 0x19d400187cf0f76 0xd0c3aa89ad12a6) (w 0x104019811702ca 0x1d34387855d0096 0x1abc0108b1113d6 0x74c0b482590386)) (q (w 0x4cc33f895f002e 0x11416c875f035e 0x4241a58046803f 0xa2c147868b0cf2) (w 0x2c4408c8063013a 0x1eec0b486af0042 0x19fc02582d90f9e 0x11e00081af0266))) (q (q (w 0x10b43e984010f91 0xcbc298832d00d6 0x1a8c1e385b7014a 0x4241a58349066a) (w 0x86434581770cf2 0x2c440d78133043a 0x1eec3e286af0042 0xd0c55886710f9e)) (q (w 0x16c426283ac80c3 0xecc34e806b066a 0x31c03089f70146 0x7c02381210192) (w 0x12c02080010066 0x6bc099875f02ca 0x19c4001804505b2 0xd0c3aa89ad0cfe)))) (q (q (q (w 0x27ac3a6870f0aba 0x70c35780211622 0x5c0e9816904b2 0xeb2000c11712be) (w 0x1f242d880870996 0xfac22a83b3066a 0x58c43b84d309aa 0x2c440d7813312be)) (q (w 0x135200fc6af0042 0x9bc0b088770792 0xd0c00f875f0002 0x27ac3a6870f0aba) (w 0x8458881af0266 0x5a40e182590d5e 0xb644af801703a6 0xd9c3184001808a))) (q (q (w 0x16c41e7839d083e 0x123c06f837b06d2 0xd5c15b82b109b6 0x5c0e381d303a2) (w 0x11416c87d112be 0x7e35784c109d2 0x2a5c0d885eb03b9 0x1f2457483890356)) (q (w 0x7c3ed84590522 0x5a40108b11089a 0xb644af801703a6 0x10626086af008a) (w 0x5dc10c890d0131 0x3dc06380370d46 0x4cc148803501ea 0x1abc0108b11035e)))))))) (q (q (q (q (q (q (q (w 0x257c00b81d302d2 0xb643e787bb0f8a 0x108201ac003008a 0x1f2421583ed0562) (w 0x1f6c00f846b08e2 0x13043af8041006a 0x129c43b82a902c6 0x125c25284a9093e)) (q (w 0x6bc33a8ab10002 0xb643e886af002e 0x4041378003008a 0x130415884908003) (w 0x21dc001c2a9002e 0xd0c24b84a5093e 0x1c5c3ab855d13d6 0x2c44080826f0002))) (q (q (w 0x70c12c86af0042 0x257c00b81d302d2 0x9bc24f80028003 0x15741a181af02c2) (w 0x125c0e186ef0e1e 0x1bc44a989eb04b2 0x5c0e981690002 0x1abc0108b1112be)) (q (w 0x131c25b87c88007 0x43c249849107da 0x126425282a904de 0xd0c24b800310ee) (w 0x1c3c4a9855d13d6 0x437786f11282 0x96435780211622 0x5c0e981690386)))) (q (q (q (w 0x1dfc02282d912be 0x1b3a000c04505b2 0xba411d8235056e 0x13c411286ce8007) (w 0xa0414282470326 0x1d7c00187c2802f 0x1a8446d813302a6 0x544001875e803f)) (q (w 0xd60a987c30266 0x27ac01bc65113ed 0x1162d286ec8083 0x642023c28309f9) (w 0x15d2025c2b50586 0x8ec0c84061941e 0xc242164063846a 0x17d437784ed1282))) (q (q (w 0x7c2698a4b07e2 0x1f243e984551262 0x32c06e84330a8e 0x66401c82850382) (w 0x18c15c8191035a 0x1eec3e287d10c66 0x93c3ec80210fae 0x1f343ce814d0002)) (q (w 0xd543ed40398efe 0x14b4031c9d70c76 0x1bc44d689530b7a 0x231c10a83c90dea) (w 0x29e43ce80390ebe 0x843eb87bf0f9a 0x412787d91326 0xa7c1648b128073))))) (q (q (q (q (w 0x93c01c82890542 0x1dfc3e680010c66 0x66413f40399326 0xadc15c8009053e) (w 0xe435287d10002 0x18a01cc9930d4a 0x231c3ec86f112a6 0x6cc0de875f130e)) (q (w 0xb8c17386cf0006 0x29e43ce82b70572 0x843eb87cd0002 0xa7c49e40639326) (w 0x264c15c82b70d9e 0x13cc52c40658002 0x93c2f2801503ea 0x26b43ec8537078a))) (q (q (w 0x16d42f58505119a 0x134c35086ef0dea 0x1eec3e2800108c2 0x1b3c0d6814d0f7e) (w 0x15f43ea82b9056e 0x564c980210fae 0x3842bb835d08cd 0x151c4c3828509fa)) (q (w 0x14316862b0372 0x19ac03381208103 0x13b435a8681018e 0x18ec22f845b0eb2) (w 0x1f6c04085eb003e 0x161c2c487d5002a 0x1f143e8857b0afa 0x843eb87cf0f76)))) (q (q (q (w 0x1b3c14f81ad007e 0x53400082b9056e 0x16a416b40679326 0xc940fa87d3130e) (w 0x281c3e3852d0372 0x1f6c1f581291532 0x1184466891d0f92 0x1d343ab844d08aa)) (q (w 0x24c033863d1496 0xae4367829f00ca 0x1f5c3df8001056e 0x18c01c89930042) (w 0x1dfc3e6879d029a 0xad201cc9930576 0x19e14080638172 0xadc15c86cf053e))) (q (q (w 0x264c0008039049a 0x1f6c2f389388073 0x292c35080150bd6 0x2f40cd87c908aa) (w 0xa7c140827f01b6 0xae43ce86cf029a 0x1f4431982bb056e 0x412689930042)) (q (w 0x1f6200ac77f0f9a 0x156c38384f307a2 0x1bbc378870f12a6 0x15f43ed80010c66) (w 0x25615d879c8103 0x2b204bc993029a 0xaec03289eb0cc2 0x6cc0db805500a2)))))) (q (q (q (q (q (w 0xadc15c86cf03b2 0x843eb800104fe 0x1dfc01c80971326 0xe415687d50f9a) (w 0x261c015828080a3 0x6441404055849e 0x17dc032c02b0332 0x1440eb81cd0d4a)) (q (w 0xe400a87d10002 0x134c04087d4802b 0x1f6c3678461039a 0x5414d82a1053e) (w 0x1f5c01c81c3012e 0x1f3400089930042 0x67c35240158efe 0x9402b86a48073))) (q (q (w 0x1ffc27e8a850506 0x7c41ff85710686 0x1f2a028c5ab03a6 0xd0c1a586a50482) (w 0x156406e8435086e 0x155c466870f051a 0xedc10b86b48103 0x25e4b685b70b72)) (q (w 0x1b3c0c8829d04fd 0x7ac10440998fa2 0x71c0d085af0137 0x71c2d8809a813b) (w 0x28615c86ce813f 0x11ac07040a3856e 0x28a056c7cd014b 0x642059c62b0372)))) (q (q (q (w 0x1f944c940c38572 0x10e407040c58042 0x33615c89928193 0xe541df866f0ebd) (w 0xa3418587091246 0x93413b8aa10f92 0x34603587d30a5a 0x9405c80530d49)) (q (w 0x344069c287056a 0x16ac178862d14e6 0x7ac10482070c96 0x2743e38551067e) (w 0x1f5c06681c7013e 0x197c4fb409d82fe 0xefc10f81550fba 0x336041875f058a))) (q (q (w 0x26e414689a10bb1 0x87c2de871d119a 0xa4042875f077e 0x93413b80cd0d4a) (w 0x266c3bf80d3048a 0x29cc3e182890fb2 0xbc415c862b0faa 0x824103864b0b56)) (q (w 0x27c3e381c70fa6 0x27e04e87d703d6 0x3362ad870f1549 0x3463ea857d1336) (w 0x5e406fc24d04fd 0x39e2928aad037e 0x262c22c8303128d 0x1b3c15181bf0fb6))))) (q (q (q (q (w 0x17a413185eb0356 0x36c05e87c90bce 0x28cc06583df0d4a 0x71c0e986af049e) (w 0x1dfc144899303a2 0x1f2422c862281d7 0x1a5c06d87db0196 0x14b435283030132)) (q (w 0x1494556852b01ce 0x1b3a073c77f0512 0x264c0e380ed84c6 0x14bc2e487d681e3) (w 0x1cec2ad861f0af6 0x1f6c36d894113ba 0x1f2c43987c681e7 0x3cc2168a4d0e7e))) (q (q (w 0x36c06587c908b2 0xa243ea81c30d2e 0x1f4c4cd87d90efe 0x744106818b01ce) (w 0x264c0e986af038e 0x3c40df87db01d6 0x1f3426089ba81eb 0x10a457287cb07da)) (q (w 0x74c357873f1296 0x3de3e3899303a2 0x74435282ad08a1 0x273207ec6af1326) (w 0x1f6c144861d0582 0x3d40c980ec8203 0x1abc4c981c701fa 0x6ac13285e481db)))) (q (q (q (w 0x3ac0c981a10d9e 0x71c0e986af049e 0xa7407640eb9326 0x1abc0e381930d9e) (w 0xa8c04c40fd9326 0x1abc07e80ed020f 0x3da076c993038e 0x1d7c14381550566)) (q (w 0x1cdc27880f307be 0x11640c081bf0d4a 0x41c3ed80f101ea 0x1ac07387d31336) (w 0x70c35787c3041a 0xa243ea81d1038e 0x74c2e8818b0efe 0x39e07687c91326))) (q (q (w 0x14bc2bd86050fad 0x233438785170ab6 0x1f6c22c81010e76 0x1b3c3e9829d1336) (w 0x39c0c681930342 0x71c0e186af0fa2 0x1dfc4c981d30faa 0x39e07687c90ba2)) (q (w 0x3b614f8acd1325 0x11843e489630f99 0x282078c77f08b2 0x273406840a18536) (w 0x6440838aa90fb2 0x1f440e181c70406 0x1f5c17885ab0c66 0x264c2d787d30b4a))))))) (q (q (q (q (q (q (w 0x11a43e640d18142 0xb7c39f84d70f92 0xed41a389f70722 0x196c22686b506da) (w 0x14b429885330c52 0x248c48e871d012e 0x17d42ad87170e1e 0x29cc3ec899b0be6)) (q (w 0x1eec3e287d10bd6 0x15f44c987c30f9e 0xa24319898f0faa 0x33627a80cc812f) (w 0x44c352819f09b1 0x87c1a5875f0f96 0x1aa438782e10aba 0x1e743ac874d0296))) (q (q (w 0xb0c0f580c10c72 0x3343ec8a3b14aa 0x1f0c3bf8289012e 0x1f1c2d787d305e2) (w 0x16ac3ea857d0b62 0x76c4c985a50fae 0x34e0698206812f 0x1a9408982ef0f95)) (q (w 0x1d3449380d3033e 0xfb406086390f3a 0x295416181eb01f2 0x15f4178824f1476) (w 0x16943eb85ab0faa 0x31c07c811a81e7 0x91403e8043056a 0x86c10f804d068e)))) (q (q (q (w 0x26e417085590baa 0x52c35486810e1e 0x18e43ce87590e9a 0xa243e787bb0586) (w 0x76c2be82d30efe 0x1f0c07987d91336 0x16ac3ea85a50fae 0x16c43e385af0fa6)) (q (w 0xd12021c0971326 0x292c35a87cd06da 0x14c4299844d0cb6 0x9d404e809f0c52) (w 0x1f3c3dd87c50fa2 0x1f5c2be87d31326 0x1f0c3bf814b03b6 0x25e24f8970809b))) (q (q (w 0x1f2c08981110d49 0x34c07c819f012e 0x7ac3ce804d056a 0x1f642f985f50586) (w 0x1b3c02185eb14e6 0x1f1c0688263131e 0x16c43eb87d50fa6 0x16942d582f10b5e)) (q (w 0x18cc05089930512 0x1a9408887ca8087 0xad407c8053012e 0xad2026c2c30f3a) (w 0x1d7c28c87cb0222 0x1343e38737010e 0x1e744c981c70f86 0x1ffc27e404d8586))))) (q (q (q (q (w 0x7c44d885710686 0x71c0f582090342 0xf8c22384cc813f 0x23419381110182) (w 0x193402983a10d4a 0x1ff41868627056a 0x1f5402687d70b92 0x68413a8279013e)) (q (w 0x7c44ef8209004e 0x1b3c15581c703d6 0xb4c4c9828904c6 0x10e02180a10f86) (w 0x13639d83ed11f9 0x1f6204fc4591499 0x1b3a050c0eb01ce 0x1f7413180d1858a))) (q (q (w 0x28410440438086 0xa7c4c981bb036a 0xe3c3e440a18086 0x27c4575803081cf) (w 0x12443e5840f0696 0xbdc17d838306fe 0x1f542bd85990c8e 0x1f6c3e9852f0f8e)) (q (w 0xc2c47540318fae 0xfac3e640eb88b2 0x103c39984af123a 0x27c41f6841d0bb2) (w 0x192424b80eb0f92 0x52c4bf85eb0062 0xabc3ce87d91336 0x914127824d04ee)))) (q (q (q (w 0x263c0698207058e 0x6d40bf877f0512 0x16ac32587c30376 0x14bc2d887c705e2) (w 0xa8c3ed85af0fa6 0x264c05085a50fae 0xc4a018c043053e 0xa1c06580e708a2)) (q (w 0x1f1c01881d1055a 0x16bc2d887d70fa6 0x264c3ed80a10b4a 0x10c0da829f0546) (w 0x6ba018c77f0512 0xc601886af05ca 0x1abc00082bd0fb9 0x9c01282848087))) (q (q (w 0x14a421b8a44804f 0x281c39b80250c9a 0x2ec14185af0a8e 0x2bcc0c9827f050a) (w 0x10c16082c50d9e 0x7241f440a18062 0x20c248838b0f96 0x943528057009e)) (q (w 0x824103864b0b62 0x6f432186450602 0x18bc31682ff0a9a 0xabc4c382d10fa2) (w 0x64c13f82850176 0xb0416286cf15e6 0x13e05080310086 0xa34523846b0f99)))))) (q (q (q (q (q (w 0x1c7439388cd123a 0x1d7c10f814f0ac6 0x943e386a50106 0x82410385b10b56) (w 0xaf43e1852d037a 0xb443eb82c70f3a 0x9fc14280bb130e 0xb143678af30326)) (q (w 0x28401880430582 0x1f22069c04f089a 0x291c39f87cd08d6 0x1ccc48f891d072a) (w 0xefc0a785d50e62 0x20c1ff875f1336 0x1f64021806b00ae 0x291c05640e7889a))) (q (q (w 0x17540a78733123a 0x1a24115899b0ebe 0x1f0c35280e7040e 0x1f5c163879d057a) (w 0x2ec4c387d905a2 0x64c13f8245050a 0xb0416286cf15e6 0x13c22680a10fa6)) (q (w 0x34c31586430bd6 0x1b82056c0430062 0x278c325899b06b2 0x37410786890f92) (w 0x32c4c387d9004e 0x9fc12282850176 0x1f1a073c0310086 0x19140738705015a)))) (q (q (q (w 0x13c22680d30c56 0x2ec15780a10fa6 0x1b3c0c9828504fe 0xc416082c515e6) (w 0x91c239404f8086 0x10c018898704fe 0x129404a40a1809e 0x2564c987cd002a)) (q (w 0xa0439c824f0699 0x25423580ad81c2 0x1f7402180310c56 0x2b431540d3809e) (w 0x91c27d40ad88d6 0x14c4ef40e7849e 0x1b3c07980f5856a 0x39c2f587dd069a))) (q (q (w 0x99c021804f0846 0x34c0c986a50c56 0x28601880430142 0x9fa069c19f041d) (w 0xd34073818500ca 0x28402a862b0846 0x13c02180310fa2 0x10c401089928143)) (q (w 0x266a07bc19f034a 0x1e41ac87c70b52 0x1934247875f0f96 0x11d427184dd0df6) (w 0x1f243ec844d081a 0x264c01087d70f7e 0x1f34252801480f3 0xaec3ce807908de))))) (q (q (q (q (w 0x6f43e98b19055e 0x8404e86cf0a8e 0x32c02a833f1326 0x91c122828501ba) (w 0xc431080f704fe 0x31417940798086 0x91c03c8283040e 0xc401380f704fe)) (q (w 0x188402787dd0086 0x2b1203cc0a1067e 0x20438e40c58fca 0x1d7c2be83bf0b6e) (w 0x16ac04187d51336 0x15440de8209040e 0x261c19f852d0fa6 0x2063eb80430062))) (q (q (w 0x27404085470d9d 0x1f7438287c7018a 0x1a940508621009e 0x9fc123828500f2) (w 0x252040c0430062 0xc41428081014a 0x1e402787dd0086 0xc405989928103)) (q (w 0x27605080810c42 0x11bc20b85970b95 0x50c58040b3868a 0x1c2448e80b30f9a) (w 0xfec4cd87c70a2e 0x6443af87e500a2 0xa0400b824f048e 0x113402180310fa2)))) (q (q (q (w 0x5e01087c30b4a 0x1f4c00b85a50479 0x1884018860b0342 0x1a940c681b9013a) (w 0x10c050852d00f2 0x9ec06240178102 0x10c3678a71056a 0xc400b838080f3)) (q (w 0x266c39685168103 0xa04122824f0fb2 0x31403c8051031a 0x17ac29680810d9e) (w 0x18bc29f87d30c5a 0x1e60218031002e 0x262040c02701a5 0x9c0cf820703d6))) (q (q (w 0x13ea04cc0430062 0x99c17c86cf01e6 0x18bc31685510bd6 0x1f7402180310b5e) (w 0x7ac165409d809e 0xbe42a881a10143 0x1a9402780f501ce 0x5c03c809d0132)) (q (w 0xc400b862f0086 0x1e601880170c5a 0x1b3c13380310c59 0x82203cc01700f2) (w 0x64c01880171436 0xa3204cc0790086 0x175418d873111de 0x17ac27d899b083e))))))))) (q (q (q (q (q (q (q (w 0x18b43e987c70a5a 0x16bc2d885ab0c5e 0x1f6412280990c96 0x6040c9898704fe) (w 0x13c021803100f2 0x7242744079802e 0x123c3e5849f002a 0x10c4c981290c6a)) (q (w 0x68c0fb80cc8133 0x192c1be87d50afa 0x56c20f879d0132 0x13ec27e82af0576) (w 0x1f4c4c3827f0fb2 0x6040bf8a070372 0x1efc02787dd0062 0x18d42f580210fae))) (q (q (w 0x1e44c981290a5a 0x264a00bc0170086 0x5e00b80790146 0xadc49c819b0d9d) (w 0xc43e880210572 0x934033404f8086 0x10c018801700f3 0x127c48389d6802f)) (q (w 0x1f7416080d08133 0x9340188066813b 0xfd404c40678086 0x43401c89928133) (w 0x16e201cc0430576 0x1f544d685770af6 0x275c0d184fd0eaa 0x14bc3ee85d1139a)))) (q (q (q (w 0x2ce00b87db0fa6 0x1f1c28b89090ac5 0x13e42a285a909e6 0x193410a80b30fb2) (w 0x1bec29785910ebe 0x6cc0cd82e90fa6 0x1f5c367849f012a 0x8415c82b70fba)) (q (w 0x1f6c4c987bf15e6 0xe43ce818d002e 0x1a9408987cb00b6 0x10c13f82810056) (w 0x2ce15a80670062 0xffc241857b0cc9 0x17942f381ab07da 0xa5c0a582e0819b))) (q (q (w 0x275c3ac86a90efe 0x99c3e180cd0fb2 0x159c3678211056e 0x1f6c24f833701ea) (w 0xe43ce80f9002e 0x1a9408987cb00b6 0xad403382810056 0x9fc05981a10326)) (q (w 0x64c04e80310086 0x10c018827f0166 0x2762d585788073 0x87c10380830ebd) (w 0x16ac4ed40b38422 0x2412068c689019b 0x20c3af8563077e 0x160403e40d380d6))))) (q (q (q (q (w 0xb842af85590526 0x1ca438e86a90e1e 0x8ac3af814f0ac6 0x1f3c3dd80d3040e) (w 0x6b40f980170fb6 0x1438287c7007e 0x10c0c980b300ce 0x1a425a849080fb)) (q (w 0x81c02f864b0456 0xa5c3bf4069841e 0x158c39486a905c2 0x1a4041875f029e) (w 0x1f41a1834b0f96 0x2cc06887d51336 0x19c00287050f8e 0x64c15e87c30f3a))) (q (q (w 0x1f4c29784fd0086 0x3aa034c0170fb6 0x1f2414b87c71336 0x3743bf89e10d12) (w 0x1f4c03486a5004e 0x1f0c03380170fb6 0x64c0188285057a 0x15ec4cf40698086)) (q (w 0xc0c1df83ff072a 0x262c3af80570316 0x8ac3e386a51226 0x1cdc0128211037a) (w 0xa0c2d7840b00d6 0x19c018828500d2 0x3143eb80430326 0xb1c16281910326)))) (q (q (q (w 0x10c123824f0fa2 0x10ca034c039055e 0x82400e82e90266 0xc43e882cf0946) (w 0x91c1278067002e 0x1f5200ec1f30086 0x12f42bd857d00c2 0x15c041875f077e)) (q (w 0x19c39b87c70166 0x1f401386a480fb 0x7415d807d8f86 0x27343ee803102fe) (w 0x5c12787d900d2 0xe412380c50fae 0x1f200ec0670086 0x1f4400e81910572))) (q (q (w 0x27343ee80670062 0x5c12787d900d2 0xe412380c50fae 0x15f4121401d8086) (w 0x1f4c10887d500fb 0x7414182070d12 0x9143ed80c50fae 0x1a44e687dd048e)) (q (w 0x10c01c824f0fb2 0x115c3eb401d802e 0x1cc447785170a5e 0x1440f8899b0baa) (w 0x64c0d081910fa6 0x1a44e6801d031a 0x5c3ed80310fa2 0x93c3ec824500ce)))))) (q (q (q (q (q (w 0x1c7a00ec0430072 0x8542b1849f0a9e 0x8dc3af87c70f96 0x1f5437d837d0b52) (w 0x25429781a305d2 0x66c35287d309fa 0xc40c681990366 0x1efc03387db0086)) (q (w 0x5c3ec89cd0fba 0x1464c980210fae 0x19e181830b0b89 0xe541d9869d09dd) (w 0x1134033899503f2 0x23542eb861907da 0x1d4c4bb88cd1372 0x843eb852f0e9a))) (q (q (w 0xe4c3fc85d680cf 0x123c03a834307da 0x1f2c37d869d00c2 0x125c24f86170af6) (w 0x1f6c03389d70c72 0x1f5c3df87d9002e 0x1863e389930042 0x1843e680350865)) (q (w 0x13f41be864b0b52 0x264c01080310fa6 0x5c3ec89cd0fba 0x127c30940358f3a) (w 0x26e43a689d7094a 0x169c12e84f30baa 0x264c01087db006a 0x5c3ec89cd0fba)))) (q (q (q (w 0x3c430c40358f3a 0x5c3ed85250a5a 0x1d7c1df804080c3 0xba400186170422) (w 0xe01087d70062 0x1a743af82150979 0x15f43df80030df6 0xe4c980210fae)) (q (w 0x1f1c00183f70029 0x1f4c030864b0b5a 0x17542eb899b07da 0x1d343a989b911aa) (w 0x1f540c5857d0c72 0x1e740c88051006a 0xae43ee89cd0fae 0x264c57980210576))) (q (q (w 0x93c15787d9003a 0x10c3e88039048a 0x14bc0d14003802e 0x1b3c0cd87d3002b) (w 0x8415c82b70fae 0x5e2f6818d0086 0x1f6a00ac5ed0029 0x1f743ec804f002e)) (q (w 0x7e00f87cc803b 0x25542f5844d015a 0x6ac00e84f90bca 0xac35281d70faa) (w 0x1e7457987dd0502 0x1b3c0dc819b0576 0x79c1018993056e 0xc4021827f0006))))) (q (q (q (q (w 0x1f6c3a581ce803b 0x29543e3804f0c1e 0x1dfc3e4856d0b52 0x2c06d80bd03b2) (w 0x1b3c0cd87d3003a 0x2bcc01082b70fae 0x80c06581e71326 0xc413f8281031a)) (q (w 0xc15680030086 0xc40cf827e803b 0xc15689930086 0xe62a98ac6806b) (w 0x1be2020c01d0c99 0xc2c55887c7149a 0x113428b89830e12 0xc4315862d0a5a))) (q (q (w 0x1af426087ca80a3 0x1f6c219829708b2 0x1e740a5804100a2 0xb0413382bf0fba) (w 0x6340c980cb0d9e 0xc413f82810efe 0x1f640e387c30086 0x264c0e9899b055a)) (q (w 0x36c14040418006 0x1860d0827e80a3 0x1443e480410fa6 0xc415680350d4a) (w 0xc4c981d10086 0x6840b68a94806b 0xd412789870502 0xc44c981d103a6)))) (q (q (q (w 0x239201ac0030086 0x74078852f1422 0x10601a80210fae 0x255422684dd003d) (w 0xc44c3803505d2 0x1f6c326801f8086 0x6cc0cd87d30082 0x17ac3ce87dd0d9e)) (q (w 0xaec15e82b709e6 0x5b42f485e703ce 0xc44c38281031a 0xd400e80030086) (w 0xd415e804e8083 0x4143e540678082 0x275c185849f0f8e 0x1cf44668953132a))) (q (q (w 0x1f2420488e50e76 0x1f4c27e86a500a2 0x5c0cd81990faa 0x1e743ee89cd0d9e) (w 0x79c15d82bd056e 0xc40c680670fb6 0x843eb80030086 0x9fc02087d9006a)) (q (w 0xc15680430062 0xa140cd81908083 0x5c13f40678502 0x1b3c3ee84f90fb2) (w 0x10c01882b7057a 0x75c3ea81cb006a 0xab430a80030082 0x17ac21840178006))))))) (q (q (q (q (q (q (w 0x13c0d9819b003e 0x9fc051879d0fba 0x193415682bb057a 0x1040e580170fb6) (w 0xc00e80350042 0x18ea001c0310086 0x4a200bc4830e2a 0xc5c2ea401d88e6)) (q (w 0xc61338a72803f 0x1e44006800f0f01 0x12fa01ac7910012 0x2435d40418c96) (w 0x13e44d800f001a 0x1a6007800902e1 0xa8414f81750a89 0x3400487ea80eb))) (q (q (w 0x17fa04ac863001e 0xf342ec40a38b82 0x3c00487f0815b 0x3400840b3801a) (w 0x2ce44480b28023 0x3400780090d55 0x3c22740c5912e 0x3ae16a800281a7)) (q (w 0x9fa078c2db0005 0x25401d81930122 0x192c15b82b9057a 0x202c0758841066a) (w 0x15b40ec409181e2 0x614506409585e2 0x3de13182aa81e7 0x135207ac1d101e9)))) (q (q (q (w 0xd840b640fd8932 0x41e0a686a08203 0x5a084c14d1495 0x18b200bc95312fa) (w 0x3f208bc603054a 0xeec47140fd8792 0x46e178864c8233 0x476581818b0a4d)) (q (w 0x47e0f281ed0ae9 0x9fc16583df14f9 0x24e2090c1a1150a 0x1b320a1c43104c2) (w 0x13d42ec414f8596 0x5560df8afc82a3 0x57612f826304fd 0x47a0b4c3070a29))) (q (q (w 0x17b43dc411f80ae 0x71c0c8416b8f6a 0x63e0cf814e82f3 0x24006816f050d) (w 0xb3a0cac191001e 0x27820ccc2b503ce 0x16542ba41a38112 0x22c10741a5839a)) (q (w 0x1da41dd87748353 0xb6441e41af95a6 0x32021c0010086 0x151c29441b184ce) (w 0x70622a8786836f 0x70e0e382250415 0x71611581930419 0x7260c986d90419))))) (q (q (q (q (w 0x452034c00d00d1 0x34a08ac00f001a 0x5bc13f40d3913e 0x736004800d0397) (w 0x73e3d980ff1101 0x75e03481150569 0x75a0ecc2c10019 0x3c00841d78806)) (q (w 0x100c0e640118012 0x72e0b981ca839b 0x34004800f0d65 0x2400786b083bb) (w 0xb1451841df801a 0x796301862a83c7 0xad20f6c13b0f49 0x24ac31b41f58226))) (q (q (w 0x7e608687e883ef 0x6a0e6c00f0399 0xbf40eb420b8042 0x1e1a10ac1750c96) (w 0x5620a0c1470282 0x243f74159828e 0x77a10bc00f001a 0x118443641df913a)) (q (w 0x21ec10b421b8f12 0x463b78010842f 0x230a10fc52f1099 0x1eda11ac79b08c2) (w 0x7211bc8c3094a 0x6040d981bd130e 0xeec467423d853e 0x133c26984d50436)))) (q (q (q (w 0x95614f89208437 0x1d6a12cca9b0805 0x2e45178a550ada 0x66c070800b073e) (w 0x261c02a864d0502 0xecc071425d849e 0x112c01789f281c7 0x28f4224402f850a)) (q (w 0x60426f8afa84bf 0x1d614d807484c3 0x97e18e8a9d04bd 0xe644b981010d59) (w 0xfcc51e819d024e 0x1554288831d153a 0x49e288825e8203 0x67600680090445))) (q (q (w 0x88e01684391489 0x22e44588311157d 0x9b62f68ab884bf 0x193415b85210a89) (w 0x1492137c24f130e 0x772138c19b037a 0x131404841dd8f5a 0xa2e44b848a8123)) (q (w 0x6c2146c5af1225 0x16c40d441b18a1e 0x72632581c88353 0x4820c7c64b031d) (w 0x192c0a741218b5e 0xa3e2e089a4829f 0x17201dc0f10075 0xa8400e405d829a)))))) (q (q (q (q (q (w 0x49e2658126803b 0x13e20a6c9a91271 0x26a40a142918302 0x40626581008287) (w 0x2ad2081c1490205 0x97c454414980ae 0xbec4c2425f9176 0xa4e4dd840d083a)) (q (w 0x2b9a0f4c23b03d1 0x93c15c807504ba 0x1c1a12ec64d0b4e 0x26b45674037806e) (w 0xae415b87e0852f 0x3c0b780228553 0x8f412c8009001a 0xa844d48615056e))) (q (q (w 0xefc03f423d83d6 0xb4293881680ff 0x93412280e10486 0x17b42be827f050a) (w 0x207440d881f1032 0x8a44ab81b3037a 0x62c14f81810422 0x81c01380e08367)) (q (w 0x9fc142824d055a 0x294c00f42438326 0x15f427a818d0563 0x208440b80150bda) (w 0x207440d881f1032 0x3c40d982430593 0x27c40741b3853e 0x143a689bb1282)))) (q (q (q (w 0x38420687830c72 0x203450f85ed0afa 0x6c40f88191042 0x32c2d7881d1036) (w 0x19343cf82af0176 0x6cc0cd827f050a 0x2620d9c29f01e2 0x38c405409981fe)) (q (w 0x158c2de880f0606 0x25044d6809f085a 0x33c472873b0e86 0x205c3df84590a5e) (w 0x1d8c2f68b050f06 0x207440d881f101a 0x84411489570476 0x27e0d9818101e2))) (q (q (w 0x38e0c985ab12cd 0x26440742438036 0x26640e88210f42 0xc2c03b83bf0749) (w 0x41430c880b0e76 0x2642f6852f08b2 0x1d8c40b87830f7e 0x206c40f8821101a)) (q (w 0x5840b180e3103a 0x6cc07884fd0486 0x2660d98b05013e 0x225a04fc24d02e5) (w 0x229444f889d00fa 0x226c122819100da 0x1740ee407d8322 0x4160388803006a))))) (q (q (q (q (w 0x6ce0d085af0aa9 0xdf2121c5ed0d41 0xb362d582b903a6 0x1d4c46a88e50189) (w 0xd42be84590c72 0x1fb4038880303be 0x31615b82b9009e 0xb342f042d18552)) (q (w 0x13f416882b70572 0xb4c0908a5a85a7 0x3c404c82e505ce 0xe414740998042) (w 0x18e424f816a8073 0x5ae31c8b070c7a 0xb42147c1050165 0x13f4168c229059a))) (q (q (w 0x2cc08287e085a7 0xba415c8289053e 0xaec00d82d31446 0x3c400d809915d2) (w 0xb4e2d58570820b 0x239424b854f0e79 0x3642f684590676 0x208440688170f06)) (q (w 0x3c440e881b103e 0xb4404c8105146e 0x7a43b142d189fa 0x202c51f83bf07c2) (w 0x1e7c15b803b006e 0x208406c833b092e 0x207440d8815103e 0xb445828ae91032)))) (q (q (w 0x41404c80f1146e 0x127456740378422 0xa2c166804f0afa 0x8a40ef821109fa) (w 0x31206cc1eb056e 0x1243f08ae9059a 0xba415c829f0b36 0x26407880371446)) (w 0x169451180a2806f 0xae412a8a570462 0xde0788099006e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,30),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,37783396492999086157127718),(11,126039482614154373628649498),(12,1085495067505451184),(13,9298240000218438680622),(14,76171514204269011489185972),(15,4612208499213330038834),(16,1974465),(17,1121502422369714342),(19,101167351849095),(23,569519521387309359251695526038),(24,133605830877365),(26,98967590600728),(27,76171477310775367921311927),(28,5111781311226268831380319266767016),(29,1135030814109016247),(30,13356040329),(32,8523413698176957669511),(33,2064566),(34,1085463728873414798),(35,8929246549407895470222),(37,8412539549813128274074),(38,1697973063901700118),(39,1053941280395296874),(40,968375087236792467),(42,133603012305031),(44,8781442908837834277003),(46,37783396497493886268317721),(48,1040432681274720431),(49,97867944616083),(50,8412544060559849742471),(51,8523422683936205406358),(52,1026919682631098536),(54,1135043461781430389),(55,15975524400173452312598),(56,76171477310752275358351477),(57,12322816898391328563207),(58,76171292622637906039029932),(60,101167352070291),(61,2170413444786730120627591636467718),(62,2810231495336859317013296098706556488214585392),(63,100949475365900790123339790),(64,8781478942034242125959),(71,113261375783055),(72,15101321294),(74,1076485117055426698),(75,37783101309053013277777946),(77,1071952930192834726),(78,1058470170803429546),(79,100617327558790),(80,1071952930192801931),(82,9187491977930661314694),(85,8781677105915471716520),(86,1562812299193499698),(87,3514715),(89,1008905284121591904),(90,123615100178952994481725446),(97,1026926830194942120),(100,977390530680995974),(102,1058470168991228043),(104,1058470168991416459),(105,1089970077414260850),(106,12618090908207934595091),(107,15101190319),(108,41875590804629672913563336564355833972),(111,101167352037523),(113,1058446529558601897),(114,8818512056613516525702),(115,1135041810500346035),(116,7261830578286269596016752739024902),(117,65),(118,1071958428422062249),(120,47),(121,136352328261805),(122,1071954579594518667),(123,136352328261800),(126,106390084321065885076029457),(128,41210976806739634230923910271968018583),(129,386577386038278509654456906192164514570246),(131,4612208489316382646297),(132,4612172460519363682329),(138,68916815309192502525001883),(139,1121529912375124149),(140,299615645461932311582263738393),(141,15235530927),(142,1089998668676251814),(143,8781708622316568699019),(144,1040432681274704047),(145,38386042613893747362376040610110496782),(147,614090803816416128959361179798),(148,1121523865061171383),(160,105559626096671),(161,623997044361407791257462661287),(164,599230082477750424247607615627),(166,623997044361407791257462669479),(167,8228076619823022727334),(168,13651108587333000773682),(170,8781690634856899731625),(171,36574175471427282584936465),(172,6510092321),(173,16443654365),(174,12282405030),(175,20280677075272578413384448996602813945916785139734),(180,13208337187768711635017),(181,940910601112730732725827215468),(182,116009685147786),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124806650757288),(187,14905419600110310195234),(188,8412539554761400475816),(189,95117554827398),(190,69520355895311878990446726),(197,16242262243),(199,8228076619823022727303),(200,1026921332368310440),(202,8412539555310954938518),(204,9298023803246062305434),(206,1026919682631073959),(209,932341341543014539),(210,1071985917689413805),(211,1044958273215070297),(212,932341341542989959),(213,15705358563),(215,1080977169931051089),(216,134701718503563),(217,74962256293718160435437736),(219,9187550532425552830630),(224,864744460742484032),(225,1071952930192629902),(226,8781474434036165386382),(228,8228072111824878878862),(229,828762946549137542),(230,8412544060560386654376),(231,8855419025868774957083),(234,1062978716488294539),(235,8412697181297912905884),(236,1139536061594402955),(238,810742502202245148),(239,1080962878159519856),(241,1139516270921973824),(242,1121529913448792245),(244,869295344739156113),(246,7084252339176946802719),(250,120408470012043),(251,1562817797959811164),(252,7084256874667915132992),(258,8191183131675536310415),(261,1135030264353112110),(265,215426352766793142379607146513),(266,581899224122280501407271682204),(267,981883686357368922),(269,106394622792125094088638496),(271,8486367031562886520896),(273,119310837670039),(282,1135043453861503065),(283,9298275991627162722397),(284,1135041812513841332),(286,1135044008248533169),(287,869295345141883040),(288,999919527894007947),(289,37783396492990288788455453),(293,15772401839),(297,1080981022584717456),(300,6789212565475876470904),(301,15975402816179129434132),(302,623995230714342878692985200814),(303,7505115550093248009750285254524978),(304,623996742166819333808791634089),(308,37783212016548400826384464),(310,14020088512500852465771),(311,623996742166805838953499263159),(312,8781690634856765464745),(313,34155733468823776454246414),(321,1040432130981970062),(326,1044962122311065775),(327,41875712504037241112360111642902470712),(328,76171477315285562605101225),(329,4908922547125553426963671872061578),(331,15680277460337686274096),(332,8929151952371149840465),(340,136352395231352),(344,455617248938149356652005785698),(356,41875712504042078808148147696525754414),(357,1071953480082833547),(361,1062978719843737770),(376,16040878255),(378,1661872248266997774),(392,9298249016208954138736),(401,1873554626503786534),(408,36573806428446221117038606),(412,41875732793879927379801613684080050376),(416,1094498966211616915),(435,1071984816164249742),(437,589330189051624733917454647434),(440,16912859260),(442,8892402606354472493226),(446,76171182144862937689718954),(451,995390086119030925),(461,12765709898993713274909),(471,4827792908710909820252891741536394),(476,27808651514382943346966542),(486,3039579),(488,9298276039463032791223),(489,255044967790932805512935505942),(490,37783396461465087638741017),(494,309521584070549423607439925273),(498,106114550038574),(503,1612380482799722594),(505,1044962122311327951),(507,76170591776981236353024093),(508,1080992019110232231),(509,113811266068619),(511,129758144315567),(513,1026919683100868776),(536,9187577558973266985127),(541,1040455773166624934),(552,968374537145409671),(562,9297942706013082640430),(563,1121521666105204940),(566,309519165923820841466545766479),(569,76171514204269013099806900),(572,41210997049530320405625330495590383763),(576,37783396497493884657704985),(593,68915892971992665942253714),(601,11252964273515818975266),(604,999917328870326343),(630,2535581007851665260734022372622370),(638,16242229475),(640,72542670448848202592682128),(666,279798327856874156190974746638),(668,29319808829438021958082586),(674,9298276039463032750258),(680,1080992019110232232),(688,101167352135815),(689,13577312602188029493265),(692,999917328870269063),(693,309521584070648513799190675530),(709,75264635309063060177035447),(713,3894579199952133019351631326871566),(717,7121276478999942758446),(729,1562792506373488654),(763,101167352078502),(764,981870491076845706),(766,569519521424225365398324953222),(767,71939498793112749145948328),(773,75264635363083714307678375),(794,1121530462130938039),(800,299615645461891783585207615510),(811,14942159955973048975366),(813,15089887040847405711394),(817,3547423),(825,3547409),(830,3416349),(836,129204361674894),(838,15385107005820423782420),(840,279805582297415733729370046486),(841,1071970522513064075),(843,100616455241875),(847,788223404620783751),(849,14942313105852063088706),(850,80273610948638),(855,1573046),(856,1080944184179867760),(857,702641815480746012),(858,15052993570294320398402),(861,1053922586415644778),(864,117657878806671),(865,15385147569556775780426),(867,9298276032309361516649),(881,12802184519386679918606),(884,1121520017039089872),(891,7084297404314104045593),(897,309521584107551012444399435864),(904,3416427),(909,963871487609421970),(914,29319808829433623911571482),(919,8560262133286209257536),(928,1544778107864006670),(930,8892402596458196713614),(960,80273610948632),(965,4827778040735130712100415426609286),(967,1008859097451470877),(972,71939498851661743459262606),(980,1135030266030686301),(1008,1116991675178483832),(1012,864771402066083904),(1013,927821796849270862),(1016,1008886590141939808),(1017,16175128798),(1025,1135006073687965820),(1026,71939609680763667063554182),(1027,12765628834200420999194),(1082,2170443156859309796560849382588430),(1126,3383655),(1127,1117024664016519257),(1128,16643981377),(1130,3449209),(1134,34156139369260888915304480),(1135,284755528881373903497283764246),(1137,299615645461932312132019552281),(1140,104576695564619044209549341),(1142,36574286196931022469922886),(1143,3481959),(1144,12322888955985366491143),(1153,12987016787981636935697),(1160,8154325639884241059904),(1162,10537107520),(1163,3121505),(1165,3121523),(1166,3514721),(1167,3481935),(1171,3383643),(1174,1134987379708313724),(1177,27808651554922487624187926),(1179,1076465869292830766),(1181,3449175),(1185,3088727),(1190,32342344752912628822712334),(1192,2892119),(1195,9298028306845622304814),(1196,1878051077896093722),(1201,15973753047),(1202,133606032556210),(1204,309519165923762284772831928334),(1207,14899863727),(1211,3383631),(1212,8670987648019868278922),(1214,3416411),(1217,31435871735624143372337174),(1219,133603012305062),(1221,1044962120432017583),(1224,8929088872837496332352),(1225,1573038),(1228,4340945744509329376183600873127950),(1230,8265123215508995563547),(1235,8781519474430888452238),(1236,16711983288),(1238,3481969),(1240,130857655943341),(1243,1094498968963571890),(1244,3383667),(1245,70730351788228314701971594),(1251,76171514204269013838307544),(1252,2028448957264014187361744988487686),(1255,3416435),(1259,1711436585998639196),(1260,1071985919098314891),(1261,1071985919098216587),(1262,3481963),(1263,130853629173902),(1268,71939646493174924548374592),(1269,1711436585461702748),(1271,16175161566),(1273,69521425950599287017750662),(1274,118209782268051),(1276,3449191),(1278,36574286156395326617550880),(1279,1121530462130856117),(1283,1121523315305275561),(1285,104576031414278396255133725),(1290,13872496542762007986201),(1291,9002983991055238496320),(1292,75264635363109006095352008),(1293,1121515066820534441),(1294,69519986937908557633470598),(1295,123709353738286),(1296,5111783787408652626005325860470984),(1301,4612231017761222754360),(1302,8966117537701804040339),(1304,864790096045736000),(1305,133602945056918),(1306,1013431976446238880),(1309,133602945089690),(1315,12987016787981636993041),(1316,34155991763778151360233489),(1320,7084360468456138932288),(1322,133605831098551),(1325,106114550399022),(1326,15772401871),(1327,70730351792736862400528588),(1331,13356005721448725102666),(1333,29319698144468883111936022),(1337,134156727894199),(1338,1135012671227568284),(1339,824252201505603735),(1342,98416425255046),(1344,16175055023),(1345,1094503914349478027),(1346,1040432681274695830),(1350,134156727763127),(1351,12987052816778924392473),(1352,240188175867049786649616834577),(1357,15369437304),(1360,1049460773398061206),(1370,599230082477750450636423577739),(1371,999919527356743773),(1374,783712103579369505),(1377,8781650092016033906769),(1378,1085464278964977830),(1381,8486466149785069477952),(1382,1071958427885191337),(1383,13577348635934797389872),(1384,833262149740863630),(1387,896317493198766215),(1389,1121523865061089449),(1391,1099011915781652655),(1392,616567892894588977933727752392),(1394,29319698108434585984573454),(1395,8486331036855090659496),(1396,15503966383),(1400,13208413754460270772294),(1410,15772475614),(1419,12765628834750780792858),(1420,1121502421899878560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1779136 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec148826f15cd 0x12600d824f04ba 0xbc404cc2b70a89 0x3c4326824f0092) (w 0x9845734049806e 0x193412783d10b4a 0xdc02489ef0356 0x223201bc0490fe6)) (q (w 0x2244447889504da 0x6c01d82c88093 0x3bc30c40a381e2 0x19cc46a80a90c36) (w 0xefc2b187290e42 0x129c22e8702818b 0x12a413440ef8bda 0x4160bb84ed0d46))) (q (q (w 0xa0405a80cb0261 0x96c4bb824511e2 0x1d1c39d86b50cc6 0x31c515861b0b0e) (w 0x8740778105052a 0x1dc19880c50432 0x58c3d08763077e 0x1f7c409813302c2)) (q (w 0x2d62f6852f1012 0x4d43b180770189 0xaec52d87a103d2 0x1efc05a82e90422) (w 0x17b440d852f0036 0x202c01d8821103a 0x6c40f8783102e 0x28e0518a5d01e2)))) (q (q (q (w 0x2d612781ab0131 0x127c29780170645 0x206c40f8821102e 0x44c07887a1101e) (w 0x2a0c08684f301f2 0x5f40b7818d0a8a 0x1d402a898700a2 0x28c12780b50572)) (q (w 0x15f41ea4017806e 0x24b43c086b100eb 0x1a7c04186b30d76 0x1f41568193040e) (w 0x1d40ee40a3849a 0x13c40181df006a 0x1d6051827f0326 0x1242be82970ea9))) (q (q (w 0x223c4458895111a 0x1184084404980ea 0x1aec3c080758afa 0x1a7c10380830d66) (w 0x1d40ee40a38326 0x28a03ac04f006a 0x64c13f824d055a 0x17c4259407580ea)) (q (w 0x6b40f089fd0442 0x21bc40188dd0776 0x200445182350d8e 0x7cc16e80751182) (w 0x1d604982bb056e 0x1e543d988cf020d 0xaec03a88bd0622 0x15f40c982b080eb))))) (q (q (q (q (w 0x223405985ed09ea 0x2244447888b112a 0xaec15b804900ea 0x27ac48b821a8093) (w 0x230c45d88b5046e 0xaec0b280491126 0x5c15c896f05ce 0x2adc0b540498266)) (q (w 0x1dc203ac57d13d6 0x16ec5678865077e 0x15f403a8755135a 0x17b429780c48127) (w 0x229c3c988670ee6 0x23402b80931166 0x64c103806b004e 0x1f6157807d055a))) (q (q (w 0x72c00a88970019 0x6340c9804f01a6 0x24e228805104fe 0x7e2f684f5003d) (w 0x15f429785b70532 0x21f41f682408147 0x1ebc2f688e90bae 0x26b405188ab10ca)) (q (w 0x1d343aa89271372 0x1a3439e407580ea 0x41414a80c70c36 0x3bc1df8219043a) (w 0x1dcc2f6852f0662 0x229c3c988670f62 0x22cc3fa885b1132 0x1ac046805700ea)))) (q (q (q (w 0xc142820701ba 0x64400a88968147 0x6340c9804f01a6 0xabc156807d0146) (w 0x1f606b8093048a 0x3a2049c0ff10e9 0x23c407d86570d2a 0x198c48f88ef0262)) (q (w 0xfb42ec87350e62 0x15c04988870482 0x81c01f83bf00ee 0x32c06e8a7d10de) (w 0xa1406b8245055a 0x13d40d6819304fe 0x1b1c3dc877b1006 0x200442f88b7115e))) (q (q (w 0x7cc135807d1182 0x2adc0e7407d8006 0x198c3a681310c76 0x1dc39a89b900ae) (w 0x21a412f82070d62 0xabc15680cb01ba 0xa1406b8245049a 0x1dd40ef819304fe)) (q (w 0xc03e88bd0622 0x176448d89ea80fb 0x90424883ed092e 0x1dc02b8093110a) (w 0x29f44368207077e 0xabc15680cb01ba 0x9fc14280d7048a 0x1de43db84f50326)))))) (q (q (q (q (q (w 0x22ec45682a9116a 0xadc03e88bf1186 0x1240b1816105ce 0xae400180370266) (w 0x1c406c4049802e 0xadc11489570552 0x7cc15c804905d2 0xaec1474049802e)) (q (w 0xa7c14d82890572 0x12414f82a90076 0x12412780988093 0x5e00b824b0356) (w 0x402024c3e709dd 0xfcc21d81270372 0x66c091407d8b5a 0x296c1df85ed0afa))) (q (q (w 0x58c3df876300ee 0x206400d881d1016 0x2c140c5807d01e2 0x2661b88037002e) (w 0x28e078803b0035 0x26604c80f11035 0x16bc14f82710241 0x2c140c580990366)) (q (w 0xae40ba4099802e 0x93c13082b70a8a 0x5c04c80b5960a 0x10e451a80488133) (w 0x6f403385270632 0x7ac28081830336 0x6c52d823b05d2 0x62c03e80f105d2)))) (q (q (q (w 0x26401b8017160a 0x2ba400b80b50146 0x3c400d4037802e 0xdc078881e8093) (w 0xaf4010801715d2 0xde14f85fe802f 0x291a028c24d00a1 0x71c034407d828a)) (q (w 0x28e0c982ca8133 0x101c516825108f1 0x31646f8852816b 0x1f0a063c0171325) (w 0x151206cc14102b2 0x93c1788adf04ce 0x93c50e8a3281d3 0x24dc561884081df))) (q (q (w 0xc0c06c88dd13fa 0x15ac27a88ed0686 0x1184297857d0bda 0x214442b8853109e) (w 0xc16a8787109a 0x5c06381f30496 0x1934074899281f7 0x1e1a074c01701f6)) (q (w 0x5a435a40fb88c2 0x95c2f7865b119a 0x27f42bf85810dde 0xeec46e84d711c6) (w 0x68c427884109ea 0x9ec0c880d1035a 0x212c41f82b5058a 0x74429787e71092))))) (q (q (q (q (w 0x23341f7820e8203 0x13d41a586ef126e 0x1c9424d884f151e 0x16c3d28845013a) (w 0x3e4086811300a6 0x14bc0f981d10202 0x83404387668203 0x9fc14481bb02ae)) (q (w 0x294449b88410326 0xb0442182b50d22 0x1fa453e80db0172 0x4060f980cb0202) (w 0x68c37b81191081 0xb140ec41058326 0x212c0e88105020f 0xa040c980f6820b))) (q (q (w 0x4143f4824d0d2e 0x5c06c87870202 0x41624d88de8203 0x3ec00b81011099) (w 0x40627e801710a6 0x4540c98ad1130d 0xb04162811300a6 0x42612781d1056a)) (q (w 0x33c34889370c99 0x4243f480b51086 0x7cc26787870006 0x3ac163884d1096) (w 0x3ac08080fb01b2 0x2d60748017018e 0x2d4074c0eb10a1 0x42c0fc40b5802e)))) (q (q (q (w 0x3ee3e1813b0f4a 0xec2080c1ed0f85 0x93415a41098b62 0x1e7208cc1d3022b) (w 0x4060808153028e 0x213c42288071081 0x42c0a386a48247 0x215207dc10101f6)) (q (w 0x2d605a801711a2 0x103c17c841b0bf9 0x1160418044824f 0x28a093c12713e5) (w 0x64c10440a3845a 0x51e2d2822d0283 0x2d605a8a81018d 0xd02063cacb1081))) (q (q (w 0x43407d40bf817e 0x6ec04c40fb8202 0x123204cc20d041e 0x28620a9ca5f06b6) (w 0x119440e41598672 0xa4012844882c3 0x5a611987668053 0x1e943c381350f85)) (q (w 0x4fe09f877c826b 0x5ae2be81f7162d 0x5de1538a1b1631 0x299a09cc139027d) (w 0x1e3c3d5413f8696 0x1e72080c101108e 0x4d409c877f0296 0x4e61de8a90826b))))))) (q (q (q (q (q (q (w 0x52e37389dd027d 0x5f62d78197036d 0x4e20cbc2c30019 0x36c0b84139828a) (w 0xa020a2c28708a2 0x6560ca819104c6 0x6540c98acd0509 0x27fc00641958c96)) (q (w 0x6f416541b78362 0x192c0db819315b6 0x72e15f8196836f 0x9ec0b98025041d) (w 0x192c05041cf849a 0x554071818a8143 0xa1c07981910376 0x5560d085af150a))) (q (q (w 0xa1410382a302f1 0x5e606e819f08a2 0x7440898a77040d 0x786550855083b3) (w 0x12a0f4c5a50e89 0x2c070410f821e 0x2c02c41ed800a 0x9fc0e7828480b3)) (q (w 0x7ce2d581d30326 0x48a0e0c1c1108d 0xe34095812f0b66 0xe5c09681228257) (w 0x1b6c36b891f12fa 0x48e1c6812b085e 0x11ec2ab834b0f86 0x31c2c9412b8616)))) (q (q (q (w 0xfb45468852825b 0x213403f8850825f 0x2a3203fc5af0b4a 0x14b40c5861f009a) (w 0x7de0f58206809b 0x7e61518a3114a2 0x24dc428864110aa 0x212c13180990b4a)) (q (w 0xa24357899301e2 0x1f0c3c380cf109a 0x215414e81f88433 0x1abc4c9821908b2) (w 0x2344ef41f98f0e 0x86622280e50996 0x93410c80c10569 0x14414e8a511462))) (q (q (w 0x264c0c9819f02de 0x294408a42198d5e 0x67c0b78051053a 0x45635789930326) (w 0xc9c0f783330161 0xf426184cb02ce 0x42c0608447088a 0x28c410c8225022a)) (q (w 0x1440c981a1053a 0x1abc4c9819f02de 0x64c22680f7007b 0x264c0cf816f00a2) (w 0x294415a40b18d5e 0x144126819304c6 0x1abc4c9819f02de 0x146c26584b8822b))))) (q (q (q (q (w 0x213c50584f51082 0x1bbc0d28927119a 0x126c39284d30686 0x11ac546884710a6) (w 0x3cc01e862508ce 0x21340c687c31096 0x211407c80b10342 0x42c09a87a50222)) (q (w 0x45406080e500a2 0x264c357819f02de 0xf41318a30807b 0x64c0cf816f00a2) (w 0x65201ec6af1326 0x213c0e983ff03e2 0x2c642583430696 0xa1a072c0ff0e49))) (q (q (w 0x6540e8803d055a 0xb0c35789931096 0x11ec267838d099a 0x91c04580988217) (w 0x1a5c143828502e2 0x28c208ac1d10c96 0x65408a8193057e 0x1abc4c9884b0586)) (q (w 0x5c406d803c82cf 0x264c357819f03a2 0x215c2308242834b 0x1e1c42a88530f4a) (w 0x2a3415f82c101f6 0xad421b843d0c5a 0x6940ca826304ce 0x67c0c98a310322)))) (q (q (q (w 0x3ee35789931096 0x21444c5821f1491 0x28c423080a3037a 0x20c0ae88550ece) (w 0x1fa43c380d9036e 0x9421b84410422 0x212c0ca820f0412 0x3ec4fa864b1326)) (q (w 0x42c3d240a38d5e 0x1ac0428767129a 0x37412382850132 0x7440b88145109e) (w 0x3ec4fa80a303a6 0x192c35789931096 0x26a051c4cb1082 0x264c05181c70c96))) (q (q (w 0x1d9c04181c281f7 0xb0c3d2849b0272 0x264c3e180b1007a 0x132c420864b0d5e) (w 0x5ea085c0fb0146 0x42c06d827b01ea 0x264c05180fb033e 0xad2051c64b0d5e)) (q (w 0x71c16180f50bf2 0x2a3406240db8c96 0xafc22a82670f52 0x5b43c380d90582) (w 0x36c51880cb1086 0x211c42280a304f6 0x31635789930326 0x3ee082812f0a71)))))) (q (q (q (q (q (w 0x3ec2268453142d 0xad43d2810101f2 0x3140e881b10396 0x32c13c827b01b6) (w 0x211405188431096 0x1abc4c98193108e 0x13d44dc85d8818b 0x277c0ca410b8dde)) (q (w 0x264c42581d10112 0x6aa097c64b0d5e 0x99452a8a311362 0x3ec429834307da) (w 0x115408280e50a72 0x9341408787019e 0x40407f812f02de 0x64c06281670f4a))) (q (q (w 0x264c3e1819f0342 0x1334421864b0d5e 0x31642388450146 0x2640d4808902e5) (w 0xa1434b8115048e 0x1f2072c64b050e 0x21443b3842b12a2 0x8b411583f508aa)) (q (w 0x53c4298a510f0e 0x9dc1278247039e 0x192c35789930f86 0x1f606580a31086) (w 0x262c295804d10a9 0x2640fc829d04ca 0x6a4012802d03a6 0x1abc07280cb0c96)))) (q (q (q (w 0x136144884b1326 0x64426815710a1 0xe844c588550ece 0xa8c0dd83a9010e) (w 0x5740078099037e 0x1e1c22a804d0fd2 0x1f413f80db0512 0x211405188430c96)) (q (w 0x212c4c986af01ca 0x28c26680c50d26 0x211c3258993108a 0x9fc0ae80988033) (w 0x264c32586af1096 0x31c03b8ae4809b 0x3642958767034e 0xb40c581c506ce))) (q (q (w 0x29f412782470806 0x1f0c425804d04ee 0x210426388470d5e 0x71c34480190992) (w 0x264c325820f03a2 0xa1c0e48190809b 0x212c10781c7009a 0x13632586af1326)) (q (w 0x62c02080850259 0x74c0e881fd02e2 0x652020c06b1082 0x36422a80410136) (w 0x212c51986970f0e 0x211c32586af1326 0x6426388430992 0xb140cc4041809a))))) (q (q (q (q (w 0x5ec08781cf0172 0x6140bf81c70142 0x192c35789931096 0x18e126806280fb) (w 0x21e181898b1595 0x131c357806301c1 0x64020804d004a 0x3161d989e88147)) (q (w 0x6fc0438a6b04e6 0x3641318455001e 0x7f40b8814f0f0e 0x9403e80a303a2) (w 0x13403580410196 0x192c35789931096 0x21042638843108e 0xf4a007c0190992))) (q (q (w 0x1063258691018a 0x210c3e180cf0f0d 0x102026c019098e 0x14b442883bd02d2) (w 0x1344c1869107a6 0x6344208843108e 0x3c0d080c7109a 0x132426386af1326)) (q (w 0x70442140418032 0x43a026c019098e 0x40415f807d94a2 0x3c0c9804d0082) (w 0x1abc4c9884b0032 0x663a0842c801f 0xe5c1fa89590d91 0x93c06380b110a6)))) (q (q (q (w 0x28407a81a104f6 0x24432586af1326 0x21142618843098a 0xee2020c00f0982) (w 0x3fc24f884f0696 0x18c3d2885703a6 0x31c07082bf0582 0x91c03082810ac2)) (q (w 0x130c35789930f86 0x130442284c50122 0x3fc3d2404d801e 0x1f0c42581970082) (w 0x28c400784c1108a 0x10404087e88083 0x264c0268a5100f2 0x1aba020c64b0d5e))) (q (q (w 0x13600784c30e36 0x6ac09580311321 0x13403181d3109e 0x28c40308281109a) (w 0x1dc3b381c30322 0x1f0c425804100d6 0x24432586af1326 0x130442284c31086)) (q (w 0x9d407a4031801e 0x26a020c64b0142 0x294432587e9033e 0xc41318a310082) (w 0xee2020c9930d5e 0x1e9442b80c7093e 0x2c407c81a100d6 0xa1c4ef82c3058a)))))))) (q (q (q (q (q (q (q (w 0x1041268063056a 0xc41318a3114a2 0x130c32586af1326 0x130442284c50122) (w 0xd2c00c4031801e 0x1ac067884f08b2 0x1e1c0e9808710aa 0x3b40df82a30132)) (q (w 0x24432587c31096 0x130442284c31086 0xc40c98181001e 0x84a00cc6af1326) (w 0x21443b383f5077e 0x8ac0658853010e 0xa144c381bd045a 0xc40c98019029e))) (q (q (w 0x13040488843108a 0x264c3e1800f0986 0xefc3b3400f8d5e 0x38c0a3822b10a2) (w 0xe541a5884f03a6 0x663578993072e 0x24ec21780cb0509 0x214c1fa80190d96)) (q (w 0x1abc4c98193130e 0x21c0de81208033 0xd2c09140319596 0x640358689109e) (w 0xfd423d87c30062 0x64c4c388531086 0x42200cc6af1326 0x18c13e4041875e)))) (q (q (q (w 0x6a40d187e9049a 0x13635789930326 0x1abc04580df0fd1 0xca2040c99303a2) (w 0xdac020828d15ae 0x74c0c5808106ce 0x210449b804d03a2 0x3c078847b0032)) (q (w 0x1abc4c98193130e 0x10653e827e8033 0x16c4040c00f0c99 0xacc14940999326) (w 0x2f44dd409b849a 0x26c13f40a18222 0x261c00781d10132 0x211435789930326))) (q (q (w 0x116439740998032 0xefc0de8999089a 0x1d9c103878700ee 0x64c3e1869f004a) (w 0xc40a388511086 0x264c357804d1082 0x2bc439740a38196 0x1b2c4cc89f9089a)) (q (w 0x13d403b807f077e 0x6f4115884d0ece 0x52410782070506 0x18c05187e90226) (w 0x214c00787c30196 0x21144218193130e 0x51c428884f0032 0x26402688410062))))) (q (q (q (q (w 0x64c14289930d5e 0x7ca018c6af1326 0x16ec2bd83ff06ca 0xefc1ca89770e3a) (w 0x214442080870ece 0x1ac10881bd0456 0x1a240718147009a 0x64422803103a6)) (q (w 0x6635789930326 0xefc18182f50b75 0xffc3b3898b0af6 0x20c10881bd09fa) (w 0x38c4ed806b00ae 0x21040c985ab0d12 0x7440a388510346 0x2722018c6af1326))) (q (q (w 0xde401980b70826 0x2a42ec85d50b76 0x273c38e8131014e 0x1b244bb86630ce6) (w 0xe1a019c13d0da2 0x44c248805f024a 0xe4c1a1834b108a 0xefc09e85350066)) (q (w 0x7fc115876700ee 0x20fc3f388490422 0xfc0bf800f0f86 0x51c42881a31082) (w 0x213427a86af03a2 0x2442019c9930b5e 0x215405a874d13ae 0x10d42ec862d1372)))) (q (q (q (w 0x90424b815b07da 0x13d400788450922 0x14c02b85af109a 0x2040e88033040e) (w 0x1fa43c38031109e 0x9fc12280cb00a2 0xa1406e898710a6 0x1abc00c89930326)) (q (w 0x1b243618914807f 0xd2c04983930f4a 0x1d9c1df813d007e 0xcc103806b0106) (w 0x2042d7884d09ea 0x21044288031109e 0x1e1c0e881a3028e 0x91406580dd0fd2))) (q (q (w 0x64028827f050a 0x1f0c0c9898710a6 0x214200cc6af1326 0x29d407f8ac5012e) (w 0x12c13d88570f4a 0x1f0c42582b5020e 0xc64c981d10d5e 0x11409880770ecd)) (q (w 0x25c37588510cc6 0x264c0e887c311d2 0xfe16081e28067 0x1e9409a803310ae) (w 0x32c01880f9021a 0x56c21a8a168067 0x20c248824100ea 0x2b14103885100ae)))))) (q (q (q (q (q (w 0x9ec42b8a750242 0x44c08782b5020e 0x1f0c4258033108a 0xe3400c800f0d5e) (w 0x762026c99303a2 0xad4083814914ea 0x7440058113021e 0x14c141884c80eb)) (q (w 0x21141fa80310256 0x212c026884300ea 0x74400c800f0d5e 0x1b8a018c8531326) (w 0x13607f88e9026e 0x28c203ac96910a1 0x132043c2bf0586 0x2144022876700ee))) (q (q (w 0x23a437389dd027e 0x1140fa8844808b 0x21c3d2803f10ae 0x643e18031048a) (w 0xc6065899303a2 0x89c42b80751089 0x64408382410ece 0x10fc03580570106)) (q (w 0x2014141827f0422 0x16bc0d081210a56 0x62c01884f5109a 0x3c357884b0aae) (w 0x744002838d0032 0x83a018c8531326 0x9ec0c88209023e 0x2762022c5ab03a2)))) (q (q (q (w 0x11415a8053008e 0x212c018884f0b56 0x264c0e880190d5e 0x1160a588e88063) (w 0xfb41fa802f1085 0x17641e68486808f 0x213c27a834b008e 0x44c02d8845013a)) (q (w 0x21341c6800f01f2 0xa041228a8509fa 0x264c0e888530062 0x2b4474404d8d5e) (w 0xe3400787c3008e 0x264c542884d09ea 0x81402f40478d5e 0xa040c881ef001e))) (q (q (w 0x6442586af03a2 0x7a4428405b9326 0x16c1a1805714ce 0x13d442b873113ba) (w 0x6440f881d5109e 0x744025828114ea 0x213400c884b020e 0x214c3578993150a)) (q (w 0x7a4305820680b7 0x17b401788550292 0x17642ea83ed0bd6 0x13d4023884500b6) (w 0x29d40f881d5109e 0x41c02588570f4a 0x2c1c6800f009a 0x6441228a85109a))))) (q (q (q (q (w 0x74442980310502 0x6442586af1326 0xc60198844805f 0x1abc12782b50226) (w 0x213a023c99303a2 0x93c14080470496 0x3c3578993005e 0x4640d5402f8032)) (q (w 0x6840b680b914aa 0x11e02a89870fd2 0x213c026c3f50255 0x13f402889791086) (w 0x67c0d087e9109a 0xbc1c686af1326 0x1fa202ac85308f6 0x14aa028c05101ba))) (q (q (w 0x62c026884d0b5e 0x940168689109e 0x210c02088531326 0x264c023805500a2) (w 0x1aba016c02f0d5e 0x210a020c02d0502 0x154142404d809a 0x1abc0168041049e)) (q (w 0x10614286ae805b 0x67c3f4824d0501 0x1abc4c9802f0082 0x44408c80a08083) (w 0x64404d81f680ab 0x67c01286891096 0x3c1c680550fd2 0x67c13f89930d5e)))) (q (q (q (w 0x11c02880550fd2 0xbc01688450082 0x3c3578993071a 0x24dc04040198032) (w 0x5ba00cc0f10032 0xa14140819f049a 0x264c1018080805b 0x6430a80f6805f)) (q (w 0x10bc06b80c68083 0x1b9422a893b108e 0x33c4c9839b1266 0x127c3e187871086) (w 0x214c08d85e8808f 0x304422804707ea 0x1e9415a80f90222 0x215414e8a310586))) (q (q (w 0xbc01f88570082 0x64c01e816f1086 0x264c143819f0342 0xbe00c800f0d5e) (w 0x1bac528806f0505 0x21541cd82a3008e 0x264c1ee80ff07ea 0x1abc1278853048e)) (q (w 0x1f0c3c380cf084e 0xf600c81350f4a 0x15642ad80d500f5 0x13d42be87111276) (w 0x213c42886c90d96 0x19341258a8100fe 0x212c151800903b6 0x264c07887c3107e))))))) (q (q (q (q (q (q (w 0x4c00c800f0d5e 0x10b44a18a148027 0x4c42a84590bda 0x93c42982470512) (w 0x643c380cf0d5e 0x2a0442840138f86 0x264c22c86410083 0x1e1c0678289001e)) (q (w 0x22023c0190f86 0x11c42a82a3058a 0x31c3b3801310ae 0x1ac04580851082) (w 0x212c574884d03f2 0x9d4123800f1326 0x1abc017824d02e6 0x213a009c019084e))) (q (q (w 0x11ec1fa812b12f2 0x14bc02040479082 0xa2400789930c3e 0x212c03e40418032) (w 0xaac1568ad080a3 0xbc4c98019048e 0x7ac004405b8d5e 0x5cc02d82a302f2)) (q (w 0x640178247049a 0x210c42589930d5e 0x42c481405b8026 0x2a04423884f10a2) (w 0x3c4c9846b0496 0x213a02fc44d0f0e 0x1cec07189b902a2 0x215415580410376)))) (q (q (q (w 0x11343b383ed00be 0x16c01480850ad2 0x2ba442680131086 0x91c126817310a6) (w 0x264c0178245049e 0x4e00c800f0d5e 0x98c25784b1059d 0x49c02640298922)) (q (w 0x2d44238029108a 0x1abc4258155109a 0x14c0058005001e 0x264c044884100ae) (w 0x214c00c80f30026 0x213c27e80cc8053 0x4c425802902aa 0x271a014c6af1326))) (q (q (w 0x12440f083ed00be 0x1144228149092a 0x2144427884d09ea 0xb2c56281d50b5e) (w 0x9d453a81f10f4a 0x1f0c15a804b048a 0x210402b800b001e 0x214c04187670112)) (q (w 0x41c42b829d1462 0x74451d80290546 0x212c35780191326 0x277c014c01300a6) (w 0x98c006402f9326 0xa4568884b005e 0x264c00981d10032 0x9d453a8206805f))))) (q (q (q (q (w 0x44c0288107056a 0xa456886af1096 0x264c00981d104c6 0xf442140418032) (w 0xad4025812710ae 0x3c4258a3b020e 0x1abc141800b000a 0x74400c802915a2)) (q (w 0x21144c985b10026 0x25c42b403d8082 0x3e408687a5007e 0x21440208845007a) (w 0x3c401785a5126e 0x74400c802915a2 0x28c2017c9930026 0x1a24131827501ea))) (q (q (w 0x2b44017884f0b56 0x264c00981d10052 0x1fa2009c0190d5e 0x9dc03182b500a6) (w 0xa600c86af0026 0x9e421386c103f1 0x16bc00c86af0026 0x2b42017c9930102)) (q (w 0x21140e880330052 0x210c06e89b70fd2 0x9dc52a80bd005e 0xbc400c86af0026) (w 0x16ac42780f1126e 0xc2019c9930102 0xad4014811315a2 0x27d406e87e903a2)))) (q (q (q (w 0x1abc009827704f2 0x213c07889370032 0x664c980810b56 0x11c01780551089) (w 0x214c00c884303da 0x16bc178884d0066 0x3c00980810b62 0x1e2a007c9930d5e)) (q (w 0x3a004c00d0012 0x64c0a7400d81d6 0x4e0b182e8801f 0x6632587990419) (w 0x32009c23b0025 0x255c00740298572 0xae415d82b703ae 0xaf4021803b114a))) (q (q (w 0x3c41f280f10982 0x247c0398102801f 0x4c434186870cfa 0x1dc09b8783019e) (w 0x3fc24f8763077e 0x296c3d081ad0026 0x204c40487df0576 0x1304407880d1036)) (q (w 0x24400180f10986 0x4319803b0042 0xb2c046402f801e 0x4c0c789a70326) (w 0xec262864b0452 0xbc00780010c66 0x5ac539806c8027 0x13c28789a901fe)))))) (q (q (q (q (q (w 0x75c0ba81dd093e 0xadc0ef8217042a 0xec15c80130576 0x8400786330002) (w 0x130426280030122 0x3e15281e48003 0x64c0ef82b70019 0xbe14280138052)) (q (w 0x82456681eb03bd 0xa8400b403184c6 0xbc018864b001a 0x77a017c01303a2) (w 0x34131829f0572 0xb6017802d0063 0x192c0a782b9006d 0x4c018827e805f))) (q (q (w 0xce00b800c8027 0x128c07440378c96 0x91c13d80370412 0xb4031889d0026) (w 0xadc4d380088027 0x4c0e3889d001a 0x7f40a780328013 0x4c01880090402)) (q (w 0x2410185f68013 0x18ba004c0310026 0x99c0ef401388e6 0x9fc0c980338c16) (w 0x2415c802d14fa 0xab410340378062 0x9fc123803b8946 0xdc003802b004a)))) (q (q (q (w 0x34018802d113a 0x54c47488808057 0x22f411c814f0f66 0x3415e84a30576) (w 0x13d42ea8733015e 0x22a427e80d11162 0x1f5c015800b113a 0x9fc12382451172)) (q (w 0x261c0ad85eb10d2 0x88c0be40378062 0x2b840b2403d940e 0x3415d8b1903da) (w 0xcfc0de82070106 0xf401b862d0c56 0x744016889d0346 0xae01880090056))) (q (q (w 0x227401580290321 0xca014c03104fe 0xa40c9800d0572 0xba2014c0310012) (w 0x2aa015c2a1047a 0x10d40ac402d8c96 0x221c55a8491092a 0x1ee42a681330126)) (q (w 0x215c48a801d047e 0x15c3bd83bf05aa 0x9453e87dd0106 0x22f405d80cb00d6) (w 0x22dc32582af049e 0x81c2d8886f0b56 0x93c00981bd0412 0x100c0c98285028e))))) (q (q (q (q (w 0x11b43f8401d9352 0x20c1fb87eb0d76 0x2940708165086a 0x1134006823f0576) (w 0xa40de80e30a5a 0x6e414280250a92 0x6bc26a40298026 0x198c48e8131133a)) (q (w 0xfdc31d87590eae 0xfec12984e90006 0xaec035802f0106 0x1ba2017c0570926) (w 0x38404789630746 0xc6024802502c6 0x29f4018802f0039 0x288411c82ad055e))) (q (q (w 0x153409982bd02b2 0x845038177037a 0x91c126824f02fe 0x26a4012827b0196) (w 0x18d42f5812904ee 0xbc15c8402805f 0xbe13b89a9048e 0xc613b89a90185)) (q (w 0xce2a380c90239 0x8415e80a50091 0xde1268025005e 0x82421b85b10051) (w 0xab4157801d01c2 0xcc01b8229057a 0x93c017803102fe 0x9ec13b8247049a)))) (q (q (q (w 0x3200ec00d004a 0x9c13d82470032 0x6613b89a9013e 0x6a012c0010019) (w 0x264c0108029857a 0x66012801901e2 0xec012c0f10051 0x93400680211352)) (q (w 0x9dc013827b048e 0x11340af4029813e 0xaec316858b0f42 0xaf41b880e7055e) (w 0x287c40e880d081a 0x32c12780f10006 0x26a401d801901ba 0x9ec04f80270052))) (q (q (w 0x34126824704ee 0x66010800c8007 0x91c126803b0019 0x7413b89a904f6) (w 0x39c50f801a803b 0x9c235862c804f 0x264c00c82770036 0x38400e8993057a)) (q (w 0x3c40018005049a 0xa8c2a480128007 0xa140338142800b 0x93c20182a3000a) (w 0x2042002c003048e 0x3c41054013957a 0x207c0b084808033 0x20443c180130f42))))))))) (q (q (q (q (q (w 0xaf412780f11042 0xab432583750576 0x13c2be801e8027 0x9640d9837d112e) (w 0x100c40180d302ea 0x50200dc2450c96 0x192c004801b0452 0x4c0248247049e)) (q (w 0x2615e82b9055a 0x13d444d81d305a5 0x187439d89b90baa 0x3c423088970b36) (w 0xd4285850d0a4a 0x5d405987e100e2 0x9d414f840301a6 0x91432580090512))) (q (q (w 0xaf415c8247049e 0xa8454d80048013 0xae415e80090c2a 0xadc0c981cc8013) (w 0x2a6c15c80190027 0xa8400480230c2a 0xaf400c401b857a 0x2413f82b90026)) (q (w 0x13c00a889c8027 0x1e408c81fb0072 0x22940c6864b0172 0x143c2848a7301a6) (w 0x225c45081830312 0x227407e8010802b 0x8c4117887b0276 0xad402c81130fa2)))) (q (q (q (w 0x247400a816f03a2 0x1eb425289d70eae 0xa0413f864b0576 0x142453980d30ac2) (w 0x22940c182b90312 0x2054030850f057a 0x4c44488a101e2 0x1eb2004c01b0012)) (q (w 0x1c4452805d0576 0x22243c88a73057a 0x142428781871142 0xa7c14d82890036) (w 0xb8c01640118012 0x3c42cd4013853e 0x2400880130572 0x6d413180688013))) (q (q (w 0x4e15e802a8023 0x5600682bd0085 0x3c011833f07f1 0xa12007c249022e) (w 0xa8401180038006 0x6e0f380628033 0x79c008817512c9 0x98c0da824f1476)) (q (w 0x6c04a8a548023 0x2e0058063017a 0x93c1408011050d 0xbc429080ee8023) (w 0x2c1438011017e 0x9fa003c24f000e 0x2400b40038006 0x2c00080168017))))) (q (q (q (w 0x9640ce827e8017 0x2c15086151536 0x4e009800a8023 0x99c00bc2b90021) (w 0xa84001819b0c56 0xadc008401b8016 0x432640118572 0xa84001801b0a3e)) (q (w 0x1c32640018016 0x2b6c14084dd014a 0x194002814d0372 0x415c82b70022) (w 0x185454d80130006 0x615e800b0542 0x640054003804a 0x2c0078016800b))) (q (q (w 0x2457480050326 0x10c2003c0030002 0x2ba4003814d04ce 0x1400180010012) (w 0x8400582a1057a 0xd002a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h55 h59 h61 h76 h79 h93 h94 h95 h97 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1167,Z2096,Z2994⟩,⟨⟨Z326,Z4129,Z326,Z326⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2757,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1203,(R u98 Z2154 98),Z3111⟩,⟨⟨Z369,Z4150,Z369,Z369⟩,Z1427,Z2341,Z3564⟩,⟨(R Z697 u30 30),Z1791,Z2633,Z3828⟩,⟨Z961,Z1993,(R u127 Z2837 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4067,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1228,Z2214,Z3220⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R u93 Z1533 93) 94),(R u127 Z2411 127),Z3665⟩,⟨Z784,(R u98 Z1840 98),Z2679,Z3861⟩,⟨Z1021,Z2025,Z2891,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z249,Z4104,Z249,Z249⟩,(R u82 Z1323 82),Z2242,Z3337⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1632 u30 30) u64 64),Z2472,Z3733⟩,⟨Z819,Z1893,Z2727,Z3899⟩,⟨(R u18 Z1089 18),Z2056,Z2958,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1177 u95 95),Z2109,Z3001⟩,⟨⟨Z342,Z4134,Z342,Z342⟩,Z1394,Z2307,Z3467⟩,⟨(R Z644 u29 29),Z1754,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z2768,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R (R Z2191 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,(R Z1441 u76 76),Z2349,Z3619⟩,⟨(R u31 Z727 31),(R Z1796 u97 97),(R Z2645 u123 123),Z3832⟩,⟨Z965,Z2002,(R u127 Z2846 127),Z3951⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4071,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,(R Z2221 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z472,(R u94 Z1538 94),(R u127 Z2422 127),Z3682⟩,⟨Z788,Z1860,Z2691,Z3866⟩,⟨Z1053,Z2031,(R Z2907 u128 128),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4110,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1334 82),Z2254,Z3378⟩,⟨Z571,(R (R Z1657 u95 95) u128 128),(R Z2482 u128 128),Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1901 u97 97),Z2736,Z3906⟩,⟨(R u82 Z1109 82),Z2061,(R (R Z2964 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4025,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1182,Z2117,Z3016⟩,⟨⟨(R Z351 u79 79),Z4138,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1404,(R Z2326 u125 125),Z3495⟩,⟨(R u93 Z663 93),Z1768,Z2594,Z3803⟩,⟨Z938,(R (R Z1979 u47 47) u55 55),Z2787,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,Z1217,Z2197,(R Z3123 u128 128)⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,(R u94 (R u93 Z1481 93) 94),Z2359,Z3635⟩,⟨(R Z746 u47 47),Z1824,Z2653,Z3839⟩,⟨(R u18 Z983 18),Z2010,(R u127 Z2852 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4075,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1277,Z2226,Z3318⟩,⟨Z520,(R u63 (R u31 Z1560 31) 63),(R (R Z2456 u47 47) u64 64),Z3688⟩,⟨Z792,Z1874,Z2696,Z3875⟩,⟨(R u93 Z1063 93),Z2045,Z2912,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z305,Z4115,Z305,Z305⟩,Z1355,Z2266,Z3397⟩,⟨Z586,(R u34 (R u1 Z1669 1) 34),(R Z2487 u128 128),Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),(R Z2748 u125 125),Z3912⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2067,Z2969,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,(R u34 Z2137 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z359,Z4143,Z359,Z359⟩,Z1414,Z2332,Z3524⟩,⟨Z676,Z1780,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z951,Z1986,Z2802,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,Z1224,Z2205,(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u93 Z1528 93) 94),Z2368,Z3644⟩,⟨Z780,(R u98 Z1829 98),Z2665,Z3854⟩,⟨(R u82 Z1000 82),Z2018,(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1308 18),Z2233,Z3327⟩,⟨Z531,(R u63 (R u31 Z1572 31) 63),(R Z2461 u64 64),Z3719⟩,⟨Z796,Z1886,(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨Z1072,Z2052,(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,Z1375,(R Z2275 u76 76),Z3445⟩,⟨Z618,(R u98 Z1736 98),Z2525,Z3763⟩,⟨(R u82 Z901 82),(R u34 Z1924 34),(R Z2752 u125 125),Z3916⟩,⟨(R u31 Z1146 31),Z2080,Z2978,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4016,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1168,Z2100,Z2995⟩,⟨⟨Z329,Z4130,Z329,Z329⟩,(R Z1391 u123 123),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z627,Z1746,(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z2761,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,(R u98 Z2157 98),Z3112⟩,⟨⟨Z374,Z4151,Z374,Z374⟩,Z1429,Z2343,Z3570⟩,⟨(R u94 Z700 94),Z1792,(R Z2641 u123 123),Z3829⟩,⟨Z962,Z1994,(R u127 Z2840 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4068,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1231,(R Z2217 u123 123),(R u94 Z3221 94)⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u93 Z1534 93) 94),(R u127 Z2414 127),Z3668⟩,⟨Z785,Z1852,Z2680,Z3862⟩,⟨Z1023,Z2027,Z2897,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z261,Z4107,Z261,Z261⟩,(R u94 (R u82 Z1325 82) 94),Z2243,Z3339⟩,⟨(R (R Z561 u76 76) u79 79),(R u94 Z1643 94),Z2474,Z3735⟩,⟨Z823,Z1894,Z2729,Z3900⟩,⟨(R Z1100 u30 30),Z2057,(R (R Z2959 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1179 u95 95),(R Z2112 u97 97),Z3003⟩,⟨⟨Z345,Z4135,Z345,Z345⟩,Z1397,Z2313,Z3488⟩,⟨(R u93 Z650 93),Z1763,(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z2781,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R (R Z2193 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z388,Z4155,Z388,Z388⟩,(R Z1446 u76 76),Z2356,Z3620⟩,⟨(R u31 Z736 31),Z1799,(R Z2646 u123 123),Z3833⟩,⟨Z966,Z2005,(R u127 Z2847 127),Z3952⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u93 Z1268 93),(R Z2222 u123 123),(R u127 Z3260 127)⟩,⟨Z512,(R u94 Z1540 94),(R u127 Z2425 127),Z3683⟩,⟨Z789,Z1866,Z2692,Z3868⟩,⟨(R u93 Z1057 93),Z2039,(R Z2909 u128 128),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,Z1341,Z2255,Z3380⟩,⟨Z580,(R u34 (R u1 Z1663 1) 34),(R Z2484 u128 128),Z3741⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1903 u97 97),Z2738,Z3908⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2062,Z2965,Z3994⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1191,(R u34 Z2125 34),Z3017⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,Z1407,(R Z2327 u125 125),Z3496⟩,⟨(R u93 Z664 93),Z1769,Z2597,Z3805⟩,⟨Z948,(R (R Z1982 u47 47) u55 55),Z2788,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,Z1218,Z2198,Z3177⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u93 Z1490 93),Z2361,Z3639⟩,⟨Z777,(R u98 Z1826 98),Z2654,Z3840⟩,⟨(R u82 Z997 82),Z2011,Z2855,Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u93 Z1280 93),Z2229,Z3319⟩,⟨Z522,(R u63 (R u31 Z1562 31) 63),(R (R Z2458 u47 47) u64 64),Z3706⟩,⟨Z793,Z1875,Z2697,Z3876⟩,⟨(R u93 Z1064 93),Z2046,(R (R Z2933 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z307,Z4117,Z307,Z307⟩,(R u31 Z1358 31),Z2270,Z3399⟩,⟨Z587,(R u34 Z1723 34),Z2488,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1912 34),Z2749,Z3913⟩,⟨Z1129,Z2068,Z2971,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z361,Z4144,Z361,Z361⟩,Z1421,Z2333,Z3525⟩,⟨(R Z692 u30 30),Z1782,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z952,Z1987,Z2804,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4048,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1225,Z2207,(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R u93 Z1529 93) 94),Z2369,Z3652⟩,⟨Z781,(R u98 Z1836 98),Z2666,Z3858⟩,⟨(R u82 Z1007 82),Z2019,(R (R Z2883 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4093,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1311 u30 30),Z2236,Z3328⟩,⟨Z554,(R u63 (R u31 Z1573 31) 63),Z2463,Z3721⟩,⟨Z797,Z1887,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1076,Z2053,Z2946,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,Z1381,Z2276,Z3446⟩,⟨Z619,(R u98 Z1739 98),(R Z2537 u97 97),Z3765⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z2753,Z3917⟩,⟨Z1156,Z2089,Z2989,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4017,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1174,Z2102,Z2997⟩,⟨⟨Z332,Z4131,Z332,Z332⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨Z631,Z1751,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2762,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,(R u98 Z2160 98),Z3113⟩,⟨⟨Z375,Z4152,Z375,Z375⟩,Z1433,Z2345,Z3613⟩,⟨(R u94 Z717 94),(R Z1794 u97 97),(R Z2642 u123 123),Z3830⟩,⟨Z963,Z1995,(R u127 Z2841 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4069,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1235,(R Z2219 u123 123),(R u94 Z3222 94)⟩,⟨Z460,(R u94 (R u93 Z1535 93) 94),(R u127 Z2416 127),Z3670⟩,⟨Z786,Z1854,Z2681,Z3863⟩,⟨(R Z1044 u29 29),Z2028,Z2901,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z262,Z4108,Z262,Z262⟩,(R u82 Z1329 82),Z2250,Z3341⟩,⟨(R (R Z563 u76 76) u79 79),(R u94 Z1644 94),Z2476,Z3737⟩,⟨(R (R Z825 u76 76) u79 79),Z1898,Z2732,Z3901⟩,⟨(R u82 Z1103 82),Z2059,(R (R Z2960 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4023,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1180 u95 95),(R Z2114 u97 97),Z3007⟩,⟨⟨(R Z348 u79 79),Z4136,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1401,(R Z2323 u125 125),Z3489⟩,⟨(R u93 Z652 93),Z1764,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨Z917,Z1958,Z2782,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R (R Z2195 u47 47) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R u94 (R u93 Z1478 93) 94),Z2357,Z3632⟩,⟨(R u31 Z738 31),(R u34 Z1802 34),Z2647,Z3835⟩,⟨Z970,Z2008,(R u127 Z2849 127),Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u93 Z1273 93),Z2223,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z513,(R u94 Z1541 94),(R Z2430 u79 79),Z3684⟩,⟨Z790,Z1867,Z2693,Z3873⟩,⟨(R u93 Z1058 93),Z2040,(R Z2910 u128 128),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z302,Z4112,Z302,Z302⟩,(R u31 Z1346 31),Z2257,Z3384⟩,⟨Z581,(R u34 (R u1 Z1666 1) 34),(R Z2485 u128 128),Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2739,Z3909⟩,⟨(R u82 Z1115 82),Z2064,Z2966,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R u34 Z2126 34),Z3071⟩,⟨⟨Z356,Z4140,Z356,Z356⟩,Z1410,(R Z2328 u125 125),Z3505⟩,⟨(R Z666 u79 79),Z1770,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z949,(R (R Z1983 u47 47) u55 55),Z2789,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1222,Z2200,Z3194⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2363,Z3641⟩,⟨Z778,(R u98 Z1827 98),Z2655,Z3841⟩,⟨(R u82 Z998 82),Z2014,Z2872,Z3958⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1285,Z2230,Z3323⟩,⟨Z525,(R u63 (R u31 Z1563 31) 63),(R (R Z2459 u47 47) u64 64),Z3716⟩,⟨Z794,Z1877,Z2699,Z3877⟩,⟨Z1065,Z2047,(R (R Z2934 u59 59) u61 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,Z1369,(R Z2271 u76 76),Z3437⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),Z2499,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),(R Z2750 u125 125),Z3914⟩,⟨(R u31 Z1134 31),Z2076,Z2972,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z365,Z4146,Z365,Z365⟩,Z1424,Z2337,Z3534⟩,⟨(R Z694 u30 30),Z1789,Z2624,Z3826⟩,⟨Z953,Z1988,Z2805,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4049,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1226,Z2209,(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R u93 Z1530 93) 94),Z2370,Z3656⟩,⟨Z782,(R u98 Z1837 98),Z2671,Z3859⟩,⟨(R u82 Z1009 82),Z2020,(R (R Z2884 u55 55) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2239,Z3333⟩,⟨Z558,Z1606,Z2468,Z3722⟩,⟨Z817,Z1888,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u18 Z1077 18),Z2054,Z2947,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,(R Z1388 u95 95),Z2281,Z3452⟩,⟨Z620,(R u98 Z1740 98),(R Z2538 u97 97),Z3773⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z2755,(R Z3918 u76 76)⟩,⟨Z1158,Z2091,Z2990,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),Z2106,Z2998⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨(R Z639 u29 29),Z1752,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z2767,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,Z2170,Z3117⟩,⟨⟨Z377,Z4153,Z377,Z377⟩,Z1438,Z2348,Z3617⟩,⟨Z719,(R Z1795 u97 97),(R Z2644 u123 123),Z3831⟩,⟨Z964,Z1996,(R u127 Z2843 127),Z3949⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u93 Z1262 93),(R Z2220 u123 123),(R u94 Z3223 94)⟩,⟨Z471,(R u94 (R u93 Z1536 93) 94),(R u127 Z2420 127),Z3680⟩,⟨Z787,Z1855,Z2682,Z3864⟩,⟨(R u93 Z1051 93),Z2030,(R Z2906 u128 128),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4109,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u94 (R u82 Z1332 82) 94),Z2252,Z3342⟩,⟨Z569,(R u94 Z1646 94),Z2479,Z3738⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1900 u97 97),Z2733,Z3903⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2060,(R (R Z2961 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1181 u95 95),(R Z2115 u97 97),Z3013⟩,⟨⟨(R Z350 u79 79),Z4137,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1402,(R Z2325 u125 125),Z3491⟩,⟨(R u93 Z654 93),Z1765,(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨Z925,Z1959,Z2783,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R (R Z2196 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R u94 (R u93 Z1479 93) 94),Z2358,Z3633⟩,⟨(R u31 Z741 31),(R u34 Z1813 34),Z2652,Z3837⟩,⟨(R u18 Z981 18),Z2009,(R u127 Z2850 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1274 93),Z2224,Z3317⟩,⟨Z519,(R u94 Z1552 94),Z2435,Z3686⟩,⟨Z791,Z1868,Z2694,Z3874⟩,⟨Z1059,Z2042,(R Z2911 u128 128),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z304,Z4113,Z304,Z304⟩,(R u31 Z1347 31),Z2261,Z3392⟩,⟨Z585,(R u34 (R u1 Z1668 1) 34),(R Z2486 u128 128),Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R Z2747 u125 125),Z3911⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2065,Z2968,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1197,(R u34 Z2128 34),Z3085⟩,⟨⟨Z357,Z4142,Z357,Z357⟩,Z1413,Z2329,Z3517⟩,⟨Z671,Z1778,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z2795,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,Z1223,Z2203,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4161,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u94 (R u93 Z1527 93) 94),Z2367,Z3642⟩,⟨Z779,(R u98 Z1828 98),Z2664,Z3848⟩,⟨(R u82 Z999 82),Z2017,(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2231,Z3325⟩,⟨Z530,(R u63 (R u31 Z1571 31) 63),(R (R Z2460 u47 47) u64 64),Z3718⟩,⟨Z795,Z1881,Z2700,Z3878⟩,⟨(R u93 Z1069 93),Z2051,(R (R Z2935 u59 59) u61 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z309,Z4124,Z309,Z309⟩,Z1370,(R Z2273 u76 76),Z3439⟩,⟨Z590,(R u98 Z1735 98),Z2513,Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),(R Z2751 u125 125),Z3915⟩,⟨(R u31 Z1140 31),Z2077,Z2977,Z4008⟩⟩⟩,⟨⟨⟨⟨Z113,Z4032,Z113,Z113⟩,Z1202,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z366,Z4148,Z366,Z366⟩,Z1425,Z2339,Z3546⟩,⟨(R Z695 u30 30),Z1790,Z2627,Z3827⟩,⟨Z960,Z1990,(R u127 Z2834 127),Z3942⟩⟩,⟨⟨⟨Z194,Z4065,Z194,Z194⟩,Z1227,Z2211,(R (R Z3203 u30 30) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u93 Z1532 93) 94),Z2380,Z3661⟩,⟨Z783,(R u98 Z1839 98),Z2678,Z3860⟩,⟨(R u82 Z1011 82),Z2021,Z2888,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z244,Z4101,Z244,Z244⟩,(R u94 (R u82 Z1319 82) 94),Z2241,Z3335⟩,⟨(R (R Z559 u76 76) u79 79),(R u31 Z1614 31),Z2470,Z3724⟩,⟨Z818,Z1892,(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u18 Z1082 18),Z2055,Z2948,Z3981⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3456⟩,⟨Z622,(R u98 Z1742 98),(R Z2539 u97 97),Z3774⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2756,(R (R Z3919 u76 76) u79 79)⟩,⟨Z1165,Z2093,Z2992,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
