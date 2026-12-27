import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2538205 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 113812943986823) (lf 13724918087124272185396) (lf 141838208024582)) (node (lf 14698111123) (lf 1712209) (lf 3178789) (lf 14698111123)) (node (lf 26941189349391) (lf 1117012018962530504) (lf 3424627) (lf 26941189349391)) (node (lf 101167352037526) (lf 136904835670185) (lf 126457662455886) (lf 101167352037526))) (node (node (lf 13423149193) (lf 14027399367) (lf 13872528070710125199448) (lf 13423149193)) (node (lf 1482925) (lf 120410819158163) (lf 3506491) (lf 1482925)) (node (lf 7583703085) (lf 120410617757850) (lf 3383707) (lf 7583703085)) (node (lf 1531963) (lf 1062978719843958954) (lf 133055537627226) (lf 1531963))) (node (node (lf 43433863536647) (lf 120410416439435) (lf 14020102025498287898684) (lf 43433863536647)) (node (lf 12416524455) (lf 14832836821) (lf 3424599) (lf 12416524455)) (node (lf 133603213615283) (lf 1810649) (lf 2031736) (lf 133603213615283)) (node (lf 1548349) (lf 1925351) (lf 138554706460786) (lf 1548349))) (node (node (lf 14161240211) (lf 15906611405) (lf 8658034801) (lf 14161240211)) (node (lf 129205167022219) (lf 118761685926086) (lf 3506535) (lf 129205167022219)) (node (lf 16443154611) (lf 15638257891) (lf 126456051843126) (lf 16443154611)) (node (lf 4228309039) (lf 1085497268139327664) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 9799024774) (lf 127008023109831) (lf 136905641320661) (lf 9799024774)) (node (lf 120409073868947) (lf 16174948557) (lf 3359023) (lf 120409073868947)) (node (lf 11142112669538808283150) (lf 12765570287955625000986) (lf 3342709) (lf 11142112669538808283150)) (node (lf 3825655849) (lf 59930564976683) (lf 136353267253326) (lf 3825655849))) (node (node (lf 2885902347) (lf 15638077641) (lf 136905641238745) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 133605361344659) (lf 3440961) (lf 10847144912192706764806)) (node (lf 131953275027624) (lf 8389369941) (lf 3506559) (lf 131953275027624)) (node (lf 11584834534455803985946) (lf 139104127639757) (lf 131956831289446) (lf 11584834534455803985946))) (node (node (lf 11745222791) (lf 1053962173263995018) (lf 139104597410012) (lf 11745222791)) (node (lf 15637815465) (lf 52232775721043) (lf 3359067) (lf 15637815465)) (node (lf 133603213598867) (lf 1859683) (lf 117659421818926) (lf 133603213598867)) (node (lf 499765) (lf 1892527) (lf 499765) (lf 499765))) (node (node (lf 5838921751) (lf 43435743043599) (lf 3187075) (lf 5838921751)) (node (lf 1053944579064422538) (lf 1777753) (lf 3391851) (lf 1053944579064422538)) (node (lf 1499191) (lf 15504007335) (lf 136351656640566) (lf 1499191)) (node (lf 1441222253663977520) (lf 1666395641519685682) (lf 1441222253663977520) (lf 1441222253663977520)))) (node (node (node (lf 10134610055) (lf 963883583378350214) (lf 139104933028053) (lf 10134610055)) (node (lf 1269903) (lf 63228026200147) (lf 3277107) (lf 1269903)) (node (lf 11745452199) (lf 121510733439179) (lf 3539321) (lf 11745452199)) (node (lf 8120639541) (lf 1630361895557480490) (lf 128657222615126) (lf 8120639541))) (node (node (lf 13624270987) (lf 1663051) (lf 136905574121688) (lf 13624270987)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3178821) (lf 127005875314855)) (node (lf 63225878470707) (lf 139103053766869) (lf 1523770) (lf 63225878470707)) (node (lf 103916399583387) (lf 139104127393965) (lf 131957099724906) (lf 103916399583387))) (node (node (lf 3422740499) (lf 6241787981) (lf 1139544861982818492) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 12617996333166656897046) (lf 3490139) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 16242229475) (lf 131953073193006) (lf 3825639475)) (node (lf 103916332548268) (lf 62129722695729) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 12282159239) (lf 12322848423038629232654) (lf 3350935) (lf 12282159239)) (node (lf 12684992683) (lf 8120901717) (lf 3375473) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 62129454243913) (lf 126456320278586) (lf 11437260579666835849238)) (node (lf 1679561) (lf 133605898215603) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355901063) (lf 1646665) (lf 1135041812513849524) (lf 13355901063)) (node (lf 434217) (lf 120410953392339) (lf 3424567) (lf 434217)) (node (lf 1450033) (lf 120960977617098) (lf 3416479) (lf 1450033)) (node (lf 101717040857256) (lf 130307900334251) (lf 138552827412566) (lf 101717040857256))) (node (node (lf 11543879818) (lf 120410416455883) (lf 2072701) (lf 11543879818)) (node (lf 1035923583082487942) (lf 7852499029) (lf 3539279) (lf 1035923583082487942)) (node (lf 11289920815357093109778) (lf 1135028616763703500) (lf 1884262) (lf 11289920815357093109778)) (node (lf 103366643826842) (lf 1974507) (lf 133057014022256) (lf 103366643826842))) (node (node (lf 10403111059) (lf 14832738507) (lf 210015311609918) (lf 10403111059)) (node (lf 102816082665643) (lf 119311441748167) (lf 3162467) (lf 102816082665643)) (node (lf 7852204085) (lf 1612345848116297798) (lf 102266795671606) (lf 7852204085)) (node (lf 516155) (lf 13577380161131920359472) (lf 516155) (lf 516155))) (node (node (lf 963870385950048390) (lf 113813078204559) (lf 3514795) (lf 963870385950048390)) (node (lf 15906349229) (lf 16711885015) (lf 3482023) (lf 15906349229)) (node (lf 101717107859607) (lf 136904835915977) (lf 136351925076026) (lf 101717107859607)) (node (lf 1630279) (lf 133605831098546) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1138823) (lf 127008023060679) (lf 13724936101522781667380) (lf 1138823)) (node (lf 12550627467) (lf 14027448525) (lf 3260709) (lf 12550627467)) (node (lf 11142112670088899674150) (lf 1794139) (lf 3506547) (lf 11142112670088899674150)) (node (lf 100617260679318) (lf 1117024664621465800) (lf 128656685744206) (lf 100617260679318))) (node (node (lf 1812062219) (lf 14564270279) (lf 13872528070710125199416) (lf 1812062219)) (node (lf 12081004712) (lf 133605361377491) (lf 3522875) (lf 12081004712)) (node (lf 7583703081) (lf 1810525) (lf 3408255) (lf 7583703081)) (node (lf 33539064487979) (lf 1941613) (lf 136354072559706) (lf 33539064487979))) (node (node (lf 1216014781350232070) (lf 129207314768011) (lf 139104664527069) (lf 1216014781350232070)) (node (lf 15637749927) (lf 16443449557) (lf 3473751) (lf 15637749927)) (node (lf 102816619585683) (lf 1810641) (lf 2064508) (lf 102816619585683)) (node (lf 499771) (lf 1925327) (lf 138555109113976) (lf 499771))) (node (node (lf 14161436819) (lf 8707854109071898132620) (lf 1056889) (lf 14161436819)) (node (lf 837765199746654346) (lf 118761685926038) (lf 3178857) (lf 837765199746654346)) (node (lf 12685090997) (lf 128108608643271) (lf 128655075131446) (lf 12685090997)) (node (lf 1441185969646010416) (lf 1990771) (lf 1441185969646010416) (lf 1441185969646010416)))) (node (node (node (lf 1105927) (lf 118211393151111) (lf 136905641320629) (lf 1105927)) (node (lf 120409073868939) (lf 16174948553) (lf 3457327) (lf 120409073868939)) (node (lf 11879702695) (lf 12765570287955624935450) (lf 3375481) (lf 11879702695)) (node (lf 466999) (lf 1630362445917470794) (lf 138552290541646) (lf 466999))) (node (node (lf 9597722763) (lf 14027399305) (lf 136905641238713) (lf 9597722763)) (node (lf 100617059377319) (lf 1089990970954121427) (lf 3473729) (lf 100617059377319)) (node (lf 131953275011240) (lf 14832853205) (lf 3539327) (lf 131953275011240)) (node (lf 11584834533905444192282) (lf 139104127639725) (lf 133056342933606) (lf 11584834533905444192282))) (node (node (lf 13892706439) (lf 1053962173398212746) (lf 139104597409980) (lf 13892706439)) (node (lf 12416524425) (lf 52232775720983) (lf 3391835) (lf 12416524425)) (node (lf 837769598330101906) (lf 63229100089443) (lf 119858445107246) (lf 837769598330101906)) (node (lf 1024061) (lf 1695919) (lf 1024061) (lf 1024061))) (node (node (lf 12282159251) (lf 12322848423588720623686) (lf 3260675) (lf 12282159251)) (node (lf 1417261) (lf 5973401685) (lf 3441003) (lf 1417261)) (node (lf 31339772796967) (lf 1044962122311188646) (lf 138550679928886) (lf 31339772796967)) (node (lf 1441222253663944752) (lf 1666395090623021106) (lf 1441222253663944752) (lf 1441222253663944752)))) (node (node (node (lf 11208351879) (lf 1035941177416278150) (lf 139104933028021) (lf 11208351879)) (node (lf 1237135) (lf 63228026216531) (lf 3309875) (lf 1237135)) (node (lf 11745452175) (lf 121510733439131) (lf 3187075) (lf 11745452175)) (node (lf 991289) (lf 15906726115) (lf 131955757547606) (lf 991289))) (node (node (lf 11476885643) (lf 50033081294923) (lf 136905574121656) (lf 11476885643)) (node (lf 100617059360903) (lf 1089990970954113170) (lf 3342661) (lf 100617059360903)) (node (lf 63225610002451) (lf 139103053766861) (lf 1687630) (lf 63225610002451)) (node (lf 102816351084699) (lf 1135039063399416012) (lf 133056611369066) (lf 102816351084699))) (node (node (lf 3422773267) (lf 7315529805) (lf 1056863) (lf 3422773267)) (node (lf 1400875) (lf 12617969311018801217558) (lf 3539291) (lf 1400875)) (node (lf 4094074931) (lf 16242262243) (lf 133052584837166) (lf 4094074931)) (node (lf 138551150198964) (lf 13577380161132188991568) (lf 138551150198964) (lf 138551150198964))) (node (node (lf 14429642887) (lf 114912858300615) (lf 3416479) (lf 14429642887)) (node (lf 15906218155) (lf 14564384981) (lf 3408241) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 66528037642313) (lf 128655343566906) (lf 11437260579116744491030)) (node (lf 1745097) (lf 134156727894226) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13356032135) (lf 5436416071) (lf 1135043461982617780) (lf 13356032135)) (node (lf 160532187676712) (lf 133605092925651) (lf 3522871) (lf 160532187676712)) (node (lf 3288719405) (lf 990912328639266970) (lf 3441021) (lf 3288719405)) (node (lf 136351858475188) (lf 15772442827) (lf 126458467762266) (lf 136351858475188))) (node (node (lf 13691363466) (lf 129207314784459) (lf 14020102025498824900700) (lf 13691363466)) (node (lf 1035927981128999046) (lf 14564368595) (lf 3162451) (lf 1035927981128999046)) (node (lf 102816619602099) (lf 6376087639) (lf 1917034) (lf 102816619602099)) (node (lf 103366643761306) (lf 1974503) (lf 136355548954736) (lf 103366643761306))) (node (node (lf 12013723795) (lf 15906480331) (lf 8658067577) (lf 12013723795)) (node (lf 102815948431499) (lf 119311441748119) (lf 3359079) (lf 102815948431499)) (node (lf 7852236853) (lf 1612345848116297766) (lf 113261912113206) (lf 7852236853)) (node (lf 516151) (lf 16175177937) (lf 516151) (lf 516151))) (node (node (lf 1269787) (lf 13893197967) (lf 3547567) (lf 1269787)) (node (lf 8707709976289488486540) (lf 136903762043081) (lf 3539313) (lf 8707709976289488486540)) (node (lf 100617327796375) (lf 136904835915945) (lf 138550948364346) (lf 100617327796375)) (node (lf 56630687948871) (lf 2007157) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204359) (lf 118210990497927) (lf 13724936103172250435636) (lf 1204359)) (node (lf 14698111115) (lf 14027448521) (lf 3326245) (lf 14698111115)) (node (lf 11142112670088899674126) (lf 52233044189259) (lf 3539315) (lf 11142112670088899674126)) (node (lf 1515577) (lf 1080992019110232232) (lf 131955220676686) (lf 1515577))) (node (node (lf 2885804043) (lf 15638012103) (lf 13872528070710125068344) (lf 2885804043)) (node (lf 1368103) (lf 120410953375891) (lf 3375425) (lf 1368103)) (node (lf 97318457409704) (lf 6241869909) (lf 3441023) (lf 97318457409704)) (node (lf 11584834534455804051498) (lf 68727060930667) (lf 138553095848026) (lf 11584834534455804051498))) (node (node (lf 11745222795) (lf 981897982156300426) (lf 139104664395965) (lf 11745222795)) (node (lf 12416589993) (lf 16443482325) (lf 3490135) (lf 12416589993)) (node (lf 133603213631667) (lf 1777873) (lf 100067235512366) (lf 133603213631667)) (node (lf 8389107771) (lf 1925295) (lf 8389107771) (lf 8389107771))) (node (node (lf 1237015) (lf 1695823) (lf 1056881) (lf 1237015)) (node (lf 1053937981860438154) (lf 118761685827734) (lf 3342697) (lf 1053937981860438154)) (node (lf 16443187381) (lf 15638257863) (lf 131953610063926) (lf 16443187381)) (node (lf 11806492702015303909424) (lf 1666395641519816786) (lf 11806492702015303909424) (lf 11806492702015303909424)))) (node (node (node (lf 2617368583) (lf 127008023044231) (lf 139104664576213) (lf 2617368583)) (node (lf 981886983751221386) (lf 1080978823360118984) (lf 3522863) (lf 981886983751221386)) (node (lf 11879702671) (lf 12765561280206010400794) (lf 3424633) (lf 11879702671)) (node (lf 8120639543) (lf 1630362445917470762) (lf 119861129461846) (lf 8120639543))) (node (node (lf 10403029131) (lf 15638143177) (lf 136905641107641) (lf 10403029131)) (node (lf 96218610196615) (lf 981902380739747986) (lf 3522881) (lf 96218610196615)) (node (lf 1466419) (lf 14832853197) (lf 1425454) (lf 1466419)) (node (lf 103916399648939) (lf 139104396091597) (lf 136354877866086) (lf 103916399648939))) (node (node (lf 13892968591) (lf 5436448843) (lf 139104597278908) (lf 13892968591)) (node (lf 15637881001) (lf 52232641470487) (lf 3440987) (lf 15637881001)) (node (lf 1089971177462849682) (lf 194620672491619) (lf 126455514972206) (lf 1089971177462849682)) (node (lf 139100906021045) (lf 1080992568866095278) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14429642899) (lf 12322848423588720623630) (lf 3285391) (lf 14429642899)) (node (lf 4094042157) (lf 5973401673) (lf 3457387) (lf 4094042157)) (node (lf 11437260579666835947558) (lf 1908841) (lf 113262180548666) (lf 11437260579666835947558)) (node (lf 1441222253529727024) (lf 134706483716307) (lf 1441222253529727024) (lf 1441222253529727024)))) (node (node (node (lf 13355835527) (lf 1035945575462789254) (lf 1135043461982863540) (lf 13355835527)) (node (lf 10403111055) (lf 63228026183699) (lf 3359031) (lf 10403111055)) (node (lf 11745419407) (lf 121510733373595) (lf 3375485) (lf 11745419407)) (node (lf 136901614297269) (lf 15906726091) (lf 133055269191766) (lf 136901614297269))) (node (node (lf 13624369291) (lf 58829979639883) (lf 136905573990584) (lf 13624369291)) (node (lf 127005875364007) (lf 7852433491) (lf 3457359) (lf 127005875364007)) (node (lf 11289668611578937106450) (lf 16980353237) (lf 1753174) (lf 11289668611578937106450)) (node (lf 846779546229620890) (lf 1135039063399415980) (lf 136355146301546) (lf 846779546229620890))) (node (node (lf 5570256915) (lf 7315628109) (lf 1056831) (lf 5570256915)) (node (lf 58827831877675) (lf 12617996333166656798742) (lf 3318163) (lf 58827831877675)) (node (lf 7852171315) (lf 1892455) (lf 136351119769646) (lf 7852171315)) (node (lf 138551150198956) (lf 13577380161132188991536) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 14429905047) (lf 14027448523) (lf 3449251) (lf 14429905047)) (node (lf 12685025453) (lf 136903762043093) (lf 3441009) (lf 12685025453)) (node (lf 101717107957927) (lf 13282196226605859799080) (lf 131953878499386) (lf 101717107957927)) (node (lf 1745101) (lf 134156727894194) (lf 1745101) (lf 1745101)))) (node (node (node (lf 7305658333200028598407) (lf 7047028807) (lf 2039929) (lf 7305658333200028598407)) (node (lf 1417385) (lf 118211795902611) (lf 3359035) (lf 1417385)) (node (lf 3288719401) (lf 120960977617050) (lf 3539325) (lf 3288719401)) (node (lf 136351858475176) (lf 15772442795) (lf 128657491050586) (lf 136351858475176))) (node (node (lf 1171471) (lf 120410282221707) (lf 14020102025498824900668) (lf 1171471)) (node (lf 3825606697) (lf 14832804051) (lf 3359063) (lf 3825606697)) (node (lf 100617462112403) (lf 6376087631) (lf 1966192) (lf 100617462112403)) (node (lf 846779546229620890) (lf 1974479) (lf 138554572243056) (lf 846779546229620890))) (node (node (lf 14161207443) (lf 14832771277) (lf 8658067569) (lf 14161207443)) (node (lf 129205167038635) (lf 119311441649815) (lf 3424615) (lf 129205167038635)) (node (lf 12416622771) (lf 1612345848116068390) (lf 117659958689846) (lf 12416622771)) (node (lf 516143) (lf 16175145169) (lf 516143) (lf 516143))) (node (node (lf 6107389979) (lf 13893165199) (lf 3383707) (lf 6107389979)) (node (lf 1433647) (lf 16711885013) (lf 3359091) (lf 1433647)) (node (lf 101167352135846) (lf 136905372803273) (lf 117661569302606) (lf 101167352135846)) (node (lf 56630151012359) (lf 68727597867123) (lf 56630151012359) (lf 56630151012359))))) (node (node (node (node (lf 1204363) (lf 127007083520135) (lf 139104933028083) (lf 1204363)) (node (lf 14698373275) (lf 16174948559) (lf 3309863) (lf 14698373275)) (node (lf 11142112670088899641358) (lf 12765570287955625001034) (lf 3277173) (lf 11142112670088899641358)) (node (lf 3825655861) (lf 1117024664621220008) (lf 133054732320846) (lf 3825655861))) (node (node (lf 5033287691) (lf 14564335817) (lf 13872528070709319761976) (lf 5033287691)) (node (lf 56628540203047) (lf 133605092909203) (lf 3408193) (lf 56628540203047)) (node (lf 131953275027628) (lf 8389369947) (lf 3473791) (lf 131953275027628)) (node (lf 11584834534455804051482) (lf 68727060930637) (lf 128658296356966) (lf 11584834534455804051482))) (node (node (lf 13892706443) (lf 1053955576194228362) (lf 139104127525053) (lf 13892706443)) (node (lf 11879653513) (lf 1761367) (lf 3539287) (lf 11879653513)) (node (lf 133602945163411) (lf 14765719760) (lf 102266258800686) (lf 133602945163411)) (node (lf 8389107771) (lf 1892559) (lf 8389107771) (lf 8389107771))) (node (node (lf 5838659603) (lf 44535523139599) (lf 3162371) (lf 5838659603)) (node (lf 1053944578930204810) (lf 118211594469526) (lf 3359083) (lf 1053944578930204810)) (node (lf 16443220149) (lf 15504007367) (lf 133053121708086) (lf 16443220149)) (node (lf 1441222253663977528) (lf 1666395641519816754) (lf 1441222253663977528) (lf 1441222253663977528)))) (node (node (node (lf 13355786375) (lf 1035945575865450695) (lf 139104664576181) (lf 13355786375)) (node (lf 1269911) (lf 1728595) (lf 3162419) (lf 1269911)) (node (lf 96218744414351) (lf 12765570287405265141786) (lf 3449251) (lf 96218744414351)) (node (lf 8120639543) (lf 1630362445917274154) (lf 126458199326806) (lf 8120639543))) (node (node (lf 11476787339) (lf 8560262142083443769480) (lf 136904835801273) (lf 11476787339)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 3547567) (lf 100616656707719)) (node (lf 63225610018867) (lf 16980353243) (lf 1490998) (lf 63225610018867)) (node (lf 103916399648923) (lf 139104396091565) (lf 138553901154406) (lf 103916399648923))) (node (node (lf 927837190347636870) (lf 6241755211) (lf 139104060407996) (lf 927837190347636870)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3473755) (lf 15637749897)) (node (lf 1089973376486105234) (lf 15705358563) (lf 128654538260526) (lf 1089973376486105234)) (node (lf 139100906021037) (lf 1974385) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 118209782145171) (lf 12322848423588720590862) (lf 3293443) (lf 118209782145171)) (node (lf 11879686315) (lf 8120901719) (lf 3285391) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 66528037642343) (lf 119859250413626) (lf 11437260579666835947542)) (node (lf 178126521466952) (lf 134706483585203) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 11208417415) (lf 1035945575865442438) (lf 1117027414004367540) (lf 11208417415)) (node (lf 10335993998) (lf 12470404365078758055954) (lf 3408183) (lf 10335993998)) (node (lf 792729753094504590) (lf 120410684874907) (lf 3391869) (lf 792729753094504590)) (node (lf 136901614297257) (lf 15906726059) (lf 136353804124246) (lf 136901614297257))) (node (node (lf 13624500363) (lf 50033081278475) (lf 136904768684216) (lf 13624500363)) (node (lf 127005875298439) (lf 7852466261) (lf 3490127) (lf 127005875298439)) (node (lf 11289920813158069854226) (lf 16980353229) (lf 1785946) (lf 11289920813158069854226)) (node (lf 103366643826858) (lf 1080994218401956012) (lf 138554169589866) (lf 103366643826858))) (node (node (lf 5570453523) (lf 14027432139) (lf 778303) (lf 5570453523)) (node (lf 58827831894059) (lf 12617996332616565440534) (lf 3514795) (lf 58827831894059)) (node (lf 4094107701) (lf 57731273482279) (lf 138550143057966) (lf 4094107701)) (node (lf 138551150149804) (lf 13577380161132188794928) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 118209782145159) (lf 14027448519) (lf 3482023) (lf 118209782145159)) (node (lf 15906250925) (lf 14564384969) (lf 3457393) (lf 15906250925)) (node (lf 101717107957911) (lf 136905372803303) (lf 133053390143546) (lf 101717107957911)) (node (lf 14228750536) (lf 134156727763122) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11275411590) (lf 5973352521) (lf 66528306077785) (lf 11275411590)) (node (lf 1482921) (lf 133605361361107) (lf 3440955) (lf 1482921)) (node (lf 7583703087) (lf 120960977551514) (lf 3359103) (lf 7583703087)) (node (lf 136351858458792) (lf 15772246187) (lf 131956025983066) (lf 136351858458792))) (node (node (lf 43433863536651) (lf 129207314800843) (lf 14020102025498824769596) (lf 43433863536651)) (node (lf 11879653543) (lf 16443416787) (lf 3408215) (lf 11879653543)) (node (lf 133602945179827) (lf 6376054863) (lf 1982578) (lf 133602945179827)) (node (lf 102816283967642) (lf 1974447) (lf 136355683172466) (lf 102816283967642))) (node (node (lf 12013756563) (lf 15906513101) (lf 1056893) (lf 12013756563)) (node (lf 102816082649227) (lf 118211661586583) (lf 3457383) (lf 102816082649227)) (node (lf 12685058227) (lf 1612345298024710182) (lf 119858981978166) (lf 12685058227)) (node (lf 4228341807) (lf 132507057856721) (lf 4228341807) (lf 4228341807))) (node (node (lf 12550627475) (lf 936862535504150670) (lf 3162383) (lf 12550627475)) (node (lf 26941189349415) (lf 16711885001) (lf 3391859) (lf 26941189349415)) (node (lf 101167352135830) (lf 136905372803241) (lf 119860592590926) (lf 101167352135830)) (node (lf 118211393167559) (lf 68727329415221) (lf 118211393167559) (lf 118211393167559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7da2e2c11f0a59 0x148426d45c7844e 0x172629084a489b7 0x12b22e5c0e10011) (w 0x143c28644ad88f6 0x13d22e7c4a90b9b 0x1222286c50d0a1e 0x76c2a245d18a42)) (q (w 0xdbc21045d383ba 0x11f428f84588bab 0x142a2ecc50b0baf 0x148424e45db8a42) (w 0x137e23b84de893b 0x172424445dd86be 0x176e2ed84948913 0x5fa2efc23f0631))) (q (q (w 0xc400445e1830a 0x179608f81ea8bc7 0x11622ecc5d90849 0x35c08245298a52) (w 0x7740ec85468bcf 0x17a60a480088a8f 0x4dc2408513091d 0x1d404b448f8136)) (q (w 0x17b60c6816c8bd7 0xb922f7c1650835 0x52a2f8c221044e 0x3cc22545f382ba) (w 0x127425245f581e2 0x17e60ec81e88bef 0x12da25ac4f90969 0x11d424c44b789ae)))) (q (q (q (w 0x145c28c84a688eb 0x13222fdc1e90933 0x11e425045fd8a42 0x17f428a447989a2) (w 0x7bc23884b28943 0xa140fb44b3890a 0x1162300c32d0bff 0xcd40fb45258a4a)) (q (w 0xa8c1704603866e 0xcf419f858c8c0b 0x122e23b848a8c0f 0x7da304c0470011) (w 0x214004460b8506 0x148424a460d8102 0x18462e784248c1f 0x5c4309c60f0949))) (q (q (w 0x130628784c08c2b 0x123230bc5210979 0xccc0fb448d88f6 0x186e28c85168c33) (w 0x12f230ec0c30145 0x11b424844bd8b92 0x7ba09cc4830272 0x11c4242446d8962)) (q (w 0x90418f44718136 0x187e2038434890b 0x10d421b840b0c39 0x6e401981b68c3b) (w 0x188e01781be8c43 0x22312c087012d 0xa94171462781be 0x18ae03f80088c53))))) (q (q (q (q (w 0x11404b462d8106 0x25a318c0830c5f 0x904004404d809a 0x18d620383f48c67) (w 0x12fc31bc5190995 0xd1a31dc3090c73 0xdf430181f70512 0x10d421b863d8822)) (q (w 0x190623185968c7f 0x190e2c582870b79 0xc62322c4070861 0xa4c2cd46478482) (w 0x172428f46498b56 0x72c28fc45903d2 0x19360e185708c97 0xd72327c1cb0b6d))) (q (q (w 0xa74171465186de 0x11de23b84f68ca7 0x142c273c52109cd 0x71c06b81a889ef) (w 0x67404f819a8cab 0x6ec02f814c8337 0x143c280419d836e 0x13f224fc49f0a03)) (q (w 0x96412345218a42 0x6e232bc31d0642 0x31409246598286 0x197624c81e68cb7) (w 0x146424b465f887e 0x198e09681b68cc3 0x109a304c04b0c11 0x1b400446658a16)))) (q (q (q (w 0x58c0dc466780e6 0x17dc0d3466982ba 0x392335c1e70bef 0x19b60dc81bf01e2) (w 0x13fa337c51308cd 0x148428546718a32 0x1094165816e8ce7 0x11f4239850b092e)) (q (w 0x115c22984fd09fe 0x5bc2ed84248597 0xb2c1f482cd0592 0x2164c45708a6) (w 0x22165c46908ce 0x13ca166c07100d6 0xff41f444678c36 0x15e406b855488d3))) (q (q (w 0x125e043831c88e7 0x22279c15f0299 0x11ec25144fd80b2 0x128e1fe843e88f7) (w 0x109a27fc3fd0591 0x70c33545db86de 0x1132335c45708a6 0x19de1fd86758382)) (q (w 0x2233cc1310cd5 0xcc071467b8092 0x1866198861881c7 0x5ba33ec2c3082d) (w 0x1a060f3867f8c26 0x13b2341c3130375 0x59c224468589f2 0x59c20b4687889e)))))) (q (q (q (q (q (w 0x69a344c44f0892 0x1464274468b8262 0x1a3615f82ae89d3 0x692347c1610299) (w 0xb14227469188f6 0x12ee28984ba8d27 0x180234ac3fd0b15 0xa1c1a346018656)) (q (w 0x1a6619d85368d2f 0x14f234dc11f0a79 0x114c2ed45c58b8a 0x1a7e1d284408d3b) (w 0x7da350c41b07e9 0xb9c17181ff05e6 0x1a9611182128d47 0xb92353c2e705c6))) (q (q (w 0xc82354c2f703fe 0xe941eb46ab8546 0x137628784dc8d5b 0x7da287c14f02fd) (w 0x6c17346af865a 0xb040fb46b1802e 0x4c00d827e8d67 0x4ae050812a8d6b)) (q (w 0xbcc35bc2f703ed 0x1aee10582e68d73 0xb9412b822103ed 0xbfc0fb46bd868e) (w 0x132e33084ca8d7f 0xfa2330c09d033d 0x19ce1fe84250ce6 0x1b061d083c106a1)))) (q (q (q (w 0x7da361c6b905c9 0x59420c46c5857a 0x1aba363c431086e 0xbbc21246c98656) (w 0x4a404e81268d97 0x4a613982e0824f 0x10c2139c0c50331 0x662366c36d07f6)) (q (w 0x3341c246cf82ba 0xeda368c431086a 0x1124369c44d01f2 0x182e142860a8dab) (w 0x1b5e0bf80c10171 0xcf429b46d98306 0x110236ec5330db7 0x12c236fc47d0a2a))) (q (q (w 0x7be0f780010cde 0xf24258c3c5069d 0x11140b3841a8cdf 0x162419e85a28dc3) (w 0x1b9633783f48dc7 0xfd2373c28b03ed 0x5140c146e98692 0x15fc19d857c8dd7)) (q (w 0x5140df46078c0e 0x1bbe19f85328ddb 0x14d2259c4b30135 0xb0c22446ef8dde) (w 0x160c19f85908de3 0x164c19f85848de7 0x16ac05385528deb 0x12540b781710262))))) (q (q (q (q (w 0x114c0f584a508fa 0xef4377447d88ae 0xef429944958b8a 0x110237cc5c50def) (w 0x1bee22983a5064e 0x1bf6222816703ad 0x1aac37fc05d00f1 0x88c10847018642)) (q (w 0x1c0e06080a28423 0x1c16199823b063d 0xc74383c2c507e5 0x17dc2fc4709853e) (w 0x1c2e197844c8bef 0x1c3621880cd0869 0x1c3e173822305c5 0x184e0b7861303d5))) (q (q (w 0xc7209cc1390135 0xfe2388c32104b2 0x18dc2914713828a 0x1c5e22c83070e2b) (w 0x8ce119823703dd 0x112238cc2f905c5 0xd4123471b81f2 0x79a38ec31d0632)) (q (w 0x105a38fc45f0396 0x79a390c16107de 0xd1a308c4630c22 0x21c0dc4723851a) (w 0xc1c36f84c88e4b 0x1c9e1d2838a8dbf 0x1b9a35fc2fd0d7d 0x13e426746e78512)))) (q (q (q (w 0x59c0db44ed89da 0x135c28144f982c2 0xfd2394c4d107ca 0x384376472b828a) (w 0x1cbe29184588e5b 0x116428b85190a45 0x2bc05145178876 0x148e28a843c8a33)) (q (w 0x1312398c3df0861 0x11ec29544c589ae 0x126e257849a8e67 0x12be22c816f0a56) (w 0x1cd6170801905c5 0x1cde39a821305c1 0x1b4239cc2e905c1 0xbe41a3473b85f2))) (q (q (w 0x1cfe00b80b88e7b 0x1cfa3a0c17d02fe 0x106c0be817f013e 0x97c1a3473f8bde) (w 0xafc368474384c2 0x1d1e1b783588e8b 0x10c23a4c1ad0295 0xafc218474b86ee)) (q (w 0x1d3e20384488e9b 0x1d4611d832d0631 0x10fa061c0c30709 0x58420d475387f6) (w 0x1cda3aac3f307f2 0x135c268475785f2 0x135e045832089a3 0x1322399c73308b1))))))) (q (q (q (q (q (q (w 0x7d414644c98b92 0x1d6617987368b93 0x11220d3c733034d 0x1c541844733866a) (w 0x180c224471588b2 0x1d760fd826a8eb7 0xb823afc05b0011 0xaf439147618412)) (q (w 0x1d8e0c581ea8e47 0x1d960bf801702f9 0x1752370c2c50dc1 0x76c2f645d588c2) (w 0x192e22f864a8bdb 0x2237c46f0001 0x120404d400188d6 0x26e241809a88d7))) (q (q (w 0x1162240c52b08b1 0x144c26c44598a4e 0x11fe289847e8907 0x26a000c4ef0001) (w 0x1354237409b89de 0x135615f872088df 0xd1a0efc1df0ca9 0x8d43ae44d984b2)) (q (w 0x144e1ee843089df 0x19aa293c0130305 0x70c0f3452b80fa 0x87e10f84b28cab) (w 0x1b62390c03301c9 0x19b23aec00500ba 0x12923b3c00700c2 0x1be40f447698bae)))) (q (q (q (w 0x1db624d816e8ed7 0xfe2383c2bd0e0d 0xc3a3b7c3f5057e 0x1b4c39946398c72) (w 0x1cce04180088da7 0xab23b8c0b70011 0x18c156477380ba 0x119e233843c8eeb)) (q (w 0x109a3bbc76903d5 0xfda3bcc1eb0b9e 0x4b4374477b851e 0x51c035817e8dd3) (w 0x178609685e08efb 0xc623bfc0bf02f9 0x834173478184ae 0x1e1614a82328f07))) (q (q (w 0x1b7e1d282350dbd 0xd6418384d109c1 0x79a270c23503f6 0x1ac30447698ed2) (w 0x72c2fd843e8f0f 0xf923c4c3fd064e 0x1a14261478b87f6 0x7ec1a582cf0716)) (q (w 0x1c9a3c6c293046a 0xff41a585d509ee 0x1d361ee874c89ef 0x104436a478f8e3a) (w 0x1e4e20884488f23 0x115c0e585fb0df5 0x1d76031875c8f2b 0x1e5e03d812d0371))))) (q (q (q (q (w 0xc1a3ccc5010999 0x5417347298e52 0x1c5e11a87168f37 0x1bc225cc4ad0971) (w 0x10ea378c6890582 0x174158479d874a 0xfca3cfc2e505c2 0xfd23d0c40d0536)) (q (w 0x174004440f881e 0xf9402b82968f47 0x1dc3c1429787ce 0x954127838a8f07) (w 0x1e9610182e084ab 0xc7a3cec3fd0f39 0x73c07247a78486 0xfbc0dc47a9837e))) (q (q (w 0x83417247ab889a 0x1ebe27981ba8f5b 0x8140fb47b1837e 0x1ed625281ea8f67) (w 0x1ede18f8061055d 0x7d4196823b0ea2 0x1eee0fd82ce8f73 0xabc3b3c0630ecd)) (q (w 0x7cc110879e8f7b 0x7cc101879e8f7f 0x1f0e123831e8f83 0x1c74157800700c2) (w 0x1c0e0b187028f8b 0x28a3e3c14502f9 0x19dc0f347c9839e 0x7343e446778bb2)))) (q (q (q (w 0x1f2e03987ac8f93 0xb923e6c2250d8d 0xeb422447cf840a 0x6040ae814e8fa3) (w 0xbd40fb47d38306 0x1dc3d642f585f6 0x1f5616286c68f5b 0x171e160825d0b8d)) (q (w 0x1f5e0f9837d0d8d 0x79a3dbc7b70631 0x65421947d9838a 0x73c22747db8826) (w 0x73422647dd8756 0x6c41d047df8826 0x8ec38283a9089e 0x7cc11486c68e0b))) (q (q (w 0x149428083e48fc3 0x196632c80088fc7 0x10623f2c1430305 0x65c21b47e782ce) (w 0x4923f5c37b0fd3 0x96439e412581de 0x27c20c47ed84ae 0xa443c247ef870a)) (q (w 0x1fc60a180088f0b 0x8423f9c13b0145 0xa4c3dd47f58032 0x1fde38680a28f77) (w 0x1fe6130825b0631 0xbd23fdc3330e9d 0x7da3fec2a30ff2 0x5140dc47ff84ba)))))) (q (q (q (q (q (w 0x102c0a083f69003 0xbd43fe87fa9007 0x1ff61d7844a8ff7 0x20160fb83ad0e9d) (w 0x1dd61f9877507e9 0x201e2ef82bb0f6d 0x1eda2efc2bb0bbd 0x104436848098472)) (q (w 0xafc0fb480b83e6 0xdfc1bb80b8901b 0x1e463c881f6901f 0x7da408c2290861) (w 0x1a223c9c6190f26 0x1e7a409c1f70752 0x177a40ac1f303fe 0x48c23845df8582))) (q (q (w 0x54424748178242 0xa9c03782e282a3 0x206e15382e29033 0x4d2362c2590d89) (w 0x9e418d41358922 0xa8418e449185ce 0x207609886808543 0x1d8240fc2bb0561)) (q (w 0x82610482e500ba 0x1a223b0c4c50a05 0xeda410c1f5075a 0xa4c168482383ea) (w 0x209e14982ce904b 0x6a2414c3fd0c21 0x180c409447988f2 0x20ae20984349027)))) (q (q (q (w 0x171e22485c70861 0x1afa416c47b0351 0xb0c20c482f8506 0x20ce03e83089063) (w 0xb923d1c0170f45 0x37c0dd48358416 0x20e60698104906f 0xa9417382790641)) (q (w 0x20ee0c9856884f3 0x110241ec1cb0ad5 0x3840df483f838e 0x46c08e846a9083) (w 0x6ec0af81be88d7 0x20f619b883c9087 0x211616182bb07e5 0x1132423c2bb0559))) (q (q (w 0xa4c31d484982be 0x15c247463b904e 0x8fe11f880680af 0x1dca247c2c10d5d) (w 0x185c33246af8576 0xa4c31c87ba8ccb 0x47c1b787788c73 0x1de607b844e8ee7)) (q (w 0x201e0a0840b07e9 0x209e0dd805f036d 0x823b6c0650ed9 0x186418e40cb8196) (w 0x212e1d182628c33 0x1b423eac7d50861 0xb923f7c6c70fde 0xe323d1c2e10f46))))) (q (q (q (q (w 0x1a141ea835b01fe 0x3fe229847709be 0x21360fb82c10639 0x115c229818b0d01) (w 0x213e0af81d68d03 0x70c340485181ea 0x21560bd81be90a7 0x7aa309c18b0c25)) (q (w 0x207c17246158c2a 0xc7c15e87fe90af 0x5840a547ff8642 0x1a9a42cc3f907e6) (w 0xa8c1fc485b854a 0xfcc0b083f890bb 0x37c3d8485f8546 0x115c229861290c3))) (q (q (w 0x2136388884c8c27 0x82c35d82bb05c9 0x219613d832090c7 0x143a433c20303ed) (w 0x1f4c05c809f0182 0x72c2fd869e8a1f 0x21a61a583e48bf7 0xfa224fc49f07d1)) (q (w 0x119c1ea486b8262 0x10dc21a836d07f6 0x21b633883e888cf 0x5b2437c48d0205) (w 0x47c3b148718262 0x122624481028ec7 0x21ce116822505c9 0xd3a43ac23d0011)))) (q (q (q (w 0x58c0cc487786ce 0x1f9a43cc4350e1a 0x54352487b888a 0xe82352c2e705c6) (w 0x21f611d831f04c2 0x21fe28780130fa5 0xe0a440c20305c9 0xba4172438390e6)) (q (w 0x22160e185309107 0x221e040805d012d 0x6fa3d4c7a90371 0x129409685d11072) (w 0x115c22987630c26 0xaf418f4839823e 0x222e26b8889855e 0x2236001800700f1))) (q (q (w 0x13fa447c2cd012d 0x1c43af44ff8262 0x113a448c18102fa 0xff42d248938762) (w 0x4c442948958b42 0x225e1a5859c90a7 0x85244cc2250429 0x173c34e42158446)) (q (w 0x114c0c982ef03d6 0xd2c1f3489b88ae 0x227e203872a913b 0x9640af87490741) (w 0x1d261d484490896 0x112c18881ad0741 0x111c34148a18892 0x11340d7831e888f)))))))) (q (q (q (q (q (q (q (w 0x22841ca8397088e 0x8b43ba84330be6 0x18c3a481f705ea 0x211420383f507e6) (w 0xeac0e7844a85eb 0x1c342f9815d0146 0xfcc03182f5086a 0x9ba17ac40707ea)) (q (w 0xcb418f439583f6 0x111e17c8774872f 0x211411681f7072e 0x27c0a581b3073e) (w 0xfcc031822d070a 0x21f4223468387ea 0x1d26422822d03ee 0xb64048801d0e65))) (q (q (w 0x52c422877505b6 0xfd41f98063013e 0x18c04f814b010e 0x33c06183f507e6) (w 0x8b434183850e92 0xe5e11d8396819f 0x10cc2f986bf010e 0xfcc1fa8063019e)) (q (w 0xee41e08845088e 0x1c343678434819f 0x33e067844787ea 0x6ea2f9c311068d) (w 0x1a442404683810e 0x1d2604381be8d23 0x2ee08b83c90175 0x28a33dc0450cf5)))) (q (q (q (w 0x20c0dd487d81b2 0xc4c15e82b09143 0xfd43b785ee9147 0x229e0318320914b) (w 0x672454c163036d 0xaf415648ab839e 0x1a4e3498416915b 0x39413083bf076d)) (q (w 0x22be2fa844d0896 0x3cc1db83bf01c9 0x22bc0fa82c5089e 0x22c602f8182915f) (w 0x14ba459c1dd0a59 0x57445448b583b6 0x31406081169153 0x10563498414916f))) (q (q (w 0x14c2349c0830a61 0x1a4e349800900fe 0xce245cc2f9033d 0x10c245dc73d0c8a) (w 0x67c45c873b10e6 0x22fe0ec8530917b 0xb9400e82fb0195 0x230e1e486a69183)) (q (w 0x6d2135c23504d5 0x22dc0cc815d02c6 0x1d4047800901be 0x6d633d88bf00e6) (w 0x2316358801b10ad 0xb8c10287450561 0xefc0cf88b91182 0x5740d988b70792))))) (q (q (q (q (w 0x2405986eb0306 0x25c0418087116a 0x6d645f867b036a 0x50c0c1810f037d) (w 0x1fc0368097116a 0x25a0dac8bf036a 0x158a33dc0730092 0x2cc0c1474583b6)) (q (w 0xa7614e81f69173 0x22ca460c25b0d71 0x5404b41b5836a 0x23260a681b8918f) (w 0xf32463c073118d 0x8d429d48cb86d6 0x232633488c8919b 0x14fa34ac6950b0d))) (q (q (w 0x23462a188cf87fa 0x234e1dc83bb069d 0x112a46ac8450ea9 0xd2c2b048d7880e) (w 0x236e13083b691b3 0x1dea46ec1cd036d 0x76c2af477b87f6 0x23860ed856a91bf)) (q (w 0x238e0f881f30671 0x236e22588db0899 0x10cc21a822d0185 0x7cc061843691cb) (w 0x30e47284190586 0x2f40ab8251043d 0x10f421d83d301da 0xf52076c45d07aa)))) (q (q (q (w 0xdf41f0415786de 0x946301844e843f 0xc2a473c6e7068d 0x1410948e9846a) (w 0xe1a475c2b10f3e 0xe1e21780cd045a 0x124c0548099026d 0x34029846f090e)) (q (w 0x40c08281a50352 0x79425285d1093a 0x8c0d4400d81ae 0x12942e8849d020a) (w 0x3606b81e5001a 0x22011c0d70719 0xde40fb40998486 0x74c05081d48153))) (q (q (w 0xef41e38384826f 0xd2c2ee845883a7 0xe36177856883ab 0x72217c0710011) (w 0x11be02480710166 0xc6a243c1f30b91 0x1cda249c32d047a 0x53a2e4c2e1044a)) (q (w 0x17760c0817d00b6 0xa4c412876107d5 0x23be31685ea91db 0x23c61708225086d) (w 0x25a479c1db0ab5 0xf2c47948f58c5a 0x6ec06f875e91e7 0xbdc24748f78372)))))) (q (q (q (q (q (w 0x1abe16d86ae91f3 0x228a43dc2c510f5 0x117435648a380c2 0x128e22d84a28d5b) (w 0x209234fc45d0d3d 0x1dc45c48258676 0x13be19e84ee9173 0x1eea3dfc2270f7d)) (q (w 0xbec47847bb867a 0x1d8e0ed876291e3 0x1e523c4c45b0f11 0x117c32f479588ba) (w 0x18e619e86388cbf 0x13823b9c1dd0ee5 0x117423344e1867e 0x23ee17d881488cf))) (q (q (w 0x1e72461c3cb1185 0xccc382479d88c2 0x218600388608e0b 0x1c5a3b1c4650ec5) (w 0xcec31d4717867a 0x1e3619f878c8c77 0x22ea3b9c4650ee5 0x70c28f48bb85f2)) (q (w 0xd418a824891fb 0x1a863b786a091ff 0x1f4a3cdc0110f35 0x72c32f49018166) (w 0xd6a482c57b1207 0x7ec1ae49078696 0x242612b824486bb 0x53a485c15f02fd)))) (q (q (q (w 0x1405c490d80be 0x84c172414f829e 0x24460088180921f 0x60a489c61b0d3d) (w 0x243248ac06b028e 0x243604b817f02c2 0xb5248bc2cd0305 0x11540fd836f0cca)) (q (w 0x7d4391466588ae 0xda41fa472383e6 0x246e05c81809233 0x247644880b30011) (w 0x43408588b1012d 0x1ac04b410d80d6 0x247e11a83909163 0xb8a490c1b502fd))) (q (q (w 0x1640dc4923857e 0x1c8639081b8924b 0x113a493c1451149 0x10543fe4929875e) (w 0xec07d47fd875e 0x5d40db43b38766 0xafc20c492b822e 0x16f41fe85b8925b)) (q (w 0x8e435f8346925f 0x159c1fe85689263 0xe361c6855c9267 0x108a49ac2c50fdd) (w 0x229c0dc493786de 0xa8c1f948a78112 0x24ee15187349273 0x10d226bc24309ad))))) (q (q (q (q (w 0x5140db47538ea6 0x1f1c00b817e927b 0x1fcc0bf493f828a 0x112a00bc017015e) (w 0x228c2264415882a 0x88c359494189aa 0x2092359c2e305ce 0x208c20b494385de)) (q (w 0x2442411c8db082a 0x89c21b49118026 0x80413f49458452 0x1d863b083e88403) (w 0x251e0a2813b0831 0x5fa270c29309c1 0x1dec21f494980de 0x134428a877b8612))) (q (q (w 0x6024a5c5290bae 0x20c421b494d80ee 0xafc39a494f8866 0x6e220cc8310832) (w 0xdc3554951839a 0x114c30a46ab8066 0x1c6c226461588ae 0xa3c24f81aa8e37)) (q (w 0x76418f831900f6 0x60c381817e8357 0x1604053855a893f 0x2556053853892a7) (w 0xd2c27049578a5e 0x7640f0855889c3 0x256e1be875a92b3 0x1202438c1d910e1)))) (q (q (q (w 0x29c2d6486f90de 0x1acc18e495d8ad2 0x18124afc2a30e22 0x69a4b0c221044e) (w 0xfec37441a783b2 0x137421185ed06b6 0x103a374c5cd08ea 0x37449e49638282)) (q (w 0x259e08f81e892cb 0x169a435c29310d5 0x9bc13681fb046a 0x119423185ba84df) (w 0x1dde0c6877692d3 0xe8438283c501c5 0x62c33f876281c7 0x19bc1ce80e48cff))) (q (q (w 0x198605086608e0b 0x142223cc4790615 0x5642008509902e 0x10063f2800882b3) (w 0x10ca40bc10f11e9 0x20b424048f586ee 0xfe43b782ac905b 0x11041c4830a92d7)) (q (w 0x186c31b877a8713 0x7d419688088883 0x20260ec85d68ef7 0x1afa4b6c60b068d) (w 0xad4202496f875a 0x10160ec868a856b 0x10c2345c4070899 0x8741ba49718886))))))) (q (q (q (q (q (q (w 0x1a4210ec35b06be 0xfaa1adc1d901ae 0x52a15ac3e7056a 0xd4c1b5414b80c6) (w 0x22940bf435f8782 0x1a4606b81a486eb 0x6a40d2805302a1 0x584061405383b2)) (q (w 0x58c22540c391ca 0xd2c1f5415182ca 0xe14116843487d7 0x103a3edc7db0826) (w 0xadc20148e5827e 0xe4215bc423084e 0xe461a5872f09d2 0x100e23884e50439))) (q (q (w 0x25ce0af816302f9 0x1772366c6cd0879 0x3d40eb49758156 0x6fc07881d692ef) (w 0xfc406749798372 0x50429f40cf87de 0x25f6162894692f7 0x14b243dc87b0869)) (q (w 0x62c29746278c4e 0x20ee0c5883a92ff 0x147a4c0c4270a81 0x101c3ba4983823e) (w 0x1fde20387f6930b 0x6da4c3c18d0a81 0x73c49447218e42 0x26260e585bc9253)))) (q (q (q (w 0xc2c18380550595 0x156020803f04ce 0x602133c12d034d 0x41c0f580a5030a) (w 0xdde1bb84369317 0x26360f385e51311 0x254605187f312a1 0x10d24c7c1cb0b85)) (q (w 0x11cc2da49918822 0x118c08f877688e7 0x260e23289829327 0x69a4a3c9470869) (w 0x1dc41a749958262 0xd76053835c8ee3 0x156c4cbc18d0b11 0x16c449b85b49333))) (q (q (w 0x59c1fa49378b4e 0x15b42f385829337 0x26760ca882a8bcf 0x1a9a4cfc0110dd5) (w 0x26860c082e70036 0x1d743e9801b0a1d 0x187c35783f29347 0xafc38e46af880e)) (q (w 0x113422784170762 0x19f449184168763 0x6416e82109247 0x60400d80b8934b) (w 0x1d040a785dc934f 0x236001808c829f 0x22422eec69f0b3d 0x257a4d4c009016e))))) (q (q (q (q (w 0xfc41b549ab810a 0x26be018804e935b 0x23fa4d8c047012d 0x1d449048ff84b2) (w 0x23ce47985d29243 0x6920d4c1d90351 0xcfc1ca41a583b2 0x9ae19e826a872b)) (q (w 0x179202dc05b1249 0x11840ab45e588ca 0x1b4e19a86d282af 0x1ff2485c1631215) (w 0xaec39147fd8142 0x127e078849e8e47 0x264a23cc1d908f1 0x78433f492583c2))) (q (q (w 0x9be19d826e83c3 0x20b233fc1db0eed 0x764349477783b2 0x20b60ec88fc8d27) (w 0x3202ac33d00a9 0x7742f2400d83ba 0x23a619e88e88bcb 0x1b4a348c1d90d21)) (q (w 0x89c3f0440d881a 0xcee19d88ec844f 0x38a33fc4630cfd 0xc444540e38752) (w 0x1b4e46884248753 0x1f0a3f0c69f0a75 0x195c15782bd03ea 0x164c49786ca8f87)))) (q (q (q (w 0x231447748ed8b76 0x231603a8091010e 0x1e6e3cd801510ad 0x215e1fd84250a81) (w 0xd1a47ec0070751 0xd2c19d4993865e 0x1b041e182448677 0x20940fd859a848b)) (q (w 0xbbc2c849b385aa 0x26de03e859a936b 0x17524dcc3c90a59 0x4d2286c1570a1a) (w 0xbbc2c740018002 0x3b60768422826b 0x2474059804511dd 0x24840da81430302))) (q (q (w 0x1d40bf492180ea 0xae41ff84b29377 0x71c41f843d04aa 0x1d4435c873684ab) (w 0x27c4ba43ff8546 0x20fe15183188967 0x25d61c389ad0305 0x7da440c88103ed)) (q (w 0xd2c29d47a58f4a 0x26f613b8346935b 0x18a23bfc77f0e81 0x64c3b9462980de) (w 0x1f1c08884f8937f 0x19bc37289270d42 0x1b5c3754111828a 0x9041e649c1828a)))))) (q (q (q (q (q (w 0x1bc36c49c38486 0x18c3e949c58286 0x1b5c3f249c78306 0x25ac222831e8daf) (w 0x6fc1a780370e56 0x2542396c72d0372 0x1cb24e4c1bb039e 0x36c4a8472d828a)) (q (w 0x1c39649519392 0x122624481e88e5b 0x7ac0ad8509056d 0xf8c0c2842303ce) (w 0x194405287d30302 0x12b426d85cd06de 0x56e27d84f109ea 0x13215bc0450bd5))) (q (q (w 0xaa41fc44f580d6 0x7ec2c342a9828e 0x7cc15d890e89f7 0x50c36b45098562) (w 0xfae14983ea8daf 0x209416a84fb0b55 0x142628486a689f7 0x19de2eb84a50ced)) (q (w 0x196401b80071115 0x20dc32c490f8d06 0x1c121888a8cb3 0x272601785ea906f) (w 0xb8a424c1611091 0xefc36c49cb80ea 0x17c03083f8939b 0x243c4e48682939f)))) (q (q (q (w 0x274617c87ac9393 0x274e4e883c70c0d 0x4b419f866b0ad9 0x1c40c281830a6a) (w 0x274c04383c71352 0x1400180b713a2 0x243421a49d180f6 0xece09b83b293a7)) (q (w 0xcbc3c88285068d 0x274c0ca80a30766 0xc1e180e90d7e 0x49c00287d3015e) (w 0x1dec1e580710096 0x182c35a40e9877a 0xfe40c1876f062e 0xece4e883c3069e))) (q (q (w 0x17de22b84530bed 0x74422646b58386 0x101c19789d38e36 0x4b435a853093ab) (w 0x1c407486f90766 0x1bbc1e5826500f6 0x186c36680fe81d3 0xe940f484a70956)) (q (w 0x47c22b84530396 0x21c07440ff8696 0x1fbc3a1825081d3 0x1f4a1d9c8e703ee) (w 0x6bc0c146cd800a 0x6c10283b30d9a 0x24ec17283130532 0x3a403b82f905c6))))) (q (q (q (q (w 0x1a6429a40e993a2 0x2324ebc0e90d9b 0x144c39d49d9800a 0x228c158873d057e) (w 0x6c10289d90dd6 0x1dc17c82e305ca 0x144e880e913ae 0x25c02586ee81d3)) (q (w 0x1a42451c0e900e2 0x12940c1849d025a 0x114c24481e9014a 0x1afa348c0d708ae) (w 0x24c418f49d18472 0xb9400a888e9263 0x3a4451807705f2 0x70c34840e98006))) (q (q (w 0x228e39182ae8d23 0x70c1ba812d0bed 0x169c44d85b086eb 0x226c2b845f78b6a) (w 0x17dc34885790aea 0x21c29a8495077a 0x3a41e1852d012e 0xf1c03886ef0096)) (q (w 0x24fa24ac6ef0796 0x19840e8489b924e 0x106c3fc844f1122 0xbcc17b86b9091e) (w 0x217c49c87130d62 0x3a400182a31276 0xa643d9485f892a 0x249e35c873505ca)))) (q (q (q (w 0x17ac1a2831704fd 0x82c35d804b05ca 0x17aa105c49500ee 0x2cc02487d3010e) (w 0xb924ebc077000a 0x275c1e649db8036 0xd3c42f84950416 0x27760e588288417)) (q (w 0x15ea4efc66b0aed 0x277c339866b8cd6 0x150a339c19308a6 0x277e22b853f13ba) (w 0x19cc096817f030a 0xba449388210a82 0xa3c172807b0626 0x21fc358801b0bd6))) (q (q (w 0x1dc07480050fa6 0x82c1df834f10be 0x96c1f0485f892a 0x67c18f80cd048e) (w 0x196c3348341068a 0x231c48882e50cc2 0xefc42f8087012e 0x3a4001820b077a)) (q (w 0x602105c49500ee 0xd4c1b583bb070e 0x1e0c3d6820d0546 0x125403b820b016e) (w 0xa8c3a889268417 0x1ad43398578870f 0x12a42e686d28cd3 0x171422b845303d6))))))))) (q (q (q (q (q (q (q (q (w 0x4b40bf81850a82 0x268c17282e90cd2 0x204c03d8087051e 0x7c40fa83970ea2) (w 0x3a44eb85c5124e 0x125403b820b070e 0x82c1e0820b0772 0x1eca1c3c6cd0417)) (q (w 0x1ae439a82e50536 0x19842078518892b 0x24fc0a2889b0dd6 0x12c2f589d90cd3) (w 0xe1c03b820b01d2 0x1b4e4ec85ea8ce7 0x16023d9c3870416 0x1b4a42fc59b067a))) (q (q (w 0xf3405980490dd6 0xe1c03b820b0ce6 0xac435d4673869e 0xf3435dc00510c6) (w 0x1b4e105838700ee 0x28a3cdc0050f35 0x198409d81b3116e 0x1ecc369891d1172)) (q (w 0xc339879b0bd6 0x1dc10580e9000a 0xcf42c24673870e 0x6c44146d38b3e) (w 0x1ecc37581930ee6 0x3a4371838700ee 0xba43b948638416 0x244400a818505ca)))) (q (q (q (w 0x3a4371852d10c6 0xe1c03b83c30da6 0x1bac3d948638416 0x217c43180b30092) (w 0xe1c03b820b0786 0x7d415848638ce6 0xba41d18735048a 0x173423b869d02ae)) (q (w 0x6cc0f584a90956 0x22440c185c5030a 0x17ac3d988c5078a 0x1e6c371885f0da6) (w 0x114c33988630d76 0x3a4002800308ae 0x19ce1c380770416 0x1dc07486690f65))) (q (q (w 0x8c2b74669870e 0x109c19e83570b3a 0x139c2e685e7020e 0x7ac25284a90ba2) (w 0x1be2011c45708a6 0xe8c01183578db6 0x28c32d80cd07c2 0xf442f86e30a5a)) (q (w 0x198409f86eb030a 0x5417282e91222 0xd3c33480130306 0x1dc24a8289077a) (w 0x19cc1c3820b01d2 0x179e1a786690092 0x19a634a833d1129 0x161c2c586f90f11))))) (q (q (q (q (w 0x1cd44a08537067a 0x1a5637184570d72 0x1444256835703d5 0xeb41748669084a) (w 0xa2415883e10e6a 0x3141df869503ea 0x4ec0d780a3019a 0x22440c18661030a)) (q (w 0x1b8c2f587b3118a 0x114c2f386bb0f36 0x3a4002800308ae 0x19cc1c380770416) (w 0x26a2066c6730772 0x2dc03b800312ea 0x1eb417982b1041a 0x3343c180050416))) (q (q (w 0x33606683bb070e 0x88c120804704fd 0x3a621683010012 0x150a105c4571209) (w 0x115c10581c30cbe 0x82c06d86ec8417 0x17bc0cb80090146 0xd1c0478323065e)) (q (w 0x3340c2816501d2 0xfec3b7860b00d6 0x106a074c34f07ea 0xc7c19783410c3a) (w 0x1d04306809f013a 0x334074817d0c66 0xd3c1fa876f00d6 0x7ac25e82d281d3)))) (q (q (q (w 0x115c229819305de 0x9fc21a81f90a82 0x182c14783ef0682 0x1c24190831f0b8a) (w 0x14d40428241008e 0x334074800902ee 0xf2c0358065069e 0x82e04289b081d3)) (q (w 0x3a410580cd0011 0x6fa074c34f0552 0x8f418f420d81be 0xf0c07486ee8447) (w 0x23c40fb40e98dde 0xcbc196832b0eaa 0x3340bb86330632 0xe1e15183f90552))) (q (q (w 0x1a8c004832d0c8d 0xa8c15480cd070e 0xaa403a86a68553 0x272a154c2a3019a) (w 0xaa41a787510d72 0x1b32074c0e90546 0xd1a154c0e900ea 0xa9c1fc43878c06)) (q (w 0x1e542bd441b828e 0x1ad42ba856f0ae6 0xb6409683470c06 0xf0c13f86d90b8a) (w 0x1ec47786a90796 0x2402385eb006a 0x33407486cd0836 0x26f417244bd8552)))))) (q (q (q (q (q (w 0x16d22f3c343068a 0x322f7c5790d22 0x169c2b8864d0326 0x15d434885b0801b) (w 0xe8c2f7800d0a1a 0xba417c834104c6 0xfcc17186a307f6 0xf0c25e852d0b8a)) (q (w 0xd401685e70796 0x2402385eb11de 0x3340b484530836 0x3a436682a907c6) (w 0x12f61e1834e801b 0x22140f3400d801a 0x114c1e686310a1b 0x144425685e788ae))) (q (q (w 0xbe437181930d3a 0x24369885f05d2 0xaa436686a7054e 0x1446074800d019a) (w 0x2940c088b7033d 0x179c25284db0ca2 0xcc47286e30326 0x11431788e31176)) (q (w 0x1b4c42f8347079a 0x1a9c15380090536 0x84c43981f103f2 0x334006851105ca) (w 0x144615480e90d9a 0xbe437189bf0a59 0x19840c045e785d2 0x112c32881d1014a)))) (q (q (q (w 0x55c25283a309b6 0x1b8c0c9815b03d6 0x7c443984391176 0xd1c0fc821311c6) (w 0xfbc2e285e705ca 0xf144e086d9027e 0x1b4c42f845708a6 0x1b3435382a70536)) (q (w 0x3a400680cd0552 0xd14172413f8a22 0x1b3409f85f10426 0x3a400680cd0552) (w 0xfc41e286d8827f 0x1b34353813f069e 0x3a400680cd0552 0x3a60a187a8801b))) (q (q (w 0x1734278851501d9 0x1c9c17884eb09ce 0xe941b7845309ee 0x1a3436a40ed8696) (w 0x1c045888a827f 0x56e1e5850e82af 0x1a8a154c8890641 0x25b214ec6a9053a)) (q (w 0xbc618c829905b6 0x10840fc828f0e71 0x14842e6874710d2 0x114c28a851b09b6) (w 0xc621f8c36f0696 0x234421141298252 0x136e1e5875c8843 0xbc418f808b02b5))))) (q (q (q (q (w 0xcbc00380cd0482 0x28407c83b085e3 0x1c7414c8689076e 0x7c11743b1865e) (w 0x8be1f8879c803f 0x8ba1f8c23d0631 0xbdc40a422f87fa 0x114c0c9842089d7)) (q (w 0x19f4385442186de 0xcbc37880a101f2 0x13dc11f83b689ef 0x8fe3bd832f0de2) (w 0x22150c0810541 0x1834178888f04f2 0x9e600680cd00ea 0x22178c0850909))) (q (q (w 0x8fc1a3860b0542 0xbc413c800d019a 0x9d43db42f1865e 0xbc435f880b068e) (w 0xcbc00682790ef6 0x1622178c6ef04f3 0x178a242c597067e 0x1a9c04b831f054a)) (q (w 0xbc427bc0750c1a 0x9e6066832f04f2 0x13d404b875d10c9 0xaa2178c06b0102) (w 0xbc400480850482 0x1242154c00d019a 0x243ae86290682 0x1834105804d012e)))) (q (q (q (w 0x13606682a900ea 0x198448d42a98dde 0x1b644e4884f013a 0xa9400482b70a1e) (w 0xaa403a860d0d4e 0x9e400680cd009a 0xa643e6821285e3 0x1d417c86a705ca)) (q (w 0x9e4178804d0552 0x1b34026c00d019a 0x9f402f85ea84f3 0x136c1e582e70db2) (w 0x20a202fc075019a 0x9f62d785ab0c9a 0x9e4066805f0011 0x11c477815a80bf))) (q (q (w 0x9e403a805f000e 0x143202fc00d019a 0x17aa0adc45708a6 0x1d740308183022a) (w 0x1d4353850900c6 0x34026805f0c0e 0x1361de800d819a 0x214111405f8dde)) (q (w 0x9e6037885a8447 0xaa611e808b063d 0xf84178c2250425 0x213c42882e501f2) (w 0x1b6427b832f0682 0xbc022887f0d06 0x9e415185eb0012 0x1d4353800d0c1a))))))) (q (q (q (q (q (q (w 0x1246026805f019a 0xc4015884b0045 0xcf42b74023807a 0x17ac03d83750ada) (w 0x14b43e883570046 0x135400485090e56 0xefc46989cd0eba 0x33403a86a70772)) (q (w 0x64c35c82e910be 0x17c39e86e3068e 0x8e006804d0922 0x1b6c2bf852b0ad9) (w 0x89421886e30326 0xfbc1a082e50426 0x1d7409685091382 0x1a9c00683bf139a))) (q (q (w 0x13402f80cd00ea 0x1b0a011c0230922 0xa2c144821300ea 0x34026805f0046) (w 0x8e1e3800d819a 0x1e9c004402b8dde 0x17e1f8871c809b 0xc7a145c1cb03d1)) (q (w 0x17ac19ec3c9135e 0x34011802b0c1a 0xd0444040cd819a 0x1d4066832d0656) (w 0x8c36e802b001a 0x5140418622801b 0x97c378402391de 0x2072015c2f90d72)))) (q (q (q (w 0x10f2066c45708a6 0xd5e22b84530cba 0xec21bac7810e39 0x1b021d8c6890e86) (w 0x95c3a181ab01a6 0x14143b685f08357 0x4c40d5846903ee 0xec20d5c3fd08ae)) (q (w 0x8e435c43b18dce 0x63405386148473 0x10f6120815687e3 0x9dc36a82bf05c1) (w 0xa0c206860a88d3 0x4a41ba4491850e 0x136e15182f90e7a 0x15842b180ff0a89))) (q (q (w 0x15942b585670ad2 0xc4413f40ff801a 0x13de0ff860289eb 0x14ba282c9350da1) (w 0x9f42d6450d801a 0x72c0c9861084fb 0x115c2b585691266 0x27742d7450f801a)) (q (w 0x277c2a045118b56 0x2084287818b0a37 0x1842295c2e90d72 0x151622b892f1312) (w 0x14fc1fe81310af5 0x178e2868453084a 0x178c29f83fd0cd5 0x12a42e68541084a))))) (q (q (q (q (w 0x21c286818b03d6 0x171422b845300f6 0x12a42e689808bc7 0x143c1b6818b03d6) (w 0xb6419e801306d6 0x17142f18711012e 0xba422b8453079a 0x173c0ad433d86a6)) (q (w 0x15e2287c5450d3a 0x143c2dfc5bf0cf2 0x21c297818b04fa 0x173e006845700f6) (w 0xc7c152804910e9 0xf242e78711012e 0x213219ec2e9067a 0x14c22e7c2db011e))) (q (q (w 0x16ea2f1c53f10e2 0xdac1b6842707aa 0x173423b85e3014a 0x129425484ab0c1e) (w 0x1714297818b03d6 0x3422b8453079a 0x19e42ba45e386a6 0x19e42b845e78b72)) (q (w 0x1a742df45ef8b56 0x56c25485cd0bde 0xf24286818b0bce 0xb6403d80870bc6) (w 0xe8c12d87f9063e 0x1ae42e7833d0d12 0xcf629582f305d2 0x204173887710b1)))) (q (q (q (w 0xa8c42685cf010e 0x17b2040c00d067a 0x20436e433d814e 0x115c46886108103) (w 0x21c28785108a57 0x1ae422b839707fe 0x1d422e7c2e90782 0xbcc40986b90546)) (q (w 0x173e1dc85ce8bc7 0xa8c03d80870b7d 0x1adc2b48751072e 0x20ec17985e30b9e) (w 0x20636e800d0102 0x20604088f90db9 0x16ca295c1cb0a55 0x12ec1d2834d052e))) (q (q (w 0xdbc23683570906 0x233c2114297883e 0x23c18e434d88a6 0x1b240408346883f) (w 0x11b636483468103 0xb8a1abc8d106ad 0x20436e441f883e 0xcfc2c540818dde)) (q (w 0x25542f644838a6a 0x10ec1d289888977 0x20ec229843f126e 0x12ec297443b801a) (w 0x10ec1fd83f5025a 0x12a4307861b0b9a 0x17140f584a5094e 0xf1c1e5834f0a5a)))))) (q (q (q (q (q (w 0x20422b8453077a 0x150c006883b0646 0x115c41d871e8977 0x147425685cf801a) (w 0xef42dd81cb0d3e 0x20425d85c30b6a 0x20225dc6030646 0xcf42d4451d877a)) (q (w 0x72c37d433d8aca 0xcf43b9859b0b4e 0x10941fd83f5025a 0x12a4307861b0b9a) (w 0x17140f584a5094e 0xf1c1a783cb0a5a 0x20422b84530a3a 0x12ec1a3883b05d2))) (q (q (w 0x14762a08543001a 0xa9c16c860904fd 0x1ae43ad83f304b6 0x215c1a383c7069e) (w 0x17140f584a90b9a 0x20ec28e83bd0796 0x114c25d834705d2 0x12ee040800d08ae)) (q (w 0x150c22b88d11205 0x3441d83230a3b 0x20ec25d851a8bc7 0x178c1a382e9001a) (w 0x14e225dc5410976 0x7ac25485cd0d3a 0x150422b84530b8a 0xef441d853d0796)))) (q (q (q (w 0x341c382e9078e 0x206a25dc4bb0102 0x179e004851b80da 0x12ee25d83c30101) (w 0x12ea14ec06d0539 0x24413f446d88da 0x123c18c831f05b2 0x11b425d80810472)) (q (w 0x1b24236c6cd0473 0x2114180448f868e 0xf1c1a7848f0472 0x150225dc0810786) (w 0xc74043827d0a1e 0xd04180883b0576 0x12ec174800d08ae 0x8e404083bd078e))) (q (q (w 0x1b5213ec46d091e 0x7d42ef82c3077a 0x20413e832f0602 0x206236848f0472) (w 0x216211cc3c7069d 0x3414f8709010e 0x7c4039849484fb 0x11b617b85e70587)) (q (w 0x4b44db81bf0ae1 0x16a42a681e1061a 0x78600685610b36 0x15a42aa895d0c29) (w 0xfc4296430d801a 0x17f40f0830d0a5e 0x8c40f58037094a 0xa3c13f86f90012))))) (q (q (q (q (w 0x19404780930646 0x1aa41a382e10586 0xbdc0ff829d09d6 0x9940f8845708a6) (w 0x1b741e583c7077a 0x14d400680811076 0x214c2ba41e18d32 0x14742a0429d8b72)) (q (w 0x1cc047804c8587 0x1bd448984a6809b 0x165419f858687e3 0xd3c1cd8700891f) (w 0x1acc3aa8203010a 0xa8c49d860508da 0xbdc0f981f1001a 0xbdc4c983470bc6))) (q (q (w 0x2062a0808103c2 0x20e42bd439b8dde 0x17042ab806910a6 0x11b6006856b0b32) (w 0x154224ac1cb0d3d 0x17dc2c8433d867a 0xfd4096833c8977 0x10ec0e583fb0d3e)) (q (w 0xcbc2a1834f001a 0x1a4309443b8646 0xcf434e858f0ac2 0x10941fd83f5025a) (w 0x78421d834705d2 0x186c252860f069e 0x7ac25485cd094e 0x115c229800d1076)))) (q (q (q (w 0xf2c13286f90976 0xe6c1de83c70786 0x1a4186433d8102 0x3441d85970ad2) (w 0xba434e8510861b 0xef447685e3068e 0x20ec0f584a90b9a 0xcf422b8453001a)) (q (w 0xf2c13286f9061a 0x1096040839b078e 0xcf4212823f1325 0xf1c1e586f9061a) (w 0xe6c13281e1077a 0x1cf437740818102 0x8fe433860483c3 0x120c37a85fb0de5))) (q (q (w 0xf041e485c5047e 0x8fe22b84530776 0xd3c355868310b1 0x27404c800903ae) (w 0x10c4380840b0332 0x1acc2e488f1011e 0xa8c49d851b0eae 0xcb4195823f001a)) (q (w 0x26637783230682 0x342ae833f0ab5 0x1b7404c81e0847f 0x115c48140998102) (w 0x158c3ca8564861b 0x34186818b0abe 0x1b441fd85430646 0xf1c1e183cb0df2)))))))) (q (q (q (q (q (q (q (w 0x238c04c8265077a 0x14d219ec0810682 0x20434c833d0e7a 0x72c1d28466867b) (w 0x6140c585630aca 0xfec2a1800d061a 0xf1c37c834f088e 0x341918341077a)) (q (w 0x2041e583c304ca 0x77c2ac430d8132 0x185c16980690ac6 0xa2a0efc00d093a) (w 0x115c22981df094a 0xa3c37c81f90a86 0x24418c853504fe 0x24c44e8807b010e))) (q (q (w 0x1cf41a382e90a5a 0xcf41e183cb061a 0x266040809904ca 0x2841be8393076d) (w 0x111c0cc844b0c06 0x187c386843110f2 0x101c0068341066e 0x77e04c808103c2)) (q (w 0xd0422383c70979 0x2640408407001a 0x57c31a41e183be 0x24c4043823913aa) (w 0x1cf434586cd0786 0x20404c81df03c2 0x150c0e587e08133 0xa740ad84a70c36)))) (q (q (q (w 0x21e20afc00d0a5e 0x62c0af41df8fce 0x23c1e688f70a5e 0xde4439806500e6) (w 0x1f5419186c90fae 0x1b74197832b03be 0x79a0afc00d0682 0x72c0c587d707e2)) (q (w 0x120c11f86f30d92 0xc8c22b845302be 0x57e36e832f0682 0x11f409681b90a61) (w 0x1714006852f0c26 0x19404783c512fe 0x1b243eb837910e6 0xcbc19581df0faa))) (q (q (w 0x1b740af800d0682 0x57e04c80810dde 0xcfc03488530ad9 0x6fa0f0c23f0a6a) (w 0x18c44387670226 0x784043831d055e 0x123c17e86bf0f72 0x57c39e83470c0e)) (q (w 0xef40afc0990102 0x8e41e385048473 0x57c04c88fb070e 0x1a6429a80810682) (w 0x24c27a82e08473 0x57c36486a903fe 0x15ca145c2390682 0xf54236847d074a))))) (q (q (q (q (w 0x229c29a853d00d2 0x12c02380910012 0xdb40ef827f007a 0x1f543f782250516) (w 0x62c0f584ab08ee 0xf0c1de83c701fe 0x8e4197832b001a 0x264040841d0682)) (q (w 0x57c1e582650df2 0x1c9a145c45708a6 0x15c42bb857b0696 0x4b40dc829d0ae6) (w 0x25c032861308fa 0xa2c118827b062a 0x62c0f584a509ce 0xf1c1e586f901fe))) (q (q (w 0x114c1e181df077a 0x20420e800d08ae 0xd040af82650132 0x3fe11c832b065e) (w 0x15cc2ba84950af5 0x3fc39e86cc83bf 0x27443db42398102 0xd1c17e873d02be)) (q (w 0x8e404c808101fe 0x101c43c868a8103 0x21e439884508133 0x20400686e70822) (w 0x1b74143853c81ff 0xd0c040415f8102 0x9de13b82e08473 0xa0c30586b90536)))) (q (q (q (w 0x3b213dc6dd0102 0x234429c822f060a 0x14ec29b85430a7e 0x1b7413d83c70a82) (w 0x124404040ed82be 0xa1c141846882bf 0xd1411c80ed0dba 0x1b74040860b0102)) (q (w 0x1b72076c6990a6a 0xafc13b422f878e 0xa1c142822f0da2 0x1b7407682f90c16) (w 0xdd2076c6cd0102 0xd0c29e86e70532 0xdd2117c0ed0102 0x2044b082a30d92))) (q (q (w 0x884170427781da 0xe9c194829684f7 0x14ac1ab84a306e6 0x72c0768303069a) (w 0x1294290853f0a82 0x12a42e684a70c36 0xb1c006883b0b9e 0x8be2a18277045e)) (q (w 0xa8c14c802b0761 0x204117832f06ea 0x1804040422f81da 0x1ae414c812884ef) (w 0x204142828303ee 0x3b4117812984ee 0x1b244b08226845f 0xa3213bc081065e)))))) (q (q (q (q (q (w 0x23c18d87ed0776 0x4a4040875705c6 0x22145c2f904ee 0x1f2c0fb82a50446) (w 0xa2c14c86e70fde 0x9dc26d8081044e 0xa2e11782f901da 0x14c40c581c50199)) (q (w 0x30445b88ca819b 0x8a44a284130332 0x91c01b828d0daa 0x24c16f831f0fda) (w 0x136c1a9800d011e 0x204145837501fe 0x8bc13b82f90252 0xe1421b422981da))) (q (q (w 0x27400481990f96 0x944224816703a2 0xc7c12f8223010e 0x8a42f886bd0f22) (w 0x3fc1ba8487054a 0xbe409482770516 0x3b4040800d045e 0x17fc094c6ef01ff)) (q (w 0x20412e80ed0656 0x8be01880968453 0xfda128c4ff0ad9 0x1844096829f07f6) (w 0xbbc0e586810a8a 0x3b422b818b00d2 0x15942dd80ff0b26 0xa1414381f7001a)))) (q (q (q (w 0x99404086430506 0x6342b2425d8252 0xa2e0068081050e 0x186409880870ae9) (w 0x16e41fd82bf0592 0x9740af86d50516 0x164c2dd856503ee 0x8a407f80ed001a)) (q (w 0x4a414282870506 0xf2429c425d8102 0xf4c2e2836f0517 0xa0422983a50d5a) (w 0x12ac23b853b0102 0x204094828702b6 0x34297818d04ba 0xc7a12ec5430a82))) (q (q (w 0x974043827584ea 0x204094822901da 0xa5e22986ca84bb 0x173414b85bf0ad1) (w 0x20ec0ad85350952 0xafc30c807b010e 0x1b54305815f07f6 0xa0c143828504ba)) (q (w 0x20400682290252 0x3320adc0ff01da 0x14bc07f853500d2 0x214a066c00d0a7e) (w 0x15ac2bd85c100d2 0x3407f8535019a 0x10c41b086d0819b 0x182c150840904fa))))) (q (q (q (q (w 0xa1c0768343068a 0x3340ad8081050a 0x180407640cd8252 0x2234117415f8102) (w 0xd0c18f8257048e 0x21c07f8081001a 0x57c13a40ff81da 0x3fc07680870102)) (q (w 0xa143c840cd819a 0x56c0408283050e 0x33409480ed065e 0x1b244b086ee819b) (w 0x78424740ed8102 0x20ec19182c281ff 0x3b636e80ed001a 0x123c19f818f04a1))) (q (q (w 0x8fc2418535090a 0x1b7413b86ee8253 0x24ec2f340ed81da 0x20fc11d82430d72) (w 0x1b740adc6ef019a 0x6ac2dc415f81da 0x334373800d0aca 0xf04066418f8102)) (q (w 0x10840d585aa83c3 0x79c25485cd031e 0xa3c22b8453038a 0xd1420f81e10532) (w 0x14342a080cd0102 0x57c09480ed0dba 0x150c298800d1076 0x4dc14c83b28253)))) (q (q (q (w 0xbe4113841f03c2 0x4a40af80ff0102 0x56a076c0ed0dba 0x6fa094c6dd0472) (w 0x33400684f30b96 0x17c41cf80730d06 0x7dc06680870102 0xa640668087072e)) (q (w 0x21c18f831d054a 0x4a436e82390dde 0xf0c066400d81da 0x25a006c00d01db) (w 0xcbc02641378096 0x1b02026c00d019a 0xecc12f80e301e2 0x1af4409828d0ffe))) (q (q (w 0x204243802b0be2 0x3406686dd065e 0x107c152804d06a2 0x20401583b90782) (w 0x3406686dd065e 0x18c0df402b8252 0xc741cf88a3009b 0x3fc24380870f6e)) (q (w 0xee436e832f0102 0x4a401580cd001a 0xae2eb800d81da 0x16dc2c588e90b49) (w 0xc242ee859c8103 0x3430d86370102 0x5400882e48103 0x17ac17282130023))))))) (q (q (q (q (q (q (w 0x7643ec40cd80ea 0x764133894a81c7 0x70c23c40ed801a 0x1c5c29d40ff846a) (w 0x1cdc14787168253 0x6143a9415b8b16 0x63e1bf87e882bf 0x84a0d5c00d0dbd)) (q (w 0xb9447180cd011a 0x1f4076408d80ea 0x23a2076c323038e 0x3b20f0c69f0942) (w 0x3440440ed88be 0x10c41b183f28453 0x3b429b422f85c2 0x8e61e2852c81db))) (q (q (w 0x1c9a076c0ed0a85 0x34419423b846a 0xb8c03a8858847f 0x18dc11f42438a36) (w 0x14dc00681d90e5e 0xd3c1218251851e 0x90c12887a48487 0xcd419b83230342)) (q (w 0x118c2c4424381da 0x11cc03e80fe84a3 0x340d084630b6a 0x97623185a281ff) (w 0x25a419183bf01fd 0x90e121825104ba 0x12b40ec883b0ca9 0x97e00681d90902)))) (q (q (q (w 0x1d4171828f1065 0xc8c397863704be 0x25a212fc00d03b2 0x97e121825f0772) (w 0xf142cf89830a59 0x340e181d90772 0x1f3a121c24304be 0x5dc223425f80ee)) (q (w 0xde4439834f07ea 0x101c218861f0c06 0x9d6076824304cf 0xbd40cc839302a1) (w 0x180c0a8c87300ea 0x187c203870d0862 0x90e076824304ea 0x90c13ac2f70c05))) (q (q (w 0x11bc29640ed81da 0x9de41d81ea8487 0x1daa13ec00d0a3d 0x120425685d30252) (w 0x170a094c00d0ba6 0x1c5a141c45f08c6 0x1cdc14783bf0a8e 0xc8c2b685730776)) (q (w 0x51439f42978506 0xefc094829d8e56 0xeec39b834f051e 0x238c14b82830646) (w 0x1c5c2d3412981da 0x20f40b68953014e 0x6e409683231076 0x18dc24d830900f6))))) (q (q (q (q (w 0xc8c2e9872f0902 0x14b414e800d0382 0x1cdc1a7828f077e 0x3b414b81290776) (w 0x4a619c828311c6 0x4a415e83bb0e6d 0x8ea094c34111c6 0x8ee27387550692)) (q (w 0x77c0d58515051e 0x15cc2bd85750396 0x1da20efc2830ada 0xa0c14bc00d1076) (w 0x20f4492898e853b 0x174c14e800d1312 0xa860118008853b 0xce414e88190f5a))) (q (q (w 0x3b40ef83c90a5a 0xa7609483410646 0x76c47081ab0ac9 0xa0c14b88f30e8a) (w 0x12b438f8542852f 0xa5c41e81db0902 0x3414183231076 0x1d5414783cd0222)) (q (w 0x77c19c829d069e 0x44619180ed0252 0x1cda094c1cb0b15 0x1c1c17982e106ce) (w 0x4464718111057a 0x1d620efc0ed0a61 0x12b413b4297857a 0x9de00685d30902)))) (q (q (q (w 0xa7637589db1381 0x1a6c13b82a580ea 0xb0e03d871484ef 0xf14296828304ed) (w 0xf040ef83b90682 0x7744b341118222 0x446088853684ef 0x61438f83bf0a8d)) (q (w 0x145421f83fb086a 0xc1c26985fd095a 0x15ec11a845f0396 0x342b7856d0ae6) (w 0xfbc16189788507 0x201c14782f9088e 0x16da161c00d069e 0xb0c3ab415b82b6))) (q (q (w 0xb0e29b83bf0ba6 0x5144bc808f0539 0xa0c1df88070586 0xeec1a78757051e) (w 0x44419180ed05f2 0x117c2a1428391c6 0xb0e22f85a4853b 0x240a141c29d0505)) (q (w 0xfec1b28437030a 0xc1a117c22f05c2 0x7a425285fd119a 0x117c34d800d0396) (w 0x150c1178533051e 0x1f2c29882a10ba6 0x14b41e482f90a36 0xa0c07683230792)))))) (q (q (q (q (q (w 0x126413b422f8222 0xf240e584950a5a 0x16942ce859f0586 0x8be1418323045e) (w 0xb0e006845f0e5d 0xb0c2de846502b5 0x18dc10988b9116a 0x1ec047830905ca)) (q (w 0xbe4006853112f2 0x102c1e68757051e 0x1d5c17c86d107de 0x3b4191822f0a6e) (w 0x3b6141811111c6 0x255c244415b8772 0x84e22f869b0396 0x150a046c2a50119))) (q (q (w 0x14b404685d30426 0xfb41d083c501a6 0xce4130815b0da2 0x1d5c14b82a70d8a) (w 0x44417c80ed0782 0x50443e408d91c6 0x17a2076c1bb0372 0x1ba2088c3f90e6a)) (q (w 0x29c2b2415b831a 0x3429242138b52 0x243708620845f 0x1941fa82e5040a) (w 0x11d42f68171025a 0xd3c29c80a7045e 0x180c0c585410a36 0xeec296808d04ea)))) (q (q (q (w 0x9860ef83bf0ba6 0x984141c4630a81 0x1c5c29b42618a5e 0x174c4b482a58a76) (w 0x9d43d2828f0792 0x14cc19a83370646 0x23da153c08d04c2 0x1cd408886e10106)) (q (w 0xa92088c6b307e6 0xcdc1e68111051e 0xc8c13a834f12d2 0x14cc13081df011a) (w 0x56a088c8b5054e 0x14e4053854106de 0x17140f584a90a7a 0xf1429689690316))) (q (q (w 0x14bc08883c10772 0x44608883c50ba6 0x99a0adc00d0e29 0x7ae046811105f2) (w 0x187c218870d02a1 0x7ac20382f90c06 0x24f2088c08d0222 0xa820a8c8010066)) (q (w 0x180c13a881904be 0x23608881df011a 0x23aa088c1cf12c9 0x77e0468737052e) (w 0xc2a0f5c00d059d 0x341844261801a 0xa5e006830684cf 0xb5a150c00d05a9))))) (q (q (q (q (w 0x3416842a5801a 0xb0e006830e854f 0x9c2136c00d04d9 0x343254271801a) (w 0xb2600684ae858f 0x1202167c00d0bb1 0x3439742d1801a 0xb56006852885a7)) (q (w 0x1ca216bc00d08b1 0x340ea4305801a 0xc1e00687e283ab 0x145a184c00d1059) (w 0x340d3430b801a 0xc36006867e834f 0xd6a187c00d0711 0x342204315801a))) (q (q (w 0xca600683908637 0x1dda19ec00d10dd 0x344c1433f801a 0xd2600689948687) (w 0x13ea1a6c00d1365 0x3433b4351801a 0x77e36481de801b 0x239c1abc96f07c1)) (q (w 0x1314150435b8dce 0xbfc402829c86c3 0x58c3fb436391ce 0xd8c17e834682c7) (w 0xd8c17e84090a26 0x9cc1f043638a7e 0x1c410b801e84e7 0x234c3ba401f80ea)))) (q (q (w 0x85e2038335065e 0xbe4218837d0c05 0xa7410bc407042e 0x1e3a1b1c53f06c6) (w 0xef4473834703ea 0x9bc2c843678772 0xe542c6426f846a 0x21ec1a343738b36)) (w 0xddc0b2892c86eb 0x3898e96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,76472675234545006165868600),(8,118761685377159),(11,6899911046515666509959),(15,4706088545754927845858890942316695),(17,8966085996559346000006),(21,27717009470),(38,950362337122140307),(41,6368958884011645846577117779017768),(42,963221926042033300959301853199),(43,34457448261756137867935784),(45,103366643605651),(47,8634067138824709456011),(64,69291121041790809157195973726378098714),(70,1094496220117393614),(76,9335174031209676865718),(77,220455571390504),(84,1121524415823773900),(93,55012618834602977764950150),(97,623997044361407791257462661287),(101,13423288457),(102,69521204589668203077492890),(103,9187573052623585460403),(113,1441222257891827768),(116,626468388938756412872705859722),(118,8965964399368870363290),(127,614088988066044024743183114299),(134,100617193644179),(136,9335147005211651268781),(146,97318457401512),(147,16107577518),(148,138552290164797),(149,131953543487656),(154,1035945570160394329),(155,113809789468807),(156,34456525915544702910005266),(159,5132048865247069985325532231336082),(165,950361788171845811),(167,599232499111769452597506064552),(168,1094478076094898315),(171,8929210537655118815371),(172,36272091640024608841080881),(173,4722780864068645797914),(175,940909693458729988909940834361),(177,76473745663667472048791724),(199,1121528812863414441),(205,16644513974),(206,8929070911221921120426),(210,1414163272303001642),(211,576493741612089370),(212,1414163272302936090),(213,2596457948433337581060219975884860),(218,14429921343),(233,128106997809320),(234,38689869460746876463071270),(239,8486497688185728516296),(240,309519165923766794971609792538),(245,1540279456911474758),(247,3099395317538511470598),(256,7674777890850203615367),(260,1040450275608486035),(261,120410416005259),(262,842270998598467723),(264,977398780709625990),(265,8855473083357954695207),(266,1035947225669755014),(267,1139547611231822045),(270,891425031574052344718489354278),(271,9187564045973885362352),(273,120960977576075),(275,1135044011537080521),(276,27717009467),(279,28186771518),(281,27506161805062804009533446),(284,1925166),(285,562188345865896851137014916450586490265679),(287,1558296054712647739),(289,891813340661211182),(290,73148720008353628869181578),(296,136353267327054),(298,4237634337858303434304845844310338595623108648),(302,136354072633434),(303,972895730502393991),(304,1558296054712582170),(307,1558296054712647706),(309,12322906976431257542726),(310,1504246261309063182),(311,6774904233079173723743311811403790),(312,1504245711217672206),(313,72846488539933673860284596),(314,139103053750487),(315,1441222257086529583),(316,69521315270132644193656966),(317,972895731106586825),(318,70372905418800),(321,2031745),(325,1433702),(331,1558296054712647754),(334,2064513),(336,1540279456911376406),(338,1540278906820018198),(339,1540279456911474710),(340,990912328303599755),(346,921139219441970303187357696050),(347,968374536943911051),(353,1558295504352788506),(355,8389115952),(356,4722645736836559159318),(357,213856219643910),(358,12282159242),(359,4722911482202137542712),(360,28992077886),(361,27918336062),(362,28723642430),(363,28455206974),(376,1049465170840576134),(378,9335174031210683580598),(386,35063091961364546388115530),(387,4722888963654916128830),(388,8590417968),(389,4722929496601989447742),(390,8120623152),(391,63145347830456800377835441619514777626),(394,4722848401019082522671),(397,8458366497383761163934009743867930),(404,38689869460746876731506730),(413,284758551601751309691830812694),(414,4722645732437975711782),(415,576493741612023834),(417,62126568210479),(420,4722884429816101527578),(422,846820508149126327687409426454),(424,846824135369716858559388114966),(427,76473745654669070766309552),(429,76473745654669070967668912),(430,108202698242195238399959087),(431,1089998668676251814),(432,1932092624492609558),(433,136905371951218),(435,1121528813132144856),(441,827013467521006100751174983694),(442,9187568538578396356792),(443,1121528813870317752),(449,9150666052579047956630),(451,139102718132424),(452,76171514204273961841918163),(454,1117010367546597430),(459,129207314784410),(468,599229175598796675348692066443),(501,111829881547431942942285874),(511,73450914547251691101208776),(512,6899906533568713670790),(513,7261399777570449922909246547361830),(514,11585073225236054728730),(518,9335147007963584700620),(519,1139544311555596466),(522,9335169527061367193780),(524,9298262528113656627335),(525,1094498968694874259),(535,100615448576138),(542,8929210537655454359691),(565,213308745850927),(567,891813343278465159),(568,224853617901608),(570,3449143),(571,3481969),(573,3547451),(575,3186959),(579,131955691233486),(580,38687913894175642650755110),(581,3481903),(582,3547439),(585,986403780873633931),(586,1711436585461702748),(587,120960977617083),(589,3547447),(591,851280946833744022),(598,3547457),(600,15436898479),(601,8929061902373466005673),(602,3481935),(603,3514703),(604,2744641),(608,3449175),(610,3514711),(612,2842945),(613,2842935),(616,3514715),(618,136355885244595),(619,1058466323049701515),(620,118761216123083),(622,3449191),(623,3481959),(624,284758551638698843234070356047),(628,3416427),(630,2974043),(631,100949254004974105169363023),(635,1139532216189706439),(636,134702725243050),(638,85222285721734),(640,3449203),(644,599232500292500697545736077446),(652,824257699399393415),(657,15200693646216236204092),(659,824256598411174023),(675,12483674175),(738,16107552817),(739,9335174031760506552529),(740,8597218685024632193230),(742,3449209),(744,3383599),(746,13872496542763753201752),(749,113643749955255696299327544),(752,100615380738099),(754,175929444204591),(756,1094477525801844870),(757,118209782169742),(761,986407079811612875),(762,139104596893867),(764,1441222253529751600),(769,16980353224),(773,14228791503),(774,14698111110),(775,3383607),(779,3383639),(783,1139547611231617208),(786,120409073827982),(787,842267148361449518),(789,102814740201606),(790,12550627462),(791,96217603424395),(792,102816082477195),(793,986402131471908998),(794,1139547611231699122),(795,3416411),(796,284757342233196325944452268058),(797,34760011924706101771681818),(798,9335174032310597918936),(799,1139547611097399480),(800,136353804197974),(802,1139547611231748312),(804,8929260079443331440723),(806,126456320278589),(807,138554169442365),(809,972895731307430035),(810,1441222253663969336),(811,8634062630277010899082),(812,6936818045462168944774),(813,101716705263788),(816,16644513965),(817,103366643761203),(818,2454451367623817491130021256298518),(819,14429642890),(822,8633918497494601515146),(823,1859759),(824,3416435),(826,139104597278781),(829,118209245298823),(830,1117027414004408500),(833,120409141239978),(834,3481963),(835,139104060407989),(837,1139547611231649980),(838,1103514963975757970),(839,1103514961828012178),(841,10402971711),(843,132505916866767),(845,16106528815),(847,14020088508102268911676),(848,9298276039463032750258),(850,8486470663288824971407),(851,8486470663288824971398),(855,76473745663672971553079447),(856,118211594215559),(857,995413729243398294),(860,14564384972),(861,8929206034605582499975),(863,16711885004),(864,1090000867967975594),(867,9298280542513307254996),(868,14832853192),(871,101717040849064),(872,9187577558973267247304),(874,9335151511563212128460),(875,69520134534379144305860742),(876,8486326530506415587462),(880,136355885326525),(882,134156727500975),(883,16174973137),(885,1094477526070509718),(886,1094477526070542490),(888,9335169527061367455961),(891,1974350),(892,11677581361),(894,134705007009964),(895,963886330949066886),(897,103916265373863),(898,124806113878154),(902,136905573990569),(903,118211594494102),(905,1094498968359362743),(907,38689574245281106435366974),(908,136903627784342),(909,139104597278893),(910,8634067138824709456076),(911,175930249560120),(912,8633923006042299809964),(913,131955691249870),(914,120409141239986),(917,1099011914909311159),(918,626471110608410154864590667915),(921,102814740267142),(922,118761685926023),(923,8486475169637500305608),(925,9187577558973267239112),(926,136903963369680),(928,8486331036855090659496),(929,15906570445),(930,128655075131455),(931,13208413754460270772294),(932,120409074057386),(933,1121530463808970968),(934,9187564034979104710865),(935,1139547611231781084),(938,9298276039463033012434),(942,1035943925054292115),(943,98416425255046),(944,1544798451580682290),(945,175929444196399),(946,101167352135815),(947,1053958323832209555),(951,133605831123122),(952,8634098644228005576842),(956,1139531664621707437),(958,133603012305043),(959,8486331036855090684078),(962,34759974995184208725999622),(963,113811735634063),(965,1666466560019808338),(966,284758853980834210783664201807),(968,76473745650166570851860680),(969,9335174027361318961352),(971,103366642786331),(972,3039579),(975,8929206035155875692742),(976,1139544311555875029),(977,972895730300936330),(980,76473192009122789901680778),(981,76473524199153047258488986),(983,73146911988722182323912850),(984,8929066404872709161106),(986,1855553419382030384),(987,8929215044004330766538),(989,103367400792108542938767439),(990,73148646126798443791212718),(991,1089990971021205705),(992,8929264583050610270409),(993,599233709255209296722970951818),(994,599233709292125307270466224332),(995,1094477526137757862),(996,139100906021032),(997,127008090284167),(1000,1139544862318362829),(1001,8929061901822569136274),(1002,9298280542513307295960),(1003,9298280542513911234761),(1005,626472924366146514227314466984),(1006,1139539913106481325),(1007,1139547609687875765),(1010,842273746773524627),(1013,1121523315305275561),(1016,842273747645841542),(1017,842273747646120104),(1018,977398780709626007),(1021,9335174031209609765079),(1022,9335169527061702738093),(1024,1094478076094898330),(1025,1121529911972421813),(1027,1121529913046163637),(1029,9335174029561080512725),(1030,134704336044232),(1031,9187564044322335940742),(1032,1121530462131069129),(1035,6899870507521614725254),(1039,1089990971155439762),(1040,9335169527061703000269),(1041,626472622208523650349258932396),(1042,12618090910408166268950),(1043,103366643761299),(1045,1139547609419415733),(1047,136903761993935),(1048,1135041812513890484),(1050,972895730904776839),(1051,73148683042805687247913099),(1053,16644489273),(1056,1058448728715903115),(1057,102816485294234),(1058,133605831155925),(1059,981904030141407378),(1060,139102986346675),(1063,138551150141612),(1064,138551150141617),(1066,6899906535768877908119),(1070,1094498968963571890),(1072,8929066404873044705419),(1077,111829918476942290041921591),(1078,1878064824006098994),(1081,128107534688406),(1084,1121530462130905270),(1090,1523773),(1091,120410684416142),(1094,117659959222411),(1096,101167352037514),(1097,1139531665762648237),(1099,8634058074443668545626),(1100,1049465171377447046),(1101,76171477315281164759916679),(1102,13651113095330943262770),(1103,9335174031210079281335),(1104,103366643761291),(1106,9298276039463032791218),(1108,102816753819818),(1109,76473487157030168680571050),(1110,995415378779332754),(1111,9335106460720444039306),(1112,100615649910926),(1113,1425471),(1114,1491007),(1115,833262149740863630),(1116,968374537145409671),(1118,604187283206913101444439933078),(1119,1523775),(1120,130306692276427),(1121,968389380350853254),(1122,73147945028910507017592978),(1124,73146948904731627220058258),(1126,128648968003659),(1129,1974499),(1130,9298276039463033053394),(1131,1139547611231781052),(1132,8486321992267675230262),(1133,9335151511563211866284),(1134,1139513522210095274),(1135,119858981978175),(1136,138550679928895),(1138,1139544311555612853),(1139,132505916866772),(1140,12765628834750780792858),(1141,4908912642396202648349303235002568),(1144,1121514518809747640),(1146,1121530463808970936),(1147,6936818041062713122950),(1149,9187568539678377894089),(1150,73148092724462484783751307),(1151,128657693171867),(1152,73146875099735434166681735),(1155,13208386729564038815782),(1156,981899631557959818),(1157,103916131229846),(1158,74055635513298410416554126),(1159,599229175598801197092744413318),(1162,133602945056915),(1163,100617260679306),(1164,1099011915244781735),(1166,828762948495360138),(1167,13355924648408021327914),(1168,968376736504209471),(1169,9150688575523980214422),(1172,1139543211641364653),(1173,465521978879489530049099808910),(1174,1135041812513841332),(1180,1099011914909573335),(1182,1094478076094898346),(1183,1094477526137757831),(1185,12618117945200271351830),(1186,136903225057464),(1187,623997043402050974995499638963),(1188,968375087236792467),(1190,968375087236694151),(1191,9298280542513306992820),(1192,9334894775043940892811),(1195,126456051392551),(1196,102266795712559),(1197,9335174031760842129641),(1199,1094495120403939478),(1201,1139544311555645621),(1202,8966176069101918019757),(1205,8966135553199758000274),(1208,9335174027911947329752),(1209,103916131229862),(1211,138551150149809),(1212,1135009922515615898),(1213,102816485367922),(1214,9298262516566905512115),(1215,1491001),(1218,76473745663672971553325268),(1219,16643465271),(1220,138554572144701),(1221,6491118844266153752435397476343822),(1222,96723363809117767064813615),(1224,1139547609419653304),(1227,1117005962520502327),(1228,1117005969499996217),(1229,1094498966950027442),(1230,1139547609419407541),(1231,8965959893569615552647),(1232,69521167673662056447795350),(1234,119310837670039),(1235,69520577260745462375579798),(1236,1040432681274458250),(1237,1094495120403906699),(1238,128650578813027),(1240,113809789468811),(1242,1053959968669909081),(1243,1035947767908229147),(1244,1892398),(1245,118209849516210),(1248,73450729886136376067539078),(1249,8855473103705027756171),(1250,69521167570066619963170950),(1251,8929174493463661822102),(1255,133605830647955),(1257,1139544860908798132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538205,get4 s2538205 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538205 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa1c8c1650331 0x8461bd87eb0422 0x194a09ec13d1291 0x1dc41a436b80de) (w 0x10d41be880c8727 0x215408b4395886e 0xe121cdc0df0116 0x1d74353439f90e6)) (q (w 0x12344c543a7800a 0x20c42043b1895a 0xd0e0ee83428767 0xede05187f311b9) (w 0x6fa1e9c5270db1 0x1fc202cc14300b2 0xfc60c0817f0166 0x75a1fcc851022d))) (q (q (w 0x17a204c8010e5a 0x17e0eb832f027e 0x20040bf80f10e05 0x4fe0a286eb0dda) (w 0x102e13f83c311fd 0x1fc49f88c50301 0x27405d441f80e6 0x187a05dc84f10a2)) (q (w 0x56a210c6af0ff6 0xa4c16144258526 0x239c3a683468877 0xef41dd873703be) (w 0x111e23185788883 0x49e1e583bd024d 0x14f2228c4110861 0x115e1de845388ca)))) (q (q (q (w 0x23a222cc4630b69 0x1afc22c446789a2 0x115c35f825088d3 0x118c35f85ac88db) (w 0x11e6469884488e7 0xe8c3c683bb08e5 0x11a423682e90de2 0xbcc32084790a7e)) (q (w 0xaec1dc871d04ba 0xa7422b82c103ea 0xcbc3e242c185fa 0x1bc4191829685e7) (w 0xa4c25f83a30c6e 0x97411a87bb0f1a 0x1ae4239864105e6 0x115c12882e9053a))) (q (q (w 0xcdc410425188b2 0xee41dd825088b3 0x14fc160829d08b2 0x78a234c6bf04a3) (w 0x11ce2b0846d8316 0x11cc1a5846d0ac5 0xf941f4812d0efe 0x131c25f84ad0ce2)) (q (w 0x156a236c11908aa 0x28c05f80690302 0x6042b0447380ca 0x1eec05180bf00d2) (w 0x11b41a8806508e6 0x14d41df84570526 0x7443de849688db 0x70407a846d0a6e))))) (q (q (q (q (w 0xfec216842906b6 0x1a1c22783bf0fa2 0xa741dd83ad066e 0x14fc12882f908d2) (w 0x9461dc82e90582 0xf8c160c3630505 0x21aa128c45304a2 0x110c139435b8f32)) (q (w 0x18fc218841304e7 0x94414e832301fe 0x1efc2e4834708a6 0xc0c12884570e6e) (w 0x5c4265826081ff 0x62c05382350646 0x15642b9857111ce 0xeec39b81f301fe))) (q (q (w 0x14b422984570772 0x944171806508aa 0x94429a82e300ea 0x3fe22983bf07c6) (w 0x23c421884451191 0x7cc473808f0506 0x1cdc2e4807500da 0xf8c128845705c6)) (q (w 0x10a622983bb053a 0xa4c14780ff0a6a 0x1d2c2e4843081ff 0x1f4214844688d3) (w 0x10ac13944298c82 0x94431f86e711ce 0x11a414e84110826 0x944171807508ae)))) (q (q (q (w 0xa4c07f84290a6a 0x114c160828f08a6 0x95c1dc871c81ff 0x9741978319068e) (w 0x9761288457053a 0x94429b832f06cd 0xa3c07f825d053a 0x23ac15540ff88a6)) (q (w 0xdf41ef838684bb 0x9cc4b888e684e7 0x114414e825108a6 0xa74128845304e6) (w 0xaae22888e684e7 0xd2c29b82350609 0xc8c229836301fe 0xb0614e83fb065e))) (q (q (w 0x78c1f486630c99 0x134c26684ad0a02 0xb042cd8235052e 0x114c1b180ff08aa) (w 0x11141fd832f0646 0x1e6413342c1853a 0x4b403d83e9060b 0x78a18cc1b70376)) (q (w 0x15cc0e1823f0992 0x494160859d0632 0x1b9c1f08119018a 0x10dc1df81850772) (w 0x11441b180ff08aa 0x11141fd832f0646 0x94422982730556 0xeec1288431053a)))))) (q (q (q (q (q (w 0x18f44ad40c588a6 0x9442298273018a 0xf82062c283053a 0x115c29940ff92e2) (w 0xac3da40c5818a 0x78e0418950824b 0xa9211fc29304cd 0xac25242518526)) (q (w 0xc9c18d427383ce 0xa7626282a48507 0xcf2155c11f0249 0x9bc13642c18d36) (w 0xc6643682d284df 0x1fd421b431b8526 0xe4421b43638302 0xac29143678862))) (q (q (w 0x5321c8c3a508ba 0x14409c43df80c6 0x79c0b6817102a6 0x48c09084ad0936) (w 0x182a09cc12505a2 0x10a61a3844d0822 0x104e050841311b5 0x872095c09f0255)) (q (w 0x12dc16a416b82d6 0x23d44188376888f 0xc4c03082ac86ef 0x266c39042ad857a) (w 0x50405083b911a6 0xa4c11a82c28283 0x11462af855b0ac6 0x158213ac2750de1)))) (q (q (q (w 0x114e2b484610bb6 0xb52223c44709dd 0xc2a1b0c1fb06c2 0xbe40ef430b87fa) (w 0xc9c2db41df8e7a 0x115e0c6857887fb 0x11861d980e10f5d 0x1f92234c11f0205)) (q (w 0x1d9c32b446d80d6 0x2242044c0070112 0xd60dd819d006a 0x251a239c0e11141) (w 0x253c1c281f3045a 0xefc1e4813b028a 0xfac2be422d82ee 0x15fc2c385830b02))) (q (q (w 0x11e60e08342870b 0x24b415782bb0869 0x9460fd825088fb 0x1206305882f1015) (w 0x1e44241c1cf1125 0xdec1bc80a30c06 0xcdc241437b86be 0x121603887f08907)) (q (w 0x123e2d0889d0b39 0x153c2a6833b0a95 0x14d2248c5530a92 0x14041c2853906c2) (w 0xd8624881dd045e 0x7dc2498499877a 0x4b417e82e9018a 0x50c23e808300ca))))) (q (q (q (q (w 0xee403a83bf06fa 0x4ec1bb894f090a 0xd1a1bbc14502ee 0xddc21a897d07ba) (w 0x5dc09d8145129e 0x125c062836086ef 0xef44d2835f0772 0x1d403281bb0dfa)) (q (w 0x243c24c436185d2 0xd840d680e10776 0x31421982e90d1a 0x78c04e837f031e) (w 0xefc03a808306ee 0x1940a18145025a 0x1214001817b02ee 0xdc1a2827e81c3))) (q (q (w 0x1a6c13e81c10376 0x20c02380c503ba 0x1214001821501c2 0xf644c441ad80ea) (w 0x13c41b0c27d0902 0x3140ee802b0d36 0xd21bbc36d0502 0xd613f803706ea)) (q (w 0x384023813b06ee 0x12440d684371132 0x514032817b0796 0x12140018177025a) (w 0x77416a41ad80ea 0x11c01a4375818a 0xd41408360806b 0x10dc34d836d1132)))) (q (q (q (w 0x3140ee802b09e2 0xc0bd81770276 0x51403a80e1090a 0xf2c29681ad05d2) (w 0x26b41ac4035878e 0xd340fd84c309be 0x15fc19d8582808f 0x11e29c853f008e)) (q (w 0x6b61f48293091d 0xd4419dc34d0afd 0x14fc0d68503098a 0x19243b0882486c3) (w 0x14d41b085ab0b36 0xd8c17483fb06be 0x8b21afc4370866 0x37c08b80c903c6))) (q (q (w 0x774296848502f6 0x6b4049867105a6 0xd41af80c507f6 0x1940bb817b00ea) (w 0x11a064c145025a 0x14e4064843505d2 0x5ec03a835f06da 0x5140328177006a)) (q (w 0x11e0a2853f025a 0x70429e83430a59 0xf2405180db0376 0xd4c00180470422) (w 0x38403a80350106 0x51409d817b090a 0x11ca01ac0750a6a 0xf1429e852d08f2))))))) (q (q (q (q (q (q (w 0xd624280e1006a 0x11f41bc86c9092d 0x270c10881e3129e 0x5ec0bb813b0286) (w 0x20dc1a980e10006 0x1d421e81570106 0x11e2428035028a 0x11c1cd80f500bd)) (q (w 0xea40ab843d047a 0x20c01a8837121e 0x4ec0a1814500ea 0xd607084850006) (w 0x3ea023c2bf0561 0xbf44c8405f81b6 0x89420589508193 0x150a070c9450702))) (q (q (w 0x16c00441578396 0x8b603482a08423 0x8f629983cb1165 0x45602481150801) (w 0x85205ac0b50a59 0xd40c0421585ba 0x6c00c86ea85bb 0xd4e009899e85fb)) (q (w 0xd7e02c80f100b5 0x1741af87050e25 0x270202cc00700b2 0x4fc4e7866f06d2) (w 0x51400280590306 0xa0c043857e80b3 0x79408884a70b16 0x22a408f81c10146)))) (q (q (q (w 0xf0c1ce8585127a 0x19bc1b4852d069e 0x61437b80c5047a 0x5140c1817f0182) (w 0x9fa0f2c13f00f6 0xe841e682838c16 0x10b4172896b062e 0x6c40e780f91136)) (q (w 0x1c4c3b7813f00b2 0x28c05b835305fa 0x5fc06083f502ca 0xa0a1afc1450306) (w 0x1c4c3b7896b062e 0xa0e1a982fd028a 0xa0c1c9842d033d 0x28c1af8965079a))) (q (q (w 0x30409f8059016e 0x5fc1fa81650306 0x16437b8733028a 0x1cca0f2c1e5027e) (w 0x60c09f81e50166 0x10ba0f2c059028a 0x2840e789790106 0x2e2141c059028a)) (q (w 0x59c4b986e51232 0xd0c2c24167813e 0x7041e483c70a5a 0x102400443178dee) (w 0x1d40b383170e66 0xa0c02c814500e2 0x1c4108416783ca 0x59e0f2816702a2))))) (q (q (q (q (w 0x874021847f09c5 0x474194834b004e 0x11a408181090b02 0xb340c180a5016e) (w 0x161c069841d0016 0x8bc26e82d1091a 0x160c315823d018a 0x6dc06e81b90066)) (q (w 0x10e27e86d8804f 0x1c40c180a50581 0x9c1de83c70086 0x6e40db80d30066) (w 0x8f42968167018a 0x1afc21482f2804f 0x2844554033865e 0x1b5426a81be8087))) (q (q (w 0xc7418f82a9006e 0x5f205bc08b065e 0x1c404b410385ba 0x65c08141e58092) (w 0x14b210ec0af0423 0x16c04b42838166 0xaa620383f280b7 0x10320a0c3bf0281)) (q (w 0x144e242c183ea 0x88e196822285bb 0x38a13cc00504f1 0x119413b40e388be) (w 0xc5e00286d684ef 0x3a2011c0030045 0x76432a40e9800e 0xcb60ee84688653)))) (q (q (q (w 0x6aa1a9c6650479 0x77424441ab88ba 0xd86003846086bf 0xec21b1c1dd1319) (w 0x118c006437783ba 0x7a606281e8801b 0xc2a10ac0190429 0x6543ed430b88b6)) (q (w 0xe6e04588fc8703 0x452037c06f074d 0x2b408b4115808a 0xf2c29643a78092) (w 0xc7a1d8c5e50753 0x9d619782751182 0xdca1ecc8cd0585 0x6b4324426f84de))) (q (q (w 0x28a0d6c3190ce2 0x115c2ac421d843a 0x15940c685ba86e7 0x1a2c07c874e87bb) (w 0x7ae0fd81ea81f3 0x221fac4f705c1 0x1a42b0440184be 0x9f2204c1eb054e)) (q (w 0x6144dd440d8b8a 0x544072893c885f 0xe361c684528867 0x1de2229c0c50249) (w 0xcd4054445781ea 0x116e22b80a9866e 0xa4c18383fb0895 0x3d407b80c5047a)))))) (q (q (q (q (q (w 0x11741a5853888bb 0x1174270853888bb 0x115c191845b06da 0x1f40dd857288b7) (w 0x116c29d445d80f6 0x116e22b832f0a6e 0x3dc22fc8d70a7d 0x116e22d846181ea)) (q (w 0x89422d879f0a69 0x3dc46b83350c06 0x116e22b832f01ea 0xa4c03e830510d5) (w 0xc162bf856d0ab6 0x137c231c0c505ad 0xd6c14b435d86ba 0xd742cd86490ae2))) (q (q (w 0xc164ac83050a5e 0x16ac2c3835d0acd 0x14d42968959060a 0xf0c3cf8473029e) (w 0xde411283c5048a 0x8c41fd842b0c06 0xdb422d86c10896 0xc8c077809d0142)) (q (w 0x3dc46b8337066a 0xc1622b832f01ea 0x31421b81850249 0xd6e182811903b2) (w 0xd7622b832f0a6d 0xf14326834b0ae5 0x4b40db85470792 0x11721bcc3e907ca)))) (q (q (q (w 0xa5c11882350d82 0xde40f6429784ce 0x134c26684ad0a02 0xde6062823d052e) (w 0x1bdc2b683b10ae9 0x18dc03d82970376 0xb44169815b095a 0xa4c06288d706f2)) (q (w 0xc8c077811906ba 0x3dc22b843107f6 0xc1421b818501ea 0x3be29a846106b6) (w 0x1acc284810d0eb9 0x7fc1028367003e 0x1e7c30182210406 0x27446b830501de))) (q (q (w 0xcdc19a80f501ee 0x105400fc457065e 0x3be05080f701ea 0xcbc07781270119) (w 0x8d413640ef88ae 0x7ec1a58746821b 0x7fe203870c824f 0x15f42bf831b0b0d)) (q (w 0x79c13b83dc8407 0x1afc214426d818a 0x72101c23d0406 0x884115800902ea) (w 0xd1c048828d128a 0x78c10182650d7e 0x31404e80470e32 0xebc38d83fb0906))))) (q (q (q (q (w 0xd40dd812d104e 0x73c22780f3036e 0x1e4435f84008407 0x1044101808b0066) (w 0xebc3ee871b0906 0x113c07981bb104e 0x3cc3414033839e 0x16a2045c1cf089e)) (q (w 0x16e42cf85b107d6 0xf2c24342038b26 0x1be41eb82028457 0xa0406283cd04ca) (w 0x9dc1e3848684ef 0x8bc16b850108ee 0x314115852d03ba 0x3cc0db812d0746))) (q (q (w 0x73c22783af0fba 0xcc33e8347082e 0x22e04580a10e36 0xcc045808f1245) (w 0x3cc0dd871b0142 0x102a019c1cf089e 0x23c2188661134e 0xf2c04e83410122)) (q (w 0xf541b68033078e 0x140423b8203023e 0x110c062822f05ae 0x6dc09683cb0a5a) (w 0xe8c07981cf0376 0x8f4019832f078e 0x1d4359408b84ca 0xcd415884830116)))) (q (q (q (w 0xcbc07981cf104e 0xcc19a860b0066 0x384124827e8117 0xf421b81d3044a) (w 0x3142f28377030a 0x14b408f84ad065e 0x4b428082030796 0xfd401382d1045e)) (q (w 0x8f404e8317008e 0xcd4197860b04ca 0xf2c35f80c50066 0x28404584150896) (w 0x38624183c7039e 0xf2c0708035004d 0x73c050808b082a 0x912013c3c304ca))) (q (q (w 0x120c1d580dd08e6 0x22e019832f039e 0xb435f801f00bd 0x40a016c1cf0906) (w 0x3ec00f810b085a 0x3640dd802d0076 0x28420a844b079a 0x9c04581cf0906)) (q (w 0x247408a892a805b 0x5ec04a811680bf 0x6dc41383cd00be 0x49c2cd405f8376) (w 0x2562d1859d0b1a 0x3dc07981e300bd 0x22c0e7809d005a 0x1ae43e04027804e)))))))) (q (q (q (q (q (q (q (w 0x10943cb8318805b 0xc8c0e788b30526 0x9c1fd80c50792 0x198202fc5350066) (w 0x240ba820706f6 0x6dc41381e31352 0x274050805f0bea 0x180c0458027039e)) (q (w 0xcbc29b853f0066 0xb4301405f8066 0xcbc241802700be 0x1b9c10f40278066) (w 0x1afc00f83350c06 0xcc01387fd075e 0x24fa00fc1cf0906 0x3cc00488d70cc2))) (q (q (w 0x7c49e815100b2 0x70c19f401f839e 0xf8c3eb402780fa 0x934129838a805b) (w 0x1a2c0b1861e8067 0x1a2c44f81d080bf 0x158a045c8e501f2 0x12dc138409d91b2)) (q (w 0x17e07c805e81bb 0x247c01481fd03dd 0xcc10d82950522 0x1c5c1a588e904e2) (w 0x1a1425a8235021a 0xa616a84d105ae 0xce0438071026d 0x492070c1cb0b5d)))) (q (q (q (w 0x14400040f78232 0x1a6c092400182aa 0x61413280c5047a 0x6b4169410b8752) (w 0x14e41f5853a821b 0x19c429a81158a6e 0xf1c062823d05a6 0x59c29f82650066)) (q (w 0x4b43b2403384ca 0xef41e1810b0066 0x42e2e281248067 0xe4a092c0051201) (w 0xf2c2e2412785f2 0x544442827c82a3 0xcc0628265047a 0x4fa093c3bd024e))) (q (q (w 0x1c4c4b5806100ba 0x235439a4151828a 0x58e140873c82ab 0x220d6c27b0e6d) (w 0x7744dc41d18c5e 0x7f640b81be83a7 0x80e0c180b30c59 0x19640df817b07f1)) (q (w 0x1c402280df0106 0x6e2103c439059a 0x18ac3f881bf093e 0xa4c040421b840e) (w 0x7b42c885b3094e 0x60429e818503c2 0x6cc08b8119077e 0x1154181807b0406))))) (q (q (q (q (w 0xc9c490823d04ca 0xf1405986eb0396 0x10e4103821b0092 0x81c10d8049012e) (w 0x22fc45a82070c62 0xbbc1a940819166 0xbbc11641e18326 0x36400f8042840f)) (q (w 0x208c05582108087 0x236c0db84f90fe6 0x64c177800c8157 0x86e197831e8423) (w 0x1454147823b0a7d 0x72c24a81ab0616 0x6b20d5c3a5064e 0x1a5c1a388e70536))) (q (q (w 0x13c10482dc8397 0x1912008c0110012 0x38a054c05f0152 0x232071c1c502be) (w 0x57e1e5866f1272 0x14fa104c2f50a7d 0x1a42b2421f90ba 0xa4c17785a2844b)) (q (w 0xc72115c2a1054a 0x229429f422d865e 0x31403282c88477 0x936151853e848b) (w 0x14fa129c3f30a7d 0x17a429f427787ee 0xa461f6853e84f7 0x5320f6c0c503d9)))) (q (q (q (w 0xf8c158414d87c6 0xa5e203853e852b 0x108a14dc0c5084d 0xa7c29f42a3818a) (w 0xa961f182ae853f 0x14fa157c3e30565 0x3141eb42b187de 0xb5e062843e8567)) (q (w 0x14fa0a2c1450a7d 0x51c29f41498292 0x79e06281e6828f 0x1a3217ac0c50bf1) (w 0xf8c363430387c6 0xc2e389853e860b 0xb2218bc7550a7d 0x1bac29f42c9818a))) (q (q (w 0xb06160853e8633 0xaa18dc7a10a7d 0x314167402b818a 0xb4606282d0859f) (w 0xb4a117c0c5045d 0x31416a42d3818a 0xcd63be853e85ab 0x1eda19bc76f0a7d)) (q (w 0xf8c113433f87c6 0xd4e1f187be844f 0x8a21adc7ab0a7d 0xf8c47d4229818a) (w 0xd9e1f187d286bb 0x14fa1bcc89f0a7d 0xf8c430437b900e 0xe4e1f187d48717)))))) (q (q (q (q (q (w 0xc1a0eac0c503a9 0x18d429f4307818a 0xeae372853e874b 0xc221d8c6a10a7d) (w 0xf8c3fe4309818a 0xf5e395853e87ab 0x14fa1f4c93d0a7d 0xf8c48643ed8f8e)) (q (w 0xfce207853e87df 0x10521fac3e30831 0xf8c41143f787c6 0x1006401853e87f3) (w 0x14fa0d3c0c5034d 0x258c29f440792be 0xc3e062830e8817 0x9f218ac0c50629))) (q (q (w 0x1a2c29f427d818a 0x104630f853e881f 0x30a20ac96b0a7d 0x31419e40c387c6) (w 0x6761f1819c867b 0x9521a4c0c50691 0xf8c0a74255818a 0xffe1ff853e829f)) (q (w 0x12ca20bc9ab0a7d 0xf8c1cd441987c6 0xd461f183508737 0x14fa211c9c10a7d) (w 0x3141af441b8836 0x109e1f189c686bf 0x1422214c3e30d75 0x8c29f442b87c6)))) (q (q (q (w 0x10de1f1843c8047 0x14fa046c08d0a7d 0x44429f40ed81da 0x56e062815a8223) (w 0x14fa04cc0990a7d 0xf8c1c440cf819e 0x10f61f184588713 0x1f0a212c0c50849)) (q (w 0xf8c179443f87c6 0xdde062837685e7 0x14fa12ec3e304b9 0xaa429f4455930a) (w 0x1086210853e8553 0x1a3a10bc2170a7d 0x31409c445787c6 0xca606283288273))) (q (q (w 0x14fa22cc8010a7d 0xf8c1b041418282 0x111e062844686c3 0x253a0b3c1670a7d) (w 0xf8c1c2445b87c6 0x9d61f18274870b 0x1ec209fc13f0a7d 0xf8c40f445d87c6)) (q (w 0x16602c853e88c3 0x11a1b1c0c506c5 0xbf429f404787c6 0x3e607c853e85fb) (w 0x1032219c4330a7d 0x314013440d818a 0x9ce0628272804f 0x3da0ffc1ff0a7d))))) (q (q (q (q (w 0x31415540f7818a 0x42e062810a8557 0x432014c0c50051 0x492086c3e3018a) (w 0x17c29f412587c6 0xf7e1f183de80bf 0x14fa0aac1550a7d 0x54429f408b8116)) (q (w 0x119648a853e82a3 0x2aa021c3e30085 0x72c29f40ab87c6 0x2a6054853e8397) (w 0x14fa062c0c501c5 0x70c2ba40e382be 0x237c04088e082bf 0x157c09c859e87c7))) (q (q (w 0xff411a81288273 0x4e413382c304e6 0x4e61f182d509a2 0x102c05184830d71) (w 0x118417c883b0272 0x2b43d186b1051e 0x68405280b30036 0x19bc03d80050006)) (q (w 0x21c1e283cb077e 0x13b41c740ad8cf6 0x1d1446f82350586 0xb3c2a040b3847a) (w 0x6cc1d583fb0166 0x98c08b83a301a6 0x120c0108039018e 0xb6435c883b003a)))) (q (q (q (w 0xba417c834505ee 0xf14001824b00f6 0x761e5808d051e 0x237c13584b903d9) (w 0x464229823d0e8a 0x28c22780d10382 0xa0414684830e86 0x3c0cd83831076)) (q (w 0x2641a381f9040a 0x234205801d05ca 0x19bc0028723052a 0xf141e583c9077e) (w 0x1cc056867b010e 0x342a0400f8092 0xba41a0883b116a 0x1cc00787350e32))) (q (q (w 0x6bc0d980aa801b 0x3418c88b9003e 0xf141df80730cf6 0x22dc45e400d815a) (w 0x22e40ae81b307ea 0xefc33d81810632 0x12403980ad0792 0x25dc0ce400f801a)) (q (w 0xa5200ec1170256 0x98c35c40998e46 0x26439a8341068a 0x7406c8039076a) (w 0xf2c12583bf000a 0x3c05683c50006 0x19ec043800d0092 0x150c0d58536803b))))))) (q (q (q (q (q (q (w 0x193c09489890a82 0x20ec0aa872304e6 0x9ac29b403987c6 0x12dc139864f0252) (w 0xb940fc897f05aa 0x23401c82f902c6 0x3400783e3003a 0xf2c1df866f00e6)) (q (w 0x3633d8087078a 0x16da007c34b123d 0x145200ec59d0102 0x119c16a40398056) (w 0x1cca040c081064e 0x2204cc07f001a 0x62c13940ab801a 0x44c02688c2815b))) (q (q (w 0x264055806d012e 0x1114071404d801a 0x3412684970176 0x6fc15b838b008a) (w 0x26402680df0376 0xf8c08c827c801b 0x11d40b9852e8157 0x2ac08b80a5045e)) (q (w 0x18c4032804507c6 0x7040df812d001a 0x13415b80df0376 0x22d4139400d8132) (w 0x22dc21080ab9076 0x210c1c5866f0146 0xadc31880450382 0x37c0dd800d039e)))) (q (q (q (w 0x6a2006c099009a 0x1f419381c7061e 0x26633d81d0809b 0xe02059c83b08a5) (w 0x12429640bb813e 0x31e260822e8093 0xa3c12940d1904a 0x12b44c381e681b3)) (q (w 0x76c0e080e385a2 0x4ae1d7832f089e 0x1e4c1be85c707c1 0xa5c22f833301ea) (w 0x3d61d7812b01f2 0x14c409883150a75 0x7041dc83bf0a5a 0xebc197844f1252))) (q (q (w 0xefc29640f581ea 0x2840e783f68257 0x4e60e183488263 0x141c272816b0569) (w 0x61c0c4809b08e2 0x247c08080288137 0xef41df856d0a5a 0x9cc0e0844f0646)) (q (w 0x15cc2b7809b08a6 0xebc0758439079e 0x1a14117850109ba 0xa607a81db08c6) (w 0x14b4053811d0805 0x3ac1e78453077e 0x26c0ed822f09ba 0x112c1fd83e7025e))))) (q (q (q (q (w 0x10e41e78029039e 0x140426e83af01d6 0x10744d681db045e 0x70413940298772) (w 0xebc1ea813106e6 0x29c0148538814f 0x4e2014c1db02d2 0x225c04d40a7936e)) (q (w 0x10140c6807d0772 0x10e41e781c30652 0xb4423d84ad01d6 0x76c117850109ba) (w 0xeec07a8029014e 0x38c10b80f88053 0xf8204dc1db0052 0x1504151836d01ee))) (q (q (w 0xfec0ed822f0b9a 0x113c22582c50dce 0xebc04d81c108be 0x117c0b4883b0052) (w 0xebc04d81c10052 0x26e03282a08053 0xb52053c0830715 0xe434f40e3853a)) (q (w 0x3ae03b81248073 0xaba03bc0770851 0x3d61328167086e 0x9fa063c0c7054d) (w 0x3de14c860b0be6 0x3e613f84d90491 0x1b44080c83b0215 0x8f415f8285078e)))) (q (q (q (w 0xa1c1e582bb04ca 0x8f4080411d8c16 0x1b3c210410184ca 0xce408083a503fe) (w 0xd3c14a83bd04b2 0xf2c15e827f01ee 0xb7c1a38093078e 0x24e08e805d05b6)) (q (w 0x9fc1a3831101f1 0x3dc17480c681ef 0x1bfc001804b0032 0x99411e80930a6a) (w 0xf0c08e828f00ca 0x8f41de840c8033 0x12e1e5888504ca 0xd1c15e82a502ce))) (q (q (w 0x6403a805d04ca 0x18cc3c3827e8127 0x24c42383c7042a 0x6403a807100ba) (w 0x2407a88848127 0xa1c132823d081a 0x1c403a80930796 0xcf200cc05d0032)) (q (w 0x45c296405d92ae 0x31e14a808c8127 0x9cc13e82b902b1 0x40a01cc3910072) (w 0x3d60508195002e 0x87207bc3310f21 0x110c1a340f981ea 0x476424814c8203)))))) (q (q (q (q (q (w 0x77401584a504d9 0x16144cc82aa824b 0x4c641d82aa825f 0xfe020803f0595) (w 0x34c0d181b70ae9 0x54c235803f0212 0x5b4186812d00a2 0x84c2dd83dd02e2)) (q (w 0x11d409781310aca 0x704231848b045e 0x34296403f824a 0x22fc00688b28083) (w 0x22cc31883f0801b 0x4261668051917e 0x5ec45988bf041a 0x1c445f862d00a2))) (q (q (w 0x1c4316412580a2 0x4c645f8051025f 0x129405b86170699 0x4d40c981ed10a2) (w 0x46445f823d03c2 0x14f447b85350382 0xf1408b83bf0a82 0x4c408480df008a)) (q (w 0x49408183ed02fa 0x22cc00681d3117e 0x36028807100ca 0x2028c12f117d) (w 0xfac13883e5004a 0x76411a834b123e 0xa4c11e81fb03b6 0x16d44ce821c8003)))) (q (q (q (w 0x22fc00e89b5003e 0x76174800d036a 0x12d434285010001 0x8d421d84cf099a) (w 0x32c2374001847a 0xc941198219041e 0x74033863b0c72 0x7ec03d81b50002)) (q (w 0xd541e286930016 0x8f413288bf010e 0x18dc1ec4001801a 0xa4c0008251097e) (w 0x14dc11e83c500f6 0x80a000c8bf010e 0x22fc0288001028a 0x22ca000c1dd0a5a))) (q (q (w 0x6d429a80010516 0x760f28001801a 0x74004846d117d 0x9645988bf01be) (w 0x1fc2028c36f0535 0x340df81770c62 0x7400088bf004a 0x740fe40259166)) (q (w 0x34012817902ea 0x22d44598001117e 0xb42006c2d50003 0x57c139401d8002) (w 0x405640258002 0xe941f9819e80cf 0x2de0008106815b 0x7a2065c0010209))))) (q (q (q (q (w 0x40b741058002 0x4260008170820f 0xb1a08bc00103cd 0x438f41258002) (w 0x4c600082c8825f 0x8ba015c0010055 0x416941398002 0x556000846282a7)) (q (w 0xc1a0acc00103a9 0x413e41698002 0x5b6000833c82d7 0x10920adc00102b5) (w 0x4229416f8002 0x5ce000844682e3 0xaaa0bac00104e5 0x408541778002))) (q (q (w 0x436000810c8217 0x9120bcc0010421 0x4059417d8002 0x176000805c8167) (w 0x342071c00101c5 0x401c40d18002 0x6000803e8073 0x84c00e849b0211)) (q (w 0x22b201fc5650a5a 0xa1c24040c7818e 0x82c00c8320830f 0x6361a1853c8313) (w 0x14e20c4c2410311 0x66e29d895702b2 0x552042c0850311 0x3620c4c90709be)))) (q (q (q (w 0x3662ea81eb07f6 0x3760fd80dd0019 0x9da0d0c8d30761 0xb9a0aec16502ba) (w 0x7da0b2c2e508c2 0xb5c2db41a38e1e 0x70419183fb088a 0x6ae0c281748353)) (q (w 0x432068c0d10675 0x14da0dac3fb025a 0x71401c41c784a2 0x15642b185650073) (w 0x7460c98328838b 0x74e0c0818502e1 0xffa0eac25b0da9 0x168a0ecc24d0e1e))) (q (q (w 0x4f20edc5ad04a2 0xbec016413d832a 0x7760cb8418832b 0x1e2a0f0c4b10551) (w 0x1cdc36881e5851e 0x7a6177858883cf 0x16042c4899700a2 0x52c15440518b0a)) (q (w 0x13429b414b874a 0x81c2da404d8a86 0x7b6026853a83d7 0x392027c0fd009d) (w 0x37c29640e581fa 0x116022852c81bf 0x14b2089c1130a59 0x3f41e6410f821e))))))))) (q (q (q (q (q (q (q (q (w 0x2e607e80b883fb 0x14b2101c0fd0cb5 0xe2c29642078cde 0x83607e87a88417) (w 0x203a108c8b70a59 0x3f43a0421381fa 0x53e07e814e842b 0xb7210ec0fd0845)) (q (w 0x18c4296422f81fa 0x3b6076852c8467 0xf4a11ec0fd0cd9 0x3f4037424181fa) (w 0x3a607e80e880df 0x222122c0fd0e41 0xe9c296408981fa 0x94607e84328497))) (q (q (w 0x14b2085c0fd0215 0x3f400840438086 0x26604c852c8023 0xfa053c0a70a59) (w 0x774296403f81fa 0x7760f0852c81fb 0x132075c0eb0a59 0x54c31b802b0a2a)) (q (w 0x14ec00e847b0a62 0x7864428066809b 0x5d207bc1f301ed 0x7040c64253910a) (w 0xbfc301840f04b3 0xbe431f40a98152 0x52e424814a84b7 0x3da131c1e10a5d)))) (q (q (q (w 0x61c1c340f783ea 0x15020fac2f906ba 0x99e08581938326 0x9ae298869b0611) (w 0x74601584a503a1 0x9b6004806b07dd 0x1d413c860d0131 0x1d41b380b50856)) (q (w 0x84204cc04b01d6 0x2d6330819f01ce 0x39e02582790131 0x3ae29881d10a81) (w 0xd420e8c04b0a65 0xd32108c57f03d2 0x8440fd81db026a 0x79436a41358456))) (q (q (w 0x7c41a38227035a 0x4e428082f903ce 0xcbc062856a83b7 0x76c25285150646) (w 0x8e42ac809d0452 0x12c0f082f901ce 0x90c136409d81d6 0x83c010803d085a)) (q (w 0x7c411180dd068e 0xcfc179823104ae 0x2ec19789d301ee 0x12c29a823901fa) (w 0xdc41e882548043 0x48c09083590a86 0x221429d816b0696 0x8e40e881fb0042))))) (q (q (q (q (w 0x137c29a853104c6 0xac28a81550d0a 0x8629c80eb013a 0x43c01d81a901f5) (w 0x7c439e810102b2 0x8e407780a50bd6 0x97421881f90442 0xb94182842700c2)) (q (w 0x28c1b58719073e 0x26403a8007027a 0x12c015851505f2 0x17840d3403b81fa) (w 0x14dc0e1807d0652 0x14c401584a500c3 0x26403281c68133 0x98c01d853503a2))) (q (q (w 0x84075800d098a 0x22a010c53d0a72 0xb0422a403b865e 0x14ec01c85428133) (w 0x57405a40398a62 0x268435281d9082e 0x784297824d00ea 0xbbc06c409d8096)) (q (w 0x74428584c50a82 0x2d61a7802b001a 0x8404e82390a6a 0x52a04ec53d0a72) (w 0x7142b583a5065e 0xe205dc41d03c2 0x81c11c841d0076 0x8e410380bb0a7a)))) (q (q (q (w 0x18201cc021013a 0x14c400e84ad00ea 0x69a01dc2630072 0x2d4096864d136e) (w 0xd3c01d8535082a 0xe401082390a62 0x7423d81ec8077 0x34268802b0a2a)) (q (w 0x27606080ac80c3 0xec19a8465028e 0x8e4298834f00c2 0xee13180390042) (w 0xb0c0d380d500ad 0x8d403e80270322 0x16ec2d882f5017a 0x942ba85850b3e))) (q (q (w 0x12b40f0803b02be 0x8e400684d1003a 0x9601080390096 0x22c04c841b018d) (w 0x8e41a781dd0582 0xe40108239009a 0x86012804b04c6 0x594215801b06cd)) (q (w 0x6e025807500de 0x9ac4dc826b0041 0xcbc1be83928043 0xa6437388e703be) (w 0x9617c80210096 0x70c19485e10349 0xac252853b01ae 0x14c4013c01d08f6)))))) (q (q (q (q (q (w 0xee09580208073 0x13600684c501a1 0x10d410a8161029d 0x1c6202bc021031e) (w 0x98c0758075004a 0x9c174809a804b 0x14cc298805703f6 0x22140ba81850a72)) (q (w 0x841dc80250a6a 0x3ac00684c504c6 0xe2012c04b0076 0x14d4174804d00ca) (w 0x841dc82630036 0x6e01d804b004a 0x6c02b818504a5 0xeec075803b04c6))) (q (q (w 0x35c029401b8042 0x14ec05e811b08f6 0x14c40ba816b003a 0xec1dc81e1110a) (w 0x195a00dc01b0042 0x210c0df820b07be 0x4ec00d40218036 0x9e4bd801a804b)) (q (w 0x6a01cc1cd0035 0x21c00d403b84f6 0x136041801a8097 0x6a029c1b30035) (w 0x1fc00d4057835e 0x1f60db801a80c3 0x6a03fc1bb0035 0x6e400d4083837a)))) (q (q (q (w 0x22e0df801a810f 0x6a04dc1450035 0x52400d40ad81be 0x2ee0a1801a816b) (w 0x6a05ec0db0035 0x6c400d40c1839e 0x346316801a818b 0x6a06ac30b0035)) (q (w 0x1f7c00d40d78632 0x36e1ad801a81b3 0x6a06fc3790035 0xdec00d40e7904e) (w 0x3be105801a81d7 0x6a07bc20d0035 0x135c00d40fb8fca 0x5e00b801a81fb))) (q (q (w 0x6a080c3d70035 0xfb400d411b87d2 0x48e200801a8243 0x6a09dc7c90035) (w 0x87400d413d8736 0x516117801a8287 0x6a0a3c2330035 0x25e400d40ed81da)) (q (w 0x52e11e801a8293 0x6a0a7c19d0035 0x107c00d41598766 0x3a6074801a82bb) (w 0x6a0afc1e30035 0x116400d4161848a 0x226044801a831f 0x6a0a0c1410035))))) (q (q (q (q (w 0x120c00d419d86c2 0x69e239801a834b 0x6a0b3c1670035 0xd400d41038206) (w 0x16e02d801a806b 0x6a09fc13f0035 0x1c9400d41a988ba 0x16602c801a835f)) (q (w 0x6a0d8c2fd0035 0x94400d401f803e 0x5460a8801a8367 0x6a019c0330035) (w 0x8c00d40438086 0x446088801a8047 0x6a0dbc7490035 0x189c00d40118022))) (q (q (w 0x106020801a8373 0x6a053c0a70035 0x1fc400d40f581ea 0x3e607c801a8377) (w 0x6a0dec6250035 0xc4c207401b876e 0x30400d41bf80ae 0x70e0e0816a8183)) (q (w 0x156a0e2c45711b5 0x3e2b0855f001e 0x39e07381c500f9 0x2562bf80950b3d) (w 0x7160388049012d 0x71e195829f0639 0x73622481d5063d 0x158a0e7c32f0256)))) (q (q (q (w 0x6fc154400f801e 0x6d446d41bf874a 0x6fc0e741b5810e 0x6fe1038239052e) (w 0x221a0e7c8110e75 0x8432b843f0226 0x29c02580410752 0x70405540218472)) (q (w 0x14d402181b5014f 0x2ae01080410472 0x20ec055812f0a85 0x7aa055c01d095a) (w 0xa041378269046a 0x10ec191834700a2 0x2ac03d845102de 0x134426284b70a6a))) (q (q (w 0x254015850b001a 0x8e40aa84df0752 0x142055c0410042 0x2ac174852f0812) (w 0x142c26f80950526 0x340158155098a 0x8411c83a90a6a 0x36a010c12b0082)) (q (w 0x146197822d014e 0x14d411280690719 0x38204ac02b0a16 0xa9c0f4817503f6) (w 0xc5c147809501c6 0x71c00684c500a2 0xea411c883b069e 0x10429a80210096))))))) (q (q (q (q (q (q (w 0xe342b240518256 0x21c0e08116814f 0x2540538107025a 0x12b424d850b1076) (w 0x4ac020801d0056 0x41c0968414812b 0x7424d853500d2 0xac285883b014e)) (q (w 0xd3c02880210082 0x4ac04a80610472 0x21c0e080668043 0x195c21f852f00c6) (w 0x3b2028c04101de 0xa9c174870d10f2 0xac402481bd00ca 0x14d432b803b051e))) (q (q (w 0x22340a340638082 0x18c0a440958082 0x8402880eb037e 0x342628095069e) (w 0x3a028c2390752 0x21c06981c100ce 0x18e0aa86850116 0x18c053c12d0229)) (q (w 0x8e402881390a02 0x18e02085350752 0x25c297818b02f9 0x1054096803b0092) (w 0x1441a78063012a 0x52201dc0410472 0x3ac04c803b016a 0xd3c028804100c6)))) (q (q (q (w 0xee09580210472 0x5a2028c12900cd 0x15fc2c1834b0526 0xbac0f740638b02) (w 0x1024127823705da 0x14dc149816f0876 0xfec086813300c6 0x3140dc88db0016)) (q (w 0x134422884c500c2 0xea4025807b001a 0x10429a803b0472 0x46412540638086) (w 0xe408280a30012 0x7425680e70382 0x184026804300c6 0xff2021c03b0472))) (q (q (w 0x18e0b7843b046a 0x2562d2818b025d 0x34268805100c6 0x10a051c01d095a) (w 0x14d422880a30256 0xea400684d100f6 0x10411c803b0096 0x19e32780668087)) (q (w 0x25403380810a85 0x26400e84ad00a2 0xd3c1d480430256 0xec03d804b0042) (w 0x15aa028c0410472 0x157c2b1855b0102 0x10c095809900a2 0xec03d804b0752))))) (q (q (q (q (w 0x8e41a780210082 0xee14180088043 0x15f2020c0c30205 0x9840ad82190f0a) (w 0x13441918603047e 0x15c1fc4043801a 0x43c07d4051804a 0x2b416681b9012e)) (q (w 0x22c02bc021038a 0x5ac0e0807e80cf 0x1140bd80930232 0x15c03381bb028e) (w 0x245a022c021038a 0x134030803b00a6 0x74a029c021008a 0x1c402480930232))) (q (q (w 0x18401d805301a2 0x26e40108045009a 0x55424580ca8043 0x250c2e1403b807a) (w 0x2c408140458b4a 0x5c0c04049832e 0x6440e48116802f 0xe601c841280a7)) (q (w 0x11c3018675022d 0x5c171825f030a 0x5e00f86b90856 0x84c05c809f08b5) (w 0x6ec0a540478206 0xfe202bc021010a 0x9600f8161004a 0x19e0a68259010d)))) (q (q (q (w 0x84027875f012d 0x1c07b80050103 0xea033c02100ce 0xee03f805b01a6) (w 0x39202dc03900cd 0x52c0d4814d0142 0x84040814a80cf 0x5ac0e0803a810b)) (q (w 0x21e0c583628077 0x26c400483c70289 0xfa049c02100ea 0x19441d83c702ee) (w 0x1a6c05940959362 0xca050c0210133 0x13c04b407780ee 0x1b6003806d009f))) (q (q (w 0x20a051c0750855 0x7e40cd40ab9216 0x1fa056c021078e 0x4f421f40b581ca) (w 0xbc0d440898112 0xee434d40b980ce 0x841e080c380ba 0x20404580c581a6)) (q (w 0x70c0d34081833a 0x841dc869b0012 0x1c035804e8197 0x8404080cb009f) (w 0x3fc47340818786 0x7cc1a9837d0406 0xbe402d844104b6 0x255c084405b8042)))))) (q (q (q (q (q (w 0x1a6c1dd800f0197 0x54c24d84e90166 0x86c02d883b003a 0x34c05e803700ca) (w 0x2405c81a9012e 0x1cf2007c0210102 0xbe41c98305090e 0x14bc256808680b7)) (q (w 0x2f601080b3803a 0x61406dc15702e9 0x1cdc144839501c3 0x2f41dd802d03be) (w 0x36a016c00f05f2 0x3e007802d1076 0x36a016c0870a5d 0x2e404b40bd92fe))) (q (q (w 0x84040800f00f2 0x3c0038084801f 0xeec0c6400f8102 0x86c03f80a30382) (w 0x1b40048031005e 0xd94178406d8bd6 0x654066405b80b6 0x1c64172805b0712)) (q (w 0x36a02dc07505f2 0x1b402d807f8326 0x2fc373835680b7 0x40c064863f06fe) (w 0x84024819703fa 0x9612c80248093 0xaec1a383db0891 0x8b419782f30606)))) (q (q (q (w 0xbc053808a80db 0x14d409a8065012e 0x9421e83bb00da 0x3409c84c50a02) (w 0xbe010815f0092 0x34c04b80350105 0x29405b816d007a 0x12340e081850206)) (q (w 0x1a6c00e818d02e2 0xeec07080468093 0x1fc01080478092 0x3c02d8009005e) (w 0x3c02780210102 0x2b4170400f8042 0x3c00c808105f2 0x641de80948033))) (q (q (w 0x3c01080091362 0x1e44d880088033 0xea00cc00f0032 0x3c01083bd0d36) (w 0x34c0b640198032 0x40c34d808b014a 0x26c40cb83bd006a 0x84074800902be)) (q (w 0xfe2017c021008e 0x57c04f83bd04b2 0x8400f80e90012 0x2040078019005e) (w 0x4940228534806b 0xef400684c50d36 0x15c00489b100ca 0x64049802f006a))))) (q (q (q (q (w 0xd60108081001e 0x19840cf80e50155 0x3ec0bf82410162 0x1c05d88b100d6) (w 0x3c00c802f006a 0x6a2003c0210102 0x19c0038005018a 0x1c00280030042)) (q (w 0x40c00f80e0801f 0x1c404b801301f2 0x7434d83768033 0x1c404b803d0772) (w 0xbe0108007001e 0x9d4330884f0169 0x440b2894d0306 0x4c00a80050006))) (q (q (w 0x452002c071012e 0x3dc012812d0776 0x14d403f81390a02 0x6401780050112) (w 0x3c0388137012e 0xe01080070006 0xd04415400581a2 0x7040c2814f01b2)) (q (w 0x30c069818d0216 0x7c07c40078782 0x5fa003c3b9000e 0x36c0c2800f8082) (w 0x23c00380bd0772 0xc00280210782 0x841dc8266800f 0x10c29b4007800e)))) (q (q (q (w 0x1afc02e844f0f96 0x1f40d280d301e6 0x5340c681c102c2 0x1a6c06880390016) (w 0xc025806100f6 0x1102008c021000e 0x1cc17c82e5040a 0x62c03480ca8027)) (q (w 0x24009853508a2 0x7424d80110776 0x184003837509a2 0xc03d804d0096) (w 0x342008c0bd0042 0x44001801f01f2 0x1344d4800e8027 0x1c4070800300c2))) (q (q (w 0x163a007c00301a2 0x166a00ac5910312 0x54031859d0312 0x294096836d070a) (w 0x40c0ae817f08b6 0x36c2688501030a 0x3d403883750272 0x141dd804b00f6)) (q (w 0xc0088013001e 0x472007c021000e 0x23a401481610646 0x14cc29b852f0382) (w 0x134404c81750a76 0x18403d883b06ea 0x3c01080070096 0x1440c140118006)))))))) (q (q (q (q (q (q (w 0x10c0bc4013803e 0x12c03d85410a6e 0x12b400b85350006 0x4c1dd843d003a) (w 0x2c038801b015e 0x4400f80e5000a 0x1c0258061009a 0x1fc001800f0042)) (q (w 0x8040fb400b801e 0x53c0d288af0492 0x12c026802102c2 0xc030814d0016) (w 0x344048818704b2 0xc010800b078e 0x2a003c0070072 0xcc004400f877a))) (q (q (w 0xf1c0fa800f000e 0xc0258061009a 0x12003c0a10016 0x12c007800700ee) (w 0x342002c00b0006 0x1401080b3024e 0x2c1de80030016 0x2403b8098800b)) (q (w 0x184025804d0042 0xef4002800b0006 0xab404140038016 0x112c01381230732) (w 0x7fc02f813b0332 0x1610482970822 0x69406b85190285 0x1cf435c82db0342)))) (q (q (q (w 0xcdc06386e70396 0x234c0a080d5043e 0x26c01080590776 0x3f433340078006) (w 0x2e025824d080e 0x85c3e886bf00bd 0x8b2007c003052e 0x4fa008c04b049a)) (q (w 0x4e001804b059a 0xac409880650345 0x11340b083ad025a 0x84014831b089e) (w 0x32c01040158006 0x183c29780690316 0x14d4002802d094a 0x12c1cb800b0d7e))) (q (q (w 0xc1dc83c10042 0x34c4ab832c800b 0x5641d189090742 0x11dc06782910566) (w 0x12ac0e781ad0ba2 0x47c39e8163094a 0xbe429e808d0ec6 0xc01083b90782)) (q (w 0x89401f4005800a 0x1429a818b02ee 0x14bc01083b90782 0x841e08000800b) (w 0x732000c0050772 0x2cc0018297065e 0x1602580210002 0x14005c00f0179))))) (q (q (q (q (w 0x6f2007c0a1000b 0x7c4123888d0062 0xcbc10d88e70602 0xc02581c70022) (w 0x1441d800f01b6 0x2a40fe40058002 0x21a007c0030042 0x4007802b094a)) (q (w 0x2e005852f0042 0x70400a400f8142 0x1404681750a5e 0xeec1a7800b1076) (w 0x46000800f0006 0x58409680690261 0x11aa00ac0210052 0x3740b9832300aa))) (q (q (w 0x158411a817900a6 0x156c2b185690abe 0x129426881c1002a 0xac006817102ea) (w 0x8400080110a6a 0x3c1dd883b000a 0x2c41d80db0016 0x1744069832c8003)) (q (w 0x29405784a50036 0x14f400480d70bca 0x8403a842f00de 0xc088809b02b2) (w 0x1dc404e40058782 0x52c06b817f00c2 0x26c010802300ea 0x482005c0030002)))) (q (q (q (w 0xc7a006c3690356 0x6dc0d780370dc2 0x54406f804b0026 0xeec005834f0202) (w 0xc000809b0772 0x8ec21687a2801f 0x243b881b10202 0x52c06b817f00c2)) (q (w 0x26c010802300ea 0x2bc06040118006 0x1c41ce80d70236 0x14009800902a2) (w 0xc02c809b02b2 0x6dc01b821a800b 0xc04d804b0026 0x2400681508013))) (q (q (w 0x2c0fe81b30382 0xc000801f000a 0x61408540058042 0x26c0ac82cd02fe) (w 0x25ca004c0030042 0x1a6c0eb835f014a 0x6bc06980f10382 0x84001809b036e)) (q (w 0xc12c818e8017 0x1dc406b400d8042 0x340268061059a 0x24008800b02a2) (w 0x160008003000a 0x5040a8804b0291 0x26c003800f11a6 0x600280030002)))))) (w 0x59c297818b0215 0x4010800304ca 0x1077a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h79 h80 h95 h112 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3895 u8 8) u72 72) u76 76)
  have u14 := (R (R (R Z3896 u8 8) u72 72) u78 78)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2538205 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1779,(R Z2989 u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z657 79),Z2011,Z3488,(R u79 Z657 79)⟩,⟨Z1132,(R Z2273 u76 76),Z3837,Z1132⟩,⟨(R (R Z1392 u95 95) u123 123),Z2693,Z4108,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z1826 98),(R Z3092 u59 59),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z910 82),Z2097,Z3595,(R u82 Z910 82)⟩,⟨(R u32 Z1197 32),(R (R Z2328 u111 111) u125 125),Z3881,(R u32 Z1197 32)⟩,⟨Z1447,(R Z2751 u125 125),Z4130,Z1447⟩⟩,⟨⟨Z319,Z1893,(R Z3201 u61 61),Z319⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3719,(R u82 Z998 82)⟩,⟨Z1268,(R u112 (R u80 Z2474 80) 112),(R (R Z3916 u8 8) u72 72),Z1268⟩,⟨Z1500,(R u127 (R u119 Z2843 119) 127),Z4166,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),(R u63 Z3269 63),(R u65 Z450 65)⟩,⟨Z1069,(R (R Z2217 u111 111) u123 123),Z3791,Z1069⟩,⟨(R u82 Z1323 82),(R u119 Z2621 119),Z4044,(R u82 Z1323 82)⟩,⟨(R u63 Z1571 63),(R Z2911 u128 128),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1789,Z2994,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z663,(R u112 Z2051 112),Z3536,Z663⟩,⟨(R Z1155 u55 55),(R Z2299 u61 61),Z3849,(R Z1155 u55 55)⟩,⟨(R u32 Z1399 32),Z2710,Z4112,(R u32 Z1399 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),Z3111,(R u1 Z211 1)⟩,⟨(R Z941 u17 17),Z2109,Z3616,(R Z941 u17 17)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u14 Z2348 14),Z3885,(R (R Z1233 u72 72) u96 96)⟩,⟨(R Z1471 u61 61),Z2787,Z4154,(R Z1471 u61 61)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1903 u97 97),(R (R Z3224 u125 125) u128 128),(R u79 Z343 79)⟩,⟨(R u82 Z1009 82),Z2171,Z3733,(R u82 Z1009 82)⟩,⟨Z1280,Z2488,Z4023,Z1280⟩,⟨(R u32 (R u14 Z1512 14) 32),(R u127 (R u119 Z2850 119) 127),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u12 Z522 12),Z1971,Z3318,(R u12 Z522 12)⟩,⟨(R Z1075 u81 81),Z2223,Z3803,(R Z1075 u81 81)⟩,⟨Z1341,(R u119 Z2633 119),Z4048,Z1341⟩,⟨(R u32 (R Z1630 u16 16) 32),(R (R Z2935 u59 59) u61 61),(R u32 (R Z1630 u16 16) 32),(R u32 (R Z1630 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1794 u97 97),Z3003,(R u65 Z125 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2070,Z3559,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u119 Z1168 119),Z2307,Z3864,(R u119 Z1168 119)⟩,⟨(R u32 Z1407 32),(R (R Z2726 u55 55) u61 61),Z4119,(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1852,(R (R Z3118 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z952,(R Z2115 u97 97),Z3632,Z952⟩,⟨Z1248,Z2361,(R (R Z3902 u8 8) u72 72),Z1248⟩,⟨Z1481,Z2799,Z4158,Z1481⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1916 34),(R Z3229 u128 128),(R u1 Z420 1)⟩,⟨Z1021,(R Z2193 u59 59),Z3739,Z1021⟩,⟨(R u18 Z1290 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4030,(R u18 Z1290 18)⟩,⟨(R (R Z1547 u78 78) u96 96),Z2872,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z555 79),(R Z1984 u55 55),Z3328,(R u79 Z555 79)⟩,⟨(R u82 Z1107 82),(R u12 Z2239 12),Z3826,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),Z2653,Z4059,(R Z1366 u59 59)⟩,⟨(R u98 Z1735 98),Z2958,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1799,(R Z3016 u114 114),(R u65 Z129 65)⟩,⟨(R u18 Z891 18),Z2091,Z3575,(R u18 Z891 18)⟩,⟨Z1182,(R (R Z2323 u111 111) u125 125),Z3875,Z1182⟩,⟨(R (R Z1441 u76 76) u96 96),Z2733,Z4123,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1880,Z3177,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R Z966 u81 81),(R u34 Z2134 34),Z3688,(R Z966 u81 81)⟩,⟨(R Z1260 u17 17),(R Z2380 u78 78),(R (R Z3912 u8 8) u72 72),(R Z1260 u17 17)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2834 119) 127),Z4162,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u65 Z443 65)⟩,⟨Z1051,Z2198,Z3765,Z1051⟩,⟨(R u18 Z1303 18),(R (R Z2615 u55 55) u59 59),Z4034,(R u18 Z1303 18)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z2884 u55 55),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R Z562 u76 76),Z1997,Z3337,(R Z562 u76 76)⟩,⟨(R u82 Z1120 82),(R u112 Z2255 112),Z3830,(R u82 Z1120 82)⟩,⟨Z1375,Z2681,Z4063,Z1375⟩,⟨Z1746,(R (R Z2964 u123 123) u125 125),Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1780,(R Z2990 u50 50),(R u65 Z24 65)⟩,⟨(R u79 Z658 79),(R u112 Z2039 112),Z3493,(R u79 Z658 79)⟩,⟨(R Z1151 u55 55),Z2276,Z3840,(R Z1151 u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2694 u114 114),Z4109,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1827 98),(R Z3093 u59 59),(R u1 Z205 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,Z3596,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1200 32),Z2329,Z3882,(R u32 Z1200 32)⟩,⟨Z1452,Z2753,Z4131,Z1452⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z1898,Z3220,(R (R Z322 u8 8) u15 15)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3721,(R u82 Z1000 82)⟩,⟨Z1273,(R u112 (R u80 Z2476 80) 112),(R (R Z3917 u8 8) u72 72),Z1273⟩,⟨(R u32 (R u14 Z1503 14) 32),(R u127 (R u119 Z2846 119) 127),Z4167,(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u65 Z452 65),Z1955,(R u63 (R u32 Z3271 32) 63),(R u65 Z452 65)⟩,⟨(R Z1070 u81 81),(R (R Z2219 u111 111) u123 123),Z3793,(R Z1070 u81 81)⟩,⟨(R u82 Z1325 82),Z2623,Z4045,(R u82 Z1325 82)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z2912,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩⟩⟩,⟨⟨⟨Z88,Z1790,Z2995,Z88⟩,⟨Z664,(R u112 Z2054 112),Z3540,Z664⟩,⟨(R u119 Z1162 119),(R Z2300 u61 61),Z3858,(R u119 Z1162 119)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R (R Z2721 u55 55) u61 61),Z4113,(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1838 98),Z3112,(R u65 Z221 65)⟩,⟨Z948,(R Z2111 u97 97),Z3617,Z948⟩,⟨(R (R Z1234 u72 72) u96 96),(R u112 Z2356 112),Z3886,(R (R Z1234 u72 72) u96 96)⟩,⟨(R Z1473 u61 61),Z2788,Z4155,(R Z1473 u61 61)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1904 u97 97),(R (R Z3225 u125 125) u128 128),(R u79 Z344 79)⟩,⟨(R u82 Z1010 82),Z2177,Z3735,(R u82 Z1010 82)⟩,⟨(R Z1282 u81 81),Z2499,Z4024,(R Z1282 u81 81)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R u127 (R u119 Z2852 119) 127),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨(R u79 Z550 79),(R Z1979 u55 55),Z3323,(R u79 Z550 79)⟩,⟨Z1076,(R u12 Z2227 12),Z3805,Z1076⟩,⟨Z1343,(R Z2644 u123 123),Z4049,Z1343⟩,⟨(R u32 (R Z1631 u16 16) 32),(R (R Z2938 u59 59) u61 61),(R u32 (R Z1631 u16 16) 32),(R u32 (R Z1631 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1795 u97 97),Z3004,(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2076,Z3560,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u119 Z1171 119),Z2309,Z3866,(R u119 Z1171 119)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R u119 Z2727 119),Z4120,(R u32 (R u12 Z1413 12) 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1854,(R (R Z3119 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z960,(R Z2116 u97 97),Z3641,Z960⟩,⟨Z1251,Z2363,(R (R Z3906 u8 8) u72 72),Z1251⟩,⟨Z1490,(R Z2800 u114 114),Z4159,Z1490⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1917 34),(R u63 Z3235 63),(R u1 Z423 1)⟩,⟨Z1023,(R Z2194 u59 59),Z3741,Z1023⟩,⟨(R u18 Z1293 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4031,(R u18 Z1293 18)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z2880 u55 55),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z556 79),Z1985,Z3331,(R u79 Z556 79)⟩,⟨(R u82 Z1109 82),(R u112 Z2250 112),Z3827,(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),Z2664,Z4060,(R Z1367 u59 59)⟩,⟨(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1800 34),(R Z3017 u114 114),(R u65 Z130 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2093,Z3579,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),(R Z2324 u111 111),Z3876,(R u32 Z1184 32)⟩,⟨(R (R Z1443 u76 76) u96 96),(R u119 Z2738 119),Z4127,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1886,(R Z3198 u61 61),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R Z967 u81 81),(R u98 Z2145 98),Z3697,(R Z967 u81 81)⟩,⟨Z1262,(R u63 Z2394 63),(R (R Z3913 u8 8) u72 72),Z1262⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2837 119) 127),Z4163,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),(R u63 Z3265 63),(R u65 Z446 65)⟩,⟨Z1057,Z2200,Z3784,Z1057⟩,⟨(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z4038,(R u18 Z1306 18)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u119 Z2888 119),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨Z618,(R u119 Z2000 119),Z3339,Z618⟩,⟨Z1126,Z2257,Z3832,Z1126⟩,⟨Z1381,Z2682,Z4064,Z1381⟩,⟨Z1763,Z2965,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1781,(R Z2991 u50 50),(R u65 Z25 65)⟩,⟨(R u79 Z659 79),(R u112 Z2042 112),Z3496,(R u79 Z659 79)⟩,⟨(R Z1153 u55 55),Z2278,Z3841,(R Z1153 u55 55)⟩,⟨Z1394,(R Z2696 u114 114),Z4110,Z1394⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1828 98),(R Z3094 u59 59),(R u1 Z206 1)⟩,⟨Z917,Z2103,Z3614,Z917⟩,⟨(R (R Z1229 u72 72) u96 96),(R u14 Z2336 14),Z3883,(R (R Z1229 u72 72) u96 96)⟩,⟨(R Z1469 u61 61),Z2755,Z4132,(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1900 u97 97),Z3222,(R u79 Z340 79)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3722,(R u82 Z1007 82)⟩,⟨Z1274,(R u112 (R u80 Z2479 80) 112),Z4017,Z1274⟩,⟨(R u32 Z1504 32),(R u127 (R u119 Z2847 119) 127),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z512,Z1958,(R u63 (R u32 Z3273 32) 63),Z512⟩,⟨(R Z1072 u81 81),(R (R Z2221 u111 111) u123 123),Z3800,(R Z1072 u81 81)⟩,⟨(R u82 Z1329 82),(R u119 Z2626 119),Z4046,(R u82 Z1329 82)⟩,⟨(R u32 Z1628 32),(R (R Z2933 u59 59) u61 61),(R u32 Z1628 32),(R u32 Z1628 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1792,Z2997,(R u1 Z100 1)⟩,⟨(R Z669 u78 78),(R Z2060 u72 72),Z3543,(R Z669 u78 78)⟩,⟨(R u119 Z1165 119),(R Z2301 u61 61),Z3860,(R u119 Z1165 119)⟩,⟨(R u32 Z1401 32),(R (R Z2722 u55 55) u61 61),Z4114,(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1839 98),Z3113,(R u65 Z225 65)⟩,⟨Z949,(R Z2112 u97 97),Z3619,Z949⟩,⟨Z1235,(R u112 Z2357 112),(R (R Z3900 u8 8) u72 72),Z1235⟩,⟨Z1478,Z2793,Z4156,Z1478⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),(R u79 Z346 79)⟩,⟨(R u82 Z1011 82),Z2183,Z3737,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4028,(R Z1285 u81 81)⟩,⟨Z1533,(R u119 Z2855 119),Z1533,Z1533⟩⟩,⟨⟨(R u79 Z551 79),(R Z1982 u55 55),Z3324,(R u79 Z551 79)⟩,⟨(R u18 Z1087 18),(R u12 Z2232 12),Z3806,(R u18 Z1087 18)⟩,⟨(R Z1363 u59 59),Z2647,Z4053,(R Z1363 u59 59)⟩,⟨(R u32 (R Z1632 u16 16) 32),Z2946,(R u32 (R Z1632 u16 16) 32),(R u32 (R Z1632 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1796 u97 97),(R Z3013 u114 114),(R u65 Z127 65)⟩,⟨(R u79 Z761 79),Z2083,Z3572,(R u79 Z761 79)⟩,⟨(R u119 Z1174 119),Z2311,Z3873,(R u119 Z1174 119)⟩,⟨Z1424,(R u119 Z2729 119),Z4121,Z1424⟩⟩,⟨⟨(R u65 Z238 65),Z1866,(R (R Z3120 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z961,(R u34 Z2125 34),Z3684,Z961⟩,⟨(R Z1256 u17 17),(R u112 Z2367 112),(R (R Z3907 u8 8) u72 72),(R Z1256 u17 17)⟩,⟨(R Z1494 u95 95),(R Z2801 u114 114),Z4160,(R Z1494 u95 95)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1922 34),(R u63 Z3236 63),(R u1 Z424 1)⟩,⟨Z1032,(R Z2195 u59 59),Z3756,Z1032⟩,⟨(R u18 Z1297 18),Z2594,Z4032,(R u18 Z1297 18)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z2881 u55 55),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z557 79),(R u119 Z1987 119),Z3333,(R u79 Z557 79)⟩,⟨(R u82 Z1113 82),Z2252,Z3828,(R u82 Z1113 82)⟩,⟨Z1369,(R Z2673 u50 50),Z4061,Z1369⟩,⟨(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z139,(R u34 Z1802 34),Z3071,Z139⟩,⟨(R u82 Z906 82),Z2094,Z3589,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R (R Z2325 u111 111) u125 125),Z3879,(R u32 Z1187 32)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u119 Z2739 119),Z4128,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z300,Z1887,(R Z3199 u61 61),Z300⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3716,(R u18 Z981 18)⟩,⟨Z1264,(R u63 Z2396 63),(R (R Z3914 u8 8) u72 72),Z1264⟩,⟨(R Z1498 u125 125),(R u127 (R u119 Z2840 119) 127),Z4164,(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),(R u63 Z3266 63),(R u65 Z447 65)⟩,⟨Z1058,Z2205,Z3787,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z4039,(R u82 Z1316 82)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R u119 Z2891 119),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u14 Z628 14),(R u119 Z2003 119),Z3341,(R u14 Z628 14)⟩,⟨Z1129,(R u112 Z2261 112),Z3833,Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),Z2690,Z4103,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1765,Z2966,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1782,Z2992,(R u65 Z28 65)⟩,⟨(R u79 Z660 79),(R u112 Z2045 112),Z3505,(R u79 Z660 79)⟩,⟨(R Z1154 u55 55),(R Z2297 u61 61),Z3847,(R Z1154 u55 55)⟩,⟨(R u32 Z1395 32),(R Z2699 u114 114),Z4111,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1836 98),(R Z3096 u59 59),(R u1 Z207 1)⟩,⟨Z935,Z2106,Z3615,Z935⟩,⟨(R (R Z1232 u72 72) u96 96),(R u14 Z2339 14),Z3884,(R (R Z1232 u72 72) u96 96)⟩,⟨(R Z1470 u61 61),Z2767,Z4153,(R Z1470 u61 61)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1901 u97 97),Z3223,(R u79 Z341 79)⟩,⟨(R u82 Z1008 82),Z2170,Z3724,(R u82 Z1008 82)⟩,⟨Z1277,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4018,Z1277⟩,⟨(R u14 Z1510 14),(R u127 (R u119 Z2849 119) 127),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u12 Z516 12),Z1962,Z3317,(R u12 Z516 12)⟩,⟨(R Z1074 u81 81),(R (R Z2222 u111 111) u123 123),Z3801,(R Z1074 u81 81)⟩,⟨(R u82 Z1332 82),(R u119 Z2632 119),Z4047,(R u82 Z1332 82)⟩,⟨(R u32 (R Z1629 u16 16) 32),(R (R Z2934 u59 59) u61 61),(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1793 u97 97),Z2998,(R u65 Z118 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2064,Z3553,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1167,(R Z2302 u61 61),Z3861,Z1167⟩,⟨(R u12 Z1404 12),(R (R Z2724 u55 55) u61 61),Z4118,(R u12 Z1404 12)⟩⟩,⟨⟨(R u65 Z232 65),Z1850,Z3117,(R u65 Z232 65)⟩,⟨Z951,(R Z2114 u97 97),Z3620,Z951⟩,⟨Z1239,(R u112 Z2358 112),(R (R Z3901 u8 8) u72 72),Z1239⟩,⟨Z1479,Z2794,Z4157,Z1479⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1910 34),(R (R Z3227 u125 125) u128 128),(R Z349 u72 72)⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3738,(R u82 Z1012 82)⟩,⟨(R Z1286 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4029,(R Z1286 u81 81)⟩,⟨Z1535,Z2859,Z1535,Z1535⟩⟩,⟨⟨Z554,(R Z1983 u55 55),Z3325,Z554⟩,⟨(R u82 Z1103 82),(R u12 Z2233 12),Z3823,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),Z2652,Z4055,(R Z1364 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2948,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1798 u97 97),(R Z3015 u114 114),(R u65 Z128 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2086 u33 33),Z3574,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2320,Z3874,(R Z1176 u95 95)⟩,⟨Z1429,(R u119 Z2730 119),Z4122,Z1429⟩⟩,⟨⟨(R u65 Z239 65),Z1867,(R (R Z3122 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z963,(R u34 Z2131 34),Z3686,Z963⟩,⟨(R Z1259 u17 17),(R u112 Z2369 112),(R (R Z3908 u8 8) u72 72),(R Z1259 u17 17)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2802 u114 114),Z4161,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),(R u63 Z3246 63),(R u1 Z426 1)⟩,⟨Z1038,(R Z2196 u59 59),Z3763,Z1038⟩,⟨(R u18 Z1299 18),Z2598,Z4033,(R u18 Z1299 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z2883 u55 55),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z558,(R u119 Z1990 119),Z3335,Z558⟩,⟨(R u82 Z1115 82),(R u112 Z2254 112),Z3829,(R u82 Z1115 82)⟩,⟨Z1370,Z2678,Z4062,Z1370⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2961 u123 123) u125 125),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1810 34),Z3085,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z907 82),Z2096,Z3593,(R u82 Z907 82)⟩,⟨(R u32 Z1191 32),(R (R Z2326 u111 111) u125 125),Z3880,(R u32 Z1191 32)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u119 Z2742 119),Z4129,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z316,Z1892,(R Z3200 u61 61),Z316⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3718,(R u82 Z997 82)⟩,⟨Z1265,(R u63 Z2399 63),(R (R Z3915 u8 8) u72 72),Z1265⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2841 119) 127),Z4165,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1943 98),(R u63 (R u32 Z3268 32) 63),(R u65 Z449 65)⟩,⟨Z1063,Z2211,Z3789,Z1063⟩,⟨(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z4040,(R u82 Z1319 82)⟩,⟨(R u63 Z1568 63),Z2897,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z2006 u111 111),Z3382,(R u79 Z656 79)⟩,⟨Z1130,(R u112 Z2266 112),Z3835,Z1130⟩,⟨(R (R Z1390 u95 95) u123 123),Z2691,Z4104,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1777,Z2972,Z1777,Z1777⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
