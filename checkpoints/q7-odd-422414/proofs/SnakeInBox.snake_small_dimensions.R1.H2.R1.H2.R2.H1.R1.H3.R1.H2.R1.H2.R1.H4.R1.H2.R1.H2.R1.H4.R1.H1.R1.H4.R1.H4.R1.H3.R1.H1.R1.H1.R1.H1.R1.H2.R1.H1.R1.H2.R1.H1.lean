import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4722659250934311747632) (lf 1941613) (lf 102266258800686)) (node (lf 12684861589) (lf 7315497035) (lf 133605898215603) (lf 136353804124246)) (node (lf 15906218125) (lf 4353854988144777773126) (lf 4722929499901061333084) (lf 15906218125)) (node (lf 12349489318) (lf 6376054863) (lf 85771570872336) (lf 12349489318))) (node (node (lf 900812294115631238) (lf 1859779) (lf 7449960551) (lf 13087752250)) (node (lf 1368227) (lf 14027448519) (lf 139104664576181) (lf 131956831289446)) (node (lf 35737416622125) (lf 123709622509781) (lf 1139548161054572732) (lf 35737416622125)) (node (lf 16711622809) (lf 106994141352965631956762658) (lf 85772107743256) (lf 16711622809))) (node (node (lf 1695919) (lf 127007486189767) (lf 4722875450107926020144) (lf 126456722931776)) (node (lf 15503532199) (lf 123709085556881) (lf 66528440393785) (lf 15503532199)) (node (lf 132504104607917) (lf 9150593986187843240136) (lf 4722915986902753198142) (lf 132504104607917)) (node (lf 12550824107) (lf 131407277777095) (lf 10940022812) (lf 12550824107))) (node (node (lf 47830433718291) (lf 13490512009) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 1400875) (lf 1089987672217763986) (lf 2056315) (lf 1400875)) (node (lf 16308986035) (lf 123709890928797) (lf 3350935) (lf 16308986035)) (node (lf 103916399599773) (lf 136905372803303) (lf 11678277678) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 106115557171377) (lf 139104396091597) (lf 113261375242286)) (node (lf 18143888220177) (lf 14832771277) (lf 1099011914909499570) (lf 868442)) (node (lf 4058562945784431853606) (lf 118761685926086) (lf 4612235521360850026556) (lf 4058562945784431853606)) (node (lf 1507494) (lf 3579091739248066953248) (lf 105562780467216) (lf 1507494))) (node (node (lf 112711552966797) (lf 1745091) (lf 7449927727) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 1135043461982863540) (lf 16107044970)) (node (lf 62126769446959) (lf 136904298930391) (lf 1056887) (lf 62126769446959)) (node (lf 136902151184553) (lf 893029) (lf 105563317338136) (lf 136902151184553))) (node (node (lf 11879456905) (lf 127007083520135) (lf 132507192107185) (lf 136352327729216)) (node (lf 15503515783) (lf 132505178546321) (lf 4722911483303528562744) (lf 15503515783)) (node (lf 132503030800529) (lf 4501428942933745877066) (lf 8658067569) (lf 132503030800529)) (node (lf 35738222026805) (lf 131407143526567) (lf 13087506460) (lf 35738222026805))) (node (node (lf 119309428007061) (lf 15638143177) (lf 4501537042520553046066) (lf 13825294414)) (node (lf 102816082665643) (lf 14832804051) (lf 8389615675) (lf 102816082665643)) (node (lf 7852171315) (lf 139103053717661) (lf 3227973) (lf 7852171315)) (node (lf 139101174472885) (lf 136904835915945) (lf 13825761358) (lf 139101174472885)))) (node (node (node (lf 11208302727) (lf 12953551024) (lf 138554573168844) (lf 11677769774)) (node (lf 53328528777233) (lf 14832738445) (lf 68727597867123) (lf 16912449626)) (node (lf 11879702699) (lf 14430126278) (lf 139105067180221) (lf 11879702699)) (node (lf 12953526453) (lf 123709890961617) (lf 9664413712) (lf 12953526453))) (node (node (lf 11745239175) (lf 116561924391106) (lf 16175194287) (lf 133053390143546)) (node (lf 1417385) (lf 123709085573325) (lf 8121147507) (lf 133057014022256)) (node (lf 97318524526737) (lf 136903762043033) (lf 1007735) (lf 97318524526737)) (node (lf 4501284810151336230954) (lf 65427989127207) (lf 10201284632) (lf 4501284810151336230954))) (node (node (lf 12013707411) (lf 127008023044231) (lf 132507057856721) (lf 1597530)) (node (lf 11342766217) (lf 1728595) (lf 136905641238713) (lf 11342766217)) (node (lf 8855301943827363070096) (lf 1810525) (lf 8658034785) (lf 8855301943827363070096)) (node (lf 68723570860077) (lf 1071984270166999206) (lf 123155772080156) (lf 68723570860077))) (node (node (lf 118759605084296) (lf 1663051) (lf 138005152948435) (lf 138552290541646)) (node (lf 11879686315) (lf 14564368533) (lf 8255266907) (lf 11879686315)) (node (lf 12148170901) (lf 1135030266232471708) (lf 3342691) (lf 12148170901)) (node (lf 139100905971869) (lf 1117020816129196200) (lf 15033720928) (lf 139100905971869)))) (node (node (node (lf 13356032135) (lf 811075) (lf 7584211051) (lf 133052584837166)) (node (lf 53330676293657) (lf 4058707078566841499718) (lf 139104933028083) (lf 133055940280416)) (node (lf 131403384971431) (lf 53332287348761) (lf 139104664395965) (lf 131403384971431)) (node (lf 12953526425) (lf 15101264080) (lf 131951059927056) (lf 12953526425))) (node (node (lf 13892968593) (lf 56630687948871) (lf 1080995317645164718) (lf 113262583201856)) (node (lf 1368103) (lf 132506252353743) (lf 7986896983) (lf 138554706460786)) (node (lf 106114751783057) (lf 136904298930377) (lf 974911) (lf 106114751783057)) (node (lf 12685107379) (lf 4353927053985891008550) (lf 131951596797976) (lf 12685107379))) (node (node (lf 86321931657363) (lf 5973352521) (lf 1085498367919587536) (lf 16107724912)) (node (lf 15637815465) (lf 118211795902611) (lf 136905574121656) (lf 15637815465)) (node (lf 12148170899) (lf 53332555816989) (lf 8657838145) (lf 12148170899)) (node (lf 106115557187757) (lf 1071983720075411622) (lf 133051376877596) (lf 106115557187757))) (node (node (lf 12550643859) (lf 50033081278475) (lf 134706483585203) (lf 126458199326806)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 16980598971) (lf 11879686285)) (node (lf 16443187381) (lf 6510338135) (lf 3309941) (lf 16443187381)) (node (lf 4362592315) (lf 4501501009324950700106) (lf 16107462768) (lf 4362592315))))) (node (node (node (node (lf 1204359) (lf 4722659250934311747616) (lf 68727060930667) (lf 105564793733166)) (node (lf 14832345237) (lf 7315628109) (lf 1126034063570518226) (lf 138552827412566)) (node (lf 8707709976289488486540) (lf 4353854988144777773078) (lf 4722929499901061333052) (lf 8707709976289488486540)) (node (lf 12349489318) (lf 1843297) (lf 10939924496) (lf 12349489318))) (node (node (lf 900812294652502150) (lf 11953940565911115726914) (lf 7449960527) (lf 113262180548666)) (node (lf 1400995) (lf 1071971074416656582) (lf 139104933028053) (lf 133056342933606)) (node (lf 35737416622121) (lf 136903762043093) (lf 1139548160517701820) (lf 35737416622121)) (node (lf 106115288703129) (lf 126459072495778) (lf 10939990040) (lf 106115288703129))) (node (node (lf 113261375783046) (lf 113812943986823) (lf 4722875450107657584688) (lf 12885770304)) (node (lf 11745419399) (lf 132505178579089) (lf 66528440295513) (lf 11745419399)) (node (lf 132503030833297) (lf 8265118743802991411352) (lf 2056431) (lf 132503030833297)) (node (lf 138001260109995) (lf 131407277777063) (lf 95667980976156) (lf 138001260109995))) (node (node (lf 47830433718279) (lf 14564335817) (lf 1990771) (lf 13825163342)) (node (lf 58827831877675) (lf 1744981) (lf 8389615731) (lf 58827831877675)) (node (lf 16308920467) (lf 139103322218701) (lf 3326245) (lf 16308920467)) (node (lf 139100906021037) (lf 132506789404873) (lf 12483584058) (lf 139100906021037)))) (node (node (node (lf 1597587) (lf 106115490054320) (lf 139104396091565) (lf 117659421818926)) (node (lf 35736342732825) (lf 15906513101) (lf 9224471048769685307570) (lf 16107044954)) (node (lf 495430047092826154) (lf 14497276114) (lf 139105067245805) (lf 495430047092826154)) (node (lf 1458342) (lf 4722803383716721393696) (lf 13087408144) (lf 1458342))) (node (node (lf 112160656195725) (lf 1679561) (lf 7449731119) (lf 126456320278586)) (node (lf 1384611) (lf 62127843434513) (lf 1117027414004367540) (lf 16241279082)) (node (lf 62125695688721) (lf 123709622509721) (lf 1056879) (lf 62125695688721)) (node (lf 136902151184537) (lf 958565) (lf 13087473688) (lf 136902151184537))) (node (node (lf 14026940553) (lf 127008023109831) (lf 132507192074449) (lf 138551351017536)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 4722911483303528431672) (lf 8486285992611741450374)) (node (lf 132504104607889) (lf 549490837760467026) (lf 8658067553) (lf 132504104607889)) (node (lf 35738222026781) (lf 127008828350631) (lf 113260167282716) (lf 35738222026781))) (node (node (lf 101165338624136) (lf 14564270217) (lf 4501537042520552914994) (lf 131955220676686)) (node (lf 95669055742114) (lf 16443416787) (lf 8255332459) (lf 95669055742114)) (node (lf 7852236853) (lf 139103053652125) (lf 3293509) (lf 7852236853)) (node (lf 106115557073053) (lf 136905372803273) (lf 14362001443) (lf 106115557073053)))) (node (node (node (lf 13355786375) (lf 12953518256) (lf 131957301805228) (lf 126455514972206)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 68727597867061) (lf 126458870415456)) (node (lf 11879702695) (lf 1777753) (lf 139105067049149) (lf 11879702695)) (node (lf 12416622745) (lf 123709823844560) (lf 123154966773776) (lf 12416622745))) (node (node (lf 13892722823) (lf 1630279) (lf 16040911055) (lf 136351925076026)) (node (lf 1482921) (lf 132505178595533) (lf 8121147495) (lf 136355548954736)) (node (lf 132503030849709) (lf 136904298930389) (lf 1007727) (lf 132503030849709)) (node (lf 549473243426676786) (lf 4353927054535982596166) (lf 123155503644696) (lf 549473243426676786))) (node (node (lf 1466515) (lf 7896134315035445444742) (lf 132507057856689) (lf 15033983072)) (node (lf 15637749927) (lf 63228026216531) (lf 136905641107641) (lf 15637749927)) (node (lf 1466419) (lf 53332555817045) (lf 8658034753) (lf 1466419)) (node (lf 68723570860061) (lf 8781695141208057757862) (lf 126454307012636) (lf 68723570860061))) (node (node (lf 972878684850651272) (lf 50033081294923) (lf 138005152948403) (lf 14362034262)) (node (lf 12684992683) (lf 16443482325) (lf 8255266875) (lf 12684992683)) (node (lf 16443154611) (lf 1135030266232406172) (lf 3178861) (lf 16443154611)) (node (lf 139100905906333) (lf 1117024664621220008) (lf 15435874339) (lf 139100905906333)))) (node (node (node (lf 110511187370119) (lf 1630403) (lf 7584211047) (lf 136351119769646)) (node (lf 53330676293649) (lf 495447641426616394) (lf 136905641320661) (lf 136354475212896)) (node (lf 16040452263) (lf 66526426882073) (lf 139104127525053) (lf 16040452263)) (node (lf 16711688377) (lf 123709823844560) (lf 133050571571216) (lf 16711688377))) (node (node (lf 1433735) (lf 47834057990151) (lf 1974385) (lf 117660629778496)) (node (lf 11745435815) (lf 123709085573265) (lf 7986798679) (lf 138555109113976)) (node (lf 132504104607919) (lf 123709622395033) (lf 909407) (lf 132504104607919)) (node (lf 12685107371) (lf 131407277777123) (lf 133051108442136) (lf 12685107371))) (node (node (lf 99516339658901) (lf 14027399367) (lf 1085498367919587504) (lf 16241942642)) (node (lf 12416524425) (lf 133605092909203) (lf 136905573990584) (lf 12416524425)) (node (lf 16308936883) (lf 68725718605853) (lf 3162371) (lf 16308936883)) (node (lf 106115557187741) (lf 1908841) (lf 136349911810076) (lf 106115557187741))) (node (node (lf 1532051) (lf 58829979607051) (lf 138005018599635) (lf 14362165334)) (node (lf 15906250925) (lf 1761367) (lf 16846315707) (lf 15906250925)) (node (lf 12685058197) (lf 6510338127) (lf 3252619) (lf 12685058197)) (node (lf 4362592303) (lf 4501501009324950700074) (lf 16241680498) (lf 4362592303))))) (node (node (node (node (lf 1335431) (lf 4722659250934311682080) (lf 110016824868412175078228012) (lf 11677491246)) (node (lf 14832607389) (lf 14832738507) (lf 1126034063570518194) (lf 15033172058)) (node (lf 1433647) (lf 119311441748167) (lf 4722929499901061201980) (lf 1433647)) (node (lf 1507506) (lf 53332555800657) (lf 95667175669776) (lf 1507506))) (node (node (lf 95118293082253) (lf 1646787) (lf 7449960495) (lf 117660227125306)) (node (lf 1466531) (lf 1712209) (lf 139104933028021) (lf 136354877866086)) (node (lf 62125695688745) (lf 119311441764505) (lf 1139544861982818492) (lf 62125695688745)) (node (lf 136902151184565) (lf 133056142262434) (lf 95667712540696) (lf 136902151184565))) (node (node (lf 1187857) (lf 127008023060679) (lf 132507192107241) (lf 131954281152576)) (node (lf 15503581351) (lf 132506252353737) (lf 66527500640313) (lf 15503581351)) (node (lf 106114751733905) (lf 9150562459341049888920) (lf 2048238) (lf 106114751733905)) (node (lf 1126003273486450858) (lf 128108608413863) (lf 102265050841116) (lf 1126003273486450858))) (node (node (lf 1253401) (lf 15638077641) (lf 65428794531891) (lf 123159127523406)) (node (lf 58827831894059) (lf 7852466261) (lf 8389615723) (lf 58827831894059)) (node (lf 133603213598867) (lf 123709890863261) (lf 3350935) (lf 133603213598867)) (node (lf 139100906021021) (lf 132506789404841) (lf 12886237248) (lf 139100906021021)))) (node (node (node (lf 106663500726406) (lf 106115490054320) (lf 132507057627309) (lf 11677679662)) (node (lf 53328528777241) (lf 14027432077) (lf 1126033512673722546) (lf 16241279066)) (node (lf 495430047092826150) (lf 118761685926086) (lf 139105067245789) (lf 495430047092826150)) (node (lf 1515577) (lf 4722803383716721328160) (lf 113259361976336) (lf 1515577))) (node (node (lf 112161729937549) (lf 1745097) (lf 16175194343) (lf 12483117114)) (node (lf 1417379) (lf 62128917192781) (lf 1135041812513849524) (lf 16643981418)) (node (lf 62126769446929) (lf 136903762043081) (lf 1056863) (lf 62126769446929)) (node (lf 9150449853405299277976) (lf 1892455) (lf 113259898847256) (lf 9150449853405299277976))) (node (node (lf 936845489248239752) (lf 118211393151111) (lf 132507192074417) (lf 13826023502)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 4722911483302723125304) (lf 11879653543)) (node (lf 7084346957107568115856) (lf 549490837760467018) (lf 8658067521) (lf 7084346957107568115856)) (node (lf 68723839311931) (lf 131407143297191) (lf 117658213859356) (lf 68723839311931))) (node (node (lf 118757524668552) (lf 15638012041) (lf 4501537041969656250418) (lf 133054732320846)) (node (lf 102266125508770) (lf 14832836821) (lf 8255332443) (lf 102266125508770)) (node (lf 12416622771) (lf 1135030266232471756) (lf 3342661) (lf 12416622771)) (node (lf 139101174472877) (lf 136905372803241) (lf 14362632278) (lf 139101174472877)))) (node (node (node (lf 1368199) (lf 581699) (lf 138554371571884) (lf 11677810734)) (node (lf 35736342700049) (lf 1695823) (lf 112434528969722038816768052) (lf 15033253984)) (node (lf 131403519221927) (lf 53332287348809) (lf 139104664527069) (lf 131403519221927)) (node (lf 16711622837) (lf 15101296856) (lf 126453501706256) (lf 16711622837))) (node (node (lf 1433745) (lf 47834058006599) (lf 16040911023) (lf 138550948364346)) (node (lf 1482925) (lf 123709085573321) (lf 8121147479) (lf 138554572243056)) (node (lf 106114751783081) (lf 123709622493337) (lf 1007679) (lf 106114751783081)) (node (lf 549473243426676778) (lf 4353927054535982596134) (lf 126454038577176) (lf 549473243426676778))) (node (node (lf 1728659) (lf 8486430125394151096454) (lf 132507057660081) (lf 15436636262)) (node (lf 12416589993) (lf 63228026183699) (lf 136904835801273) (lf 12416589993)) (node (lf 63225878437907) (lf 53332555817037) (lf 8657969249) (lf 63225878437907)) (node (lf 68723839311901) (lf 1044962122311188646) (lf 10469851164) (lf 68723839311901))) (node (node (lf 1286291) (lf 58829979623499) (lf 134706483716307) (lf 123159664394326)) (node (lf 15906218155) (lf 14832803989) (lf 8255135803) (lf 15906218155)) (node (lf 12685090997) (lf 1135028616360984732) (lf 3244397) (lf 12685090997)) (node (lf 7084401006900703232156) (lf 61030211084363) (lf 15436374118) (lf 7084401006900703232156)))) (node (node (node (lf 92919001391241) (lf 1663171) (lf 7584211023) (lf 138550143057966)) (node (lf 319523) (lf 495447641426616390) (lf 136905641320629) (lf 138553498501216)) (node (lf 1071953480082866342) (lf 66526963769417) (lf 1139548161054703836) (lf 1071953480082866342)) (node (lf 12416524441) (lf 1859683) (lf 136349106503696) (lf 12416524441))) (node (node (lf 1695879) (lf 56630151012359) (lf 4722875450107926216784) (lf 12885639232)) (node (lf 127005338443943) (lf 132505178595473) (lf 2039929) (lf 127005338443943)) (node (lf 132503030849681) (lf 136904298930329) (lf 909375) (lf 132503030849681)) (node (lf 138001394393259) (lf 128108608643271) (lf 136349643374616) (lf 138001394393259))) (node (node (lf 954862087250813074) (lf 14564270279) (lf 1085498367919390896) (lf 16644595832)) (node (lf 15637881001) (lf 1089988771796639938) (lf 136904768684216) (lf 15637881001)) (node (lf 133603213615283) (lf 68725987057693) (lf 3187075) (lf 133603213615283)) (node (lf 139101174472891) (lf 66528037642343) (lf 138548935098396) (lf 139101174472891))) (node (node (lf 12483526802) (lf 13691871426) (lf 138005018599603) (lf 131955757547606)) (node (lf 12684992653) (lf 65426915254355) (lf 138555311407290) (lf 12684992653)) (node (lf 16443220149) (lf 6376087639) (lf 3187075) (lf 16443220149)) (node (lf 4228341807) (lf 4501501009324950503466) (lf 16644333688) (lf 4228341807))))) (node (node (node (node (lf 1597575) (lf 4722659250934043246624) (lf 110016824881924623227781164) (lf 13087653934)) (node (lf 990895282651824268) (lf 15906480331) (lf 1126034063570387122) (lf 15435874394)) (node (lf 61026184060971) (lf 118761685926086) (lf 4722929499900524331068) (lf 61026184060971)) (node (lf 12349489318) (lf 4722803383716721393744) (lf 102264245534736) (lf 12349489318))) (node (node (lf 112711552868493) (lf 1679555) (lf 7449927759) (lf 12482986042)) (node (lf 1859747) (lf 62128917192783) (lf 136905641074869) (lf 138553901154406)) (node (lf 35737416622097) (lf 123709622509769) (lf 1056891) (lf 35737416622097)) (node (lf 106115288604825) (lf 827491) (lf 102264782405656) (lf 106115288604825))) (node (node (lf 11879456909) (lf 118210990497927) (lf 132507192107217) (lf 133053792796736)) (node (lf 127005338427527) (lf 123709085524113) (lf 4722911483303528562776) (lf 127005338427527)) (node (lf 132504104607913) (lf 9150593986187708924056) (lf 8658067577) (lf 132504104607913)) (node (lf 1548349) (lf 131407143526599) (lf 105563585773596) (lf 1548349))) (node (node (lf 48930482233367) (lf 14027399305) (lf 4501537042520553046098) (lf 126457662455886)) (node (lf 58827831861259) (lf 14564368595) (lf 8389615707) (lf 58827831861259)) (node (lf 8929061900174174208146) (lf 139103322218653) (lf 3178821) (lf 8929061900174174208146)) (node (lf 106115557138589) (lf 136904835915977) (lf 1597603) (lf 106115557138589)))) (node (node (node (lf 1122439) (lf 12953551032) (lf 139104127393965) (lf 123156980039726)) (node (lf 35736342732817) (lf 15906611405) (lf 2007157) (lf 16643981402)) (node (lf 495430047025676326) (lf 14497276102) (lf 139105067180253) (lf 495430047025676326)) (node (lf 66524816023577) (lf 4722803383716452892704) (lf 117657408552976) (lf 66524816023577))) (node (node (lf 1187975) (lf 1745101) (lf 16175194319) (lf 131953878499386)) (node (lf 1482915) (lf 62128917192721) (lf 1135043461982617780) (lf 16912449642)) (node (lf 106114751783085) (lf 119311441666201) (lf 1056831) (lf 106114751783085)) (node (lf 1531963) (lf 65427989127267) (lf 117657945423896) (lf 1531963))) (node (node (lf 1220755) (lf 127007486173319) (lf 132507191877809) (lf 14362894422)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 136905641238745) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 549490837693284426) (lf 8658034801) (lf 8855234388183685070992)) (node (lf 68723570860085) (lf 1071984270166999238) (lf 10469720092) (lf 68723570860085))) (node (node (lf 118759605084308) (lf 8560262142083443769480) (lf 138005152948451) (lf 136353267253326)) (node (lf 7315267629) (lf 16443449557) (lf 8255332411) (lf 7315267629)) (node (lf 12685058227) (lf 1008927826794610844) (lf 3318163) (lf 12685058227)) (node (lf 139101174472861) (lf 1080992019110232232) (lf 1335386) (lf 139101174472861)))) (node (node (node (lf 1630343) (lf 614467) (lf 1957999) (lf 131953073193006)) (node (lf 53328528744465) (lf 61028331806795) (lf 112434676557187076642734132) (lf 131956428636256)) (node (lf 16040468655) (lf 66526963769431) (lf 139104664527037) (lf 16040468655)) (node (lf 12953526441) (lf 15101296848) (lf 9664544784) (lf 12953526441))) (node (node (lf 1695889) (lf 56630687899719) (lf 16040714415) (lf 13087801408)) (node (lf 98967590600866) (lf 132505178595529) (lf 7986896999) (lf 136355683172466)) (node (lf 132503030849705) (lf 136903762026649) (lf 974959) (lf 132503030849705)) (node (lf 549473243359494186) (lf 4353927054535982366758) (lf 10201415704) (lf 549473243359494186))) (node (node (lf 14161436819) (lf 8486466154191170060422) (lf 132506789224625) (lf 1597546)) (node (lf 11879653513) (lf 133605092925651) (lf 136905574121688) (lf 11879653513)) (node (lf 12550840499) (lf 68725987057755) (lf 8657969217) (lf 12550840499)) (node (lf 106115557187765) (lf 1071984270166769830) (lf 131951865233436) (lf 106115557187765))) (node (node (lf 1532061) (lf 58829979639883) (lf 134706483716275) (lf 14362124374)) (node (lf 12685025453) (lf 16443416725) (lf 16980599027) (lf 12685025453)) (node (lf 12416622741) (lf 6510338139) (lf 3342701) (lf 12416622741)) (node (lf 9298010295745849426076) (lf 59930564976683) (lf 1335402) (lf 9298010295745849426076)))) (node (node (node (lf 756688309946753158) (lf 1728707) (lf 7584210991) (lf 105565599039546)) (node (lf 811043) (lf 495447641359466566) (lf 139104664576213) (lf 15435907174)) (node (lf 1450033) (lf 66526963769369) (lf 1139548161054703804) (lf 1450033)) (node (lf 16711622825) (lf 63229100089443) (lf 138548129792016) (lf 16711622825))) (node (node (lf 13892968583) (lf 118211393167559) (lf 4722875450107926216752) (lf 123158187999296)) (node (lf 11342766215) (lf 132506252353741) (lf 66528440393833) (lf 11342766215)) (node (lf 106114751766673) (lf 136903761928345) (lf 778303) (lf 106114751766673)) (node (lf 16845873339) (lf 128108608643239) (lf 138548666662936) (lf 16845873339))) (node (node (lf 954862087519248530) (lf 15638012103) (lf 1085498367650955440) (lf 16913031292)) (node (lf 15637749897) (lf 963886882651390098) (lf 1121530463204868280) (lf 15637749897)) (node (lf 12550824083) (lf 139103322218709) (lf 3326211) (lf 12550824083)) (node (lf 139100906021045) (lf 66528037642281) (lf 11677319203) (lf 139100906021045))) (node (node (lf 1286173) (lf 1679437) (lf 138005018468531) (lf 133055269191766)) (node (lf 15906349229) (lf 65426915254343) (lf 2072701) (lf 15906349229)) (node (lf 12416606375) (lf 6376087631) (lf 83572547584016) (lf 12416606375)) (node (lf 1581121) (lf 4501501008774590709802) (lf 16912769148) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af62c9812b0c1d 0x1afe095812d0c05 0x1afc2c281290b11 0x10741bd82988d7f) (w 0x107433346c1854e 0x27c1da46c38836 0x98c118409d813a 0x1a8420f86128d8b)) (q (w 0x106c21486168d8f 0x49c10346c78d8e 0x1a4c1ee869a8d93 0x1b3609682068d97) (w 0x131a367c32f0461 0x1502368c3dd0966 0xabc2ca46d389ea 0x33c0c246d58d42))) (q (q (w 0x1b6620d85408daf 0x2e41da46db8966 0x1b7e0c681848dbb 0xc02370c0d307e5) (w 0x15ec2ba46e38466 0x101611184050ad2 0x81a2b4c2a5071d 0xd642eb45758252)) (q (w 0x72c2eb457b8d16 0xabc04b838e8dcb 0x1ba60fe86028dcf 0x1bae27884f30c4d) (w 0x1bb625984b50cf1 0x1bbe20c84210d41 0xde61bb83790ce5 0x1bb435284bb0d01)))) (q (q (q (w 0x19d41be86848ddb 0x12d4305437986f2 0x39408546f18c36 0x7ec0fc86008de7) (w 0x2940b2800c8deb 0x97c1e283f08def 0x1bee0e682008df3 0x140a37ec179095d)) (q (w 0x73e2a38493039e 0x150c22f828b08b5 0x4941ef843e8927 0x96c131830e824b) (w 0x1bfe1ee84cc87bf 0x8c2380c4b30a8e 0x1c0e12d82550566 0x1c1607980f50a3d))) (q (q (w 0xf42383c1cd0405 0x10b41f08709818a 0x192432286030c82 0x1c3619d83988e17) (w 0x32387c2b90731 0x1b2388c64f0bda 0x7e41024713865e 0x1c5e0a382128e2b)) (q (w 0x18d238cc2c50731 0x18a238dc62709ce 0x1a7238ec61f0ab2 0x156431e471f8a9a) (w 0x17bc00647218d0a 0x189c03c85ef8ca2 0x1a441be86828e47 0x17fc32f800c8e4b))))) (q (q (q (q (w 0x18dc2f2800c8e4f 0x17c4329800c8bcb 0x18842f1800c8be3 0x7da394c0750bc7) (w 0x83c109872b81ee 0xd7c15a82308e5b 0x1cbe1ca839906c6 0xe5a398c24b0545)) (q (w 0x8c41b187338562 0x1cbc19d83350e6b 0xd8c1af82308e6f 0x148c07d82108e73) (w 0xc94367473b83da 0x18340208662864b 0xdfc1c086728d9f 0x193c39b86608e7b))) (q (q (w 0x151239fc37d06fe 0xac41184741886e 0x6ca3a2c6390e87 0x12d435d474782a6) (w 0x66403547498d06 0x1d3609782108e97 0x3140c5474f83da 0x19d425a869a8ea3)) (q (w 0x1d560d081848ea7 0x188431187370c69 0x1d6609780b68eaf 0x14123adc5ff0c3a) (w 0x4d430e475d89c6 0x17b405b475b8eb6 0x17fe2ff80b68bdb 0x18ca3afc1ed0421)))) (q (q (q (w 0x158a3b0c625096a 0x136a054c0a90ac2 0x1ec2f245618932 0x15123b1c61f0ac7) (w 0x4d43ac476589f2 0x284052818a8eb3 0x1da603d85ee8ecf 0xc423b5c40908b1)) (q (w 0x191a3b6c21b043e 0x191a3b7c6490962 0x323b8c63b0972 0x8323b9c18500a6) (w 0x126424247758276 0x15342a386488eef 0x8c415f83928ef3 0x137425183eb0e72))) (q (q (w 0xf8435a477b89b6 0x154c340477d8d4e 0x19c415c86b48eff 0x1e0e24c84d68f03) (w 0x1e162a785570c91 0x19e23c3c2bf072d 0x1a6a3c4c67d07c2 0x1a6a3c5c54b0a8e)) (q (w 0x19223c6c54f0aaa 0x1a6a3c7c63f0aa2 0x1e3e3c785590aa6 0x1e4630983e10c2d) (w 0x13740be80d9016d 0x8423c9c0f709b6 0x1e5e0f687958282 0x1e6605080a50305)))))) (q (q (q (q (q (w 0x83c109833d0f26 0x86c12b47938332 0x87414282308f37 0x60a3cec3970546) (w 0x13d4344479f82de 0x1e72375c6eb0c5a 0x1e7c3ac47a18562 0x17a3acc799018a)) (q (w 0x5ec3ccc04f0102 0x83c3a5807105e2 0x10d41eb479f8332 0x72c2ee47a3818a) (w 0x72c2e947a5839a 0x72c31847a78c56 0xb4c32347a98bb2 0x75430e47ab8c7a))) (q (q (w 0x10ac31c47ad8b86 0x86c11083d88f5f 0x1784303800c8f63 0x1ed63b3800c8f67) (w 0x20c02f47b78eda 0x19e23dcc04f05ea 0x323ddc661084e 0x117a2f4c64d0bd2)) (q (w 0x103422c47bd8e06 0x1f0616c830a8f7f 0xfc2065c0a10195 0x1f0e22e845b04ca) (w 0x1f16210841b0d51 0x1f1e25d84b70cfd 0x1e3434b85510d65 0x75c0ab81c48f1b)))) (q (q (q (w 0x1f2e0af81848f93 0x1f36131826908bd 0x1f3e35484250c2d 0x1f3c20f84190c29) (w 0x182c18b861a8f9f 0x1f4e21286948fa3 0xd6c34247d58c1e 0x132a3ebc5d10d3a)) (q (w 0x75410147d98922 0x74c07281b48fb7 0x1f7e18d84ca8fbb 0x5323f0c00300f9) (w 0x87c18447e381aa 0x100c28043098436 0x1f9e0a984688fcb 0x7da3f4c3770bdd))) (q (q (w 0x74c28347eb82ea 0x43e072810e8fdb 0x1fbe332837f0d09 0x161a2bec57d0ab5) (w 0x11723f8c623006e 0xbc402f47f3823e 0x83c035807103ae 0x1fde13580208feb)) (q (w 0x23fcc1d30eb9 0x141a2adc55d0ab6 0xa94220455d8806 0x1ff608f82048ff7) (w 0xffa3ffc11f040d 0x7dc1064801873e 0x2c40598803828e 0xddc1bd8662900b))))) (q (q (q (q (w 0xadc11847ef8fde 0x20260e98504900f 0x80a405c35d0a01 0xabc221480d8396) (w 0xbbc255480f87ba 0x148c0be851c9023 0x14740be84aa9027 0x65c10648158a46)) (q (w 0x206622a8412902f 0x17c240dc3e308b1 0x1fa63f7803d0fd2 0x19c240ec2f30a45) (w 0xae41c9481f8922 0xf402087b29043 0x20961ed84cc9047 0x1662135c26b0099))) (q (q (w 0x1332413c617024e 0x4a441348298636 0x1afc413482b820a 0x20b6291864a904f) (w 0xc9c417c23f061d 0x20ce20184409063 0x1cc236bc6d70195 0xad43a247318866)) (q (w 0x171a3a2c6390c6e 0xf74264483583a6 0x20de19083948993 0x8c241cc0190621) (w 0xf42f2483b85da 0x64187483d8c72 0x117406c83f0907f 0xbbc118484188b2)))) (q (q (q (w 0x211617783949087 0x211e19083270461 0x622424c0f703e9 0x934188484b831a) (w 0x213e19c8230909b 0x1fca428c0530315 0x200432047f38802 0x215605881ac90a7)) (q (w 0x187a42bc4010a01 0x211c187485981ca 0x2176174823090b7 0x135c26e81790959) (w 0x21860b781f490bf 0xfba431c3dd087d 0x219626b84db01ba 0xfe2433c0d909b9))) (q (q (w 0x100c21e4869873a 0x1d0e15a874290d7 0x21b621782b90545 0x1c42437c76d0c9d) (w 0x32a438c5ef06fa 0x1b5c0c54873819e 0x3243bc05310eb 0x132a2d1c5ab0b46)) (q (w 0x5d41084879891e 0x2d40a7887b8426 0x15f42b3487d8166 0xe8a2b3c2230002) (w 0x5f4257457d886a 0xdfc347487f8a32 0xba41ca48818cde 0x2ac00648838616))))))) (q (q (q (q (q (q (w 0x17bc1bf85e88157 0xf3408d80ca910b 0x14c0cb83110316 0x1edc3b3877300aa) (w 0xb1411847678eda 0x1f40f580868ee7 0x62c0cb8161016e 0xafc43e805d0312)) (q (w 0xb9c1708397051a 0x540178311108e 0xc00280070076 0x1d9c00b830f0656) (w 0x19c42ae866890fb 0x5840c548878cd6 0x21f41b2807d1113 0xc3c17382e1108e))) (q (q (w 0x1c00a80170622 0xe523b3c7670006 0xd1443ec3990512 0x1982445c22b045e) (w 0x223639e866306fa 0x223e446803d10e1 0x8c417784130a39 0xf7422148918a86)) (q (w 0x223e3b3888e9127 0x21da44ac12b0219 0x223c21988978006 0x1d9e3b3888d086e) (w 0x83a447c197041d 0x226e109889981ee 0x22761cb82630729 0x8c444fc2ef0a39)))) (q (q (q (w 0x111e2a182bf088e 0x228644d80d9029d 0x182a451c21309b2 0xe62452c6090702) (w 0xdf431348a784ca 0xdf430648a98c4a 0xd6c28348ab8c16 0x19f41be868a915b)) (q (w 0x18241bd860e915f 0x152c2ac864a9163 0x22d612e82529167 0xdc61b8822f06e5) (w 0x120a1b9c2af071d 0x72c38a48b785e6 0x22ee27886149173 0x22f626b80dd09b5))) (q (q (w 0x123245fc4f50d15 0x612460c4fb02c2 0xb041cb48c382b2 0x231e2588540918b) (w 0xd2a464c54b0a81 0x233627a88cb85a6 0x9ce13982790acd 0x1f6a13cc3290615)) (q (w 0x11e425545678a9a 0xa3c20a47db82e6 0x23462ab8540919f 0x116a469c48f098d) (w 0xa9c14d48d5828e 0x100c1fc48d7883a 0x8a46cc4e50832 0x4e06d801304c2))))) (q (q (q (q (w 0x205246dc3e108bd 0xcd411848dd8a86 0xccc42748df8676 0x1dce15f8772909f) (w 0x117c22c80fb119d 0x238e13b83fe91c3 0x1f3422d840d0461 0xf7418f84cc91cb)) (q (w 0x23a627d854491cf 0x8a475c4f70a39 0xc42011c04d001e 0xd5c1a648ed8496) (w 0x10ac2a048ef89ce 0x23ce06d802091e3 0x150247ac18f0999 0x1b1c30988f78966))) (q (q (w 0x23ee0b0848491f3 0xa6a47ec4e70c19 0xa9414c48ff8552 0x240e1ac838a9203) (w 0xf42482c60d0b86 0xe2a483c0c107ca 0xd5c1c54909863e 0x243606680ca9217)) (q (w 0xe2a487c1ef041d 0x109c2a0491186ba 0x18740f285c29227 0x62248ac35706b2) (w 0x88a48bc0bf033a 0x13a42a0456d8ada 0x1b4636886169233 0xe3248dc0990405)))) (q (q (q (w 0x114426b491d854a 0x24861ab8386923f 0x184a491c4e70a81 0x8e414c46d18da2) (w 0x249e0e981b2924b 0xa8a494c0990715 0xa941c3492b802e 0x24be06e8212925b)) (q (w 0x1612498c2a50879 0x24ac12b4933806e 0x640c442578546 0x24de1538440926b) (w 0x150249cc313070d 0xca4432493b8976 0x24fe1948392927b 0xc024a0c1a10b49))) (q (q (w 0xa2c1c949438472 0x9c41a44945851e 0x25260cb8182928f 0x13724a5c2a7070d) (w 0x25361f483d1019e 0xfa44a7c0c107a1 0x12740ad848492a3 0x250618c894092a7)) (q (w 0xf3c1e8801904a5 0x255e12783d892ab 0x1b861e786e107b1 0x6224acc3e109ad) (w 0x1264475495b8336 0x257e37a860292bb 0x180a4b0c4d30309 0x1ce44ae49638336)))))) (q (q (q (q (q (w 0x15242aa861d0c1e 0x26c2c249658c0e 0x25a6363854092cf 0x13744b5c0d307dd) (w 0x25be152839692db 0x88a4b8c96b0311 0xd5c30642238ad6 0x12340b984ae8ad7)) (q (w 0x22c10149738906 0x12cc2a784c692eb 0x3bc20244c787ba 0x101604d893281df) (w 0x161403a802f0019 0x1784049809b0b86 0xd5c1c645e18c0e 0x25e6189838a92ef))) (q (q (w 0xd324bdc2390765 0x139c47c497d89ea 0x25fe190830a91f3 0x1bd2452c8b1114a) (w 0xd7c47548b182c2 0xd5c28e861c9303 0xd441c6498386a2 0x261e1768398930b)) (q (w 0x1ce44754989872e 0x263612583069317 0x186a4c7c3e108b1 0x105c2a049918da2) (w 0x25942a7861a9327 0x26560cd84da92cb 0x59a1d1c0a70745 0x87c16f4167814a)))) (q (q (q (w 0xe9605383a485bf 0xb82129c21b04a5 0x28c07642e1843e 0x3ae05180ea81db) (w 0x95216ec21f05b9 0x87413e42558436 0x209e0ff882684fb 0x22d22bec0a70af9)) (q (w 0xbcc43f48b58436 0x73e27481ce90ff 0x125224bc3ab092d 0xea420343ab8756) (w 0x27e04f83a08753 0x1b9a1d0c37711dd 0x153c09244078aaa 0x125610d8702824b))) (q (q (w 0xdca373c1f90df5 0x8243ac46fb8aaa 0x1d6627487dc8e07 0x9ca3eec3610729) (w 0xe442234217842e 0x111e273834884e7 0xe3a477c5590715 0xddc485499786f6)) (q (w 0x26662aa843c9217 0x1e824cdc3770695 0x86c3de47a18456 0x239e2a888e68f7b) (w 0x88a000c55f0001 0x159400042238ade 0x286050800c8003 0x32057c0af0019))))) (q (q (q (q (w 0x28c00640a7814e 0x296052800c8147 0x32056c0ad0019 0x17ec006455f8bea) (w 0x15be2fc800c8acb 0x322e0c5c10019 0x17dc00645f58bfa 0x362c1800c8bef)) (q (w 0x2da002c005016d 0x179c05b40098012 0xe9c10c809e816f 0x86611083a2813f) (w 0x1f6a2c1c0d30df1 0x88405345e785d6 0x17e61458818814f 0x15922afc6550abd))) (q (q (w 0x19642b745658cb6 0x17062e485c08adf 0x17da2fac65d0be9 0x162c00645f78cae) (w 0x49620f8124801b 0x1d622c5c54d0dcd 0xdec46b45fb83fa 0x9ce16282728bfb)) (q (w 0x2332373c54b1215 0x12cc47346f986fa 0x1f6e47b861a8eb3 0x249240cc2330545) (w 0xbcc1ca48e784ee 0x1872492c2ef1217 0x10f420084031316 0x1854210860707ba)))) (q (q (q (w 0x239e21088e6933b 0x13c44cfc4210a81 0xb9c1ca49a18c2a 0x18224d2c2e91347) (w 0x185c4d3c2b911ce 0x18544cec2a5133a 0xe5a4d4c2ed0732 0x269a4cec615133a)) (q (w 0xfc422f49a7854a 0x26ae20a80fb0162 0x8c430d89a91339 0x182c455860d0c0e) (w 0x22c44b1499d8c26 0xccc26d85411353 0x182c45584bb133a 0x181c11886130842))) (q (q (w 0x25fc30a860d09e2 0x181c1d184890462 0x180c1998994933b 0x26742a3854d0c36) (w 0xe8c24184f70c3a 0x8c449286070462 0x13dc2a249258c0e 0x8c44d28924933b)) (q (w 0x4406549258c0e 0x1e7c0c4821301ae 0x5c12a49a58332 0xd141888823135b) (w 0x22c43018163134a 0x181c1d1848910fa 0x1f24d2c925045e 0xafc1cb836502c2)))))))) (q (q (q (q (q (q (q (w 0x12142a288230872 0x26be30383a300aa 0x1ecc4d8c0150315 0x269402a89af08fe) (w 0x1405249a5924a 0x58c06c80f7135f 0x83c10984d902b6 0x122445886031352)) (q (w 0x15416f49a98c0e 0x269419489a91367 0x8bc30383a310fa 0x12cc4d049a5924a) (w 0x182402988229343 0xe8c24489a106fe 0x184c4d2860d0c0e 0x26d627885409353))) (q (q (w 0x186a4dbc3510695 0xb6c41149a19342 0x26841bf88ab0c12 0x1834309861b1352) (w 0x9dc1a449a1934a 0x24924dcc6091353 0x22ac49d49bb90fa 0x24ee4dd83290c16)) (q (w 0x13c430984211342 0x26864d286150c1a 0x7da4d2c28f08b9 0x13540a0820f02de) (w 0xa3c1b288e108ba 0xafc43e8397057e 0x153430b861b0c06 0x13ec30e85490a8e)))) (q (q (q (w 0x120c244854309ee 0x185c204898a937b 0x181c2a3854f0c3a 0xafc4db8396937f) (w 0x13dc30e85490c2e 0xca416f8057090a 0xb444df861b1376 0xe8c4d0852d137a)) (q (w 0x13c4492822f0c0e 0x170a4d0c6150c1a 0x20261a883651012 0x26f615f82b10871) (w 0x1b424dfc545072e 0xd8c4df49c1857e 0x8bc30383a312e6 0x238436849c3924a))) (q (q (w 0xfc44e083971382 0x150c27b84af0166 0x186c4dd83131386 0x26842478925045e) (w 0x83c0b081f69383 0x134c30183651136 0x127443e88b1137e 0x134410649bf8932)) (q (w 0xdfc473860a9387 0xa9415886090616 0x26fc49d49c58726 0x108430383a3091a) (w 0x183427889250c26 0x24ee4d089c10c2a 0x249430988091389 0x123c30a860d09e2))))) (q (q (q (q (w 0x26844e084990c3a 0x258449d84fb0c02 0x26844e0893b08e6 0x24ee439818a9013) (w 0x6124dfc00310e9 0x181c39c89c18dfa 0x26f44dd8961072e 0x11c4492822f0a8a)) (q (w 0x20264d0880908f2 0x1e1a4ddc1cd0e29 0x153c30e861706c6 0x24943c3c61b0a8e) (w 0x226c0a389ae937b 0x21f426784d308c2 0xe5c15f8607051e 0xe8c27d848d02ca))) (q (q (w 0x249415f849d0c0e 0xd341fb8508938b 0x170c0e984f1036a 0x123c30a835106ca) (w 0x180430e852f0a5a 0x180c15f89c5072e 0x18742a4854d0c2e 0x142649289bd0932)) (q (w 0x26da4dec277069d 0xb4430a860d09e2 0x152430b82bf072e 0x14243c384990c3a) (w 0x24944d088090a5a 0x259430b45098c1a 0x21023c3c28b057e 0xba445b48098812)))) (q (q (q (w 0x1214175848c916f 0x18742a3861a924b 0x23624d0c49f0936 0x182430b89b784ee) (w 0x27162a28433085a 0x15124e3c4231369 0xbec37884d70776 0x272e3e785409393)) (q (w 0x15024e6c42d0a89 0x9f415149cf8846 0xc1c1e3854493a3 0x18344e2861493a7) (w 0x18224e2c39d0c3a 0x271445b49d5931a 0x1cec44849c586be 0xe5446c861d13af))) (q (q (w 0x271430a88b10c06 0x10b430b86070462 0x121a4ecc5090a8a 0x183413b89d9108a) (w 0x181c2848231138a 0x27242a049d98c2a 0x13c421189d30c16 0x274e37885409393)) (q (w 0x181c4e48321109e 0x15024e4c4f10846 0x276e30a8423096a 0x182c18382330531) (w 0xe4c30d82a513b6 0x27644e482ef0936 0x108c30684f104ee 0x181c11889c50c2a)))))) (q (q (q (q (q (w 0x10524e4c39d0a12 0x276622c845f01f6 0x18244edc4330a89 0x272628489c913bb) (w 0x27144e488450905 0x272628486070462 0x1f3c4efc9b50c29 0x148407f841293c3)) (q (w 0x27224f2c98113c7 0x181c11889c51346 0xdfc30649a38a12 0xb5c45549c58c12) (w 0x268c4ed89c49393 0xd441a649a38a12 0x74c45649c584ee 0x1b8400b88b4915b))) (q (q (w 0x22d630b88d9073a 0x22d24f3c9cf0c29 0x170c3ee8321109e 0x180430b8403115a) (w 0x1874306860904ee 0x13842a184fb09ee 0x142430382311346 0x126c4ac47dd8c2a)) (q (w 0x27a61ad834c916b 0x62c03a80c90141 0x7ac10849eb88fa 0x115c4f7c00513db) (w 0x56c0b180a507ca 0x150c4f5848912aa 0x27a42e149f1872e 0x181c0fc860313e2)))) (q (q (q (w 0x13dc30e84e10a12 0x182413b84fb0c02 0x1bc42a086150c1a 0xc84173884f05de) (w 0x108c4e287dd072a 0x181c11886150c12 0x1f764d1860d09c2 0x18540e9855d0c2d)) (q (w 0x170c30e83510e1e 0x1eca4e2c39506c2 0x12243708163049e 0x14242a1860713d6) (w 0x93c45685c2849f 0x183427d860109c2 0x187430a86170806 0xae41cb424f89ee))) (q (q (w 0x213c177824f13e3 0x1f744e282ed05ce 0x13dc27086070462 0x93e4d184fb0c02) (w 0x22ac1bf832113a9 0x1424306824f1392 0x21f4127c6070462 0xa1439889d28fbb)) (q (w 0x15c16f49a38562 0x27261ce848c938b 0x274a4f9c0c90311 0x274e30a87cf09e2) (w 0x27a24fac3651189 0x185413b861509e2 0xd944b7829a93d3 0x1f3c12789e90b86))))) (q (q (q (q (w 0x14244ee861504ee 0x9dc398860892df 0x273428449e984e2 0x27e63ff845c93ef) (w 0x27ee00480050f65 0x8440d381a30282 0xb4424349fd841e 0x21a6200886893ff)) (q (w 0x257a4b7c9f712dd 0x32400788890f3e 0xd8c1cb82c10086 0x1f724afc5450866) (w 0x93c4af822f068a 0xa2c1cb47dd8a12 0xd8c3ee895f92ba 0xafc4e547dd849e))) (q (q (w 0x1bc41cb861509e2 0x18743ee824f06c6 0x18741b1895f12de 0x62a3eec24f12de) (w 0x944064831108f2 0xb04145898b0086 0x14242a284330c0e 0x18743ee8363072e)) (q (w 0x27223eec24f12de 0x824afc15305a2 0x66401b818901a2 0x1824445892b0f3e) (w 0x142430a827713d2 0xd441a68289050a 0x1bd4301861509e2 0x1f7427d8543049e)))) (q (q (q (w 0x1f44f586e09257 0xac40218003002e 0x24ac1cb88c5057e 0x150c12785090c0e) (w 0x141a495c7dd09f6 0x9dc30489a307ea 0x170c0e9835109e2 0xd44278834d06ca)) (q (w 0x187430a824f0a12 0x1f7427d860109ee 0x5c37043f59256 0x9dc46c839d0086) (w 0xafc15886170c12 0x185412785090582 0x1f7427b861d0a86 0x6121fac3f5072e))) (q (q (w 0xa9414d48d982c6 0xac430482770f9e 0x24ae30a824f057e 0x22b24b7c3e111c1) (w 0x170c4b786170806 0x1854278839706ca 0x54c36f49a38c3a 0xf843fe845e8dbf)) (q (w 0xfd449589a28ffb 0x150c27b84fb0c02 0x93e12785090fba 0x5321fac1dd0a45) (w 0x117429183e501ee 0x1f76216840908b2 0x24ae18882510f65 0x11e44d1c0cd0305))))))) (q (q (q (q (q (q (w 0x84c44d88a3029e 0x93c30648a38336 0x272616d8310849f 0xdfc304824b1046) (w 0xc424f5c60d1156 0x27ac12749f784a2 0x22d430d424f8a12 0x18742a485470c2e)) (q (w 0x25924f5c2ed06be 0x268430b89e50822 0x93c303823113d6 0xccc45a44118a12) (w 0x14244e684109343 0x185c4d0861a8823 0x10424f5c5490a8e 0x8c44f5861d09ee))) (q (q (w 0x1046284824f0c0e 0x151c216896f0c35 0x1ce44b2861d0c2e 0x1e1c2848607051e) (w 0x1e1c1cb824f0822 0x119a127c24f0822 0x185424884b1073e 0x1e1e30984ed05a6)) (q (w 0xbb43c3830b0c15 0x18341af861d05d2 0x93c30c86070462 0x18241bf89a68f0f) (w 0x1e1c30d49658572 0x261e4c382308f0f 0x18524f5c42f0a89 0x12442768a018fca)))) (q (q (q (w 0x186430d83510c3a 0xd7c3068617049e 0x2752501c6070462 0x275630688ab06fe) (w 0x28163c389cd1405 0x8c417982ed10c9 0x111a503ca050c0e 0x1854304844784ee)) (q (w 0x282616985450866 0x182c18383c10a89 0x282c504861c9417 0xbb41a88a0709ae) (w 0x183417982e906be 0x93c30c86070462 0x275449e4a07940a 0xba41768a071156))) (q (q (w 0x2814303823105e6 0x182c4b28614940f 0x184c30682e90616 0x8c417682f312b2) (w 0xe7c4bd4a098c0e 0x281c50483989417 0x2814303823105da 0x6940d489fa940b)) (q (w 0x141c200845c940f 0x233c05883f09413 0x26e2506c84113b2 0x182c16984ed0572) (w 0xe64127861906a2 0x8c430682ed0c2a 0x24024dcca030c0e 0x18541cc842304ee))))) (q (q (q (q (w 0x263418386090466 0xba417687871372 0x1e1e30382310c1a 0x275445282b91419) (w 0xd7c1768a030f0e 0x150c303823105d2 0x1bd44b14787940a 0xe642018930914b)) (q (w 0x187430b86150f9e 0x25ee210897a9263 0x18244dcc27d04ad 0x18541cf896512f6) (w 0x12e449889590c26 0x1864306835f0c16 0x135c1ed8543049e 0xbb450282f30f0e))) (q (q (w 0x1502498c6070462 0x107421e496589da 0x2754152839893ab 0x263430486150806) (w 0x135c1ed861710ca 0xe7c21083b2931b 0x256430984b70c2a 0x24c41838233131a)) (q (w 0x18641af861d05d2 0x1e1c26b83db049e 0x181c11882ed05e6 0x24c6200843c8f0f) (w 0x15024c6c15308d5 0x1e1c1ca49d5883a 0x28164aa86129407 0x2836248835b1401)))) (q (q (q (w 0x26f430a4a0f89da 0xb4c27686091423 0x1b4624886d09427 0x284c21989d70c3a) (w 0x1e1c12786190a8a 0x8c4190860b0626 0x5405049d78c0e 0x285625884ca9427)) (q (w 0x148428e80ff1121 0x63c50a84910c3a 0x1e1c2a289d70c06 0xcd42d282ef0626) (w 0x93c30c86070462 0x275e25887d89123 0x186a50ac4ed118d 0x184a448ca031122))) (q (q (w 0x15142168615134e 0x280c190860b072e 0x22443c386070462 0x250e16989429123) (w 0xfe24d3c491098d 0x13ac2a04a17873e 0x286e0c682069433 0x183250ec4ef0a81)) (q (w 0x100c28148919122 0x288606c892e943f 0x288e1ca83211155 0x1e1c30382311122) (w 0x108c13b82989123 0x28362708a0c8533 0x27ea3fcc35b0ff1 0x51407b8a2583ce)))))) (q (q (q (q (q (w 0x2892513c213041e 0x84c1078141028e 0x18410b834e944b 0xc04181823b046a) (w 0x138425885df0c22 0xb8c304860b05a6 0xcd42d283130c36 0x8c450183211122)) (q (w 0x85e12786190c0e 0x84c10780f7029d 0x184c11b856c846b 0x9ec13a86e10002) (w 0xd3c119806100c6 0x181430883010606 0xb8c30a83a50bbe 0x150c270861b0962))) (q (q (w 0xb4c19a85a50626 0x8c450183210c16 0xae412786190c0e 0x1e1c4488397042e) (w 0x186463861a8003 0x8c2000c0010c19 0x43c386071446 0x18e4ea86168003)) (q (w 0x85e0a081d90421 0x185211bc4570425 0xccc501423b938e 0x630382310002) (w 0x150213ac4b90a81 0xb8e309827b896e 0x15b625189e30a39 0xe522efc1cb0409)))) (q (q (q (w 0x65c0a747878666 0x278e43e80009123 0xb844dfc057137d 0x283e50786169407) (w 0xd32511c4ed0691 0x28ae30a8a2984ee 0x28b6276860906a2 0x6641074a2f8c32)) (q (w 0x182c1698a109463 0x283a519c4ed1423 0x13c02e4a0f857e 0xb844954a35810e) (w 0x283c2e1843900ea 0x28bc1cb82bf1466 0x186430686090a8a 0x93c000822f0c36))) (q (q (w 0xe5c14588dc9257 0x24ac30e83630a8a 0x2376000822f049e 0x93c30c8a2d0c19) (w 0x186c50686189257 0x35c0a74a0d8c2e 0x664107821301ee 0x1bd43018a0f8f3e)) (q (w 0xc42517c077145b 0xb843d98a33802e 0x170c517888b00ea 0xe5c16082bf141a) (w 0x4117824f1256 0xc42495c8dd0c1a 0x10c001801705c2 0xb0415f8a2d1116))))) (q (q (q (q (w 0x18741b184f9072e 0x8bc12788dd1256 0x26a430a48dd8002 0x12c427689e69257) (w 0x93c30c8a0d8c36 0x2376306860911ba 0x47c16189670e29 0x27ec1f2845b08b2)) (q (w 0x7bc0f986010c06 0x148c25081c7122a 0xd4421684091306 0x120a48ac3590b86) (w 0x127c16b898310d2 0x259e30389150462 0x27ea516c09311dd 0x252c30b4a2f81ee))) (q (q (w 0xd2414b8386946f 0x9dc50b42978a82 0xa5e16982969473 0x28ee1b4836b0461) (w 0x28f61a482d10615 0xc3a51fc2d10691 0xbb444f49ad935a 0x29060a189fa913f)) (q (w 0xd2411982d1060d 0x91418746c18d82 0x10b41f183ce9487 0xb441a54a45848a) (w 0x29260a58210948f 0x180c2c285c303de 0x292e04c8097011a 0x69c526c1a313f5)))) (q (q (q (w 0x97c12d8458949f 0x1174132845a94a3 0xe8613b83a094a7 0x1c5252ac14b08bd) (w 0xb5c2414a57823e 0xe74522896694b3 0x100430a827707f2 0x259e1ab861d09ee)) (q (w 0x296e12280c107ad 0x296627b849f14b1 0x184c515853712cd 0x186c4f386f10966) (w 0x296a4b3ca0d0c32 0x127c4fd823107ca 0x148c4c181f303e2 0x181c48a842d12ce))) (q (q (w 0x13dc1ac85c306a2 0x186451583570c3a 0x12cc30986f1141a 0x121248ac61b13ce) (w 0x9dc46b49678942 0x235e48a86170c2a 0x7a448ac14513f5 0x161439d820f0426)) (q (w 0x28ae04980910c06 0x28ac3018a4f0b49 0x3ba515c093011a 0xf7421e84430506) (w 0xa0e122830681df 0x183221ec4910fc9 0x3240c547e591ae 0xf6412f83d091af))))))))) (q (q (q (q (q (q (q (q (w 0x296e153838e949f 0x183252ec18d0405 0xc3a3f2c7e51176 0x91c1184a5f84a2) (w 0x298e029818494c3 0x20dc532c773072d 0x299e12d830e906f 0x237646e83270e31)) (q (w 0x2762491c9230c19 0x29a6115842d07c6 0x18324b4ca4312d1 0x8ea506c619141a) (w 0x183414a88dd0de2 0x18e03187e50c1e 0x18a11dc1610305 0x290a031c60d1176))) (q (q (w 0x12cc3788613064e 0x2834127861b00c6 0x27ea031c7e50c1e 0x9dc14d47e583c6) (w 0x23760a582129177 0x180c2c285a50356 0x28360498091011a 0xe323fec91d0ff9)) (q (w 0x29b630b8a6b854e 0x244a123c247061d 0x832489c613096e 0x102428e4a6f8336) (w 0x6240b6816694e3 0x29d60648a738316 0xb324b7c42d12dd 0x116c22c80d51482)))) (q (q (q (w 0x29de1f582309483 0x29e619683230461 0x255253dc3e7079d 0x8c253ec3cf04ba) (w 0x84a53fc33f066e 0xbcc42f4a818356 0x2a161f089591507 0x1b1617682890d89)) (q (w 0x2a1e11683eb10bd 0x136a544c3e710bd 0x6ac26e4a8b895a 0x12940ca84d8951b) (w 0x9ee13d8618951f 0x62a4b2c9650c31 0x65426d4a9182be 0x2a560be84ac9527))) (q (q (w 0xfa454bc19f09b9 0x2a6e25289fa9533 0x254ec0f10299 0x1e4254fc22d045e) (w 0x273a3c8c427083a 0x183430a861909da 0x185c153886a939f 0x273c25b861307c2)) (q (w 0x108c30c806307b6 0x10b4520486b8c2a 0x180c04c885714da 0x129c0d0819b0b4a) (w 0x184c116822f091e 0x12dc42f84d709ba 0x13b40318295139e 0x21ac30683570c32))))) (q (q (q (q (w 0x27ea253c60f0c3a 0x24c242fc1f103e6 0x185c15386150846 0xc3c1e2818890d7) (w 0x217c435852509a2 0xf6c1a883590b86 0xfa41f084b90c16 0x1b0430c84b70c26)) (q (w 0x182c30983e10c2e 0x13b44e784b9096e 0x183430a82770c32 0x21ae03184a70c1e) (w 0xc2c520c05505c1 0x12e426b860b0946 0x18c2538619139e 0x2a244f144a790d6))) (q (q (w 0xb8c2538a9f00c6 0x1854211861909da 0x240449f486b8c1a 0x290c18787390466) (w 0x18644e784b90c16 0x185413b84230c0e 0x21ac03184a70c1a 0x13b430a842305c6)) (q (w 0x2952171c6190c1a 0x25c30185850586 0xcc42d286e70132 0x182c1f0842d14f2) (w 0x181c4ea82970c2e 0xc4c30c84ed00c6 0xa5e306835705c6 0xc4c253c3e1146d)))) (q (q (q (w 0xb8c031860d06ae 0x26418988ee90d7 0x16942168a550c06 0xaa430b85850662) (w 0x21ac1c382a5054e 0xd5c14b84b90c16 0xb8c18986190c1a 0x24c4292429780c6)) (q (w 0xd441ac85c310be 0xfa430b82a71296 0x18341ed84cf07c2 0x183c14b861d0626) (w 0x21ae17180630a6e 0x27ec42f80291469 0x265a014ca8f12a2 0x24060f786030132))) (q (q (w 0x27ec4f1c0c10311 0x148c290840f09a6 0x170c01485431202 0x29e4189835106b2) (w 0xcc42d283230c0e 0x182c1898387151e 0x10b43b540298972 0xa415282a70c2e)) (q (w 0x1874306886b074a 0x182c53c860f052e 0x18c17186190972 0x250a014c9cf0c0e) (w 0xa44894297896e 0xa630c860d09da 0xca430584b913cd 0x183427682e30052)))))) (q (q (q (q (q (w 0x1212014c0630c32 0x127454942e392c2 0x11740a185848ed7 0xd22435c2a50552) (w 0x12ec30949018a62 0x129c30949138c16 0xa9c2018998894f 0x1034435838692c3)) (q (w 0x21ae244815b13f6 0x21ac4ccc47f0309 0x120a435c5450626 0x21ac2a189cf947e) (w 0x29e425383ad0746 0x9dc29880290c0e 0x185c1f684cf09aa 0xc4c1ab83db12c2))) (q (q (w 0x279e03185370c2a 0x185c4f383e11225 0x14dc03183db12c2 0x24a430149138c2a) (w 0x185c2c2842d14aa 0xe1c15282a70552 0x26447749618c26 0x27ec24e886a93cf)) (q (w 0x180c0a081470336 0x29e4014849313ce 0x18c19885a50c0e 0x185c2a2831306ae) (w 0x21ae18983571296 0x28d61ab89cf0051 0x28de206814308c1 0x27ec0a4885708c1)))) (q (q (q (w 0xa941548585146e 0x252c30b85311242 0x28d4247849d06ae 0x14c4014886b0a86) (w 0xc4c031860714f2 0x25841d683a304ee 0x18c30383310b4a 0x244c1ab83130c2a)) (q (w 0x21ae1ab894a90af 0x68430189290b49 0x18c490c4d90336 0x98c5344a3586ae) (w 0x134c23b8184946f 0x185c2168a7d146a 0xa4489831310d6 0x182c25d861300c6))) (q (q (w 0xa54307861d10ae 0x217c2e148578c0e 0x21ae1a883590a42 0x129e30984a707d2) (w 0x1512480c2d11201 0x260c20489138872 0xeb41d184831202 0x185413b82950c0e)) (q (w 0x246c301490189ee 0x14842e181c703de 0x25840c6835106b2 0x169448084a709b2) (w 0xc4c3038a790662 0xa427b80630932 0x129e25d84a69203 0x126418984f71242))))) (q (q (q (q (w 0x240430580630052 0x148248dc60f10ae 0xd444c1892181fe 0x2a3c0cf89fb1236) (w 0x240430584a709b2 0xc4c42b849909ee 0x129e30780630052 0x187242bc40d13f5)) (q (w 0x180a1d0c6150742 0x27ec2e181ed0126 0x147a480c17510be 0xa9c1c689011262) (w 0x22f426d84f70a6e 0xa424c84d707b6 0xe8c4e7490180c6 0x181c480861707c2))) (q (q (w 0x13dc30a82770a62 0xa41d0849909ae 0x13dc45e886b00c6 0xa425383a10932) (w 0x21a1d0c60f00c6 0xe8430644a781f2 0x183430a8423136a 0x2406205851e8743)) (q (w 0x12123f2c1750fc9 0x229a48dc483138a 0xe84031824f0672 0x76410648a78052) (w 0x25860b081849263 0x135c2478a010c39 0xa41278339114e 0x187447e80630742)))) (q (q (q (w 0x229c38c8616914f 0xe84014824f0672 0xce41ca48a780c6 0xe84127835100c6) (w 0x244a453c8a70052 0xf9c1f584f7052a 0xce4453849909ae 0x18c01483a1049e)) (q (w 0xd2413888188053 0xe8618980638602 0x23b40c280570f65 0x184c12583d90192) (w 0xfba40cc543096e 0xf8430948a781b2 0x23f630a84210f9e 0x180c2e18a270b09))) (q (q (w 0x169404c808d012e 0x1d441149138c1e 0x10cc12583ce9307 0x280604b8932938b) (w 0x95a513c2d30601 0x147251ac2a304ba 0x1cc440c8285050e 0x271240cc4b70c26)) (q (w 0x186425b8613074a 0x28041c54a6d8c0e 0x18241988a898b4a 0xc4c3078aa18052) (w 0x24b420b83a09547 0x182c25c82d30a82 0xa430484ed1546 0x183418986190c1e))))))) (q (q (q (q (q (q (w 0x2a8e125830e8743 0x12dc3058aa58c26 0x1d72553c6190972 0xe7c1d94aa9891e) (w 0x1cc411986131557 0x9341874aad8546 0x8b42518864955f 0x10844e286129563)) (q (w 0x259430a83a511fa 0x2ace01486090c0e 0x1eca55ac2eb0461 0x2a9c55940338066) (w 0x2ace1d080290c12 0x2ade1f683e10195 0x119c2368169092d 0x125e251823082d3))) (q (q (w 0x180c54681ab046d 0xe3404b809b0b4a 0x8de15282bd0b0a 0x6842d283190601) (w 0x137430983cf0466 0x18541d288fd0842 0x182c1698965082e 0x18243038aa71566)) (q (w 0xe8430c860f0052 0x23f60d084dc8743 0x135a2b6c56d0461 0x2441c6496584ca) (w 0xe843064a8d855e 0x2ace55787b28743 0x2a2255cc99f0c29 0xa9449c4a89864a)))) (q (q (q (w 0x2aee51f83109273 0x186430a84eb13d2 0x183401486090496 0xa941c3860e93d3) (w 0xc4c18749e993d2 0xa4304824b13d2 0x1854275806293d3 0xb4c01486090866)) (q (w 0x2af649684b10c1a 0x182a4eec02913b9 0x1d7255ec619157a 0x1f4455e475d8922) (w 0xe8430d860f13d2 0xa8c1388aba93d3 0x2af64cf86129577 0x12c430a84eb13d2))) (q (q (w 0xe8630c83a10c36 0x27a60f681e913f5 0x66c1074abf8a42 0x18040e686031583) (w 0x1692561c1c709f6 0x2b165008aa30662 0xeaa561cac30a0d 0x186a1d5c2230af2)) (q (w 0x185420184e51586 0x740654ac78c2e 0xc3c0c48071049a 0x28042d283310342) (w 0xa43048ac51403 0x184c25d89ca9593 0x2b2430585450866 0xe1c1578585158e))))) (q (q (q (q (w 0x187430a84e50716 0xe8430780290c12 0xca563c61b0c2e 0x16141d1848305b6) (w 0xe2c1c382af158a 0x185c01486090c0e 0x186c56384f70932 0x20ea019c60f0742)) (q (w 0x13dc4ee4ac5850a 0x12ec4da860c9593 0xcc3058ac90c26 0xe8456386150f9e) (w 0xe1c1528aba8067 0x139c01486090496 0x1824219860f0c3a 0x1832563c60d0052))) (q (q (w 0xcc25e8ac713a6 0x274c47c860c93a7 0xe8247cc0330c3a 0xa43048433133a) (w 0x1b1c4ef48f991f2 0x23e430686130966 0x138456140338066 0x277430b86150806)) (q (w 0xeaa47cc61b0c3a 0xc2a0b5c16b05ca 0x228c18542e585b6 0xeae2f08a010c06) (w 0xab4283816b0a01 0x100c1d5838d04b2 0x14c425d860b0c2a 0x185c23186050c22)))) (q (q (q (w 0x248c309861b0626 0x182430e88f90d8e 0xcc1d0860f0052 0x9661d08ac902d7) (w 0x2194156c25f061d 0x183c4a0860b04b2 0x5ac24c84d709b6 0x186c01983130742)) (q (w 0x9662598aa482d7 0x1f4412c89e10c19 0xa43048313097a 0xce307803302d6) (w 0x1cc40b5c28708b1 0x966159842f07c2 0x258a1d5c38b0c1d 0x183c2d289130132))) (q (q (w 0x254407d89fa8a03 0x124c24e846f08b2 0x68411884d90566 0x28dc1d58501066e) (w 0x12ec30983e10c0e 0x10bc3078aa10c16 0xcc1d080290c12 0x182c25d8613139a)) (q (w 0x1406019860f1542 0x27622f0c4e11571 0x25c1178585057a 0x10bc30785a50686) (w 0x180c5038a249147 0x124c22c80fb080a 0x228c19b82310566 0x28dc1d58a0d0b86)))))) (q (q (q (q (q (w 0xa4304842f0c0e 0xcc1f0860f1542 0xa4304842f0a8a 0x178430943ab8066) (w 0x182421785451147 0xacc40348f98052 0x14041d588f8900f 0xb5c18543ab8066)) (q (w 0xadc1f589d88a03 0x2aca47cc42f0462 0xe841d5891385ca 0x27ea491c0290c12) (w 0x13944cf4941828e 0xacc3df49638c2a 0x2a643b588f913f6 0x12ec30983e1116a))) (q (q (w 0x215a3b5c42f0c0e 0x117c4ec849d01aa 0xf844ac84dd08b2 0x1854272842f157a) (w 0x1824305876b10af 0x248c496861d0052 0xcc1d0860f0756 0x182418989128757)) (q (w 0x215c30e49138052 0xc4c489860b0ed6 0x8dc01486090c36 0xe8430783ab0626) (w 0xcc30d80290c12 0xeae44f8230846f 0xa4304842f1339 0x8de01983a1046e)))) (q (q (q (w 0x11ec3d9801507b1 0x10bc12588ed05b6 0x184c25985e08ed7 0xa430480330ed6) (w 0x23b22f0c3a1046e 0x1cc4138860d147e 0xc1455d860c8ed7 0x13943b583a312e6)) (q (w 0xe84303822f0c2a 0xa43048033085e 0x18742f08237097a 0x182430786071512) (w 0x183c49683130052 0x8bc1a045e18626 0x260c2e1476b8456 0x12240a9892710af))) (q (q (w 0x10bc4ec89d1077a 0x138430e80290c12 0xb9c49c84fb0c02 0x228c51b834105de) (w 0x1bc401983a10c1e 0x8dc25e85e10ed6 0xa44f586088bc3 0x27422f0c5e10066)) (q (w 0x12cc4b1476b847e 0xa43048aa30c26 0x228e14389aa913f 0xd3244fc89f0c39) (w 0x244e21782a304e2 0x12bc37e817d041d 0x161404888569247 0x28ba42bc42f14aa))))) (q (q (q (q (w 0x24e6107821302de 0x27ec206814108b9 0xef4244893902da 0x10bc491885707ca) (w 0x10143014857845e 0x12f44898857080b 0x3fc10848578c1a 0x27ec0a0845d1227)) (q (w 0x1224202893902da 0xf6c1f283bd11a6 0xe2c42b89d913a2 0x1bc40148609085e) (w 0x185427284bd0fa2 0xb4403143bd8c3a 0x1824217860d077a 0x1f44378860b0052))) (q (q (w 0x187430a84e5097a 0x5ae0b589d8877b 0xef412b88a31081 0xa4304842f0c0e) (w 0x12f43e8892d097a 0x274412f89d8877b 0x1bc615b822b085e 0x183c2f0889f077a)) (q (w 0xa430480330742 0xcc217899d046e 0xce1d080290c12 0x180c2e181ef13f9) (w 0x292c2d2809b0122 0xe8609f8a4c846f 0x821dec1530909 0x3241eb45e18092)))) (q (q (q (w 0x183c2b5861c90af 0xa2c40c489f8066 0xfa442f83a50a4a 0x29b453c84d5099e) (w 0x12dc30d8613154e 0x206630c86070962 0x23b442fc2e705c1 0x15447648a39546)) (q (w 0x182430588a311a7 0x2ae430948a38052 0x206430c84ed1146 0x18341ac85c30c16) (w 0xcc1a8889f0c1e 0x3ba451c0290c12 0x1b82077c385063a 0xd3a18ec3cf04d2))) (q (q (w 0x183427682a304e2 0xb4c37184330c32 0x228c30c84b90c1a 0x20521c2c0290c12) (w 0xe12371c22f0812 0x185455e860f0ad2 0x186445184b909da 0x13b44e543858c1a)) (q (w 0x186447e83e10ad3 0x18541cf8168902b 0x16942bc88150c26 0x1f4418a83190446) (w 0xb4c1c28313062e 0x13b445182fb0972 0x1844306835506a6 0x13fc019860f0c0a)))))))) (q (q (q (q (q (q (q (w 0x29ea0b4c619113e 0x5a2111c4330482 0x136218ac89f133a 0x26421aac3e9033e) (w 0x3ba1c2c48f0932 0x13fc30b86c7136a 0x18443028613113e 0x3be019860f06a6)) (q (w 0x1f6c0cf897109b1 0x21ac0f984130456 0x13dc1a888eb0a42 0xd642e1889f02d2) (w 0x13c4309860f0066 0x12cc07743538c2a 0x227c24c83850c36 0x104a077c61302d2))) (q (q (w 0x3bc1a94169845e 0xc5420b8433085e 0x3be30680290c12 0x1692181c2d30605) (w 0x69c0a743158742 0x1cec0f7820f0422 0x25c04d85a50c06 0x206430543538b0a)) (q (w 0x18621c2c6190972 0x170c1a883850ad2 0x227c019860d06b2 0xe1601486090c1e) (w 0x227a1d0c325061d 0x18221c2c385133a 0x8dc2c28029006e 0x227c30780ef070a)))) (q (q (q (w 0x28ac39d8602870b 0x5e448a45798126 0x1cec10782110a42 0x15e42e1840503de) (w 0x10bc2bc85c306a6 0x3bc44f83850a86 0x1824307803306a2 0x1bb42a040338052)) (q (w 0xd4e4a382a281df 0xcc54f8743072d 0xe1630380290c12 0xe64202c25d13a1) (w 0x1d0c1c283650002 0xa43048033153e 0x20bc30543858c0e 0x210436845798972))) (q (q (w 0x1d0c194824b0c36 0xa43048033153e 0x18a302c3130c0e 0x181430582d30972) (w 0xdd411587a1051e 0x1d0c1cc83970626 0xa43048033153e 0x18341ad84e30c0e)) (q (w 0x18e1c285c30c3a 0x2a7c3a18375072d 0xe1430380290c12 0x18c30c824f0456) (w 0x105c13d40638066 0x185427284330c26 0x1874014860900c6 0x93c19c839884f7))))) (q (q (q (q (w 0xcc54f874304f6 0x1f6c01486090c0e 0x13942198613082e 0xa430480630c2a) (w 0x12e42b440638c3a 0x18401983290c16 0x186430687cf09da 0x9ee39c839680c3)) (q (w 0x18c3038a9f0e69 0xe1601486090066 0xe142b4c22b0809 0x2a7c3a18061085e) (w 0x181c01486090066 0x1834276896880c3 0xe4c30c87390af2 0x181c54f874300c2))) (q (q (w 0x18c01980290c12 0x1b1c1208352870b 0xe1430582d30a82 0x15e41a8860d09da) (w 0x1841c986190e72 0x18243038a9f0e86 0x264c03180330052 0x1ce42bc860d09da)) (q (w 0x1d0c03083930c32 0xa43048607153e 0x2af21a9c0630066 0x10bc30a89d10482) (w 0x1ce41b1857906a6 0x186427680610726 0xa43048a9f0e86 0x183401980630c0e)))) (q (q (q (w 0xd4e031899d00c3 0x2a7c24c88311235 0x184127806309ee 0x181c21983a30066) (w 0x1f6c014860906a6 0x10cc30a861309e2 0xa43048353082e 0x10bc2b440298c1a)) (q (w 0x13544f4820e8067 0x18622e845901b2 0x102c2888a07041d 0x1874030c06100c7) (w 0x180c2a8861b0a96 0xd4e2aa86170ab2 0x281c1c2c4a509b5 0x3640a089fb06a6))) (q (q (w 0x180c031845d08b2 0x185c2a8861b0ab2 0xd4e2a5861d0aaa 0x15a61f684cf157d) (w 0x27ec4f484a50a41 0x116422f840b028e 0xa3c28f45698ad2 0xfb4267823113d2)) (q (w 0x15e6176860704d2 0x14542058a0709b1 0x180c2b4857908b2 0x185c2a8861b0ab2) (w 0xd4c2a5861d0aaa 0x148420484968c0b 0xfac1f689e90a46 0x129426f44978c0e)))))) (q (q (q (q (q (w 0x102c0a38a0713f6 0x2a6a308c45908be 0x27a422e851f0282 0x114c503820c8da3) (w 0xfb44f486d10816 0xd4c30286d18c22 0x154430d85590c06 0x152c30e85550c2e)) (q (w 0xfb44f4820c86a7 0x1492302c45709aa 0x5044f489fb094a 0x1b14302845b11aa) (w 0x842302c0630c0e 0x1cd622b83ed13d2 0x116c26e8141140d 0x1cd603186050e6a))) (q (q (w 0x1e8629188d513d1 0x13623edc9430c31 0x102c1188a0705de 0x1b1424b87a10812) (w 0x1564301860704c6 0x155430b85510c36 0x1e861a9854b0c3a 0x147c40ac2f30461)) (q (w 0xfb424b89e90512 0x125e303826508a2 0x27a44fd84a50a3d 0x206622d88d50282) (w 0x137c28bc5170419 0x206422a840b140e 0xd4c39a87a1092e 0x154430d85590c06)))) (q (q (q (w 0x152c30e85550c2e 0x270c28f43538c1e 0xfb4222844d13d2 0x129426c44558a86) (w 0x5040a38a0713f6 0x281c28b84d8892f 0x135a26fc4970816 0xd3228bc51d0d8a)) (q (w 0x7bc2e1873586b2 0x149c30386c50a46 0x152c30e85590c06 0xb4c533860a8f43) (w 0xd441448a230462 0x13740d489e90a46 0x126425186190f42 0x125c26f84610a2e))) (q (q (w 0x150c30a827708aa 0x186c30b861d06a6 0x15442aa854b0c06 0x1834303860f0ab2) (w 0xa5c30543538c12 0x186430983130652 0x186c1f583e10a12 0xa42a486170a8e)) (q (w 0xd4c304860d0732 0x250c50244558052 0x12743058619074a 0x136418983390652) (w 0x51c50389fb09ba 0x181c22a845f0282 0xd4c304860d0a52 0x151c30d85490c2e))))) (q (q (q (q (w 0x1874014854d0c06 0x182c37c860088ab 0x84c503827903b2 0xe541a882e90422) (w 0x1534301860d08ae 0x186c30387730666 0xafc20886190a8e 0x185c1a98455058a)) (q (w 0x1046014861d0a92 0x125e199890b09ad 0x104401485470c36 0x152430b84550ee6) (w 0xa41a986070c3a 0xe5c19c87388823 0x137e30384558732 0x153c30d841106a6))) (q (q (w 0x36410945098052 0x1354267852513d2 0x1e8614b86128a2f 0x182430383a512aa) (w 0x145c40cc6190c16 0xca4362824f0516 0x181c1898263109e 0x20be39c83948a2f)) (q (w 0x155c30185170c0e 0xa430b854f0c36 0x135c286839490d7 0x1514014854f0c36) (w 0x142428b886b04ca 0x153c2ab861b0c06 0xa41a9860d0c2e 0xf843d045098822)))) (q (q (q (w 0x1024305861908b2 0xce44278329049e 0x135a28bc6070626 0xfac22c87a18a2a) (w 0x181c28b83930e72 0x145e1a986090c1a 0x9ee303826904f5 0x122a435c5270691)) (q (w 0xb4c30c89cd0746 0x83c0b6886b05a2 0xe5c1a8850f0a2a 0x211c4f489fb0c16) (w 0x1024205814704ee 0x9ec22c845f0c2a 0x186c2a986030c0e 0x183428b83990052))) (q (q (w 0x104401483530c12 0x24bc4f4427b8a12 0x206422b84510a4a 0xc8430d85530c06) (w 0xa4189884f05de 0x181c3b9835f057e 0xe5228bc2c5049e 0xe5240cc77306be)) (q (w 0x9ec3b9835f0a2e 0x183430384110a12 0x182a13dc02906a6 0xce4194824f0fb6) (w 0x151c30d85290626 0x185c21686130732 0x1872208c0290a92 0x288a26fc41109be))))))) (q (q (q (q (q (w 0x2502284c27705a6 0x128428a84610282 0x182c28486191236 0xd7c39c832704d2) (w 0x18541d1839706a2 0x153c3018617085a 0x181c26f861b0aa6 0x9ec208861d0a86)) (q (w 0x1834304802906a6 0xe8e01483530732 0x186c3b9844b092d 0x181c2a485470c2e) (w 0xca450844118052 0x185c30c854f0c36 0x181c1318273049e 0x104430e80290a4e))) (q (q (w 0x93c24c89648897 0x18242258394892f 0xd4c13d83a30c1a 0xb4c49544df8052) (w 0xd4439c8a670c16 0x181c24b861909be 0x112c208861d0a4e 0xa41a9827b0746)) (q (w 0x185a24bc60d0c12 0x125c30d854f1032 0xe8c208861d0896 0x181c304835304f6) (w 0x15a213dc60d0052 0xa3c22c406180c2 0xcc2bc83538462 0x10bc03082ed0c0e)))) (q (q (q (w 0xa145568a348747 0xf6c1f083eb0462 0x13dc031861908b2 0x18417686150746) (w 0x180c29585290c0e 0x18742a8861b0ab2 0x155430b842f0a96 0x170c1ac838880c3)) (q (w 0x8dc251852103de 0x1b1430285850462 0xa9415e82b3056e 0x1834303831300c2) (w 0x154430d85590c06 0x185c217854b0c3a 0xe144fd40618aaa 0xfb422e8141140e))) (q (q (w 0x18e368861100c6 0xadc11884a31329 0x10bc03080630566 0x180c30d86170c3a) (w 0x15642a885550a96 0x18613d80290c0e 0x18e147898f1469 0x213c1948397050a)) (q (w 0x10bc2a3861b0c0e 0xa42a486170572 0xe64030860f04f6 0x9ec2a486170572) (w 0x18430780290c3a 0x213c39c8732846f 0x9ec30383898672 0xe8e11b80610c1e))))) (q (q (q (q (w 0x9ec2a789f10c2d 0x183c01483a30c36 0xae4019873900c2 0xe8c30d854f0c2e) (w 0x183c13d80290c0e 0x8dc397823700c2 0x184307827b0c0e 0x186158884e8053)) (q (w 0x147a11bc1a909b9 0xbbc256427b81f6 0x1362208c4d90747 0x3340c4444b82fa) (w 0x79c26fc9fb092f 0xd74283450981ee 0x185420185090b86 0xa429a852f0426))) (q (q (w 0x1426307820f038e 0x185a28bc55d0c29 0x1a404345098a12 0x101c1c385a506a2) (w 0x4fc07c8585055e 0x14bc3ec456993f6 0x6442b445798a72 0x84406a83130a5e)) (q (w 0xc542c245698052 0xd741c58091011a 0x84406a85690b86 0xc5618980290a5e) (w 0x5d40f5819713f5 0x1816297875c8ad3 0x15a42e1835d0a2d 0x14d42978315038e)))) (w 0x187428486170052 0x3158c1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8301953677456122576942),(2,98967590600839),(4,98967590600851),(6,80274013601808),(9,109413823348873),(17,62871522110316104501043340),(20,95663820357678),(25,1085486821168242889),(48,9187491977934554128578),(49,338961285274388450958775892590399424381122),(78,531485236149411875),(79,194621209362531),(80,106663836270726),(81,106664104706182),(82,106664641577094),(83,15234908294),(84,15089887040847405711394),(85,106663970488454),(86,106664238923910),(87,106664775794822),(91,107214464712872),(101,1035923583082487942),(117,11678351531),(118,12483657899),(119,614087780615959448905094774846),(135,4058765615465050267686),(146,544997684566941737),(179,1089973376486105234),(180,131957301878956),(181,9298244511517264969931),(231,563016481123033141),(267,132504104689837),(268,1884387),(273,1121523315976560841),(282,8855306451275415355536),(283,1121523865061171369),(285,133603213639846),(291,118761685852295),(295,1094498417932353582),(297,963883583378350214),(298,1035941177416278150),(299,589328979830612178112720994498),(300,9187564043225576104141),(309,8006823787225169404044),(313,76473450497752843868053698),(314,38690127751196555317272638),(316,136904298914002),(317,9335178535356912246957),(318,1671371),(321,1040450275608510665),(331,34760417766588171598618703),(332,3948026620171965292614),(342,128107601912009),(366,133055269994707),(367,117661972979858),(368,133055135768722),(369,9224493566767822217394),(370,133605160050835),(385,35667554853156912508887062),(388,14497276099),(394,623994323614127268555209293870),(398,74962256325246109492125894),(402,977399330331181209),(425,596759038582105025218346549442),(426,136905574113449),(440,138553499295900),(441,38689795628729638756548625),(444,15034138719),(450,1139547609419415733),(452,9335174021313870815426),(464,968386083359834265),(465,1135041812513890484),(466,16242204866),(468,13429788193594314162220),(469,76473782525630972838871234),(478,1126034063570518067),(495,14430118089),(506,9335178530961013350587),(514,8781627574567988461769),(515,4169401061505165893649),(520,76171514204269013099806900),(542,316950433490470860305430569052),(547,37782879889577884168896591),(549,1121523863249158325),(554,1139547610023592130),(585,1130536013192077488),(586,8892366588004559020166),(587,12349481129),(595,8117414166480538542228),(611,544999334170386520),(612,38690090871222506590363704),(623,6789212564376499093550),(640,133605160050901),(685,14351864145614343323654),(686,38690238463187845106073660),(687,126453636186214),(688,1139547611231617208),(689,105565666721856),(690,133050705952882),(691,4611978786491785805853),(692,7121294494497963745326),(693,783695061149524014),(694,626473226929687867000272519362),(695,131951194325104),(698,38689795484596856347287584),(700,4612231017210124427320),(701,1080949679992873053),(702,131406874820783),(705,136355079839911),(709,562985691509096496),(721,83572682702872),(736,85771705958428),(751,38688024583653331543785501),(752,900817243528568966),(753,102264380375098),(754,105562915258432),(755,136355885244595),(756,113259496652878),(758,963869287847886934),(759,9798991962),(760,123155101302880),(762,136349240836216),(763,9798991978),(764,130306155094188),(765,563008781253206045),(766,62128917176394),(767,1135006073687965820),(770,4612231017210392862780),(862,8264925050529462878257),(863,864786795631353905),(864,35893516906349038996672578884435828810),(865,126457662546031),(866,121510599205058),(867,131956831797359),(868,38688024583651682209234961),(869,9150621011627119288416),(870,38689795484596856347164689),(871,6040436782),(873,38689980154717171209453627),(874,8855473062466563088465),(875,1035925782508396678),(876,38690127764709004070862910),(877,38690127778219802952974398),(878,6161744005855139651682),(879,466995),(880,74962256325246109491986630),(881,76473782579687914745856205),(882,8855139778499468304443),(883,563003285842886688),(884,864786790262235195),(885,1523835),(886,136354878636151),(887,131956831281259),(888,138554640031945),(889,4058765615465050275887),(890,102266258858047),(891,1094481374629748870),(892,517964540790104123),(893,4169401061505165950993),(894,1135043461982617785),(895,38690090871220856651710520),(896,4612231016111619637304),(897,1040437629479690415),(898,1139548161054187691),(899,38690238206454625577926688),(900,1071984270166999215),(901,68311392898444387619962926),(902,123709018415257),(903,132506252411087),(904,117657543163990),(905,968384431072116872),(906,4722659249834732945440),(907,132504104665257),(908,132506252411081),(909,138550948356154),(910,1008911882130563130),(911,1135030260057505857),(912,123158188269658),(913,86320656105530),(914,138552827412575),(915,138548264091772),(916,102265118572602),(917,9298010295745849467036),(918,9298028310144627409052),(919,1139534415280070850),(920,1040449725382910154),(922,4501442454832139550749),(923,1139534414675984537),(924,1139534415615557826),(925,1139548159443738797),(926,14362075215),(927,9335065928871204085851),(928,16778911919),(929,1013426478418354370),(930,8301989711202151415872),(931,806211407669854267),(932,1135043459901522039),(933,106113140949128),(934,106115489980589),(935,139101174358189),(936,15503605935),(937,1117015867252465760),(938,16711565465),(939,8301872586820950802490),(940,4464621029226963206169),(941,9298028306845622304814),(942,4722929499351238279228),(943,139101174366381),(944,1117010367815278650),(945,105562109378618),(946,16980492475),(947,131406740594783),(948,12550455386),(949,8781618567368733720777),(950,1761475),(951,1117025761380720704),(952,1089988770453708864),(953,1085491219483205826),(954,1085473625686343855),(955,9335178538109382705330),(956,136352327803005),(957,76473745654665222408388792),(958,9298280537558256320614),(959,1117010363989803073),(960,9298172437973059895374),(961,1139547611231748312),(962,136352327802993),(963,136904298954965),(964,9187528005075795230806),(965,136354475286653),(966,136355549806721),(967,136354475802753),(968,9187527983085495377966),(969,136904298733721),(970,132504104698029),(971,139104395731117),(972,116560917594261),(973,1035945575462789254),(974,71939388256781089298251974),(975,12953264264),(976,9335174027911947329752),(977,127558852591791),(978,1134992872366907451),(979,8486340029205837258813),(980,8929061886975671803965),(981,1089976668779077696),(982,9297942725251046023214),(983,927847083804196911),(984,130857387450534),(985,95667310608430),(986,13020315782),(987,14429601926),(988,14832533653),(989,1035945575864721494),(990,596759038582145557614388707462),(991,8892402627796627202221),(992,118761685950611),(993,74962293218737005958398120),(994,16107036775),(995,133055269232743),(996,1126006022265544874),(997,12550865043),(998,1085498366644265136),(999,16107552879),(1000,9150548926544216793134),(1001,123152752181295),(1002,123156980162656),(1003,1135030261869445213),(1004,38690238458686994794610744),(1006,42041906565855799917329176297928507536),(1007,38690090871222504845148185),(1008,12483526791),(1009,7084382987553988771984),(1010,76471531802160004332847150),(1011,6604483882421530288226),(1012,15033581663),(1013,9298010295746184970396),(1014,38690238463185095320100893),(1015,15034073183),(1016,102259816349712),(1017,1085498366039531569),(1018,58337570707437528663867528),(1019,977373487780929670),(1020,38690238436167345779466269),(1021,7711315545692685828144),(1022,2776770848967992793961636349407734983503085600),(1023,6530723898583773806624),(1024,36876480744837932821069866),(1025,5111763965556690314089785361506460),(1026,76171218835662161023672476),(1027,1085484072456282306),(1028,626472622171621152804904214728),(1029,38690238463189494440665117),(1030,38688024583653332080656413),(1031,316949224232560306155438866449),(1032,1117027414004408500),(1033,1139548160517701813),(1034,1103503418432487618),(1035,106115489988777),(1036,9335137992516784758978),(1037,8892402629997193986249),(1038,9335178535909889581244),(1039,9298086821201158496334),(1040,1085491220020134095),(1041,13892730926),(1042,8596759265629327523896),(1043,1080959577744744497),(1044,38690090871215907775381529),(1045,1080943079768596527),(1046,75566571580014598082756672),(1047,1139534415280013506),(1048,123709488226505),(1049,38690238422653799192199216),(1050,7084252354570109820987),(1051,1085491220020125890),(1052,118211594215559),(1053,995414828352340162),(1054,105562914799680),(1055,118761685573767),(1056,74962293218737005958660296),(1057,1103501219409232066),(1058,134705275699413),(1059,1013429227600052418),(1060,7084401006900703273116),(1061,1359929),(1062,118211594543239),(1063,1121520016837673154),(1064,1360019),(1065,4665429614691450528371359934316586),(1066,9150449853405299318936),(1067,1071984270166769799),(1068,7084387452663326171179),(1069,1013428127350177986),(1070,995411529817456834),(1071,133055471313042),(1072,7084401006900636123292),(1073,38690090848701209583083568),(1074,9187577558973267247304),(1075,1121515066820534441),(1076,8744779075131332714570),(1078,1085491219147604166),(1079,1597526),(1080,117657543163999),(1081,1035929630799093894),(1082,126455783997574),(1083,126455515340934),(1084,9039481123398356762680),(1085,12953493680),(1086,15101264077),(1087,136355885326525),(1088,136353267253343),(1089,123709555400917),(1090,113259496652895),(1091,623994322949643622496663617596),(1092,16308986022),(1093,1117016417008984216),(1094,14362984543),(1095,12953551017),(1096,72542670453353451890245776),(1097,38690090848701209247350832),(1098,4169459590705384308753),(1099,15436464275),(1100,106115221561517),(1101,12953518253),(1102,15101296841),(1104,72544146228911994165379216),(1106,9187316319954550644782),(1107,1080992019110232241),(1108,117660227199034),(1109,117659421892654),(1110,38690238463185095252992029),(1111,131955757547615),(1112,1094473127419191359),(1113,138551351058529),(1114,9187573055923462799573),(1115,1126033512673812693),(1116,4722659249284238802973),(1117,4058765633059384066127),(1118,136905573990569),(1119,131949650640955),(1120,133605831098555),(1121,12349513875),(1122,123709823754385),(1123,38690127778220902934364222),(1124,37783433399996382519738430),(1125,4501523519625499467863),(1126,4243174525901812195387),(1127,138554371711148),(1128,36876591438814822623879230),(1129,127008023109779),(1130,8892402629997260972201),(1131,15503605895),(1132,16308961427),(1133,9187564047074940551344),(1134,132504104665233),(1135,1013429226861772953),(1136,9298244511517265076432),(1137,36876296263881448235851818),(1138,596759038582087010818897346733),(1139,32342566127358913182040143),(1140,16309403835),(1142,127008023134415),(1143,3579091739248066830368),(1144,38690127764698557099524143),(1145,900821639964467334),(1146,38690090871215907842564121),(1147,38690127778218153685532734),(1148,76171514199754417685233858),(1149,1126034063570518203),(1151,4058720597062305005585),(1152,9335178535360469106861),(1153,38689205319406831901343773),(1154,430850286501080689919161384992),(1155,1085498367583994025),(1156,38690090776634818377809945),(1158,1035925232752582790),(1159,139101174431901),(1160,38690238350587407785787421),(1161,130305081344173),(1163,11342651527),(1164,38690238445171796456489019),(1165,9224471048769685340372),(1166,7711315536895518933024),(1167,9187577559523492823249),(1168,9335178535360200933549),(1170,1126033512673747122),(1171,4612235491670747398173),(1172,38689205319407381657427993),(1174,7711315536895518933080),(1175,128106058088617),(1176,869297544769175725),(1177,113811130794000),(1178,13356171399),(1179,38689795687284131098124336),(1181,1035929631067586694),(1182,75264635363109005894017224),(1183,1121520017039089872),(1186,130307229155533),(1188,106114818842790),(1189,38689795628729639025442895),(1190,9187550532427432263849),(1191,1071984270166999209),(1192,1121527164602957993),(1193,1126036812349587637),(1194,589329584920792352575284904130),(1195,8781690634858375987335),(1196,1121530463808970968),(1197,16711688358),(1198,1139547611231781084),(1199,1126033504149856307),(1200,16308986040),(1203,9335178534809706602674),(1205,1080992019110232231),(1206,75264487744112721684529319),(1207,9298280541963484373200),(1208,1080992019110232248),(1209,76171551124784806201295058),(1210,38688024583653881836445721),(1211,38690238350587407987507232),(1212,8006463442074871758880),(1213,35667259750294327170621519),(1214,423388948615217211),(1215,123709488275666),(1216,9335151513212613828821),(1218,8154037394664548073504),(1219,8302030243049848242370),(1220,15101239504),(1221,76473561196237732485595330),(1222,6604483882421530288210),(1223,9187564047075276284112),(1226,136905573990593),(1227,4722803380417381130272),(1228,138005018468536),(1229,549492487027908690),(1230,16980533486),(1231,38690127764705705535979582),(1232,9187573055923462873301),(1233,101167016583337),(1234,8892402621749313249456),(1235,4612231017211802476632),(1236,36876185524866912287866959),(1238,1035946675981107400),(1239,7158147446950067503250),(1240,1458311),(1241,14363033811),(1243,4612194984015730270287),(1244,589328979830612178112855212226),(1245,4722929468561154244640),(1246,4501487490828413321295),(1247,126457998590099),(1248,1135043461982617778),(1250,1044962122311327951),(1251,38689980141206372327481406),(1252,133605092802707),(1254,16779190503),(1255,5071206589102670890961840435322954),(1256,1071971074416672966),(1258,38690127764709003466760254),(1259,4722929499351238246456),(1260,9298244511517264969932),(1261,16779108559),(1265,15503655081),(1266,5132068673496956502495927029375180),(1267,3579091739248066830361),(1268,9334921799940642766894),(1269,16779190479),(1270,106114684657821),(1271,7121253957153112432775),(1272,132506252443855),(1273,15503655047),(1274,123708816728209),(1275,127008023134343),(1276,4888650045273050192476414616731680),(1277,810743601982406702),(1279,1126034063570124883),(1281,1089997567889662126),(1283,9187347845151943131182),(1284,4888650036809388863586282358145084),(1285,292188609947429304022713688143),(1287,1080970025119195280),(1289,13020487826),(1290,38690090857708407898202174),(1291,36876480744838482845556810),(1292,38689980177243966513332286),(1293,6825871803763126566944),(1294,38689980177243965640654907),(1295,38690238463189494776291388),(1296,15637946537),(1297,4243174525901812154442),(1299,35667554853156912508887110),(1300,4501487490828480503887),(1302,3579091739248066830365),(1304,12953551001),(1305,14430126215),(1306,589328979941319664702833901762),(1307,1135039612752437449),(1308,302092130261716851470801526863),(1309,1139532215182966941),(1310,65289926908632508301795402),(1311,7785075489943191248970),(1312,16242082003),(1313,127008090284233),(1314,1085494518957662409),(1315,950326597893455963),(1316,132504104698001),(1319,1071983720075436198),(1320,1085498367919333575),(1321,1085498367919333552),(1323,6530723898583639613472),(1324,1139544311555875029),(1325,38689795628729638756933664),(1326,6825871803763126665248),(1327,127008090284167),(1328,7933054826979652026503),(1329,1507475),(1330,1085491220020101314),(1332,1135039612752363721),(1333,38689795628729639025369120),(1335,136902151209136),(1336,9335178535360469369037),(1337,133053390569618),(1338,1089998115900113031),(1339,9187564044324886380738),(1340,1121515618656944322),(1342,589329584920792354225089265858),(1343,1121515617918664857),(1344,136902151110809),(1345,76171514217785310546993368),(1346,76171514204273961841959128),(1347,9298280542513911234761),(1349,76171514204260216671240372),(1350,38689795628729639024959505),(1351,139104932921525),(1352,12550717587),(1353,136905573990581),(1354,1135041812513849533),(1355,136904768684201),(1358,7084346957107501006992),(1359,1013427025824710702),(1361,127008090284239),(1364,9039481125597178724412),(1365,35667554925223303713710150),(1367,118761685901447),(1368,9335174029561080512725),(1370,1103497920874348738),(1371,9187564044322335940742),(1376,16711688380),(1378,995414828285231298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142613480d907e5 0xabc28bc9330c11 0xa42978387054e 0x5f443389fa8c23) (w 0x83c10980f709b6 0x35c02482348da3 0xc7c2d2873380e2 0x15ac30886d10c36)) (q (w 0x182a308c6170426 0xc5430846d18632 0x27ea18ac61d0c1e 0x161409f86118322) (w 0x84406a8387055e 0x281a3edc0290a5e 0x145a435c8a503b2 0xe2c1c38091054e))) (q (q (w 0x14bc3ed85690b86 0x145e30b856b0052 0x161415780970719 0x281c0d5813f0b4a) (w 0x16923edc0290a5e 0x227e30d831f0332 0x21ac108856b0fb5 0x185c0148517113e)) (q (w 0xc56307861d062a 0x23ba28bc32b061d 0x1064419456b86ba 0x1576272855c8fb7) (w 0x8c2419c1290409 0x2732435c36506c2 0xd64516489f89f6 0x23ae25b8a1c9147)))) (q (q (q (w 0x274247ec4f71399 0xb9c241490b850e 0x49c4dd491585de 0xb7a495c09b1247) (w 0x5bc290493385ce 0x250627c85229273 0xf424a1c0ed0239 0x22741a24947817a)) (q (w 0x25960d3821292c7 0x25a60f381a3041d 0x15024c1c13f13d9 0x264e20f899183fa) (w 0x21a4d5c1e7041d 0x9b401149b5809e 0x121206fc04d01be 0xc3a0aec15d093a))) (q (q (w 0x3ac0e2426d802e 0x272e05e811c9387 0x11724e9c0530389 0x12e418149dd81ee) (w 0x277e07283fa8607 0x135a4f0c0b90219 0x3941ff49fd9506 0x2c409987c29403)) (q (w 0x14ec29f810c940b 0x283602087ee940f 0x2134508c85f061d 0xe7c1dc424d849a) (w 0x28ae12e8254944b 0x292e1888a2f8616 0x622526c12d1375 0x115c26b4a55818a))))) (q (q (q (q (w 0x1fbc46987e894cf 0x2642d8437986f2 0x1fa401e887694db 0xde61bc87ef141a) (w 0x164a3f4c08f1171 0x4a40938697057a 0x6240c881668fdf 0x92c1ec48b98316)) (q (w 0x29ee1228230941b 0x33c541c1670309 0x2a2653980cb0166 0xdba54cca110621) (w 0x2a6e290851f051e 0x161a550c1290e29 0xe7c1da4aa58256 0x2944134830e954f))) (q (q (w 0x9a41564aad88b2 0x2a5628c8a94855b 0x28aa559c0e50361 0x28ae188830b002e) (w 0x2ae6544801514e5 0x2aee00a801707b1 0xc2a55ec0570615 0x14b438a4abf85da)) (q (w 0x42605c81089587 0xf42563c0fb0825 0x54c0d84ac987c2 0xe641b087428363) (w 0x2b3627c851c9597 0x17ba567c40f0a45 0xdf44468a63007a 0x14004887095a3)))) (q (q (q (w 0xe261c4872e95a7 0x3fc5694ad586f2 0x2b44082893a95a7 0xf41be85ef00a6) (w 0x90439c4ad7911a 0x62c05c8a0695b3 0xf41be85ef00a6 0x2b4c22e4a07911a)) (q (w 0x22bc0c882110572 0x47c093812b0c7a 0x10cc0c580cf140e 0x14c568837915ae) (w 0xdc2c8803d0bde 0x9f2503c37d111a 0x260448d4ad1850a 0x1b3a4c0c49909ee))) (q (q (w 0x1b3e503873d06fa 0x23ea234c39f08d1 0x116239ec4f90932 0x2b4e2178a0787d6) (w 0xa7248cc5491231 0x155452d4ad78472 0x2b7648a891a95b7 0x1ad256fc0d509b1)) (q (w 0x8e414f4ae18aae 0x14fc29a873495c7 0x18a43c986328e6b 0x191a572c5a70c3e) (w 0xfd2573c59b0272 0x142b243f589f2 0x4d4097800495d3 0x47407980ec95d7)))))) (q (q (q (q (q (w 0x2bbe00285e295db 0xd32578c0050bdd 0x1fe2579c53f0a6a 0x9dc5794af58922) (w 0x28c050811c95ef 0x17f257cc0b7000a 0x284c08e4afb84ee 0x2bf6169899a9427)) (q (w 0x1cd257fc00915dd 0x274c509473584ee 0x2be60048af89603 0x11aa580c0e91601) (w 0xba41704b0385a6 0x2c1e15587da960b 0x2c260ea835b0ab9 0x1322585c0090bc9))) (q (q (w 0x2c2a586c5390a5e 0x4cc5094b0b800a 0x30c0c54a138862 0x2c1e2978b06961f) (w 0x1bf2502c4311409 0x1792588c485124a 0x10c408e4b138076 0x117c1458414962b)) (q (w 0x9dc31e4b1788b6 0x2c6e01d80ae9633 0x11a258ec39f11c5 0x58c58fc6470922) (w 0x190429c853502a6 0x62c0cc81a10c92 0x2c5401d80a29643 0x222458f4b238266)))) (q (q (q (w 0x2c7e30181fd0c3e 0x14d4444846b0c8d 0x2c4c3014b258a72 0x14d45898b1e964f) (w 0x2c840c581530a72 0x66432081a10c92 0x2c8602a8b12963f 0x13ec30f81fd0c06)) (q (w 0x13fc0bf8b110912 0x1244323848f097a 0x2ca658f82190332 0x14f429c82390771) (w 0x14e429a84668773 0xc4441c8a2e9657 0xee431d8b2b05a2 0xa5405c8641073e))) (q (q (w 0xbbc010806c8773 0x122402786fd045a 0x30c5908b13006a 0x13ec30f81fd0c06) (w 0x33c1dc86471622 0x2ca458f817f097a 0xee627f81990432 0x20e601e80410195)) (q (w 0x2c7c06783b90c72 0x68432443b98332 0x187a1dcc1990772 0x324301856303fa) (w 0xaa41c64a2f818a 0x14f415488ba963f 0x6645174b298a7e 0x1ba430f4b2b8772))))) (q (q (q (q (w 0x62c0b183a48dd3 0x180c21a8b1307b2 0x18ea596c63703fa 0xab4597c63d05a6) (w 0xf5421683f3164a 0x12440c5815307b2 0x2c9632488890c8e 0x158a598ca4f04a5)) (q (w 0x22241d28b25002e 0x2cac31b81a1033a 0x66430f81990772 0x2c964288b128773) (w 0x2cac1dc81fd0c06 0x8e431d43b98332 0xee43214b2b8c82 0x5d40e243b98332))) (q (q (w 0x354067811c9667 0x19045988b2c966b 0x2ce613b829e966f 0x2bf259dc53f0a7a) (w 0x8e459d4b3d8a6a 0x2c84525863b1677 0x30c32080410c72 0x7f43018643018a)) (q (w 0x7f43018b250332 0x13e459fc61f0c7a 0x6641dc864b0a8a 0x2d0e17482de9683) (w 0x18ea40ec81d0955 0x179c408830b1606 0x191c29c8535091e 0x2cf431d45e782a6)))) (q (q (q (w 0xbb41af830b0c7e 0x6c0364b4586a2 0x2d141b7823111be 0x147c3dc8b05081e) (w 0x67458585e70a42 0xee432586370342 0x2d0431e86470a86 0x10c4209401b8332)) (q (w 0x148428f80eb051e 0x3aa2f3c5430e0a 0x148c07a84130862 0x179c2a1822f05e6) (w 0x2d140d084aa968b 0x1dc00d81c50bce 0xee4325856300f6 0x6e5a085430332))) (q (q (w 0x5b40bc85e70389 0x6641dc864b0036 0x2c2a00dcb410a86 0x6c0ba81e3033a) (w 0x6e0cc83b90c96 0x158c1dcc0151111 0x66459f81990036 0x2c362488b0c8037)) (q (w 0x2cca59fc40b1409 0xb444cd4b3382da 0x12a640e84a89337 0x207615482af0cd5) (w 0x2d061ab83590bb9 0x2d16314807b0be1 0x18bc315880f0b0d 0x7e429e852f0c66))))))) (q (q (q (q (q (q (w 0x28ac5718624901f 0x14fc29e80c50c56 0x6c0fc80410c46 0x189c31682770316) (w 0x1ec02980550c46 0x2b8e00d81f90082 0x14842fb835115ed 0x275c32f84f903c6)) (q (w 0x12ac036865b0626 0x1dc01088c100be 0x89410f82290ed2 0x2b42fa85e30bd2) (w 0xd40208ae3014e 0x7e40c6852f0076 0x6740d081930036 0x13e4207851e95c7))) (q (q (w 0x237c4eb861d0fca 0x17c255806d0626 0x186c303818d153e 0x27dc515405f8c32) (w 0x2cf4305899b0fcb 0x186402f860f06b2 0xf400780151112 0x6740c985350a5e)) (q (w 0x1ec3d9860d0342 0x7ec37a80770b86 0x1eda02fcae30036 0xd6459e499b8076) (w 0x7ec01d89fa95c7 0x17c05b80090f6a 0x6e0ce81930036 0x1ec0e089b10145)))) (q (q (q (w 0x7f45a2405f8eda 0x3140214af78c1e 0x23b441c4b3d9456 0x17144818626968f) (w 0x2d2629f852f1207 0x14bc5a481fd1209 0x2342d249058a7e 0x2342e24b498b86)) (q (w 0x24145a481fd0b4e 0x9c02649058626 0x24423813f0582 0x1db40c8890515ee) (w 0x6c009830b00ea 0x2d1c51580c5167a 0xc44029818b019e 0x28ba009c7b700aa))) (q (q (w 0x28ac06280130dea 0x1540c580cf168e 0x1212009c7b700a6 0xd2a013c5430afa) (w 0x16c2482c53f0a6a 0x1ba257bc68f063e 0xab41f846e98dea 0x2d1e3b9845e967b)) (q (w 0x189a5a5c2ab0539 0x2d36311862d1652 0x374156842d07e5 0x62c24083d507b2) (w 0x29d406489f704a2 0x5b40c54b4f8006 0x6c37481ad0186 0x2d4e01d86e896a3))))) (q (q (q (q (w 0x7ac5774b55832e 0x140a0843895df 0x11fc03e89ef0a8a 0x22e401e803b0fca) (w 0x6445a780030316 0x540098b5516a2 0x66c5a948b98026 0x842009c0131172)) (q (w 0x15c404f48b981e6 0xa34043409f8152 0x292a2b8c365072e 0xd400649ef85b6) (w 0x1ec3db4b4f8076 0x266e03d899a96a3 0x13544e24b538026 0xbc3db4b559546))) (q (q (w 0x5c50887e496af 0x2d663db8a11807a 0x2d6e173888905c1 0x1a425aec35d1211) (w 0x2d065a085cf06ba 0x132a40fc81f0cd9 0x15e25afc5390a5e 0x2d6c1874579863e)) (q (w 0x1ec00b80150622 0x2d6e009807b0f6e 0x2a625b0c0f101d5 0x10b410c4a9989f6) (w 0x2d9643e837496c7 0x126428f4b67872a 0x14f4297844296d3 0x2db6176837496d7)))) (q (q (q (w 0x104a5b7c1d7041d 0x148428f8b71851e 0x2dd60ef81c496e7 0x27fa4bbc2af12ed) (w 0x8b41ba49ff891e 0x2d043eb4b778456 0x2d065bb889c8faf 0x140a5bcc1a90425)) (q (w 0x2dee20185350a5e 0x2df627d8055090d 0x2d725b8cb710a41 0xf425aec53f0a5e) (w 0x8c25bfc4fb074a 0xdba5c0c2c1058e 0xbcc51d82890e72 0x2e16134896a9707))) (q (q (w 0x25b25c3c4d909b6 0x2e1c25682ef045a 0x110e20f844292db 0x2cd605880ed1669) (w 0x2e26214812910c5 0x29a25c5c1dd0419 0x29a611682250ee6 0x118240dc42d1035)) (q (w 0x2e0c2914b8d87d6 0x10b422d4b838a3e 0x13d41a54b8f87c2 0x118421683f09723) (w 0x77c28f4b9388ba 0x279a0efc4f9094a 0xe4a4f3c38306f2 0x5d426c4b958ee6)))))) (q (q (q (q (q (w 0x8c25cbc4a50a4a 0xbcc5b34b998592 0x12dc1d94b9b872a 0xc3c0018254973b) (w 0x7c42904b9f85c2 0x2e8e13483f29743 0x117a5d2c4d501ba 0x66c4984ba7885e)) (q (w 0x1e6c14289d09753 0x1aea3cdc54304ae 0x1e2e3c5869d0aa2 0x1c7e459871f0c7d) (w 0x2eae51d81f30a49 0x60a3bbc4f70eed 0x1f443074bad8336 0x2ebe00d806e8fa3))) (q (q (w 0x2ec6319831b0b4d 0xfca5d9cad70cdd 0x44c1094bb584ca 0x19ea009c0130312) (w 0x1043308af304ee 0x6bc1a880130ce6 0x168c18d85f495e7 0x31407f87c2976f)) (q (w 0x14c03a818b0fd6 0x15140cd8513176e 0xb3c09d84310426 0xe6401d8041006a) (w 0x2ee6189839510fa 0x4ec09c8041059d 0x6bc5798bb90422 0xc4c1ca887d0732)))) (q (q (q (w 0x79c0f48b7695e7 0x13725dcc191041e 0x245db4bbb8336 0x3dc5dc8aeb0bda) (w 0x2d025dcc20f0426 0x2403a812f0ebe 0x1d7c5db87108ebf 0x2eec5dc81910076)) (q (w 0xe5457982650026 0x2bce0d783130732 0x245dbc0a10311 0x5f407b8aeb016e) (w 0x66c26d820f0426 0xc5c18d85b29773 0x16f418c869a977b 0x4c3404bbd977a))) (q (q (w 0x19d418f85ae977f 0x2ef45df80131783 0x6bc1898af31772 0x2bce0cb82128027) (w 0x4e0098bb9826a 0x67c31d831b0c91 0x2f0e05d818916a6 0x190441c8ad70c71)) (q (w 0xe641528b25018a 0x2d4c31d83190c7e 0x2c9629f853d0626 0x21f41ca82651029) (w 0x2c8418548158732 0x136c40a84dc9643 0xc64324863f16a7 0x2c94590863b0636))))) (q (q (q (q (w 0x4c31b85a91786 0x59a009c1f90626 0x2c860b9847900ae 0x191a1dbc239076d) (w 0x14e427b8643154e 0x1a02592c1f90a7a 0x2e425decbbd1782 0x9dc3574bc186b2)) (q (w 0x16b418c86609787 0x2f1e0b98182978b 0x2f261858b210309 0x1a625e5c7b70e21) (w 0x8325e6c5bb0632 0x14925e7c12f03da 0x2f46117835f0826 0x186c18d83df0c15))) (q (q (w 0xe6411882651776 0x181c1898a9f10fa 0x22945e4899497a7 0xc7c18c861b0c16) (w 0x1ba42d28bd30c1e 0x14bc0d783130026 0x35c4fd401383fa 0x83c10980f702f6)) (q (w 0xc4c3748baf00e2 0x89401048a58036 0x1c402880350142 0x2ec061801b175e) (w 0x6c1898189030a 0x4c0fe81af114a 0x8ac46f87188027 0x22962a5892a80a3)))) (q (q (q (w 0x2da2495c12d0881 0x1bec3544b6989ee 0x14d44de4bc98b2e 0xb4c32b8bd38a7e) (w 0x10432688c10cb6 0x2840538711043e 0x2f563b4807b16a2 0x18a5ebc4350a89)) (q (w 0x15542214063958a 0x28762588a1c97b3 0x53a5edc8470731 0x15025eec7731702) (w 0x10943794bdf884a 0x8ac117834297c3 0xe9611083a497c7 0x1b3a2bec2210af9))) (q (q (w 0x3ec2fc46cf85f6 0x1d9e3b383788bf3 0x2c1254ac2f31529 0x10ac3c84b0580aa) (w 0x263e216898e8f23 0xde2562c21d1589 0x15344dd473f8e7e 0x1f6e2a487da97cb)) (q (w 0x5724d7c009135d 0xadc569415d89f6 0x1d762a3875c95a7 0xc0a2aec5490ab9) (w 0x10d44e5430386fa 0x2dfe2a18b7e9397 0x239a506c4331419 0x139c49348e786fe)))))))) (q (q (q (q (q (q (q (w 0xa5e1bf8296924f 0xca5f3c4b9144d 0xde418a403384c6 0x29ae2aa8a6a862b) (w 0x2e224efc4f313bd 0x151c4eb4b898a9e 0x22b627488ac93af 0x29d25f4c4eb0879)) (q (w 0x155c5264a758006 0x15ae049856a949b 0x27525f5c547118d 0xdf41a749d58aaa) (w 0x2fbe1bb838c97db 0x15125f8c1fb0215 0x155c5844bf38862 0x2fd62a8838e9613))) (q (q (w 0x15d24f2c4f713c9 0x13d44c84bf783f6 0x2fe62a385409323 0x1ff24fcc55313f1) (w 0xddc1c547fd885a 0x26be05b89ae97f7 0x29aa5f3c37d17cd 0x5945be4a6b86f6)) (q (w 0x277e21289de82cb 0x228a5bec54f17d1 0xdec56d48a386ee 0x248e2a6892295b7) (w 0x27525f4c4e317d5 0xdfc4e3437b86f6 0x26ee2ac89ba938f 0x2fda4eac37d144d)))) (q (q (q (w 0x15643fe4a278aae 0x286625c8a188ffb 0x12be49284af0909 0x2bf25f5c0c314e5) (w 0x2be44fd4bf786b2 0x183a5fec45d01fe 0x9a42c283990552 0x3fc2308b9301be)) (q (w 0x10bc4fd860901fa 0x65c0cd8bfd0862 0x84c108887b0036 0x186a5ffc2a503fa) (w 0x14bc0c6819b099a 0x9c41fc4c018a72 0x301605d89429807 0x301e0c881e90419))) (q (q (w 0x167a602cc0515f2 0x3b2604c6710552 0x303608e8c0b81ea 0x303e57c81910419) (w 0x30460cb819115f1 0x1792609c22b0829 0x2c942a24c158016 0x1ba406286410172)) (q (w 0x117c1ed81f9035e 0x10c4152845d181a 0x2c965ff81af0dd2 0x5641f881950309) (w 0x105620a8b0b0456 0x3141f8884f0731 0x1ba40618c150176 0x1d7260ac1f9035e))))) (q (q (q (q (w 0x9a41cc4c1783a6 0x179420a840d182a 0xd42c482a90c7e 0x18e406280bb0186) (w 0x117c22e8041181a 0x6bc3748431054a 0x10565ff81f9164a 0x2c9629f852f070d)) (q (w 0x14fc29e8ad70c81 0x1ba40208639082a 0x293a5ffc1f9035e 0x62c1298163074a) (w 0x1045ff80c5165a 0x1ba421881f905f6 0x298a596c003035e 0x7e4596863b16b6))) (q (q (w 0x7e40d786e91626 0x174c39a8686965b 0x61239ac69f0d26 0x65c3084bff82de) (w 0x6c5a4838e8c23 0x4c29f852f0426 0x183c0fe8b2d082a 0x84c2b482109693)) (q (w 0x59c00180ca8ad3 0x21ec5964c158312 0x306e0cd82129833 0x116c52980c507e2) (w 0x2be407980ff023a 0x1a9a60ccb2d1832 0x84260ec6710472 0x2cb45798b2d1832)))) (q (q (q (w 0x222c16280009833 0x2d6c0cb819b17fa 0x84c108887b0036 0x306459681fd0a5e) (w 0x7f460c85691692 0x84c5964569965a 0x2d6c56b860a965b 0x10bc3098609165a)) (q (w 0x14f42b4842d0862 0x105620a81fd0a7e 0x1f0a12ac255061d 0x15a621880c50176) (w 0x18ea596cc1307e1 0x2d265ad864115ae 0x12325fec0c5170d 0x8e45a54c1380aa))) (q (q (w 0x10401a86390b12 0x30660b1818a9697 0x14f45a54c1f9626 0x6bc37481f90a7e) (w 0x6140628b489697 0xaac29f853d0316 0x10431c80350b12 0x2d260fc81af0dd2)) (q (w 0x18ec1d28b4b166d 0x19140298b48966f 0x6bc3748b13082a 0x2d2e60d8b4983f2) (w 0x622610c0b70141 0x2342e34c2397fa 0xf4452783f2984b 0x14e429786fe984f)))))) (q (q (q (q (q (w 0x47445c8b489853 0x22e60c48b491822 0x120a608c03b0add 0x87c11481ed0dfa) (w 0x29cc01d80a5135e 0x21ec42881970316 0x2d2c0d782130422 0x22e42be85431692)) (q (w 0x1cd639a86669173 0x1aea615c8c30011 0x2d22616c6a707ba 0x1d642d14c2f8426) (w 0x30c62b7855f0bea 0x8a416783450731 0x17c4050888b044a 0x30c641c8c31006a))) (q (q (w 0xe5c1cc851316d9 0x144e3af888b059e 0x1a4c33a83b70cc9 0x151428986970d96) (w 0x2e429e85390422 0x2d6c61880751072 0x3140c6801b0322 0x2d2c5a480bb0186)) (q (w 0x30bc01a811b082a 0x2b5c33e43b79172 0x144e29f853d0cd6 0x144c6148bb3177d) (w 0x4c0d7853f0a7a 0x3140c68b5b1072 0x10545a58b490176 0x20e439a88b9185e)))) (q (q (q (w 0x30c403a83b70706 0x3140c6801b16b6 0x10545a580bb0186 0x16721dbc8b9185e) (w 0x1acc33782ab006a 0x222c4c383968a27 0x1662365c00b0ebe 0x1b2c34b82a9006a)) (q (w 0x30a4154c2a50cd6 0x63406180131862 0x20e42898b5b0322 0x22e410980c50176) (w 0x10545a58b49076e 0x1b2c15386928a27 0x30c428982a90cce 0x6445ad88390036))) (q (q (w 0xedc1528213031a 0x2ec5a48b4b082a 0xaa645c80c50186 0x8bc17482cf0725) (w 0xc545a443b7845a 0xaa40fe84ff082a 0x1b2e2ae86148a27 0x222c000889d06a2)) (q (w 0x84400d8b5b038e 0x2d2429785130426 0x2d2c15484150c2e 0x7b4308441583fa) (w 0x105430e82130422 0xaa60fe82a91692 0x83a20ac0131649 0x4fc4f485138c22))))) (q (q (q (q (w 0x161439ac315028a 0x1d7e1c1843b055e 0x53a39ac3830e69 0x180c21d8611092e) (w 0x20e60fe82a903f2 0x26d400d82f700b9 0xd642e1890f010e 0xc541a885250c1a)) (q (w 0x2d407b80f901f6 0x1d7c20a87351072 0x7e430182a90706 0x1f6a20ac43b03fa) (w 0x1d7e1548735823e 0x182412e843313a1 0x1d7c15282ab0732 0x2d6c44580010c2a))) (q (q (w 0x180c297819b0036 0x147a3afc1fd03f2 0x4c29c84f710f2 0x83c0cd861b031a) (w 0x7f40fc86030a5e 0x150c1d283ce9073 0x12ac4ea851f0466 0x187430688390c32)) (q (w 0x66c5ad860b0ebe 0x4fc07d820f0b0a 0x4c29c80b501ee 0x7e430183db0552) (w 0x14bc20a860f153e 0x125c4f4475f83fa 0x7e4301820f0552 0x71c365483983fa)))) (q (q (q (w 0x184441c861d041e 0x1b2e0fe81f90c06 0x4113849717b9 0x1b2c1a88397113a) (w 0x183c54f875f0c22 0x180c154852f082a 0x83a20ac1fd03f2 0x27ec30886cb97fe)) (q (w 0x185c308c141028e 0xaa40fc8603082a 0x20e40fb441583fa 0x6bc154820f01ee) (w 0x1d7e0fe81f90c06 0x7e430180131801 0xf8426c401383fa 0x180c365875e9073))) (q (q (w 0x105400981fd03f2 0x83c07b84de8ebf 0x180c3af82a91356 0x105400981fd03f2) (w 0x180c30882a8882b 0x1b2a26fc1fd03f2 0x125c15446118322 0x1b2c44c89fa8d97)) (q (w 0xaa40fc86030c22 0xf74009461183fa 0x180c308819b0c36 0x185c20a861303f2) (w 0x2daa009c1fd09be 0x2820fec2a9023e 0x18e220ac1890186 0x4c0fc84df8082))))))) (q (q (q (q (q (q (w 0x2d3c08988508c23 0x44c42885e88d97 0x1b2c155803b0082 0x1992365c0130552) (w 0x2fb23afc5930556 0x5cc0c2487985a6 0x2ff40c1489989b2 0x1ada45cc15b093a)) (q (w 0x7f24c3c6a307ba 0x242af41fd8d96 0x275609a812f15d6 0x224f4c6410322) (w 0x242fa4a9f8322 0x6440cd8ad7800a 0x4a575c0d5025e 0x2cda592c1f91626))) (q (q (w 0x2cde0fc80130082 0x2cda598cb3107b1 0x62c0b1800316b6 0x4c1548b25022e) (w 0x190c36588e6822f 0x2bac0898116964b 0x2ff208bc0130552 0x6240618a4b1642)) (q (w 0x10ec00981af030a 0x2cdc592863a966f 0x18f41d68611052a 0x2954320461183f2) (w 0x192400981f90c22 0x17d2308c11703f2 0x2c966158415000e 0x2cde003876d0e21)))) (q (q (q (w 0xd441ac83970be1 0x170459b82d3120a 0xb3c45c89ab0aca 0x89c02080b70bde) (w 0x30ac20a8007044a 0x4e408b843b164a 0x4c3088135025e 0xc0c33a41178552)) (q (w 0x26bc0c546118d0a 0x7f41ee89e9018a 0x4d4097811703f2 0x62245cc2a90026) (w 0x4c45c89058226 0x64448248b98552 0x22e600982a91172 0x14bc52a88930c81))) (q (q (w 0xaa408f81f90a7a 0x45c45c86cb0026 0x62c06286408d97 0x6b40fe816d07ba) (w 0x22e4365801b01aa 0x12f400982a903f2 0x2a7c0c44117822e 0x7f627b8966835b)) (q (w 0x62a365cb5b0309 0x2c2c589811302b2 0x45c32281370266 0x7e60fc82a90026) (w 0xec08981ad0add 0x7e409d8135025e 0x4e08b82a90026 0x2d7a08bc191041d))))) (q (q (q (q (w 0x9dc1fe41ad863e 0xaa60a08ba883f3 0x224e05a80eb0f91 0x1d7240bc147102d) (w 0x13ec0e248b986b6 0x259e0b08b10920b 0x240254fc40b0a45 0x211a588c40b0952)) (q (w 0xaac3ed4b2586ca 0x1c9c2488ae8966f 0x2d2600280090bea 0x2d2e0028009014d) (w 0x2825afc157135d 0x2db605b8b6b8012 0x12b25d4c12f1261 0xe7c23644ad85d6))) (q (q (w 0x1ad424886b09767 0x176c1ad868e977f 0x28d410d82a297bb 0x2fb61ad855c946b) (w 0x2a3629f852f1519 0x2412600c1d50ab9 0x71c2ae490582c2 0x30be5af81849853)) (q (w 0x2ef41c54c31817e 0x30d627c851e9867 0x97441d4c378952 0x20ee18583110eda) (w 0x30d21fdc39f07f5 0x12aa5b8c4f916e2 0x2dc427c8c3702d2 0x2dc600a818882d3)))) (q (q (q (w 0x30da5bdc49116f5 0x2c5a61cc16901f6 0x3045af4b2d965a 0x131a61dc1850312) (w 0x27fc2824c3d8636 0x10445dd49ff8696 0xe2a61fc3ed0823 0xe8c26e4c41862e)) (q (w 0x35c0384c4389b2 0x1045984c458426 0x150c623ca75018a 0x67c5a54c49874a) (w 0xca41cc4c4b832a 0x1400485a2989b 0x2400285f6989f 0x314e07489d298a3))) (q (q (w 0x315600480050145 0x66c0cb8b4b095d 0x2400285e898af 0x6d600981b498b3) (w 0x316e21484250d3d 0x317601480130c01 0x317e25b839f12f5 0x277a630c01317c1)) (q (w 0x13e40e24c63873e 0x14050818298cb 0x319e05b89af0012 0x31a610781e903da) (w 0xff2635c49909b1 0xff627980e5084a 0x31b633282770d09 0x31a4637c14716f1)))))) (q (q (q (q (q (w 0x135c1c8851c98d3 0x31c4251877298e3 0x31c622d84610a86 0x135c25185151729) (w 0x31d639c839a98e7 0x31a2632c1dd18c9 0x21741854c698336 0x13bc275862c90bb)) (q (w 0x17d42a88a1498ef 0x4c2b285f10bde 0x240028379084a 0xe544fd8c5115fe) (w 0x4ec0a081791022 0x31a446a845b0a4a 0x31e627b84f90a86 0x2b5a63dc5510a81))) (q (q (w 0x15444844c7d8322 0xde431485a71213 0x3206631855e98ff 0x2400289090be1) (w 0x31f40cc8191189e 0xd642f7490986f2 0x1463ec5c10be2 0x17c2641c1910012)) (q (w 0x68c642c009000a 0x164c2e880890b66 0x1704048800c990f 0x322e00480051913) (w 0x3236048808d0afd 0x242464381911915 0xb404349099906 0x2841e88c80805b)))) (q (q (q (w 0x314405b8aff15d2 0xb40bb8009000a 0xe5c1bc8c5d1212 0x3540a5813b0bf2) (w 0x10241088401074a 0x150c6348c790816 0x116a484c4f709f2 0x31e62a182090a22)) (q (w 0xc7c2a88379070d 0x320615283510706 0x320464282c50e71 0x64405b8c4f15ae) (w 0x50446a8c690332 0x2424287845908b6 0x157a46ac54318f2 0x83a484c009000a))) (q (q (w 0x245744c7983d2 0x298c0f48a8295d3 0x13dc46a84f9041e 0x2a0e1bc854091ab) (w 0x2462640c2bd174d 0x7342ae49198026 0x4c0d94c838d2a 0x322e0948200990f)) (q (w 0x1e3a647c2ef0df9 0x2d4a648c71f094a 0x12c0104b53867a 0x9dc34f404b84ce) (w 0x324e14e829b0472 0x325641586bf0c89 0x325e2c58ae10401 0x2e6e1ca850d1735))))) (q (q (q (q (w 0x326621584250cd1 0x326e2ab85530d65 0x237a64ec40313bd 0xcac2e683650c9e) (w 0x32860bf811c993f 0x88410f822912e5 0x1d9e3b385449947 0x1052652c161090d)) (q (w 0x4fc1084ca78f96 0x8e4213829c9953 0x215605a88549957 0x6d24c2c5591309) (w 0x1eec2a04cad89ea 0xebe1d7843e8f77 0x8021dec48f0779 0x6345134caf831a))) (q (q (w 0x10fc25f85029963 0x12fe20c8918887f 0x1c42281cabb1661 0x13041014cb3805e) (w 0x130429885048983 0x32d601d87108983 0x80a65bc11f17c9 0x4cc2f64cb98026)) (q (w 0x4c2a04cbb826e 0x32fe0098a82997b 0x2e02660c2bb0731 0xe64661c39506c2) (w 0x331e4fa88df198b 0x1732664c27707f1 0x163c388808f00ea 0x333601a803b1997)))) (q (q (q (w 0x333e246892505bd 0xfde28383f70699 0x1dca668c13b0421 0x7ac2f64cd39342) (w 0x7ac0d385ec99ab 0x335e4b482110426 0x25a409a812f0bd9 0x79c66a4cd799ae)) (q (w 0x12740d284da99ab 0x336e5de84ca99b3 0x321a4bbc54912ed 0x74c5f64cdd83a6) (w 0x7c40f985ec97db 0x19d42ac8a5699bf 0x1ac00887f694af 0x1fde0ba817b00de))) (q (q (w 0x19e2670c5590409 0x4c3694ce38836 0x33962778cbc8da7 0x2182673c40b0bd9) (w 0xfac5a3486181fe 0x1264013854499d3 0x1e1c532402789ee 0x33b603a871099d7)) (q (w 0x4c3ff4cef8076 0x258e4b1839499e3 0x21a679c4ef197d 0xcd45c04cf585e2) (w 0x257267bc395072e 0x1482013c02710c2 0x23aa430c4f70932 0x22343dd4cf98842))))))))) (q (q (q (q (q (q (q (q (w 0x267e4cf867a8f77 0x33ee1cb85f90a49 0x339c67ec4311669 0x33fe0d2820e99cf) (w 0x2f92680c1ed0bd9 0x4c52e4d038252 0x137417788e49a0b 0x1e2441c842d162e)) (q (w 0x1e2633c864f0cfa 0x277a472c4250cf5 0x9dc1fe4d07873a 0x33b2684c40307fb) (w 0x342e2e6858f005e 0x8c2686c0930136 0x343e22e87cd051e 0x1182688c42f1119))) (q (q (w 0xcf4147829101be 0xb2c1cc8397109e 0x4a4093867d0b1e 0x6d2689c64f023e) (w 0x1f6c33d4d1589d2 0x2f7e0098bde9a2f 0xe5c1cc8365109d 0x346e15287da9a33)) (q (w 0x1c4468ec03d1119 0xe941e84d1f80ea 0x156465e4d21885a 0x19d42ac8cbe9a47) (w 0x34962048230997f 0x19ea693c4a3100d 0xda448d839d13be 0x12645b488610802)))) (q (q (q (w 0x7a46804d2989ee 0x8bc45b856c9a03 0xe5a695c4f7045a 0x27c44464d2d8596) (w 0x34be408839493e3 0x19f2687c2ed1a1d 0xae422f4d318282 0x34d62158cbc9a67)) (q (w 0x1ce269bc1c7190d 0x17269cc45504ca 0xa2c4da8525094a 0xcf41998571051a) (w 0xd9c68c8395109e 0x193c0e381cb0b9a 0x26d61d283d4851b 0x33bc2e680930acd))) (q (q (w 0x34ee31286750026 0x32fe31284e9197d 0x130269ec27712f9 0x32fc33983571a1a) (w 0x73433a85590026 0x182c47286810c4a 0x3ba472c6831a76 0x321a65fc0130866)) (q (w 0x734274818502a6 0x23940c686250d06 0x6540cf85ec91cb 0x117c2068a769a77) (w 0xb0c5cc4a7788ba 0x19f25ccca770587 0x15646824d3f9542 0x189434181cd0cea))))) (q (q (q (q (w 0x28242ac891c9a0b 0x19cc1ab89bb023e 0x13a433a855906f2 0x24763128683039a) (w 0x19ec504c0e50369 0x13a448e84310c16 0x24763128683039a 0x163c0d088d91965)) (q (w 0x247404c809b0b5e 0x10526a0c8e50cea 0x350e101818d11b2 0x7342ac80130c9e) (w 0x351634186750c4a 0x18946a28d030c15 0x35066a0867d0d06 0x16bc0d087470309))) (q (q (w 0x19d40098d410132 0x189434181cd09d2 0x73452b474791ca 0x2ff252bc6250d06) (w 0xd5c68281891552 0x73433a85590ce6 0x19fc47286250d06 0x247648e860b0e8e)) (q (w 0x23aa52bca570c75 0x295c68287890852 0x19d42ac83790026 0x1d1c33f88e50c4a) (w 0x1564550863b123a 0x189434181cd0cea 0x23aa3a3c63b123a 0x1f1c5ef47898026)))) (q (q (q (w 0x2e1c0b9896c923b 0x6845318cb294af 0x26404d85af0b1e 0x19d431d88e50e8e) (w 0x15a62b48b148e8f 0x2c52463c8c70cfd 0x13dc62448e581da 0x19ec21086790a8a)) (q (w 0x19d42ac8cf09553 0x231a659c625031a 0x19ec4ce8aa909e6 0x15641bc86250026) (w 0x1d1c31d86810cea 0x2eac40685cc9a0b 0x339c22d8a5309a2 0x6340ca8d3b1976))) (q (q (w 0x156431280130c9e 0x294e3e38540901b 0x58c16f4ce789ee 0x12142b08483122a) (w 0x4c5298d418932 0x108410c862509e6 0x351633d8a550cf2 0x29546a28ce70cf1)) (q (w 0x203433d8aa909e6 0x1894009867d1a0a 0x18ec33a855906f2 0x33c4312480d8e8e) (w 0x12c433f4ce78ab2 0x147c23b818a99e3 0x3b41d280f309ee 0x31408e8c0d184e)))))) (q (q (q (q (q (w 0x4c0774d05966a 0x189427985591a8b 0x32cc6824d478832 0xde431d867b1a8e) (w 0x203421d87470cea 0xde46a34cb38c16 0x32cc33d8a550cea 0x32ce305880d0c76)) (q (w 0x15846358269114d 0x21841348a3a914f 0x3282682c56118d6 0x328624c87770e0a) (w 0x3284475c8eb0cfd 0x10640c68d3b0ffe 0x1ffe31280130ab2 0x8643ff84f711d5))) (q (q (w 0x18942ac80130cf2 0x26123ffc67b0832 0x149401c858f055e 0x1c2455d84d11662) (w 0x30340798b69074a 0x1ffc0628ce7023a 0x136a3ffc18d1a76 0x2a3c25283ef04d2)) (q (w 0x4c5298678930b 0x13cc1bc899d0c4a 0x1ffc52a84190c4a 0x182c4068cb30cf6) (w 0x18ec33a855906f2 0x3744a747ff8e8e 0x253e2ba867c901b 0x2e22650c15b03f9)))) (q (q (q (w 0x287433f4b898802 0x15641bc8d44943b 0x18942798cb38cea 0xea2673c67b084a) (w 0xa064ef83ff0502 0x6d26a4cc610c49 0x352e31280e509e6 0x116c1e884011a0d)) (q (w 0x117a683c3e50182 0x8c2164c3e30592 0x148c2908409093e 0x71c0e585cd1476) (w 0x18946a584f70c9e 0xbdc25542c98592 0xb2446342f7810e 0x352408f81270b1e))) (q (q (w 0x19d42ac83790026 0x19ec21284f30d02 0x3182164cce70c4a 0x189433e88c78252) (w 0x18ec33d82c919cf 0x34ea164c7ff0e8e 0x13dc24c8d051202 0x17345298d498c9e)) (q (w 0x4c38a81c70396 0x352e31284f30852 0x4c27b8a5d1a81 0x1894279891d0c4a) (w 0x19fc1cf828094bb 0x17340548d490aee 0x29740e381cb0392 0x3946a581230242))))) (q (q (q (q (w 0x10a433d821909e6 0x18942f586770cf2 0x2a621d84ff0ab2 0x2e3c2058d070bd9) (w 0x2a3c3128715023e 0x2eaa090c67b07c2 0x263c52889551a4e 0x25441e785ed0816)) (q (w 0x72c2e68d29074a 0xf845478121038e 0xde4312864f0152 0x23aa054c6750ab2) (w 0x34ac48d41218026 0x48427b84990247 0x107c32786790432 0x231c33d41c98cfa))) (q (q (w 0x2a631280a90cfa 0xb22084c1090311 0x1d1c31d87ff0152 0xf9c19f84dc8153) (w 0x343405442818342 0x19f2054c63b0cea 0x182c21884351a8e 0xcfe2168d3e8593)) (q (w 0x189427984171965 0x15dc2168ce68aef 0xde433a867b0592 0x15de05d81888593) (w 0x19de66f85eb833e 0x19ec27984171a45 0x2a431d83790c4a 0xd4453547ff8cea)))) (q (q (q (w 0x1ffc3e38027118f 0x198433c864f0cee 0x1d1c1648435086e 0x10c433e863b0cea) (w 0x156409040278152 0x2182090c6790c4a 0x19840138121118e 0x10c421a84370cfa)) (q (w 0xb241bc8675082e 0x9e31d87470152 0x71c00981b10eed 0x156433c8219123a) (w 0x182c07282c909e6 0x2a433d8625004e 0x18ec1bc86750e8e 0x182c2ac81c7067e))) (q (q (w 0x19d40548625004e 0x34ec63541218c76 0x12645b48901088a 0x19e40e4891d0a86) (w 0x6c633d862509e6 0x15d40c681290211 0x4840d8842d0cfa 0xb24013860b01ca)) (q (w 0xde431280130cf6 0x1d1c31d86750ab2 0x19d468680a9082e 0x4c36c40278c76) (w 0x5bc0ba81828153 0x19e4376899e8243 0x1a0c2a684e90026 0x29520d8c63b0c4a))))))) (q (q (q (q (q (q (w 0x7260098203031a 0x1a0c0d881cd0a9a 0x22320d8c63b0c4a 0x182c0d882c98082) (w 0x3940e68d148363 0x6c431d86250cf6 0x344c5f241b18d06 0x15146a184fc867f)) (q (w 0x7342a680130c9e 0x111631d86250d06 0x111419fc33f0c15 0x1a0c013863b0c4a) (w 0x4c67c44458362 0x4c55485408cef 0x33bc2e647478c4a 0x154c3a347ff8396))) (q (q (w 0x13bc34084b10c76 0x11144ce86250cfe 0x12c44ce867e8e8f 0x13d42a980130a82) (w 0x111433d8625084a 0x1d1c305863b0d02 0x311c33c47478ce6 0x267433f83a50cee)) (q (w 0x19de222867b0c4a 0x4c463cd1317c1 0x189431d86770c16 0x19de01387470cf6) (w 0x32ec2f6840b18e1 0xe7c1da83db151e 0x2e406280bb0cf2 0x54c0c543b58c9e)))) (q (q (q (w 0x19fc1da828d0366 0x13d431d8013133a 0x1114339867b0c4a 0x231c30541b3804e) (w 0x14ac2ab867d0366 0x4c33d86770a52 0x1d1c013863b0c4a 0x213c69d877a8367)) (q (w 0xed632784090816 0x262c10c82c51035 0x19de32784991302 0x48a3a3c6ed0f75) (w 0x1492091c4990c9e 0x17341b38963108a 0x6ca3ddc1c70396 0x47c56142c98592))) (q (q (w 0x223415c845d108b 0x6cc339873f0f76 0x189431d8027088a 0x19f40948ac2918f) (w 0x19cc39f87bb118e 0x1114013863b0c4a 0xb26164860b0366 0x18943ff8cb90c49)) (q (w 0x1cfc2d7818f0a5a 0x1a0431d84450ce6 0x21143de47ff8366 0xf4120825f0396) (w 0xd9c39c835f0b9a 0x102415c89d113e2 0x182c4a7888d0c9e 0x1cfc2d7818f0ffe))))) (q (q (q (q (w 0x18ec31280130ce6 0x6cc2968445004e 0x28d2164c2c90d02 0x2b54446452d9806) (w 0xb240d984450c9e 0xb2621687468367 0x330a19fc431067d 0x11164fa8d19109e)) (q (w 0x17345f2812d0b1e 0x193c33d8403115a 0xcfe19f867d0a9a 0xb043dec84f0729) (w 0x9c19f86728fff 0x18ec31286830366 0x1ffc1cb41b18362 0x4c21782c8867f))) (q (q (w 0x154c312867309ea 0x10dc3a342c98d02 0x19cc27a8013086a 0x32fa3a3c6810aa6) (w 0x1ffe3408553082e 0x148c1fec40107f9 0x71c0e585cd06ce 0x19ec3ff86611542)) (q (w 0xb2433e87470c16 0x9c31d86810aa6 0x13d40d881b30a86 0x294a164c6250ce6) (w 0x19f409186790aae 0x48e218857d086a 0x13d420b85430026 0x200433f47478ce6)))) (q (q (q (w 0x19ec33b827701ca 0x10b41da86610cf2 0x6cc20b8027085e 0x189433984f50362) (w 0xcfc1638738876b 0xa3438a467788aa 0x182c1da867d0aae 0x18ec31282c90e8e)) (q (w 0xed60d881b3004e 0x48e20b85430245 0xb240918d130c15 0x4c33984f5076a) (w 0x6cc013863b0c4a 0x2e2434041238362 0x19e4561828d0f76 0x1cfc21b84330c16))) (q (q (w 0x344433e8673111a 0x6cc013863b0c4a 0x22320d8c1230362 0x19f4094860b086e) (w 0x6cc09181b11a22 0xdc2c741238c76 0x1bc41a28c9f011e 0xae41cb870f1312)) (q (w 0x6c631d8123004e 0xa3c142898f1469 0xae41cb81b1109e 0x6c6013864f0e1e) (w 0xcd40d9c0950b5d 0x34b41ca8a650b1e 0x34f433d428d8c9e 0x3462164c6730c4a)))))) (q (q (q (q (q (w 0xb221dac3610ee6 0x48c013828d06a2 0x6c60d886610c76 0xb14045870d0b5d) (w 0xa341b387390b9a 0x9c31d81b10c9e 0x345c34141b18246 0x19f40138397054a)) (q (w 0x6cc2c7428d8362 0xe54327833f067a 0x182c094828c8367 0x19f4091863b199a) (w 0x1d0c330428d8362 0x327c1b082c90732 0x25404785af0b9a 0x48c31d80270c9e))) (q (q (w 0xb24330433f86a2 0xd4419f858f006e 0xcfe0d08b528593 0x2872146c2c90519) (w 0x182c340841f133a 0x18940098ccd0366 0x19f42ab8123004e 0x6c6146863b0362)) (q (w 0x163c0d9c2c70e19 0x1734045808f0b5e 0xa340d883670e72 0x48c013863b0c9e) (w 0xf401b8cca8363 0x48c31d81b1111a 0x15c427a8d368363 0x62c034867302a6)))) (q (q (q (w 0x10c2e6801516e2 0x237c2c782b1011e 0xe5c312864f19ee 0x9c0918ccd072a) (w 0x22c685428d8c76 0x18ec14685af012a 0x99c036428d8246 0xd9404183990462)) (q (w 0x193c2e68c9f06c2 0x154c645867c8107 0x6844398681085a 0xc5318851031a) (w 0x20c03f81cb00fa 0x18940098ccd0c16 0x18ec01381230362 0x19f4094858a8107))) (q (q (w 0x25cc2be8b630c16 0x1a040c7875d0cfe 0xb7c5c081cd1a32 0xd9c03a83610d06) (w 0x254045858f0b9a 0xa341a880830b5e 0x150c01386250c9e 0x9e091863b0362)) (q (w 0x5bc05987f70301 0x335465485ec8107 0x48e0138191032e 0x83c109814519a9) (w 0x612091c0270246 0x340465441b18336 0x9c0c881970bda 0x84c0a28d0084cf))))) (q (q (q (q (w 0x99e0138267041e 0xa3637787c50d3d 0xb2635584230cd9 0x15c627284e70d11) (w 0x1ada2c5c4e30d19 0x17ba377c4b50972 0x1f5c1c547478dce 0x1f161f28c808f77)) (q (w 0x162a3fbc4e713fd 0x3dc5c7458b89ce 0x13b434847ff81fe 0xd5c31e48018d72) (w 0x21ce1d28956908b 0x231e21184190cd5 0x1662475c28d0a81 0x207640e858d054e))) (q (q (w 0x199a2c5c58b1001 0x247621588018852 0x20024a7c35d1519 0xd0a400c54111e2) (w 0x136c26c82ed04d2 0xfb40a4845e92af 0x32642a04963857a 0x267e1f084dc9303)) (q (w 0x27c62d481fb0b49 0x246a4ffc0b718a9 0x13c43554a1d8932 0x316c2a04a5389da) (w 0x19a4275866c94bb 0x24de0948936951b 0x25e2550c81d071d 0x49c5f84aa986a2)))) (q (q (q (w 0x10ac20f866a9587 0x18fc0fd860e95ab 0x1ecc0fd85e496a7 0x2f861ab8bee9713) (w 0x2fbe35a83570d15 0x300e2cf83570b21 0x311e2eb81d50d69 0x13722adc55b0ae5)) (q (w 0x156431d45738fc6 0x7543ae4c558cea 0x2a7e0f98a9e98e3 0x1a42659c1cb190d) (w 0x1bac2a04cbb89d2 0x177e2ef85ce997f 0x332e110821b079d 0x294c34484eb0d19))) (q (q (w 0x80c2ba8c4694a7 0x14004800c8aeb 0x333625184da988f 0x1aa039c02100e5) (w 0x3440c4405b80b6 0x32ee27a8cba99bf 0x612673c4b10cd9 0x33e60c98cef82b6)) (q (w 0x1a123e2c1490f89 0x7ec2a04d0789ea 0x24c04d85809a17 0x1bbc67886809a1b) (w 0x1a4427886ae8ddf 0x1b22b8c57119e3 0x157a688c2ed05ea 0x100c3354d138016)))))))) (q (q (q (q (q (q (q (w 0xd645354d158cd2 0x1400485c09a2f 0x19e425c86a29a47 0x7ec10247c78f8e) (w 0x14004856e840b 0x34ae04985ca9a53 0x34de35783570d11 0x1c25d9c4b91765)) (q (w 0x127426c4cdf99be 0xc0e181863c9a77 0x116a69fc409131d 0x13bc30f4d4181fe) (w 0x2bfc2798c509a87 0x18c427986aa9a8f 0x51c4d74d4998ee 0x333a6a5c1dd02d2))) (q (q (w 0x19a26a6c9af0012 0x18ca6a7c62309e6 0x1326315862f0992 0x354631980e50d59) (w 0x354e31984f30d59 0x35560f681e915ad 0x355e05a81e916e5 0x333a23ac4750619)) (q (w 0x2f7c57f4d59935e 0x17ec2ed4d5b98a2 0x357631986ad0d76 0x18d26afc4e90c59) (w 0x1ad26b0c4f309ca 0x1aa26b1c5550a96 0x15026b2c62f01ca 0x2d40a74d678dde)))) (q (q (q (w 0xa9c3ed4d698166 0x2a96552862e9ad7 0x1c6a6b6c4b70d3d 0x32ee2a0871b9976) (w 0x35be27784e90d71 0x35bc31a84e30c61 0x35c625a866e9adf 0x32a26b9c41f0add)) (q (w 0x5041064d7583b2 0x16e404c86449aef 0x16c427a85a69af3 0x245a58d589af7) (w 0x2bc60048af09ab3 0xe12514c4f11451 0x27fc6324d7d832a 0x25c2c749ff96be))) (q (q (w 0x25c2c04d7f8b5e 0x32a2646cc8d0b42 0x1bec5f74d8183da 0x1a0a5f7c38b1806) (w 0x34a26c1c5bf0632 0x17b26c2c13f0296 0x1f5c3ae4d87896a 0x362e0a28b789b13)) (q (w 0x33406c823b0821 0x30ca6c6c1970166 0x65c38b4c338fae 0x363e3ed8c508e2f) (w 0x1a1a6b8cd710cc1 0x1a9a6c8c6730976 0x19ca6c9c6830976 0x17326cac68f096a))))) (q (q (q (q (w 0x19ea6cbc5db096a 0x357425a85cd0bf6 0x172a6ccc7490ec2 0x2ba26cdc5ad011a) (w 0x24b422e4d9d97d2 0x1aca496c0ff0fae 0x175a6cfc67d096a 0x192a6d0c5b9011a)) (q (w 0x50440e4845908a 0x4fc1054da3827e 0x36965ef8c508417 0x31426afcd611abd) (w 0x1dda4f6c5d513da 0x13cc3174d61935e 0x2d8c4b34da78d52 0x36a627d88e912c2))) (q (q (w 0x36ae31584f30d3d 0xc426d6c2ef0615 0xd5c5354daf879a 0x36ce1e181889b63) (w 0x36d60c889af18ad 0xc426dbc1eb0415 0x13640c48db9878a 0x26664cc818508e6)) (q (w 0x150c0a08d410419 0x36f617784889b77 0x36dc10781e71841 0x3706144836c9b7f) (w 0x370e31584b30c65 0x86262bc19118ad 0x66c4b38dc58792 0x58427d81851112)))) (q (q (q (w 0x17fc6ce8ad69b8f 0x12c425986a29b3b 0x372e27e89cc9b93 0x1ada6e6c4fd13d5) (w 0x12dc25f4dcf896e 0x3746258859c897f 0x292a6e9c4fd0a89 0xc02b8dcb1b9a)) (q (w 0x1ac26e6ca730316 0x19c26eac6b517d2 0x15026ebc66d17d2 0x3943574dd99b92) (w 0x290c3704ddb8c6a 0x1aca6eec24b063a 0x1adc35286ad097e 0x2f2a25fc6330d76))) (q (q (w 0x2a226efca730192 0x37864df8a730032 0xaa60cd82a9185d 0x30be6e48dcf0d49) (w 0x1aca6e4cdd70cdd 0x9a45454dcf9baa 0x55c20883ef045a 0x1502545c19b030a)) (q (w 0x65c4f14dd5985e 0x65c0598c3e9baf 0x37241538dce987f 0x339e673866e9b93) (w 0x19b26e7c4b70d41 0x35da6f1c667096e 0xf7c5c14d7783da 0x2e0e205814108c2)))))) (q (q (q (q (q (w 0x37964d7800510e9 0x13dc6f281ed1705 0x2cf43b68b631942 0x2e0e4ce842d18d2) (w 0x2dae05b800516d5 0xd1a6d9cdb318d5 0xc4412e83c714b2 0x9ec5b94a598616)) (q (w 0xc4412e834684f7 0x3345af4b738616 0x2e2e5c581850312 0x27326f3c1971bc9) (w 0x2c5a4ccc19b1332 0x37a6058814707ca 0x10bc398890b1725 0x30fc15447318496))) (q (q (w 0x25a40f58d288553 0x240508bac9bd7 0x37b605b89af000a 0x2f7a6f7c96903d6) (w 0x3ec0a74df1896a 0x37d60be8ac09be7 0x2eea6f7cdef041d 0x5f45374df787c2)) (q (w 0x3645404df99ad2 0x37ee4b484111bde 0x32a4b6c96d0311 0x35bc6ea4dfd8032) (w 0x305660a81849bab 0x37fe3158bdf0d3d 0x38063198bdf0d59 0xf42701c1451a45)))) (q (q (q (w 0x82a702c0c101b2 0x764701420b83b2 0x380e107821303ae 0x26ac10781eb18cd) (w 0xd0a703c42d1bd2 0x20e44cc8a370936 0x56c4d743439bee 0xe0c6194999830a)) (q (w 0x36ec23f8db89867 0x27344cc81850312 0x37de6468c329b73 0x10b46f48db91c0e) (w 0x83a1a1c3830686 0x319a577c9ab15de 0x83c10981eb028e 0x12ec33d4db99356))) (q (q (w 0x2dc40654e078d3e 0xd0c0828e098312 0xd0c05888028687 0xd0e6dc818502b6) (w 0x18d42e28b5d0c65 0x372a401c0130b4e 0x51c60a4b5d8686 0x374a6dcc9ab0426)) (q (w 0x8340b984d9089a 0x6144028c1502de 0x3752705c1051b72 0x36e46468e0b1006) (w 0x2d7462d8343020a 0x200e65e8afe8687 0x3812550c9db1541 0x175a5aec54308fa))))) (q (q (q (q (w 0x1a2a157c581055e 0x125c11a4db98aba 0x4141a18dd58426 0x1a8425d867c8687) (w 0x174c25d85cc9c0b 0xe3c48882ae9c17 0x167c1b986b4855f 0x161c37d862e86e7)) (q (w 0xabe15783729223 0x32341c18373977a 0x10446fc84d89c1b 0x383e5b88bb69bf3) (w 0x383a157cc8d055d 0x384e03a8e118eda 0x2da70ac8d91c1d 0x385410989ab028a))) (q (q (w 0x36641bd4db79b6e 0x4fc67781f69c2f 0xd0c6db820f0426 0x27ce4f98bb69c33) (w 0xe2c6d08e171b35 0xe0c5de87d70e36 0x384c13a81229c2f 0xbc2f180130aca)) (q (w 0x1d42b7841f00ea 0x35bc1a1802f11ba 0x2ffc0fb41239c32 0x1d7213ac213027e) (w 0x9d41074e1986ba 0x366a091c3430246 0x9d61c58da106f6 0xd0e6f780cd1501)))) (q (q (q (w 0x337e0388cdf0041 0x2b0454083430e55 0x8941148cdf0682 0x2dc45db815b0f6e) (w 0xd0e46c81850312 0x894114834100dd 0x2edc709816702e2 0x37ec03a818516e2)) (q (w 0x84c041872a82e3 0xd061a18171041e 0xd0e46c8db700f9 0x1c9c2e0815319b9) (w 0x35bc53181850bc6 0xd04017834302e2 0x1d1a091c3830246 0x34393831f012e))) (q (q (w 0x66c0cc85a30bea 0xe1a0b8c0750246 0xd5c0f582111b46 0x6443a48d95000a) (w 0x2ef40b8803d032e 0x48c0cd81990706 0xd0e64c8cba863f 0xd0c0098b4d0b0d)) (q (w 0xc7e18f8171007a 0x140f584a70421 0xd1c02e822b06da 0xc7c1878a3305ae) (w 0x66c0cc81910706 0x5c400b8075032e 0xf2c6de405d8246 0x1ab20b8c31116e6))))))) (q (q (q (q (q (q (w 0x12041ea431f8966 0x5046a082108687 0x1cae0018042894f 0x414619807d11a6) (w 0x66402e8c8d0336 0x234c3db47478246 0x32c4284b4d8086 0x17403e4c338006)) (q (w 0x48c0cb87471866 0x37c456b405d820a 0x260c66a89ed15fe 0x1d1e38d814b00fe) (w 0x2ef43a3892d0fd5 0x1d1e0a58a490706 0x241888583094d 0x1d1c5ab82db10a2))) (q (q (w 0x66c0cc8191085a 0x24b602e8123032e 0x66c65180ad1b69 0x308461349ed832e) (w 0x29c4f685431306 0x65c0cd819100ea 0x2bec3f84c21805e 0x4c317862d0c4e)) (q (w 0x308402280371c2e 0x66c0cc892d00ba 0x5c442840458246 0x2d5c0b182db05ca) (w 0x66c0cc8383008a 0x27b2022c05d0246 0x6640c887470a86 0x30cc5ab802f0336)))) (q (q (q (w 0x4140918197008a 0x32f42f1417180ba 0x1bb40b886c70e8f 0x1c6c0228c3316ae) (w 0x66c082805d005e 0x2fa2022c123032e 0x178c393805d8026 0x18ca0b8c5650bea)) (q (w 0x169c31a86310af2 0x1146e545798026 0x1e560f587948fe3 0x2f9c11980a107b1) (w 0x29d45de85ed15e2 0x2d2c57480b700ea 0x24b417d8dde925b 0x6640c880750f2a))) (q (q (w 0x24b621681970336 0x48c0cc819b1bed 0x2d340918383125a 0x24b6082804514ea) (w 0x27b603a8d7302e1 0x2d345de892d055e 0x6641c1810514ea 0xabe02281230336)) (q (w 0xabc496cc331571 0x1140918197020a 0x5c4214855e855f 0x5c2610c02f00ea) (w 0x3fc3e184171866 0x52c3f88c210fd6 0x65c0cd81051492 0xabc01780450246))))) (q (q (q (q (w 0x1fc601789ec82e3 0x35bc3eb803704e9 0xabc0b887f10af2 0x6641c18bbd031a) (w 0x114091819b0dde 0xc4c6e4838684eb 0x154469830b15aa 0x9d45ab87d7125a)) (q (w 0xabc0b887f10af2 0x6640cd8197008a 0xe0c0828123031a 0x48e6e388e8808b) (w 0x357a025c00f0095 0x13dc378417189fe 0xabe27d8ca484eb 0x241a378c1051929))) (q (q (w 0x5146c247f1885a 0x6de00981b691a7 0x23ea483c013124d 0x10d438448fb89f6) (w 0xe061c08caa8e13 0x2f0214cc37f0531 0x10bc4b1492786ee 0x22660ca889892c7)) (q (w 0x1f7a028c22500a1 0x69c62247df896a 0x202e2a5880a9783 0x25da431c54f10c5) (w 0x7ec364437786ee 0x25de2798ab28d93 0x1fb2559cc69187d 0xd7c4f247ed89d2)))) (q (q (q (w 0x259e27d896693cb 0xeda588c0b51621 0x13e461b43b785ce 0x30de0098c969843) (w 0x20a5efc4f317bd 0x8b4674408382ea 0x24de2158936987f 0x25ea561c42b1585)) (q (w 0x1544265497b8976 0x3256215810a988b 0x324a100c1fb0401 0x66c208437d86fa) (w 0x13ae2758bb28823 0x13025d9c4f91871 0x150c55d44c18a52 0xfde27283f69873))) (q (q (w 0x28a2431c41b10c5 0x4c4bb4a2986fe 0x127e24f89e492ef 0x24da4f2c225187d) (w 0x50c5cc49378aae 0x130629c84c09733 0x2d2421281ad17d1 0x313c2ff8ae915ae)) (q (w 0x375c0c6819118a2 0x30fe09182a9042e 0x30fc0dfc1bf041d 0x1eda61fc045139a) (w 0x6fa61cc07b1872 0x1144e68c3f0332 0x30fe5ad8540837f 0x2ba456b8e191a45)))))) (q (q (q (q (w 0x76c0eb81470bfe 0x85c1078213038e 0x2b5c5a48cda9927 0x6340cb81910332) (w 0xaa40df8c2f1926 0x11410b83830246 0xaa603d8b58837f 0x6fe0228123037e)) (q (w 0x2d2469184031015 0x162c6288d290bfe 0x19f45df87de9017 0xdca5acc5b90d66) (w 0x2fba1b9c383037e 0xc5c3884bbf837e 0xc4c038800f0bea 0x11403d8373177e))) (q (q (w 0x322400787f486e7 0x1dc1b98c8d00f6 0x22841094373808a 0x6fc08283731bf2) (w 0x1c9c21e856486e7 0x1ec2fa85f70ade 0x1dc3eb802f0b16 0x2dc4f9443d8706)) (q (w 0x84c0eb8d8d1516 0x82c21e8ac114c6 0x25840df804506e6 0x1dc7064373808a) (w 0xdcc0cc819b037e 0x6fc022843d008a 0x8420dfc3730336 0x315c0ec890501e2)))) (q (q (q (w 0xdcc0df84fb02c2 0xaa402241bf808a 0x1160228123037e 0x3ec0758d4b0389) (w 0x13e40ee88931842 0x16441ac8580837f 0xaa61c5857b0df6 0x31f43888afd0ac9)) (q (w 0x6fa1b9c3830ed2 0x4140ee82111582 0x8bc56341bf808a 0x35a413d84ab0952) (w 0xc4c3998bbc887b 0x125c10944a98426 0x7a40f688030e67 0x35243778045041e))) (q (q (w 0x1fd608287cf037e 0x37cc07c82f70a49 0xaa40f78211029e 0x3e6082838b06a2) (w 0x3e4154cd811005 0x4143e78d490dde 0x169a07cc383177a 0x352465e8587012e)) (q (w 0x66407c82a90f9e 0x1f3c3fa81970322 0x6fc02281051a92 0x107c67240f98dde) (w 0xaa66948aff15d2 0x84c0f481471ab5 0x17bc20f1aee 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8301953677456122576942),(2,98967590600839),(4,98967590600851),(6,80274013601808),(9,516155),(13,12416393279),(17,62871522110316104501043340),(19,117660630597718),(20,95663820357678),(22,66498447197157976588845200),(25,132505715466441),(34,9298028278252951027759),(37,14027128969),(40,132506252288153),(45,828761847775830152),(46,4612231017211601076283),(47,14429937835),(48,9187491977934554128578),(49,338961285274388450958775892590399424364738),(57,534850550051423518200243028102),(65,103915996782736),(78,531485236149411875),(79,282281160255261575416230772770),(80,106663836270726),(81,106664104706182),(82,106664641577094),(83,15234908294),(84,38690127764709004070862907),(85,106663970488454),(86,106664238923910),(87,106664775794822),(91,107214464712872),(101,1035923583082487942),(111,8597119583838369095820),(117,11678351531),(118,12483657899),(119,614087780615959448905094774846),(124,5030636817228073641798371002531887),(132,6788897249172207820842),(135,4058765615465050267686),(139,12953551029),(144,12685058214),(145,138554774134971),(146,544997684566941737),(174,1121529913046163637),(178,134156727574675),(179,1089973376486105234),(180,626472622208523625060424384684),(181,9298244511517264969931),(184,12483272827),(214,4464634536725028732953),(216,16711688370),(217,123708548259985),(218,67074236309546),(219,67074169126954),(223,73147133372141022529437743),(228,69821923019667123640688672),(231,563016481123033141),(239,1139547610761617589),(252,36876296268389995665547306),(254,1139544311555596466),(256,4722659249834531618863),(258,4722659249833994739744),(261,869297544769151121),(267,132504104689837),(268,1884387),(273,1121523315976560841),(282,8855306451275415355536),(283,1121523865061171369),(285,133603213639846),(291,118761685852295),(294,1089989321216376967),(295,1094498417932353582),(297,963883583378350214),(298,8486475169637231820934),(299,589328979830612178112720994498),(300,9187564043225576104141),(307,1139528365952344150),(309,8006823787225169404044),(310,14497276039),(313,76473450497752843868053698),(314,1130537113307701449),(316,136904298914002),(317,9335178535360401998001),(318,1671371),(320,136904701452441),(321,1040450275608510665),(326,16108011631),(331,4243215057748501389391),(332,481935193277063238),(340,40214015111366684178722667959272849455),(342,15638126793),(343,134156727763131),(353,1085484072456175761),(356,133054732320879),(366,133055269994707),(367,117661972979858),(368,133055135768722),(369,9224493566767822217394),(370,133605160050835),(379,42041723905313521536902282892158943279),(385,7084067686645966045206),(388,14497276099),(394,9298240000218438680622),(398,74962256325246109492125894),(399,136347428667495),(402,977399330331181209),(415,136904298741913),(416,76170591646363654898786448),(417,73450803871286449283686566),(425,596759038582105025218346549442),(426,136905574113449),(440,138553499295900),(441,599227663445258361094607421537),(443,4612194978517701885969),(444,1835103),(445,4501537040870077489214),(446,8485997719899022688335),(448,56630687957071),(450,1139547609419415733),(452,1139547610023583938),(464,968386083359834265),(465,1135041812513890484),(466,1982691),(468,13429788193594314162220),(469,76473782525630972838871234),(471,316948619769650501590033653808),(474,9187564039927443767453),(475,8855450582408893153424),(476,16308985991),(478,1126033512672960563),(495,14430118089),(506,1139540462862344379),(507,316950432936946928258344517675),(509,36876480744838482845556778),(510,8744238626131537256495),(514,8781627574567988461769),(515,4169401061505165893649),(520,9298280542513307066548),(522,106664977358994),(542,5132068674705845428602064933863568),(543,21270183535853054407774092759971364912),(545,4722875446807511826479),(546,1121520015293784209),(547,37782879889577884168896591),(549,1121523863249158325),(554,1139547610023592130),(564,36876591452328371157786674),(570,9039999095636198351046),(585,1130536013192077488),(586,8892366588004559020166),(587,12349481129),(591,9335147007962980720844),(595,1085498367650832557),(596,614090803299830715557805932633),(598,1135041812513841332),(599,76171551124784806201032882),(607,623996742129952887600302719070),(608,37783396511001936975593504),(611,544999334170386520),(612,5030631862444568640833098671931448),(623,105564860956736),(629,4243233078744013488178),(640,133605160050901),(641,8781690634858846077094),(644,1117024664621359281),(649,869298093853868078),(651,123709488152729),(662,323987033015425018749485356989104517898338),(685,13466420430076284846086),(686,563012083009683516),(687,126453636186214),(688,1139547611231617208),(689,105565666721856),(690,133050705952882),(691,4611978786491785805853),(692,9150670557824318562474),(693,4612122919274195460125),(694,626473226929687867000272519362),(695,131951194325104),(696,2064507),(697,616564265231515253681335664784),(698,5111761478491907553588130760482848),(699,12349464745),(700,623996742129709650333498073144),(701,1080949679992873053),(702,16040878255),(705,136355079839911),(709,16913416315),(721,83572682702872),(736,85771705958428),(751,386275981203973015234436005920),(752,900817243528568966),(753,102264380375098),(754,105562915258432),(755,1139544862183882923),(756,113259496652878),(757,16711540905),(758,963869287847886934),(759,9798991962),(760,123155101302880),(762,136349240836216),(763,9798991978),(764,15906513073),(765,563008781253206045),(766,62128917176394),(767,1135006073687965820),(770,4612231017210392862780),(776,8265105178570498179094),(827,1139547610023477393),(862,8264925050529462878257),(863,864786795631353905),(864,35893516906349038996672578884435828810),(865,126457662546031),(866,121510599205058),(867,131956831797359),(868,4722659247634904252433),(869,14429863999),(870,38689795484596856347164689),(871,778327),(872,7895990143215137570841),(873,4722897968105123438651),(874,8855473062466563088465),(875,1035925782508396678),(876,38690127764709004070862910),(877,38690127778219802952974398),(878,6161744005855139651682),(879,466995),(880,74962256325246109491986630),(881,76473782579687914745856205),(882,8855139778499468304443),(883,563003285842886688),(884,105565599940671),(885,1523835),(886,136354878636151),(887,136355683942519),(888,1080969473349263407),(889,4058765615465050275887),(890,102266258858047),(891,1094481374629748870),(892,517964540790104123),(893,4169401061505165950993),(894,1135043461982617785),(895,38690090871220856651710520),(896,4612231016111619637304),(897,1040437629479690415),(898,1139548161054187691),(899,38690238206454625577926688),(900,127558852821167),(901,68311392898444387619962926),(902,123709018415257),(903,132506252411087),(904,117657543163990),(905,968384431072116872),(906,4722659249834732945440),(907,16174817449),(908,132506252411081),(909,16912957563),(910,1008911882130563130),(911,138553499058305),(912,123158188269658),(913,86320656105530),(914,138552827412575),(915,138548264091772),(916,102265118572602),(917,113261375807632),(918,9298028310144627409052),(919,1139534415280070850),(920,5030634338627948937990485013037224),(921,12953518249),(922,797205861105492048),(923,1139534414675984537),(924,1139534415615557826),(925,1139548159443738797),(926,1139547611231699131),(927,1139528363737342043),(928,16778911919),(929,1013426478418354370),(930,8301989711202151415872),(931,460557825350881335811943284830),(932,1135043459901522039),(933,106113140949128),(934,106115489980589),(935,139101174358189),(936,15503605935),(937,1117015867252465760),(938,16711565465),(939,8301872586820950802490),(940,4464621029226963206169),(941,9298028306845622304814),(942,563016481593065532),(943,8265069165717538734161),(944,1117010367815278650),(945,105562109378618),(946,16980492475),(947,16778797151),(948,12550455386),(949,8781618567368733720777),(950,1761475),(951,1117025761380720704),(952,1089988770453708864),(953,1085491219483205826),(954,1085473625686343855),(955,1139547611231699122),(956,136352327803005),(957,76473745654665222408388792),(958,9298280537558256320614),(959,1117010363989803073),(960,9298172437973059895374),(961,1139547611231748312),(962,136352327802993),(963,136904298954965),(964,4722884457306845331515),(965,138555109933185),(966,136355549806721),(967,136354475802753),(968,1121524411997741135),(969,136904298733721),(970,132504104575133),(971,139104395731117),(972,116560917594261),(973,5091454329735688228371558630441094),(974,71939388256781089298251974),(975,12953264264),(976,9335174027911947329752),(977,127558852591791),(978,1134992872366907451),(979,8486340029205837258813),(980,8929061886975671803965),(981,1089976668779077696),(982,9297942725251046023214),(983,927847083804196911),(984,130857387450534),(985,95667310608430),(986,13020315782),(987,14429601926),(988,14832533653),(989,623989485401690742865248583712),(990,1121520017038999746),(991,8892402627796627202221),(992,118761685950611),(993,74962293218737005958398120),(994,1085494517682217105),(995,133056343752823),(996,1126006022265544874),(997,12550865043),(998,1085498366644265136),(999,16107552879),(1000,9150593984535890436142),(1001,123152752181295),(1002,123156980162656),(1003,138553498763357),(1004,38690238458686994794610744),(1005,563012083009585200),(1006,42041906565855799917329176297928507536),(1007,4722911482202070384665),(1008,12483526791),(1009,7084382987553988771984),(1010,118211594535047),(1011,6604483882421530288226),(1012,4722659249284238778385),(1013,9298010295746184970396),(1014,4722929492202868924445),(1015,67707557569739948162424879),(1016,132506655146153),(1017,1085498366039531569),(1019,5071204093573932203135918358093884),(1020,38690238436167345779466269),(1021,7711315545692685828144),(1022,41377110001477604666076760561070604320),(1023,1121528813870096557),(1024,569514682473901066757773705263),(1025,3772973896683362361718803778093150),(1026,76171218835662161023672476),(1027,1085484072456282306),(1028,626472622171621152804904214728),(1029,5111781311528573830034005146435681),(1030,1071983720075305129),(1031,5030631862444568712879144415256624),(1032,1117027414004408500),(1033,1139548160517701813),(1034,1103510016911671490),(1035,132504104698025),(1036,9335137992516784758978),(1037,1085497268072218825),(1038,1080977169931051089),(1039,9298248997517256466510),(1040,1085491220020134095),(1041,13892730926),(1042,8596759265629327523896),(1043,1080959577744744497),(1044,38690090871215907775381529),(1045,1080943079768596527),(1046,75566571580014598082756672),(1047,1139534415280013506),(1048,123709488226505),(1049,38689795484596856615723040),(1050,7084252354570109820987),(1051,1085491220020125890),(1052,1121530463808970936),(1053,121510464995532),(1054,105562914799680),(1055,118761685573767),(1056,74962293218737005958660296),(1057,1103501219409232066),(1058,1135012665723953216),(1059,1013429227600052418),(1060,7084401006900703273116),(1061,1359929),(1062,118211594543239),(1063,1121520016837673154),(1064,1360019),(1065,4665429614691450528371359934316586),(1066,1116998273120706712),(1067,1071984270166769799),(1068,7084387452663326171179),(1069,1013428127350177986),(1070,8154433776310325674178),(1071,133055471313042),(1072,1139547611231649980),(1073,544997684567400496),(1074,9187577558973267247304),(1075,1121515066820534441),(1076,8744779075131332714570),(1077,1013431425616593053),(1078,1085491219147604166),(1079,1597526),(1080,117657543163999),(1081,8929296115394223063175),(1082,126455783997574),(1083,126455515340934),(1084,549502382565417034),(1085,12953493680),(1086,15101264077),(1087,136355885326525),(1088,136353267253343),(1089,123709555400917),(1090,113259496652895),(1091,623994322949643622496663617596),(1092,16308986022),(1093,1117016417008984216),(1094,14362984543),(1095,12953551017),(1096,72542670453353451890245776),(1097,1126006022265544878),(1098,4169459590705384308753),(1099,15436464275),(1100,16712007861),(1101,12953518253),(1102,15101296841),(1103,133606837903547),(1105,436899197540114461),(1106,4612122903329330552849),(1107,76473745663680668939780273),(1108,117660227199034),(1109,117659421892654),(1110,4722929492202801815581),(1111,131955757547615),(1112,1094473127419191359),(1113,138551351058529),(1114,9187573055923462799573),(1115,1126033512673812693),(1116,4612231017210325729309),(1117,4058765633059384066127),(1118,136905573990569),(1119,131949650640955),(1120,133605831098555),(1121,12349513875),(1122,123709823754385),(1123,131955220668523),(1124,37783433399996382519738430),(1125,4501523519625499467863),(1126,4243174525901812195387),(1127,138554371711148),(1128,36876591438814822623879230),(1129,869293696008462448),(1130,1139548710609158337),(1131,15503605895),(1132,16308961427),(1133,9187564047074940551344),(1134,132504104665233),(1135,1013429226861772953),(1136,9298244511517265076432),(1137,36876296263881448235851818),(1138,8892168409827463495846),(1139,3948067152569081397327),(1140,16309403835),(1141,72544035255679487308447806),(1142,127008023134415),(1143,3579091739248066830368),(1144,38690127764698557099524143),(1145,900821639964467334),(1146,38690090871215907842564121),(1147,38690127778218153685532734),(1148,76171514199754417685233858),(1149,134156727894203),(1150,139104530342119),(1151,4058720597062305005585),(1152,9335178535360469106861),(1153,460560847443929816516740464672),(1154,133603280773290),(1155,562999985160208413),(1156,1035926881885814886),(1157,8781717646560535863494),(1158,1035925232752582790),(1159,139101174431901),(1160,594267439220693806283361828896),(1161,130305081344173),(1162,1126033512673779925),(1163,11342651527),(1164,4612217505313207337019),(1165,9224471048769685340372),(1166,126457662529583),(1167,9187577559523492823249),(1168,9335178535360200933549),(1169,4611978784841914384401),(1170,1126033512673747122),(1171,436899197137412125),(1172,38689205319407381657427993),(1173,38689795687284129957158929),(1174,1089997566144528552),(1175,128106058088617),(1176,869297544769175725),(1177,119311374639250),(1178,13356171399),(1179,4169450602749730758703),(1180,9335178535359059763379),(1181,1035929631067586694),(1182,75264635363109005894017224),(1183,1121520017039089872),(1184,1139540462862303419),(1185,8781487945385206186150),(1186,130307229155533),(1187,8781695141208057569449),(1188,106114818842790),(1189,38689795628729639025442895),(1190,9187550532427432263849),(1191,4612194978515822813201),(1192,1121527164602957993),(1193,1126036812349587637),(1194,589329584920792352575284904130),(1195,75264635291046463315312792),(1196,1121530463808970968),(1197,16711688358),(1198,1139547611231781084),(1199,1126033504149856307),(1200,16308986040),(1201,1121528812259319953),(1202,106114684625049),(1203,9298276039463032807609),(1204,106115020071065),(1205,1080992019110232231),(1206,76171514204273412018733236),(1207,9298280541963484373200),(1208,1080992019110232248),(1209,76171551124784806201295058),(1210,38688024583653881836445721),(1211,481918149437308975),(1212,8006463442074871758880),(1213,3948071662766516789327),(1214,423388948615217211),(1215,123709488275666),(1216,62264402626140304176562223),(1217,106114483200145),(1218,76473745650164369412497576),(1219,9150675058121249792105),(1220,15101239504),(1221,76473561196237732485595330),(1222,6604483882421530288210),(1223,1121528814205984976),(1224,38689980154717171209429039),(1225,38690127764709003466596399),(1226,136905573990593),(1227,4722803380417381130272),(1228,133603012214952),(1229,14429937839),(1230,16980533486),(1231,1121528813870317752),(1232,9187573055923462873301),(1233,101167016583337),(1234,8892402621749313249456),(1235,4612231017211802476632),(1236,36876185524866912287866959),(1237,106115221594269),(1238,1035946675981107400),(1239,98968060395688),(1240,1458311),(1241,14363033811),(1242,1089998668676251814),(1243,4612194984015730270287),(1244,589328979830612178112855212226),(1245,4612122903329330561056),(1246,4501487490828413321295),(1247,126457998590099),(1248,1135043461982617778),(1249,9224218816401005461676),(1250,1044962122311327951),(1251,4722897966455654572094),(1252,133605092802707),(1253,1040428282691272873),(1254,16779190503),(1255,5071206589102670890961840435322954),(1256,1071971074416672966),(1257,1126003273486385299),(1258,8486371567602402451558),(1259,563016481593032760),(1260,9298244511517264969932),(1261,16779108559),(1262,8892402629995650326701),(1263,486447590205251631),(1264,752161615071543343),(1265,15503655081),(1266,9187564047074537840816),(1267,436899747295928345),(1268,8486335537155981230144),(1269,16779190479),(1270,5111781311528573857047354291241007),(1271,8966153565948462915718),(1272,864786796167815192),(1273,127006613635218),(1274,123708816728209),(1275,127008023134343),(1276,4888650045273050160951217225138208),(1277,810743601982406702),(1278,9298280542513307295960),(1279,9334921798841533825192),(1280,36876296263881447094837295),(1281,1089997567889662126),(1282,9150670557827942441133),(1283,9187564047075276095689),(1284,549497982438301743),(1285,292188609947429304022713688143),(1286,1040455773166624934),(1287,1080970025119195280),(1288,133055336562823),(1289,8892204438074592411794),(1290,38690090857708407898202174),(1291,36876480744838482845556810),(1292,38689869474259875979255870),(1293,6825871803763126566944),(1294,76473782584192063122358484),(1295,38690238463189494776291388),(1296,15637946537),(1297,4243174525901812154442),(1298,35667554925223303646330918),(1299,508942495779250208),(1300,58830046847055),(1301,126458267320526),(1302,3579091739248066830365),(1303,1040437078246555711),(1304,12953551001),(1305,14430126215),(1306,71939572746743123132670154),(1307,1135039612752437449),(1308,302092130261716851470801526863),(1309,1139532215182966941),(1310,65289926908632508301795402),(1311,7785075489943191248970),(1312,16242082003),(1313,127008090284233),(1314,1085494518957662409),(1315,950326597893455963),(1316,132504104698001),(1317,1035946125889749126),(1318,4612194960923368357905),(1319,1071983720075436198),(1320,1085498367919333575),(1321,1982587),(1322,15503655087),(1323,623997044361407791257462661287),(1324,5132063721434420291585633725071512),(1325,38689795628729638756933664),(1326,69517957543828079224799279),(1327,127008090284167),(1328,7933054826979652026503),(1329,1507475),(1330,1085491220020101314),(1331,9187577559522083479729),(1332,1135039612752502985),(1333,508960090381475872),(1334,684600475714592801),(1335,136902151209136),(1336,9335178535360469369037),(1337,133053390569618),(1338,133056410632327),(1339,616566986126356214876518875309),(1340,1121515618656944322),(1341,8523364152535621886146),(1342,589329584920792354225089265858),(1343,1121515617918664857),(1344,136902151110809),(1345,8264717872852311588926),(1346,76171514204273961841959128),(1347,9298280542513911234761),(1348,8929260061855977717894),(1350,133054732394574),(1351,139104932921525),(1352,12550717587),(1353,136905573990581),(1354,134706416558269),(1355,136904768684201),(1356,1130521717259067538),(1357,76473782561663618685304988),(1358,7084346957107501006992),(1359,9335178533709792256157),(1360,5071196681952553910070912517603360),(1361,127008090284239),(1362,8855274904080005603375),(1363,35667554925223303713710118),(1364,8154438232074015719456),(1365,35667554925223303713710150),(1366,8892402629996120244425),(1367,118761685901447),(1368,9335174029561080512725),(1369,1121529364297031849),(1370,1103497920874348738),(1371,9187564044322335940742),(1372,1089997566144528530),(1373,130857387704455),(1374,118761685672083),(1375,121510465020114),(1376,16711688380),(1377,355820107844632593),(1378,121510599155912),(1380,9187564047074940698790),(1381,8302030247448096030877),(1382,1139544861982818491),(1383,9335178522163913654445),(1384,1810635),(1385,1121528814205788361),(1386,131955220668463),(1387,1116991675178483832),(1388,76473081499818775199408322),(1389,508960090113040416),(1390,9224471048769685364950),(1391,1121530463204548777),(1392,1135039056150757441),(1393,4243188036150669860893),(1394,6862729280156091236376),(1395,8929021365024385925136),(1396,1089970077414260850),(1397,869296444787777656),(1398,8781501461681713569958),(1399,58337533813955978582966330),(1400,98967590600794),(1401,12953452713),(1402,38690238458685343916318749),(1403,1116976276981891161),(1404,8781460923787441963176),(1405,508965588275257423),(1407,837768498281513018),(1408,619041957887140688030858600621),(1409,36876591452328370083913778),(1410,16242155731),(1411,37783101309046415134425105),(1412,4612194984015260295197),(1413,864790096045736000),(1414,37783396492999085888364600),(1415,11946811527),(1416,76473782579687914745594029),(1417,105564861513792),(1418,1085464278964977830),(1419,9298244511517264707756),(1420,864749957629435968),(1421,106664776032402),(1422,302092130261712345671345496106),(1423,38689205319407381053177873),(1424,134704335896755),(1425,8892204438074592379026),(1426,8302030247998388715677),(1427,105562914684974),(1428,3948040130970780164113),(1429,8486466149785069477952),(1430,5111781311226268844891118148878504),(1431,963875881091752000),(1432,71939609680763667063554182),(1433,1126002723596443818),(1434,1071958978312134825),(1435,4612194984014454849553),(1436,4058765633059384057926),(1437,3948067152569081389119),(1438,1117020816129319080),(1439,9335169526511208620205),(1440,138553566240924),(1441,121510397894802),(1442,123154295685178),(1443,72846562326919316359364784),(1444,76171477310752275358351477),(1445,124806650757288),(1446,1040449723100692614),(1447,11745247248),(1448,14429937798),(1449,1008911881324986431),(1450,9187519004480523329721),(1451,14429601937),(1452,5111781311528573983145394676039736),(1453,14429921343),(1454,9261360026717252886697),(1455,102816351092904),(1456,11879694507),(1457,16175194339),(1458,9298172444576304496796),(1459,1135030815652741276),(1460,1139547611231781052),(1461,98967590600871),(1462,810742502202335366),(1463,106115422945461),(1464,1507463),(1465,9150593985088197378200),(1466,9335178504020361101482),(1467,138553297805468),(1468,136902151110825),(1469,37783396492999086156800060),(1470,4612231017211802509404),(1471,9261310487122358526118),(1472,1013426478418247825),(1473,76473524293730838791962792),(1474,1080992019110371495),(1475,9187577558973266985127),(1476,864786795765743679),(1477,1139516821147680940),(1478,9187564045973885362352),(1479,1121528814205984944),(1480,423388948615282747),(1481,74962293209714411527602344),(1482,8892344074404938547394),(1483,9335174027362191507637),(1484,75264524673627466696597649),(1485,1130538211745661084),(1486,4243246590093725286470),(1487,599232500218713724553526886600),(1488,9335178535359059763357),(1489,1117024664621359272),(1490,131957033476281),(1491,1085495067505451184),(1492,869297544769167533),(1493,76473561164692741804105885),(1494,136902151127206),(1495,118757524668479),(1496,9150422813659485626426),(1497,626472622208523625060424384689),(1498,1117024664621293736),(1499,106664977121414),(1500,12953444521),(1501,136904768684225),(1502,1117015867252736089),(1504,118760209195161),(1505,1134975281925840971),(1506,7896134288640320413774),(1507,134702523916454),(1508,72540862316605871957409824),(1509,9798991958),(1510,8929233021562488823895),(1511,1139516820946280621),(1512,76473561182720885484126380),(1513,481935193411280959),(1514,842269348793991231),(1515,16779108527),(1516,4169432588351288246319),(1517,1013428127618662594),(1518,1116978477884440669),(1519,4722897966455855734831),(1520,4722929486155488034848),(1521,1008925627905581208),(1522,562985691509030944),(1523,517963990832963654),(1524,4612231017211601076286),(1525,1089973376150290567),(1526,4612194984015260246045),(1528,495431696360267818),(1529,16779190447),(1530,4464548966684519170080),(1531,4501523521274699767837),(1532,37783433413511580320776254),(1533,4722803382617142657056),(1534,9187577558970179903655),(1535,12685082805),(1536,4612194984015327404061),(1537,1134986277444886544),(1538,76473339610101375523217580),(1539,139101174407344),(1540,9298086833846011830353),(1541,15906324651),(1542,8781717634463827353766),(1543,71938207557056386496299176),(1544,131953140580464),(1545,1126033512673460371),(1546,73148498426729669305155752),(1547,4612231017210392829981),(1548,16308813971),(1549,16711688368),(1550,9298194954321929101383),(1551,1094480274312708160),(1552,76473708765686720051503284),(1553,1121530463741477039),(1554,7084252339176946802713),(1555,74962256325246109491724454),(1556,851249056633938012),(1557,101166613856403),(1558,9298276032309361516649),(1559,136355684073591),(1560,842274296932130951),(1561,126455515512979),(1562,1139544861982556347),(1563,76171181365643983679062064),(1564,1130530515231367355),(1565,127006143873196),(1566,4464634545523806363673),(1567,64986588676121421107019870),(1568,38690090776634818378260512),(1569,9298280542513306992820),(1570,4464643554371925901368),(1571,810742502202146832),(1572,9261355523119974400175),(1573,136904432885932),(1574,136904298914000),(1575,810742502202212376),(1576,98967590600810),(1577,9224218816400804126867),(1578,1008923977161121878),(1579,76171551102239317522006188),(1580,927840490828922958),(1581,15435948079),(1582,102266259095598),(1583,4243233079294843084879),(1584,58827831902255),(1585,4243237584543737667631),(1586,1139516821147631786),(1587,101167150760104),(1588,139104932995265),(1589,1139547611231748280),(1590,1008919573410086987),(1591,136905372475561),(1592,4612231017210392879133),(1593,626472924403071553963223089346),(1594,9335065929974407561410),(1595,12483256435),(1596,139101174431925),(1597,36876702141797263219605566),(1599,67706708771828323725033504),(1600,1085495067438088337),(1601,67704458093397201796997179),(1602,1008905284121591904),(1603,67074236309554),(1605,38689795484596856615796783),(1606,702645114417979425),(1607,1135043461982658745),(1608,1103505066894467201),(1610,355818458644340778),(1612,13825335343),(1613,136355549028417),(1614,4612194984015730008111),(1615,8302030247994227081244),(1616,139104530219189),(1619,106665178759343),(1620,106115489964177),(1622,50031806079018),(1623,6825871803763126665264),(1624,833228057832972320),(1625,549474892626935837),(1626,117659489419350),(1627,797205857883873312),(1628,4722659249834733010976),(1629,76169189401042688831897662),(1630,4722915986902753198139),(1631,6862765321050825408574),(1632,123709555335313),(1633,8302007725600795762833),(1634,1013428676434567313),(1635,1013416579323601041),(1636,36876296268389996135407695),(1637,130857454854339),(1638,1139547609419653304),(1639,9224466535823403532434),(1640,132504104698031),(1641,75264598474125007858049218),(1642,7896075762190894997590),(1643,7896075754493575372886),(1644,1121529912375124149),(1647,7969894260933338988678),(1648,3578961118364319481888),(1649,1035945569623597142),(1650,4722897970854976274491),(1651,1117025762320244814),(1653,1121528813467697346),(1654,117658281361494),(1655,16308961461),(1656,16912449659),(1657,8264717870653087006779),(1658,8117544790661948219532),(1659,1013430875457790097),(1660,16308936857),(1661,9335151503315935133873),(1662,1085469777194246313),(1663,136902151209141),(1664,9335016377732847435862),(1665,4612194960923368480800),(1666,76473745663655377353769117),(1667,123153557487675),(1668,37783101309053013278023727),(1669,38690127764707354199203887),(1670,702640713217089569),(1671,72846562277375322143342768),(1672,121510330310792),(1673,126456924520550),(1674,1080977168656080974),(1675,4169401059855294529565),(1676,1121520016233611421),(1677,941321049181347888),(1678,14362402911),(1679,117658281042006),(1680,1090003616545956006),(1681,810742502202245148),(1682,9335137999113586016450),(1683,76473745672688416541237442),(1684,1080962878159519856),(1685,7600761173241754034209),(1686,132506252443793),(1687,9150688575524651630772),(1688,7896075755594160406614),(1689,8892402627797768069296),(1690,38690127764698557099499567),(1691,138545579434077),(1692,9335174025712454312130),(1693,1121529913448792245),(1694,3948026620722459303995),(1695,9335174030110903369933),(1697,864793391291850816),(1698,614087780615959448905094774843),(1699,837768498281513083),(1700,16241868923),(1702,75566829861465321872130216),(1703,113262180917326),(1704,1116994970222714923),(1705,136351925100664),(1706,9335169500120178032760),(1707,9335178535360402038965),(1708,9224466529224052015272),(1709,3772973896683362361718803777962031),(1710,9298276008122253246511),(1712,76473745663672969002844328),(1713,138554572284001),(1714,1080966172666880043),(1715,614091407393418292792618893374),(1717,4612194984015663063088),(1718,126451824091242),(1719,138554706968699),(1720,1117010369157455950),(1722,106115422855313),(1724,8855301930079440609313),(1725,102264782938136),(1726,139104932790453),(1727,7895891089862395871265),(1728,139101174341777),(1729,9298122867041077305433),(1731,7896017206049890050167),(1732,76170591479696929353261116),(1733,136902151053457),(1734,9298280515572252156073),(1735,54408008319293133406470192),(1736,126458199466074),(1737,1135033564296872055),(1738,136353804116058),(1739,1117010365802012700),(1740,76171477184654783252717615),(1741,7600761203479598972961),(1742,5111781311526360184714160065200190),(1743,1117024663345487984),(1744,8855139800492855271457),(1746,3651259630810422186926397547044911),(1747,131953878589552),(1748,1135043461848637627),(1749,126456320450662),(1750,134704604553426),(1751,1076487318964682919),(1752,4612194978517702271008),(1753,9335174031210952057016),(1756,8855000164164052926524),(1757,9261351020068693541037),(1759,477900471950717255278740512902),(1760,1135030266232471761),(1761,1117019163908300858),(1762,16040878247),(1766,9298249016765018751142),(1767,1080990362393010288),(1768,1116971880411979792),(1769,138554707394746),(1770,1080970025790455952),(1771,15503728809),(1772,599232496971667882780742369342),(1773,1135009369000632363),(1774,74962256325246109492109519),(1775,1089998115900112982),(1776,8929260075601551114414),(1777,1089997567486255182),(1778,1035926882020065448),(1779,8486371570351382839468),(1780,9298244511517197738153),(1781,72542670471362901456396400),(1782,1121502422168338600),(1785,8855504605810728960144),(1786,136905640911029),(1790,1035937327380496551),(1791,569508637844802993612437307439),(1792,614074479259076684609391149103),(1793,7121285486747745132572),(1794,1080990368768385136),(1795,126458199466090),(1796,126456186650792),(1797,1035945572509343772),(1799,13020627090),(1800,14429913234),(1801,14429913245),(1802,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c0c887971ab5 0x1bbc07c8d4905ee 0x27ca07cc1bf008a 0x305417bc0b71856) (w 0x7a40f68189019a 0x3e40cd8ac10426 0x3e60228105037e 0x6fe20b8d451221)) (q (w 0x188a3fac4f31791 0x1672450c58711fe 0x2b5a47fc58f096a 0x4ac6304a8b9b0e) (w 0x2bf633d867d158f 0x12d43598ac70d59 0x2b1e3b088ff15fa 0x7744828b610421))) (q (q (w 0x2bf40df899c95fb 0x1fd4082804501f2 0x11407c8afd1222 0x3e427b8aa1020a) (w 0x66425441bf808a 0x51457944a9977a 0x1fd60c88c78828b 0x10e4619803d0e8d)) (q (w 0x1d1e37584170dda 0x276c488c81d070d 0x53c39d83510e8e 0x66464681ef0422) (w 0x12a40df8dd5032e 0x2bf44ce84f70706 0x53e082804501f2 0x32f20dfc4490421)))) (q (q (q (w 0x1c5c57f84a99a8e 0x53c3cb89cd0dda 0x1fd44ce841709ee 0x41402280f915fa) (w 0x2bfc54584a8829f 0x2bf40a78d81028a 0x3e44ce8417020a 0x229a0a7c0450fea)) (q (w 0x66c63482131b66 0x11407c899d029e 0x53e6f38b8a81f3 0x53c0588b831621) (w 0x77427c8893139a 0x3ec5ab8890829f 0x308403d820f0422 0x298a254c7f503ba))) (q (q (w 0x1cee4968ab9032e 0x2d346c081450011 0x12a439d8a751bbe 0x38423a3c7f505f6) (w 0x37cc108489194c6 0x1f423c81ef0a3e 0x1edc51980150316 0x13dc448819716ae)) (q (w 0xb6c52c8c32914f 0x1d1c4ce8afd114e 0x1d1e4488199032e 0xbec49680091bbd) (w 0x1e5c44881970fea 0x65c3a3814f1706 0x22440cd814f9122 0x4141c1804501f2))))) (q (q (q (q (w 0x1d1e201869481f3 0x1a7434a87d716f9 0x32f4314492d8d36 0xf6c2304a598e36) (w 0x2bce3fc85b09543 0x1f7a57ec12b166d 0x13d42c84b61831a 0x87c2414b8b8b0e)) (q (w 0x218e2018862977f 0x24b21a0c1990681 0x24b607c869700ee 0x1a625e4ca6313e5) (w 0x2a0a496c0f9125a 0x1a6434e84e30dde 0x18a40098697083e 0x17c2271c0f9125a))) (q (q (w 0x1fe42e8892d80ea 0x2a0e0178b450d0a 0x32145b7c19116dd 0x17425f7c717042e) (w 0x32144d586850ff2 0x1244107821301ee 0x2fbc31487170d3a 0xd042d98b6101f2)) (q (w 0x124454184e317de 0x1a6c33a86990d3a 0x218c2db434181f2 0x2a0e0828dd489c7) (w 0x1f6418d84e30b69 0x2622271c6ef16b2 0x1ab411884030ff6 0x47c271865d0d66)))) (q (q (q (w 0x63444586c70422 0x2a0c1a080771682 0x18145f447d9820a 0x348c56b8af106b6) (w 0x1b1c3ec81c703b2 0x2a0c03b8191032e 0x30b44144605820a 0x1f6635d85bf0d6a)) (q (w 0x1ac418d89870999 0x1f6430285bb0d6e 0x18163778a83031a 0x4ac3ecc8630cf5) (w 0x1a042c786790cfa 0x30ea302c6050d06 0xd123fdc20f03b2 0x2d661cc89879312))) (q (q (w 0xb3c21982a1079d 0x1dc5a083f316b2 0x18141d287fb032e 0xd040828a0f1116) (w 0x222c1678b588c0b 0x19e43ec867c8ff7 0x32f431747d98d06 0x138e27184be96c3)) (q (w 0x1f6202ec05d1549 0x2a0c0c6805d09c6 0x41425f8a0f0d8e 0x32f431a405d8c0a) (w 0x35bc377805d09c7 0x17608286050d8e 0x18923ecc8630c59 0x32f43184a839762)))))) (q (q (q (q (q (w 0x1bbc363805d154b 0x1763028d6f020a 0x276c3fd89ed1681 0x41453a8a0f09fa) (w 0x2ec457985a093db 0x132e24884cb0636 0x132c35989930c65 0x264e45c85cc8997)) (q (w 0x1a0c340867319aa 0x1725f7c1c715e7 0x1761a0860513da 0x17fc56b88b915e1) (w 0x75c701860595d2 0x82c10781c703b6 0x2b5c3ef85ec8417 0x6444f6cc4f1692))) (q (q (w 0x5141058c2d831a 0x84a105c05d1aea 0x1260cc879f0092 0x41406581211829) (w 0x83c1058145005e 0x171263cc05d0092 0x32f463ec62706b6 0x2f7446686329913)) (q (w 0x2ffc17b48cd8d1e 0x3dc02e814518f2 0x200a17bc20f0426 0x107c401cd6f0dde) (w 0x31e61088ca911a6 0x200c4c184cb09c5 0x31e45f78d6f0dde 0x51417b818d0322)))) (q (q (q (w 0xbde02e80490416 0x2a92265c03715a9 0x82c6b784cb05ee 0x176377805d0092) (w 0x76c0eb86051a45 0x82e616820f038e 0x1e7c00780490041 0x82a024c71700a2)) (q (w 0x82e0248717042e 0x6340c8814113d9 0x12438b820f0422 0x157a17bc34100ba) (w 0x9a412e80a107a6 0x1c3c15c8b59007a 0x105c215842918b2 0x2bfc03a8013142a))) (q (q (w 0x2dc56b8af103ee 0x3dc02487171696 0x32243ae43d38426 0x132e0098a148853) (w 0x10a621486350d22 0x10a2302c8cd0d75 0x172a466c605038e 0x188c331881f0ff2)) (q (w 0x10ac3378671103f 0x23366b786ef119a 0x1a0c34089930ce5 0x2d045ac82b9119a) (w 0x71c02483d31356 0xd0402e820b05ee 0xae469a866c87a7 0x2ba44d58b4116b2))))) (q (q (q (q (w 0x84c07b83d30c62 0x35bc02487170dde 0xbdc1a0805d0416 0x1e54214860487a7) (w 0x71c6b786ef1006 0x1e0440f866e8853 0x10ec5a08b590572 0xae43e689868f03)) (q (w 0x1e043ca8c590e1e 0x2bcc21484170856 0x23c43364429838e 0x1e545a08b590572) (w 0x10a43188ae90026 0x1c5c37781910412 0x1741058d6f0092 0x1761e982f70682))) (q (q (w 0xe64230826916b1 0xd8467a83948417 0x1a646c4869c85ef 0x65c40143418d36) (w 0x7640eb8ad686c3 0x7640eb8ae887a7 0x1e060f38ad68853 0x207e1ca833514c9)) (q (w 0x3dc0eb8d8d1bd9 0x2cc06c8410919b 0x140048dbe91e3 0x8d45ff81f70312) (w 0x23c456080f7119a 0x174082819b0426 0x264e0b781b0930f 0x264c20883e11829)))) (q (q (q (w 0x84c46688f1130e 0x41402e819b1582 0x104611c868680bb 0xaa2478cd490a81) (w 0x83c0ee81ed0e66 0xaa6377805d0fea 0x1a5c314841f19e5 0x2bc24c3c6ef0d32)) (q (w 0x2b5c5748aff0996 0x4c37f86328997 0xc7456c8cfa8dff 0x29d4021872f1022) (w 0x18bc5d886ff0c56 0x1bbc00986250c42 0x1fd45d98199031a 0x84421e8543074a))) (q (q (w 0x204467d431d820a 0xc742a0443d872a 0x352437784cb027e 0x65c1088bb3130e) (w 0x1743fa80f90552 0x2ba46728afe863b 0x1f3c18e81dd03da 0x1fd408282a9032e)) (q (w 0x2bfa154c6ef00ba 0x2bc416989ff1722 0x3214108843d06a2 0x1c5c3cb8ae901f2) (w 0x35246d2431d8fea 0x17b418e81dd15fe 0x1bbc15487970e2e 0x2daa154c05d0fea))))))) (q (q (q (q (q (q (w 0x84c0f68189019a 0x1fd4154819b1582 0x3c462b405d80ba 0xaa60b084fb120a) (w 0x2bfa18ec75314b1 0x17fc265cd291232 0x10145ac46ff8322 0x10cc68d84058732)) (q (w 0x18b44458b070c46 0x18cc38080130c56 0x161c3128bb10c5e 0x261e00986350026) (w 0x4940e783a7013d 0xe0204fc403193a 0x261c65d41258556 0xc7408f86ff027e))) (q (q (w 0x83c0c681990552 0x3e402e888f0422 0xe064458404839f 0x1d241d3c4331a36) (w 0x35c2202c6ed0cf6 0x19ec20286ff966e 0x1ab2202c8ff0e92 0x12d435686ff074e)) (q (w 0x23fc3768749080a 0x73c545813f1b3e 0x64444780f9063a 0x844154811f0332) (w 0x4143e7805d041e 0x5045458d5a839f 0x83c108871b0322 0x17444781cf1b52)))) (q (q (q (w 0x1a545ef8628839f 0x32f43ec86348553 0x1c6c700811f1bfe 0x73c02e820912c2) (w 0x18d42ae862c863b 0x1fec44e8351197a 0x1c6c18e8b5d13b6 0x3344a482a9028a)) (q (w 0x71c02e820912c2 0x1aa218ec0f9039e 0xc721d3c62f17be 0x25840a283a7141e) (w 0x41402e81cf0412 0x18d463e855c863b 0x2bfc31681e7080b 0x8244b080f7038e))) (q (q (w 0x1c6c65e805d039e 0x73c1048961063a 0x258438d8b6100ba 0xc7602e81cf0412) (w 0x366237fc145158d 0x1bfc3ecca8b03ce 0x8244b080f7063a 0x315a18ec05d039e)) (q (w 0x1bfe0b084fb03b2 0x18bc202c1c70809 0x65c57f81eb0c5a 0xc7410986ff10f6) (w 0x1c6c65e805d039e 0x73c18e82130dfe 0x7ac6cc488f80ba 0x65c43d888f1516))))) (q (q (q (q (w 0x73c18e82130dfe 0x9ac011431d80ba 0x1f3c18e426b8732 0x33bc57f431d820a) (w 0x36a40e7821301ee 0x1bfe02e831d0e2e 0x150c48a88b70729 0x129a447c7c30432)) (q (w 0x1dcc447842d104a 0x2bfc5d880ff0416 0x6340c881990412 0x18a431986210dfe) (w 0x73c07c86250ec2 0x17418e87171b52 0x1f640098cba8417 0x36a40e7821301ee))) (q (q (w 0x82c02e831d0e2e 0x240508b30894f 0x32ea37fc0b7000a 0x4c02e831d1b52) (w 0x1e546cc420b8416 0x129c0c8820b1516 0x17418e87171b52 0x160c0908c508417)) (q (w 0x343c470879d01ee 0x1c3c15c83971312 0x316c64c865714d2 0x82c20b84250fa6) (w 0x3e40e7831d0e2e 0x82e3a982a8839f 0x8c444e887f1235 0xaa6397888b122a)))) (q (q (q (w 0x13dc27f86210eae 0x1cdc154431d852a 0x10e418e8bdf0cae 0x77427b81050432) (w 0x18b445d86268553 0x161c31182ab0c46 0x276c1d38145082e 0x3e40ee820b0552)) (q (w 0x13dc4ce8197041e 0x321a105c05d039e 0x25240a9820b0dd6 0x71c0ee8213019a) (w 0x2b1c0e78197041e 0x65c0a2820f03ba 0x3c44ff420b839e 0x1fd40ee89050422))) (q (q (w 0x18cc3ef85a68553 0x9ec247818d0c4a 0x13dc10582a90422 0x73c107819900ba) (w 0xaa420b8cbe863b 0x73c02e899d0416 0x2b1a18ec31d0026 0x84418e8a8b027e)) (q (w 0x73c10582a90fea 0x2f7c628431d80ba 0xc740f68aff1516 0x73c3fa820b0552) (w 0x2d8c6a6420b80ba 0x1fd410587970e2e 0x1740e784f7133a 0x170c45c860c80bb)))))) (q (q (q (q (q (w 0x313a0e7c6190c3a 0x1a4a0d6cb49035a 0x1a7434c8697134e 0xc763c486328417) (w 0xe9e0628435184d 0x1eec18b8ce30cf9 0x1742253cd6f1bb2 0x1a64342862915ea)) (q (w 0x19aa253c4a70d3a 0x1b0e36186a1084e 0x18cc35980a90d49 0x16942488c3c8eaf) (w 0x186c30e860b0c26 0x18aa248c6190c2e 0x18b431a862f10c6 0x2ec44d347bb997a))) (q (q (w 0x18d4318862f0c56 0x1712312c0130c4a 0x18bc3148587129e 0x359a3ecc0130c6a) (w 0x106c6b786330026 0x34a23efc6b30d4a 0x31445a485ff143e 0x162c0e381d703b2)) (q (w 0x75c0ec89fa904b 0x15e4314488f98ba 0x108435145798026 0x108435348b98d56) (w 0x2cb43e148bb8d5e 0x1a4c2138664929f 0x1f0c07f894e930f 0x36740d68c84934f)))) (q (q (q (w 0x6340c88aeb051a 0x20940978135041e 0x6b46ce49ed826a 0x65c6428ad7051a) (w 0x84410981d9031a 0x32120d6c9ed10f6 0x2ea409a81d71016 0x6b40cc8213041e)) (q (w 0x288461341ad862a 0x1ec42a283a516fe 0x34a20ecc0c5086a 0x27a45de875b0e02) (w 0x64406a8aeb025e 0x83c1088a31031a 0x7fc0ec81ad03b6 0x34a20d6c05d062a))) (q (q (w 0x6444f488030836 0x76e097813503fe 0x1f641058c8d094d 0x82e5de81390fbe) (w 0xe9c5a58703022d 0x7da253c12f026a 0x82c0cc820f0106 0x20e09c812f094e)) (q (w 0x15e46b786ef11d5 0x31421a811c8417 0x6340cc80f30416 0x21ec108821303ee) (w 0x131c4ea40838106 0x79c6948ad71692 0x20c5de81db041e 0x7de253812f026a))))) (q (q (q (q (w 0x2d244ea8317098d 0x25a46f58c8515ae 0x129c0fb8a3119ae 0x7de0418135025e) (w 0x65c1b0841715f1 0x21ec108821303d6 0xc540d6808303ee 0x174248408380ba)) (q (w 0x17b418d8700835b 0x27a43ad8c4f1a52 0x83c0c6819115d6 0x2094097813503fe) (w 0x6b602e81ad026a 0x444e835116f9 0x186430b861b0c3a 0x222c0d681d90c2a))) (q (q (w 0x186a000c08300ba 0x83c0e3805d039e 0x218c62841ad8332 0x4d4694811f13aa) (w 0xf4c0ec80f703ae 0x75c3ad81ad026a 0x1740008199041e 0x65c412400180ee)) (q (w 0x600082110426 0x1bbc0d6c28d0f75 0x317408f84a71ade 0x1a020e7c00100ba) (w 0x40e786b70c0a 0x2b5c5a48c3c83b3 0x33544ea8c4f1a52 0x76c10781d903ce)))) (q (q (q (w 0x3174253812f026a 0x2b920ecc05d0002 0x73c35986a50152 0x7fc25381d900ca) (w 0x35bc04183830dde 0x20e02e800118ba 0x1bbc2a080410d85 0x1bbc3ab86251ade)) (q (w 0x1740008c5d1ade 0x73e04182130332 0x73c0ecc3a5074d 0x31740418213032e) (w 0x144a000c05d0002 0x21ec57c4083911e 0x1c5c041813b0862 0x3fc07985688107))) (q (q (w 0x50410b821118ba 0x602e80010106 0x73e3168405041d 0x73c09a8a6315dd) (w 0x18cc380818d0426 0x18ac541862f0c6a 0x40918c5d0026 0x3cc57f41cf80ba)) (q (w 0x21ec108811d032e 0x129c062843514aa 0x48c62e8013039e 0x3ba0e7c05d0002) (w 0x73c00081230e36 0x4d40978780839f 0x1d320edc213041e 0x2bb410841f783d6)))))))) (q (q (q (q (q (q (q (w 0x82e25380c5086a 0xb7c499822d00e5 0x5ec4618b0f0912 0x4d4107817d02b6) (w 0x1ce0cc82130272 0x4bc03984cb0eb5 0x73c0cc8213026a 0x82c376828d0432)) (q (w 0x402e812318ba 0x5844b3818480e7 0x269a0e7c2190273 0x10c409d8775100a) (w 0x2be448987c2862b 0x4ec18a8191032e 0x34c47243618862 0x10162188b17129e))) (q (q (w 0x4ec202879506c1 0x174c21085d486c3 0x1a1c21086888923 0x73c1b08c5c898f) (w 0xd86000807300ba 0x3b4265cc191645 0x4ec0628b150f62 0xd8421688e918ba)) (q (w 0x6000807300ba 0x1dd418a81eb0809 0x1ce0e78c5d0276 0x30fa18ac8910001) (w 0x42c58c2f0f9e 0x224c2574361862a 0x144e27d81610432 0x57c20a436186c2)))) (q (q (q (w 0xbec43786cb16b6 0xd8400085410ad3 0x15e6146858b185e 0x8ec08c87c9095d) (w 0x259c474816109f6 0x8ee1b082190af2 0x47c617871b0359 0xc7435241ad8476)) (q (w 0xa340d6831d8d6e 0x2dec31641ad8476 0x150400986310c5e 0x71c617871b051a) (w 0x1c6c14684e286c3 0xd8418e44af985e 0x8ec146820d095e 0x2c3431541ad835a))) (q (q (w 0x4c31a86310c5e 0x8ec38d828d0a82 0x12fc0d6818d185e 0x31f428341ad8476) (w 0xd6c343431d83d6 0x12cc5b043618fda 0x30fc00044af8d42 0xc5411d871b051a)) (q (w 0x118c0e8809e897f 0x100c259843f0be6 0x18ac34f89d518ba 0x47c25f84b30d4e) (w 0x6b411d871b051a 0xc7204fc3150322 0x27c38d8211038e 0x65c0c88aff0806))))) (q (q (q (q (w 0xa3448c823b062a 0x6b465e862c835b 0x138c11d871b051a 0x6b611d871b051a) (w 0x24240f583610ba5 0x18ac34f84030422 0x27c0d684b30d4e 0xc540cb81910476)) (q (w 0x6b62598cbc813f 0x1c6c146809f095d 0x2f743f6409f8476 0x246431941d18bb6) (w 0x18ca18ec6bb0d66 0x1acc356840303a2 0xebc64e41d18d76 0x84c0ed811f18ba))) (q (q (w 0x1aec35984030c66 0x2bac6308c5c83b7 0x2b5c0f58211023e 0x7440ed8191032e) (w 0x1a9431986ad063a 0x27e11d828d013e 0x8320e8c3770b0d 0x1f20edc1eb025e)) (q (w 0x10cc6ee41eb9866 0x18a40e98340841b 0x297a11dc69d0ba2 0x2d5c5a687e510be) (w 0xc761d2820d00f6 0x15121a0c001013e 0x15427e8311079a 0x29d45a68b5710a2)))) (q (q (q (w 0x2e04423888286c3 0x8a1d7c2c10eda 0x4fc65483af01fa 0x2b5411d8b411b3a) (w 0x64453a8b4d006e 0xc545ad81970332 0x27c1a08c5d01f2 0x323c244423b8002)) (q (w 0xb940b183110796 0x1f845e582db10a2 0xd06448831585f6 0x27c000823b0246) (w 0x6f407987ea8477 0x129c1098211023a 0x8ec0628bd7086a 0x48c18e41bd813e))) (q (q (w 0x2f2a11dc09f0002 0xc7617d8a7500ea 0x8ec0de809f0002 0x2e941a1818a8477) (w 0x297c06482510687 0x224403a8bcb1466 0xa0c118443f85f6 0xc3c43e8a7a8507)) (q (w 0x10fc11d44a78eda 0x6f60de809f0002 0x76411dc19714a9 0x12be0de809f03b3) (w 0x6f425781230415 0x29d45a6409f813e 0x224421f8314837b 0x6445ad8d9c8417)))))) (q (q (q (q (q (w 0x85c0418c5b1122 0x10fe04f80010e2e 0x1cea257c1911355 0xe9461c443f887e) (w 0x421f8361139a 0x22dc4b9443f813e 0x10fc0e781ea897f 0x24220f5c09f0e2e)) (q (w 0x2bfc0d6cad7035a 0x1c5c0f58795095e 0x73c62e871b18b6 0x2aea0e7c09f087e) (w 0x1d43ca8bcb1696 0xbec4488191062a 0x48c0f5c42d1bd2 0x27c000843f039e))) (q (q (w 0x65c10b8af8839f 0x4ec4378ca70322 0x108c333443f8862 0x27c21f81ce89c7) (w 0x374a21fc00105f6 0x27c0e7843f0862 0xb5c6d68488887f 0x2cf422f83df0462)) (q (w 0x1034606817f0eda 0x8642028197140a 0x421f88e900e6 0x73c218813b020a) (w 0x132c6e64073813e 0x29540c88af901d2 0x31458a87b10476 0x73c09d843100e6)))) (q (q (q (w 0x1692000c001013e 0x24c40c681991052 0x13e444981691766 0x186c30b83dd03ba) (w 0x184c000805d0c16 0x42548c2f00ba 0x8445b78bb280e7 0x3ac05882a8813f)) (q (w 0x40ee8073120a 0x2c4444989fe80e7 0xaa40ee881709f2 0x40ee8073102e) (w 0x40ee809e80e7 0x10c459f8c0e813f 0x27fa0ccc8170276 0x7f408c80e91292))) (q (q (w 0x23a40b089050432 0x7740398199013e 0x27e39d80738002 0x17208ccc33114d) (w 0x6660398c5d1122 0x27c0cc81970231 0x1cc0008c5d00ba 0x18a42778698813f)) (q (w 0x666277862e8233 0x18a20e7c4ef0c65 0x12cc34d41fd9a0e 0x351c0d6423b8d26) (w 0x1d3c5dc81ad95fe 0x27c14680730fea 0x1e5c0d6409f8002 0x317462d87170fea))))) (q (q (q (q (w 0x6b604f80730002 0x4ec2188b3f1809 0x4039809f035a 0x2ecc0cb82a880e7) (w 0x1fd40ee8211041e 0x2d5c6c08008813f 0x317402e87f5037a 0x27c0398dd70002)) (q (w 0x36bc42840098002 0x267445382db035b 0x27c62e805d0012 0x762004c00100e6) (w 0x1cc0048435133a 0x1ce441b40098002 0x1e5c64280b7037b 0x317407c805d0fea))) (q (q (w 0xf8c2168dd70eca 0x2400089cd11aa 0x1e5c57c405d80e6 0x375c02e813b180e) (w 0x40398009085a 0x1765ad88908013 0x2dca039c39d0db9 0xb940b1848705de)) (q (w 0x106c07741d985b6 0x63c2d140ef8d4a 0x34406544058bca 0x10fe04b858881a3) (w 0x2d3a254c6fb0019 0x1ec265cb130136 0x187c04c85a68af3 0x58436b88888be7)))) (q (q (q (w 0x15bc20d855e8c0b 0x6c3e58b888837 0x19140fd86168c4b 0x161c096880e8c2f) (w 0x15c53946dd806a 0x21dc2af47038316 0x1b5c548473b91ee 0x242b146d782be)) (q (w 0x1d5e02e863a8e9b 0x2429c88f513e1 0x1d340fd861307ba 0x1f42312c0090c4a) (w 0x1d340fd862500ba 0x1d642af46258706 0x101603d85a3080a 0x6c3e580350951))) (q (q (w 0x1f2c3884405880a 0xe0c18b8bbd0036 0x15e420244a98ad2 0x101600486250952) (w 0x1ba430f80130db9 0x10160098009080a 0x18bc254c07b0add 0x333a202c013080a)) (q (w 0x13b41b9462582c2 0x1da403b87b70aca 0x1b76302837380f6 0x1d3603d80770b81) (w 0x23dc279c4f30c85 0x1d6636386410c3e 0x4a42a084c30885 0x1d6e21f85a88987))))))) (q (q (q (q (q (q (w 0x1dd62f184f50bdd 0x177a02cc05900d5 0x34402c890309ea 0x35ec3ba8163030e) (w 0x289c0c6818f1a92 0x3940a981b680b3 0xc2c01340d190ea 0x6de1898317030f)) (q (w 0x177e20286c70e75 0x1dd402a81b700b1 0x1d642ef80290252 0x16600484050dba) (w 0x157c2efc0750ba5 0x1d6402c80930db6 0x16600484050dba 0x1b7402c88770ee9))) (q (q (w 0x1b1c45f88f680b3 0x1a8436e862f080a 0x18942b2405980b2 0x29c27085ef09da) (w 0x187a36ec7750f6e 0x13bc31144f389e6 0x157c20d88f68e77 0x1d6662086788837)) (q (w 0xd643ac89790615 0x1e436d86870ba6 0x1d66202841b00aa 0x296c36a80390ccd) (w 0x106c02a81b717ea 0x101402c87590db6 0x15f447440398012 0x106e02a8a531182)))) (q (q (q (w 0x1ce0c580730919 0x14cc27083dd1a92 0x15420d8dab0a62 0x16401c86dd00a6) (w 0x18f44de86388073 0x101436c46db8c86 0x10451546dd8966 0x1d6601387b700aa)) (q (w 0x19042af80930bbd 0x177e00480390dba 0x35246d583dd00e5 0x15e4265805300aa) (w 0x177c298853309c2 0xe602c80090072 0x1ce2b7841b1b4d 0xe4350828d11ed))) (q (q (w 0xe402c8073080a 0x16668186ba8073 0x1ce319801301dd 0xe4077c07b0be9) (w 0x122427b8c8e880b 0x30bc10c841b891a 0x1cc18580a9030a 0x15402986a50d66)) (q (w 0xe420286330bea 0x1cc2028d5280e7 0x1d42fa40398072 0x8b4173825480e7) (w 0x10842fb40a985c2 0x23dc34342558abe 0x2a60548a4a880b 0x1302299c8090461))))) (q (q (q (q (w 0x12322bcc357039a 0x21022efc163137e 0x2744151822b050e 0x8bc15985328dbb) (w 0x1b9e37387268f03 0x131c31380130809 0x1eee52e8c5c880b 0x2a223e1c0570309)) (q (w 0x5cc49c47c9937e 0x1f6659586388fa3 0x32f2271c4e30d3d 0x352461785e304aa) (w 0x109c334425586e6 0x298a271c4e30842 0x1f7e02984311276 0x18c43138ae30b89))) (q (q (w 0x30bc01385410026 0x1d6443a47e59a92 0x12423acc05305f6 0x1f9426388b917ee) (w 0x352403a8759004e 0x956004837304aa 0x249402a87b705bd 0x9540b084fb1182)) (q (w 0x1bac3dd42df8432 0x63462243738dd2 0x1542448185091e 0x10c44ce86e700a6) (w 0x1014013831706e6 0x95401c80090dda 0x101616f86eb0432 0xdce00482df06e5)))) (q (q (q (w 0x370c25980d10d3d 0xb7c3758c5d06e6 0xb7e3db840481a3 0xb941b9c41b0309) (w 0x101416f805300aa 0x304a12ac21904aa 0x2642bf42df80a6 0x2c7431c44058136)) (q (w 0x1246323863d0c86 0x34342e380910b11 0x132c03a8035098f 0x34606882550012) (w 0x95610186df190d 0x9b2312c4fb0c49 0x1b7e1bc8d1d0652 0x2982373c18f0d91))) (q (q (w 0x211c185830f05ae 0x2fc23acc00706f2 0x11fc0c547bb9aca 0x34743b380151466) (w 0x1a2c38086908fcb 0x19c4380866a8fd7 0x199a380c7eb06fe 0x1c021bfc68706fe)) (q (w 0xc3c18980151096 0x347421c899d002e 0xec1bf86df1102 0xc126437f807a) (w 0x1c060018a10849b 0xe5a1bfcd1d06fe 0x1f8c06e8461051e 0x21540ad802f1bca)))))) (q (q (q (q (q (w 0x5c5b887e50a2e 0x1d6415f80150316 0xdfc68e86df06f2 0xdfe68e87010076) (w 0x324003834313e5 0x297c19082e104a2 0xdfc4fb800306f2 0x11ec4e643439a3a)) (q (w 0xb841a1842d07b2 0x27dc52f82510642 0xc68e837f0192 0x1814013434386f2) (w 0xdfe1a187670e82 0x347c020887700f9 0xd0c446837f09f6 0xc8437e437f8d9e))) (q (q (w 0xb9446c84890652 0x11ee1bc816305b6 0x12360b182db0919 0xdfc36783431796) (w 0x11ec5e545178432 0xd0c28b84f70432 0xa8a1bfc37f0d9e 0x21da23dc21b043a)) (q (w 0x1c4428bc3430082 0x1eda36fc6cf0686 0x145e36f83430a2e 0x223452580550151) (w 0xdfe1a1837f0a2e 0xca419083270a65 0x275a28bc42f0572 0x22b431146df831e)))) (q (q (q (w 0xde237ec6630b96 0x143c5564759872e 0x1b823b3c3790e72 0x1ed4370c2250436) (w 0x17ec45447e5814e 0x2f2c020807b1156 0xe0439f8c9f0e4a 0x19cc21983430cf6)) (q (w 0xde41bf83970732 0x66c01347258d9e 0x1c944388bc900f6 0xdfc367864f0686) (w 0xa3c28789d88e4b 0x1c96392888c8e7f 0x1fae1d289c9014d 0xd8237ecd150df9))) (q (q (w 0x1edc428807b018a 0xde41cc83270e72 0x1c9417d886f0686 0x82a1b0c75906fe) (w 0xc9c39c87b700f6 0xde41b083990652 0x1c9417d886f0686 0x2212401c75906fe)) (q (w 0xf140c5480580aa 0x202e185830f08fe 0x211c44883650629 0x227c470896f1016) (w 0x27343ac876706c2 0xde439282fb10de 0xc56401837f085a 0x2d3406288511109))))) (q (q (q (q (w 0xd0c1bc83211702 0xdfc17d886f062a 0xc2c1a1880486c3 0x92c42d436186c2) (w 0xbec43783610562 0xd8618a837f06f2 0x20344f14725911a 0x31444a88aa8eb3)) (q (w 0x14fc38888510172 0xaec2c783430a76 0xd84457837f0d9e 0xc541bc87250572) (w 0xd0e5ab8b4c862b 0xca4193865d0461 0xde60ea820486c3 0x15fa1bfc23f0e71))) (q (q (w 0x2542c0453b811e 0x14ec2d0453f8116 0x166404a85b88a77 0x2840558c268d9f) (w 0x1d9e04a800c8e4b 0x18d2401c3e114f9 0x1714316862f1802 0x202e16b8278900b)) (q (w 0xbce17482f30911 0xc2a407c6590461 0x14fc29d482585d2 0x169c04585c48a77) (w 0x150618a85409053 0x212e3388ddb1929 0x216e2a785470d69 0x19c4431ca290d21)))) (q (q (q (w 0x107435448718d5e 0x2c243174881918e 0x189c31686350b8a 0x22166dc86889107) (w 0x192a446c0e51929 0x171c31e864317da 0x152435948938c8a 0xc5400488958a8e)) (q (w 0x1bf42a4866a913f 0x19bc25986668dfb 0x16c457b89e6914f 0x26a2454c6850c7a) (w 0x20fc05048ab862a 0xc2c16d847f0316 0x18e40e68886907f 0x164a457c71f110f))) (q (q (w 0x26c2c648bf949a 0x1a5a461c6650c72 0x18f246ac63f1906 0x165a472c5910136) (w 0x4c38348eb8136 0x23d60f38cfe8e0f 0x240e172826d0bd1 0x16b4484c18f0e0d)) (q (w 0xca4195854d0cde 0x244e33286710c72 0x21ac22983411081 0xca419388e11a1e) (w 0x13ec27b85430722 0x343a48cc83f0683 0x1a7431f8289196e 0xbb42a1891906da))))))))) (q (q (q (q (q (q (q (q (w 0x28a2492c4f7107e 0x1fb42e7493186a2 0x1a2c43587790806 0xca41a889310d22) (w 0x1de448447ed864e 0x1abc32186ad0b6e 0x13dc194832b0fda 0x235434e47ed907e)) (q (w 0x244c1a887ed1213 0x1fb649284f7107e 0x21ac2d6808b0b95 0x199431c832b064e) (w 0x249604585d49227 0x634099820118b9 0xd1c67c8891190a 0x1a740e6871f09f6))) (q (q (w 0xc5408f863f09ee 0x24e626a88909263 0x238468780d91262 0x24641b6822b0512) (w 0x20fc17684f70a86 0x16c404585ce9233 0x203a49dca291263 0x73449d83650aba)) (q (w 0xc9c19582ed06a2 0x21ac04585dc9277 0xc9c195893b0b7e 0x252643588929277) (w 0x24ec2db886b1249 0x242419583271292 0x244c27b83511232 0x25f23f6c83f0fda)))) (q (q (q (w 0x7ac1f84909862a 0xc9c4708d0f028e 0x13dc2a183910652 0xd1a1f8c83f09f6) (w 0x244e4d5896909aa 0x23846878147190a 0xdb43ca822b0512 0x13dc2a183f106e2)) (q (w 0xfc63f6883f05da 0x218a37ec6fd0ce1 0x227c3574863913e 0xc9c43586fd10c6) (w 0x1a5237ec3510652 0x1a14431c6651452 0xd441f886fd1233 0x1fb441f84fb09ee))) (q (q (w 0xc544598aa887e3 0x26c01785968dfb 0x317463086430bee 0x1fb618a80750996) (w 0x1bf2492ca6d0c79 0x1bf61c183710fda 0x1bf249dc31512f1 0x13ec2a18d0f023e)) (q (w 0xbb41c1836d0512 0x1bf627b83f1107e 0x221e45988870ce1 0x22124a4c3150715) (w 0x209a4a7c63d039a 0x15bc2658645005e 0x9dc3f680750bfa 0xbc03a85f68fdb))))) (q (q (q (q (w 0x190c04d8597104f 0x1fb649d894f0fda 0x221c3f6894b0d69 0x13ec27083510dfa) (w 0x20fc1c183710626 0xc5427b83f11166 0x31644468c508dfb 0x47c09d8c5d1226)) (q (w 0x2384687879501b2 0x8ac00984fb0a86 0xdc4176836d0512 0x1fb618a84f70706) (w 0x221e18a8d630715 0x1f6c2f4802f1039 0x22ce335866900ea 0x22cc08f80850421))) (q (q (w 0x259469448b38ce2 0x24ee4c1896911a6 0xd1c47a8d8b1a51 0xa9c40e89831276) (w 0x358c45983870706 0xdc418983510fda 0xfc41c1836d0456 0x1bf441f82ed09ee)) (q (w 0xd0440243f1862a 0x13dc1a8832710d6 0xbc394434189f6 0x1bf630f809b0b0e) (w 0xd041b886290716 0x153441f831306a2 0x13dc1f886350c3e 0x21021a0c31509f6)))) (q (q (q (w 0x2384134832903d6 0x7ae27b854309f6 0x2bfc0f5891306e1 0x9a406c84530282) (w 0x13dc2a188e11a1e 0x7ae27d86c505da 0x1fb631a8329113d 0x18bc3f68afb0c51)) (q (w 0x18b427b862703d6 0xfc4311834109f6 0x7ae3b684fb107e 0x21aa1a0c8a71979) (w 0x20941ba43f18e32 0x39456147ed90fa 0x202e4058b66907f 0x165a3f6c3f10fd9))) (q (q (w 0x7ac2a2489f9246 0x8ac116836c9167 0xffc4af83489227 0xc5413b80e512ee) (w 0x24ee13680429247 0x244c459842d1359 0x23ac34a47ed8fda 0x257e18a8b1e91d7)) (q (w 0x164a4b2cb570b11 0x101620285b3012a 0x224b3c0990be1 0x212a4b4c3150f16) (w 0x6bc009859f024e 0x18e421186429097 0x269e18a8cbc92ef 0x19024d2c2891349)))))) (q (q (q (q (q (w 0x12fa4d5c639084e 0x22d46e044bf873a 0x11404149bd92de 0x2a0406f49d5862a) (w 0xa3c144814b08c2 0xc5446449d78522 0x27661f68a969193 0x111a4f1c1af0415)) (q (w 0x1fb44f14447862a 0x27a613687b493cf 0xef664383bd0a09 0x141632484b30c81) (w 0x22dc4b982db13d1 0x279e0f589e70432 0x220646388810cd1 0x1aa2163c2c70731))) (q (q (w 0x290c43548c79452 0x18e4514864293d3 0x96c1cc49ed839a 0xb9403e830f10d6) (w 0x153432249fb835e 0x28a42fb4a058a92 0xb941a8890314be 0x240e4fd8913135a)) (q (w 0x219e0d4886716f1 0x253a507c3df0731 0x284648187ed06a2 0x240c1728a5f0bdd) (w 0x2bc40fb8438942b 0x240c1b8854510ce 0x28543f68865093a 0x7ac4f38a111226)))) (q (q (q (w 0xd4443841f793f6 0x1b020fbc1f70fdb 0xc5400446c1862a 0x216e42d86ba90cf) (w 0x7ac19489cd0415 0x1f2105c1af03ee 0x6bc10c897305b6 0x7dc17681eb0652)) (q (w 0x82e0fb8b250416 0xc5433785470011 0x240e0e6892290e3 0x278c4f3c1eb1399) (w 0x1d1e3a3869693c7 0x15764a4855d1af1 0x23542ae894b0d51 0x25bc457894f13da))) (q (q (w 0x1c6c1a889e30662 0xdb41448313035e 0x82c38f81f705da 0xc541a5455d862a) (w 0x253e25986a0915f 0x278e0d7871b115d 0x278c31e81cd0779 0x1c6c10c897305a2)) (q (w 0x7ac1a8871f035e 0x157410581f705da 0x18e449485ac877b 0x278e18a871f0cca) (w 0x240e31f89030d29 0x49c23080df0b2d 0x16dc04c8be5023e 0x37e48181cd1246))))) (q (q (q (q (w 0x12341c5809712c9 0x317448180df0b52 0x278c271871f17e6 0xc540d7871b0432) (w 0x240e2468b5681bf 0xd444778923880a 0xc5410c83310626 0x190c57d864492cb)) (q (w 0xa2406f88d512ca 0xbb41b68291051e 0xef4198855d13c6 0x7ac0fb83130416) (w 0x24a434240df86a2 0xd4406f85b10c7a 0xcc4105871f0626 0x37e18a81f7077a))) (q (q (w 0x218a1dec07516ad 0x28ca2aec68506a2 0x218e18a85e9148e 0xd2c2fb82d11465) (w 0xd2e43183151452 0x765c9801d0099 0x82c2ae854b10cd 0x1e5462c404d81be)) (q (w 0x3162431c8f518de 0x25c2c68d8b1306 0x23d42d68863110e 0x221e3ca89d490c7) (w 0x16644698d8b0045 0x23d42dc8949012e 0x221c18a854b1296 0xa44144835110c6)))) (q (q (q (w 0x244c1b883130a96 0xcc42ae82ed06da 0x37c0fb820b009a 0x212428f40238fda) (w 0x1dcc1cc404d88c2 0x176a0fbc35f01bf 0x82e3d381cb0966 0xe86386825b0741)) (q (w 0x8c2aeca0f0e71 0xc7e18f869e8fdb 0x212631c85530cdd 0x218e34785530c79) (w 0x1e163c28c9b0c89 0x221e0d782e500f9 0xc543428af70715 0x15044d4831e91a7))) (q (q (w 0xd44454831506a2 0x2d5c49d48a98f1e 0x235617281eb17e6 0x297c1728bd70685) (w 0x1a54636897c9253 0x2494469493b862a 0x24a60f5892891a7 0xd0618a878f0681)) (q (w 0x33e413087b90e25 0xd04454830f135a 0x22043f686eb0026 0x24a418582d111aa) (w 0x108c34a4261835e 0x253c35943418cca 0x1b4e18a86d28e27 0x173a105c1af0415))))))) (q (q (q (q (q (q (w 0x135a3f6c63d0126 0xc3a454c4991a72 0x126426b85450782 0x221c1568a3a8783) (w 0x8c130849909ae 0x15542ac864484c3 0x10143ad863e91ab 0x24a63c680088eb7)) (q (w 0x252e337854f0cd5 0x253e356854f0d51 0x8ac24182830431 0x6fc4ce4283845a) (w 0x9840f7851f03de 0x6fe0f588870046 0x221c0f7827b0421 0x7ac0118261037e))) (q (q (w 0x32142a88ad6837f 0x2fcc40b8b8283df 0x221c1b380090f1a 0x9840f581bf10fe) (w 0x26520dfc3150046 0x8c13081bf0932 0x9861938738837f 0x1f2443cd2b0c71)) (q (w 0x8c4ce8b63091a 0x271a4b2c1af03d6 0x25f634a86650026 0x25f425989cd0d25) (w 0xd9c3c781eb0d36 0x31724c1c02312ca 0x13d40d78bf31302 0xd9c18a80130f1e)))) (q (q (q (w 0xc94491838a9303 0x26744e68b630a0a 0x1e3c1b5831306a2 0x260c4c0831506ce) (w 0x25940df802303d6 0x1a1419288d29247 0xdac3c7892311a7 0x8c1a8896506ce)) (q (w 0xd4449d4923837e 0x259601181bf04c2 0x260618a88870715 0x260e32188a30ba9) (w 0x34f2372c6e50c89 0x26044c189d5862a 0x1e14189835112ca 0x173a4c0c1bf1246))) (q (q (w 0x260431e8685145a 0xc4c011835104c2 0x19924c0c315037e 0x317409480e5192a) (w 0x25f425986930f46 0x1a6c0d780130d2a 0x28ec134825d062a 0x1e140df863f0d2e)) (q (w 0x8c4c083671246 0xd445ab891092fb 0x7ac0ec8785062a 0x248c0df83250626) (w 0x8c4c0836b06ce 0xd9c1b588d312fa 0xd4449187851302 0x53a0ecc1bf0046))))) (q (q (q (q (w 0x8c4b2838317e6 0x76449481eb03b2 0x53e18a89650706 0x1a142a8800903b1) (w 0x6fc0a782610d1e 0x24ea0a7c3150046 0x2fcc70441d98652 0x5bc02684d507da)) (q (w 0x6bc4c782190eee 0x7ac01184991536 0xbb41b7828f0512 0x1360df814f0652) (w 0xe1c44382a71af1 0x13418a88d50716 0x53c0ec83310626 0xe2a026c351037e))) (q (q (w 0x3682192c3151b36 0xc941c58387054e 0x231c3354325862a 0x13463483250aaa) (w 0xcc4189835103b2 0x1360df814f0046 0xc4c1a888ef0c79 0xcc42d885cf011a)) (q (w 0x53c194804d0d0a 0x6220ecc315037e 0x2bc40d48c6b01a6 0x7646348d5703da) (w 0xbb40f58a9b009a 0x53c24c81bf0652 0xcb40118a3b0046 0xbec43781bf029e)))) (q (q (q (w 0x1aec2a9864a8047 0x1ba44e3404d8ef2 0x370c4208431029f 0x134311862d139a) (w 0x27020d4c28f0512 0x8640dfc8fb02c2 0x6a60d489cd03b3 0xdd45bb802303d6)) (q (w 0x6a41ba4325904a 0x8c0f5832505da 0x201430f41a996ee 0x1ec46b8342864b) (w 0x8c1928bd702c2 0x6a60d481eb06a2 0xdbe2e0808b0b45 0x1ec1b7802f0a75))) (q (q (w 0xb6c2b8834a86df 0x7ac0d4821912e6 0xba44bf41a986a2 0x6a61b881a90697) (w 0x273410c834b037d 0x6a4011862703d6 0x7ec41941bf86e2 0xd440df8884870f)) (q (w 0x18f434885cf03aa 0x151c00041a98352 0x6a401186350c66 0x24bc23041bf862a) (w 0x225442d438b9726 0x6a409181be8ef3 0x18e459c86428247 0x153431e41a9862a)))))) (q (q (q (q (q (w 0xca440541bf8d22 0x18a2091c12306e2 0xdc6311858712be 0x244c176896f068d) (w 0x20160f58bf2868f 0x28f2405ca6910d5 0x3244444825862a 0x241403c80a29067)) (q (w 0xdb4144834690b7 0xd1e4de82ed0662 0x1c8e31388330e45 0x271a442c6fd0c51) (w 0x370c0a748959b86 0x7640a7c6230c5a 0x22dc011804d100a 0x7660f589e70432))) (q (q (w 0xdc2463c32907e1 0xd4444282191206 0x231c30f86350a9a 0x7ac4f381230046) (w 0x584171437183b2 0xdc44638913135a 0x48c4f3821903b2 0xc541a441d983d6)) (q (w 0x2fcc685860c8693 0x1a1c31e868f0966 0x11821b8c315037e 0x78426881c501e2) (w 0xb8c4ec8af112c2 0xa24147816111f6 0xdc40ae88c706da 0x86445b81d90c4e)))) (q (q (q (w 0x8c0f589e709c6 0x18a20aec5710246 0x201462e880b008a 0x18d42a3812302ba) (w 0x384a0ecc3150046 0x7646e189c716b6 0x18b431a86330a8e 0x1dc09180230c46)) (q (w 0x202c1a341d98246 0x37e19480de83c3 0x18a41b689d71141 0x18b4211827701be) (w 0x22dc03b83150c46 0x7ac01181e10432 0x7660ae812303b2 0x7ac4e68bf30a25))) (q (q (w 0x57401181d90c4e 0x18342a5804485c7 0x22dc06f8bf30d0a 0x1a4417181e10432) (w 0x48c0f5815d03b2 0x12fc4db415d862a 0x18d4317844705a2 0x1dc1a886230c5a)) (q (w 0x7ac011812302ba 0x78619489e883b3 0x10d412880c707b1 0xb8e0f58bd6818f) (w 0x35aa1a3c7470d39 0x18bc3148c5d0252 0x188c31686350c3e 0x78403b836d862a))))) (q (q (q (q (w 0xe3618a838c86e3 0x8c0ec82e306e1 0x8c391815d0246 0x1de400442e38246) (w 0xdc6171815d062a 0x188c15387350421 0x18d431786291852 0x7841a880770c5a)) (q (w 0x48c01182e306e2 0x1dc31341e182ba 0x766091802303b2 0xc541a883291479) (w 0x1bf44af8b4e85c7 0x188c1b6848d06a2 0x18a431a862f0a92 0x76c5dc8afe86db))) (q (q (w 0x66c4a9804518ba 0x1524171862906da 0x18b431a862f04ee 0x1dc18a82190c46) (w 0x5740f081d90046 0x1160f581230ae2 0x7665028ae10c95 0x584587808510b5)) (q (w 0x8c02286270246 0x11421c88b2808b 0x31fa022c15d03c2 0x2afa042c6290be6) (w 0xc54400412385d2 0x76e535862e82bb 0x31ea0f0c26103ed 0x221c33241f7862a)))) (q (q (q (w 0xdb619488a885c7 0x53a1b8cb4b1ac1 0x187c2a98bf3139a 0x28fc141414f8c66) (w 0xc54311862d04ee 0x2f5c5138c5c8507 0x370c2644447862a 0x63c141848f088e)) (q (w 0x187c2a988290b4e 0xe840a7862f0c66 0xd441b182610e72 0x1ba44e68894829f) (w 0x188c319855317e6 0x188c1a881db0c3e 0x53c30f86290126 0x1bac02281eb0b8a))) (q (q (w 0x53e011862d0c4e 0xc5412389cd01a1 0x76c197808483b7 0x18a4319861f0aa6) (w 0xcbc2f98a6a810b 0x18a4042862f0d82 0xd9c51d862d04ee 0x189c31186eb029e)) (q (w 0x11401181eb06a2 0x241412380a2810b 0x23ec43f873904c2 0x13c44d4414f891a) (w 0x17c48241db862a 0x23a45b188fb10fe 0x21441987b68507 0x10e45878bca865f)))))))) (q (q (q (q (q (q (w 0x23a40b082fb065e 0x292a141c0850506 0xb6c24687eb078e 0x7ac47482830006) (w 0x7843174085810a 0x242a8854f0c52 0x21402283150c66 0xf1c23a41e18046)) (q (w 0x53e0a782610432 0x53c3c688170551 0x319400487650bce 0x2140f081dd02c2) (w 0x2618a81eb008a 0x7ac1a889790781 0x24c38e80450012 0x8c30f86290b8a))) (q (q (w 0x8644e74085862a 0x1bac24c8351010a 0x188c313862d04ee 0x7ac022800906da) (w 0x135a042c3150046 0xdac51d8a79055a 0x1140048499010a 0x53e41980a6810b)) (q (w 0x126415782db0e7a 0x31720f0c73d0432 0x18a42aa80f91846 0x31a44ca862f04c2) (w 0x12640f080850336 0xc5401180450012 0x87c46086208013 0x2601180090442)))) (q (q (q (w 0x2e7a022cb050615 0x216004830b0246 0xe3a091c3150601 0xc5420341e1862a) (w 0xa0e18a834c83d7 0xa6a154c315069d 0xc5414e429b862a 0xa7e18a829e853b)) (q (w 0x2fa2156c3150df5 0xc545fc42af862a 0xcbe18a8a228603 0x1e221a6c3150ff9) (w 0xc54014434f862a 0xdb618a856a8053 0x2e421c7c3151321 0xc545fa43a1862a))) (q (q (w 0xf1e18a8a188783 0xfda203c31518b9 0xc543fb43f7862a 0x11d618a88d0888f) (w 0x3e225fc31511ed 0xc5436c40f9862a 0x144e18a88ca8993 0x20a2b5c31511e1)) (q (w 0xc544474083862a 0x618a80008bcf 0x1b6a068c31501a1 0xc5401c46c1862a) (w 0xc5618a84c28073 0x152c3588c690d71 0xa1c13e44c38aaa 0x152e15c845d04ae))))) (q (q (q (q (w 0x1556147898f04ad 0x1c3c1948063109d 0xe5c15c842f0cb6 0x1e8441040638572) (w 0xce450383eb150e 0x18e21782b900c6 0x137425280d515d1 0x281c1f580fb09ae)) (q (w 0x31d236cc33913ca 0x2ffc57446db8cb6 0x133c26a852501ee 0x102422c845d07da) (w 0x1b6439c86db109e 0x2a1404246d98cb6 0x19fc194893f150e 0x15140eb84fc810b))) (q (q (w 0x116457484d5041e 0x343c14781470282 0x196c1cc8397109e 0x1b6435c854d0c8e) (w 0x1e5447a8ae88db3 0x9dc14d46db98de 0x14ac355868d0df7 0x1b6415280630cda)) (q (w 0x8de1f6823680c7 0x6941078a9509b1 0x11340a0839715d2 0x18c5598c1b089e) (w 0x115413988188db3 0x191c2a686b904e7 0x18e32d80630db2 0x8c436cc221177d)))) (q (q (q (w 0x13dc4ae84990812 0x120c5b185448dfb 0x1a0c2a6863a8e47 0x1a9c2a686408e6b) (w 0x1e2629481228e8f 0x26640cd81410425 0x1fae0cd84d907da 0x18da3fbc2210ee5)) (q (w 0x24223fec65f0a9a 0x1ff4532480186b6 0x1fae19c86fd0fd6 0x116420689a30bfd) (w 0x197c3b9884f168e 0x4dc630824e900b 0x47c321861f1616 0x2dc532424f962e))) (q (q (w 0x93e58b824f028e 0x1ff43b987bf109d 0x153412785431b76 0x150c27d8473100a) (w 0x133c24e83390dfa 0x84a127c7eb09a6 0x113e3fe8397089e 0x42a3dfc2771001)) (q (w 0x2016297852b1bb6 0x1bf42a2844f14c9 0x93c3f584d30672 0x246c24e8d4c849f) (w 0x93e1278394889f 0x137424e80d51ab1 0x281c1f580fb09ae 0x153431c46fd93ca)))))) (q (q (q (q (q (w 0x1e1c12747eb8ce2 0x95c31c424f80c6 0x1e1e4008a2904e2 0x20062a18ad104ad) (w 0x190c2e387870c3d 0x23823c3c7fd0c96 0x1534357480b87d6 0xa44b08804902f)) (q (w 0x6a42a6811f0a5e 0x8e426784d308c2 0x2d8c21887eb1236 0x6fc2958543085e) (w 0x6a64c787470e6a 0x23a430f8c610c85 0xccc0d48d0f023e 0xe64427828f00c6))) (q (q (w 0x1e1a402c24f0ffa 0x20140148bf309f6 0x21ac0d481bf0a5e 0xce403183510666) (w 0x1ff4427828f131e 0x1aba3c3c399049e 0x1fac3c3854d1452 0xa3c4c781a9146a)) (q (w 0xccc19c8ac5109e 0x93c1a880630732 0x6a662681bf0ffa 0xbcc27d805300f9) (w 0x21ac4d08219116e 0x18c0d482c50ee6 0x11820d4c7fd049e 0x1e1e05880d5119e)))) (q (q (q (w 0x1fdc39c884f0df9 0xd7c1b1891b16c6 0x1bf627b84990db2 0xca426b83eb0e71) (w 0x13dc24c86d90dfa 0x8b411280de8db3 0x2ddc3ca8d5881bf 0xfac26b849d046e)) (q (w 0x93c36c81a901be 0x150c40540df80c6 0x93c36c82c501be 0x2e6c4ca40df80c6) (w 0x18c12786d90352 0x2dc43e8230845b 0x6a43ca822c8dfb 0x8b6031824f0db2))) (q (q (w 0x2dc179886b16cd 0x8dc1168b4b135e 0x1b640d48cd901be 0x37e2a28063049e) (w 0x24227879516c9 0x150c2178b63116e 0x1b640d4823701be 0x353206fc063049e)) (q (w 0x246c24e84d31136 0x6a42a28b6318de 0xca419980630db2 0x24ca116c24f01be) (w 0x1cb40b784890e56 0x79c05b4237841e 0x50409d823710d6 0x1354109820f0296))))) (q (q (q (w 0x2b1451a8219099e 0x13ec637896f11c2 0x1b640d4822d0a86 0xe4419c832900c6) (w 0x19ea06fc24f01be 0x1ae2116c27706fa 0xba4253423789f2 0x5e4256424f872a)) (q (w 0xe52179c959133e 0x2f5a1bec65b0aba 0x1542b2444f89f2 0x136c0c68c36893b) (w 0x1c1c31844a78252 0xe9418589548db3 0xbcc5438a851042 0xbce1f0842d0cb6))) (q (q (w 0x47c395c9e10c31 0xe945a3870907a2 0x14e432d82f30666 0xbce1f0842d0a6e) (w 0x263a3fbc2bf1a7d 0x128c57487730816 0x1fdc427895913b2 0x196c1f082f3151e)) (q (w 0x1f1c194837c85e7 0xd2c41b437d85e6 0x1f1c32d834b8ee6 0x104501480585e6) (w 0x24fc405c30b05d2 0xca41be8805010a 0xbcc35187c70976 0x10b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138555109679232),(2,98967590600839),(4,133605495595214),(6,80274013601808),(9,516155),(13,12416393279),(14,5030634340138847922045896944132236),(17,1094496219915993147),(19,117660630597718),(20,11677450286),(22,66498447197157976588845200),(25,132505715466441),(28,9150666050923337351265),(34,133055739789527),(36,132506252222617),(37,14027128969),(38,138555109671041),(40,132506252288153),(44,623996737628375285744263356448),(45,828761847775830152),(46,1761343),(47,14429937835),(48,9187491977934554128578),(49,9187568552323432063090),(57,136349979033720),(65,132504104566830),(66,9187568552323431981170),(78,531485236149411875),(79,1139547061274288315),(80,106663836270726),(81,106664104706182),(82,106664641577094),(83,15234908294),(84,8929260077801043804294),(85,106663970488454),(86,106664238923910),(87,106664775794822),(91,107214464712872),(99,1040455773166362759),(101,1035923583082487942),(104,9150620962150102802529),(111,1121528813466951794),(117,11678351531),(118,12483657899),(119,136351992299640),(124,106111462809647),(132,6788897249172207820842),(135,4058765615465050267686),(139,12953551029),(140,1089994267609227360),(144,12685058214),(145,531473140380483654),(146,508963388580814865),(156,1135043461848514747),(162,12953395345),(167,1094501718279282834),(174,69520835262927376312942639),(178,134156727574675),(179,1089973376486105234),(180,626472622208523625060424384684),(181,9298244511517264969931),(184,12483272827),(195,972892981119369302),(204,1080966173405634672),(212,76171514199761563503566962),(214,1076487318964682899),(216,16711688370),(217,123708548259985),(218,67074236309546),(219,7748497304349169164377),(222,9335137992516717576386),(223,138551351058522),(228,69821923019667123640688672),(231,1116994970424639603),(232,460557220555862567430465732640),(236,138554572800129),(237,481935743771099215),(239,1139547610761617589),(240,576514084523606048),(245,508960090112598033),(247,9150593965844059193473),(251,4501550554418611232830),(252,36876296268389995665547306),(254,123157785567328),(256,4722659249834531618863),(258,4722659249833994739744),(261,74961887021007882399752251),(262,9150666051479267893455),(267,132504104689837),(268,1884387),(273,1121523315976560841),(278,69521130329750717392871499),(282,8855306451275415355536),(283,1130536559927328882),(285,1117019166458437728),(291,118761685852295),(294,133055337062535),(295,1040455223477985491),(297,963883583378350214),(298,38690127525990183387750432),(299,589328979830612178112720994498),(300,9187564043225576104141),(304,9335065932723790733506),(307,1139528365952344150),(309,68009751991583457846370444),(310,14497276039),(313,9335174030111440380098),(314,1130537113307701449),(316,136904298914002),(317,9335178535360401998001),(318,1671371),(320,136904701452441),(321,67076384055370),(326,16108011631),(331,4243215057748501389391),(332,481935193277063238),(333,60478508884042),(334,60478508884038),(335,60478441734214),(340,67076316872778),(342,508960090112655377),(343,563016481593212990),(353,1085484072456175761),(355,123709555286161),(356,133054732320879),(366,133055269994707),(367,137455262777491),(368,133055135768722),(369,8265069192108703334433),(370,133605160050835),(379,1013427026764472460),(384,4612235524110300332094),(385,7084067686645966045206),(388,14497276099),(394,21270122686145945190403334896680943663),(398,1089998117846597789),(399,136354877857898),(402,76171181937670412097519674),(407,517964540790063178),(415,136904298741913),(416,123159127646304),(417,1040449723100708998),(419,1135039062525976672),(420,549489738181656650),(421,1085491219684532418),(422,5050916748227246654317405447618592),(423,576523981604839483),(425,596759038582105025218346549442),(426,136905574113449),(432,8302012232500166361208),(438,563003285641371677),(439,842258902426329121),(440,9335174031206992150696),(441,9150679559528766914738),(443,4612194978517701885969),(444,38690238206446928191029277),(445,4501537040870077489214),(447,76472860120872193640423618),(448,74962182479713672441225368),(450,1139547609419415733),(451,4722875425365692899360),(452,1139547610023583938),(453,74962293209714411527741616),(454,576514084792041504),(455,4722897968104921849903),(464,50583642456123),(465,1135041812513890484),(466,1982691),(467,9150666051479267565736),(468,13429788193594314162220),(469,76473782525630972838871234),(471,123709488242833),(474,9187564039927443767453),(475,8855450582408893153424),(476,16308985991),(478,14429692049),(480,544988887132012576),(483,4722884457307113709630),(489,9150454359204419666040),(495,14430118089),(504,8892344074954694213789),(506,1139540462862344379),(507,38690238395622304749420587),(509,36876480744838482845556778),(510,8744238626131537256495),(514,1008889889078911009),(515,12483674158),(520,1035877398157582407),(522,106664977358994),(525,74962366951659658565591218),(532,8929093430319905046642),(542,626472622208456088658266980529),(543,7084198295981418356761),(545,4722875446807511826479),(546,1121520015293784209),(547,619043468453849145890480807996),(549,1121523863249158325),(551,139103724593327),(554,1139547610023592130),(564,36876591452328371157786674),(570,4501537040870949789758),(573,130855844044995),(582,1126033512673763475),(584,599225245777933430392732778538),(585,1130536013192077488),(586,8892366588004559020166),(587,12349481129),(590,133055068029042),(591,9335147007962980720844),(595,41875732791403441952350319504230146095),(596,131953945788528),(598,1135041812513841332),(599,12953493661),(607,4722915988552020713534),(608,37783396511001936975593504),(609,9187568525928710422625),(611,864776900026572833),(612,4722915986902954598462),(613,864787345521254433),(623,105564860956736),(625,15436726383),(629,4243233078744013488178),(633,105565599522880),(640,133605160050901),(641,8781690634858846077094),(642,1117019164310954048),(644,1117024664621359281),(649,549502382632558679),(651,626470506145549903640726724802),(662,323987033015425018749485356989104517898338),(665,5132063720829920483779974551634114),(669,702645114417717281),(671,702640711069343769),(672,576527830432464958),(677,4888650043460289039740619521015984),(682,338961285274388450051860162445843688390850),(685,13466420430076284846086),(686,9335065932723723624642),(687,126453636186214),(688,1139547611231617208),(689,105565666721856),(690,133050705952882),(691,4611978786491785805853),(692,118210050777151),(693,8929061871582777819198),(694,626473226929687867000272519362),(695,131951194325104),(696,2064507),(697,616564265231515253681335664784),(698,5111761478491907553588130760482848),(699,12349464745),(700,309521584218150399996185763872),(701,1080949679992873053),(702,16040878255),(705,136355079839911),(709,16913416315),(721,83572682702872),(736,85771705958428),(751,9224466538023232061587),(752,900817243528568966),(753,102264380375098),(754,105562915258432),(755,869298643609649198),(756,113259496652878),(757,16711540905),(758,963869287847886934),(759,9798991962),(760,123155101302880),(761,7084387477404552478753),(762,136349240836216),(763,9798991978),(764,15906513073),(765,563008781253206045),(766,62128917176394),(767,1135006073687965820),(770,1094501165839007878),(776,8265105178570498179094),(779,1080969475363045439),(786,1094498968627798162),(827,1139547610023477393),(862,8264925050529462878257),(863,864786795631353905),(864,927847084542541888),(865,131956832059503),(866,121510599205058),(867,131956831797359),(868,4722659247634904252433),(869,14429863999),(870,38689795484596856347164689),(871,8855121781696299016225),(872,7895990143215137570841),(873,576525630872182843),(874,8855473062466563088465),(875,1035930730310557830),(876,599219198787665628807391805472),(877,9187568552321284808818),(878,74962293218733705947373766),(879,4612231017210124443673),(880,9150666055327894225091),(881,76473782579687914745856205),(882,8855301932278463569979),(883,38690090632493787752112145),(884,105565599940671),(885,1523835),(886,136354878636151),(887,136355683942519),(888,1080969473349263407),(889,4058765615465050275887),(890,102266258858047),(891,1094481374629748870),(892,517964540790104123),(893,495454788990402639),(894,68010047301635817849847976),(895,589329282504815960585575694504),(896,16242106503),(897,133055068455078),(898,1139548161054187691),(899,4722929468561154310176),(900,127558852821167),(901,68311392898444387619962926),(902,123709018415257),(903,132506252411087),(904,117657543163990),(905,1117024664419229808),(906,4722659249834732945440),(907,16174817449),(908,132506252411081),(909,16912957563),(910,1008911882130563130),(911,138553499058305),(912,123158188269658),(913,1126034063570641106),(914,614090803816416128957951393926),(915,138548264091772),(916,102265118572602),(917,73146432305786533309825072),(918,9298028310144627409052),(919,1139534415280070850),(920,5030634338627948937990485013037224),(921,12953518249),(922,1135024766727495766),(923,1139534414675984537),(924,1139534415615557826),(925,927843786075037774),(926,1139547611231699131),(927,75868987583448527729828048),(928,16778911919),(929,1013426478418354370),(930,8301989711202151415872),(931,1135033562820517990),(932,1135043459901522039),(933,106113140949128),(934,12550455324),(935,139101174358189),(936,15503605935),(937,1117015867252465760),(938,16711565465),(939,105558888153151),(940,130857387704489),(941,1008911879848984609),(942,563016481593065532),(943,8265069165717538734161),(944,1117010367815278650),(945,105562109378618),(946,16980492475),(947,5387097861541171830809),(948,12550455386),(949,8781618567368733720777),(950,1761475),(951,1117025761380720704),(952,1089988770453708864),(953,1085491219483205826),(954,102264380375163),(955,1139547611231699122),(956,138555110064257),(957,76473745654665222408388792),(958,9298280537558256320614),(959,1117010363989803073),(960,5132063720829920483777225571238082),(961,1139547611231748312),(962,136355549544577),(963,76171219011321789555351721),(964,581012736281559110),(965,138555109933185),(966,136355549806721),(967,136354475802753),(968,1121524411997741135),(969,136904298733721),(970,132504104575133),(971,139104395731117),(972,116560917594261),(973,5091454329735688228371558630441094),(974,71939388256781089298251974),(975,12953264264),(976,9335174027911947329752),(977,127558852591791),(978,1134992872366907451),(979,8486340029205837258813),(980,8929061886975671803965),(981,1089976668779077696),(982,9297942725251046023214),(983,927847083804196911),(984,130857387450534),(985,95667310608430),(986,13020315782),(987,14429601926),(988,14832533653),(989,72542411870136806203064367),(990,1121520017038999746),(991,4612167953620597694493),(992,118761685950611),(993,14161477779),(994,1085494517682217105),(995,133056343752823),(996,8929260075600678600838),(997,12550865043),(998,1085498366644265136),(999,16107552879),(1000,1139548159443640499),(1001,123152752181295),(1002,123156980162656),(1003,138553498763357),(1004,8486466157489234174016),(1005,563012083009585200),(1006,42041906565855799917329176297928507536),(1007,1085498917272051846),(1008,12483526791),(1009,7084382987553988771984),(1010,9150666055327893569670),(1011,6604483882421530288226),(1012,4722659249284238778385),(1013,1135020368680984654),(1014,864776896872398881),(1015,67707557569739948162424879),(1016,132506655146153),(1017,1085498366039531569),(1018,16980123829),(1019,9335174030110903509197),(1020,38690238436167345779466269),(1021,614090803336724210853124178064),(1022,138551552901249),(1023,1121528813870096557),(1024,621515421110313504439887528130),(1025,5050916750347811169620683816288450),(1027,1085484072456282306),(1028,626472622171621152804904214728),(1029,8929260081100250341583),(1030,1071983720075305129),(1031,1080980472493310064),(1032,1117027414004408500),(1033,1139548160517701813),(1034,1103510016911671490),(1035,138547123011649),(1037,1085497268072218825),(1038,1080977169931051089),(1039,1085491220019953817),(1040,1085491220020134095),(1041,13892730926),(1042,7969961780838795010122),(1043,10537279594),(1045,1080943079768596527),(1046,75566571580014598082756672),(1047,1139534415280013506),(1048,123709488226505),(1049,133606166454407),(1050,7084252354570109820987),(1051,1085491220020125890),(1052,1121530463808970936),(1053,121510464995532),(1054,105562914799680),(1055,3947959051882494025745),(1056,74962293218737005958660296),(1057,1103501219409232066),(1058,1135012665723953216),(1059,1013429227600052418),(1060,1117005970171502670),(1061,76169927342866526766587951),(1062,118211594543239),(1063,1121520016837673154),(1064,1360019),(1065,4665429614691450528371359934316586),(1066,1116998273120706712),(1067,1071984270166769799),(1068,7084387452663326171179),(1070,8154433776310325674178),(1071,133055471313042),(1072,1139547611231649980),(1073,136352327802970),(1074,9187577558973267247304),(1075,16644579456),(1076,8744779075131332714570),(1077,1013431425616593053),(1078,1085491219147604166),(1079,1597526),(1080,1117005970238578766),(1081,8929296115394223063175),(1082,126455783997574),(1083,126455515340934),(1084,549502382565417034),(1085,12953493680),(1088,16107815023),(1089,9298239979325233831994),(1092,16308986022),(1093,1117016417008984216),(1094,3947959050233226592303),(1096,1761464),(1097,9298239982623768707131),(1099,15436464275),(1100,16712007861),(1101,12953518253),(1102,15101296841),(1103,43525941669562376266309664),(1105,436899197540114461),(1106,4612122903329330552849),(1107,1117019165250478158),(1109,4501487489728901693519),(1110,4722929492202801815581),(1111,67076384055378),(1112,1094473127419191359),(1114,9187573055923462799573),(1115,1126033512673812693),(1116,133056342933615),(1117,138553901154415),(1118,136905573990569),(1119,554640663541551467771298537504),(1120,133605831098555),(1121,8265069192107898028065),(1122,123709823754385),(1124,4612235522460495913022),(1126,9298280515572386455729),(1130,131954281291873),(1132,16308961427),(1133,9187564047074940551344),(1134,132504104665233),(1135,1013429226861772953),(1136,9298244511517265076432),(1137,36876296263881448235851818),(1138,864770299802632225),(1139,3948067152569081397327),(1140,16309403835),(1141,1008885488482263073),(1142,127008023134415),(1145,900821639964467334),(1148,76171514199754417685233858),(1149,134156727894203),(1150,139104530342119),(1151,1117010364996706320),(1152,9335178535360469106861),(1154,133603280773290),(1155,562999985160208413),(1156,50583642390587),(1157,8781717646560535863494),(1158,1035925232752582790),(1159,139101174431901),(1162,1126033512673779925),(1163,11342651527),(1164,123159127523420),(1165,9224471048769685340372),(1166,126457662529583),(1167,9187577559523492823249),(1168,9335178535360200933549),(1170,864774697849143329),(1171,436899197137412125),(1173,38689795687284129957158929),(1174,123155839500384),(1176,702645110793838625),(1177,119311374639250),(1178,13356171399),(1179,4169450602749730758703),(1180,136904835801303),(1181,8265069139327850340411),(1182,75264635363109005894017224),(1184,1139540462862303419),(1185,8781487945385206186150),(1186,130307229155533),(1187,8781695141208057569449),(1188,576514084792107040),(1189,1117024662808698958),(1190,9187550532427432263849),(1191,136355549028458),(1192,1121527164602957993),(1194,589329584920792352575284904130),(1195,75264635291046463315312792),(1196,1121530463808970968),(1197,16711688358),(1198,1139547611231781084),(1199,4722803382616336891921),(1200,16308986040),(1201,1121528812259319953),(1203,8264798944239116623897),(1204,138555109933249),(1205,1080992019110232231),(1206,76171514204273412018733236),(1207,9298280541963484373200),(1208,1080992019110232248),(1210,38688024583653881836445721),(1211,113262583472192),(1213,3948071662766516789327),(1218,76473745650164369412497576),(1219,1035951073422860384),(1220,15101239504),(1221,76473561196237732485595330),(1222,6604483882421530288210),(1223,1121528814205984976),(1225,136902151217333),(1226,136905573990593),(1227,4722803380417381130272),(1229,14429937839),(1230,16980533486),(1231,1121528813870317752),(1234,1085498366912733360),(1235,576527830432464955),(1237,1035941176878686272),(1239,98968060395688),(1240,1458311),(1241,14363033811),(1242,1089998668676251814),(1244,589328979830612178112855212226),(1245,4612122903329330561056),(1247,126457998590099),(1249,9224218816401005461676),(1250,1044962122311327951),(1251,4722897966455654572094),(1252,133605092802707),(1253,1040428282691272873),(1254,16779190503),(1256,1071971074416672966),(1257,1126003273486385299),(1258,481935743771074619),(1260,136905372663977),(1261,16779108559),(1262,8892402629995650326701),(1263,486447590205251631),(1264,752161615071543343),(1269,16779190479),(1271,8966153565948462915718),(1272,864786796167815192),(1273,127006613635218),(1274,123708816728209),(1275,127008023134343),(1276,4888650045273050160951217225138208),(1278,9298280542513307295960),(1279,9334921798841533825192),(1280,36876296263881447094837295),(1284,549497982438301743),(1285,292188609947429304022713688143),(1286,1040455773166624934),(1289,8892204438074592411794),(1291,36876480744838482845556810),(1293,6825871803763126566944),(1294,76473782584192063122358484),(1298,35667554925223303646330918),(1299,508942495779250208),(1300,58830046847055),(1303,1040437078246555711),(1304,12953551001),(1305,14430126215),(1306,71939572746743123132670154),(1307,1135039612752437449),(1308,302092130261716851470801526863),(1309,1139532215182966941),(1312,16242082003),(1313,127008090284233),(1314,1085494518957662409),(1316,132504104698001),(1317,1035946125889749126),(1318,4612194960923368357905),(1319,1071983720075436198),(1320,1085498367919333575),(1321,1982587),(1322,15503655087),(1323,623997044361407791257462661287),(1327,127008090284167),(1329,1507475),(1330,1085491220020101314),(1331,9187577559522083479729),(1332,1135039612752502985),(1333,508960090381475872),(1335,136902151209136),(1336,9335178535360469369037),(1337,133053390569618),(1338,133056410632327),(1339,616566986126356214876518875309),(1340,1121515618656944322),(1342,589329584920792354225089265858),(1343,1121515617918664857),(1344,136902151110809),(1345,9150548933144977547322),(1346,76171514204273961841959128),(1347,9298280542513911234761),(1348,8929260061855977717894),(1350,133054732394574),(1351,139104932921525),(1352,12550717587),(1353,136905573990581),(1356,1130521717259067538),(1358,7084346957107501006992),(1359,9335178533709792256157),(1360,1085497266528452713),(1361,127008090284239),(1363,35667554925223303713710118),(1365,35667554925223303713710150),(1367,118761685901447),(1368,9335174029561080512725),(1370,1103497920874348738),(1371,9187564044322335940742),(1372,1089997566144528530),(1373,130857387704455),(1374,118761685672083),(1376,16711688380),(1377,355820107844632593),(1378,121510599155912),(1380,9187564047074940698790),(1381,8302030247448096030877),(1382,1139544861982818491),(1383,9335178522163913654445),(1385,1121528814205788361),(1386,131955220668463),(1387,1116991675178483832),(1388,76473081499818775199408322),(1389,508960090113040416),(1390,9224471048769685364950),(1391,1121530463204548777),(1393,4243188036150669860893),(1395,8929021365024385925136),(1396,1089970077414260850),(1400,98967590600794),(1404,8781460923787441963176),(1406,4612194984014454841361),(1407,837768498281513018),(1408,619041957887140688030858600621),(1409,36876591452328370083913778),(1410,16242155731),(1413,864790096045736000),(1415,11946811527),(1416,76473782579687914745594029),(1417,105564861513792),(1418,1085464278964977830),(1420,864749957629435968),(1421,106664776032402),(1424,134704335896755),(1425,8892204438074592379026),(1426,8302030247998388715677),(1427,105562914684974),(1428,3948040130970780164113),(1431,963875881091752000),(1432,71939609680763667063554182),(1433,1126002723596443818),(1434,1071958978312134825),(1435,4612194984014454849553),(1437,3948067152569081389119),(1440,138553566240924),(1441,121510397894802),(1442,123154295685178),(1443,72846562326919316359364784),(1445,124806650757288),(1446,1040449723100692614),(1447,11745247248),(1448,14429937798),(1449,1008911881324986431),(1450,9187519004480523329721),(1451,14429601937),(1452,9150598488137800417432),(1453,14429921343),(1455,102816351092904),(1457,16175194339),(1460,1139547611231781052),(1461,98967590600871),(1462,810742502202335366),(1463,12953542837),(1464,1507463),(1466,9335178504020361101482),(1468,136902151110825),(1472,1013426478418247825),(1474,1080992019110371495),(1475,9187577558973266985127),(1476,864786795765743679),(1477,102264246067216),(1478,9187564045973885362352),(1479,1121528814205984944),(1481,74962293209714411527602344),(1482,8892344074404938547394),(1483,9335174027362191507637),(1484,75264524673627466696597649),(1486,4243246590093725286470),(1487,599232500218713724553526886600),(1488,9335178535359059763357),(1489,1117024664621359272),(1490,131957033476281),(1491,1085495067505451184),(1493,76473561164692741804105885),(1494,136902151127206),(1495,118757524668479),(1498,1117024664621293736),(1499,106664977121414),(1500,12953444521),(1501,136904768684225),(1502,1117015867252736089),(1504,118760209195161),(1505,1134975281925840971),(1506,7896134288640320413774),(1507,134702523916454),(1508,15503737016),(1509,9798991958),(1510,8929233021562488823895),(1511,1139516820946280621),(1512,76473561182720885484126380),(1513,481935193411280959),(1514,842269348793991231),(1515,16779108527),(1516,4169432588351288246319),(1517,1013428127618662594),(1518,1116978477884440669),(1520,4722929486155488034848),(1521,1008925627905581208),(1522,562985691509030944),(1523,517963990832963654),(1525,1089973376150290567),(1528,495431696360267818),(1529,16779190447),(1533,4722803382617142657056),(1534,9187577558970179903655),(1535,12685082805),(1536,4612194984015327404061),(1537,1134986277444886544),(1540,9298086833846011830353),(1541,15906324651),(1542,8781717634463827353766),(1544,131953140580464),(1546,73148498426729669305155752),(1547,4612231017210392829981),(1548,16308813971),(1549,16711688368),(1550,9298194954321929101383),(1551,1094480274312708160),(1552,76473708765686720051503284),(1553,1121530463741477039),(1554,7084252339176946802713),(1555,74962256325246109491724454),(1557,101166613856403),(1559,136355684073591),(1560,842274296932130951),(1562,1139544861982556347),(1565,127006143873196),(1569,9298280542513306992820),(1571,810742502202146832),(1572,9261355523119974400175),(1573,136904432885932),(1574,136904298914000),(1575,810742502202212376),(1576,98967590600810),(1577,9224218816400804126867),(1578,1008923977161121878),(1580,927840490828922958),(1581,15435948079),(1583,4243233079294843084879),(1584,58827831902255),(1585,4243237584543737667631),(1587,101167150760104),(1588,139104932995265),(1592,4612231017210392879133),(1593,626472924403071553963223089346),(1595,12483256435),(1598,837755300987248698),(1600,1085495067438088337),(1602,1008905284121591904),(1603,67074236309554),(1605,38689795484596856615796783),(1608,1103505066894467201),(1610,355818458644340778),(1612,13825335343),(1616,139104530219189),(1619,106665178759343),(1622,50031806079018),(1623,6825871803763126665264),(1624,833228057832972320),(1625,549474892626935837),(1626,117659489419350),(1628,4722659249834733010976),(1632,123709555335313),(1633,8302007725600795762833),(1634,1013428676434567313),(1635,1013416579323601041),(1636,36876296268389996135407695),(1637,130857454854339),(1638,1139547609419653304),(1639,9224466535823403532434),(1640,132504104698031),(1641,75264598474125007858049218),(1642,7896075762190894997590),(1644,1121529912375124149),(1647,7969894260933338988678),(1648,3578961118364319481888),(1651,1117025762320244814),(1653,1121528813467697346),(1654,117658281361494),(1655,16308961461),(1656,16912449659),(1659,1013430875457790097),(1661,9335151503315935133873),(1662,1085469777194246313),(1664,9335016377732847435862),(1665,4612194960923368480800),(1666,76473745663655377353769117),(1668,37783101309053013278023727),(1671,72846562277375322143342768),(1672,121510330310792),(1673,126456924520550),(1675,4169401059855294529565),(1676,1121520016233611421),(1680,1090003616545956006),(1681,810742502202245148),(1682,9335137999113586016450),(1683,76473745672688416541237442),(1684,1080962878159519856),(1686,132506252443793),(1687,9150688575524651630772),(1688,7896075755594160406614),(1689,8892402627797768069296),(1691,138545579434077),(1693,1121529913448792245),(1697,864793391291850816),(1700,16241868923),(1703,113262180917326),(1704,1116994970222714923),(1706,9335169500120178032760),(1708,9224466529224052015272),(1710,9298276008122253246511),(1714,1080966172666880043),(1718,126451824091242),(1719,138554706968699),(1720,1117010369157455950),(1722,106115422855313),(1725,102264782938136),(1726,139104932790453),(1727,7895891089862395871265),(1728,139101174341777),(1729,9298122867041077305433),(1735,54408008319293133406470192),(1736,126458199466074),(1737,1135033564296872055),(1738,136353804116058),(1739,1117010365802012700),(1743,1117024663345487984),(1747,131953878589552),(1752,4612194978517702271008),(1757,9261351020068693541037),(1761,1117019163908300858),(1762,16040878247),(1767,1080990362393010288),(1768,1116971880411979792),(1769,138554707394746),(1770,1080970025790455952),(1776,8929260075601551114414),(1777,1089997567486255182),(1782,1121502422168338600),(1786,136905640911029),(1790,1035937327380496551),(1794,1080990368768385136),(1795,126458199466090),(1797,1035945572509343772),(1799,13020627090),(1802,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x634179ca550051 0x1ae427c89da86fb 0x20162ec81d50f52 0xdf61c3837d0405) (w 0x20660ca8bc709b5 0x2b0410980f715d1 0xb82414c19b028a 0x1d0c5cf485b85d6)) (q (w 0x196c1ef893d05d6 0x1f1c194830b010a 0xbae3e383290732 0xbac194824f0615) (w 0x14e429486cc849f 0x2eec32380850d62 0x94a366c4dd031a 0x1b3243ec2c7005e))) (q (q (w 0x93c43e859b012a 0x6842dd8bbb0c8e 0x25436446cd89ba 0x27f243fc52910fb) (w 0x166c16383950e72 0x1b343d1861910fe 0x191c0c681a10b76 0xbac32d8bbb09ba)) (q (w 0x75425386308d9b 0x1ae42ec864700f6 0x1ce443589950aca 0xbc1ca88150c32) (w 0x214358865b006a 0x16ea253c2eb07ce 0x6340d08207012a 0x21fe09685390a52)))) (q (q (q (w 0x21fc0c48a550e55 0x166c29b8539025a 0x191c40a89948e57 0x196c36684a70e56) (w 0x129e17580850d62 0x62452a80c90085 0x129c1758085174a 0x1cae0cd8bc88d9b)) (q (w 0x71c53e85430a45 0x1ce42078205074a 0x30430c83a315d2 0x14a40c48a5509b2) (w 0x22644278339049e 0x214358812d0d9a 0xbac3958647012a 0xcf42dd859b0cb6))) (q (q (w 0x4b404a8a1b094e 0x1ac429c85290b36 0x129c19e85bb010a 0x196c175872b0c8e) (w 0x1ae40458378849f 0x186422a85d90252 0x93c01a82c113ea 0x213c2dd872b0c8e)) (q (w 0x14a432d84a7067a 0x93e17580850d62 0x93a1bcc65b0e55 0x201410244a7806e) (w 0x68403a85bb0a7e 0xf430c8bc90aca 0x4b4294865b0082 0xde432384a70b36))))) (q (q (q (q (w 0x21435882eb049e 0x93e1d283d8810b 0xbae21980c910e5 0x11619580450729) (w 0x22421bcc85116ad 0x219c3238539195e 0x129e04286ef0a52 0x21540b683e515f1)) (q (w 0x2954022818b1a42 0x1ac4014842d018a 0x30bc29c812d024e 0x1bbc29488670c8e) (w 0x1ac2022c11f010a 0xc841e68583168e 0x186418583110252 0xbc01a8379093a))) (q (q (w 0x196c08f80450b36 0x14a44338647185e 0x1ea2022c0850dde 0xde65ab807500f6) (w 0xc42880c51699 0xf343808564879b 0x1142538379185e 0x1bbc29488670c8e)) (q (w 0xe944064045810a 0x159c11b87a8810b 0x176429c85290406 0xde66878398846f) (w 0x14a407c81290c8d 0x19fa1e6c0450d32 0xc4c16882fd0616 0x2f340d0899e85fb)))) (q (q (q (w 0xbf445744a78dde 0xfac55a42fd8a62 0x2ba229fc4dd09b6 0x295c0b986cd979e) (w 0xa40c48a55030a 0x11434c852901f2 0xbca395c19b0a72 0x11434c852901f2)) (q (w 0xbce323819b0a72 0x5f453781eb15cd 0x14a432380f90052 0x16ec02286990a72) (w 0xc4c17987c70662 0x7ac36683a283d7 0x1f1c19683ef09b2 0x14a407c802905e6))) (q (q (w 0x10ec29c80450d32 0x1caa0f5c6470336 0x3e401481890176 0x14e402286990a52) (w 0x191c4ca843b0336 0xbcc2bb81ea85e7 0x191c07c80290336 0x14e402286990a52)) (q (w 0x14a4433864683d7 0xbca0f5c1eb05e7 0x7ac358813b1836 0x14a432380f90052) (w 0x3e602286990a72 0x10452587c30151 0x29543e381890186 0xbce26a830a83d7)))))) (q (q (q (q (q (w 0x7ac0ca805302cd 0x1cae02a830a8d9b 0x8da3d4c0c50f8e 0x1ea419684d31756) (w 0x2ba40c6865b0a8a 0x16ec04c819f032a 0x11434c81eb0342 0x8de06287c701f2)) (q (w 0x8dc2078a790f51 0x65457480c50f8e 0x46c32d81eb033e 0x1b340c580c30142) (w 0xc42cd42378cb6 0x15943588207025a 0x78c27c8c531426 0x14a432d823701d2))) (q (q (w 0x654574818d0a72 0x6842dd8099033e 0x3e4022869903d6 0x166c09686b0846f) (w 0x159400a8031162a 0x176431880e900f2 0x81c2b38707023e 0x2ba40c685390a52)) (q (w 0x16ec04c819f032a 0x11434c81eb0342 0xc611b86b901f2 0x81a03cc5290db1) (w 0x2ba4098859b0136 0x6340c580d502da 0x14a408e811f03d6 0x3e402286990a72)))) (q (q (q (w 0xc461780c5086a 0x62421a808483d7 0x2160188c2f018a 0x2ba4074805314e5) (w 0x62c0b681eb010a 0xc461780c50312 0x21615281e08063 0x27720f5c42d11b5)) (q (w 0x254457442378816 0xf842058a8f074a 0x128c4ac432d931e 0x1a341ab82fc8acf) (w 0x19fa17ec0450d32 0x129e1898045094e 0x127652f849d0615 0x2c1429144a7894e))) (q (q (w 0x13e45af840b03c6 0xc2c6fe8de10316 0x1f1c61789d9061e 0x1ae425386cd8062) (w 0x1b3217ec31305fa 0x21419644a7893a 0x1b3421684a70dde 0xbf402286990a52)) (q (w 0x263c07d81ea894f 0x226457480850d9b 0x1a6429483e113b2 0x1bba36cc2fd008a) (w 0x176224ec6d9093a 0x37841b686d980ee 0x12743e3830f0616 0x11434c84a70d72))))) (q (q (q (q (w 0xdb617e803101f2 0xc144df8a991571 0x1e603c80f8860b 0x127601886d70ac9) (w 0xe8c0c48ab709b1 0x2ae403c8159031a 0xc144268875093a 0x1f1c018842f0a8a)) (q (w 0x1e627f8c2f06da 0xc1600189bf1495 0x2dc42cd818d0d91 0x186407c852916ae) (w 0xc1405484a78062 0x1e63e3803100f2 0x129e3e384a70ac9 0x11641f684d51829))) (q (q (w 0x21d4217880702b2 0x129c00186d7060a 0x29e403c86b90812 0x196c3e38c2f0646) (w 0x176203cc36d0062 0x11434c88a3063a 0xbf403c868d01f2 0xc7627c89cc82b3)) (q (w 0xd74260834d0d6d 0x11434c853903aa 0x1ae436c807901f2 0x5660ac8079063a) (w 0x196c1aec3a51005 0x2ba2253c6ef085a 0x129c3e28c810286 0x20e2253c6ef07c2)))) (q (q (q (w 0xcb436683a30fc6 0x2264253808503d6 0x10b40ac86ef07c2 0x14a417e836d00f2) (w 0x3e40ff80450d32 0xc540f040798062 0x14c429b85390a52 0x3240af8564810b)) (q (w 0x289c0c68189030a 0x1ac4018861901f2 0x394084415980f2 0xf3429b85390d56) (w 0x32c431880310c32 0x1e435880310c32 0x3782084c0f902b2 0x2abc187830b093a))) (q (q (w 0x4243e380310626 0xab401b859a82b3 0x1a6403c86b102b2 0x97c4b84159808a) (w 0x3e4658830f09ba 0x1f1c61786b10c32 0xc601880790212 0xa9c018831303c1)) (q (w 0x1e435881590cda 0xc602286990a52 0x1d403cc02f0ac9 0x5662ec859b0213) (w 0xc4156c0930136 0xc6022869901f2 0x1502022c41f0a81 0x10ac2a040f98062))))))) (q (q (q (q (q (q (w 0x69c0d18ae885fb 0x243c46486b88347 0x7dc35b41a78062 0x19b421581a70356) (w 0xec01e80130c32 0x1dc2b286311a92 0x15020d3c03100ea 0x4fc6c08a810f16)) (q (w 0x186421583830062 0xdec358413f8026 0x4c09f81a311ba 0x19b403d86311a92) (w 0x166c01a803700f2 0xc40d385d90122 0x56209fc2ad0c8e 0x4fc2dd8097011a))) (q (q (w 0x25e2a78540811b 0x1adc358854f01f1 0x269c318413f8b16 0xec03a856482b3) (w 0x18c463086aa834f 0x69c30c812b00ee 0x18c2095c1090b36 0x1c5c57441a780ee)) (q (w 0x222c178802d03ce 0x1e5432d883714ca 0x1a6409586b10db6 0x84a016c109011a) (w 0x1502084c1470f0e 0x151c43341e7882e 0x1adc01683670d72 0x1a6409586b10db6)))) (q (q (q (w 0x2eec433402d811a 0x1ae413286b10a92 0xe641b3886b07e2 0x1a6432d802d072a) (w 0x75c0ac402d811a 0x107401881a5041e 0x13fc2c588671052 0x16ec2ec80890b36)) (q (w 0x219a095c66d005a 0x23434c865b08aa 0xe54199886682b3 0x196c0ac8b8106be) (w 0x2242cd808d0d32 0x1ae42dd802d0bb2 0x19dc35c412b8256 0x196c2a785490d6e))) (q (q (w 0x4aa0acc08d0d32 0x2242cd8159006e 0x4ae2dd802d0bb2 0x374084851b08c1) (w 0x3f413541098426 0x292443d810915d2 0x1ac40a582cb1a5a 0x1764044859b0256)) (q (w 0x23434c85bb005a 0x2340248698805b 0x25c35b40fd805a 0x3f435881ab012f) (w 0x426016801b0062 0xa4095c0410cd9 0x1ac4084841f083a 0x35bc016801b01fa))))) (q (q (q (q (w 0x426058842903da 0x5661ca87b900d9 0x4fa0fbc58b0a81 0x12c0ac86c5087a) (w 0x6c05880b50cb6 0x23434c802d0356 0x1ac40978619083e 0x1ce40fb413f81fa)) (q (w 0x107c09f870d072e 0x424108812f0c32 0x23434c80310cb6 0x6ac35b854f0036) (w 0x3f607e86b1005a 0x226a084ca530a81 0x10642a040fd81fa 0x2f040258070827f))) (q (q (w 0x3c2f041ab8732 0x5ee574817b00d6 0x2cc06b879900d5 0x6ac19d833502f6) (w 0x3f40d18213041e 0xb6016808d0d32 0xcec04782c70b35 0x196c1b387390bb2)) (q (w 0xb4323808d0d32 0x69c2a689a681fb 0x3f42c586b90062 0xb4323808f0bb2) (w 0x1c3415a866d083a 0x176443580510d62 0x23434c865b011e 0x5ee2cd802d0c8e)))) (q (q (q (w 0xd403d86f50ad5 0x1534018841d0aca 0x3f435c817b005e 0x19b20d1c02d0c8e) (w 0x5ec0d181a7806e 0x2f243ef88408347 0xbc028818d00f2 0xe6419e88df051e)) (q (w 0x1a640d186b10596 0x1e60bd865b011a 0x47c09e82010c31 0xa3c1488079003a) (w 0x176419e88df03aa 0x1441658cc70732 0x15340bd81a30d62 0x1a6432d80fd0d72))) (q (q (w 0x760168647011a 0x23434c865b19ed 0x2b542a04079803a 0x1adc15f82b10aa6) (w 0xe5c1ca833d11be 0x23434c80310cb6 0x18c40098d49003a 0x159401d861900ee)) (q (w 0x166c04785d900ea 0x76016864700f2 0x1e60fd80350c31 0x16ec04a859b01f2) (w 0xb4323854d003a 0x3f421581a681fb 0x742dd80950b36 0x11207ec02d0c8e)))))) (q (q (q (q (q (w 0xd9c69686b10aae 0x1e401880fd0d72 0x2542cd808d0d32 0x742dd808b0bb2) (w 0xa207ec02d0c8e 0x166c03c80fd006a 0x191c00e85bb012a 0xd9c2c58079805a)) (q (w 0x742dd808b0bb2 0x23434c802d0c8e 0x14840f28d4881fb 0xbbc03c84e10b16) (w 0x331407e83971702 0x254045859b0bb2 0xb4323801d0b76 0x7632d808d0d32))) (q (q (w 0x3e2016c1fb08e9 0xe4c34c40798026 0x2046c2a5054e 0x107c01640fd8f26) (w 0x154426186b682f7 0x69e4d888748347 0xa6a0d5c2ab0539 0xd6c22341f79632)) (q (w 0xa4621a83d884d7 0xd22156cb3b0c85 0xaac14d42f185a6 0x187c03d8b12862b) (w 0xab441e432d8026 0x187c32081a702be 0xab6196863d0026 0xf6c32282ab0885)))) (q (q (q (w 0xf5421685890de2 0x5c55d802f107a 0xdb62978003002a 0x158a1bdc2b90d99) (w 0xab41d2860306da 0x118c19680130c3e 0x58451781a6855b 0xcb4009861f1112)) (q (w 0x190a0d3c2ad0c8e 0x1d5a156c35103b6 0x13b42a041a7834e 0xdb61a88348865b) (w 0xe8e294852708cd 0x10bc53282850aa9 0xafc19983390652 0x76402687fd109e))) (q (q (w 0xb4c3c443cd8e3e 0x1cd418981a9037e 0x1c7c0ec804d0652 0xfc614b81be87b3) (w 0xca439a8c1d07b1 0xd7438f804d079a 0x7640d484630ffa 0xf3438f804d0652)) (q (w 0x10b41f886a686bb 0xc4c0ec81a906ba 0x1c7c02683290e6a 0xea21aec3cd0fd6) (w 0x2adc0c443a98ab6 0x21b40b5803d09aa 0xf3615f842f0082 0x1f641f0842d14f9))))) (q (q (q (q (w 0x14a40918233079a 0x15343fe884f0626 0xb4c23183a506ba 0x7640d483290e6a) (w 0xd760df871f009a 0x6a423189fd1041 0x1c7c0ec835d009a 0x6fc13882f0879b)) (q (w 0x2a141e683eb04ae 0xae4217882106a2 0x6a423187fd0a4e 0xd7438f804d03b2) (w 0x205c32142f18e6a 0x23841ed8c5f079b 0x1d1c17887eb0e6a 0x6a42318393150a))) (q (q (w 0x1340ec835d0e3e 0xfc614c81be87b3 0xf6c1f08a0b0e8d 0x1340d4852b0a52) (w 0x76417887eb0e6a 0x1faa20fc3cd0e3e 0xf6415282f107e2 0x25543a343f1879a)) (q (w 0xe9420f83f10472 0x118c3fe83d9058a 0x1c7c02681d90352 0xb1617887eb0e6a) (w 0xe4c0df82a50531 0x8e41ae846313fa 0x1d1c39a82f10fd6 0x6a416283cd085a)))) (q (q (q (w 0x6fe38f804d03b2 0xe7c0df83db12f5 0xb142168747079a 0x6a439a82f10fd6) (w 0x13638f804d03b2 0x1c7c02687fd0695 0xd7438f839903b2 0x2c2c2ac8c84809b)) (q (w 0x6a453180ac8353 0x136c1f68c91155e 0xc24026877b09ba 0xd8c3b58738837f) (w 0x1343c782b91042 0x1ce20ecc42f0612 0x6a2162c8211062 0xbc620584d71922))) (q (q (w 0xd2e0268ad307d6 0x3541aec1950351 0x6fc184804d058a 0x202c29243cd83b2) (w 0x134412c83cd046e 0xd2c118840908b2 0x10bc02682c501aa 0x7640df8309100e)) (q (w 0x5d407b81a8879b 0x8c420483cd16d2 0xb140df80d50696 0x6fe026830903b2) (w 0x2e9c22e83eb1a49 0x10bc0ec8807037e 0x18fa0dfc309009a 0xf3646a86970aae)))))))) (q (q (q (q (q (q (q (w 0x1d0c1c9837f061d 0xc2402681bf079a 0xc2439783cc837f 0xa8418743d9809a) (w 0x10bc0ba81a9046e 0x136c45e8309058a 0x6fc1ec81d90946 0x102c1ae43f1809a)) (q (w 0xc2416282e90a4a 0x76425184db117a 0xc2c0ecc04d07b2 0x5320dfc1bf07e2) (w 0x24e422c42c5846e 0xf342178323100e 0x13453c84090652 0xf660df8329079a))) (q (q (w 0xfc632985590c6d 0x77c61a81e30351 0xfc41ec441f809a 0x93a1ecc1bf0652) (w 0x1492127c113133a 0x13dc05a82371022 0xf9412787dd029a 0x92c204845d08b2)) (q (w 0x11ec29987390462 0xae41908327085e 0x6fc1ec878f0f0a 0x154c30f41bf809a) (w 0x206c36e424f8c66 0xae423d873914a2 0x1e3c3c28821085e 0x154c35b43d9809a)))) (q (q (q (w 0xb4c24584298c8e 0xd441d0443d85a2 0x1e143c7882110c6 0xb4c48d8646888f) (w 0x218c10c81af004e 0x154c65985da88eb 0x111c21e815308ea 0xd9c29381af004e)) (q (w 0x90410c886306be 0x208439c836313a2 0x1e3c15c847b009a 0x158a120c785085e) (w 0x90412780ef0aa6 0x90c2878515037e 0x1ce41b183d913a2 0xae423d804d1042))) (q (q (w 0x9063c2842f0f1e 0x90e3a28557101d 0xf32127c4a309ad 0x1be434c42438486) (w 0x1be432343d98ab2 0x111e1f6841e887b 0x1564320447588b6 0xfac4dc448b8d26)) (q (w 0x11745d3847b0812 0x191a24ec42f03d6 0x1a2a253c6b10aae 0x2cbc2ab867d05a6) (w 0x11ec56c89d08987 0x1a542ac864289db 0x10450480288a37 0x14bc29384750e3a))))) (q (q (q (q (w 0x8c42518a67085e 0xadc02683f10566 0x71c15c851b0482 0xacc11884a3123e) (w 0x13412083f1056e 0xd441ec454d8572 0x11d45b485250e3a 0x128c533842f123e)) (q (w 0x1341f882b30462 0xd4421e82b9056e 0x11d45b485250e3a 0x10bc533854d123e) (w 0x128c39081bf18aa 0xfc415b82b30462 0xade02682410572 0xf661f680d5174d))) (q (q (w 0x13411b81750351 0x147c4008524887b 0xfac1f0845309a2 0x11d624e842f08f6) (w 0x10f423a82f108b1 0xf6402681bf085e 0x1e82178c241056e 0x208439c8ad307d6)) (q (w 0xadc217847b05e2 0x1372178c04d0482 0x8dc0d4445388a6 0x153602685231026) (w 0x12940d481331829 0xe4c2a684f909b6 0x95c1f6827d050a 0x114c569898f08b2)))) (q (q (q (w 0x11ec24e82f10ac2 0x6fc026842f056e 0xe641e642418482 0x8a439742b78482) (w 0xad41588243009a 0x9041e68295056e 0x1a642ac86468453 0x1e1419c83cc8483)) (q (w 0x1ab42a98642856f 0x10bc1ec843c85e3 0xcc15b43d98f1e 0x154c2f244538452) (w 0x273412b45558bea 0x114c217847b037e 0x191a2adc78f0572 0x2f9c35b456397ce))) (q (q (w 0x8a418985630aa6 0x1e3c436823310c6 0x13dc27c81bf004e 0x8c22adc04d0ab6) (w 0xccc23d82570fee 0x34822b1c42f0572 0xf643f188610226 0x8c417782ed1072)) (q (w 0xf844c786cd0812 0xfc42178257093a 0x8a4229855b0ac6 0x35622c5c04d037e) (w 0x13dc24387ff02de 0xf5c1d280cf10c2 0x166e41c83e1079e 0x1322ddc9df0051)))))) (q (q (q (q (q (w 0x2f9c12045d991fa 0xc4c2cd82330bb2 0x1c840df8c55085e 0xb9c177804d0d8a) (w 0x166e11483f1100e 0x116c26a80411829 0x102c292841f01ee 0x10bc02680b50162)) (q (w 0x14922ecc22905de 0xfb422881a917fe 0xd722f0c04d09b2 0x17642f0835d833e) (w 0xfc440382ef0d8a 0x114c2b1858b0b36 0x156c02681bf0452 0x120e27b84828bb3))) (q (q (w 0xb9c2cd82190bb2 0xfc42c5880705de 0x6fc026855b0ac6 0x90a173c4530452) (w 0xf3414a82438562 0x155c31b82308563 0x89c22a42ef901e 0xccc15882ef0ab7)) (q (w 0x1341738785079a 0xe8a158c4530452 0xe8e16982e7873e 0x19f434586a10d52) (w 0xe8c32145638aae 0x158c31d863d0c82 0xa1c142851d091e 0xccc50e82ef094e)))) (q (q (q (w 0x10bc3c283cd0432 0x8a40df804d0a86 0x187a142c2b108a6 0x123c28e84f91402) (w 0x129c169839f08ce 0xf34427828712ba 0x13429585290a4e 0x6fc31d821d04e2)) (q (w 0x8a41588ac50c7a 0xb1429243a388a6 0x127422c84cf07da 0x6fc02682b30812) (w 0xe8c13e82b38452 0xac45628641050a 0xb1608284530452 0xe8e3c2878104f9))) (q (q (w 0x874229804d058a 0xa2162c2850562 0x190c162849d8082 0xe8c02642c58a5e) (w 0xa14158821d08a6 0xace02082b28747 0x213c2298ac5050a 0xac410e83a30452)) (q (w 0x123c5668d648ac7 0x1aa4014846707fe 0x129c1cf804105a6 0x19f434586a10d52) (w 0x213c143895d0ac6 0x14ac2948527158a 0x114c0df804d0a5e 0x155c158821d04e2))))) (q (q (q (q (w 0x6fe1d18229058a 0x9f2121c2b90485 0x6fc1e68ac50566 0x114c11482850746) (w 0x102413e41bf8562 0x1e3c1e6859b131e 0x6fe0df82b1009a 0xccc3c282b91311)) (q (w 0x1a2a142c1bf0452 0x6fa159c63d0aae 0xa5412142c5872e 0x6fe14281bf08a6) (w 0xac40df8ac50589 0x19f20dfc22908a6 0xeaa114c63b0aae 0x29e429642439036))) (q (q (w 0x10041f8852b0a4e 0x1ddc120839f0812 0x122c28d87d10432 0x324429083d91072) (w 0x10bc2a6840b0352 0x6fc1e68963009a 0xf6426d83970f1e 0x102c0d48c910a42)) (q (w 0xf3421789630a9a 0x1340df83970f1e 0xaf415d83cc850b 0x27ac1e642b1837e) (w 0xb163bf863a8577 0x27ac17782b7058d 0xa1415d835f06c6 0xa1615881bf009a)))) (q (q (q (w 0x150c23d84550099 0xf343c282b1050a 0x1e3c54981a88577 0x116406c81431982) (w 0x6fc287850d08ba 0xac41428543009a 0xf6429243a38576 0x50c0d48c9109b6)) (q (w 0xa142a1804d08ba 0xe8c1c9878f12c6 0xeae15d81bf0562 0x11d40bb81d905f1) (w 0x6a411884d709b6 0x102c20485110a16 0x1e3c4b1834b0756 0x1340df83a30726))) (q (q (w 0xac4142854308f6 0x2f9c62a41d98576 0x10244e88a790466 0xc4c158854308f6) (w 0x13dc120872103b2 0xaec3c7804d050a 0x29e413e8a3485f3 0x11c149427d88f6)) (q (w 0x39413e83ff04e2 0x4f42458029073e 0x90417c845d131e 0x149c3c7871d0a36) (w 0x13e40df852f0a56 0xa142a1804d09ee 0x34b40ec82bb0562 0xa2023c2bb037e))))))) (q (q (q (q (q (q (w 0x4f438e851b0de6 0x11c6878739023e 0x11ec15d81d90066 0xac4142854309f2) (w 0x134297852b037e 0x24ec2ac8490808f 0x11c29585270046 0x146c07283510e42)) (q (w 0x18e42ac8664837f 0x14a41d941d9808e 0x11b2138c39f0a56 0x14a429382d502aa) (w 0x39c07183a882ab 0x14ac293815511c6 0x85411e809d09fe 0x134295852904e2))) (q (q (w 0xe7c0ec83cd0876 0x102422c83db07f2 0xa5c62a8a7904fe 0x1342958527073e) (w 0x1e3c1f883cd0626 0x29c204ec1d904ee 0x245448d8a790046 0x274120849909ee)) (q (w 0x1e3c023804d0e42 0x146c10c83f1079a 0x133c22340238916 0x2761e6878f08b2) (w 0xa5c120849915b9 0x1e3c189804d0e42 0x29e4071cc5503b2 0x86404e80e78812)))) (q (q (q (w 0x122c011871d09f2 0xfc41e6878f009a 0x29f447e83a48047 0xf844c7840914f2) (w 0x1e3c023804d0046 0x6a2011c3f1079a 0x1343bb816d033e 0xd7426c409d8f1e)) (q (w 0x2b7c20f41558f1e 0x3dc0aa42158f1e 0x29e40df8a7082ab 0xfc43c7804d01c6) (w 0x10b42458b630a86 0x14bc1e684310052 0x318c12040e38e3a 0x13438e80e30932))) (q (q (w 0x146c216848b0f1e 0xf3401184310052 0x149c66440e38a5e 0x1c840dfc39f0a56) (w 0x10b4245851b03b2 0x13424c8241079a 0x85211ec0230f1e 0x8561e6844d0892)) (q (w 0xf343c7844708c1 0x8f410a80e704e3 0xfc43c7804d01c6 0x10b42458b630a86) (w 0x1c82071c3cd0046 0x9c41a8871d13aa 0x1e3c23084cf0a3a 0x10041e6851b03b2))))) (q (q (q (q (w 0x134011854301c6 0x1340aa851e81cf 0x5561e6844d0a86 0x9041cf87e70309) (w 0x554247849909a6 0x146c071840101ce 0x149c011842d0916 0xf343c7804d0a52)) (q (w 0x14ac37d87208047 0x8c28d82a503b2 0x4dc5cb81a88047 0x1e3c02684570266) (w 0x14ac14d40e3879a 0x213c17840e784ee 0x21220aac0230cae 0x8c023864d109e))) (q (q (w 0x18e0318428842b 0x154c3528655109d 0x218a11ec0230c82 0x5540738651109e) (w 0x8c15f8215054a 0x1c005855481cf 0x9f614b82c484e3 0x9fe1f0842d1995)) (q (w 0xa1607389890045 0x8c4423826914f9 0xac61b183968527 0xa1401180470526) (w 0x134073854304e2 0xc9c13e823c8577 0x218c15d85330456 0xc4c0268543074a)))) (q (q (q (w 0x8c031828501ce 0x9f613880471092 0x8f4162829710c5 0x21240118313108e) (w 0x1b8a11ec271008e 0x10b414942bb86c6 0x9f415d823d074a 0xa14023804d04e2)) (q (w 0x344a11ec02300c6 0x193c13f8651052e 0xc4c10a884f000e 0x8c11e832900c6) (w 0x8f4073804d0ab6 0x9dc15440638046 0x8c0738396842b 0x1a942a98640847b))) (q (q (w 0x90c434829284fb 0x39c2958527085a 0x218c13b84f7050a 0x9c411e836302aa) (w 0x118c06f8849009a 0x556023802300c6 0x90e02684f71235 0xb442ef88c100f9)) (q (w 0x145422c84310246 0x86413e82390486 0x98413482c502aa 0x9c411e873906ce) (w 0x118c27b80df1092 0x14a4073828500c6 0x8c1898047009a 0x25744348a1c80c7)))))) (q (q (q (q (q (w 0x155c35040e789ee 0x2e041cb41238c82 0x9dc293887882ab 0x8c3c283290452) (w 0x39c253423d80c6 0xca42958527047a 0x1e1419982ef06c6 0x1340118063056e)) (q (w 0x13dc50e402384ee 0x18c01182b281cf 0x18e42ab866a8047 0x155c354423d808e) (w 0x90e031823d0046 0x18c11e80230c85 0xd9c1ca40238486 0x90e14c864280c7))) (q (q (w 0xc3c2c482330556 0x8c0268739058e 0x18f43228637079a 0x9f61e68023072a) (w 0x94e12d801704a5 0xe5431e82d30559 0x9f411483cd0046 0xe541e64285894e)) (q (w 0x1f6412142938046 0x1624155863d008e 0x25144c542438c8a 0x90c1f387390ada) (w 0xa1427b87830932 0xf343c28023009a 0x20ba121c27d0c6e 0x18dc121827d858e)))) (q (q (q (w 0x90e0268023079a 0x155c15982990d51 0x76c35442858486 0xf9c3c184a70986) (w 0x1e1414282390246 0xa4c159873906a2 0x8c1e686590452 0x76e1218557009a)) (q (w 0xf9c1ce83b30245 0x13dc3c18a1d07b6 0x1ce43c2852b0a52 0x155c011865906be) (w 0x1341e682930486 0xaa613b832e850b 0x155c15983510d52 0xa1425384c30486))) (q (q (w 0x4400f42858526 0x137413789b501b6 0x8e409183e70f06 0xa9438682850466) (w 0x1e14011827d03b6 0xf3402682930e72 0x8a412185570cb2 0x441ef84548023)) (q (w 0x155c32c82930e72 0x1343c283cd0486 0x7e011830a8023 0x7c62a82730589) (w 0xb4c168804d0a8a 0xc2432740db8022 0xb4c01180db0247 0x36c27c818681b7))))) (q (q (q (q (w 0xb4c1688023009a 0x61e38c882e81b7 0x90427b84990e45 0x1320edc04d01be) (w 0x8a60088023030e 0x36c0ed82710f1e 0x8a206dc01105a2 0x36c39080db0ca2)) (q (w 0x8c3c18b0481b7 0x2902114c04d0f1e 0x1e0c2a1851d0946 0x8a4026878f0046) (w 0x3dc16185728487 0x8c28e85230946 0x223428d426f809a 0xa413784f90e3a))) (q (q (w 0x116422d811f01c6 0x13429782290486 0x38e1f8878f0022 0x1f2114cb9f05b9) (w 0x239c0f98c5505b2 0x10f40ba82a50352 0x8bc251853f0a4a 0x11c27c851b0452)) (q (w 0xfac39083f10046 0x38c1f0848b07da 0x1343c7895d0022 0x9be25182288487) (w 0x9bc28e85430485 0x8c023804d12ba 0x4407183e107d6 0x13dc11442438f1e)))) (q (q (q (w 0x28745b1843c84df 0x8a42b0800916d2 0xba4118828904de 0xfac1f683e10486) (w 0x8c023804d01c6 0x38e1f8878f0022 0x8c026809d0ac1 0x285c120409d8f1e)) (q (w 0xf842458219013a 0x1e3c008852b0a4e 0x90204ec51b04ee 0x1e3c0118783037e) (w 0x91416e41bf809a 0x159c21683cf0462 0x1e0c1d281bf0916 0x102c204851b013a))) (q (q (w 0x8c02680e30802 0x1c841f8878f0022 0x256428589cc813b 0xf3c00f825281c7) (w 0xf842168047074a 0x76c23180e3131e 0x8c026878f013a 0x2a845ce40e38022)) (q (w 0x31540d4823901ee 0x14ac00f85231026 0x122c28d839f009a 0x1e3c04e81db01c6) (w 0x25ec62a41a98022 0x150c22c83db0616 0x146c1cf80230352 0x2740ed80e30916))))))))) (q (q (q (q (q (q (q (q (w 0x31520d4c0110f1e 0x6a4152801f11ce 0x38c28d848b0e42 0x1e3c01189d9013a) (w 0x146c13b836d0022 0x7e39080db0a4e 0x7c2008a390a35 0x2740ed80e30916)) (q (w 0x14ac293878f0e42 0x22ac328401f8022 0xe4c1a887390cae 0x85204ec3eb08a2) (w 0x2e52071c52701b6 0x149c06d809d0f42 0x13401180110ca2 0x27412780e3003e))) (q (q (w 0x8c00880db003e 0x31ca071c527009a 0x7c04e80e30cae 0x134011801101b6) (w 0x239c32b409d8a4e 0x2e5432a81230ca2 0x38e1278393054a 0x6a632882a90cad)) (q (w 0x4406f80db05cd 0x1a1a0dfc48f003e 0x36c29381bf1156 0x26340e241bf86a2) (w 0x18b20edc5290a4e 0x6fc34481db0742 0x1dcc23080d5153a 0x13745f981a904fa)))) (q (q (q (w 0xd4412780df01b6 0x38c28c850d091e 0x8c008801f013a 0x35601184d7009a) (w 0x332c06dc773131d 0x13412780d5085a 0x27400f80110046 0x8e45558656813b)) (q (w 0x14a40c386550246 0x37c04e83e107b6 0x1340118011003e 0x9c40c3409d8a56) (w 0x8c026801f013a 0x332c4aa40118022 0x2c006401f87c2 0x10b41d2894c813b))) (q (q (w 0x36a06ac3ed0f06 0x61c11e40db8ace 0x8c008864d03b2 0x1822008c04d008e) (w 0x163446181330d92 0x102c5cc80db171e 0x159c008863918b2 0x3541f0842d1996)) (q (w 0x267c0c68959094a 0x102411182308047 0x201c366898f1696 0x332c06a84a50046) (w 0x25642b383e1085a 0x11e62d85408047 0x29ca026c0110a81 0x21dc55c40d58006))))) (q (q (q (q (w 0x13dc27c8041007a 0x1502071c02313d6 0x6fe30481a983f6 0x188c271834f0cd9) (w 0x76633384f909ee 0x71c0f18cb90c45 0x172c04581d91202 0x6340d08bab0b5a)) (q (w 0x193426b84db07d6 0x27646be8c590816 0x4c277854083b3 0x10c40998b0083b7) (w 0x76c31181e3037e 0x12646f1866d09c6 0x27646be8c5903b2 0x76424c8a8d0c9a))) (q (q (w 0x38c00880230c72 0x188c27189a6837f 0x378c0df84e109f2 0x18e400881d90932) (w 0x1502011c02301c6 0x96c1e740e389c6 0x15242a041bf92aa 0x8560f18ace83b3)) (q (w 0xa6a04fcac1013d 0x1f1c2a04223845a 0x196c25c8b028453 0x151c000422d8c9e) (w 0x1a0c109819b0d02 0x601382670296 0xbc0a5c07b0e21 0x1c42000c001047b)))) (q (q (q (w 0x219c017819b14c6 0x19f413386830a92 0x2dbc2f640018002 0x60008d75028a) (w 0x6000823d004d 0x24411ecced0b99 0x90600086750b1e 0x3c3a580811461)) (q (w 0x35fc31d85cd0482 0x163c33a809b0122 0x1e7c01340818002 0x1e7a048c00f00ee) (w 0x1734047863b001e 0x246000858f0122 0x219c2f6854f1a61 0x2b040cb82418d02))) (q (q (w 0x18ec2578211041e 0x16bc04485cd012a 0x90e000858f0122 0x90c66a819716e1) (w 0x254044863b0b9a 0x42c780910b5e 0x16bc044823c8123 0x244000858f0f3e)) (q (w 0x35e0cb821301ae 0x1243c9877901f9 0x34042e680890b5e 0x42c780d719aa) (w 0x64412040018102 0x8441078ac1032e 0x21ac40f40018002 0x52c013404980a2)))))) (q (q (q (q (q (w 0x117a000c0910002 0x1982040c3e5085a 0x112a048c67d14d6 0x69469d40d782ea) (w 0x52e513860a81fb 0x1ce211eca7f0ac1 0x2d1a0d9ccf70366 0x90639c835f07c6)) (q (w 0x26ca121c4250a81 0x1eac360424f85d2 0x7340da425394a6 0x9be1ac890884cf) (w 0x1502138c1ff0099 0x21dc2b74273884e 0xa1621b8433007a 0x1aa2149c89b0021))) (q (q (w 0x66c14942a998c2 0xace0e381b4855b 0x304215bc0c30951 0xade15b818b02be) (w 0x84a15fc17d17f9 0xb160cd8ac1119a 0x1364059826907dd 0xb242a0426992da)) (q (w 0x1ac406f86b685ab 0x2b6a06fc5490a8e 0xd9c1cb42dd8132 0x1a742fe867085cf) (w 0xbbe3628d0e85d3 0x1502178c133135d 0x12e401842f98d8e 0x1ef21a5c541065f)))) (q (q (q (w 0x18ea1a7c86b13ea 0x8542b643038606 0xfa41f380050e72 0xd7627c8007136a) (w 0x8561b184f90429 0x8a21b6c42d1591 0x11a4344439f8022 0x7ec0d343a18d1a)) (q (w 0x1b421d4c5410747 0xeae4f88b530746 0xcbc1d4c0110751 0xf365f3860c8767) (w 0x294c23582d30741 0x191c01686188743 0xcbc084402d8d62 0xcce1998ccc87b3))) (q (q (w 0xf8e40e875f0d2d 0x271a1f5cc990751 0x12c42a043f1865e 0x38e38d80e287f3) (w 0x132217fc2ff0539 0x30bc2a043ff8966 0x18d40e88626883f 0x1f5c48c41d18c5e)) (q (w 0x10f616984ea8853 0x1b32223c47b0c99 0x654677444999a6 0x68419e84dc8897) (w 0x31421a8502889b 0x114e13f865888a3 0x66c0c2815f1045 0x4c300852f10ce))))) (q (q (q (q (w 0x1ec01e8b8888bf 0x182422f80130c02 0x2b040dc85e288bf 0x66c531801316e2) (w 0x14bc433819b030a 0x2b040ee82c488cf 0x117c23383a2858b 0x188a233c04108bf)) (q (w 0x17a4009846700f6 0x117e22f84670076 0xec08d8a910bd1 0x198425d81d88237) (w 0x19ac3338a4b0ce2 0x295c239828d0e82 0x2c844d78bcf0e36 0x295405d80c302e6))) (q (q (w 0x117c0c481851846 0x15020ecc8670336 0x126413d446788be 0x3dc4d7446989ee) (w 0x2b04109814502de 0x66c6ea416f8336 0x6120ecc86703b2 0x219c0cd81d902de)) (q (w 0x34a42a78ad683b3 0x5143fa8d8108d7 0x5bc0d841458ef2 0x37520a2c1d9028a) (w 0x65c0a281890176 0x1fd43a78ad68177 0xe44130838082df 0x1fd44ce881119f6)))) (q (q (q (w 0x6c6108872f0e6e 0x196469481ed050a 0xa163bc878d0fea 0x20442ef803d0be9) (w 0x150c219827b0432 0x5bc10881b10e5e 0xa142a78d550cba 0x252c3bc878d0fea)) (q (w 0x4820b7c0bb03b2 0x34a45608235057e 0x5140ec819b055a 0x8d20d8c16f0176) (w 0x5bc0cd80bb028a 0xa160cd8a5484f7 0x2f3c142898518cd 0x5bc0cd80bb04f6))) (q (q (w 0x66c14985fe84f7 0x3f45c28bac850b 0x2e1a07ec15b19b2 0x9a20adc19b1bea) (w 0x56c5d6881902e6 0x29540cd828501fa 0x152413d82350336 0x2ec0b7819b0362)) (q (w 0x2b0205dc1d9028a 0xa4c4d740fd8242 0x3f60cd8bad01fa 0x4860c88121041d) (w 0x2b5c0a2c5470bfd 0x343c0a0812102b7 0xae4223870f072e 0x2ec21780fd0f16))))))) (q (q (q (q (q (q (w 0x84c0a089ae81fb 0x219c0cd8bad0242 0x2ada07ec0bb01fa 0x6144d78dbb16e2) (w 0x2b020b7c19b13d6 0x5be0b781739326 0x1e7414783c508b1 0x2db42578b4106ea)) (q (w 0x26241cb8015121a 0x1e2c0a0842f0572 0xa8a0d8c16f10ce 0x34cc22e85831216) (w 0x219c3c582b90362 0x2ec21780fd02de 0x37e06f86b881fb 0x3f605d871701f9))) (q (q (w 0x1c5c3cb87f503dd 0x31a4433816f98d2 0x1ce20d8c0bb01fa 0xae439783970066) (w 0x6c415c844703b3 0x3f605d842f01fa 0x1c5c3cb87f518b1 0x31620d8c0fd0176)) (q (w 0x2b0410989930282 0x19c4438819b0e2e 0x3f607e80bb0362 0x2ec07e813b0425) (w 0x2be43cb86708363 0x6440cd819710e2 0x3f4218813b0362 0x2ee07e80410176)))) (q (q (q (w 0x219c3bc81dd013d 0x25aa07ec0bb013f 0xb1407e4191878a 0xb1405d40fd8176) (w 0x75c0a283d28363 0x76208bc15b022e 0x1fd40b78c59016e 0x219c38b8217022e)) (q (w 0x2ee0d880fd0176 0x222207ec24b1391 0xc5c0f041178032 0x29c10f88c0828b) (w 0xf2430240a38146 0xc0c582df0afa 0x23a20d8c16109f6 0x75e0b0818b1b8a))) (q (q (w 0x4e4269830f199d 0x1408b81b103c6 0x33c27d848502f2 0x45e0b0818b030a) (w 0x45c482805f0c49 0x6c405088e90362 0x230410f818b11d2 0x60208bc16103ae)) (q (w 0x91a09cc0bf033a 0x6220c0c23114f2 0x2fe05f81d7833e 0x23ec0b2814f0431) (w 0x53e0c28a5302f2 0x6340ce89750b6d 0x17540c285350a4e 0x78c0f2864318a2))))) (q (q (q (q (w 0x71c0a7857103ba 0x86402f8cce829f 0x1ec02fc0a30192 0x53c48284e11112) (w 0x2584529414f94a6 0x2ccc0f18af082cb 0x15c403d805f120a 0x13c40b28889019e)) (q (w 0x1bac52984e1029e 0x33e0d1801080bf 0x120a0a7c32106c1 0x31a401141658932) (w 0x68e117849e8047 0x11220f2c557070d 0x10740d541ef84fe 0x5be0b780108357))) (q (q (w 0x117a10bc435128d 0x154406842359652 0x91e00186d681a3 0x36a134c0030fbd) (w 0x11ec12b40db84fe 0x9ee009888c84af 0x6fa142c4b90659 0x10b412041bf9996)) (q (w 0x9ce25d82728483 0x1332151cbd308bd 0x155c1be42ad8a9e 0x7ee0fd8574857f) (w 0x15aa08dc4370235 0x4c12a432d835e 0xd86217854a84ab 0x3420ebc0c103ad)))) (q (q (q (w 0x10b413440d1897a 0xdd62a783fe84d3 0x200a1bec1951309 0x4c196438184fe) (w 0xe1e0408730865b 0x1e321c8c1e50051 0x5be433896902de 0xf1634785470d21)) (q (w 0x88c14e84110ce5 0x1e545a0838a8447 0x50410880ff0f2e 0xa9414d80ba8717) (w 0x219c0b7852b0716 0x9dc2a386ac82df 0x1e5c43383c502de 0x5bc13b86af0176))) (q (q (w 0x1e5c05d8867078a 0x48408f89e082df 0x219c297815b10f6 0x5bc041842b0e2e) (w 0x47c13d415b8176 0x39465681c70422 0x2bc44ff8aff18a2 0x20c38b815b0fea)) (q (w 0x27c041c0bb02de 0x18bc2a78632813f 0x47c13d894e82b7 0x2ee4109816f880e) (w 0x219c0ad80bb032e 0x8420cbc083013e 0x11ac0f6874f02de 0x1de43fa815b032e)))))) (q (q (q (q (q (w 0x2ec041809f10ce 0x20c0cd84968107 0x66c10987f518ce 0x37b4041409f8106) (w 0x5be12f819082b7 0x1cb20c8c95b0105 0x2b04149809f17fe 0x20c0cd807f058a)) (q (w 0x17742a485d680ff 0x33404f815b095e 0x20c0cd82130526 0x179a03fc19100fe) (w 0x5f45fe8791021a 0x56c09080b901ae 0x84c08f8ac101ee 0x27e05d80830336))) (q (q (w 0xb1400986211791 0x2e1c04f80830336 0x3dc0ad812102fa 0x20c560819b0426) (w 0x27c0cd8732813f 0x306c041409f8106 0x35e1e184dc8177 0x5040a3817302b5)) (q (w 0x20e04f80830176 0xc646c183570b61 0x27e17d81e1071a 0xa4205dc5f30c51) (w 0x63c3194121818a 0x73464341418b4e 0x85c06c89ca828f 0x16244dd859e82b7)))) (q (q (q (w 0x248428e41738b0e 0x6465e1869082fb 0x65e33886b505d2 0x21844ae80ff135d) (w 0x3fc4ae419b8eee 0x5cc2c940ff90c2 0x7b66d8862682e7 0x19c210bcbe50d39)) (q (w 0x75431a429186ae 0x2e820eac7a50b8a 0xa4433142938942 0xb1609b82f08523) (w 0xba633784270d49 0xbec091837f060d 0x294c0b0805e85e3 0x100449b43078dd6))) (q (q (w 0xe2e21289a686ff 0xd4e17686c506a5 0x164a013c083004d 0x131c2e8863f011e) (w 0x19141538638871b 0xf16153862e8787 0xfe2156c3dd0559 0x227442143c994a6)) (q (w 0x330a031c36700c6 0xf4e4fa8bdb108e 0xfe62a1873f08b1 0x58c46c84d30911) (w 0x3f410c837305ca 0xdce172816305b6 0x138c29e8c5b0939 0x101e13d869e87ff))))) (q (q (q (q (w 0x996132845707dd 0x48a208c9450825 0x15940ef86210df2 0x2c32880b702ca) (w 0x1ce41108007043e 0xd3c0fa41df86a2 0x5d427c8151016e 0x1344292851d0412)) (q (w 0xccc37e40b781b2 0x3640ef80b7070a 0x2e2205bc3e707c2 0x30d404184d114aa) (w 0x2c00380130c42 0xf1c03f801081b3 0x195c20c80d90246 0xf9c40782310cb6))) (q (q (w 0xe541b1835f01b6 0x1fe07b80fb16d2 0x2c403f82650731 0x366187867e80ff) (w 0x36e14182770d55 0x2da432d83890cd9 0xd4406d80f701f6 0x2da41ca868d14a6)) (q (w 0x151206dc0f701f6 0x135c2868a5303ce 0x3ec5b4832f072a 0x1fc008801301ee) (w 0xe8434341518106 0x1644364860d086a 0x7140a9854504fa 0x189c2d8863d0116)))) (q (q (q (w 0x143424780f10ca2 0x2da4197839509ae 0x4422680f701f6 0x1fc26e818d0106) (w 0xe5452983510a26 0x77e07b80fb16d2 0x173c0e282d31319 0xd9c07881df0b8a)) (q (w 0x135c286848f14a6 0x2da4197839500fe 0x36c0a880f701f6 0x44000820681b7) (w 0x19ea078c0830c76 0x3c422f80f79452 0x36c33984dd031a 0xe5403f8351023e))) (q (q (w 0xbec091855c80ff 0x107a03fc39500fe 0x8fc1ff800914a6 0x1db41878739048a) (w 0x1fc1ca80830022 0x1c40bb806c81b7 0x1c631b873880db 0x18e2078c4991179)) (q (w 0x1320a8c5cb0396 0x8b432841778106 0x216c13c8395109e 0x294c0be848f042a) (w 0x3d40e2815313a6 0x34bc27c81e30a46 0x77e27c817d016a 0xffc5298083073d)))))))) (q (q (q (q (q (q (w 0xa5422f84f913b6 0xd7c17082151076 0x13e407a81e313a6 0x32c0c441e783be) (w 0x2c442784d3000e 0x216c17882288197 0xa5422f8a53048e 0x20c00881df07fe)) (q (w 0x308428f87410196 0x276c0f180b503ce 0x6220f3c21509f2 0x40c03f811509a6) (w 0x10e407480350056 0x2d4610851f0a8a 0xd9c0f1821509f2 0x88a015c1e703be))) (q (q (w 0x20ec08d8b4f0556 0x15144408439056e 0xd7c4e982e113a6 0x77c0f3802b01ea) (w 0xae27c821503c6 0x1982074c8471485 0x193439c80e9050a 0x85422f86630cda)) (q (w 0xe8c45586148207 0x294c1a882d3050a 0x40c27c8545086a 0x20c00881e71102) (w 0x19f208ac1df0056 0x454000863b0296 0x213c1f384dd031a 0xd7c10a80b50956)))) (q (q (q (w 0xac27c8545086a 0x4560ef87390106 0x6c124835d10a9 0xa144f980a502fe) (w 0x1c140e289d301ee 0xd440f180b5022a 0x2204015810309f2 0x1ce4041801103ce)) (q (w 0xc401640f783be 0x151421a8a5301ee 0x79c440802b09f2 0xecc306402d8106) (w 0x10d4529802d0ce6 0x220401584f90a8a 0xfc2016c08303ce 0x194432b864f1712))) (q (q (w 0x10d401680070016 0xac08184f90a8a 0x440ef81e71102 0x3a439c402d8106) (w 0x854015802d0eda 0x1dcc5c6402b83be 0xa12016c35f0e72 0xc2432d864f1712)) (q (w 0xb4003800b0ca2 0xffc5f980cb00fe 0x2c442058901063a 0x20c00881df0056) (w 0xae0f1821509f2 0x24140d883b90145 0xae0f1802b11d2 0xb65d18bb50731))))) (q (q (q (q (w 0x1fe34d809b0b39 0x2a1a051c00313dd 0xa2c0f540cb88c6 0x5d41b840e9971e) (w 0x3c6430856101e2 0x16842d980930b51 0x40e04585d081ef 0x3fc430873d03e9)) (q (w 0x21ac1cb41159942 0x52e4bb85408237 0x255a078c0ff01e1 0x126411e8561109e) (w 0x440a2864882eb 0x77e27b8844838b 0x1f1a0f1c3170781 0xbaa0f3c11705d6))) (q (q (w 0x5143494209822e 0x11a0a2c6790d4a 0x294c041801108be 0xa5422f8029022e) (w 0x11e01f820903ce 0x12ec3158d030d4d 0x27ca0f3c0271c0a 0xc5f54209974a)) (q (w 0x16e0c9805a842b 0x7cc04381010a49 0x4060948bd8810f 0x7ce290817d03e9) (w 0x5844608055199d 0x88e1d7839883eb 0x6a2114c42b0751 0x1d742ee4085810a)))) (q (q (q (w 0xf4406e8c268353 0x8fe0048394845b 0x91e31989d50d59 0x9265b58b4b06d9) (w 0x1402132c5010461 0x340c2f2428b8646 0x1602175c7270ade 0x186a178c5910f7e)) (q (w 0xd22197c5a50dbe 0x18542e1827706b6 0x5c598434989ce 0x11f42a2434f8242) (w 0xd7621a83a50ea2 0x1eca1afc8890dd1 0x18641af80c900f6 0xd761d1835d0dd2))) (q (q (w 0x58427d86cb03e9 0xd7e1d186e90c32 0xe1622f829508a1 0xd3c1c4cb5b14a9) (w 0xd7c1a7c435018a 0xd7622f829506ba 0xd3e22f8295069d 0x182c169834908bd)) (q (w 0xd261ae834f0746 0xc4c194832b065d 0x9dc11a88250c1e 0xd6c0d3845f09ce) (w 0x161430a83a30b86 0xd245ad87cb16ae 0xd741d1834f0dd2 0x8d61ae8463074a)))))) (q (q (q (w 0x29a197c3a5069d 0x30641c283498076 0xd3e1c480c5065e 0xd3c1aec0770dd1) (w 0xec2f14235846a 0xd3e03b80750026 0xe160c580c317a9 0x1c442b2843d0bed)) (q (w 0xe140a9815f0abe 0x15a411a8bd51112 0x28a422f42358076 0x8d41a78c7d0c5a) (w 0x8641af42358026 0x22c427d826a869f 0x1eb42e1852f0c32 0x8d427f86e9034e))) (q (q (w 0x174305426b8746 0x170c1ad826b0a26 0xd7411a83a309ce 0x2f4211ac083046a) (w 0x2e0403182f7004a 0x961b3839713ea 0x1592031c2350a81 0xe8c30c826b8076)) (w 0x17bc0530106 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362001441),(2,98967590600839),(4,133605495595214),(6,80274013601808),(8,1572993),(9,516155),(13,12416393279),(14,16241279009),(15,616566986126441793166385987784),(17,1139547611097399374),(18,76473413541197257288949905),(19,14362820694),(20,11677450286),(21,139103321940141),(22,1117024664621424808),(24,16241320050),(25,132505715466441),(28,9150666050923337351265),(34,4722915986902954262575),(35,117661637238919),(36,1085491218274820249),(37,14027128969),(38,864758206584176702),(40,132506252288153),(44,623996737628375285744263356448),(45,99516339658888),(46,1761343),(47,1458299),(48,9187491977934554128578),(49,4722929499901195567195),(54,118759403757704),(56,9335065932722649694272),(57,136349979033720),(60,8928800659505587011643),(63,9150593946049359388705),(64,1085494517749383337),(65,193),(66,21270122686145945190439363693699784736),(67,9335151500564001693844),(70,73148129626917696531210319),(72,72543445311136153897451552),(75,614091403999172342835942637630),(78,107212048482320),(79,76167935022434130166677536),(80,106663836270726),(81,1094501167718318227),(82,106664641577094),(83,15234908294),(84,8929260077801043804294),(85,106663970488454),(86,106664238923910),(87,106664775794822),(91,5132066195198657317092247775617196),(93,8265006138415116664865),(95,16711491719),(99,1040455773166362759),(101,9298280541962477576307),(103,133049564938337),(104,126452830773345),(106,133053390569607),(107,9187555036026388283559),(108,1089989870367948886),(109,76472860098354193490092094),(111,1135040162104877170),(113,76170813065839330810839102),(115,9335174031210079502548),(116,1121528813870227632),(117,11678351531),(118,12483657899),(119,136351992299640),(120,1139547611231650008),(123,8265006121922442043416),(124,8928800659505587011646),(126,1094501717474140307),(127,1139547611231649965),(128,4169432588351288385583),(129,8264843959344669401113),(132,1089941486487584830),(135,4058765615465050267686),(138,76473745663672971687362716),(139,1990843),(140,1089994267609227360),(141,1013424278791012509),(144,127008761233583),(145,14497112150),(146,508963388580814865),(149,133052651946062),(156,97867877523591),(159,4722915986902954631230),(160,9150422813657874776121),(162,614087780985281643245237567520),(163,563017027993165874),(165,62266763836405537397276734),(167,1013429227600052344),(168,7600923335263932358715),(170,1013430876666085521),(172,1013428675495010440),(173,1040455770481967273),(174,69520835262927376312942639),(178,1139547611231699154),(179,1089973376486105234),(180,626472622208523625060424384684),(181,9298244511517264969931),(183,131957033328807),(184,12483272827),(185,623989486730117550786159575056),(186,626472924476786462767009251512),(187,67078129041470),(189,549504033309073455),(190,1139548161054572717),(192,9187446939189165703303),(195,1139543211977146562),(200,138546787246155),(203,1135039062526771324),(204,1080966173405634672),(205,76473745663672971687264424),(209,1139544312495481045),(211,12885426239),(212,76168082564871418391527452),(213,62127709143057),(214,1076487318964682899),(216,133606703325331),(217,1139534413803233425),(218,67074236309546),(219,7748497304349169164377),(222,9335137992516717576386),(223,71939646596776410226499790),(226,74960484802728311279583264),(228,69821923019667123640688672),(231,1116994970424639603),(232,76171181910625720629411872),(234,1135009371148263485),(235,16711999657),(236,1139543211977072834),(237,576525631207882811),(239,9261360005271272529984),(240,576514084523606048),(241,544988887064903712),(242,508942496047685664),(243,5111761500860208601406340132626464),(245,1121528813870252208),(246,56219662807058773520629792),(247,9187573055923462873261),(249,626473226745130338876258680988),(250,1126033512673755323),(251,7084045179092720017472),(252,36876296268389995665547306),(253,623994321104969183787210891296),(254,123157785567328),(256,4722659249834531618863),(258,4722659249833994739744),(260,8855486621101919322258),(261,74961887021007882399752251),(262,9150666051479267893455),(266,133053390643335),(267,76170591209447962200899616),(268,1884387),(273,123709555400849),(276,864758206583922735),(278,74962256325246109491863718),(282,8389353535),(283,9335137999663073304749),(285,1117019166458437728),(286,76473745663660875314561177),(287,1094498419006431438),(288,76473450461724047117402288),(289,4722915986902551609391),(291,9150422796067500941391),(292,9187564043223227007144),(294,133055337062535),(295,14832812243),(297,1089984372406935616),(298,4722915957762339332128),(299,71939572733229025648525512),(300,9187564043225576104141),(304,9335065932723790733506),(306,8966090515553545945282),(307,563017027993165866),(308,16175194259),(309,133052652208242),(310,14497276039),(311,436899196600541213),(312,549504033107746878),(313,4722915978654872363070),(314,1130537113307701449),(316,136904298914002),(317,481928594797756463),(318,1139534415279964305),(319,136905372786883),(320,136904701452441),(321,67076384055370),(322,4722884457306039967806),(325,136905506873557),(326,16108011631),(328,1135020362305347662),(329,9335178534809303949469),(331,4243215057748501389391),(332,481935193277063238),(333,60478508884042),(334,60478508884038),(335,60478441734214),(337,58829979664447),(340,1080925487179890735),(342,4464643552723061112888),(343,563016481593212990),(344,139103322112205),(345,103912036589610),(347,131953946124400),(349,76473782579687914745897165),(351,8522904704549994856480),(353,1085484072456175761),(354,1085466478256726191),(355,123709555286161),(356,133054732320879),(362,73147612721771263837487166),(366,4169401058206027358233),(367,137455262777491),(368,133055135768722),(369,8265069192108703334433),(370,133605160050835),(371,139103322112157),(372,1117019165250486383),(373,623994322433215859820943761440),(375,8892402621749917139120),(376,47153420190272548759887888),(377,1121524414750015673),(379,133052920381503),(380,72544035462848368971006014),(382,4722915986900672561199),(383,4390820534435990601807),(384,4612235524110300332094),(385,7896071217903967928342),(386,1035946125621051539),(387,123),(388,14497276099),(394,508967236334600209),(398,139104396042427),(399,136354877857898),(402,76171181937670412097519674),(406,1089941486487584827),(407,133056410542143),(409,1139547610023633080),(415,136904298741913),(416,123159127646304),(417,1040449723100708998),(419,1135039062525976672),(420,15235145874),(421,8928800659505318387774),(422,5050916748227246654317405447618592),(423,1035933479089356863),(425,72846562326917117671702722),(426,136905574113449),(432,596756620472179850981355831472),(438,1121528813870399654),(439,842258902426329121),(440,9335174031206992150696),(441,133605092876435),(442,549505682576826430),(443,4612194978517701885969),(444,72846562295391919676080304),(445,9187564043226247192749),(446,9335174029561080225960),(447,8744265651027836411951),(448,616566986126441793166587379918),(450,102816284008511),(451,614091105789544548094541627568),(453,4722915986902551584815),(454,1008911880117420065),(455,4722897968104921849903),(456,6419975880147105972256),(465,12885418031),(466,1982691),(467,9150666051479267565736),(468,864758206584176687),(469,67707741969669577639665727),(474,9187564039927443767453),(475,8855450582408893153424),(478,14429692049),(481,8855365002463449587776),(482,8855274878243026100282),(484,8928800658955898306622),(486,6419984899992422236206),(489,1013428126678753425),(492,1089941485950525502),(495,14430118089),(497,1080987069696835665),(501,927847084542836783),(506,1139540462862344379),(507,38690238395622304749420587),(508,1130536013192208592),(509,36876480744838482845556778),(510,8744238626131537256495),(514,1008889889078911009),(515,8485961684503054647343),(520,1080994217798074540),(522,106664977358994),(525,74962366951659658565591218),(532,1135030265225379936),(543,7084198295981418356761),(545,4722875446807511826479),(546,1121520015293784209),(547,130855843946574),(549,16712097973),(551,139103724593327),(552,1040455773099507887),(553,136904701403248),(554,1139547610023592130),(559,639039),(563,576527830432464974),(564,9335174031211018813617),(582,1126033512673763475),(585,1130536013192077488),(586,8892366588004559020166),(596,131953945788528),(598,1135041812513841332),(607,4722915988552020713534),(608,37783396511001936975593504),(613,864787345521254433),(623,105564860956736),(625,15436726383),(629,4243233078744013488178),(630,626469599488078683014818291916),(633,105565599522880),(640,133605160050901),(641,8781690634858846077094),(642,1117019164310954048),(644,1117024664621359281),(651,626470506145549903640726724802),(669,702645114417717281),(672,576527830432464958),(687,126453636186214),(691,9335174030110903435477),(692,118210050777151),(695,131951194325104),(699,12349464745),(700,309521584218150399996185763872),(701,1080949679992873053),(702,16040878255),(705,136355079839911),(721,83572682702872),(733,6419953385241129238587),(736,85771705958428),(751,9224466538023232061587),(753,102264380375098),(754,105562915258432),(756,113259496652878),(757,16711540905),(759,9798991962),(760,123155101302880),(762,136349240836216),(763,9798991978),(764,15906513073),(765,563008781253206045),(767,1135006073687965820),(776,8265105178570498179094),(779,1080969475363045439),(827,1139547610023477393),(862,8264925050529462878257),(863,864786795631353905),(865,131956832059503),(867,131956831797359),(868,4722659247634904252433),(870,1121528813870252205),(871,8855121781696299016225),(873,576525630872182843),(874,8855473062466563088465),(880,9150666055327894225091),(882,8855301932278463569979),(883,38690090632493787752112145),(885,1523835),(886,136354878636151),(887,136355683942519),(888,1080969473349263407),(890,102266258858047),(891,1094481374629748870),(895,589329282504815960585575694504),(896,16242106503),(897,133055068455078),(900,127558852821167),(901,68311392898444387619962926),(903,132506252411087),(904,117657543163990),(905,1117024664419229808),(906,4722659249834732945440),(909,16912957563),(914,614090803816416128957951393926),(915,138548264091772),(916,102265118572602),(917,14497276051),(923,1139534414675984537),(924,1139534415615557826),(925,927843786075037774),(929,1013426478418354370),(932,1135043459901522039),(934,12550455324),(935,139101174358189),(936,15503605935),(937,1117015867252465760),(938,16711565465),(940,130857387704489),(941,1008911879848984609),(942,563016481593065532),(944,1117010367815278650),(945,105562109378618),(946,16980492475),(947,5387097861541171830809),(948,12550455386),(950,1761475),(951,1117025761380720704),(952,1089988770453708864),(953,1085491219483205826),(954,102264380375163),(957,76473745654665222408388792),(958,9298280537558256320614),(973,5091454329735688228371558630441094),(974,71939388256781089298251974),(977,127558852591791),(979,8486340029205837258813),(983,927847083804196911),(984,130857387450534),(986,13020315782),(987,14429601926),(989,72542411870136806203064367),(991,4612167953620597694493),(992,118761685950611),(993,14161477779),(995,133056343752823),(996,8929260075600678600838),(997,12550865043),(998,1085498366644265136),(999,16107552879),(1001,123152752181295),(1002,123156980162656),(1003,138553498763357),(1005,563012083009585200),(1008,12483526791),(1009,7084382987553988771984),(1010,9150666055327893569670),(1012,4722659249284238778385),(1014,864776896872398881),(1015,67707557569739948162424879),(1016,132506655146153),(1017,1085498366039531569),(1020,38690238436167345779466269),(1021,614090803336724210853124178064),(1023,1121528813870096557),(1027,1085484072456282306),(1028,626472622171621152804904214728),(1033,1139548160517701813),(1040,1085491220020134095),(1042,7969961780838795010122),(1043,10537279594),(1045,1080943079768596527),(1046,75566571580014598082756672),(1048,123709488226505),(1049,133606166454407),(1050,7084252354570109820987),(1051,1085491220020125890),(1052,1121530463808970936),(1054,105562914799680),(1055,3947959051882494025745),(1059,1013429227600052418),(1061,76169927342866526766587951),(1063,1121520016837673154),(1064,1360019),(1065,4665429614691450528371359934316586),(1066,1116998273120706712),(1067,1071984270166769799),(1068,7084387452663326171179),(1070,8154433776310325674178),(1071,133055471313042),(1072,1139547611231649980),(1074,9187577558973267247304),(1078,1085491219147604166),(1079,1597526),(1082,126455783997574),(1084,549502382565417034),(1085,12953493680),(1086,4722659247634904195089),(1088,16107815023),(1089,9298239979325233831994),(1092,16308986022),(1096,1761464),(1097,9298239982623768707131),(1099,15436464275),(1100,16712007861),(1102,15101296841),(1103,43525941669562376266309664),(1106,4612122903329330552849),(1107,1117019165250478158),(1110,4722929492202801815581),(1111,67076384055378),(1114,9187573055923462799573),(1115,1126033512673812693),(1116,133056342933615),(1117,138553901154415),(1119,554640663541551467771298537504),(1120,133605831098555),(1121,8265069192107898028065),(1122,123709823754385),(1132,16308961427),(1135,1013429226861772953),(1138,864770299802632225),(1139,3948067152569081397327),(1140,16309403835),(1141,1008885488482263073),(1142,127008023134415),(1145,900821639964467334),(1148,76171514199754417685233858),(1151,1117010364996706320),(1155,562999985160208413),(1156,50583642390587),(1158,1035925232752582790),(1162,1126033512673779925),(1163,11342651527),(1165,9224471048769685340372),(1166,126457662529583),(1167,9187577559523492823249),(1170,864774697849143329),(1171,436899197137412125),(1173,38689795687284129957158929),(1174,123155839500384),(1176,702645110793838625),(1177,119311374639250),(1178,13356171399),(1182,75264635363109005894017224),(1184,1139540462862303419),(1185,8781487945385206186150),(1188,576514084792107040),(1196,1121530463808970968),(1199,4722803382616336891921),(1200,16308986040),(1203,8264798944239116623897),(1207,9298280541963484373200),(1211,113262583472192),(1219,1035951073422860384),(1220,15101239504),(1227,4722803380417381130272),(1229,14429937839),(1230,16980533486),(1231,1121528813870317752),(1234,1085498366912733360),(1235,576527830432464955),(1237,1035941176878686272),(1242,1089998668676251814),(1245,4612122903329330561056),(1249,9224218816401005461676),(1250,1044962122311327951),(1251,4722897966455654572094),(1254,16779190503),(1256,1071971074416672966),(1258,481935743771074619),(1272,864786796167815192),(1273,127006613635218),(1275,127008023134343),(1276,4888650045273050160951217225138208),(1286,1040455773166624934),(1298,35667554925223303646330918),(1299,508942495779250208),(1300,58830046847055),(1305,14430126215),(1307,1135039612752437449),(1309,1139532215182966941),(1313,127008090284233),(1314,1085494518957662409),(1317,1035946125889749126),(1318,4612194960923368357905),(1319,1071983720075436198),(1321,1982587),(1322,15503655087),(1323,623997044361407791257462661287),(1327,127008090284167),(1329,1507475),(1332,1135039612752502985),(1333,508960090381475872),(1336,9335178535360469369037),(1337,133053390569618),(1338,133056410632327),(1339,616566986126356214876518875309),(1340,1121515618656944322),(1345,9150548933144977547322),(1348,8929260061855977717894),(1351,139104932921525),(1359,9335178533709792256157),(1361,127008090284239),(1363,35667554925223303713710118),(1368,9335174029561080512725),(1372,1089997566144528530),(1374,118761685672083),(1377,355820107844632593),(1381,8302030247448096030877),(1386,131955220668463),(1389,508960090113040416),(1393,4243188036150669860893),(1395,8929021365024385925136),(1396,1089970077414260850),(1406,4612194984014454841361),(1407,837768498281513018),(1410,16242155731),(1413,864790096045736000),(1415,11946811527),(1417,105564861513792),(1420,864749957629435968),(1421,106664776032402),(1425,8892204438074592379026),(1426,8302030247998388715677),(1427,105562914684974),(1434,1071958978312134825),(1435,4612194984014454849553),(1440,138553566240924),(1441,121510397894802),(1442,123154295685178),(1447,11745247248),(1448,14429937798),(1449,1008911881324986431),(1450,9187519004480523329721),(1451,14429601937),(1452,9150598488137800417432),(1453,14429921343),(1455,102816351092904),(1457,16175194339),(1460,1139547611231781052),(1461,98967590600871),(1466,9335178504020361101482),(1468,136902151110825),(1472,1013426478418247825),(1476,864786795765743679),(1477,102264246067216),(1481,74962293209714411527602344),(1482,8892344074404938547394),(1483,9335174027362191507637),(1489,1117024664621359272),(1490,131957033476281),(1493,76473561164692741804105885),(1495,118757524668479),(1499,106664977121414),(1502,1117015867252736089),(1506,7896134288640320413774),(1508,15503737016),(1509,9798991958),(1515,16779108527),(1517,1013428127618662594),(1518,1116978477884440669),(1520,4722929486155488034848),(1521,1008925627905581208),(1522,562985691509030944),(1523,517963990832963654),(1528,495431696360267818),(1529,16779190447),(1533,4722803382617142657056),(1536,4612194984015327404061),(1537,1134986277444886544),(1540,9298086833846011830353),(1541,15906324651),(1542,8781717634463827353766),(1547,4612231017210392829981),(1548,16308813971),(1551,1094480274312708160),(1554,7084252339176946802713),(1557,101166613856403),(1559,136355684073591),(1560,842274296932130951),(1565,127006143873196),(1569,9298280542513306992820),(1571,810742502202146832),(1572,9261355523119974400175),(1573,136904432885932),(1574,136904298914000),(1575,810742502202212376),(1580,927840490828922958),(1581,15435948079),(1584,58827831902255),(1592,4612231017210392879133),(1595,12483256435),(1598,837755300987248698),(1605,38689795484596856615796783),(1610,355818458644340778),(1612,13825335343),(1619,106665178759343),(1624,833228057832972320),(1626,117659489419350),(1640,132504104698031),(1647,7969894260933338988678),(1648,3578961118364319481888),(1651,1117025762320244814),(1653,1121528813467697346),(1656,16912449659),(1662,1085469777194246313),(1665,4612194960923368480800),(1666,76473745663655377353769117),(1668,37783101309053013278023727),(1672,121510330310792),(1675,4169401059855294529565),(1676,1121520016233611421),(1681,810742502202245148),(1683,76473745672688416541237442),(1684,1080962878159519856),(1686,132506252443793),(1691,138545579434077),(1697,864793391291850816),(1703,113262180917326),(1704,1116994970222714923),(1710,9298276008122253246511),(1718,126451824091242),(1720,1117010369157455950),(1725,102264782938136),(1735,54408008319293133406470192),(1736,126458199466074),(1737,1135033564296872055),(1738,136353804116058),(1739,1117010365802012700),(1743,1117024663345487984),(1747,131953878589552),(1752,4612194978517702271008),(1761,1117019163908300858),(1767,1080990362393010288),(1768,1116971880411979792),(1769,138554707394746),(1777,1089997567486255182),(1794,1080990368768385136),(1795,126458199466090),(1797,1035945572509343772),(1799,13020627090),(1802,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c41d183850c31 0xbde04182f70026 0x42207cca5301f2 0xd7617b8031019e) (w 0xc42a084250d55 0x4430c8a5305ee 0x264373435f8106 0xde61bc83968713)) (q (w 0x33e06780df0d31 0x191a1cfc04106bd 0x99e274808304ce 0x1e4164c39f0591) (w 0x44668835e80f3 0x250a03cc0790566 0x1e2058c0b101a6 0x10644d3407994a6))) (q (q (w 0x1ac40188a530d56 0x1b4a069c01100f2 0x25a1cfc6b70a9e 0xbdc018820f034a) (w 0x4d40978ae903d2 0x99c35c80d306be 0x1ac4355841914a6 0x153c196407980f2)) (q (w 0xf840df40d38d6e 0xb241ae42678d9a 0x63452a835e8593 0x4ec0088647040e) (w 0x47c00e835f05ee 0x19b420e80f8803b 0xcb600e80cf0d62 0x44c194850907ad)))) (q (q (q (w 0x1a64196824b1546 0x19fc1af84350592 0x2dc1f9432d803a 0x2de06d8a430822) (w 0x2de05b83290a11 0x1a640188329073d 0x91439c83950592 0x3840ad80b7079e)) (q (w 0x18c420c868d00f2 0xcb422783a50d56 0xbdc32d801d0d62 0xd7c21a82c90d32) (w 0x23414c401d8cfe 0x1e4194809680f3 0x19b411982450e72 0xc432d89c5079e))) (q (q (w 0xe94529843505ee 0x1ac420c867f0d1a 0xd7c16486990d56 0x25e1948ba2811b) (w 0x19b403c8233061d 0x1ce4358868d0d56 0x2c404b865b1486 0xd7c21a801d089e)) (q (w 0xb2434c867f011a 0x23405880971546 0xb2434c867f089e 0x1e600e835f086a) (w 0x196c03c8241106d 0x7433f82c90d32 0x196c41b867e80f3 0x1502046c2c90d32))))) (q (q (q (q (w 0x290c42e4097819e 0x196c04689a505de 0x7433f835f086a 0x1ac420c86aa803b) (w 0x33c07c401d803a 0x9c200ec01d00f2 0xb5203cc2f70062 0xd7c17b80310082)) (q (w 0x7fc046c01114a6 0x3cc03d80ec8163 0x84421a811d04d6 0x2de1af80b10c8e) (w 0x1d3c02080cf05a9 0x21ec05b80bd15d2 0x294c1af82f70062 0x4aa058c0b10c8e))) (q (q (w 0x83c0f486b9166e 0x7fc573811f0d56 0x4bc574813b0d62 0x2de1af80b1026a) (w 0x69435b854f0695 0x1ac45748419016e 0xbdc09d8135025e 0x1aac529801d06be)) (q (w 0x18c200ec08d0162 0x1ce44a08b9701a6 0x2ba43ed86b903d2 0x4d409786b107de) (w 0x17e403c86470276 0xd7c018865b023e 0x294c00e82c90d32 0x1ac203cc2a50d56)))) (q (q (q (w 0x2de467e86b706ea 0xbdc3a781dd15d2 0x21ec108801d0d46 0xc404b835f0426) (w 0x13403c8a5305ee 0x13652982f70062 0xc432d8739012d 0x294c164869905ee)) (q (w 0xb2434c804d072e 0x1a3447380d88063 0x1f32026c01d0d46 0x153c35884310276) (w 0x196c1cc84550d6e 0x1a6406f801106be 0x13433640798592 0xa9415a826304b6))) (q (q (w 0x1aac01880f900f2 0x7445c82c90d32 0xc61158808803b 0x48452782a11725) (w 0x295421a80c5045a 0x294c0d380110296 0x1360418603074a 0x190c31c8b19053d)) (q (w 0x20c30181210466 0x12f409f870a80f3 0xeb40d38011009a 0x20c1d28a530c86) (w 0x1dc45068078809b 0x444606804d0a6e 0x10d41d28759018a 0x1d440e080830c06)))))) (q (q (q (q (q (w 0x137a026c0830c06 0x4c432285890356 0x1d440b68b0b058a 0x13408e815b14aa) (w 0x3141d281210466 0x1360418603086a 0x3140268083183d 0xea2026c0830c06)) (q (w 0x1bc46304079896a 0x10940898028811b 0x25e1d285b7141a 0x12cc2db842108cd) (w 0x16b428b85b90a9e 0x16d419485bd0b56 0x139418040b1860e 0x108422f80b10b7e))) (q (q (w 0x16f42da84b30b6e 0xabc2df40b18652 0xe1c04b8176816f 0x118c25883a5041a) (w 0x117c19485bd064e 0xc843a180b1060e 0x168a04bc5ab0b5a 0x742d680fd007a)) (q (w 0x16c204bc0b1012e 0x169c27c85bf046a 0x20c4f840b18026 0x15fa05ec0b117ae) (w 0x16ac13b831502aa 0xf2400e40cf8846 0x1ce406785b081a7 0x10b42dc85b70642)))) (q (q (q (w 0xc9c2d580970a8a 0x36621182ae819f 0x7441981b10b45 0x151406785bf01b2) (w 0x16dc04b83290b7a 0x2dc00e40cf817a 0x16f406784fb09f2 0x25c2db84230652)) (q (w 0x13dc06940b7817a 0x2f421183290b7a 0x20c00885b7012e 0x3940948c94819f) (w 0x169c05e8bd70b4a 0x16a42db8097016e 0x313a05ec0cf0106 0x204c22c823707ca))) (q (q (w 0x10b43b984090a46 0x1ce406780bd0b72 0xc842d58847064e 0x33e1ad8282817b) (w 0xc9c067811b0b41 0x16c413b80b71af6 0x2f42df85b7012e 0x33e2d583210ee6)) (q (w 0x2bf4155892b0099 0x22b42d083d30afe 0x151c06785b90806 0x169c2d880bd0b7e) (w 0xca42de85ab016e 0x2de04b85b70846 0x16dc21183070a81 0x16e42a784b3012e))))) (q (q (q (q (w 0x2dc2da83290b7a 0x15142b48438817b 0x2f400980b10b4e 0x2f605b8097052a) (w 0x16d425983010b7d 0x169c6bd80130b7a 0x16dc04b8423016e 0x2f419381bd0652)) (q (w 0x27c42a040cf8b56 0xfd4183801101b3 0x1ce401884090862 0x16dc2118847064e) (w 0x2dc2da84b3012e 0x2f43b983290b7a 0xc606785ab0642 0x16d4259842301b1))) (q (q (w 0x16fc2a385b709ca 0x2c42a040cf8b7a 0x12cc21180cf17e6 0x151c2db84e50b6a) (w 0x25c04185bd0b7e 0xca401880bd016e 0x25e2808b948063 0x168a058c23f0039)) (q (w 0x2f6018826d0e56 0x33e14483df059d 0x3dc01780750b45 0x99206cc40503fe) (w 0x20c2d440db94f2 0x1af464a40df81b2 0x3ce01486970cca 0x3de0c38261106d)))) (q (q (q (w 0x72008c0830021 0x118c6e940f989f6 0x874436864c81fb 0x267400e41118436) (w 0x4ae234801c8227 0x294a031c01100c5 0x17e001805f0dee 0x13b2051c0a30039)) (q (w 0x4417e412f86c6 0x36606c85a88263 0x187a09ac2350c69 0x44645413b9126) (w 0x52e00881da827f 0x5560088ad503b5 0x5720adc01108cd 0x118c0b3415d8022))) (q (q (w 0x696242801c82cf 0x720d5c4870039 0x118c1d241b18912 0x70623b801c837b) (w 0x720edc4810039 0x11bc00e41dd88fa 0x7fe008820683d3 0x782103c46305c1)) (q (w 0x444a441e18022 0x84627b801c841f 0x72109c4990039 0xb6c00e421d85ae) (w 0x8fe23c801c846f 0x72120c47f0039 0x44220424588e2 0x98e008850684b7))))))) (q (q (q (q (q (q (w 0x72132c46309f9 0x126c00e416182c2 0x58e0b1801c84d7 0x1c52101c0110405) (w 0x118c3b742718022 0xa26460801c8507 0x265a14cc8e90039 0x222400e429f8022)) (q (w 0x68e0d1801c8543 0x1fe215ac8b50039 0x444e342c58022 0xb3e46c801c8593) (w 0x7216ac011134d 0x4445642d7916e 0xb862318a7485b7 0x72177c91b0039))) (q (q (w 0x245400e42e585ca 0x9d613a801c85ef 0x2a2217ec01117f5 0x118c539430188c6) (w 0xc9e00887e88643 0x2c12196c4631571 0x441c7435d88c6 0xdd6008844286bf)) (q (w 0x72100c0110401 0x2da400e438f92c2 0xe862318c48873f 0xfda0b4c46302d1) (w 0x218400e43a58022 0xece682801c875f 0x1b221dcc46314ad 0x118c37743c18022)))) (q (q (q (w 0x8160088204878f 0x12fa1e4c4630f8d 0x118c61743cf8022 0xf4e2318de287a3) (w 0x721ebc46319cd 0x118c08c43df9c2a 0xf962ef801c8233 0x7201cc0110071)) (q (w 0x106c00e43ef891a 0x956008825487e3 0x1c021f9c4630f91 0x118c38143f588c6) (w 0x936231824c87ef 0x72054c4630151 0x440e442df85be 0xffe008895e8393))) (q (q (w 0x352004c0090039 0x118c15d40d588c6 0xa1600882848577 0x72208c4631369) (w 0x59400e40e781ce 0x104e008887c82cb 0x7220cc4630959 0x44139423d847a)) (q (w 0x118c008834a84e7 0x27e008809e8697 0x294a08bc1170039 0x118c621441b88c6) (w 0x7be0f7801c883f 0x38a210c46310bd 0x440fd40e38022 0x10de225801c83f7))))) (q (q (q (q (w 0x94a07fc0ff0039 0xdc400e425388c6 0xa4e149801c86e3 0xe2a0cdc19b0039) (w 0x118c1ec438b8022 0xdcc00e43d98022 0x10f60088be086e7 0xcba0bac1750039)) (q (w 0x441c4432f88c6 0x51600881448713 0xbe2022c0110089 0x4412142f98022) (w 0x77e0ef801c8487 0x852042c0110109 0x3c400e421588c6 0x45608a801c81e3))) (q (q (w 0x72145c28b0039 0x118c08441f583ea 0x306400e41098022 0x118c00880d28883) (w 0x25e04b801c8023 0x18ba00ec0db0039 0x26421f40d38dca 0x10fe1b980a281b7)) (q (w 0x17e005805f0dd5 0x19d2221c4b702ed 0x1a4c25d84b70146 0x112e0018b448893) (w 0x10422480530ea1 0x11241a082d48893 0x17e02f80410896 0xdc1a0c0750719)))) (q (q (q (w 0xede1db82068893 0x112e34482350d5d 0x6d2031c42300c5 0x13a41ad81d3074a) (w 0x108e4d5817683a7 0x11361e984e302b5 0x10040fc83fb0d0d 0x113427180e109c2)) (q (w 0x112c0bb40e189c2 0x13842718d6d09f2 0xb5431641f981c2 0x138c0708d6d03f2) (w 0x109401440e189c2 0x8d430641f98a7a 0x1d4211ac61d0052 0x38407680eb0386))) (q (q (w 0x4d431340e181ea 0x3e460540ed8026 0x1efc2e340e181c2 0x190a09ac6430c72) (w 0x10407541c38592 0xdf2070c0e101ea 0x103c5d540b38166 0x3d625c814a81d7)) (q (w 0xe520adc29502b5 0x2404b42c99596 0x1fc32440978652 0x7f404d8b8a80ff) (w 0x1dd416a437d89e6 0x1714049862887f7 0x22c2d5440f8c3e 0x782225c6370b92)))))) (q (q (q (q (q (w 0x23cc688444d8626 0x9c2037c2f500de 0x26430842f5838e 0x31420843038606) (w 0x32644c3802907ce 0x14342a24455806e 0x105c22a825f09ae 0x18fc118840502ee)) (q (w 0xc4c18c8bbd0ca6 0x37c00984b90836 0x20c1b4836b0002 0x20c06f830306ce) (w 0x70c31c425f86ce 0x11242f24303924a 0x12e404c8303007a 0x1a4c170892c8607))) (q (q (w 0x101401b8665052e 0x19c18186850c7e 0x37c05d801304be 0x1dc1b380830002) (w 0x2ee01785e480cf 0x18fc06d80df80ea 0x101206dc36701b2 0x19c04180db077a)) (q (w 0x264081406786ce 0x36c612863e81b7 0x69c0e140db81b2 0x40c01b86388207) (w 0xb1c4278847078e 0x1c431e80890b12 0xd8c22585c70b52 0xa12038c06701b6)))) (q (q (q (w 0x172c2e1842b0746 0xa12081c037006a 0x16b44f885a50856 0xdc01a81030116) (w 0x9f4423853b0002 0xd8c038853b1262 0x20c033844b01b6 0x311c0478d2280cf)) (q (w 0x2ec35f40719616 0x176a081c1050252 0x190a0e1c59d011e 0x2c4c301842b03ee) (w 0x20f401785890556 0x10b41c041f78bca 0xd5c04d864a84bf 0x17c2163c8e51806))) (q (q (w 0x1792181c03b0996 0x26e00685f10136 0x92218ccbc50cc9 0x4cc4cf895902f2) (w 0x312c37f4363826e 0xf321b4c19f032a 0x186c208831b0466 0x182c0cf80c101ba)) (q (w 0x20c014801b13e2 0x62c0648b8881bb 0xa406e8b5f00f6 0x3762278c3b0106) (w 0x21e42fb82770bd1 0xdae20d807b0ed2 0x7e00f83810195 0x8d402081bd08a1))))) (q (q (q (q (w 0x20d432540cb81ba 0xcac18540dd83aa 0xf361ab89d48703 0x1120adc30702b5) (w 0x105e317862b096e 0x37606e81d50c3d 0x1d220eac71b02ed 0x1e4324444997ca)) (q (w 0x12ec0f3864080f3 0x60e0c6818283cf 0xbf2103c2070011 0x16ea225c6891a6e) (w 0x8c41ce825d0f46 0x135c53c82ed01ce 0x4c34a82130ca6 0xebc1cf828f0802))) (q (q (w 0x30340e5839084bb 0x20c0d0863f01b6 0xeec2e886290026 0x8c40ba82d7077e) (w 0x1a5c095801d1476 0x194c12e83e107ce 0xe7c14786290422 0x30c40c4401d875e)) (q (w 0x2a8a095c0b5032a 0x2a8a0bac25914f2 0x72c13842318652 0x97625a82d484b3) (w 0x29e2097c12f0725 0x84c10880f114e2 0xbb60d38422851f 0x4d457e80df0b11)))) (q (q (q (w 0x44c3254391852a 0x39442983910727 0x191427a842b04ee 0xe4614a81050872) (w 0xa3a1cec4f50451 0x12ec013828f8012 0x6bc31b839d0a0a 0x3944298641052a)) (q (w 0xe4427a842b04ee 0x2094198875a873b 0x18fc2c4835707fe 0x9c18280970176) (w 0xa5431b85050976 0x192c1d48641020a 0x214c0d78391073a 0x13d4215827701ca))) (q (q (w 0xa5409a882c812f 0x192c10884f50566 0x2ee14a80e5026a 0x9dc05d83511211) (w 0x67c20f40bb87fa 0x2fc002413587d2 0x94e129863a817f 0x211a159c2b70c5d)) (q (w 0xbc39342b7918a 0x41417c439180ea 0x20c159861685f3 0x93c0b242b38026) (w 0xcbc089424f81fe 0x20c0d386f5086a 0x189c16982a2873b 0xe743168219049e)))))))) (q (q (q (q (q (q (q (w 0x4c02e802715fe 0x6546158b1a849f 0x69c37a824f016a 0x2d604180130c42) (w 0x1741898baf1505 0x1bd401d85e3009e 0x93e0418013034e 0x44c108857d05bd)) (q (w 0x1d44315824f052e 0x117c01d85e300a6 0x17401381a70dea 0x4c07686270106) (w 0xab205ac0ed016a 0x14e400986330282 0x39a076c083034e 0x15dc05a41418346))) (q (q (w 0x93e04181a70dea 0x1bd421a80ed0c55 0x67c0ce8a83034e 0x2d6c00980b50106) (w 0x1bd405a82b3166a 0x4e1278083034e 0x1bd40098cfd049d 0x4e05a8083034e)) (q (w 0x181c009815f13e5 0xcbc0c280830746 0x185205ac013071e 0x8e429e8539144a) (w 0xe8c309805d0c16 0x2e422f80b50106 0x20c1a740ed8312 0x1942076c0ed016a)))) (q (q (q (w 0x5842fb84eb05a6 0x1c327865502a6 0x17405a8ca7030a 0x17600980ed0f96) (w 0x117c009829506d5 0x5841c240b58076 0x7d205ac013016a 0x1741d68b5b0432)) (q (w 0x20c1d1823509f2 0x4ac05f40ed8026 0xc6c015861b017f 0x2d6c00983a30756) (w 0x20c02e801b13e2 0x8d430680ed052e 0xe8c22f80b51712 0x6e041801300f6))) (q (q (w 0x32c0158ae316a5 0x184c11a860d0b86 0x1dc02e8b5b0746 0x2d600d80830026) (w 0xa5405384510abd 0x1ec02e8b5b08be 0x6c05a803b0026 0xe140648612816b)) (q (w 0x3e40fa80a70542 0xe8c00d80b502c2 0x4c03d805d16b6 0x32d4305401b8106) (w 0x4c1d1807b0036 0x4e02e808316b6 0x4c0bb401b84e6 0x78205ac4e300bb))))) (q (q (q (q (w 0x32e009817705fe 0x3b60028b5f16e9 0x21d2095c7510051 0x4c1a5415f820a) (w 0x5de146805c82c3 0x4c3618ad50255 0x24c0db820e8257 0x20c32285d70af6)) (q (w 0x95431741a78d66 0x20c06986451b4e 0x6de00184a900ea 0x166401b812b05a9) (w 0xe046cf81b7011e 0x19142eb8da70c5e 0x1d540d386970106 0x154254807500a6))) (q (q (w 0x220402e412b8006 0x6de0628440834f 0x1914069808b04a9 0x6bc09585b90106) (w 0x1a2c03a85d709ea 0x34c03d862e81a7 0x4ae00983d881a7 0x4320f0c2b117b5)) (q (w 0x4c085410d8026 0x7fe00981fe8217 0xaba101c0130405 0x4c4fc42358026) (w 0x9ce009834c849f 0x3252014c0130051 0x4c1e7428d8026 0xa160098284852f)))) (q (q (q (w 0x38a150c013057d 0x4c67040e38026 0x11600980448547 0x422121c0130485) (w 0x4c07941098026 0x4c6009813081e7 0x4209fc013027d 0x4c0ae40118026)) (q (w 0xab6009844282bb 0x105a087c013021d 0x4c0ea42af8026 0x4e00982f883ab) (w 0xa4a158c30700b9 0x3e40fa42b38422 0x7d61038b4281f3 0x2a9a06fc08301bd))) (q (q (w 0x20c08a4207896e 0xafe1da8cea822b 0x99a076c4f901d9 0x12d402e4267885a) (w 0x4be219812e85a7 0xb7e551842111d9 0x17217cc0c90641 0x49c193431b9c0a)) (q (w 0x172197c5d50b2e 0x584013434b8976 0xd3e1e4805c869b 0x1721b5c3d100b9) (w 0x1bac02e438598ee 0x8640ed89f6871f 0x1a7418982dc873b 0x10c435a893d10ca)))))) (q (q (q (q (q (w 0x151435384b30d76 0x16fc120823f0456 0xa2c0d08a330302 0x31c35384b30d76) (w 0x30c325839d0312 0x19c432f8083161e 0x94442b403f807e 0xa6a061c6a70efa)) (q (w 0x19c41c88c090322 0x1a7434889270bba 0xc4431a832905a2 0xf429b8299061e) (w 0x1a9c3be8856818f 0x10ec06386830976 0x1014152829e818f 0x9e422c83130d3a))) (q (q (w 0x17fc0a180fb0616 0x6840cf84930482 0x24d444c818b0a8a 0x60433880830c96) (w 0x6432f803d0516 0x1354120830a81f7 0x3ec49a818b0a8a 0x31c07140fb8032)) (q (w 0x10ec06183ad01f6 0x1252061c299007a 0x12ec341830f043a 0x134410381b100ba) (w 0x117422d83db09aa 0x1a9c3578bf309c2 0x5405c82191176 0x17fc099811d02fe)))) (q (q (q (w 0x31e2188195033e 0x91410e891f14ed 0x31c2068a790616 0x1a0c2188bf30cbe) (w 0x1a9c25986bb0976 0x135417240c78266 0x31c070845b0e4e 0x2fcc0cf85ff0266)) (q (w 0x12ec34184310186 0x31e35384b30d76 0x10dc06382cf176d 0x1a0c32f84310186) (w 0x1a9c25986bb0976 0xdd41d8810c8187 0x3860c68202818f 0x33c445d80c300b9))) (q (q (w 0x18d419385dc8187 0x104a07dc64b024e 0xafc2df86bb031e 0x192c32f80fb0092) (w 0x242413b867081f7 0x167c6968351006e 0x1abc061802901f6 0x1a4408b86350106)) (q (w 0x3ee48e83a88187 0x190a08ecc9900b9 0x10742b7417f90b2 0xa1438841818bd2) (w 0x6c61fd85e2832b 0x12cc38882790cb9 0x81e2af821f0976 0x6340ff422b80ba))))) (q (q (q (q (w 0x3a453c89588483 0x2060a48080848b 0x5260bc816d0355 0x5b613e8261056d) (w 0x175a0bccad500b9 0x4720d5c5990112 0x53c09142618836 0x69a091c22705f6)) (q (w 0x106c0ae414f8dd6 0x69e195815882bb 0xb4447282c7115d 0x49c6308694844f) (w 0x89c31485930c7e 0xdf401d80291466 0x20c017838d00ee 0x8740fa8086844f))) (q (q (w 0x9b40348005047e 0x245c0c58a3301aa 0xe3403b82270312 0xbc0018083034e) (w 0x1a601e8015001e 0x1b4195805b0719 0x3c017808300d2 0xc3c210831080b7)) (q (w 0x1b6128800300d3 0x20dc1b781f70355 0x1d6c0048077017a 0xc041802f007a) (w 0x190a043c05b000e 0x1bc441e861f04f6 0x163413d8596834f 0x1bc40d380950b0e)))) (q (q (q (w 0xec05e88370052 0xbc01e875b0012 0x16c00380030106 0x1b60368087810e) (w 0x69e186835d0729 0xec014803d02b9 0x5c0d3832907a2 0x20c02d802f0eb6)) (q (w 0x2242e3405b80da 0x21a036c53b0b12 0x24c2ed405b80b6 0xa409884b10506) (w 0xc2c19882e3006a 0xe3403e8055006e 0xfc2043c08301b6 0xc444288a630796))) (q (q (w 0x21c0aec0a30113 0xe3401b830b0662 0x1f402a805301b6 0x2ec32140878106) (w 0x154029815c834f 0x57625882d480a7 0x10ac198869b00a6 0x21c01b82e30616)) (q (w 0xa4207807d00aa 0x20c06d838d006a 0x26a043c3bd00a7 0x21c041805b00ea) (w 0x1b405e405380a6 0x161c04a861e810f 0xc43b385e48357 0xd9403a839b0656))))))) (q (q (q (q (q (q (w 0xc20fbc05b0106 0xc6041832b00da 0xe62043c083010d 0x7dc5ed40318062) (w 0x562018c76d0062 0x25405e832b0096 0x179400680af0156 0x1d43b6805b0106)) (q (w 0x1541c040318062 0x14c018808700fa 0xc2c16c8b568063 0xe6419583091702) (w 0xd4014404b8656 0x7de2f4842b010f 0x192a10ec009072d 0x187c2e38649182e))) (q (q (w 0x22c0d485da844f 0xd4459280dd044e 0x20c00581e1072e 0xb9c39341a98652) (w 0x7dc04582350b82 0x8740d485e50bea 0x16c04183990652 0x12e01b804b017a)) (q (w 0x1c9c2b781291b1d 0x179405780ad0156 0x9f401a80290f82 0xa9402d80831702) (w 0x2d5a01ac3090596 0xb0401a88470016 0xc601880530096 0xc201ac13d0051)))) (q (q (q (w 0x16c5a84031860e 0x209c2ea40318062 0xe0c32188eb0126 0x4cc014404b8106) (w 0x16e1e3805c80a7 0x34a2049c18d027d 0x2ae62c8249083a 0x188a057c759074d)) (q (w 0x1bac05a40bd8036 0x4f60e480288267 0x6a6216811303a9 0x13020e4c0dd0405) (w 0x93a0f0c6710522 0xae443689d1050e 0x80e121864283ef 0xc4c18b8aa3004d))) (q (q (w 0xf1c0de820c843b 0x4b609681fe841b 0x4c2057c0af0051 0xf1c1d44131896a) (w 0x486090802883ff 0x962113c4350051 0x10940084235823e 0x9f66a7805c849f)) (q (w 0xe2143c4330225 0x73c02e428b842a 0x174c02485b48523 0x10c401442998caa) (w 0xa7e5f980288537 0x7ac4cf83630fc5 0x10b40df826704be 0x2a3c124425f87c2))))) (q (q (q (q (w 0x2061f086cd0102 0xb0c0df83230acd 0x9fc1f0842d0102 0x37413984288103) (w 0x6f438441bf8fae 0x9ce1e2862284cf 0x66a0f8c1f106e1 0x1064185419b8bd6)) (q (w 0x916074824514f2 0x165215bcbd70051 0x8640b242c19586 0xb1e1a580268587) (w 0x241a040c1bd0101 0x172a162c2c508ca 0x1a5a0e9c66903a6 0x1b82168c665083a))) (q (q (w 0x9fc0ba42d98442 0x7e402587d482eb 0x12e025869483f3 0x19c20bbc6eb02ed) (w 0x1a9a0e9c66303a6 0xd5c1ff42dd86ee 0x74e0e9862285cf 0xc263438a290d3d)) (q (w 0x1c92058c3290161 0xec014430d814e 0x10e08280428077 0x53209bc1370051) (w 0x314014414d820a 0xc3e08286c6818b 0x10e2020c0410051 0x4143e74317820a)))) (q (q (q (w 0xc0608283008647 0xa2195c1050659 0x2c3c014432d9646 0xd2e5a780288663) (w 0xa21abc4150051 0x1c24014435d8742 0xd9652a802886c7 0xfca1b7c10507c9)) (q (w 0x41444b4377820a 0xd0e08283428703 0xc121c1c1051219 0x4144e14305820a) (w 0xe663a880288723 0xa21cdc4510051 0x41407943498692 0x17e02f802881e7))) (q (q (w 0xa21cec99b0051 0x6dc01443038606 0xfe01f8028836f 0xa2145c28b0051) (w 0x4140fc426784ce 0x66e0cd8028820b 0x2014c2150051 0x2f431540018062)) (q (w 0x7e60048836817b 0x52e041814b0c3d 0x15ba10ac37d00b9 0x23c2ca437d8076) (w 0x19603280870532 0x18616480611a31 0x157a047c33d0e1d 0xe3214cc03b00ea)))))) (q (q (q (q (q (w 0xd0418142c9810e 0xc8c02e4341810e 0x71c1bf839e8743 0x34c1be437f83ca) (w 0x1fec1b3889c86fb 0x16fa1b3c0310a76 0x175a1cfc59f012a 0x1ab2045c5b90116)) (q (w 0x6ac2d343a38486 0xb2c01a83788357 0x2542db40358536 0xcdc15a43a78b2e) (w 0x114c1528807013e 0x2841b6409f8876 0xa5c34d42b5814e 0x1bac15642978d26))) (q (q (w 0xcde1ad8262855b 0x57a057c1bd015d 0x20c0bf43ab82c6 0x23601b808c82ff) (w 0x4e02083070025 0xeb637683730f6d 0x56e0208c5b02b5 0xf40ad83d10759)) (q (w 0xebe03a87b4875b 0xb8417e83590baa 0x1a2432b83ad043a 0x1041d18041049e) (w 0x4434d424f860e 0x93e020824f0fa6 0x92c188805505bd 0x93e1d6824f078e)))) (q (q (q (w 0x112a17ec3a10081 0x1040898243043a 0x93c1d683070866 0xc463e9805c843b) (w 0x104188821d0745 0xf43db421d860e 0xf4039431186e6 0x44c25a80411aba)) (q (w 0x93c10e8311004e 0xbf2039c3ad0866 0x90c316421d860e 0x10404182028487) (w 0x63c0fb4203860e 0x2de219824b016e 0x1742128be70d11 0xd1411789d10466))) (q (q (w 0xc4c01980b7004e 0x80c1328737025e 0x87415c81110a8a 0x1cc2198041052a) (w 0x190a05bc3ad060e 0xdc44f412f8716 0x4bc02e84250d5e 0xc1c05b81130486)) (q (w 0xeb421980410106 0x2dc18383a2816f 0xc4401340b78082 0x4be05b84b1096a) (w 0x4a408983110891 0x63e21986b3041a 0x46c1c382350bb5 0x19740de83c7148a))))) (q (q (q (q (w 0x1fcc5f241f78572 0x46c0e68bdd04c6 0x44c18882750e92 0x63c15c854503ee) (w 0x4bc31986490cba 0x20c03980b70a62 0x1ce1d684330082 0x2de0418729081d)) (q (w 0xf421980750619 0x4be01b838c8237 0x1f943da82bd088d 0xa5409780750136) (w 0x20c7c03d0866 0x104191830705a6 0xdc0e141f780e6 0xb6408d81f70c92))) (q (q (w 0xeb403984330106 0x160c13284408237 0x26243ce83530f6a 0x7645348545072e) (w 0x46c15c81110e1e 0x10cc039803d031e 0x1ce14a8083075a 0x46e02086eb055d)) (q (w 0x2ac20c7c30f071d 0x3c20e1c21105ee 0x24f2078c9331686 0x68c10c82ef1062) (w 0x7de14382130422 0x2101c0dd03c9 0x1bac16a420d82c2 0x70e0e180e6845f)))) (q (q (q (w 0xa041aa80eb03e1 0x68410983b3047a 0x1ffc693852481d7 0x7c65b5840b0d9a) (w 0x3a6074811f17e1 0xdc55e86d50899 0xf24349830102be 0xf40208013096e)) (q (w 0x70c1b787b68027 0x1cc01e80410422 0xbac01e85e28387 0xf400982190386) (w 0xf41d580830082 0x9a009c0410026 0x44c10e84b905be 0x178a0e1c0130866))) (q (q (w 0x1040e1808305d6 0x23432141c3807a 0x23602080830c3e 0x23b40de8b550f85) (w 0x32c416742358622 0x1bac046805d0972 0x9c06980410646 0x1cc00981c3046a)) (q (w 0x1041c083008027 0x4c2178113007a 0x2a3c1a981f08387 0xf8413f836d03ae) (w 0x44c01981bd0386 0x4c21782950046 0x10bc07e402380e6 0x157a019c0230026))))))))) (q (q (q (q (q (q (q (q (w 0x9c01e815b0976 0x1041d580330622 0xad207ec033007a 0x3f401e81c384fe) (w 0x1b320f8c0730026 0x11040cf8b6b013e 0x5d401381f1059e 0x8c019843701fa)) (q (w 0x7aa011c0730026 0x20e2019c11f0fde 0x80447c818d04d6 0x44c34e81cd01d2) (w 0x5d4013803302c2 0x1a543e980e501fa 0x8c31486530c7e 0x1040418013085e))) (q (q (w 0x8ba009c0730dd6 0x8e08d8041061e 0xf2419483770615 0x10401e80230067) (w 0x24f2011c01300e6 0x20c413c815f047e 0x79c1c7409f807a 0x8c0fb809f004e)) (q (w 0x1cc0208083061e 0xcc0ad40238026 0x4c0398041007a 0xe0c26a81888067) (w 0x1e6c1b0816b1042 0x44c13a831104ae 0xae4019803d0a8a 0xa54011842f0222)))) (q (q (q (w 0x8e03980130082 0x1bac02084b90741 0x4c0118231004e 0x37419b403380e6) (w 0x18f403084030b8e 0x18dc322864b0c86 0x27e03986eb0106 0x18d40308c7d0649)) (q (w 0x10cc08980830c42 0x1cc00980230066 0x374150809e81d3 0x10cc019811300c2) (w 0x20c03980130046 0x2f9401b882a81fb 0x27c02080fd0d6a 0x8c21980330226))) (q (q (w 0x2fc207ec0e90026 0x196432b812901ca 0x44c04f80e901fa 0x104019821d0a6e) (w 0xce01184330026 0x15140a683f91a59 0x10cc020808303ae 0xae40f5837b07c2)) (q (w 0xcc03980230026 0x1d401b809a8027 0x14ea011c03d025e 0xce0308037067e) (w 0x168c19e81a119bd 0x2c01b809d012a 0xf40468033044a 0x4c03980830046))))) (q (q (q (q (w 0xce44b7879a8067 0x7643878ceb0a8a 0xcc21781110572 0x4c018803d0046) (w 0x4e041829500e6 0xa2c011c227015d 0x292c02a80a88067 0xbca030c0290026)) (q (w 0x3141b2836307ee 0xd340de803300c2 0xce37580131102 0xa419080c50151) (w 0xd3402f80298026 0x4c01982d10232 0xcc56a814a8067 0x114019405f8026))) (q (q (w 0x2b6c262837480e7 0x13bc39d8273144e 0x17c0948073039e 0x42a02fc0130066) (w 0xa0c09480739aa2 0x2b54041805f0962 0xca02fc0130066 0x236375801302f2)) (q (w 0x171c06f86f10519 0x18e40bf863d1a2e 0x26e01980830026 0x22640b38cb10309) (w 0x27e190806902de 0x20c311815104e1 0x32c453140af8026 0x20c101409f813e)))) (q (q (q (w 0x17c04f809a81d3 0x12e4046405f8066 0x20aa02fc05f004e 0x236069864516ae) (w 0x26e56a83e30539 0x1b94102409f8cd6 0x8cc046809f077a 0x20c322803300d2)) (q (w 0x17c00980d30c5e 0x4c56a834c811b 0x17c019808d0332 0x23604d866480bf) (w 0x23204dc2590ba1 0x1d41de80690466 0x4a400986290136 0x17c34b80830c7e))) (q (q (w 0x17c08c834d0066 0xce009803315aa 0x4c02680a3164d 0xbb202fc0330106) (w 0x17c01384bb0dd6 0x4c041804d0c82 0x23601d803880bf 0x6dc1b283490459)) (q (w 0x2360468227018a 0x27e05982190335 0x4c31181ed0c69 0xfc0a981468167) (w 0x27c05987b70662 0x4c21f81770012 0xcc04686eb00be 0x6dc01d8bca807f)))))) (q (q (q (q (q (w 0xfe01982fb007e 0x17409680871715 0xc0038357031a 0x4c36180390dda) (w 0x140a001c03f00be 0x314113839903ba 0xfc0098003056e 0x15c07840038066)) (q (w 0x84c1618219034a 0x36c433340578422 0x5dc25d8d931b22 0xc02b80270026) (w 0x292001c033007e 0x1ec401fc3990076 0x15e11380c5036e 0x5e2001c0330006))) (q (q (w 0x25c321405f8026 0x20c30f86390c7a 0x44a059c0030026 0xb7434340fd862e) (w 0xf8c0b98177018e 0x4a407e80e9077a 0x2b5401980830166 0x712085c0130006)) (q (w 0x44600980830786 0xf7401783e30201 0xa72080c66f0cce 0xa9c0a282a70472) (w 0x2b5401c81110202 0x42c01380130006 0x199c25d80448073 0x18aa022c6eb0026)))) (q (q (q (w 0x17c25d8d9317ca 0x2cc094804506fe 0x42c01380390dd6 0xd0a01cc0030066) (w 0x2b6c18982e514be 0x11600980830c72 0x2141f183bd015d 0x4a40098ad50cde)) (q (w 0xcc0018045060e 0x21403940b38072 0x4a418380b3054e 0xc56a8033008a) (w 0x9ea022c0390026 0x2ec06f80738de2 0x18e4321863d010b 0x2ce00980830c3e))) (q (q (w 0x3fc159835506e1 0x2bc68186710426 0x2ee09480130c46 0xef40cb89bb03a1) (w 0x2405d837f01d2 0xc02280b30252 0x11601980390026 0x4c31c80850c3d)) (q (w 0xcc042c6430106 0x20c31e80830006 0x35c4009827c81d3 0x18ca07fc01315aa) (w 0x3fc153802703c6 0x1ab2080c003008a 0xa9c09481e318c2 0x11407480ff004e))))) (q (q (q (q (w 0x83a07fc1010006 0x2ec07583510632 0x19346818671015e 0xcc01c80130c46) (w 0xc0748129008a 0xa9c17f403981fe 0x9c01c86eb00be 0xc0098ad5008a)) (q (w 0x232001c03915b6 0x9bc2eb40398066 0x1ad421e83e3077a 0x24345809f04ee) (w 0xcc317831b0cd6 0x4c44080390dd6 0x196401f80030d52 0x1ca01cc00301a6))) (q (q (w 0x9dc13785d7077a 0x18bc041868b0d52 0x32a022c0130cd6 0x4c56a866b07c6) (w 0xe402280270dd6 0xbc2b740398006 0xc0698039008b 0x7f416386928007)) (q (w 0xe6001801305a2 0xb6c2e883bd117d 0x1a1404f869d068e 0xa5c01c86970012) (w 0x20c31f862903fa 0xcc001801305a2 0x18a407e82168073 0xe409480330026)))) (q (q (q (w 0x20c001863f0d2e 0x17e0db803e8073 0xe401980030ca6 0x3cc1de809a80e7) (w 0x1a5c094869501ca 0xc0fe83a0811b 0x1cc046875300e6 0xc31480830c7e)) (q (w 0xbd400e408d8026 0x1a7431480830c7e 0xe431480331a06 0x18fc34b80730252) (w 0xe04680830006 0x7600986c30559 0xa403a87a704a9 0x1904315838f0792))) (q (q (w 0x4c3618083003a 0xec3da401d8dd6 0xbc201cc0750067 0xe403e4073949a) (w 0x1bb417d843f10de 0x7d2046c01d02ee 0x68c08a814107de 0x26e10c82110586)) (q (w 0x17a42af88e7004d 0xec2fb87b70bde 0x4c03a8d19054a 0x3740708356813f) (w 0x4c04f809b0276 0xc046801d0106 0x20c441813a815f 0x12ec03986668177))))))) (q (q (q (q (q (q (w 0x9c7038d93010e 0x2ec05780a301a6 0x20c04f809b0276 0xc046801d0026) (w 0x2c103401d82ee 0xc0bb801d000e 0xc82039c18f003b 0xc1403480a90032)) (q (w 0x1bb412088908033 0x141400e87130252 0x792046c0730106 0x381425d86410f4e) (w 0x11141c08b57004e 0x234039801d0106 0xaac063409b8006 0x4c311862b0b0e))) (q (q (w 0x12ec05880268153 0x2a2057c013096e 0x7404186f1080e 0x2bc333809b0d86) (w 0x4c0018073011a 0x1cc04680af0d42 0x1dd40bd40738006 0x2c31b8659040e)) (q (w 0x20c00e8073000e 0x8e011801d8006 0x1d401480a70a05 0x31406a82270026) (w 0x236009814e80e7 0x37c04dc1a70c79 0x188c18a8586814f 0x8c02f40a98026)))) (q (q (q (w 0x21431e4023803a 0x23401180830506 0x12c402c8632810b 0x35445618dd080b3) (w 0xf5c1e3805902da 0x22202cc0130962 0x2d5c0b182e5046e 0x18b413b80a90113)) (q (w 0x4c31187610c4e 0x946cb40a98a6e 0x7943a481c70396 0x16405480891a06) (w 0x740468023010a 0xc9c2cb40258006 0x2c60948c610baa 0x2e940c581db07a9))) (q (q (w 0x9b400b801513ee 0x2c403a83431122 0x9ec3564015803a 0x9c6b880b1896a) (w 0x1640548025002a 0xc00980850252 0x56011808d003a 0x367c5ab86f10f75)) (q (w 0x8c00a864501a6 0x5604685370106 0xca462680cf0729 0x9c19482228047) (w 0xc00a808d0972 0x4c25c80270046 0x560018015011a 0x17c0598cb107bd))))) (q (q (q (q (w 0x11200ac01d002a 0x9600a802381a6 0x54069803f0039 0x1bc413d86a8808b) (w 0x18bc3358025008a 0x560098083002a 0x1974437877505a5 0x1c00580130302)) (q (w 0x197a022c015004b 0x12e40f28165039a 0x1bac091802700ba 0x4840c08045097a) (w 0x2c31b86210cb2 0x884003821f0436 0x20c001801d002a 0x1bb40bb40038026))) (q (q (w 0x12a00ac0030062 0x1ed442880b9021e 0x20c05b834115aa 0x76001802f0026) (w 0x832022c4b90709 0x1bac009808715aa 0x37409f404b8006 0x2f240d9818d0276)) (q (w 0x21c01783af0106 0x18e200ec015003a 0x4c041861f014e 0x3045b54059810e) (w 0x214402a88550292 0xbc10887b51792 0x1d245ee8246810b 0x21402e84b51ae2)))) (q (q (q (w 0x12c00e80591262 0xebc0438ad50dd6 0xc40098083005e 0x7600180150002) (w 0x1fc20e84b50429 0x400980831186 0xfa025c01d0006 0x5f201fc0c510a2)) (q (w 0xcec1ea87390382 0xb61088159005a 0x35c43a48b370d59 0xb40ea84b511fe) (w 0x5c00780050316 0x6740c982e10192 0x40188bc90086 0xfc378801315aa))) (q (q (w 0x7400180150096 0x114000400f8106 0x5401f801315aa 0x5c402e402d8006) (w 0x23fc04a85bc808b 0xe7c0228059896a 0x3c01680b306ce 0x74025803f15aa)) (q (w 0x40188013002a 0x1bc4154400f8006 0x3c317802306fa 0x298c5db400f8106) (w 0x37a00ec1a1002b 0x36406d807512ce 0xcaa011c02f003a 0x6841ab83df1792)))))) (q (q (q (q (q (w 0x8c1c6875b00ea 0x1b0c10640238106 0xb600186eb0026 0x52022c08b0c89) (w 0x24c09d4015805e 0x21c33b80dd002a 0xbc222801d008a 0xc00780230106)) (q (w 0x7603a8e0e802b 0x96a022c6cf0c89 0x2cc1cf83a70806 0xa9401882190282) (w 0x27c37886c31a32 0x4c19f8045005a 0x54001800f0046 0x20c0d5402d8106))) (q (q (w 0x12e40aa8072808b 0x5419f80450002 0x4c001800f0046 0x2b41b4404b805a) (w 0xe9a039c2270076 0x1cc37880b318c2 0x1d400e802d0096 0x11404180310026)) (q (w 0x540078023067e 0x1b42d4401d8006 0xcfc00e802d8a76 0x20c0078023002a) (w 0x56012800f8006 0x10c09281210ca9 0x1c1108001013a 0x43200ec64d0436)))) (q (q (q (w 0x21c08181890172 0x8aa012c00b0342 0x264329800b000e 0x197c6848656808b) (w 0x11409080f502ca 0x86c10f82210ca2 0x1bac01285ab0c9a 0x4c0c0801d002a)) (q (w 0x188432c80070016 0xc04186370002 0x4c07d4003801e 0xf84133400f8106) (w 0x138c1c240158006 0xea200ec3d10026 0xa2012c08318ee 0x3140de839b10a2))) (q (q (w 0x18f2014c01d0026 0x187c3d7828306be 0x91a022c0130106 0xf5c34785db06b2) (w 0xa8a025c0130962 0x188c0a881b5020e 0x11402581090856 0x106c01480130106)) (q (w 0x7600e82e1075e 0x199434d842b02b9 0xa4009801d0c52 0x49c151401d8836) (w 0x5b416286ba8053 0xebc319868f0bb6 0x11601784b1078e 0xd40228c990709))))) (q (q (q (q (w 0x116001801d0026 0x4c041804d1355 0xcd403783948097 0x1b602883790ee6) (w 0x4f2037c41b06d5 0x1bc01c85db0396 0x20c00886330c92 0x1ce00980bc80df)) (q (w 0x19bc2ce8d511585 0x20c03780110c92 0x138a008c0450026 0x3dc1ae40458026) (w 0x7402289cd04ca 0x4464c80110006 0x2542d140118026 0xc0c2f2834b0092))) (q (q (w 0xec001808300ea 0x350c025805c803b 0x4401883c70106 0x7404182c8808b) (w 0x13c0c9806a8097 0x4dc03e80710042 0x14ec028806d00a6 0x74022804b006a)) (q (w 0xc041829b0076 0xbe43da401d8022 0x8448e80248043 0x4c03a8031078e) (w 0x8a2010c011003a 0x20c20782e309de 0x4401883c70026 0x1a42012c021003a)))) (q (q (q (w 0xd4406e82850eba 0x20c0218d2d0366 0x4400080030026 0x1160128021003a) (w 0xb2c0338b4116b1 0xb400180311a5a 0x840088083008a 0x4c64c4025804a)) (q (w 0x94148401d803a 0xf1c01087e1003a 0x157a008c0110062 0x4ca00ec5e90036) (w 0x5400980610792 0x1bac00780158022 0x3c00c83c8801f 0x10a007c0150026))) (q (q (w 0x32641c740198026 0x9600a80218026 0x91409a81430491 0x9c44c80130102) (w 0xc1f080250972 0xb8400c8011001e 0x342007c00f002a 0x247417489870076)) (q (w 0xeba008c01300ba 0xe242da4015805e 0x12cc0028595122e 0x20fc2ce400581a2) (w 0xa7c54f831f000a 0x229c00182110526 0x246e180830a0a 0x16009800f0dda)))))))) (q (q (q (q (q (q (q (w 0x12cc35385790d0d 0x167445286ba8013 0x20c28280050012 0x10fc01983bd1b86) (w 0x3c18380110dda 0x141058254800b 0x442828dc30476 0x2d2002c083060e)) (q (w 0xe4a004c3070026 0x190c04b80630536 0x20c30f86390c7a 0x4618380030026) (w 0x1400481f90dd9 0x1600780030026 0x14004c00f00bd 0x6464c82b08033))) (q (q (w 0xb9c2c440258026 0x18e431f863d0c96 0x3c08980130106 0x540018005085a) (w 0x19c40e681e08067 0x11600986230cde 0x189c31a82e70b0d 0x1abc41f859e809f)) (q (w 0x34dc41f8c0280a3 0x1304452859c80a7 0x13c02881cd00a6 0x20fc34a4051808a) (w 0x18a4029c6650b26 0x5400c803300a2 0x10b400781130026 0xce0128003000a)))) (q (q (q (w 0x20c30f809b0c71 0x17e00780518026 0x18631984c10c69 0x1774348819104dd) (w 0x1304123868e80cf 0x10a4022806100ce 0x3743eb800900be 0x20c08980250066)) (q (w 0x14216800f0026 0x7e401340098006 0x4c0418649096a 0x94001800f0012) (w 0x1d8409380b08067 0x7e447f80271ae2 0x3c0098039002a 0xcc01280090006))) (q (q (w 0x161c1d28ac28013 0x189c316863518fa 0x2406e80330c46 0x22400c80830226) (w 0x14216800f0026 0x4c0e940458006 0x2b0c178859e80bf 0x11402f832f01ca)) (q (w 0x44c00480330112 0xc002842d001e 0xd6c12340198032 0x1d246ca8d97096a) (w 0x2400c80271ae2 0x142168113004a 0x1600780030026 0x1fc46184b50451))))) (q (q (q (q (w 0x40098083002a 0x26002804b060e 0x1f5c3f6825d048d 0x1ed413481130852) (w 0x103c171802f0856 0x20c0258009071a 0xc1c00080030026 0x1e2004c005001e)) (q (w 0x17200cc0010106 0x5464c801900b2 0xc400980490072 0x1400483070002) (w 0x6c03240158006 0x1bb4008853b03a6 0xa6c01a8113007e 0xc1c00080310026))) (q (q (w 0xc00780050012 0x6e0108019802a 0x35c46ca84b5048d 0x10c696801b06a2) (w 0x2400a87e10032 0x4c00280310002 0x25dc1c740058006 0x2c9a004c0830026)) (q (w 0x2425d8027087e 0x20c007804d0c82 0x16240ef83fe8013 0x14404b80df139a) (w 0x18fc32180090c7a 0x4c041861f0c72 0x140118003001e 0xb04017801c8013)))) (q (q (q (w 0x6601d87b6802b 0x4c00c81b70145 0xcb41b4401b801e 0x761b281b7018a) (w 0x8c14783bd009d 0x18a40078003000a 0x9a010c0130c46 0x86375802100e6)) (q (w 0x70a012c0f102c9 0xc60028003005e 0xa6c089801301c5 0x2aa019c00f0006) (w 0x3140d4819f065a 0x4c0198365036e 0xc002800f086e 0x2d8c16b80e68067))) (q (q (w 0x844109811303e6 0x10dc0098083051e 0xe60018005001e 0x1bac009811d0065) (w 0x3c009801c8067 0x76001829b000a 0x6c01384bb0532 0xc4027401b8066)) (q (w 0x188c010842d0226 0x8c001800f0c52 0x860098075000a 0xa3c0898b630049) (w 0x1400780030026 0x8c014858c804b 0x1d4012884b039a 0x8400980050036)))))) (q (q (q (q (q (w 0xf342c840298012 0x165a01dcac30b2e 0xee01d80e5114a 0x84004884b0052) (w 0xef40098075004a 0x241de80530036 0xa6009801b0042 0x12ec07280150ccd)) (q (w 0x1bac01480271c0e 0x1d401080330012 0x1b3200ac0130036 0x6841b48be3059a) (w 0x7a44ac8839146e 0x2734018802904be 0x1d40128015085a 0x3c00280130106))) (q (q (w 0x10fc00c40158006 0xc24333401b801e 0x4c00d80270976 0x5401c87d70066) (w 0x6dc00c801c8037 0x13a00cc00f0036 0x10a4011862316ae 0x10fc00980150072)) (q (w 0x19a200dc005001e 0x762e586710bf6 0x740338b570075 0x10a4004843f0036) (w 0x5401c80130032 0x1efc3154019801e 0x364c70584bb0cce 0x640138d911c0e)))) (q (q (q (w 0x5401c80330026 0x2400a8039037e 0x1400980830046 0xb3c1ab40098006) (w 0x66057805c802b 0x138c00486eb0c56 0x190200dc013000a 0x3c0418011015e)) (q (w 0x722008c0050012 0x540c68083057e 0xa6c00880090226 0x760018005001e) (w 0x4400e80350a75 0x540d08009057e 0x46002800f0006 0x67c00881ef0491))) (q (q (w 0x3c0028437002a 0x174a008c0090006 0x199c343869f0f7e 0x1bac061801b0032) (w 0x3c00880131932 0x1400482bf0072 0x7a43f840118006 0x27340f7824906aa)) (q (w 0x1400484370022 0x6c2002c003001e 0x193432a84bb084e 0x2c3db80270026) (w 0x1972004c005000e 0x2413f81210262 0xc3ba87b7004e 0x2c10d80070442))))) (q (q (q (q (w 0xe00980050c9a 0x1d940014005835e 0x2e0ab80028013 0xa007c1b90005) (w 0x1ec001401180ee 0x5627c80028027 0x1d8a00cc1bb0005 0x1da40014005800a)) (q (w 0x7614480028037 0xa010cb5f0005 0x3bc001402382d2 0x9e3a68002804b) (w 0xa014c4a90005 0xe440014031863a 0xd608b80028067 0xa015c02b0005))) (q (q (w 0x11c001403981f2 0xfe1ce80028077 0xa022c0bf0005 0x18c2f4400381da) (w 0x622023c0130036 0x10405a40498772 0x86418380390792 0x6f42814039807e)) (q (w 0x31401f82270082 0xe601c80570072 0xc4c0c680d70311 0x6b201fcadb144e) (w 0xfc33a404180aa 0x3241288410807f 0x13620484608097 0xac019800b0045)))) (q (q (q (w 0x4ac000400b802a 0x8e12880688003 0x198433e803f0c75 0xfe18b80088067) (w 0x1edc025820914bd 0xe42a280330082 0xfc01c4033802a 0x19d2019c12b0066)) (q (w 0x12e45e580230122 0x373c5358692807f 0x1f5c25b803f07a6 0x44009841b00ba) (w 0x1edc0ca40338066 0xcc01e80130036 0x4019c0390646 0x601c8033020a))) (q (q (w 0x106c009802306d5 0x4c3da841b00b6 0x93401d40018002 0xe419180008067) (w 0x7e216801e8003 0x8e00980230f6d 0xc4011801f00b5 0x60de841b0002)) (q (w 0x7e00983f50f6d 0xf4c6b68a290d0d 0x7c1a74031896e 0x6a000c41b0002) (w 0x400f803b032a 0xe464c80018026 0xf400985f6803f 0xe40008425003e))))))) (q (q (q (w 0x13442740018106 0x1dec1f680cd0ee6 0x67c18b81890666 0x2601c800903ae) (w 0x61200fc41b07d5 0x12e4023403b8092 0x1edc2fb87270e22 0x4c0008677005e)) (q (w 0x9e4129403f8836 0x340c184128083 0x11400280a10b46 0x4004802b0042) (w 0x2601f80390026 0x8600989f30075 0x104010818d03f5 0xe40098011076e))) (q (w 0xd6c01840218002 0x17dc39381c3008e 0x106c009801b004e 0x4401680090042) (w 0x31807e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15033974899),(1,1139505275134607495),(2,12885999680),(4,76473745497022191409234035),(5,76473708756673473482219567),(6,80274013601808),(7,1548467),(8,157),(9,147),(10,2072827),(12,1548459),(13,1097818),(14,15168323698),(15,927847084274376751),(16,5111783786802935175451616396337184),(17,15503908979),(18,16644096120),(19,1097756),(20,16107225200),(21,16980385965),(22,864776900563828769),(24,75263233203372925488513139),(25,13892640883),(26,114),(28,46),(31,1121509569933222003),(33,113259362435119),(35,7600662109446067896427),(46,8188248174),(52,118210788737139),(65,193),(71,1121528813467590809),(80,106663836270726),(82,106664641577094),(156,97867877523591),(193,11946737721),(195,1139543211977146562),(217,1139534413803233425),(222,1859699),(255,74961296887328762902724655),(304,113257617449007),(349,76473782579687363916177523),(387,123),(415,136904298741913),(438,1121528813870399654),(480,292764765259038737),(483,136353804116083),(484,126458199466099),(488,136354877857907),(489,1035941171979771982),(525,1007731),(763,9798991978),(915,138548264091772),(923,1139534414675984537),(1042,7969961780838795010122),(1135,1013429226861772953),(1451,14429601937),(1509,9798991958),(1536,4612194984015327404061),(1592,4612231017210392879133),(1612,13825335343),(1718,126451824091242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577738 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x209201dc0c906d9 0x1a9c194827706b6 0xf4c6b686870ba6 0xec00f84b70792) (w 0xb400480210062 0x106c0088001007e 0xf02004c039037a 0x294050800d0306)) (q (w 0xb40098039000a 0x8c1e8400d8022 0xe40048261078e 0x46000833f0013) (w 0x40c382bb11bd 0x4e40014015802a 0xac00780190086 0x6cc00880150016))) (q (q (w 0xe00080090072 0x4c2fb80470e4d 0x4c0178b57078e 0x1a40ff40098836) (w 0x440048043002e 0x4c01c8c990006 0x32001c0830836 0x20c00180370066)) (q (w 0x1460085f68013 0xd6c04780830052 0x9c39b80130e4e 0x4004803d0036) (w 0x31c4002400b8006 0x1cdc009872706b6 0x2c012801b004e 0xc0008009007a)))) (q (w 0x884000c0350106 0x1600380008007 0x72003c21f0001 0xe00180070972) (w 0x1600980051795 0x17400084250cad 0xe418380050006 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h75 h79 h80 h91 h95 h109 h111 h114 h117 h123 h128 h136
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1628 u160 160),Z2753,Z4018⟩,⟨(R u77 Z703 77),(R u34 Z1911 34),Z2958,Z4122⟩,⟨(R u82 Z1121 82),(R Z2191 u171 171),(R Z3198 u190 190),(R u82 Z1121 82)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R u63 Z2399 63),Z3896,(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1695 65) 98),(R u63 Z2817 63),Z4052⟩,⟨(R u82 (R u65 Z859 65) 82),(R u71 Z1991 71),Z2998,Z4154⟩,⟨Z1184,Z2250,(R Z3226 u128 128),Z1184⟩,⟨(R u91 Z1430 91),Z2512,Z3918,(R u91 Z1430 91)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1778,(R Z2883 u184 184),Z4073⟩,⟨(R u91 Z952 91),Z2052,Z3075,(R u91 Z952 91)⟩,⟨Z1223,Z2270,(R (R u63 Z3247 63) u191 191),Z1223⟩,⟨(R u77 Z1490 77),Z2626,Z3942,(R u77 Z1490 77)⟩⟩,⟨⟨Z516,(R u98 Z1829 98),(R Z2911 u128 128),Z4103⟩,⟨Z1023,(R Z2115 u109 109),Z3124,Z1023⟩,⟨(R u91 Z1274 91),Z2368,Z3328,(R u91 Z1274 91)⟩,⟨Z1534,Z2678,Z3982,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1643,Z2793,Z4022⟩,⟨Z788,(R u98 Z1942 98),(R Z2962 u123 123),(R (R Z4128 u109 109) u117 117)⟩,⟨(R Z1151 u151 151),(R (R Z2218 u75 75) u111 111),(R Z3202 u190 190),(R Z1151 u151 151)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R Z2457 u176 176),Z3903,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨Z293,(R u98 Z1732 98),(R u63 Z2824 63),Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,(R Z3013 u114 114),(R Z4158 u117 117)⟩,⟨Z1191,Z2255,(R u63 Z3233 63),Z1191⟩,⟨Z1438,(R u34 (R u18 Z2560 18) 34),Z3925,Z1438⟩⟩,⟨⟨(R u71 Z385 71),Z1782,Z2889,Z4077⟩,⟨(R u91 Z963 91),Z2056,(R Z3093 u188 188),(R u91 Z963 91)⟩,⟨Z1227,(R Z2297 u173 173),(R u63 Z3266 63),Z1227⟩,⟨Z1501,Z2633,Z3948,Z1501⟩⟩,⟨⟨Z607,(R u98 Z1839 98),(R Z2934 u185 185),(R Z4109 u117 117)⟩,⟨Z1051,(R u98 Z2148 98),(R u63 Z3128 63),Z1051⟩,⟨(R u18 Z1297 18),Z2374,Z3635,(R u18 Z1297 18)⟩,⟨Z1539,Z2682,Z3994,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2800 u114 114) u117 117),Z4026⟩,⟨Z792,(R u98 Z1949 98),Z2966,(R Z4132 u109 109)⟩,⟨(R u71 Z1158 71),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3212,(R u71 Z1158 71)⟩,⟨(R u91 Z1421 91),Z2472,(R Z3908 u109 109),(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 Z332 71),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 Z2841 127),Z4062⟩,⟨(R u82 Z906 82),Z2039,(R u63 Z3019 63),Z4162⟩,⟨Z1211,Z2259,(R u63 Z3237 63),Z1211⟩,⟨(R Z1469 u157 157),Z2603,(R Z3930 u109 109),(R Z1469 u157 157)⟩⟩,⟨⟨(R u65 Z440 65),Z1792,Z2897,(R Z4084 u109 109)⟩,⟨(R u82 Z999 82),Z2064,Z3112,(R u82 Z999 82)⟩,⟨Z1234,Z2329,(R u63 Z3270 63),Z1234⟩,⟨Z1509,(R Z2642 u123 123),Z3952,Z1509⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z1852,Z2944,Z4113⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),(R u63 Z3138 63),(R u82 Z1103 82)⟩,⟨(R u82 Z1322 82),(R Z2378 u109 109),Z3774,(R u82 Z1322 82)⟩,⟨Z1545,(R Z2697 u114 114),Z4000,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z2808 63),Z4031⟩,⟨Z796,(R Z1979 u167 167),Z2992,Z4138⟩,⟨Z1168,Z2230,Z3222,Z1168⟩,⟨(R u91 Z1426 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3914,(R u91 Z1426 91)⟩⟩,⟨⟨(R u71 Z336 71),Z1763,(R Z2855 u117 117),Z4067⟩,⟨Z917,Z2045,(R u63 Z3030 63),Z4166⟩,⟨Z1216,Z2266,(R u63 Z3243 63),Z1216⟩,⟨(R u77 Z1479 77),(R Z2620 u179 179),Z3936,(R u77 Z1479 77)⟩⟩,⟨⟨Z486,(R u34 Z1810 34),(R Z2906 u128 128),Z4096⟩,⟨(R u82 Z1009 82),Z2094,(R (R Z3119 u123 123) u128 128),(R u82 Z1009 82)⟩,⟨(R u91 Z1264 91),Z2333,(R u63 Z3274 63),(R u91 Z1264 91)⟩,⟨Z1528,(R Z2646 u123 123),Z3958,Z1528⟩⟩,⟨⟨(R u77 Z650 77),Z1867,Z2948,Z4118⟩,⟨(R u82 Z1114 82),Z2166,(R u127 Z3154 127),(R u82 Z1114 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2388 63),Z3848,(R u82 Z1329 82)⟩,⟨(R u63 Z1557 63),(R Z2721 u181 181),Z4010,(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1629 u160 160),Z2755,Z4019⟩,⟨(R u77 Z704 77),(R u34 Z1922 34),(R Z2959 u123 123),Z4123⟩,⟨Z1126,(R Z2193 u171 171),(R Z3199 u190 190),Z1126⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2435,Z3899,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R Z1729 u2 2) 34),(R u63 Z2820 63),Z4053⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2005 u111 111),Z3003,Z4155⟩,⟨Z1187,Z2252,(R Z3227 u128 128),Z1187⟩,⟨Z1432,(R (R Z2537 u114 114) u117 117),Z3921,Z1432⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z1779,(R Z2884 u184 184),(R Z4074 u117 117)⟩,⟨(R u91 Z960 91),Z2053,Z3079,(R u91 Z960 91)⟩,⟨Z1224,Z2271,(R u127 Z3254 127),Z1224⟩,⟨Z1491,Z2627,Z3943,Z1491⟩⟩,⟨⟨Z521,(R u98 Z1836 98),Z2912,(R Z4104 u109 109)⟩,⟨Z1032,Z2117,(R u63 Z3125 63),Z1032⟩,⟨(R u91 Z1277 91),Z2369,Z3496,(R u91 Z1277 91)⟩,⟨Z1535,Z2679,Z3986,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1653 u80 80) u95 95),Z2794,Z4023⟩,⟨Z789,(R u98 Z1943 98),Z2963,(R Z4129 u109 109)⟩,⟨(R (R Z1153 u7 7) u151 151),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3208,(R (R Z1153 u7 7) u151 151)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R Z2458 u176 176),Z3905,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u98 Z1735 98),(R u63 Z2826 63),Z4059⟩,⟨(R u82 Z901 82),Z2021,(R Z3015 u114 114),(R Z4159 u117 117)⟩,⟨Z1192,Z2256,(R u63 Z3234 63),Z1192⟩,⟨Z1439,(R u34 (R u18 Z2561 18) 34),Z3927,Z1439⟩⟩,⟨⟨(R u71 Z386 71),Z1789,Z2891,Z4078⟩,⟨Z966,Z2057,(R Z3094 u188 188),Z966⟩,⟨Z1228,(R (R Z2299 u13 13) u173 173),(R u63 Z3267 63),Z1228⟩,⟨Z1503,Z2636,Z3949,Z1503⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R u98 Z1840 98),(R Z2935 u185 185),Z4110⟩,⟨(R (R Z1072 u69 69) u117 117),(R u98 Z2151 98),(R u63 Z3135 63),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u18 Z1306 18),Z2375,Z3639,(R u18 Z1306 18)⟩,⟨Z1540,Z2690,Z3995,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2802 u114 114) u117 117),Z4028⟩,⟨Z793,Z1955,Z2978,Z4135⟩,⟨(R u71 Z1161 71),Z2223,Z3213,(R u71 Z1161 71)⟩,⟨(R u91 Z1423 91),(R (R Z2482 u111 111) u128 128),Z3909,(R u91 Z1423 91)⟩⟩,⟨⟨(R u71 Z333 71),Z1746,(R u127 Z2849 127),Z4063⟩,⟨(R u82 Z907 82),Z2040,(R u63 Z3023 63),Z4163⟩,⟨Z1212,Z2261,(R u63 Z3238 63),Z1212⟩,⟨(R (R Z1470 u13 13) u157 157),(R Z2615 u179 179),Z3931,(R (R Z1470 u13 13) u157 157)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1794,Z2898,Z4086⟩,⟨(R u82 Z1000 82),Z2076,Z3113,(R u82 Z1000 82)⟩,⟨Z1235,Z2330,(R u63 Z3271 63),Z1235⟩,⟨Z1510,Z2643,Z3955,Z1510⟩⟩,⟨⟨(R Z617 u80 80),Z1854,Z2945,(R Z4114 u109 109)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),(R u63 Z3139 63),(R u82 Z1107 82)⟩,⟨(R u82 Z1323 82),(R Z2379 u109 109),Z3810,(R u82 Z1323 82)⟩,⟨Z1546,(R Z2699 u114 114),Z4005,Z1546⟩⟩⟩,⟨⟨⟨Z176,(R u98 (R u65 Z1689 65) 98),(R u63 Z2811 63),Z4032⟩,⟨Z797,(R (R Z1982 u7 7) u167 167),Z2994,Z4139⟩,⟨(R u71 Z1174 71),Z2233,Z3223,(R u71 Z1174 71)⟩,⟨(R u91 Z1427 91),(R (R Z2487 u80 80) u128 128),Z3915,(R u91 Z1427 91)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1764,Z2859,Z4068⟩,⟨(R u91 Z948 91),Z2046,(R u63 Z3035 63),Z4167⟩,⟨Z1217,Z2267,(R u63 Z3244 63),Z1217⟩,⟨(R u77 Z1481 77),Z2621,Z3937,(R u77 Z1481 77)⟩⟩,⟨⟨Z497,(R u98 Z1826 98),(R Z2907 u128 128),Z4098⟩,⟨(R u82 Z1010 82),Z2106,(R (R Z3120 u123 123) u128 128),(R u82 Z1010 82)⟩,⟨(R u91 Z1265 91),Z2339,Z3317,(R u91 Z1265 91)⟩,⟨Z1529,Z2647,Z3959,Z1529⟩⟩,⟨⟨(R u79 (R u77 Z656 77) 79),Z1872,Z2955,(R Z4119 u117 117)⟩,⟨(R u82 Z1115 82),Z2170,(R u127 Z3163 127),(R u82 Z1115 82)⟩,⟨(R u82 Z1331 82),(R u63 Z2390 63),Z3854,(R u82 Z1331 82)⟩,⟨(R u63 Z1562 63),(R Z2722 u181 181),Z4012,(R u63 Z1562 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1630 u160 160),Z2778,Z4020⟩,⟨(R u77 Z707 77),(R u98 Z1936 98),(R Z2960 u123 123),(R Z4124 u109 109)⟩,⟨Z1129,Z2198,(R Z3200 u190 190),Z1129⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2446,Z3900,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨Z287,(R u98 Z1730 98),(R u63 Z2821 63),Z4054⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3004,Z4156⟩,⟨Z1189,Z2253,(R Z3229 u128 128),Z1189⟩,⟨Z1433,(R (R Z2539 u114 114) u117 117),Z3922,Z1433⟩⟩,⟨⟨Z353,Z1780,Z2886,Z4075⟩,⟨(R u91 Z961 91),Z2054,Z3091,(R u91 Z961 91)⟩,⟨Z1225,Z2273,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1225⟩,⟨(R Z1495 u95 95),Z2630,Z3945,(R Z1495 u95 95)⟩⟩,⟨⟨Z565,(R u98 Z1837 98),Z2916,Z4105⟩,⟨Z1038,(R u34 Z2131 34),(R u63 Z3126 63),Z1038⟩,⟨Z1280,Z2370,Z3613,Z1280⟩,⟨Z1536,Z2680,Z3988,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z1654 u95 95) u128 128),Z2795,(R Z4024 u109 109)⟩,⟨Z790,(R u98 Z1944 98),(R Z2964 u123 123),(R Z4130 u109 109)⟩,⟨(R (R Z1154 u7 7) u151 151),(R (R Z2220 u75 75) u123 123),Z3209,(R (R Z1154 u7 7) u151 151)⟩,⟨Z1394,(R Z2459 u176 176),Z3906,Z1394⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1736 98),(R u127 Z2837 127),(R Z4060 u117 117)⟩,⟨(R u82 Z902 82),Z2025,(R Z3016 u114 114),(R Z4160 u117 117)⟩,⟨Z1202,Z2257,(R u63 Z3235 63),Z1202⟩,⟨Z1446,Z2594,Z3928,Z1446⟩⟩,⟨⟨(R Z405 u80 80),Z1790,Z2892,Z4080⟩,⟨(R u82 Z997 82),Z2059,(R Z3096 u188 188),(R u82 Z997 82)⟩,⟨Z1229,(R (R Z2300 u13 13) u173 173),(R u63 Z3268 63),Z1229⟩,⟨Z1504,Z2639,Z3950,Z1504⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R u98 Z1841 98),(R Z2938 u185 185),Z4111⟩,⟨(R (R Z1074 u69 69) u117 117),(R u98 Z2154 98),(R u63 Z3136 63),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u82 Z1316 82),(R Z2376 u109 109),Z3641,(R u82 Z1316 82)⟩,⟨Z1541,Z2691,Z3996,Z1541⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u34 (R u1 Z1663 1) 34),(R (R Z2804 u114 114) u117 117),(R Z4029 u117 117)⟩,⟨Z794,Z1958,Z2989,(R Z4136 u117 117)⟩,⟨Z1162,Z2228,Z3220,Z1162⟩,⟨(R u91 Z1424 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3912,(R u91 Z1424 91)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1751,(R u127 Z2850 127),Z4064⟩,⟨(R u82 Z910 82),Z2042,(R u63 Z3024 63),Z4164⟩,⟨Z1213,Z2262,(R u63 Z3240 63),Z1213⟩,⟨(R (R Z1471 u13 13) u157 157),(R Z2616 u179 179),Z3934,(R (R Z1471 u13 13) u157 157)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1795,Z2901,Z4092⟩,⟨(R u82 Z1007 82),Z2083,Z3117,(R u82 Z1007 82)⟩,⟨Z1254,Z2331,(R u63 Z3272 63),Z1254⟩,⟨Z1516,(R Z2644 u123 123),(R Z3956 u117 117),Z1516⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),Z1860,Z2946,Z4115⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),(R u63 Z3140 63),(R u82 Z1109 82)⟩,⟨(R u82 Z1325 82),(R Z2380 u109 109),Z3813,(R u82 Z1325 82)⟩,⟨Z1547,Z2703,Z4006,Z1547⟩⟩⟩,⟨⟨⟨Z184,(R u98 (R u65 Z1692 65) 98),(R u63 Z2814 63),Z4033⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1983 u7 7) u167 167),Z2995,Z4140⟩,⟨(R Z1177 u95 95),Z2240,(R Z3224 u128 128),(R Z1177 u95 95)⟩,⟨(R u91 Z1428 91),Z2488,Z3916,(R u91 Z1428 91)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1765,(R Z2880 u184 184),(R Z4069 u109 109)⟩,⟨Z950,Z2047,Z3071,Z950⟩,⟨Z1218,Z2268,(R u63 Z3245 63),Z1218⟩,⟨Z1482,Z2623,Z3938,Z1482⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1827 98),(R Z2909 u128 128),Z4100⟩,⟨(R u82 Z1011 82),(R Z2111 u109 109),(R (R Z3122 u123 123) u128 128),(R u82 Z1011 82)⟩,⟨Z1268,Z2345,Z3318,Z1268⟩,⟨Z1530,Z2652,Z3960,Z1530⟩⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R (R Z1903 u69 69) u109 109) u117 117),Z2956,Z4120⟩,⟨(R u82 Z1119 82),Z2173,(R (R Z3175 u109 109) u117 117),(R u82 Z1119 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2394 63),Z3866,(R u82 Z1332 82)⟩,⟨(R u63 Z1568 63),(R Z2724 u181 181),Z4014,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1631 u160 160),Z2779,Z4021⟩,⟨(R Z723 u80 80),(R u98 Z1937 98),(R Z2961 u123 123),(R Z4127 u109 109)⟩,⟨Z1133,(R (R Z2217 u111 111) u123 123),(R Z3201 u190 190),Z1133⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z2456 u176 176),Z3902,(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩⟩,⟨⟨Z289,(R u98 Z1731 98),(R u63 Z2823 63),(R Z4055 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,Z3007,Z4157⟩,⟨Z1190,Z2254,(R u63 Z3232 63),Z1190⟩,⟨Z1437,(R u34 (R u18 Z2551 18) 34),Z3924,Z1437⟩⟩,⟨⟨(R u71 Z382 71),Z1781,Z2888,Z4076⟩,⟨Z962,Z2055,(R Z3092 u188 188),Z962⟩,⟨Z1226,Z2275,(R u63 Z3265 63),Z1226⟩,⟨Z1500,Z2632,Z3946,Z1500⟩⟩,⟨⟨Z572,(R u98 Z1838 98),(R Z2933 u185 185),Z4108⟩,⟨Z1043,(R u98 Z2145 98),(R u63 Z3127 63),Z1043⟩,⟨Z1286,Z2371,Z3632,Z1286⟩,⟨Z1538,Z2681,Z3992,Z1538⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2799,Z4025⟩,⟨Z791,(R u98 Z1948 98),Z2965,(R Z4131 u109 109)⟩,⟨(R (R Z1155 u7 7) u151 151),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3211,(R (R Z1155 u7 7) u151 151)⟩,⟨Z1413,(R Z2460 u176 176),Z3907,Z1413⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u98 Z1739 98),(R u127 Z2840 127),Z4061⟩,⟨(R u82 Z903 82),Z2031,(R Z3017 u114 114),(R Z4161 u117 117)⟩,⟨Z1210,Z2258,(R u63 Z3236 63),Z1210⟩,⟨Z1447,Z2596,Z3929,Z1447⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1791,Z2895,Z4082⟩,⟨(R u82 Z998 82),Z2060,Z3111,(R u82 Z998 82)⟩,⟨Z1231,(R (R Z2302 u13 13) u173 173),(R u63 Z3269 63),Z1231⟩,⟨Z1507,(R Z2641 u123 123),(R Z3951 u109 109),Z1507⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z1850,Z2943,Z4112⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),(R u63 Z3137 63),(R u18 Z1089 18)⟩,⟨(R u82 Z1319 82),(R Z2377 u109 109),Z3756,(R u82 Z1319 82)⟩,⟨Z1542,(R Z2696 u114 114),(R Z3998 u109 109),Z1542⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u34 (R u1 Z1666 1) 34),Z2806,Z4030⟩,⟨Z795,Z1961,Z2991,Z4137⟩,⟨(R u71 Z1165 71),Z2229,Z3221,(R u71 Z1165 71)⟩,⟨(R u91 Z1425 91),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3913 u117 117),(R u91 Z1425 91)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1754,(R u127 Z2852 127),Z4066⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2043,(R u63 Z3029 63),Z4165⟩,⟨Z1215,Z2265,(R u63 Z3241 63),Z1215⟩,⟨(R (R Z1473 u13 13) u157 157),(R Z2619 u179 179),(R Z3935 u117 117),(R (R Z1473 u13 13) u157 157)⟩⟩,⟨⟨(R u65 Z452 65),Z1796,Z2904,(R Z4094 u117 117)⟩,⟨(R u82 Z1008 82),Z2093,(R (R Z3118 u123 123) u128 128),(R u82 Z1008 82)⟩,⟨(R u91 Z1262 91),Z2332,(R u63 Z3273 63),(R u91 Z1262 91)⟩,⟨Z1527,(R Z2645 u123 123),Z3957,Z1527⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z1866,Z2947,Z4116⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),(R u127 Z3151 127),(R u82 Z1113 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2385 63),Z3817,(R u82 Z1328 82)⟩,⟨Z1551,Z2710,(R Z4008 u117 117),Z1551⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u98 (R u65 Z1694 65) 98),(R u63 Z2815 63),Z4050⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u7 7) u167 167),Z2997,(R Z4153 u117 117)⟩,⟨Z1182,Z2242,(R Z3225 u128 128),Z1182⟩,⟨(R u91 Z1429 91),Z2499,Z3917,(R u91 Z1429 91)⟩⟩,⟨⟨(R u71 Z345 71),Z1777,(R Z2881 u184 184),Z4070⟩,⟨(R u91 Z951 91),Z2051,Z3073,(R u91 Z951 91)⟩,⟨Z1222,Z2269,(R u63 Z3246 63),Z1222⟩,⟨(R u77 Z1483 77),Z2624,Z3939,(R u77 Z1483 77)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1828 98),(R Z2910 u128 128),Z4102⟩,⟨(R u82 Z1012 82),(R Z2112 u109 109),(R Z3123 u128 128),(R u82 Z1012 82)⟩,⟨(R u91 Z1273 91),Z2367,Z3327,(R u91 Z1273 91)⟩,⟨Z1533,Z2665,Z3981,Z1533⟩⟩,⟨⟨Z671,Z1905,Z2957,Z4121⟩,⟨(R u82 Z1120 82),Z2178,Z3177,(R u82 Z1120 82)⟩,⟨(R u91 Z1369 91),(R u63 Z2396 63),Z3895,(R u91 Z1369 91)⟩,⟨Z1606,(R Z2726 u181 181),Z4016,Z1606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
