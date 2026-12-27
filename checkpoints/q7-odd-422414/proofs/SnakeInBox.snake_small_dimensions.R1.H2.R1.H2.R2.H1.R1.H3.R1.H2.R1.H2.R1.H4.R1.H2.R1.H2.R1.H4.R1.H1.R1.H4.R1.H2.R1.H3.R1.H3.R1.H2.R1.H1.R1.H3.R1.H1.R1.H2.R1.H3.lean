import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 1400875) (lf 132506252353681) (lf 3522833)) (node (lf 43433863536647) (lf 1080961229026328744) (lf 68725718605909) (lf 3162467)) (node (lf 48932092911641) (lf 35738222026781) (lf 1908841) (lf 128653061865496)) (node (lf 35736342732825) (lf 99740291233316286277107722) (lf 1085498367650955440) (lf 12482773050))) (node (node (lf 11208351879) (lf 6862972516324592599178) (lf 5973385237) (lf 3408175)) (node (lf 26940249612303) (lf 133602945163411) (lf 139103322218709) (lf 3457393)) (node (lf 10537361547) (lf 1135011022429913244) (lf 130307900137643) (lf 133051376877596)) (node (lf 123705863938201) (lf 6241787981) (lf 16443662549) (lf 15704342592))) (node (node (lf 1138699) (lf 11879686285) (lf 48934106603545) (lf 3473729)) (node (lf 7674638256168252833928) (lf 1499191) (lf 1827023) (lf 3506557)) (node (lf 1286173) (lf 696393) (lf 139104127639725) (lf 15704809578)) (node (lf 1482915) (lf 1504246261309063182) (lf 16376463576) (lf 128656685744206))) (node (node (lf 15944059559947) (lf 1071952929991475342) (lf 1558296054712582170) (lf 3162451)) (node (lf 99516339626131) (lf 33539064422427) (lf 16309379299) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 16040943823) (lf 128654538260526)) (node (lf 11745419399) (lf 62128917192777) (lf 3162371) (lf 15033213024)))) (node (node (node (lf 1335431) (lf 90068884478223274941366282) (lf 1728595) (lf 3178789)) (node (lf 9731956871) (lf 1466419) (lf 68725987057749) (lf 3211625)) (node (lf 119307817394327) (lf 35738221977629) (lf 16175145129) (lf 10940022812)) (node (lf 53330676293661) (lf 120410282221707) (lf 7718330419) (lf 119859250413626))) (node (node (lf 13356032135) (lf 4094009387) (lf 14832836821) (lf 3162419)) (node (lf 114908697059469) (lf 8929061900174174208146) (lf 139103322218653) (lf 3277173)) (node (lf 120407060603027) (lf 1441187618913452080) (lf 1071986469458493610) (lf 12214255651)) (node (lf 319523) (lf 14832738507) (lf 16980549845) (lf 13825065027))) (node (node (lf 9597722763) (lf 15906218125) (lf 123709622493337) (lf 3178821)) (node (lf 5570453523) (lf 100617327796375) (lf 53332287299617) (lf 85771570872336)) (node (lf 121506840682651) (lf 1745101) (lf 132507057627309) (lf 16241680498)) (node (lf 98967590600866) (lf 122609439694991) (lf 1711436585663037500) (lf 14630469718))) (node (node (lf 95117487743115) (lf 62126769446959) (lf 122610245066955) (lf 3391835)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 893029) (lf 10200834072)) (node (lf 14966595727) (lf 15638012103) (lf 16040714415) (lf 102266795671606)) (node (lf 7046766631) (lf 114912858316945) (lf 3293443) (lf 138553498501216)))) (node (node (node (lf 89070240874630) (lf 129204361732267) (lf 63228026183699) (lf 3309861)) (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 123709890977997) (lf 3457387)) (node (lf 972865490711134344) (lf 139100906021045) (lf 16175145129) (lf 10469507100)) (node (lf 53330676293649) (lf 129206509461643) (lf 134706483585203) (lf 133053390143546))) (node (node (lf 84122371432583) (lf 4094009357) (lf 14832803989) (lf 3359035)) (node (lf 114910844559501) (lf 4094107701) (lf 8265136760400524181660) (lf 3342711)) (node (lf 12550627475) (lf 581699) (lf 68727060930667) (lf 1335360)) (node (lf 1368227) (lf 15906513101) (lf 942167) (lf 15704342595))) (node (node (lf 10403045515) (lf 1360113478899417102) (lf 15101272217) (lf 3162443)) (node (lf 14161191059) (lf 100617260679318) (lf 1585320401054597152) (lf 102264245534736)) (node (lf 103914386186381) (lf 47834057990151) (lf 1080994218401956012) (lf 102266258800686)) (node (lf 10846928731713944436742) (lf 8781650092016033906830) (lf 139104664395965) (lf 16107044950))) (node (node (lf 112711552868493) (lf 97318524526737) (lf 999920078253801626) (lf 3539291)) (node (lf 100615582834835) (lf 846779546229620890) (lf 16040927399) (lf 102264782405656)) (node (lf 87971266216078) (lf 14027399305) (lf 1657386792527724592) (lf 12214517814)) (node (lf 7046897705) (lf 123709085573265) (lf 3514795) (lf 133056611369066)))) (node (node (node (lf 9597689991) (lf 102816082649227) (lf 119860996235410) (lf 3309863)) (node (lf 13892706439) (lf 102816485367955) (lf 121510733455517) (lf 3342701)) (node (lf 50031738707987) (lf 139100905971869) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 10805780625) (lf 1053955576194228362) (lf 133605831098546) (lf 704576))) (node (node (lf 110511187435657) (lf 12684992683) (lf 5839151175) (lf 3522875)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 15101321423) (lf 3375485)) (node (lf 14698373275) (lf 598083) (lf 139104396091627) (lf 1335382)) (node (lf 434217) (lf 15906480269) (lf 16443580633) (lf 13825130574))) (node (node (lf 13624369291) (lf 792729753094504590) (lf 51133398278171) (lf 3408207)) (node (lf 12013756563) (lf 35737953542169) (lf 1013431976714698912) (lf 9664380944)) (node (lf 8117288054694580748428) (lf 1646665) (lf 1974511) (lf 11677646894)) (node (lf 100616656707719) (lf 62128917192783) (lf 139104060407996) (lf 128657491050586))) (node (node (lf 25839664226311) (lf 132503030849681) (lf 53332555817045) (lf 3473761)) (node (lf 12282159251) (lf 102816283967642) (lf 1071984269831225510) (lf 10201251864)) (node (lf 122056529330318) (lf 50033081294923) (lf 132506789224625) (lf 128655075131446)) (node (lf 11879653513) (lf 132505178579089) (lf 3244303) (lf 138554706460786))))) (node (node (node (node (lf 9518817198302440800262) (lf 32438747504683) (lf 8855446076609906966728) (lf 3244315)) (node (lf 9961593089371192508422) (lf 1080961229026328720) (lf 51133398294557) (lf 3309923)) (node (lf 88520954929301) (lf 68723839311931) (lf 1621353596925313064) (lf 131951596797976)) (node (lf 53328528777241) (lf 129206509478091) (lf 1085497268139327664) (lf 12482797626))) (node (node (lf 13355835527) (lf 8633859947400709554314) (lf 14564368595) (lf 3457327)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 123709890928797) (lf 3482023)) (node (lf 12550643867) (lf 1135011022429847708) (lf 131407411962027) (lf 138548935098396)) (node (lf 123705863938193) (lf 5436448781) (lf 16443662517) (lf 16107044928))) (node (node (lf 1812062219) (lf 15906250925) (lf 53332287348761) (lf 3506497)) (node (lf 3422724115) (lf 3825655859) (lf 1843297) (lf 3539325)) (node (lf 51131384569869) (lf 11953940565911115726914) (lf 130307900154029) (lf 16107044899)) (node (lf 1417385) (lf 1504246261309030414) (lf 1900760) (lf 131955220676686))) (node (node (lf 42333143965709) (lf 1450033) (lf 1558295504352788506) (lf 3359063)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 133056612294818) (lf 133050571571216)) (node (lf 10805797015) (lf 7047028745) (lf 16040943791) (lf 131953073193006)) (node (lf 12282290311) (lf 62128917192721) (lf 3187075) (lf 128657893703776)))) (node (node (node (lf 1204363) (lf 90068884532266470469812234) (lf 50033618231379) (lf 3195173)) (node (lf 96216999387271) (lf 32439284441139) (lf 68725987057741) (lf 3342697)) (node (lf 720660063086346376) (lf 35738221912093) (lf 1908937) (lf 95667980976156)) (node (lf 35736342700049) (lf 129206375243915) (lf 7718199347) (lf 123157785346106))) (node (node (lf 7305658333200028598407) (lf 3020251149) (lf 16443449557) (lf 3309875)) (node (lf 114908697059465) (lf 3825639475) (lf 139103053717661) (lf 3342709)) (node (lf 102814874558603) (lf 1441187618913452064) (lf 1062978719843958954) (lf 12215148598)) (node (lf 352291) (lf 15906480331) (lf 16980549813) (lf 704579))) (node (node (lf 10403029131) (lf 8707709976289488486540) (lf 14564368537) (lf 3195205)) (node (lf 10134659219) (lf 12282380454) (lf 1585320401323098192) (lf 10939924496)) (node (lf 86322065875085) (lf 14228750536) (lf 139104127393965) (lf 16912449571)) (node (lf 1368103) (lf 122609439662223) (lf 1711436585662906428) (lf 15033172054))) (node (node (lf 95118293049483) (lf 62125695688721) (lf 122610245066907) (lf 3440987)) (node (lf 954862087519248530) (lf 103916399648939) (lf 958565) (lf 10939990040)) (node (lf 14966546583) (lf 13490512009) (lf 1974385) (lf 12214337590)) (node (lf 3825606697) (lf 123709085573321) (lf 3326211) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 102158438002440724053245970) (lf 3326245)) (node (lf 11745222795) (lf 102816619602099) (lf 139103322218715) (lf 3506539)) (node (lf 972865490711117960) (lf 103916399599773) (lf 1925227) (lf 10469531676)) (node (lf 10805813401) (lf 129207314768011) (lf 134156727894226) (lf 138550948364346))) (node (node (lf 92918464454791) (lf 7315365933) (lf 16443416725) (lf 3391803)) (node (lf 114910844559497) (lf 7852236853) (lf 9298154428528259072156) (lf 3449251)) (node (lf 14698111123) (lf 614467) (lf 62129722712141) (lf 1335363)) (node (lf 1400995) (lf 14027432077) (lf 942135) (lf 16107044931))) (node (node (lf 11476787339) (lf 1360113478899384334) (lf 14564270233) (lf 3195211)) (node (lf 10403111059) (lf 35737953558581) (lf 123709890961617) (lf 9664200720)) (node (lf 121506572230797) (lf 13893181639) (lf 1135037413930401964) (lf 11677466670)) (node (lf 100617059377319) (lf 1712209) (lf 139104597410012) (lf 16241279062))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 990912328639266970) (lf 3318163)) (node (lf 10268893319) (lf 103366643826858) (lf 16040878247) (lf 10201071640)) (node (lf 999887088542466190) (lf 15638143177) (lf 1657386792259289136) (lf 119858981978166)) (node (lf 11879653543) (lf 132505178595473) (lf 3547567) (lf 138554169589866)))) (node (node (node (lf 11208302727) (lf 129205167055019) (lf 133055135768722) (lf 3162411)) (node (lf 13892968591) (lf 133603213615283) (lf 139103053766861) (lf 3285391)) (node (lf 50031738707979) (lf 139100905906333) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 15100813465) (lf 1053962173398212746) (lf 2007157) (lf 14630469696))) (node (node (lf 110512261177481) (lf 11611234445) (lf 12617969311018801217558) (lf 3350935)) (node (lf 7674638247921714299016) (lf 12685058197) (lf 1843423) (lf 3391869)) (node (lf 120409073868947) (lf 630851) (lf 132507057873101) (lf 15033172003)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 16376463576) (lf 119860592590926))) (node (node (lf 13624500363) (lf 1071953480082866342) (lf 50033349713947) (lf 3457359)) (node (lf 14161240211) (lf 35737953443865) (lf 1013431976446263456) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 16175194319) (lf 119858445107246)) (node (lf 12282306727) (lf 53331750412305) (lf 1139544861982818492) (lf 131956025983066))) (node (node (lf 43431850270727) (lf 132503030833297) (lf 53332555817037) (lf 3490145)) (node (lf 12282159239) (lf 1548349) (lf 127558517047462) (lf 119856968712216)) (node (lf 122056126677134) (lf 58829979639883) (lf 1085498367919587536) (lf 131953610063926)) (node (lf 15637815465) (lf 132506252353737) (lf 3293455) (lf 15637815465))))) (node (node (node (node (lf 1138823) (lf 32438747488267) (lf 8265082710607389065360) (lf 3375389)) (node (lf 9731956875) (lf 1080961229026295952) (lf 68725718605901) (lf 3342691)) (node (lf 84122774184073) (lf 68723570860085) (lf 1974505) (lf 133051108442136)) (node (lf 35736342732817) (lf 113813212455051) (lf 1990771) (lf 113262180548666))) (node (node (lf 11208417415) (lf 8633913990596238000266) (lf 14832804051) (lf 3506479)) (node (lf 82209907429036952849072136) (lf 6863008549520194945170) (lf 139103322218701) (lf 3506545)) (node (lf 14698127515) (lf 1135011022027194524) (lf 1071986469458690250) (lf 11677319203)) (node (lf 123705863905425) (lf 7315628109) (lf 139104664576213) (lf 16241279040))) (node (node (lf 2885804043) (lf 12684992653) (lf 48934106505241) (lf 3522881)) (node (lf 3422773267) (lf 3825655847) (lf 53332555800609) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 139104396091597) (lf 16107462768)) (node (lf 1482921) (lf 1504245711217672206) (lf 2072701) (lf 133054732320846))) (node (node (lf 9887797121271134789642) (lf 35737416622125) (lf 122610379350227) (lf 3424599)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 827491) (lf 138548129792016)) (node (lf 14966595739) (lf 14027399367) (lf 1958095) (lf 133052584837166)) (node (lf 6715398561535624495238) (lf 123709085573325) (lf 3195139) (lf 131956428636256)))) (node (node (node (lf 1335435) (lf 102816082665643) (lf 63228026216531) (lf 3227941)) (node (lf 11745239183) (lf 32439284424723) (lf 68725987057693) (lf 3359083)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 1908905) (lf 100066027552796)) (node (lf 53328528744465) (lf 129207314800843) (lf 134706483716307) (lf 128655343566906))) (node (node (lf 13745036271623) (lf 4094042157) (lf 14564368533) (lf 3326259)) (node (lf 97317584773263) (lf 3557187605) (lf 139103053652125) (lf 3252619)) (node (lf 120407060603019) (lf 1441187618913386528) (lf 1071985919098699946) (lf 12483584058)) (node (lf 417827) (lf 13758980237) (lf 16443416757) (lf 14630469699))) (node (node (lf 11476770955) (lf 1433647) (lf 15101272265) (lf 3227973)) (node (lf 10403094675) (lf 12282380438) (lf 1585320401323098144) (lf 95667175669776)) (node (lf 103914386186389) (lf 1630279) (lf 1135039063399416012) (lf 16912769148)) (node (lf 30239724216359) (lf 8781650092566125297806) (lf 1711436585126035516) (lf 827478))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 999920078253867210) (lf 3473755)) (node (lf 1237015) (lf 103916399648923) (lf 16040927459) (lf 95667712540696)) (node (lf 14966546575) (lf 14564335817) (lf 1657386792527921232) (lf 12214362166)) (node (lf 7046832169) (lf 132505178595529) (lf 3350935) (lf 16241279077)))) (node (node (node (lf 2617368583) (lf 129205167038635) (lf 133605361361107) (lf 3162407)) (node (lf 13892706443) (lf 100617462112403) (lf 123709890977949) (lf 3539307)) (node (lf 1269787) (lf 139100906021037) (lf 59930564976683) (lf 113260167282716)) (node (lf 10805813393) (lf 1053962173398221003) (lf 134156727894194) (lf 548928))) (node (node (lf 92919001325703) (lf 7315234829) (lf 5973401683) (lf 3473723)) (node (lf 114910844690577) (lf 12685058227) (lf 9298167940976408625308) (lf 3187075)) (node (lf 12550627467) (lf 680003) (lf 68726792478765) (lf 13825761358)) (node (lf 1466531) (lf 15906611405) (lf 712759) (lf 16241279043))) (node (node (lf 13624270987) (lf 97318524510375) (lf 1008925627771322520) (lf 3244363)) (node (lf 12013723795) (lf 35737953558569) (lf 1013431976714764496) (lf 9664225296)) (node (lf 121508719763613) (lf 13893165191) (lf 1135039063399170220) (lf 11677491246)) (node (lf 96218610196615) (lf 53331750412365) (lf 139104597409980) (lf 16912449622))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 999919527894007962) (lf 3375457)) (node (lf 12282175639) (lf 103366643826842) (lf 130857454813382) (lf 10201096216)) (node (lf 122056529363094) (lf 15638012041) (lf 132507192074449) (lf 123157516910646)) (node (lf 11342766217) (lf 132506252353741) (lf 3383707) (lf 133057014022256)))) (node (node (node (lf 13355786375) (lf 129204361715851) (lf 7852433491) (lf 3244331)) (node (lf 7600842263877932630150) (lf 102816619585683) (lf 121510733389981) (lf 3375473)) (node (lf 10404224881745549475850) (lf 851282596235411612) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 15100813457) (lf 1679437) (lf 13724904574675183108148) (lf 15033172032))) (node (node (lf 900812294115631238) (lf 15906218155) (lf 1777753) (lf 3375425)) (node (lf 7674638256168252850316) (lf 16443220149) (lf 14967070927) (lf 3416479)) (node (lf 120409073868939) (lf 696387) (lf 132507057873069) (lf 15033720928)) (node (lf 1384611) (lf 1695823) (lf 1999080) (lf 123159127523406))) (node (node (lf 7453250302387237781643) (lf 1071953480082866318) (lf 1558296054712647754) (lf 3490127)) (node (lf 14161436819) (lf 11511025036863824265240) (lf 1859683) (lf 123154966773776)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 16175194287) (lf 123156980039726)) (node (lf 100617059360903) (lf 62127843434513) (lf 1958111) (lf 133055537627226))) (node (node (lf 43433863553039) (lf 132503030800529) (lf 68725987057755) (lf 3514795)) (node (lf 819738705199775878) (lf 35738222026805) (lf 130857454583974) (lf 123155503644696)) (node (lf 1318945) (lf 50033081278475) (lf 1085498367919587504) (lf 133053121708086)) (node (lf 15637749897) (lf 123709085524113) (lf 3457297) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 58827831894059) (lf 8855378520966094717072) (lf 3522845)) (node (lf 96216999387275) (lf 1080961228892078224) (lf 68725718605853) (lf 3178857)) (node (lf 119307280507029) (lf 68723570860061) (lf 16175145161) (lf 138548666662936)) (node (lf 53328528777233) (lf 129207314784459) (lf 7852679251) (lf 12482953274))) (node (node (lf 13355901063) (lf 1417261) (lf 16443416787) (lf 3522863)) (node (lf 82209907429036952849055752) (lf 8929043885775664726162) (lf 123709890863261) (lf 3539313)) (node (lf 102814874558611) (lf 35737953509409) (lf 1071986469458690218) (lf 11678277678)) (node (lf 1008894837687255184) (lf 14027432139) (lf 139104664576181) (lf 16912449600))) (node (node (lf 2885902347) (lf 15906349229) (lf 15101272277) (lf 3547567)) (node (lf 5570256915) (lf 3691405351) (lf 53332555735073) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 139104396091565) (lf 16241279011)) (node (lf 1482925) (lf 114912858300615) (lf 1711436585663037532) (lf 138552290541646))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 122610379350219) (lf 3359067)) (node (lf 117110136348821) (lf 1414163272302936090) (lf 860261) (lf 85772107743256)) (node (lf 14966595735) (lf 14564270279) (lf 1958063) (lf 138550143057966)) (node (lf 3825541159) (lf 132505178595533) (lf 3227907) (lf 133055940280416)))) (node (node (node (lf 1335443) (lf 96218878664843) (lf 50033618214931) (lf 3260709)) (node (lf 13892722831) (lf 63225878470707) (lf 123709890978005) (lf 3391851)) (node (lf 972865490711134356) (lf 103916399665309) (lf 16175145161) (lf 102265050841116)) (node (lf 53330676293657) (lf 120410416439435) (lf 134706483716275) (lf 131953878499386))) (node (node (lf 40133852274697) (lf 3288702989) (lf 16443482325) (lf 3211577)) (node (lf 97316510998665) (lf 7852171315) (lf 9298167940976811344076) (lf 3309943)) (node (lf 120409073885339) (lf 1441187618644951072) (lf 1941613) (lf 524323)) (node (lf 811043) (lf 14832771277) (lf 1135041812513849524) (lf 15033172035))) (node (node (lf 13624254603) (lf 1360113478899417126) (lf 123709622395033) (lf 3293509)) (node (lf 12013707411) (lf 12282282134) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 121506572230805) (lf 47834058006599) (lf 1135039063399415980) (lf 100067235512366)) (node (lf 30239724199943) (lf 8781650092566125265038) (lf 139104664527037) (lf 15704342614))) (node (node (lf 112710479126669) (lf 62126769446929) (lf 999920078253867162) (lf 3490139)) (node (lf 10268893331) (lf 102816351084699) (lf 15638225063) (lf 100065759117336)) (node (lf 14966513807) (lf 15638077641) (lf 1657386792527921200) (lf 113261912113206)) (node (lf 3825541129) (lf 132506252353743) (lf 3482023) (lf 131957099724906)))) (node (node (node (lf 4764852231) (lf 129204227498123) (lf 133605361344659) (lf 3211559)) (node (lf 11745222791) (lf 133602945179827) (lf 139103053766869) (lf 3244397)) (node (lf 50031738724379) (lf 139100906021021) (lf 1630362445917470794) (lf 10469687324)) (node (lf 15100813469) (lf 981897982156300426) (lf 134156727763122) (lf 13825065024))) (node (node (lf 92919001391241) (lf 11879686315) (lf 5973401671) (lf 3506491)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 15101321435) (lf 3219847)) (node (lf 14698111115) (lf 811075) (lf 110016824868412175078228012) (lf 704547)) (node (lf 1859747) (lf 14832738445) (lf 205616325509174) (lf 16912449603))) (node (node (lf 11476885643) (lf 96218744414351) (lf 1794139) (lf 3359055)) (node (lf 14161207443) (lf 35737953558553) (lf 1013431976714764448) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 113263121064070) (lf 16175194347) (lf 113261375242286)) (node (lf 11745435815) (lf 53331750412361) (lf 139104597278908) (lf 123159932829786))) (node (node (lf 1171471) (lf 132503030849705) (lf 1810525) (lf 3408225)) (node (lf 100615582834823) (lf 103366643761306) (lf 130857454813350) (lf 113259898847256)) (node (lf 122056529363086) (lf 1663051) (lf 132507057856721) (lf 12214640694)) (node (lf 15637749927) (lf 123709085556881) (lf 3293453) (lf 138554572243056)))) (node (node (node (lf 10134610055) (lf 129205167022219) (lf 6241853525) (lf 3359023)) (node (lf 1187857) (lf 133603213631667) (lf 139103053766813) (lf 3408241)) (node (lf 10537361555) (lf 1135011022429913260) (lf 130307900334251) (lf 131951865233436)) (node (lf 88521223381137) (lf 6241755211) (lf 16980549875) (lf 827456))) (node (node (lf 900812294652502150) (lf 12685025453) (lf 53332287348821) (lf 3408193)) (node (lf 7674638256168252850312) (lf 16443154581) (lf 1827035) (lf 3473789)) (node (lf 8043618171440365453450) (lf 630857) (lf 139104127639757) (lf 1335397)) (node (lf 1417379) (lf 1504246261309063238) (lf 1999064) (lf 13825253454))) (node (node (lf 1155085) (lf 1071953480082833550) (lf 1558296054712647706) (lf 3539279)) (node (lf 86321931657363) (lf 1531963) (lf 13060808269526108487714) (lf 128652524994576)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 1958123) (lf 11677769774)) (node (lf 12282355879) (lf 62128917192781) (lf 1949918) (lf 138553095848026))) (node (node (lf 43433863536651) (lf 797232803100295312) (lf 53332555816989) (lf 3539297)) (node (lf 1253401) (lf 35738222026797) (lf 130857051930790) (lf 10201374744)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 1085498367919390896) (lf 138550679928886)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 3490065) (lf 1044931881915957384))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a3fdc4e90a6d 0x1b4a3fec26b04de 0x1ff63fe86cd04d2 0xd2a3ffc3d9077d) (w 0x1b1431e480186da 0xfa61f483cc9007 0x13d2402c5f30c89 0x1b1430f480789c2)) (q (w 0x18c636286309013 0x19cc308480b8cea 0x20361a181bb0c9e 0x2002407c8030c3d) (w 0x1b1434e4811874e 0x193435686969027 0x17fa29bc3430a6e 0x86c13045ff8cfa))) (q (q (w 0x205610082f68c9b 0xcba40bc8090d39 0x11fc38f481984d2 0xc0438f481b8fb6) (w 0x207e0ed877a903b 0x42410c20704a1 0x5e2411c1b50546 0x1ad43144825833a)) (q (w 0x18a60dd82910c12 0x203c413c3030651 0x6c01f4829849e 0x97402a85289057) (w 0x844139853d105b 0x8e411e85d4905f 0x20ce318863c9063 0x204241ac5390af5)))) (q (q (q (w 0x11bc26b84d90846 0x13da41bc4b708e2 0x167c2cb483983be 0x20f622784da9077) (w 0x20fe35d86bd0ced 0x21060ba80f50ee1 0x210e0bb809b0f71 0x24c422c7390021)) (q (w 0x21262da876a908f 0x1dfc425c5b50fa9 0x213e33e867a909b 0x214e26788518c86) (w 0x1a8c32d4855865a 0x1c342da87168cb7 0x17d430f825290af 0x136a2fac32d0c7a))) (q (q (w 0x19f432e461f87f6 0x18fa42cc6250cbb 0xcb442dc6bb0d7a 0x17c4321832c90bb) (w 0x1b14333485f8cf6 0x18da431c67510c3 0x1ae22f8c66f0be2 0x16d43b9486590c2)) (q (w 0x1d3400848678f92 0x1cc639880108e9b 0x4239ec73d0021 0x12841a5472d8e5a) (w 0x77c12d4869894a 0x188e2f7862290d7 0x1992436c3e50695 0x1b1433146658d66))))) (q (q (q (q (w 0x15cc2f986a68cc7 0x1e62322c6450d67 0x1cac008486f9092 0x21ce2f9862690e3) (w 0x177a43ac5b50efd 0x126c1a548778ace 0x1aee35e86ba8937 0x182a43cc1f70391)) (q (w 0x21ee0dd862f0d6e 0x21f609a809502ed 0x1cae395876f0022 0xd0a39cc7390391) (w 0x17b4309487f8c92 0x24c0bb45ed8376 0x220607781748c27 0x167c2df48838262))) (q (q (w 0x1e8a443c451110b 0x168c43c48898ae6 0x21e60d885bf0b86 0x222e17a805705e5) (w 0x4d40bb805305f1 0x223e4048674911b 0x1cc2448c4cf04a6 0x14a2449c797012a)) (q (w 0x13040bd48958436 0x16c43d248978136 0x16c43f348998f32 0x22762da87749137) (w 0x167c2ca489f8f96 0x228e27085269143 0x195a452c4b90bbd 0x22a633a88a78d8a)))) (q (q (q (w 0x1352334c6bd0cd1 0x143c434834b07ea 0x22ae2df85c30b52 0x1f42456c59f0b75) (w 0xea41a548af8a0a 0x22ce1c7846c9163 0x22d60ef856709f9 0x1c8a45bc1df04c1)) (q (w 0x1e4245cc3030602 0x1d9a45dc7210602 0xb7245ec70b061a 0x1c9c008487b90f6) (w 0x10c40a780ea917f 0x1cd400848c1819a 0x230e15b80ea8e6b 0xb32462c21904b9))) (q (q (w 0x3c607888c7853a 0x23261b683730b01 0x1f5a465c5ef0d41 0x233638d87e9090e) (w 0xa1a362c6c50d19 0xd541e748cf846e 0xc1c10382e686ab 0x2346133832e879f)) (q (w 0x234e0268053016d 0x14642b788130d19 0x11d41d483988d1b 0x1b1435c48d588de) (w 0x236635a85e091af 0x3aa46dc1330e61 0x203c19640eb885a 0x178400148dd84a2)))))) (q (q (q (q (q (w 0x1aec34f45e18bc6 0x237e2cd85c88bc7 0x1882470c2370449 0xb9a319c6330d7a) (w 0x4e423748339066 0x205617d881491c7 0x18e21f6c3ed0695 0x18c435c45f38be6)) (q (w 0x239604c81788c73 0x239e02b80590a59 0x23a602980550a59 0x195a475c3010f2d) (w 0x17bc32046579026 0x14e42e945ef8d42 0x125e24b849a8d43 0x18d424dc6a30d21))) (q (q (w 0x8e411f825c9027 0x23be0f9825c91db 0x146a478c28f05c9 0x204c17348f3840e) (w 0x1af434748138a36 0x1af640b82508d1f 0x198632486b50cc1 0xdfc32486b50ca1)) (q (w 0xfbc26a46518686 0x205e2d485d687df 0xdae1b5836903fd 0x23d63b182670dc1) (w 0x23d247bc24d04d2 0x14c42e648f58ffa 0x23ee298857091f3 0x1c4247ec4910695)))) (q (q (q (w 0x10a41a548ff860e 0x26c2b483cc9203 0x1e5c04c88929207 0x24160e382869127) (w 0xc72483c42b0695 0x65c26c4909847e 0x2436226834a9217 0x1e02487c28905a1)) (q (w 0x123c47e4911840e 0xa140e1828291fb 0xa162cd85ba8507 0x170a489c5010b85) (w 0x874130491583f6 0x21b61f5886c922f 0x42313c6b30c4d 0x236432446b38dd6))) (q (q (w 0x42375c3430006 0xfec1a541bd837a 0x2366042817687f7 0x135a48cc29f05a1) (w 0x16f248dc4db075e 0xa7c17c491d8a02 0x24862af87ce923f 0x248e26c836d09ad)) (q (w 0x174a492c2fb0bb1 0x45c38b49278856 0xb5c37649298f92 0x6740bb492b8e9e) (w 0xec1a5492d810a 0x24be1b383568077 0x1342498c85f0999 0x19f4352493387c6))))) (q (q (q (q (w 0x24de14f82cc926b 0x11bc49cc42f0b25 0x66c441493b882a 0x124c2eb493d8976) (w 0x228e2af88a2927f 0xb324a0c29f0b31 0xd9427e4295852a 0x13842c9494386de)) (q (w 0x251e12385d2928b 0x11bc23680590731 0x2526186832a8733 0xbd24a5c3b50aa5) (w 0x14c428b494d8272 0x25462828580929f 0x102c37549538bba 0x11241a54955881e))) (q (q (w 0x111c4864957889e 0xfee1fa83fa921b 0x16042bd82431295 0x1a44351866c9297) (w 0x1a461bd851d08ba 0x75c008820f0391 0x15241a5495983c2 0xfa4adc8c90afa)) (q (w 0x257606080bd0032 0x9824afc47d08c1 0x218c26648ef91de 0x24d433d496188be) (w 0x24d614f85948cf7 0x5c24b1c12502ed 0xefa4b2c0850332 0x25a626889679152)))) (q (q (q (w 0x247a4b5c1890ea5 0x142427b496d843e 0x764167496f83b6 0x25ce2c782ca92e3) (w 0x1d424bac85b0b99 0x208a4bbc7530606 0x121c3854979843e 0xa94005822092f7)) (q (w 0x25fe18382e492fb 0x26062b6867b0995 0x164a4c1c17d09b1 0x261e27089858b42) (w 0x14044c4c43d0b85 0x98c05e86cc9317 0x28603b80a102fa 0x25f24c6c3d90ae1))) (q (q (w 0x13dc01481db12f2 0xae40e4850d09ea 0x157c2c985990a5a 0xd2c1d5854309c2) (w 0x19224bcc727130e 0x19261a186810d6a 0xb42340c0d70599 0x170a4bec4ff004e)) (q (w 0x150c0e4498f8a1a 0x16fc21385a30696 0x8842964991931e 0x10641d585430016) (w 0x157c2ef49938696 0x264c06b8936932b 0x264e2af84e10832 0x1d3c4c984231321))))))) (q (q (q (q (q (q (w 0x13da4c8c7590b6a 0x16524c9c50d03b6 0x7244cbc5a3052e 0x16d42a1874f1326) (w 0x1c9c20a87590696 0x26662af84e112f2 0x26424cdc4230b7d 0x25e639389791332)) (q (w 0x26462ca80dd0831 0x26662b685e30b8d 0x267627b802906ad 0x14142dd499f89ea) (w 0x268e2cf85d29343 0x269610083770a51 0x129c4d3c8bd0ea5 0x65c4d349a989aa))) (q (q (w 0x269e4d483af09ae 0x26a61c3849108d9 0xf7426c81a30d99 0xa5c2cb49ab87a6) (w 0x193c1a149ad8b46 0x26be1fc857e8c9f 0xd0a4d8c8a9099d 0x19f433746618cc2)) (q (w 0x19f609e84748cdf 0xe5a333c8030ccd 0x200e293852500b6 0x16944d9c4a10ba5) (w 0x11f42e98766936b 0x10a426d49b788ee 0x21a42e949b989b2 0xbac11c82209377)))) (q (q (q (w 0xfbe25c83ee937b 0x12ec26a85b9133d 0xd2c1d48383074e 0x157c2928593130a) (w 0x172a4dfc97909c2 0x1d4c18182e30c72 0x14340e482150ea2 0xa242cd82010e4e)) (q (w 0x1d9c23e899f0572 0x16c4de85930bb2 0x1d7439388a30b32 0x1d6c1c183a9137e) (w 0x14944c3834b070e 0x1c9e2af897909c2 0x5e24c3c5050af5 0x17740ba89bd80a2))) (q (q (w 0x270616b832e937f 0x230a415c1f51055 0x6d415448c3819e 0x7960d881e48553) (w 0xa9a271c1b709c5 0x6cc11042a7836a 0x8960d982248443 0xa92111c1b30445)) (q (w 0x130448142a5836a 0x23860d988e09207 0xe02104c1ab0411 0xccc1bf43818666) (w 0x82e0d5820a86ff 0x1672281c4e70a05 0x6b414844eb89d6 0x104e19a84128523))))) (q (q (q (q (w 0x137a0e8c1a903a1 0x12f445941af835e 0x167625d892c89bf 0x25c2459c093122d) (w 0x1574417491781ee 0x6b60d68628905f 0x2552314c1b312b1 0x17a4001492d866a)) (q (w 0x17ae2f580028bd3 0xa2f2c5e50005 0x18240dd40038bce 0x182630581ba8bcf) (w 0x6ea305c60d0375 0x18440dd460d8c1e 0xd0e32583428377 0x16da307c6af0b6d))) (q (q (w 0x1a8c2fe45b78d62 0x180632386008bfb 0x1852303c6470c0d 0x1ad430d46118d6a) (w 0x186e35b86528c2b 0x18222f2c6b70bc9 0x1adc1a146098d6e 0xe35680028687)) (q (w 0x1832305c6ad0c15 0x19cc2fb460d8d36 0x17ee33985fa8bef 0x193a2f4c6730bd1) (w 0x18ec31646478ce6 0x17ae31d85ea8c5b 0x420d8c1b10021 0x6dc00841c18382)))) (q (q (q (w 0x6ce0d98010836f 0x420dac1b50021 0x1ccc00841bf837e 0x192e39f80108c77) (w 0x42327c7490021 0x1c2400846538e8a 0x1a6e3a080108ce7 0x722008c6cb0021)) (q (w 0x340e440098012 0x3e00781c8801b 0x6be2728337035d 0x7920e4c5631165) (w 0xd5c27f81f7059a 0x106400380d701ba 0x12dc4cf83970692 0x149402d89950972))) (q (q (w 0x1c9c27088a30abe 0x19a432c44e592f2 0x1ab608b897e8d47 0x1abe00680090369) (w 0x3f21aec35d1019 0x8e419246b1803e 0xbd411c82228d6b 0x2c06d86b785f2)) (q (w 0xcb42f785708d97 0x1ff4399c3030e13 0x72c167473f8ea6 0x1d161c484708e83) (w 0x16623a4c4251271 0x177a406c595084e 0x90c2a948b38ab2 0x154249cc57b0b02)))))) (q (q (q (q (q (w 0x26cc4aac5d7048e 0x25c62b285de92b3 0xbd24bfc8d7129d 0x22f419649b38246) (w 0x173443284609387 0x27161838487022e 0x5624e3c5a11341 0x272609081770092)) (q (w 0x272e07d80f9036d 0x24341a585a10b7d 0xf744658570939b 0x173436687fd0d7e) (w 0x246c2e289a7033a 0x246c0cb897b134f 0x11dc29889a692f7 0x269c4598762934f))) (q (q (w 0x1d8c298897a934f 0x27344d384d507ea 0xcb24bdc4e50ec2 0x25c43ab497592ea) (w 0x25ee25d897b134f 0x3a24e7c5050b85 0x5640ae80cb0576 0x17ac34249d182ea)) (q (w 0x68c26c4685835e 0x88a4e9c4a707ee 0x80448f49d580a6 0x118428d892b022a) (w 0x201443086c51292 0x6042e686c30d72 0x11443768753061a 0x14c44e28751090e)))) (q (q (q (w 0xf74384492b8ec2 0x1b343fe830d1293 0x275e0be819d0ea6 0x13943b1892b12f5) (w 0x24ae272876106f6 0x1d4c3fe818b0e65 0x1bb44e881230ea2 0x1b340cb876308a2)) (q (w 0x65c4e984d90766 0x24ac38584a71356 0x14c44bd89cd0692 0x269c27287610ec6) (w 0x24ae0f581ac8e67 0x1cce45984bb0e65 0x340078009117d 0x26ae204859692f7))) (q (q (w 0x1d5a399c4bb0e65 0x177c2b8856507ba 0x1ff419686411196 0x5f43a9819d0d9a) (w 0xec417d876309b2 0x268c2eb852f0a8a 0x1ccc3b384a50b3e 0xb32399c4bb139a)) (q (w 0x276e15089d981f2 0x27762de84ef0595 0x25d24a5c5051295 0x15ec2c0852f04c6) (w 0x49445e49758a0a 0x270a45ec18b065a 0x114448d817d0342 0x1a9c40288bd0dda))))) (q (q (q (q (w 0x1d8c47a85310ae2 0xe9c1fa86cd08e2 0x12dc3b083d307ee 0x1d5a366c7670922) (w 0x1c2c2ef89d70aca 0x1d843b18531032e 0x12dc24884d90ece 0x12dc3a986cd1166)) (q (w 0x22f60f182ce8d9b 0x1d3c09b8163117e 0x11c426c84170b6a 0x268c1d583b108da) (w 0x12dc24887590d9a 0x273427287330eb6 0x1b3622389c689cb 0x1172399c6bb0b95))) (q (q (w 0x19bc35249c38d46 0x1d942d88758939b 0x15b432b83be93af 0xc3442e85ca93bf) (w 0x278611e855490bb 0x14bc2b649e38a5a 0x840d849e58ba6 0x27a6044817893cf)) (q (w 0x177a4f5c5310ad9 0x25542e945618ac2 0x1916322832e92ab 0x5624f6c2bd0bb1) (w 0x104a4f7c175020e 0x12b41a544138cc2 0x27c62ec86618956 0x1024292837708b9)))) (q (q (q (w 0x27ce39384e10abe 0x249a4fac2011145 0x63c19549278852 0x27e629885c693ef) (w 0x15ea4fdc2b905e9 0x15f24fec36906ca 0x201a4ffc57f06de 0x31c34248078abe)) (q (w 0x117428b8043002e 0x1b141df83c108c2 0x132c33a88a710c2 0x1384292401786f6) (w 0xefa500c55f0d0b 0x1c9a1cfc3a1073e 0x14921d0c34b082a 0x20d2501c53b070e))) (q (q (w 0x17b434548358aae 0xe861c383a08d17 0x172c502c83f0999 0x8f41a28554940f) (w 0x1384342852d12f2 0xda427b4a098abe 0xea4401436989fe 0xa9a505c4e10d0a)) (q (w 0xdcc41a4a0d856a 0x4ac17b4a0f86da 0x36c20d4a11843e 0x3641664a1388e2) (w 0x285e1fd84d8942b 0x1552365c0dd0d95 0x28662968525042a 0xd142ac85071271)))))))) (q (q (q (q (q (q (q (w 0x287614f82ca9437 0x126624e84990695 0x149429683b513c1 0x172c2cd85bc893b) (w 0xf4c26786770d76 0x15c24bac50512ea 0x1cfa4f0c3c10cae 0x20fc2e6473f832a)) (q (w 0x20fe2468307099e 0x13dc27a802903c9 0x288607d88bc943f 0x16fa4a5c5591295) (w 0x143c1a54a23887a 0x289e28584f4944b 0x10fe244843f0995 0x28a627a8367133d))) (q (q (w 0x28ae229844b0695 0x200621483af1001 0x15ea516c50f0b85 0x284c2364a2f8a76) (w 0x28c6181832a9427 0x28a2519c3030659 0x28de2ac8a358a0a 0x279628085b913c9)) (q (w 0x175a51cc5ab0b79 0x13d251dc5ab0622 0xa4c17a4a3d8a02 0xaf42d74a3f861e) (w 0x150418d85d89483 0x291628885c29487 0x25ea523c5f108bd 0x1762524c3190636)))) (q (q (q (w 0x13bc1674a4b8a96 0x1c2c52485d6949b 0x24ba527c47708fe 0x4540b84a51804e) (w 0x28be1fd8a2e94a7 0x19a41ec86770995 0x25e428289f30ec6 0xdcc21e847d14ab)) (q (w 0x1d6c1c38a0094af 0x25e4211834b14ae 0x28a2393c3730e4e 0x1c9c52bc4e10abe) (w 0x133a393c9d7077a 0x19dc1e085730142 0xeb41d3865b1196 0xddc401866d0cd2))) (q (q (w 0x28244bc89f307b2 0x157c282850b0ec6 0x11f422b83bd09c2 0x16fa050c5010ece) (w 0x2844eb49f38b46 0xa7c10a82f28143 0x1c9c05085c294b3 0xe8450440a18ece)) (q (w 0x16621d0c5050a16 0xe842e14a09882e 0x1d9c39380a10eb6 0x2952050c9d70eba) (w 0x10f41b98979136e 0xe862cf83bd14ae 0x142c4bc8a0b1345 0x115c1d085bb0abe))))) (q (q (q (q (w 0xe862cf875d077a 0x1c9e4bc84971345 0x25e61b38373100d 0x1c9c4bc850b0b75) (w 0x2842cf83a10eb6 0x14c44c040a193ae 0x14143b143a187b2 0x10f43b085010742)) (q (w 0x14c400b472788fa 0x25d200bc47d07b2 0xdb450d49b78606 0x163c16680f508aa) (w 0x16d43a785bd0b42 0x5c3b185591452 0x1c942c28761087a 0x1d644eb87270eaa))) (q (q (w 0xef43ae80a10ece 0x1c9e21c845c802f 0x19d445388610ffe 0x293c505c3d90996) (w 0x16f4282850d0ec6 0x10f400b859f0eb2 0x1d841bd875d13ae 0x10dc4ef40178142)) (q (w 0x1d8c1ec85311416 0x11f41bd85010a0a 0x10d44e187fe9417 0x1d6450585c29387) (w 0x5c44287610ece 0x5e050875d13ae 0x1a2427583410a05 0x8b430686090d52)))) (q (q (q (w 0x171c2e681ed0566 0x19dc46586bb0ae2 0x14c41d084cb0cf2 0x11b20f6c58507b2) (w 0x7b2116c3b50756 0x12fc45941ed887a 0x1d7c0f687630567 0x1d6c3b389d70e4a)) (q (w 0x1d740508761002e 0xf64297898083db 0x141424b87631346 0x16f421e850106e6) (w 0x1d6c3ae81ed0b3e 0x6ba0f6c9d7002e 0x277c4a7834f0c92 0x12fc23843418a62))) (q (q (w 0xddc306c1250b8f 0x15b434e86c50682 0x16143aa875f0a02 0x1c2c3ac848b0912) (w 0x1d6c0f68477091a 0x1d741ec89d7002e 0x192605087610a62 0x22fc07bc0f71179)) (q (w 0xd14096812908aa 0x12fc2d0839908de 0x1d3c1de86a98b7a 0x123438587590b6a) (w 0x5c3ad81ed08ee 0x19243ae89d70142 0x5640be873e8e4b 0x247c229875101d2)))))) (q (q (q (q (q (w 0x11c41c4805b0696 0x25ec45f812d00d6 0x177416581db03c6 0x168c2c685911452) (w 0x1c9421184170b7a 0x1d642da874f077a 0x7b423b848d0e16 0xf644eb80170eb6)) (q (w 0x2843b085310eba 0x213c34946498c92 0x16d4354874e8e4b 0x1d6432487630a0a) (w 0x7b423b848d0e16 0x1d7405080170eb6 0x1aa63b383bd13ae 0x28a4354858d0b79))) (q (q (w 0x19243b185050ab2 0x19264eb83bd0ece 0x1a944b5884f09a1 0x29241ec89e50e16) (w 0x10f4282850d0ec6 0x19242cf85d70b7a 0x275c3ae81ed08ee 0x19261d7834a83db)) (q (w 0x14044cc859b0b7d 0x14143b1853107b2 0x9c2c784fe8d53 0x78c2df82cf0596) (w 0x17740968129117e 0xddc23b846d08e6 0x1234245870b0682 0x16143aa875f0d52)))) (q (q (q (w 0x10fc34e86c513ae 0x14c42b686a5109e 0x14143b183d90a02 0x4b609789768253) (w 0x57407481030599 0x172417d812d02be 0x1cc2df859b0b22 0x25ec23b848d0e16)) (q (w 0x1aec28689f30d52 0x10541a584170d3e 0x1404298856d0a16 0x4a4282876307b2) (w 0xa7c17a410393ae 0x1d3c08185c28253 0x1d843b387590b6a 0x5c3ad81ed110a))) (q (q (w 0x5e3ae89d70142 0x165a050c3d913d5 0x2da081c5a30536 0x151c2ea412d80da) (w 0x7b64c88592825f 0x275c00b850b09c9 0x10fe32f83c28683 0x139422683410b85)) (q (w 0x5da00bc9d7002e 0xd2a1a0c08f032a 0x151451544738a76 0x164611e822089cb) (w 0x15c2354c2bd05e9 0x14c1e6470b8cf6 0x1d461a384b08e7f 0x269a0d6c2ab0359))))) (q (q (q (q (w 0xea448042ab802e 0xd2c1c183e88eb7 0x1d7e1d5857a87d3 0xd2a1f3c3e707d9) (w 0xfb629c8a0f124e 0xa923b0c5050b79 0x1d7c49c4763856a 0x1d9e15182f88ebf)) (q (w 0xaaa45ec43d139d 0x5e00b87570982 0xaae2b6867b09a1 0x1d5e2b28353144d) (w 0x15ca45fc50d0b79 0xf8c49989018cf6 0x25ae07c81749273 0x16fa2f8c5f105cd))) (q (q (w 0x10bc1a549778b56 0x174c40085ba92f7 0x264622688689303 0x24324d3c4db09b2) (w 0x10ac2d743e587ca 0x24ca4f2c5bd13bf 0x281a385c3e30e16 0x13424f5c48d030e)) (q (w 0x3d40bc4a0b9202 0x289e1d68074941f 0x15ca524c11708bd 0x5f40bb4a4f8a02) (w 0x295e10c82f694ab 0x134252dc11f10e1 0x197c33f83c3086e 0xc34246893094bb)))) (q (q (q (w 0x29861ee857094bf 0x214e23e88531465 0x296a531c4e10a59 0x62c3b54a5b8242) (w 0x1c340c2876a94cb 0x29a610f82f894cf 0x23ea535c5b10ef9 0x20cc5194a6d8bde)) (q (w 0x128c1a54a6f8606 0xad417c4a71894e 0x3c006887094e7 0x29de23f896094eb) (w 0x28f253ac00914e9 0x63c3b54a3d89ba 0x10ac211859294f3 0x22e045825e94f7))) (q (q (w 0x214a53ec21b05ed 0x29ea53fc19104ce 0x15e412f4a8189c2 0x9cc12e457989de) (w 0x2a1621184189507 0x1daa543c2b50bad 0x23841304a898322 0x28bc48648e184be)) (q (w 0x75c27b4a2f888e 0x2a360cb81769517 0x1172547c4bb0246 0x2a4e2668a9190c6) (w 0x2a5609a813110e1 0x14b429383ab072d 0x22a645483c0952f 0x58254cc2a305e9))))))) (q (q (q (q (q (q (w 0x257254dc15d019a 0x257606081fd06ea 0x1a1634284e113c5 0x16524f1c3730695) (w 0x96a54ec29b0b46 0x3641794a9f83ae 0x18e447c4aa185ee 0x11ba1e7c307079e)) (q (w 0x72c129446f892e 0x6d2551c8730c73 0x942552c0d5003e 0x189c1294aa790e6) (w 0x23ec10386bc8c4f 0x2aa61d384048d7b 0xc92419c8330659 0x6d2555c23f056a))) (q (q (w 0x10943244aad81aa 0xa92324c47508e2 0x2abe2cc85930572 0x28ca558c05711c1) (w 0xb3a536c26f14da 0x6c41304ab383be 0x8f42be4ab58366 0x13fc0fb81e4956f)) (q (w 0x63c37d41e589ea 0x2aee26e851c9573 0xb8a1aac56506a9 0x16442924abd8c66) (w 0xdcc27e45918a5a 0x2aee3628aba957f 0xf441e683650c91 0x2b061da84b08c93)))) (q (q (q (w 0x2702561c873049d 0x203c1274ac584d2 0x17462e88a40958f 0x2906010802309fd) (w 0xd2a564c2fb11b9 0x3e44224acb9192 0x10942384acd81f6 0x3f233ec67d0836)) (q (w 0x5ea567c0050016 0x3ec5564ad1959a 0x11ba569c2cf0596 0x13da237c34b082a) (w 0x72c1274ad58a0a 0xa2c18282e295af 0x33606681748517 0x2afa182c75b09b1))) (q (q (w 0x11ca1a9c56506a6 0x1d6e2bf84739192 0x243256cc24b0019 0x15ea56dc3cd070a) (w 0x278c2de450f8a1e 0x14ac17582a48af7 0x174c2ea83a9056a 0x164c06e857b0a7e)) (q (w 0x16fc53d859f0b2a 0xeac296452b8b3e 0x16d436749e38a4e 0x2b7e1ee857295bb) (w 0x1342155c3d90555 0x792454c3d91152 0x2b861108005125e 0x2b8e33c88cb0add))))) (q (q (q (q (w 0x1332572c5b50f95 0x1c545718ae7891a 0x22ba571c2ab0f8e 0x14045728ae30b6a) (w 0x2b96155877495c7 0x5f4571876f0ef6 0x98c013801d0216 0x29040f0825f09fe)) (q (w 0x57c570821d036a 0x1abc15a829b056e 0xd14280850d08aa 0x28a429783b90a86) (w 0x12f450086850a5a 0x11a42358465096e 0x14ac4ca855f03da 0x10f42ca859301ba))) (q (q (w 0x280c2bd401d94f6 0x29ec00e855703da 0x155c29e8526803b 0x7600e85be88d7) (w 0x1e5a2a1c3d90781 0x15b42b783d904d2 0x34004864e8af7 0x280e09c82f88b2b)) (q (w 0x2b86079809702f1 0x96a351c6a30781 0x3400481b30362 0x96c02889e695c7) (w 0x130447249e784ba 0x2ba609a82f691cb 0x2a844f34aeb8426 0x2b8e0078ae293cf)))) (q (q (q (w 0x279e10689e705ed 0x1cc232bc6570781 0x2bb6004800d001e 0x96a577c0970e61) (w 0xec42a94af18aba 0x2bd62be858115e7 0x2bde04980970381 0x6ca577c09315dd)) (q (w 0x157412f820f012e 0x1cc2578c27315e2 0xbd257cc131026a 0xd5a57dc2f90472) (w 0x138427f4afd86d2 0x2c0627084f695ff 0x982581c19913d1 0x109420c4ab19562))) (q (q (w 0x2c162eb8597084b 0x2382583c0d905a1 0xbda584c2610422 0x138a585c20d11da) (w 0x2c3627e84fb0abe 0x2c3e1ed83e30f85 0x2c4623e847f0e45 0x1e2c09a81310e79)) (q (w 0x12ec0cd81789627 0x2c5e1fd8580962b 0x15f258cc5591191 0xdec1df4b1b8a72) (w 0x2c7e1bd83c0963b 0x129c26c83b302c1 0x23404980109643 0x158c54b4011812e)))))) (q (q (q (q (q (w 0x2c9609c82f69647 0x1f7a593c55f09f9 0x2ca65888719091a 0x4d40bb805305ed) (w 0x135c48d84b29657 0x5dc55282f4965b 0x2cbe2cf85d4954b 0x42a552cb2b1549)) (q (w 0x3cc01a811101d6 0x3ae1da8550806b 0x154609880ef02e1 0x1932591c21b1645) (w 0x166c4d5464d8ac6 0xd141a384b29657 0x233659488cc8967 0x165a259c4b31245))) (q (q (w 0x175a594ca9901b6 0x22a075c5d501d6 0xff41a54b3183aa 0x15dc2014b3387ee) (w 0x97a2bbc3b106de 0x2ab42ee801f004a 0x12c259ac2cf0596 0xebc43484b1892e)) (q (w 0x11aa59bc42f0cc2 0x24342df446b8422 0x2cee1a484049673 0x177411e824304b5) (w 0x2cfe1ec84ce967b 0x2d0612f80530449 0x286a5a1c0390219 0x1a8250dc34707f6)))) (q (q (q (w 0x1762350c53913da 0x15f24f6c5d5166e 0x291a59bc5050ab2 0x15644c34a47822e) (w 0x16ac18885d4930f 0x2d1e2ac8580968b 0x11825a4c3fb09a9 0xffc1a54b4b86f6)) (q (w 0x2d3e18c85d6969b 0x18ac0e881b90521 0x5406285e90c32 0x93c12882e305ce) (w 0xca431e88090c62 0x10c17341b9840e 0x18ae404863104a2 0x81c19481b90c7a))) (q (q (w 0x18ae103862a8373 0x13da5a8c2070a31 0x142c2e14b538a1a 0x2d5e23b85d896ab) (w 0xc8a5acc55b0b01 0x176a190c321038e 0x25aa191c6610636 0x25ea583c0f9160e)) (q (w 0x136c48d84d706de 0xd24203497b8976 0xdec3f94b5b868e 0x1bdc22187b896bb) (w 0x2d8615c82ca96bf 0x2d8e3f184430e01 0x2d9638284430fcd 0xaa25b3c05304b5))))) (q (q (q (q (w 0x2da616782cb01aa 0x97a416c21d1059 0x255c30f4b6796ce 0x10ac239461f868a) (w 0x11ce2e18af50b7a 0x2dae0fd81f704bd 0x231a5b6c51115e9 0x24c46248c781f2)) (q (w 0x2dbe0eb8ae2918b 0xbd417b82191559 0xd0c00081d096e3 0x140c34386890c22) (w 0x1dba000c4e703d2 0xd2a1a1c77b07b2 0x125441b46878b5a 0x20de07181128d13))) (q (q (w 0x241a5b9c3d909a1 0x20044f685d70762 0x62442a4b7586da 0x28ac41b48558602) (w 0x3bc079887096ef 0x1bc18e85d896f3 0xd2422a431d8772 0x17425bec34516f7)) (q (w 0x13c51345d1885e 0x22562b18894944f 0xd025bcc0f516f1 0x12fc4b143418982) (w 0x1abe00786ae92c7 0x2c0a54fc567153d 0x155c58d4b0381e6 0x20b62b1882c9637)))) (q (q (q (w 0x28ba209c3350825 0x15642bc4a2f8aae 0x297e0c48a5e8af3 0x2db201ac1c50069) (w 0x12f43244b6d8386 0x1c6038831c8c93 0x26a218ec55912e9 0xa8c5944975896e)) (q (w 0x1a162af86849353 0x2c1201ac0070069 0xedc0384b05897e 0x2ca62b388b680e3) (w 0x267640384e11339 0x13325bfc3b10809 0xf6c3724b81909e 0xdec4e24b838f8e))) (q (q (w 0xa5607c8294938b 0x10121d3c3a7072d 0x20fc3ea4b8596f6 0xb325c3c7170f96) (w 0x1aec47c4b89856a 0x25aa5c6c6771717 0xa841684b8f823e 0x2e4657782d181f2)) (q (w 0x1c425c9c92708a9 0xa540074b958306 0x3e450a896a852b 0x2e660908176972f) (w 0x7b25cdc4bf0bbd 0x125c3a24b9d8e92 0x3d40ba446f88de 0x149402d82208e8b))))))))) (q (q (q (q (q (q (q (q (w 0x8dc1104b9f8a4e 0x8864518a0100b6 0x140a5d0c07b0149 0x7740d845038d16) (w 0x3ec55a468b95a6 0xaf42de4ba381f2 0x1b741ee87bc974b 0x20960468824974f)) (q (w 0x2ea62de82b90599 0xa5c5d5c1df0595 0x149c4f18554975b 0x2ec60078ab4975f) (w 0x285257ecafd09fd 0x2e8c44b8bb381f2 0x1f2a44bc09b0d16 0xdec2314ba38b62))) (q (q (w 0x2ede1bd851c976b 0x11c21bac375007d 0x34c17a4bb9896e 0x2ef628f857c9777) (w 0x28725dfc5470bb1 0x3c0db4bc183b6 0x1aba5e1c009001a 0x3c0d84bc58526)) (q (w 0x109e21385ae978f 0x2f2637183dd0f89 0x1de25e5c37708c1 0x2f362978531112a) (w 0x23ea5c6cb8d167d 0x9722f1c8f90bc6 0x2f462ae8bcf84f2 0xbe417b83131789)))) (q (q (q (w 0xc3c14982f097a7 0x2f562af852885e3 0xb325ebc29f05e5 0x2f6614f8a1d004a) (w 0x940ec8bc50599 0x76644a84e2804b 0x2f6e2d484290b7d 0x2f76010801f059d)) (q (w 0x2f7e1b7836d0b85 0x2f8614f82930b5d 0xb325f1c1dd04c1 0x14bc2b74be581a6) (w 0x2ebc121852697cf 0xb3c0ed8bc4975f 0x76c57e4be9859a 0x117c59585ca97d7))) (q (q (w 0x22962b288a49657 0x24d25f6c31105e9 0x19741e246a98d52 0x2fbe2988700926b) (w 0x2fc607c80fb0d65 0x24006800f0d65 0x251e4a385d697e7 0x3c00680090d35)) (q (w 0x2fde0e982ce97eb 0xca2550c20d1541 0x6ca407c251101e 0x1cd25fcc00f0012) (w 0x2fee007800d0012 0x15f42c085450809 0x2ff62828a1e880b 0x204a5ffc59f0b79))))) (q (q (q (q (w 0xdec3eb4813840e 0x134c2e94c018f7a 0x16a41fd44d38b76 0x1f12269c58309a6) (w 0x81c3bc4c0380fa 0x2439e4c058ed2 0x1dba603c00d001e 0x165258fc779163e)) (q (w 0x21641e04595801e 0xddc28d485984a2 0x302e2ac84f69813 0x5d25acc3f316b1) (w 0x9a41964c0d803e 0xb940238208981f 0x1bc257404785c6 0x1aaa104c15b02ae))) (q (q (w 0xabc14884eb0c5a 0x16cc2da87d28523 0x16fc4bd85c2855f 0x18b60cd84eb88a2) (w 0xf2355c59b1445 0x2b62055c3710156 0x1e8a511c0530092 0x255a47bc8f70ffa)) (q (w 0x165a56cc717094e 0x231c3454c11853e 0x2d9c56948c5918a 0x159c2918222918f) (w 0x2f3e0468bce8a47 0x1182609c19b1079 0x90c05e45f18be2 0x11dc0ae42498492)))) (q (q (q (w 0x7560ea825e982b 0x2b8460bc1211089 0x306e60b81769833 0x150a552caa502e9) (w 0x1141054c1d914e 0x28cc26388f8808b 0x23ec35c863d0606 0x9d439c44c78d3a)) (q (w 0x1141294c1f84e2 0x2af41274045849e 0x30860f88502957b 0x93c128801503a1) (w 0xa6614c82f49847 0xf842b6836109a1 0x12241ec86508adb 0x23ec2b6847d0916))) (q (q (w 0x1aec465884f11f2 0xcb431f86410c86 0x49c42244898a62 0x161c06384128917) (w 0x257c22e85cb083a 0x1ee41c687c908fa 0xddc3e683e107b2 0x18fc35d863d10c2)) (q (w 0xf860338156871b 0x308a209c11f1101 0xaba20ec5e70c22 0x2340bb458789c2) (w 0x194629789f48c23 0x9721d2c3a50a6d 0x11f42674537843a 0x30965208afc93eb)))))) (q (q (q (q (q (w 0x2362613cb031089 0x161c3e74c298242 0x2d4e0eb8b529857 0x1ce4616c56309c2) (w 0x2cdc11e8af4985f 0x1ce257ac7d1115e 0x13da618c27704e6 0x159c4578af504aa)) (q (w 0x12e41f884da9867 0x11e30e8046986b 0x2cca30ec2af0ee1 0x30de26d84d70946) (w 0x1f4261cc9d312ae 0x2e2e18e863f1716 0x2a3608a8a8d1251 0x45449481931085))) (q (q (w 0xddc1e989029087 0x19bc427895f099e 0x11f442182e50c6e 0x1f4231bc4c10f92) (w 0x9bc56f4843863a 0x1be4209871692bf 0x1b64422818b030a 0x5f404680970126)) (q (w 0x213c59f88428827 0x5c261dc32b0c86 0x106261ec0ef023e 0x1f4261fc599101a) (w 0x14744a7820117a2 0x98c57a825c9883 0x201435c882711f2 0xdec62086950d8a)))) (q (q (q (w 0x30fc26e84e10f9e 0x1b6438b808d187a 0x63c0c881890df2 0xc0c2e28c3b02fa) (w 0x1f2c23e84c10f72 0x2e6c3e488770976 0x23e40234af58ace 0xb0c2f986bb0c16)) (q (w 0x214c33f867704da 0xc743e883d9167e 0x11f418187370f9a 0x2f3a023c2d305aa) (w 0x131c17187d10402 0xb0c34a86c50be6 0x13843e7837b1882 0x23461e8c3f09ba))) (q (q (w 0x62419386d90e2e 0x1be4023817d0322 0x1ee43e58af505ae 0x2e6c26084bb0f92) (w 0x9343b8856710ee 0xabc3c387990606 0x1aac2e543278ee2 0x11f447c8842898f)) (q (w 0x1be460c87169087 0x5dc069818b030a 0x2bd6209817d02f2 0xfea31bc6370f71) (w 0x19a45954c198d9a 0xf8c4fa4b2b8d76 0x310625d87ca93eb 0x13d2621cb3309b5))))) (q (q (q (q (w 0x29b43e74c458b1e 0x15a42b187d1161e 0x271c1a54c478aba 0x254c1fc83ff1456) (w 0x11e0238c3a9893 0x5d40bb80931559 0x11c3b84c3b95c2 0x18dc023c47d0606)) (q (w 0x9342b38b9b0f92 0x18de3cc83030512 0x1ee43e784c10ac1 0x2e6c3e480471086) (w 0x27dc31f86bb0ace 0x1dc431b86f905ae 0x11e3cc8303049a 0x11c3e584bb10ed))) (q (q (w 0x2ab2023c787064e 0x30ec57081790242 0x2abc1d08c2a8ac3 0x10f45428501115e) (w 0x13043dc85bf0b7a 0xa9423e82b90ac2 0x2344b18c3d0f92 0x64438b86f90db2)) (q (w 0xc9c3b88189031e 0xe86023817d0f32 0x1f3c2b185870a59 0x1f243e8848711f2) (w 0x15c02c813717a2 0x2b842b08aad0e2e 0xb9431886b902f2 0xa2425d8177022a)))) (q (q (q (w 0x1c5c4e98b3880b3 0xae402c86f90302 0x5dc36c80d9054a 0x1f2c25d841315ea) (w 0x1dc4023817d0742 0x1e1c3cc8303064e 0x1f3a023c771055e 0xc6c39c40599146)) (q (w 0x14bc5ab42a58632 0x232c4278571099e 0x268a193c6410c86 0x167c2eb43a18a5e) (w 0x15864d187d48827 0x2ffa31bcc490bbd 0x167c4d548438a0a 0x2d5e2868bfe955b))) (q (q (w 0x92a5e8c47f1491 0x16ac39c4c2b80be 0x175c5ab82a49877 0x11c3ea861d0b3e) (w 0x221e44386f88c3b 0x5d40bb80ef108d 0x6446208af4908f 0x30f45708c1a95eb)) (q (w 0x310607681709837 0x211c049811f1089 0x211e0c98ae11836 0x21520b0c42d02c1) (w 0x11245994c1b88fe 0xaba625c4d709b2 0x11c3ea87711086 0xcac16182e4989b))))))) (q (q (q (q (q (q (w 0x2cfc33f88050be6 0x313c62687d0989f 0x24a43e5847f0312 0x12fc25d87b90f92) (w 0x1c5c18088770982 0x1e643b887870c3a 0xabc2858bfe8c3b 0xa245564c4d8cc2)) (q (w 0x23c41728bd10fa6 0xd72478c63110c2 0xb4c21083a3045e 0x51c26784cd05aa) (w 0x19d4195832d028a 0x624478863d0c0a 0x313438b89290602 0x12fc25d87c90f96))) (q (q (w 0x1e6430e847710ee 0x1e1c39b87cd0f56 0x11e02387d50ee2 0xb8a117c3d90f71) (w 0x256a163c24f058e 0x156423985c30856 0x1f444578b370ec2 0x7429788de86bb)) (q (w 0x47c60b43a39146 0x1be436c83411606 0x6240c781910e2e 0x9a43e844218982) (w 0x14ec1fc89868c0b 0x1f4445785c31456 0xb1c32885c88c3b 0x18fc40486310d76)))) (q (q (q (w 0xfa2328c3030c7a 0x157c260808f0eae 0x80c1b0850287d3 0x213c12785730996) (w 0x1afc36088731196 0x80e18185cb0d86 0x28ac360cb550695 0x49423883870d87)) (q (w 0x11dc23e87c9097e 0xfa43dc83d90406 0x1c5c37c86d90c3a 0x64416a82d3058a) (w 0x28cc4138189031e 0x161c39b87cd0ca2 0x9a41ae4203855e 0x168410182d384c6))) (q (q (w 0xabc2c3801d0b36 0x80e3b887590faa 0xb1e4048631058d 0x209c16182c51579) (w 0xb4c18182c70c7a 0x1f2c10187cf040e 0x11c3ac87710f0e 0x136a101c7990faa)) (q (w 0x67420089b90eb6 0x99c3e886d90aae 0xb4e25d826304d2 0x1a0c29a81af16a1) (w 0xa342f085e90bce 0x18ac171828b051e 0x73c0e686310d8a 0xc0c41388290c7a))))) (q (q (q (q (w 0x143439c42d5840e 0x7427b82270b46 0x1f4c2f484e10376 0x73c0e6828f051a) (w 0xa2c17380430396 0x1eac407882905c6 0xc0c3b887370f9a 0x209c31e86310abe)) (q (w 0xabc27083a2839b 0x18fc35d81cd0402 0x7361818771104e 0x73e16b862d0df1) (w 0x1f543b882d3039a 0xedc4ae8582839b 0x13644868451076a 0x1b640ce840109b6))) (q (q (w 0x98c13482670fa2 0x73c16a428b8976 0x80c0e687cf0516 0x1cdc3e687ab0f32) (w 0x1f5402387590ee2 0x81c3e741cd8f0e 0x1f444578b58839f 0xa36248890c8407)) (q (w 0x136a147c0771881 0x128c253886d121a 0x136c253890c85a7 0x2cdc3e842d589b2) (w 0x93c297826304d2 0x13843e782070a32 0x18f419443a389ba 0x15141a543e9858e)))) (q (q (q (w 0x268459b88c90846 0x98c13487d10ab2 0x161c3e7820707d2 0xa2416188a10b2e) (w 0x161c29542c38b3e 0x80c51445198ee2 0x22bc36c85591342 0x98c13482670fa2)) (q (w 0x188c24d824f0746 0x1f3c10382e30c6a 0x167c3b882c30a32 0x2cdc27286f88407) (w 0x18f43e889f71342 0xfa4318826304d2 0xb143e7820705c6 0x167c10182c30a32))) (q (q (w 0x11c3ac87710f0e 0xf9a101c7cb039a 0x80c15742c38b52 0x138429542038ee2) (w 0x80e10187988747 0x2d440c78b810d25 0x10f451587cf0df2 0x7b42dd84dd09c2)) (q (w 0x1984256849f0a16 0x104c29784770956 0xfa63e5859f165e 0xc0438b82fb055e) (w 0x1dc43c387990406 0x80e0e680470eb2 0x1362272c5a50bad 0x1c5a295c19d0802)))))) (q (q (q (q (q (w 0xbec18084130952 0x1dc416b88868a6b 0x73c16345838f32 0x1dc4194863d0a32) (w 0x7343c385350b06 0x1d643cc82030516 0x16ac0744047808e 0xecc1d88a9b0bb6)) (q (w 0x243422884471642 0x12a40cb82d509ae 0x12ec17d83010e2e 0x1dc402382ae839b) (w 0x73e07a8ab2808f 0x5c44b280891089 0xb1e25f87c88407 0x210228cc4e115f9))) (q (q (w 0x1f2438b81250326 0x21122c1c47d091a 0x176e101812103c6 0xb1e23e82c70b05) (w 0x14bc36c82790afd 0x17343e883d307b6 0x18fc35d8b3f099e 0x26da2c1c643109e)) (q (w 0x122428d45cd88fa 0x1b1410385310c56 0xc0c134832d0c7a 0x32606482908913) (w 0x15fc2c085491449 0x146e1fc8b4c8523 0x81c17145498522 0x2e6c2e687c88c47)))) (q (q (q (w 0x17363c387d50f96 0x18b613e827b0e71 0x98c46e807d0db2 0xb8c06281ac8c6b) (w 0x15642e641ad85ce 0x9ec21685488b9b 0x1ce42ee81110216 0x211448b8b030062)) (q (w 0xb3410182970242 0x1be436c80f513b6 0x6240c781910e2e 0x11c3e585cd02fa) (w 0x1ee426085de8b9b 0x1ce23abc5830ca3 0x440e9825d041e 0x2eb44ed88c70d16))) (q (q (w 0x1d5c519826304de 0x17343e887870606 0x11c5cd87c908fa 0x19423abc7d50f96) (w 0x1d64134885307b2 0x1e1c5cd87c90eae 0x17343e887d50f96 0x1d5e090868a8ca3)) (q (w 0x2e1c0ca8b8f02ee 0x1b641ec8531011a 0x158c62387b90f9e 0x1e1c3ea87cb0ad2) (w 0x17742e687d1008e 0x26543e7475b8ca2 0x17743ad87590912 0x1f2c3e687ab0ca2))))) (q (q (q (q (w 0x17343e887870faa 0x276c2ed82ce8b9b 0x1c5c37c86d901ea 0x5f40c4818f0322) (w 0x173602387cb0b9a 0xa5434581df0391 0x176e023827304ee 0x27fc294809b1551)) (q (w 0x14f45e7825d0afe 0x14dc345409b8422 0x74c39c829515ee 0x11c2ed809b118e) (w 0x2bdc6198b288137 0x9cc13b8739052a 0x1734271856b008e 0x1d642b5809b06ba))) (q (q (w 0x240c1c888968137 0x214c2c183d30f72 0x11f43c38303065a 0x1f2c0238b9b0f92) (w 0x77c46343918faa 0x11c1c882630b07 0x140441c43918eb2 0xcb432088cb0ade)) (q (w 0x1d6402387870606 0x1f3c29885cd09c6 0x26c3e887d50722 0x11c2c187588137) (w 0x2cda04dc09b04c6 0x98c1ae43918a7a 0x130404783cc86bb 0xf8c3dc838d0db2)))) (q (q (q (w 0x214c1e983d907be 0x26dc3e88269065a 0xc0c5cd87c908fa 0x1e1c3ea809b0f96) (w 0x93c0e58c0a871b 0xcb431e8809115e 0x1f541ae87d10606 0x1f3c10385cd09c6)) (q (w 0x122404d8787071a 0x1eac04d838d0f9e 0x1f543e587870f9a 0x15643e8409b8f32) (w 0xd74244892086bb 0x1eac04d85670eb2 0x1f543e587870f9a 0x1d5c0b8409b8f32))) (q (q (w 0xe3607a808d187a 0x22bc1efca290b85 0x294a2edc61d09c6 0x18c412982e500ee) (w 0x131c265461d9012 0xf6430e86750d72 0x19461818269098f 0x17744df8b97184d)) (q (w 0xe343ac86510bb6 0xb3416782890396 0x108407a82c70f72 0x64438b86f90db2) (w 0x26c0be8189031e 0xb043c387d50b9a 0x26e3e58799008e 0x27b2163cb671669)))))))) (q (q (q (q (q (q (q (w 0x22bc51c45cd93fe 0x11a2edc7d11862 0x176e04d85db0b06 0xea441683c9072d) (w 0x268c11f88ed08ce 0x15041088529165e 0x104c1b986608793 0x30ba233c88517fe)) (q (w 0xf262ef8bad0792 0x14fc5ed86610961 0xad428585d50bae 0xf245b48a390b56) (w 0xf2602381df1756 0x10f428089390db1 0x2eb44428bff183e 0xad407544b184c6))) (q (q (w 0x12c45b481c70b56 0xf240ef85830596 0x11c3ac85db0ad6 0x11821e4c09b0f96) (w 0x18c443082e7134a 0x1c5c180832d0c7a 0x125c33087c91252 0xf642b9449788ee)) (q (w 0x176e1bd88588963 0x250c1ab803303fd 0x76c2c08b5909fa 0xffc2c040338a12) (w 0x204429445078a0e 0xbec31a82010b86 0x27b231ac3e70f72 0x26042d4863517be)))) (q (q (q (w 0x28e429c88351636 0x16142db46358a0a 0x31427b85eb09c6 0xb9c17181cb002a) (w 0x2024318862b049e 0x81c19688dd0c7a 0x151c01987388b6f 0x98c1338b370db2)) (q (w 0x1e1c39b87ab0b6e 0x11c2828a390582 0xb0c19140338f9e 0x151c4c389fd133e) (w 0x138c4c984f50e72 0xbec180871707d2 0x141451c86350066 0xe82019c0470f0e))) (q (q (w 0x1404498856f08ee 0x232c4428bff087a 0xb0e17d832d0c82 0x1c41dd83830f71) (w 0x13441a583d307b2 0x10f449385d106ce 0x76c4c785bd09fa 0xa0c14081c50a1a)) (q (w 0xcb4321884f049a 0x1f4413482c305f6 0x1f2c04d83c90066 0x1b62038c0470f32) (w 0xdac4998455006e 0x13f40ff843d124e 0x1f2c28681db131e 0x142c24b85d286d7))))) (q (q (q (q (w 0xdac39c8a390b56 0xcb4321884f00e2 0xcc3e8826905f6 0x1e1c3cc809b0792) (w 0x24742b74071808e 0x232c038852f0b9e 0x9a417d832d0c82 0xf2404d80330fa2)) (q (w 0x2e6c49440718f32 0x2e6c3e4436b8f0e 0xdac172858b17a2 0x1f4c038831b0e2e) (w 0x18f431888610586 0x1f2c3c382fb065a 0x1e6401987d104d2 0x263a038c09b0792))) (q (q (w 0x11dc39c84cd087a 0xb0e2ea85d90b56 0x28ac0ed835308a9 0x16f42e187390b52) (w 0x14fc2b785011472 0xf643dc82c30a5e 0x190c19388cb109e 0x13f21a9c7cb0c82)) (q (w 0x76c4c7836b86ce 0x16ac24b87390a16 0x1e1c02385d50bb2 0x76c1b584548707) (w 0x170c39c85a91456 0x205a1b5ca390b7a 0x142c1d0c34b0cc2 0x1c5c1c1853f06d6)))) (q (q (q (w 0x1e1c1a9832d0602 0x26244984353808e 0x14a21b5c50b04d2 0x93c10082e11796) (w 0x19d40e5887310c2 0xd9c26684fd0cfe 0x127c3e485c3087a 0x142c1b583010e2e)) (q (w 0x15042ec8477092e 0x1f2c3c3807106a6 0x26c01987d104d2 0xdfa038c3c90f32) (w 0x14cc1ec8717022e 0x15bc2b982a50a3a 0x183c280850d0b12 0x17a400186550b6e))) (q (q (w 0xb9c1718015018a 0x1b1431588cb049e 0x18f432088090c62 0x1eac17d832d11ba) (w 0x9a402382c10e6e 0xb863c387cf040e 0x213c2b7852f0585 0x190432185011196)) (q (w 0x1cdc3d5832d0b6e 0x1e1c3e782690582 0x3aa161c04705c2 0x264c39c83538b56) (w 0xc0438b83e909c6 0xcc3e882e10586 0xb0e3c387cb008e 0xf8c00185f90105)))))) (q (q (q (q (q (w 0x15cc00a80c507b2 0x232c12782e705c6 0x140440486310c56 0x23742db863d0c82) (w 0xdae1038269065a 0x67c1c28a9b1089 0x1cc36c83d30776 0xd2c49984d10cc2)) (q (w 0x10f41b38a2908aa 0x213c2de85c30b52 0x72c0f1824f0c4a 0x11c3e584f709ea) (w 0x1ce01987d104d2 0x1ce039850b13e1 0xcbc2b7856d1841 0x2024427863d0d3a))) (q (q (w 0xda41d0437f8c4a 0x152c1bf824f0396 0xfa427180730a5e 0xdac18082fd0e2e) (w 0x81c17082c3044e 0x1f4413480710f9e 0x1f343d583c90066 0x11c16087870e6e)) (q (w 0xce04d87990f96 0x42c06f814d0405 0x1c607a82a5006e 0x1ce08a890f05d1) (w 0x93c03b81cb02e2 0x2112152c2071042 0x21040bc8b0300a2 0xb0e07a82c1171e)))) (q (q (q (w 0xa9643985f30549 0xb8628584530b85 0x19845218c3b0bad 0xdae02381db05c2) (w 0x1a9a1c1c68f0a39 0x14bc2bd8269054a 0x267c2ec8501115e 0x1f3c27182e10cc2)) (q (w 0x1d6423382cf06d6 0x108407a8071071a 0x64438b86f90db2 0xcc0be8189031e) (w 0x1e643e580470f0e 0x159c3ac40338136 0xdae2b3803280e3 0xd84299841f0dd5))) (q (q (w 0x15c459f84d1018a 0x213c17182e70ae6 0x1fc04086311196 0x237431e86410c86) (w 0x1ee413483d9065a 0xbec2ac85650fa2 0x81c39b87cd0f56 0x1f3c3c3836b0eb2)) (q (w 0x1e643e580330abe 0xe3656b8b68818b 0x175c29785ab06fe 0xe321bfc2690bb2) (w 0x142c33f8a3910e6 0xdfc23b8661167e 0xc0417e871708ce 0xf64193832d05fe))))) (q (q (q (q (w 0x15943e887b904d2 0x1d6410380c50ab2 0x1f342af87cf06d6 0x1f2c02387870e6e) (w 0x316019809b0f32 0x1c5c37c82c30db1 0x5f40c4818f0322 0x1f2c01985dd018a)) (q (w 0xb2a019c799008e 0x12ec4ca40c5856a 0x177a17ec0330587 0xdfe019836b8976) (w 0x284a1c6c2a11411 0x17642d4852f1812 0x22aa1d0c493127e 0x23ca1ddc545121a))) (q (q (w 0x67436c43c986f6 0x45403b807d02ee 0xfa61818a6f11ba 0x1ee43e782070516) (w 0x15742ad85570eb2 0x243426b428b8bba 0x81c490441f87ee 0x9a42b287b907d2)) (q (w 0xa2c3e885670eb2 0x1f541bf85dd0066 0x136a145c7990f0e 0x135a146c4d9051a) (w 0xfdc599890d091e 0xa3636c819d051a 0x1c21f4c41f09b1 0x2a34173407184d2)))) (q (q (q (w 0x237431e80770c62 0x1f3c10381cd065a 0x1e1c2b387590abe 0xdfc2ee80330f32) (w 0x159c1bf41cd8516 0x1d64134835c883f 0x7341bf8799083e 0x6960d28c4a839b)) (q (w 0xe82146c07d0519 0x188417d85350d1e 0x1ee4146882111ba 0xbf43e782070aca) (w 0x1e643c3841f0eb2 0xa2c1bf85dd0066 0x16e426a428d839a 0xeec26985d30aea))) (q (q (w 0x1c43e842fd8bba 0x124c146826305fa 0xdfc0198799039a 0x62c37c40718516) (w 0x128c1fd82d4839b 0x208431982e68517 0x73436c428d840e 0x5f426b83e908a2)) (q (w 0x1b645998c12839b 0xd2c0c081850df2 0x125424784910e2e 0xd761fe8c1285fb) (w 0xdfc2ee81cd0065 0x4320e6c0710f32 0x53c26d834b06e2 0x1c5c56c84a3094e))))))) (q (q (q (q (q (q (w 0x5045d9813e8743 0x3d442089bf0742 0xbf40be80470582 0xcc038837f0bba) (w 0x2ccc16a413f8f32 0x60436c87170946 0x73409f86f90316 0xdfc2ee817d0066)) (q (w 0x15f2019c0710f32 0x1f4128407188e6 0x99c498413f84ce 0xbf63d28765039b) (w 0xdfe187831314e9 0xcb41d0c81504a1 0xeee33f880510e6 0x2d621f4c12b17a5))) (q (q (w 0x1ad417c441f8a12 0x8f417b442185ea 0x5a24bc24708e7 0x1340af44a384be) (w 0x11f42e544a785ee 0x14ce2da8a6a89a7 0x27aa29ac59b0e65 0x16f42e1859b087a)) (q (w 0x156e25f87188aaf 0x1dea2b6cb11091a 0x14044af85758a0a 0x232c367830d0aae) (w 0x1b3c1ed84cf0cf2 0x1c3426081990ede 0x64c0be856d0b6a 0x91c11f8b368aaf)))) (q (q (q (w 0x155e2ab88748af7 0x27ca2c4c5b10e41 0xa7c21082cd0212 0x162e18e87f48213) (w 0x27d22d5c30d0b11 0x162c371826f10be 0x12fc2b685b10fba 0x59408485ab02fa)) (q (w 0x21c10c88b68adb 0x15b60cc856c8b57 0x59408485b10ff1 0x155e0c985570ada) (w 0x42444c456d9092 0x15b42ab819302ca 0x226a2b6c89d0aaf 0x42444d45b7853e))) (q (q (w 0x155c2b6819302ca 0x1b5c1ec86e08213 0x143427e4557961e 0x17462178be08adb) (w 0xa9c2d0842d0b7d 0x8ec0af80cf01d2 0xee429245eb838e 0x57c1118a2700ea)) (q (w 0x16842c780e9094e 0x17e6151829b05ee 0x11540af834500e9 0x170c2de842b01d2) (w 0x22fa307c21916d6 0xa8c357860f0bf2 0x16fa2fcc2f70536 0xd141a485af08aa))))) (q (q (q (q (w 0x2c067815f00ea 0xdcc5bd42a7854e 0x57c2df85bd00ea 0xa9c15b82b9094e) (w 0x1d617b85eb0bf2 0x163c4c785b91451 0xade2da877a854f 0x140428888f71272)) (q (w 0x5f42df85bd087a 0xa9c29944a7802e 0x1abc47784c1094e 0xc4c1758add02d2) (w 0x5940b48075061e 0xf6c3dd40758212 0xa9e26684d108fa 0x19fc40288d110dd))) (q (q (w 0x1bba153c017054e 0x129e22182eb8b6a 0x1152153cadd054e 0x16fc2de842906e6) (w 0xf6c03e85da8bd7 0x219c3b7877904ce 0x1aba2edc5b510de 0x1b1a2fcc20d16d6)) (q (w 0x176c36986cf05ae 0x17e443a8017054e 0xea422a85250b86 0x12bc2c78345076a) (w 0x17ac21782b90b5e 0x1d40aa82f70402 0x12fc260816902fa 0x1d60ca810902ca)))) (q (q (q (w 0x834153c27104b9 0x16f441189de885f 0x9d45b581d50b86 0x9820eac42f0d5e) (w 0x163c51445af83c2 0x10bc6168ae28bb7 0x9a447c80170ef2 0x19dc131877b0d76)) (q (w 0xc342668a5f063a 0x1dfc386829b0886 0x16d443785330dde 0x23340b481a702fa) (w 0x1d603a8109097e 0x7522fcc27b12a5 0x2f820eac2930b56 0x14143b085c30856))) (q (q (w 0x13441ec87f50b57 0xbf2307c29f0cea 0x11f4133807d0742 0x5940ca87dd0dc6) (w 0x1f143078809097e 0x22640be80170982 0xbf614f85b10ff2 0x2d9417e81671565)) (q (w 0x42403a829f0b62 0xc34134858a85fb 0x2d943fc872114be 0x7542d88899002e) (w 0x69c0b484bf119a 0xa7c084817d05fa 0x74c12f407580ea 0x345fc41d584ea)))))) (q (q (q (q (q (w 0xe862cf81ec85fb 0x162e2098ac1165d 0x1024206883b0f49 0x15be2f7856e8c1f) (w 0x18ae13d827d0d5d 0x18d6179888b0445 0x1774288827d0af9 0x2f0c17e85268ca3)) (q (w 0xc5423946558bba 0xa6c5ab86ae88e7 0x1b5e23985330d6b 0x1cce18a8b2f0a65) (w 0x29d44c7843d0399 0x11dc43785b50d9e 0x2d1459789a305f6 0x1d5e561867e839b))) (q (q (w 0x1b5c39981cd0a65 0x15c43d141cd802e 0x19e440288cb065a 0x155c47b84d10cfe) (w 0x16fc21e85bd0a22 0x5c29785cf05fa 0xcb444445cf85f6 0x2014465855711ee)) (q (w 0x19fc33c85010a22 0x11dc21e84cd0b7a 0x22844d188851786 0x1b5e00b817d0b3e) (w 0x1cce133807d11b9 0xc542e786d70a65 0xbd45f682f905f6 0x424260817d039a)))) (q (q (q (w 0x73644e819902ca 0x8dc2d485cd0521 0xc5423982f7025e 0x16c43e2412f8bba) (w 0x1736134898c8523 0x213c2b9898b09a1 0xcb432086431196 0x1fd22e7c26907b2)) (q (w 0x6c416546d78b62 0x1d6e004800d0363 0x155c47b875709a1 0x170c21e8453080a) (w 0x5c2ee81f303ee 0x1d5c267480f8396 0x11dc097855711ee 0x203c5e284730bb2))) (q (q (w 0x72c00b82f70402 0x1e5c03e86d2825f 0x21cc196825308e7 0x23dc268867f100a) (w 0x10f422984050aae 0x1abc0f981f70b86 0x177409782fb062a 0x16dc0e58293002e)) (q (w 0x59c0cc82cd059e 0x424260817d02ca 0x19ec59f4109839a 0x240459f412f8b9a) (w 0x10cc46141cd87b2 0x1c7c18687f6880b 0x2cfc42888188eaf 0x205618789fa901f))))) (q (q (q (w 0x1f2423f83bb099d 0x64c25f81650e2e 0x1b641ed807d04ce 0x13040be87990f72) (w 0x4243e580170212 0x72c44841098332 0xb3a0b2c2cf08fe 0x16d43b443bb9546)) (q (w 0x1e3c186831c902f 0x1eea413c7930e1e 0x306a414c7151836 0x1b3c38683db04ce) (w 0x64c2da876f0ee6 0x130440b84bf002e 0xcc44e81090066 0x20b643781990212))) (q (w 0x59c38781650f11 0x1f40be8193097e 0x99c260878507b6 0x42441680170da2) (w 0x2cb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,96217066496016),(11,1425454),(14,1099011915513610422),(18,842273747176317063),(25,1523798),(26,761196308426072199),(29,954875282531164297),(34,747805852612901954708832616486),(35,12483739734),(44,1094504463232483414),(56,9298244511517264707756),(57,94907429095762128271794218),(58,5111756547286994776393214965063767),(69,8781442908838572466311),(77,138553499009110),(80,111225787599529900205940815),(85,941344690694856838),(98,103916131229862),(100,4317051569790614159411),(102,999887088274022547),(117,9335151511563211866284),(120,102816619372691),(123,12282175623),(129,133604757168309),(132,8265145750554798203033),(148,1094478076094898330),(150,53199119357155448965939336),(151,279807093454708262015361998880),(159,11142189240628413808657),(176,66498926925102680015872140),(178,4543811925069709148524807207788602),(210,1013431976714248337),(214,52174511276858908223245567086349860904),(215,23757471843),(216,824256598142697606),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,155186539079191546771280519075977541050402),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,129204361674891),(230,34155991763780352463994912),(231,12282355865),(232,1324087979945549830),(234,8781474434036165386382),(236,8929287105995609694383),(242,8781668101465398689926),(246,1099011914909565140),(257,48362715070893085688995926),(260,41875225666782005104206695762565955729),(261,10994736881380184383498),(272,8966180598540001484974),(273,1053937981860438154),(274,1053944578930204810),(278,1067475172176052429),(279,927803652155555921),(292,8744693534779314937998),(321,131953275027600),(322,15571026037),(325,8892344075504785293469),(326,32340979549718945017839630),(327,87971265175567),(328,133054732099662),(330,100616858042515),(332,846779546430816403),(338,1072111388281020389706378379311),(339,8781438404139701903502),(340,1089973376486105234),(341,34156139369260888915304480),(343,1982519),(345,1974491),(347,131953610063959),(353,1925345),(355,8781654582419776725158),(360,133602945056915),(361,8302034753796502192285),(362,1013431975908999325),(368,1646745),(373,100065759387672),(376,6899906541816393212058),(382,98967590625448),(386,68010268685087100091564192),(398,72842392754699580916334624),(400,138551150198940),(401,9335151509361906786461),(403,794833976715789493584905240608),(416,113809990828177),(417,8855364996965891448886),(425,9335133493863080435884),(426,999913480378237063),(430,1013431975439179921),(436,130857051955366),(437,1949921),(442,1049431082355728518),(447,6973711533059362496566),(448,12175328519691929477130),(449,1878059875062857770),(454,1094498968963309715),(456,132506923172013),(460,70730351792736862400528588),(463,1504253408134668358),(464,1139544311555899604),(465,139104530292918),(466,2515288693821595332952751874785324),(467,981899631557959818),(477,15975704609030874193934),(484,109411771653779054783848495),(487,309519165923766777377276010522),(495,130857454813390),(496,56825417187140972093513867),(498,123709622460623),(499,132505379938511),(500,6899906535768945041547),(502,1139543212648243404),(503,1085491220020134095),(509,132506252378321),(514,134702188167317),(521,139104530170044),(526,50180385215554181418736295569766285346),(527,1085481321462309009),(528,9298001285247925452954),(530,121510666330258),(531,1135041812513841332),(535,8781492448434943303822),(543,1945599024791339022),(563,139104529907869),(565,1085496717980590253),(567,76473524208164645364777099),(569,927820692370874383),(580,20771479611373918284407259527203119136),(581,6899789433930282745942),(587,130304678666394),(588,121510733349021),(589,3481963),(590,76171182144862937690120394),(593,1071953479478657070),(595,819738701575430231),(600,13577312602189237706800),(601,76170628670473784838586524),(611,14616689099358879752303693574364702325388026961958),(617,14020088509750865256508),(623,990912328639307915),(625,16242262243),(626,1139544311153205436),(629,15100805273),(641,31737992437986521172475938),(643,1085498365570318481),(647,1085498367919390921),(652,8966189605740598313094),(653,132505379938449),(657,1076485117055426698),(661,1085491220154384529),(665,16241836119),(666,1878135743177261116),(667,8781708621766947094667),(673,12322934001327489499150),(676,8892402616799363178641),(680,842261101517365390),(683,1080977169931051089),(685,122606016217116),(688,1094504466588074070),(694,130855172645030),(695,1445717610041507888),(698,128105319366710),(699,1067481219825541326),(700,8892380107049778143374),(701,16174784685),(705,130854166069423),(707,15772442679),(708,133051376656412),(709,76473524217171295669289116),(712,71939757254709658328088714),(714,1089970077414260850),(718,123705394077835),(725,1135039609799368883),(727,1071952929991278727),(731,8264983618769524621399),(739,120960977551514),(742,111225344855148633803726895),(743,34155733428283682555551776),(744,9298262516566905512115),(749,74055672641000129020149939),(752,14351864145614343323654),(753,37783101309053563100954672),(754,14499438098204019736582),(755,14315123789751604543522),(756,14942159955973048975366),(757,134155452784792),(758,15089887040847405711394),(759,3023169),(760,27808651491857247890653210),(761,3547451),(762,19647258394225192422604814),(763,3318029),(764,1085490119702847633),(765,3318031),(766,3481873),(767,3514641),(768,3547409),(770,1080911193931391023),(771,3547421),(772,14499591230488700059682),(773,14647165183078376472610),(774,120960977551517),(775,9334854192064323280960),(776,999895335282360465),(777,999895335282360459),(778,3186987),(781,3219787),(782,8377031352457643317355490725716006),(783,8892344075503443116185),(785,11585037196439035723823),(787,34155991687194967395319822),(788,810744151671103634),(789,1085466478256726161),(790,1085466478122246230),(792,3383611),(793,2580783),(794,8633923006042299809964),(795,8966203118186734493841),(796,1360178899908419598),(797,80273610948675),(802,34155991687204313848217632),(803,14942313105852063088706),(804,8781636581217151434894),(805,80273610948709),(806,1058448728514674830),(807,1089951383434608754),(808,1085497267535028369),(809,1080944184179867760),(810,8707921671310967931048),(811,1661872248267030542),(813,3481935),(814,3514703),(816,139103053611165),(817,3383639),(818,3449175),(819,2842945),(820,3416411),(823,3514715),(825,702641815480746012),(829,3023201),(830,599230082477696399194557923467),(832,116010759110803),(834,9298253519816232632522),(835,134703866249397),(836,1013430323420307610),(837,100617059188874),(838,34156139382775536758947882),(839,3416427),(840,32342381650910976496230442),(845,1053922586415644778),(848,1139543212648267957),(849,1562793056464879630),(852,73450582312183786861117594),(853,958553),(854,11585118278274758623261),(855,98968060395688),(856,819738705199775887),(857,684627416971264024),(858,1139544308938334380),(859,8633918497494601515146),(861,3416445),(862,309519165923712734181814820878),(864,14497251532),(865,14228750489),(866,3383659),(869,1053958323832209555),(870,133606837854421),(875,133057014005847),(885,2028448957264014187361744988487686),(900,34156139261156903793066016),(901,34156139337730741036646417),(914,2974049),(915,12765561280206345945159),(917,549701901440111325013126791222),(918,837749804301860922),(920,80273610948672),(921,23878683284360327426474001),(922,927821796849270862),(924,98967590600790),(926,1008886590141939808),(927,71939277558301698439864459),(928,12282150951),(930,999899733328871577),(932,133605831188693),(934,1134987379708313724),(936,8265136760399987286172),(939,9298239962829606625341),(941,6752319076778701553810),(943,76171219038350535755956427),(944,1999089),(945,851282596369686674),(947,1094477525197996179),(1021,13429788191944845393964),(1022,95667176218673),(1023,12322934001327489499206),(1024,14832836817),(1025,71939794188743398680805580),(1026,3547457),(1027,133606435258566),(1028,3383599),(1029,2892091),(1030,133605831123122),(1031,279803768724178326555694850080),(1032,119311240405195),(1033,32644945066126123295170586),(1034,1103484725190959258),(1035,102266795909178),(1036,11806425149669892284448),(1037,8855419025868775497821),(1038,8855139778499468304443),(1039,1080956830509563958),(1040,11142315338119512449038),(1041,1094477525801844870),(1042,1013431973694324881),(1043,5111627780967074580839764303757344),(1044,4422075372043935722745452191768624),(1045,109962371203209),(1046,8265145747806019133593),(1047,1085496714558021771),(1048,139104596893867),(1049,19647258443765338347929626),(1051,7969808679346547925128),(1052,1071984269831102639),(1053,139104530088114),(1054,8302034746649273958553),(1055,37782916796570231252451357),(1057,16980533489),(1058,80273610948694),(1059,999895335081025622),(1061,16912449591),(1062,16912924796),(1063,3514721),(1064,2892097),(1065,309514329630138468605683433504),(1066,29319845686888028321480733),(1067,12215091228),(1068,24181431311148993462222862),(1069,3121473),(1070,37783211921949165393018909),(1072,3383643),(1073,2892123),(1074,3121499),(1075,14631223386),(1076,139103322218696),(1077,1071957328440713386),(1078,123709286916303),(1079,1491008),(1080,819735405792378934),(1081,3547439),(1083,1818799),(1084,133605159698599),(1085,247605237042488134778759692312),(1086,999912929280393355),(1087,14315123807345938333762),(1088,999887088542490771),(1089,999901932352118931),(1090,16980533464),(1093,103366643826827),(1094,999901933560135819),(1095,2892079),(1097,80273946034240),(1098,1062978718233223343),(1100,1982528),(1102,123157516910679),(1103,15033876576),(1104,139104530219186),(1105,133606502391978),(1106,1843407),(1107,3383631),(1108,34155733468823776722681870),(1110,139104530268376),(1111,15637282902),(1112,121510263611592),(1113,1974494),(1114,127556637876399),(1116,1134992872366907451),(1117,8929061886975671803965),(1118,1974361),(1119,1999017),(1120,121508115734677),(1122,1071959527933739183),(1124,1085498366644265136),(1125,3481969),(1126,1135030266030686301),(1127,1080961228824969360),(1128,11806208971939372072977),(1129,6494024117452704669832),(1130,70730351788228314701971594),(1131,3121515),(1132,999887088542425227),(1133,986373539807412288),(1134,19647258394225192691040270),(1136,71939720181062681064751242),(1137,999920078253867195),(1138,113810192121991),(1139,1071985919098314891),(1140,1071985919098216587),(1141,927784408285929501),(1142,1071960626908471438),(1143,1071952929991499918),(1146,1080959577744744497),(1147,1080959577744613423),(1148,14020088508102268911676),(1149,13577366650333239574576),(1150,123709890977992),(1151,702630265642000443),(1152,1589832797848731696),(1153,114363102478511),(1154,1080963428250878096),(1155,134704738697416),(1156,851282596235452572),(1157,1013431976714698909),(1158,15101272268),(1160,837728358858350635),(1161,1769577),(1162,14496964777),(1164,1094477526070509718),(1165,1013431976446238880),(1167,1094477526070542490),(1169,1013431976714641568),(1170,139104060407869),(1173,2312442300053332916468614301057042),(1174,2028466291749516060052333485178886),(1175,119310837670022),(1176,29319845722916825407553568),(1177,12987016787981636993041),(1178,1932087675817869326),(1179,133603213631638),(1180,34155991763778151360233489),(1181,8966135555399117086874),(1182,123707608735891),(1184,1094498968359362743),(1186,134156727967954),(1187,139104597278893),(1188,279807092790503867725377699857),(1189,1135039612953796816),(1190,120409141239986),(1191,13356005721448725102666),(1192,132507124760752),(1193,132506118127792),(1194,9335151511563212128460),(1195,123709622419609),(1196,626471413208890032881827225804),(1199,13577312602188029632529),(1200,29319845736440270149648410),(1201,120407261945998),(1202,693638465322098827),(1203,1589814654229102662),(1204,29319698112943136233275424),(1205,999899733328871571),(1206,8966176068551893532811),(1207,1085498367248097449),(1208,1818831),(1209,1103515514603757734),(1210,1058469622188753101),(1211,16980312245),(1212,133606435135689),(1213,1103510016911671456),(1214,8781668093218792980615),(1215,14056981996249688064074),(1217,1013431976714698785),(1218,133605831123154),(1219,16175169744),(1220,1900633),(1223,1769641),(1224,139103322218713),(1225,130857051807913),(1226,1925342),(1227,133605830877365),(1228,37783212016548400826384464),(1229,16376307923),(1230,8966189605742343471304),(1231,1071984269831291080),(1232,16376537304),(1233,139104530301148),(1235,1139534415682732192),(1236,1099011912359174291),(1237,134156727500883),(1238,133604757135541),(1239,8892402629995448893585),(1240,1508759207657734176),(1241,103366643826845),(1242,1139544312227045589),(1243,596759034633943281110413172768),(1244,1013431976244936864),(1245,1139544861982859464),(1246,999887088609575051),(1248,11806208971389683367961),(1249,2292152473388911681105456876044358),(1250,37782916841612276182507549),(1251,133606837780693),(1252,8191345248616529952907),(1253,124806851911818),(1254,3023195),(1255,1974488),(1256,549711876184927796175047950476),(1257,1013431975707648145),(1258,1053937981860438159),(1259,16241770542),(1260,12282380435),(1261,16308953235),(1262,134155653800114),(1263,1135041812513890484),(1264,34156139261164601313984526),(1265,1071985919098724522),(1266,1135040162575360180),(1267,8781496958631842013357),(1268,999887088273989767),(1271,549711876369395236912143474828),(1273,16309223605),(1274,106390084321065885076029457),(1276,14020088509751939129436),(1280,133606502392010),(1281,120409074057386),(1282,1715924790516842528),(1283,37783211944482009621430304),(1285,34155991763778153507848224),(1286,1089975025887764626),(1287,999899733328863374),(1288,1058449279075721355),(1290,100615717044371),(1291,8892344075504718610592),(1292,623994324130717185556325417147),(1293,1135039612953829577),(1294,133603213631654),(1295,8781695138456325701800),(1296,1499271),(1297,71333560143779537324466315),(1300,1071984269831381198),(1301,14564294809),(1302,16175005897),(1303,1085496718383653081),(1304,11806479192865622130720),(1305,11806479192865622065184),(1306,1085498367248376014),(1307,132506319528142),(1308,16980443317),(1309,139102986395829),(1310,130855172120675),(1311,842273747780214938),(1312,130857051480199),(1313,1139539913106366621),(1314,16175005865),(1315,11621863147636018077725),(1316,12765561280206010277917),(1317,1139531665762648237),(1318,128108339847318),(1319,1657452763560935472),(1320,119310837670039),(1322,122056126611489),(1323,846779546028163211),(1324,8966176069101918019757),(1325,819741454247182390),(1326,130567567578587403869487118),(1327,4612122915974116933661),(1328,13577312604387052748817),(1329,1094505567106973866),(1330,819684821210177553),(1331,819740897712545809),(1332,1058448728715903115),(1334,309519165923712737481087778833),(1336,123709890822301),(1337,851283146058317978),(1338,819754099772031030),(1339,29319808829438021958082586),(1340,819708462119526425),(1341,133605831155925),(1342,1058449279075868826),(1343,309514329630138468605683425297),(1344,133606435135701),(1345,8892402596458196713614),(1346,119861331779730),(1347,1139544860908757171),(1348,819708462119526417),(1349,1071984269831037097),(1351,123707608768654),(1352,1589821252104241226),(1353,29319845736440270149992480),(1354,842273196279382070),(1355,71939757254718455763255434),(1356,1094478076094660755),(1357,8117414157133615882380),(1358,133605830910133),(1359,96768768688297),(1360,846779546028318867),(1362,999902483919929498),(1363,1950085030084952078),(1365,1135011021960126620),(1367,8966135548799832473746),(1368,71939720181062681064857742),(1369,12282355862),(1370,8781438389294415822982),(1371,8892402627794479456427),(1372,8043465016613079097377),(1373,1860111447855022122),(1375,1071976021816295590),(1378,96718234826095207838384153),(1379,1445681871819456550),(1380,57124143269719434202447886),(1381,8892402619550558421168),(1382,100615448510550),(1383,100065759912075),(1384,8191178612130775646294),(1385,12282282122),(1386,132507124908198),(1388,8302030247994227081244),(1389,589327468968526097952342655115),(1391,13577312602188029493265),(1392,999895335282352263),(1394,4543710395548413422640188078080032),(1395,12987070831177165439005),(1396,103366643761291),(1397,103366643785867),(1398,98967590600768),(1399,96217066496064),(1400,1085463729074913426),(1401,1135037413930442924),(1402,788177218152177681),(1404,102814740168768),(1405,102816283992218),(1406,1071980969953902726),(1407,1094505567106941094),(1408,1094505567107219622),(1409,122056059527303),(1410,76473561196230583176806546),(1411,999899733731573907),(1412,71937949244090909535092874),(1413,8781492448434943377550),(1414,133056477839526),(1417,1008891537675518010),(1418,123705327009934),(1419,8892402627797768110256),(1420,132505715417264),(1422,12322906976431257542726),(1423,827014676003959742973000204302),(1425,71032730812578761746538634),(1426,120409141239978),(1427,129208187142310),(1428,100617059385486),(1429,1032515441575152628765896966170),(1430,623989790068521253647527706780),(1431,139104530301116),(1432,8781442908838773792903),(1433,123709286916241),(1435,16175169712),(1436,16376406220),(1437,8265100726655300206736),(1438,1067475718978773158),(1439,12987016787981905813536),(1440,589330187723269991831885406374),(1441,65289410570967669760229521),(1443,132506722107568),(1444,8892344075504718643412),(1445,12765628834750780792858),(1447,1139544860908757149),(1448,13355929156955920621615),(1449,130857051742377),(1450,1769673),(1451,16980533417),(1452,1085495067438088337),(1453,1080981022584717456),(1454,9298212923638247186507),(1455,927825092632322126),(1456,134702456807590),(1457,8634085116382599127127),(1458,8929233021562488823895),(1459,1071953480082833547),(1460,1089973376687440038),(1461,1071984816164249742),(1462,9298244511517398925481),(1463,8781460923787441963175),(1464,6936818041062713122950),(1465,12987016787981637378080),(1466,139102785249468),(1467,7527086821577518686344),(1468,84122774093878),(1470,123159866613912),(1471,8744765612167649624208),(1473,9298086833846011830353),(1474,67707852726712808970059920),(1476,103916131229846),(1477,6510963000124352308575871600918560),(1478,309519165923789313519502458912),(1479,999899733328896147),(1480,8965941874773059559488),(1481,9335115473968959127704),(1482,702614872478982169),(1483,122058072916115),(1484,999887088743727243),(1485,1949915),(1486,1099011914909589722),(1487,71939794188743396533059756),(1488,673463562802440916150167601159),(1489,15033327712),(1490,15570804917),(1491,8265069165717538734161),(1492,127555631227030),(1493,12282380463),(1494,133602945179823),(1495,76171182144862937689759914),(1496,589313866818858806467603021958),(1497,12282192019),(1498,12765628834200420999194),(1499,13355924648408021327914),(1500,1013430877135913114),(1501,846779546229465235),(1502,72846562340433964538658987),(1503,1139543211641372845),(1504,133603213631657),(1505,124806650757288),(1506,842273747646120104),(1507,6641602578041531351174),(1508,8929151952371149840465),(1510,500184299868763656465291255862),(1511,1085498363825438865),(1512,12765583798204147130397),(1514,129758144315562),(1515,1094478076094898346),(1516,133603213631623),(1518,12282093703),(1519,1712329),(1521,8781474434036232470663),(1522,100617260589203),(1523,1657454962584387632),(1524,102816619528342),(1525,8781668105863512268934),(1526,1139513522210095258),(1527,8633760842366491402264),(1528,824242304827080728),(1529,810742502202212376),(1530,1053941280395296874),(1531,100617059377302),(1533,927840490828922958),(1534,8892402624496347234472),(1535,16980533480),(1536,8265123242997524987979),(1537,8929151935873978343439),(1538,8633913996085943459883),(1539,1008905284121591904),(1542,999887088542408839),(1543,11806425149670160719904),(1544,1099011913835569335),(1545,1013431975909335193),(1546,6936696433977169379421),(1548,133606837854417),(1549,29319808793399880902377501),(1550,15237519564973598654478),(1553,91284746309640615218200616),(1554,1071980969953902735),(1556,999887088743751819),(1557,8707709976289488486413),(1558,133606434791593),(1560,1085466478122491990),(1562,1013428677307007121),(1563,8302034751044568981649),(1564,8302034720258042044561),(1566,720662262310920334),(1567,1094498968896159890),(1569,8302034751048058667153),(1570,9039999101684585906355),(1572,8966203109940397285521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2418581e710f5 0x190c196832f04a6 0x173c41343098c4a 0x1c3c3c9848d061a) (w 0x5960cc8164904f 0x20d62d888430dc5 0x22ea420cb7f166d 0x140449c48499086)) (q (w 0x217e4428bff087a 0x166c26785cb1705 0x190c2df86bb109e 0x24c4196843d0c7e) (w 0x5f40c988cd1172 0x23344db4875897e 0x99c3728193097e 0x5f42ee887511ea))) (q (q (w 0xc6c5df48758332 0x1b2442f858890f7 0x1c7a42fc5cf0602 0x20a442f87db1836) (w 0x16c442448298aae 0x1eec08b87149093 0x1b2408b86da90bf 0x94c172885f00fa)) (q (w 0xcb431e88090c62 0x20d2424c8291092 0xa2442488f504ce 0x59c16782cd0396) (w 0x21d40be8193097e 0xcc41681650982 0x5960cc8109002e 0x1f4129863305c9)))) (q (q (q (w 0x45c0e5828904ce 0xb3c16686dd0602 0x6643de871b0fae 0x13040c984bf02ce) (w 0x42400b81650f16 0x76c5b44165905a 0xf0c21c8bd08c67 0x133c33a88a710c2)) (q (w 0x1b4c23f83db00fa 0x6643cb87110f36 0x5f42608193097e 0x1e043ce8033002e) (w 0x1952084c10902ca 0x290c35089a30c66 0x22bc4c441658a72 0x2a1460846a1899a))) (q (q (w 0x28aa416c59f110a 0x56c0ab85bf076e 0x2056071830f102a 0x8dc0d98031016d) (w 0x1b417b8a990426 0x205439c88358626 0x2214225858a902b 0x114c4ce89de8b17)) (q (w 0x14142ee87610b86 0x221e2da876e90eb 0xa7c5ec81b7187d 0x1f7423f87209113) (w 0x225e10982f69123 0x572245c12b0915 0x854293489b80da 0x2fb2455c5dd092e))))) (q (q (q (q (w 0x225a45bc00d178a 0x284441148978626 0x27942e148c385ea 0xe434385be918f) (w 0x55c0378b771456 0x28ac5a1406f81c6 0x37c54d84ad0cc2 0x226a343c06d0636)) (q (w 0x28b41a5489b8636 0x38c08548df9456 0x16fc2d486c291e3 0x12b452546c39456) (w 0x2d5c31944ad8636 0x1d6e357875a91e7 0x243e071831902b5 0x273a0d8c1b50361))) (q (q (w 0x245e2ee85490896 0x245e48b850500e1 0x2cba48ec067016d 0x107a2a0c5410636) (w 0x312436e441f84fa 0x98c13482670fca 0x245e2ee89169243 0x249e2ee84e117d5)) (q (w 0x24a626084bf0f75 0x219a49fca29139d 0x180c08e4943897e 0x41c4c740038006) (w 0x31c001411d82ae 0x19c08381568007 0x20d440a8223131e 0x1544091820305ee)))) (q (q (q (w 0xc345c5832c818f 0xabc06387170312 0x2112301c47d0f9e 0x48c508820301e6) (w 0x18fc29a801c902b 0xc3419682af0b0e 0x180c40a87170312 0x16d43dc807d0db2)) (q (w 0x1dc2a884c108fa 0x47435745359096 0x1bc5bc821300ce 0x48c17a82f702e2) (w 0xcb4333845c80df 0x62452f830d086a 0x1dbc1bd806f0e1a 0x4763bf847d0982))) (q (q (w 0x48c5088b7902e1 0x213c59f877a8c07 0x10f41968643139e 0x1c340c48a5f061a) (w 0x1b3c08e87790c06 0x1dbc3bf807d08fa 0x1dc26085350ee2 0x14d640b8032823b)) (q (w 0x250c0848017023a 0x8041ed8858823b 0x31c17b86d90ccf 0x31e26087b90246) (w 0xc7431e8c1d0fa1 0x1c5c0c4830d065a 0x1ee43e7837b018e 0x130423e85b5055e)))))) (q (q (q (q (q (w 0x5c407988c2818f 0x62442e48158246 0x742cd88150e2e 0x31c2da82af0b0e) (w 0x27d445740c788fa 0x8c36c84fd0322 0x2a6441182030042 0x189442785b5055e)) (q (w 0xbdc100805304a2 0x31c0b6816f05ea 0x199c36740c78bba 0x1dbc091806f05ee) (w 0x10dc49a406f8982 0x1c340c48a5f0612 0x1ca43bb80ff00de 0x2372037c4c10ede))) (q (q (w 0x1c341008189061a 0xdec3bc860314c6 0x1774299806f06ee 0x2c7a037c4c10ede) (w 0x22427086cf07b6 0x14cc54c88711482 0x14c12886250cba 0x1bc0b682f70402)) (q (w 0x177406387710ede 0x250c08480170982 0x1be29a884d023a 0x1dca063c5dd152d) (w 0x644364411d897e 0x48c2c542038312 0x154458286b5092e 0xc26597859f0212)))) (q (q (q (w 0x5b417a84970d69 0xabc184cb2f0612 0x2e7224bc94308ae 0x180e2ea85d70a3e) (w 0x250c22b83090a65 0x1bc29a84970ee2 0x3dc57581be80df 0xc2607880f517d2)) (q (w 0x30fc24bc1e3036d 0x246417a888b0262 0x209a32ec4bf053e 0xa0a333c70f0312) (w 0xed41d78a231296 0x5c44b280e5095e 0x1ac090815702ba 0x276c14b872d0eb6))) (q (q (w 0xb3c0ed82cd097e 0x1e4235ac0f701ea 0x5c33386b50b62 0x13043c280330212) (w 0x162a35ac06f0612 0x162e2d8879108ce 0xc2425f80330d6a 0x23a40b846b580de)) (q (w 0x3dc4ed872d0242 0x16c4333879109c2 0x13043c280f50bba 0xcc25f86b50b16) (w 0x42400b806f0612 0x14c41ec899880df 0xe0e1c186208ccf 0x18862ee853b135d))))) (q (q (q (q (w 0x1dec35ac5b50fa1 0x1b6240bc269102b 0x17742da82af0c6e 0x1b3c62485328c6f) (w 0x205c31b8771104f 0x1bc00b826704c6 0x14f414d86ae906b 0x13842848803101a)) (q (w 0x141c1a585dd133a 0x1b5a310c6210bba 0x9a43c787d10cba 0x16ac166465d81ea) (w 0x245c36846d781ea 0x197413382630dae 0x1be00b806f106a 0x237c2df8433021d))) (q (q (w 0x162c019465d9456 0x20d403784bf0612 0x345e180c680df 0x12fc260830985fa) (w 0xf642f187788b17 0x16d43bd876f1146 0x178c02c46d78a66 0x1f443b883d9055e)) (q (w 0x91c11c86d70f72 0x26743bc405985f6 0x263c1ec84530bc6 0x1dec3b78a750a1a) (w 0x1b5e2ee85330b6a 0x14344c784531339 0xf6415785e30f9e 0x1ee43e887710e72)))) (q (q (q (w 0x215a36bc5dd0dae 0xaf42df843d14be 0x11f402c86d7061e 0xee4060405985f6) (w 0x9f443a85530762 0xc3c53a8651006e 0x3062bd870d0d9e 0x1c5c36c830f0c59)) (q (w 0x64406085b50c6e 0x213417d831d0312 0x30440b80588183 0x5c433884d08fa) (w 0x12fc260806f0212 0x2d5c39c40598a6a 0x14ca060c5b5055e 0x3043b88a7516ae))) (q (q (w 0x16429a8311062a 0x2594329405980de 0x162438b40c191ea 0x17d413480c0863b) (w 0x16ac189831d0312 0x5c403b802117d2 0xb340e5829f05da 0x3d417d80f1059e)) (q (w 0x3d45f442ed802e 0x1bc08482ed062a 0x4844b242ed80b2 0x64438786d10a6b) (w 0x15ec3c785cf0312 0x1cb45c481db0d5e 0x276c07b82cf059a 0xcc3c285b10f22))))))) (q (q (q (q (q (q (w 0x16417684c101ea 0x16600b806f05f6 0x34004800f0ca5 0x21d42828ba880df) (w 0xc7c122815885db 0x149c11c8b9e863f 0x16d441345278bba 0x293454285928b13)) (q (w 0x167c5ff888513b6 0x1dec3fa85ab81ea 0x1514361462d897e 0x16c42da862d166e) (w 0x194613482630c6f 0x14144e7892f09e9 0x13042ee84e31442 0x170c4978c44902f))) (q (q (w 0x209e28280f70ec2 0xb3426085dd102e 0x14ec59b483581ea 0x162407a88350cba) (w 0x100c1d8824a906b 0x3409080bd0642 0xa5c04280570096 0xb3432980c1103e)) (q (w 0x276c17080f7059e 0x23d43bd87f501ea 0x98c2d885b5106a 0xcc328826704d2) (w 0x42400b805905be 0x15d45ff40c18982 0x19462b585b50a66 0x1b8a40fc843102d)))) (q (q (q (w 0x18dc110898707f2 0x197429c856b0b62 0x592110c0f5103e 0x27c0c888490cc2) (w 0x207c32e83450442 0xb3c16681cb0512 0x130416f865101ea 0x2aec34e4165897e)) (q (w 0x1404225857303da 0xdec2cf8bff110a 0xe8c1ec8779040e 0x16d4299811d0ede) (w 0x15ca110c4bf0982 0x13d415285010d4e 0x18de2ee84e30fe2 0x19540c486870639))) (q (q (w 0xbec5c485cf0552 0x76c361853f059a 0x215418e45cf859e 0x173c2ec84770cc2) (w 0xb8416f86c30a7e 0xf641ab863707b2 0x1f143718a2105c2 0x164a18ec0f50982)) (q (w 0x2ffc4428a8509de 0x14fe25f859f13b6 0x42c07180df0551 0x27c0c8803d1052) (w 0x288418e82e103b6 0x3d416782cd0a7e 0xb7c0b2862d0442 0x12fc26085b10b6a))))) (q (q (q (q (w 0x8862d1876082cb 0x162413d827d14ea 0x17744db81910d9e 0x287a18ec5330b6a) (w 0x1afc0e188cb149e 0x166c2d185cb0dae 0x178c3bc84e1003a 0x11f418e877b07b2)) (q (w 0x14cc08e876f0606 0xc762da85dd109a 0x3d426082ed102d 0xb3426085dd104e) (w 0x11f426342ed81ea 0x1fe43ee87f50606 0x131e25f84c10f8a 0x16f422584ef03d9))) (q (q (w 0x278c1a545338b7e 0xc0c10087f30a7f 0x21cc152861d049e 0xa962ee86a70d3a) (w 0x14d432984b10e69 0x43c01e8405054a 0x13d428085b90222 0x276c299858f0b42)) (q (w 0x3dc0ed8357098e 0x72c14482ed05c2 0xc7407a82cf059a 0x13042d885dd02ca) (w 0x14bc097403d897e 0xf400b416588ee 0x16416f80330212 0x46c2f4403d8182)))) (q (q (q (w 0x14142ee893e80b3 0x1dd42d587e68183 0x1f2c25f85b50b62 0x257c36e42a5807a) (w 0x23343f285010a6a 0x1ae42e580c1133e 0x18742cd858f0d3a 0xa240da81cb0a66)) (q (w 0xb344ed80f7059e 0x1f9c07a82e11242 0xc0c2da85b10eea 0x4242ee82a50fd2) (w 0x13043de84bf0f96 0x227a084c03d0eba 0x16dc16642a5807a 0xa943e5878b01ea))) (q (q (w 0x16201ec03d0212 0xf5c49640598232 0x117403f808107aa 0x21ba084c3c5077e) (w 0x9ec36942a5807a 0x17741e983db0afe 0xc762d185bc85db 0x16f21eac5dd07bd)) (q (w 0xf444c43d78b1e 0xf7c2cf853287bf 0x101615280f5059e 0x140422e89cd0141) (w 0x1e8c3cc83d5081a 0xdec3d284e30182 0x1e7423e87a10f2e 0x140433344b1807a)))))) (q (q (q (q (q (w 0x163c06083d50f46 0xb3416785330b36 0x1e7423e879701ea 0x10143d384b10f36) (w 0xf43d082a50f36 0x168429f40c1897e 0x1cc42c58533042e 0x249c4ed899715fa)) (q (w 0xb842ee83df09c2 0x30401e82a501ee 0x261a01ec4c1097e 0x151c17640c18a8a) (w 0xbf2152c3d90f46 0x3c61f42ed846e 0x1abc61f43d58d5e 0xf5625f83d487bf))) (q (q (w 0x10163c782070fdd 0xb3a1eacbc307a9 0x3c3ad44b181ea 0x71c2d380ea898f) (w 0x1c0c0c787a28a67 0x167c2f584128a7f 0x162618c8aec8a8b 0xf7e0078bc307bd)) (q (w 0x183a2c4c31b0b11 0x151444c458b8512 0x162c17245458986 0x45c2f9886108be) (w 0x1e0433f867508fe 0xc6c18a84d10e22 0x2262152c2fb054a 0x11fc08b89611356)))) (q (q (q (w 0xad415e87110f02 0xa9457683190622 0x162438842a58f32 0x1e5c2a282a50306) (w 0x110c25f879b0982 0x130c126803d0de6 0x20b447942a58f32 0x71425f889913b6)) (q (w 0x8f450042a5854a 0x110c3ea42e594c6 0x2a144d6431b8e0e 0x226414a84bf13e6) (w 0xb943d0445f95da 0x4222a2c37706f6 0x21842a2845d0872 0x133444c8675114e))) (q (q (w 0x42623e879f0e5e 0xf4c1ec85f90f45 0x218439383be8b13 0x16242658675114e) (w 0x63436988990a8a 0x11f4221845f0212 0x13043cd809b0f2e 0x1bcc3d385dd097e)) (q (w 0x130c126803d054a 0x15160918a3e8137 0x55c0ae843101d1 0x8ec14e80750b13) (w 0x48c18982f705ea 0x1d60e385dd0986 0x13043cb85dd0211 0x110c3d384bf0f36))))) (q (q (q (q (w 0xf43cc845f0de6 0x60c15284c3049a 0x1e6422f80750e22 0xf415286f30136) (w 0x22fa03ac4c3049a 0x22640ed899312e6 0x115203ac0750bba 0x1abc450409b8b5a)) (q (w 0x1f141ed86e28213 0x1e4c10387f28307 0x117e0e28632854b 0x162e0068009178d) (w 0x24e22d5c3d90ded 0x7ec27b45ad84d6 0x110c3e845b783b6 0x2d8c3e745b98e06))) (q (q (w 0x1bc422187868b9f 0x4845ee81b08bd3 0x6c22fcc17502f2 0x17e64ed85f901f6) (w 0x183e0d881e315a5 0x153c2a683b10491 0x153e07d89e88493 0xfa30ec3630dd5)) (q (w 0x18b605b80bd06e2 0x5ea319cc030dc5 0x194609a8637812a 0x2aa1bac1fd06e9) (w 0x93447b40ab8032 0x197607a8bf08cab 0x298a333c55912dd 0x4ac44b46878abe)))) (q (q (q (w 0xb962af82e48257 0x304a36bc5671071 0x15745e746eb8976 0x141e2ac85068e4f) (w 0x30f2295c4bb0a55 0x654614472f8326 0x1d6e2af899c8e6b 0x1aa206ac0d51775)) (q (w 0x159c2c146a98526 0xb1e2ee82c68b07 0x140a250c4a112b1 0x159c5b744e789ce) (w 0xe9627483a48a07 0xb4a274c19f1871 0x12ec41242d38972 0x12862d284a08ebb))) (q (q (w 0x23ca3c3c55917f9 0x9ec2a4479f838a 0x205e2ac89b68a93 0x2cea40fc3db0781) (w 0x3e40d94825868e 0x8f417e482781f6 0x20b608b8a769053 0x20d62e185a908a9)) (q (w 0xe061c0861b0c2d 0x285a30dcb970c1d 0x1af2224c4d70892 0xa740da46bd87ba) (w 0x210e2978c2a9073 0x96a35ec26b0d79 0x218c5a548499682 0x45c23f884b967e)))))))) (q (q (q (q (q (q (q (w 0x215e03e882090ab 0x18b229bc0870a6d 0x1b4a11dc25d0476 0x644008485d831a) (w 0x63c378487595de 0x6544b548978f02 0x230e0cc8882913f 0x237623e8a0509a5)) (q (w 0x22da46fc3d91639 0xf82479c2f7062a 0x84c45b43e1833e 0x48c55248b791e6) (w 0xbd41008ac891e7 0xa740d948f785f2 0x19ca48bc2f705ea 0xcb2339c1310246))) (q (q (w 0x21743794921958e 0x1e6c5da879690bb 0x158c29b492d8f42 0x24d60c987448a6f) (w 0x19f239fc05b0e7d 0x2c9448b805b0016 0x245e52b89169273 0x24fe00583930cf9)) (q (w 0x2a1a06ec0dd0d01 0x36c2cc42b98572 0x63c363468181b2 0x108c1a549598322) (w 0x1c440c386d292b7 0xa2431142038406 0x18de09b86368c47 0x19f24aec3891771)))) (q (q (q (w 0x11b233ec00b027a 0x2f7c20349618712 0x257609b895c92df 0x25ce1c4813d08e1) (w 0x11b24b0c9610731 0x19f2236c3990726 0x1b1428b467d871e 0x1af603e86bc9303)) (q (w 0xe62363c1850d8d 0x1b221ccc349082a 0x1b9a364c1810316 0x2b3c0bd46c78d8e) (w 0x263607988e49317 0x23e24ccc26f0bc5 0x1f443ea899d861a 0x135a4d2c7170f9e))) (q (q (w 0xc344cc49ab8336 0x26be0798b149333 0x26de3678a6d0ed1 0x16721ccc8fd0731) (w 0x87c0d949bf826a 0x278e5948016939b 0x1b1a4f2c3030be1 0xf3c3bd46c78d92)) (q (w 0xf3e3bf87790e1a 0x21621cac3a90729 0x2712364c37b040e 0x1e843cb87a70a62) (w 0x27163d187110f36 0x17c232bc65711f5 0xc1e1bd8117060e 0x27024f4cab90f35))))) (q (q (q (q (w 0x218c26549c184de 0xd141a384ae90c7 0x27b62d189a093d7 0x256437e818b0db9) (w 0x27c60c7873c92b3 0x145c050834d1479 0x229c36288cb163a 0x14c41ec86b90d7e)) (q (w 0x2d2a050c37b11f2 0xf2235fc8f910ca 0xdec4a748658a62 0x27ee180873293ef) (w 0xc0608b83010be1 0x1d424fec27904bd 0x9a41944751868a 0x256442e879c8653))) (q (q (w 0x1a46103869090bb 0x14fa40ec81d0f45 0x160c00b453f87b2 0x216e42d8c0e93ff) (w 0x281614d820d0d5d 0x2d2c021807b0005 0x229c43083c108ba 0xdec1ed84cf0cea)) (q (w 0xbdc50282f48007 0x1ee0f0808a8087 0x88a045c8230d6d 0x1aca502c06700da) (w 0x235c47c4a098e6a 0x159c0eb856c9423 0x284e2b38b528adb 0x3242dc85b11f1)))) (q (q (q (w 0x65c4794a178256 0x63c16b880e9447 0xff40ce84da944b 0x4265e1810887fb) (w 0x289e094805717ad 0xb240da801f04c1 0x7c5f141b5853a 0x23162ee88c4945b)) (q (w 0x1a1a51ec1170be1 0x8cc273421b8436 0x1fc251fc5730ae2 0x1e92521c515164e) (w 0x6544b14a4d84d2 0x123423e87210fba 0x294e2b38016949f 0xe9252bc88f09a1))) (q (q (w 0xd6c1bd823508f2 0x15c405189f5167e 0x17f442783c30782 0x190c32288a71196) (w 0x2704137863d0c82 0x2b413f435b85ae 0x90c25c83cd09b2 0x1d7c36b8a350cce)) (q (w 0x138c58b89871296 0x2434517844707ea 0x1564157877d139e 0xfd406040ad8a0a) (w 0xfec2a389868183 0x268452285a90b2a 0x2b451c80c1121a 0x98c4ff40ad8a0a)))))) (q (q (q (q (q (w 0xd5a060c32d181e 0x15b42268ab3004e 0x76457e43a5931e 0x2ca451681b500aa) (w 0xb2c5b482370486 0x77c2b38ab30b06 0x6744bd85be836b 0x1d94319862683b3)) (q (w 0x9bc1678ab30396 0x2f2437182af0efa 0x764322c7a50c4f 0x2b43fa85c30a02) (w 0x1fd4280864483b3 0x24942fa4645815a 0x165431988690a96 0x72c0ed876513be))) (q (q (w 0x11341678ab30b7a 0x9bc3228ba9121a 0x1e940c580ad0fea 0x1c1437182af0efa) (w 0x94a322c1d908a2 0x72c0ef87650c66 0x290a3afc2af0efa 0x9441e183c1069a)) (q (w 0xf0e3af87c50c66 0xc3458381cb0be9 0x9a43fc81810c9e 0x269c3908077010a) (w 0xfdc4e981790eca 0x19140ce875d0a9e 0x114448687050f4a 0x1fd4157877d03b2)))) (q (q (q (w 0x1fc20ecc4bb015a 0x18c41738207132a 0x2ca43b28c0f0c7a 0x15c0c087911176) (w 0x2143908115026a 0x2b43fa87350b3a 0x3ec07c864f0976 0xabc3be80f50e0a)) (q (w 0x15c428083c285cf 0x202445388cb12be 0x2f243e2863d0c82 0x16221e1c6e304de) (w 0x65c029804905e2 0x1e443908135151e 0x193c07a8a33061a 0xbc617d80fb01f2))) (q (q (w 0xd2c43483b10bb1 0xfde4d38b5b17be 0x14344c7892f09f5 0x23dc45b82c90c8b) (w 0xfdc0cb81631176 0xbc43fc899509c6 0x18cc1e18c0f05f6 0x3ec07c864f0976)) (q (w 0x62c05687f504de 0x3d438282e70dc6 0x58e157877d03b2 0x24c5b388cf1651) (w 0x5c2b381df074a 0x193c05682e702c6 0x1df40ec80fb01f2 0x2b645287a5055e))))) (q (q (q (q (w 0xf341aa838f0c9d 0x25c20b1c4bd0aca 0xbec17b41d9897a 0xabc2c1877c85cf) (w 0xabc559877c85e3 0xa1c05a817686ab 0x2bf448185050982 0x15c02d86d71426)) (q (w 0x72413084e3046e 0x193c2b381df0126 0x1df41aa80f901f6 0x2a0a178c2f1055e) (w 0x2d843b043558aba 0x165414082af0efa 0x27321fbc23705e2 0x16dc27e84e3004e))) (q (q (w 0x7ec5b482cb053a 0xabc3be83f7038a 0xb64185841c87ef 0x2064607824f03ce) (w 0xfcc39087f5149a 0xabc3a387ed0682 0xc2e17887650f4a 0x1e44207867d0fb9)) (q (w 0x107430b82ff0bca 0x93c0f382d91846 0x99c4688079065a 0x198c21d830b0dc6) (w 0x19fc33a880510e6 0xf441e9834d09a2 0x1ed43f684c10e7e 0x2b43f382af0e8e)))) (q (q (q (w 0x80417887650f4a 0x16c02b80530082 0x59c4ca40798fa6 0x138c10f845f0c5a) (w 0x1d9403c863315fa 0x3ec1fb80ed05e2 0x1c14413804d00a6 0x1f4c05680f516ca)) (q (w 0x94203cc2af0efa 0x1fd452683d914ae 0x2bf4271851f166e 0x1d9405687e70f8a) (w 0x1b8a076c20105e2 0x944185816784ce 0x134433f880510e6 0x3b4260873f07a6))) (q (q (w 0x1f4c3828b6500f2 0x3ec41380f500ae 0x1f9c157877d07ee 0xbc43b287a5015a) (w 0x59c12740798402 0x19fc40288730616 0x130439f83d309a2 0x1d943d280ad0fce)) (q (w 0x3b602b820105e2 0x273c283809b1051 0x1b8c3fa8b370ec2 0x2b41318267149a) (w 0x26e17887650f4a 0x14144c38a391051 0xf6452787f50ff2 0x134426683d30306))))))) (q (q (q (q (q (q (w 0x26c1278625109e 0x2d940ed80ed0f8a 0x3d402987d30e0a 0x1d9405687e7104e) (w 0x1e40e5820105e2 0x1c1203cc2af0efa 0xabc3be818f01ea 0x26e3d280ad0fce)) (q (w 0x3b615780f50ef9 0xac416d82330839 0xcbc19685cd02cf 0x19e440288731196) (w 0x29341ec84d10cfe 0x15942ac87c50fea 0x3b438287d316ca 0x1d1c3f6820100f2))) (q (q (w 0x1e9405687e7055e 0x1e604d82f10eca 0x21cc19781670659 0x1cd444840ed900a) (w 0x2143e284c102c6 0x133437183d307b2 0x2b43f3893309a2 0x20c2fd861882c7)) (q (w 0x1c2c2e680151846 0x21cc076824f04a2 0x56402832f05b6 0xbec3d28ae91175) (w 0xbc03280a68107 0x16b41f184e7067e 0x55c15f85ea805f 0x19c076c58902ba)))) (q (q (q (w 0x48401786e3032a 0x6ec2fb80830282 0xb6c17d80150452 0x232c197832d0562) (w 0x19fc33c88050c02 0x1d1c3f68a4d02c6 0xbc43b287a50fce 0x10438280790136)) (q (w 0x2d9407c80fb0c9e 0x1df407a80ad0fa6 0x1e7c2ca4015855e 0x5643fc82bb062e) (w 0x15ec4988477149e 0x65403380ed05f6 0x1df43d287e70242 0x2b43e98b65055e))) (q (q (w 0x2e6c3ee402f810a 0x1c84041893108fe 0x1e404d87a50fce 0x2d9407c80fb0c9e) (w 0x156407a80ad0fa6 0xabc3be80150fea 0x90c0ed827e8083 0xdb41b3850f09fa)) (q (w 0x273c21584551632 0xbc4020802f0ec2 0x3e407d864f0136 0x14142ac80f5015a) (w 0xabc3be80150fea 0x14e429e8070805f 0xffc1f9899f09c6 0x99c59b85810dc6))))) (q (q (q (q (w 0x1564282802f04c6 0x1d943d280150fea 0x15644a8401585e2 0x138c4c98594805f) (w 0x141429c85471472 0x90c0174041930e 0x1d7c1674079930e 0x60c268867f10e6)) (q (w 0x1df400a80ad0fce 0x1b8c13388bd055e 0x20e3d282f10eca 0x76c2ca827b0721) (w 0x28d449784e309fa 0x14142ac82af0efa 0x2d6413d85948137 0x26e282809b083e))) (q (q (w 0x58e1f3842b0ec1 0x58c02089df0ec1 0x2ea4510809b0106 0x1df44e785590a0a) (w 0x1fea020c015055e 0xcfc041c2071466 0x139c20e87910d2e 0x7c41198be90c16)) (q (w 0x21cc197832d0562 0x16b4385867f100a 0x1df43a387ed1266 0x1e9405687e7055e) (w 0x1043fa8a4d002a 0x1f7204dc2f10eca 0x7043fc863714fe 0x1e442ca829512ee)))) (q (q (q (w 0xb3c5f481db03c6 0x1f9c157877d0982 0xbc43b287a5015a 0xf8c04d843d002a) (w 0x2b43f380410fea 0x22ec03b85f482c7 0x2e5c5d9819302f6 0x1fd452687a50552)) (q (w 0xb3417887650082 0x1df400a82cf0396 0x19443274167855e 0xb3c0f1816701e2) (w 0xabc3be8b650982 0x29a078c015015a 0x8041b1824b00be 0x7c417d841d147e))) (q (q (w 0x232c197832d0562 0x14bc40288730c02 0x16b4385867f0cf2 0x17e11383e31266) (w 0x71c02f80f10fa5 0xabc3a387ed02c6 0x1fd452680ad0fce 0x1e9414186e30eca)) (q (w 0x28fa053c2f10082 0xd840f888090d3a 0x1d1c16786270ebe 0xac400a82af0efa) (w 0x29c1e1832d065e 0x2b43f386e307c6 0x1d9402087f5149a 0x26a053c7a505e2)))))) (q (q (q (q (q (w 0x1b8c14180a700be 0x1f9c15787470fda 0x1fd452687a5015a 0x17e17887650082) (w 0x14c43fc88350ba9 0x293405682df008a 0x1d0429782f10eca 0xb7407f80830f22)) (q (w 0xcfc30a86990c5e 0x179c2f6860906b2 0xbec119841d147e 0xcb42b882b103e2) (w 0x201443988cb065e 0x1344280867f0cf2 0x1df43a387ed1416 0x1e9405687e7055e))) (q (q (w 0x1043fa8a4d002a 0x139a022c2f10eca 0x13044b8408383e2 0x1141ec87c50137) (w 0x1043fa80ad0fce 0x186c4de87448083 0x1f4c5b2803d0332 0x5405682af0efa)) (q (w 0x106020805f05e2 0x24d408f8b030c9d 0x1c84371803d0a6a 0x63c0c481910e0a) (w 0x1e9417880150082 0xabc3be80ad0fce 0x106464810c802b 0xd52022c1530171)))) (q (q (q (w 0x2304086405f8126 0x4d453440a789ae 0x19c0908158815b 0x3fe1868c0e81e3) (w 0x24fa0a9c13908e1 0x11f422e4163897e 0xa7406982f882cf 0x2c2c477800c81a7)) (q (w 0x1d43ce41838432 0x17740f1897c80eb 0xcc51d873883cf 0x8ce1d483968453) (w 0x2ec214ac253002d 0xd5216ec00d0012 0x104a178c273156e 0x2ccc26c430b862e))) (q (q (w 0x68c26b433f833a 0x65c26b43418952 0x4d445b43558952 0x157413989e686c7) (w 0xb1e0e982c68723 0xea64cf836509e9 0x1ee21e1c26f0ae1 0x84415342918522)) (q (w 0xf4618a8a4a854f 0xf9e14f8be51111 0x165a1f9c90d16a9 0x5a15ac2bd056a) (w 0xdec32b43f79566 0xef42c38b22881f 0x1dc4019813508ae 0x28c0a18460883b))))) (q (q (q (q (w 0x20143008669065a 0xdec1e0865f0cb2 0xf7408a841d0f9e 0x1c5c3cc8af50fa2) (w 0x18720a1c0330246 0x18403184830822 0x294230846315be 0x1804334869d0146)) (q (w 0xf0432f8659114e 0x19343e987cf06f6 0x50c56681dd1232 0x1c5c4228013012e) (w 0x2bd40918131026a 0xcc3d587370f9a 0x1f441ee81150f32 0x82c128801714fa))) (q (q (w 0x8c40f785e70c2a 0x28c05282fb0562 0x21cc300832d065e 0x1e6439b87cd100a) (w 0xcc1ee856b05be 0x1861bd87cf06fa 0x1a5c03280ff0ff5 0xac40dd860b0bee)) (q (w 0x2f52031c235065e 0x28a032c2510402 0xcbc2ff81f100c6 0x1894404863d065a) (w 0x14bc44a875900ca 0x1843538adf0ae2 0xf743cc87370f9a 0xdf41bc83770066)))) (q (q (q (w 0x2832030c37b0f9e 0x2114056821f0d0e 0x23cc49a817501e6 0x1f2c09184bb127a) (w 0x62c0c887170df2 0x1f3c030817d030a 0xcc3cc837706f6 0x18e52885c280c3)) (q (w 0x2965868065859e 0x72c45182af0ee2 0x2b7c2b8852f0a02 0x804439869d04a6) (w 0xf0442c865f114e 0x13a207fc3bd07ba 0x230c42241438976 0x50c01e8b030e6a))) (q (q (w 0x2c0c4df88448287 0x6243e584bb127a 0x60437c87990066 0x243461b41dd8f32) (w 0x7c625d81ef93a6 0x77438b820b82fa 0x2dc418781828463 0x5c439780f3108a)) (q (w 0x48c423808d0bba 0x1f2c0c786f90286 0x1e640ee87170462 0x1e620eec17d0066) (w 0x77436c87cb0322 0x8d609180328463 0x12ec0be80f302ea 0x6143cc42538462))))))))) (q (q (q (q (q (q (q (q (w 0x77436c82530e2e 0x1be40c5879884a7 0x94e0ee86d904a6 0xde630f8a710891) (w 0x12ec56c81071391 0x1f5417d85e286fb 0x3fc1aa88f30f9e 0x11dc24a87c900c2)) (q (w 0x1f441ee837d09ae 0x1d643dc826706f2 0x5d44228077012a 0x12ec4418a8f15ea) (w 0x61437c87170916 0x94c01987990316 0x5f40ee86d90462 0x216c07f87ce83bb))) (q (q (w 0x23cc3cc806105f6 0x1f413581dd008e 0x20dc053874481ff 0x1f243dc80ff01ea) (w 0x12543ea837107d6 0x135c1aa847714e2 0x1b64423875909b6 0x64c1bc87d109d2)) (q (w 0x48c0c989ee814f 0x2b6426c83b30066 0x64c0a080a712ae 0x2014173832c814f) (w 0x11f43ea40ff84ce 0x5740a983170f92 0x3fc33f423188ee 0x8c40ee8799099e)))) (q (q (q (w 0x14c02a87b907b6 0x3cc42280950092 0x50c0ba81770db2 0x1d640c980331106) (w 0x8d405387cb108e 0x29e23e84cc8093 0x56207fc509168d 0x2a84422414381be)) (q (w 0x16d43bc4231810e 0xb1412742358f9e 0x94e4028873065e 0x14c43ea8315165d) (w 0x71c14042c58a5e 0x1aac26942e7838a 0xbec18b884d014e 0x21321bec1dd008e))) (q (q (w 0xf6459f832708fa 0x130437c87b9158a 0x9343b881dd007a 0x27544c543278f96) (w 0x1f41ad44118446 0x159436c85570f72 0x23cc2ef86f9032a 0x1eac3e883270092)) (q (w 0x1f2c023877103ba 0x1884502858886b7 0x1f436c81950c56 0xcbc31e880904a2) (w 0x130437c87b905ae 0x115c1ad88b3007a 0xbd414d8a99049a 0xbdc10082530cfe))))) (q (q (q (q (w 0x7743b88047055e 0x1ee416285cc86b7 0x159411a84110fa2 0x2e6c02489951166) (w 0x1f2c1ad87c9097e 0x80412986a7049a 0x1dc402382af05ee 0x12ec511404983ba)) (q (w 0x2982024c0470092 0x8d420886d9058a 0x26540ce819b0fa2 0x12ec3dc8aa51166) (w 0x1dc415782f7114a 0x14bc2b042c5808e 0x2cfc2e688fb08ee 0x159411a87b907b2))) (q (q (w 0x22cc2ef89950fa2 0xd6e3b882af03ba 0x219c23f83270d41 0xb143e5835b097e) (w 0x19fc35380490e2e 0x77417b820104a6 0x12612680470ee2 0x1c5c23f8b3f0d41)) (q (w 0x130443387b906fa 0x1aec3e5835b097e 0x213c32088cb0c7e 0x77417d832d0c86) (w 0x269c23b89a484a7 0x1b640ce82d509b2 0x1f4425d83d307ba 0x268c4c888ac858b)))) (q (q (q (w 0x23ec29785010faa 0x8d416285710ae6 0x1ee445989950fa2 0x232c12988a50976) (w 0xcb431f86410d76 0x1dc415781dd05f6 0x167c2528b3884a7 0x121c42d42c58826)) (q (w 0xb144268327861a 0x22cc4ca87d1046a 0x1dc415781dd0976 0x4e443381230e2e) (w 0xb1602382530092 0x159411a884b0f71 0x22cc2ef89950fa2 0x2624266435b83ba))) (q (q (w 0xcbc4578643109e 0x1be43dc82d7144a 0x11fc1ad803d0982 0x1c5c43382c50f96) (w 0x12408a81230272 0x774023824d04a6 0x22f426640498ee2 0x86a129c8610cea)) (q (w 0x2d2c23087cf06ee 0x22ac54e87388437 0x19d2162c4e1185a 0x14bc26784dd1302) (w 0x254c59b83d30752 0x117420481031862 0x1ee42b381dd06f6 0xb143e7435b8a0a)))))) (q (q (q (q (q (w 0x94c10d835b022a 0x1c5a129c7b903ba 0x11f423f87d50616 0x176c17a42c588ee) (w 0xbec08a85c30b7a 0x2014430832d0436 0x73433f86750a02 0xb1412987d1167e)) (q (w 0x2e6c26088670f72 0x5c43b856703ba 0x1dc415780470092 0x5c43b84bb0f96) (w 0x8c1ab40498092 0x86e01e8454839b 0x1243cc4253914a 0x16841298a288093))) (q (q (w 0x201c00e898f06ce 0xabc27089950abe 0x1812129c50d0ee2 0x98c456879916da) (w 0x9a43cc42c58a1a 0x2c64185c7d105eb 0xb1413184bb0436 0x12400b82530bba)) (q (w 0x16f2129c771055e 0x1dc415782530b42 0x22cc18542538a1a 0x94e024801704a6) (w 0xf2c011892f131d 0x21dc281856d04be 0x7140e182530ace 0x702129c04904c6)))) (q (q (q (w 0xa6c5d289a91116 0x1afc3dc42c58b46 0x8d44338091090e 0x228c42681150276) (w 0x211441187170842 0xbec1898247062a 0x8342178231010e 0x1b6403d82c50e72)) (q (w 0x159c024826304de 0x1dc415782530f32 0x15ec1c84091808e 0x27b42118aca858b) (w 0xec416287390206 0xc2e2b38b3712a6 0x13bc1abc08d04bd 0x9bc36c8091153a))) (q (q (w 0x1e6443b830b0fa2 0x11c3b882af04a6 0xd6e2b3804904c6 0x211441186810841) (w 0x21c189831509de 0x834217823104b6 0x1b6403d835b0e72 0xc2c3e8826f0122)) (q (w 0xabc2b388770f32 0x12413180470ee2 0xbd4024408784a6 0xbca048c087002e) (w 0x2cdc2bd882907ae 0x2443e888af0f0e 0x11c3b882af0e72 0x21c129804904c6))))) (q (q (q (q (w 0x22bc5d286348123 0x161c17a829b038e 0x21c00b8091153a 0x1dc402382af0092) (w 0x1265158884808f 0x21a2043c4bb0079 0x21b2048c1a506ba 0x83626a85d70b52)) (q (w 0xd4a118c47f08c1 0xd940e64253838e 0x75c07f825f09f2 0xde207fc55d0a12) (w 0x277c4e741a18342 0x16c402341cd8ec2 0xabe2da804684b7 0x1daa17ac44309a1))) (q (q (w 0x45c118430b94da 0xd4e27080c68463 0x1f421adc1df1439 0xdf63fa83798b62) (w 0xe463f984870e39 0x93a1e5c5650799 0x9dc54f424f84d2 0xcdc28b87b0879b)) (q (w 0x17bc2e643d78666 0x4ec36588d48823 0x1044607441d8016 0x67e0cf8b428823) (w 0xbda20fc1971245 0x2ba218bc3170246 0x5240224449843e 0xa7c0da86ae808b)))) (q (q (q (w 0x17442f541498526 0x117e2d88014836b 0x106e213899b0835 0x1e62213c26911f5) (w 0x9a444c44838b62 0x26242dc85010ae6 0x12941e8448b89a2 0x129607d883887a3)) (q (w 0x138c269c55915a9 0x273a273c2c9053e 0x14e45ea838b07da 0x73425284e7043e) (w 0x238a0e6c29f0526 0x864130421f897e 0x1f921c5c0950ad2 0x121c4cc43ed8b72))) (q (q (w 0x1f5438b86d90f92 0x117c45787cf0f32 0x16fc2e884d507a6 0xf9456d44e7853e) (w 0x1304547859d09ce 0x264c1b18135012a 0xa7c271856509ee 0x216a1f2c4a50592)) (q (w 0x1f5438b84e7861a 0x13a645787cf0f32 0x1cd446689d708be 0x153412584f98506) (w 0x5dc0be804f070a 0x84c09a80950982 0x1ac03481a6809f 0x69c27c80ba870b))))))) (q (q (q (q (q (q (w 0x141ba817702fa 0xc4c02744f9826a 0x5dc1c2805d06c6 0x84c04a81350982) (w 0xe1402e83c709f2 0xd8c357821307ca 0x159427f84f71326 0x130404a81770716)) (q (w 0x3d40e682c90526 0xa7c27184a5026a 0x142ee8afc809f 0x774274438589c6) (w 0x275c466845f0717 0x1abc463821307d2 0x138c002864506c6 0xa4c16484a5009e))) (q (q (w 0xc5c0d343c7853e 0x1abc0fd8275118e 0x184c12c8917047e 0xe141e382190126) (w 0x141648293053e 0x13c252813501ea 0x9640fd8148862f 0x52625282c90432)) (q (w 0x1d6212cc29f08bd 0xf0403b807d0292 0x257c1ee869d114e 0x1ee43e486d906f6) (w 0x9643e787d10f32 0xc5c2ce80a50a02 0x734164829f009e 0x122a027c4a5026a)))) (q (q (q (w 0x190c2ab88cb109e 0x303c3e584c10c82 0x157c0ee836b0bbe 0x29622482fb08be) (w 0x213c260822f0915 0x190432189951196 0x5260ee87cb181e 0x522117c18f0b55)) (q (w 0x5c052859d08be 0x226422482fb026a 0xa7c02781c906fa 0x129407a81cd0592) (w 0x87c47e81b4809f 0xd8c463841b0a16 0xb24149829d0c8a 0x58c27180f5000a))) (q (q (w 0xa7c25f867d026a 0x1e9a027c4a5009e 0x1f92052c7f704d2 0x18b20a4c557174e) (w 0xb3a0b1c00500d2 0x13c5f441b5809e 0x15ec42d87d0839b 0xbec22f87d50f9e)) (q (w 0x2564042862c843f 0x231a12cc00502fa 0x87c45582cf09de 0x21c00b807504b2) (w 0x23341228aab118a 0x70c109812b05ee 0x12ec09a804f0526 0x4ae0e6829f097e))))) (q (q (q (q (w 0x1d242c9846503d9 0xfb41ec8b5e839b 0x87e05387748427 0x15642a485a10ec1) (w 0x96660c8078848b 0xa7c4a080dd187d 0x13bc18e8bc28527 0x290458442f783b6)) (q (w 0x77c2b38afd000a 0x15d45ff8070862f 0x5c2b385830ef6 0x98c113826d04ca) (w 0x23241fd845480e3 0x1d844e7802f0856 0x1974472426d8ab2 0x5f400286d3031a))) (q (q (w 0xa40138918863b 0x34c11c80d4804f 0x2f5c06a81b28053 0xa4291894081ab) (w 0x24dc00580d301ae 0x34e2ae85808053 0x5ea06bc1b50595 0x144406940998132)) (q (w 0x6d65a887ee81a7 0x54a1bec1350ce5 0x157c5804153897e 0xf1e1a484a0870b) (w 0x227a1f2c49112b9 0x12ec1fe43e9823e 0x1ee2b3807a87fb 0x3c202fc20f00bd)))) (q (q (q (w 0x12ec20f40f1832a 0x35651380d48837 0x2a2a04cc4c10131 0x137c4b0441f8ace) (w 0x11b626f846c8917 0x58a183c487060d 0x12ec19f41638386 0x121e09a8938867f)) (q (w 0x3fa0c1c1350305 0x70c11d40ff84ee 0x83625c820c8477 0xfc404784c10795) (w 0xb3c03184fa811f 0x14340ed84f70aca 0xd5625d835480c7 0x60a1e5c4bf090d))) (q (q (w 0x9c411d41838126 0x28623e80a08477 0x2cdc017824515e5 0xc541888bc2848b) (w 0x175c1da8b2e890f 0x142c243834b0923 0x2d22250c59f0a1a 0x121c2eb44a5896e)) (q (w 0x137e08b871a8973 0x3052274c6a308c1 0x13de231845d022a 0x20fa27cc07d0dc1) (w 0x110c4b444fb8a62 0xc6c23e86fa89ff 0x140e26884cf0886 0x107a283c8970f15)))))) (q (q (q (q (q (w 0x107e23583090a12 0x9cc2bf83a70a51 0x11ae29e8211105e 0x14464748baf04b9) (w 0x1b6a0adc31f02b5 0x1b4436986e510a6 0xee41d68524863f 0x144406343ad8bba)) (q (w 0x7cc16743b98bba 0x238410782608a23 0xbc62ee82f08a3f 0x1f7a28fc5dd0a3d) (w 0x91c357452396ba 0x14a645084131346 0x14d620982471345 0x14e61e08543174d))) (q (q (w 0xc7e36e8557063d 0x14da2abc207176d 0x1774598453784e2 0x11f43e3456184ea) (w 0x6c00c825e8ad3 0xc343c940198bba 0x2d3a2b5c8b90e1e 0x15a43dd45718b4e)) (q (w 0x15fe0ca854e8ad3 0x149629288290a59 0x2e3c4498b990e61 0x30d2296c4c1077a) (w 0x12cc1f8808f060a 0x4dc46d408f8982 0x5f418e852c860b 0x1e7436981870e22)))) (q (q (q (w 0x133429f84ca830f 0x1e740c286dc863b 0x1e5a101c2030e36 0x1e021f8c7a307b2) (w 0x263c292452d8ad6 0x9dc069453f89c2 0x168c4cb801c81a7 0xc40cc810c803b)) (q (w 0x165600e85248b13 0x36606d80d91075 0x169c15c895b0b2d 0x2f0c406834a81b7) (w 0xb1a06dc0db0d5e 0x10c408942b984ee 0xd0449189068863 0x12ec4d545a98952))) (q (q (w 0x16b62cf845e8b57 0xa6c299860305e5 0x2cbc3d245338622 0x17362d880328b73) (w 0x1f022e8c8eb0e29 0xf741e145d7840e 0xa44486820c8787 0x135c0ce896e841b)) (q (w 0x8341de890d09aa 0xc542ec854707a2 0xdec4f0420d8976 0x21a41e883f28523) (w 0x2f640d9420d841a 0x177c5eb8a270052 0x83625d8315041a 0xf4622f80d70065))))) (q (q (q (q (w 0x8ac06182ad1255 0x51c0a2832b065a 0x24d2061c607100a 0xec40174145810e) (w 0x13843404147966e 0xab625584e48457 0x1b9c37e81890de5 0x12ae0c0871a87e7)) (q (w 0x2bfa272ca711215 0xd7447e45d98abe 0x221448685ea86bb 0xd2a2edc59f0092) (w 0x5ca2f1ca8112f2 0x5722f2c08901e6 0x2c03380e90576 0x12fc606896281d3))) (q (q (w 0x2c40ab42bb824a 0x167c24840b1816a 0x16fc219834a816b 0x9a4505443397be) (w 0x6941db89568923 0x12ec04843b789b6 0x179e2d887168123 0x24122f6c093002d)) (q (w 0x289c2b545ef838a 0x14f45ea45f785f6 0x20644288b728a7b 0x17fe16082ae8bf7) (w 0x1806090808502e5 0x2dc40c1821914e5 0x18161d88a008c07 0x134e2c58bc309a5)))) (q (q (q (w 0x1cc20dac6c50369 0x192c31d869b0912 0x2382303c74d0ca6 0x2e3a304c1b7012e) (w 0x5da305c1970976 0x1d1230ac1970976 0xb45d046178336 0x186648084ce805b)) (q (w 0x2122309c1210c25 0x2ef230ec1c303ee 0x177407f83cd0a12 0x1e428283a881ff) (w 0x3fe13b80fe8753 0xbb457682431145 0xe1414b858303f6 0x1d4c44c8bab03be))) (q (q (w 0xe162498bb88487 0x22643a981df1721 0xef452885c0879b 0x10f4298870a8a13) (w 0x61c5ff85c10f4e 0x1e5c1b586d30f3a 0x22d45d5858f0a12 0xa1c2db851103f6)) (q (w 0x226412187a10f46 0x97c1318b29046e 0x1d4c2b381df079a 0x9dc1108aec830f) (w 0x97c5948237030e 0x22642b381df079a 0x2eb457641878ea6 0x22643a9827104ea)))))))) (q (q (q (q (q (q (w 0x61e3a98583030e 0x1c4211bc55f0a31 0x19544104243822e 0x77c06b427788e6) (w 0xf3629783c8850f 0x14262bb85791005 0x14262848bbd133d 0x1424112830f16e1)) (q (w 0x1acc5f9811f02e2 0x130425f807b03ae 0x20ac469812d07f2 0x177404689fd07fe) (w 0x5f41f9872704f2 0x6c1ba422592b2 0x27f41128581017e 0x2342ee817d04f2))) (q (q (w 0x3e4175422592b2 0x1acc08f817107f3 0x2f400d806707ff 0x5f41f9825f017e) (w 0x256404686f90bba 0x56418c89ea8a13 0x38608f80e102ae 0x4840b88b29159d)) (q (w 0x6c41580e10d66 0x2fcc04684bf015e 0x6e12a827104ea 0x1be40be83ff07e5) (w 0x19c0f08959011a 0x5f41f9801b0172 0x6e2848959011a 0x1437c868b05d5)))) (q (q (q (w 0x176400a40af800e 0x56617586f881c3 0x956090811f0365 0x3e4062804d01d9) (w 0x9540b881590cba 0x2fcc00d8261015e 0xfcc284827104ea 0x256404685dd02fa)) (q (w 0xebc07584ae8037 0x2c40ae80e7057e 0x19c25f81c9018a 0x7543168bf303be) (w 0xfcc35980fd00ce 0x5f411d801b044a 0x5ac2ee8959011a 0x2bc1fc86f8815f))) (q (q (w 0x48408f86b2815f 0xfcc0be80af02e2 0x52057c959011a 0xd942d984030c0a) (w 0x2cc345802b0dde 0x2342ee825f11c2 0x12fc00283a7000e 0x5c409181e10982)) (q (w 0x2564046817d07e6 0x6e057801b044a 0x6c015c0fb05d5 0x1be200dc6f9015e) (w 0x16d437c402b8056 0x2bc16786ee815f 0x78c175402b8056 0x1c02015c6f90056))))) (q (q (q (q (w 0x2be100820706a6 0x2bc03b8baf02c5 0x8bc2f884e90402 0x1c1c381847d0606) (w 0xf541bb85410752 0xa4c4cb85950a0e 0x25641f984e1124e 0x1bdc4f485dd02fa)) (q (w 0x117c00d86ed0982 0x12fc01585b50dde 0x2792057c6fd0df2 0xf342ea40b188fa) (w 0x17c433682fb0936 0x2ce103837b1696 0x11dc29a857107a9 0x1c1c2cf879f0166))) (q (q (w 0xfcc28382070162 0x1bbc22f801b0dda 0x1c041bd86f90b6a 0x27a426086f7015e) (w 0x22a058c6fd097e 0x48c5e08545142e 0x16d437780af0162 0x6c37c83f308be)) (q (w 0x2bec1ea40af8056 0xbac2a2829f1782 0xfcc22f81150df2 0x1be2058c0af0df2) (w 0x11ec43f40b388be 0xddc2ca40e788f2 0x19d4282831c81d7 0x2fac075845d10c2)))) (q (q (q (w 0x1c04270880703ca 0xd3437686f70d22 0x1a0c0d780e70872 0xd3c1a880590bc2) (w 0x1be437f86f50dd2 0x161408d81190dee 0x39e4b384ca80b3 0x1e4017827d07a9)) (q (w 0x1c0c2da86ef135a 0x116407383d3045e 0x12fc4f4840908b6 0x39e26086f70df2) (w 0x19941e2828f0875 0x1174336866b0cb6 0x5c41648ace81d7 0x16440058085187e))) (q (q (w 0xdec380823709c2 0x1bba076c6f706ee 0x15c42da83d50f3e 0x11dc23e87071136) (w 0x1be402c80e701d6 0x45405980ed0dee 0x177425f84c113d2 0x10d422e405982fa)) (q (w 0xefa073c6590cd2 0x132426280e7086e 0x141c05980ed00b2 0xfcc05781150162) (w 0x27a42ee817d12b2 0x6c26086f70df2 0x6e37e84bf0056 0x3a2015c0e901e1)))))) (q (q (q (q (q (w 0x16609080f1085a 0x5642a78b8f1411 0x2d400a40af82fa 0xfcc00d80ae8163) (w 0x2be379801b92b2 0x52059c5990029 0x13b45ff40b58732 0x52074c0151142)) (q (w 0x12fc46a40eb9076 0x1e44f684d281db 0x1d603a818681fb 0x8441dc411f90de) (w 0x14a42868a2882b3 0x17742cf81cd110a 0x17542a585da82c7 0x61e5e184870972))) (q (q (w 0x6be057818f023d 0xf520eac4c3007a 0x1cc43698561085e 0x60c43a818f031a) (w 0x63626185dd015e 0x3cc0b882ef0b5d 0x60c41141e582fa 0x21d40f285dd0536)) (q (w 0x754151818d0bba 0x24bc27e418d8536 0x37c085810f03fa 0x2bec21082fd04ae) (w 0x4c43b3855101de 0x1774260817d000e 0xbb40918034821f 0x3cc12f826102e2)))) (q (q (q (w 0x30fc43a81b703c2 0x17745cd8183021e 0x80a01ac18d02fa 0x15444d4808d061e) (w 0x5f42ee8b9b150a 0xd42d1810313e6 0x75426181af0986 0x43e26181ae806b)) (q (w 0x2843bd82790489 0x1b3c18184c10ede 0x8d44268769023a 0x7742da80350bba) (w 0x130c0ea811f0322 0x43e08781d5039e 0x177413a827105b9 0x60e4e28780823b))) (q (q (w 0x11a0c6c5dd10d5 0x1f0a0d7c0330526 0x228c00a41b789f2 0x76270801c83ab) (w 0x520f2c5850551 0x168c00a4211852e 0x8be2d38014844b 0x5211bc5930029)) (q (w 0x138400a42458b2e 0x95e411801484ab 0x5213cc58509c5 0x163400a427d8b1e) (w 0xa5e2cf8014851f 0x5214dc5a50029 0x105c00a42a3882a 0xa7e14f80148553))))) (q (q (q (q (w 0x5215fc5a10029 0x21e400a42a18542 0xbbe49d801485bb 0x5217ec96d0029) (w 0x246400a43519346 0xe664d6801486a7 0x521dcc9b50029 0x271c00a43c7878e)) (q (w 0xfce3668014879b 0x521fcc8070029 0x1d2400a43ff93b6 0x105650080148807) (w 0x520f6c1ed0029 0x29ec00a441793e6 0x10be5408014885b 0x5221dc6850029))) (q (q (w 0x11bc00a44598eb6 0x117e5ec801488b7 0x52237cbd70029 0x2f0400a4479943a) (w 0x121e597801488f7 0x5225ccbff0029 0x2abc00a41038206 0x13263548014898b)) (q (w 0x52265ca590029 0x221400a44138826 0x119e233801489c3 0x52271c9970029) (w 0xe8c00a44e99656 0x13e634380148747 0x52284cc2d0029 0xf5400a42e585ca)))) (q (q (w 0x14664a2801487ab 0x52294c5f90029 0x16141e5438d871a 0x150634080148797) (w 0x522a8ca270029 0x22c00a40438086 0x15de48f80148117 0x521efc3df0029)) (q (w 0x22b400a43a18742 0x12602480148af3 0x521f3c3e70029 0x4a400a435b86b6) (w 0x253 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874194599633979097127),(1,145656971797817566969107077688709546737681),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,96217066496016),(10,1982578),(11,1425454),(12,1004399485672038535),(13,1008889883777048600),(14,16309379253),(18,842273747176317063),(19,1094484123408851079),(20,1094506113641406611),(21,544757696257672149703024844939),(22,673463562802440916150704545799),(23,16174940336),(25,1523798),(26,9298253510467161694241),(29,954875282531164297),(30,123160269013145),(32,4888650034693768823391264420561032),(33,6936818041063652671602),(34,66800826086393288456257672),(35,1491030),(36,139101912375410),(39,102816619585687),(44,66498926686394856798036107),(47,132502896615563),(48,279801955114087981224439193614),(49,15168102569),(50,1044948376603779238),(55,1080962878159519856),(56,1094410447203213357),(57,94907429095762128271794218),(58,123160269086784),(60,16174940333),(61,96768768483463),(65,3874140545991747928098),(67,14966702233),(69,70729060313450380912541810),(71,76170628652453336263655569),(72,139103321661585),(76,113809789468807),(77,207),(80,589297241801150067164601507900),(82,1135039055814598703),(83,12987070831177367224352),(85,114910240563337),(86,129205167079563),(87,123155503128600),(88,139101979770994),(89,124258908258418),(90,579423948654252065701116838002),(96,11806740428032691372064),(97,4828266520858411948027147656697672910753734682),(98,103916131229862),(99,71032730835103358228185226),(100,4317051569790614159411),(102,999887088274022547),(105,132505111224489),(106,8965964399369407094918),(107,12550856870),(108,139104529637523),(109,626471110239488793536271581352),(110,14161469587),(112,129205905178738),(115,12359732910584870133834),(116,139104261390450),(117,139102315233394),(118,8634062630277010899082),(120,990878239617589387),(123,12282175623),(126,1094507215099396264),(127,8892389112049808302249),(129,115461271756914),(132,1139544308468514984),(135,9298253516516891566113),(142,8228058602125911007374),(143,15034212416),(148,846779546565034098),(149,9298163418683137220747),(150,53199119357155448965939336),(151,279807093454708262015361998880),(159,11142189240628413808657),(161,66496823744058005826723980),(162,824254399857770649),(163,16174915760),(164,1080987069696835665),(169,120960977551547),(172,5111761502371808764470017131929773),(173,623988277582909994478114914452),(176,66498926925102680015872140),(177,9335147000266265051316),(178,586850375942205011821372760096),(179,12765709902292852555850),(193,623994323983066660776659091520),(195,76473561196232782132969640),(198,1004403334030155946),(207,65289410557456870878118033),(208,1085491220153868441),(210,1013431976714248337),(214,52174511276858908223245567086349860904),(215,133605831163990),(216,100615112966278),(217,94018043199622),(218,1022611016632481673851699683375),(219,8855364976076176875535),(220,155186539079191546771280519075977541050402),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,129204361674891),(230,1099011914909606109),(231,12282355865),(232,1324087979945549830),(234,129758144053362),(236,1794255),(238,704545),(242,837768498751094899),(243,1017936123614609543),(246,1099002568523808882),(247,1013431972687749265),(248,123705796829329),(257,123155772473377),(260,41875225666782005104206695762565955729),(261,123705595404321),(262,1139534413333717165),(264,100617462112370),(265,72543814246047864993816657),(269,8265145767050023076014),(271,871577494217983975580150186016),(272,16309428405),(273,1053937981860438154),(274,16443154546),(276,1139531663547891798),(277,133606434627731),(278,1067475172176052429),(279,139104664068210),(280,12765583798203610259485),(281,995415378242396298),(282,15704965226),(283,134155586912370),(285,589312355587743259894876323974),(289,702611573944311835),(290,134154512908402),(292,76171182140358783877128334),(295,11142342363015744405542),(297,1139542662825083061),(298,15772442738),(299,842271545871089778),(300,133606837854381),(301,1491059),(310,16174678168),(315,747788326878253699332397555759),(316,15705333875),(318,134705409581170),(321,131953275027600),(322,15571026037),(323,12550856879),(325,8892344075504785293469),(326,32340979549718945017839630),(327,134705409843314),(328,279807093823638640440621006862),(329,1094498968896233655),(330,1360182748199043086),(331,16980549746),(332,846779546430816403),(333,139104664330354),(335,102816619585650),(336,100617327632498),(337,120410819158130),(338,9298212957725321977899),(339,8781708621217057087630),(340,120410684416114),(341,34156139369260888915304480),(342,1139544310683238557),(343,1490999),(345,1974491),(346,133604757184693),(347,131953610063959),(348,1085490118025142441),(349,120407261945991),(351,16443416690),(353,1925345),(354,132503701938349),(355,1004403334030155945),(360,133602945056915),(361,1013431426086076573),(362,1013431975908999325),(366,118758799892594),(368,1646745),(370,129206173671538),(371,131953543487662),(373,100065759387672),(374,98967926169768),(375,8338928240844812271730),(376,8892375601248845799566),(378,12986944724889504055321),(379,1094499516303114407),(382,8670811988389457387634),(384,27808651491859996669722653),(386,120406926213184),(387,37782879876059936313393181),(388,71032620132114319019442344),(389,3691708067030527729892581951406097),(395,8338856165106819391661),(397,1134990677303369817),(398,106394327247843223807918159),(399,41875550200192758055287337251053502480),(400,138551150198940),(401,9335151509361906786461),(403,309519165923762277076183547933),(404,11806425149670160793647),(415,123709823811729),(416,9335065933273478963345),(417,8855364996965891448886),(424,139104060407922),(425,842273746773524594),(426,139103322177693),(427,1071953480082833553),(429,102816619552882),(430,8302034753797307441297),(433,1139513522344231051),(436,130857051955366),(437,1949921),(442,128103306305670),(444,16107069552),(446,102814740168732),(447,6973711533059362496566),(448,10884056434532260864010),(449,1364649517542621226),(450,1139534415481356442),(453,76170960761372615335657519),(454,1017933924591100018),(456,9298212941231439978587),(458,1053963823470985419),(460,115461003321458),(463,1504253408134668358),(464,1139534965170143346),(465,139103992987762),(466,1013423178138378409),(467,981899631557959818),(468,1085498367248285869),(470,1058470172212961421),(475,68010268644528311810269325),(476,1139540463198052466),(477,15975704609030874193934),(481,13577312604387052888081),(483,9335133493865563725938),(484,109411771653779054783848495),(485,66195625441946407068024947),(486,132505648406642),(487,41875550224940676663520618621694238746),(488,16241844390),(490,1004401684494221426),(491,199027308986435),(495,981883686357368946),(496,56825306493165181198278795),(498,123709756645515),(499,8043622689883399733362),(500,999899733127487633),(502,1080987066072694873),(503,1085491220020134095),(504,1080977166776803392),(505,132506252386418),(507,12282150958),(508,129208187142258),(509,132506252378321),(510,123709555286161),(511,12282126450),(513,124259646742642),(514,8855491099955487432747),(519,309519165923762285324668370958),(520,279807093454649707523289243680),(521,139102986403954),(522,129758144315506),(523,14496997490),(525,123709823721629),(526,70730351788226114403811475),(527,596758131666388395859606143151),(528,9298001285247925452954),(530,121510666330258),(531,111225787599529898595065903),(534,124259378307186),(535,129207180632178),(536,8154433775207860871304),(537,118761283223701),(541,9298240006266491060338),(543,1945599024791339022),(548,129205234262155),(556,1058473469606953074),(557,76472749431392302233903218),(559,102816619225202),(563,139100838666354),(565,72846562340426266547970221),(566,8191345281055680200843),(567,846779546565165170),(569,927820692370874383),(572,102816619479154),(573,102816619503730),(577,942144),(579,139104060145778),(580,20771479611373918284407259527203119136),(581,8634076146574324023435),(584,279805884528870633537433624608),(587,1022417731935420554),(588,121510733349021),(589,3481963),(590,76171182144862937690120394),(592,9335147004114824233147),(593,1071953479478657070),(594,8892344074405139906772),(595,819738701575430231),(597,8264843959344669401113),(598,139101979648157),(600,12282282137),(601,76170628670473784838586524),(604,16980443250),(610,8338874179505261527154),(611,100617394946216),(612,8338770595064497520754),(613,8670816494190054449266),(617,132503232151720),(623,8264843959346414444571),(624,16980312178),(625,124257096343666),(626,1013431975909327005),(627,309519165923766780675810918429),(628,1032495794575179479632694444058),(629,15100805273),(635,856711332602670283501880361034),(636,129206173646962),(637,309519165923789306921090285597),(639,240186664709775268365698596889),(641,871585958027008451779867836448),(643,1008908581313396769),(644,129204361699442),(647,1085498367919390921),(648,100617193595030),(652,134156190892146),(653,132505379938449),(655,70730388533078430749868174),(657,9298212975317508284491),(658,8781708649256550039720),(659,71335294344913888814252206),(660,8191178615430317162610),(661,132506252443793),(662,1135009371148230714),(665,76473561196239931038982325),(666,139104530170029),(667,1058442131310518411),(668,827011653689239581708784320526),(670,1085496716369961130),(671,8966189605741269696692),(672,124255217016946),(673,12322934001327489499150),(674,102816619602077),(676,1085498366308491409),(679,999899733328797831),(680,846779546564911218),(683,109411734719758510718410799),(685,122606016217116),(688,1004398935513636999),(692,9298140911124588765262),(693,1135009371148263485),(694,13288988841),(695,1445717610041507888),(696,1139544311152943261),(698,128105319366710),(699,842273747041992818),(700,139103791939698),(701,16174784685),(703,999899733127471239),(705,12282364079),(707,15772442679),(708,7969682573058819367047),(709,98967590600871),(712,71939757254709658328088714),(718,123705394077835),(724,626471714886888559583406825617),(725,123709823844505),(726,16980549719),(732,1139540460714213440),(739,120960977551514),(742,1523827),(743,1053965468308422745),(744,927827290380279867),(747,8634004010904221769771),(749,139104530178252),(752,14351864145614343323654),(753,133606435135692),(754,8191075029340084379783),(755,10469924892),(756,837753100084912186),(757,134155452784792),(758,9597706286),(759,131953543487632),(761,3547451),(762,19647258394225192422604814),(763,76171292577585963893006397),(765,279803768576604373966018437152),(766,3481873),(767,55),(768,8191075030989150494859),(769,71937986137568610587074694),(771,41875550224929795667250472380984057888),(772,589330189235948041871939485834),(773,123707340333203),(774,120960977551517),(775,12282118282),(776,999895335282360465),(777,999895335282385035),(778,123705595478158),(779,1013431974231228569),(780,34155991763780352531103776),(781,122058072916106),(782,71939720392737911536476329),(785,11585361481450796834863),(788,810744151671103634),(792,3383611),(794,8633923006042299809964),(796,1360178899908419598),(797,80273610948675),(803,14942313105852063088706),(804,8781636581217151434894),(809,1080944184179867760),(810,131951059410991),(813,3481935),(816,139103053611165),(819,132506319249577),(820,3416411),(823,3514715),(829,3023201),(836,1013430323420307610),(837,100617059188874),(838,34156139382775536758947882),(839,3416427),(840,264948790484262719457119920175),(854,11585118278274758623261),(856,819738705199775887),(857,684627416971264024),(858,16107044919),(859,8633918497494601515146),(861,3416445),(862,37783101309046414865981457),(863,309519165923766794971609792538),(864,14497251532),(865,16980213913),(866,3383659),(867,702645114417717281),(868,264946674421302480245042307086),(885,123709018415257),(900,34156139261156903793066016),(914,2974049),(917,549701901440111325013126791222),(918,837749804301860922),(919,86321931640974),(920,80273610948672),(921,23878683284360327426474001),(922,122056327962763),(924,98967590600790),(926,1008886590141939808),(930,999899733328871577),(934,1134987379708313724),(936,1008927827197239452),(939,9298239962829606625341),(944,1999089),(945,851282596369686674),(1022,95667176218673),(1023,12322934001327489499206),(1024,14832836817),(1025,71939794188743398680805580),(1026,3547457),(1028,3383599),(1029,2892091),(1031,279803768724178326555694850080),(1032,119311240405195),(1033,32644945066126123295170586),(1034,16107618416),(1035,72842392754699580916326432),(1037,8855419025868775497821),(1038,1080949679992578107),(1039,12322861933837510909966),(1042,1008923428546789520),(1043,100616790794378),(1046,29319808829438023770046493),(1048,139104596893867),(1049,19647258443765338347929626),(1052,842273747645841542),(1054,8302034746649273958553),(1056,72846045714492014896480400),(1057,6936768500368373817357),(1058,80273610948694),(1060,71939720181063231424790694),(1062,16912924796),(1063,3514721),(1065,309514329630138468605683433504),(1066,279806791223248854758038175773),(1067,91277847339953085911261201),(1069,309519165923766780676683456544),(1070,123155504037921),(1071,8043708243427744768027),(1072,3383643),(1073,1562802403186245712),(1074,896306371543924372040243961903),(1075,14631223386),(1076,139103322218696),(1078,123709286916303),(1079,1491008),(1080,819735405792378934),(1081,3547439),(1082,788210208736026657),(1083,1818799),(1085,1139543211641249949),(1086,999912929280393355),(1087,14315123807345938333762),(1088,999887088542490771),(1089,999901932352118931),(1091,113261912186958),(1094,999901933560135819),(1095,2892079),(1101,76472675437228434505547921),(1102,123157516910679),(1106,1843407),(1107,3383631),(1108,34155733468823776722681870),(1112,121510263611592),(1113,1974494),(1114,127556637876399),(1119,1999017),(1121,999901931882307729),(1123,138554707345588),(1124,1085498366644265136),(1125,3481969),(1126,1135030266030686301),(1129,6494024117452704669832),(1131,3121515),(1132,999887088542425227),(1134,37783211944481459865616416),(1135,100949475383920686996774982),(1136,71939720181062681064751242),(1139,1071985919098314891),(1142,1071960626908471438),(1143,1071952929991499918),(1144,6678442016945168629896),(1146,1080959577744744497),(1147,463043377573595008880301309966),(1148,14020088508102268911676),(1149,13577366650333239574576),(1150,123709890977992),(1151,702630265642000443),(1156,851282596235452572),(1158,15101272268),(1159,76472675473257231524511897),(1160,837728358858350635),(1161,1769577),(1162,14496964777),(1165,1013431976446238880),(1166,53198639728292136364368008),(1168,19647258394225192691089440),(1169,1013431976714641568),(1172,14966014030),(1174,104580717454789893650120730),(1175,119310837670022),(1176,29319845722916825407553568),(1178,999899733127544985),(1179,133603213631638),(1182,123707608735891),(1185,14966767706),(1187,139104597278893),(1188,279807092790503867725377699857),(1190,120409141239986),(1191,13356005721448725102666),(1194,9335151511563212128460),(1199,13577312602188029632529),(1201,120407261945998),(1202,693638465322098827),(1204,29319698112943136233275424),(1205,999899733328871571),(1209,8191345281055344517259),(1210,1058469622188753101),(1211,16980312245),(1215,14056981996249688064074),(1217,1013431976714698785),(1218,133605831123154),(1219,16175169744),(1222,113810192146567),(1223,1769641),(1226,1925342),(1230,114852565058373786924490781),(1232,16376537304),(1235,1139534415682732192),(1239,123705326944391),(1240,1508759207657734176),(1241,103366643826845),(1243,30908242657111673064529238687224348704),(1244,1013431976244936864),(1245,1139544861982859464),(1249,2292152473388911681105456876044358),(1253,124806851911818),(1255,1974488),(1256,549711876184927796175047950476),(1257,1013431975707648145),(1258,1053937981860438159),(1260,12282380435),(1262,134155653800114),(1265,100616723611694),(1267,8781496958631842013357),(1268,981868288160776225),(1269,1135030266232520905),(1272,67705232969259177191153689),(1274,106390084321065885076029457),(1275,109412398870107956041179215),(1276,14020088509751939129436),(1277,195614173428586314130256011281),(1281,120409074057386),(1283,37783211944482009621430304),(1285,34155991763778153507848224),(1287,999899733328863374),(1288,13392899209596144156732),(1290,100615717044371),(1291,842272097640358027),(1292,623994324130717185556325417147),(1293,1135039612953829577),(1295,8781695138456325701800),(1301,14564294809),(1304,11806479192865622130720),(1305,11806479192865622065184),(1307,132506319528142),(1308,16980443317),(1310,27808651491857247890653213),(1315,11621863147636018077725),(1316,12765561280206010277917),(1321,1957934),(1322,122056126611489),(1325,819741454247182390),(1326,130567567578587403869487118),(1327,4612122915974116933661),(1330,819684821210177553),(1331,819740897712545809),(1336,123709890822301),(1338,819754099772031030),(1340,819708462119526425),(1346,119861331779730),(1348,819708462119526417),(1351,123707608768654),(1352,1589821252104241226),(1353,29319845736440270149992480),(1354,842273196279382070),(1363,1950085030084952078),(1368,71939720181062681064857742),(1370,8781438389294415822982),(1375,1071976021816295590),(1382,100615448510550),(1383,100065759912075),(1384,8191178612130775646294),(1391,13577312602188029493265),(1392,999895335282352263),(1394,4543710395548413422640188078080032),(1395,12987070831177165439005),(1398,98967590600768),(1400,1085463729074913426),(1404,102814740168768),(1405,102816283992218),(1406,1071980969953902726),(1409,122056059527303),(1417,1008891537675518010),(1420,132505715417264),(1422,12322906976431257542726),(1426,120409141239978),(1428,100617059385486),(1430,623989790068521253647527706780),(1433,123709286916241),(1438,1067475718978773158),(1439,12987016787981905813536),(1444,8892344075504718643412),(1448,13355929156955920621615),(1451,16980533417),(1453,1080981022584717456),(1457,8634085116382599127127),(1459,1071953480082833547),(1461,1071984816164249742),(1465,12987016787981637378080),(1466,139102785249468),(1468,84122774093878),(1470,123159866613912),(1474,67707852726712808970059920),(1478,309519165923789313519502458912),(1479,999899733328896147),(1481,9335115473968959127704),(1482,702614872478982169),(1483,122058072916115),(1487,71939794188743396533059756),(1489,15033327712),(1490,15570804917),(1493,12282380463),(1497,12282192019),(1500,1013430877135913114),(1505,124806650757288),(1510,500184299868763656465291255862),(1512,12765583798204147130397),(1518,12282093703),(1519,1712329),(1523,1657454962584387632),(1524,102816619528342),(1526,1139513522210095258),(1527,8633760842366491402264),(1530,1053941280395296874),(1531,100617059377302),(1533,927840490828922958),(1536,8265123242997524987979),(1538,8633913996085943459883),(1539,1008905284121591904),(1543,11806425149670160719904),(1554,1071980969953902735),(1569,8302034751048058667153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5215ac2b50029 0xbdc00a42218442 0x7360e6801485ef 0x522c0c585118d) (w 0x128400a425984b2 0x163649b80148943 0x5206ac0d50029 0xa400a407180e2)) (q (w 0x9e01380148053 0xf422c7c9850029 0x14d400a43d18b0a 0x36606c80148a6b) (w 0x52299c5330029 0x14fc00a41098212 0x15c62b880148a7f 0x5206dc0db0029))) (q (q (w 0xab400a45858bee 0x164e2ed8014855b 0x52115c22b0029 0xa4c00a45958bc6) (w 0xb4616880148527 0x522cbcb570029 0x58c00a40fd81fa 0x61e0c3801482c7)) (q (w 0x5201ac0350029 0x6bc00a410f821e 0x5600e8014835f 0x69200ec7fd0529) (w 0x12ec26b429586ba 0x166640e878e86bb 0xa82278c4f10b85 0x79414ec29d0b9a)))) (q (q (q (w 0x3e416741e592ee 0x77c5d182d08b3f 0x1b9440f87e88b43 0x1dba2d1c7c70a46) (w 0x291c35640038006 0x169e35c85c88b4b 0x15d63b78ae50ae9 0x1e843cb83070e21)) (q (w 0x152e2a583228b5f 0x301c00dc18f0035 0xf644b445b395da 0x1dec46f876e8b6f) (w 0x6043b545d98ef2 0x178e04886ce8bb7 0x17c61a583b313a1 0x17de0cb81250d11))) (q (q (w 0x75c2b3827506ad 0x159e2ed870c86af 0x1bbc53c87750952 0x6142f187748bb7) (w 0x176c2f1c76b0312 0x181654487748bf3 0x187e2fc870d0952 0x18040cf80df10e1)) (q (w 0x19c5ef80b88c03 0xe43008b79010a 0x53c0cf46018cc2 0x198430085e501e6) (w 0x18860338b788c03 0x1802312c1730172 0x5c2229c66108a6 0x11602280b90c42))))) (q (q (q (q (w 0x19c05b89770239 0x1806046817116f2 0x18040a7816b033d 0xf404680451002) (w 0x198401c84a908a6 0x17e4386861f0d9e 0x21c2022c17d0bb6 0x2140448a5b0286)) (q (w 0x41c48a40a98152 0x184444d81730502 0x50e072851b0152 0x5345bc8b750221) (w 0x42a0a1c1430242 0x50c078814f96f2 0x162205bc0a9016e 0x296c0a5815116ea))) (q (q (w 0x2dc0338b7902e6 0x52c0a740a98152 0x2a405c862500ce 0x2de452d81748153) (w 0x2a605480850112 0x296c44d890f14e9 0x2de205bc031006e 0x243c0b8811d123a)) (q (w 0x4b453a4143811a 0x5ac2b088f1023a 0xf4046814314b6 0x1140be80b70152) (w 0x178c38640918122 0x159c37740918122 0x14641e340a98122 0x14ac2d4825b0846)))) (q (q (q (w 0x12ec4e98341067e 0x5f43b5818f0eea 0x2a404886ef008a 0x1bbc2288354808b) (w 0x1dac0c8818b0eea 0x1b3c53380450d9e 0x26543bc4045808a 0x1dec52a81150d7e)) (q (w 0xc344dc84010156 0x1dfc3b981a508ee 0x12ec14a808f0ede 0x6243ba817d008a) (w 0x1bbc0c286cf006e 0x23e386876b0302 0x5f404784511659 0x6243ba84bb052a))) (q (q (w 0x60437781850d9e 0x23e022870d0ed6 0x2de443880cd0215 0x1bbc0be80850112) (w 0x12ec0c286cf0302 0x1c343b581890eea 0x10c45994091811e 0xedc05c40a99002)) (q (w 0x69404780910152 0x1dd437786cf0976 0x1dac0c48181030a 0x53a047c17d0e1a) (w 0x52c312409182fa 0x5f405c80670122 0x179443840a9811e 0x19c0be814b01be)))))) (q (q (q (q (q (w 0x19c0be814f011e 0x3c45bc40b7811e 0x5f4089810b1002 0x5340bb40cd811e) (w 0x20041d78432825b 0x50e047817d02ba 0x4b40a18b0314b5 0x5f405480b7019a)) (q (w 0x22443840a9811e 0x21404840b7810a 0x37c05b40918152 0x24604780a90122) (w 0x5f405b8a5b1101 0x2a60488031011e 0xd2c11f83af0179 0x91415e82bf14ea))) (q (q (w 0x1094066c5b10ec6 0x11c07880670932 0x5cc0828b7901de 0x23c0be837f14b6) (w 0x24401b80310072 0xf845bc40398152 0x5f452d8173020a 0x2a40488031011e)) (q (w 0x11442d540398072 0x1b3c3b581910eea 0x16c41fc40918072 0x1d3c03e840f0ef2) (w 0x1dbc0238b790c26 0x1dcc137810d07a6 0xdbc1f5836506e2 0x12543bd844f0dd6)))) (q (q (q (w 0x6443ba81a114e2 0x1143bf817d0ed6 0x24401c86cf011e 0x1de412d80e08123) (w 0x1dac1338303051a 0x5d408a81230ed2 0x1f45bc80450efe 0x1b3c0be8ae10e9e)) (q (w 0x84011876f0072 0x23c04880df10e2 0x2a60be8b7902f2 0x14c02a85b109f1) (w 0xf4c3b9840f0ef2 0xd7426d877b092a 0x64413387750342 0x1b3c03e80450efe))) (q (q (w 0x1dc4309874f0072 0x5dc0488175020e 0x1dac047812102fa 0x260a054c76f0152) (w 0x23c04880e510da 0x20f453841058152 0x3940be886d020a 0x1814054808f0122)) (q (w 0x55a01cc0390d9e 0x180c4f58425019a 0x21c44b280f100ce 0x12fc2ee817d14b6) (w 0x2343978045008e 0x1dac3ba81910d9e 0x23c0718039007a 0xc4079810a808b))))) (q (q (q (q (w 0x1b3c0be80e3008a 0x23c3b587750322 0x97c314825c8063 0x1cbc2ee8031023a) (w 0x1dd40c886cf011a 0x23c01c803d0ed6 0x9d446988708063 0xc401b856111de)) (q (w 0x644367808d0e5e 0x5f43ba803d0ed6 0x12ec01c85dd011e 0x12ec27240318072) (w 0xe6105808e806f 0x1bbc01c8a650d9d 0xdbc14240398062 0x11dc53886bb13f2))) (q (q (w 0x12ec47d84d70d3e 0x102411b404587a6 0xe453c877480cf 0x7c2018c0310dde) (w 0xc2c3bc40398346 0xc40918769082a 0x1dec1a8877f13a2 0x20441fa83b10766)) (q (w 0x114448684471002 0xb541e980390d9e 0x1d3a047c4bb032e 0x1de4022826b10ee) (w 0x1dfc01c86cf082a 0x135c145877b06aa 0x23c25d819705aa 0xa2c48d843b0a9a)))) (q (q (q (w 0x65c047835509ae 0xfe41ca40458976 0xb4c1b78365008a 0x17dc04784d714e2) (w 0x96c25d819705aa 0x23e121879a808b 0x772048c4df0fad 0x142c2bc40a98b62)) (q (w 0x38e1b38abe819b 0x1e72072c18f0955 0x39605780e5172a 0x7c010848306a5) (w 0x120c2bb401f90de 0x1cc4029886f15f2 0x344059401f803e 0x303c134856e8043))) (q (q (w 0x25c43a873c80a7 0xaac03740b38126 0x10f42978bfb180e 0x174c4a385010a1a) (w 0x3462f585bd0b7e 0x112410a83a70a79 0x1e41d4857b04f2 0x3c626084bf0bba)) (q (w 0x96a082c5b10df1 0x42e25d803d039e 0x1c00481e115e1 0x1e3c416871e821b) (w 0x2bf410e8278825b 0x244c4af4143956a 0x1ee436c89cf0fa2 0xf6c26786791196))))))) (q (q (q (q (q (q (w 0x1f2c36c87b908fe 0x1d42d887170f92 0x217426084bf04b6 0x14e20a5c4bb0216) (w 0xeec3e8865f00c2 0x99c47b804f139e 0x48c2c1875900fa 0x1f2401986d90f72)) (q (w 0x42c42e84c1097e 0x16c425d80750296 0xbc0a4404f84b6 0x2104017414b87a6) (w 0x18440f402f9632 0x1f2436c87b900fa 0x229c2d887d10eb2 0x217425f84d10cea))) (q (q (w 0x160c47a814b087a 0x1304027810b005e 0x2e8c25d825b00ea 0x7cc1e8402f8976) (w 0x11c01980f104fe 0x16c4017824d0506 0x11c0ef83d0805f 0xbe2d8802f002e)) (q (w 0x13e21e89cf0425 0x654091889b0451 0x11fc23e85e70faa 0x2b32030c03308ee) (w 0xf445f482c9015a 0x2e92056c03304b6 0x18d42a28bed0716 0xb242c5816b00c2)))) (q (q (q (w 0xf445f480ad03b6 0x1f24126825b005e 0xcc25d87cb097e 0x16041ac8b92815b) (w 0x14bc28080830b86 0xf64097861905b2 0x1843e88269101e 0x71c0e1822701e2)) (q (w 0x77401987b9015a 0x1d439b87c90f96 0x12ec085802f04b6 0x9b2030c4bf0982) (w 0x16c403040ad84f6 0x1a2c002814280c3 0x77c13084c10b3e 0xbc04685dd04b6))) (q (q (w 0x5c0308104805f 0x1e9a017c02f0216 0x2cfa030c56b11fe 0x2a4426740f188ee) (w 0x50e2b286488217 0x21f2030c0610a59 0x13ec3d3414b8982 0x1e743d087a30f02)) (q (w 0x1224379414d8e22 0x17a418d86f50dfe 0x53e1f684430b9e 0x54647d867b13e9) (w 0x55e01885b503b9 0x164a0a8c3e302a1 0x5ce2098487076a 0x1eaa012c02501ad))))) (q (q (q (q (w 0xf4c07e41858b6a 0xcd419981668317 0xf640c489b082cf 0x127c3d787130ffe) (w 0xccc19884770926 0x67e30a87128313 0x78c1b482bf0695 0x14644ba846d0c76)) (q (w 0x9541c6855f096e 0x16420d0c1850eda 0xda4013834b070e 0x157c31d81e301c2) (w 0x6143b68255071a 0xe4c4738bb8804f 0x157c0d082a3004e 0x138c29240e184aa))) (q (q (w 0xda401381db0726 0x95407088fd091e 0x9e0c2876d0abe 0x16143d98a11129d) (w 0x124c24a8a1b0f6e 0xcdc199847711fa 0x1ec40c2876d0f2a 0x81c1c1824e81c3)) (q (w 0x15dc57e87830396 0x4dc238805b071e 0x1db43ca83370666 0x68600287b1030a) (w 0x1b5432f807d154d 0x1ea41e98b33077e 0xccc198856509aa 0x1e545a487b304d2)))) (q (q (q (w 0x142c14785ba8347 0x1e0c10381a30342 0x16c1c485770696 0x2d243d9813708e2) (w 0x1db4070848b0546 0x1ec43aa84b7030a 0x5f451940e1804e 0x201427084d70f6e)) (q (w 0xccc103851d0d2a 0x6863aa8795066e 0xa7c0d1c1390d6d 0x1e5413481a10f06) (w 0x1d5425b81850eda 0x38607080270f62 0x12941f783470169 0x9c25b80e10f66))) (q (q (w 0x1ecc4bf899c816b 0x12543db8a1b0e26 0xccc23b88fd0926 0x3863d88795066e) (w 0x1db414f89730345 0xd443db41a1830a 0x4346852f0a62 0x147434a8873049e)) (q (w 0x9a40d08783040e 0xce419d83370666 0x1d540c28795067a 0xa3c2de41a18f62) (w 0x261c269822d0cce 0x9641fd85050442 0x243422381a10f66 0x1db401380e1016a)))))) (q (q (q (q (q (w 0x12dc43b84b7030a 0x2d60ec87a8804f 0x1edc297818906a1 0x1e5419b894f0a2e) (w 0x1ebc3ff86590d1e 0x9e1988333004e 0xda41a582a30b1d 0xe1c1c9863b03c6)) (q (w 0xe3403184e30a4a 0x9c3d8855f04aa 0x1ecc0c2876d016a 0xccc08540278566) (w 0x3431d40b5866a 0x15c443d800f0012 0x11f423f87b70e26 0x1b540c880b508ee))) (q (q (w 0x1e541fd851b0f5e 0x261c1e980270f5a 0x165421786670a76 0x273c0c2876d04aa) (w 0x166c36285a6801f 0x1d843aa830316a2 0x134c23d80d30f06 0x8844c380790a5e)) (q (w 0x6143b68795066e 0x3e00787b10f6e 0x2d60b3847d10c5 0x2d43d783f307f5) (w 0x1eb43db800f07a6 0x3e4e7843d004e 0x3e00785050971 0x13fa05ac42d03d9)))) (q (q (q (w 0xcc43d783d90036 0x3c3d987950666 0x13cc23c40d38dea 0x6143b680270526) (w 0xb32085c5df01c3 0xa7c1b580d301ea 0x6143b687ab01c2 0x38426087a881c3)) (q (w 0x26c3d440e18216 0x14bc24387b68217 0xccc3d883d7129e 0x62600787b3066e) (w 0x34c0c980f502e1 0x2f4408a87130f56 0x1ffc32c866908c6 0xcd419983310f5e))) (q (q (w 0x9c3d680e10f06 0x1db400787b30216 0x45c0cf4171830a 0x1e0c01387ad022a) (w 0x6220c8c17101c2 0x26544d381ef0642 0xf4c1ee86d5033a 0x19b432d849b077e)) (q (w 0x5c425d819108c6 0x38419a83330662 0x1ecc08580270f5a 0x456f4171801e) (w 0x167400e86d511ea 0x2e3c07d863b0c26 0xcec25d819702ea 0x21cc3ca833d0672))))) (q (q (q (q (w 0x454453869d0cbe 0xcd423181170e26 0x1dc1e286590cd2 0x3c3d9810b02e2) (w 0x9c3d683330662 0x6143b680e10f06 0x2fdc29a83de801f 0x64c07a890f028a)) (q (w 0x6143b687ab01a6 0x1c4c08a845d08ee 0x1edc19a8463022e 0x1e0c00787af02ce) (w 0x19a401387ad01c2 0x5c403b83c50cb2 0x3e19983310216 0x3e00785b10f55))) (q (q (w 0xa842a0802102bd 0x14840d983ad0a4e 0x164406383970466 0xc3c14c401d8526) (w 0x15fc39a87308043 0xd443d3402787d2 0xef428982070b5e 0x28f417d85b8818f)) (q (w 0x1c441bd80c708ee 0x144c10385af0f4e 0x22cc13b40c7877a 0x91425d829b067e) (w 0xa243ce840908ee 0xba4118892d08c2 0x1a4c43985f30cde 0x31c29783c90d2a)))) (q (q (q (w 0x115c047871106f6 0x144c10385af0f4e 0x2240bd408f877a 0x22fc13e82ca818f) (w 0x34e433806303b6 0x3864f484bb0fad 0xc2085c5b50061 0x22c2c68a190b0e)) (q (w 0xe5c0be85dd02b6 0xb34085415b8982 0x714257815b019e 0x5b40b780e503ba) (w 0x2fc0448085037a 0xdb40be8b7d0076 0x177410d88c910ba 0x86c1b984b90976))) (q (q (w 0x10ac45f403b8976 0x86a01dc98f0076 0x170c2de82bf01c6 0x12ec01d81f303f6) (w 0xafc22a403b8bba 0x7d405f85bd17be 0x9d40468b6b04be 0x12ec0be85dd10ba)) (q (w 0x2dac2e140bf8076 0x2fc25d885d011a 0x97a01dc5dd0076 0x12ec2ee803d0166) (w 0x7ec08981110196 0x70c16e85c303fa 0x42a059c03b02fa 0x114401e81dd058e)))))))) (q (q (q (q (q (q (q (w 0x144205fc03b0166 0x43c44e40cb81ea 0x32c28480cf83ba 0xf405f81fb0972) (w 0xee01d80b308a2 0x7f40b781690221 0x177416e85c304be 0x142401e40b38386)) (q (w 0x32e0e984b0817f 0x7b40fd84a10c39 0x138414b84b90896 0x6449740e38bba) (w 0x14340eb856d03fe 0x6601e84c10166 0x297c36787290005 0x16d408f823508fa))) (q (q (w 0x238416f889d109a 0x15b449780050046 0x10f402384c10bba 0x9d40fd85c3001e) (w 0x38c00c826303e6 0xec06980cb017e 0x13f2001c4bb007a 0x14342ee81db00ca)) (q (w 0x8e2da80448033 0x2132032c42d0741 0x2ce02385b5043e 0x11543bd836d0a1d) (w 0x1de42cd82bf13f2 0x14342ca85bd0aa6 0x11f405386770d76 0x70c2ee87750efe)))) (q (q (q (w 0x11c2da8b7d087a 0x12ec001803b01a6 0x130400c40038b2e 0x1782001c98f0006) (w 0xee007808100fe 0x137412a81b50ce9 0x11dc29783a1063a 0x16c42098487055a)) (q (w 0x1f44181881d0fee 0x1d5a03fc2fb08ae 0x88c11e84870246 0x4a4149846f04aa) (w 0x16c42da877b0aa2 0x1e3c17d84570fa2 0x1f941f6824d00fe 0x13843bf407f8986))) (q (q (w 0x8d41bd80e708fa 0x206023843d0b6a 0x10dc2ec818b1639 0x11c21e85b5046a) (w 0x12fc00184c10102 0x5641ea408184b6 0xe8c12a8015083e 0x2fe25f80030982)) (q (w 0x2272040c25b0102 0x2272065c0470976 0x20602384bb0102 0x20404384a70195) (w 0x13044434081808e 0x2064a18081008e 0x572069c39d0695 0x484476805d072a))))) (q (q (q (q (w 0x1ac2ee80930326 0x29a035c03d041e 0x53c3f581ad1016 0x160c00b8c0f080a) (w 0x28cc13181eb00e2 0xb7c26182c11462 0x130402740718606 0x213c26685030127)) (q (w 0x115c40b80710c86 0x130c08f810f08fa 0x1334027850280e3 0x1714038404f8986) (w 0x1d843c740718066 0x172c2cd80c100e2 0x130c03a801b08fa 0x19dc35d867f100a))) (q (q (w 0xf4c03c878e80e3 0xe6458e85b707be 0xdec22e84090872 0x17a426080030f0a) (w 0xcc03883030f1a 0x1d400d847d08ae 0x19d443088a70986 0x15441f3812880e3)) (q (w 0xbda053c45705f6 0x45423c80e395f6 0xa7c14980a709d2 0x11f422b867700e2) (w 0x133c04984cc80e3 0x130c03a801b00e2 0x454274401b88fa 0xa7c2658afb05f6)))) (q (q (q (w 0x170c0fb80d680e3 0x29e09588388127 0xcb419581eb0359 0x3b2073c8050be6) (w 0x1dec1c6825503b2 0x4cc00582a90d6a 0xfb418e411186f2 0x16943fb41138fca)) (q (w 0x20e4206878f03ca 0x1c16682890542 0x45608887db0016 0x20e421e840d0259) (w 0x1f4416681150542 0x3bc3ed800b000e 0x206c38f896b02fa 0x205430b87e5126a))) (q (q (w 0x20540778a150222 0x4560ef82d08223 0x21c1bc87d1056e 0x16c41ff40878222) (w 0x44635a877b0fa2 0x191a095c4050e65 0x3c43f412d801e 0x56600785e0829f)) (q (w 0x12220adc00f0371 0x12ec491400f801e 0x57e25d861682bb 0x15420b3c563054d) (w 0xbc05f416d8796 0x5be1178532817f 0x11aa0b8c5590751 0xe3c0a141858aba)))))) (q (q (q (q (q (w 0x1e4c42d878c8287 0x1dea0c4c7810f1e 0x21bc11a884d136e 0x50a0c5c0470b6a) (w 0x2a1204ac137012a 0x37620b839901ba 0xa7c22f80d50599 0xb340b580e28287)) (q (w 0x12fc149829f08f2 0x5ac24b835281c7 0x2920c8c1350262 0x86400b89211166) (w 0xbec09a82f90402 0x117c0a181cb0e9a 0xa7c07183ff08f2 0x22343a641438f4e))) (q (q (w 0xa7c1ff845f01c6 0x92a071c14302fa 0x9c429b80690492 0x19a034c20f00be) (w 0x24443d040678b36 0x67e12a84c48287 0x3bc06f80410695 0xac41b080828083)) (q (w 0x19d4196832f16e6 0xc5448440df8c7a 0x20c419185d5031a 0x2192077c1df167a) (w 0x287a0c6c8f911ae 0x1c420d0c55f04aa 0x5fe36386d302fe 0x2e405e81f9007d)))) (q (q (q (w 0xae090802a817b 0x1bf418d85ad0df1 0x270a0d1c43d0b7e 0x6c29f83ed06ee) (w 0x105c3798437102e 0x11f437c843d0bba 0x4140d186fd0df6 0x68e04084c10dee)) (q (w 0x4d41a981e30d65 0xf7c57d813102d6 0xc21e8417053e 0x1bf40d185e9020a) (w 0x68e25f80af0102 0x2bec09d813d037d 0x64414940a7814e 0x24c20b873915f6))) (q (q (w 0x110c0198047053e 0x29a09dc43d0346 0x1ce4270813b08be 0x11c01984170126) (w 0xbc0d1843d0886 0x3bc34880168127 0x10d412a850b16c6 0x15e420b80930f96)) (q (w 0x73426e8477087a 0x29e0178535052e 0x13043de878b0fae 0xc21e8417180e) (w 0x39a09dc093005e 0x29242d286710186 0x1f8438d8091119a 0x2463f483030fae))))) (q (q (q (q (w 0x142c15f80d30259 0xb642e185bf0376 0xb942e740c385b6 0x8ea069c3771802) (w 0x5240098017032a 0x53c07e81590076 0x46c08c83d300ee 0x118c1df83c5073e)) (q (w 0x229c43080d308ba 0x2440618a310c7a 0x1cec2ee8437086a 0x1f5c22084450fc2) (w 0x13043de82c10f16 0x10f420b8c07044e 0xbc3e5879d0006 0x24c09d87e90346))) (q (q (w 0x4e04987cb113a 0x2c4c0b581e306a5 0x301c57d82df0077 0x4c14f843d082e) (w 0x2274049802f0006 0x147a009c0930f96 0x12fc009409183be 0x59c03486088027)) (q (w 0x440ef88ed062e 0x27c26085dd0b42 0x13dc12385268023 0x1f94194863d10c2) (w 0x1a600b825502e2 0x9a41f683cd0a91 0x5c0348b6302b6 0x1fa406983030022)))) (q (q (q (w 0x1cec2ee8435014e 0x68c080817d0f96 0x1b43ce82c10f16 0xc2d980e510ba) (w 0xbc21e84170fae 0x24c00984c10f7a 0x48c57d40698102 0x105c14f80e50b66)) (q (w 0x10f400180690102 0x12ec25f8013005e 0x1a617f832c8027 0x95422c834703d9) (w 0x155a049c4bf0982 0x22d427a801709ba 0x28dc2e1409f8bba 0x17ac29a40a78a0a))) (q (q (w 0x2a12069c2970187 0x36627080eb01b2 0x2df4232837301b5 0x42420b83991472) (w 0x12f400c40fd896e 0x40406180fc8203 0x2772061c4b7052e 0x131c11284e30422)) (q (w 0x16542c786c081fb 0x954172838708d2 0x1dc04880168203 0x273c5ef8b848123) (w 0x5a056c079015a 0x46643284dd062e 0x2bec00d80d90fa9 0x1f2c07e829f04aa))))))) (q (q (q (q (q (q (w 0x11c01987c9035e 0x2df406d40d98006 0x12e427085eb0a16 0x176206dc225038e) (w 0x2a4c45384390ec2 0x2134059847d0cea 0x1dd43b7837b01b6 0x89400985b5046a)) (q (w 0x36400180b3802a 0x219c01784bb01ba 0x20a06dc02f01ba 0x17ec505834f05b2) (w 0x1fdc05283d90b6e 0x1fc46e40838e96 0x10e411b85b70b36 0x20c23e8a930812))) (q (q (w 0xc5c0b88377002e 0x4c12a82e50526 0x27a03fc227005e 0x25a433a834d0d8a) (w 0x141403c83d305ea 0x244454409f8026 0x1e4c04f87f70106 0x6c07187f30a46)) (q (w 0x36400980d300fe 0xc06d83d5044e 0x1fe25d811f005e 0x19e22e80670b95) (w 0xd242808be71005 0x9542ee81ed0126 0x7414481e68107 0x754100821705c6)))) (q (q (q (w 0x20c2cd85c90a5e 0x1aec4658067119a 0x18fc320863110c2 0xc0c13480c10c7a) (w 0xddc3c580170fca 0xb94149831702e2 0x12ec3f485dd04aa 0x1b1408c89f6803b)) (q (w 0x1e2c18180c10c7a 0xa7c01d8afa8107 0x2b43f2808305be 0x34c3f4801d0fc6) (w 0xc06d83d500fe 0x7625d811f005e 0xddc3c2830300cd 0xb9403888610d76))) (q (q (w 0x6c33a867704aa 0x34c2b487c7009e 0xf5406c801d0f7a 0x47c017800301b6) (w 0xa5c068401b8976 0xee2808490803b 0x4c05f80170342 0xdec21c8a92809f)) (q (w 0x11f402782350bb2 0x19d4453801d109a 0x2b43bd8b7307b2 0x47c00d87750ede) (w 0x12ec06c80130b6a 0xbc00180db07aa 0x1e2414f89b28037 0xbec18683030ab6))))) (q (q (q (q (w 0x2dcc33f88050182 0x34c3ef80ad0fb6 0x12ec3eb89290026 0xf5400d879b10ce) (w 0x12fc017800301b6 0x76054801b8982 0x15ec1e6842902c1 0x22c2033c06d0a92)) (q (w 0xaa036c9eb0806 0xffc2df860f057e 0xac02c860e8057 0xb94036802b87fe) (w 0xc07e80d304aa 0x12ec0be885d01ca 0xc0c0c6801680b3 0x21740be85070022))) (q (q (w 0x1fa426087bd00ea 0x285c35b40118976 0x1b614f8bab0246 0x1b400884770055) (w 0x19c3f280590fc6 0x37407e818f01a6 0x3840be85dd00ea 0x12ec072885d0006)) (q (w 0x77400e810b0036 0x414008c4bf0036 0x1be406e80b28037 0x6c00186fb015e) (w 0x34c383401d8022 0x7405683d48057 0x16600d80030982 0xa4c38383030de1)))) (q (q (q (w 0x13c12a80d30182 0x741ea83d90de6 0x19fc402801b0006 0x2bc26086f716e6) (w 0x4437e80590e06 0x11f4015404f8026 0xdec58e84391526 0x19d4453804f0e02)) (q (w 0x741ec8b7307aa 0x16438184c10dee 0x2bc37e86f90026 0x6c00180110df6) (w 0x6405680fc803b 0xae00d801d097a 0x98c00b89e70de1 0x23ec21382fb0606))) (q (q (w 0x19e440288cb0182 0x1c0c1ec8b730cfe 0x1c0406187070056 0x177400c80fd0202) (w 0x2bc37986fd0026 0x7425e86f70036 0x4437c82eb0022 0x49c01040118976)) (q (w 0x660a886ce8027 0xb2a004c00915f9 0x6e01781df0422 0x33200ec02f0441) (w 0x14d425686611456 0xf7a010c02f0022 0x6c15c811515e2 0xc22015c02f03be)))))) (q (q (q (q (q (w 0x6fa027c18501fe 0xf54397807b00d6 0xbc1ab808d023a 0x1662608011007a) (w 0x18444e89310305 0x94c10480cf119a 0x259420c8107056a 0x2344708ab10016)) (q (w 0x212413185ef0332 0x112c2de80b509de 0x89400a801d0102 0x17740e3801b082e) (w 0xcc008803d005e 0x229c2d140158982 0x32c2668a070cea 0x166c10188cd00c2))) (q (q (w 0x28ac41289a10082 0x1dc0b4808d0a8e 0x2040df80ab028e 0x1e413982f10afa) (w 0xac027805f021a 0x4401e85dd0a0a 0xc00a83d50982 0x21543bd401b805e)) (q (w 0xc43b787690e1a 0x3bc2da8867046a 0x14d412a80210ea2 0x4401e829702c6) (w 0x541ea84c10066 0x8600d802f0006 0x21343b780a10ef5 0x1842da8867046a)))) (q (q (q (w 0x73c05f80330bba 0x130400d8011007a 0x5240c5402b8042 0x84087802b00b2) (w 0x73c05f802f002a 0x130400d8011007a 0x4401e81cf113a 0xbc1ad40158066)) (q (w 0xa5c0c380648037 0x86017800309c2 0x21341cd8bcd0ae9 0x2c04385010b6a) (w 0x5bc54285bd006a 0x40c20b8225003a 0x2fc2608047005e 0x4401e8015050e))) (q (q (w 0x1dec35d899c803b 0x8d442686770e1a 0xd426685b5023e 0xf7c01082c5119a) (w 0xc04080bf003a 0xf41438047005e 0x105a00ec011002a 0xbc0818013150a)) (q (w 0xc4c09180428027 0xc00e801307be 0x54008803d005e 0xf400d889c8007) (w 0xc3e580150022 0x9940734003897e 0xe25d80028023 0xc43b40139166))))) (q (q (q (q (w 0x15ca00dc017002b 0x1a434e83d901be 0x8ac0cf401d8c7a 0xc12a82ef0546) (w 0x2ca402d88e08043 0x6a412787428057 0xd623f8300805f 0x177a01ec3ab12a9)) (q (w 0x165c08440418006 0x422021c5350ae2 0xc4ca404f8632 0x17e24e847080b3) (w 0x11dc24f85d11261 0x28e4280805280cb 0xd445fd82fb0a5e 0x9a403285350826))) (q (q (w 0x22fc00a843d002e 0x101a00ac29709c2 0x19600184d91246 0xf3a02fc00300bd) (w 0x542033c70d022e 0xc26d406984d6 0x1b600184d880d7 0x5e2038c00308e9)) (q (w 0xc0bd40758006 0x1ee001817480f3 0x220a03fc00302ed 0xc39540818006) (w 0x21e00189d08107 0x2b42046c00312d5 0xc58140918006 0x27e0018b2c8127)))) (q (q (q (w 0x116a050c0030965 0xc5cb40a58006 0x2b600182d48157 0x14a2059c0030c35) (w 0xc39a40b58006 0x306001854e817f 0x1d12061c00311b1 0xc1f440cb8006)) (q (w 0x33e00188c2819b 0x1072068c0031269 0xc62140d38006 0x36e001857e81b3) (w 0x17c206ec003141d 0xc01340df8006 0xe00180c6804f 0x1fcc38e86ad0fb1))) (q (q (w 0x25e04b8016818f 0x5a04ec24d0139 0x93414140e183be 0x3f60e4801681df) (w 0x5a07fc24d0b21 0x9345cf410196ce 0x41612689d48207 0x5a045c24d0115)) (q (w 0x9340694107874a 0x42e12682e681a7 0x5a086c24d0289 0x9340d0410f9562) (w 0x5e0158016822b 0x5f403d86b100fd 0x265e180088057 0x40a08cc199159d))))))))) (q (q (q (q (q (q (q (w 0x4dc02f41038aaa 0x70c081405f8726 0xe1c1a5850b022a 0x157c010805f01fe) (w 0xba010c2550746 0x3c41a8402f8356 0x1044321852f109e 0x594243405f981e)) (q (w 0x17e02f82fb0826 0xf02078c1970159 0xf0c03e83dd0a2a 0x9ac42b40ff827e) (w 0x1fcc07f86e48207 0x1cf405f871a822b 0x39c33f411b90ba 0x46008867e81cf))) (q (q (w 0x3ae15082a901d5 0x13a08ec6070e79 0x12417088bf0a96 0x1cb2024c29708ce) (w 0xd7c000404f823a 0x14c24284811242 0x14c447c8427040e 0x9a439187190e3a)) (q (w 0x172c20580c88003 0x1f6406383911492 0x1af401386d280a7 0x175c3c240c7829a) (w 0x174441940c98136 0x26c3c2885f0192 0x4761dd843e8193 0x9c32a84730d91)))) (q (q (q (w 0x10c3e3408f811e 0x1efc3e080c9001e 0x10e134809b0f0a 0xc1408fc08500f1) (w 0x1cc00141278e62 0x40c369812703c6 0x2dcc33f88730be6 0x1e8407584e1087a)) (q (w 0x31c3d3407380b2 0x1643d0814300e6 0x1e5c3c0801b0b9a 0x26c1f885ff0ed6) (w 0x1e5c047878080e7 0x23e2ff876b0136 0x173404780590f41 0x31e04d83f10036))) (q (q (w 0x13845be859312a9 0x9c0a68127852e 0x19fc43981030da6 0x1e8407a86f305ea) (w 0x31c3cd805900e6 0x1e043cb876b07e2 0x6c2e6809b0bfe 0x843b940738066)) (q (w 0x1dfc00788530ef2 0x1ddc3b7834300be 0x173404d85ff0ed2 0x31e00d807304d2) (w 0x32402180490bd5 0x3c3e38297002a 0x1e143df80590f82 0x1cc13485cd0136))))) (q (q (q (q (w 0x43437840158036 0x18417a8789024a 0x4bc208884f08fa 0x1e3421385310d4a) (w 0x17c1ec879300b2 0x21cc017801c8087 0x76134865f114e 0xd3421b803b07f1)) (q (w 0x138c2928377077e 0xf6412a855f00c6 0x10445f78706805f 0x494027806101ee) (w 0x1dc03c8133026e 0x9a42218437023a 0x74017805f07b2 0x1cc06380150086))) (q (q (w 0xee2e6801b0066 0x72c51982a5049d 0x19fc167880510e6 0x9a401d804996e6) (w 0x10c00e802f00be 0xcc03980c7002a 0x3a01dc5cd0036 0x110c18d8b630dfe)) (q (w 0x45405f8060801f 0x21cc4658c0f1466 0x2dcc33f8679100a 0x3e407a8607001e) (w 0xbc02f826901f6 0x31c00a8043003a 0x173400d803300e6 0x1d40cc831e809f)))) (q (q (q (w 0x3c08e807700fa 0x17c1ec8269086e 0x54021801d005e 0x26c0198073018e) (w 0x13c01d85cd0036 0x74017804f0092 0x31c00a805f0086 0x6c019807304d2)) (q (w 0x4dc08f400f8b9a 0x6dc1dd8a5c802b 0x1dec3e181490caa 0x6c019809b0bfe) (w 0x54307401d801e 0x17fc007877b0222 0x2fc3294015803a 0xdec01a871f01b6))) (q (q (w 0x1f6c02c87ef080a 0x1e3c3d1801d002a 0x1dec04d87c30222 0x5600d85ff001e) (w 0x1bc089822701cd 0x142c4aa8a3908ee 0x138405288bf16fa 0x1e3c3d187eb052e)) (q (w 0x16420280f50f86 0x4dc2e6801b0136 0x1dec00a80fb0ca6 0x7600781110bfe) (w 0x1fdc52f801115cd 0x1fac40e871f003a 0x3d41f6878f0f46 0x1dec00a8059080a)))))) (q (q (q (q (q (w 0x6c00785cd0bfe 0xbd4447813e8023 0x763e181490dc2 0x443ed837b0069) (w 0x101400e80bf0e3e 0x194c38180590fde 0xcc00a80fb01ea 0x1e3c08887c30036)) (q (w 0x17fc007877b0f46 0x188c165400f8136 0x248431e81cb0c62 0x461038269181e) (w 0xbec18181730fd1 0x6c02c87e30022 0x1dd43c5879d0fca 0x3e2ff85cd001e))) (q (q (w 0x40425180970ca5 0xd2406f40158222 0x19420d806d02be 0x760cb8495024a) (w 0xaec2e380550139 0x65c24a812512c6 0x1b4407f878c805f 0xbec2098060806b)) (q (w 0xd7201dc06110d2 0x10e0ce83fd11fa 0x111c22688fd067d 0xafc2df40438086) (w 0x3c2e6819d01b2 0x13e03387728093 0x13c00880530fe5 0x218435d88cb0002)))) (q (q (q (w 0x18f431f86410c62 0x21a40c48183181e 0xcc19f803b08ee 0xb0c0248447089a) (w 0x17fc01c801b0086 0x1262e6800f0136 0x1b3c01083dd0315 0x12404d85ff0ede)) (q (w 0x1e9a027c5cd0036 0x1e5c36987a10d7a 0x1e1202ac09b0f02 0x210a01ac09b006a) (w 0x1ccc1e180a30402 0x1f045fa83dd00fa 0x17f401a80110dbe 0x190440488a71196))) (q (q (w 0x105c02a8c0f0c7a 0xc84027898f00b2 0x17dc04d84e100c2 0x3c00d80ef0caa) (w 0x1cca027c0490b9a 0x1dbc3678021180a 0x12404d85ff0ed6 0x13c226803b0036)) (q (w 0x8600785cd0bee 0x74202fc0eb0c1d 0xf0410281e90702 0x1ccc4af802d0bea) (w 0x1f0438083dd00fa 0x17f401a80110dbe 0x190440488a71196 0x17c02a8c0f0c7a))))) (q (q (q (q (w 0xe741f2802100b2 0x1134228890d0076 0x17dc00d8655009e 0x3c04d85ff08ae) (w 0x27ea010c0490b9a 0x1dbc367870d180a 0x17fc3b58769008a 0x2f7c538402d8136)) (q (w 0x3c0cb80ad06ba 0x402980328077 0x232c01a81150022 0x18c445388610d76) (w 0x18f431f86411012 0xec03080c9181e 0x19542ff84e100aa 0x84161801b005a))) (q (q (w 0xee00780490b9a 0x1e6c3d083dd011d 0x13e04d87970da6 0x13cc45f80c50211) (w 0x10443485350826 0x4202ac3a1052e 0x1e143e087c70606 0x48405a405f8136)) (q (w 0x65c538803701be 0x14c0004037805a 0x232c01a81150022 0x18c445388610d76) (w 0x18f431f86411012 0x17c01b8061181e 0x1144019804f00aa 0xb401d8447089a)))) (q (q (q (w 0x12401082c30036 0x600785ff0b9a 0x11dc1dc815d00a9 0x204c51e87f70a5e) (w 0x278c103837b060e 0x167402c80570fde 0x194c08b85b1010a 0x166438f87db0066)) (q (w 0x67401c80430182 0x1f0c00781110f1e 0x17fc000877b0136 0x5c087805c8023) (w 0x17b407e82ed0482 0x17bc32981070012 0x3841fb801501f6 0x3c088809b14a6))) (q (q (w 0x442ff80010ef6 0x1642cc812a8013 0x1f0c3d1800f003a 0x1b842ff877b0136) (w 0x5600480010022 0x1ccc1e980f10b31 0x1643f784050d92 0x19540db80150fb6)) (q (w 0x1f0c00886e10012 0x26c00087a30f1e 0x1440d84001801e 0x2606580dd0156) (w 0x334013818f0235 0x2405780e50282 0x2ca007c17d0182 0x80c42e80d10242))))))) (q (q (q (q (q (q (w 0x17fc018817d001e 0x111c59980b8801f 0x462de85bf06ea 0xa5c59980a10179) (w 0x30c0258011057e 0x10c05581b1010a 0x2a4060800903e2 0x3c2ff803102fa)) (q (w 0x2f7403a40098002 0x21c09081b101f6 0x2f7c2038a710766 0x2b45ad860b09d6) (w 0x17fc018800f0136 0x46000800902fa 0x44363817f0de5 0x5f4007800909d6))) (q (q (w 0x27c2000c0130002 0x217405780c1017e 0xc44000400982fa 0x4612b8000801f) (w 0x200ac1390001 0x48c0004017826a 0x860988000803b 0x2013c2f30001)) (q (w 0xa7c000402d85f2 0xd618a80008067 0x201bc0810001 0x24f400040398106) (w 0x12617e80008077 0x2025ca950001 0x2c94000404f951e 0x14e57c800080a3)))) (q (q (q (w 0x202ac4790001 0x33c00040578992 0x17e1be800080bb 0x2030c4210001) (w 0x15dc00040638116 0x19e0a9800080cb 0x2036c3630001 0x34c000406f8252)) (q (w 0x1d606b800080e7 0x2040c58d0001 0x2534000408381aa 0xa60148000810f) (w 0x2045c20d0001 0x280c000408f8526 0x2860b68000812f 0x2051c14b0001))) (q (q (w 0x94000401f803e 0x60718000804b 0x1c32004c00901c9 0x12341bb84770c1a) (w 0x19fc32f8543167e 0x2ae0ed8074814b 0x2dcc21e84f100e9 0x21cc31c8074815b)) (q (w 0x1d613480ad0cfe 0xb2007c00f04a5 0x1c6076807100b6 0x244056cbb30c1d) (w 0x1e643e5807500ee 0x2ac03687b90fa2 0x2be02380410036 0x1f2c36c807d00e9))))) (q (q (q (q (w 0x1d63dc87d10f32 0x139a057c5b1015d 0x46403f40b3891a 0x1f22042c08500f2) (w 0x1c2423e82fb0142 0x9a43e78531025e 0x1f44422805907b2 0x120c3e587d50f72)) (q (w 0xa744ec40a18b62 0x1d461240a18142 0x244001805904f2 0x28400281e301f6) (w 0x16c412d80af0036 0x1d600b80ac8007 0xe04d825b0006 0xa048c5b11089))) (q (q (w 0x80402840038152 0x21cc607825105f6 0x2400f4051900a 0x5f403f808d0196) (w 0xe00980028013 0x1e2044c08900fd 0x1b203cc19d013a 0x1443e4406d8156)) (q (w 0xf741e1840f0d4e 0x1f5436c853100fa 0x16c43dc87d10f9e 0x9e405386550906) (w 0x1674036801b013b 0xc02c825b0122 0x23407c80788123 0x6c12d80910016)))) (q (q (q (w 0x2294001400b8006 0x674044400b8016 0x22c02c809c80f3 0x3ec04c8079004a) (w 0x6c001800b04b6 0x60435940038152 0x8400b805f00a6 0x96c03a80028017)) (q (w 0xcc07480408007 0xac00380628043 0x39442e801d010a 0x1e6a003c0030036) (w 0x11cc03383dd0522 0x14bc1d586550da6 0x243443489bb067e 0xa5c1e384e1089a))) (q (q (w 0xc3d187a10f2e 0x14c03f40258036 0x209c0404041803e 0x14e0018033012e) (w 0x19a02fc003024d 0xbec02d8b8d08ee 0x25c04380530012 0x260018033002a)) (q (w 0x11f44fb87250639 0x24047879b09ba 0x1643d0805f0002 0x21bc3cb80030f46) (w 0x1bcc3ce87990886 0x13b402b40018026 0x540438061174a 0x13cc02a40098066)))))) (q (q (q (q (q (w 0x13c004808f00af 0xdac0148025003e 0xdac2ac80590006 0x17a000c86f0002) (w 0x23ec3bf400980b2 0x19e416b88cb0ef2 0x9a422182f50bf6 0x227444382eb07b2)) (q (w 0x11c0038009056e 0x4c02c801b0002 0xe1401e85d2800f 0x2600182970926) (w 0x2435384270efd 0x543bd805107ba 0x1b3c03e82670ef2 0x2600d876f0086))) (q (q (w 0x1c00082af0026 0x6c02c80730056 0x25243674025802a 0x104c19f852f05f6) (w 0x138422688691376 0xc40018297078e 0xa600d877b04d2 0x1dcc01483270efd)) (q (w 0x1de4022870d0ef6 0x415780310ede 0x1c012801b00b2 0xfc05d40078026) (w 0xd141d781c50216 0x69c03684b5064a 0x19c03f82a302aa 0x16c082804d00e2)))) (q (q (q (w 0x21c00280490472 0x6c00a8053012e 0x1600180070066 0x9600380030101) (w 0x8941cc8a850b81 0x2ac02a800d09de 0x5c0328239011e 0x3ec07c80831396)) (q (w 0xc003808f004a 0x1a002c013000a 0x312006c0030042 0x195419289210396) (w 0x80411c82fb005e 0x14c04b80870b3a 0x6c0018033002a 0x23c02b836a802f))) (q (q (w 0x4001800d002e 0x412002c005000e 0x194037807f0472 0x1b1a006c0030036) (w 0x3400e800b0182 0x4c002817d00b2 0x604d8001000e 0x42401a80b10d85)) (q (w 0x40078297117e 0x114427040058006 0x262003c0010006 0x29401c400b81e6) (w 0x1dc02885b5109a 0x403d807f01e6 0x6c1348047002a 0x2134059870c801b))))) (q (q (q (q (w 0x64c007c5b5046a 0x11c000889d001a 0x18a006c01b00e6 0xadc00680950016) (w 0x6c00a804710de 0x16400280010006 0x24c02e80408017 0x1e6c03486d30332)) (q (w 0x1e743d087a30f4e 0x1fa006c0010036 0x24c2da804b016e 0x219a00ac001006e) (w 0x16d411a884d0032 0x9a4023889d002a 0x164002800b001a 0x3c44e40178036))) (q (q (w 0x64c006801b008e 0x1640028001002e 0x55c00988150016 0x10400f89ae800b) (w 0x12005c19b0076 0x16d40044007800e 0x4023800b00b2 0x8c04f4009800a)) (q (w 0x11c004801516b6 0x66c228806b0026 0x260038001000a 0xb4013801d0649) (w 0x440d981bf0382 0x1c004898d0146 0x140cd803b0006 0x202002c1570002)))) (w 0x4001800501ea 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h79 h92 h95 h96 h97 h107 h114 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1023,Z2057,Z3399⟩,⟨Z319,(R Z1230 u96 96),Z2335,Z3765⟩,⟨Z584,Z1503,Z2647,Z3935⟩,⟨Z789,Z1877,(R Z2910 u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1070,(R u34 Z2132 34),Z3538⟩,⟨Z361,Z1277,Z2367,Z3829⟩,⟨(R u79 Z646 79),(R Z1549 u96 96),Z2736,Z3958⟩,⟨Z816,(R u34 Z1916 34),(R u124 Z2994 124),(R Z4074 u96 96)⟩⟩,⟨⟨Z194,(R u82 Z1114 82),Z2227,Z3617⟩,⟨Z405,Z1341,(R u127 (R u79 Z2428 79) 127),Z3878⟩,⟨Z671,(R u34 Z1720 34),Z2788,Z4008⟩,⟨(R u82 Z903 82),(R (R Z1982 u47 47) u55 55),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4109⟩⟩,⟨⟨Z249,(R Z1181 u95 95),(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z491,Z1455,(R u115 Z2525 115),Z3914⟩,⟨Z723,(R u34 Z1813 34),(R u127 Z2846 127),Z4029⟩,⟨(R u115 Z962 115),Z2028,Z3317,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1046,Z2064,Z3488⟩,⟨(R u79 Z331 79),Z1235,Z2341,Z3794⟩,⟨Z598,Z1512,(R u115 Z2680 115),Z3942⟩,⟨Z793,Z1887,(R u59 Z2927 59),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1081 18),(R u98 Z2154 98),Z3553⟩,⟨Z383,Z1286,Z2371,Z3847⟩,⟨Z651,(R (R Z1628 u31 31) u64 64),(R Z2750 u125 125),Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R u124 Z3003 124),Z4079⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1121 82),Z2262,Z3632⟩,⟨(R u1 Z426 1),Z1381,Z2453,Z3896⟩,⟨Z701,(R u98 Z1739 98),Z2795,Z4012⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1999,(R (R Z3199 u61 61) u64 64),(R Z4114 u107 107)⟩⟩,⟨⟨Z276,Z1191,Z2313,Z3735⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3920⟩,⟨(R u79 Z759 79),(R u98 Z1828 98),(R u127 Z2852 127),Z4034⟩,⟨(R u18 Z974 18),Z2041,Z3325,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1053,Z2083,Z3495⟩,⟨Z336,Z1259,Z2357,Z3806⟩,⟨(R Z616 u92 92),Z1533,(R u124 Z2691 124),(R Z3946 u96 96)⟩,⟨Z797,Z1894,Z2948,Z4062⟩⟩,⟨⟨Z172,(R u18 Z1093 18),(R u98 Z2161 98),Z3589⟩,⟨Z395,(R u18 Z1299 18),Z2377,Z3857⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),Z2755,(R Z3988 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R u63 (R u59 Z3030 59) 63),Z4093⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1153 u31 31) u55 55),(R u124 Z2268 124),Z3661⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3902⟩,⟨Z705,Z1764,(R Z2802 u114 114),Z4018⟩,⟨(R Z941 u51 51),Z2010,Z3222,(R Z4120 u107 107)⟩⟩,⟨⟨Z289,Z1211,(R Z2326 u125 125),Z3741⟩,⟨Z541,(R Z1494 u95 95),(R u115 Z2627 115),Z3924⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64),(R Z4039 u107 107)⟩,⟨(R u18 Z985 18),Z2046,Z3337,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1063,(R (R Z2112 u97 97) u107 107),Z3505⟩,⟨(R u79 Z344 79),Z1267,Z2362,Z3817⟩,⟨Z637,Z1545,(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u79 Z808 79),(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨Z185,(R u82 Z1107 82),(R u59 Z2184 59),Z3596⟩,⟨Z401,(R u82 Z1323 82),(R u127 Z2416 127),Z3873⟩,⟨(R u79 Z660 79),(R u34 Z1714 34),Z2781,(R Z3996 u107 107)⟩,⟨(R u18 Z891 18),(R u98 Z1950 98),(R u124 Z3111 124),(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1176 u95 95),Z2283,Z3682⟩,⟨(R u65 Z449 65),Z1406,(R Z2485 u128 128),(R Z3907 u107 107)⟩,⟨Z719,Z1799,(R u127 (R u115 Z2837 115) 127),(R Z4023 u107 107)⟩,⟨Z951,Z2019,(R (R Z3227 u125 125) u128 128),Z4128⟩⟩,⟨⟨Z306,Z1218,Z2330,Z3761⟩,⟨(R u79 Z550 79),(R (R Z1499 u95 95) u125 125),(R u115 Z2643 115),(R Z3929 u107 107)⟩,⟨(R (R u79 Z775 79) u95 95),Z1854,Z2904,Z4045⟩,⟨(R u82 Z1008 82),Z2053,Z3385,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1025,Z2058,Z3445⟩,⟨(R Z322 u15 15),(R Z1232 u96 96),Z2336,Z3773⟩,⟨Z592,Z1504,(R (R Z2671 u51 51) u60 60),Z3936⟩,⟨Z790,Z1881,(R Z2911 u128 128),Z4051⟩⟩,⟨⟨(R u65 Z127 65),Z1072,(R u98 Z2145 98),Z3540⟩,⟨Z377,Z1280,Z2368,Z3830⟩,⟨(R u79 Z647 79),(R Z1550 u96 96),Z2739,Z3960⟩,⟨Z818,(R u34 Z1918 34),(R u124 Z2995 124),(R Z4075 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1115 82),Z2230,Z3618⟩,⟨(R u1 Z414 1),(R u59 Z1345 59),Z2435,Z3879⟩,⟨Z691,(R u34 (R Z1729 u2 2) 34),Z2789,Z4009⟩,⟨(R u82 Z906 82),(R (R Z1983 u47 47) u55 55),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4110⟩⟩,⟨⟨Z262,Z1182,(R (R Z2302 u47 47) u61 61),Z3716⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3915⟩,⟨(R u79 Z751 79),(R u34 Z1815 34),(R u127 Z2847 127),Z4030⟩,⟨(R u115 Z963 115),Z2031,Z3318,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1048,Z2065,Z3489⟩,⟨Z332,Z1236,Z2343,Z3800⟩,⟨(R Z612 u92 92),Z1514,(R u124 (R u115 Z2681 115) 124),Z3943⟩,⟨Z794,Z1888,(R u59 Z2928 59),Z4056⟩⟩,⟨⟨Z139,(R u18 Z1082 18),(R u98 Z2157 98),Z3560⟩,⟨Z386,(R u18 Z1290 18),Z2374,Z3849⟩,⟨Z652,(R (R Z1629 u31 31) u64 64),(R Z2751 u125 125),Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R u124 Z3004 124),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1126,(R u124 Z2265 124),Z3633⟩,⟨(R u65 Z434 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3899⟩,⟨Z702,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,Z4015⟩,⟨Z917,Z2002,(R (R Z3200 u61 61) u64 64),(R Z4115 u107 107)⟩⟩,⟨⟨Z281,Z1192,Z2315,Z3737⟩,⟨(R Z510 u66 66),Z1478,(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R u79 Z763 79),(R u98 Z1829 98),Z2859,(R Z4035 u96 96)⟩,⟨(R u18 Z981 18),Z2042,Z3327,Z4145⟩⟩⟩,⟨⟨⟨Z88,Z1057,Z2088,Z3496⟩,⟨(R u79 Z340 79),Z1262,Z2358,Z3808⟩,⟨(R Z617 u92 92),Z1534,Z2700,Z3947⟩,⟨(R u79 Z804 79),Z1898,(R (R Z2959 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z173,(R u18 Z1094 18),(R u98 Z2163 98),Z3591⟩,⟨Z398,(R u18 Z1306 18),Z2380,Z3861⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1666 1) 34),Z2756,Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R u63 (R u59 Z3031 59) 63),Z4095⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1154 u31 31) u55 55),(R u124 Z2269 124),Z3663⟩,⟨(R u65 Z443 65),Z1395,Z2472,(R Z3903 u96 96)⟩,⟨Z706,(R u115 Z1778 115),(R Z2804 u114 114),(R Z4019 u96 96)⟩,⟨Z948,Z2011,(R (R Z3224 u125 125) u128 128),(R Z4121 u107 107)⟩⟩,⟨⟨Z293,Z1212,(R Z2327 u125 125),Z3756⟩,⟨(R u79 Z543 79),(R (R Z1495 u95 95) u125 125),(R u115 Z2633 115),(R Z3925 u96 96)⟩,⟨(R u79 Z772 79),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z4040⟩,⟨(R u82 Z997 82),Z2047,Z3339,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1064,(R (R Z2114 u97 97) u107 107),Z3517⟩,⟨(R u79 Z346 79),Z1268,Z2363,Z3823⟩,⟨Z638,Z1546,(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨(R u79 Z810 79),(R Z1904 u97 97),Z2965,(R Z4069 u96 96)⟩⟩,⟨⟨Z186,(R u82 Z1108 82),(R Z2192 u47 47),Z3613⟩,⟨Z402,(R u82 Z1331 82),(R u127 (R u79 Z2418 79) 127),Z3874⟩,⟨Z663,(R u34 Z1715 34),Z2782,Z3999⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4104⟩⟩,⟨⟨(R u65 Z239 65),(R Z1177 u95 95),Z2294,Z3684⟩,⟨(R u65 Z450 65),Z1411,(R Z2486 u128 128),Z3908⟩,⟨Z720,(R u34 Z1802 34),(R u127 Z2840 127),Z4024⟩,⟨(R u115 Z952 115),Z2020,(R Z3229 u128 128),Z4129⟩⟩,⟨⟨Z307,Z1224,Z2331,Z3762⟩,⟨(R u79 Z555 79),Z1500,(R (R u115 Z2644 115) u123 123),Z3930⟩,⟨(R (R u79 Z776 79) u95 95),Z1866,(R Z2906 u128 128),Z4046⟩,⟨(R u82 Z1009 82),Z2054,Z3388,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1037,Z2059,Z3451⟩,⟨(R u79 Z328 79),(R Z1233 u96 96),Z2337,Z3774⟩,⟨Z593,Z1507,(R u124 (R u115 Z2678 115) 124),Z3937⟩,⟨Z791,Z1882,Z2912,Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1074,(R u98 Z2148 98),Z3542⟩,⟨Z378,Z1282,Z2369,Z3831⟩,⟨(R u79 Z648 79),(R Z1552 u96 96),(R Z2747 u125 125),Z3981⟩,⟨Z821,(R u34 Z1922 34),Z2997,(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1119 82),Z2232,Z3619⟩,⟨(R u1 Z423 1),(R u59 Z1350 59),Z2448,Z3881⟩,⟨Z694,(R u98 Z1735 98),Z2793,Z4010⟩,⟨(R u82 Z907 82),(R (R Z1984 u47 47) u55 55),Z3177,Z4111⟩⟩,⟨⟨(R Z272 u2 2),Z1184,Z2303,Z3719⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨(R u79 Z754 79),(R u98 Z1826 98),(R u127 (R u115 Z2849 115) 127),Z4031⟩,⟨Z964,Z2039,Z3319,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1051,Z2076,Z3491⟩,⟨(R u79 Z334 79),Z1247,Z2345,Z3801⟩,⟨Z613,Z1516,(R u124 (R u115 Z2682 115) 124),Z3944⟩,⟨Z795,Z1892,Z2946,Z4060⟩⟩,⟨⟨Z146,(R u18 Z1087 18),(R u98 Z2158 98),Z3561⟩,⟨Z387,(R u18 Z1296 18),Z2375,Z3854⟩,⟨Z653,(R (R Z1630 u31 31) u64 64),(R Z2752 u125 125),Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),(R u124 Z3007 124),Z4083⟩⟩,⟨⟨(R u65 Z226 65),Z1129,(R u124 Z2266 124),Z3635⟩,⟨(R u65 Z437 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3900⟩,⟨Z703,Z1746,(R Z2800 u114 114),Z4016⟩,⟨Z922,Z2008,(R (R Z3201 u61 61) u64 64),(R Z4116 u107 107)⟩⟩,⟨⟨Z287,Z1197,(R Z2323 u125 125),Z3738⟩,⟨Z512,Z1479,(R u115 Z2621 115),Z3922⟩,⟨(R u79 Z765 79),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),Z4036⟩,⟨(R u18 Z983 18),Z2043,Z3328,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1058,Z2096,Z3498⟩,⟨(R u79 Z341 79),Z1264,Z2359,Z3809⟩,⟨Z618,Z1535,Z2710,Z3949⟩,⟨(R u79 Z805 79),(R Z1899 u97 97),(R (R Z2960 u123 123) u125 125),(R Z4065 u96 96)⟩⟩,⟨⟨Z175,(R u18 Z1095 18),(R u59 Z2173 59),Z3594⟩,⟨Z399,(R u82 Z1319 82),Z2381,Z3866⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1668 1) 34),Z2762,Z3994⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R u63 (R u59 Z3037 59) 63),Z4097⟩⟩,⟨⟨(R u65 Z233 65),Z1156,(R Z2271 u107 107),Z3665⟩,⟨(R u65 Z446 65),Z1399,(R Z2482 u128 128),Z3904⟩,⟨Z713,(R u115 Z1791 115),(R Z2805 u114 114),Z4020⟩,⟨Z949,Z2013,(R (R Z3225 u125 125) u128 128),(R Z4123 u107 107)⟩⟩,⟨⟨(R Z296 u66 66),Z1214,(R Z2328 u125 125),Z3758⟩,⟨(R u79 Z544 79),(R (R Z1496 u95 95) u125 125),(R (R u115 Z2641 115) u123 123),Z3926⟩,⟨(R (R u79 Z773 79) u95 95),(R u98 Z1841 98),Z2891,Z4041⟩,⟨(R u82 Z999 82),Z2051,Z3341,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1065,(R u34 Z2125 34),Z3521⟩,⟨Z349,Z1273,Z2364,Z3826⟩,⟨(R Z639 u15 15),(R Z1547 u96 96),(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨(R u79 Z812 79),Z1905,(R Z2989 u60 60),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1109 82),Z2223,Z3614⟩,⟨Z403,(R u82 Z1332 82),(R u127 Z2422 127),Z3875⟩,⟨Z664,(R u34 Z1716 34),Z2783,Z4000⟩,⟨(R u82 Z901 82),Z1958,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4105⟩⟩,⟨⟨Z244,(R Z1179 u95 95),(R (R Z2297 u47 47) u61 61),Z3686⟩,⟨(R u65 Z452 65),(R Z1418 u60 60),Z2488,Z3909⟩,⟨Z721,(R u34 Z1810 34),(R u127 Z2841 127),Z4025⟩,⟨Z960,Z2021,(R u127 Z3260 127),Z4130⟩⟩,⟨⟨Z310,Z1227,Z2332,Z3763⟩,⟨(R Z562 u107 107),Z1501,(R (R u115 Z2645 115) u123 123),Z3931⟩,⟨Z777,Z1867,(R Z2907 u128 128),Z4047⟩,⟨(R u82 Z1012 82),Z2055,Z3395,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1038,Z2060,Z3458⟩,⟨Z329,(R Z1234 u96 96),Z2339,Z3793⟩,⟨Z595,Z1510,(R u115 Z2679 115),Z3939⟩,⟨Z792,Z1886,(R u59 Z2915 59),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u98 Z2151 98),Z3543⟩,⟨Z379,Z1285,Z2370,Z3832⟩,⟨Z650,Z1623,(R Z2748 u125 125),Z3982⟩,⟨(R Z829 u96 96),(R u98 Z1932 98),Z2998,(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1120 82),(R u124 Z2261 124),Z3620⟩,⟨(R u1 Z424 1),(R u59 Z1356 59),Z2450,Z3895⟩,⟨Z695,(R u98 Z1736 98),Z2794,Z4011⟩,⟨(R u82 Z910 82),Z1985,(R (R Z3198 u61 61) u64 64),Z4113⟩⟩,⟨⟨Z275,Z1190,Z2304,Z3733⟩,⟨Z504,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨(R u79 Z757 79),(R u98 Z1827 98),(R u127 (R u115 Z2850 115) 127),Z4033⟩,⟨(R u18 Z972 18),Z2040,Z3321,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1052,Z2077,Z3493⟩,⟨(R u79 Z335 79),Z1248,Z2356,Z3803⟩,⟨(R Z614 u92 92),Z1532,(R u124 Z2690 124),Z3945⟩,⟨Z796,Z1893,Z2947,Z4061⟩⟩,⟨⟨Z159,(R u18 Z1088 18),(R u98 Z2160 98),Z3582⟩,⟨Z391,(R u18 Z1297 18),Z2376,Z3856⟩,⟨Z654,(R (R Z1631 u31 31) u64 64),Z2753,(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R Z3016 u114 114),Z4085⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1151 u31 31) u55 55),Z2267,Z3639⟩,⟨(R u65 Z440 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3901⟩,⟨Z704,Z1751,(R Z2801 u114 114),Z4017⟩,⟨Z934,Z2009,Z3221,(R Z4119 u107 107)⟩⟩,⟨⟨Z288,Z1202,(R Z2325 u125 125),Z3739⟩,⟨(R u79 Z539 79),Z1490,(R u115 Z2624 115),Z3923⟩,⟨(R u79 Z768 79),(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),Z4038⟩,⟨(R u18 Z984 18),Z2045,Z3335,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1059,Z2109,Z3500⟩,⟨(R u79 Z343 79),Z1265,Z2361,Z3813⟩,⟨Z628,Z1536,(R (R Z2721 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨(R u79 Z807 79),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),(R Z4067 u96 96)⟩⟩,⟨⟨Z184,(R u82 Z1103 82),(R u59 Z2178 59),Z3595⟩,⟨Z400,(R u82 Z1322 82),(R u127 Z2411 127),Z3868⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1669 1) 34),Z2778,(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4101⟩⟩,⟨⟨(R u65 Z237 65),Z1167,Z2276,Z3680⟩,⟨(R u65 Z447 65),Z1400,(R Z2484 u128 128),Z3906⟩,⟨Z718,(R (R Z1794 u97 97) u107 107),(R u127 Z2834 127),Z4022⟩,⟨(R u115 Z950 115),Z2016,(R (R Z3226 u125 125) u128 128),Z4124⟩⟩,⟨⟨Z300,Z1215,Z2329,Z3759⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),(R (R u115 Z2642 115) u123 123),Z3928⟩,⟨(R (R u79 Z774 79) u95 95),Z1852,Z2897,Z4042⟩,⟨(R u82 Z1000 82),Z2052,Z3378,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1069,(R u34 Z2128 34),Z3536⟩,⟨Z353,Z1274,Z2365,Z3827⟩,⟨(R u79 Z645 79),(R Z1548 u96 96),Z2733,Z3957⟩,⟨Z814,(R u34 Z1910 34),(R u124 Z2992 124),(R Z4071 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1113 82),Z2224,Z3615⟩,⟨Z404,(R u82 Z1334 82),(R u127 (R u79 Z2424 79) 127),Z3877⟩,⟨Z669,(R u34 Z1719 34),Z2787,Z4003⟩,⟨(R u82 Z902 82),(R (R Z1979 u47 47) u55 55),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4106⟩⟩,⟨⟨Z247,(R Z1180 u95 95),(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨Z486,Z1447,(R Z2512 u51 51),Z3913⟩,⟨Z722,(R u34 Z1811 34),(R u127 (R u115 Z2843 115) 127),Z4026⟩,⟨(R u115 Z961 115),Z2025,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4132⟩⟩,⟨⟨Z316,(R Z1229 u96 96),Z2333,Z3764⟩,⟨Z565,Z1502,(R (R u115 Z2646 115) u123 123),Z3932⟩,⟨Z788,Z1874,(R Z2909 u128 128),Z4049⟩,⟨(R Z1021 u92 92),Z2056,Z3397,(R Z1021 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
